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

public import Papers.arxiv_2305_15205.RoughBesselConstruction
public import Papers.arxiv_2305_15205.FractionalBrownianHolder

/-!
# Sample-Path Regularity, Long-Time Positivity, and Uniform Approximation of Rough Bessel Processes

This module formalizes the remaining sample-path results of Section 2 of `arXiv:2305.15205v1`
(Proposition 2.4, Corollary 2.1, Theorem 2.5, and Corollary 2.2):

1. **Monotonicity of `L^H` and local constancy of `R^H` at positive points** (Theorem 2.5(1) and
   Proposition 2.4(2)): proves `roughBesselLocalTime_zero`, `roughBesselLocalTime_mono`,
   `roughBesselLocalTime_nonneg`, and `roughBesselRemainder_eq_on_nbhd` via dominated convergence
   on neighborhoods where `X^H > 0`.
2. **Everywhere sample-path continuity of `X^H` and `L^H`** (Theorem 2.5(2)): proves that whenever
   the driving path `B^H` is locally Hölder continuous on `[0, T]` with `B^H(0) = 0`, `L^H` and
   `X^H` have no positive jumps (contradicting `α / 2 ≤ α / 4` on upcrossing intervals
   `[τ_ε^-, τ_ε^+]`) and are left-continuous at zeros, hence continuous on `[0, ∞)` almost surely.
3. **Uniform Dini convergence of `X^H_ε` to `X^H`** (Corollary 2.2): combines monotone convergence
   `X^H_ε ↑ X^H` as `ε ↓ 0` with continuity of `X^H` on `[0, T]` via compactness of `[0, T]`.
4. **Long-time strict positivity and eventual Bessel integral equation** (Proposition 2.4(1) and
   Corollary 2.1): proves that for `0 < H < 1/2`, `x₀ > 0`, `a > 0`, `σ ≥ 0`, almost surely
   `L^H(T) ≥ (2 √a)⁻¹ T^{1/2}` for all sufficiently large `T`, whence `X^H(t) > 0` for all `t ≥ τ`
   and `R^H(t₁) = R^H(t₂)` for all `t₂ ≥ t₁ ≥ τ`.

## Main declarations

* `Papers.arxiv_2305_15205.roughBesselLocalTime_mono`,
  `Papers.arxiv_2305_15205.roughBesselLocalTime_nonneg`:
  non-decreasing monotonicity and nonnegativity of `L^H` (Theorem 2.5(1)).
* `Papers.arxiv_2305_15205.roughBesselRemainder_eq_on_nbhd`:
  neighborhood constancy of `R^H` around points where `X^H(τ) > 0` (Proposition 2.4(2)).
* `Papers.arxiv_2305_15205.continuousOn_roughBessel_Ici`,
  `Papers.arxiv_2305_15205.continuousOn_roughBesselLocalTime_Ici`,
  `Papers.arxiv_2305_15205.ae_continuousOn_roughBessel`,
  `Papers.arxiv_2305_15205.ae_continuousOn_roughBesselLocalTime`:
  pathwise and almost-sure continuity of `X^H` and `L^H` on `[0, ∞)` (Theorem 2.5(2)).
* `Papers.arxiv_2305_15205.tendsto_sup_abs_roughBessel_sub_preLimit`,
  `Papers.arxiv_2305_15205.ae_tendsto_sup_abs_roughBessel_sub_preLimit`:
  uniform convergence `sup_{t ∈ [0, T]} |X^H(t) - X^H_ε(t)| → 0` as `ε ↓ 0` (Corollary 2.2).
* `Papers.arxiv_2305_15205.roughBesselLocalTime_ge_sqrt_of_rpow_bound`,
  `Papers.arxiv_2305_15205.ae_eventually_roughBessel_pos`,
  `Papers.arxiv_2305_15205.ae_eventually_roughBesselRemainder_const`:
  `T^{1/2}` lower growth of `L^H(T)`, almost-sure eventual strict positivity `X^H(t) > 0`, and
  eventual constancy of `R^H` (Proposition 2.4(1) and Corollary 2.1).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2305_15205

private noncomputable def invPreLimitIntegrand {Ω : Type*} (x0 a sigma : ℝ) (B : ℝ≥0 → Ω → ℝ)
    (eps s : ℝ) (ω : Ω) : ℝ :=
  1 / (max (roughBesselPreLimit x0 a sigma B eps s ω) 0 + eps)

private lemma continuous_invPreLimitIntegrand {Ω : Type*} {x0 a sigma eps : ℝ} (heps : 0 < eps)
    {B : ℝ≥0 → Ω → ℝ} {ω : Ω} (hB : Continuous (fun s : ℝ ↦ B s.toNNReal ω)) :
    Continuous (fun s : ℝ ↦ invPreLimitIntegrand x0 a sigma B eps s ω) :=
  continuous_const.div
    (((continuous_roughBesselPreLimit x0 a sigma B eps hB).max continuous_const).add
      continuous_const) fun s ↦ by
    linarith [le_max_right (roughBesselPreLimit x0 a sigma B eps s ω) 0]

private lemma invPreLimitIntegrand_nonneg {Ω : Type*} (x0 a sigma : ℝ) (B : ℝ≥0 → Ω → ℝ)
    {eps : ℝ} (heps : 0 < eps) (s : ℝ) (ω : Ω) :
    0 ≤ invPreLimitIntegrand x0 a sigma B eps s ω :=
  div_nonneg zero_le_one (add_pos_of_nonneg_of_pos (le_max_right _ _) heps).le

/-- Value at zero `L^H(0) = 0` for continuous driving paths starting at `0`. -/
theorem roughBesselLocalTime_zero {Ω : Type*} {x0 a sigma : ℝ}
    (hx0 : 0 < x0) (ha : 0 < a) (hsigma : 0 ≤ sigma) {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hB : Continuous (fun s : ℝ ↦ B s.toNNReal ω)) (hB0 : B 0 ω = 0) :
    roughBesselLocalTime x0 a sigma B 0 ω = 0 := by
  have hlim := tendsto_integral_inv_preLimit_roughBesselLocalTime hx0 ha hsigma hB hB0 le_rfl
  have h0 : (fun eps : ℝ ↦ ∫ s in (0 : ℝ)..(0 : ℝ), invPreLimitIntegrand x0 a sigma B eps s ω) =
      fun _ ↦ 0 := by ext eps; exact intervalIntegral.integral_same
  exact tendsto_nhds_unique hlim (h0 ▸ tendsto_const_nhds)

/-- **Monotonicity of `L^H`** (Theorem 2.5(1)): for `0 ≤ t₁ ≤ t₂`,
`roughBesselLocalTime x0 a sigma B t₁ ω ≤ roughBesselLocalTime x0 a sigma B t₂ ω`. -/
theorem roughBesselLocalTime_mono {Ω : Type*} {x0 a sigma t₁ t₂ : ℝ}
    (hx0 : 0 < x0) (ha : 0 < a) (hsigma : 0 ≤ sigma) {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hB : Continuous (fun s : ℝ ↦ B s.toNNReal ω)) (hB0 : B 0 ω = 0)
    (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) :
    roughBesselLocalTime x0 a sigma B t₁ ω ≤ roughBesselLocalTime x0 a sigma B t₂ ω := by
  have ht₂ : 0 ≤ t₂ := ht₁.trans ht₁₂
  refine le_of_tendsto_of_tendsto
    (tendsto_integral_inv_preLimit_roughBesselLocalTime hx0 ha hsigma hB hB0 ht₁)
    (tendsto_integral_inv_preLimit_roughBesselLocalTime hx0 ha hsigma hB hB0 ht₂) ?_
  filter_upwards [self_mem_nhdsWithin] with eps (heps : 0 < eps)
  have hcont := continuous_invPreLimitIntegrand (x0 := x0) (a := a) (sigma := sigma)
    (B := B) (ω := ω) heps hB
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (a := 0) (b := t₁) (μ := volume))
    (hcont.intervalIntegrable (a := t₁) (b := t₂) (μ := volume))
  have htail : 0 ≤ ∫ s in t₁..t₂, invPreLimitIntegrand x0 a sigma B eps s ω :=
    intervalIntegral.integral_nonneg ht₁₂ fun s _ ↦
      invPreLimitIntegrand_nonneg x0 a sigma B heps s ω
  change (∫ s in (0 : ℝ)..t₁, invPreLimitIntegrand x0 a sigma B eps s ω) ≤
    ∫ s in (0 : ℝ)..t₂, invPreLimitIntegrand x0 a sigma B eps s ω
  linarith

/-- Nonnegativity `0 ≤ L^H(t)` for every `t ≥ 0` on continuous driving paths starting at `0`. -/
theorem roughBesselLocalTime_nonneg {Ω : Type*} {x0 a sigma t : ℝ}
    (hx0 : 0 < x0) (ha : 0 < a) (hsigma : 0 ≤ sigma) {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hB : Continuous (fun s : ℝ ↦ B s.toNNReal ω)) (hB0 : B 0 ω = 0) (ht : 0 ≤ t) :
    0 ≤ roughBesselLocalTime x0 a sigma B t ω :=
  (roughBesselLocalTime_zero hx0 ha hsigma hB hB0).symm.trans_le
    (roughBesselLocalTime_mono hx0 ha hsigma hB hB0 le_rfl ht)

private lemma roughBesselPreLimit_le_roughBessel {Ω : Type*} {x0 a sigma eps t : ℝ}
    (hx0 : 0 < x0) (ha : 0 < a) (hsigma : 0 ≤ sigma) (heps : 0 < eps) {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hB : Continuous (fun s : ℝ ↦ B s.toNNReal ω)) (hB0 : B 0 ω = 0) (ht : 0 ≤ t) :
    roughBesselPreLimit x0 a sigma B eps t ω ≤ roughBessel x0 a sigma B t ω := by
  refine ge_of_tendsto (tendsto_roughBesselPreLimit_nhdsGT hx0 ha hsigma hB hB0 ht) ?_
  filter_upwards [Ioo_mem_nhdsGT heps] with e he
  exact roughBesselPreLimit_antitone_eps (x0 := x0) (sigma := sigma) (B := B) (ω := ω)
    ha he.1 he.2 hB ht

/-- **Local integral representation of `L^H` and constancy of `R^H` near positive points**
(Proposition 2.4(2)): if `0 ≤ τ` and `X^H(τ) > 0`, there exists a neighborhood `[τ₁, τ₂]` of `τ`
(with `τ₁ < τ < τ₂` when `τ > 0`, and `0 = τ₁ < τ₂` when `τ = 0`) on which `X^H` is strictly
positive, `L^H(t₂) - L^H(t₁) = ∫_{t₁}^{t₂} (X^H(s))⁻¹ ds`, and `R^H(t₁) = R^H(t₂)` for all
`t₁, t₂ ∈ [τ₁, τ₂]`. -/
theorem roughBesselRemainder_eq_on_nbhd {Ω : Type*} {x0 a sigma tau : ℝ}
    (hx0 : 0 < x0) (ha : 0 < a) (hsigma : 0 ≤ sigma) {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hB : Continuous (fun s : ℝ ↦ B s.toNNReal ω)) (hB0 : B 0 ω = 0)
    (htau : 0 ≤ tau) (hpos : 0 < roughBessel x0 a sigma B tau ω) :
    ∃ tau₁ tau₂ : ℝ, 0 ≤ tau₁ ∧ tau₁ ≤ tau ∧ tau < tau₂ ∧ (0 < tau → tau₁ < tau) ∧
      (∀ t ∈ Icc tau₁ tau₂, 0 < roughBessel x0 a sigma B t ω) ∧
      (∀ t₁ ∈ Icc tau₁ tau₂, ∀ t₂ ∈ Icc tau₁ tau₂,
        roughBesselLocalTime x0 a sigma B t₂ ω - roughBesselLocalTime x0 a sigma B t₁ ω =
          ∫ s in t₁..t₂, (roughBessel x0 a sigma B s ω)⁻¹) ∧
      (∀ t₁ ∈ Icc tau₁ tau₂, ∀ t₂ ∈ Icc tau₁ tau₂,
        roughBesselRemainder x0 a sigma B t₁ ω = roughBesselRemainder x0 a sigma B t₂ ω) := by
  have hev_eps : ∀ᶠ eps : ℝ in 𝓝[>] 0,
      roughBessel x0 a sigma B tau ω / 2 < roughBesselPreLimit x0 a sigma B eps tau ω :=
    (tendsto_roughBesselPreLimit_nhdsGT hx0 ha hsigma hB hB0 htau).eventually
      (Ioi_mem_nhds (half_lt_self hpos))
  obtain ⟨eps0, heps0_gt, heps0_pos⟩ := (hev_eps.and self_mem_nhdsWithin).exists
  set x : ℝ := roughBessel x0 a sigma B tau ω / 4
  have hx_pos : 0 < x := by dsimp only [x]; linarith
  obtain ⟨delta, hdelta_pos, hdelta⟩ := Metric.continuousAt_iff.mp
    (continuous_roughBesselPreLimit x0 a sigma B eps0 hB).continuousAt x hx_pos
  set tau₁ : ℝ := max 0 (tau - delta / 2)
  set tau₂ : ℝ := tau + delta / 2
  have htau₁_nn : 0 ≤ tau₁ := le_max_left _ _
  have htau₁_le : tau₁ ≤ tau := max_le htau (by linarith)
  have htau₂_gt : tau < tau₂ := by dsimp only [tau₂]; linarith
  have htau₁_lt : 0 < tau → tau₁ < tau := fun htau_pos ↦ max_lt htau_pos (by linarith)
  have hlow_eps0 : ∀ t ∈ Icc tau₁ tau₂, x ≤ roughBesselPreLimit x0 a sigma B eps0 t ω := by
    intro t ht
    have hdist : dist t tau < delta := by
      rw [Real.dist_eq, abs_lt]
      have h1 : tau - delta / 2 ≤ t := (le_max_right _ _).trans ht.1
      have h2 : t ≤ tau + delta / 2 := ht.2
      exact ⟨by linarith, by linarith⟩
    have hdiff := hdelta hdist
    rw [Real.dist_eq, abs_sub_lt_iff] at hdiff
    dsimp only [x] at hdiff ⊢; linarith
  have hlow_eps : ∀ {eps : ℝ}, 0 < eps → eps ≤ eps0 →
      ∀ t ∈ Icc tau₁ tau₂, x ≤ roughBesselPreLimit x0 a sigma B eps t ω := by
    intro eps heps_pos heps_le t ht
    rcases heps_le.eq_or_lt with rfl | hlt
    · exact hlow_eps0 t ht
    · exact (hlow_eps0 t ht).trans
        (roughBesselPreLimit_antitone_eps (x0 := x0) (sigma := sigma) (B := B) (ω := ω)
          ha heps_pos hlt hB (htau₁_nn.trans ht.1))
  have hlow_lim : ∀ t ∈ Icc tau₁ tau₂, x ≤ roughBessel x0 a sigma B t ω := fun t ht ↦
    (hlow_eps0 t ht).trans
      (roughBesselPreLimit_le_roughBessel hx0 ha hsigma heps0_pos hB hB0 (htau₁_nn.trans ht.1))
  have hint_sub : ∀ t₁ ∈ Icc tau₁ tau₂, ∀ t₂ ∈ Icc tau₁ tau₂, t₁ ≤ t₂ →
      roughBesselLocalTime x0 a sigma B t₂ ω - roughBesselLocalTime x0 a sigma B t₁ ω =
        ∫ s in t₁..t₂, (roughBessel x0 a sigma B s ω)⁻¹ := by
    intro t₁ ht₁ t₂ ht₂ ht₁₂
    let seq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    have hseq_pos (n : ℕ) : 0 < seq n := by dsimp only [seq]; positivity
    have hseq_lim0 : Tendsto seq atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hseq_lim : Tendsto seq atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_lim0
        (Eventually.of_forall hseq_pos)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hseq_lim0.eventually (Iic_mem_nhds heps0_pos))
    have hdom : Tendsto (fun n : ℕ ↦
        ∫ s in t₁..t₂, invPreLimitIntegrand x0 a sigma B (seq n) s ω) atTop
        (𝓝 (∫ s in t₁..t₂, (roughBessel x0 a sigma B s ω)⁻¹)) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (bound := fun _ ↦ 1 / x) ?_ ?_ (intervalIntegrable_const) ?_
      · exact Eventually.of_forall fun n ↦
          (continuous_invPreLimitIntegrand (x0 := x0) (a := a) (sigma := sigma)
            (B := B) (ω := ω) (hseq_pos n) hB).aestronglyMeasurable
      · refine eventually_atTop.mpr ⟨N₀, fun n hn ↦ Eventually.of_forall fun s hs ↦ ?_⟩
        rw [uIoc_of_le ht₁₂] at hs
        have hs_mem : s ∈ Icc tau₁ tau₂ := ⟨ht₁.1.trans hs.1.le, hs.2.trans ht₂.2⟩
        have hX_ge : x ≤ roughBesselPreLimit x0 a sigma B (seq n) s ω :=
          hlow_eps (hseq_pos n) (hN₀ n hn) s hs_mem
        have hden_ge : x ≤ max (roughBesselPreLimit x0 a sigma B (seq n) s ω) 0 + seq n := by
          have : 0 < seq n := hseq_pos n
          linarith [le_max_left (roughBesselPreLimit x0 a sigma B (seq n) s ω) 0]
        rw [Real.norm_of_nonneg (invPreLimitIntegrand_nonneg x0 a sigma B (hseq_pos n) s ω)]
        exact one_div_le_one_div_of_le hx_pos hden_ge
      · refine Eventually.of_forall fun s hs ↦ ?_
        rw [uIoc_of_le ht₁₂] at hs
        have hs_mem : s ∈ Icc tau₁ tau₂ := ⟨ht₁.1.trans hs.1.le, hs.2.trans ht₂.2⟩
        have hs_nn : 0 ≤ s := htau₁_nn.trans hs_mem.1
        have hX_pos : 0 < roughBessel x0 a sigma B s ω := hx_pos.trans_le (hlow_lim s hs_mem)
        have hden_lim : Tendsto (fun n : ℕ ↦
            max (roughBesselPreLimit x0 a sigma B (seq n) s ω) 0 + seq n) atTop
            (𝓝 (roughBessel x0 a sigma B s ω)) := by
          have h1 := (((tendsto_roughBesselPreLimit_nhdsGT hx0 ha hsigma hB hB0 hs_nn).comp
            hseq_lim).max (tendsto_const_nhds (x := (0 : ℝ)))).add hseq_lim0
          rwa [max_eq_left hX_pos.le, add_zero] at h1
        have hres := (tendsto_const_nhds (x := (1 : ℝ))).div hden_lim hX_pos.ne'
        rw [one_div] at hres
        exact hres.congr fun n ↦ by simp [invPreLimitIntegrand, one_div]
    have hdiff_lim : Tendsto (fun n : ℕ ↦
        ∫ s in t₁..t₂, invPreLimitIntegrand x0 a sigma B (seq n) s ω) atTop
        (𝓝 (roughBesselLocalTime x0 a sigma B t₂ ω -
          roughBesselLocalTime x0 a sigma B t₁ ω)) := by
      have heq : (fun n : ℕ ↦ ∫ s in t₁..t₂, invPreLimitIntegrand x0 a sigma B (seq n) s ω) =
          fun n ↦ (∫ s in (0 : ℝ)..t₂, invPreLimitIntegrand x0 a sigma B (seq n) s ω) -
            (∫ s in (0 : ℝ)..t₁, invPreLimitIntegrand x0 a sigma B (seq n) s ω) := by
        ext n
        have hc := continuous_invPreLimitIntegrand (x0 := x0) (a := a) (sigma := sigma)
          (B := B) (ω := ω) (hseq_pos n) hB
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (hc.intervalIntegrable (a := 0) (b := t₁) (μ := volume))
          (hc.intervalIntegrable (a := t₁) (b := t₂) (μ := volume))
        linarith
      rw [heq]
      exact ((tendsto_integral_inv_preLimit_roughBesselLocalTime hx0 ha hsigma hB hB0
        (htau₁_nn.trans ht₂.1)).comp hseq_lim).sub
        ((tendsto_integral_inv_preLimit_roughBesselLocalTime hx0 ha hsigma hB hB0
          (htau₁_nn.trans ht₁.1)).comp hseq_lim)
    exact tendsto_nhds_unique hdiff_lim hdom
  have hint_all : ∀ t₁ ∈ Icc tau₁ tau₂, ∀ t₂ ∈ Icc tau₁ tau₂,
      roughBesselLocalTime x0 a sigma B t₂ ω - roughBesselLocalTime x0 a sigma B t₁ ω =
        ∫ s in t₁..t₂, (roughBessel x0 a sigma B s ω)⁻¹ := by
    intro t₁ ht₁ t₂ ht₂
    rcases le_total t₁ t₂ with hle | hle
    · exact hint_sub t₁ ht₁ t₂ ht₂ hle
    · rw [intervalIntegral.integral_symm]
      linarith [hint_sub t₂ ht₂ t₁ ht₁ hle]
  refine ⟨tau₁, tau₂, htau₁_nn, htau₁_le, htau₂_gt, htau₁_lt,
    fun t ht ↦ hx_pos.trans_le (hlow_lim t ht), hint_all, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  have h1 := intervalIntegrable_inv_roughBessel hx0 ha hsigma hB hB0 (htau₁_nn.trans ht₁.1)
  have h2 := intervalIntegrable_inv_roughBessel hx0 ha hsigma hB hB0 (htau₁_nn.trans ht₂.1)
  simp only [one_div] at h1 h2
  have h3 := h1.symm.trans h2
  have hadj := intervalIntegral.integral_add_adjacent_intervals h1 h3
  rw [roughBesselRemainder_def, roughBesselRemainder_def]
  linarith [hint_all t₁ ht₁ t₂ ht₂]

/-! ### Section 2 (Theorem 2.5): Continuity of `L^H` and `X^H` on `[0, ∞)` -/

private lemma monotoneOn_tendsto_nhdsGT {f : ℝ → ℝ} (hf : MonotoneOn f (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    Tendsto f (𝓝[>] t) (𝓝 (sInf (f '' Ioo t (t + 1)))) := by
  set L : ℝ := sInf (f '' Ioo t (t + 1))
  have hne : (f '' Ioo t (t + 1)).Nonempty :=
    ⟨f (t + 1 / 2), t + 1 / 2, ⟨by linarith, by linarith⟩, rfl⟩
  have hbdd : BddBelow (f '' Ioo t (t + 1)) :=
    ⟨f t, by rintro _ ⟨s, hs, rfl⟩; exact hf ht (ht.trans hs.1.le) hs.1.le⟩
  refine tendsto_order.2 ⟨fun y hy ↦ ?_, fun z hz ↦ ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT (by linarith : t < t + 1)] with s hs
    exact hy.trans_le (csInf_le hbdd ⟨s, hs, rfl⟩)
  · obtain ⟨_, ⟨s₀, hs₀, rfl⟩, hs₀_lt⟩ := (csInf_lt_iff hbdd hne).mp hz
    filter_upwards [Ioo_mem_nhdsGT hs₀.1] with s hs
    exact (hf (ht.trans hs.1.le) (ht.trans hs₀.1.le) hs.2.le).trans_lt hs₀_lt

private lemma monotoneOn_tendsto_nhdsLT {f : ℝ → ℝ} (hf : MonotoneOn f (Ici 0))
    {t : ℝ} (ht : 0 < t) :
    Tendsto f (𝓝[<] t) (𝓝 (sSup (f '' Ioo 0 t))) := by
  set L : ℝ := sSup (f '' Ioo 0 t)
  have hne : (f '' Ioo 0 t).Nonempty := ⟨f (t / 2), t / 2, ⟨by linarith, by linarith⟩, rfl⟩
  have hbdd : BddAbove (f '' Ioo 0 t) :=
    ⟨f t, by rintro _ ⟨s, hs, rfl⟩; exact hf hs.1.le ht.le hs.2.le⟩
  refine tendsto_order.2 ⟨fun y hy ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨_, ⟨s₀, hs₀, rfl⟩, hy_lt⟩ := (lt_csSup_iff hbdd hne).mp hy
    filter_upwards [Ioo_mem_nhdsLT hs₀.2] with s hs
    exact hy_lt.trans_le (hf hs₀.1.le (hs₀.1.le.trans hs.1.le) hs.1.le)
  · filter_upwards [Ioo_mem_nhdsLT ht] with s hs
    exact (le_csSup hbdd ⟨s, hs, rfl⟩).trans_lt hz

private lemma exists_csSup_last_le_Icc {g : ℝ → ℝ} (hg : Continuous g) {u v c : ℝ}
    (huv : u < v) (hu : g u ≤ c) (hcv : c < g v) :
    ∃ s₀ ∈ Ico u v, g s₀ = c ∧ ∀ s ∈ Ioc s₀ v, c < g s := by
  let S : Set ℝ := {s ∈ Icc u v | g s ≤ c}
  have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_le hg continuous_const)
  have hS_bdd : BddAbove S := ⟨v, fun _ hs ↦ hs.1.2⟩
  let s₀ : ℝ := sSup S
  have hs₀S : s₀ ∈ S := hS_closed.csSup_mem ⟨u, ⟨le_rfl, huv.le⟩, hu⟩ hS_bdd
  have hs₀_lt : s₀ < v := lt_of_le_of_ne hs₀S.1.2 fun h_eq ↦ by
    have hle := hs₀S.2; rw [h_eq] at hle; linarith
  have hgt : ∀ s ∈ Ioc s₀ v, c < g s := fun s hs ↦ by
    by_contra hle; push Not at hle
    exact not_lt_of_ge (le_csSup hS_bdd ⟨⟨hs₀S.1.1.trans hs.1.le, hs.2⟩, hle⟩) hs.1
  have hs₀_eq : g s₀ = c := by
    refine le_antisymm hs₀S.2 ?_
    let seq : ℕ → ℝ := fun n ↦ s₀ + (v - s₀) / ((n : ℝ) + 2)
    have hseq_mem : ∀ n : ℕ, seq n ∈ Ioc s₀ v := fun n ↦ by
      have hpos : 0 < (v - s₀) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hs₀_lt) (by positivity)
      have hle : (v - s₀) / ((n : ℝ) + 2) ≤ v - s₀ :=
        div_le_self (sub_nonneg.mpr hs₀_lt.le) (by linarith)
      exact ⟨by linarith, by linarith⟩
    have hseq_lim : Tendsto seq atTop (𝓝 s₀) := by
      have h0 : Tendsto (fun n : ℕ ↦ (v - s₀) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [seq] using tendsto_const_nhds.add h0
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds (hg.continuousAt.tendsto.comp hseq_lim)
      fun n ↦ (hgt (seq n) (hseq_mem n)).le
  exact ⟨s₀, ⟨hs₀S.1.1, hs₀_lt⟩, hs₀_eq, hgt⟩

/-- **Everywhere sample-path continuity of `L^H` on `[0, ∞)`** (Theorem 2.5(2)): whenever `B^H` is
continuous on `[0, ∞)`, `B^H(0) = 0`, and `B^H` is locally Hölder continuous on every `[0, T]`,
the local-time process `L^H` has continuous sample paths on `[0, ∞)`. -/
theorem continuousOn_roughBesselLocalTime_Ici {Ω : Type*} {x0 a sigma : ℝ}
    (hx0 : 0 < x0) (ha : 0 < a) (hsigma : 0 ≤ sigma) {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hB : Continuous (fun s : ℝ ↦ B s.toNNReal ω)) (hB0 : B 0 ω = 0)
    (hHold : ∀ T : ℝ, 0 < T → ∃ lam : ℝ, 0 < lam ∧ ∃ Lambda : ℝ, 0 ≤ Lambda ∧
      ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, |B t.toNNReal ω - B s.toNNReal ω| ≤ Lambda * |t - s| ^ lam) :
    ContinuousOn (fun t : ℝ ↦ roughBesselLocalTime x0 a sigma B t ω) (Ici 0) := by
  let L : ℝ → ℝ := fun t ↦ roughBesselLocalTime x0 a sigma B t ω
  let X : ℝ → ℝ := fun t ↦ roughBessel x0 a sigma B t ω
  have hL_mono : MonotoneOn L (Ici 0) := fun t₁ ht₁ t₂ ht₂ ht₁₂ ↦
    roughBesselLocalTime_mono hx0 ha hsigma hB hB0 ht₁ ht₁₂
  have hX_eq (t : ℝ) : X t = x0 + a * L t + sigma * B t.toNNReal ω :=
    roughBessel_eq_add_localTime x0 ha.ne' sigma B t ω
  have hright : ∀ t : ℝ, 0 ≤ t → Tendsto L (𝓝[>] t) (𝓝 (L t)) := by
    intro t ht
    set L_plus : ℝ := sInf (L '' Ioo t (t + 1))
    have hne : (L '' Ioo t (t + 1)).Nonempty :=
      ⟨L (t + 1 / 2), t + 1 / 2, ⟨by linarith, by linarith⟩, rfl⟩
    have hbdd : BddBelow (L '' Ioo t (t + 1)) :=
      ⟨L t, by rintro _ ⟨s, hs, rfl⟩; exact hL_mono ht (ht.trans hs.1.le) hs.1.le⟩
    have hLt_le : L t ≤ L_plus :=
      le_csInf hne (by rintro _ ⟨s, hs, rfl⟩; exact hL_mono ht (ht.trans hs.1.le) hs.1.le)
    suffices h_eq : L_plus = L t by rw [← h_eq]; exact monotoneOn_tendsto_nhdsGT hL_mono ht
    refine le_antisymm ?_ hLt_le
    by_contra hgt; push Not at hgt
    have hXt_zero : X t = 0 := by
      refine le_antisymm ?_ (roughBessel_nonneg hx0 ha hsigma hB hB0 ht)
      by_contra hXpos; push Not at hXpos
      obtain ⟨tau₁, tau₂, htau₁_nn, htau₁_le, htau₂_gt, _, hpos_nbhd, hint_nbhd, _⟩ :=
        roughBesselRemainder_eq_on_nbhd hx0 ha hsigma hB hB0 ht hXpos
      have htau₁₂ : tau₁ ≤ tau₂ := htau₁_le.trans htau₂_gt.le
      have ht_mem : t ∈ Icc tau₁ tau₂ := ⟨htau₁_le, htau₂_gt.le⟩
      have hcont_int : ContinuousOn (fun s ↦ ∫ r in t..s, (X r)⁻¹) (Icc tau₁ tau₂) := by
        have hint_on : IntervalIntegrable (fun r ↦ (X r)⁻¹) volume tau₁ tau₂ := by
          have h1 := intervalIntegrable_inv_roughBessel hx0 ha hsigma hB hB0 htau₁_nn
          have h2 := intervalIntegrable_inv_roughBessel hx0 ha hsigma hB hB0 (htau₁_nn.trans htau₁₂)
          simp only [one_div] at h1 h2; exact h1.symm.trans h2
        rw [← uIcc_of_le htau₁₂] at ht_mem ⊢
        exact intervalIntegral.continuousOn_primitive_interval' hint_on ht_mem
      have hlim_int : Tendsto (fun s ↦ ∫ r in t..s, (X r)⁻¹) (𝓝[>] t) (𝓝 0) := by
        have h0 : (∫ r in t..t, (X r)⁻¹) = 0 := intervalIntegral.integral_same
        rw [← h0]
        exact (hcont_int.continuousWithinAt ht_mem).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ nhdsWithin_le_nhds
            (Filter.mem_of_superset (Ioo_mem_nhdsGT htau₂_gt)
              fun s hs ↦ ⟨htau₁_le.trans hs.1.le, hs.2.le⟩))
      have hlim_L : Tendsto (fun s ↦ L s - L t) (𝓝[>] t) (𝓝 0) := by
        refine hlim_int.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT htau₂_gt] with s hs
        exact (hint_nbhd t ht_mem s ⟨htau₁_le.trans hs.1.le, hs.2.le⟩).symm
      have hlim_L' := (monotoneOn_tendsto_nhdsGT hL_mono ht).sub_const (L t)
      have : L_plus - L t = 0 := tendsto_nhds_unique hlim_L' hlim_L
      linarith
    set alpha : ℝ := a * (L_plus - L t)
    have halpha : 0 < alpha := mul_pos ha (sub_pos.mpr hgt)
    obtain ⟨lam, hlam, Lambda, hLambda, hB_hold⟩ := hHold (t + 1) (by positivity)
    have hB_cont_t : Tendsto (fun s : ℝ ↦ sigma * (B s.toNNReal ω - B t.toNNReal ω))
        (𝓝[>] t) (𝓝 0) := by
      have h1 : Tendsto (fun s : ℝ ↦ sigma * (B s.toNNReal ω - B t.toNNReal ω))
          (𝓝 t) (𝓝 (sigma * (B t.toNNReal ω - B t.toNNReal ω))) :=
        tendsto_const_nhds.mul ((hB.continuousAt.tendsto).sub tendsto_const_nhds)
      rw [sub_self, mul_zero] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    obtain ⟨eta1, heta1_pos, heta1⟩ := Metric.tendsto_nhdsWithin_nhds.mp hB_cont_t
      (alpha / 10) (by linarith)
    let delta : ℝ := min 1 (eta1 / 2)
    have hdelta_pos : 0 < delta := lt_min zero_lt_one (half_pos heta1_pos)
    have hX_gt_910 : ∀ s ∈ Ioo t (t + delta), 9 * alpha / 10 < X s := by
      intro s hs
      have hs_Ioo : s ∈ Ioo t (t + 1) :=
        ⟨hs.1, hs.2.trans_le (by linarith [min_le_left 1 (eta1 / 2)])⟩
      have hL_ge : L_plus ≤ L s := csInf_le hbdd ⟨s, hs_Ioo, rfl⟩
      have hdist : dist s t < eta1 := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]
        linarith [hs.2, min_le_right 1 (eta1 / 2)]
      have hB_small := heta1 hs.1 hdist
      rw [Real.dist_eq, sub_zero, abs_lt] at hB_small
      have hX_sub : X s - X t = a * (L s - L t) + sigma * (B s.toNNReal ω - B t.toNNReal ω) := by
        rw [hX_eq s, hX_eq t]; ring
      have haL : alpha ≤ a * (L s - L t) := mul_le_mul_of_nonneg_left (by linarith) ha.le
      linarith [hB_small.1]
    have hzero_lim : Tendsto (fun d : ℝ ↦ (4 * a / alpha) * d + sigma * Lambda * d ^ lam)
        (𝓝[>] 0) (𝓝 0) := by
      have h1 :
          Tendsto (fun d : ℝ ↦ (4 * a / alpha) * d + sigma * Lambda * d ^ lam) (𝓝 0) (𝓝 0) := by
        have hr : Tendsto (fun d : ℝ ↦ d ^ lam) (𝓝 0) (𝓝 ((0 : ℝ) ^ lam)) :=
          (continuous_id.rpow_const fun _ ↦ Or.inr hlam.le).continuousAt.tendsto
        rw [Real.zero_rpow hlam.ne'] at hr
        simpa using (tendsto_const_nhds.mul tendsto_id).add (tendsto_const_nhds.mul hr)
      exact h1.mono_left nhdsWithin_le_nhds
    obtain ⟨d0, hd0_lt, hd0_pos⟩ :=
      (hzero_lim.eventually (Iio_mem_nhds (show (0 : ℝ) < alpha / 4 by linarith)) |>.and
        self_mem_nhdsWithin).exists
    let delta0 : ℝ := min (delta / 2) d0
    have hdelta0_pos : 0 < delta0 := lt_min (half_pos hdelta_pos) hd0_pos
    have hdelta0_lt : delta0 < delta := (min_le_left _ _).trans_lt (half_lt_self hdelta_pos)
    have hdelta0_bound : (4 * a / alpha) * delta0 + sigma * Lambda * delta0 ^ lam ≤ alpha / 4 := by
      have h1 : (4 * a / alpha) * delta0 ≤ (4 * a / alpha) * d0 :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      have h2 : sigma * Lambda * delta0 ^ lam ≤ sigma * Lambda * d0 ^ lam :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hdelta0_pos.le (min_le_right _ _) hlam.le) (by positivity)
      linarith
    have hX_td0 : 4 * alpha / 5 < X (t + delta0) := by
      have h910 := hX_gt_910 (t + delta0) ⟨by linarith, by linarith⟩
      linarith
    obtain ⟨eps, heps_gt, heps_pos⟩ :=
      ((tendsto_roughBesselPreLimit_nhdsGT hx0 ha hsigma hB hB0 (by linarith)).eventually
        (Ioi_mem_nhds hX_td0) |>.and self_mem_nhdsWithin).exists
    let X_eps : ℝ → ℝ := fun s ↦ roughBesselPreLimit x0 a sigma B eps s ω
    have hX_eps_cont : Continuous X_eps := continuous_roughBesselPreLimit x0 a sigma B eps hB
    have hX_eps_t : X_eps t ≤ alpha / 4 := by
      have hle := roughBesselPreLimit_le_roughBessel hx0 ha hsigma heps_pos hB hB0 ht
      change X_eps t ≤ X t at hle; linarith
    have hX_eps_td0 : 4 * alpha / 5 < X_eps (t + delta0) := heps_gt
    obtain ⟨tau_minus, htm_mem, htm_eq, htm_gt⟩ := exists_csSup_last_le_Icc hX_eps_cont
      (by linarith : t < t + delta0) hX_eps_t (by linarith)
    change X_eps tau_minus = alpha / 4 at htm_eq
    obtain ⟨tau_plus, htp_mem, htp_eq⟩ :=
      intermediate_value_Icc htm_mem.2.le hX_eps_cont.continuousOn
        (show 3 * alpha / 4 ∈ Icc (X_eps tau_minus) (X_eps (t + delta0)) from
          ⟨by linarith, by linarith⟩)
    have htau_lt : tau_minus < tau_plus := lt_of_le_of_ne htp_mem.1 fun h_eq ↦ by
      rw [h_eq, htp_eq] at htm_eq; linarith
    have hlow_on : ∀ s ∈ Icc tau_minus tau_plus, alpha / 4 ≤ X_eps s := by
      intro s hs
      rcases hs.1.eq_or_lt with rfl | hgt_s
      · exact htm_eq.ge
      · exact (htm_gt s ⟨hgt_s, hs.2.trans htp_mem.2⟩).le
    have hcont_d : Continuous (roughBesselDrift a eps) :=
      (lipschitzWith_roughBesselDrift ha.le heps_pos).continuous
    have hdrift_le : (∫ s in tau_minus..tau_plus, roughBesselDrift a eps (X_eps s)) ≤
        (4 * a / alpha) * (tau_plus - tau_minus) := by
      have hcongr : (∫ s in tau_minus..tau_plus, roughBesselDrift a eps (X_eps s)) ≤
          ∫ _ in tau_minus..tau_plus, (4 * a / alpha) := by
        refine intervalIntegral.integral_mono_on htau_lt.le
          ((hcont_d.comp hX_eps_cont).intervalIntegrable _ _)
          intervalIntegrable_const fun s hs ↦ ?_
        have hXs : alpha / 4 ≤ X_eps s := hlow_on s hs
        rw [roughBesselDrift_def, max_eq_left (by linarith)]
        rw [div_le_div_iff₀ (by linarith) halpha]
        nlinarith
      rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hcongr
    have hB_inc : sigma * |B tau_plus.toNNReal ω - B tau_minus.toNNReal ω| ≤
        sigma * Lambda * (tau_plus - tau_minus) ^ lam := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hsigma
      have htm_Icc : tau_minus ∈ Icc 0 (t + 1) :=
        ⟨ht.trans htm_mem.1, htm_mem.2.le.trans (by linarith [min_le_left 1 (eta1 / 2)])⟩
      have htp_Icc : tau_plus ∈ Icc 0 (t + 1) :=
        ⟨ht.trans (htm_mem.1.trans htp_mem.1),
          htp_mem.2.trans (by linarith [min_le_left 1 (eta1 / 2)])⟩
      have hb := hB_hold tau_minus htm_Icc tau_plus htp_Icc
      rwa [abs_of_pos (sub_pos.mpr htau_lt)] at hb
    have hsub : X_eps tau_plus - X_eps tau_minus =
        (∫ s in tau_minus..tau_plus, roughBesselDrift a eps (X_eps s)) +
          sigma * (B tau_plus.toNNReal ω - B tau_minus.toNNReal ω) := by
      have hp :=
        roughBesselPreLimit_eq_integral (x0 := x0) (sigma := sigma) ha.le heps_pos hB hB0 tau_plus
      have hm :=
        roughBesselPreLimit_eq_integral (x0 := x0) (sigma := sigma) ha.le heps_pos hB hB0 tau_minus
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        ((hcont_d.comp hX_eps_cont).intervalIntegrable (a := 0) (b := tau_minus) (μ := volume))
        ((hcont_d.comp hX_eps_cont).intervalIntegrable
          (a := tau_minus) (b := tau_plus) (μ := volume))
      change X_eps tau_plus = _ at hp
      change X_eps tau_minus = _ at hm
      change (∫ s in (0 : ℝ)..tau_minus, roughBesselDrift a eps (X_eps s)) +
        (∫ s in tau_minus..tau_plus, roughBesselDrift a eps (X_eps s)) =
        ∫ s in (0 : ℝ)..tau_plus, roughBesselDrift a eps (X_eps s) at hadj
      linarith
    rw [htp_eq, htm_eq] at hsub
    have hB_le : sigma * (B tau_plus.toNNReal ω - B tau_minus.toNNReal ω) ≤
        sigma * Lambda * (tau_plus - tau_minus) ^ lam := by
      have h1 : sigma * (B tau_plus.toNNReal ω - B tau_minus.toNNReal ω) ≤
          sigma * |B tau_plus.toNNReal ω - B tau_minus.toNNReal ω| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) hsigma
      linarith
    have hgap_le : (4 * a / alpha) * (tau_plus - tau_minus) +
        sigma * Lambda * (tau_plus - tau_minus) ^ lam ≤
        (4 * a / alpha) * delta0 + sigma * Lambda * delta0 ^ lam := by
      have htp_sub_le : tau_plus - tau_minus ≤ delta0 := by linarith [htm_mem.1, htp_mem.2]
      have h1 := mul_le_mul_of_nonneg_left htp_sub_le (by positivity : 0 ≤ 4 * a / alpha)
      have h2 := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (sub_nonneg.mpr htau_lt.le) htp_sub_le hlam.le)
        (by positivity : 0 ≤ sigma * Lambda)
      linarith
    linarith
  have hleft : ∀ t : ℝ, 0 < t → Tendsto L (𝓝[<] t) (𝓝 (L t)) := by
    intro t ht
    rcases (roughBessel_nonneg hx0 ha hsigma hB hB0 ht.le).eq_or_lt with hX0 | hXpos
    · set L_minus : ℝ := sSup (L '' Ioo 0 t)
      have hne : (L '' Ioo 0 t).Nonempty := ⟨L (t / 2), t / 2, ⟨by linarith, by linarith⟩, rfl⟩
      have hbdd : BddAbove (L '' Ioo 0 t) :=
        ⟨L t, by rintro _ ⟨s, hs, rfl⟩; exact hL_mono hs.1.le ht.le hs.2.le⟩
      have hLm_le : L_minus ≤ L t :=
        csSup_le hne (by rintro _ ⟨s, hs, rfl⟩; exact hL_mono hs.1.le ht.le hs.2.le)
      suffices h_eq : L_minus = L t by rw [← h_eq]; exact monotoneOn_tendsto_nhdsLT hL_mono ht
      refine le_antisymm hLm_le ?_
      have hX_lim : Tendsto X (𝓝[<] t) (𝓝 (x0 + a * L_minus + sigma * B t.toNNReal ω)) := by
        have h1 : Tendsto (fun s : ℝ ↦ x0 + a * L s + sigma * B s.toNNReal ω) (𝓝[<] t)
            (𝓝 (x0 + a * L_minus + sigma * B t.toNNReal ω)) :=
          (tendsto_const_nhds.add ((monotoneOn_tendsto_nhdsLT hL_mono ht).const_mul a)).add
            ((hB.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).const_mul sigma)
        exact h1.congr fun s ↦ (hX_eq s).symm
      have hX_lim_nn : 0 ≤ x0 + a * L_minus + sigma * B t.toNNReal ω := by
        refine ge_of_tendsto hX_lim ?_
        filter_upwards [Ioo_mem_nhdsLT ht] with s hs
        exact roughBessel_nonneg hx0 ha hsigma hB hB0 hs.1.le
      have hXt_eq : X t = 0 := hX0.symm
      rw [hX_eq t] at hXt_eq
      nlinarith
    · obtain ⟨tau₁, tau₂, htau₁_nn, _, htau₂_gt, htau₁_lt, _, hint_nbhd, _⟩ :=
        roughBesselRemainder_eq_on_nbhd hx0 ha hsigma hB hB0 ht.le hXpos
      have htau₁₂ : tau₁ ≤ tau₂ := (htau₁_lt ht).le.trans htau₂_gt.le
      have ht_mem : t ∈ Icc tau₁ tau₂ := ⟨(htau₁_lt ht).le, htau₂_gt.le⟩
      have hcont_int : ContinuousOn (fun s ↦ ∫ r in s..t, (X r)⁻¹) (Icc tau₁ tau₂) := by
        have hint_on : IntervalIntegrable (fun r ↦ (X r)⁻¹) volume tau₁ tau₂ := by
          have h1 := intervalIntegrable_inv_roughBessel hx0 ha hsigma hB hB0 htau₁_nn
          have h2 := intervalIntegrable_inv_roughBessel hx0 ha hsigma hB hB0 (htau₁_nn.trans htau₁₂)
          simp only [one_div] at h1 h2; exact h1.symm.trans h2
        rw [← uIcc_of_le htau₁₂] at ht_mem ⊢
        exact (intervalIntegral.continuousOn_primitive_interval' hint_on ht_mem).neg.congr
          fun s _ ↦ intervalIntegral.integral_symm (f := fun x ↦ (X x)⁻¹) (μ := volume) t s
      have hlim_int : Tendsto (fun s ↦ ∫ r in s..t, (X r)⁻¹) (𝓝[<] t) (𝓝 0) := by
        have h0 : (∫ r in t..t, (X r)⁻¹) = 0 := intervalIntegral.integral_same
        rw [← h0]
        exact (hcont_int.continuousWithinAt ht_mem).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ nhdsWithin_le_nhds
            (Filter.mem_of_superset (Ioo_mem_nhdsLT (htau₁_lt ht))
              fun s hs ↦ ⟨hs.1.le, hs.2.le.trans htau₂_gt.le⟩))
      have hlim_L : Tendsto (fun s ↦ L t - L s) (𝓝[<] t) (𝓝 0) := by
        refine hlim_int.congr' ?_
        filter_upwards [Ioo_mem_nhdsLT (htau₁_lt ht)] with s hs
        exact (hint_nbhd s ⟨hs.1.le, hs.2.le.trans htau₂_gt.le⟩ t ht_mem).symm
      simpa using (tendsto_const_nhds (x := L t)).sub hlim_L
  intro t (ht : 0 ≤ t)
  rcases ht.eq_or_lt with rfl | ht_pos
  · rw [ContinuousWithinAt, ← insert_Ioi, nhdsWithin_insert]
    exact tendsto_sup.2 ⟨tendsto_pure_nhds L 0, hright 0 le_rfl⟩
  · have hcont_at : ContinuousAt L t :=
      continuousAt_iff_continuous_left'_right'.mpr ⟨hleft t ht_pos, hright t ht_pos.le⟩
    exact hcont_at.continuousWithinAt

/-- **Everywhere sample-path continuity of `X^H` on `[0, ∞)`** (Theorem 2.5(2)): whenever `B^H` is
continuous on `[0, ∞)`, `B^H(0) = 0`, and `B^H` is locally Hölder continuous on every `[0, T]`,
the rough Bessel process `X^H` has continuous sample paths on `[0, ∞)`. -/
theorem continuousOn_roughBessel_Ici {Ω : Type*} {x0 a sigma : ℝ}
    (hx0 : 0 < x0) (ha : 0 < a) (hsigma : 0 ≤ sigma) {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hB : Continuous (fun s : ℝ ↦ B s.toNNReal ω)) (hB0 : B 0 ω = 0)
    (hHold : ∀ T : ℝ, 0 < T → ∃ lam : ℝ, 0 < lam ∧ ∃ Lambda : ℝ, 0 ≤ Lambda ∧
      ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, |B t.toNNReal ω - B s.toNNReal ω| ≤ Lambda * |t - s| ^ lam) :
    ContinuousOn (fun t : ℝ ↦ roughBessel x0 a sigma B t ω) (Ici 0) := by
  have hL := continuousOn_roughBesselLocalTime_Ici hx0 ha hsigma hB hB0 hHold
  have heq : EqOn (fun t : ℝ ↦ roughBessel x0 a sigma B t ω)
      (fun t : ℝ ↦ x0 + a * roughBesselLocalTime x0 a sigma B t ω + sigma * B t.toNNReal ω)
      (Ici 0) := fun t _ ↦ roughBessel_eq_add_localTime x0 ha.ne' sigma B t ω
  exact ((continuousOn_const.add (continuousOn_const.mul hL)).add
    (continuousOn_const.mul hB.continuousOn)).congr heq

/-- **Almost-sure path continuity of `L^H` on `[0, ∞)`** (Theorem 2.5(2)) when driven by a
fractional Brownian motion `B^H` with Hurst parameter `0 < H`. -/
theorem ae_continuousOn_roughBesselLocalTime
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {H x0 a sigma : ℝ} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFractionalBrownianMotion H B P) (hH₀ : 0 < H)
    (hx0 : 0 < x0) (ha : 0 < a) (hsigma : 0 ≤ sigma) :
    ∀ᵐ ω ∂P, ContinuousOn (fun t : ℝ ↦ roughBesselLocalTime x0 a sigma B t ω) (Ici 0) := by
  have hHold_all : ∀ᵐ ω ∂P, ∀ n : ℕ, ∃ Lambda : ℝ, 0 ≤ Lambda ∧
      ∀ s ∈ Icc 0 ((n + 1 : ℕ) : ℝ), ∀ t ∈ Icc 0 ((n + 1 : ℕ) : ℝ),
        |B t.toNNReal ω - B s.toNNReal ω| ≤ Lambda * |t - s| ^ (H / 2) := by
    refine ae_all_iff.mpr fun n ↦ ?_
    filter_upwards [ae_holder_bound_of_isFractionalBrownianMotion (T := ((n + 1 : ℕ) : ℝ))
      hB hH₀ (by positivity) (half_pos hH₀) (half_lt_self hH₀)] with ω hbound
    exact ⟨fbmHolderConst B ((n + 1 : ℕ) : ℝ) (H / 2) ω,
      fbmHolderConst_nonneg B (by positivity) (half_pos hH₀) ω,
      fun s hs t ht ↦ hbound t ht s hs⟩
  filter_upwards [hB.ae_continuous, hB.eval_zero_ae_eq_zero hH₀, hHold_all]
    with ω hB_cont hB0 hHold_n
  refine continuousOn_roughBesselLocalTime_Ici hx0 ha hsigma
    (hB_cont.comp continuous_real_toNNReal) hB0 fun T hT ↦ ?_
  let n : ℕ := Nat.floor T
  have hTn_gt : T < ((n + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one T
  obtain ⟨Lambda, hLambda, hbound⟩ := hHold_n n
  exact ⟨H / 2, half_pos hH₀, Lambda, hLambda, fun s hs t ht ↦
    hbound s ⟨hs.1, hs.2.trans hTn_gt.le⟩ t ⟨ht.1, ht.2.trans hTn_gt.le⟩⟩

/-- **Almost-sure path continuity of `X^H` on `[0, ∞)`** (Theorem 2.5(2)) when driven by a
fractional Brownian motion `B^H` with Hurst parameter `0 < H`. -/
theorem ae_continuousOn_roughBessel
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {H x0 a sigma : ℝ} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFractionalBrownianMotion H B P) (hH₀ : 0 < H)
    (hx0 : 0 < x0) (ha : 0 < a) (hsigma : 0 ≤ sigma) :
    ∀ᵐ ω ∂P, ContinuousOn (fun t : ℝ ↦ roughBessel x0 a sigma B t ω) (Ici 0) := by
  filter_upwards [hB.ae_continuous, hB.eval_zero_ae_eq_zero hH₀,
    ae_continuousOn_roughBesselLocalTime hB hH₀ hx0 ha hsigma] with ω hB_cont hB0 hL_cont
  have heq : EqOn (fun t : ℝ ↦ roughBessel x0 a sigma B t ω)
      (fun t : ℝ ↦ x0 + a * roughBesselLocalTime x0 a sigma B t ω + sigma * B t.toNNReal ω)
      (Ici 0) := fun t _ ↦ roughBessel_eq_add_localTime x0 ha.ne' sigma B t ω
  exact ((continuousOn_const.add (continuousOn_const.mul hL_cont)).add
    (continuousOn_const.mul (hB_cont.comp continuous_real_toNNReal).continuousOn)).congr heq

/-! ### Section 2 (Corollary 2.2): Uniform convergence `X^H_ε → X^H` on `[0, T]` via Dini -/

/-- **Pathwise uniform convergence of pre-limit approximations** (Corollary 2.2, Dini's theorem):
for any `T > 0`, if `B^H` is continuous with `B^H(0) = 0` and `X^H` is continuous on `[0, T]`, then
`sup_{t ∈ [0, T]} |X^H(t) - X^H_ε(t)| → 0` as `ε → 0⁺`. -/
theorem tendsto_sup_abs_roughBessel_sub_preLimit {Ω : Type*} {x0 a sigma T : ℝ}
    (hx0 : 0 < x0) (ha : 0 < a) (hsigma : 0 ≤ sigma) (hT : 0 < T)
    {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hB : Continuous (fun s : ℝ ↦ B s.toNNReal ω)) (hB0 : B 0 ω = 0)
    (hX_cont : ContinuousOn (fun t : ℝ ↦ roughBessel x0 a sigma B t ω) (Icc 0 T)) :
    Tendsto (fun eps : ℝ ↦
        sSup ((fun t : ℝ ↦ |roughBessel x0 a sigma B t ω -
          roughBesselPreLimit x0 a sigma B eps t ω|) '' Icc 0 T))
      (𝓝[>] 0) (𝓝 0) := by
  let d : ℝ → ℝ → ℝ := fun eps t ↦
    roughBessel x0 a sigma B t ω - roughBesselPreLimit x0 a sigma B eps t ω
  have hd_nonneg {eps : ℝ} (heps : 0 < eps) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ d eps t :=
    sub_nonneg.mpr (roughBesselPreLimit_le_roughBessel hx0 ha hsigma heps hB hB0 ht)
  have hd_cont {eps : ℝ} : ContinuousOn (d eps) (Icc 0 T) :=
    hX_cont.sub (continuous_roughBesselPreLimit x0 a sigma B eps hB).continuousOn
  have hne : (Icc (0 : ℝ) T).Nonempty := ⟨0, ⟨le_rfl, hT.le⟩⟩
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro eta heta
  have hex_eps (t : Icc (0 : ℝ) T) : ∃ eps_t > 0, ∃ V : Set ℝ, IsOpen V ∧ (t : ℝ) ∈ V ∧
      ∀ s ∈ Icc (0 : ℝ) T ∩ V, d eps_t s < eta / 2 := by
    have hlim_t : Tendsto (fun eps ↦ d eps t) (𝓝[>] 0) (𝓝 0) := by
      have h1 := (tendsto_const_nhds (x := roughBessel x0 a sigma B t ω)).sub
        (tendsto_roughBesselPreLimit_nhdsGT hx0 ha hsigma hB hB0 t.2.1)
      rw [sub_self] at h1; exact h1
    obtain ⟨eps_t, hdt, heps_t⟩ :=
      ((hlim_t.eventually (Iio_mem_nhds (by positivity : 0 < eta / 4))).and
        self_mem_nhdsWithin).exists
    obtain ⟨delta_t, hdelta_t, hcont_t⟩ := Metric.continuousWithinAt_iff.mp
      ((hd_cont (eps := eps_t)).continuousWithinAt t.2) (eta / 4) (by positivity)
    refine ⟨eps_t, heps_t, Metric.ball (t : ℝ) delta_t, Metric.isOpen_ball,
      Metric.mem_ball_self hdelta_t, fun s hs ↦ ?_⟩
    have h1 := hcont_t hs.1 hs.2
    rw [Real.dist_eq, abs_lt] at h1
    linarith [h1.2]
  choose eps_t heps_t V hV_open htV hV_bound using hex_eps
  obtain ⟨F, hF⟩ := isCompact_Icc.elim_finite_subcover V hV_open fun t ht ↦
    mem_iUnion.mpr ⟨⟨t, ht⟩, htV ⟨t, ht⟩⟩
  have hF_ne : F.Nonempty := by
    by_contra hF_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hF_empty
    have h0 := hF ⟨le_rfl, hT.le⟩
    simp [hF_empty] at h0
  let eps_min : ℝ := F.inf' hF_ne eps_t
  have heps_min : 0 < eps_min := (Finset.lt_inf'_iff hF_ne).mpr fun i _ ↦ heps_t i
  refine ⟨eps_min, heps_min, fun {eps} heps_pos heps_dist ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at heps_dist
  have heps_lt : eps < eps_min := by
    rw [abs_of_pos heps_pos] at heps_dist; exact heps_dist
  have himg_eq : (fun t : ℝ ↦ |roughBessel x0 a sigma B t ω -
      roughBesselPreLimit x0 a sigma B eps t ω|) '' Icc 0 T = d eps '' Icc 0 T := by
    ext y; constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, ht, (abs_of_nonneg (hd_nonneg heps_pos ht.1)).symm⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, ht, abs_of_nonneg (hd_nonneg heps_pos ht.1)⟩
  rw [himg_eq]
  obtain ⟨s_max, hs_max, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hd_cont
  have hsup_eq : sSup (d eps '' Icc 0 T) = d eps s_max := by
    refine le_antisymm (csSup_le (hne.image _) ?_)
      (le_csSup (isCompact_Icc.bddAbove_image hd_cont) ⟨s_max, hs_max, rfl⟩)
    rintro _ ⟨s, hs, rfl⟩; exact hmax hs
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hsup_eq ▸ hd_nonneg heps_pos hs_max.1), hsup_eq]
  have hs_cov := hF hs_max
  simp only [mem_iUnion] at hs_cov
  obtain ⟨i, hiF, hsi⟩ := hs_cov
  have heps_le_i : eps ≤ eps_t i := heps_lt.le.trans (Finset.inf'_le eps_t hiF)
  have hmono_eps : d eps s_max ≤ d (eps_t i) s_max := by
    dsimp only [d]
    rcases heps_le_i.eq_or_lt with rfl | hlt_i
    · exact le_rfl
    · linarith [roughBesselPreLimit_antitone_eps (x0 := x0) (sigma := sigma)
        ha heps_pos hlt_i hB hs_max.1]
  linarith [hV_bound i s_max ⟨hs_max, hsi⟩]

/-- **Almost-sure uniform convergence of `X^H_ε` to `X^H` on `[0, T]`** (Corollary 2.2) when driven
by a fractional Brownian motion `B^H` with Hurst parameter `0 < H`. -/
theorem ae_tendsto_sup_abs_roughBessel_sub_preLimit
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {H x0 a sigma T : ℝ} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFractionalBrownianMotion H B P) (hH₀ : 0 < H)
    (hx0 : 0 < x0) (ha : 0 < a) (hsigma : 0 ≤ sigma) (hT : 0 < T) :
    ∀ᵐ ω ∂P, Tendsto (fun eps : ℝ ↦
        sSup ((fun t : ℝ ↦ |roughBessel x0 a sigma B t ω -
          roughBesselPreLimit x0 a sigma B eps t ω|) '' Icc 0 T))
      (𝓝[>] 0) (𝓝 0) := by
  filter_upwards [hB.ae_continuous, hB.eval_zero_ae_eq_zero hH₀,
    ae_continuousOn_roughBessel hB hH₀ hx0 ha hsigma] with ω hB_cont hB0 hX_cont
  exact tendsto_sup_abs_roughBessel_sub_preLimit hx0 ha hsigma hT
    (hB_cont.comp continuous_real_toNNReal) hB0 (hX_cont.mono Icc_subset_Ici_self)

/-! ### Section 2 (Proposition 2.4(1) & Corollary 2.1): Long-time strict positivity -/

/-- **Lower `T^{1/2}` growth of the local time `L^H(T)`** under sub-diffusive path growth
`|B^H(s)| ≤ ξ T^γ` (`0 < γ < 1/2`): for all sufficiently large `T`,
`L^H(T) ≥ (2 √a)⁻¹ T^{1/2}`. -/
theorem roughBesselLocalTime_ge_sqrt_of_rpow_bound {Ω : Type*} {x0 a sigma gamma xi : ℝ}
    (hx0 : 0 < x0) (ha : 0 < a) (hsigma : 0 ≤ sigma) (hgamma : gamma < 1 / 2)
    {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hB : Continuous (fun s : ℝ ↦ B s.toNNReal ω)) (hB0 : B 0 ω = 0)
    (hB_env : ∃ tau0 : ℝ, 0 < tau0 ∧ ∀ T : ℝ, tau0 < T → ∀ s ∈ Icc 0 T,
      |B s.toNNReal ω| ≤ xi * T ^ gamma) :
    ∃ tau : ℝ, 0 < tau ∧ ∀ T : ℝ, tau ≤ T →
      (2 * Real.sqrt a)⁻¹ * T ^ ((1 / 2 : ℝ)) ≤ roughBesselLocalTime x0 a sigma B T ω := by
  obtain ⟨tau0, htau0, hB_bound⟩ := hB_env
  let c : ℝ := (2 * Real.sqrt a)⁻¹
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hca_sq : 4 * c ^ 2 * a = 1 := by
    dsimp only [c]; rw [inv_pow, mul_pow, Real.sq_sqrt ha.le]; field_simp [ha.ne']; norm_num
  have hlim1 : Tendsto (fun T : ℝ ↦ x0 / T ^ ((1 / 2 : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num))
  have hlim2 : Tendsto (fun T : ℝ ↦ (sigma * max xi 0) * T ^ (gamma - 1 / 2)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      (tendsto_rpow_neg_atTop (show 0 < -(gamma - 1 / 2) by linarith))
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (hlim1.eventually (Iio_mem_nhds (mul_pos hc_pos ha)))
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp (hlim2.eventually (Iio_mem_nhds (mul_pos hc_pos ha)))
  let tau : ℝ := max (max (tau0 + 1) 1) (max T₁ T₂)
  have htau_pos : 0 < tau := by positivity
  refine ⟨tau, htau_pos, fun T hT ↦ ?_⟩
  have hT_gt_tau0 : tau0 < T := by
    have : tau0 + 1 ≤ tau := (le_max_left _ _).trans (le_max_left _ _)
    linarith
  have hT_ge1 : 1 ≤ T := (le_max_right _ _).trans ((le_max_left _ _).trans hT)
  have hT_pos : 0 < T := zero_lt_one.trans_le hT_ge1
  have hT1_le : T₁ ≤ T := (le_max_left _ _).trans ((le_max_right _ _).trans hT)
  have hT2_le : T₂ ≤ T := (le_max_right _ _).trans ((le_max_right _ _).trans hT)
  let L : ℝ := roughBesselLocalTime x0 a sigma B T ω
  have hL_nn : 0 ≤ L := roughBesselLocalTime_nonneg hx0 ha hsigma hB hB0 hT_pos.le
  let M : ℝ := x0 + a * L + sigma * max xi 0 * T ^ gamma
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  have hX_le_M : ∀ s ∈ Icc 0 T, roughBessel x0 a sigma B s ω ≤ M := by
    intro s hs
    rw [roughBessel_eq_add_localTime x0 ha.ne' sigma B s ω]
    have hLs : roughBesselLocalTime x0 a sigma B s ω ≤ L :=
      roughBesselLocalTime_mono hx0 ha hsigma hB hB0 hs.1 hs.2
    have hBs : |B s.toNNReal ω| ≤ max xi 0 * T ^ gamma :=
      (hB_bound T hT_gt_tau0 s hs).trans
        (mul_le_mul_of_nonneg_right (le_max_left xi 0) (by positivity))
    have hBs' : sigma * B s.toNNReal ω ≤ sigma * max xi 0 * T ^ gamma := by
      have := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hBs) hsigma
      linarith
    dsimp only [M]; nlinarith
  have hT_le_LM : T ≤ L * M := by
    have h_ae : (fun _ : ℝ ↦ (1 / M)) ≤ᵐ[volume.restrict (Ioc 0 T)]
        (fun s : ℝ ↦ 1 / roughBessel x0 a sigma B s ω) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_roughBessel_pos hx0 ha hsigma hB hB0 hT_pos.le] with s hs hs_pos
      exact one_div_le_one_div_of_le hs_pos (hX_le_M s ⟨hs.1.le, hs.2⟩)
    have hint1' : IntegrableOn (fun _ : ℝ ↦ (1 / M)) (Ioc 0 T) volume :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    have hint2 := intervalIntegrable_inv_roughBessel hx0 ha hsigma hB hB0 hT_pos.le
    have hint2' : IntegrableOn (fun s ↦ 1 / roughBessel x0 a sigma B s ω) (Ioc 0 T) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT_pos.le).mp hint2
    have h_int_le : T / M ≤ ∫ s in (0 : ℝ)..T, 1 / roughBessel x0 a sigma B s ω := by
      rw [intervalIntegral.integral_of_le hT_pos.le,
        show T / M = ∫ _ in Ioc (0 : ℝ) T, (1 / M) by
          rw [setIntegral_const, Real.volume_real_Ioc_of_le hT_pos.le, sub_zero, smul_eq_mul,
            mul_one_div]]
      exact MeasureTheory.integral_mono_ae hint1' hint2' h_ae
    have h_fatou : ∫ s in (0 : ℝ)..T, 1 / roughBessel x0 a sigma B s ω ≤ L := by
      rw [intervalIntegral.integral_of_le hT_pos.le]
      have h_nn : 0 ≤ᵐ[volume.restrict (Ioc 0 T)]
          (fun s ↦ 1 / roughBessel x0 a sigma B s ω) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact one_div_nonneg.mpr (roughBessel_nonneg hx0 ha hsigma hB hB0 hs.1.le)
      have h_ofReal := ofReal_integral_eq_lintegral_ofReal hint2' h_nn
      exact (ENNReal.ofReal_le_ofReal_iff hL_nn).mp
        (h_ofReal.trans_le (lintegral_inv_roughBessel_le_localTime hx0 ha hsigma hB hB0 hT_pos.le))
    have h_div_le : T / M ≤ L := h_int_le.trans h_fatou
    exact (div_le_iff₀ hM_pos).mp h_div_le
  by_contra hlt
  have hL_lt : L < c * T ^ ((1 / 2 : ℝ)) := lt_of_not_ge hlt
  have hT_half_pos : 0 < T ^ ((1 / 2 : ℝ)) := Real.rpow_pos_of_pos hT_pos _
  have h1 : x0 < c * a * T ^ ((1 / 2 : ℝ)) := by
    have h := hT₁ T hT1_le
    rw [div_lt_iff₀ hT_half_pos] at h
    linarith
  have h2 : a * L < c * a * T ^ ((1 / 2 : ℝ)) := by
    have := mul_lt_mul_of_pos_left hL_lt ha
    linarith
  have h3 : sigma * max xi 0 * T ^ gamma < c * a * T ^ ((1 / 2 : ℝ)) := by
    have h := hT₂ T hT2_le
    have hpow : T ^ gamma = T ^ (gamma - 1 / 2) * T ^ ((1 / 2 : ℝ)) := by
      rw [← Real.rpow_add hT_pos]
      congr 1; ring
    rw [hpow, ← mul_assoc]
    have := mul_lt_mul_of_pos_right h hT_half_pos
    linarith
  have hM_lt : M < 3 * c * a * T ^ ((1 / 2 : ℝ)) := by
    dsimp only [M]; linarith
  have hLM_lt : L * M < T := by
    have h_prod : L * M < (c * T ^ ((1 / 2 : ℝ))) * (3 * c * a * T ^ ((1 / 2 : ℝ))) :=
      mul_lt_mul'' hL_lt hM_lt hL_nn hM_pos.le
    have h_eq : (c * T ^ ((1 / 2 : ℝ))) * (3 * c * a * T ^ ((1 / 2 : ℝ))) = (3 / 4 : ℝ) * T := by
      have hTT : T ^ ((1 / 2 : ℝ)) * T ^ ((1 / 2 : ℝ)) = T := by
        rw [← Real.rpow_add hT_pos, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
      calc (c * T ^ ((1 / 2 : ℝ))) * (3 * c * a * T ^ ((1 / 2 : ℝ)))
          = (3 / 4 : ℝ) * (4 * c ^ 2 * a) * (T ^ ((1 / 2 : ℝ)) * T ^ ((1 / 2 : ℝ))) := by ring
        _ = (3 / 4 : ℝ) * 1 * T := by rw [hca_sq, hTT]
        _ = (3 / 4 : ℝ) * T := by ring
    linarith
  linarith

/-- **Long-time strict positivity of `X^H`** (Proposition 2.4(1)): when driven by a fractional
Brownian motion `B^H` with Hurst index `0 < H < 1/2`, almost surely there exists `τ > 0` such that
`X^H(t) > 0` for all `t ≥ τ`. -/
theorem ae_eventually_roughBessel_pos
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {H x0 a sigma : ℝ} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFractionalBrownianMotion H B P) (hH₀ : 0 < H) (hH_half : H < 1 / 2)
    (hx0 : 0 < x0) (ha : 0 < a) (hsigma : 0 ≤ sigma) :
    ∀ᵐ ω ∂P, ∃ tau : ℝ, 0 < tau ∧ ∀ t : ℝ, tau ≤ t → 0 < roughBessel x0 a sigma B t ω := by
  let delta : ℝ := (1 / 2 - H) / 2
  have hdelta_pos : 0 < delta := by dsimp only [delta]; linarith
  let gamma : ℝ := H + delta
  have hgamma_lt : gamma < 1 / 2 := by dsimp only [gamma, delta]; linarith
  filter_upwards [hB.ae_continuous, hB.eval_zero_ae_eq_zero hH₀,
    ae_eventually_sup_abs_le_rpow hB hH₀ hdelta_pos] with ω hB_cont hB0 hB_env
  obtain ⟨tau0, htau0, xi, hxi, hB_bound⟩ := hB_env
  have hB_cont' : Continuous (fun s : ℝ ↦ B s.toNNReal ω) := hB_cont.comp continuous_real_toNNReal
  obtain ⟨tau1, htau1, hL_ge⟩ := roughBesselLocalTime_ge_sqrt_of_rpow_bound
    hx0 ha hsigma hgamma_lt hB_cont' hB0 ⟨tau0, htau0, hB_bound⟩
  let c : ℝ := a * (2 * Real.sqrt a)⁻¹
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hlim : Tendsto (fun t : ℝ ↦ (sigma * xi) * t ^ (gamma - 1 / 2)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      (tendsto_rpow_neg_atTop (show 0 < -(gamma - 1 / 2) by linarith))
  obtain ⟨tau2, htau2⟩ := eventually_atTop.mp (hlim.eventually (Iio_mem_nhds hc_pos))
  let tau : ℝ := max (max (tau0 + 1) tau1) (max tau2 1)
  refine ⟨tau, by positivity, fun t ht ↦ ?_⟩
  have ht_gt_tau0 : tau0 < t := by
    have : tau0 + 1 ≤ tau := (le_max_left _ _).trans (le_max_left _ _)
    linarith
  have ht_ge_tau1 : tau1 ≤ t := (le_max_right _ _).trans ((le_max_left _ _).trans ht)
  have ht_ge_tau2 : tau2 ≤ t := (le_max_left _ _).trans ((le_max_right _ _).trans ht)
  have ht_ge1 : 1 ≤ t := (le_max_right _ _).trans ((le_max_right _ _).trans ht)
  have ht_pos : 0 < t := zero_lt_one.trans_le ht_ge1
  have ht_half_pos : 0 < t ^ ((1 / 2 : ℝ)) := Real.rpow_pos_of_pos ht_pos _
  rw [roughBessel_eq_add_localTime x0 ha.ne' sigma B t ω]
  have haL : c * t ^ ((1 / 2 : ℝ)) ≤ a * roughBesselLocalTime x0 a sigma B t ω := by
    dsimp only [c]; rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hL_ge t ht_ge_tau1) ha.le
  have hBt : -((sigma * xi) * t ^ gamma) ≤ sigma * B t.toNNReal ω := by
    have h1 := hB_bound t ht_gt_tau0 t ⟨ht_pos.le, le_rfl⟩
    have h2 : -|B t.toNNReal ω| ≤ B t.toNNReal ω := neg_abs_le _
    have h3 : -(xi * t ^ gamma) ≤ B t.toNNReal ω := by linarith
    have h4 := mul_le_mul_of_nonneg_left h3 hsigma
    linarith
  have h_dom : (sigma * xi) * t ^ gamma < c * t ^ ((1 / 2 : ℝ)) := by
    have h := htau2 t ht_ge_tau2
    have hpow : t ^ gamma = t ^ (gamma - 1 / 2) * t ^ ((1 / 2 : ℝ)) := by
      rw [← Real.rpow_add ht_pos]; congr 1; ring
    rw [hpow, ← mul_assoc]
    exact mul_lt_mul_of_pos_right h ht_half_pos
  linarith

/-- **Eventual constancy of `R^H` and exact Bessel representation** (Corollary 2.1): when
`0 < H < 1/2`, almost surely there exists `τ > 0` such that for all `t₂ > t₁ ≥ τ`,
`R^H(t₁) = R^H(t₂)` and `L^H(t₂) - L^H(t₁) = ∫_{t₁}^{t₂} (X^H(s))⁻¹ ds`. -/
theorem ae_eventually_roughBesselRemainder_const
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {H x0 a sigma : ℝ} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFractionalBrownianMotion H B P) (hH₀ : 0 < H) (hH_half : H < 1 / 2)
    (hx0 : 0 < x0) (ha : 0 < a) (hsigma : 0 ≤ sigma) :
    ∀ᵐ ω ∂P, ∃ tau : ℝ, 0 < tau ∧ ∀ t₁ t₂ : ℝ, tau ≤ t₁ → t₁ < t₂ →
      roughBesselRemainder x0 a sigma B t₁ ω = roughBesselRemainder x0 a sigma B t₂ ω ∧
      roughBesselLocalTime x0 a sigma B t₂ ω - roughBesselLocalTime x0 a sigma B t₁ ω =
        ∫ s in t₁..t₂, 1 / roughBessel x0 a sigma B s ω := by
  filter_upwards [hB.ae_continuous, hB.eval_zero_ae_eq_zero hH₀,
    ae_eventually_roughBessel_pos hB hH₀ hH_half hx0 ha hsigma] with ω hB_cont hB0 ⟨tau, htau, hpos⟩
  have hB_cont' : Continuous (fun s : ℝ ↦ B s.toNNReal ω) := hB_cont.comp continuous_real_toNNReal
  let R : ℝ → ℝ := fun t ↦ roughBesselRemainder x0 a sigma B t ω
  let L : ℝ → ℝ := fun t ↦ roughBesselLocalTime x0 a sigma B t ω
  let X : ℝ → ℝ := fun t ↦ roughBessel x0 a sigma B t ω
  refine ⟨tau, htau, fun t₁ t₂ ht₁ ht₁₂ ↦ ?_⟩
  have hR_eq : R t₂ = R t₁ := by
    let S : Set ℝ := {s ∈ Icc t₁ t₂ | R s = R t₁}
    have ht₁_mem : t₁ ∈ S := ⟨⟨le_rfl, ht₁₂.le⟩, rfl⟩
    have hS_ne : S.Nonempty := ⟨t₁, ht₁_mem⟩
    have hS_bdd : BddAbove S := ⟨t₂, fun _ hs ↦ hs.1.2⟩
    let s_star : ℝ := sSup S
    have hs_star_ge : t₁ ≤ s_star := le_csSup hS_bdd ht₁_mem
    have hs_star_le : s_star ≤ t₂ := csSup_le hS_ne fun _ hs ↦ hs.1.2
    have hs_star_pos : 0 < s_star := htau.trans_le (ht₁.trans hs_star_ge)
    obtain ⟨u, v, _, _, hv_gt, hu_lt, _, _, hR_nbhd⟩ :=
      roughBesselRemainder_eq_on_nbhd hx0 ha hsigma hB_cont' hB0 hs_star_pos.le
        (hpos s_star (ht₁.trans hs_star_ge))
    have hu_lt_star : u < s_star := hu_lt hs_star_pos
    obtain ⟨s₀, hs₀_mem, hu_lt_s₀⟩ := exists_lt_of_lt_csSup hS_ne hu_lt_star
    have hs₀_le_star : s₀ ≤ s_star := le_csSup hS_bdd hs₀_mem
    have hs_star_R : R s_star = R t₁ := by
      have hdiff := hR_nbhd s₀ ⟨hu_lt_s₀.le, hs₀_le_star.trans hv_gt.le⟩
        s_star ⟨hu_lt_star.le, hv_gt.le⟩
      linarith [hs₀_mem.2]
    have hs_star_eq : s_star = t₂ := by
      refine le_antisymm hs_star_le ?_
      by_contra hlt_t₂
      have hstar_lt : s_star < t₂ := lt_of_not_ge hlt_t₂
      let s₁ : ℝ := min t₂ ((s_star + v) / 2)
      have hs₁_gt : s_star < s₁ := lt_min hstar_lt (by linarith)
      have hs₁_le_t₂ : s₁ ≤ t₂ := min_le_left _ _
      have hs₁_le_v : s₁ ≤ v := (min_le_right _ _).trans (by linarith)
      have hs₁_R : R s₁ = R t₁ := by
        have hdiff := hR_nbhd s_star ⟨hu_lt_star.le, hv_gt.le⟩
          s₁ ⟨hu_lt_star.le.trans hs₁_gt.le, hs₁_le_v⟩
        linarith
      have hs₁_mem : s₁ ∈ S := ⟨⟨hs_star_ge.trans hs₁_gt.le, hs₁_le_t₂⟩, hs₁_R⟩
      exact not_lt_of_ge (le_csSup hS_bdd hs₁_mem) hs₁_gt
    rwa [← hs_star_eq]
  refine ⟨hR_eq.symm, ?_⟩
  have ht₁_nn : 0 ≤ t₁ := htau.le.trans ht₁
  have ht₂_nn : 0 ≤ t₂ := ht₁_nn.trans ht₁₂.le
  have hint1 := intervalIntegrable_inv_roughBessel hx0 ha hsigma hB_cont' hB0 ht₁_nn
  have hint2 := intervalIntegrable_inv_roughBessel hx0 ha hsigma hB_cont' hB0 ht₂_nn
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint1 (hint1.symm.trans hint2)
  have hR1 : R t₁ = L t₁ - ∫ s in (0 : ℝ)..t₁, 1 / X s := by
    simp [R, L, X, roughBesselRemainder_def]
  have hR2 : R t₂ = L t₂ - ∫ s in (0 : ℝ)..t₂, 1 / X s := by
    simp [R, L, X, roughBesselRemainder_def]
  change L t₂ - L t₁ = ∫ s in t₁..t₂, 1 / X s
  linarith

end Papers.arxiv_2305_15205
