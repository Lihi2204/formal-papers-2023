module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Remco van der Hofstad, Bas Lodewijks,
   "Long-range first-passage percolation on the torus", arXiv:2311.16088,
   https://arxiv.org/abs/2311.16088. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_16088.UpperBounds

/-!
# Long-Range First-Passage Percolation on the Torus: Asymptotic Upper Bounds

This module builds on `Papers.«arxiv-2311.16088».UpperBounds` to formalize in Lean with standard
Lean axioms the asymptotic upper bounds for the diameter, flooding time, and typical distances
(Sections 2.3–2.4 and Theorem `thrm:fpp` upper bounds) from Remco van der Hofstad and Bas
Lodewijks, *Long-range first-passage percolation on the torus*, `arXiv:2311.16088`:

1. **Asymptotic volume, scaling, and bridge-Chernoff helpers**: elementary scaling asymptotics for
   `(m ^ d : ℝ)`, parameter asymptotics for `a_m = ⌈c₁ n^{1/2}⌉`, and the bridge and Chernoff
   exponents entering `prob_transmissionTime_ge_le_of_parameters`.
2. **Uniform polynomial-tail large-deviation bound**: `tendsto_mul_prob_transmissionTime_ge_le`,
   showing that `n^{k_mult} * P(X_{u,v} ≥ (k_mult + 1 + ε) R_n^{-1} log n)` is uniformly bounded
   over all distinct `u ≠ v` by a deterministic sequence converging to `0`.
3. **Asymptotic upper bounds on diameter, flooding time, and typical distances**:
   `tendsto_prob_fppDiameter_ge_three_add`, `tendsto_prob_floodingTime_ge_two_add`,
   `tendsto_prob_transmissionTime_ge_one_add`, and
   `tendsto_prob_random_transmissionTime_ge_one_add`.

## Main declarations

* `Papers.«arxiv-2311.16088».tendsto_mul_prob_transmissionTime_ge_le`
* `Papers.«arxiv-2311.16088».tendsto_prob_fppDiameter_ge_three_add`
* `Papers.«arxiv-2311.16088».tendsto_prob_floodingTime_ge_two_add`
* `Papers.«arxiv-2311.16088».tendsto_prob_transmissionTime_ge_one_add`
* `Papers.«arxiv-2311.16088».tendsto_prob_random_transmissionTime_ge_one_add`

## Source correspondence

* Section 2.3 (`sec-LD-diameter`, `eq:nsquarebound`, `eq:bridge`):
  `tendsto_mul_prob_transmissionTime_ge_le` (with `k_mult = 2`) and
  `tendsto_prob_fppDiameter_ge_three_add`.
* Section 2.4 (`sec-LD-upper-bounds-typical-flooding`):
  `tendsto_prob_floodingTime_ge_two_add`, `tendsto_prob_transmissionTime_ge_one_add`, and
  `tendsto_prob_random_transmissionTime_ge_one_add`.
* Theorem `thrm:fpp` (`typical`, `flooding`, `diameter`, upper bounds):
  `tendsto_prob_random_transmissionTime_ge_one_add`, `tendsto_prob_floodingTime_ge_two_add`, and
  `tendsto_prob_fppDiameter_ge_three_add`.
-/

public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2311_16088

/-! ### 1. Asymptotic Volume and Parameter Helpers -/

private lemma one_le_dim_of_lt {d : ℕ} {α : ℝ} (hα₀ : 0 ≤ α) (hαd : α < (d : ℝ)) : 1 ≤ d := by
  have hd_pos : (0 : ℝ) < d := lt_of_le_of_lt hα₀ hαd
  exact_mod_cast (Nat.one_le_iff_ne_zero.mpr fun h ↦ by simp [h] at hd_pos)

private lemma two_le_torusVol {d m : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m) :
    (2 : ℝ) ≤ ((m ^ d : ℕ) : ℝ) := by
  exact_mod_cast le_trans hm (Nat.le_self_pow (by omega : d ≠ 0) m)

private lemma torusVol_pos {d m : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m) :
    (0 : ℝ) < ((m ^ d : ℕ) : ℝ) := by linarith [two_le_torusVol hd hm]

private lemma log_torusVol_pos {d m : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m) :
    0 < Real.log ((m ^ d : ℕ) : ℝ) :=
  Real.log_pos (by linarith [two_le_torusVol hd hm])

private lemma tendsto_torusVol_atTop {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun m : ℕ ↦ ((m ^ d : ℕ) : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop (by omega : d ≠ 0))

private lemma tendsto_log_torusVol_atTop {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun m : ℕ ↦ Real.log ((m ^ d : ℕ) : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_torusVol_atTop hd)

private lemma tendsto_torusVol_rpow_neg_nhds_zero {d : ℕ} (hd : 1 ≤ d) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun m : ℕ ↦ (((m ^ d : ℕ) : ℝ)) ^ (-η)) atTop (𝓝 0) := by
  have hbot : Tendsto (fun m : ℕ ↦ -(η * Real.log ((m ^ d : ℕ) : ℝ))) atTop atBot :=
    tendsto_neg_atTop_atBot.comp ((tendsto_log_torusVol_atTop hd).const_mul_atTop' hη)
  refine (Real.tendsto_exp_atBot.comp hbot).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with m hm2
  dsimp only [Function.comp_apply]
  rw [Real.rpow_def_of_pos (torusVol_pos hd hm2)]; congr 1; ring

private lemma measureReal_comp_eq_edgeSpace {d m : ℕ} [NeZero m] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {E : TorusEdge d m → Ω → ℝ}
    (hE : IsIidRateOneExp P E) {A : Set (TorusEdge d m → ℝ)} (hA : MeasurableSet A) :
    P.real {ω | (fun e ↦ E e ω) ∈ A} = (edgeSpaceMeasure d m).real A := by
  have hlaw := hE.hasLaw_edgeSpaceMeasure
  rw [← hlaw.map_eq, measureReal_def, measureReal_def,
    Measure.map_apply_of_aemeasurable hlaw.aemeasurable hA]
  rfl

private lemma ceil_sqrt_scale_le {c₁ n : ℝ} (hc₁ : 1 ≤ c₁) (hn : 2 ≤ n) :
    let a : ℕ := Nat.ceil (c₁ * n ^ (1 / 2 : ℝ))
    1 ≤ a ∧ (a : ℝ) ≤ (c₁ + 1) * n ^ (1 / 2 : ℝ) ∧
      ((2 * a + 1 : ℕ) : ℝ) ≤ (2 * c₁ + 3) * n ^ (1 / 2 : ℝ) := by
  intro a
  have hsqrt_ge : (1 : ℝ) ≤ n ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have ha_ge : 1 ≤ a := Nat.one_le_ceil_iff.mpr (by nlinarith)
  have ha_lt : (a : ℝ) < c₁ * n ^ (1 / 2 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have ha_le : (a : ℝ) ≤ (c₁ + 1) * n ^ (1 / 2 : ℝ) := by nlinarith
  have h2a_le : ((2 * a + 1 : ℕ) : ℝ) ≤ (2 * c₁ + 3) * n ^ (1 / 2 : ℝ) := by push_cast; nlinarith
  exact ⟨ha_ge, ha_le, h2a_le⟩

private lemma tendsto_two_mul_ceil_div_vol {d : ℕ} (hd : 1 ≤ d) {c₁ : ℝ} (hc₁ : 1 ≤ c₁) :
    Tendsto (fun m : ℕ ↦ ((2 * Nat.ceil (c₁ * (((m ^ d : ℕ) : ℝ)) ^ (1 / 2 : ℝ)) + 1 : ℕ) : ℝ) /
      ((m ^ d : ℕ) : ℝ)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun m : ℕ ↦ (2 * c₁ + 3) * (((m ^ d : ℕ) : ℝ)) ^ (-(1 / 2 : ℝ)))
      atTop (𝓝 0) := by
    simpa using (tendsto_torusVol_rpow_neg_nhds_zero hd (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
      (2 * c₁ + 3)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [eventually_ge_atTop 2] with m hm2
  have hn_pos : (0 : ℝ) < ((m ^ d : ℕ) : ℝ) := torusVol_pos hd hm2
  have h2a := (ceil_sqrt_scale_le hc₁ (two_le_torusVol hd hm2)).2.2
  refine (div_le_div_of_nonneg_right h2a hn_pos.le).trans_eq ?_
  rw [mul_div_assoc, ← Real.rpow_sub_one hn_pos.ne']; norm_num

private lemma tendsto_rmin_div_rateSum_one {d : ℕ} (hd : 1 ≤ d) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {α : ℝ} (hαd : α < (d : ℝ)) {C_sub c_lo c₁ : ℝ} (hC_sub : 0 < C_sub) (hc_lo : 0 < c_lo)
    (hc₁ : 1 ≤ c₁)
    (hR_lo : ∀ m : ℕ, 2 ≤ m → c_lo * (m : ℝ) ^ ((d : ℝ) - α) ≤ torusRateSum d m p α) :
    let q : ℝ := 1 - α / (d : ℝ)
    let a : ℕ → ℕ := fun m ↦ Nat.ceil (c₁ * (((m ^ d : ℕ) : ℝ)) ^ (1 / 2 : ℝ))
    let r_min : ℕ → ℝ := fun m ↦
      torusRateSum d m p α - C_sub * ((2 * a m + 1 : ℕ) : ℝ) ^ q
    Tendsto (fun m : ℕ ↦ r_min m / torusRateSum d m p α) atTop (𝓝 1) := by
  intro q a r_min
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hq_pos : 0 < q := sub_pos.mpr ((div_lt_one hd_pos).mpr hαd)
  let K : ℝ := C_sub * (2 * c₁ + 3) ^ q / c_lo
  have herr_lim : Tendsto (fun m : ℕ ↦
      C_sub * ((2 * a m + 1 : ℕ) : ℝ) ^ q / torusRateSum d m p α) atTop (𝓝 0) := by
    have hbd : Tendsto (fun m : ℕ ↦ K * (((m ^ d : ℕ) : ℝ)) ^ (-(q / 2))) atTop (𝓝 0) := by
      simpa using (tendsto_torusVol_rpow_neg_nhds_zero hd (by positivity : 0 < q / 2)).const_mul K
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbd ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with m hm2
      exact div_nonneg (mul_nonneg hC_sub.le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        (torusRateSum_pos hd hm2 hp α).le
    · filter_upwards [eventually_ge_atTop 2] with m hm2
      have hn_pos : (0 : ℝ) < ((m ^ d : ℕ) : ℝ) := torusVol_pos hd hm2
      have h2a := (ceil_sqrt_scale_le hc₁ (two_le_torusVol hd hm2)).2.2
      have hnum : C_sub * ((2 * a m + 1 : ℕ) : ℝ) ^ q ≤
          C_sub * (2 * c₁ + 3) ^ q * (((m ^ d : ℕ) : ℝ)) ^ (q / 2) := by
        have hpow : ((2 * a m + 1 : ℕ) : ℝ) ^ q ≤
            (2 * c₁ + 3) ^ q * (((m ^ d : ℕ) : ℝ)) ^ (q / 2) := by
          refine (Real.rpow_le_rpow (Nat.cast_nonneg _) h2a hq_pos.le).trans_eq ?_
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hn_pos.le]
          congr 2; ring
        nlinarith [hC_sub.le]
      have hpow_q : (((m ^ d : ℕ) : ℝ)) ^ q = (m : ℝ) ^ ((d : ℝ) - α) := by
        rw [Nat.cast_pow, ← Real.rpow_natCast (m : ℝ) d, ← Real.rpow_mul (by positivity)]
        congr 1; dsimp [q]; field_simp
      have hden : c_lo * (((m ^ d : ℕ) : ℝ)) ^ q ≤ torusRateSum d m p α := hpow_q ▸ hR_lo m hm2
      refine (div_le_div_of_nonneg_right hnum (torusRateSum_pos hd hm2 hp α).le).trans
        ((div_le_div_of_nonneg_left (by positivity)
          (mul_pos hc_lo (Real.rpow_pos_of_pos hn_pos q)) hden).trans_eq ?_)
      have hsub_q : (((m ^ d : ℕ) : ℝ)) ^ (q / 2) / (((m ^ d : ℕ) : ℝ)) ^ q =
          (((m ^ d : ℕ) : ℝ)) ^ (-(q / 2)) := by rw [← Real.rpow_sub hn_pos]; congr 1; ring
      dsimp [K]; rw [mul_div_mul_comm, hsub_q]
  have h1 : Tendsto (fun m : ℕ ↦ 1 - C_sub * ((2 * a m + 1 : ℕ) : ℝ) ^ q / torusRateSum d m p α)
      atTop (𝓝 1) := by simpa using tendsto_const_nhds.sub herr_lim
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with m hm2
  dsimp [r_min]; rw [sub_div, div_self (torusRateSum_pos hd hm2 hp α).ne']

/-! ### 2. Uniform Polynomial-Tail Large-Deviation Bound -/

private lemma bridge_term_le_inv_vol {d m : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (α : ℝ) {k_mult δ c_hi c₁ : ℝ} (hk : 0 ≤ k_mult) (hδ : 0 < δ)
    (hc₁ : 0 ≤ c₁) (hc₁_sq : (k_mult + 1) * c_hi * (d : ℝ) ^ α ≤ c₁ ^ 2 * δ)
    (hR_hi : torusRateSum d m p α ≤ c_hi * (m : ℝ) ^ ((d : ℝ) - α)) :
    let n : ℝ := ((m ^ d : ℕ) : ℝ)
    let a : ℕ := Nat.ceil (c₁ * n ^ (1 / 2 : ℝ))
    let t_B : ℝ := δ * (Real.log n / torusRateSum d m p α)
    n ^ k_mult * Real.exp (-(((a : ℝ) + 1) ^ 2 * ((d : ℝ) * (m : ℝ)) ^ (-α)) * t_B) ≤ n⁻¹ := by
  intro n a t_B
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hm_pos : (0 : ℝ) < m := by positivity
  have hn_pos : 0 < n := torusVol_pos hd hm
  have hlog_nn : 0 ≤ Real.log n := (log_torusVol_pos hd hm).le
  have hR_pos : 0 < torusRateSum d m p α := torusRateSum_pos hd hm hp α
  have ha_sq : c₁ ^ 2 * n ≤ ((a : ℝ) + 1) ^ 2 := by
    have hsq : (c₁ * n ^ (1 / 2 : ℝ)) ^ 2 ≤ ((a : ℝ) + 1) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hc₁ (Real.rpow_nonneg hn_pos.le _))
        ((Nat.le_ceil _).trans (by linarith)) 2
    refine le_trans ?_ hsq
    rw [mul_pow, ← Real.rpow_natCast (n ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hn_pos.le]; norm_num
  have hR_vol : torusRateSum d m p α ≤ c_hi * (n * (m : ℝ) ^ (-α)) := by
    refine hR_hi.trans_eq ?_
    rw [show n = (m : ℝ) ^ (d : ℝ) by dsimp [n]; rw [Nat.cast_pow, Real.rpow_natCast],
      sub_eq_add_neg, Real.rpow_add hm_pos]
  have hdm_rpow : ((d : ℝ) * (m : ℝ)) ^ (-α) = (d : ℝ) ^ (-α) * (m : ℝ) ^ (-α) :=
    Real.mul_rpow hd_pos.le hm_pos.le
  have hrate_ge : (k_mult + 1) * torusRateSum d m p α ≤
      c₁ ^ 2 * n * ((d : ℝ) * (m : ℝ)) ^ (-α) * δ := by
    have h1 := mul_le_mul_of_nonneg_left hR_vol (by positivity : 0 ≤ k_mult + 1)
    have h2 : (k_mult + 1) * c_hi * (n * (m : ℝ) ^ (-α)) ≤
        (c₁ ^ 2 * δ * (d : ℝ) ^ (-α)) * (n * (m : ℝ) ^ (-α)) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [Real.rpow_neg hd_pos.le α, ← div_eq_mul_inv]
      exact (le_div_iff₀ (Real.rpow_pos_of_pos hd_pos α)).mpr hc₁_sq
    calc (k_mult + 1) * torusRateSum d m p α
        ≤ (k_mult + 1) * c_hi * (n * (m : ℝ) ^ (-α)) := by linarith
      _ ≤ (c₁ ^ 2 * δ * (d : ℝ) ^ (-α)) * (n * (m : ℝ) ^ (-α)) := h2
      _ = c₁ ^ 2 * n * ((d : ℝ) * (m : ℝ)) ^ (-α) * δ := by rw [hdm_rpow]; ring
  have hexp_ge : (k_mult + 1) * Real.log n ≤
      (((a : ℝ) + 1) ^ 2 * ((d : ℝ) * (m : ℝ)) ^ (-α)) * t_B := by
    have hmul := mul_le_mul_of_nonneg_right hrate_ge (div_nonneg hlog_nn hR_pos.le)
    have hlhs : (k_mult + 1) * Real.log n =
        ((k_mult + 1) * torusRateSum d m p α) * (Real.log n / torusRateSum d m p α) := by
      field_simp [hR_pos.ne']
    have hrhs1 : (c₁ ^ 2 * n * ((d : ℝ) * (m : ℝ)) ^ (-α) * δ) *
          (Real.log n / torusRateSum d m p α) =
        (c₁ ^ 2 * n * ((d : ℝ) * (m : ℝ)) ^ (-α)) * t_B := by dsimp [t_B]; ring
    have hrhs2 : (c₁ ^ 2 * n * ((d : ℝ) * (m : ℝ)) ^ (-α)) * t_B ≤
        (((a : ℝ) + 1) ^ 2 * ((d : ℝ) * (m : ℝ)) ^ (-α)) * t_B :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha_sq (by positivity))
        (mul_nonneg hδ.le (div_nonneg hlog_nn hR_pos.le))
    linarith
  have hexp_le : Real.exp (-(((a : ℝ) + 1) ^ 2 * ((d : ℝ) * (m : ℝ)) ^ (-α)) * t_B) ≤
      n ^ (-(k_mult + 1)) := by
    rw [Real.rpow_def_of_pos hn_pos]; exact Real.exp_le_exp.mpr (by linarith)
  calc n ^ k_mult * Real.exp (-(((a : ℝ) + 1) ^ 2 * ((d : ℝ) * (m : ℝ)) ^ (-α)) * t_B)
      ≤ n ^ k_mult * n ^ (-(k_mult + 1)) := mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = n ^ (k_mult + -(k_mult + 1)) := (Real.rpow_add hn_pos _ _).symm
    _ = n⁻¹ := by rw [show k_mult + -(k_mult + 1) = (-1 : ℝ) by ring, Real.rpow_neg_one]

private lemma chernoff_term_le {d m : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m) {p : ℝ≥0∞}
    (α : ℝ) {k_mult δ θ c₁ r_min : ℝ} (hθ₀ : 0 ≤ θ) (hc₁ : 1 ≤ c₁) (hr_pos : 0 < r_min)
    (hcoeff : k_mult - θ * (r_min / torusRateSum d m p α) * (k_mult + 1 + δ) + θ ≤ -(δ / 4)) :
    let n : ℝ := ((m ^ d : ℕ) : ℝ)
    let a : ℕ := Nat.ceil (c₁ * n ^ (1 / 2 : ℝ))
    let s : ℝ := θ * r_min
    let t_τ : ℝ := (k_mult + 1 + δ) * (Real.log n / torusRateSum d m p α)
    let C_ch : ℝ := 2 * (θ / (1 - θ) + θ) + 2 * θ * Real.log (c₁ + 1)
    n ^ k_mult * (2 * Real.exp (-s * t_τ +
      2 * ((s / r_min) / (1 - s / r_min) + (s / r_min) * (1 + Real.log (a : ℝ))))) ≤
      2 * Real.exp C_ch * n ^ (-(δ / 4)) := by
  intro n a s t_τ C_ch
  have hn_pos : 0 < n := torusVol_pos hd hm
  have hlog_nn : 0 ≤ Real.log n := (log_torusVol_pos hd hm).le
  have ha_bounds := ceil_sqrt_scale_le hc₁ (two_le_torusVol hd hm)
  have hlog_a : Real.log (a : ℝ) ≤ Real.log (c₁ + 1) + (1 / 2 : ℝ) * Real.log n := by
    calc Real.log (a : ℝ)
        ≤ Real.log ((c₁ + 1) * n ^ (1 / 2 : ℝ)) :=
          Real.log_le_log (by exact_mod_cast ha_bounds.1) ha_bounds.2.1
      _ = Real.log (c₁ + 1) + (1 / 2 : ℝ) * Real.log n := by
          rw [Real.log_mul (by linarith) (Real.rpow_pos_of_pos hn_pos _).ne',
            Real.log_rpow hn_pos]
  have hs_div : s / r_min = θ := mul_div_cancel_right₀ θ hr_pos.ne'
  have hst : s * t_τ =
      θ * (r_min / torusRateSum d m p α) * (k_mult + 1 + δ) * Real.log n := by
    dsimp [s, t_τ]; ring
  have hexp_le : k_mult * Real.log n + (-s * t_τ +
      2 * ((s / r_min) / (1 - s / r_min) + (s / r_min) * (1 + Real.log (a : ℝ)))) ≤
      C_ch + Real.log n * (-(δ / 4)) := by
    have h1 : 2 * θ * Real.log (a : ℝ) ≤ 2 * θ * Real.log (c₁ + 1) + θ * Real.log n := by
      have := mul_le_mul_of_nonneg_left hlog_a (by positivity : 0 ≤ 2 * θ); linarith
    have h2 : (k_mult - θ * (r_min / torusRateSum d m p α) * (k_mult + 1 + δ) + θ) * Real.log n ≤
        (-(δ / 4)) * Real.log n := mul_le_mul_of_nonneg_right hcoeff hlog_nn
    rw [hs_div]
    have hlhs : k_mult * Real.log n + (-s * t_τ +
          2 * (θ / (1 - θ) + θ * (1 + Real.log (a : ℝ)))) =
        (k_mult - θ * (r_min / torusRateSum d m p α) * (k_mult + 1 + δ)) * Real.log n +
          2 * (θ / (1 - θ) + θ) + 2 * θ * Real.log (a : ℝ) := by
      rw [neg_mul, hst]; ring
    rw [hlhs]; dsimp [C_ch]; linarith
  have hmul_eq : n ^ k_mult * (2 * Real.exp (-s * t_τ +
      2 * ((s / r_min) / (1 - s / r_min) + (s / r_min) * (1 + Real.log (a : ℝ))))) =
      2 * Real.exp (k_mult * Real.log n + (-s * t_τ +
        2 * ((s / r_min) / (1 - s / r_min) + (s / r_min) * (1 + Real.log (a : ℝ))))) := by
    rw [Real.rpow_def_of_pos hn_pos, mul_left_comm, ← Real.exp_add, mul_comm (Real.log n) k_mult]
  have hrhs_eq : 2 * Real.exp (C_ch + Real.log n * (-(δ / 4))) =
      2 * Real.exp C_ch * n ^ (-(δ / 4)) := by
    rw [Real.exp_add, Real.rpow_def_of_pos hn_pos]; ring
  rw [hmul_eq, ← hrhs_eq]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by norm_num)

/-- Uniform polynomial-tail large-deviation upper bound (`eq:timeub`, Section 2.3): for `1 ≤ p`,
`0 ≤ α < d`, `0 ≤ k_mult`, and `ε > 0`, `n^{k_mult} P(X_{u,v} ≥ (k_mult + 1 + ε) R_n^{-1} log n)`
is uniformly bounded over all distinct `u ≠ v` by a deterministic sequence converging to `0`. -/
theorem tendsto_mul_prob_transmissionTime_ge_le {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {α : ℝ} (hα₀ : 0 ≤ α) (hαd : α < (d : ℝ)) {k_mult : ℝ} (hk : 0 ≤ k_mult)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ b : ℕ → ℝ, Tendsto b atTop (𝓝 0) ∧ ∀ᶠ m : ℕ in atTop, ∀ [NeZero m]
      (u v : DiscreteTorus d m), u ≠ v →
        ((m ^ d : ℕ) : ℝ) ^ k_mult * (edgeSpaceMeasure d m).real
          {E | (k_mult + 1 + ε) * (Real.log ((m ^ d : ℕ) : ℝ) / torusRateSum d m p α) ≤
            transmissionTime p α E u v} ≤ b m := by
  have hd : 1 ≤ d := one_le_dim_of_lt hα₀ hαd
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := by positivity
  obtain ⟨c_lo, c_hi, hc_lo, hc_hi, hc_bounds⟩ := exists_torusRateSum_bounds hd hp hα₀ hαd
  obtain ⟨C_sub, hC_sub, hC_sub_bd⟩ := subset_cutRate_lower_bound hd hp hα₀ hαd
  let M : ℝ := ((k_mult + 1) * c_hi * (d : ℝ) ^ α) / δ
  let c₁ : ℝ := Real.sqrt M + 1
  have hc₁ : 1 ≤ c₁ := by dsimp [c₁]; linarith [Real.sqrt_nonneg M]
  have hc₁_sq : (k_mult + 1) * c_hi * (d : ℝ) ^ α ≤ c₁ ^ 2 * δ := by
    have hsq : M ≤ c₁ ^ 2 := by
      simpa [Real.sq_sqrt (by positivity : 0 ≤ M)] using
        pow_le_pow_left₀ (Real.sqrt_nonneg M) (by dsimp [c₁]; linarith : Real.sqrt M ≤ c₁) 2
    calc (k_mult + 1) * c_hi * (d : ℝ) ^ α = M * δ := by dsimp [M]; field_simp [hδ.ne']
      _ ≤ c₁ ^ 2 * δ := mul_le_mul_of_nonneg_right hsq hδ.le
  let θ : ℝ := (k_mult + δ / 2) / (k_mult + δ)
  have hθ₀ : 0 < θ := div_pos (by linarith) (by linarith)
  have hθ₁ : θ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  let q : ℝ := 1 - α / (d : ℝ)
  let a : ℕ → ℕ := fun m ↦ Nat.ceil (c₁ * (((m ^ d : ℕ) : ℝ)) ^ (1 / 2 : ℝ))
  let r_min : ℕ → ℝ := fun m ↦ torusRateSum d m p α - C_sub * ((2 * a m + 1 : ℕ) : ℝ) ^ q
  let C_ch : ℝ := 2 * (θ / (1 - θ) + θ) + 2 * θ * Real.log (c₁ + 1)
  let b : ℕ → ℝ := fun m ↦ 2 * Real.exp C_ch * (((m ^ d : ℕ) : ℝ)) ^ (-(δ / 4)) +
    (((m ^ d : ℕ) : ℝ))⁻¹
  refine ⟨b, ?_, ?_⟩
  · have h1 : Tendsto (fun m : ℕ ↦ 2 * Real.exp C_ch * (((m ^ d : ℕ) : ℝ)) ^ (-(δ / 4)))
        atTop (𝓝 0) := by
      simpa using (tendsto_torusVol_rpow_neg_nhds_zero hd (by positivity : 0 < δ / 4)).const_mul
        (2 * Real.exp C_ch)
    have h2 : Tendsto (fun m : ℕ ↦ (((m ^ d : ℕ) : ℝ))⁻¹) atTop (𝓝 0) := by
      simpa [Real.rpow_neg_one] using tendsto_torusVol_rpow_neg_nhds_zero hd one_pos
    simpa [b] using h1.add h2
  · have hratio_lim : Tendsto (fun m : ℕ ↦ r_min m / torusRateSum d m p α) atTop (𝓝 1) :=
      tendsto_rmin_div_rateSum_one hd hp hαd hC_sub hc_lo hc₁ fun m hm2 ↦ (hc_bounds m hm2).1
    have hev_a : ∀ᶠ m : ℕ in atTop,
        ((2 * a m + 1 : ℕ) : ℝ) / ((m ^ d : ℕ) : ℝ) < 1 :=
      (tendsto_two_mul_ceil_div_vol hd hc₁).eventually (gt_mem_nhds one_pos)
    have hev_rpos : ∀ᶠ m : ℕ in atTop, 0 < r_min m / torusRateSum d m p α :=
      hratio_lim.eventually (lt_mem_nhds one_pos)
    have hcoeff_lim : Tendsto (fun m : ℕ ↦
        k_mult - θ * (r_min m / torusRateSum d m p α) * (k_mult + 1 + δ) + θ)
        atTop (𝓝 (-(δ / 2))) := by
      have heq : k_mult - θ * 1 * (k_mult + 1 + δ) + θ = -(δ / 2) := by
        dsimp [θ]; field_simp [(by linarith : k_mult + δ ≠ 0)]; ring
      rw [← heq]
      exact ((tendsto_const_nhds (x := k_mult)).sub
        (((tendsto_const_nhds (x := θ)).mul hratio_lim).mul_const (k_mult + 1 + δ))).add
        (tendsto_const_nhds (x := θ))
    have hev_coeff : ∀ᶠ m : ℕ in atTop,
        k_mult - θ * (r_min m / torusRateSum d m p α) * (k_mult + 1 + δ) + θ ≤ -(δ / 4) :=
      hcoeff_lim.eventually (Iic_mem_nhds (by linarith))
    filter_upwards [eventually_ge_atTop 2, hev_a, hev_rpos, hev_coeff] with
      m hm2 ha_lt hr_div hcoeff _ u v _
    have hn_pos : (0 : ℝ) < ((m ^ d : ℕ) : ℝ) := torusVol_pos hd hm2
    have hR_pos : 0 < torusRateSum d m p α := torusRateSum_pos hd hm2 hp α
    have hlog_nn : 0 ≤ Real.log ((m ^ d : ℕ) : ℝ) := (log_torusVol_pos hd hm2).le
    have ha : 2 * a m + 1 < m ^ d := by exact_mod_cast (div_lt_one hn_pos).mp ha_lt
    have hr_pos : 0 < r_min m := (div_pos_iff_of_pos_right hR_pos).mp hr_div
    let t_τ : ℝ := (k_mult + 1 + δ) * (Real.log ((m ^ d : ℕ) : ℝ) / torusRateSum d m p α)
    let t_B : ℝ := δ * (Real.log ((m ^ d : ℕ) : ℝ) / torusRateSum d m p α)
    have ht_sum : t_τ + t_B =
        (k_mult + 1 + ε) * (Real.log ((m ^ d : ℕ) : ℝ) / torusRateSum d m p α) := by
      dsimp [t_τ, t_B, δ]; ring
    have hprob := prob_transmissionTime_ge_le_of_parameters hd hp hα₀ u v ha hr_pos
      (mul_nonneg hθ₀.le hr_pos.le) ((mul_lt_iff_lt_one_left hr_pos).mpr hθ₁)
      (mul_nonneg hδ.le (div_nonneg hlog_nn hR_pos.le)) (t_τ := t_τ) fun U B hU hBU j hja hB ↦
        hC_sub_bd m hBU hB hU hja
    rw [ht_sum] at hprob
    have hmul_prob := mul_le_mul_of_nonneg_left hprob (Real.rpow_nonneg hn_pos.le k_mult)
    rw [mul_add] at hmul_prob
    exact hmul_prob.trans (add_le_add
      (chernoff_term_le hd hm2 α hθ₀.le hc₁ hr_pos hcoeff)
      (bridge_term_le_inv_vol hd hm2 hp α hk hδ (by linarith) hc₁_sq (hc_bounds m hm2).2))

/-! ### 3. Asymptotic Upper Bounds on Diameter, Flooding Time, and Typical Distances -/

private lemma ae_fppDiameter_ge_mem_offDiag {d m : ℕ} [NeZero m] {p : ℝ≥0∞} {α : ℝ} {t : ℝ}
    (ht : 0 < t) :
    {E₀ : TorusEdge d m → ℝ | t ≤ fppDiameter p α E₀} ≤ᵐ[edgeSpaceMeasure d m]
      ⋃ uv ∈ (Finset.univ : Finset (DiscreteTorus d m)).offDiag,
        {E₀ | t ≤ transmissionTime p α E₀ uv.1 uv.2} := by
  filter_upwards [ae_edgeSpaceMeasure_pos] with E₀ hE_pos hdiam
  obtain ⟨uv, -, huv_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    fun xy : DiscreteTorus d m × DiscreteTorus d m ↦ transmissionTime p α E₀ xy.1 xy.2
  have hX_ge : t ≤ transmissionTime p α E₀ uv.1 uv.2 := by
    rw [fppDiameter_def] at hdiam; exact hdiam.trans_eq huv_eq
  have huv_ne : uv.1 ≠ uv.2 := fun heq ↦ by
    rw [heq, transmissionTime_self fun e ↦ (hE_pos e).le] at hX_ge; linarith
  exact Set.mem_iUnion₂.mpr ⟨uv, Finset.mem_offDiag.mpr
    ⟨Finset.mem_univ uv.1, Finset.mem_univ uv.2, huv_ne⟩, hX_ge⟩

private lemma ae_floodingTime_ge_mem_erase {d m : ℕ} [NeZero m] {p : ℝ≥0∞} {α : ℝ}
    (u : DiscreteTorus d m) {t : ℝ} (ht : 0 < t) :
    {E₀ : TorusEdge d m → ℝ | t ≤ floodingTime p α E₀ u} ≤ᵐ[edgeSpaceMeasure d m]
      ⋃ v ∈ (Finset.univ : Finset (DiscreteTorus d m)).erase u,
        {E₀ | t ≤ transmissionTime p α E₀ u v} := by
  filter_upwards [ae_edgeSpaceMeasure_pos] with E₀ hE_pos hflood
  obtain ⟨v, -, hv_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    fun w : DiscreteTorus d m ↦ transmissionTime p α E₀ u w
  have hX_ge : t ≤ transmissionTime p α E₀ u v := by
    rw [floodingTime_def] at hflood; exact hflood.trans_eq hv_eq
  have hv_ne : v ≠ u := fun heq ↦ by
    rw [heq, transmissionTime_self fun e ↦ (hE_pos e).le] at hX_ge; linarith
  exact Set.mem_iUnion₂.mpr ⟨v, Finset.mem_erase.mpr ⟨hv_ne, Finset.mem_univ v⟩, hX_ge⟩

/-- Upper bound on the diameter (Theorem `thrm:fpp`, `diameter`, Section 2.3): for every `1 ≤ p`,
`0 ≤ α < d`, and `ε > 0`, `P(fppDiameter ≥ (3 + ε) R_n⁻¹ log n) → 0` as `m → ∞`. -/
theorem tendsto_prob_fppDiameter_ge_three_add {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {α : ℝ} (hα₀ : 0 ≤ α) (hαd : α < (d : ℝ)) {ε : ℝ} (hε : 0 < ε)
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : ∀ m, Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    {E : ∀ m, TorusEdge d m → Ω m → ℝ}
    (hE : ∀ m : ℕ, 2 ≤ m → IsIidRateOneExp (P m) (E m)) :
    Tendsto (fun m : ℕ ↦ (P m).real {ω |
      (3 + ε) * (Real.log ((m ^ d : ℕ) : ℝ) / torusRateSum d m p α) ≤
        fppDiameter p α (fun e ↦ E m e ω)}) atTop (𝓝 0) := by
  have hd : 1 ≤ d := one_le_dim_of_lt hα₀ hαd
  obtain ⟨b, hb_lim, hb_ev⟩ := tendsto_mul_prob_transmissionTime_ge_le hp hα₀ hαd
    (k_mult := 2) (by norm_num) hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb_lim
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 2, hb_ev] with m hm2 hm_bd
  have : NeZero m := ⟨by omega⟩
  have hn_pos : (0 : ℝ) < ((m ^ d : ℕ) : ℝ) := torusVol_pos hd hm2
  have ht_pos : 0 < (3 + ε) * (Real.log ((m ^ d : ℕ) : ℝ) / torusRateSum d m p α) :=
    mul_pos (by linarith) (div_pos (log_torusVol_pos hd hm2) (torusRateSum_pos hd hm2 hp α))
  have hb_nn : 0 ≤ b m := by
    have : Nontrivial (DiscreteTorus d m) := nontrivial_discreteTorus hd hm2
    obtain ⟨u₀, v₀, huv₀⟩ := exists_pair_ne (DiscreteTorus d m)
    exact le_trans (mul_nonneg (Real.rpow_nonneg hn_pos.le _) measureReal_nonneg)
      (hm_bd u₀ v₀ huv₀)
  have hcomp : (P m).real {ω | (3 + ε) * (Real.log ((m ^ d : ℕ) : ℝ) / torusRateSum d m p α) ≤
        fppDiameter p α (fun e ↦ E m e ω)} =
      (edgeSpaceMeasure d m).real {E₀ | (3 + ε) * (Real.log ((m ^ d : ℕ) : ℝ) /
        torusRateSum d m p α) ≤ fppDiameter p α E₀} :=
    measureReal_comp_eq_edgeSpace (hE m hm2)
      (measurableSet_le measurable_const (measurable_fppDiameter p α))
  rw [hcomp]
  have hmono : (edgeSpaceMeasure d m).real {E₀ | (3 + ε) * (Real.log ((m ^ d : ℕ) : ℝ) /
        torusRateSum d m p α) ≤ fppDiameter p α E₀} ≤
      ∑ uv ∈ (Finset.univ : Finset (DiscreteTorus d m)).offDiag,
        (edgeSpaceMeasure d m).real {E₀ | (3 + ε) * (Real.log ((m ^ d : ℕ) : ℝ) /
          torusRateSum d m p α) ≤ transmissionTime p α E₀ uv.1 uv.2} :=
    (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae
      (ae_fppDiameter_ge_mem_offDiag ht_pos))).trans (measureReal_biUnion_finset_le _ _)
  have hterm : ∀ uv ∈ (Finset.univ : Finset (DiscreteTorus d m)).offDiag,
      (edgeSpaceMeasure d m).real {E₀ | (3 + ε) * (Real.log ((m ^ d : ℕ) : ℝ) /
        torusRateSum d m p α) ≤ transmissionTime p α E₀ uv.1 uv.2} ≤
        b m / (((m ^ d : ℕ) : ℝ)) ^ (2 : ℝ) := fun uv huv ↦ by
    have hn2_pos : 0 < (((m ^ d : ℕ) : ℝ)) ^ (2 : ℝ) := Real.rpow_pos_of_pos hn_pos 2
    rw [show (3 : ℝ) + ε = 2 + 1 + ε by ring]
    exact (le_div_iff₀' hn2_pos).mpr (hm_bd uv.1 uv.2 (Finset.mem_offDiag.mp huv).2.2)
  have hcard : ((Finset.univ : Finset (DiscreteTorus d m)).offDiag.card : ℝ) ≤
      (((m ^ d : ℕ) : ℝ)) ^ (2 : ℝ) := by
    have hnat : (Finset.univ : Finset (DiscreteTorus d m)).offDiag.card ≤ m ^ d * m ^ d := by
      rw [Finset.offDiag_card, Finset.card_univ, card_discreteTorus]; exact Nat.sub_le _ _
    simpa [Real.rpow_two, sq] using (by exact_mod_cast hnat :
      ((Finset.univ : Finset (DiscreteTorus d m)).offDiag.card : ℝ) ≤
        ((m ^ d : ℕ) : ℝ) * ((m ^ d : ℕ) : ℝ))
  refine hmono.trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hcard
    (div_nonneg hb_nn (Real.rpow_nonneg hn_pos.le 2))).trans_eq
    (mul_div_cancel₀ _ (Real.rpow_pos_of_pos hn_pos 2).ne')

/-- Upper bound on the flooding time (Theorem `thrm:fpp`, `flooding`, Section 2.4): for every
`1 ≤ p`, `0 ≤ α < d`, `ε > 0`, and any vertex sequence `u m`,
`P(floodingTime (u m) ≥ (2 + ε) R_n⁻¹ log n) → 0` as `m → ∞`. -/
theorem tendsto_prob_floodingTime_ge_two_add {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {α : ℝ} (hα₀ : 0 ≤ α) (hαd : α < (d : ℝ)) {ε : ℝ} (hε : 0 < ε)
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : ∀ m, Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    {E : ∀ m, TorusEdge d m → Ω m → ℝ}
    (hE : ∀ m : ℕ, 2 ≤ m → IsIidRateOneExp (P m) (E m))
    (u : ∀ m, DiscreteTorus d m) :
    Tendsto (fun m : ℕ ↦ (P m).real {ω |
      (2 + ε) * (Real.log ((m ^ d : ℕ) : ℝ) / torusRateSum d m p α) ≤
        floodingTime p α (fun e ↦ E m e ω) (u m)}) atTop (𝓝 0) := by
  have hd : 1 ≤ d := one_le_dim_of_lt hα₀ hαd
  obtain ⟨b, hb_lim, hb_ev⟩ := tendsto_mul_prob_transmissionTime_ge_le hp hα₀ hαd
    (k_mult := 1) (by norm_num) hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb_lim
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 2, hb_ev] with m hm2 hm_bd
  have : NeZero m := ⟨by omega⟩
  have hn_pos : (0 : ℝ) < ((m ^ d : ℕ) : ℝ) := torusVol_pos hd hm2
  have ht_pos : 0 < (2 + ε) * (Real.log ((m ^ d : ℕ) : ℝ) / torusRateSum d m p α) :=
    mul_pos (by linarith) (div_pos (log_torusVol_pos hd hm2) (torusRateSum_pos hd hm2 hp α))
  have hb_nn : 0 ≤ b m := by
    have : Nontrivial (DiscreteTorus d m) := nontrivial_discreteTorus hd hm2
    obtain ⟨v₀, hv₀⟩ := exists_ne (u m)
    exact le_trans (mul_nonneg (Real.rpow_nonneg hn_pos.le _) measureReal_nonneg)
      (hm_bd (u m) v₀ hv₀.symm)
  have hcomp : (P m).real {ω | (2 + ε) * (Real.log ((m ^ d : ℕ) : ℝ) / torusRateSum d m p α) ≤
        floodingTime p α (fun e ↦ E m e ω) (u m)} =
      (edgeSpaceMeasure d m).real {E₀ | (2 + ε) * (Real.log ((m ^ d : ℕ) : ℝ) /
        torusRateSum d m p α) ≤ floodingTime p α E₀ (u m)} :=
    measureReal_comp_eq_edgeSpace (hE m hm2)
      (measurableSet_le measurable_const (measurable_floodingTime p α (u m)))
  rw [hcomp]
  have hmono : (edgeSpaceMeasure d m).real {E₀ | (2 + ε) * (Real.log ((m ^ d : ℕ) : ℝ) /
        torusRateSum d m p α) ≤ floodingTime p α E₀ (u m)} ≤
      ∑ v ∈ (Finset.univ : Finset (DiscreteTorus d m)).erase (u m),
        (edgeSpaceMeasure d m).real {E₀ | (2 + ε) * (Real.log ((m ^ d : ℕ) : ℝ) /
          torusRateSum d m p α) ≤ transmissionTime p α E₀ (u m) v} :=
    (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae
      (ae_floodingTime_ge_mem_erase (u m) ht_pos))).trans (measureReal_biUnion_finset_le _ _)
  have hterm : ∀ v ∈ (Finset.univ : Finset (DiscreteTorus d m)).erase (u m),
      (edgeSpaceMeasure d m).real {E₀ | (2 + ε) * (Real.log ((m ^ d : ℕ) : ℝ) /
        torusRateSum d m p α) ≤ transmissionTime p α E₀ (u m) v} ≤
        b m / ((m ^ d : ℕ) : ℝ) := fun v hv ↦ by
    rw [show (2 : ℝ) + ε = 1 + 1 + ε by ring]
    have hbd := hm_bd (u m) v (Finset.mem_erase.mp hv).1.symm
    rw [Real.rpow_one] at hbd
    exact (le_div_iff₀' hn_pos).mpr hbd
  have hcard : (((Finset.univ : Finset (DiscreteTorus d m)).erase (u m)).card : ℝ) ≤
      ((m ^ d : ℕ) : ℝ) := by
    have hnat : ((Finset.univ : Finset (DiscreteTorus d m)).erase (u m)).card ≤ m ^ d := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_discreteTorus]
      exact Nat.sub_le _ 1
    exact_mod_cast hnat
  refine hmono.trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hcard (div_nonneg hb_nn hn_pos.le)).trans_eq
    (mul_div_cancel₀ _ hn_pos.ne')

/-- Upper bound on the deterministic pairwise transmission time (Section 2.4): for every `1 ≤ p`,
`0 ≤ α < d`, `ε > 0`, and vertex sequences `u m ≠ v m` (`m ≥ 2`),
`P(X_{u m, v m} ≥ (1 + ε) R_n⁻¹ log n) → 0` as `m → ∞`. -/
theorem tendsto_prob_transmissionTime_ge_one_add {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {α : ℝ} (hα₀ : 0 ≤ α) (hαd : α < (d : ℝ)) {ε : ℝ} (hε : 0 < ε)
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : ∀ m, Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    {E : ∀ m, TorusEdge d m → Ω m → ℝ}
    (hE : ∀ m : ℕ, 2 ≤ m → IsIidRateOneExp (P m) (E m))
    (u v : ∀ m, DiscreteTorus d m) (huv : ∀ m : ℕ, 2 ≤ m → u m ≠ v m) :
    Tendsto (fun m : ℕ ↦ (P m).real {ω |
      (1 + ε) * (Real.log ((m ^ d : ℕ) : ℝ) / torusRateSum d m p α) ≤
        transmissionTime p α (fun e ↦ E m e ω) (u m) (v m)}) atTop (𝓝 0) := by
  obtain ⟨b, hb_lim, hb_ev⟩ := tendsto_mul_prob_transmissionTime_ge_le hp hα₀ hαd
    (k_mult := 0) le_rfl hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb_lim
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 2, hb_ev] with m hm2 hm_bd
  have : NeZero m := ⟨by omega⟩
  have hcomp : (P m).real {ω | (1 + ε) * (Real.log ((m ^ d : ℕ) : ℝ) / torusRateSum d m p α) ≤
        transmissionTime p α (fun e ↦ E m e ω) (u m) (v m)} =
      (edgeSpaceMeasure d m).real {E₀ | (1 + ε) * (Real.log ((m ^ d : ℕ) : ℝ) /
        torusRateSum d m p α) ≤ transmissionTime p α E₀ (u m) (v m)} :=
    measureReal_comp_eq_edgeSpace (hE m hm2)
      (measurableSet_le measurable_const (measurable_transmissionTime p α (u m) (v m)))
  have hbd := hm_bd (u m) (v m) (huv m hm2)
  rw [Real.rpow_zero, one_mul, ← show (1 : ℝ) + ε = 0 + 1 + ε by ring] at hbd
  exact hcomp ▸ hbd

/-- Upper bound on the typical distance between two uniformly random distinct vertices `U m` and
`V m` (Theorem `thrm:fpp`, `typical`, Section 2.4): for every `1 ≤ p`, `0 ≤ α < d`, and `ε > 0`,
`P(X_{U m, V m} ≥ (1 + ε) R_n⁻¹ log n) → 0` as `m → ∞`. -/
theorem tendsto_prob_random_transmissionTime_ge_one_add {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {α : ℝ} (hα₀ : 0 ≤ α) (hαd : α < (d : ℝ)) {ε : ℝ} (hε : 0 < ε)
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : ∀ m, Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    {E : ∀ m, TorusEdge d m → Ω m → ℝ}
    (hE : ∀ m : ℕ, 2 ≤ m → IsIidRateOneExp (P m) (E m))
    {U V : ∀ m, Ω m → DiscreteTorus d m}
    (hUV : ∀ m : ℕ, 2 ≤ m → IsUniformDistinctPair (P m) (U m) (V m))
    (hind : ∀ m : ℕ, 2 ≤ m →
      IndepFun (fun ω ↦ (U m ω, V m ω)) (fun ω e ↦ E m e ω) (P m)) :
    Tendsto (fun m : ℕ ↦ (P m).real {ω |
      (1 + ε) * (Real.log ((m ^ d : ℕ) : ℝ) / torusRateSum d m p α) ≤
        transmissionTime p α (fun e ↦ E m e ω) (U m ω) (V m ω)}) atTop (𝓝 0) := by
  have hd : 1 ≤ d := one_le_dim_of_lt hα₀ hαd
  obtain ⟨b, hb_lim, hb_ev⟩ := tendsto_mul_prob_transmissionTime_ge_le hp hα₀ hαd
    (k_mult := 0) le_rfl hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb_lim
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 2, hb_ev] with m hm2 hm_bd
  have : NeZero m := ⟨by omega⟩
  obtain ⟨hU_meas, hV_meas, hne_ae, hpair_prob⟩ :=
    (isUniformDistinctPair_iff _ _ _).mp (hUV m hm2)
  let t : ℝ := (1 + ε) * (Real.log ((m ^ d : ℕ) : ℝ) / torusRateSum d m p α)
  let f : Ω m → DiscreteTorus d m × DiscreteTorus d m := fun ω ↦ (U m ω, V m ω)
  let g : Ω m → TorusEdge d m → ℝ := fun ω e ↦ E m e ω
  let off : Finset (DiscreteTorus d m × DiscreteTorus d m) := Finset.univ.offDiag
  let S : DiscreteTorus d m × DiscreteTorus d m → Set (Ω m) := fun uv ↦
    f ⁻¹' {uv} ∩ g ⁻¹' {E₀ | t ≤ transmissionTime p α E₀ uv.1 uv.2}
  have hae_set : {ω : Ω m | t ≤ transmissionTime p α (g ω) (U m ω) (V m ω)} =ᵐ[P m]
      ⋃ uv ∈ off, S uv := by
    filter_upwards [hne_ae] with ω hne
    simp only [S, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff, off, Finset.mem_offDiag, Finset.mem_univ, true_and]
    exact ⟨fun hle ↦ ⟨(U m ω, V m ω), hne, rfl, by simpa [g] using hle⟩,
      fun ⟨⟨u, v⟩, _, huv, hle⟩ ↦ by
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (U m ω, V m ω) = (u, v) from huv).symm
        exact hle⟩
  have hdisj : (↑off : Set (DiscreteTorus d m × DiscreteTorus d m)).Pairwise
      (AEDisjoint (P m) on S) := fun uv₁ _ uv₂ _ hne ↦ by
    have hempty : S uv₁ ∩ S uv₂ = ∅ := by
      ext ω; simp only [S, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨h1, _⟩, ⟨h2, _⟩⟩; exact hne (h1.symm.trans h2)
    change (P m) (S uv₁ ∩ S uv₂) = 0
    rw [hempty, measure_empty]
  have hnull_meas : ∀ uv ∈ off, NullMeasurableSet (S uv) (P m) := fun uv _ ↦
    ((measurableSet_singleton uv).preimage (hU_meas.prodMk hV_meas)).nullMeasurableSet.inter
      ((hE m hm2).hasLaw_edgeSpaceMeasure.aemeasurable.nullMeasurable
        (measurableSet_le measurable_const (measurable_transmissionTime p α uv.1 uv.2)))
  have h2 : (2 : ℝ) ≤ (m : ℝ) ^ d := by rw [← Nat.cast_pow]; exact two_le_torusVol hd hm2
  have hterm : ∀ uv ∈ off, (P m).real (S uv) ≤
      (1 / ((m : ℝ) ^ d * ((m : ℝ) ^ d - 1))) * b m := fun uv huv ↦ by
    have hne : uv.1 ≠ uv.2 := (Finset.mem_offDiag.mp huv).2.2
    have him := (hind m hm2).measure_inter_preimage_eq_mul {uv}
      {E₀ | t ≤ transmissionTime p α E₀ uv.1 uv.2} (measurableSet_singleton uv)
      (measurableSet_le measurable_const (measurable_transmissionTime p α uv.1 uv.2))
    have hcomp : (P m).real {ω | t ≤ transmissionTime p α (g ω) uv.1 uv.2} =
        (edgeSpaceMeasure d m).real {E₀ | t ≤ transmissionTime p α E₀ uv.1 uv.2} :=
      measureReal_comp_eq_edgeSpace (hE m hm2)
        (measurableSet_le measurable_const (measurable_transmissionTime p α uv.1 uv.2))
    have hreal : (P m).real (S uv) = (P m).real {ω | U m ω = uv.1 ∧ V m ω = uv.2} *
        (edgeSpaceMeasure d m).real {E₀ | t ≤ transmissionTime p α E₀ uv.1 uv.2} := by
      have hset_uv : f ⁻¹' {uv} = {ω | U m ω = uv.1 ∧ V m ω = uv.2} := by
        ext ω; simp [f, Prod.ext_iff]
      conv_lhs =>
        rw [show S uv = f ⁻¹' {uv} ∩ g ⁻¹' {E₀ | t ≤ transmissionTime p α E₀ uv.1 uv.2} from rfl,
          measureReal_def, him, ENNReal.toReal_mul, hset_uv, ← measureReal_def,
          ← measureReal_def]
      congr 1
    have hbd := hm_bd uv.1 uv.2 hne
    rw [Real.rpow_zero, one_mul, ← show (1 : ℝ) + ε = 0 + 1 + ε by ring] at hbd
    rw [hreal, hpair_prob uv.1 uv.2 hne]
    exact mul_le_mul_of_nonneg_left hbd
      (div_nonneg zero_le_one (mul_nonneg (by positivity) (by linarith)))
  have hoff_card : (off.card : ℝ) = (m : ℝ) ^ d * ((m : ℝ) ^ d - 1) := by
    dsimp [off]
    rw [Finset.offDiag_card, Finset.card_univ, card_discreteTorus,
      Nat.cast_sub (Nat.le_mul_self (m ^ d)), Nat.cast_mul, Nat.cast_pow]; ring
  have hm_ne : (m : ℝ) ^ d ≠ 0 := by positivity
  have hsub_ne : (m : ℝ) ^ d - 1 ≠ 0 := by linarith
  change (P m).real {ω | t ≤ transmissionTime p α (g ω) (U m ω) (V m ω)} ≤ b m
  rw [measureReal_congr hae_set, measureReal_biUnion_finset₀ hdisj hnull_meas]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, hoff_card]
  exact le_of_eq (by field_simp [hm_ne, hsub_ne])

end Papers.arxiv_2311_16088
