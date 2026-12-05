module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tatiana Tatarenko and Maryam Kamgarpour,
   "Convergence Rate of Learning a Strongly Variationally Stable Equilibrium", arXiv:2304.02355
   (v2), https://arxiv.org/abs/2304.02355. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2304_02355/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Probability.StochasticApproximation.StepSize
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Chung's Lemma in All Three Regimes

Formalization of Chung's lemma (Appendix B, Polyak Chapter 2.2 Lemma 4) for nonnegative scalar
sequences `u : ℕ → ℝ` satisfying the harmonic contraction recurrence
`u (k + 1) ≤ (1 - c / k) * u k + d / k ^ (1 + p)` for `k ≥ k₀ ≥ 1` with `c, d, p > 0`:

1. **Supercritical regime (`c > p`)**: `u k ≤ (d / (c - p)) * k ^ (-p) + o(k ^ (-p))`
   (both in truncated `Tendsto` form and `ε`-eventually form) and `u k ≤ M / k ^ p` for `k ≥ 1`.
2. **Critical regime (`c = p`)**: `u k ≤ M * Real.log k / k ^ c` for `k ≥ 2` and
   `u =O[atTop] (fun k ↦ Real.log k / k ^ c)`.
3. **Subcritical regime (`c < p`)**: `u k ≤ M / k ^ c` for `k ≥ 1` and
   `u =O[atTop] (fun k ↦ k ^ (-c))`.
4. **Combined packaging theorem & sharpness witnesses**: unified 3-branch theorem `chung_lemma`
   together with concrete sharpness witnesses in every regime (`c > p`, `c = p`, `c < p`).

## Main declarations

* `Papers.arxiv_2304_02355.chung_lemma_gt_tendsto`: exact leading-constant asymptotic excess
  vanishing `Tendsto (fun k ↦ max (k ^ p * u k - d / (c - p)) 0) atTop (𝓝 0)` for `c > p`.
* `Papers.arxiv_2304_02355.chung_lemma_gt_eventually`: `ε`-asymptotic bound
  `∀ ε > 0, ∀ᶠ k in atTop, u k ≤ (d / (c - p) + ε) * k ^ (-p)` for `c > p`.
* `Papers.arxiv_2304_02355.chung_lemma_gt_bound`: explicit `k ≥ 1` bound
  `∃ M > 0, ∀ k ≥ 1, u k ≤ M / k ^ p` for `c > p`, proved via
  `ProbabilityTheory.chung_rate_harmonic_bigO`.
* `Papers.arxiv_2304_02355.chung_lemma_gt_isBigO`: `u =O[atTop] (fun k ↦ k ^ (-p))` for `c > p`.
* `Papers.arxiv_2304_02355.chung_lemma_gt`: full `c > p` statement combining the exact leading
  constant, `ε`-eventually bound, and global `k ≥ 1` bound.
* `Papers.arxiv_2304_02355.chung_lemma_eq`: `c = p` regime giving `u k ≤ M * Real.log k / k ^ c`
  for `k ≥ 2` and `u =O[atTop] (fun k ↦ Real.log k / k ^ c)`.
* `Papers.arxiv_2304_02355.chung_lemma_lt`: `c < p` regime giving `u k ≤ M / k ^ c` for `k ≥ 1`
  and `u =O[atTop] (fun k ↦ k ^ (-c))`.
* `Papers.arxiv_2304_02355.chung_lemma`: combined packaging theorem covering `c > p`, `c = p`,
  `c < p`.
* `Papers.arxiv_2304_02355.chung_lemma_gt_sharpness`,
  `Papers.arxiv_2304_02355.chung_lemma_eq_sharpness`,
  `Papers.arxiv_2304_02355.chung_lemma_lt_sharpness`: concrete sharpness witnesses across all
  three regimes.

## Source correspondence

* `\label{app:Ch}` in `ECC2024_Arxiv.tex` (`arXiv:2304.02355v2`,
  Appendix B, lines 705–716, citing Polyak, Chapter 2.2, Lemma 4).

## Formalization notes

None.
-/

public section

open Filter Finset ProbabilityTheory
open scoped Topology

namespace Papers.arxiv_2304_02355

/-! ### Private algebraic and asymptotic helpers -/

/-- For `c > 0`, `t ≥ 0`, and `c * t ≤ 1`, we have `(1 + t) ^ c * (1 - c * t) ≤ 1`. -/
private lemma rpow_one_add_mul_one_sub_le_one {c t : ℝ} (hc : 0 < c) (ht0 : 0 ≤ t)
    (hct : c * t ≤ 1) :
    (1 + t) ^ c * (1 - c * t) ≤ 1 := by
  have h1t_pos : 0 < 1 + t := by linarith
  have h1 : (1 + t) ^ c ≤ Real.exp (c * t) := by
    calc
      (1 + t) ^ c ≤ (Real.exp t) ^ c :=
        Real.rpow_le_rpow h1t_pos.le (by linarith [Real.add_one_le_exp t]) hc.le
      _ = Real.exp (c * t) := by rw [← Real.exp_mul, mul_comm]
  have h2 : 1 - c * t ≤ Real.exp (-(c * t)) := by
    linarith [Real.add_one_le_exp (-(c * t))]
  calc
    (1 + t) ^ c * (1 - c * t)
      ≤ Real.exp (c * t) * Real.exp (-(c * t)) :=
        mul_le_mul h1 h2 (sub_nonneg.mpr hct) (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- Weighted recurrence step for `c ≤ p`: multiplying
`u (k + 1) ≤ (1 - c / k) * u k + d / k ^ (1 + p)` by `(k + 1) ^ c` yields
`(k + 1) ^ c * u (k + 1) ≤ k ^ c * u k + d * 2 ^ c / k ^ (1 + p - c)` whenever `k ≥ 1` and
`c / k ≤ 1`. -/
private lemma chung_pow_mul_step {u : ℕ → ℝ} {c d p : ℝ}
    (hc : 0 < c) (hd : 0 < d) (hu : ∀ k, 0 ≤ u k) {k : ℕ} (hk1 : 1 ≤ k)
    (hck : c / (k : ℝ) ≤ 1)
    (hrec : u (k + 1) ≤ (1 - c / (k : ℝ)) * u k + d / (k : ℝ) ^ (1 + p)) :
    ((k + 1 : ℕ) : ℝ) ^ c * u (k + 1) ≤
      (k : ℝ) ^ c * u k + d * (2 : ℝ) ^ c / (k : ℝ) ^ (1 + p - c) := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  have hinv_pos : (0 : ℝ) < (k : ℝ)⁻¹ := inv_pos.mpr hk_pos
  have hinv_le : (k : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hk1)
  have hsplit : ((k + 1 : ℕ) : ℝ) = (k : ℝ) * (1 + (k : ℝ)⁻¹) := by
    push_cast
    field_simp [hk_pos.ne']
  have hpow_split : ((k + 1 : ℕ) : ℝ) ^ c = (k : ℝ) ^ c * (1 + (k : ℝ)⁻¹) ^ c := by
    rw [hsplit, Real.mul_rpow hk_pos.le (by positivity)]
  have hmul := mul_le_mul_of_nonneg_left hrec (Real.rpow_nonneg hk1_pos.le c)
  have hcontr : (1 + (k : ℝ)⁻¹) ^ c * (1 - c * (k : ℝ)⁻¹) ≤ 1 :=
    rpow_one_add_mul_one_sub_le_one hc hinv_pos.le (by rwa [← div_eq_mul_inv])
  have hterm1 :
      ((k + 1 : ℕ) : ℝ) ^ c * ((1 - c / (k : ℝ)) * u k) ≤ (k : ℝ) ^ c * u k := by
    rw [show ((k + 1 : ℕ) : ℝ) ^ c * ((1 - c / (k : ℝ)) * u k) =
        ((1 + (k : ℝ)⁻¹) ^ c * (1 - c * (k : ℝ)⁻¹)) * ((k : ℝ) ^ c * u k) by
      rw [hpow_split, div_eq_mul_inv]; ring]
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hcontr (mul_nonneg (Real.rpow_nonneg hk_pos.le c) (hu k))
  have hterm2 :
      ((k + 1 : ℕ) : ℝ) ^ c * (d / (k : ℝ) ^ (1 + p)) ≤
        d * (2 : ℝ) ^ c / (k : ℝ) ^ (1 + p - c) := by
    have h2c : (1 + (k : ℝ)⁻¹) ^ c ≤ (2 : ℝ) ^ c :=
      Real.rpow_le_rpow (by positivity) (by linarith) hc.le
    have hkpow : (k : ℝ) ^ c / (k : ℝ) ^ (1 + p) = ((k : ℝ) ^ (1 + p - c))⁻¹ := by
      rw [Real.rpow_sub hk_pos, div_eq_mul_inv, inv_div]
      ring_nf
    rw [show ((k + 1 : ℕ) : ℝ) ^ c * (d / (k : ℝ) ^ (1 + p)) =
        d * (1 + (k : ℝ)⁻¹) ^ c / (k : ℝ) ^ (1 + p - c) by
      rw [hpow_split, div_eq_mul_inv, show (k : ℝ) ^ c * (1 + (k : ℝ)⁻¹) ^ c *
        (d * ((k : ℝ) ^ (1 + p))⁻¹) =
        d * (1 + (k : ℝ)⁻¹) ^ c * ((k : ℝ) ^ c / (k : ℝ) ^ (1 + p)) by
          rw [div_eq_mul_inv]; ring, hkpow, div_eq_mul_inv]]
    gcongr
  linarith [mul_add (((k + 1 : ℕ) : ℝ) ^ c) ((1 - c / (k : ℝ)) * u k) (d / (k : ℝ) ^ (1 + p))]

/-- Finite-prefix positive upper bound on `Finset.Ico a N`. -/
private lemma exists_pos_max_on_Ico (C : ℝ) (f : ℕ → ℝ) (a N : ℕ) :
    ∃ M > 0, C ≤ M ∧ ∀ k ∈ Finset.Ico a N, f k ≤ M := by
  let B : ℝ := max C 1
  let S : Finset ℝ := (Finset.Ico a N).image f ∪ {B}
  have hB : B ∈ S := Finset.mem_union_right _ (Finset.mem_singleton_self B)
  let M : ℝ := S.max' ⟨B, hB⟩
  have hBM : B ≤ M := Finset.le_max' S B hB
  refine ⟨M, lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_right C 1)) hBM,
    (le_max_left C 1).trans hBM, fun k hk ↦ ?_⟩
  exact Finset.le_max' S (f k) (Finset.mem_union_left _ (Finset.mem_image_of_mem f hk))

/-- Asymptotic `=O[atTop]` conversion from a nonnegative pointwise upper bound `u k ≤ M / k ^ q`. -/
private lemma isBigO_of_forall_ge_le_div_rpow {u : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k) {q M : ℝ}
    (hbound : ∀ k ≥ 1, u k ≤ M / (k : ℝ) ^ q) :
    (fun k : ℕ ↦ u k) =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-q)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨M, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk_pos : (0 : ℝ) < k := by positivity
  rw [Real.norm_of_nonneg (hu k), Real.norm_of_nonneg (Real.rpow_nonneg hk_pos.le (-q)),
    Real.rpow_neg hk_pos.le, ← div_eq_mul_inv]
  exact hbound k hk

/-- Derivative-based decay of `(1 - p * t - (1 + t) ^ (-p)) / t` as `t → 0^+`. -/
private lemma tendsto_rpow_neg_remainder_zero (p : ℝ) :
    Tendsto (fun t : ℝ ↦ (1 - p * t - (1 + t) ^ (-p)) / t) (𝓝[>] 0) (𝓝 0) := by
  have hadd : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
  have hrpow : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ (-p)) (-p) 0 := by
    have hr := hadd.rpow_const (p := -p) (Or.inl (by norm_num))
    convert hr using 1
    simp
  have hlin : Tendsto (fun t : ℝ ↦ -((t⁻¹ • ((1 + (0 + t)) ^ (-p) - (1 + 0) ^ (-p))) - (-p)))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (hrpow.tendsto_slope_zero_right.sub_const (-p)).neg
  refine hlin.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [zero_add, add_zero, Real.one_rpow, smul_eq_mul]
  field_simp [ne_of_gt ht]
  ring

/-! ### Supercritical regime (`c > p`) -/

/-- Exact asymptotic leading constant for Chung's lemma in the `c > p` regime:
`Tendsto (fun k ↦ max (k ^ p * u k - d / (c - p)) 0) atTop (𝓝 0)` (holds even without
nonnegativity of `u`). -/
theorem chung_lemma_gt_tendsto {u : ℕ → ℝ} {c d p : ℝ}
    (hd : 0 < d) (hp : 0 < p) (hcp : p < c)
    (hrec : ∃ k₀ ≥ 1, ∀ k ≥ k₀,
      u (k + 1) ≤ (1 - c / (k : ℝ)) * u k + d / (k : ℝ) ^ (1 + p)) :
    Tendsto (fun k : ℕ ↦ max ((k : ℝ) ^ p * u k - d / (c - p)) 0) atTop (𝓝 0) := by
  obtain ⟨k₀, _, hrec_ge⟩ := hrec
  have hcp_pos : 0 < c - p := sub_pos.mpr hcp
  let L : ℝ := d / (c - p)
  have hL_eq : d - c * L = -p * L := by dsimp [L]; field_simp [hcp_pos.ne']; ring
  let w : ℕ → ℝ := fun n ↦ max (u (n + 1) - L / ((n : ℝ) + 1) ^ p) 0
  have hw_nn : ∀ n, 0 ≤ w n := fun n ↦ le_max_right _ _
  let t : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have htop : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have ht_tendsto : Tendsto t atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_inv_atTop_zero.comp htop, Eventually.of_forall fun n ↦ inv_pos.mpr (by positivity)⟩
  let β0 : ℕ → ℝ := fun n ↦ L * ((1 - p * t n - (1 + t n) ^ (-p)) / t n)
  have hβ0_zero : Tendsto β0 atTop (𝓝 0) := by
    have hmul : Tendsto (fun n ↦ L * ((1 - p * t n - (1 + t n) ^ (-p)) / t n))
        atTop (𝓝 (L * 0)) := ((tendsto_rpow_neg_remainder_zero p).comp ht_tendsto).const_mul L
    simpa only [mul_zero] using hmul
  let β : ℕ → ℝ := fun n ↦ max (β0 n) 0
  have hβ_zero : Tendsto β atTop (𝓝 0) := by
    have hmax : Tendsto (fun n ↦ max (β0 n) 0) atTop (𝓝 (max 0 0)) :=
      hβ0_zero.max tendsto_const_nhds
    simpa only [max_self] using hmax
  have hev_c : ∀ᶠ n : ℕ in atTop, c / ((n : ℝ) + 1) ≤ 1 := by
    have hc_zero : Tendsto (fun n : ℕ ↦ c / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop htop
    filter_upwards [hc_zero.eventually (gt_mem_nhds zero_lt_one)] with n hn using hn.le
  have hrec_w : ∀ᶠ n : ℕ in atTop,
      w (n + 1) ≤ (1 - c / ((n : ℝ) + 1)) * w n + β n / ((n : ℝ) + 1) ^ (1 + p) := by
    filter_upwards [eventually_ge_atTop k₀, hev_c] with n hn hcn
    have hsn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hstep := hrec_ge (n + 1) (by omega)
    rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring] at hstep
    have hc_nn : 0 ≤ 1 - c / ((n : ℝ) + 1) := sub_nonneg.mpr hcn
    have hu_le : u (n + 1) ≤ w n + L / ((n : ℝ) + 1) ^ p := by
      linarith [le_max_left (u (n + 1) - L / ((n : ℝ) + 1) ^ p) 0]
    have hsplit_sn : ((n + 1 : ℕ) : ℝ) + 1 = ((n : ℝ) + 1) * (1 + t n) := by
      dsimp [t]; push_cast; field_simp [hsn_pos.ne']
    have hrem_eq :
        (1 - c / ((n : ℝ) + 1)) * (L / ((n : ℝ) + 1) ^ p) + d / ((n : ℝ) + 1) ^ (1 + p) -
          L / (((n + 1 : ℕ) : ℝ) + 1) ^ p =
        β0 n / ((n : ℝ) + 1) ^ (1 + p) := by
      have hpow1p : ((n : ℝ) + 1) ^ (1 + p) = ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ p := by
        rw [Real.rpow_add hsn_pos, Real.rpow_one]
      have hpow_next : (((n + 1 : ℕ) : ℝ) + 1) ^ p = ((n : ℝ) + 1) ^ p * (1 + t n) ^ p := by
        rw [hsplit_sn, Real.mul_rpow hsn_pos.le (by positivity)]
      have hinv_next : (1 + t n) ^ (-p) = ((1 + t n) ^ p)⁻¹ := Real.rpow_neg (by positivity) p
      set s : ℝ := (n : ℝ) + 1
      set P : ℝ := s ^ p
      set Q : ℝ := (1 + t n) ^ p
      have hP_pos : 0 < P := Real.rpow_pos_of_pos hsn_pos p
      have hQ_pos : 0 < Q := Real.rpow_pos_of_pos (by positivity) p
      dsimp [β0]
      rw [hpow1p, hpow_next, hinv_next]
      change (1 - c / s) * (L / P) + d / (s * P) - L / (P * Q) =
        L * ((1 - p * t n - Q⁻¹) / t n) / (s * P)
      have ht_eq : t n = s⁻¹ := rfl
      rw [ht_eq]
      field_simp [hsn_pos.ne', hP_pos.ne', hQ_pos.ne']
      linear_combination Q * hL_eq
    have hdiff : u ((n + 1) + 1) - L / (((n + 1 : ℕ) : ℝ) + 1) ^ p ≤
        (1 - c / ((n : ℝ) + 1)) * w n + β n / ((n : ℝ) + 1) ^ (1 + p) := by
      have h1 := mul_le_mul_of_nonneg_left hu_le hc_nn
      have h2 := div_le_div_of_nonneg_right (le_max_left (β0 n) 0)
        (Real.rpow_nonneg hsn_pos.le (1 + p))
      linarith
    exact max_le hdiff (add_nonneg (mul_nonneg hc_nn (hw_nn n))
      (div_nonneg (le_max_right _ _) (Real.rpow_nonneg hsn_pos.le (1 + p))))
  have hw_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ p * w n) atTop (𝓝 0) :=
    chung_rate_harmonic_littleO hw_nn one_pos hp hcp hβ_zero hrec_w
  have hshift :
      Tendsto (fun n : ℕ ↦ max (((n + 1 : ℕ) : ℝ) ^ p * u (n + 1) - L) 0) atTop (𝓝 0) := by
    refine hw_lim.congr fun n ↦ ?_
    have hsp_pos : (0 : ℝ) < ((n : ℝ) + 1) ^ p := Real.rpow_pos_of_pos (by positivity) p
    dsimp [w]
    rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring,
      mul_max_of_nonneg _ _ hsp_pos.le, mul_zero, mul_sub]
    congr 1
    field_simp [hsp_pos.ne']
  exact (tendsto_add_atTop_iff_nat 1).mp hshift

/-- Eventual `ε`-asymptotic bound for Chung's lemma in the `c > p` regime: for every `ε > 0`,
eventually `u k ≤ (d / (c - p) + ε) * k ^ (-p)` (holds even without nonnegativity of `u`). -/
theorem chung_lemma_gt_eventually {u : ℕ → ℝ} {c d p : ℝ}
    (hd : 0 < d) (hp : 0 < p) (hcp : p < c)
    (hrec : ∃ k₀ ≥ 1, ∀ k ≥ k₀,
      u (k + 1) ≤ (1 - c / (k : ℝ)) * u k + d / (k : ℝ) ^ (1 + p)) :
    ∀ ε > 0, ∀ᶠ k : ℕ in atTop, u k ≤ (d / (c - p) + ε) * (k : ℝ) ^ (-p) := by
  intro ε hε
  have ht := chung_lemma_gt_tendsto hd hp hcp hrec
  filter_upwards [ht.eventually (gt_mem_nhds hε), eventually_ge_atTop 1] with k hk_lt hk1
  have hk_pos : (0 : ℝ) < k := by positivity
  have hkp_pos : (0 : ℝ) < (k : ℝ) ^ p := Real.rpow_pos_of_pos hk_pos p
  have hle : (k : ℝ) ^ p * u k - d / (c - p) ≤ ε := (le_max_left _ _).trans hk_lt.le
  have hdiv : u k ≤ (d / (c - p) + ε) / (k : ℝ) ^ p := by
    rw [le_div_iff₀ hkp_pos, mul_comm]
    linarith
  simpa only [div_eq_mul_inv, Real.rpow_neg hk_pos.le] using hdiv

/-- Global `k ≥ 1` polynomial bound `∃ M > 0, ∀ k ≥ 1, u k ≤ M / k ^ p` for Chung's lemma in
the `c > p` regime, derived via `ProbabilityTheory.chung_rate_harmonic_bigO`. -/
theorem chung_lemma_gt_bound {u : ℕ → ℝ} {c d p : ℝ}
    (hu : ∀ k, 0 ≤ u k) (hd : 0 < d) (hp : 0 < p) (hcp : p < c)
    (hrec : ∃ k₀ ≥ 1, ∀ k ≥ k₀,
      u (k + 1) ≤ (1 - c / (k : ℝ)) * u k + d / (k : ℝ) ^ (1 + p)) :
    ∃ M > 0, ∀ k ≥ 1, u k ≤ M / (k : ℝ) ^ p := by
  obtain ⟨k₀, _, hrec_ge⟩ := hrec
  have hu' : ∀ n, 0 ≤ u (n + 1) := fun n ↦ hu (n + 1)
  have hrec' : ∀ n ≥ k₀ - 1,
      u ((n + 1) + 1) ≤ (1 - c / ((n : ℝ) + 1)) * u (n + 1) + d / ((n : ℝ) + 1) ^ (1 + p) := by
    intro n hn
    have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    simpa only [hcast] using hrec_ge (n + 1) (by omega)
  obtain ⟨M₀, _, hM₀⟩ := chung_rate_harmonic_bigO hu' one_pos hp hcp hd.le hrec'
  refine ⟨max M₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1), fun k hk ↦ ?_⟩
  have hk_pos : (0 : ℝ) < k := by positivity
  have hkp_pos : (0 : ℝ) < (k : ℝ) ^ p := Real.rpow_pos_of_pos hk_pos p
  have hcast : (((k - 1 : ℕ) : ℝ) + 1) = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel hk
  have hbound := hM₀ (k - 1)
  rw [hcast, Nat.sub_add_cancel hk] at hbound
  rw [le_div_iff₀ hkp_pos, mul_comm]
  exact hbound.trans (le_max_left M₀ 1)

/-- Big-O rate `u =O[atTop] (fun k ↦ k ^ (-p))` for Chung's lemma in the `c > p` regime. -/
theorem chung_lemma_gt_isBigO {u : ℕ → ℝ} {c d p : ℝ}
    (hu : ∀ k, 0 ≤ u k) (hd : 0 < d) (hp : 0 < p) (hcp : p < c)
    (hrec : ∃ k₀ ≥ 1, ∀ k ≥ k₀,
      u (k + 1) ≤ (1 - c / (k : ℝ)) * u k + d / (k : ℝ) ^ (1 + p)) :
    (fun k : ℕ ↦ u k) =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-p)) :=
  let ⟨_, _, hbound⟩ := chung_lemma_gt_bound hu hd hp hcp hrec
  isBigO_of_forall_ge_le_div_rpow hu hbound

/-- Combined supercritical (`c > p`) Chung's lemma proving the exact leading-constant `Tendsto`
bound, the `ε`-eventually bound, and the global `k ≥ 1` bound. -/
theorem chung_lemma_gt {u : ℕ → ℝ} {c d p : ℝ}
    (hu : ∀ k, 0 ≤ u k) (hd : 0 < d) (hp : 0 < p) (hcp : p < c)
    (hrec : ∃ k₀ ≥ 1, ∀ k ≥ k₀,
      u (k + 1) ≤ (1 - c / (k : ℝ)) * u k + d / (k : ℝ) ^ (1 + p)) :
    Tendsto (fun k : ℕ ↦ max ((k : ℝ) ^ p * u k - d / (c - p)) 0) atTop (𝓝 0) ∧
      (∀ ε > 0, ∀ᶠ k : ℕ in atTop, u k ≤ (d / (c - p) + ε) * (k : ℝ) ^ (-p)) ∧
      (∃ M > 0, ∀ k ≥ 1, u k ≤ M / (k : ℝ) ^ p) :=
  ⟨chung_lemma_gt_tendsto hd hp hcp hrec,
    chung_lemma_gt_eventually hd hp hcp hrec,
    chung_lemma_gt_bound hu hd hp hcp hrec⟩

/-! ### Critical regime (`c = p`) -/

/-- Critical (`c = p`) Chung's lemma: if `u k ≥ 0`, `c = p > 0`, `d > 0`, and
`u (k + 1) ≤ (1 - c / k) * u k + d / k ^ (1 + p)` for `k ≥ k₀ ≥ 1`, then
`∃ M > 0, ∀ k ≥ 2, u k ≤ M * Real.log k / k ^ c` and
`u =O[atTop] (fun k ↦ Real.log k / k ^ c)`. -/
theorem chung_lemma_eq {u : ℕ → ℝ} {c d p : ℝ}
    (hu : ∀ k, 0 ≤ u k) (hc : 0 < c) (hd : 0 < d) (hcp : c = p)
    (hrec : ∃ k₀ ≥ 1, ∀ k ≥ k₀,
      u (k + 1) ≤ (1 - c / (k : ℝ)) * u k + d / (k : ℝ) ^ (1 + p)) :
    (∃ M > 0, ∀ k ≥ 2, u k ≤ M * Real.log (k : ℝ) / (k : ℝ) ^ c) ∧
      (fun k : ℕ ↦ u k) =O[atTop] (fun k : ℕ ↦ Real.log (k : ℝ) / (k : ℝ) ^ c) := by
  subst hcp
  obtain ⟨k₀, _, hrec_ge⟩ := hrec
  let N : ℕ := max k₀ (max ⌈c⌉₊ 2)
  have hNk₀ : k₀ ≤ N := le_max_left _ _
  have hNc : ⌈c⌉₊ ≤ N := (le_max_left _ _).trans (le_max_right _ _)
  have hN2 : 2 ≤ N := (le_max_right _ _).trans (le_max_right _ _)
  let w : ℕ → ℝ := fun k ↦ (k : ℝ) ^ c * u k
  have hstep : ∀ k ≥ N, w (k + 1) ≤ w k + d * (2 : ℝ) ^ c / (k : ℝ) := by
    intro k hk
    have hck : c / (k : ℝ) ≤ 1 := div_le_one_of_le₀
      ((Nat.le_ceil c).trans (by exact_mod_cast hNc.trans hk)) (by positivity)
    have hraw := chung_pow_mul_step hc hd hu (by omega) hck (hrec_ge k (hNk₀.trans hk))
    rwa [show 1 + c - c = 1 by ring, Real.rpow_one] at hraw
  have hinv_log : ∀ j : ℕ, 2 ≤ j →
      (j : ℝ)⁻¹ ≤ Real.log (j : ℝ) - Real.log ((j - 1 : ℕ) : ℝ) := by
    intro j hj2
    have hj_pos : (0 : ℝ) < j := by positivity
    have hj1_pos : (0 : ℝ) < (j - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
    have hlog := Real.log_le_sub_one_of_pos (div_pos hj1_pos hj_pos)
    have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hdiv_sub : ((j - 1 : ℕ) : ℝ) / (j : ℝ) - 1 = -((j : ℝ)⁻¹) := by
      rw [hcast]; field_simp [hj_pos.ne']; ring
    rw [Real.log_div hj1_pos.ne' hj_pos.ne', hdiv_sub] at hlog
    linarith
  have htele : ∀ k ≥ N, w k ≤ w N + d * (2 : ℝ) ^ c *
      (Real.log ((k - 1 : ℕ) : ℝ) - Real.log ((N - 1 : ℕ) : ℝ)) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hd2_nn : 0 ≤ d * (2 : ℝ) ^ c := mul_nonneg hd.le (Real.rpow_nonneg zero_le_two c)
      have hlog_step := mul_le_mul_of_nonneg_left (hinv_log k (hN2.trans hk)) hd2_nn
      rw [Nat.add_sub_cancel k 1]
      linarith [hstep k hk, div_eq_mul_inv (d * (2 : ℝ) ^ c) (k : ℝ)]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C₀ : ℝ := w N / Real.log 2 + d * (2 : ℝ) ^ c
  have hge_N : ∀ k ≥ N, u k ≤ C₀ * Real.log (k : ℝ) / (k : ℝ) ^ c := by
    intro k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hkc_pos : (0 : ℝ) < (k : ℝ) ^ c := Real.rpow_pos_of_pos hk_pos c
    have hlog2_le : Real.log 2 ≤ Real.log (k : ℝ) :=
      Real.log_le_log zero_lt_two (by exact_mod_cast hN2.trans hk)
    have hlogN1 : 0 ≤ Real.log ((N - 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N - 1))
    have hlogk : Real.log ((k - 1 : ℕ) : ℝ) ≤ Real.log (k : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast Nat.sub_le k 1)
    have hd2_nn : 0 ≤ d * (2 : ℝ) ^ c := mul_nonneg hd.le (Real.rpow_nonneg zero_le_two c)
    have h1 : w k ≤ w N + d * (2 : ℝ) ^ c * Real.log (k : ℝ) :=
      (htele k hk).trans (by nlinarith)
    have h2 : w N ≤ (w N / Real.log 2) * Real.log (k : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
      exact mul_le_mul_of_nonneg_left hlog2_le
        (mul_nonneg (Real.rpow_nonneg (by positivity) c) (hu N))
    rw [le_div_iff₀ hkc_pos, mul_comm (u k)]
    dsimp [C₀]
    linarith
  obtain ⟨M, hM_pos, hC₀M, hpre⟩ :=
    exists_pos_max_on_Ico C₀ (fun k ↦ w k / Real.log (k : ℝ)) 2 N
  have hbound : ∀ k ≥ 2, u k ≤ M * Real.log (k : ℝ) / (k : ℝ) ^ c := by
    intro k hk2
    have hkc_pos : (0 : ℝ) < (k : ℝ) ^ c := Real.rpow_pos_of_pos (by positivity) c
    have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast hk2)
    by_cases hkN : N ≤ k
    · exact (hge_N k hkN).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC₀M hlogk_pos.le) hkc_pos.le)
    · have hwk := hpre k (Finset.mem_Ico.mpr ⟨hk2, Nat.lt_of_not_le hkN⟩)
      rw [div_le_iff₀ hlogk_pos] at hwk
      rw [le_div_iff₀ hkc_pos, mul_comm (u k)]
      exact hwk
  refine ⟨⟨M, hM_pos, hbound⟩, ?_⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨M, ?_⟩
  filter_upwards [eventually_ge_atTop 2] with k hk2
  have hk_pos : (0 : ℝ) < k := by positivity
  have hrhs_nn : 0 ≤ Real.log (k : ℝ) / (k : ℝ) ^ c :=
    div_nonneg (Real.log_pos (by exact_mod_cast hk2)).le (Real.rpow_nonneg hk_pos.le c)
  rw [Real.norm_of_nonneg (hu k), Real.norm_of_nonneg hrhs_nn, mul_div_assoc']
  exact hbound k hk2

/-! ### Subcritical regime (`c < p`) -/

/-- Subcritical (`c < p`) Chung's lemma: if `u k ≥ 0`, `0 < c < p`, `d > 0`, and
`u (k + 1) ≤ (1 - c / k) * u k + d / k ^ (1 + p)` for `k ≥ k₀ ≥ 1`, then
`∃ M > 0, ∀ k ≥ 1, u k ≤ M / k ^ c` and `u =O[atTop] (fun k ↦ k ^ (-c))`. -/
theorem chung_lemma_lt {u : ℕ → ℝ} {c d p : ℝ}
    (hu : ∀ k, 0 ≤ u k) (hc : 0 < c) (hd : 0 < d) (hcp : c < p)
    (hrec : ∃ k₀ ≥ 1, ∀ k ≥ k₀,
      u (k + 1) ≤ (1 - c / (k : ℝ)) * u k + d / (k : ℝ) ^ (1 + p)) :
    (∃ M > 0, ∀ k ≥ 1, u k ≤ M / (k : ℝ) ^ c) ∧
      (fun k : ℕ ↦ u k) =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-c)) := by
  obtain ⟨k₀, _, hrec_ge⟩ := hrec
  let N : ℕ := max k₀ (max ⌈c⌉₊ 1)
  have hNk₀ : k₀ ≤ N := le_max_left _ _
  have hNc : ⌈c⌉₊ ≤ N := (le_max_left _ _).trans (le_max_right _ _)
  have hN1 : 1 ≤ N := (le_max_right _ _).trans (le_max_right _ _)
  let q : ℝ := 1 + p - c
  have hsum : Summable (fun j : ℕ ↦ 1 / (j : ℝ) ^ q) :=
    Real.summable_one_div_nat_rpow.mpr (by dsimp [q]; linarith)
  let w : ℕ → ℝ := fun k ↦ (k : ℝ) ^ c * u k
  have hstep : ∀ k ≥ N, w (k + 1) ≤ w k + d * (2 : ℝ) ^ c * (1 / (k : ℝ) ^ q) := by
    intro k hk
    have hck : c / (k : ℝ) ≤ 1 := div_le_one_of_le₀
      ((Nat.le_ceil c).trans (by exact_mod_cast hNc.trans hk)) (by positivity)
    simpa only [mul_one_div] using
      chung_pow_mul_step hc hd hu (hN1.trans hk) hck (hrec_ge k (hNk₀.trans hk))
  have htele : ∀ k ≥ N, w k ≤ w N + d * (2 : ℝ) ^ c * ∑ j ∈ Finset.Ico N k, (1 / (j : ℝ) ^ q) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [Finset.sum_Ico_succ_top hk, mul_add]
      linarith [hstep k hk]
  let C₀ : ℝ := w N + d * (2 : ℝ) ^ c * ∑' j : ℕ, (1 / (j : ℝ) ^ q)
  have hge_N : ∀ k ≥ N, w k ≤ C₀ := by
    intro k hk
    have hsum_le : ∑ j ∈ Finset.Ico N k, (1 / (j : ℝ) ^ q) ≤ ∑' j : ℕ, (1 / (j : ℝ) ^ q) := by
      calc
        ∑ j ∈ Finset.Ico N k, (1 / (j : ℝ) ^ q)
          ≤ ∑ j ∈ Finset.range k, (1 / (j : ℝ) ^ q) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
              fun j _ _ ↦ by positivity
        _ ≤ ∑' j : ℕ, (1 / (j : ℝ) ^ q) := hsum.sum_le_tsum _ fun j _ ↦ by positivity
    have hd2_nn : 0 ≤ d * (2 : ℝ) ^ c := mul_nonneg hd.le (Real.rpow_nonneg zero_le_two c)
    exact (htele k hk).trans (by dsimp [C₀]; gcongr)
  obtain ⟨M, hM_pos, hC₀M, hpre⟩ := exists_pos_max_on_Ico C₀ w 1 N
  have hbound : ∀ k ≥ 1, u k ≤ M / (k : ℝ) ^ c := by
    intro k hk1
    have hkc_pos : (0 : ℝ) < (k : ℝ) ^ c := Real.rpow_pos_of_pos (by positivity) c
    rw [le_div_iff₀ hkc_pos, mul_comm]
    by_cases hkN : N ≤ k
    · exact (hge_N k hkN).trans hC₀M
    · exact hpre k (Finset.mem_Ico.mpr ⟨hk1, Nat.lt_of_not_le hkN⟩)
  exact ⟨⟨M, hM_pos, hbound⟩, isBigO_of_forall_ge_le_div_rpow hu hbound⟩

/-! ### Combined packaging theorem -/

/-- Chung's lemma covering all three parameter regimes (`c > p`, `c = p`, `c < p`): if `u k ≥ 0`,
`c, d, p > 0`, and `u (k + 1) ≤ (1 - c / k) * u k + d / k ^ (1 + p)` for `k ≥ k₀ ≥ 1`, then
the corresponding supercritical, critical, or subcritical asymptotic bound holds. -/
theorem chung_lemma {u : ℕ → ℝ} {c d p : ℝ}
    (hu : ∀ k, 0 ≤ u k) (hc : 0 < c) (hd : 0 < d) (hp : 0 < p)
    (hrec : ∃ k₀ ≥ 1, ∀ k ≥ k₀,
      u (k + 1) ≤ (1 - c / (k : ℝ)) * u k + d / (k : ℝ) ^ (1 + p)) :
    (p < c →
      Tendsto (fun k : ℕ ↦ max ((k : ℝ) ^ p * u k - d / (c - p)) 0) atTop (𝓝 0) ∧
        (∀ ε > 0, ∀ᶠ k : ℕ in atTop, u k ≤ (d / (c - p) + ε) * (k : ℝ) ^ (-p)) ∧
        (∃ M > 0, ∀ k ≥ 1, u k ≤ M / (k : ℝ) ^ p)) ∧
    (c = p →
      (∃ M > 0, ∀ k ≥ 2, u k ≤ M * Real.log (k : ℝ) / (k : ℝ) ^ c) ∧
        (fun k : ℕ ↦ u k) =O[atTop] (fun k : ℕ ↦ Real.log (k : ℝ) / (k : ℝ) ^ c)) ∧
    (c < p →
      (∃ M > 0, ∀ k ≥ 1, u k ≤ M / (k : ℝ) ^ c) ∧
        (fun k : ℕ ↦ u k) =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-c))) :=
  ⟨fun hpc ↦ chung_lemma_gt hu hd hp hpc hrec,
    fun hcp ↦ chung_lemma_eq hu hc hd hcp hrec,
    fun hcp ↦ chung_lemma_lt hu hc hd hcp hrec⟩

/-! ### Concrete sharpness witnesses across all three regimes -/

private lemma tendsto_nat_div_add_const (a : ℝ) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) / ((k : ℝ) + a)) atTop (𝓝 1) := by
  have h : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (1 + a * (k : ℝ)⁻¹)) atTop (𝓝 (1 / (1 + a * 0))) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div (tendsto_const_nhds.add
      ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul a)) (by norm_num)
  rw [mul_zero, add_zero, div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1, (tendsto_natCast_atTop_atTop.eventually_gt_atTop (-a))]
    with k hk1 hka
  have hk_pos : (0 : ℝ) < k := by positivity
  have hka_ne : (k : ℝ) + a ≠ 0 := by linarith
  field_simp [hk_pos.ne', hka_ne]

private lemma tendsto_nat_rpow_one_mul_inv_add_one :
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (1 : ℝ) * (1 / ((k : ℝ) + 1))) atTop (𝓝 1) :=
  (tendsto_nat_div_add_const 1).congr fun k ↦ by rw [Real.rpow_one, mul_one_div]

private lemma not_eventually_one_div_add_one_le_div_rpow (q : ℝ) (hq : 1 < q) (M : ℝ) :
    ¬ ∀ᶠ k : ℕ in atTop, 1 / ((k : ℝ) + 1) ≤ M / (k : ℝ) ^ q := by
  intro hev
  have hpos : ∀ᶠ k : ℕ in atTop, (1 : ℝ) / 2 < (k : ℝ) / ((k : ℝ) + 1) :=
    (tendsto_nat_div_add_const 1).eventually (lt_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1))
  have hrpow_top : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (q - 1)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hq)).comp tendsto_natCast_atTop_atTop
  obtain ⟨k, hk1, hbound, hhalf, hbig⟩ := (eventually_ge_atTop 1 |>.and (hev.and
    (hpos.and (hrpow_top.eventually_gt_atTop (2 * max M 1))))).exists
  have hk_pos : (0 : ℝ) < k := by positivity
  have hkq_pos : (0 : ℝ) < (k : ℝ) ^ q := Real.rpow_pos_of_pos hk_pos q
  have h1 : (k : ℝ) ^ q / ((k : ℝ) + 1) ≤ M := by
    have := mul_le_mul_of_nonneg_right hbound hkq_pos.le
    rwa [div_mul_cancel₀ _ hkq_pos.ne', one_div_mul_eq_div] at this
  have h2 : (k : ℝ) ^ q / ((k : ℝ) + 1) = (k : ℝ) ^ (q - 1) * ((k : ℝ) / ((k : ℝ) + 1)) := by
    rw [Real.rpow_sub hk_pos, Real.rpow_one]
    field_simp [hk_pos.ne', (by positivity : (k : ℝ) + 1 ≠ 0)]
  have h3 : (k : ℝ) ^ (q - 1) * (1 / 2) < (k : ℝ) ^ q / ((k : ℝ) + 1) := by
    rw [h2]; exact mul_lt_mul_of_pos_left hhalf (Real.rpow_pos_of_pos hk_pos (q - 1))
  linarith [le_max_left M 1]

/-- Sharpness witness for the `c > p` regime: with `c = 3`, `p = 1`, `d = 2`, the sequence
`u k = 1 / (k + 1)` satisfies `0 ≤ u k` and the recurrence for all `k ≥ 1`, attains the exact
leading constant `d / (c - p) = 1` (`k * u k → 1`), cannot satisfy `u k ≤ L / k` eventually for
any `L < d / (c - p)`, and cannot decay at any faster power rate `O(k ^ (-q))` with `q > 1`. -/
theorem chung_lemma_gt_sharpness :
    ∃ u : ℕ → ℝ, (∀ k, 0 ≤ u k) ∧
      (∀ k ≥ 1, u (k + 1) ≤ (1 - 3 / (k : ℝ)) * u k + 2 / (k : ℝ) ^ ((1 : ℝ) + 1)) ∧
      Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (1 : ℝ) * u k) atTop (𝓝 ((2 : ℝ) / (3 - 1))) ∧
      (∀ L < (2 : ℝ) / (3 - 1), ∀ᶠ k : ℕ in atTop, L * (k : ℝ) ^ (-(1 : ℝ)) < u k) ∧
      (∀ q > (1 : ℝ), ∀ M : ℝ, ¬ ∀ᶠ k : ℕ in atTop, u k ≤ M / (k : ℝ) ^ q) := by
  let u : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  refine ⟨u, fun k ↦ by positivity, ?_, ?_, ?_, fun q hq M ↦
      not_eventually_one_div_add_one_le_div_rpow q hq M⟩
  · intro k hk1
    have hk_pos : (0 : ℝ) < k := by positivity
    dsimp [u]
    push_cast
    rw [← sub_nonneg, show (k : ℝ) ^ ((1 : ℝ) + 1) = (k : ℝ) ^ 2 by norm_num,
      show (1 - 3 / (k : ℝ)) * (1 / ((k : ℝ) + 1)) + 2 / (k : ℝ) ^ 2 - 1 / ((k : ℝ) + 1 + 1) =
        4 / ((k : ℝ) ^ 2 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) by field_simp [hk_pos.ne']; ring]
    positivity
  · simpa only [show (2 : ℝ) / (3 - 1) = 1 by norm_num] using tendsto_nat_rpow_one_mul_inv_add_one
  · intro L hL
    have hL1 : L < 1 := by norm_num at hL; exact hL
    filter_upwards [tendsto_nat_rpow_one_mul_inv_add_one.eventually (lt_mem_nhds hL1),
      eventually_ge_atTop 1] with k hk_lt hk1
    have hk_pos : (0 : ℝ) < k := by positivity
    rw [Real.rpow_neg hk_pos.le, Real.rpow_one, ← div_eq_mul_inv, div_lt_iff₀ hk_pos]
    simpa only [Real.rpow_one, mul_comm] using hk_lt

/-- Sharpness witness for the `c = p` regime: with `c = p = 1` and `d = 2`, the sequence
`u k = Real.log (k + 2) / (k + 2)` satisfies `0 ≤ u k` and the recurrence for all `k ≥ 1`,
attains the exact `k ^ (-1) * Real.log k` asymptotic rate, and cannot satisfy `u k ≤ M / k`
eventually for any `M`. -/
theorem chung_lemma_eq_sharpness :
    ∃ u : ℕ → ℝ, (∀ k, 0 ≤ u k) ∧
      (∀ k ≥ 1, u (k + 1) ≤ (1 - 1 / (k : ℝ)) * u k + 2 / (k : ℝ) ^ ((1 : ℝ) + 1)) ∧
      Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (1 : ℝ) * u k / Real.log (k : ℝ)) atTop (𝓝 1) ∧
      (∀ M : ℝ, ¬ ∀ᶠ k : ℕ in atTop, u k ≤ M / (k : ℝ) ^ (1 : ℝ)) := by
  let u : ℕ → ℝ := fun k ↦ Real.log ((k : ℝ) + 2) / ((k : ℝ) + 2)
  refine ⟨u, fun k ↦ div_nonneg (Real.log_nonneg (by linarith)) (by positivity), ?_, ?_, ?_⟩
  · intro k hk1
    have hk_pos : (0 : ℝ) < k := by positivity
    have hx_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hx1_pos : (0 : ℝ) < (k : ℝ) + 3 := by positivity
    dsimp [u]; push_cast
    rw [show (k : ℝ) ^ ((1 : ℝ) + 1) = (k : ℝ) ^ 2 by norm_num]
    have hlog_step : Real.log ((k : ℝ) + 3) ≤ Real.log ((k : ℝ) + 2) + ((k : ℝ) + 2)⁻¹ := by
      have hdiv := Real.log_le_sub_one_of_pos (div_pos hx1_pos hx_pos)
      rw [Real.log_div hx1_pos.ne' hx_pos.ne'] at hdiv
      linarith [show ((k : ℝ) + 3) / ((k : ℝ) + 2) - 1 = ((k : ℝ) + 2)⁻¹ by
        field_simp [hx_pos.ne']; ring]
    have hlog_ub : Real.log ((k : ℝ) + 2) ≤ ((k : ℝ) + 5) / 3 := by
      have h3 : Real.log 3 ≤ 2 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
      have hdiv3 := Real.log_le_sub_one_of_pos (by positivity : 0 < ((k : ℝ) + 2) / 3)
      rw [Real.log_div hx_pos.ne' (by norm_num)] at hdiv3
      linarith
    have hnum_pos :
        0 ≤ (k : ℝ) ^ 2 + 10 * (k : ℝ) + 12 - 3 * (k : ℝ) * Real.log ((k : ℝ) + 2) := by
      linarith [mul_le_mul_of_nonneg_left hlog_ub (by positivity : 0 ≤ 3 * (k : ℝ))]
    have hstep1 : Real.log ((k : ℝ) + 3) / ((k : ℝ) + 3) ≤
        (((k : ℝ) + 2) * Real.log ((k : ℝ) + 2) + 1) / (((k : ℝ) + 2) * ((k : ℝ) + 3)) := by
      calc Real.log ((k : ℝ) + 3) / ((k : ℝ) + 3)
          ≤ (Real.log ((k : ℝ) + 2) + ((k : ℝ) + 2)⁻¹) / ((k : ℝ) + 3) :=
            div_le_div_of_nonneg_right hlog_step hx1_pos.le
        _ = _ := by field_simp [hx_pos.ne', hx1_pos.ne']
    have hstep2 :
        (((k : ℝ) + 2) * Real.log ((k : ℝ) + 2) + 1) / (((k : ℝ) + 2) * ((k : ℝ) + 3)) ≤
          (1 - 1 / (k : ℝ)) * (Real.log ((k : ℝ) + 2) / ((k : ℝ) + 2)) + 2 / (k : ℝ) ^ 2 := by
      rw [← sub_nonneg, show (1 - 1 / (k : ℝ)) * (Real.log ((k : ℝ) + 2) / ((k : ℝ) + 2)) +
          2 / (k : ℝ) ^ 2 -
          (((k : ℝ) + 2) * Real.log ((k : ℝ) + 2) + 1) / (((k : ℝ) + 2) * ((k : ℝ) + 3)) =
          ((k : ℝ) ^ 2 + 10 * (k : ℝ) + 12 - 3 * (k : ℝ) * Real.log ((k : ℝ) + 2)) /
            ((k : ℝ) ^ 2 * ((k : ℝ) + 2) * ((k : ℝ) + 3)) by
        field_simp [hk_pos.ne', hx_pos.ne', hx1_pos.ne']; ring]
      exact div_nonneg hnum_pos (by positivity)
    simpa only [show (k : ℝ) + 1 + 2 = (k : ℝ) + 3 by ring] using hstep1.trans hstep2
  · have hlog_top : Tendsto (fun k : ℕ ↦ Real.log (k : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hratio2 : Tendsto (fun k : ℕ ↦ Real.log ((k : ℝ) + 2) / Real.log (k : ℝ)) atTop (𝓝 1) := by
      have harg : Tendsto (fun k : ℕ ↦ 1 + (2 : ℝ) / (k : ℝ)) atTop (𝓝 1) := by
        simpa only [add_zero] using tendsto_const_nhds.add
          ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
      have hcorr : Tendsto (fun k : ℕ ↦ Real.log (1 + 2 / (k : ℝ))) atTop (𝓝 0) := by
        have hcomp := (Real.continuousAt_log one_ne_zero).tendsto.comp harg
        rw [Real.log_one] at hcomp
        exact hcomp.congr fun _ ↦ rfl
      have hquot : Tendsto (fun k : ℕ ↦ 1 + Real.log (1 + 2 / (k : ℝ)) / Real.log (k : ℝ))
          atTop (𝓝 1) := by
        simpa only [add_zero] using tendsto_const_nhds.add (hcorr.div_atTop hlog_top)
      refine hquot.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with k hk2
      have hk_pos : (0 : ℝ) < k := by positivity
      have hlogk_ne : Real.log (k : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hk2)).ne'
      rw [show (k : ℝ) + 2 = (k : ℝ) * (1 + 2 / (k : ℝ)) by field_simp [hk_pos.ne'],
        Real.log_mul hk_pos.ne' (by positivity), add_div, div_self hlogk_ne]
    have hprod := (tendsto_nat_div_add_const 2).mul hratio2
    rw [one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k _
    dsimp [u]; rw [Real.rpow_one]; ring
  · intro M hev
    have hlog_top : Tendsto (fun k : ℕ ↦ Real.log ((k : ℝ) + 2)) atTop atTop :=
      Real.tendsto_log_atTop.comp
        (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
    obtain ⟨k, hk2, hbound, hbig⟩ := (eventually_ge_atTop 2 |>.and (hev.and
      (hlog_top.eventually_gt_atTop (2 * max M 1)))).exists
    have hk_pos : (0 : ℝ) < k := by positivity
    have h1 : (k : ℝ) * Real.log ((k : ℝ) + 2) / ((k : ℝ) + 2) ≤ M := by
      dsimp [u] at hbound; rw [Real.rpow_one] at hbound
      have := mul_le_mul_of_nonneg_right hbound hk_pos.le
      rw [div_mul_cancel₀ _ hk_pos.ne'] at this
      linarith [show (k : ℝ) * Real.log ((k : ℝ) + 2) / ((k : ℝ) + 2) =
        Real.log ((k : ℝ) + 2) / ((k : ℝ) + 2) * (k : ℝ) by ring]
    have hhalf : (1 : ℝ) / 2 ≤ (k : ℝ) / ((k : ℝ) + 2) := by
      rw [le_div_iff₀ (by positivity)]
      linarith [show (2 : ℝ) ≤ k by exact_mod_cast hk2]
    have hlog_nn : 0 ≤ Real.log ((k : ℝ) + 2) := Real.log_nonneg (by linarith [hk_pos])
    have h2 := mul_le_mul_of_nonneg_right hhalf hlog_nn
    linarith [show (k : ℝ) / ((k : ℝ) + 2) * Real.log ((k : ℝ) + 2) =
      (k : ℝ) * Real.log ((k : ℝ) + 2) / ((k : ℝ) + 2) by ring, le_max_left M 1]

/-- Sharpness witness for the `c < p` regime: with `c = 1`, `p = 2`, `d = 2`, the sequence
`u k = 1 / (k + 1)` satisfies `0 ≤ u k` and the recurrence for all `k ≥ 1`, decays strictly at
rate `k ^ (-1)` (`k * u k → 1`), and fails to satisfy `O(k ^ (-q))` for any `q > 1` (in
particular, it does not attain `O(k ^ (-2))`). -/
theorem chung_lemma_lt_sharpness :
    ∃ u : ℕ → ℝ, (∀ k, 0 ≤ u k) ∧
      (∀ k ≥ 1, u (k + 1) ≤ (1 - 1 / (k : ℝ)) * u k + 2 / (k : ℝ) ^ ((1 : ℝ) + 2)) ∧
      Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (1 : ℝ) * u k) atTop (𝓝 1) ∧
      (∀ q > (1 : ℝ), ∀ M : ℝ, ¬ ∀ᶠ k : ℕ in atTop, u k ≤ M / (k : ℝ) ^ q) := by
  let u : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  refine ⟨u, fun k ↦ by positivity, ?_, tendsto_nat_rpow_one_mul_inv_add_one,
    fun q hq M ↦ not_eventually_one_div_add_one_le_div_rpow q hq M⟩
  intro k hk1
  have hk_pos : (0 : ℝ) < k := by positivity
  dsimp [u]
  push_cast
  rw [← sub_nonneg, show (k : ℝ) ^ ((1 : ℝ) + 2) = (k : ℝ) ^ 3 by norm_num,
    show (1 - 1 / (k : ℝ)) * (1 / ((k : ℝ) + 1)) + 2 / (k : ℝ) ^ 3 - 1 / ((k : ℝ) + 1 + 1) =
      2 * (3 * (k : ℝ) + 2) / ((k : ℝ) ^ 3 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) by
    field_simp [hk_pos.ne']; ring]
  positivity

end Papers.arxiv_2304_02355
