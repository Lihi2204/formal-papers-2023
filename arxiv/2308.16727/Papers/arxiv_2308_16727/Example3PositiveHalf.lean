module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muneya Matsui, Toshiro Watanabe, "On
   convolution closure properties of subexponentiality approaching from densities",
   arXiv:2308.16727, https://arxiv.org/abs/2308.16727. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.ExtremeValue.Subexponential.Defs
public import Papers.arxiv_2308_16727.Example3Profiles

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2308_16727.PiecewiseLinearHelpers

/-!
# Example 3 Positive-Half Subexponentiality and Non-Almost-Decreasingness (`arXiv:2308.16727`)

Establishes the positive-half tail properties of the Example 3 densities from Muneya Matsui and
Toshiro Watanabe, *On convolution closure properties of subexponentiality approaching from
densities* (`arXiv:2308.16727`):

* `ex3H` is antitone on `[0, ∞)` and lies in `𝒜 ⊆ 𝒟` (`antitoneOn_ex3H`,
  `isAsymptoticNonIncreasing_ex3H`, `isAlmostDecreasing_ex3H`).
* `ex3FPlus ε` is not almost decreasing (`not_isAlmostDecreasing_ex3FPlus` for `0 < ε`).
* `ex3FPlus ε` (`0 ≤ ε < 2 / 3`), `ex3G ε` (`0 ≤ ε`), and `ex3H` all belong to `ℒ ∩ 𝒮`, yielding
  the positive-half `𝒮 ∩ 𝒟^c` witness `example3_fPlus_subexp_not_ald`.

## Source correspondence

Corresponds to the monotonicity, long-tailedness, and positive-half subexponentiality steps of
Section 3, Example 3 (, , , `main.tex`,
lines 1170–1342) of `main.tex` (`arXiv:2308.16727`).

## Formalization Notes

* At `main.tex` line 1214, the insensitivity scale is printed as
  $\alpha(x) = e^{-n} n^{-\delta}$, whereas the proof (`main.tex` line 1221) and the matching
  step for $g$ (`main.tex` line 1301) use $\alpha(x) = e^n n^{-\delta}$ (so that
  $\alpha(x) \to \infty$); we use the intended growing scale $\alpha_n = e^n n^{-\delta}$.
* At `main.tex` line 1262, the slope of $g$ on $\mathrm{I}_{n,3}$ is printed as $f'(x)$ rather
  than $f_+'(x)$, and at `main.tex` line 1301 $f$ refers to $f_+$.
* At `main.tex` line 1299, $2 J_1(x) + J_2(x) \sim g(x)$ omits the factor $2$ on $g(x)$.
-/

public section

open MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory Filter Set
open scoped Topology Convolution ENNReal MeasureTheory

namespace Papers.arxiv_2308_16727

/-! ### 1. Monotonicity of `ex3H` ($\mathcal{A}, \mathcal{D}$) and
Non-Almost-Decreasingness of `ex3FPlus` ($\mathcal{D}^c$) -/

section Monotonicity

private lemma exp_succ_eq (n : ℕ) :
    Real.exp ((n + 1 : ℕ) : ℝ) = Real.exp 1 * Real.exp (n : ℝ) := by
  rw [← Real.exp_add]; congr 1; push_cast; ring

private lemma rpow_neg_nat_eq {x : ℝ} (hx : 0 ≤ x) (k : ℕ) : (x ^ k)⁻¹ = x ^ (-(k : ℝ)) := by
  rw [Real.rpow_neg hx, Real.rpow_natCast]

private lemma log_nat_ge_eleven_eighths {n : ℕ} (hn : 4 ≤ n) :
    (11 / 8 : ℝ) < Real.log (n : ℝ) :=
  (by linarith [Real.log_four_eq, Real.log_two_gt_d9] : (11 / 8 : ℝ) < Real.log 4).trans_le
    (Real.log_le_log (by norm_num) (by exact_mod_cast hn))

private lemma ex3RawH_of_mem_Icc_12 {n : ℕ} (hn : 4 ≤ n) {x : ℝ}
    (hx : x ∈ Icc (ex3A n) (ex3A2 n)) : ex3RawH x = ex3V n := by
  rw [ex3RawH_eq_block]
  rcases le_total x (ex3A1 n) with h1 | h1
  · rw [ex3BlockRaw_of_mem_Icc_1 _ hn ⟨hx.1, h1⟩, segLerp_const]
  · rw [ex3BlockRaw_of_mem_Icc_2 _ hn ⟨h1, hx.2⟩, segLerp_const]

private lemma ex3RawH_of_mem_Icc_3 {n : ℕ} (hn : 4 ≤ n) {x : ℝ}
    (hx : x ∈ Icc (ex3A2 n) (ex3A (n + 1))) :
    ex3RawH x = segLerp (ex3A2 n) (ex3A (n + 1)) (ex3V n) (ex3V (n + 1)) x := by
  rw [ex3RawH_eq_block, ex3BlockRaw_of_mem_Icc_3 _ hn hx]

private lemma ex3RawH_bounds_on_block {n : ℕ} (hn : 4 ≤ n) {x : ℝ}
    (hx : x ∈ Icc (ex3A n) (ex3A (n + 1))) : ex3V (n + 1) ≤ ex3RawH x ∧ ex3RawH x ≤ ex3V n := by
  have hanti : ex3V (n + 1) ≤ ex3V n := ex3V_anti (by omega) (Nat.le_succ n)
  rcases le_total x (ex3A2 n) with hle | hge
  · rw [ex3RawH_of_mem_Icc_12 hn ⟨hx.1, hle⟩]; exact ⟨hanti, le_rfl⟩
  · rw [ex3RawH_of_mem_Icc_3 hn ⟨hge, hx.2⟩]
    exact ⟨by simpa only [min_eq_right hanti] using
        segLerp_ge_min (ex3A2_lt_ex3A_succ n) (va := ex3V n) (vb := ex3V (n + 1)) ⟨hge, hx.2⟩,
      by simpa only [max_eq_left hanti] using
        segLerp_le_max (ex3A2_lt_ex3A_succ n) (va := ex3V n) (vb := ex3V (n + 1)) ⟨hge, hx.2⟩⟩

/-- `ex3RawH` is antitone on `[0, ∞)`. -/
theorem antitoneOn_ex3RawH : AntitoneOn ex3RawH (Ici 0) := by
  intro x hx y hy hxy
  by_cases hxe : x ≤ ex3A 4
  · rw [ex3RawH_eq_block, ex3BlockRaw_of_mem_Icc_init _ ⟨hx, hxe⟩, ← ex3RawH_eq_block]
    by_cases hye : y ≤ ex3A 4
    · rw [ex3RawH_eq_block, ex3BlockRaw_of_mem_Icc_init _ ⟨hy, hye⟩]
    · obtain ⟨n, hn, hyn⟩ :=
        exists_block_mem_Ioc strictMono_ex3A tendsto_ex3A_atTop 4 (not_le.mp hye)
      exact (ex3RawH_bounds_on_block hn (Ioc_subset_Icc_self hyn)).2.trans
        (ex3V_anti (by omega) hn)
  · obtain ⟨m, hm, hxm⟩ :=
      exists_block_mem_Ioc strictMono_ex3A tendsto_ex3A_atTop 4 (not_le.mp hxe)
    obtain ⟨n, hn, hyn⟩ :=
      exists_block_mem_Ioc strictMono_ex3A tendsto_ex3A_atTop 4 ((not_le.mp hxe).trans_le hxy)
    have hmn : m ≤ n := by by_contra! hlt; linarith [strictMono_ex3A.monotone hlt, hxm.1, hyn.2]
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · rcases le_total x (ex3A2 m) with hx2 | h2x
      · rw [ex3RawH_of_mem_Icc_12 hm ⟨hxm.1.le, hx2⟩]
        exact (ex3RawH_bounds_on_block hm (Ioc_subset_Icc_self hyn)).2
      · rw [ex3RawH_of_mem_Icc_3 hm ⟨h2x, hxm.2⟩, ex3RawH_of_mem_Icc_3 hm ⟨h2x.trans hxy, hyn.2⟩]
        exact segLerp_antitoneOn (ex3A2_lt_ex3A_succ m) (ex3V_anti (by omega) (Nat.le_succ m))
          ⟨h2x, hxm.2⟩ ⟨h2x.trans hxy, hyn.2⟩ hxy
    · exact ((ex3RawH_bounds_on_block hn (Ioc_subset_Icc_self hyn)).2.trans
        (ex3V_anti (by omega) hlt)).trans (ex3RawH_bounds_on_block hm (Ioc_subset_Icc_self hxm)).1

/-- `ex3H` is antitone on `[0, ∞)`. -/
theorem antitoneOn_ex3H : AntitoneOn ex3H (Ici 0) := fun _ hx _ hy hxy ↦ by
  rw [ex3H_def, ex3H_def, normalizeDensity_def, normalizeDensity_def]
  exact mul_le_mul_of_nonneg_left (antitoneOn_ex3RawH hx hy hxy)
    (inv_nonneg.mpr integral_ex3RawH_pos.le)

/-- `ex3H` belongs to the asymptotically non-increasing class `𝒜`. -/
theorem isAsymptoticNonIncreasing_ex3H : IsAsymptoticNonIncreasing ex3H :=
  IsAsymptoticNonIncreasing.of_antitoneOn isPosProbDensity_ex3H.isProbDensity.nonneg zero_lt_one
    (fun _ hx ↦ ex3H_pos (zero_le_one.trans hx))
    (antitoneOn_ex3H.mono (Ici_subset_Ici.mpr zero_le_one))

/-- `ex3H` belongs to the almost decreasing class `𝒟`. -/
theorem isAlmostDecreasing_ex3H : IsAlmostDecreasing ex3H :=
  isAsymptoticNonIncreasing_ex3H.isAlmostDecreasing

/-- `ex3FPlus ε` is not almost decreasing (`ex3FPlus ε ∉ 𝒟`) when `0 < ε`, since
`ex3FPlus ε (a_{n,2}) / ex3FPlus ε (a_{n,1}) = n^ε → ∞`. -/
theorem not_isAlmostDecreasing_ex3FPlus {ε : ℝ} (hε0 : 0 < ε) :
    ¬ IsAlmostDecreasing (ex3FPlus ε) := by
  refine not_isAlmostDecreasing_of_ratio_atTop (x := ex3A1) (y := fun n ↦ ex3A2 n - ex3A1 n)
    (tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨4, fun _ hn ↦ (ex3A_lt_ex3A1 hn).le⟩)
      tendsto_ex3A_atTop)
    (eventually_atTop.mpr ⟨4, fun _ hn ↦ sub_pos.mpr (ex3A1_lt_ex3A2 hn)⟩)
    (eventually_atTop.mpr ⟨4, fun n hn ↦
      ex3FPlus_pos hε0.le ((ex3A_pos n).trans (ex3A_lt_ex3A1 hn)).le⟩) ?_
  have hpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ε) atTop atTop :=
    (tendsto_rpow_atTop hε0).comp tendsto_natCast_atTop_atTop
  refine hpow.congr' ?_
  filter_upwards [eventually_ge_atTop 4] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc_ne : (∫ t, ex3RawFPlus ε t)⁻¹ ≠ 0 := (inv_pos.mpr (integral_ex3RawFPlus_pos hε0.le)).ne'
  rw [add_sub_cancel, ex3FPlus_def, ex3FPlus_def, normalizeDensity_def, normalizeDensity_def,
    mul_div_mul_left _ _ hc_ne, ex3RawFPlus_ex3A2 ε hn, ex3RawFPlus_ex3A1 ε hn, ex3V_def,
    ex3W_def, mul_div_mul_left _ _ (Real.exp_pos _).ne', rpow_neg_nat_eq hn_pos.le 2,
    Nat.cast_ofNat, ← Real.rpow_sub hn_pos]
  congr 1; ring

end Monotonicity

/-! ### 2. Long-Tailedness ($\mathcal{L}$) and Subexponentiality ($\mathcal{S}$) on
$\mathbb{R}_+$ -/

section SubexponentialPositiveHalf

private noncomputable def ex3Lip (n : ℕ) : ℝ :=
  8 * Real.exp (-2 * (n : ℝ)) * ((n : ℝ) ^ 2)⁻¹ * Real.log (n : ℝ)

private lemma ex3Lip_nonneg {n : ℕ} (hn : 2 ≤ n) : 0 ≤ ex3Lip n := by
  dsimp only [ex3Lip]
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  positivity

private lemma ex3Lip_succ_le {m : ℕ} (hm : 2 ≤ m) : ex3Lip (m + 1) ≤ ex3Lip m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
  have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hlog_succ : Real.log ((m + 1 : ℕ) : ℝ) ≤ 2 * Real.log (m : ℝ) := by
    calc Real.log ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m : ℝ) ^ 2) :=
          Real.log_le_log (by positivity) (by push_cast; nlinarith)
      _ = 2 * Real.log (m : ℝ) := by rw [Real.log_pow]; norm_num
  have hexp2 : (2 : ℝ) ≤ Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_one_gt_two]
  have hexp_succ :
      Real.exp (-2 * ((m + 1 : ℕ) : ℝ)) ≤ (1 / 2 : ℝ) * Real.exp (-2 * (m : ℝ)) := by
    rw [show Real.exp (-2 * ((m + 1 : ℕ) : ℝ)) = Real.exp (-2) * Real.exp (-2 * (m : ℝ)) by
      rw [← Real.exp_add]; congr 1; push_cast; ring]
    exact mul_le_mul_of_nonneg_right
      (by rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) hexp2) (Real.exp_pos _).le
  have hinv_succ : (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ ((m : ℝ) ^ 2)⁻¹ :=
    inv_anti₀ (pow_pos hm_pos 2) (pow_le_pow_left₀ hm_pos.le (by exact_mod_cast Nat.le_succ m) 2)
  dsimp only [ex3Lip]
  calc 8 * Real.exp (-2 * ((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ *
        Real.log ((m + 1 : ℕ) : ℝ)
      ≤ 8 * ((1 / 2 : ℝ) * Real.exp (-2 * (m : ℝ))) * ((m : ℝ) ^ 2)⁻¹ *
          (2 * Real.log (m : ℝ)) := by gcongr
    _ = 8 * Real.exp (-2 * (m : ℝ)) * ((m : ℝ) ^ 2)⁻¹ * Real.log (m : ℝ) := by ring

private lemma ex3Lip_anti {m k : ℕ} (hm : 2 ≤ m) (hmk : m ≤ k) : ex3Lip k ≤ ex3Lip m := by
  induction hmk with
  | refl => exact le_rfl
  | @step k hk ih => exact (ex3Lip_succ_le (hm.trans hk)).trans ih

private lemma segLerp_lip_ex3Lip {m : ℕ} (hm : 4 ≤ m) {a b va vb : ℝ} (hab : a < b)
    (hnum : |vb - va| ≤ ex3V m) (hden : Real.exp (m : ℝ) / (8 * Real.log (m : ℝ)) ≤ b - a)
    (u v : ℝ) : |segLerp a b va vb u - segLerp a b va vb v| ≤ ex3Lip m * |u - v| := by
  refine (abs_segLerp_sub_le _ _ _ _ u v).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  have hlog : 0 < Real.log (m : ℝ) := by linarith [log_nat_ge_eleven_eighths hm]
  rw [abs_div, abs_of_pos (sub_pos.mpr hab)]
  refine (div_le_div₀ (ex3V_nonneg m) hnum (by positivity) hden).trans_eq ?_
  dsimp only [ex3Lip]; rw [ex3V_def, div_div_eq_mul_div, div_eq_mul_inv, ← Real.exp_neg]
  have hexp : Real.exp (-(m : ℝ)) * Real.exp (-(m : ℝ)) = Real.exp (-2 * (m : ℝ)) := by
    rw [← Real.exp_add]; congr 1; ring
  linear_combination (8 * ((m : ℝ) ^ 2)⁻¹ * Real.log (m : ℝ)) * hexp

private lemma ex3BlockRaw_lipschitz_block {midVal : ℕ → ℝ}
    (hmid_diff : ∀ n ≥ 4, |midVal n - ex3V n| ≤ ex3V n) {m : ℕ} (hm : 4 ≤ m) :
    ∀ u ∈ Icc (ex3A m) (ex3A (m + 1)), ∀ v ∈ Icc (ex3A m) (ex3A (m + 1)),
      |ex3BlockRaw midVal u - ex3BlockRaw midVal v| ≤ ex3Lip m * |u - v| := by
  have hlog1 : (1 : ℝ) ≤ Real.log (m : ℝ) := by linarith [log_nat_ge_eleven_eighths hm]
  have hden8 : ∀ {d : ℝ}, (1 / 8 : ℝ) * Real.exp (m : ℝ) ≤ d →
      Real.exp (m : ℝ) / (8 * Real.log (m : ℝ)) ≤ d := fun hd ↦ by
    refine le_trans ?_ hd; rw [div_le_iff₀ (by positivity)]; nlinarith [Real.exp_pos (m : ℝ)]
  have hv_diff : |ex3V (m + 1) - ex3V m| ≤ ex3V m := by
    rw [abs_of_nonpos (sub_nonpos.mpr (ex3V_anti (by omega) (Nat.le_succ m))), neg_sub]
    linarith [ex3V_nonneg (m + 1)]
  refine abs_sub_le_of_Icc_union (ex3A_lt_ex3A2 hm).le (ex3A2_lt_ex3A_succ m).le
    (abs_sub_le_of_Icc_union (ex3A_lt_ex3A1 hm).le (ex3A1_lt_ex3A2 hm).le
      (fun u hu v hv ↦ by
        rw [ex3BlockRaw_of_mem_Icc_1 midVal hm hu, ex3BlockRaw_of_mem_Icc_1 midVal hm hv]
        exact segLerp_lip_ex3Lip hm (ex3A_lt_ex3A1 hm) (hmid_diff m hm)
          (by
            rw [ex3A1_sub_ex3A]
            exact div_le_div_of_nonneg_left (Real.exp_pos _).le
              (by linarith : (0 : ℝ) < Real.log (m : ℝ)) (by linarith)) u v)
      (fun u hu v hv ↦ by
        rw [ex3BlockRaw_of_mem_Icc_2 midVal hm hu, ex3BlockRaw_of_mem_Icc_2 midVal hm hv]
        exact segLerp_lip_ex3Lip hm (ex3A1_lt_ex3A2 hm)
          ((abs_sub_comm (ex3V m) (midVal m)).trans_le (hmid_diff m hm))
          (hden8 (ex3A2_sub_ex3A1_lb hm)) u v))
    (fun u hu v hv ↦ by
      rw [ex3BlockRaw_of_mem_Icc_3 midVal hm hu, ex3BlockRaw_of_mem_Icc_3 midVal hm hv]
      exact segLerp_lip_ex3Lip hm (ex3A2_lt_ex3A_succ m) hv_diff
        (hden8 (by
          rw [ex3A_succ_sub_ex3A2]
          exact mul_le_mul_of_nonneg_right
            (by linarith [Real.exp_one_gt_two]) (Real.exp_pos _).le)) u v)

private lemma ex3BlockRaw_lipschitz_window {midVal : ℕ → ℝ}
    (hmid_diff : ∀ n ≥ 4, |midVal n - ex3V n| ≤ ex3V n) {n : ℕ} (hn : 5 ≤ n) :
    ∀ u ∈ Icc (ex3A (n - 1)) (ex3A (n + 2)), ∀ v ∈ Icc (ex3A (n - 1)) (ex3A (n + 2)),
      |ex3BlockRaw midVal u - ex3BlockRaw midVal v| ≤ ex3Lip (n - 1) * |u - v| := by
  have hsub : ∀ {k : ℕ}, n - 1 ≤ k → 4 ≤ k →
      ∀ u ∈ Icc (ex3A k) (ex3A (k + 1)), ∀ v ∈ Icc (ex3A k) (ex3A (k + 1)),
        |ex3BlockRaw midVal u - ex3BlockRaw midVal v| ≤ ex3Lip (n - 1) * |u - v| :=
    fun hnk hk4 u hu v hv ↦ (ex3BlockRaw_lipschitz_block hmid_diff hk4 u hu v hv).trans
      (mul_le_mul_of_nonneg_right (ex3Lip_anti (by omega) hnk) (abs_nonneg _))
  have h1 : ∀ u ∈ Icc (ex3A (n - 1)) (ex3A n), ∀ v ∈ Icc (ex3A (n - 1)) (ex3A n),
      |ex3BlockRaw midVal u - ex3BlockRaw midVal v| ≤ ex3Lip (n - 1) * |u - v| := by
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ n)] using hsub le_rfl (by omega)
  exact abs_sub_le_of_Icc_union (strictMono_ex3A.monotone (by omega : n - 1 ≤ n + 1))
    (strictMono_ex3A.monotone (by omega : n + 1 ≤ n + 2))
    (abs_sub_le_of_Icc_union (strictMono_ex3A.monotone (by omega : n - 1 ≤ n))
      (strictMono_ex3A.monotone (by omega : n ≤ n + 1)) h1 (hsub (by omega) (by omega)))
    (hsub (by omega) (by omega))

private lemma ex3BlockRaw_le_ellFn {midVal : ℕ → ℝ} (hmid_ub : ∀ n ≥ 4, midVal n ≤ 2 * ex3V n) :
    ∀ x ≥ ex3A 4, ex3BlockRaw midVal x ≤ ellFn 24 x := by
  intro x hx
  rcases eq_or_lt_of_le hx with rfl | hgt
  · rw [ex3BlockRaw_of_mem_Icc_init midVal ⟨(ex3A_pos 4).le, le_rfl⟩, ex3A_def, ellFn_exp,
      ex3V_def, inv_pow]
    nlinarith [show 0 ≤ Real.exp (-(4 : ℕ)) * (((4 : ℕ) : ℝ) ^ 2)⁻¹ by positivity]
  · obtain ⟨n, hn, hxn⟩ := exists_block_mem_Ioc strictMono_ex3A tendsto_ex3A_atTop 4 hgt
    have hx1 : 1 < x := (ex3A_def 4 ▸ Real.one_lt_exp_iff.mpr (by norm_num)).trans hgt
    have hv_le : 2 * ex3V n ≤ ellFn 24 (ex3A (n + 1)) := by
      rw [ex3A_def, ellFn_exp, ex3V_def, inv_pow]
      have hsq : (((n + 1 : ℕ) : ℝ) ^ 2) ≤ 4 * (n : ℝ) ^ 2 := by
        have h4 : (4 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn; push_cast; nlinarith
      have hinv : ((n : ℝ) ^ 2)⁻¹ ≤ 4 * (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm, ← div_eq_mul_inv,
          div_le_iff₀ (pow_pos (Nat.cast_pos.mpr (by omega)) 2)]; linarith
      have hexp : Real.exp (-(n : ℝ)) ≤ 3 * Real.exp (-((n + 1 : ℕ) : ℝ)) := by
        rw [show Real.exp (-(n : ℝ)) = Real.exp 1 * Real.exp (-((n + 1 : ℕ) : ℝ)) by
          rw [← Real.exp_add]; congr 1; push_cast; ring]
        exact mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le (Real.exp_pos _).le
      calc 2 * (Real.exp (-(n : ℝ)) * ((n : ℝ) ^ 2)⁻¹)
          ≤ 2 * ((3 * Real.exp (-((n + 1 : ℕ) : ℝ))) *
              (4 * (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹)) := by gcongr
        _ = 24 * Real.exp (-((n + 1 : ℕ) : ℝ)) * (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by ring
    exact ((ex3BlockRaw_le_on_block hmid_ub hn (Ioc_subset_Icc_self hxn)).trans hv_le).trans
      (antitoneOn_ellFn_Ioi_one (C := 24) (by norm_num) hx1 (hx1.trans_le hxn.2) hxn.2)

private noncomputable def ex3AlphaSeq (δ : ℝ) (n : ℕ) : ℝ := Real.exp (n : ℝ) * (n : ℝ) ^ (-δ)

private noncomputable def ex3Alpha (δ : ℝ) (x : ℝ) : ℝ :=
  if x ≤ ex3A 4 then 1 else ex3AlphaSeq δ (Nat.floor (Real.log x))

private lemma ex3AlphaSeq_le_succ {δ : ℝ} (hδ1 : δ ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    ex3AlphaSeq δ n ≤ ex3AlphaSeq δ (n + 1) := by
  dsimp only [ex3AlphaSeq]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h2_ge : (1 / 2 : ℝ) * (n : ℝ) ^ (-δ) ≤ ((n + 1 : ℕ) : ℝ) ^ (-δ) := by
    by_cases hδ0 : 0 ≤ δ
    · have h2pow : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-δ) := by
        rw [one_div, ← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      calc (1 / 2 : ℝ) * (n : ℝ) ^ (-δ) ≤ (2 : ℝ) ^ (-δ) * (n : ℝ) ^ (-δ) :=
            mul_le_mul_of_nonneg_right h2pow (Real.rpow_nonneg hn_pos.le _)
        _ = (2 * (n : ℝ)) ^ (-δ) := (Real.mul_rpow zero_le_two hn_pos.le).symm
        _ ≤ ((n + 1 : ℕ) : ℝ) ^ (-δ) :=
            Real.rpow_le_rpow_of_nonpos (by positivity)
              (by exact_mod_cast (by omega : n + 1 ≤ 2 * n)) (by linarith)
    · exact (mul_le_of_le_one_left (Real.rpow_nonneg hn_pos.le _) (by norm_num)).trans
        (Real.rpow_le_rpow hn_pos.le (by push_cast; linarith) (by linarith))
  have hexp_ge : 1 ≤ Real.exp 1 * (1 / 2 : ℝ) := by linarith [Real.exp_one_gt_two]
  calc Real.exp (n : ℝ) * (n : ℝ) ^ (-δ)
      ≤ (Real.exp 1 * (1 / 2 : ℝ)) * (Real.exp (n : ℝ) * (n : ℝ) ^ (-δ)) :=
        le_mul_of_one_le_left
          (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hn_pos.le _)) hexp_ge
    _ = (Real.exp 1 * Real.exp (n : ℝ)) * ((1 / 2 : ℝ) * (n : ℝ) ^ (-δ)) := by ring
    _ ≤ Real.exp ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-δ) := by
        rw [exp_succ_eq]; exact mul_le_mul_of_nonneg_left h2_ge (by positivity)

private lemma nat_le_exp_half {n : ℕ} (hn : 4 ≤ n) : (n : ℝ) ≤ Real.exp ((n : ℝ) / 2) := by
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hexp2 : (7 : ℝ) ≤ Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_one_gt_d9]
  rw [show Real.exp ((n : ℝ) / 2) = Real.exp 2 * Real.exp (((n : ℝ) - 4) / 2) by
    rw [← Real.exp_add]; congr 1; ring]
  nlinarith [Real.add_one_le_exp (((n : ℝ) - 4) / 2), Real.exp_pos (((n : ℝ) - 4) / 2)]

private lemma exp_half_le_ex3AlphaSeq {δ : ℝ} (hδ1 : δ ≤ 1) {n : ℕ} (hn : 4 ≤ n) :
    Real.exp ((n : ℝ) / 2) ≤ ex3AlphaSeq δ n := by
  dsimp only [ex3AlphaSeq]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hinv_le : Real.exp (-((n : ℝ) / 2)) ≤ (n : ℝ) ^ (-δ) := by
    rw [Real.exp_neg]
    exact (inv_anti₀ hn_pos (nat_le_exp_half hn)).trans_eq (Real.rpow_neg_one (n : ℝ)).symm |>.trans
      (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith))
  rw [show Real.exp ((n : ℝ) / 2) = Real.exp (n : ℝ) * Real.exp (-((n : ℝ) / 2)) by
    rw [← Real.exp_add]; congr 1; ring]
  exact mul_le_mul_of_nonneg_left hinv_le (Real.exp_pos _).le

private lemma floor_log_eq_of_mem_Ico' {n : ℕ} {x : ℝ} (hx : x ∈ Ico (ex3A n) (ex3A (n + 1))) :
    Nat.floor (Real.log x) = n := by
  have hx_pos : 0 < x := (ex3A_pos n).trans_le hx.1
  have hlog_ge : (n : ℝ) ≤ Real.log x :=
    (Real.le_log_iff_exp_le hx_pos).mpr (by simpa only [ex3A_def] using hx.1)
  have hlog_lt : Real.log x < ((n + 1 : ℕ) : ℝ) :=
    (Real.log_lt_iff_lt_exp hx_pos).mpr (by simpa only [ex3A_def] using hx.2)
  rw [Nat.floor_eq_iff ((Nat.cast_nonneg n).trans hlog_ge)]
  exact ⟨hlog_ge, by simpa only [Nat.cast_add, Nat.cast_one] using hlog_lt⟩

private lemma floor_log_mem_pair {n : ℕ} {x : ℝ} (hx : x ∈ Ioc (ex3A n) (ex3A (n + 1))) :
    (Nat.floor (Real.log x) = n ∧ ex3A n ≤ x) ∨
      (Nat.floor (Real.log x) = n + 1 ∧ ex3A (n + 1) ≤ x) :=
  (eq_or_lt_of_le hx.2).elim (fun h ↦ Or.inr ⟨h ▸ floor_log_eq_of_mem_Ico'
      ⟨le_rfl, strictMono_ex3A (Nat.lt_succ_self _)⟩, h.ge⟩)
    (fun h ↦ Or.inl ⟨floor_log_eq_of_mem_Ico' ⟨hx.1.le, h⟩, hx.1.le⟩)

private lemma ex3Alpha_bounds_on_block {δ : ℝ} (hδ1 : δ ≤ 1) {n : ℕ} (hn : 4 ≤ n)
    {x : ℝ} (hx : x ∈ Ioc (ex3A n) (ex3A (n + 1))) :
    ex3AlphaSeq δ n ≤ ex3Alpha δ x ∧ ex3Alpha δ x ≤ ex3AlphaSeq δ (n + 1) := by
  dsimp only [ex3Alpha]
  rw [ite_eq_right_iff.mpr fun h ↦
    absurd h (not_le.mpr ((strictMono_ex3A.monotone hn).trans_lt hx.1))]
  rcases floor_log_mem_pair hx with ⟨hfl, _⟩ | ⟨hfl, _⟩ <;> rw [hfl]
  · exact ⟨le_rfl, ex3AlphaSeq_le_succ hδ1 (by omega)⟩
  · exact ⟨ex3AlphaSeq_le_succ hδ1 (by omega), le_rfl⟩

private lemma tendsto_ex3Alpha_atTop {δ : ℝ} (hδ1 : δ ≤ 1) : Tendsto (ex3Alpha δ) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro b
  obtain ⟨N, hN⟩ := (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2 * b))).exists
  refine ⟨ex3A (max 4 N) + 1, fun x hx ↦ ?_⟩
  obtain ⟨n, hnM, hxn⟩ :=
    exists_block_mem_Ioc strictMono_ex3A tendsto_ex3A_atTop (max 4 N) (by linarith)
  have hnN : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr ((le_max_right 4 N).trans hnM)
  exact ((by linarith [Real.add_one_le_exp ((n : ℝ) / 2), hN] : b ≤ Real.exp ((n : ℝ) / 2)).trans
    (exp_half_le_ex3AlphaSeq hδ1 ((le_max_left 4 N).trans hnM))).trans
    (ex3Alpha_bounds_on_block hδ1 ((le_max_left 4 N).trans hnM) hxn).1

private lemma eventually_ex3Alpha_lt_half {δ : ℝ} (hδ_half : 1 / 2 ≤ δ) :
    ∀ᶠ x in atTop, ex3Alpha δ x < x / 2 := by
  filter_upwards [eventually_gt_atTop (ex3A 9)] with x hx
  obtain ⟨n, hn9, hxn⟩ := exists_block_mem_Ioc strictMono_ex3A tendsto_ex3A_atTop 9 hx
  have hbd : ∀ m, 9 ≤ m → ex3A m ≤ x → ex3AlphaSeq δ m < x / 2 := by
    intro m hm hxm; dsimp only [ex3AlphaSeq]; rw [← ex3A_def]
    have hm9 : (9 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
    have hinv : (m : ℝ) ^ (-δ) ≤ 1 / 3 := by
      have h1 := (Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ m)
        (by linarith : -δ ≤ -(1 / 2 : ℝ))).trans
        (Real.rpow_le_rpow_of_nonpos (by norm_num) hm9 (by norm_num))
      have h2 : (9 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 3 := by
        rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
          show (2 : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one, one_div]
      exact h1.trans_eq h2
    linarith [ex3A_pos m, mul_le_mul_of_nonneg_left hinv (ex3A_pos m).le]
  dsimp only [ex3Alpha]
  rw [ite_eq_right_iff.mpr fun h ↦
    absurd h (not_le.mpr ((strictMono_ex3A.monotone (by omega : 4 ≤ 9)).trans_lt hx))]
  rcases floor_log_mem_pair hxn with ⟨hfl, hle⟩ | ⟨hfl, hle⟩ <;> rw [hfl]
  · exact hbd n hn9 hle
  · exact hbd (n + 1) (by omega) hle

private lemma log_le_div_rpow_half {y r : ℝ} (hy : 1 ≤ y) (hr : 0 < r) :
    Real.log y ≤ (2 / r) * y ^ (r / 2) := by
  have h1 := Real.add_one_le_exp (r / 2 * Real.log y)
  rw [mul_comm, ← Real.rpow_def_of_pos (zero_lt_one.trans_le hy)] at h1
  have hmul := mul_le_mul_of_nonneg_left (by linarith : r / 2 * Real.log y ≤ y ^ (r / 2))
    (by positivity : 0 ≤ 2 / r)
  rwa [← mul_assoc, show (2 / r) * (r / 2) = 1 by field_simp [hr.ne'], one_mul] at hmul

private lemma succ_div_pred_sq_le {n : ℕ} (hn : 5 ≤ n) :
    (((n + 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ 2 ≤ 4 := by
  have hm_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hle : ((n + 1 : ℕ) : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by
    have : n + 1 ≤ 2 * (n - 1) := by omega
    exact_mod_cast this
  exact (pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hm_pos).mpr hle) 2).trans_eq
    (by norm_num)

private lemma tendsto_ex3_lt_slope_ratio {ε_lb : ℝ} (hε1 : ε_lb ≤ 1) :
    Tendsto (fun n : ℕ ↦ ex3Lip (n - 1) / ex3W ε_lb (n + 1)) atTop (𝓝 0) := by
  let K : ℝ := 16384 * Real.exp 2
  have hzero : Tendsto (fun n : ℕ ↦ K * (((n - 1 : ℕ) : ℝ) ^ 2)⁻¹) atTop (𝓝 0) := by
    have hnat : Tendsto (fun n : ℕ ↦ ((n - 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat 1)
    have hinv := tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hnat)
    simpa only [Function.comp_apply, mul_zero] using hinv.const_mul K
  refine squeeze_zero' (eventually_atTop.mpr ⟨3, fun n hn ↦
    div_nonneg (ex3Lip_nonneg (by omega)) (ex3W_nonneg ε_lb _)⟩) ?_ hzero
  filter_upwards [eventually_ge_atTop 5] with n hn
  set m : ℕ := n - 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hle2m : ((n + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ 2 * m)
  have hratio := succ_div_pred_sq_le hn
  have hexp_inv : Real.exp (-(m : ℝ)) ≤ 256 * ((m : ℝ) ^ 4)⁻¹ := by
    have h4 : (m : ℝ) ^ 4 / 256 ≤ Real.exp (m : ℝ) := by
      have hp := pow_le_pow_left₀ (by positivity)
        (by linarith [Real.add_one_le_exp ((m : ℝ) / 4)] : (m : ℝ) / 4 ≤ Real.exp ((m : ℝ) / 4)) 4
      rwa [div_pow, ← Real.exp_nat_mul, show (4 : ℕ) * ((m : ℝ) / 4) = m by push_cast; ring,
        show (4 : ℝ) ^ 4 = 256 by norm_num] at hp
    rw [Real.exp_neg]
    exact (inv_anti₀ (by positivity) h4).trans_eq (by rw [inv_div, div_eq_mul_inv])
  have hrp_le : ((n + 1 : ℕ) : ℝ) ^ ε_lb ≤ 2 * (m : ℝ) :=
    ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n + 1)) hε1).trans_eq
      (Real.rpow_one _)).trans hle2m
  have hlog_le : Real.log (m : ℝ) ≤ (m : ℝ) := by linarith [Real.log_le_sub_one_of_pos hm_pos]
  have _ : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
  have hW_inv : (ex3W ε_lb (n + 1))⁻¹ =
      Real.exp ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ ε_lb) := by
    rw [ex3W_def, mul_inv, ← Real.exp_neg, neg_neg, ← Real.rpow_neg hn1_pos.le, neg_neg,
      show 2 + ε_lb = ((2 : ℕ) : ℝ) + ε_lb by norm_num, Real.rpow_add hn1_pos, Real.rpow_natCast]
  have hexp_eq : Real.exp (-2 * (m : ℝ)) * Real.exp ((n + 1 : ℕ) : ℝ) =
      Real.exp 2 * Real.exp (-(m : ℝ)) := by
    rw [show n + 1 = m + 2 by omega, ← Real.exp_add, ← Real.exp_add]
    congr 1; push_cast; ring
  rw [div_eq_mul_inv, hW_inv]; dsimp only [ex3Lip]
  calc 8 * Real.exp (-2 * (m : ℝ)) * ((m : ℝ) ^ 2)⁻¹ * Real.log (m : ℝ) *
        (Real.exp ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ ε_lb))
      = 8 * (Real.exp (-2 * (m : ℝ)) * Real.exp ((n + 1 : ℕ) : ℝ)) *
          ((((n + 1 : ℕ) : ℝ) / (m : ℝ)) ^ 2) *
          (((n + 1 : ℕ) : ℝ) ^ ε_lb * Real.log (m : ℝ)) := by
        rw [div_pow, div_eq_mul_inv]; ring
    _ = 8 * Real.exp 2 * ((((n + 1 : ℕ) : ℝ) / (m : ℝ)) ^ 2) *
          (Real.exp (-(m : ℝ)) * ((n + 1 : ℕ) : ℝ) ^ ε_lb * Real.log (m : ℝ)) := by
        rw [hexp_eq]; ring
    _ ≤ 8 * Real.exp 2 * 4 * ((256 * ((m : ℝ) ^ 4)⁻¹) * (2 * (m : ℝ)) * (m : ℝ)) := by gcongr
    _ = K * ((m : ℝ) ^ 2)⁻¹ := by dsimp only [K]; field_simp [hm_pos.ne']; ring

private lemma tendsto_ex3_insens_ratio {ε_lb : ℝ} (hε23 : ε_lb < 2 / 3) :
    let δ : ℝ := (1 + ε_lb / 2) / 2
    Tendsto (fun n : ℕ ↦ ex3Lip (n - 1) * ex3AlphaSeq δ (n + 1) / ex3W ε_lb (n + 1))
      atTop (𝓝 0) := by
  intro δ
  set r : ℝ := δ - ε_lb
  have hr : 0 < r := by dsimp only [r, δ]; linarith
  let K : ℝ := 32 * Real.exp 4 * (2 / r)
  have hzero : Tendsto (fun n : ℕ ↦ K * ((n + 1 : ℕ) : ℝ) ^ (-(r / 2))) atTop (𝓝 0) := by
    have hn1 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    simpa only [Function.comp_apply, mul_zero] using
      ((tendsto_rpow_neg_atTop (half_pos hr)).comp hn1).const_mul K
  refine squeeze_zero' (eventually_atTop.mpr ⟨3, fun n hn ↦
    div_nonneg (mul_nonneg (ex3Lip_nonneg (by omega))
      (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
      (ex3W_nonneg ε_lb _)⟩) ?_ hzero
  filter_upwards [eventually_ge_atTop 5] with n hn
  set m : ℕ := n - 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hn1_ge1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
  have hratio := succ_div_pred_sq_le hn
  have hW_inv : (ex3W ε_lb (n + 1))⁻¹ =
      Real.exp ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (2 + ε_lb) := by
    rw [ex3W_def, mul_inv, ← Real.exp_neg, neg_neg, ← Real.rpow_neg hn1_pos.le, neg_neg]
  have hexp : Real.exp (-2 * (m : ℝ)) * Real.exp ((n + 1 : ℕ) : ℝ) *
      Real.exp ((n + 1 : ℕ) : ℝ) = Real.exp 4 := by
    rw [show n + 1 = m + 2 by omega, ← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
  have hrp : ((n + 1 : ℕ) : ℝ) ^ (-δ) * ((n + 1 : ℕ) : ℝ) ^ (2 + ε_lb) =
      ((n + 1 : ℕ) : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ (-r) := by
    rw [← Real.rpow_add hn1_pos, ← Real.rpow_natCast _ 2, ← Real.rpow_add hn1_pos]
    congr 1; push_cast; dsimp only [r]; ring
  have hlog_bd : ((n + 1 : ℕ) : ℝ) ^ (-r) * Real.log (m : ℝ) ≤
      (2 / r) * ((n + 1 : ℕ) : ℝ) ^ (-(r / 2)) := by
    have hlog_mn : Real.log (m : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
      Real.log_le_log hm_pos (by exact_mod_cast (by omega : m ≤ n + 1))
    have hr_prod : ((n + 1 : ℕ) : ℝ) ^ (-r) * ((n + 1 : ℕ) : ℝ) ^ (r / 2) =
        ((n + 1 : ℕ) : ℝ) ^ (-(r / 2)) := by rw [← Real.rpow_add hn1_pos]; congr 1; ring
    calc ((n + 1 : ℕ) : ℝ) ^ (-r) * Real.log (m : ℝ)
        ≤ ((n + 1 : ℕ) : ℝ) ^ (-r) * ((2 / r) * ((n + 1 : ℕ) : ℝ) ^ (r / 2)) :=
          mul_le_mul_of_nonneg_left (hlog_mn.trans (log_le_div_rpow_half hn1_ge1 hr))
            (Real.rpow_nonneg hn1_pos.le _)
      _ = (2 / r) * ((n + 1 : ℕ) : ℝ) ^ (-(r / 2)) := by rw [← hr_prod]; ring
  have _ : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
  rw [div_eq_mul_inv, hW_inv]; dsimp only [ex3Lip, ex3AlphaSeq]
  calc 8 * Real.exp (-2 * (m : ℝ)) * ((m : ℝ) ^ 2)⁻¹ * Real.log (m : ℝ) *
        (Real.exp ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-δ)) *
        (Real.exp ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (2 + ε_lb))
      = 8 * (Real.exp (-2 * (m : ℝ)) * Real.exp ((n + 1 : ℕ) : ℝ) *
          Real.exp ((n + 1 : ℕ) : ℝ)) * ((m : ℝ) ^ 2)⁻¹ * Real.log (m : ℝ) *
          (((n + 1 : ℕ) : ℝ) ^ (-δ) * ((n + 1 : ℕ) : ℝ) ^ (2 + ε_lb)) := by ring
    _ = 8 * Real.exp 4 * ((((n + 1 : ℕ) : ℝ) / (m : ℝ)) ^ 2) *
          (((n + 1 : ℕ) : ℝ) ^ (-r) * Real.log (m : ℝ)) := by
        rw [hexp, hrp, div_pow, div_eq_mul_inv]; ring
    _ ≤ 8 * Real.exp 4 * 4 * ((2 / r) * ((n + 1 : ℕ) : ℝ) ^ (-(r / 2))) := by gcongr
    _ = K * ((n + 1 : ℕ) : ℝ) ^ (-(r / 2)) := by dsimp only [K]; ring

private lemma isLongTailedFn_ex3BlockRaw {midVal : ℕ → ℝ} {ε_lb : ℝ} (hε0 : 0 ≤ ε_lb)
    (hε1 : ε_lb ≤ 1) (hmid_pos : ∀ n ≥ 4, 0 < midVal n)
    (hmid_diff : ∀ n ≥ 4, |midVal n - ex3V n| ≤ ex3V n)
    (hmid_lb : ∀ n ≥ 4, ex3W ε_lb n ≤ midVal n) :
    IsLongTailedFn (normalizeDensity (ex3BlockRaw midVal)) := by
  have hmid_ub : ∀ n ≥ 4, midVal n ≤ 2 * ex3V n := fun n hn ↦ by
    linarith [(abs_le.mp (hmid_diff n hn)).2]
  have hgap : Tendsto (fun n : ℕ ↦ ex3A (n + 1) - ex3A n) atTop atTop := by
    have heq : (fun n : ℕ ↦ ex3A (n + 1) - ex3A n) = fun n ↦ (Real.exp 1 - 1) * ex3A n := by
      ext n; rw [ex3A_def, ex3A_def, exp_succ_eq]; ring
    rw [heq]
    exact Filter.Tendsto.const_mul_atTop (by linarith [Real.exp_one_gt_two]) tendsto_ex3A_atTop
  have hraw : IsLongTailedFn (ex3BlockRaw midVal) :=
    isLongTailedFn_of_block_lipschitz (measurable_ex3BlockRaw midVal) (ex3BlockRaw_nonneg hmid_pos)
      strictMono_ex3A tendsto_ex3A_atTop hgap
      (Eventually.of_forall fun n ↦ ex3W_pos ε_lb (Nat.succ_le_succ (Nat.zero_le n)))
      (tendsto_ex3_lt_slope_ratio hε1)
      (eventually_atTop.mpr ⟨4, fun _ hn _ hx ↦
        ex3BlockRaw_ge_on_block hε0 hmid_lb hn (Ioc_subset_Icc_self hx)⟩)
      (eventually_atTop.mpr ⟨5, fun _ hn ↦ ex3BlockRaw_lipschitz_window hmid_diff hn⟩)
  rwa [isLongTailedFn_normalizeDensity_iff (integral_ex3BlockRaw_pos hmid_pos hmid_ub)]

private lemma ellFn_ex3Alpha_le {δ : ℝ} (hδ1 : δ ≤ 1) {n : ℕ} (hn4 : 4 ≤ n)
    {x : ℝ} (hx : x ∈ Ioc (ex3A n) (ex3A (n + 1))) :
    ellFn 24 (ex3Alpha δ x) ≤ 96 * Real.exp (-(n : ℝ)) * (n : ℝ) ^ (δ - 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hexp_gt1 : 1 < Real.exp ((n : ℝ) / 2) := Real.one_lt_exp_iff.mpr (by positivity)
  have hα_ge : Real.exp ((n : ℝ) / 2) ≤ ex3Alpha δ x :=
    (exp_half_le_ex3AlphaSeq hδ1 hn4).trans (ex3Alpha_bounds_on_block hδ1 hn4 hx).1
  have h1 := antitoneOn_ellFn_Ioi_one (C := 24) (by norm_num)
    (hexp_gt1.trans_le (exp_half_le_ex3AlphaSeq hδ1 hn4)) (hexp_gt1.trans_le hα_ge)
    (ex3Alpha_bounds_on_block hδ1 hn4 hx).1
  have hlog : (n : ℝ) / 2 ≤ Real.log (ex3AlphaSeq δ n) :=
    (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le (exp_half_le_ex3AlphaSeq hδ1 hn4))).mpr
      (exp_half_le_ex3AlphaSeq hδ1 hn4)
  have hlog_pos : 0 < Real.log (ex3AlphaSeq δ n) :=
    (by positivity : (0 : ℝ) < (n : ℝ) / 2).trans_le hlog
  have hinv_log : (Real.log (ex3AlphaSeq δ n))⁻¹ ^ 2 ≤ 4 * (n : ℝ) ^ (-2 : ℝ) := by
    have hlog_inv : (Real.log (ex3AlphaSeq δ n))⁻¹ ≤ 2 * (n : ℝ)⁻¹ :=
      (inv_anti₀ (by positivity) hlog).trans_eq (by rw [inv_div]; ring)
    have hp := pow_le_pow_left₀ (inv_nonneg.mpr hlog_pos.le) hlog_inv 2
    have hr2 : (n : ℝ) ^ (-2 : ℝ) = ((n : ℝ) ^ 2)⁻¹ := by
      rw [Real.rpow_neg hn_pos.le, ← Real.rpow_natCast (n : ℝ) 2]; norm_num
    exact hp.trans_eq (by rw [hr2]; ring)
  refine h1.trans ?_
  rw [ellFn_def]; dsimp only [ex3AlphaSeq]
  have hinv_seq : (Real.exp (n : ℝ) * (n : ℝ) ^ (-δ))⁻¹ = Real.exp (-(n : ℝ)) * (n : ℝ) ^ δ := by
    rw [mul_inv, Real.exp_neg, Real.rpow_neg hn_pos.le, inv_inv]
  calc 24 * (Real.exp (n : ℝ) * (n : ℝ) ^ (-δ))⁻¹ *
          (Real.log (Real.exp (n : ℝ) * (n : ℝ) ^ (-δ)))⁻¹ ^ 2
      ≤ 24 * (Real.exp (-(n : ℝ)) * (n : ℝ) ^ δ) * (4 * (n : ℝ) ^ (-2 : ℝ)) := by
        rw [hinv_seq]; exact mul_le_mul_of_nonneg_left hinv_log (by positivity)
    _ = 96 * Real.exp (-(n : ℝ)) * ((n : ℝ) ^ δ * (n : ℝ) ^ (-2 : ℝ)) := by ring
    _ = 96 * Real.exp (-(n : ℝ)) * (n : ℝ) ^ (δ - 2) := by
        rw [← Real.rpow_add hn_pos, sub_eq_add_neg]

private lemma isSubexpDensity_ex3BlockRaw {midVal : ℕ → ℝ} {ε_lb : ℝ} (hε0 : 0 ≤ ε_lb)
    (hε23 : ε_lb < 2 / 3) (hmid_pos : ∀ n ≥ 4, 0 < midVal n)
    (hmid_diff : ∀ n ≥ 4, |midVal n - ex3V n| ≤ ex3V n)
    (hmid_lb : ∀ n ≥ 4, ex3W ε_lb n ≤ midVal n) :
    IsSubexpDensity (normalizeDensity (ex3BlockRaw midVal)) := by
  have hmid_ub : ∀ n ≥ 4, midVal n ≤ 2 * ex3V n := fun n hn ↦ by
    linarith [(abs_le.mp (hmid_diff n hn)).2]
  set δ : ℝ := (1 + ε_lb / 2) / 2
  have hδ_half : 1 / 2 ≤ δ := by dsimp only [δ]; linarith
  have hδ1 : δ ≤ 1 := by dsimp only [δ]; linarith
  have hins_raw : IsInsensitive (ex3BlockRaw midVal) (ex3Alpha δ) := by
    refine isInsensitive_of_block_lipschitz (a := ex3A) (B := fun n ↦ ex3AlphaSeq δ (n + 1))
      (L := fun n ↦ ex3Lip (n - 1)) (m := fun n ↦ ex3W ε_lb (n + 1))
      strictMono_ex3A tendsto_ex3A_atTop (tendsto_ex3Alpha_atTop hδ1)
      (eventually_ex3Alpha_lt_half hδ_half)
      (eventually_atTop.mpr ⟨4, fun _ hn _ hx ↦ (ex3Alpha_bounds_on_block hδ1 hn hx).2⟩) ?_ ?_
      (Eventually.of_forall fun n ↦ ex3W_pos ε_lb (Nat.succ_le_succ (Nat.zero_le n)))
      (eventually_atTop.mpr ⟨4, fun _ hn _ hx ↦
        ex3BlockRaw_ge_on_block hε0 hmid_lb hn (Ioc_subset_Icc_self hx)⟩)
      (eventually_atTop.mpr ⟨5, fun _ hn ↦ ex3BlockRaw_lipschitz_window hmid_diff hn⟩)
      (tendsto_ex3_insens_ratio hε23)
    · filter_upwards [eventually_ge_atTop 35] with n hn
      have h6 : (6 : ℝ) ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) :=
        Real.le_sqrt_of_sq_le (by exact_mod_cast (by omega : 6 ^ 2 ≤ n + 1))
      have hrp : ((n + 1 : ℕ) : ℝ) ^ (-δ) ≤ 1 / 6 := by
        have h1 : ((n + 1 : ℕ) : ℝ) ^ (-δ) ≤ ((n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n + 1))
            (by linarith)
        have h2 : ((n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹ := by
          rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
        exact (h1.trans_eq h2).trans
          ((inv_anti₀ (by norm_num : (0 : ℝ) < 6) h6).trans_eq (by norm_num))
      have hpred : ex3A (n - 1) = (Real.exp 1)⁻¹ * Real.exp (n : ℝ) := by
        rw [ex3A_def, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, sub_eq_neg_add,
          Real.exp_add, Real.exp_neg]
      have hB : ex3AlphaSeq δ (n + 1) ≤ (Real.exp 1 / 6) * Real.exp (n : ℝ) := by
        dsimp only [ex3AlphaSeq]; rw [exp_succ_eq]
        exact (mul_le_mul_of_nonneg_left hrp (by positivity)).trans_eq (by ring)
      have hexp_inv : (Real.exp 1)⁻¹ ≤ 1 / 2 := by
        rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num), one_div, inv_inv]
        linarith [Real.exp_one_gt_d9]
      rw [ex3A_def, hpred]; nlinarith [Real.exp_one_lt_d9, Real.exp_pos (n : ℝ)]
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hB : ex3AlphaSeq δ (n + 1) ≤ Real.exp ((n + 1 : ℕ) : ℝ) := by
        dsimp only [ex3AlphaSeq]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.rpow_le_one_of_one_le_of_nonpos
          (by exact_mod_cast (by omega : 1 ≤ n + 1)) (by linarith))
      rw [ex3A_def, ex3A_def, show n + 2 = (n + 1) + 1 by omega, exp_succ_eq]
      nlinarith [Real.exp_one_gt_d9, Real.exp_pos ((n + 1 : ℕ) : ℝ)]
  have hpos_int := integral_ex3BlockRaw_pos hmid_pos hmid_ub
  refine isSubexpDensity_of_insensitive_and_middle (isPosProbDensity_ex3BlockRaw hmid_pos hmid_ub)
    (isLongTailedFn_ex3BlockRaw hε0 (by linarith) hmid_pos hmid_diff hmid_lb)
    ((isInsensitive_normalizeDensity_iff hpos_int).mpr hins_raw)
    (tendsto_middle_normalizeDensity hpos_int ?_)
  have ha4_gt1 : 1 < ex3A 4 := ex3A_def 4 ▸ Real.one_lt_exp_iff.mpr (by norm_num)
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (eventually_upperEnvelope_bound_middle_integral
    (measurable_ex3BlockRaw midVal) (ex3BlockRaw_nonneg hmid_pos) (by norm_num : (0 : ℝ) ≤ 24)
    ha4_gt1 (ex3BlockRaw_le_ellFn hmid_ub) (tendsto_ex3Alpha_atTop hδ1))
  set s : ℝ := (2 - 3 * ε_lb) / 2
  let K : ℝ := 73728 * Real.exp 2
  have hpow_zero : Tendsto (fun n : ℕ ↦ K * (n : ℝ) ^ (-s)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      ((tendsto_rpow_neg_atTop (by dsimp only [s]; linarith : 0 < s)).comp
        tendsto_natCast_atTop_atTop).const_mul K
  rw [Metric.tendsto_atTop]; intro η hη
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hpow_zero.eventually (Iio_mem_nhds hη))
  refine ⟨max M₀ (ex3A (max 4 N₁) + 1), fun x hx ↦ ?_⟩
  have hxM : M₀ ≤ x := (le_max_left _ _).trans hx
  obtain ⟨n, hnM, hxn⟩ := exists_block_mem_Ioc strictMono_ex3A tendsto_ex3A_atTop (max 4 N₁)
    (by linarith [le_max_right M₀ (ex3A (max 4 N₁) + 1)] : ex3A (max 4 N₁) < x)
  have hn4 : 4 ≤ n := (le_max_left 4 N₁).trans hnM
  have hnN : N₁ ≤ n := (le_max_right 4 N₁).trans hnM
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx_pos : 0 < x := (ex3A_pos n).trans hxn.1
  have hα_gt1 : 1 < ex3Alpha δ x :=
    (Real.one_lt_exp_iff.mpr (by positivity : 0 < (n : ℝ) / 2)).trans_le
      ((exp_half_le_ex3AlphaSeq hδ1 hn4).trans (ex3Alpha_bounds_on_block hδ1 hn4 hxn).1)
  have hnum_le : ellFn 24 (ex3Alpha δ x) ^ 2 * x ≤
      9216 * Real.exp 1 * Real.exp (-(n : ℝ)) * (n : ℝ) ^ (2 * δ - 4) := by
    have hsq : ellFn 24 (ex3Alpha δ x) ^ 2 ≤
        9216 * Real.exp (-2 * (n : ℝ)) * (n : ℝ) ^ (2 * δ - 4) := by
      have hexp2n : Real.exp (-(n : ℝ)) ^ 2 = Real.exp (-2 * (n : ℝ)) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have hrp2n : ((n : ℝ) ^ (δ - 2)) ^ 2 = (n : ℝ) ^ (2 * δ - 4) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le]; congr 1; push_cast; ring
      exact (pow_le_pow_left₀ (ellFn_nonneg (by norm_num) (zero_le_one.trans hα_gt1.le))
        (ellFn_ex3Alpha_le hδ1 hn4 hxn) 2).trans_eq
        (by rw [mul_pow, mul_pow, hexp2n, hrp2n]; norm_num)
    have hx_le : x ≤ Real.exp 1 * Real.exp (n : ℝ) := by
      simpa only [ex3A_def, exp_succ_eq] using hxn.2
    have hexp_s : Real.exp (-2 * (n : ℝ)) * Real.exp (n : ℝ) = Real.exp (-(n : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    exact (mul_le_mul hsq hx_le hx_pos.le (by positivity)).trans_eq
      (by linear_combination (9216 * Real.exp 1 * (n : ℝ) ^ (2 * δ - 4)) * hexp_s)
  have hpow_succ : ((n + 1 : ℕ) : ℝ) ^ (2 + ε_lb) ≤ 8 * (n : ℝ) ^ (2 + ε_lb) := by
    have h2pow : (2 : ℝ) ^ (2 + ε_lb) ≤ 8 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by norm_num; linarith : 2 + ε_lb ≤ ((3 : ℕ) : ℝ))).trans_eq
        (by rw [Real.rpow_natCast]; norm_num)
    calc ((n + 1 : ℕ) : ℝ) ^ (2 + ε_lb)
        ≤ (2 * (n : ℝ)) ^ (2 + ε_lb) :=
          Real.rpow_le_rpow (by positivity)
            (by exact_mod_cast (by omega : n + 1 ≤ 2 * n)) (by linarith)
      _ = (2 : ℝ) ^ (2 + ε_lb) * (n : ℝ) ^ (2 + ε_lb) := Real.mul_rpow zero_le_two hn_pos.le
      _ ≤ 8 * (n : ℝ) ^ (2 + ε_lb) := mul_le_mul_of_nonneg_right h2pow (by positivity)
  have hint_nn : 0 ≤ ∫ y in Icc (ex3Alpha δ x) (x - ex3Alpha δ x),
      ex3BlockRaw midVal (x - y) * ex3BlockRaw midVal y :=
    setIntegral_nonneg measurableSet_Icc fun _ _ ↦
      mul_nonneg (ex3BlockRaw_nonneg hmid_pos _) (ex3BlockRaw_nonneg hmid_pos _)
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (div_nonneg hint_nn (ex3BlockRaw_pos hmid_pos hx_pos.le).le)]
  have hexp_div : Real.exp (-(n : ℝ)) / Real.exp (-((n + 1 : ℕ) : ℝ)) = Real.exp 1 := by
    rw [← Real.exp_sub]; congr 1; push_cast; ring
  have hrp_div : (n : ℝ) ^ (2 * δ - 4) * (n : ℝ) ^ (2 + ε_lb) = (n : ℝ) ^ (-s) := by
    rw [← Real.rpow_add hn_pos]; congr 1; dsimp only [s, δ]; ring
  calc (∫ y in Icc (ex3Alpha δ x) (x - ex3Alpha δ x),
          ex3BlockRaw midVal (x - y) * ex3BlockRaw midVal y) / ex3BlockRaw midVal x
      ≤ (9216 * Real.exp 1 * Real.exp (-(n : ℝ)) * (n : ℝ) ^ (2 * δ - 4)) /
          ex3W ε_lb (n + 1) :=
        (div_le_div₀ (by positivity) (hM₀ x hxM) (ex3W_pos ε_lb (by omega))
          (ex3BlockRaw_ge_on_block hε0 hmid_lb hn4 (Ioc_subset_Icc_self hxn))).trans
          (div_le_div_of_nonneg_right hnum_le (ex3W_nonneg ε_lb _))
    _ = 9216 * Real.exp 1 * Real.exp 1 *
          ((n : ℝ) ^ (2 * δ - 4) * ((n + 1 : ℕ) : ℝ) ^ (2 + ε_lb)) := by
        rw [ex3W_def, Real.rpow_neg (by positivity), ← hexp_div]; field_simp
    _ ≤ 9216 * Real.exp 1 * Real.exp 1 * ((n : ℝ) ^ (2 * δ - 4) * (8 * (n : ℝ) ^ (2 + ε_lb))) := by
        gcongr
    _ = K * (n : ℝ) ^ (-s) := by
        dsimp only [K]
        rw [show Real.exp 2 = Real.exp 1 * Real.exp 1 by rw [← Real.exp_add]; norm_num]
        linear_combination (73728 * Real.exp 1 * Real.exp 1) * hrp_div
    _ < η := hN₁ n hnN

private lemma ex3W_mid_diff {ε : ℝ} (hε0 : 0 ≤ ε) : ∀ n ≥ 4, |ex3W ε n - ex3V n| ≤ ex3V n :=
  fun n hn ↦ by
    rw [abs_of_nonpos (sub_nonpos.mpr (ex3W_le_ex3V hε0 (by omega))), neg_sub]
    linarith [ex3W_nonneg ε n]

private lemma ex3U_mid_diff {ε : ℝ} (hε0 : 0 ≤ ε) : ∀ n ≥ 4, |ex3U ε n - ex3V n| ≤ ex3V n :=
  fun n hn ↦ by
    rw [abs_of_nonneg (sub_nonneg.mpr (ex3V_le_ex3U hε0 (by omega)))]
    linarith [ex3U_le_two_mul_ex3V ε n]

private lemma ex3W_zero_eq_ex3V (n : ℕ) : ex3W 0 n = ex3V n := by
  rw [ex3W_def, ex3V_def, add_zero, Real.rpow_neg (Nat.cast_nonneg n), Real.rpow_two]

/-- `ex3FPlus ε` belongs to the long-tailed class `ℒ` when `0 ≤ ε < 2 / 3`. -/
theorem isLongTailedFn_ex3FPlus {ε : ℝ} (hε0 : 0 ≤ ε) (hε23 : ε < 2 / 3) :
    IsLongTailedFn (ex3FPlus ε) := by
  rw [show ex3FPlus ε = normalizeDensity (ex3RawFPlus ε) from funext (ex3FPlus_def ε),
    ex3RawFPlus_eq_block]
  exact isLongTailedFn_ex3BlockRaw hε0 (by linarith) (fun n hn ↦ ex3W_pos ε (by omega))
    (ex3W_mid_diff hε0) (fun _ _ ↦ le_rfl)

/-- `ex3FPlus ε` is subexponential (`ex3FPlus ε ∈ 𝒮`) when `0 ≤ ε < 2 / 3`. -/
theorem isSubexpDensity_ex3FPlus {ε : ℝ} (hε0 : 0 ≤ ε) (hε23 : ε < 2 / 3) :
    IsSubexpDensity (ex3FPlus ε) := by
  rw [show ex3FPlus ε = normalizeDensity (ex3RawFPlus ε) from funext (ex3FPlus_def ε),
    ex3RawFPlus_eq_block]
  exact isSubexpDensity_ex3BlockRaw hε0 hε23 (fun n hn ↦ ex3W_pos ε (by omega))
    (ex3W_mid_diff hε0) (fun _ _ ↦ le_rfl)

/-- `ex3G ε` belongs to the long-tailed class `ℒ` when `0 ≤ ε`. -/
theorem isLongTailedFn_ex3G {ε : ℝ} (hε0 : 0 ≤ ε) : IsLongTailedFn (ex3G ε) := by
  rw [show ex3G ε = normalizeDensity (ex3RawG ε) from funext (ex3G_def ε), ex3RawG_eq_block]
  exact isLongTailedFn_ex3BlockRaw le_rfl (by norm_num) (fun n hn ↦
    (ex3V_pos (by omega)).trans_le (ex3V_le_ex3U hε0 (by omega))) (ex3U_mid_diff hε0)
    fun n hn ↦ (ex3W_zero_eq_ex3V n).symm ▸ ex3V_le_ex3U hε0 (by omega)

/-- `ex3G ε` is subexponential (`ex3G ε ∈ 𝒮`) when `0 ≤ ε`. -/
theorem isSubexpDensity_ex3G {ε : ℝ} (hε0 : 0 ≤ ε) : IsSubexpDensity (ex3G ε) := by
  rw [show ex3G ε = normalizeDensity (ex3RawG ε) from funext (ex3G_def ε), ex3RawG_eq_block]
  exact isSubexpDensity_ex3BlockRaw le_rfl (by norm_num) (fun n hn ↦
    (ex3V_pos (by omega)).trans_le (ex3V_le_ex3U hε0 (by omega))) (ex3U_mid_diff hε0)
    fun n hn ↦ (ex3W_zero_eq_ex3V n).symm ▸ ex3V_le_ex3U hε0 (by omega)

/-- `ex3H` belongs to the long-tailed class `ℒ`. -/
theorem isLongTailedFn_ex3H : IsLongTailedFn ex3H :=
  (funext ex3H_def : ex3H = _).symm ▸ ex3RawH_eq_block ▸
    isLongTailedFn_ex3BlockRaw le_rfl (by norm_num) (fun _ hn ↦ ex3V_pos (by omega))
      (fun n _ ↦ by rw [sub_self, abs_zero]; exact ex3V_nonneg n)
      (fun n _ ↦ (ex3W_zero_eq_ex3V n).le)

/-- `ex3H` is subexponential (`ex3H ∈ 𝒮`). -/
theorem isSubexpDensity_ex3H : IsSubexpDensity ex3H :=
  (funext ex3H_def : ex3H = _).symm ▸ ex3RawH_eq_block ▸
    isSubexpDensity_ex3BlockRaw le_rfl (by norm_num) (fun _ hn ↦ ex3V_pos (by omega))
      (fun n _ ↦ by rw [sub_self, abs_zero]; exact ex3V_nonneg n)
      (fun n _ ↦ (ex3W_zero_eq_ex3V n).le)

/-- Positive-half counterexample in `𝒮 ∩ 𝒟^c` (`ε ∈ (0, 2 / 3)`): `ex3FPlus ε` is a positive-half
subexponential probability density that is not almost decreasing. -/
theorem example3_fPlus_subexp_not_ald {ε : ℝ} (hε0 : 0 < ε) (hε23 : ε < 2 / 3) :
    IsPosProbDensity (ex3FPlus ε) ∧ IsLongTailedFn (ex3FPlus ε) ∧
      IsSubexpDensity (ex3FPlus ε) ∧ ¬ IsAlmostDecreasing (ex3FPlus ε) :=
  ⟨isPosProbDensity_ex3FPlus hε0.le, isLongTailedFn_ex3FPlus hε0.le hε23,
    isSubexpDensity_ex3FPlus hε0.le hε23, not_isAlmostDecreasing_ex3FPlus hε0⟩

end SubexponentialPositiveHalf

end Papers.arxiv_2308_16727
