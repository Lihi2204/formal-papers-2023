module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Geir Agnarsson, Elie Alhajjar, and
Aleyah Dawkins, "On locally finite ordered rooted trees and their rooted subtrees",
arXiv:2312.11379 (v1), https://arxiv.org/abs/2312.11379v1. Original paper copyright (c) 2023
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import Papers.arxiv_2312_11379.MockInverse
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Stirling Extension, Convex Bijection Inversion, and Lambert $W$ Mock-Inverse Asymptotics

Stirling-extension and Lambert $W$ asymptotic theorems from Section 3.1 of Agnarsson, Alhajjar,
and Dawkins (`arXiv:2312.11379v1`): the boundary threshold model $f_c(n) = c^n (n - 1)!$
(`thresholdModel`), smooth Stirling extension $g_c(x)$ (`stirlingExt`) and exact ratio limit
$f_c(n) / g_c(n) \to e^{-1/2}$, asymptotic equivalence of inverses of
convex bijections, explicit Lambert $W$ inverse $g_c^{-1}(y)$
(`stirlingExtInv`), mock-inverse sandwiching and equivalence, and parameter-free $\lfloor \ln n
/ \ln \ln n \rfloor$ asymptotics
(`\label{cor:Lambert}`(ii)).

## Main declarations

- `Papers.arxiv_2312_11379.thresholdModel`, `Papers.arxiv_2312_11379.stirlingExt`,
  `Papers.arxiv_2312_11379.stirlingExtInv`
- `Papers.arxiv_2312_11379.tendsto_thresholdModel_div_stirlingExt`,
  `Papers.arxiv_2312_11379.not_isEquivalent_thresholdModel_stirlingExt`,
  `Papers.arxiv_2312_11379.isEquivalent_thresholdModel_exp_neg_half_mul_stirlingExt`
- `Papers.arxiv_2312_11379.isEquivalent_invFunOn_Ioi`,
  `Papers.arxiv_2312_11379.bijOn_stirlingExt`, `Papers.arxiv_2312_11379.convexOn_stirlingExt`
- `Papers.arxiv_2312_11379.isEquivalent_stirlingExtInv`,
  `Papers.arxiv_2312_11379.isEquivalent_floor_stirlingExtInv`,
  `Papers.arxiv_2312_11379.isEquivalent_seqMockInverse_thresholdModel`,
  `Papers.arxiv_2312_11379.IsThresholdFunction.exists_floor_stirlingExtInv_bounds`,
  `Papers.arxiv_2312_11379.IsThresholdFunction.isEquivalent_mockInverse_floor_stirlingExtInv`,
  `Papers.arxiv_2312_11379.IsThresholdFunction.isEquivalent_mockInverse_floor_log_div_log_log`

## Source correspondence

Corresponds to `arxiv_ver1.tex` (`arXiv:2312.11379v1`):
- `\label{eqn:f-sim}`, `\label{eqn:W-formula}` (lines 1502–1632):
  `thresholdModel`, `stirlingExt`, `stirlingExtInv`, `tendsto_thresholdModel_div_stirlingExt`,
  `not_isEquivalent_thresholdModel_stirlingExt`,
  `isEquivalent_thresholdModel_exp_neg_half_mul_stirlingExt`, `isEquivalent_invFunOn_Ioi`,
  `strictMonoOn_stirlingExt`, `convexOn_stirlingExt`, `bijOn_stirlingExt`,
  `stirlingExtInv_stirlingExt`, `stirlingExt_stirlingExtInv`.
- `\label{thm:Lambert-main}`, `\label{cor:Lambert}`(ii) (lines 1636–1698):
  `isEquivalent_stirlingExtInv`, `isEquivalent_floor_stirlingExtInv`,
  `tendsto_floor_stirlingExtInv_div_floor_inv_exp_mul`,
  `not_isEquivalent_floor_stirlingExtInv_floor_inv_exp_mul`,
  `isEquivalent_seqMockInverse_thresholdModel`,
  `IsThresholdFunction.exists_floor_stirlingExtInv_bounds`,
  `IsThresholdFunction.isEquivalent_mockInverse_floor_stirlingExtInv`,
  `IsThresholdFunction.isEquivalent_mockInverse_floor_log_div_log_log`.

## Formalization Notes

1. `arxiv_ver1.tex`, Eq. (15) (`\label{eqn:f-sim}`, lines 1502–1506): substituting
   $(n - 1)^{n - 1/2} \sim e^{-1/2} (n - 1/2)^{n - 1/2}$ omits the factor $e^{-1/2}$, so
   $f_c(n) / g_c(n) \to e^{-1/2}$ rather than $1$; this constant factor does not affect
   `\label{thm:Lambert-main}`.
2. `arxiv_ver1.tex`, lines 1676–1684 and `\label{cor:Lambert}`(ii) (lines 1693–1698): passing
   from $e^{W_0(\dots) + 1}$ to $e^{W_0(\dots)}$ drops a factor of $e$, so
   $g_c^{-1}(y) \sim \ln y / \ln \ln y$ rather than $e^{-1} \ln y / \ln \ln y$.
-/

@[expose] public section

namespace Papers.arxiv_2312_11379

open Asymptotics Filter Real Set
open scoped Asymptotics Topology

/-! ### Stirling extension, convex inverse equivalence, and Lambert $W$ inversion -/

/-- Boundary threshold model $f_c(n) = c^n (n - 1)!$ ($c \in \mathbb{R}$, $n \in \mathbb{N}$). -/
noncomputable def thresholdModel (c : ℝ) (n : ℕ) : ℝ := c ^ n * ((n - 1).factorial : ℝ)
theorem thresholdModel_def (c : ℝ) (n : ℕ) :
    thresholdModel c n = c ^ n * ((n - 1).factorial : ℝ) := rfl
@[simp, grind =] theorem thresholdModel_apply (c : ℝ) (n : ℕ) :
    thresholdModel c n = c ^ n * ((n - 1).factorial : ℝ) := rfl

/-- Smooth Stirling-type extension
$g_c(x) = \sqrt{2 \pi e c} \, (x - 1/2)^{x - 1/2} (c / e)^{x - 1/2}$. -/
noncomputable def stirlingExt (c x : ℝ) : ℝ :=
  sqrt (2 * Real.pi * exp 1 * c) * (x - 1 / 2) ^ (x - 1 / 2) * (c / exp 1) ^ (x - 1 / 2)
theorem stirlingExt_def (c x : ℝ) : stirlingExt c x =
    sqrt (2 * Real.pi * exp 1 * c) * (x - 1 / 2) ^ (x - 1 / 2) * (c / exp 1) ^ (x - 1 / 2) := rfl
@[simp, grind =] theorem stirlingExt_apply (c x : ℝ) : stirlingExt c x =
    sqrt (2 * Real.pi * exp 1 * c) * (x - 1 / 2) ^ (x - 1 / 2) * (c / exp 1) ^ (x - 1 / 2) := rfl

private lemma stirlingExt_eq_mul_exp {c x : ℝ} (hc : 0 < c) (hx : 1 / 2 < x) :
    stirlingExt c x =
      sqrt (2 * Real.pi * exp 1 * c) * exp ((x - 1 / 2) * log ((c / exp 1) * (x - 1 / 2))) := by
  have hu : 0 < x - 1 / 2 := sub_pos.mpr hx
  have hq : 0 < c / exp 1 := div_pos hc (exp_pos 1)
  rw [stirlingExt_apply, rpow_def_of_pos hu, rpow_def_of_pos hq, mul_assoc, ← exp_add,
    log_mul hq.ne' hu.ne']
  congr 2; ring

private lemma stirlingExt_pos {c x : ℝ} (hc : 0 < c) (hx : 1 / 2 < x) :
    0 < stirlingExt c x := by rw [stirlingExt_eq_mul_exp hc hx]; positivity

private lemma tendsto_stirlingExt_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (stirlingExt c) atTop atTop := by
  let A : ℝ := sqrt (2 * Real.pi * exp 1 * c)
  have hA : 0 < A := by dsimp only [A]; positivity
  have hu : Tendsto (fun x : ℝ ↦ x - 1 / 2) atTop atTop :=
    tendsto_id.atTop_add tendsto_const_nhds
  have hlog : Tendsto (fun x : ℝ ↦ log ((c / exp 1) * (x - 1 / 2))) atTop atTop :=
    tendsto_log_atTop.comp (Tendsto.const_mul_atTop (div_pos hc (exp_pos 1)) hu)
  refine (Tendsto.const_mul_atTop hA (tendsto_exp_atTop.comp (hu.atTop_mul_atTop₀ hlog))).congr' ?_
  filter_upwards [eventually_gt_atTop (1 / 2 : ℝ)] with x hx
  exact (stirlingExt_eq_mul_exp hc hx).symm

/-- Exact ratio limit: for every $c > 0$, $f_c(n) / g_c(n) \to e^{-1/2}$ as $n \to \infty$. -/
theorem tendsto_thresholdModel_div_stirlingExt {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ thresholdModel c n / stirlingExt c (n : ℝ)) atTop (𝓝 (exp (-1 / 2))) := by
  let S : ℕ → ℝ := fun n ↦
    c ^ n * (sqrt (2 * ((n - 1 : ℕ) : ℝ) * Real.pi) * (((n - 1 : ℕ) : ℝ) / exp 1) ^ (n - 1))
  have hsub_top : Tendsto (fun n : ℕ ↦ n - 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun M ↦ ⟨M + 1, fun _ hn ↦ by omega⟩
  have hStirling : thresholdModel c ~[atTop] S :=
    IsEquivalent.refl.mul (Stirling.factorial_isEquivalent_stirling.comp_tendsto hsub_top)
  have hS_ne : ∀ᶠ n : ℕ in atTop, S n ≠ 0 := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have : 0 < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    dsimp only [S]; positivity
  have h1 : Tendsto (thresholdModel c / S) atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one hS_ne).mp hStirling
  have hslope : Tendsto (fun t : ℝ ↦ log (1 + t) / t) (𝓝[≠] 0) (𝓝 1) := by
    have hd : HasDerivAt (fun t : ℝ ↦ log (1 + t)) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add 1 |>.log (by norm_num)
    simpa [div_eq_inv_mul] using hd.tendsto_slope_zero
  have ht_nhds : Tendsto (fun u : ℝ ↦ -(1 / (2 * u))) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    have h2 : Tendsto (fun u : ℝ ↦ 2 * u) atTop atTop :=
      Tendsto.const_mul_atTop (two_pos : (0 : ℝ) < 2) tendsto_id
    refine ⟨by simpa [one_div] using (tendsto_inv_atTop_zero.comp h2).neg, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    exact neg_ne_zero.mpr (one_div_ne_zero (by positivity))
  have hulog : Tendsto (fun u : ℝ ↦ u * log (1 + -(1 / (2 * u)))) atTop (𝓝 (-1 / 2)) := by
    refine (by simpa using tendsto_const_nhds.mul (hslope.comp ht_nhds) :
        Tendsto (fun u : ℝ ↦ (-1 / 2) * (log (1 + -(1 / (2 * u))) / -(1 / (2 * u))))
          atTop (𝓝 (-1 / 2))).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    field_simp [hu.ne']
  have hu_top : Tendsto (fun n : ℕ ↦ (n : ℝ) - 1 / 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have h2 : Tendsto (fun n : ℕ ↦ S n / stirlingExt c (n : ℝ)) atTop (𝓝 (exp (-1 / 2))) := by
    refine ((continuous_exp.tendsto (-1 / 2)).comp (hulog.comp hu_top)).congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hx1 : 0 < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn; linarith
    have hxhalf : 1 / 2 < (n : ℝ) := by linarith
    have hu_pos : 0 < (n : ℝ) - 1 / 2 := sub_pos.mpr hxhalf
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    have h1_sub : 1 + -(1 / (2 * ((n : ℝ) - 1 / 2))) = ((n : ℝ) - 1) / ((n : ℝ) - 1 / 2) := by
      rw [eq_div_iff hu_pos.ne']
      have hmul2 : -(1 / (2 * ((n : ℝ) - 1 / 2))) * ((n : ℝ) - 1 / 2) = -1 / 2 := by
        rw [neg_mul, one_div_mul_eq_div, mul_comm 2, div_mul_eq_div_div, div_self hu_pos.ne']; ring
      linarith
    have hS_pos : 0 < S n := by dsimp only [S]; rw [hcast]; positivity
    have hg_pos : 0 < stirlingExt c (n : ℝ) := stirlingExt_pos hc hxhalf
    dsimp only [Function.comp_def]; rw [h1_sub, ← exp_log (div_pos hS_pos hg_pos)]; congr 1
    rw [log_div hS_pos.ne' hg_pos.ne', log_div hx1.ne' hu_pos.ne',
      stirlingExt_eq_mul_exp hc hxhalf]; dsimp only [S]
    rw [hcast, log_mul (pow_pos hc n).ne' (by positivity), log_pow,
      log_mul (by positivity) (by positivity), log_sqrt (by positivity),
      show 2 * ((n : ℝ) - 1) * Real.pi = (2 * Real.pi) * ((n : ℝ) - 1) by ring,
      log_mul (by positivity) hx1.ne', log_pow, log_div hx1.ne' (exp_pos 1).ne', log_exp,
      Nat.cast_sub (by omega), Nat.cast_one, log_mul (by positivity) (exp_pos _).ne', log_exp,
      log_sqrt (by positivity), log_mul (by positivity) hc.ne',
      log_mul (by positivity) (exp_pos 1).ne', log_exp,
      log_mul (div_pos hc (exp_pos 1)).ne' hu_pos.ne', log_div hc.ne' (exp_pos 1).ne', log_exp]
    ring
  have hmul := h1.mul h2; rw [one_mul] at hmul; refine hmul.congr' ?_
  filter_upwards [hS_ne] with n hSn; rw [Pi.div_apply]; field_simp [hSn]

/-- For every $c > 0$, $f_c(n) = c^n (n - 1)!$ tends to $+\infty$ as $n \to \infty$. -/
theorem tendsto_thresholdModel_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (thresholdModel c) atTop atTop := by
  have hg_top := (tendsto_stirlingExt_atTop hc).comp tendsto_natCast_atTop_atTop
  refine ((tendsto_thresholdModel_div_stirlingExt hc).pos_mul_atTop (exp_pos _) hg_top).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have h1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  exact div_mul_cancel₀ _ (stirlingExt_pos hc (by linarith)).ne'

/-- Disproof of the unscaled asymptotic equivalence $f_c(n) \sim g_c(n)$ for $c > 0$. -/
theorem not_isEquivalent_thresholdModel_stirlingExt {c : ℝ} (hc : 0 < c) :
    ¬ ((fun n : ℕ ↦ thresholdModel c n) ~[atTop] (fun n : ℕ ↦ stirlingExt c (n : ℝ))) := by
  intro heqv
  have hg_ne : ∀ᶠ n : ℕ in atTop, stirlingExt c (n : ℝ) ≠ 0 := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have h1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    exact (stirlingExt_pos hc (by linarith)).ne'
  have heq : exp (-1 / 2) = 1 := tendsto_nhds_unique (tendsto_thresholdModel_div_stirlingExt hc)
    ((isEquivalent_iff_tendsto_one hg_ne).mp heqv)
  have hlt : exp (-1 / 2) < exp 0 := exp_lt_exp.mpr (by norm_num)
  rw [exp_zero] at hlt; linarith

/-- Sharp repaired Stirling asymptotic equivalence: $f_c(n) \sim e^{-1/2} g_c(n)$ for $c > 0$. -/
theorem isEquivalent_thresholdModel_exp_neg_half_mul_stirlingExt {c : ℝ} (hc : 0 < c) :
    (fun n : ℕ ↦ thresholdModel c n) ~[atTop]
      (fun n : ℕ ↦ exp (-1 / 2) * stirlingExt c (n : ℝ)) := by
  apply isEquivalent_of_tendsto_one
  have h := (tendsto_thresholdModel_div_stirlingExt hc).div_const (exp (-1 / 2))
  rw [div_self (exp_ne_zero _)] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n _
  rw [Pi.div_apply, div_div, mul_comm (stirlingExt c (n : ℝ))]

/-- Asymptotic equivalence of inverses on $(0, \infty)$: if $f, g : \mathbb{R} \to \mathbb{R}$ are
monotone bijections of $(0, \infty)$ onto $(0, \infty)$ with $f(x) \le g(x)$ for all $x > 0$,
$f$ convex on $(0, \infty)$, and $f(x) \sim g(x)$ as $x \to +\infty$, then
$f^{-1}(x) \sim g^{-1}(x)$ as $x \to +\infty$. -/
theorem isEquivalent_invFunOn_Ioi {f g : ℝ → ℝ}
    (hf_mono : MonotoneOn f (Ioi 0)) (hg_mono : MonotoneOn g (Ioi 0))
    (hf_bij : BijOn f (Ioi 0) (Ioi 0)) (hg_bij : BijOn g (Ioi 0) (Ioi 0))
    (hfg_le : ∀ x > 0, f x ≤ g x) (hf_conv : ConvexOn ℝ (Ioi 0) f)
    (hfg_eqv : f ~[atTop] g) :
    Function.invFunOn f (Ioi 0) ~[atTop] Function.invFunOn g (Ioi 0) := by
  let finv := Function.invFunOn f (Ioi 0); let ginv := Function.invFunOn g (Ioi 0)
  have hf_strict : StrictMonoOn f (Ioi 0) := fun a ha b hb hab ↦
    lt_of_le_of_ne (hf_mono ha hb hab.le) fun heq ↦ hab.ne (hf_bij.injOn ha hb heq)
  have hfinv_mem : ∀ y > 0, 0 < finv y := fun _ hy ↦ Function.invFunOn_mem (hf_bij.surjOn hy)
  have hfinv_eq : ∀ y > 0, f (finv y) = y := fun _ hy ↦ Function.invFunOn_eq (hf_bij.surjOn hy)
  have hginv_mem : ∀ y > 0, 0 < ginv y := fun _ hy ↦ Function.invFunOn_mem (hg_bij.surjOn hy)
  have hginv_eq : ∀ y > 0, g (ginv y) = y := fun _ hy ↦ Function.invFunOn_eq (hg_bij.surjOn hy)
  have hginv_left : ∀ x > 0, ginv (g x) = x := fun x hx ↦
    hg_bij.injOn (hginv_mem (g x) (hg_bij.mapsTo hx)) hx (hginv_eq (g x) (hg_bij.mapsTo hx))
  have hginv_mono : MonotoneOn ginv (Ioi 0) := by
    intro y₁ hy₁ y₂ hy₂ hy; by_contra hlt; push Not at hlt
    have hg_strict : StrictMonoOn g (Ioi 0) := fun a ha b hb hab ↦
      lt_of_le_of_ne (hg_mono ha hb hab.le) fun heq ↦ hab.ne (hg_bij.injOn ha hb heq)
    have h := hg_strict (hginv_mem y₂ hy₂) (hginv_mem y₁ hy₁) hlt
    rw [hginv_eq y₂ hy₂, hginv_eq y₁ hy₁] at h; linarith
  have hginv_top : Tendsto ginv atTop atTop := by
    rw [tendsto_atTop_atTop]; intro M
    let t : ℝ := max 1 M
    have ht : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left 1 M)
    have hgt : 0 < g t := hg_bij.mapsTo ht
    refine ⟨g t, fun y hy ↦ (le_max_right 1 M).trans ?_⟩
    change t ≤ ginv y; rw [← hginv_left t ht]; exact hginv_mono hgt (hgt.trans_le hy) hy
  have hf_zero : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨u₀, hu₀_pos, hfu₀⟩ := hf_bij.surjOn (half_pos hε)
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Iio_mem_nhds hu₀_pos] with u hu hu_pos
    rw [Real.dist_eq, sub_zero, abs_of_pos (hf_bij.mapsTo hu_pos)]
    linarith [hfu₀ ▸ hf_mono hu_pos hu₀_pos hu.le]
  have hslope_mono : ∀ {t s : ℝ}, 0 < t → t ≤ s → f t / t ≤ f s / s := by
    intro t s ht hts; rcases eq_or_lt_of_le hts with rfl | hlt
    · exact le_rfl
    · have hs : 0 < s := ht.trans hlt
      have hineq : ∀ u ∈ Ioo 0 t, (s - u) * f t ≤ (s - t) * f u + (t - u) * f s := by
        intro u ⟨hu0, hut⟩
        have hsu : 0 < s - u := by linarith
        have ha : 0 ≤ (s - t) / (s - u) := div_nonneg (by linarith) hsu.le
        have hb : 0 ≤ (t - u) / (s - u) := div_nonneg (by linarith) hsu.le
        have hab : (s - t) / (s - u) + (t - u) / (s - u) = 1 := by field_simp [hsu.ne']; ring
        have hcomb : ((s - t) / (s - u)) • u + ((t - u) / (s - u)) • s = t := by
          simp only [smul_eq_mul]; field_simp [hsu.ne']; ring
        have hcvx := hf_conv.2 hu0 hs ha hb hab
        rw [hcomb] at hcvx; simp only [smul_eq_mul] at hcvx
        calc (s - u) * f t
            ≤ (s - u) * ((s - t) / (s - u) * f u + (t - u) / (s - u) * f s) :=
              mul_le_mul_of_nonneg_left hcvx hsu.le
          _ = (s - t) * f u + (t - u) * f s := by field_simp [hsu.ne']
      have hlhs : Tendsto (fun u : ℝ ↦ (s - u) * f t) (𝓝[>] 0) (𝓝 ((s - 0) * f t)) :=
        ((continuousAt_const.sub continuousAt_id).mul continuousAt_const).tendsto.mono_left
          nhdsWithin_le_nhds
      have hrhs : Tendsto (fun u : ℝ ↦ (s - t) * f u + (t - u) * f s) (𝓝[>] 0)
          (𝓝 ((s - t) * 0 + (t - 0) * f s)) :=
        (hf_zero.const_mul (s - t)).add
          (((continuousAt_const.sub continuousAt_id).mul continuousAt_const).tendsto.mono_left
            nhdsWithin_le_nhds)
      have hmem_Ioo : Ioo 0 t ∈ 𝓝[>] (0 : ℝ) :=
        mem_nhdsWithin.mpr ⟨Iio t, isOpen_Iio, ht, fun _ ⟨hu1, hu2⟩ ↦ ⟨hu2, hu1⟩⟩
      have hlim := le_of_tendsto_of_tendsto hlhs hrhs (eventually_of_mem hmem_Ioo hineq)
      simp only [sub_zero, mul_zero, zero_add] at hlim
      rw [div_le_div_iff₀ ht hs]; linarith
  have hts_le : ∀ {t : ℝ}, 0 < t → t ≤ finv (g t) := by
    intro t ht; have hgt : 0 < g t := hg_bij.mapsTo ht
    by_contra hlt; push Not at hlt
    have := hf_strict (hfinv_mem (g t) hgt) ht hlt
    linarith [hfg_le t ht, hfinv_eq (g t) hgt]
  have hfg_lim : Tendsto (f / g) atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one ((eventually_gt_atTop (0 : ℝ)).mono fun _ ht ↦
      (hg_bij.mapsTo ht).ne')).mp hfg_eqv
  have hcomp_lim : Tendsto (fun t : ℝ ↦ t / finv (g t)) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hfg_lim tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hgt : 0 < g t := hg_bij.mapsTo ht
      have hs_pos : 0 < finv (g t) := hfinv_mem (g t) hgt
      have hsl := hslope_mono ht (hts_le ht); rw [hfinv_eq (g t) hgt] at hsl
      calc (f / g) t = (t / g t) * (f t / t) := by rw [Pi.div_apply]; field_simp [ht.ne', hgt.ne']
        _ ≤ (t / g t) * (g t / finv (g t)) :=
          mul_le_mul_of_nonneg_left hsl (div_nonneg ht.le hgt.le)
        _ = t / finv (g t) := by field_simp [hgt.ne', hs_pos.ne']
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact (div_le_one (hfinv_mem (g t) (hg_bij.mapsTo ht))).mpr (hts_le ht)
  have hinv_comp : Tendsto (fun t : ℝ ↦ finv (g t) / t) atTop (𝓝 1) := by
    simpa [inv_div] using hcomp_lim.inv₀ one_ne_zero
  apply isEquivalent_of_tendsto_one
  refine (hinv_comp.comp hginv_top).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  simp only [Function.comp_def, Pi.div_apply, finv, ginv, hginv_eq x hx]

/-- Explicit Lambert $W$ inverse formula
$g_c^{-1}(y) = c^{-1} \exp(W_0(\frac{c}{e} \ln(y / \sqrt{2 \pi e c})) + 1) + 1/2$. -/
noncomputable def stirlingExtInv (c y : ℝ) : ℝ :=
  c⁻¹ * exp (lambertW ((c / exp 1) * log (y / sqrt (2 * Real.pi * exp 1 * c))) + 1) + 1 / 2
theorem stirlingExtInv_def (c y : ℝ) : stirlingExtInv c y = c⁻¹ * exp (lambertW ((c / exp 1) *
    log (y / sqrt (2 * Real.pi * exp 1 * c))) + 1) + 1 / 2 := rfl
@[simp, grind =] theorem stirlingExtInv_apply (c y : ℝ) : stirlingExtInv c y =
    c⁻¹ * exp (lambertW ((c / exp 1) * log (y / sqrt (2 * Real.pi * exp 1 * c))) + 1) + 1 / 2 := rfl

private lemma stirlingExt_at_left_endpoint {c : ℝ} (hc : 0 < c) :
    stirlingExt c (1 / 2 + c⁻¹) = sqrt (2 * Real.pi * exp 1 * c) * exp (-c⁻¹) := by
  rw [stirlingExt_eq_mul_exp hc (by linarith [inv_pos.mpr hc])]; congr 2
  have h1 : 1 / 2 + c⁻¹ - 1 / 2 = c⁻¹ := by ring
  have h2 : (c / exp 1) * c⁻¹ = exp (-1) := by rw [exp_neg]; field_simp [hc.ne', (exp_pos 1).ne']
  rw [h1, h2, log_exp]; ring

/-- For every $c > 0$, `stirlingExt c` is strictly increasing on $[1/2 + c^{-1}, \infty)$. -/
theorem strictMonoOn_stirlingExt {c : ℝ} (hc : 0 < c) :
    StrictMonoOn (stirlingExt c) (Ici (1 / 2 + c⁻¹)) := by
  intro x₁ hx₁ x₂ hx₂ hlt
  have hcinv : 0 < c⁻¹ := inv_pos.mpr hc
  rw [stirlingExt_eq_mul_exp hc (by linarith [mem_Ici.mp hx₁]),
    stirlingExt_eq_mul_exp hc (by linarith [mem_Ici.mp hx₂])]
  refine mul_lt_mul_of_pos_left (exp_lt_exp.mpr ?_) (by positivity)
  let ω : ℝ → ℝ := fun x ↦ (c / exp 1) * (x - 1 / 2)
  have hω_mem : ∀ {x : ℝ}, 1 / 2 + c⁻¹ ≤ x → exp (-1) ≤ ω x := fun hx ↦ by
    dsimp only [ω]; rw [exp_neg]
    calc (exp 1)⁻¹ = (c / exp 1) * c⁻¹ := by field_simp [hc.ne', (exp_pos 1).ne']
      _ ≤ (c / exp 1) * (_ - 1 / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hc.le (exp_pos 1).le)
  have hml := strictMonoOn_mulLog_exp_neg_one (hω_mem hx₁) (hω_mem hx₂)
    (mul_lt_mul_of_pos_left (by linarith) (div_pos hc (exp_pos 1)))
  have hmul := mul_lt_mul_of_pos_left hml (div_pos (exp_pos 1) hc)
  simp only [mulLog_apply, ω] at hmul
  convert hmul using 1 <;> field_simp [hc.ne', (exp_pos 1).ne']

/-- Left-inverse identity: for $c > 0$ and $x \ge 1/2 + c^{-1}$,
`stirlingExtInv c (stirlingExt c x) = x`. -/
theorem stirlingExtInv_stirlingExt {c x : ℝ} (hc : 0 < c) (hx : 1 / 2 + c⁻¹ ≤ x) :
    stirlingExtInv c (stirlingExt c x) = x := by
  let A : ℝ := sqrt (2 * Real.pi * exp 1 * c)
  have hA : 0 < A := by dsimp only [A]; positivity
  let ω : ℝ := (c / exp 1) * (x - 1 / 2)
  have hω : exp (-1) ≤ ω := by
    dsimp only [ω]; rw [exp_neg]
    calc (exp 1)⁻¹ = (c / exp 1) * c⁻¹ := by field_simp [hc.ne', (exp_pos 1).ne']
      _ ≤ (c / exp 1) * (x - 1 / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hc.le (exp_pos 1).le)
  rw [stirlingExtInv_apply, stirlingExt_eq_mul_exp hc (by linarith [inv_pos.mpr hc])]
  change c⁻¹ * exp (lambertW ((c / exp 1) * log (A * exp ((x - 1 / 2) * log ω) / A)) + 1) +
    1 / 2 = x
  rw [mul_div_cancel_left₀ _ hA.ne', log_exp,
    show (c / exp 1) * ((x - 1 / 2) * log ω) = ω * log ω by dsimp [ω]; ring,
    lambertW_mulLog hω, exp_add, exp_log ((exp_pos (-1)).trans_le hω)]
  dsimp only [ω]; field_simp [hc.ne', (exp_pos 1).ne']; ring

private lemma neg_exp_neg_one_le_stirlingExtInv_arg {c y : ℝ} (hc : 0 < c)
    (hy : sqrt (2 * Real.pi * exp 1 * c) * exp (-c⁻¹) ≤ y) :
    -exp (-1) ≤ (c / exp 1) * log (y / sqrt (2 * Real.pi * exp 1 * c)) := by
  let A : ℝ := sqrt (2 * Real.pi * exp 1 * c)
  have hA : 0 < A := by dsimp only [A]; positivity
  have hlog : -c⁻¹ ≤ log (y / A) := by
    simpa [log_exp] using log_le_log (exp_pos _) ((le_div_iff₀' hA).mpr hy)
  calc -exp (-1) = (c / exp 1) * (-c⁻¹) := by rw [exp_neg]; field_simp [hc.ne', (exp_pos 1).ne']
    _ ≤ (c / exp 1) * log (y / A) :=
      mul_le_mul_of_nonneg_left hlog (div_nonneg hc.le (exp_pos 1).le)

/-- Range bound for `stirlingExtInv` on $[\sqrt{2 \pi e c} \, e^{-c^{-1}}, \infty)$. -/
theorem stirlingExtInv_ge {c y : ℝ} (hc : 0 < c)
    (hy : sqrt (2 * Real.pi * exp 1 * c) * exp (-c⁻¹) ≤ y) :
    1 / 2 + c⁻¹ ≤ stirlingExtInv c y := by
  have hexp : 1 ≤ exp (lambertW ((c / exp 1) * log (y / sqrt (2 * Real.pi * exp 1 * c))) + 1) :=
    one_le_exp (by linarith [lambertW_ge_neg_one (neg_exp_neg_one_le_stirlingExtInv_arg hc hy)])
  rw [stirlingExtInv_apply]; linarith [le_mul_of_one_le_right (inv_pos.mpr hc).le hexp]

/-- Right-inverse identity: for $c > 0$ and $y \ge \sqrt{2 \pi e c} \, e^{-c^{-1}}$,
`stirlingExt c (stirlingExtInv c y) = y`. -/
theorem stirlingExt_stirlingExtInv {c y : ℝ} (hc : 0 < c)
    (hy : sqrt (2 * Real.pi * exp 1 * c) * exp (-c⁻¹) ≤ y) :
    stirlingExt c (stirlingExtInv c y) = y := by
  let A : ℝ := sqrt (2 * Real.pi * exp 1 * c)
  have hA : 0 < A := by dsimp only [A]; positivity
  have hy_pos : 0 < y := (mul_pos hA (exp_pos _)).trans_le hy
  let z : ℝ := (c / exp 1) * log (y / A)
  have hz : -exp (-1) ≤ z := neg_exp_neg_one_le_stirlingExtInv_arg hc hy
  rw [stirlingExt_eq_mul_exp hc (by linarith [stirlingExtInv_ge hc hy, inv_pos.mpr hc]),
    stirlingExtInv_apply]
  change A * exp ((c⁻¹ * exp (lambertW z + 1) + 1 / 2 - 1 / 2) *
    log ((c / exp 1) * (c⁻¹ * exp (lambertW z + 1) + 1 / 2 - 1 / 2))) = y
  have hsub : c⁻¹ * exp (lambertW z + 1) + 1 / 2 - 1 / 2 = c⁻¹ * exp (lambertW z + 1) := by ring
  have hω : (c / exp 1) * (c⁻¹ * exp (lambertW z + 1)) = exp (lambertW z) := by
    rw [exp_add]; field_simp [hc.ne', (exp_pos 1).ne']
  rw [hsub, hω, log_exp]
  have hexp_arg : c⁻¹ * exp (lambertW z + 1) * lambertW z = log (y / A) := by
    calc c⁻¹ * exp (lambertW z + 1) * lambertW z
        = (exp 1 / c) * (lambertW z * exp (lambertW z)) := by rw [exp_add]; ring_nf
      _ = (exp 1 / c) * z := by rw [lambertW_mul_exp hz]
      _ = log (y / A) := by dsimp only [z]; field_simp [hc.ne', (exp_pos 1).ne']
  rw [hexp_arg, exp_log (div_pos hy_pos hA), mul_div_cancel₀ _ hA.ne']

/-- For every $c > 0$, `stirlingExt c` maps $[1/2 + c^{-1}, \infty)$ bijectively onto
$[\sqrt{2 \pi e c} \, e^{-c^{-1}}, \infty)$. -/
theorem bijOn_stirlingExt {c : ℝ} (hc : 0 < c) :
    BijOn (stirlingExt c) (Ici (1 / 2 + c⁻¹))
      (Ici (sqrt (2 * Real.pi * exp 1 * c) * exp (-c⁻¹))) :=
  ⟨fun _ hx ↦ by rw [mem_Ici, ← stirlingExt_at_left_endpoint hc]
                 exact (strictMonoOn_stirlingExt hc).monotoneOn self_mem_Ici hx hx,
    (strictMonoOn_stirlingExt hc).injOn,
    fun y hy ↦ ⟨stirlingExtInv c y, stirlingExtInv_ge hc hy, stirlingExt_stirlingExtInv hc hy⟩⟩

/-- For every $c > 0$, `stirlingExtInv c` is strictly increasing on
$[\sqrt{2 \pi e c} \, e^{-c^{-1}}, \infty)$. -/
theorem strictMonoOn_stirlingExtInv {c : ℝ} (hc : 0 < c) :
    StrictMonoOn (stirlingExtInv c) (Ici (sqrt (2 * Real.pi * exp 1 * c) * exp (-c⁻¹))) := by
  intro y₁ hy₁ y₂ hy₂ hlt; by_contra hle; push Not at hle
  have h := (strictMonoOn_stirlingExt hc).monotoneOn
    (stirlingExtInv_ge hc hy₂) (stirlingExtInv_ge hc hy₁) hle
  rw [stirlingExt_stirlingExtInv hc hy₂, stirlingExt_stirlingExtInv hc hy₁] at h; linarith

/-- For every $c > 0$, `stirlingExt c` is convex on $[1/2 + c^{-1}, \infty)$. -/
theorem convexOn_stirlingExt {c : ℝ} (hc : 0 < c) :
    ConvexOn ℝ (Ici (1 / 2 + c⁻¹)) (stirlingExt c) := by
  have hcinv : 0 < c⁻¹ := inv_pos.mpr hc
  let A : ℝ := sqrt (2 * Real.pi * exp 1 * c)
  have hder_at : ∀ x > 1 / 2,
      HasDerivAt (stirlingExt c) (stirlingExt c x * log (c * (x - 1 / 2))) x := by
    intro x hx
    have hu : 0 < x - 1 / 2 := sub_pos.mpr hx
    have hcu : 0 < c * (x - 1 / 2) := mul_pos hc hu
    let φ : ℝ → ℝ := fun t ↦ A * exp ((t - 1 / 2) * log ((c / exp 1) * (t - 1 / 2)))
    have hdu : HasDerivAt (fun t : ℝ ↦ t - 1 / 2) 1 x := (hasDerivAt_id x).sub_const (1 / 2)
    have hdlog := (hdu.const_mul (c / exp 1)).log (mul_pos (div_pos hc (exp_pos 1)) hu).ne'
    have hdmul : HasDerivAt (fun t ↦ (t - 1 / 2) * log ((c / exp 1) * (t - 1 / 2)))
        (log (c * (x - 1 / 2))) x := by
      convert hdu.mul hdlog using 1
      have hdiv_eq : (x - 1 / 2) * ((c / exp 1 * 1) / ((c / exp 1) * (x - 1 / 2))) = 1 := by
        have h2x' : x * 2 - 1 ≠ 0 := by linarith
        field_simp [hc.ne', (exp_pos 1).ne', h2x']
      rw [one_mul, hdiv_eq, div_mul_eq_mul_div, log_div hcu.ne' (exp_pos 1).ne', log_exp]; ring
    have hcongr : stirlingExt c =ᶠ[𝓝 x] φ :=
      eventually_of_mem (Ioi_mem_nhds hx) fun _ ht ↦ stirlingExt_eq_mul_exp hc ht
    convert (hdmul.exp.const_mul A).congr_of_eventuallyEq hcongr using 1
    rw [stirlingExt_eq_mul_exp hc hx, mul_assoc]
  refine (StrictMonoOn.strictConvexOn_of_deriv (convex_Ici _)
    (fun x hx ↦ (hder_at x (by linarith [mem_Ici.mp hx])).continuousAt.continuousWithinAt)
    ?_).convexOn
  rw [interior_Ici]; intro x₁ hx₁ x₂ hx₂ hlt
  have hx₁' : 1 / 2 < x₁ := by linarith [mem_Ioi.mp hx₁]
  have hx₂' : 1 / 2 < x₂ := by linarith [mem_Ioi.mp hx₂]
  rw [(hder_at x₁ hx₁').deriv, (hder_at x₂ hx₂').deriv]
  have hcu₁ : 1 < c * (x₁ - 1 / 2) := by
    have := mul_lt_mul_of_pos_left (by linarith [mem_Ioi.mp hx₁] : c⁻¹ < x₁ - 1 / 2) hc
    rwa [mul_inv_cancel₀ hc.ne'] at this
  exact (mul_lt_mul_of_pos_right
    (strictMonoOn_stirlingExt hc (mem_Ioi.mp hx₁).le (mem_Ioi.mp hx₂).le hlt)
    (log_pos hcu₁)).trans (mul_lt_mul_of_pos_left
      (log_lt_log (zero_lt_one.trans hcu₁) (mul_lt_mul_of_pos_left (by linarith) hc))
      (stirlingExt_pos hc hx₂'))

/-! ### Sharp asymptotics of `stirlingExtInv` and mock-inverse sandwiching -/

private lemma tendsto_log_div_log_log_atTop :
    Tendsto (fun y : ℝ ↦ log y / log (log y)) atTop atTop := by
  have hzero : Tendsto (fun u : ℝ ↦ log u / u) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hpos : ∀ᶠ u : ℝ in atTop, 0 < log u / u :=
    (eventually_gt_atTop (1 : ℝ)).mono fun _ hu ↦ div_pos (log_pos hu) (zero_lt_one.trans hu)
  have hinv := Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.mpr ⟨hzero, hpos⟩)
  exact (hinv.comp tendsto_log_atTop).congr fun y ↦ by
    dsimp only [Function.comp_def]; rw [Pi.inv_apply, inv_div]

private lemma isEquivalent_intFloor_of_tendsto_atTop {α : Type*} {l : Filter α} {u : α → ℝ}
    (hu : Tendsto u l atTop) : (fun x ↦ (Int.floor (u x) : ℝ)) ~[l] u := by
  apply isEquivalent_of_tendsto_one
  have hlow : Tendsto (fun x ↦ 1 - (u x)⁻¹) l (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hu)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [hu.eventually_gt_atTop 0] with x hx
    rw [Pi.div_apply, le_div_iff₀ hx, show (1 - (u x)⁻¹) * u x = u x - 1 by field_simp [hx.ne']]
    exact (Int.sub_one_lt_floor (u x)).le
  · filter_upwards [hu.eventually_gt_atTop 0] with x hx
    rw [Pi.div_apply]; exact (div_le_one hx).mpr (Int.floor_le (u x))

/-- Sharp asymptotic of `stirlingExtInv`: for every $c > 0$,
$g_c^{-1}(y) \sim \ln y / \ln(\ln y)$ as $y \to +\infty$. -/
theorem isEquivalent_stirlingExtInv {c : ℝ} (hc : 0 < c) :
    stirlingExtInv c ~[atTop] (fun y : ℝ ↦ log y / log (log y)) := by
  let A : ℝ := sqrt (2 * Real.pi * exp 1 * c)
  have hA : 0 < A := by dsimp only [A]; positivity
  let yA : ℝ → ℝ := fun y ↦ y / A
  let M : ℝ → ℝ := fun y ↦ log (yA y) / lambertW (log (yA y) / (exp 1 / c))
  have hyA_top : Tendsto yA atTop atTop := tendsto_id.atTop_div_const hA
  have hmain : M ~[atTop] (fun y : ℝ ↦ log (yA y) / log (log (yA y))) :=
    (isEquivalent_log_div_lambertW (div_pos (exp_pos 1) hc)).comp_tendsto hyA_top
  have hshift : (fun y : ℝ ↦ log (yA y) / log (log (yA y))) ~[atTop]
      (fun y : ℝ ↦ log y / log (log y)) := by
    apply isEquivalent_of_tendsto_one
    have hnum : Tendsto (fun y : ℝ ↦ 1 - log A / log y) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_log_atTop)
    have hloglog_top : Tendsto (fun y : ℝ ↦ log (log y)) atTop atTop :=
      tendsto_log_atTop.comp tendsto_log_atTop
    have hl0 : Tendsto (fun y : ℝ ↦ log (1 - log A / log y)) atTop (𝓝 0) := by
      simpa [Function.comp_def, log_one] using (continuousAt_log one_ne_zero).tendsto.comp hnum
    have hden : Tendsto (fun y : ℝ ↦ 1 + log (1 - log A / log y) / log (log y)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (hl0.div_atTop hloglog_top)
    have hquot := hnum.div hden one_ne_zero; rw [div_one] at hquot; refine hquot.congr' ?_
    filter_upwards [eventually_gt_atTop (max (exp 1) (A * exp 1))] with y hy
    have hy_exp : exp 1 < y := (le_max_left _ _).trans_lt hy
    have hy0 : 0 < y := (exp_pos 1).trans hy_exp
    have hlogy1 : 1 < log y := by simpa [log_exp] using log_lt_log (exp_pos 1) hy_exp
    have hlogy0 : 0 < log y := zero_lt_one.trans hlogy1
    have hloglogy0 : 0 < log (log y) := log_pos hlogy1
    have hyAe : exp 1 < yA y := (lt_div_iff₀' hA).mpr ((le_max_right _ _).trans_lt hy)
    have hlogyA1 : 1 < log (yA y) := by simpa [log_exp] using log_lt_log (exp_pos 1) hyAe
    have hloglogyA0 : 0 < log (log (yA y)) := log_pos hlogyA1
    have hratio : 1 - log A / log y = log (yA y) / log y := by
      dsimp only [yA]; rw [log_div hy0.ne' hA.ne']; field_simp [hlogy0.ne']
    have hden_eq : 1 + log (1 - log A / log y) / log (log y) = log (log (yA y)) / log (log y) := by
      have hmul : log (yA y) = log y * (1 - log A / log y) := by
        rw [hratio, mul_div_cancel₀ _ hlogy0.ne']
      have hl : log (log (yA y)) = log (log y) + log (1 - log A / log y) := by
        nth_rw 1 [hmul]; exact log_mul hlogy0.ne'
          (by rw [hratio]; exact (div_pos (zero_lt_one.trans hlogyA1) hlogy0).ne')
      rw [hl]; field_simp [hloglogy0.ne']
    rw [Pi.div_apply, Pi.div_apply, hden_eq, hratio]
    field_simp [hlogy0.ne', hloglogy0.ne', hloglogyA0.ne']
  have hM_eqv : M ~[atTop] (fun y : ℝ ↦ log y / log (log y)) := hmain.trans hshift
  have hM_top : Tendsto M atTop atTop := hM_eqv.symm.tendsto_atTop tendsto_log_div_log_log_atTop
  have hadd : stirlingExtInv c ~[atTop] M := by
    apply isEquivalent_of_tendsto_one
    have hlim : Tendsto (fun y : ℝ ↦ 1 + (1 / 2) / M y) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hM_top)
    refine hlim.congr' ?_
    filter_upwards [hyA_top.eventually_gt_atTop 1, hM_top.eventually_gt_atTop 0] with y hyA1 hMy
    have hz_pos : 0 < (c / exp 1) * log (yA y) := mul_pos (div_pos hc (exp_pos 1)) (log_pos hyA1)
    have hW_pos : 0 < lambertW ((c / exp 1) * log (yA y)) := lambertW_pos hz_pos
    have hinv_eq : stirlingExtInv c y = M y + 1 / 2 := by
      rw [stirlingExtInv_apply]
      change c⁻¹ * exp (lambertW ((c / exp 1) * log (yA y)) + 1) + 1 / 2 =
        log (yA y) / lambertW (log (yA y) / (exp 1 / c)) + 1 / 2
      have harg : log (yA y) / (exp 1 / c) = (c / exp 1) * log (yA y) := by
        field_simp [hc.ne', (exp_pos 1).ne']
      rw [harg, exp_add, exp_lambertW (by linarith [exp_pos (-1), hz_pos]) hW_pos.ne']
      field_simp [hc.ne', (exp_pos 1).ne', hW_pos.ne']
    rw [Pi.div_apply, hinv_eq]; field_simp [hMy.ne']
  exact hadd.trans hM_eqv

private lemma tendsto_stirlingExtInv_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (stirlingExtInv c) atTop atTop :=
  (isEquivalent_stirlingExtInv hc).symm.tendsto_atTop tendsto_log_div_log_log_atTop

private lemma isEquivalent_floor_stirlingExtInv_log_div {c : ℝ} (hc : 0 < c) :
    (fun n : ℕ ↦ (Int.floor (stirlingExtInv c (n : ℝ)) : ℝ)) ~[atTop]
      (fun n : ℕ ↦ log (n : ℝ) / log (log (n : ℝ))) :=
  (isEquivalent_intFloor_of_tendsto_atTop
    ((tendsto_stirlingExtInv_atTop hc).comp tendsto_natCast_atTop_atTop)).trans
    ((isEquivalent_stirlingExtInv hc).comp_tendsto tendsto_natCast_atTop_atTop)

/-- Floor asymptotic: $\lfloor g_c^{-1}(n) \rfloor \sim \lfloor \ln n / \ln(\ln n) \rfloor$ for
every $c > 0$. -/
theorem isEquivalent_floor_stirlingExtInv {c : ℝ} (hc : 0 < c) :
    (fun n : ℕ ↦ (Int.floor (stirlingExtInv c (n : ℝ)) : ℝ)) ~[atTop]
      (fun n : ℕ ↦ (Int.floor (log (n : ℝ) / log (log (n : ℝ))) : ℝ)) :=
  (isEquivalent_floor_stirlingExtInv_log_div hc).trans
    (isEquivalent_intFloor_of_tendsto_atTop
      (tendsto_log_div_log_log_atTop.comp tendsto_natCast_atTop_atTop)).symm

/-- Exact ratio limit:
$\lfloor g_c^{-1}(n) \rfloor / \lfloor e^{-1} \ln n / \ln(\ln n) \rfloor \to e$ for $c > 0$. -/
theorem tendsto_floor_stirlingExtInv_div_floor_inv_exp_mul {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ (Int.floor (stirlingExtInv c (n : ℝ)) : ℝ) /
      (Int.floor ((exp 1)⁻¹ * (log (n : ℝ) / log (log (n : ℝ)))) : ℝ)) atTop (𝓝 (exp 1)) := by
  let L : ℕ → ℝ := fun n ↦ log (n : ℝ) / log (log (n : ℝ))
  have hL_top : Tendsto L atTop atTop :=
    tendsto_log_div_log_log_atTop.comp tendsto_natCast_atTop_atTop
  have hdiv := (isEquivalent_floor_stirlingExtInv_log_div hc).div
    (isEquivalent_intFloor_of_tendsto_atTop
      (Tendsto.const_mul_atTop (inv_pos.mpr (exp_pos 1)) hL_top))
  have hconst : (L / fun n : ℕ ↦ (exp 1)⁻¹ * L n) =ᶠ[atTop] Function.const ℕ (exp 1) := by
    filter_upwards [hL_top.eventually_ne_atTop 0] with n hLn
    rw [Pi.div_apply, Function.const_apply]; field_simp [hLn, (exp_pos 1).ne']
  exact (hdiv.congr_right hconst).tendsto_const

/-- Disproof of $\lfloor g_c^{-1}(n) \rfloor \sim \lfloor e^{-1} \ln n / \ln(\ln n) \rfloor$ for
every $c > 0$. -/
theorem not_isEquivalent_floor_stirlingExtInv_floor_inv_exp_mul {c : ℝ} (hc : 0 < c) :
    ¬ ((fun n : ℕ ↦ (Int.floor (stirlingExtInv c (n : ℝ)) : ℝ)) ~[atTop]
      (fun n : ℕ ↦ (Int.floor ((exp 1)⁻¹ * (log (n : ℝ) / log (log (n : ℝ)))) : ℝ))) := by
  intro heqv
  have hden_top : Tendsto (fun n : ℕ ↦ (exp 1)⁻¹ * (log (n : ℝ) / log (log (n : ℝ))))
      atTop atTop := Tendsto.const_mul_atTop (inv_pos.mpr (exp_pos 1))
    (tendsto_log_div_log_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hden_ne : ∀ᶠ n : ℕ in atTop,
      (Int.floor ((exp 1)⁻¹ * (log (n : ℝ) / log (log (n : ℝ)))) : ℝ) ≠ 0 :=
    (hden_top.eventually_gt_atTop 1).mono fun n hn ↦ by
      have h1 : (1 : ℤ) ≤ Int.floor ((exp 1)⁻¹ * (log (n : ℝ) / log (log (n : ℝ)))) :=
        Int.le_floor.mpr (by exact_mod_cast hn.le)
      exact Int.cast_ne_zero.mpr (by omega)
  have heq : exp 1 = 1 := tendsto_nhds_unique
    (tendsto_floor_stirlingExtInv_div_floor_inv_exp_mul hc)
    ((isEquivalent_iff_tendsto_one hden_ne).mp heqv)
  linarith [one_lt_exp_iff.mpr zero_lt_one]

private lemma tendsto_stirlingExt_div_stirlingExt_zero {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hlt : c₁ < c₂) :
    Tendsto (fun k : ℕ ↦ stirlingExt c₁ (k : ℝ) / stirlingExt c₂ (k : ℝ)) atTop (𝓝 0) := by
  have hc₂ : 0 < c₂ := hc₁.trans hlt
  have hlog_neg : log (c₁ / c₂) < 0 := log_neg (div_pos hc₁ hc₂) ((div_lt_one hc₂).mpr hlt)
  have hu_top : Tendsto (fun k : ℕ ↦ (k : ℝ) - 1 / 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hexp_zero : Tendsto (fun k : ℕ ↦
      (sqrt (2 * Real.pi * exp 1 * c₁) / sqrt (2 * Real.pi * exp 1 * c₂)) *
        exp (((k : ℝ) - 1 / 2) * log (c₁ / c₂))) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      (tendsto_exp_atBot.comp (Tendsto.atTop_mul_const_of_neg hlog_neg hu_top))
  refine hexp_zero.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  have hk_ge : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hk1 : 1 / 2 < (k : ℝ) := by linarith
  have hu : 0 < (k : ℝ) - 1 / 2 := sub_pos.mpr hk1
  rw [stirlingExt_eq_mul_exp hc₁ hk1, stirlingExt_eq_mul_exp hc₂ hk1, mul_div_mul_comm, ← exp_sub]
  congr 2
  have harg : (c₁ / exp 1 * ((k : ℝ) - 1 / 2)) / (c₂ / exp 1 * ((k : ℝ) - 1 / 2)) = c₁ / c₂ := by
    have h2k : (k : ℝ) * 2 - 1 ≠ 0 := by linarith
    field_simp [(exp_pos 1).ne', h2k, hc₂.ne']
  rw [← mul_sub, ← log_div (mul_pos (div_pos hc₁ (exp_pos 1)) hu).ne'
    (mul_pos (div_pos hc₂ (exp_pos 1)) hu).ne', harg]
private lemma eventually_stirlingExt_lt_thresholdModel {c₁ d : ℝ} (hc₁ : 0 < c₁) (hlt : c₁ < d) :
    ∀ᶠ k : ℕ in atTop, stirlingExt c₁ (k : ℝ) < thresholdModel d k := by
  have hd : 0 < d := hc₁.trans hlt
  have h := (tendsto_stirlingExt_div_stirlingExt_zero hc₁ hlt).div
    (tendsto_thresholdModel_div_stirlingExt hd) (exp_ne_zero _)
  rw [zero_div] at h
  have hlim : Tendsto (fun k : ℕ ↦ stirlingExt c₁ (k : ℝ) / thresholdModel d k) atTop (𝓝 0) :=
    h.congr' <| (eventually_ge_atTop (1 : ℕ)).mono fun k hk ↦ by
      have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
      exact div_div_div_cancel_right₀ (stirlingExt_pos hd (by linarith)).ne' _ _
  filter_upwards [hlim.eventually (gt_mem_nhds zero_lt_one)] with k hk
  exact (div_lt_one (mul_pos (pow_pos hd k) (Nat.cast_pos.mpr (Nat.factorial_pos _)))).mp hk
private lemma eventually_thresholdModel_lt_stirlingExt {d c₂ : ℝ} (hd : 0 < d) (hlt : d < c₂) :
    ∀ᶠ k : ℕ in atTop, thresholdModel d k < stirlingExt c₂ (k : ℝ) := by
  have hc₂ : 0 < c₂ := hd.trans hlt
  have h := (tendsto_thresholdModel_div_stirlingExt hd).mul
    (tendsto_stirlingExt_div_stirlingExt_zero hd hlt)
  rw [mul_zero] at h
  have hlim : Tendsto (fun k : ℕ ↦ thresholdModel d k / stirlingExt c₂ (k : ℝ)) atTop (𝓝 0) :=
    h.congr' <| (eventually_ge_atTop (1 : ℕ)).mono fun k hk ↦ by
      have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
      exact div_mul_div_cancel₀ (stirlingExt_pos hd (by linarith)).ne'
  filter_upwards [eventually_ge_atTop (1 : ℕ), hlim.eventually (gt_mem_nhds zero_lt_one)]
    with k hk hlt1
  have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  exact (div_lt_one (stirlingExt_pos hc₂ (by linarith))).mp hlt1
private lemma eventually_floor_stirlingExtInv_le_seqMockInverse {F : ℕ → ℝ}
    (hF : Tendsto F atTop atTop) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hbounds : ∀ᶠ k : ℕ in atTop, stirlingExt c₁ (k : ℝ) < F k ∧ F k < stirlingExt c₂ (k : ℝ)) :
    ∀ᶠ y : ℝ in atTop, Int.floor (stirlingExtInv c₂ y) ≤ (seqMockInverse F y : ℤ) ∧
      (seqMockInverse F y : ℤ) ≤ Int.floor (stirlingExtInv c₁ y) := by
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hbounds
  obtain ⟨K₁, hK₁⟩ := exists_nat_ge (max (1 / 2 + c₁⁻¹) (1 / 2 + c₂⁻¹))
  let K : ℕ := max 1 (max K₀ K₁)
  let B₁ : ℝ := sqrt (2 * Real.pi * exp 1 * c₁) * exp (-c₁⁻¹)
  let B₂ : ℝ := sqrt (2 * Real.pi * exp 1 * c₂) * exp (-c₂⁻¹)
  filter_upwards [eventually_ge_atTop (F 1), eventually_ge_atTop B₁, eventually_ge_atTop B₂,
    (tendsto_seqMockInverse_atTop hF).eventually_ge_atTop K] with y hyF1 hyB₁ hyB₂ hkK
  let k : ℕ := seqMockInverse F y
  have hk_K₀ : K₀ ≤ k := ((le_max_left K₀ K₁).trans (le_max_right 1 _)).trans hkK
  have hk_K₁ : K₁ ≤ k := ((le_max_right K₀ K₁).trans (le_max_right 1 _)).trans hkK
  have hk_c₁ : 1 / 2 + c₁⁻¹ ≤ (k : ℝ) :=
    (le_max_left _ _).trans (hK₁.trans (Nat.cast_le.mpr hk_K₁))
  have hk1_c₂ : 1 / 2 + c₂⁻¹ ≤ ((k + 1 : ℕ) : ℝ) :=
    ((le_max_right _ _).trans (hK₁.trans (Nat.cast_le.mpr hk_K₁))).trans
      (Nat.cast_le.mpr (Nat.le_succ k))
  have hg₁_lt_y : stirlingExt c₁ (k : ℝ) < y :=
    (hK₀ k hk_K₀).1.trans_le (apply_seqMockInverse_le hF hyF1)
  have hy_lt_g₂ : y < stirlingExt c₂ ((k + 1 : ℕ) : ℝ) :=
    (lt_apply_seqMockInverse_add_one hF hyF1).trans (hK₀ (k + 1) (by omega)).2
  constructor
  · have hlt_inv : stirlingExtInv c₂ y < ((k + 1 : ℕ) : ℝ) := by
      calc stirlingExtInv c₂ y
          < stirlingExtInv c₂ (stirlingExt c₂ ((k + 1 : ℕ) : ℝ)) :=
            strictMonoOn_stirlingExtInv hc₂ hyB₂ ((bijOn_stirlingExt hc₂).mapsTo hk1_c₂) hy_lt_g₂
        _ = ((k + 1 : ℕ) : ℝ) := stirlingExtInv_stirlingExt hc₂ hk1_c₂
    by_contra hgt; push Not at hgt
    have h1 : ((k : ℤ) + 1 : ℤ) ≤ Int.floor (stirlingExtInv c₂ y) := by omega
    have h2 : (((k : ℤ) + 1 : ℤ) : ℝ) ≤ stirlingExtInv c₂ y :=
      (Int.cast_le.mpr h1).trans (Int.floor_le _)
    push_cast at hlt_inv h2; linarith
  · refine Int.le_floor.mpr ?_
    have hlt_inv := (stirlingExtInv_stirlingExt hc₁ hk_c₁).symm.trans_lt
      (strictMonoOn_stirlingExtInv hc₁ ((bijOn_stirlingExt hc₁).mapsTo hk_c₁) hyB₁ hg₁_lt_y)
    exact_mod_cast hlt_inv.le

private lemma isEquivalent_of_floor_stirlingExtInv_sandwich {u : ℕ → ℕ} {c₁ c₂ c : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc : 0 < c)
    (hsand : ∀ᶠ n : ℕ in atTop, Int.floor (stirlingExtInv c₂ (n : ℝ)) ≤ (u n : ℤ) ∧
      (u n : ℤ) ≤ Int.floor (stirlingExtInv c₁ (n : ℝ))) :
    (fun n : ℕ ↦ (u n : ℝ)) ~[atTop] (fun n : ℕ ↦ (Int.floor (stirlingExtInv c (n : ℝ)) : ℝ)) := by
  let L : ℕ → ℝ := fun n ↦ log (n : ℝ) / log (log (n : ℝ))
  have hL_pos : ∀ᶠ n : ℕ in atTop, 0 < L n :=
    (tendsto_log_div_log_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 0
  have hL_ne : ∀ᶠ n : ℕ in atTop, L n ≠ 0 := hL_pos.mono fun _ h ↦ h.ne'
  have hu_L : (fun n : ℕ ↦ (u n : ℝ)) ~[atTop] L := by
    apply isEquivalent_of_tendsto_one
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      ((isEquivalent_iff_tendsto_one hL_ne).mp (isEquivalent_floor_stirlingExtInv_log_div hc₂))
      ((isEquivalent_iff_tendsto_one hL_ne).mp (isEquivalent_floor_stirlingExtInv_log_div hc₁))
      ?_ ?_
    · filter_upwards [hsand, hL_pos] with n hn hLn
      have hle : (Int.floor (stirlingExtInv c₂ (n : ℝ)) : ℝ) ≤ (u n : ℝ) := by exact_mod_cast hn.1
      simpa only [Pi.div_apply] using div_le_div_of_nonneg_right hle hLn.le
    · filter_upwards [hsand, hL_pos] with n hn hLn
      have hle : (u n : ℝ) ≤ (Int.floor (stirlingExtInv c₁ (n : ℝ)) : ℝ) := by exact_mod_cast hn.2
      simpa only [Pi.div_apply] using div_le_div_of_nonneg_right hle hLn.le
  exact hu_L.trans (isEquivalent_floor_stirlingExtInv_log_div hc).symm

/-- Asymptotic equivalence of the mock-inverse of $f_c(n) = c^n (n - 1)!$: for every $c > 0$,
$\mathrm{seqMockInverse}(f_c, n) \sim \lfloor g_c^{-1}(n) \rfloor$ as $n \to \infty$. -/
theorem isEquivalent_seqMockInverse_thresholdModel {c : ℝ} (hc : 0 < c) :
    (fun n : ℕ ↦ (seqMockInverse (thresholdModel c) (n : ℝ) : ℝ)) ~[atTop]
      (fun n : ℕ ↦ (Int.floor (stirlingExtInv c (n : ℝ)) : ℝ)) := by
  have hc₁ : 0 < c / 2 := half_pos hc; have hc₂ : 0 < 2 * c := by positivity
  have hbounds := (eventually_stirlingExt_lt_thresholdModel hc₁ (half_lt_self hc)).and
    (eventually_thresholdModel_lt_stirlingExt hc (by linarith : c < 2 * c))
  exact isEquivalent_of_floor_stirlingExtInv_sandwich hc₁ hc₂ hc
    (tendsto_natCast_atTop_atTop.eventually (eventually_floor_stirlingExtInv_le_seqMockInverse
      (tendsto_thresholdModel_atTop hc) hc₁ hc₂ hbounds))

/-- Arbitrary-precision sandwiching of the mock-inverse of any threshold function $f$: for every
$\varepsilon > 0$, there exist $0 < c_1 < c_2$ with $c_2 - c_1 < \varepsilon$ such that
$\lfloor g_{c_2}^{-1}(n) \rfloor \le f^*(n) \le \lfloor g_{c_1}^{-1}(n) \rfloor$ eventually. -/
theorem IsThresholdFunction.exists_floor_stirlingExtInv_bounds {f : ℕ → ℕ} {ε : ℝ}
    (hf : IsThresholdFunction f) (hε : 0 < ε) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ < c₂ ∧ c₂ - c₁ < ε ∧ ∀ᶠ n : ℕ in atTop,
      Int.floor (stirlingExtInv c₂ (n : ℝ)) ≤ (mockInverse f n : ℤ) ∧
        (mockInverse f n : ℤ) ≤ Int.floor (stirlingExtInv c₁ (n : ℝ)) := by
  obtain ⟨d₁, d₂, hd₁, hd₁₂, hd_diff, hf_bounds⟩ :=
    hf.exists_pow_mul_factorial_bounds (half_pos hε)
  let δ : ℝ := min (d₁ / 2) (ε / 4)
  have hδ : 0 < δ := lt_min (half_pos hd₁) (by positivity)
  let c₁ : ℝ := d₁ - δ; let c₂ : ℝ := d₂ + δ
  have hc₁ : 0 < c₁ := by have := min_le_left (d₁ / 2) (ε / 4); dsimp only [c₁]; linarith
  have hc₁_lt_d₁ : c₁ < d₁ := by dsimp only [c₁]; linarith
  have hd₂_pos : 0 < d₂ := hd₁.trans hd₁₂
  have hd₂_lt_c₂ : d₂ < c₂ := by dsimp only [c₂]; linarith
  have hg_bounds : ∀ᶠ k : ℕ in atTop,
      stirlingExt c₁ (k : ℝ) < (f k : ℝ) ∧ (f k : ℝ) < stirlingExt c₂ (k : ℝ) := by
    filter_upwards [hf_bounds, eventually_stirlingExt_lt_thresholdModel hc₁ hc₁_lt_d₁,
      eventually_thresholdModel_lt_stirlingExt hd₂_pos hd₂_lt_c₂] with _ hfk hlo hhi
    exact ⟨hlo.trans hfk.1, hfk.2.trans hhi⟩
  have hsand := tendsto_natCast_atTop_atTop.eventually
    (eventually_floor_stirlingExtInv_le_seqMockInverse
      (tendsto_natCast_atTop_atTop.comp hf.tendsto_atTop) hc₁ (hd₂_pos.trans hd₂_lt_c₂) hg_bounds)
  refine ⟨c₁, c₂, hc₁, by dsimp only [c₁, c₂]; linarith,
    by have := min_le_right (d₁ / 2) (ε / 4); dsimp only [c₁, c₂]; linarith, ?_⟩
  exact hsand.mono fun n hn ↦ by rwa [mockInverse_eq_seqMockInverse]

/-- Universal asymptotic equivalence for the mock-inverse of any threshold function $f$: for
every $c > 0$, $f^*(n) \sim \lfloor g_c^{-1}(n) \rfloor$ as $n \to \infty$. -/
theorem IsThresholdFunction.isEquivalent_mockInverse_floor_stirlingExtInv {f : ℕ → ℕ}
    (hf : IsThresholdFunction f) {c : ℝ} (hc : 0 < c) :
    (fun n : ℕ ↦ (mockInverse f n : ℝ)) ~[atTop]
      (fun n : ℕ ↦ (Int.floor (stirlingExtInv c (n : ℝ)) : ℝ)) := by
  obtain ⟨c₁, c₂, hc₁, hc₁₂, _, hsand⟩ := hf.exists_floor_stirlingExtInv_bounds zero_lt_one
  exact isEquivalent_of_floor_stirlingExtInv_sandwich hc₁ (hc₁.trans hc₁₂) hc hsand

/-- Parameter-free asymptotic of the mock-inverse of any threshold function $f$:
$f^*(n) \sim \lfloor \ln n / \ln(\ln n) \rfloor$ as $n \to \infty$. -/
theorem IsThresholdFunction.isEquivalent_mockInverse_floor_log_div_log_log {f : ℕ → ℕ}
    (hf : IsThresholdFunction f) :
    (fun n : ℕ ↦ (mockInverse f n : ℝ)) ~[atTop]
      (fun n : ℕ ↦ (Int.floor (log (n : ℝ) / log (log (n : ℝ))) : ℝ)) :=
  (hf.isEquivalent_mockInverse_floor_stirlingExtInv zero_lt_one).trans
    (isEquivalent_floor_stirlingExtInv zero_lt_one)

end Papers.arxiv_2312_11379
