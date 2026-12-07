module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
François Rottenberg, "Information-Theoretic Study of Time-Domain Energy-Saving Techniques in
Radio Access", arXiv:2303.17898 (v2), https://arxiv.org/abs/2303.17898v2. Original paper
copyright (c) 2023 François Rottenberg, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import Papers.arxiv_2303_17898.LambertAndConvexity

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.Compact

/-!
# Characteristic Rate, Lambert W Closed Form, and Regime Thresholds

Formalization of the characteristic rate $R_{\mathrm{a}}$ (`Section/Opt_allocation.tex`,
`Section/Appendix.tex`), its Lambert $W$ formula (`eq:R_a_delta_0`), monotonicity in $\delta$
and $\alpha$ (`Remark [Scaling of R_a]` and `Remark [Scaling of N_a]`), and peak-constrained
thresholds $R_{\max}$, $\tilde{R}$, $P_{\mathrm{a}}$, and $\tilde{P}$ for François Rottenberg,
*Information-Theoretic Study of Time-Domain Energy-Saving Techniques in Radio Access*
(`arXiv:2303.17898v2`), under standard Lean axioms.

## Main declarations

- `dimlessRateCost`, `dimlessRateCost_continuousOn`, `dimlessRateCost_strictConvexOn`,
  `rateCostFn_eq_mul_dimlessRateCost`.
- `existsUnique_isMinOn_dimlessRateCost`, `charRateAux`, `charRate`, `charRateAux_pos`,
  `charRate_pos`, `charRateAux_isMinOn`, `charRate_isMinOn`, `rateCostFn_charRate_le`,
  `rateCostFn_charRate_lt`, `rateCostFn_strictAntiOn_Ioc_charRate`,
  `rateCostFn_strictMonoOn_Ici_charRate`, `rateCostFn_strictMonoOn_of_eq_one`.
- `maxSlotRate`, `charPower`, `tildeRate`, `tildePower`, and `0 < γ` simp reductions.
- `charRateAux_zero_eq_lambertW`, `charRate_eq_lambertW`, `charRateAux_mono_delta`,
  `charRateAux_strictMono_delta`, `charRateAux_zero_strictAnti_alpha`, and monotonicity in
  `p0`, `pSleep`, `γ`, and `σSq`.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_17898

open Set Filter
open scoped Topology

/-! ### Dimensionless Rate-Cost Function -/

/-- Dimensionless rate-normalized power cost `(δ + (2^x - 1)^α) / x` for active rate `x > 0`. -/
@[nolint defsWithUnderscore]
def dimlessRateCost (alpha delta x : ℝ) : ℝ := (delta + (2 ^ x - 1) ^ alpha) / x

/-- Definitional unfolding of `dimlessRateCost`. -/
theorem dimlessRateCost_def (alpha delta x : ℝ) :
    dimlessRateCost alpha delta x = (delta + (2 ^ x - 1) ^ alpha) / x := by rfl

/-- Scaling identity relating `rateCostFn` and `dimlessRateCost` for `γ > 0` and `σ² > 0`. -/
theorem rateCostFn_eq_mul_dimlessRateCost {p0 pSleep γ σSq alpha : ℝ} (hγ : 0 < γ) (hσ : 0 < σSq)
    (x : ℝ) :
    rateCostFn p0 pSleep γ σSq alpha x =
      (γ * σSq ^ alpha) * dimlessRateCost alpha ((p0 - pSleep) / (γ * σSq ^ alpha)) x := by
  have hc : γ * σSq ^ alpha ≠ 0 := (mul_pos hγ (Real.rpow_pos_of_pos hσ alpha)).ne'
  rw [rateCostFn_def, dimlessRateCost_def]; field_simp [hc]

/-- Relation `dimlessRateCost α 0 x = log 2 * expRateAux α (x * log 2)`. -/
theorem dimlessRateCost_zero_eq_expRateAux (alpha x : ℝ) :
    dimlessRateCost alpha 0 x = Real.log 2 * expRateAux alpha (x * Real.log 2) := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [dimlessRateCost_def, expRateAux_def, zero_add, Real.rpow_def_of_pos zero_lt_two x,
    mul_comm (Real.log 2) x]
  field_simp [hlog2]

/-- Continuity of `dimlessRateCost alpha delta` on `(0, ∞)`. -/
theorem dimlessRateCost_continuousOn (alpha delta : ℝ) :
    ContinuousOn (dimlessRateCost alpha delta) (Ioi 0) :=
  (continuousOn_const.add (((continuous_const.rpow continuous_id fun _ ↦ Or.inl two_ne_zero).sub
    continuous_const).continuousOn.rpow_const fun _ hx ↦
    Or.inl (sub_pos.mpr (Real.one_lt_rpow one_lt_two hx)).ne')).div
    continuousOn_id fun _ hx ↦ hx.ne'

/-- Continuity of `rateCostFn p0 pSleep γ σSq alpha` on `(0, ∞)`. -/
theorem rateCostFn_continuousOn (p0 pSleep γ σSq alpha : ℝ) :
    ContinuousOn (rateCostFn p0 pSleep γ σSq alpha) (Ioi 0) := by
  have hnum : ContinuousOn (fun x : ℝ ↦ p0 - pSleep + γ * σSq ^ alpha * (2 ^ x - 1) ^ alpha)
      (Ioi 0) :=
    continuousOn_const.add (continuousOn_const.mul
      (((continuous_const.rpow continuous_id fun _ ↦ Or.inl two_ne_zero).sub
        continuous_const).continuousOn.rpow_const fun _ hx ↦
        Or.inl (sub_pos.mpr (Real.one_lt_rpow one_lt_two hx)).ne'))
  exact (hnum.div continuousOn_id fun _ hx ↦ hx.ne').congr fun _ _ ↦ by
    dsimp [Pi.div_apply]; rw [rateCostFn_def]

/-- Strict convexity of `dimlessRateCost alpha delta` on `(0, ∞)` when `0 ≤ δ` and `0 < α ≤ 1`. -/
theorem dimlessRateCost_strictConvexOn {alpha delta : ℝ} (hδ : 0 ≤ delta) (hα0 : 0 < alpha)
    (hα1 : alpha ≤ 1) : StrictConvexOn ℝ (Ioi 0) (dimlessRateCost alpha delta) := by
  have hsc := rateCostFn_strictConvexOn (p0 := delta) (pSleep := 0) (γ := 1) (σSq := 1)
    (alpha := alpha) hδ zero_lt_one zero_lt_one hα0 hα1
  have heq : rateCostFn delta 0 1 1 alpha = dimlessRateCost alpha delta := by
    ext x; rw [rateCostFn_def, dimlessRateCost_def, sub_zero, Real.one_rpow, mul_one, one_mul]
  rwa [heq] at hsc

/-! ### Convexity-Unimodality and Existence/Uniqueness of `charRateAux` -/

private lemma lt_of_strictConvexOn_isMinOn {s : Set ℝ} (hs : Convex ℝ s) {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ s f) {x₀ x : ℝ} (hx₀ : x₀ ∈ s) (hx : x ∈ s)
    (hm : IsMinOn f s x₀) (hne : x ≠ x₀) : f x₀ < f x := by
  have hlt := hf.2 hx₀ hx hne.symm (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hlt
  have hmin : f x₀ ≤ f ((1 / 2 : ℝ) * x₀ + (1 / 2 : ℝ) * x) :=
    hm (hs hx₀ hx (by norm_num) (by norm_num) (by norm_num))
  linarith

private lemma eq_of_strictConvexOn_isMinOn {s : Set ℝ} (hs : Convex ℝ s) {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ s f) {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ s) (hx₂ : x₂ ∈ s)
    (hm₁ : IsMinOn f s x₁) (hm₂ : IsMinOn f s x₂) : x₁ = x₂ := by
  by_contra hne
  have hlt := lt_of_strictConvexOn_isMinOn hs hf hx₁ hx₂ hm₁ (Ne.symm hne)
  have hle : f x₂ ≤ f x₁ := hm₂ hx₁
  linarith

private lemma strictAntiOn_Ioc_of_strictConvexOn_isMinOn {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ (Ioi 0) f) {x₀ : ℝ} (hx₀ : 0 < x₀)
    (hm : IsMinOn f (Ioi 0) x₀) : StrictAntiOn f (Ioc 0 x₀) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hy.2 with rfl | hy_lt
  · exact lt_of_strictConvexOn_isMinOn (convex_Ioi 0) hf hx₀ hx.1 hm hxy.ne
  · have hd : 0 < x₀ - x := sub_pos.mpr (lt_trans hxy hy_lt)
    let a : ℝ := (x₀ - y) / (x₀ - x); let b : ℝ := (y - x) / (x₀ - x)
    have ha : 0 < a := div_pos (sub_pos.mpr hy_lt) hd
    have hb : 0 < b := div_pos (sub_pos.mpr hxy) hd
    have hab : a + b = 1 := by dsimp [a, b]; field_simp [hd.ne']; ring
    have hlt := hf.2 hx.1 hx₀ (lt_trans hxy hy_lt).ne ha hb hab
    rw [show a • x + b • x₀ = y by simp only [smul_eq_mul, a, b]; field_simp [hd.ne']; ring]
      at hlt
    simp only [smul_eq_mul] at hlt
    have hmin : f x₀ ≤ f x := hm hx.1
    nlinarith [show a * f x + b * f x = f x by rw [← add_mul, hab, one_mul]]

private lemma strictMonoOn_Ici_of_strictConvexOn_isMinOn {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ (Ioi 0) f) {x₀ : ℝ} (hx₀ : 0 < x₀)
    (hm : IsMinOn f (Ioi 0) x₀) : StrictMonoOn f (Ici x₀) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hx with rfl | hx_gt
  · exact lt_of_strictConvexOn_isMinOn (convex_Ioi 0) hf hx₀ (lt_trans hx₀ hxy) hm hxy.ne'
  · have hy0 : 0 < y := lt_trans (lt_trans hx₀ hx_gt) hxy
    have hd : 0 < y - x₀ := sub_pos.mpr (lt_trans hx_gt hxy)
    let a : ℝ := (y - x) / (y - x₀); let b : ℝ := (x - x₀) / (y - x₀)
    have ha : 0 < a := div_pos (sub_pos.mpr hxy) hd
    have hb : 0 < b := div_pos (sub_pos.mpr hx_gt) hd
    have hab : a + b = 1 := by dsimp [a, b]; field_simp [hd.ne']; ring
    have hlt := hf.2 hx₀ hy0 (lt_trans hx_gt hxy).ne ha hb hab
    rw [show a • x₀ + b • y = x by simp only [smul_eq_mul, a, b]; field_simp [hd.ne']; ring]
      at hlt
    simp only [smul_eq_mul] at hlt
    have hmin : f x₀ ≤ f y := hm hy0
    nlinarith [show a * f y + b * f y = f y by rw [← add_mul, hab, one_mul]]

private lemma dimlessRateCost_large_gt {alpha delta : ℝ} (hα0 : 0 < alpha) (hδ : 0 ≤ delta)
    (M : ℝ) : ∃ b : ℝ, 1 < b ∧ ∀ x : ℝ, b ≤ x → M < dimlessRateCost alpha delta x := by
  let c : ℝ := alpha * Real.log 2 / 2; let K : ℝ := max M 0 + 1
  have hc : 0 < c := by have := Real.log_pos one_lt_two; positivity
  have hK : 0 < K := by positivity
  refine ⟨max 2 (4 * K / c ^ 2), lt_of_lt_of_le one_lt_two (le_max_left _ _), fun x hx ↦ ?_⟩
  have hx2 : 2 ≤ x := le_trans (le_max_left _ _) hx; have hx0 : 0 < x := by linarith
  have h2half : (2 : ℝ) ≤ (2 : ℝ) ^ (x / 2) :=
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ (2 : ℝ) ^ (x / 2) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  have h2x_ge : (2 : ℝ) ^ (x / 2) ≤ (2 : ℝ) ^ x - 1 := by
    rw [show (2 : ℝ) ^ x = (2 : ℝ) ^ (x / 2) * (2 : ℝ) ^ (x / 2) by
      rw [← Real.rpow_add zero_lt_two, add_halves]]; nlinarith
  have hrpow_ge : Real.exp (c * x) ≤ ((2 : ℝ) ^ x - 1) ^ alpha := by
    rw [show Real.exp (c * x) = ((2 : ℝ) ^ (x / 2)) ^ alpha by
      rw [Real.rpow_def_of_pos zero_lt_two (x / 2), ← Real.exp_mul]; congr 1; dsimp [c]; ring]
    exact Real.rpow_le_rpow (by positivity) h2x_ge hα0.le
  have hexp_sq : (c * x / 2) ^ 2 ≤ Real.exp (c * x) := by
    rw [show c * x = c * x / 2 + c * x / 2 by ring, Real.exp_add, sq]
    exact mul_self_le_mul_self (by positivity) (by linarith [Real.add_one_le_exp (c * x / 2)])
  have hquad_le : (c ^ 2 / 4) * x ≤ dimlessRateCost alpha delta x := by
    rw [dimlessRateCost_def]
    have hdiv := div_le_div_of_nonneg_right
      (by linarith : (c * x / 2) ^ 2 ≤ delta + ((2 : ℝ) ^ x - 1) ^ alpha) hx0.le
    linarith [show (c * x / 2) ^ 2 / x = (c ^ 2 / 4) * x by field_simp [hx0.ne']; norm_num]
  have hmul : 4 * K ≤ c ^ 2 * x := by
    linarith [(div_le_iff₀ (sq_pos_of_pos hc)).mp (le_trans (le_max_right _ _) hx)]
  linarith [show M < K by dsimp [K]; linarith [le_max_left M 0]]

private lemma dimlessRateCost_small_gt_of_delta_pos {alpha delta : ℝ} (hδ : 0 < delta) (M : ℝ) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∀ x : ℝ, 0 < x → x ≤ a → M < dimlessRateCost alpha delta x := by
  let K : ℝ := max M 0 + 1; have hK : 0 < K := by positivity
  refine ⟨min (1 / 2) (delta / K), lt_min (by norm_num) (div_pos hδ hK),
    lt_of_le_of_lt (min_le_left _ _) (by norm_num), fun x hx hxa ↦ ?_⟩
  have hdiv : K ≤ delta / x :=
    (le_div_iff₀ hx).mpr (by linarith [(le_div_iff₀ hK).mp (le_trans hxa (min_le_right _ _))])
  have hrpow_nn : 0 ≤ ((2 : ℝ) ^ x - 1) ^ alpha :=
    Real.rpow_nonneg (sub_pos.mpr (Real.one_lt_rpow one_lt_two hx)).le alpha
  have hcost : delta / x ≤ dimlessRateCost alpha delta x := by
    rw [dimlessRateCost_def]; exact div_le_div_of_nonneg_right (by linarith) hx.le
  linarith [show M < K by dsimp [K]; linarith [le_max_left M 0]]

private lemma dimlessRateCost_small_gt_of_alpha_lt_one {alpha : ℝ} (hα0 : 0 < alpha)
    (hα1 : alpha < 1) (M : ℝ) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∀ x : ℝ, 0 < x → x ≤ a → M < dimlessRateCost alpha 0 x := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let L : ℝ := (Real.log 2) ^ alpha; let K : ℝ := max M 0 + 1
  have hL : 0 < L := Real.rpow_pos_of_pos hlog2 alpha; have hK : 0 < K := by positivity
  have h1α : 0 < 1 - alpha := sub_pos.mpr hα1
  refine ⟨min (1 / 2) ((L / K) ^ (1 / (1 - alpha))),
    lt_min (by norm_num) (Real.rpow_pos_of_pos (div_pos hL hK) _),
    lt_of_le_of_lt (min_le_left _ _) (by norm_num), fun x hx hxa ↦ ?_⟩
  have hx1α_le : x ^ (1 - alpha) ≤ L / K := by
    calc x ^ (1 - alpha) ≤ ((L / K) ^ (1 / (1 - alpha))) ^ (1 - alpha) :=
          Real.rpow_le_rpow hx.le (le_trans hxa (min_le_right _ _)) h1α.le
      _ = L / K := by rw [← Real.rpow_mul (div_pos hL hK).le, div_mul_cancel₀ _ h1α.ne',
          Real.rpow_one]
  have h2x_ge : x * Real.log 2 ≤ (2 : ℝ) ^ x - 1 := by
    rw [Real.rpow_def_of_pos zero_lt_two x, mul_comm (Real.log 2) x]
    linarith [Real.add_one_le_exp (x * Real.log 2)]
  have hrpow_ge : x ^ alpha * L ≤ ((2 : ℝ) ^ x - 1) ^ alpha := by
    rw [← Real.mul_rpow hx.le hlog2.le]
    exact Real.rpow_le_rpow (mul_pos hx hlog2).le h2x_ge hα0.le
  have hquot : L / x ^ (1 - alpha) ≤ dimlessRateCost alpha 0 x := by
    have hx_eq : x ^ alpha * x ^ (1 - alpha) = x := by
      rw [← Real.rpow_add hx, show alpha + (1 - alpha) = 1 by ring, Real.rpow_one]
    rw [dimlessRateCost_def, zero_add, show L / x ^ (1 - alpha) = (x ^ alpha * L) / x by
      rw [← mul_div_mul_left L _ (Real.rpow_pos_of_pos hx alpha).ne', hx_eq]]
    exact div_le_div_of_nonneg_right hrpow_ge hx.le
  have hK_le : K ≤ L / x ^ (1 - alpha) :=
    (le_div_iff₀ (Real.rpow_pos_of_pos hx _)).mpr (by linarith [(le_div_iff₀ hK).mp hx1α_le])
  linarith [show M < K by dsimp [K]; linarith [le_max_left M 0]]

/-- Existence and uniqueness of a positive minimizer of `dimlessRateCost alpha delta` on `(0, ∞)`
whenever `0 < α ≤ 1`, `0 ≤ δ`, and `α < 1 ∨ 0 < δ`. -/
theorem existsUnique_isMinOn_dimlessRateCost {alpha delta : ℝ} (hα0 : 0 < alpha)
    (hα1 : alpha ≤ 1) (hδ : 0 ≤ delta) (hcase : alpha < 1 ∨ 0 < delta) :
    ∃! x₀ : ℝ, x₀ ∈ Ioi 0 ∧ IsMinOn (dimlessRateCost alpha delta) (Ioi 0) x₀ := by
  let f : ℝ → ℝ := dimlessRateCost alpha delta; let M : ℝ := f 1
  obtain ⟨b, h1b, hb⟩ := dimlessRateCost_large_gt hα0 hδ M
  have ha_ex : ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∀ x : ℝ, 0 < x → x ≤ a → M < f x := by
    rcases eq_or_lt_of_le hδ with rfl | hδ_pos
    · exact dimlessRateCost_small_gt_of_alpha_lt_one hα0 (hcase.resolve_right (lt_irrefl 0)) M
    · exact dimlessRateCost_small_gt_of_delta_pos hδ_pos M
  obtain ⟨a, ha0, ha1, ha⟩ := ha_ex
  have h1_mem : (1 : ℝ) ∈ Icc a b := ⟨ha1.le, h1b.le⟩
  have hsub : Icc a b ⊆ Ioi 0 := fun x hx ↦ lt_of_lt_of_le ha0 hx.1
  obtain ⟨x₀, hx₀_Icc, hx₀_min⟩ := isCompact_Icc.exists_isMinOn ⟨1, h1_mem⟩
    ((dimlessRateCost_continuousOn alpha delta).mono hsub)
  have hx₀_global : IsMinOn f (Ioi 0) x₀ := fun x hx ↦ by
    rcases lt_or_ge x a with hxa | hax
    · exact le_trans (hx₀_min h1_mem) (ha x hx hxa.le).le
    · rcases le_or_gt x b with hxb | hbx
      · exact hx₀_min ⟨hax, hxb⟩
      · exact le_trans (hx₀_min h1_mem) (hb x hbx.le).le
  refine ⟨x₀, ⟨hsub hx₀_Icc, hx₀_global⟩, fun y hy ↦ ?_⟩
  exact eq_of_strictConvexOn_isMinOn (convex_Ioi 0) (dimlessRateCost_strictConvexOn hδ hα0 hα1)
    hy.1 (hsub hx₀_Icc) hy.2 hx₀_global

/-- Dimensionless characteristic rate minimizing `dimlessRateCost alpha delta` on `(0, ∞)`. -/
@[nolint defsWithUnderscore]
def charRateAux (alpha delta : ℝ) : ℝ :=
  if h : (0 < alpha ∧ alpha ≤ 1 ∧ 0 ≤ delta) ∧ (alpha < 1 ∨ 0 < delta) then
    Classical.choose (existsUnique_isMinOn_dimlessRateCost h.1.1 h.1.2.1 h.1.2.2 h.2).exists
  else 0

/-- At `(α, δ) = (1, 0)`, `charRateAux 1 0 = 0`. -/
@[simp] theorem charRateAux_one_zero : charRateAux 1 0 = 0 := by
  rw [charRateAux]; split_ifs with h <;> [exfalso; rfl]
  rcases h.2 with hlt | hlt <;> linarith

private lemma charRateAux_spec {alpha delta : ℝ} (hα0 : 0 < alpha) (hα1 : alpha ≤ 1)
    (hδ : 0 ≤ delta) (hcase : alpha < 1 ∨ 0 < delta) :
    0 < charRateAux alpha delta ∧
      IsMinOn (dimlessRateCost alpha delta) (Ioi 0) (charRateAux alpha delta) := by
  rw [charRateAux]; split_ifs with h
  · exact Classical.choose_spec
      (existsUnique_isMinOn_dimlessRateCost h.1.1 h.1.2.1 h.1.2.2 h.2).exists
  · exact False.elim (h ⟨⟨hα0, hα1, hδ⟩, hcase⟩)

/-- Positivity of `charRateAux alpha delta` on its valid domain. -/
theorem charRateAux_pos {alpha delta : ℝ} (hα0 : 0 < alpha) (hα1 : alpha ≤ 1) (hδ : 0 ≤ delta)
    (hcase : alpha < 1 ∨ 0 < delta) : 0 < charRateAux alpha delta :=
  (charRateAux_spec hα0 hα1 hδ hcase).1

/-- Non-negativity of `charRateAux alpha delta` for all `alpha, delta : ℝ`. -/
theorem charRateAux_nonneg (alpha delta : ℝ) : 0 ≤ charRateAux alpha delta := by
  rw [charRateAux]; split_ifs with h
  · exact (Classical.choose_spec
      (existsUnique_isMinOn_dimlessRateCost h.1.1 h.1.2.1 h.1.2.2 h.2).exists).1.le
  · exact le_rfl

/-- `charRateAux alpha delta` minimizes `dimlessRateCost alpha delta` on `(0, ∞)`. -/
theorem charRateAux_isMinOn {alpha delta : ℝ} (hα0 : 0 < alpha) (hα1 : alpha ≤ 1)
    (hδ : 0 ≤ delta) (hcase : alpha < 1 ∨ 0 < delta) :
    IsMinOn (dimlessRateCost alpha delta) (Ioi 0) (charRateAux alpha delta) :=
  (charRateAux_spec hα0 hα1 hδ hcase).2

/-- Any positive minimizer of `dimlessRateCost alpha delta` on `(0, ∞)` equals `charRateAux`. -/
theorem eq_charRateAux_of_isMinOn {alpha delta x₀ : ℝ} (hα0 : 0 < alpha) (hα1 : alpha ≤ 1)
    (hδ : 0 ≤ delta) (hcase : alpha < 1 ∨ 0 < delta) (hx₀ : 0 < x₀)
    (hmin : IsMinOn (dimlessRateCost alpha delta) (Ioi 0) x₀) :
    x₀ = charRateAux alpha delta :=
  eq_of_strictConvexOn_isMinOn (convex_Ioi 0) (dimlessRateCost_strictConvexOn hδ hα0 hα1)
    hx₀ (charRateAux_pos hα0 hα1 hδ hcase) hmin (charRateAux_isMinOn hα0 hα1 hδ hcase)

/-! ### Characteristic Rate `charRate` and Unimodality of `rateCostFn` -/

/-- Characteristic rate `R_a` minimizing `rateCostFn p0 pSleep γ σSq alpha` over `(0, ∞)`. -/
@[nolint defsWithUnderscore]
def charRate (p0 pSleep γ σSq alpha : ℝ) : ℝ :=
  charRateAux alpha ((p0 - pSleep) / (γ * σSq ^ alpha))

/-- Definitional unfolding of `charRate`. -/
theorem charRate_def (p0 pSleep γ σSq alpha : ℝ) :
    charRate p0 pSleep γ σSq alpha =
      charRateAux alpha ((p0 - pSleep) / (γ * σSq ^ alpha)) := by rfl

/-- At `P_sleep = P₀` and `α = 1`, `charRate p0 p0 γ σSq 1 = 0`. -/
@[simp]
theorem charRate_eq_zero_of_eq_one (p0 γ σSq : ℝ) : charRate p0 p0 γ σSq 1 = 0 := by
  rw [charRate_def, sub_self, zero_div, charRateAux_one_zero]

/-- Non-negativity of `charRate` for all parameters. -/
theorem charRate_nonneg (p0 pSleep γ σSq alpha : ℝ) : 0 ≤ charRate p0 pSleep γ σSq alpha :=
  charRateAux_nonneg alpha _

/-- Positivity of `charRate` when `P_sleep ≤ P₀`, `γ > 0`, `σ² > 0`, `0 < α ≤ 1`,
and `α < 1 ∨ P_sleep < P₀`. -/
theorem charRate_pos {p0 pSleep γ σSq alpha : ℝ} (hpSleep : pSleep ≤ p0) (hγ : 0 < γ)
    (hσ : 0 < σSq) (hα0 : 0 < alpha) (hα1 : alpha ≤ 1) (hcase : alpha < 1 ∨ pSleep < p0) :
    0 < charRate p0 pSleep γ σSq alpha := by
  have hc : 0 < γ * σSq ^ alpha := mul_pos hγ (Real.rpow_pos_of_pos hσ alpha)
  exact charRateAux_pos hα0 hα1 (div_nonneg (sub_nonneg.mpr hpSleep) hc.le)
    (hcase.imp_right fun hp ↦ div_pos (sub_pos.mpr hp) hc)

/-- Global optimality (`IsMinOn`) of `charRate` for `rateCostFn` on `(0, ∞)`. -/
theorem charRate_isMinOn {p0 pSleep γ σSq alpha : ℝ} (hpSleep : pSleep ≤ p0) (hγ : 0 < γ)
    (hσ : 0 < σSq) (hα0 : 0 < alpha) (hα1 : alpha ≤ 1) (hcase : alpha < 1 ∨ pSleep < p0) :
    IsMinOn (rateCostFn p0 pSleep γ σSq alpha) (Ioi 0) (charRate p0 pSleep γ σSq alpha) := by
  have hc : 0 < γ * σSq ^ alpha := mul_pos hγ (Real.rpow_pos_of_pos hσ alpha)
  have hδ : 0 ≤ (p0 - pSleep) / (γ * σSq ^ alpha) := div_nonneg (sub_nonneg.mpr hpSleep) hc.le
  intro x hx
  change rateCostFn p0 pSleep γ σSq alpha (charRate p0 pSleep γ σSq alpha) ≤
    rateCostFn p0 pSleep γ σSq alpha x
  rw [rateCostFn_eq_mul_dimlessRateCost hγ hσ, rateCostFn_eq_mul_dimlessRateCost hγ hσ]
  exact mul_le_mul_of_nonneg_left
    (charRateAux_isMinOn hα0 hα1 hδ (hcase.imp_right fun hp ↦ div_pos (sub_pos.mpr hp) hc) hx)
    hc.le

/-- Any positive minimizer of `rateCostFn` on `(0, ∞)` equals `charRate`. -/
theorem eq_charRate_of_isMinOn {p0 pSleep γ σSq alpha x₀ : ℝ} (hpSleep : pSleep ≤ p0)
    (hγ : 0 < γ) (hσ : 0 < σSq) (hα0 : 0 < alpha) (hα1 : alpha ≤ 1)
    (hcase : alpha < 1 ∨ pSleep < p0) (hx₀ : 0 < x₀)
    (hmin : IsMinOn (rateCostFn p0 pSleep γ σSq alpha) (Ioi 0) x₀) :
    x₀ = charRate p0 pSleep γ σSq alpha :=
  eq_of_strictConvexOn_isMinOn (convex_Ioi 0) (rateCostFn_strictConvexOn hpSleep hγ hσ hα0 hα1)
    hx₀ (charRate_pos hpSleep hγ hσ hα0 hα1 hcase) hmin
    (charRate_isMinOn hpSleep hγ hσ hα0 hα1 hcase)

/-- Optimality inequality `rateCostFn ... (charRate ...) ≤ rateCostFn ... x` for all `x > 0`. -/
theorem rateCostFn_charRate_le {p0 pSleep γ σSq alpha x : ℝ} (hpSleep : pSleep ≤ p0)
    (hγ : 0 < γ) (hσ : 0 < σSq) (hα0 : 0 < alpha) (hα1 : alpha ≤ 1)
    (hcase : alpha < 1 ∨ pSleep < p0) (hx : 0 < x) :
    rateCostFn p0 pSleep γ σSq alpha (charRate p0 pSleep γ σSq alpha) ≤
      rateCostFn p0 pSleep γ σSq alpha x :=
  charRate_isMinOn hpSleep hγ hσ hα0 hα1 hcase hx

/-- Strict optimality `rateCostFn ... (charRate ...) < rateCostFn ... x` for `x ≠ charRate`. -/
theorem rateCostFn_charRate_lt {p0 pSleep γ σSq alpha x : ℝ} (hpSleep : pSleep ≤ p0)
    (hγ : 0 < γ) (hσ : 0 < σSq) (hα0 : 0 < alpha) (hα1 : alpha ≤ 1)
    (hcase : alpha < 1 ∨ pSleep < p0) (hx : 0 < x) (hne : x ≠ charRate p0 pSleep γ σSq alpha) :
    rateCostFn p0 pSleep γ σSq alpha (charRate p0 pSleep γ σSq alpha) <
      rateCostFn p0 pSleep γ σSq alpha x :=
  lt_of_strictConvexOn_isMinOn (convex_Ioi 0)
    (rateCostFn_strictConvexOn hpSleep hγ hσ hα0 hα1)
    (charRate_pos hpSleep hγ hσ hα0 hα1 hcase) hx
    (charRate_isMinOn hpSleep hγ hσ hα0 hα1 hcase) hne

/-- `rateCostFn` is strictly decreasing on `(0, charRate ...]`. -/
theorem rateCostFn_strictAntiOn_Ioc_charRate {p0 pSleep γ σSq alpha : ℝ}
    (hpSleep : pSleep ≤ p0) (hγ : 0 < γ) (hσ : 0 < σSq) (hα0 : 0 < alpha) (hα1 : alpha ≤ 1) :
    StrictAntiOn (rateCostFn p0 pSleep γ σSq alpha) (Ioc 0 (charRate p0 pSleep γ σSq alpha)) := by
  by_cases hcase : alpha < 1 ∨ pSleep < p0
  · exact strictAntiOn_Ioc_of_strictConvexOn_isMinOn
      (rateCostFn_strictConvexOn hpSleep hγ hσ hα0 hα1)
      (charRate_pos hpSleep hγ hσ hα0 hα1 hcase) (charRate_isMinOn hpSleep hγ hσ hα0 hα1 hcase)
  · push Not at hcase
    obtain rfl : alpha = 1 := le_antisymm hα1 hcase.1
    obtain rfl : p0 = pSleep := le_antisymm hcase.2 hpSleep
    rw [charRate_eq_zero_of_eq_one]; exact fun _ hx ↦ False.elim (not_lt.mpr hx.2 hx.1)

/-- `rateCostFn` is strictly increasing on `[charRate ..., ∞)` when `α < 1 ∨ P_sleep < P₀`. -/
theorem rateCostFn_strictMonoOn_Ici_charRate {p0 pSleep γ σSq alpha : ℝ}
    (hpSleep : pSleep ≤ p0) (hγ : 0 < γ) (hσ : 0 < σSq) (hα0 : 0 < alpha) (hα1 : alpha ≤ 1)
    (hcase : alpha < 1 ∨ pSleep < p0) :
    StrictMonoOn (rateCostFn p0 pSleep γ σSq alpha) (Ici (charRate p0 pSleep γ σSq alpha)) :=
  strictMonoOn_Ici_of_strictConvexOn_isMinOn (rateCostFn_strictConvexOn hpSleep hγ hσ hα0 hα1)
    (charRate_pos hpSleep hγ hσ hα0 hα1 hcase) (charRate_isMinOn hpSleep hγ hσ hα0 hα1 hcase)

/-- When `P_sleep = P₀` and `α = 1`, `rateCostFn` is strictly increasing on `(0, ∞)`. -/
theorem rateCostFn_strictMonoOn_of_eq_one (p0 : ℝ) {γ σSq : ℝ} (hγ : 0 < γ) (hσ : 0 < σSq) :
    StrictMonoOn (rateCostFn p0 p0 γ σSq 1) (Ioi 0) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hg_mono : StrictMonoOn (fun y : ℝ ↦ (Real.exp y - 1) / y) (Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
      ((Real.continuous_exp.sub continuous_const).continuousOn.div continuousOn_id
        fun _ hy ↦ hy.ne') fun y hy ↦ ?_
    rw [interior_Ioi] at hy
    have hd : HasDerivAt (fun t : ℝ ↦ (Real.exp t - 1) / t)
        ((Real.exp y * y - (Real.exp y - 1)) / y ^ 2) y := by
      convert ((Real.hasDerivAt_exp y).fun_sub (hasDerivAt_const y 1)).fun_div
        (hasDerivAt_id' y) hy.ne' using 1; ring
    rw [hd.deriv]
    have hmul : (1 - y) * Real.exp y < 1 := by
      have h1 := mul_lt_mul_of_pos_right (Real.add_one_lt_exp (neg_ne_zero.mpr hy.ne'))
        (Real.exp_pos y)
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h1; linarith
    exact div_pos (by linarith) (sq_pos_of_pos hy)
  intro x₁ hx₁ x₂ hx₂ hx₁₂
  have hrate : ∀ x : ℝ, rateCostFn p0 p0 γ σSq 1 x =
      (γ * σSq * Real.log 2) * ((Real.exp (x * Real.log 2) - 1) / (x * Real.log 2)) := fun x ↦ by
    rw [rateCostFn_def, sub_self, zero_add, Real.rpow_one, Real.rpow_one,
      Real.rpow_def_of_pos zero_lt_two x, mul_comm (Real.log 2) x]; field_simp [hlog2.ne']
  rw [hrate x₁, hrate x₂]
  exact mul_lt_mul_of_pos_left
    (hg_mono (mul_pos hx₁ hlog2) (mul_pos hx₂ hlog2) (mul_lt_mul_of_pos_right hx₁₂ hlog2))
    (by positivity)

/-! ### Peak-Constrained Thresholds `maxSlotRate`, `charPower`, `tildeRate`, `tildePower` -/

/-- Maximal per-slot rate `R_max = log₂(1 + P_max / σ²)` under peak power limit `P_max`. -/
@[nolint defsWithUnderscore]
def maxSlotRate (σSq pMax : ℝ) : ℝ := slotRate σSq pMax

/-- Definitional unfolding of `maxSlotRate`. -/
theorem maxSlotRate_def (σSq pMax : ℝ) : maxSlotRate σSq pMax = slotRate σSq pMax := by rfl

/-- Zero peak power yields zero maximal slot rate. -/
@[simp] theorem maxSlotRate_zero (σSq : ℝ) : maxSlotRate σSq 0 = 0 := by simp [maxSlotRate]

/-- Non-negativity of `maxSlotRate` for `σ² > 0` and `P_max ≥ 0`. -/
theorem maxSlotRate_nonneg {σSq pMax : ℝ} (hσ : 0 < σSq) (hp : 0 ≤ pMax) :
    0 ≤ maxSlotRate σSq pMax := slotRate_nonneg hσ hp

/-- Positivity of `maxSlotRate` for `σ² > 0` and `P_max > 0`. -/
theorem maxSlotRate_pos {σSq pMax : ℝ} (hσ : 0 < σSq) (hp : 0 < pMax) :
    0 < maxSlotRate σSq pMax := slotRate_pos hσ hp

/-- Exact inversion of `maxSlotRate σSq pMax = r` for `σ² > 0` and `P_max ≥ 0`. -/
theorem maxSlotRate_eq_iff {σSq pMax r : ℝ} (hσ : 0 < σSq) (hp : 0 ≤ pMax) :
    maxSlotRate σSq pMax = r ↔ pMax = (2 ^ r - 1) * σSq := slotRate_eq_iff hσ hp

/-- Order equivalence `maxSlotRate σSq pMax ≤ r ↔ pMax ≤ (2^r - 1) σ²`. -/
theorem maxSlotRate_le_iff {σSq pMax r : ℝ} (hσ : 0 < σSq) (hp : 0 ≤ pMax) :
    maxSlotRate σSq pMax ≤ r ↔ pMax ≤ (2 ^ r - 1) * σSq := slotRate_le_iff hσ hp

/-- Order equivalence `r ≤ maxSlotRate σSq pMax ↔ (2^r - 1) σ² ≤ pMax`. -/
theorem le_maxSlotRate_iff {σSq pMax r : ℝ} (hσ : 0 < σSq) (hp : 0 ≤ pMax) :
    r ≤ maxSlotRate σSq pMax ↔ (2 ^ r - 1) * σSq ≤ pMax := le_slotRate_iff hσ hp

/-- Characteristic per-slot power `P_a = (2^{R_a} - 1) σ²`. -/
@[nolint defsWithUnderscore]
def charPower (p0 pSleep γ σSq alpha : ℝ) : ℝ := (2 ^ charRate p0 pSleep γ σSq alpha - 1) * σSq

/-- Definitional unfolding of `charPower`. -/
theorem charPower_def (p0 pSleep γ σSq alpha : ℝ) :
    charPower p0 pSleep γ σSq alpha = (2 ^ charRate p0 pSleep γ σSq alpha - 1) * σSq := by rfl

/-- At `P_sleep = P₀` and `α = 1`, `charPower p0 p0 γ σSq 1 = 0`. -/
@[simp] theorem charPower_eq_zero_of_eq_one (p0 γ σSq : ℝ) : charPower p0 p0 γ σSq 1 = 0 := by
  rw [charPower_def, charRate_eq_zero_of_eq_one, Real.rpow_zero, sub_self, zero_mul]

/-- Non-negativity of `charPower` whenever `σ² ≥ 0`. -/
theorem charPower_nonneg (p0 pSleep γ : ℝ) {σSq : ℝ} (hσ : 0 ≤ σSq) (alpha : ℝ) :
    0 ≤ charPower p0 pSleep γ σSq alpha :=
  mul_nonneg (sub_nonneg.mpr (Real.one_le_rpow one_le_two (charRate_nonneg ..))) hσ

/-- Positivity of `charPower` when `P_sleep ≤ P₀`, `γ > 0`, `σ² > 0`, `0 < α ≤ 1`,
and `α < 1 ∨ P_sleep < P₀`. -/
theorem charPower_pos {p0 pSleep γ σSq alpha : ℝ} (hpSleep : pSleep ≤ p0) (hγ : 0 < γ)
    (hσ : 0 < σSq) (hα0 : 0 < alpha) (hα1 : alpha ≤ 1) (hcase : alpha < 1 ∨ pSleep < p0) :
    0 < charPower p0 pSleep γ σSq alpha :=
  mul_pos (sub_pos.mpr (Real.one_lt_rpow one_lt_two
    (charRate_pos hpSleep hγ hσ hα0 hα1 hcase))) hσ

/-- Channel rate of `charPower` equals `charRate` when `σ² > 0`. -/
theorem slotRate_charPower (p0 pSleep γ : ℝ) {σSq : ℝ} (hσ : 0 < σSq) (alpha : ℝ) :
    slotRate σSq (charPower p0 pSleep γ σSq alpha) = charRate p0 pSleep γ σSq alpha :=
  (slotRate_eq_iff hσ (charPower_nonneg p0 pSleep γ hσ.le alpha)).mpr rfl

/-- Comparison `charPower ≤ P_max ↔ charRate ≤ maxSlotRate` for `σ² > 0` and `P_max ≥ 0`. -/
theorem charPower_le_pMax_iff (p0 pSleep γ : ℝ) {σSq : ℝ} (hσ : 0 < σSq) (alpha : ℝ) {pMax : ℝ}
    (hp : 0 ≤ pMax) :
    charPower p0 pSleep γ σSq alpha ≤ pMax ↔
      charRate p0 pSleep γ σSq alpha ≤ maxSlotRate σSq pMax := (le_maxSlotRate_iff hσ hp).symm

/-- Comparison `P_max < charPower ↔ maxSlotRate < charRate` for `σ² > 0` and `P_max ≥ 0`. -/
theorem pMax_lt_charPower_iff (p0 pSleep γ : ℝ) {σSq : ℝ} (hσ : 0 < σSq) (alpha : ℝ) {pMax : ℝ}
    (hp : 0 ≤ pMax) :
    pMax < charPower p0 pSleep γ σSq alpha ↔
      maxSlotRate σSq pMax < charRate p0 pSleep γ σSq alpha := by
  rw [← not_le, ← not_le, charPower_le_pMax_iff p0 pSleep γ hσ alpha hp]

/-- Effective linear-regime slot rate `min(R_a, R_max)` (`R_max` if `γ = 0 ∧ P_sleep < P₀`). -/
@[nolint defsWithUnderscore]
def tildeRate (p0 pSleep γ σSq alpha pMax : ℝ) : ℝ :=
  if γ = 0 ∧ pSleep < p0 then maxSlotRate σSq pMax
  else min (charRate p0 pSleep γ σSq alpha) (maxSlotRate σSq pMax)

/-- Definitional unfolding of `tildeRate`. -/
theorem tildeRate_def (p0 pSleep γ σSq alpha pMax : ℝ) :
    tildeRate p0 pSleep γ σSq alpha pMax =
      if γ = 0 ∧ pSleep < p0 then maxSlotRate σSq pMax
      else min (charRate p0 pSleep γ σSq alpha) (maxSlotRate σSq pMax) := by rfl

/-- For `γ > 0`, `tildeRate` simplifies to `min (charRate ...) (maxSlotRate ...)`. -/
@[simp] theorem tildeRate_of_pos (p0 pSleep : ℝ) {γ : ℝ} (hγ : 0 < γ) (σSq alpha pMax : ℝ) :
    tildeRate p0 pSleep γ σSq alpha pMax =
      min (charRate p0 pSleep γ σSq alpha) (maxSlotRate σSq pMax) := by
  rw [tildeRate_def]; split_ifs with h <;> [linarith [h.1]; rfl]

/-- When `γ = 0` and `P_sleep < P₀`, `tildeRate` equals `maxSlotRate`. -/
@[simp] theorem tildeRate_of_zero_lt {p0 pSleep : ℝ} (hp : pSleep < p0) (σSq alpha pMax : ℝ) :
    tildeRate p0 pSleep 0 σSq alpha pMax = maxSlotRate σSq pMax := by
  rw [tildeRate_def]; split_ifs with h <;> [rfl; exact False.elim (h ⟨rfl, hp⟩)]

/-- At `P_sleep = P₀`, `α = 1`, `γ > 0`, `σ² > 0`, `P_max ≥ 0`, `tildeRate` equals `0`. -/
theorem tildeRate_eq_zero_of_eq_one (p0 : ℝ) {γ : ℝ} (hγ : 0 < γ) {σSq pMax : ℝ}
    (hσ : 0 < σSq) (hp : 0 ≤ pMax) : tildeRate p0 p0 γ σSq 1 pMax = 0 := by
  rw [tildeRate_of_pos _ _ hγ, charRate_eq_zero_of_eq_one,
    min_eq_left (maxSlotRate_nonneg hσ hp)]

/-- Upper bound `tildeRate ≤ maxSlotRate`. -/
theorem tildeRate_le_maxSlotRate (p0 pSleep γ σSq alpha pMax : ℝ) :
    tildeRate p0 pSleep γ σSq alpha pMax ≤ maxSlotRate σSq pMax := by
  rw [tildeRate_def]; split_ifs <;> [exact le_rfl; exact min_le_right _ _]

/-- Upper bound `tildeRate ≤ charRate` when `γ > 0`. -/
theorem tildeRate_le_charRate (p0 pSleep : ℝ) {γ : ℝ} (hγ : 0 < γ) (σSq alpha pMax : ℝ) :
    tildeRate p0 pSleep γ σSq alpha pMax ≤ charRate p0 pSleep γ σSq alpha := by
  rw [tildeRate_of_pos _ _ hγ]; exact min_le_left _ _

/-- Non-negativity of `tildeRate` when `σ² > 0` and `P_max ≥ 0`. -/
theorem tildeRate_nonneg (p0 pSleep γ : ℝ) {σSq pMax : ℝ} (hσ : 0 < σSq) (hp : 0 ≤ pMax)
    (alpha : ℝ) : 0 ≤ tildeRate p0 pSleep γ σSq alpha pMax := by
  rw [tildeRate_def]; split_ifs
  · exact maxSlotRate_nonneg hσ hp
  · exact le_min (charRate_nonneg ..) (maxSlotRate_nonneg hσ hp)

/-- Positivity of `tildeRate` for `P_max > 0` when `α < 1 ∨ P_sleep < P₀` and
`γ > 0 ∨ P_sleep < P₀`. -/
theorem tildeRate_pos {p0 pSleep γ σSq alpha pMax : ℝ} (hpSleep : pSleep ≤ p0) (hγ : 0 ≤ γ)
    (hσ : 0 < σSq) (hp : 0 < pMax) (hα0 : 0 < alpha) (hα1 : alpha ≤ 1)
    (hcase : alpha < 1 ∨ pSleep < p0) (hnondeg : 0 < γ ∨ pSleep < p0) :
    0 < tildeRate p0 pSleep γ σSq alpha pMax := by
  rcases eq_or_lt_of_le hγ with rfl | hγ_pos
  · rw [tildeRate_of_zero_lt (hnondeg.resolve_left (lt_irrefl 0))]
    exact maxSlotRate_pos hσ hp
  · rw [tildeRate_of_pos _ _ hγ_pos]
    exact lt_min (charRate_pos hpSleep hγ_pos hσ hα0 hα1 hcase) (maxSlotRate_pos hσ hp)

/-- Effective linear-regime power `min(P_a, P_max)` (`P_max` if `γ = 0 ∧ P_sleep < P₀`). -/
@[nolint defsWithUnderscore]
def tildePower (p0 pSleep γ σSq alpha pMax : ℝ) : ℝ :=
  if γ = 0 ∧ pSleep < p0 then pMax else min (charPower p0 pSleep γ σSq alpha) pMax

/-- Definitional unfolding of `tildePower`. -/
theorem tildePower_def (p0 pSleep γ σSq alpha pMax : ℝ) :
    tildePower p0 pSleep γ σSq alpha pMax =
      if γ = 0 ∧ pSleep < p0 then pMax
      else min (charPower p0 pSleep γ σSq alpha) pMax := by rfl

/-- For `γ > 0`, `tildePower` simplifies to `min (charPower ...) pMax`. -/
@[simp] theorem tildePower_of_pos (p0 pSleep : ℝ) {γ : ℝ} (hγ : 0 < γ) (σSq alpha pMax : ℝ) :
    tildePower p0 pSleep γ σSq alpha pMax = min (charPower p0 pSleep γ σSq alpha) pMax := by
  rw [tildePower_def]; split_ifs with h <;> [linarith [h.1]; rfl]

/-- When `γ = 0` and `P_sleep < P₀`, `tildePower` equals `P_max`. -/
@[simp] theorem tildePower_of_zero_lt {p0 pSleep : ℝ} (hp : pSleep < p0) (σSq alpha pMax : ℝ) :
    tildePower p0 pSleep 0 σSq alpha pMax = pMax := by
  rw [tildePower_def]; split_ifs with h <;> [rfl; exact False.elim (h ⟨rfl, hp⟩)]

/-- At `P_sleep = P₀`, `α = 1`, `γ > 0`, `P_max ≥ 0`, `tildePower` equals `0`. -/
theorem tildePower_eq_zero_of_eq_one (p0 : ℝ) {γ : ℝ} (hγ : 0 < γ) (σSq : ℝ) {pMax : ℝ}
    (hp : 0 ≤ pMax) : tildePower p0 p0 γ σSq 1 pMax = 0 := by
  rw [tildePower_of_pos _ _ hγ, charPower_eq_zero_of_eq_one, min_eq_left hp]

/-- Relation `\tilde{P} = (2^{\tilde{R}} - 1) σ²` for `σ² > 0` and `P_max ≥ 0`. -/
theorem tildePower_eq_rpow (p0 pSleep γ : ℝ) {σSq : ℝ} (hσ : 0 < σSq) (alpha : ℝ) {pMax : ℝ}
    (hp : 0 ≤ pMax) :
    tildePower p0 pSleep γ σSq alpha pMax =
      (2 ^ tildeRate p0 pSleep γ σSq alpha pMax - 1) * σSq := by
  have hp_eq : pMax = (2 ^ maxSlotRate σSq pMax - 1) * σSq := (maxSlotRate_eq_iff hσ hp).mp rfl
  have hmono : Monotone fun x : ℝ ↦ (2 ^ x - 1) * σSq := fun x y hxy ↦
    mul_le_mul_of_nonneg_right
      (sub_le_sub_right (Real.rpow_le_rpow_of_exponent_le one_le_two hxy) 1) hσ.le
  rw [tildePower_def, tildeRate_def]
  split_ifs <;> [exact hp_eq; rw [hmono.map_min, charPower_def, ← hp_eq]]

/-- Upper bound `tildePower ≤ pMax`. -/
theorem tildePower_le_pMax (p0 pSleep γ σSq alpha pMax : ℝ) :
    tildePower p0 pSleep γ σSq alpha pMax ≤ pMax := by
  rw [tildePower_def]; split_ifs <;> [exact le_rfl; exact min_le_right _ _]

/-- Non-negativity of `tildePower` when `σ² ≥ 0` and `P_max ≥ 0`. -/
theorem tildePower_nonneg (p0 pSleep γ : ℝ) {σSq pMax : ℝ} (hσ : 0 ≤ σSq) (hp : 0 ≤ pMax)
    (alpha : ℝ) : 0 ≤ tildePower p0 pSleep γ σSq alpha pMax := by
  rw [tildePower_def]; split_ifs <;> [exact hp; exact le_min (charPower_nonneg _ _ _ hσ _) hp]

/-- Channel rate of `tildePower` equals `tildeRate` for `σ² > 0` and `P_max ≥ 0`. -/
theorem slotRate_tildePower (p0 pSleep γ : ℝ) {σSq pMax : ℝ} (hσ : 0 < σSq) (hp : 0 ≤ pMax)
    (alpha : ℝ) :
    slotRate σSq (tildePower p0 pSleep γ σSq alpha pMax) =
      tildeRate p0 pSleep γ σSq alpha pMax := by
  rw [slotRate_eq_iff hσ (tildePower_nonneg p0 pSleep γ hσ.le hp alpha)]
  exact tildePower_eq_rpow p0 pSleep γ hσ alpha hp

/-- Rate-cost evaluation at `tildeRate` in terms of `tildePower` for `σ² > 0`, `P_max ≥ 0`,
and `0 < tildeRate`. -/
theorem rateCostFn_tildeRate_eq {p0 pSleep γ σSq alpha pMax : ℝ} (hσ : 0 < σSq) (hp : 0 ≤ pMax)
    (hR : 0 < tildeRate p0 pSleep γ σSq alpha pMax) :
    rateCostFn p0 pSleep γ σSq alpha (tildeRate p0 pSleep γ σSq alpha pMax) =
      (p0 - pSleep + γ * (tildePower p0 pSleep γ σSq alpha pMax) ^ alpha) /
        tildeRate p0 pSleep γ σSq alpha pMax := by
  rw [rateCostFn_def, tildePower_eq_rpow p0 pSleep γ hσ alpha hp]
  have h1 : 0 ≤ (2 : ℝ) ^ tildeRate p0 pSleep γ σSq alpha pMax - 1 :=
    sub_nonneg.mpr (Real.one_le_rpow one_le_two hR.le)
  rw [mul_assoc γ, Real.mul_rpow h1 hσ.le, mul_comm _ (σSq ^ alpha)]

/-- Optimality of `tildeRate` on `(0, maxSlotRate]` for `γ > 0`, `σ² > 0`, `0 < α ≤ 1`,
and `P_sleep ≤ P₀`. -/
theorem rateCostFn_tildeRate_le {p0 pSleep γ σSq alpha pMax x : ℝ} (hpSleep : pSleep ≤ p0)
    (hγ : 0 < γ) (hσ : 0 < σSq) (hα0 : 0 < alpha) (hα1 : alpha ≤ 1)
    (hcase : alpha < 1 ∨ pSleep < p0) (hx : 0 < x) (hxMax : x ≤ maxSlotRate σSq pMax) :
    rateCostFn p0 pSleep γ σSq alpha (tildeRate p0 pSleep γ σSq alpha pMax) ≤
      rateCostFn p0 pSleep γ σSq alpha x := by
  rw [tildeRate_of_pos _ _ hγ]
  rcases le_total (charRate p0 pSleep γ σSq alpha) (maxSlotRate σSq pMax) with hle | hge
  · rw [min_eq_left hle]; exact rateCostFn_charRate_le hpSleep hγ hσ hα0 hα1 hcase hx
  · rw [min_eq_right hge]
    exact (rateCostFn_strictAntiOn_Ioc_charRate hpSleep hγ hσ hα0 hα1).antitoneOn
      ⟨hx, le_trans hxMax hge⟩ ⟨lt_of_lt_of_le hx hxMax, hge⟩ hxMax

/-! ### Closed-Form Lambert $W$ Expression (`eq:R_a_delta_0`) -/

private lemma strictAntiOn_id_mul_exp_neg :
    StrictAntiOn (fun u : ℝ ↦ u * Real.exp (-u)) (Ici 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 1)
    (continuous_id.mul (Real.continuous_exp.comp continuous_neg)).continuousOn fun u hu ↦ ?_
  rw [interior_Ici] at hu
  have he : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-u)) u := by
    simpa using (hasDerivAt_neg u).exp
  have hd : HasDerivAt (fun t : ℝ ↦ t * Real.exp (-t)) ((1 - u) * Real.exp (-u)) u := by
    convert (hasDerivAt_id' u).fun_mul he using 1; ring
  rw [hd.deriv]; exact mul_neg_of_neg_of_pos (sub_neg.mpr hu) (Real.exp_pos _)

private lemma neg_exp_neg_one_lt_neg_mul_exp_neg {u : ℝ} (hu : 1 < u) :
    -Real.exp (-1) < -u * Real.exp (-u) := by
  have h := strictAntiOn_id_mul_exp_neg self_mem_Ici hu.le hu
  simp only [one_mul] at h; linarith

private lemma hasDerivAt_expRateAux (alpha : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (expRateAux alpha)
      ((Real.exp y - 1) ^ (alpha - 1) * ((alpha * y - 1) * Real.exp y + 1) / y ^ 2) y := by
  have hexp : 0 < Real.exp y - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hy)
  have hd := (((Real.hasDerivAt_exp y).fun_sub (hasDerivAt_const y 1)).rpow_const
    (p := alpha) (Or.inl hexp.ne')).fun_div (hasDerivAt_id' y) hy.ne'
  have hrpow : (Real.exp y - 1) ^ alpha = (Real.exp y - 1) ^ (alpha - 1) * (Real.exp y - 1) := by
    conv_lhs => rw [show alpha = (alpha - 1) + 1 by ring]
    rw [Real.rpow_add hexp, Real.rpow_one]
  have hfn : (fun t : ℝ ↦ (Real.exp t - 1) ^ alpha / t) = expRateAux alpha := by
    ext t; rw [expRateAux_def]
  rw [hfn] at hd; convert hd using 1; rw [hrpow]; ring

/-- Closed-form Lambert $W$ formula for `charRateAux alpha 0` when `0 < α < 1`. -/
theorem charRateAux_zero_eq_lambertW {alpha : ℝ} (hα0 : 0 < alpha) (hα1 : alpha < 1) :
    charRateAux alpha 0 =
      (Real.lambertW (-alpha⁻¹ * Real.exp (-alpha⁻¹)) + alpha⁻¹) / Real.log 2 := by
  have hu : 1 < alpha⁻¹ := (one_lt_inv₀ hα0).mpr hα1
  have hz_gt : -Real.exp (-1) < -alpha⁻¹ * Real.exp (-alpha⁻¹) :=
    neg_exp_neg_one_lt_neg_mul_exp_neg hu
  let w : ℝ := Real.lambertW (-alpha⁻¹ * Real.exp (-alpha⁻¹))
  let y₀ : ℝ := w + alpha⁻¹
  have hy₀_pos : 0 < y₀ := by dsimp [y₀, w]; linarith [Real.lambertW_neg_one_lt hz_gt]
  have hmul : w * Real.exp w = -alpha⁻¹ * Real.exp (-alpha⁻¹) := Real.lambertW_mul_exp hz_gt.le
  have hcrit_eq : (alpha * y₀ - 1) * Real.exp y₀ + 1 = 0 := by
    have h1 : w * Real.exp y₀ = -alpha⁻¹ := by
      calc w * Real.exp y₀ = (w * Real.exp w) * Real.exp (alpha⁻¹) := by
            dsimp [y₀]; rw [Real.exp_add]; ring
        _ = -alpha⁻¹ * (Real.exp (-alpha⁻¹) * Real.exp (alpha⁻¹)) := by rw [hmul]; ring
        _ = -alpha⁻¹ := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    have h2 : alpha * w * Real.exp y₀ = -1 := by
      rw [mul_assoc, h1, mul_neg, mul_inv_cancel₀ hα0.ne']
    have hid : alpha * y₀ - 1 = alpha * w := by
      dsimp [y₀]; rw [mul_add, mul_inv_cancel₀ hα0.ne']; ring
    rw [hid]; linarith
  have hd_zero : HasDerivAt (expRateAux alpha) 0 y₀ := by
    have hd := hasDerivAt_expRateAux alpha hy₀_pos; rwa [hcrit_eq, mul_zero, zero_div] at hd
  have hy₀_min : IsMinOn (expRateAux alpha) (Ioi 0) y₀ :=
    (strictConvexOn_expRateAux hα0 hα1.le).convexOn.isMinOn_of_rightDeriv_eq_zero
      (by rw [interior_Ioi]; exact hy₀_pos)
      (hd_zero.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi y₀))
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hx₀_min : IsMinOn (dimlessRateCost alpha 0) (Ioi 0) (y₀ / Real.log 2) := fun x hx ↦ by
    change dimlessRateCost alpha 0 (y₀ / Real.log 2) ≤ dimlessRateCost alpha 0 x
    rw [dimlessRateCost_zero_eq_expRateAux, dimlessRateCost_zero_eq_expRateAux,
      div_mul_cancel₀ _ hlog2.ne']
    exact mul_le_mul_of_nonneg_left (hy₀_min (mul_pos hx hlog2)) hlog2.le
  rw [eq_charRateAux_of_isMinOn hα0 hα1.le le_rfl (Or.inl hα1) (div_pos hy₀_pos hlog2) hx₀_min]

/-- Closed-form Lambert $W$ formula for `charRate p0 p0 γ σSq alpha` when `γ > 0`, `σ² > 0`,
and `0 < α < 1`. -/
theorem charRate_eq_lambertW (p0 : ℝ) {γ σSq alpha : ℝ} (hγ : 0 < γ) (hσ : 0 < σSq)
    (hα0 : 0 < alpha) (hα1 : alpha < 1) :
    charRate p0 p0 γ σSq alpha =
      (Real.lambertW (-alpha⁻¹ * Real.exp (-alpha⁻¹)) + alpha⁻¹) / Real.log 2 := by
  rw [← charRateAux_zero_eq_lambertW hα0 hα1]; symm
  refine eq_charRate_of_isMinOn le_rfl hγ hσ hα0 hα1.le (Or.inl hα1)
    (charRateAux_pos hα0 hα1.le le_rfl (Or.inl hα1)) fun x hx ↦ ?_
  change rateCostFn p0 p0 γ σSq alpha (charRateAux alpha 0) ≤ rateCostFn p0 p0 γ σSq alpha x
  rw [rateCostFn_eq_mul_dimlessRateCost hγ hσ, rateCostFn_eq_mul_dimlessRateCost hγ hσ,
    sub_self, zero_div]
  exact mul_le_mul_of_nonneg_left (charRateAux_isMinOn hα0 hα1.le le_rfl (Or.inl hα1) hx)
    (mul_pos hγ (Real.rpow_pos_of_pos hσ alpha)).le

/-! ### Monotonicity in `δ` (`Remark [Scaling of R_a]`) and `α` (`Remark [Scaling of N_a]`) -/

private lemma differentiableAt_dimlessRateCost {alpha delta x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ (dimlessRateCost alpha delta) x := by
  have hexp : DifferentiableAt ℝ (fun t : ℝ ↦ (2 : ℝ) ^ t - 1) x := by
    rw [show (fun t : ℝ ↦ (2 : ℝ) ^ t - 1) = fun t ↦ Real.exp (Real.log 2 * t) - 1 by
      ext t; rw [Real.rpow_def_of_pos zero_lt_two]]
    exact ((Real.hasDerivAt_exp _).comp x
      ((hasDerivAt_const x (Real.log 2)).fun_mul (hasDerivAt_id' x))).differentiableAt.sub
      (differentiableAt_const 1)
  have hdiv := ((differentiableAt_const delta).fun_add (hexp.rpow_const (p := alpha)
    (Or.inl (sub_pos.mpr (Real.one_lt_rpow one_lt_two hx)).ne'))).fun_div
    (hasDerivAt_id' x).differentiableAt hx.ne'
  rwa [show (fun t : ℝ ↦ (delta + ((2 : ℝ) ^ t - 1) ^ alpha) / t) =
    dimlessRateCost alpha delta by ext t; rw [dimlessRateCost_def]] at hdiv

/-- Monotonicity of `charRateAux alpha` in `δ ≥ 0` when `0 < α ≤ 1`. -/
theorem charRateAux_mono_delta {alpha δ₁ δ₂ : ℝ} (hα0 : 0 < alpha) (hα1 : alpha ≤ 1)
    (hδ₁ : 0 ≤ δ₁) (hδ : δ₁ ≤ δ₂) : charRateAux alpha δ₁ ≤ charRateAux alpha δ₂ := by
  rcases eq_or_lt_of_le hδ with rfl | hlt
  · exact le_rfl
  · have hδ₂ : 0 < δ₂ := lt_of_le_of_lt hδ₁ hlt
    by_cases hcase : alpha < 1 ∨ 0 < δ₁
    · let x₁ : ℝ := charRateAux alpha δ₁; let x₂ : ℝ := charRateAux alpha δ₂
      have hx₁ : 0 < x₁ := charRateAux_pos hα0 hα1 hδ₁ hcase
      have hx₂ : 0 < x₂ := charRateAux_pos hα0 hα1 hδ₂.le (Or.inr hδ₂)
      have hmin₁ : dimlessRateCost alpha δ₁ x₁ ≤ dimlessRateCost alpha δ₁ x₂ :=
        charRateAux_isMinOn hα0 hα1 hδ₁ hcase hx₂
      have hmin₂ : dimlessRateCost alpha δ₂ x₂ ≤ dimlessRateCost alpha δ₂ x₁ :=
        charRateAux_isMinOn hα0 hα1 hδ₂.le (Or.inr hδ₂) hx₁
      have hdiff : ∀ x : ℝ,
          dimlessRateCost alpha δ₂ x - dimlessRateCost alpha δ₁ x = (δ₂ - δ₁) / x := fun x ↦ by
        rw [dimlessRateCost_def, dimlessRateCost_def]; ring
      have hquot : (δ₂ - δ₁) / x₂ ≤ (δ₂ - δ₁) / x₁ := by linarith [hdiff x₁, hdiff x₂]
      by_contra hx_gt; push Not at hx_gt
      linarith [div_lt_div_of_pos_left (sub_pos.mpr hlt) hx₂ hx_gt]
    · push Not at hcase
      obtain rfl : alpha = 1 := le_antisymm hα1 hcase.1
      obtain rfl : δ₁ = 0 := le_antisymm hcase.2 hδ₁
      rw [charRateAux_one_zero]
      exact (charRateAux_pos zero_lt_one le_rfl hδ₂.le (Or.inr hδ₂)).le

/-- Strict monotonicity of `charRateAux alpha` in `δ ≥ 0` when `0 < α ≤ 1`. -/
theorem charRateAux_strictMono_delta {alpha δ₁ δ₂ : ℝ} (hα0 : 0 < alpha) (hα1 : alpha ≤ 1)
    (hδ₁ : 0 ≤ δ₁) (hδ : δ₁ < δ₂) : charRateAux alpha δ₁ < charRateAux alpha δ₂ := by
  have hδ₂ : 0 < δ₂ := lt_of_le_of_lt hδ₁ hδ
  by_cases hcase : alpha < 1 ∨ 0 < δ₁
  · refine lt_of_le_of_ne (charRateAux_mono_delta hα0 hα1 hδ₁ hδ.le) fun heq ↦ ?_
    let x₁ : ℝ := charRateAux alpha δ₁
    have hx₁ : 0 < x₁ := charRateAux_pos hα0 hα1 hδ₁ hcase
    have hd1 : deriv (dimlessRateCost alpha δ₁) x₁ = 0 :=
      ((charRateAux_isMinOn hα0 hα1 hδ₁ hcase).isLocalMin (Ioi_mem_nhds hx₁)).deriv_eq_zero
    have hd2 : deriv (dimlessRateCost alpha δ₂) x₁ = 0 :=
      ((by simpa [← heq] using charRateAux_isMinOn hα0 hα1 hδ₂.le (Or.inr hδ₂) :
        IsMinOn (dimlessRateCost alpha δ₂) (Ioi 0) x₁).isLocalMin
        (Ioi_mem_nhds hx₁)).deriv_eq_zero
    have hsum_eq : dimlessRateCost alpha δ₂ =
        fun x ↦ dimlessRateCost alpha δ₁ x + (δ₂ - δ₁) / x := by
      ext x; rw [dimlessRateCost_def, dimlessRateCost_def]; ring
    have hinv_d : HasDerivAt (fun x : ℝ ↦ (δ₂ - δ₁) / x) (-(δ₂ - δ₁) / x₁ ^ 2) x₁ := by
      convert (hasDerivAt_const x₁ (δ₂ - δ₁)).fun_div (hasDerivAt_id' x₁) hx₁.ne' using 1; ring
    have hd_sum : deriv (dimlessRateCost alpha δ₂) x₁ = -(δ₂ - δ₁) / x₁ ^ 2 := by
      rw [hsum_eq, deriv_fun_add (differentiableAt_dimlessRateCost hx₁) hinv_d.differentiableAt,
        hd1, hinv_d.deriv, zero_add]
    have hneg : -(δ₂ - δ₁) / x₁ ^ 2 < 0 :=
      div_neg_of_neg_of_pos (neg_lt_zero.mpr (sub_pos.mpr hδ)) (sq_pos_of_pos hx₁)
    linarith
  · push Not at hcase
    obtain rfl : alpha = 1 := le_antisymm hα1 hcase.1
    obtain rfl : δ₁ = 0 := le_antisymm hcase.2 hδ₁
    rw [charRateAux_one_zero]
    exact charRateAux_pos zero_lt_one le_rfl hδ₂.le (Or.inr hδ₂)

/-- Monotonicity of `charRate` in `P₀`. -/
theorem charRate_mono_p0 {p0₁ p0₂ pSleep γ σSq alpha : ℝ} (hpSleep : pSleep ≤ p0₁)
    (hp : p0₁ ≤ p0₂) (hγ : 0 < γ) (hσ : 0 < σSq) (hα0 : 0 < alpha) (hα1 : alpha ≤ 1) :
    charRate p0₁ pSleep γ σSq alpha ≤ charRate p0₂ pSleep γ σSq alpha := by
  have hc : 0 < γ * σSq ^ alpha := mul_pos hγ (Real.rpow_pos_of_pos hσ alpha)
  exact charRateAux_mono_delta hα0 hα1 (div_nonneg (sub_nonneg.mpr hpSleep) hc.le)
    (div_le_div_of_nonneg_right (sub_le_sub_right hp pSleep) hc.le)

/-- Antitonicity of `charRate` in `P_sleep`. -/
theorem charRate_anti_pSleep {p0 pSleep₁ pSleep₂ γ σSq alpha : ℝ} (hp : pSleep₁ ≤ pSleep₂)
    (hp0 : pSleep₂ ≤ p0) (hγ : 0 < γ) (hσ : 0 < σSq) (hα0 : 0 < alpha) (hα1 : alpha ≤ 1) :
    charRate p0 pSleep₂ γ σSq alpha ≤ charRate p0 pSleep₁ γ σSq alpha := by
  have hc : 0 < γ * σSq ^ alpha := mul_pos hγ (Real.rpow_pos_of_pos hσ alpha)
  exact charRateAux_mono_delta hα0 hα1 (div_nonneg (sub_nonneg.mpr hp0) hc.le)
    (div_le_div_of_nonneg_right (sub_le_sub_left hp p0) hc.le)

/-- Antitonicity of `charRate` in `γ > 0` when `P_sleep ≤ P₀`. -/
theorem charRate_anti_gamma {p0 pSleep γ₁ γ₂ σSq alpha : ℝ} (hpSleep : pSleep ≤ p0)
    (hγ₁ : 0 < γ₁) (hγ : γ₁ ≤ γ₂) (hσ : 0 < σSq) (hα0 : 0 < alpha) (hα1 : alpha ≤ 1) :
    charRate p0 pSleep γ₂ σSq alpha ≤ charRate p0 pSleep γ₁ σSq alpha := by
  have hc₁ : 0 < γ₁ * σSq ^ alpha := mul_pos hγ₁ (Real.rpow_pos_of_pos hσ alpha)
  exact charRateAux_mono_delta hα0 hα1
    (div_nonneg (sub_nonneg.mpr hpSleep)
      (mul_pos (lt_of_lt_of_le hγ₁ hγ) (Real.rpow_pos_of_pos hσ alpha)).le)
    (div_le_div_of_nonneg_left (sub_nonneg.mpr hpSleep) hc₁
      (mul_le_mul_of_nonneg_right hγ (Real.rpow_pos_of_pos hσ alpha).le))

/-- Antitonicity of `charRate` in `σ² > 0` when `P_sleep ≤ P₀`. -/
theorem charRate_anti_sigmaSq {p0 pSleep γ σSq₁ σSq₂ alpha : ℝ} (hpSleep : pSleep ≤ p0)
    (hγ : 0 < γ) (hσ₁ : 0 < σSq₁) (hσ : σSq₁ ≤ σSq₂) (hα0 : 0 < alpha) (hα1 : alpha ≤ 1) :
    charRate p0 pSleep γ σSq₂ alpha ≤ charRate p0 pSleep γ σSq₁ alpha := by
  have hc₁ : 0 < γ * σSq₁ ^ alpha := mul_pos hγ (Real.rpow_pos_of_pos hσ₁ alpha)
  exact charRateAux_mono_delta hα0 hα1
    (div_nonneg (sub_nonneg.mpr hpSleep)
      (mul_pos hγ (Real.rpow_pos_of_pos (lt_of_lt_of_le hσ₁ hσ) alpha)).le)
    (div_le_div_of_nonneg_left (sub_nonneg.mpr hpSleep) hc₁
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hσ₁.le hσ hα0.le) hγ.le))

/-- Strict antitonicity of `α ↦ charRateAux α 0` on `(0, 1)`. -/
theorem charRateAux_zero_strictAnti_alpha {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₁₂ : α₁ < α₂)
    (hα₂ : α₂ < 1) : charRateAux α₂ 0 < charRateAux α₁ 0 := by
  let z : ℝ → ℝ := fun u ↦ -u * Real.exp (-u)
  let ψ : ℝ → ℝ := fun u ↦ Real.lambertW (z u) + u
  have hderiv : ∀ u ∈ Ioi (1 : ℝ),
      HasDerivAt ψ ((u + Real.lambertW (z u)) / (u * (1 + Real.lambertW (z u)))) u := by
    intro u hu
    have hu0 : 0 < u := zero_lt_one.trans hu
    have hz_gt : -Real.exp (-1) < z u := neg_exp_neg_one_lt_neg_mul_exp_neg hu
    let w : ℝ := Real.lambertW (z u)
    have hw1 : 1 + w ≠ 0 := by linarith [Real.lambertW_neg_one_lt hz_gt]
    have hz_deriv : HasDerivAt z ((u - 1) * Real.exp (-u)) u := by
      convert (hasDerivAt_id' u).fun_neg.fun_mul (by simpa using (hasDerivAt_neg u).exp) using 1
      ring
    have hsum : HasDerivAt ψ (Real.exp (-w) / (1 + w) * ((u - 1) * Real.exp (-u)) + 1) u :=
      ((Real.hasDerivAt_lambertW hz_gt).comp u hz_deriv).fun_add (hasDerivAt_id' u)
    have hexp_prod : Real.exp (-w) * Real.exp (-u) = -w / u := by
      have hmul : w * Real.exp w = -u * Real.exp (-u) := Real.lambertW_mul_exp hz_gt.le
      refine eq_div_of_mul_eq hu0.ne' ?_
      calc Real.exp (-w) * Real.exp (-u) * u = -(w * (Real.exp w * Real.exp (-w))) := by
            rw [mul_assoc (Real.exp (-w)), show Real.exp (-u) * u = -(w * Real.exp w) by
              linarith]; ring
        _ = -w := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    refine hsum.congr_deriv ?_
    dsimp [w] at hw1 ⊢
    rw [show Real.exp (-Real.lambertW (z u)) / (1 + Real.lambertW (z u)) *
      ((u - 1) * Real.exp (-u)) + 1 =
      (Real.exp (-Real.lambertW (z u)) * Real.exp (-u) * (u - 1)) /
        (1 + Real.lambertW (z u)) + 1 by ring]
    have hexp' : Real.exp (-Real.lambertW (z u)) * Real.exp (-u) = -Real.lambertW (z u) / u :=
      hexp_prod
    rw [hexp']; field_simp [hu0.ne', hw1]; ring
  have hmono : StrictMonoOn ψ (Ioi 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 1)
      (fun u hu ↦ (hderiv u hu).continuousAt.continuousWithinAt) fun u hu ↦ ?_
    rw [interior_Ioi] at hu; rw [(hderiv u hu).deriv]
    have hw_gt := Real.lambertW_neg_one_lt (neg_exp_neg_one_lt_neg_mul_exp_neg hu)
    exact div_pos (by linarith [show (1 : ℝ) < u from hu]) (mul_pos (zero_lt_one.trans hu)
      (by linarith))
  have hψ_lt := hmono ((one_lt_inv₀ (lt_trans hα₁ hα₁₂)).mpr hα₂)
    ((one_lt_inv₀ hα₁).mpr (lt_trans hα₁₂ hα₂)) (inv_strictAnti₀ hα₁ hα₁₂)
  rw [charRateAux_zero_eq_lambertW (lt_trans hα₁ hα₁₂) hα₂,
    charRateAux_zero_eq_lambertW hα₁ (lt_trans hα₁₂ hα₂)]
  exact div_lt_div_of_pos_right hψ_lt (Real.log_pos one_lt_two)

end Papers.arxiv_2303_17898

end
