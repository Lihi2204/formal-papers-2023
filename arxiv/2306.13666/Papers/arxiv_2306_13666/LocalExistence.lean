module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaibhava Srivastava, Kwadwo Antwi-Fordjour,
   Rana D. Parshad, "Exploring unique dynamics in a predator-prey model with generalist predator
   and group defence in prey", arXiv:2306.13666 (v1), https://arxiv.org/abs/2306.13666. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_13666.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Local Existence, Uniqueness, and Blow-Up Alternative for the Non-Delayed Model

This file formalizes the basic well-posedness and continuation theory in Section 2 of
Srivastava, Antwi-Fordjour, and Parshad (`arXiv:2306.13666v1`) for the non-delayed (`τ = 0`)
generalist predator–prey system `\eqref{model}` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `prey_le_max_init_capacity`: global upper bound `X t ≤ max (X 0) K` on `[0, T)`.
- `exists_local_positive_solution_at`, `exists_local_positive_solution`:
  local existence of positive classical solutions via Picard–Lindelöf (`Proposition 2`).
- `positive_solution_unique`: uniqueness of positive solutions on `[0, T)` (`Proposition 2`).
- `IsMaximalPositiveSolution`: maximality predicate for positive solutions on `[0, T)`.
- `blowup_alternative_of_bounded_predator`, `blowup_alternative`:
  continuation criterion and finite-time blow-up alternative
  (`Proposition 2`, `\eqref{2.D.C.R.2.3}`).

## Source correspondence

- `sn-article.tex`, Section 2: `Proposition 2` (`prop.exis.blow.2.2`, lines 152–167).
-/

@[expose] public section

namespace Papers.arxiv_2306_13666

open Filter Topology Set Metric

noncomputable section

/-! ### Helper lemmas for derivatives, regularity, and integrals -/

/-- Strict positivity of the group-defence denominator `x ^ p + C` for `0 < C` and `0 < x`. -/
lemma prey_denom_pos {C p x : ℝ} (hC : 0 < C) (hx : 0 < x) : 0 < x ^ p + C :=
  add_pos (Real.rpow_pos_of_pos hx p) hC

/-- Strict positivity of the generalist-predator denominator `x + A` for `0 < A` and `0 < x`. -/
lemma predator_denom_pos {A x : ℝ} (hA : 0 < A) (hx : 0 < x) : 0 < x + A :=
  add_pos hx hA

/-- Logarithmic derivative identity `preyRhs / x = R (1 - x / K) - M y / (x ^ p + C)` for `x ≠ 0`.
-/
lemma preyRhs_div_self {R K M C p x y : ℝ} (hx : x ≠ 0) :
    preyRhs R K M C p x y / x = R * (1 - x / K) - M * y / (x ^ p + C) := by
  rw [preyRhs_def, sub_div]; congr 1 <;> field_simp [hx]

/-- Reciprocal derivative identity `-predatorRhs / y ^ 2 = -(D - E / (x + A))` for `y ≠ 0`. -/
lemma neg_predatorRhs_div_sq {D E A x y : ℝ} (hy : y ≠ 0) :
    -predatorRhs D E A x y / y ^ 2 = -(D - E / (x + A)) := by
  rw [predatorRhs_def, neg_div, mul_div_cancel_right₀ _ (pow_ne_zero 2 hy)]

private lemma preyRhs_neg_of_gt_capacity {R K M C p x y : ℝ}
    (hR : 0 < R) (hK : 0 < K) (hM : 0 < M) (hC : 0 < C)
    (hx : K < x) (hy : 0 < y) : preyRhs R K M C p x y < 0 := by
  have hx0 : 0 < x := lt_trans hK hx
  have h1 : R * x * (1 - x / K) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hR hx0) (by rw [sub_lt_zero, one_lt_div hK]; exact hx)
  have h2 : 0 < M * x * y / (x ^ p + C) :=
    div_pos (mul_pos (mul_pos hM hx0) hy) (prey_denom_pos hC hx0)
  rw [preyRhs_def]; linarith

/-- Linear-in-`y` upper bound on `|preyRhs R K M C p x y|` when `0 < x ≤ B` and `0 < y`. -/
lemma abs_preyRhs_le {R K M C p x y B : ℝ}
    (hR : 0 < R) (hK : 0 < K) (hM : 0 < M) (hC : 0 < C)
    (hx0 : 0 < x) (hxB : x ≤ B) (hy0 : 0 < y) :
    |preyRhs R K M C p x y| ≤ R * B * (1 + B / K) + (M * B / C) * y := by
  rw [preyRhs_def]
  have hB : 0 < B := lt_of_lt_of_le hx0 hxB
  have h1 : |1 - x / K| ≤ 1 + B / K := by
    rw [abs_le]
    have : x / K ≤ B / K := div_le_div_of_nonneg_right hxB hK.le
    have : 0 ≤ x / K := div_nonneg hx0.le hK.le
    have : 0 ≤ B / K := div_nonneg hB.le hK.le
    constructor <;> linarith
  have h2 : |R * x * (1 - x / K)| ≤ R * B * (1 + B / K) := by
    rw [abs_mul, abs_mul, abs_of_pos hR, abs_of_pos hx0]
    gcongr
  have h3 : |M * x * y / (x ^ p + C)| ≤ (M * B / C) * y := by
    have hden := prey_denom_pos (p := p) hC hx0
    rw [abs_of_pos (div_pos (mul_pos (mul_pos hM hx0) hy0) hden)]
    have hden_ge : C ≤ x ^ p + C := le_add_of_nonneg_left (Real.rpow_nonneg hx0.le p)
    calc M * x * y / (x ^ p + C)
      _ ≤ M * B * y / C := div_le_div₀ (by positivity) (by gcongr) hC hden_ge
      _ = (M * B / C) * y := by ring
  exact (abs_sub _ _).trans (add_le_add h2 h3)

/-- Continuity of the prey component `X` on `[0, T)` for any positive solution. -/
lemma continuousOn_prey_of_pos {R K M C D E A p T : ℝ} {X Y : ℝ → ℝ}
    (hsol : IsPositiveSolution R K M C D E A p T X Y) :
    ContinuousOn X (Ico 0 T) := fun t ht ↦
  (hsol.1 t ht).1.continuousAt.continuousWithinAt

/-- Continuity of the predator component `Y` on `[0, T)` for any positive solution. -/
lemma continuousOn_predator_of_pos {R K M C D E A p T : ℝ} {X Y : ℝ → ℝ}
    (hsol : IsPositiveSolution R K M C D E A p T X Y) :
    ContinuousOn Y (Ico 0 T) := fun t ht ↦
  (hsol.1 t ht).2.continuousAt.continuousWithinAt

/-- Interval integrability on `a..b` (`a ≤ b`) from `ContinuousOn f (Icc a b)`. -/
lemma intervalIntegrable_of_continuousOn_Icc {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    IntervalIntegrable f MeasureTheory.volume a b :=
  (uIcc_of_le hab ▸ hf).intervalIntegrable

/-- `T - t → 0` as `t ↗ T`. -/
lemma tendsto_sub_nhdsLT_zero (T : ℝ) :
    Tendsto (fun t : ℝ ↦ T - t) (𝓝[<] T) (𝓝 0) := by
  have h : Tendsto (fun t : ℝ ↦ T - t) (𝓝 T) (𝓝 (T - T)) := tendsto_const_nhds.sub tendsto_id
  rw [sub_self] at h
  exact h.mono_left nhdsWithin_le_nhds

/-- If `Y` is positive on `[0, T)` and blows up at `T`, then `1 / Y t → 0` as `t ↗ T`. -/
lemma tendsto_inv_predator_nhdsLT_zero {R K M C D E A p T : ℝ} {X Y : ℝ → ℝ}
    (hsol : IsPositiveSolution R K M C D E A p T X Y) (hblow : BlowsUpAt Y T) :
    Tendsto (fun t ↦ 1 / Y t) (𝓝[<] T) (𝓝 0) := by
  refine tendsto_const_nhds.div_atTop (hblow.2.congr' ?_)
  filter_upwards [Ioo_mem_nhdsLT hblow.1] with s hs
  exact abs_of_pos (hsol.2 s ⟨hs.1.le, hs.2⟩).2

private lemma contDiffAt_vectorField {R K M C D E A p : ℝ} (hC : 0 < C) (hA : 0 < A)
    {z : ℝ × ℝ} (hz : 0 < z.1) :
    ContDiffAt ℝ 1 (vectorField R K M C D E A p) z := by
  have h1 : ContDiffAt ℝ 1 (fun w : ℝ × ℝ ↦ w.1) z := contDiff_fst.contDiffAt
  have h2 : ContDiffAt ℝ 1 (fun w : ℝ × ℝ ↦ w.2) z := contDiff_snd.contDiffAt
  have hrpow : ContDiffAt ℝ 1 (fun w : ℝ × ℝ ↦ w.1 ^ p) z :=
    h1.rpow_const_of_ne (ne_of_gt hz)
  have hprey : ContDiffAt ℝ 1 (fun w : ℝ × ℝ ↦ preyRhs R K M C p w.1 w.2) z := by
    simp only [preyRhs_def]
    refine ((contDiffAt_const.mul h1).mul (contDiffAt_const.sub (h1.div_const K))).sub ?_
    exact ((contDiffAt_const.mul h1).mul h2).div (hrpow.add contDiffAt_const)
      (ne_of_gt (prey_denom_pos hC hz))
  have hpred : ContDiffAt ℝ 1 (fun w : ℝ × ℝ ↦ predatorRhs D E A w.1 w.2) z := by
    simp only [predatorRhs_def]
    refine (contDiffAt_const.sub (contDiffAt_const.div (h1.add contDiffAt_const)
      (ne_of_gt (predator_denom_pos hA hz)))).mul (h2.pow 2)
  exact hprey.prodMk hpred

private lemma exists_lipschitz_vectorField_box {R K M C D E A p δ MX MY : ℝ}
    (hC : 0 < C) (hA : 0 < A) (hδ : 0 < δ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ z₁ ∈ Icc δ MX ×ˢ Icc (-MY) MY, ∀ z₂ ∈ Icc δ MX ×ˢ Icc (-MY) MY,
      ‖vectorField R K M C D E A p z₁ - vectorField R K M C D E A p z₂‖ ≤ L * ‖z₁ - z₂‖ := by
  set S : Set (ℝ × ℝ) := Icc δ MX ×ˢ Icc (-MY) MY
  have hS_pos : ∀ z ∈ S, 0 < z.1 := fun z hz ↦ lt_of_lt_of_le hδ hz.1.1
  have hcd : ∀ z ∈ S, ContDiffAt ℝ 1 (vectorField R K M C D E A p) z :=
    fun z hz ↦ contDiffAt_vectorField hC hA (hS_pos z hz)
  have hcont_fderiv : ContinuousOn (fderiv ℝ (vectorField R K M C D E A p)) S := fun z hz ↦
    ((hcd z hz).continuousAt_fderiv one_ne_zero).continuousWithinAt
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hcont_fderiv
  refine ⟨max B 0, le_max_right B 0, fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  exact ((convex_Icc δ MX).prod (convex_Icc (-MY) MY)).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz ↦ (hcd z hz).differentiableAt one_ne_zero)
    (fun z hz ↦ (hB z hz).trans (le_max_left B 0)) hz₂ hz₁

private lemma exists_tendsto_nhdsLT_of_lipschitzOn {f : ℝ → ℝ} {T L : ℝ}
    (hT : 0 < T) (hL : 0 ≤ L) (hlip : ∀ x ∈ Ico 0 T, ∀ y ∈ Ico 0 T, |f x - f y| ≤ L * |x - y|) :
    ∃ l : ℝ, Tendsto f (𝓝[<] T) (𝓝 l) := by
  let u : ℕ → ℝ := fun n ↦ T - T / ((n : ℝ) + 2)
  have hu_mem : ∀ n : ℕ, u n ∈ Ico 0 T := fun n ↦ by
    have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdiv_pos : 0 < T / ((n : ℝ) + 2) := div_pos hT (by linarith)
    have hdiv_le : T / ((n : ℝ) + 2) ≤ T := div_le_self hT.le (by linarith)
    exact ⟨by dsimp [u]; linarith, by dsimp [u]; linarith⟩
  have hu_lim : Tendsto u atTop (𝓝 T) := by
    have h0 : Tendsto (fun n : ℕ ↦ T / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [u] using tendsto_const_nhds.sub h0
  have hcauchy : CauchySeq (fun n ↦ f (u n)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu_lim.cauchySeq (ε / (L + 1)) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hN' := hN m hm n hn
    rw [Real.dist_eq] at hN' ⊢
    calc |f (u m) - f (u n)|
      _ ≤ L * |u m - u n| := hlip (u m) (hu_mem m) (u n) (hu_mem n)
      _ ≤ (L + 1) * |u m - u n| := by gcongr; linarith
      _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hN' (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨l, Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hl (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hu_lim ((ε / 2) / (L + 1)) (by positivity)
  set N := max N₁ N₂
  refine ⟨T - u N, sub_pos.mpr (hu_mem N).2, fun t ht_lt ht_dist ↦ ?_⟩
  rw [Real.dist_eq] at ht_dist ⊢
  have hTt_lt : T - t < T - u N := by
    rwa [abs_sub_comm, abs_of_pos (sub_pos.mpr ht_lt)] at ht_dist
  have ht_gt : u N < t := by linarith
  have hTuN : T - u N < (ε / 2) / (L + 1) := by
    have h2 := hN₂ N (le_max_right N₁ N₂)
    rwa [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr (hu_mem N).2)] at h2
  have ht_uN : |t - u N| < (ε / 2) / (L + 1) := by
    rw [abs_of_pos (sub_pos.mpr ht_gt)]; linarith [sub_pos.mpr ht_lt, hTuN]
  calc |f t - l|
    _ ≤ |f t - f (u N)| + |f (u N) - l| := abs_sub_le _ _ _
    _ ≤ (L + 1) * |t - u N| + |f (u N) - l| := by
      have := hlip t ⟨le_trans (hu_mem N).1 ht_gt.le, ht_lt⟩ (u N) (hu_mem N)
      nlinarith [abs_nonneg (t - u N)]
    _ < (L + 1) * ((ε / 2) / (L + 1)) + ε / 2 := add_lt_add
      (mul_lt_mul_of_pos_left ht_uN (by positivity))
      (by simpa [Real.dist_eq] using hN₁ N (le_max_left N₁ N₂))
    _ = ε := by rw [mul_div_cancel₀ _ (by positivity), add_halves]

private lemma hasDerivAt_of_continuousAt_of_tendsto_deriv {f g : ℝ → ℝ} {a b T : ℝ}
    (ha : a < T) (hb : T < b) (hcont : ContinuousAt f T)
    (hderiv : ∀ t ∈ Ioo a b \ {T}, HasDerivAt f (g t) t)
    (htend : Tendsto g (𝓝[≠] T) (𝓝 (g T))) :
    HasDerivAt f (g T) T := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨δ₀, hδ₀, hg⟩ := Metric.tendsto_nhdsWithin_nhds.mp htend ε hε
  set δ := min (min (T - a) (b - T)) δ₀
  have hδ : 0 < δ := lt_min (lt_min (sub_pos.mpr ha) (sub_pos.mpr hb)) hδ₀
  refine ⟨δ, hδ, fun t ht_ne ht_dist ↦ ?_⟩
  have ht_ab : t ∈ Ioo a b := by
    rw [Real.dist_eq, abs_sub_lt_iff] at ht_dist
    have h1 : δ ≤ T - a := le_trans (min_le_left _ _) (min_le_left _ _)
    have h2 : δ ≤ b - T := le_trans (min_le_left _ _) (min_le_right _ _)
    exact ⟨by linarith, by linarith⟩
  rcases lt_trichotomy t T with hlt | heq | hgt
  · have hsub : Icc t T ⊆ Ioo a b :=
      fun s hs ↦ ⟨lt_of_lt_of_le ht_ab.1 hs.1, lt_of_le_of_lt hs.2 hb⟩
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f g hlt
      (fun s hs ↦ by
        rcases eq_or_lt_of_le hs.2 with rfl | hcs
        · exact hcont.continuousWithinAt
        · exact (hderiv s ⟨hsub hs, ne_of_lt hcs⟩).continuousAt.continuousWithinAt)
      (fun s hs ↦ hderiv s ⟨hsub (Ioo_subset_Icc_self hs), ne_of_lt hs.2⟩)
    have hc_dist : dist c T < δ₀ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hc.2)]
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hlt)] at ht_dist
      linarith [hc.1, min_le_right (min (T - a) (b - T)) δ₀]
    have hval : slope f T t = g c := by
      rw [slope_def_field, hslope]
      have hne : t - T ≠ 0 := sub_ne_zero.mpr (ne_of_lt hlt)
      field_simp [hne]; ring
    rw [hval]; exact hg (ne_of_lt hc.2) hc_dist
  · exact absurd heq ht_ne
  · have hsub : Icc T t ⊆ Ioo a b :=
      fun s hs ↦ ⟨lt_of_lt_of_le ha hs.1, lt_of_le_of_lt hs.2 ht_ab.2⟩
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f g hgt
      (fun s hs ↦ by
        rcases eq_or_lt_of_le hs.1 with rfl | hsc
        · exact hcont.continuousWithinAt
        · exact (hderiv s ⟨hsub hs, ne_of_gt hsc⟩).continuousAt.continuousWithinAt)
      (fun s hs ↦ hderiv s ⟨hsub (Ioo_subset_Icc_self hs), ne_of_gt hs.1⟩)
    have hc_dist : dist c T < δ₀ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hc.1)]
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hgt)] at ht_dist
      linarith [hc.2, min_le_right (min (T - a) (b - T)) δ₀]
    rw [slope_def_field, ← hslope]; exact hg (ne_of_gt hc.1) hc_dist

private lemma exp_weighted_lower_bound {Z Z' : ℝ → ℝ} {T c : ℝ}
    (hT : 0 < T) (hc : 0 < c) (hcont : ContinuousOn Z (Ico 0 T))
    (hderiv : ∀ s ∈ Ico 0 T, HasDerivAt Z (Z' s) s) (hpos : ∀ s ∈ Ico 0 T, 0 < Z s)
    (hbound : ∀ s ∈ Ico 0 T, 0 ≤ Z' s + c * Z s) {t : ℝ} (ht : t ∈ Ico 0 T) :
    Z 0 * Real.exp (-c * T) ≤ Z t := by
  have hmono : MonotoneOn (fun s ↦ Z s * Real.exp (c * s)) (Ico 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun s ↦ Z' s * Real.exp (c * s) + Z s * (Real.exp (c * s) * c)) (convex_Ico 0 T)
      (hcont.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)
      (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · exact ((hderiv s (interior_subset hs)).mul ((Real.hasDerivAt_exp (c * s)).comp s
        (by simpa using (hasDerivAt_id s).const_mul c))).hasDerivWithinAt
    · have : Z' s * Real.exp (c * s) + Z s * (Real.exp (c * s) * c) =
          (Z' s + c * Z s) * Real.exp (c * s) := by ring
      rw [this]; exact mul_nonneg (hbound s (interior_subset hs)) (Real.exp_pos (c * s)).le
  have h0_le := hmono ⟨le_rfl, hT⟩ ht ht.1
  simp only [mul_zero, Real.exp_zero, mul_one] at h0_le
  have h1 : Z 0 ≤ Z t * Real.exp (c * T) := h0_le.trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2.le hc.le))
      (hpos t ht).le)
  calc Z 0 * Real.exp (-c * T)
    _ ≤ (Z t * Real.exp (c * T)) * Real.exp (-c * T) :=
      mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
    _ = Z t * Real.exp (c * T + -c * T) := by rw [mul_assoc, ← Real.exp_add]
    _ = Z t := by rw [show c * T + -c * T = 0 by ring, Real.exp_zero, mul_one]

/-- Fundamental theorem of calculus for `1 / Y` along a positive solution on `[a, b] ⊆ [0, T)`. -/
lemma inv_predator_integral_eq {R K M C D E A p T a b : ℝ} {X Y : ℝ → ℝ}
    (hA : 0 < A) (hab : a ≤ b)
    (hsol : IsPositiveSolution R K M C D E A p T X Y)
    (hsub : Icc a b ⊆ Ico 0 T) :
    ContinuousOn (fun s ↦ -predatorRhs D E A (X s) (Y s) / Y s ^ 2) (Icc a b) ∧
    ∫ s in a..b, (-predatorRhs D E A (X s) (Y s) / Y s ^ 2) = 1 / Y b - 1 / Y a := by
  have hcont : ContinuousOn (fun s ↦ -predatorRhs D E A (X s) (Y s) / Y s ^ 2) (Icc a b) := by
    intro s hs
    have hXpos := (hsol.2 s (hsub hs)).1
    have hYpos := (hsol.2 s (hsub hs)).2
    have hdX : ContinuousWithinAt X (Icc a b) s :=
      (hsol.1 s (hsub hs)).1.continuousAt.continuousWithinAt
    have hdY : ContinuousWithinAt Y (Icc a b) s :=
      (hsol.1 s (hsub hs)).2.continuousAt.continuousWithinAt
    simp only [predatorRhs_def]
    refine ContinuousWithinAt.div ?_ (hdY.pow 2) (pow_ne_zero 2 (ne_of_gt (hsol.2 s (hsub hs)).2))
    exact ((continuousWithinAt_const.sub (continuousWithinAt_const.div
      (hdX.add continuousWithinAt_const)
      (ne_of_gt (predator_denom_pos hA (hsol.2 s (hsub hs)).1)))).mul (hdY.pow 2)).neg
  refine ⟨hcont, ?_⟩
  have hderiv : ∀ s ∈ uIcc a b,
      HasDerivAt (fun u ↦ 1 / Y u) (-predatorRhs D E A (X s) (Y s) / Y s ^ 2) s := by
    intro s hs
    rw [uIcc_of_le hab] at hs
    rw [show (fun u ↦ 1 / Y u) = Y⁻¹ by ext u; simp [one_div]]
    exact (hsol.1 s (hsub hs)).2.inv (ne_of_gt (hsol.2 s (hsub hs)).2)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (intervalIntegrable_of_continuousOn_Icc hab hcont)

/-- Fundamental theorem of calculus for `Real.log (X t)` along a positive solution on
`[t₀, t] ⊆ [0, T)`. -/
lemma prey_log_integral_eq {R K M C D E A p T t₀ t : ℝ} {X Y : ℝ → ℝ}
    (hC : 0 < C) (hsol : IsPositiveSolution R K M C D E A p T X Y)
    (ht₀ : t₀ ∈ Ico 0 T) (ht : t ∈ Ioo t₀ T) :
    ContinuousOn (fun s ↦ preyRhs R K M C p (X s) (Y s) / X s) (Icc t₀ t) ∧
    ∫ s in t₀..t, (preyRhs R K M C p (X s) (Y s) / X s) = Real.log (X t) - Real.log (X t₀) := by
  have hsub : Icc t₀ t ⊆ Ico 0 T := fun s hs ↦ ⟨le_trans ht₀.1 hs.1, lt_of_le_of_lt hs.2 ht.2⟩
  have hcont : ContinuousOn (fun s ↦ preyRhs R K M C p (X s) (Y s) / X s) (Icc t₀ t) := by
    intro s hs
    have hXpos := (hsol.2 s (hsub hs)).1
    have hdX : ContinuousWithinAt X (Icc t₀ t) s :=
      (hsol.1 s (hsub hs)).1.continuousAt.continuousWithinAt
    have hdY : ContinuousWithinAt Y (Icc t₀ t) s :=
      (hsol.1 s (hsub hs)).2.continuousAt.continuousWithinAt
    simp only [preyRhs_def]
    refine ContinuousWithinAt.div ?_ hdX (ne_of_gt hXpos)
    exact ((continuousWithinAt_const.mul hdX).mul
      (continuousWithinAt_const.sub (hdX.div_const K))).sub
      (((continuousWithinAt_const.mul hdX).mul hdY).div
        ((hdX.rpow_const (Or.inl (ne_of_gt hXpos))).add continuousWithinAt_const)
        (ne_of_gt (prey_denom_pos hC hXpos)))
  refine ⟨hcont, ?_⟩
  have hderiv : ∀ s ∈ uIcc t₀ t,
      HasDerivAt (fun u ↦ Real.log (X u)) (preyRhs R K M C p (X s) (Y s) / X s) s := by
    intro s hs
    rw [uIcc_of_le ht.1.le] at hs
    exact (hsol.1 s (hsub hs)).1.log (ne_of_gt (hsol.2 s (hsub hs)).1)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (intervalIntegrable_of_continuousOn_Icc ht.1.le hcont)

/-- Antiderivative formula for `∫ s in t₀..t, (c - α / (T - s))` on `t ∈ (t₀, T)`. -/
lemma anti_log_integral_eq {T t₀ t c α : ℝ} (ht : t ∈ Ioo t₀ T) :
    ContinuousOn (fun s ↦ c - α / (T - s)) (Icc t₀ t) ∧
    ∫ s in t₀..t, (c - α / (T - s)) =
      (c * t + α * Real.log (T - t)) - (c * t₀ + α * Real.log (T - t₀)) := by
  have hcont : ContinuousOn (fun s ↦ c - α / (T - s)) (Icc t₀ t) := fun s hs ↦
    continuousWithinAt_const.sub (continuousWithinAt_const.div
      (continuousWithinAt_const.sub continuousWithinAt_id)
      (ne_of_gt (sub_pos.mpr (lt_of_le_of_lt hs.2 ht.2))))
  refine ⟨hcont, ?_⟩
  have hderiv : ∀ s ∈ uIcc t₀ t,
      HasDerivAt (fun u ↦ c * u + α * Real.log (T - u)) (c - α / (T - s)) s := by
    intro s hs
    rw [uIcc_of_le ht.1.le] at hs
    have hTs : 0 < T - s := sub_pos.mpr (lt_of_le_of_lt hs.2 ht.2)
    have hd1 : HasDerivAt (fun u ↦ c * u) c s := by simpa using (hasDerivAt_id s).const_mul c
    have hd2 : HasDerivAt (fun u ↦ α * Real.log (T - u)) (α * (-1 / (T - s))) s := by
      have hsub_d : HasDerivAt (fun u ↦ T - u) (-1) s := by
        simpa using (hasDerivAt_id s).const_sub T
      exact (hsub_d.log (ne_of_gt hTs)).const_mul α
    convert hd1.add hd2 using 1
    ring
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (intervalIntegrable_of_continuousOn_Icc ht.1.le hcont)

/-- Exponential-logarithm identity rewriting `exp (log x₀ + b - α log d + α log e)` as a
real-power product. -/
lemma exp_log_rpow_formula {x₀ b d e α : ℝ} (hx₀ : 0 < x₀) (hd : 0 < d) (he : 0 < e) :
    Real.exp (Real.log x₀ + b - α * Real.log d + α * Real.log e) =
      x₀ * Real.exp b / d ^ α * e ^ α := by
  rw [Real.exp_add, Real.exp_sub, Real.exp_add, Real.exp_log hx₀,
    Real.rpow_def_of_pos hd, Real.rpow_def_of_pos he, mul_comm α (Real.log d),
    mul_comm α (Real.log e)]

/-- Lower bound on the predation rate `M * y / (x ^ p + C)` when `0 < x ≤ U` and
`1 / (D * (T - s)) ≤ y`. -/
lemma alpha_div_le_predation {M C D U p x y T s : ℝ}
    (hM : 0 < M) (hC : 0 < C) (hD : 0 < D) (hp : 0 ≤ p)
    (hx0 : 0 < x) (hxU : x ≤ U) (hTs : 0 < T - s) (hy : 1 / (D * (T - s)) ≤ y) :
    (M / ((U ^ p + C) * D)) / (T - s) ≤ M * y / (x ^ p + C) := by
  have hU : 0 < U := lt_of_lt_of_le hx0 hxU
  have hden_le : x ^ p + C ≤ U ^ p + C :=
    add_le_add_left (Real.rpow_le_rpow hx0.le hxU hp) C
  calc (M / ((U ^ p + C) * D)) / (T - s)
    _ = (M / (U ^ p + C)) * (1 / (D * (T - s))) := by
      field_simp [ne_of_gt hD, ne_of_gt hTs, ne_of_gt (prey_denom_pos hC hU)]
    _ ≤ (M / (x ^ p + C)) * y :=
      mul_le_mul (div_le_div_of_nonneg_left hM.le (prey_denom_pos (p := p) hC hx0) hden_le) hy
        (by positivity) (by positivity)
    _ = M * y / (x ^ p + C) := by ring

/-- Power-law prey upper bound `X t ≤ X t₀ * exp (R (T - t₀)) / (T - t₀) ^ α * (T - t) ^ α`
from a lower bound `α / (T - s) ≤ M * Y s / (X s ^ p + C)` on `[t₀, T)`. -/
lemma prey_rpow_upper_bound_of_blowup {R K M C D E A p T t₀ α : ℝ} {X Y : ℝ → ℝ}
    (hR : 0 < R) (hK : 0 < K) (hC : 0 < C)
    (hsol : IsPositiveSolution R K M C D E A p T X Y)
    (ht₀ : t₀ ∈ Ico 0 T)
    (hrhs_bound : ∀ s ∈ Ico t₀ T, α / (T - s) ≤ M * Y s / (X s ^ p + C))
    {t : ℝ} (ht : t ∈ Ioo t₀ T) :
    X t ≤ X t₀ * Real.exp (R * (T - t₀)) / (T - t₀) ^ α * (T - t) ^ α := by
  have hsub : Icc t₀ t ⊆ Ico 0 T := fun s hs ↦ ⟨le_trans ht₀.1 hs.1, lt_of_le_of_lt hs.2 ht.2⟩
  obtain ⟨hcont_log, hftc1⟩ := prey_log_integral_eq hC hsol ht₀ ht
  obtain ⟨hcont_anti, hftc2⟩ := anti_log_integral_eq (c := R) (α := α) ht
  have hmono := intervalIntegral.integral_mono_on ht.1.le
    (intervalIntegrable_of_continuousOn_Icc ht.1.le hcont_log)
    (intervalIntegrable_of_continuousOn_Icc ht.1.le hcont_anti) fun s hs ↦ ?_
  · rw [hftc1, hftc2] at hmono
    have hRt : R * (t - t₀) ≤ R * (T - t₀) :=
      mul_le_mul_of_nonneg_left (by linarith [ht.2]) hR.le
    have hexp_le := Real.exp_le_exp.mpr (show Real.log (X t) ≤
      Real.log (X t₀) + R * (T - t₀) - α * Real.log (T - t₀) + α * Real.log (T - t) by linarith)
    rw [Real.exp_log (hsol.2 t ⟨le_trans ht₀.1 ht.1.le, ht.2⟩).1,
      exp_log_rpow_formula (hsol.2 t₀ ht₀).1 (sub_pos.mpr ht₀.2) (sub_pos.mpr ht.2)] at hexp_le
    exact hexp_le
  · have hXpos := (hsol.2 s (hsub hs)).1
    rw [preyRhs_div_self (ne_of_gt hXpos)]
    have h1 : R * (1 - X s / K) ≤ R := by
      have : 0 ≤ X s / K := div_nonneg hXpos.le hK.le
      nlinarith
    have h2 := hrhs_bound s ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
    linarith

/-! ### Prey global upper bound -/

/-- Every positive solution `(X, Y)` on `[0, T)` satisfies the global prey upper bound
`X t ≤ max (X 0) K` for all `t ∈ [0, T)`. -/
theorem prey_le_max_init_capacity {R K M C D E A p T : ℝ} {X Y : ℝ → ℝ}
    (hR : 0 < R) (hK : 0 < K) (hM : 0 < M) (hC : 0 < C)
    (hsol : IsPositiveSolution R K M C D E A p T X Y)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    X t ≤ max (X 0) K := by
  by_contra! hgt
  have ht0 : 0 < t := by
    by_contra! hle
    have heq : t = 0 := le_antisymm hle ht.1
    rw [heq] at hgt
    exact not_lt_of_ge (le_max_left (X 0) K) hgt
  have hsub : Icc 0 t ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
  obtain ⟨s, hs, hsmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr ht0.le⟩
    ((continuousOn_prey_of_pos hsol).mono hsub)
  have hs_gt : max (X 0) K < X s := lt_of_lt_of_le hgt (hsmax (right_mem_Icc.mpr ht0.le))
  have hs_pos : 0 < s := lt_of_le_of_ne hs.1
    (fun h0 ↦ not_lt_of_ge (le_max_left (X 0) K) (h0 ▸ hs_gt))
  have hderiv_nonneg : 0 ≤ preyRhs R K M C p (X s) (Y s) := by
    have hlim : Tendsto (slope X s) (𝓝[<] s) (𝓝 (preyRhs R K M C p (X s) (Y s))) :=
      (hasDerivAt_iff_tendsto_slope.mp (hsol.1 s (hsub hs)).1).mono_left
        (nhdsWithin_mono s fun _ (hu : _ < s) ↦ ne_of_lt hu)
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT hs_pos] with u hu
    rw [slope_def_field]
    exact div_nonneg_of_nonpos (sub_nonpos.mpr (hsmax ⟨hu.1.le, le_trans hu.2.le hs.2⟩))
      (sub_neg.mpr hu.2).le
  exact not_lt_of_ge hderiv_nonneg (preyRhs_neg_of_gt_capacity hR hK hM hC
    (lt_of_le_of_lt (le_max_right (X 0) K) hs_gt) (hsol.2 s (hsub hs)).2)

/-! ### Proposition 2: Local existence, uniqueness, and blow-up alternative -/

/-- Uniqueness of positive solutions (`Proposition 2`, `prop.exis.blow.2.2`): two positive
solutions on `[0, T)` starting from the same initial state `(X 0, Y 0)` agree identically on
`[0, T)`. -/
theorem positive_solution_unique {R K M C D E A p T : ℝ} {X₁ Y₁ X₂ Y₂ : ℝ → ℝ}
    (hC : 0 < C) (hA : 0 < A)
    (hsol₁ : IsPositiveSolution R K M C D E A p T X₁ Y₁)
    (hsol₂ : IsPositiveSolution R K M C D E A p T X₂ Y₂)
    (hX0 : X₁ 0 = X₂ 0) (hY0 : Y₁ 0 = Y₂ 0)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    X₁ t = X₂ t ∧ Y₁ t = Y₂ t := by
  have hsub : Icc 0 t ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
  have hne : (Icc 0 t).Nonempty := ⟨0, left_mem_Icc.mpr ht.1⟩
  obtain ⟨s₁, hs₁, hs₁min⟩ :=
    isCompact_Icc.exists_isMinOn hne ((continuousOn_prey_of_pos hsol₁).mono hsub)
  obtain ⟨s₂, hs₂, hs₂min⟩ :=
    isCompact_Icc.exists_isMinOn hne ((continuousOn_prey_of_pos hsol₂).mono hsub)
  set δ := min (X₁ s₁) (X₂ s₂)
  have hδ : 0 < δ := lt_min (hsol₁.2 s₁ (hsub hs₁)).1 (hsol₂.2 s₂ (hsub hs₂)).1
  obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (((continuousOn_prey_of_pos hsol₁).prodMk (continuousOn_predator_of_pos hsol₁)).mono hsub)
  obtain ⟨B₂, hB₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (((continuousOn_prey_of_pos hsol₂).prodMk (continuousOn_predator_of_pos hsol₂)).mono hsub)
  set M_all := max (max B₁ B₂) δ
  obtain ⟨L, hL, hlip⟩ := exists_lipschitz_vectorField_box (R := R) (K := K) (M := M)
    (D := D) (E := E) (p := p) (MX := M_all) (MY := M_all) hC hA hδ
  set S : ℝ → Set (ℝ × ℝ) := fun _ ↦ Icc δ M_all ×ˢ Icc (-M_all) M_all
  have hmem : ∀ (X' Y' : ℝ → ℝ) (B' : ℝ), B' ≤ M_all → (∀ s ∈ Icc 0 t, δ ≤ X' s) →
      (∀ s ∈ Icc 0 t, ‖(X' s, Y' s)‖ ≤ B') → ∀ s ∈ Icc 0 t, (X' s, Y' s) ∈ S s := by
    intro X' Y' B' hBM hXδ hB' s hs
    have hx_le : |X' s| ≤ M_all :=
      (Real.norm_eq_abs _ ▸ le_trans (norm_fst_le _) (hB' s hs)).trans hBM
    have hy_le : |Y' s| ≤ M_all :=
      (Real.norm_eq_abs _ ▸ le_trans (norm_snd_le _) (hB' s hs)).trans hBM
    exact ⟨⟨hXδ s hs, (le_abs_self _).trans hx_le⟩, abs_le.mp hy_le⟩
  have hdist := dist_le_of_trajectories_ODE_of_mem
    (v := fun _ z ↦ vectorField R K M C D E A p z) (s := S) (K := ⟨L, hL⟩) (δ := 0)
    (fun _ _ ↦ lipschitzOnWith_iff_norm_sub_le.mpr hlip)
    (((continuousOn_prey_of_pos hsol₁).prodMk (continuousOn_predator_of_pos hsol₁)).mono hsub)
    (fun s hs ↦ (hsol₁.1 s (hsub (Ico_subset_Icc_self hs))).1.hasDerivWithinAt.prodMk
      (hsol₁.1 s (hsub (Ico_subset_Icc_self hs))).2.hasDerivWithinAt)
    (fun s hs ↦ hmem X₁ Y₁ B₁ ((le_max_left B₁ B₂).trans (le_max_left _ δ))
      (fun u hu ↦ (min_le_left _ _).trans (hs₁min hu)) hB₁ s (Ico_subset_Icc_self hs))
    (((continuousOn_prey_of_pos hsol₂).prodMk (continuousOn_predator_of_pos hsol₂)).mono hsub)
    (fun s hs ↦ (hsol₂.1 s (hsub (Ico_subset_Icc_self hs))).1.hasDerivWithinAt.prodMk
      (hsol₂.1 s (hsub (Ico_subset_Icc_self hs))).2.hasDerivWithinAt)
    (fun s hs ↦ hmem X₂ Y₂ B₂ ((le_max_right B₁ B₂).trans (le_max_left _ δ))
      (fun u hu ↦ (min_le_right _ _).trans (hs₂min hu)) hB₂ s (Ico_subset_Icc_self hs))
    (by simp [hX0, hY0])
    t (right_mem_Icc.mpr ht.1)
  rw [zero_mul, dist_le_zero, Prod.mk.injEq] at hdist
  exact hdist

/-- Local existence of a positive classical solution around any time `t₀` and any positive
initial state `(X₀, Y₀)` via the Picard–Lindelöf theorem (`IsPicardLindelof.of_contDiffAt_one`). -/
theorem exists_local_positive_solution_at {R K M C D E A p t₀ X₀ Y₀ : ℝ}
    (hC : 0 < C) (hA : 0 < A) (hX₀ : 0 < X₀) (hY₀ : 0 < Y₀) :
    ∃ (δ : ℝ) (X Y : ℝ → ℝ),
      0 < δ ∧ X t₀ = X₀ ∧ Y t₀ = Y₀ ∧
      ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ),
        HasDerivAt X (preyRhs R K M C p (X t) (Y t)) t ∧
        HasDerivAt Y (predatorRhs D E A (X t) (Y t)) t ∧
        0 < X t ∧ 0 < Y t := by
  set z₀ : ℝ × ℝ := (X₀, Y₀)
  obtain ⟨ε, hε, a, r, L, Klip, hr, hPL⟩ := IsPicardLindelof.of_contDiffAt_one
    (contDiffAt_vectorField (R := R) (K := K) (M := M) (D := D) (E := E) (p := p)
      hC hA (z := z₀) hX₀)
  set m₀ : ℝ := min X₀ Y₀ / 2
  have hm₀ : 0 < m₀ := half_pos (lt_min hX₀ hY₀)
  let m₀NN : NNReal := ⟨m₀, hm₀.le⟩
  let a' : NNReal := min a m₀NN
  have ha_pos : 0 < a := lt_of_lt_of_le hr (NNReal.coe_le_coe.mp (by
    have hmul := (hPL t₀).mul_max_le
    have hmax : (0 : ℝ) ≤ max (t₀ + ε - t₀) (t₀ - (t₀ - ε)) := le_max_of_le_left (by linarith)
    have hnonneg : (0 : ℝ) ≤ (L : ℝ) * max (t₀ + ε - t₀) (t₀ - (t₀ - ε)) := mul_nonneg L.2 hmax
    linarith))
  have ha' : 0 < a' := lt_min ha_pos hm₀
  obtain ⟨δ, hδ, hPL'⟩ := IsPicardLindelof.exists_shrink_radius hε (hPL t₀)
    (min_le_left a m₀NN) (half_lt_self ha')
  let t₀Icc : Icc (t₀ - δ) (t₀ + δ) := ⟨t₀, ⟨by linarith, by linarith⟩⟩
  obtain ⟨α, hα⟩ :=
    ODE.FunSpace.exists_isFixedPt_next hPL' (mem_closedBall_self (NNReal.coe_nonneg _))
  have h0 : α.compProj (t₀Icc : ℝ) = z₀ := by
    rw [ODE.FunSpace.compProj_val, ← hα, ODE.FunSpace.next_apply₀]
  refine ⟨δ, fun t ↦ (α.compProj t).1, fun t ↦ (α.compProj t).2, hδ,
    congrArg Prod.fst h0, congrArg Prod.snd h0, fun t ht ↦ ?_⟩
  have ht_icc : t ∈ Icc (t₀ - δ) (t₀ + δ) := Ioo_subset_Icc_self ht
  have hd_within : HasDerivWithinAt α.compProj (vectorField R K M C D E A p (α.compProj t))
      (Icc (t₀ - δ) (t₀ + δ)) t := by
    apply ODE.hasDerivWithinAt_picard_Icc t₀Icc.2 hPL'.continuousOn_uncurry
      α.continuous_compProj.continuousOn
      (fun _ _ ↦ α.compProj_mem_closedBall hPL'.mul_max_le) z₀ ht_icc |>.congr_of_mem _ ht_icc
    intro t' ht'
    nth_rw 1 [← hα]
    rw [ODE.FunSpace.compProj_of_mem ht', ODE.FunSpace.next_apply]
  have hd : HasDerivAt α.compProj (vectorField R K M C D E A p (α.compProj t)) t :=
    hd_within.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hball := α.compProj_mem_closedBall hPL'.mul_max_le (t := t)
  rw [mem_closedBall, dist_eq_norm] at hball
  have ha'_le : (a' : ℝ) ≤ m₀ := min_le_right a m₀NN
  have hfst_abs : |(α.compProj t).1 - X₀| ≤ m₀ :=
    (Real.norm_eq_abs _ ▸ le_trans (norm_fst_le _) hball).trans ha'_le
  have hsnd_abs : |(α.compProj t).2 - Y₀| ≤ m₀ :=
    (Real.norm_eq_abs _ ▸ le_trans (norm_snd_le _) hball).trans ha'_le
  have hm₀X : m₀ < X₀ := lt_of_lt_of_le (half_lt_self (lt_min hX₀ hY₀)) (min_le_left _ _)
  have hm₀Y : m₀ < Y₀ := lt_of_lt_of_le (half_lt_self (lt_min hX₀ hY₀)) (min_le_right _ _)
  exact ⟨hd.fst, hd.snd, by linarith [(abs_le.mp hfst_abs).1],
    by linarith [(abs_le.mp hsnd_abs).1]⟩

/-- Local existence of a positive classical solution on `[0, T)` (`Proposition 2`,
`prop.exis.blow.2.2`) for any positive initial data `(X₀, Y₀)`. -/
theorem exists_local_positive_solution {R K M C D E A p X₀ Y₀ : ℝ}
    (hC : 0 < C) (hA : 0 < A) (hX₀ : 0 < X₀) (hY₀ : 0 < Y₀) :
    ∃ (T : ℝ) (X Y : ℝ → ℝ),
      0 < T ∧ X 0 = X₀ ∧ Y 0 = Y₀ ∧ IsPositiveSolution R K M C D E A p T X Y := by
  obtain ⟨δ, X, Y, hδ, hX0, hY0, hsol⟩ := exists_local_positive_solution_at
    (R := R) (K := K) (M := M) (D := D) (E := E) (p := p) (t₀ := 0) hC hA hX₀ hY₀
  refine ⟨δ, X, Y, hδ, hX0, hY0, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have ht' : t ∈ Ioo (0 - δ) (0 + δ) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact ⟨(hsol t ht').1, (hsol t ht').2.1⟩
  · exact (hsol t ⟨by linarith [ht.1], by linarith [ht.2]⟩).2.2

/-- Local existence of a classical solution on `[0, T)` (`Proposition 2`, `prop.exis.blow.2.2`)
for any positive initial data `(X₀, Y₀)`. -/
theorem exists_local_classical_solution {R K M C D E A p X₀ Y₀ : ℝ}
    (hC : 0 < C) (hA : 0 < A) (hX₀ : 0 < X₀) (hY₀ : 0 < Y₀) :
    ∃ (T : ℝ) (X Y : ℝ → ℝ),
      0 < T ∧ X 0 = X₀ ∧ Y 0 = Y₀ ∧ IsClassicalSolution R K M C D E A p T X Y := by
  obtain ⟨T, X, Y, hT, hX0, hY0, hsol⟩ :=
    exists_local_positive_solution (R := R) (K := K) (M := M) (D := D) (E := E) (p := p)
      hC hA hX₀ hY₀
  exact ⟨T, X, Y, hT, hX0, hY0, hsol.1⟩

/-- A positive solution `(X, Y)` on `[0, T)` (`0 < T`) is maximal if it cannot be extended to a
positive solution on any strictly larger interval `[0, T')` (`T < T'`) with the same initial
values. -/
def IsMaximalPositiveSolution (R K M C D E A p T : ℝ) (X Y : ℝ → ℝ) : Prop :=
  0 < T ∧ IsPositiveSolution R K M C D E A p T X Y ∧
  ∀ (T' : ℝ) (X' Y' : ℝ → ℝ),
    T < T' → IsPositiveSolution R K M C D E A p T' X' Y' → X' 0 = X 0 → Y' 0 = Y 0 → False

/-- Continuation criterion (`Proposition 2`, `prop.exis.blow.2.2`): if `(X, Y)` is a positive
solution on `[0, T)` (`0 < T`) and `Y` is bounded above on `[0, T)`, then `(X, Y)` extends
continuously to `T` with strictly positive limits and continues as a positive solution on
`[0, T + δ)` for some `δ > 0`. -/
theorem blowup_alternative_of_bounded_predator {R K M C D E A p T : ℝ} {X Y : ℝ → ℝ}
    (hR : 0 < R) (hK : 0 < K) (hM : 0 < M) (hC : 0 < C)
    (hD : 0 < D) (hE : 0 < E) (hA : 0 < A) (hT : 0 < T)
    (hsol : IsPositiveSolution R K M C D E A p T X Y)
    (hbdd : ∃ MY : ℝ, ∀ t ∈ Ico 0 T, Y t ≤ MY) :
    ∃ (δ : ℝ) (X_ext Y_ext : ℝ → ℝ),
      0 < δ ∧
      IsPositiveSolution R K M C D E A p (T + δ) X_ext Y_ext ∧
      ∀ t ∈ Ico 0 T, X_ext t = X t ∧ Y_ext t = Y t := by
  obtain ⟨MY0, hMY0⟩ := hbdd
  set MX := max (X 0) K
  set MY := max MY0 1
  have hMX : 0 < MX := lt_of_lt_of_le hK (le_max_right _ _)
  have hMY : 0 < MY := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hX_ub : ∀ t ∈ Ico 0 T, X t ≤ MX := fun t ht ↦
    prey_le_max_init_capacity hR hK hM hC hsol ht
  have hY_ub : ∀ t ∈ Ico 0 T, Y t ≤ MY := fun t ht ↦
    (hMY0 t ht).trans (le_max_left _ _)
  set LX := R * MX * (1 + MX / K) + M * MX * MY / C
  set LY := (D + E / A) * MY ^ 2
  have hLX : 0 < LX := by positivity
  have hLY : 0 < LY := by positivity
  have hdX_bound : ∀ t ∈ Ico 0 T, ‖preyRhs R K M C p (X t) (Y t)‖ ≤ LX := by
    intro t ht
    rw [Real.norm_eq_abs]
    have h1 := abs_preyRhs_le (p := p) hR hK hM hC
      (hsol.2 t ht).1 (hX_ub t ht) (hsol.2 t ht).2
    have h2 : (M * MX / C) * Y t ≤ M * MX * MY / C := by
      calc (M * MX / C) * Y t
        _ ≤ (M * MX / C) * MY := mul_le_mul_of_nonneg_left (hY_ub t ht) (by positivity)
        _ = M * MX * MY / C := by ring
    exact h1.trans (add_le_add_right h2 _)
  have hdY_bound : ∀ t ∈ Ico 0 T, ‖predatorRhs D E A (X t) (Y t)‖ ≤ LY := by
    intro t ht
    rw [Real.norm_eq_abs, predatorRhs_def]
    have hXpos := (hsol.2 t ht).1
    have hden := predator_denom_pos hA hXpos
    have h1 : |D - E / (X t + A)| ≤ D + E / A := by
      rw [abs_le]
      have hdiv_pos : 0 < E / (X t + A) := div_pos hE hden
      have hdiv_le : E / (X t + A) ≤ E / A :=
        div_le_div_of_nonneg_left hE.le hA (by linarith)
      constructor <;> linarith
    rw [abs_mul, abs_sq]
    have hYsq : Y t ^ 2 ≤ MY ^ 2 := by nlinarith [hY_ub t ht, (hsol.2 t ht).2]
    exact mul_le_mul h1 hYsq (sq_nonneg _) (by positivity)
  have hX_lip : ∀ x ∈ Ico 0 T, ∀ y ∈ Ico 0 T, |X x - X y| ≤ LX * |x - y| := fun x hx y hy ↦ by
    simpa [Real.norm_eq_abs] using
      (convex_Ico 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s hs ↦ (hsol.1 s hs).1.hasDerivWithinAt) hdX_bound hy hx
  have hY_lip : ∀ x ∈ Ico 0 T, ∀ y ∈ Ico 0 T, |Y x - Y y| ≤ LY * |x - y| := fun x hx y hy ↦ by
    simpa [Real.norm_eq_abs] using
      (convex_Ico 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s hs ↦ (hsol.1 s hs).2.hasDerivWithinAt) hdY_bound hy hx
  obtain ⟨XT, hXT⟩ := exists_tendsto_nhdsLT_of_lipschitzOn hT hLX.le hX_lip
  obtain ⟨YT, hYT⟩ := exists_tendsto_nhdsLT_of_lipschitzOn hT hLY.le hY_lip
  set cX := R * (MX / K) + M * MY / C
  have hX_lb : ∀ t ∈ Ico 0 T, X 0 * Real.exp (-cX * T) ≤ X t := by
    intro t ht
    refine exp_weighted_lower_bound hT (by positivity) (continuousOn_prey_of_pos hsol)
      (fun s hs ↦ (hsol.1 s hs).1) (fun s hs ↦ (hsol.2 s hs).1) (fun s hs ↦ ?_) ht
    have hXpos := (hsol.2 s hs).1
    have h1 : R * (X s / K) ≤ R * (MX / K) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hX_ub s hs) hK.le) hR.le
    have h2 : M * Y s / (X s ^ p + C) ≤ M * MY / C :=
      div_le_div₀ (by positivity) (by gcongr; exact hY_ub s hs) hC
        (le_add_of_nonneg_left (Real.rpow_nonneg hXpos.le p))
    have halg : preyRhs R K M C p (X s) (Y s) + cX * X s =
        X s * (R - R * (X s / K) - M * Y s / (X s ^ p + C) + cX) := by
      rw [preyRhs_def]; ring
    rw [halg]
    refine mul_nonneg hXpos.le ?_
    rw [show cX = R * (MX / K) + M * MY / C from rfl]
    linarith
  set cY := (E / A) * MY
  have hY_lb : ∀ t ∈ Ico 0 T, Y 0 * Real.exp (-cY * T) ≤ Y t := by
    intro t ht
    refine exp_weighted_lower_bound hT (by positivity) (continuousOn_predator_of_pos hsol)
      (fun s hs ↦ (hsol.1 s hs).2) (fun s hs ↦ (hsol.2 s hs).2) (fun s hs ↦ ?_) ht
    have hXpos := (hsol.2 s hs).1
    have hYpos := (hsol.2 s hs).2
    have h1 : E / (X s + A) ≤ E / A := div_le_div_of_nonneg_left hE.le hA (by linarith)
    have h2 : -(E / A) * MY ≤ (D - E / (X s + A)) * Y s := by
      have : -(E / A) ≤ D - E / (X s + A) := by linarith
      calc -(E / A) * MY
        _ ≤ -(E / A) * Y s :=
          mul_le_mul_of_nonpos_left (hY_ub s hs) (neg_nonpos.mpr (div_nonneg hE.le hA.le))
        _ ≤ (D - E / (X s + A)) * Y s := mul_le_mul_of_nonneg_right this hYpos.le
    have halg : predatorRhs D E A (X s) (Y s) + cY * Y s =
        Y s * ((D - E / (X s + A)) * Y s + cY) := by
      rw [predatorRhs_def]; ring
    rw [halg]
    refine mul_nonneg hYpos.le ?_
    rw [show cY = (E / A) * MY from rfl]
    linarith
  have hXT_pos : 0 < XT := by
    have hle : X 0 * Real.exp (-cX * T) ≤ XT := by
      refine ge_of_tendsto hXT ?_
      filter_upwards [Ioo_mem_nhdsLT hT] with t ht
      exact hX_lb t ⟨ht.1.le, ht.2⟩
    exact lt_of_lt_of_le (mul_pos (hsol.2 0 ⟨le_rfl, hT⟩).1 (Real.exp_pos _)) hle
  have hYT_pos : 0 < YT := by
    have hle : Y 0 * Real.exp (-cY * T) ≤ YT := by
      refine ge_of_tendsto hYT ?_
      filter_upwards [Ioo_mem_nhdsLT hT] with t ht
      exact hY_lb t ⟨ht.1.le, ht.2⟩
    exact lt_of_lt_of_le (mul_pos (hsol.2 0 ⟨le_rfl, hT⟩).2 (Real.exp_pos _)) hle
  obtain ⟨δ₀, X_loc, Y_loc, hδ₀, hXlocT, hYlocT, hloc⟩ :=
    exists_local_positive_solution_at (R := R) (K := K) (M := M) (D := D) (E := E) (p := p)
      (t₀ := T) hC hA hXT_pos hYT_pos
  set δ := min (δ₀ / 2) (T / 2)
  have hδ : 0 < δ := lt_min (half_pos hδ₀) (half_pos hT)
  let X_ext : ℝ → ℝ := fun t ↦ if t < T then X t else X_loc t
  let Y_ext : ℝ → ℝ := fun t ↦ if t < T then Y t else Y_loc t
  have hX_ext_T : X_ext T = XT := by simp [X_ext, hXlocT]
  have hY_ext_T : Y_ext T = YT := by simp [Y_ext, hYlocT]
  have hcontX_T : ContinuousAt X_ext T := continuousAt_iff_continuous_left'_right'.mpr
    ⟨by rw [ContinuousWithinAt, hX_ext_T]; exact hXT.congr' <|
        eventuallyEq_nhdsWithin_of_eqOn fun t ht ↦ by simp [X_ext, show t < T from ht],
     by rw [ContinuousWithinAt, hX_ext_T, ← hXlocT]; exact
        (hloc T ⟨by linarith, by linarith⟩).1.continuousAt.continuousWithinAt.tendsto.congr' <|
        eventuallyEq_nhdsWithin_of_eqOn fun t ht ↦ by simp [X_ext, not_lt.mpr (le_of_lt ht)]⟩
  have hcontY_T : ContinuousAt Y_ext T := continuousAt_iff_continuous_left'_right'.mpr
    ⟨by rw [ContinuousWithinAt, hY_ext_T]; exact hYT.congr' <|
        eventuallyEq_nhdsWithin_of_eqOn fun t ht ↦ by simp [Y_ext, show t < T from ht],
     by rw [ContinuousWithinAt, hY_ext_T, ← hYlocT]; exact
        (hloc T ⟨by linarith, by linarith⟩).2.1.continuousAt.continuousWithinAt.tendsto.congr' <|
        eventuallyEq_nhdsWithin_of_eqOn fun t ht ↦ by simp [Y_ext, not_lt.mpr (le_of_lt ht)]⟩
  have hpos_ext : ∀ t ∈ Ico 0 (T + δ), 0 < X_ext t ∧ 0 < Y_ext t := fun t ht ↦ by
    by_cases hlt : t < T <;> simp only [X_ext, Y_ext, hlt, ↓reduceIte]
    · exact hsol.2 t ⟨ht.1, hlt⟩
    · exact (hloc t ⟨by linarith [not_lt.mp hlt],
        by linarith [ht.2, min_le_left (δ₀ / 2) (T / 2)]⟩).2.2
  have hderiv_lt : ∀ s ∈ Ico 0 T,
      HasDerivAt X_ext (preyRhs R K M C p (X_ext s) (Y_ext s)) s ∧
      HasDerivAt Y_ext (predatorRhs D E A (X_ext s) (Y_ext s)) s := fun s hs ↦ by
    simp only [X_ext, Y_ext, hs.2]
    exact ⟨(hsol.1 s hs).1.congr_of_eventuallyEq
        (eventuallyEq_of_mem (Iio_mem_nhds hs.2) fun u hu ↦ by simp [show u < T from hu]),
      (hsol.1 s hs).2.congr_of_eventuallyEq
        (eventuallyEq_of_mem (Iio_mem_nhds hs.2) fun u hu ↦ by simp [show u < T from hu])⟩
  have hderiv_gt : ∀ s ∈ Ioo T (T + δ),
      HasDerivAt X_ext (preyRhs R K M C p (X_ext s) (Y_ext s)) s ∧
      HasDerivAt Y_ext (predatorRhs D E A (X_ext s) (Y_ext s)) s := fun s hs ↦ by
    have hs_loc : s ∈ Ioo (T - δ₀) (T + δ₀) :=
      ⟨by linarith [hs.1, hδ₀], by linarith [hs.2, min_le_left (δ₀ / 2) (T / 2)]⟩
    simp only [X_ext, Y_ext, not_lt_of_gt hs.1]
    exact ⟨(hloc s hs_loc).1.congr_of_eventuallyEq (eventuallyEq_of_mem (Ioi_mem_nhds hs.1)
        fun u hu ↦ by simp [not_lt.mpr (le_of_lt hu)]),
      (hloc s hs_loc).2.1.congr_of_eventuallyEq (eventuallyEq_of_mem (Ioi_mem_nhds hs.1)
        fun u hu ↦ by simp [not_lt.mpr (le_of_lt hu)])⟩
  have hderiv_ext : ∀ t ∈ Ico 0 (T + δ),
      HasDerivAt X_ext (preyRhs R K M C p (X_ext t) (Y_ext t)) t ∧
      HasDerivAt Y_ext (predatorRhs D E A (X_ext t) (Y_ext t)) t := by
    intro t ht
    rcases lt_trichotomy t T with hlt | heq | hgt
    · exact hderiv_lt t ⟨ht.1, hlt⟩
    · rw [heq]
      have hcd := contDiffAt_vectorField (R := R) (K := K) (M := M) (D := D) (E := E) (p := p)
        hC hA (z := (X_ext T, Y_ext T)) (hpos_ext T ⟨hT.le, by linarith⟩).1
      have hcont_vf : ContinuousAt (vectorField R K M C D E A p ∘ fun s ↦ (X_ext s, Y_ext s)) T :=
        ContinuousAt.comp (g := vectorField R K M C D E A p) (f := fun s ↦ (X_ext s, Y_ext s))
          (hcd.differentiableAt one_ne_zero).continuousAt (hcontX_T.prodMk hcontY_T)
      have h_ioo : ∀ s ∈ Ioo (T - δ) (T + δ) \ {T},
          HasDerivAt X_ext (preyRhs R K M C p (X_ext s) (Y_ext s)) s ∧
          HasDerivAt Y_ext (predatorRhs D E A (X_ext s) (Y_ext s)) s := fun s hs ↦
        (lt_or_gt_of_ne hs.2).elim
          (fun hslt ↦ hderiv_lt s ⟨by linarith [hs.1.1, min_le_right (δ₀ / 2) (T / 2)], hslt⟩)
          (fun hsgt ↦ hderiv_gt s ⟨hsgt, hs.1.2⟩)
      exact ⟨hasDerivAt_of_continuousAt_of_tendsto_deriv (by linarith) (by linarith) hcontX_T
          (fun s hs ↦ (h_ioo s hs).1)
          ((continuous_fst.continuousAt.comp hcont_vf).tendsto.mono_left nhdsWithin_le_nhds),
        hasDerivAt_of_continuousAt_of_tendsto_deriv (by linarith) (by linarith) hcontY_T
          (fun s hs ↦ (h_ioo s hs).2)
          ((continuous_snd.continuousAt.comp hcont_vf).tendsto.mono_left nhdsWithin_le_nhds)⟩
    · exact hderiv_gt t ⟨hgt, ht.2⟩
  refine ⟨δ, X_ext, Y_ext, hδ, ⟨hderiv_ext, hpos_ext⟩, fun t ht ↦ ?_⟩
  simp [X_ext, Y_ext, ht.2]

/-- Finite-time blow-up alternative (`Proposition 2`, `prop.exis.blow.2.2`, `\eqref{2.D.C.R.2.3}`):
on any finite maximal existence interval `[0, T)`, the predator blows up at `T` (`BlowsUpAt Y T`)
and `|X t| + |Y t| → +∞` as `t ↗ T`. -/
theorem blowup_alternative {R K M C D E A p T : ℝ} {X Y : ℝ → ℝ}
    (hR : 0 < R) (hK : 0 < K) (hM : 0 < M) (hC : 0 < C)
    (hD : 0 < D) (hE : 0 < E) (hA : 0 < A)
    (hmax : IsMaximalPositiveSolution R K M C D E A p T X Y) :
    BlowsUpAt Y T ∧ Tendsto (fun t ↦ |X t| + |Y t|) (𝓝[<] T) atTop := by
  have hunbdd : ¬ ∃ MY : ℝ, ∀ t ∈ Ico 0 T, Y t ≤ MY := by
    intro hbdd
    obtain ⟨δ, X_ext, Y_ext, hδ, hext, hagree⟩ :=
      blowup_alternative_of_bounded_predator hR hK hM hC hD hE hA hmax.1 hmax.2.1 hbdd
    exact hmax.2.2 (T + δ) X_ext Y_ext (by linarith) hext
      (hagree 0 ⟨le_rfl, hmax.1⟩).1 (hagree 0 ⟨le_rfl, hmax.1⟩).2
  have hY_atTop : Tendsto Y (𝓝[<] T) atTop := by
    rw [Filter.tendsto_atTop]
    intro M₀
    set B := max M₀ 1
    have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    set c := E / A + 1
    have hc : 0 < c := by positivity
    set δ := min (T / 2) (1 / (2 * B * c))
    have hδ : 0 < δ := lt_min (half_pos hmax.1) (by positivity)
    have hTδ : T - δ ∈ Ioo 0 T :=
      ⟨by linarith [min_le_left (T / 2) (1 / (2 * B * c))], by linarith⟩
    obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((continuousOn_predator_of_pos hmax.2.1).mono
        (fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 hTδ.2⟩))
    have hnot_le : ¬ ∀ t ∈ Ico 0 T, Y t ≤ max M₁ (2 * B) := fun h ↦ hunbdd ⟨max M₁ (2 * B), h⟩
    push Not at hnot_le
    obtain ⟨t₁, ht₁, ht₁_gt⟩ := hnot_le
    have ht₁_not_icc : t₁ ∉ Icc 0 (T - δ) := fun hmem ↦ not_lt_of_ge
      (((le_abs_self (Y t₁)).trans (Real.norm_eq_abs _ ▸ hM₁ t₁ hmem)).trans (le_max_left _ _))
      ht₁_gt
    have ht₁_gt_Tδ : T - δ < t₁ := by by_contra! hle; exact ht₁_not_icc ⟨ht₁.1, hle⟩
    have ht₁_gt_2B : 2 * B < Y t₁ := lt_of_le_of_lt (le_max_right _ _) ht₁_gt
    filter_upwards [Ioo_mem_nhdsLT ht₁.2] with t₂ ht₂
    have hsub12 : Icc t₁ t₂ ⊆ Ico 0 T := fun s hs ↦ ⟨le_trans ht₁.1 hs.1, lt_of_le_of_lt hs.2 ht₂.2⟩
    obtain ⟨hcont, hftc⟩ := inv_predator_integral_eq hA ht₂.1.le hmax.2.1 hsub12
    have hlb_int := intervalIntegral.integral_mono_on ht₂.1.le
      (intervalIntegrable_of_continuousOn_Icc ht₂.1.le hcont)
      (intervalIntegrable_const (c := c)) fun s hs ↦ ?_
    · rw [intervalIntegral.integral_const, smul_eq_mul, hftc] at hlb_int
      have hdiff_le : 1 / Y t₂ - 1 / Y t₁ ≤ c * (t₂ - t₁) := by linarith
      have h1_t₁ : 1 / Y t₁ < 1 / (2 * B) := one_div_lt_one_div_of_lt (by positivity) ht₁_gt_2B
      have hdt : t₂ - t₁ ≤ δ := by linarith [ht₂.2, ht₁_gt_Tδ]
      have hct : c * (t₂ - t₁) ≤ 1 / (2 * B) := by
        calc c * (t₂ - t₁)
          _ ≤ c * (1 / (2 * B * c)) :=
            mul_le_mul_of_nonneg_left (hdt.trans (min_le_right _ _)) hc.le
          _ = 1 / (2 * B) := by field_simp [ne_of_gt hB, ne_of_gt hc]
      have h1_t₂ : 1 / Y t₂ < 1 / B := by
        have : 1 / (2 * B) + 1 / (2 * B) = 1 / B := by field_simp [ne_of_gt hB]; ring
        linarith
      have hY₂_pos := (hmax.2.1.2 t₂ ⟨le_trans ht₁.1 ht₂.1.le, ht₂.2⟩).2
      exact (le_max_left M₀ 1).trans ((one_div_lt_one_div hY₂_pos hB).mp h1_t₂).le
    · rw [neg_predatorRhs_div_sq (ne_of_gt (hmax.2.1.2 s (hsub12 hs)).2)]
      have h1 : E / (X s + A) ≤ E / A :=
        div_le_div_of_nonneg_left hE.le hA (by linarith [(hmax.2.1.2 s (hsub12 hs)).1])
      dsimp [c]; linarith [hD.le]
  have hblowY : BlowsUpAt Y T := ⟨hmax.1, hY_atTop.congr' (by
    filter_upwards [Ioo_mem_nhdsLT hmax.1] with t ht
    exact (abs_of_pos (hmax.2.1.2 t ⟨ht.1.le, ht.2⟩).2).symm)⟩
  exact ⟨hblowY, tendsto_atTop_mono (fun t ↦ le_add_of_nonneg_left (abs_nonneg (X t))) hblowY.2⟩

end

end Papers.arxiv_2306_13666
