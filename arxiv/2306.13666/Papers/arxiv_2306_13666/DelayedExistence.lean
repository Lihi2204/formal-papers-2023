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
public import Papers.arxiv_2306_13666.DelayedModels
public import Papers.arxiv_2306_13666.DelayedAndControl
import Papers.arxiv_2306_13666.DelayedComparison
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Existence Theorems for the Delayed and Feedback Control Predator–Prey Models

This module proves genuine ODE and DDE existence theorems (under standard Lean axioms, via
Picard–Lindelöf and the Method of Steps) for all delayed and linear feedback solution predicates
defined in `Papers.arxiv_2306_13666.Defs`:

- **Prey-delayed system (`\eqref{delay_model}`, `Theorem 5` & `Theorem 7`)**:
  - `exists_prey_delayed_blowup`: existence of a positive prey-delayed solution blowing up in
    finite time `T ≤ 1 / ((D - E / A) * Y₀) < τ` from constant positive history.
  - `exists_prey_delayed_simultaneous_blowup_quench`: simultaneous finite-time predator blow-up
    and prey quenching under `M < C * (D - E / A)`.
  - `prey_delayed_blowup_quench_witness`: concrete unconditional parameter witness.
- **Predator-delayed system (`\eqref{delay_model1}`, `Theorem 6`)**:
  - `exists_global_predator_delayed_solution`: global existence of a positive predator-delayed
    solution on `[0, ∞)` via Method of Steps for every continuous positive history on `[-τ, 0]`,
    with absence of finite-time blow-up.
  - `exists_predator_delayed_unbounded_counterexample`: unconditional existence of a global
    predator-delayed solution growing at least exponentially (`Y n ≥ (9 / 8) ^ n`), proving
    unboundedness on `[0, ∞)`.
- **Linear feedback control systems (`\eqref{f1model}`)**:
  - `exists_local_feedback_solution`: local existence of positive classical feedback solutions.
  - `exists_local_delayed_feedback_solution`: local existence of positive delayed feedback
    solutions from constant positive history.
-/

public section

namespace Papers.arxiv_2306_13666

open Filter Topology Set Metric

noncomputable section

/-! ### Shared Picard–Lindelöf, Lipschitz, and interval-gluing helpers -/

private lemma contDiffAt_predation {M C p : ℝ} (hC : 0 < C) {z : ℝ × ℝ} (hz : 0 < z.1) :
    ContDiffAt ℝ 1 (fun w : ℝ × ℝ ↦ M * w.1 * w.2 / (w.1 ^ p + C)) z := by
  have h1 : ContDiffAt ℝ 1 (fun w : ℝ × ℝ ↦ w.1) z := contDiff_fst.contDiffAt
  have h2 : ContDiffAt ℝ 1 (fun w : ℝ × ℝ ↦ w.2) z := contDiff_snd.contDiffAt
  have hrpow : ContDiffAt ℝ 1 (fun w : ℝ × ℝ ↦ w.1 ^ p) z := h1.rpow_const_of_ne hz.ne'
  have hden : 0 < z.1 ^ p + C := add_pos (Real.rpow_pos_of_pos hz p) hC
  exact ((contDiffAt_const.mul h1).mul h2).div (hrpow.add contDiffAt_const) hden.ne'

private lemma contDiffAt_predatorRhs {D E A : ℝ} (hA : 0 < A) {z : ℝ × ℝ} (hz : 0 < z.1) :
    ContDiffAt ℝ 1 (fun w : ℝ × ℝ ↦ predatorRhs D E A w.1 w.2) z := by
  have h1 : ContDiffAt ℝ 1 (fun w : ℝ × ℝ ↦ w.1) z := contDiff_fst.contDiffAt
  have h2 : ContDiffAt ℝ 1 (fun w : ℝ × ℝ ↦ w.2) z := contDiff_snd.contDiffAt
  simp only [predatorRhs_def]
  exact (contDiffAt_const.sub
    (contDiffAt_const.div (h1.add contDiffAt_const) (add_pos hz hA).ne')).mul (h2.pow 2)

private lemma exists_lipschitz_on_box {v : ℝ × ℝ → ℝ × ℝ} {δ MX MY : ℝ}
    (hcd : ∀ z ∈ Icc δ MX ×ˢ Icc (-MY) MY, ContDiffAt ℝ 1 v z) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ z₁ ∈ Icc δ MX ×ˢ Icc (-MY) MY, ∀ z₂ ∈ Icc δ MX ×ˢ Icc (-MY) MY,
      ‖v z₁ - v z₂‖ ≤ L * ‖z₁ - z₂‖ := by
  set S : Set (ℝ × ℝ) := Icc δ MX ×ˢ Icc (-MY) MY
  have hcont_fderiv : ContinuousOn (fderiv ℝ v) S := fun z hz ↦
    ((hcd z hz).continuousAt_fderiv one_ne_zero).continuousWithinAt
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hcont_fderiv
  refine ⟨max B 0, le_max_right B 0, fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  exact ((convex_Icc δ MX).prod (convex_Icc (-MY) MY)).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz ↦ (hcd z hz).differentiableAt one_ne_zero)
    (fun z hz ↦ (hB z hz).trans (le_max_left B 0)) hz₂ hz₁

private lemma exists_local_autonomous_pos_at {v : ℝ × ℝ → ℝ × ℝ} {t₀ X₀ Y₀ : ℝ}
    (hcd : ContDiffAt ℝ 1 v (X₀, Y₀)) (hX₀ : 0 < X₀) (hY₀ : 0 < Y₀) :
    ∃ (δ : ℝ) (X Y : ℝ → ℝ),
      0 < δ ∧ X t₀ = X₀ ∧ Y t₀ = Y₀ ∧
      ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ),
        HasDerivAt X (v (X t, Y t)).1 t ∧
        HasDerivAt Y (v (X t, Y t)).2 t ∧
        0 < X t ∧ 0 < Y t := by
  set z₀ : ℝ × ℝ := (X₀, Y₀)
  obtain ⟨ε, hε, a, r, L, Klip, hr, hPL⟩ := IsPicardLindelof.of_contDiffAt_one hcd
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
  have hd_within : HasDerivWithinAt α.compProj (v (α.compProj t))
      (Icc (t₀ - δ) (t₀ + δ)) t := by
    apply ODE.hasDerivWithinAt_picard_Icc t₀Icc.2 hPL'.continuousOn_uncurry
      α.continuous_compProj.continuousOn
      (fun _ _ ↦ α.compProj_mem_closedBall hPL'.mul_max_le) z₀ ht_icc |>.congr_of_mem _ ht_icc
    intro t' ht'
    nth_rw 1 [← hα]
    rw [ODE.FunSpace.compProj_of_mem ht', ODE.FunSpace.next_apply]
  have hd : HasDerivAt α.compProj (v (α.compProj t)) t :=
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

private lemma hasDerivWithinAt_singleton_aux (f : ℝ → ℝ) (f' a : ℝ) :
    HasDerivWithinAt f f' {a} a := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Set.sdiff_self]
  simp only [nhdsWithin_empty, tendsto_bot]

private lemma hasDerivWithinAt_Iic_of_tendsto_deriv {f g : ℝ → ℝ} {a T : ℝ}
    (ha : a < T) (hcont : ContinuousWithinAt f (Iic T) T)
    (hderiv : ∀ t ∈ Ioo a T, HasDerivAt f (g t) t)
    (htend : Tendsto g (𝓝[<] T) (𝓝 (g T))) :
    HasDerivWithinAt f (g T) (Iic T) T := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Set.Iic_sdiff_right]
  refine Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨δ₀, hδ₀, hg⟩ := Metric.tendsto_nhdsWithin_nhds.mp htend ε hε
  set δ := min (T - a) δ₀
  have hδ : 0 < δ := lt_min (sub_pos.mpr ha) hδ₀
  refine ⟨δ, hδ, fun t ht_lt ht_dist ↦ ?_⟩
  have ha_lt_t : a < t := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht_lt)] at ht_dist
    linarith [min_le_left (T - a) δ₀]
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f g ht_lt
    (fun s hs ↦ by
      rcases eq_or_lt_of_le hs.2 with rfl | hcs
      · exact hcont.mono (fun _ hu ↦ hu.2)
      · exact (hderiv s ⟨lt_of_lt_of_le ha_lt_t hs.1, hcs⟩).continuousAt.continuousWithinAt)
    (fun s hs ↦ hderiv s ⟨lt_trans ha_lt_t hs.1, hs.2⟩)
  have hc_dist : dist c T < δ₀ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hc.2)]
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht_lt)] at ht_dist
    linarith [hc.1, min_le_right (T - a) δ₀]
  have hval : slope f T t = g c := by
    rw [slope_def_field, hslope, ← neg_div_neg_eq (f T - f t) (T - t)]
    ring_nf
  rw [hval]
  exact hg hc.2 hc_dist

private lemma hasDerivWithinAt_piecewise_Icc {f₁ f₂ f' : ℝ → ℝ} {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (heq : f₁ b = f₂ b)
    (hd₁ : ∀ t ∈ Icc a b, HasDerivWithinAt f₁ (f' t) (Icc a b) t)
    (hd₂ : ∀ t ∈ Icc b c, HasDerivWithinAt f₂ (f' t) (Icc b c) t) :
    ∀ t ∈ Icc a c,
      HasDerivWithinAt (fun s ↦ if s ≤ b then f₁ s else f₂ s) (f' t) (Icc a c) t := by
  let F : ℝ → ℝ := fun s ↦ if s ≤ b then f₁ s else f₂ s
  intro t ht
  rcases lt_trichotomy t b with hlt | hbt | hgt
  · have hmem : Iio b ∈ nhdsWithin t (Icc a c) := nhdsWithin_le_nhds (Iio_mem_nhds hlt)
    rw [← hasDerivWithinAt_inter' hmem]
    have hset : Icc a c ∩ Iio b = Icc a b ∩ Iio b := by
      ext s; simp only [mem_inter_iff, mem_Icc, mem_Iio]
      exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨⟨h1, h3.le⟩, h3⟩,
        fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1, h2.trans hbc⟩, h3⟩⟩
    rw [hset]
    exact ((hd₁ t ⟨ht.1, hlt.le⟩).mono inter_subset_left).congr_of_mem
      (fun s hs ↦ by simp [hs.1.2]) ⟨⟨ht.1, hlt.le⟩, hlt⟩
  · subst hbt
    have hdL : HasDerivWithinAt F (f' t) (Icc a t) t :=
      (hd₁ t ⟨hab, le_rfl⟩).congr_of_mem (fun s hs ↦ by simp [F, hs.2]) ⟨hab, le_rfl⟩
    have hdR : HasDerivWithinAt F (f' t) (Icc t c) t :=
      (hd₂ t ⟨le_rfl, hbc⟩).congr_of_mem
        (fun s hs ↦ by
          by_cases hsb : s ≤ t
          · rw [show s = t from le_antisymm hsb hs.1]; simp [F, heq]
          · simp [F, hsb])
        ⟨le_rfl, hbc⟩
    simpa [Icc_union_Icc_eq_Icc hab hbc] using hdL.union hdR
  · have hmem : Ioi b ∈ nhdsWithin t (Icc a c) := nhdsWithin_le_nhds (Ioi_mem_nhds hgt)
    rw [← hasDerivWithinAt_inter' hmem]
    have hset : Icc a c ∩ Ioi b = Icc b c ∩ Ioi b := by
      ext s; simp only [mem_inter_iff, mem_Icc, mem_Ioi]
      exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨⟨h3.le, h2⟩, h3⟩,
        fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨hab.trans h1, h2⟩, h3⟩⟩
    rw [hset]
    exact ((hd₂ t ⟨hgt.le, ht.2⟩).mono inter_subset_left).congr_of_mem
      (fun s hs ↦ by simp [not_le.mpr hs.2]) ⟨⟨hgt.le, ht.2⟩, hgt⟩

/-! ### Local existence for linear feedback control systems -/

/-- Local existence of a positive classical solution for the non-delayed linear feedback control
system `\eqref{f1model}` (`τ = 0`). -/
theorem exists_local_feedback_solution {M C D E A p u Xstar Ystar X₀ Y₀ : ℝ}
    (hC : 0 < C) (hA : 0 < A) (hX₀ : 0 < X₀) (hY₀ : 0 < Y₀) :
    ∃ (T : ℝ) (X Y : ℝ → ℝ),
      0 < T ∧ X 0 = X₀ ∧ Y 0 = Y₀ ∧
      IsFeedbackSolution M C D E A p u Xstar Ystar T X Y := by
  let v : ℝ × ℝ → ℝ × ℝ := fun w ↦
    (feedbackPreyRhs M C p u Xstar w.1 w.2, feedbackPredatorRhs D E A u Ystar w.1 w.2)
  have h1 : ContDiffAt ℝ 1 (fun w : ℝ × ℝ ↦ w.1) (X₀, Y₀) := contDiff_fst.contDiffAt
  have h2 : ContDiffAt ℝ 1 (fun w : ℝ × ℝ ↦ w.2) (X₀, Y₀) := contDiff_snd.contDiffAt
  have hcd : ContDiffAt ℝ 1 v (X₀, Y₀) := by
    refine ContDiffAt.prodMk ?_ ?_
    · simp only [feedbackPreyRhs_def, preyRhs_def]
      exact (((contDiffAt_const.mul h1).mul (contDiffAt_const.sub (h1.div_const 1))).sub
        (contDiffAt_predation hC hX₀)).sub (contDiffAt_const.mul (h1.sub contDiffAt_const))
    · simp only [feedbackPredatorRhs_def]
      exact (contDiffAt_predatorRhs hA hX₀).sub (contDiffAt_const.mul (h2.sub contDiffAt_const))
  obtain ⟨δ, X, Y, hδ, hX0, hY0, hode⟩ := exists_local_autonomous_pos_at hcd hX₀ hY₀
  refine ⟨δ, X, Y, hδ, hX0, hY0, ?_, ?_⟩
  · intro t ht
    exact (hode t ⟨by linarith [ht.1], by linarith [ht.2]⟩).2.2
  · intro t ht
    have h := hode t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact ⟨h.1, h.2.1⟩

/-- Local existence of a positive classical solution for the delayed linear feedback control system
`\eqref{f1model}` (`τ > 0`) with constant positive history `(X₀, Y₀)` on `[-τ, 0]`. -/
theorem exists_local_delayed_feedback_solution {M C D E A p u τ Xstar Ystar X₀ Y₀ : ℝ}
    (hC : 0 < C) (hA : 0 < A) (hτ : 0 < τ) (hX₀ : 0 < X₀) (hY₀ : 0 < Y₀) :
    ∃ (T : ℝ) (X Y : ℝ → ℝ),
      0 < T ∧ T ≤ τ ∧
      (∀ θ ∈ Set.Icc (-τ) 0, X θ = X₀ ∧ Y θ = Y₀) ∧
      IsDelayedFeedbackSolution M C D E A p u τ Xstar Ystar T X Y := by
  let v : ℝ × ℝ → ℝ × ℝ := fun w ↦
    (w.1 * (1 - X₀) - M * w.1 * w.2 / (w.1 ^ p + C) - u * (w.1 - Xstar),
      feedbackPredatorRhs D E A u Ystar w.1 w.2)
  have h1 : ContDiffAt ℝ 1 (fun w : ℝ × ℝ ↦ w.1) (X₀, Y₀) := contDiff_fst.contDiffAt
  have h2 : ContDiffAt ℝ 1 (fun w : ℝ × ℝ ↦ w.2) (X₀, Y₀) := contDiff_snd.contDiffAt
  have hcd : ContDiffAt ℝ 1 v (X₀, Y₀) := by
    refine ContDiffAt.prodMk ?_ ?_
    · exact ((h1.mul contDiffAt_const).sub (contDiffAt_predation hC hX₀)).sub
        (contDiffAt_const.mul (h1.sub contDiffAt_const))
    · simp only [feedbackPredatorRhs_def]
      exact (contDiffAt_predatorRhs hA hX₀).sub (contDiffAt_const.mul (h2.sub contDiffAt_const))
  obtain ⟨δ, X_ode, Y_ode, hδ, hX0, hY0, hode⟩ :=
    exists_local_autonomous_pos_at (t₀ := 0) hcd hX₀ hY₀
  set T := min δ τ
  have hT_pos : 0 < T := lt_min hδ hτ
  let X : ℝ → ℝ := fun t ↦ if t < 0 then X₀ else X_ode t
  let Y : ℝ → ℝ := fun t ↦ if t < 0 then Y₀ else Y_ode t
  have hhist_eq : ∀ θ ∈ Icc (-τ) 0, X θ = X₀ ∧ Y θ = Y₀ := fun θ hθ ↦ by
    rcases lt_or_eq_of_le hθ.2 with hlt | rfl
    · simp [X, Y, hlt]
    · simp [X, Y, hX0, hY0]
  refine ⟨T, X, Y, hT_pos, min_le_right δ τ, hhist_eq,
    continuousOn_const.congr (fun θ hθ ↦ (hhist_eq θ hθ).1),
    continuousOn_const.congr (fun θ hθ ↦ (hhist_eq θ hθ).2),
    fun θ hθ ↦ by rw [(hhist_eq θ hθ).1, (hhist_eq θ hθ).2]; exact ⟨hX₀, hY₀⟩, ?_, ?_⟩
  · intro t ht
    have hnot : ¬ t < 0 := not_lt.mpr ht.1
    simp only [X, Y, hnot, ↓reduceIte]
    exact (hode t ⟨by linarith [ht.1], by linarith [ht.2, min_le_left δ τ]⟩).2.2
  · intro t ht
    have ht_ode : t ∈ Ioo (0 - δ) (0 + δ) :=
      ⟨by linarith [ht.1], by linarith [ht.2, min_le_left δ τ]⟩
    have hdel : X (t - τ) = X₀ := by
      have hlt : t - τ < 0 := by linarith [ht.2, min_le_right δ τ]
      simp [X, hlt]
    have hXt : X t = X_ode t := by simp [X, not_lt.mpr ht.1]
    have hYt : Y t = Y_ode t := by simp [Y, not_lt.mpr ht.1]
    rw [hdel, hXt, hYt]
    exact ⟨(hode t ht_ode).1.hasDerivWithinAt.congr_of_mem
        (fun s hs ↦ by simp [X, not_lt.mpr hs.1]) ht,
      (hode t ht_ode).2.1.hasDerivWithinAt.congr_of_mem
        (fun s hs ↦ by simp [Y, not_lt.mpr hs.1]) ht⟩

/-! ### Prey-delayed finite-time blow-up and simultaneous quenching existence -/

private def preyConstField (M C D E A p X₀ : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 * (1 - X₀) - M * z.1 * z.2 / (z.1 ^ p + C), predatorRhs D E A z.1 z.2)

private def IsPreyConstSol (M C D E A p X₀ T : ℝ) (X Y : ℝ → ℝ) : Prop :=
  ∀ t ∈ Ico 0 T,
    HasDerivAt X (preyConstField M C D E A p X₀ (X t, Y t)).1 t ∧
    HasDerivAt Y (preyConstField M C D E A p X₀ (X t, Y t)).2 t ∧
    0 < X t ∧ 0 < Y t

private lemma contDiffAt_preyConstField {M C D E A p X₀ : ℝ} (hC : 0 < C) (hA : 0 < A)
    {z : ℝ × ℝ} (hz : 0 < z.1) :
    ContDiffAt ℝ 1 (preyConstField M C D E A p X₀) z := by
  have h1 : ContDiffAt ℝ 1 (fun w : ℝ × ℝ ↦ w.1) z := contDiff_fst.contDiffAt
  exact ((h1.mul contDiffAt_const).sub (contDiffAt_predation hC hz)).prodMk
    (contDiffAt_predatorRhs hA hz)

private lemma preyConstSol_unique {M C D E A p X₀ T : ℝ} {X₁ Y₁ X₂ Y₂ : ℝ → ℝ}
    (hC : 0 < C) (hA : 0 < A)
    (hsol₁ : IsPreyConstSol M C D E A p X₀ T X₁ Y₁)
    (hsol₂ : IsPreyConstSol M C D E A p X₀ T X₂ Y₂)
    (hX0 : X₁ 0 = X₂ 0) (hY0 : Y₁ 0 = Y₂ 0)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    X₁ t = X₂ t ∧ Y₁ t = Y₂ t := by
  have hsub : Icc 0 t ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
  have hcont₁ : ContinuousOn (fun s ↦ (X₁ s, Y₁ s)) (Icc 0 t) := fun s hs ↦
    ((hsol₁ s (hsub hs)).1.continuousAt.prodMk
      (hsol₁ s (hsub hs)).2.1.continuousAt).continuousWithinAt
  have hcont₂ : ContinuousOn (fun s ↦ (X₂ s, Y₂ s)) (Icc 0 t) := fun s hs ↦
    ((hsol₂ s (hsub hs)).1.continuousAt.prodMk
      (hsol₂ s (hsub hs)).2.1.continuousAt).continuousWithinAt
  have hne : (Icc 0 t).Nonempty := ⟨0, left_mem_Icc.mpr ht.1⟩
  obtain ⟨s₁, hs₁, hs₁min⟩ :=
    isCompact_Icc.exists_isMinOn hne (continuous_fst.comp_continuousOn hcont₁)
  obtain ⟨s₂, hs₂, hs₂min⟩ :=
    isCompact_Icc.exists_isMinOn hne (continuous_fst.comp_continuousOn hcont₂)
  set δ := min (X₁ s₁) (X₂ s₂)
  have hδ : 0 < δ := lt_min (hsol₁ s₁ (hsub hs₁)).2.2.1 (hsol₂ s₂ (hsub hs₂)).2.2.1
  obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont₁
  obtain ⟨B₂, hB₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont₂
  set M_all := max (max B₁ B₂) δ
  obtain ⟨L, hL, hlip⟩ := exists_lipschitz_on_box
    (v := preyConstField M C D E A p X₀) (δ := δ) (MX := M_all) (MY := M_all)
    (fun z hz ↦ contDiffAt_preyConstField hC hA (lt_of_lt_of_le hδ hz.1.1))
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
    (v := fun _ z ↦ preyConstField M C D E A p X₀ z) (s := S) (K := ⟨L, hL⟩) (δ := 0)
    (fun _ _ ↦ lipschitzOnWith_iff_norm_sub_le.mpr hlip)
    hcont₁
    (fun s hs ↦ (hsol₁ s (hsub (Ico_subset_Icc_self hs))).1.hasDerivWithinAt.prodMk
      (hsol₁ s (hsub (Ico_subset_Icc_self hs))).2.1.hasDerivWithinAt)
    (fun s hs ↦ hmem X₁ Y₁ B₁ ((le_max_left B₁ B₂).trans (le_max_left _ δ))
      (fun u hu ↦ (min_le_left _ _).trans (hs₁min hu)) hB₁ s (Ico_subset_Icc_self hs))
    hcont₂
    (fun s hs ↦ (hsol₂ s (hsub (Ico_subset_Icc_self hs))).1.hasDerivWithinAt.prodMk
      (hsol₂ s (hsub (Ico_subset_Icc_self hs))).2.1.hasDerivWithinAt)
    (fun s hs ↦ hmem X₂ Y₂ B₂ ((le_max_right B₁ B₂).trans (le_max_left _ δ))
      (fun u hu ↦ (min_le_right _ _).trans (hs₂min hu)) hB₂ s (Ico_subset_Icc_self hs))
    (by simp [hX0, hY0]) t (right_mem_Icc.mpr ht.1)
  rw [zero_mul, dist_le_zero, Prod.mk.injEq] at hdist
  exact hdist

private lemma preyConstSol_extend_of_bdd {M C D E A p X₀ T MY0 : ℝ} {X Y : ℝ → ℝ}
    (hM : 0 < M) (hC : 0 < C) (hD : 0 < D) (hE : 0 < E) (hA : 0 < A)
    (hratio : E / A < D) (hX₀ : 0 < X₀) (hT : 0 < T)
    (hsol : IsPreyConstSol M C D E A p X₀ T X Y)
    (hbdd : ∀ t ∈ Ico 0 T, Y t ≤ MY0) :
    ∃ (δ : ℝ) (X_ext Y_ext : ℝ → ℝ),
      0 < δ ∧ X_ext 0 = X 0 ∧ Y_ext 0 = Y 0 ∧
      IsPreyConstSol M C D E A p X₀ (T + δ) X_ext Y_ext := by
  set MX := X 0 * Real.exp T
  set MY := max MY0 1
  have hX0_pos : 0 < X 0 := (hsol 0 ⟨le_rfl, hT⟩).2.2.1
  have hY0_pos : 0 < Y 0 := (hsol 0 ⟨le_rfl, hT⟩).2.2.2
  have hMX : 0 < MX := mul_pos hX0_pos (Real.exp_pos T)
  have hMY : 0 < MY := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hX_ub : ∀ t ∈ Ico 0 T, X t ≤ MX :=
    prey_exp_upper_bound hT (fun t ht ↦ (hsol t ht).2.2.1)
      (fun t ht ↦ (hsol t ht).1.hasDerivWithinAt) (fun t ht ↦ by
        have hXt := (hsol t ht).2.2.1
        have hYt := (hsol t ht).2.2.2
        have hden : 0 < X t ^ p + C := add_pos_of_nonneg_of_pos (Real.rpow_nonneg hXt.le p) hC
        have hterm : 0 < M * X t * Y t / (X t ^ p + C) :=
          div_pos (mul_pos (mul_pos hM hXt) hYt) hden
        dsimp [preyConstField]; nlinarith)
  have hY_ub : ∀ t ∈ Ico 0 T, Y t ≤ MY := fun t ht ↦ (hbdd t ht).trans (le_max_left _ _)
  set LX := MX * |1 - X₀| + M * MX * MY / C
  set LY := (D + E / A) * MY ^ 2
  have hLX : 0 ≤ LX := by positivity
  have hLY : 0 ≤ LY := by positivity
  have hX_lip : ∀ x ∈ Ico 0 T, ∀ y ∈ Ico 0 T, |X x - X y| ≤ LX * |x - y| := fun x hx y hy ↦ by
    simpa [Real.norm_eq_abs] using
      (convex_Ico 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s hs ↦ (hsol s hs).1.hasDerivWithinAt) (fun s hs ↦ by
          rw [Real.norm_eq_abs]
          dsimp [preyConstField]
          have hXs := (hsol s hs).2.2.1
          have hYs := (hsol s hs).2.2.2
          have h1 : |X s * (1 - X₀)| ≤ MX * |1 - X₀| := by
            rw [abs_mul, abs_of_pos hXs]; exact mul_le_mul_of_nonneg_right (hX_ub s hs)
              (abs_nonneg _)
          have h2 : |M * X s * Y s / (X s ^ p + C)| ≤ M * MX * MY / C := by
            have hden : 0 < X s ^ p + C :=
              add_pos_of_nonneg_of_pos (Real.rpow_nonneg hXs.le p) hC
            rw [abs_of_pos (div_pos (mul_pos (mul_pos hM hXs) hYs) hden)]
            exact div_le_div₀ (by positivity)
              (mul_le_mul (mul_le_mul_of_nonneg_left (hX_ub s hs) hM.le) (hY_ub s hs)
                hYs.le (by positivity))
              hC (le_add_of_nonneg_left (Real.rpow_nonneg hXs.le p))
          exact (abs_sub _ _).trans (add_le_add h1 h2)) hy hx
  have hY_lip : ∀ x ∈ Ico 0 T, ∀ y ∈ Ico 0 T, |Y x - Y y| ≤ LY * |x - y| := fun x hx y hy ↦ by
    simpa [Real.norm_eq_abs] using
      (convex_Ico 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s hs ↦ (hsol s hs).2.1.hasDerivWithinAt) (fun s hs ↦ by
          rw [Real.norm_eq_abs]
          dsimp [preyConstField]
          rw [predatorRhs_def, abs_mul, abs_sq]
          have hXs := (hsol s hs).2.2.1
          have hYs := (hsol s hs).2.2.2
          have h1 : |D - E / (X s + A)| ≤ D + E / A := by
            rw [abs_le]
            have hdiv_pos : 0 < E / (X s + A) := div_pos hE (add_pos hXs hA)
            have hdiv_le : E / (X s + A) ≤ E / A :=
              div_le_div_of_nonneg_left hE.le hA (by linarith)
            exact ⟨by linarith, by linarith⟩
          have hYsq : Y s ^ 2 ≤ MY ^ 2 := by nlinarith [hY_ub s hs]
          exact mul_le_mul h1 hYsq (sq_nonneg _) (by positivity)) hy hx
  obtain ⟨XT, hXT⟩ := exists_tendsto_nhdsLT_of_lipschitzOn hT hLX hX_lip
  obtain ⟨YT, hYT⟩ := exists_tendsto_nhdsLT_of_lipschitzOn hT hLY hY_lip
  set cX := X₀ + M * MY / C
  have hcX : 0 < cX := by positivity
  have hX_lb : ∀ t ∈ Ico 0 T, X 0 * Real.exp (-cX * T) ≤ X t := by
    have hmono : MonotoneOn (fun s ↦ X s * Real.exp (cX * s)) (Ico 0 T) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 T)
        (fun s hs ↦ by
          refine (hsol s hs).1.continuousAt.continuousWithinAt.mul ?_
          exact (Real.continuous_exp.comp
            (continuous_const.mul continuous_id)).continuousAt.continuousWithinAt)
        (fun s hs ↦ ((hsol s (interior_subset hs)).1.mul ((Real.hasDerivAt_exp (cX * s)).comp s
          (by simpa using (hasDerivAt_id s).const_mul cX))).hasDerivWithinAt)
        (fun s hs ↦ ?_)
      have hs' := interior_subset hs
      have hXs := (hsol s hs').2.2.1
      have hYs := (hsol s hs').2.2.2
      have hfrac : M * Y s / (X s ^ p + C) ≤ M * MY / C :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (hY_ub s hs') hM.le) hC
          (le_add_of_nonneg_left (Real.rpow_nonneg hXs.le p))
      have halg : (preyConstField M C D E A p X₀ (X s, Y s)).1 * (Real.exp ∘ HMul.hMul cX) s +
          X s * (Real.exp (cX * s) * cX) =
          X s * (1 - X₀ - M * Y s / (X s ^ p + C) + cX) * Real.exp (cX * s) := by
        dsimp [preyConstField]; ring
      rw [halg]
      exact mul_nonneg (mul_nonneg hXs.le (by dsimp [cX]; linarith)) (Real.exp_pos _).le
    intro t ht
    have h0 := hmono ⟨le_rfl, hT⟩ ht ht.1
    simp only [mul_zero, Real.exp_zero, mul_one] at h0
    have h1 : X 0 ≤ X t * Real.exp (cX * T) := h0.trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2.le hcX.le))
        (hsol t ht).2.2.1.le)
    calc X 0 * Real.exp (-cX * T)
      _ ≤ X t * Real.exp (cX * T) * Real.exp (-cX * T) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
      _ = X t := by rw [mul_assoc, ← Real.exp_add, show cX * T + -cX * T = 0 by ring,
          Real.exp_zero, mul_one]
  have hY_lb : ∀ t ∈ Ico 0 T, Y 0 ≤ Y t := by
    have hmono : MonotoneOn Y (Ico 0 T) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 T)
      (fun s hs ↦ (hsol s hs).2.1.continuousAt.continuousWithinAt)
      (fun s hs ↦ (hsol s (interior_subset hs)).2.1.hasDerivWithinAt)
      (fun s hs ↦ by
        have hs' := interior_subset hs
        dsimp [preyConstField]; rw [predatorRhs_def]
        have hdiv : E / (X s + A) ≤ E / A :=
          div_le_div_of_nonneg_left hE.le hA (by linarith [(hsol s hs').2.2.1])
        exact mul_nonneg (by linarith) (sq_nonneg _))
    intro t ht
    exact hmono ⟨le_rfl, hT⟩ ht ht.1
  have hXT_pos : 0 < XT := lt_of_lt_of_le (mul_pos hX0_pos (Real.exp_pos _))
    (ge_of_tendsto hXT (by filter_upwards [Ioo_mem_nhdsLT hT] with t ht; exact hX_lb t ⟨ht.1.le,
      ht.2⟩))
  have hYT_pos : 0 < YT := lt_of_lt_of_le hY0_pos
    (ge_of_tendsto hYT (by filter_upwards [Ioo_mem_nhdsLT hT] with t ht; exact hY_lb t ⟨ht.1.le,
      ht.2⟩))
  obtain ⟨δ₀, X_loc, Y_loc, hδ₀, hXlocT, hYlocT, hloc⟩ :=
    exists_local_autonomous_pos_at
      (v := preyConstField M C D E A p X₀) (t₀ := T)
      (contDiffAt_preyConstField hC hA (z := (XT, YT)) hXT_pos) hXT_pos hYT_pos
  set δ := δ₀ / 2
  have hδ : 0 < δ := half_pos hδ₀
  let X_ext : ℝ → ℝ := fun t ↦ if t < T then X t else X_loc t
  let Y_ext : ℝ → ℝ := fun t ↦ if t < T then Y t else Y_loc t
  have hX_ext_T : X_ext T = XT := by simp [X_ext, hXlocT]
  have hY_ext_T : Y_ext T = YT := by simp [Y_ext, hYlocT]
  have hcontX_L : ContinuousWithinAt X_ext (Iic T) T := by
    rw [← continuousWithinAt_Iio_iff_Iic, ContinuousWithinAt, hX_ext_T]
    exact hXT.congr' (eventuallyEq_nhdsWithin_of_eqOn fun t ht ↦ by simp [X_ext,
      show t < T from ht])
  have hcontY_L : ContinuousWithinAt Y_ext (Iic T) T := by
    rw [← continuousWithinAt_Iio_iff_Iic, ContinuousWithinAt, hY_ext_T]
    exact hYT.congr' (eventuallyEq_nhdsWithin_of_eqOn fun t ht ↦ by simp [Y_ext,
      show t < T from ht])
  refine ⟨δ, X_ext, Y_ext, hδ, by simp [X_ext, hT], by simp [Y_ext, hT], fun t ht ↦ ?_⟩
  rcases lt_trichotomy t T with hlt | hT_eq | hgt
  · have hEqX : X_ext =ᶠ[𝓝 t] X :=
      eventuallyEq_of_mem (Iio_mem_nhds hlt) fun u hu ↦ by simp [X_ext, show u < T from hu]
    have hEqY : Y_ext =ᶠ[𝓝 t] Y :=
      eventuallyEq_of_mem (Iio_mem_nhds hlt) fun u hu ↦ by simp [Y_ext, show u < T from hu]
    have h := hsol t ⟨ht.1, hlt⟩
    simpa [X_ext, Y_ext, hlt] using ⟨h.1.congr_of_eventuallyEq hEqX,
      h.2.1.congr_of_eventuallyEq hEqY,
      h.2.2.1, h.2.2.2⟩
  · subst hT_eq
    have hcdT := contDiffAt_preyConstField (M := M) (C := C) (D := D) (E := E) (A := A)
      (p := p) (X₀ := X₀) hC hA (z := (X_ext t, Y_ext t)) (by rwa [hX_ext_T])
    have hcont_vf : Tendsto (fun s ↦ preyConstField M C D E A p X₀ (X_ext s, Y_ext s))
        (𝓝[<] t) (𝓝 (preyConstField M C D E A p X₀ (X_ext t, Y_ext t))) :=
      (hcdT.differentiableAt one_ne_zero).continuousAt.tendsto.comp
        ((hcontX_L.tendsto.mono_left (nhdsWithin_mono t Iio_subset_Iic_self)).prodMk_nhds
          (hcontY_L.tendsto.mono_left (nhdsWithin_mono t Iio_subset_Iic_self)))
    have hderiv_ioo : ∀ s ∈ Ioo 0 t,
        HasDerivAt X_ext (preyConstField M C D E A p X₀ (X_ext s, Y_ext s)).1 s ∧
        HasDerivAt Y_ext (preyConstField M C D E A p X₀ (X_ext s, Y_ext s)).2 s := fun s hs ↦ by
      have hEqX : X_ext =ᶠ[𝓝 s] X :=
        eventuallyEq_of_mem (Iio_mem_nhds hs.2) fun u hu ↦ by simp [X_ext, show u < t from hu]
      have hEqY : Y_ext =ᶠ[𝓝 s] Y :=
        eventuallyEq_of_mem (Iio_mem_nhds hs.2) fun u hu ↦ by simp [Y_ext, show u < t from hu]
      simpa [X_ext, Y_ext, hs.2] using
        ⟨(hsol s ⟨hs.1.le, hs.2⟩).1.congr_of_eventuallyEq hEqX,
         (hsol s ⟨hs.1.le, hs.2⟩).2.1.congr_of_eventuallyEq hEqY⟩
    have hdXL : HasDerivWithinAt X_ext (preyConstField M C D E A p X₀ (X_ext t, Y_ext t)).1
        (Iic t) t := hasDerivWithinAt_Iic_of_tendsto_deriv hT hcontX_L
      (fun s hs ↦ (hderiv_ioo s hs).1) (continuous_fst.continuousAt.tendsto.comp hcont_vf)
    have hdYL : HasDerivWithinAt Y_ext (preyConstField M C D E A p X₀ (X_ext t, Y_ext t)).2
        (Iic t) t := hasDerivWithinAt_Iic_of_tendsto_deriv hT hcontY_L
      (fun s hs ↦ (hderiv_ioo s hs).2) (continuous_snd.continuousAt.tendsto.comp hcont_vf)
    have hlocT := hloc t ⟨by linarith, by linarith⟩
    have hdXR : HasDerivWithinAt X_ext (preyConstField M C D E A p X₀ (X_ext t, Y_ext t)).1
        (Ici t) t := by
      simpa [X_ext, Y_ext, hXlocT, hYlocT] using
        hlocT.1.hasDerivWithinAt.congr_of_mem (fun s hs ↦ by simp [not_lt.mpr hs]) le_rfl
    have hdYR : HasDerivWithinAt Y_ext (preyConstField M C D E A p X₀ (X_ext t, Y_ext t)).2
        (Ici t) t := by
      simpa [X_ext, Y_ext, hXlocT, hYlocT] using
        hlocT.2.1.hasDerivWithinAt.congr_of_mem (fun s hs ↦ by simp [not_lt.mpr hs]) le_rfl
    refine ⟨?_, ?_, by rwa [hX_ext_T], by rwa [hY_ext_T]⟩
    · rw [← hasDerivWithinAt_univ, ← Iic_union_Ici]; exact hdXL.union hdXR
    · rw [← hasDerivWithinAt_univ, ← Iic_union_Ici]; exact hdYL.union hdYR
  · have hEqX : X_ext =ᶠ[𝓝 t] X_loc :=
      eventuallyEq_of_mem (Ioi_mem_nhds hgt) fun u hu ↦ by simp [X_ext, not_lt.mpr (le_of_lt hu)]
    have hEqY : Y_ext =ᶠ[𝓝 t] Y_loc :=
      eventuallyEq_of_mem (Ioi_mem_nhds hgt) fun u hu ↦ by simp [Y_ext, not_lt.mpr (le_of_lt hu)]
    have ht_lt : t < T + δ₀ := by dsimp [δ] at ht; linarith [ht.2]
    have h := hloc t ⟨by linarith, ht_lt⟩
    simpa [X_ext, Y_ext, not_lt_of_gt hgt] using
      ⟨h.1.congr_of_eventuallyEq hEqX, h.2.1.congr_of_eventuallyEq hEqY, h.2.2.1, h.2.2.2⟩

/-- Existence of a positive prey-delayed solution blowing up in finite time `T < τ` from constant
positive initial history `(X₀, Y₀)` when `E / A < D` and `1 / ((D - E / A) * Y₀) < τ`
(`Theorem 5`). -/
theorem exists_prey_delayed_blowup {M C D E A p τ X₀ Y₀ : ℝ}
    (hM : 0 < M) (hC : 0 < C) (hD : 0 < D) (hE : 0 < E) (hA : 0 < A)
    (hratio : E / A < D) (hX₀ : 0 < X₀) (hY₀ : 0 < Y₀)
    (hlarge : 1 / ((D - E / A) * Y₀) < τ) :
    ∃ (T : ℝ) (X Y : ℝ → ℝ),
      0 < T ∧ T < τ ∧
      (∀ θ ∈ Set.Icc (-τ) 0, X θ = X₀ ∧ Y θ = Y₀) ∧
      IsPreyDelayedSolution M C D E A p τ T X Y ∧
      BlowsUpAt Y T ∧
      T ≤ 1 / ((D - E / A) * Y₀) := by
  classical
  let S : Set ℝ := {T : ℝ | 0 < T ∧ ∃ X Y : ℝ → ℝ,
    X 0 = X₀ ∧ Y 0 = Y₀ ∧ IsPreyConstSol M C D E A p X₀ T X Y}
  have hS_ne : S.Nonempty := by
    obtain ⟨δ, X, Y, hδ, hX0, hY0, hode⟩ :=
      exists_local_autonomous_pos_at (t₀ := 0)
        (contDiffAt_preyConstField hC hA (z := (X₀, Y₀)) hX₀) hX₀ hY₀
    exact ⟨δ, hδ, X, Y, hX0, hY0, fun t ht ↦ hode t ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  have hriccati : ∀ (T : ℝ) (X Y : ℝ → ℝ), 0 < T → IsPreyConstSol M C D E A p X₀ T X Y →
      T ≤ 1 / ((D - E / A) * Y 0) ∧ (¬ BddAbove (Y '' Ico 0 T) → BlowsUpAt Y T) := by
    intro T X Y hT hsol
    have h := riccati_supercritical_bound (sub_pos.mpr hratio) hT
      (fun t ht ↦ (hsol t ht).2.2.2) (fun t ht ↦ (hsol t ht).2.1.hasDerivWithinAt) (fun t ht ↦ by
        dsimp [preyConstField]; rw [predatorRhs_def]
        have hdiv : E / (X t + A) ≤ E / A :=
          div_le_div_of_nonneg_left hE.le hA (by linarith [(hsol t ht).2.2.1])
        exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
    exact ⟨h.1, h.2.2⟩
  have hS_bdd : BddAbove S := by
    refine ⟨1 / ((D - E / A) * Y₀), fun T hT ↦ ?_⟩
    obtain ⟨X, Y, _, hY0, hsol⟩ := hT.2
    rw [← hY0]
    exact (hriccati T X Y hT.1 hsol).1
  set Tmax := sSup S
  obtain ⟨T₀, hT₀⟩ := hS_ne
  have hTmax_pos : 0 < Tmax := lt_of_lt_of_le hT₀.1 (le_csSup hS_bdd hT₀)
  have hTmax_le : Tmax ≤ 1 / ((D - E / A) * Y₀) := csSup_le ⟨T₀, hT₀⟩ fun T hT ↦ by
    obtain ⟨X, Y, _, hY0, hsol⟩ := hT.2
    rw [← hY0]; exact (hriccati T X Y hT.1 hsol).1
  let solX : ∀ T ∈ S, ℝ → ℝ := fun _ hT ↦ Classical.choose hT.2
  let solY : ∀ T ∈ S, ℝ → ℝ := fun _ hT ↦ Classical.choose (Classical.choose_spec hT.2)
  have hsol_spec : ∀ (T : ℝ) (hT : T ∈ S),
      solX T hT 0 = X₀ ∧ solY T hT 0 = Y₀ ∧
      IsPreyConstSol M C D E A p X₀ T (solX T hT) (solY T hT) :=
    fun _ hT ↦ Classical.choose_spec (Classical.choose_spec hT.2)
  let Xmax : ℝ → ℝ := fun t ↦ if t < 0 then solX T₀ hT₀ t
    else if h : ∃ T ∈ S, t < T then solX (Classical.choose h) (Classical.choose_spec h).1 t else X₀
  let Ymax : ℝ → ℝ := fun t ↦ if t < 0 then solY T₀ hT₀ t
    else if h : ∃ T ∈ S, t < T then solY (Classical.choose h) (Classical.choose_spec h).1 t else Y₀
  have hagree : ∀ (T : ℝ) (hT : T ∈ S) (s : ℝ), s ∈ Ico 0 T →
      Xmax s = solX T hT s ∧ Ymax s = solY T hT s := by
    intro T hT s hs
    have hnot : ¬ s < 0 := not_lt.mpr hs.1
    have hex : ∃ T' ∈ S, s < T' := ⟨T, hT, hs.2⟩
    simp only [Xmax, Ymax, hnot, ↓reduceIte, hex, ↓reduceDIte]
    set T' := Classical.choose hex
    have hT' : T' ∈ S := (Classical.choose_spec hex).1
    exact preyConstSol_unique hC hA
      (fun u hu ↦ (hsol_spec T' hT').2.2 u ⟨hu.1, lt_of_lt_of_le hu.2 (min_le_left _ _)⟩)
      (fun u hu ↦ (hsol_spec T hT).2.2 u ⟨hu.1, lt_of_lt_of_le hu.2 (min_le_right _ _)⟩)
      ((hsol_spec T' hT').1.trans (hsol_spec T hT).1.symm)
      ((hsol_spec T' hT').2.1.trans (hsol_spec T hT).2.1.symm)
      ⟨hs.1, lt_min (Classical.choose_spec hex).2 hs.2⟩
  have hXmax0 : Xmax 0 = X₀ := by rw [(hagree T₀ hT₀ 0 ⟨le_rfl, hT₀.1⟩).1, (hsol_spec T₀ hT₀).1]
  have hYmax0 : Ymax 0 = Y₀ := by rw [(hagree T₀ hT₀ 0 ⟨le_rfl, hT₀.1⟩).2, (hsol_spec T₀ hT₀).2.1]
  have hsol_max : IsPreyConstSol M C D E A p X₀ Tmax Xmax Ymax := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · have h0 := (hsol_spec T₀ hT₀).2.2 0 ⟨le_rfl, hT₀.1⟩
      rw [(hagree T₀ hT₀ 0 ⟨le_rfl, hT₀.1⟩).1, (hagree T₀ hT₀ 0 ⟨le_rfl, hT₀.1⟩).2]
      exact ⟨h0.1.congr_of_eventuallyEq (eventuallyEq_of_mem (Iio_mem_nhds hT₀.1) fun s hs ↦ by
          by_cases hs0 : s < 0
          · simp [Xmax, hs0]
          · exact (hagree T₀ hT₀ s ⟨not_lt.mp hs0, hs⟩).1),
        h0.2.1.congr_of_eventuallyEq (eventuallyEq_of_mem (Iio_mem_nhds hT₀.1) fun s hs ↦ by
          by_cases hs0 : s < 0
          · simp [Ymax, hs0]
          · exact (hagree T₀ hT₀ s ⟨not_lt.mp hs0, hs⟩).2), h0.2.2.1, h0.2.2.2⟩
    · obtain ⟨T, hT, ht_lt⟩ := exists_lt_of_lt_csSup ⟨T₀, hT₀⟩ ht.2
      have h := (hsol_spec T hT).2.2 t ⟨ht.1, ht_lt⟩
      rw [(hagree T hT t ⟨ht.1, ht_lt⟩).1, (hagree T hT t ⟨ht.1, ht_lt⟩).2]
      exact ⟨h.1.congr_of_eventuallyEq (eventuallyEq_of_mem (Ioo_mem_nhds ht_pos ht_lt) fun s hs ↦
          (hagree T hT s ⟨hs.1.le, hs.2⟩).1),
        h.2.1.congr_of_eventuallyEq (eventuallyEq_of_mem (Ioo_mem_nhds ht_pos ht_lt) fun s hs ↦
          (hagree T hT s ⟨hs.1.le, hs.2⟩).2), h.2.2.1, h.2.2.2⟩
  have hunbdd : ¬ BddAbove (Ymax '' Ico 0 Tmax) := by
    rintro ⟨MY0, hMY0⟩
    obtain ⟨δ, X_ext, Y_ext, hδ, hXext0, hYext0, hext⟩ :=
      preyConstSol_extend_of_bdd hM hC hD hE hA hratio hX₀ hTmax_pos
        hsol_max (fun t ht ↦ hMY0 ⟨t, ht, rfl⟩)
    have hmem : Tmax + δ ∈ S := ⟨by linarith, X_ext, Y_ext, hXext0.trans hXmax0,
      hYext0.trans hYmax0, hext⟩
    linarith [le_csSup hS_bdd hmem]
  have hblow_max : BlowsUpAt Ymax Tmax := (hriccati Tmax Xmax Ymax hTmax_pos hsol_max).2 hunbdd
  let X : ℝ → ℝ := fun t ↦ if t < 0 then X₀ else Xmax t
  let Y : ℝ → ℝ := fun t ↦ if t < 0 then Y₀ else Ymax t
  have hhist_eq : ∀ θ ∈ Icc (-τ) 0, X θ = X₀ ∧ Y θ = Y₀ := fun θ hθ ↦ by
    rcases lt_or_eq_of_le hθ.2 with hlt | rfl
    · simp [X, Y, hlt]
    · simp [X, Y, hXmax0, hYmax0]
  have hTmax_lt_τ : Tmax < τ := lt_of_le_of_lt hTmax_le hlarge
  refine ⟨Tmax, X, Y, hTmax_pos, hTmax_lt_τ, hhist_eq,
    ⟨continuousOn_const.congr (fun θ hθ ↦ (hhist_eq θ hθ).1),
     continuousOn_const.congr (fun θ hθ ↦ (hhist_eq θ hθ).2),
     fun θ hθ ↦ by rw [(hhist_eq θ hθ).1, (hhist_eq θ hθ).2]; exact ⟨hX₀, hY₀⟩,
     fun t ht ↦ by simp only [X, Y, not_lt.mpr ht.1, ↓reduceIte]; exact (hsol_max t ht).2.2,
     fun t ht ↦ ?_⟩,
    ⟨hTmax_pos, hblow_max.2.congr' (by
      filter_upwards [Ioo_mem_nhdsLT hTmax_pos] with t ht
      simp [Y, not_lt.mpr ht.1.le])⟩, hTmax_le⟩
  have hdel : X (t - τ) = X₀ := by
    have hlt : t - τ < 0 := by linarith [ht.2, hTmax_lt_τ]
    simp [X, hlt]
  have hXt : X t = Xmax t := by simp [X, not_lt.mpr ht.1]
  have hYt : Y t = Ymax t := by simp [Y, not_lt.mpr ht.1]
  rw [hdel, hXt, hYt]
  exact ⟨(hsol_max t ht).1.hasDerivWithinAt.congr_of_mem
      (fun s hs ↦ by simp [X, not_lt.mpr hs.1]) ht,
    (hsol_max t ht).2.1.hasDerivWithinAt.congr_of_mem
      (fun s hs ↦ by simp [Y, not_lt.mpr hs.1]) ht⟩

/-- Existence of simultaneous finite-time predator blow-up and prey quenching for the prey-delayed
system (`Theorem 5` & `Theorem 7`) when `E / A < D`, `M < C * (D - E / A)`, and
`1 / ((D - E / A) * Y₀) < τ`. -/
theorem exists_prey_delayed_simultaneous_blowup_quench {M C D E A p τ X₀ Y₀ : ℝ}
    (hM : 0 < M) (hC : 0 < C) (hD : 0 < D) (hE : 0 < E) (hA : 0 < A) (hp : 1 ≤ p)
    (hτ : 0 < τ) (hratio : E / A < D) (hcrit : M < C * (D - E / A))
    (hX₀ : 0 < X₀) (hY₀ : 0 < Y₀) (hlarge : 1 / ((D - E / A) * Y₀) < τ) :
    ∃ (T : ℝ) (X Y : ℝ → ℝ),
      0 < T ∧ T < τ ∧
      (∀ θ ∈ Set.Icc (-τ) 0, X θ = X₀ ∧ Y θ = Y₀) ∧
      IsPreyDelayedSolution M C D E A p τ T X Y ∧
      BlowsUpAt Y T ∧
      QuenchesAt X T ∧
      T ≤ 1 / ((D - E / A) * Y₀) := by
  obtain ⟨T, X, Y, hT, hTτ, hhist, hsol, hblow, hTle⟩ :=
    exists_prey_delayed_blowup hM hC hD hE hA hratio hX₀ hY₀ hlarge
  have hquench := prey_delayed_simultaneous_blowup_quench hM hC hE hA (zero_le_one.trans hp) hτ
    hratio hcrit hsol hblow
  exact ⟨T, X, Y, hT, hTτ, hhist, hsol, hblow, hquench, hTle⟩

/-- Concrete unconditional parameter witness for simultaneous predator blow-up and prey quenching
in the prey-delayed system (`M = C = E = A = τ = X₀ = Y₀ = 1`, `D = 3`, `p = 2`). -/
theorem prey_delayed_blowup_quench_witness :
    ∃ (T : ℝ) (X Y : ℝ → ℝ),
      0 < T ∧ T < 1 ∧
      (∀ θ ∈ Set.Icc (-1 : ℝ) 0, X θ = 1 ∧ Y θ = 1) ∧
      IsPreyDelayedSolution 1 1 3 1 1 2 1 T X Y ∧
      BlowsUpAt Y T ∧
      QuenchesAt X T ∧
      T ≤ 1 / 2 := by
  obtain ⟨T, X, Y, hT, hTτ, hhist, hsol, hblow, hquench, hTle⟩ :=
    exists_prey_delayed_simultaneous_blowup_quench
      (M := 1) (C := 1) (D := 3) (E := 1) (A := 1) (p := 2) (τ := 1) (X₀ := 1) (Y₀ := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at hTle
  exact ⟨T, X, Y, hT, hTτ, hhist, hsol, hblow, hquench, hTle⟩

/-! ### Predator-delayed global existence (Method of Steps) and unbounded counterexample -/

private def predForcedField (M C E A p : ℝ) (g : ℝ → ℝ) (t : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (preyRhs 1 1 M C p z.1 z.2, g t - E / (z.1 + A) * z.2 ^ 2)

private def IsPredForcedSol (M C E A p : ℝ) (g : ℝ → ℝ) (a c : ℝ) (X Y : ℝ → ℝ) : Prop :=
  (∀ t ∈ Icc a c, 0 < X t ∧ 0 < Y t) ∧
  (∀ t ∈ Icc a c,
    HasDerivWithinAt X (preyRhs 1 1 M C p (X t) (Y t)) (Icc a c) t ∧
    HasDerivWithinAt Y (g t - E / (X t + A) * Y t ^ 2) (Icc a c) t)

private lemma predForcedSol_apriori_bounds {M C E A p a b c G x₀ y₀ : ℝ} {g X Y : ℝ → ℝ}
    (hM : 0 < M) (hC : 0 < C) (hE : 0 < E) (hA : 0 < A)
    (hac : a ≤ c) (hcb : c ≤ b) (hG : 0 < G)
    (hg_nonneg : ∀ t ∈ Icc a b, 0 ≤ g t) (hg_le : ∀ t ∈ Icc a b, g t ≤ G)
    (hXa : X a = x₀) (hYa : Y a = y₀) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hsol : IsPredForcedSol M C E A p g a c X Y) :
    let MX := max x₀ 1
    let MY := y₀ + G * (b - a)
    let cX := MX + M * MY / C
    let cY := (E / A) * MY
    ∀ t ∈ Icc a c,
      x₀ * Real.exp (-cX * (b - a)) ≤ X t ∧ X t ≤ MX ∧
      y₀ * Real.exp (-cY * (b - a)) ≤ Y t ∧ Y t ≤ MY := by
  intro MX MY cX cY
  have hMX : 0 < MX := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hMY : 0 < MY := by have : 0 ≤ G * (b - a) := mul_nonneg hG.le (by linarith); linarith
  have hcX : 0 < cX := by positivity
  have hcY : 0 < cY := by positivity
  have hX_ub : ∀ t ∈ Icc a c, X t ≤ MX := by
    intro t ht
    by_contra! hgt
    have ha_lt_t : a < t := by
      rcases eq_or_lt_of_le ht.1 with rfl | hlt
      · rw [hXa] at hgt; exact absurd hgt (not_lt_of_ge (le_max_left x₀ 1))
      · exact hlt
    have hsub : Icc a t ⊆ Icc a c := fun s hs ↦ ⟨hs.1, hs.2.trans ht.2⟩
    have hcontX : ContinuousOn X (Icc a t) := fun s hs ↦
      (hsol.2 s (hsub hs)).1.continuousWithinAt.mono hsub
    obtain ⟨s, hs, hsmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr ha_lt_t.le⟩ hcontX
    have hs_gt : MX < X s := lt_of_lt_of_le hgt (hsmax (right_mem_Icc.mpr ha_lt_t.le))
    have ha_lt_s : a < s := by
      rcases eq_or_lt_of_le hs.1 with rfl | hlt
      · rw [hXa] at hs_gt; exact absurd hs_gt (not_lt_of_ge (le_max_left x₀ 1))
      · exact hlt
    have hderiv_nonneg : 0 ≤ preyRhs 1 1 M C p (X s) (Y s) := by
      have hd_ioo : HasDerivWithinAt X (preyRhs 1 1 M C p (X s) (Y s)) (Ioo a s) s :=
        (hsol.2 s (hsub hs)).1.mono fun u hu ↦ ⟨hu.1.le, hu.2.le.trans (hs.2.trans ht.2)⟩
      have hlim : Tendsto (slope X s) (𝓝[<] s) (𝓝 (preyRhs 1 1 M C p (X s) (Y s))) := by
        rw [hasDerivWithinAt_iff_tendsto_slope] at hd_ioo
        have hsub_nhds : 𝓝[<] s ≤ 𝓝[Ioo a s \ {s}] s := by
          refine nhdsWithin_le_of_mem ?_
          filter_upwards [Ioo_mem_nhdsLT ha_lt_s] with u hu
          exact ⟨hu, ne_of_lt hu.2⟩
        exact hd_ioo.mono_left hsub_nhds
      refine ge_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsLT ha_lt_s] with u hu
      rw [slope_def_field]
      exact div_nonneg_of_nonpos (sub_nonpos.mpr (hsmax ⟨hu.1.le, hu.2.le.trans hs.2⟩))
        (sub_neg.mpr hu.2).le
    have hXs_gt1 : 1 < X s := lt_of_le_of_lt (le_max_right x₀ 1) hs_gt
    have hYs_pos : 0 < Y s := (hsol.1 s (hsub hs)).2
    have hden : 0 < X s ^ p + C := add_pos (Real.rpow_pos_of_pos (by linarith) p) hC
    have hterm : 0 < M * X s * Y s / (X s ^ p + C) :=
      div_pos (mul_pos (mul_pos hM (by linarith)) hYs_pos) hden
    rw [preyRhs_def] at hderiv_nonneg
    nlinarith
  have hY_ub : ∀ t ∈ Icc a c, Y t ≤ MY := by
    have hanti : AntitoneOn (fun s ↦ Y s - G * (s - a)) (Icc a c) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a c)
        (fun s hs ↦ ((hsol.2 s hs).2.continuousWithinAt).sub
          ((continuous_const.mul (continuous_id.sub continuous_const)).continuousWithinAt))
        (fun s hs ↦ (((hsol.2 s (interior_subset hs)).2.mono interior_subset).sub
          (by simpa using ((hasDerivWithinAt_id s (interior (Icc a c))).sub_const a).const_mul G)))
        (fun s hs ↦ ?_)
      have hs' := interior_subset hs
      have hloss : 0 ≤ E / (X s + A) * Y s ^ 2 :=
        mul_nonneg (div_nonneg hE.le (add_pos (hsol.1 s hs').1 hA).le) (sq_nonneg _)
      linarith [hg_le s ⟨hs'.1, hs'.2.trans hcb⟩]
    intro t ht
    have hle := hanti ⟨le_rfl, hac⟩ ht ht.1
    simp only [sub_self, mul_zero, sub_zero, hYa] at hle
    have hta : G * (t - a) ≤ G * (b - a) := mul_le_mul_of_nonneg_left (by linarith [ht.2]) hG.le
    dsimp [MY]; linarith
  have hX_lb : ∀ t ∈ Icc a c, x₀ * Real.exp (-cX * (b - a)) ≤ X t := by
    have hmono : MonotoneOn (fun s ↦ X s * Real.exp (cX * (s - a))) (Icc a c) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg
        (f' := fun s ↦ preyRhs 1 1 M C p (X s) (Y s) * Real.exp (cX * (s - a)) +
          X s * (Real.exp (cX * (s - a)) * cX)) (convex_Icc a c)
        (fun s hs ↦ ((hsol.2 s hs).1.continuousWithinAt).mul
          ((Real.continuous_exp.comp
            (continuous_const.mul (continuous_id.sub continuous_const))).continuousWithinAt))
        (fun s hs ↦ ((hsol.2 s (interior_subset hs)).1.mono interior_subset).mul
          (((((hasDerivWithinAt_id s (interior (Icc a c))).sub_const a).const_mul
            cX).congr_deriv (by ring)).exp))
        (fun s hs ↦ ?_)
      have hs' := interior_subset hs
      have hXs := (hsol.1 s hs').1
      have hYs := (hsol.1 s hs').2
      have hfrac : M * Y s / (X s ^ p + C) ≤ M * MY / C :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (hY_ub s hs') hM.le) hC
          (le_add_of_nonneg_left (Real.rpow_nonneg hXs.le p))
      have halg : preyRhs 1 1 M C p (X s) (Y s) * Real.exp (cX * (s - a)) +
          X s * (Real.exp (cX * (s - a)) * cX) =
          X s * (1 - X s - M * Y s / (X s ^ p + C) + cX) * Real.exp (cX * (s - a)) := by
        rw [preyRhs_def]; ring
      rw [halg]
      exact mul_nonneg (mul_nonneg hXs.le (by dsimp [cX]; linarith [hX_ub s hs']))
        (Real.exp_pos _).le
    intro t ht
    have h0 := hmono ⟨le_rfl, hac⟩ ht ht.1
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one, hXa] at h0
    have h1 : x₀ ≤ X t * Real.exp (cX * (b - a)) := h0.trans
      (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [ht.2]) hcX.le))
        (hsol.1 t ht).1.le)
    calc x₀ * Real.exp (-cX * (b - a))
      _ ≤ X t * Real.exp (cX * (b - a)) * Real.exp (-cX * (b - a)) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
      _ = X t := by rw [mul_assoc, ← Real.exp_add,
          show cX * (b - a) + -cX * (b - a) = 0 by ring, Real.exp_zero, mul_one]
  have hY_lb : ∀ t ∈ Icc a c, y₀ * Real.exp (-cY * (b - a)) ≤ Y t := by
    have hmono : MonotoneOn (fun s ↦ Y s * Real.exp (cY * (s - a))) (Icc a c) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg
        (f' := fun s ↦ (g s - E / (X s + A) * Y s ^ 2) * Real.exp (cY * (s - a)) +
          Y s * (Real.exp (cY * (s - a)) * cY)) (convex_Icc a c)
        (fun s hs ↦ ((hsol.2 s hs).2.continuousWithinAt).mul
          ((Real.continuous_exp.comp
            (continuous_const.mul (continuous_id.sub continuous_const))).continuousWithinAt))
        (fun s hs ↦ ((hsol.2 s (interior_subset hs)).2.mono interior_subset).mul
          (((((hasDerivWithinAt_id s (interior (Icc a c))).sub_const a).const_mul
            cY).congr_deriv (by ring)).exp))
        (fun s hs ↦ ?_)
      have hs' := interior_subset hs
      have hXs := (hsol.1 s hs').1
      have hYs := (hsol.1 s hs').2
      have hdiv : E / (X s + A) * Y s ≤ cY := by
        have h1 : E / (X s + A) ≤ E / A := div_le_div_of_nonneg_left hE.le hA (by linarith)
        exact mul_le_mul h1 (hY_ub s hs') hYs.le (div_nonneg hE.le hA.le)
      have halg : (g s - E / (X s + A) * Y s ^ 2) * Real.exp (cY * (s - a)) +
          Y s * (Real.exp (cY * (s - a)) * cY) =
          (g s + Y s * (cY - E / (X s + A) * Y s)) * Real.exp (cY * (s - a)) := by ring
      rw [halg]
      exact mul_nonneg (add_nonneg (hg_nonneg s ⟨hs'.1, hs'.2.trans hcb⟩)
        (mul_nonneg hYs.le (by linarith))) (Real.exp_pos _).le
    intro t ht
    have h0 := hmono ⟨le_rfl, hac⟩ ht ht.1
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one, hYa] at h0
    have h1 : y₀ ≤ Y t * Real.exp (cY * (b - a)) := h0.trans
      (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [ht.2]) hcY.le))
        (hsol.1 t ht).2.le)
    calc y₀ * Real.exp (-cY * (b - a))
      _ ≤ Y t * Real.exp (cY * (b - a)) * Real.exp (-cY * (b - a)) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
      _ = Y t := by rw [mul_assoc, ← Real.exp_add,
          show cY * (b - a) + -cY * (b - a) = 0 by ring, Real.exp_zero, mul_one]
  intro t ht
  exact ⟨hX_lb t ht, hX_ub t ht, hY_lb t ht, hY_ub t ht⟩

private lemma exists_predForcedSol_Icc {M C E A p a b x₀ y₀ : ℝ} {g : ℝ → ℝ}
    (hM : 0 < M) (hC : 0 < C) (hE : 0 < E) (hA : 0 < A)
    (hab : a < b) (hg_cont : ContinuousOn g (Icc a b))
    (hg_nonneg : ∀ t ∈ Icc a b, 0 ≤ g t) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) :
    ∃ X Y : ℝ → ℝ, X a = x₀ ∧ Y a = y₀ ∧ IsPredForcedSol M C E A p g a b X Y := by
  obtain ⟨G0, hG0⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  set G := max G0 1
  have hG : 0 < G := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hg_le : ∀ t ∈ Icc a b, g t ≤ G := fun t ht ↦
    ((le_abs_self (g t)).trans (Real.norm_eq_abs _ ▸ hG0 t ht)).trans (le_max_left _ _)
  set MX := max x₀ 1
  set MY := y₀ + G * (b - a)
  set cX := MX + M * MY / C
  set cY := (E / A) * MY
  set mX := x₀ * Real.exp (-cX * (b - a))
  set mY := y₀ * Real.exp (-cY * (b - a))
  have hmX : 0 < mX := mul_pos hx₀ (Real.exp_pos _)
  have hmY : 0 < mY := mul_pos hy₀ (Real.exp_pos _)
  set δ := min mX mY / 2
  have hδ : 0 < δ := half_pos (lt_min hmX hmY)
  set Mtop := max MX MY + δ
  set Bbox : Set (ℝ × ℝ) := Icc δ Mtop ×ˢ Icc (-Mtop) Mtop
  let v₀ : ℝ × ℝ → ℝ × ℝ := fun z ↦ (preyRhs 1 1 M C p z.1 z.2, -(E / (z.1 + A) * z.2 ^ 2))
  have hv₀_cd : ∀ z ∈ Bbox, ContDiffAt ℝ 1 v₀ z := fun z hz ↦ by
    have hz1 : 0 < z.1 := lt_of_lt_of_le hδ hz.1.1
    have h1 : ContDiffAt ℝ 1 (fun w : ℝ × ℝ ↦ w.1) z := contDiff_fst.contDiffAt
    have h2 : ContDiffAt ℝ 1 (fun w : ℝ × ℝ ↦ w.2) z := contDiff_snd.contDiffAt
    refine ContDiffAt.prodMk ?_ ?_
    · simp only [preyRhs_def]
      exact ((contDiffAt_const.mul h1).mul (contDiffAt_const.sub (h1.div_const 1))).sub
        (contDiffAt_predation hC hz1)
    · exact ((contDiffAt_const.div (h1.add contDiffAt_const) (add_pos hz1 hA).ne').mul
        (h2.pow 2)).neg
  obtain ⟨Klip, hKlip, hlip₀⟩ := exists_lipschitz_on_box hv₀_cd
  have hv₀_cont : ContinuousOn v₀ Bbox := fun z hz ↦
    ((hv₀_cd z hz).differentiableAt one_ne_zero).continuousAt.continuousWithinAt
  obtain ⟨L0, hL0⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hv₀_cont
  set L := max L0 0 + G
  have hL : 0 < L := by have : 0 ≤ max L0 0 := le_max_right _ _; linarith
  have hdiff_eq : ∀ t z₁ z₂,
      predForcedField M C E A p g t z₁ - predForcedField M C E A p g t z₂ = v₀ z₁ - v₀ z₂ := by
    intro t z₁ z₂; ext <;> simp [predForcedField, v₀]; ring
  have hnorm_v : ∀ t ∈ Icc a b, ∀ z ∈ Bbox, ‖predForcedField M C E A p g t z‖ ≤ L := by
    intro t ht z hz
    have hsplit : predForcedField M C E A p g t z = v₀ z + (0, g t) := by
      ext <;> simp [predForcedField, v₀, sub_eq_add_neg, add_comm]
    rw [hsplit]
    have hgt_norm : ‖((0 : ℝ), g t)‖ ≤ G := by
      rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), Real.norm_eq_abs,
        abs_of_nonneg (hg_nonneg t ht)]
      exact hg_le t ht
    exact (norm_add_le _ _).trans (add_le_add ((hL0 z hz).trans (le_max_left L0 0)) hgt_norm)
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) * L / δ)
  have hN_pos : 0 < N := by
    by_contra! h0
    have hN0 : N = 0 := Nat.eq_zero_of_le_zero h0
    rw [hN0, Nat.cast_zero] at hN
    have : 0 < (b - a) * L / δ := div_pos (mul_pos (sub_pos.mpr hab) hL) hδ
    linarith
  set h := (b - a) / (N : ℝ)
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hN_pos)
  have hLh_le : L * h ≤ δ := by
    have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    rw [div_lt_iff₀ hδ] at hN
    calc L * h = (b - a) * L / (N : ℝ) := by dsimp [h]; ring
      _ ≤ δ := (div_le_iff₀ hN_real).mpr (by linarith)
  have hstep : ∀ k : ℕ, k ≤ N →
      ∃ X Y : ℝ → ℝ, X a = x₀ ∧ Y a = y₀ ∧
        IsPredForcedSol M C E A p g a (a + (k : ℝ) * h) X Y := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ ↦ x₀, fun _ ↦ y₀, rfl, rfl, ?_, ?_⟩
      · simp only [Nat.cast_zero, zero_mul, add_zero, Icc_self, mem_singleton_iff]
        rintro _ rfl; exact ⟨hx₀, hy₀⟩
      · simp only [Nat.cast_zero, zero_mul, add_zero, Icc_self, mem_singleton_iff]
        rintro _ rfl
        exact ⟨hasDerivWithinAt_singleton_aux _ _ _, hasDerivWithinAt_singleton_aux _ _ _⟩
    | succ k ih =>
      intro hkN
      obtain ⟨X, Y, hXa, hYa, hsol_k⟩ := ih (Nat.le_of_succ_le hkN)
      set tk := a + (k : ℝ) * h
      set tk1 := a + ((k + 1 : ℕ) : ℝ) * h
      have htk_ge : a ≤ tk := by dsimp [tk]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have htk1_eq : tk1 = tk + h := by dsimp [tk, tk1]; push_cast; ring
      have htk_le_tk1 : tk ≤ tk1 := by linarith
      have htk1_le_b : tk1 ≤ b := by
        have h1 : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hkN
        have h2 : ((k + 1 : ℕ) : ℝ) * h ≤ (N : ℝ) * h := mul_le_mul_of_nonneg_right h1 hh_pos.le
        have hNh : (N : ℝ) * h = b - a := mul_div_cancel₀ _ (Nat.cast_pos.mpr hN_pos).ne'
        dsimp [tk1]; linarith
      have hbnd := predForcedSol_apriori_bounds hM hC hE hA htk_ge (htk_le_tk1.trans htk1_le_b)
        hG hg_nonneg hg_le hXa hYa hx₀ hy₀ hsol_k tk ⟨htk_ge, le_rfl⟩
      set zk : ℝ × ℝ := (X tk, Y tk)
      have hball_sub : closedBall zk δ ⊆ Bbox := by
        intro z hz
        rw [mem_closedBall, dist_eq_norm] at hz
        have h1 : |z.1 - X tk| ≤ δ := Real.norm_eq_abs _ ▸ (norm_fst_le _).trans hz
        have h2 : |z.2 - Y tk| ≤ δ := Real.norm_eq_abs _ ▸ (norm_snd_le _).trans hz
        have hδX : δ ≤ mX / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
        have hδY : δ ≤ mY / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
        refine ⟨⟨by linarith [(abs_le.mp h1).1, hbnd.1],
            by linarith [(abs_le.mp h1).2, hbnd.2.1, le_max_left MX MY]⟩,
          ⟨by linarith [(abs_le.mp h2).1, hbnd.2.2.1, le_max_right MX MY],
            by linarith [(abs_le.mp h2).2, hbnd.2.2.2, le_max_right MX MY]⟩⟩
      let tkIcc : Icc tk tk1 := ⟨tk, left_mem_Icc.mpr htk_le_tk1⟩
      have hsub_ab : Icc tk tk1 ⊆ Icc a b := fun s hs ↦ ⟨htk_ge.trans hs.1, hs.2.trans htk1_le_b⟩
      let δNN : NNReal := ⟨δ, hδ.le⟩
      let LNN : NNReal := ⟨L, hL.le⟩
      let KlipNN : NNReal := ⟨Klip, hKlip⟩
      have hPL : IsPicardLindelof (predForcedField M C E A p g) tkIcc zk
          δNN 0 LNN KlipNN :=
        { lipschitzOnWith := fun t _ ↦ lipschitzOnWith_iff_norm_sub_le.mpr fun z₁ hz₁ z₂ hz₂ ↦ by
            rw [hdiff_eq]
            exact hlip₀ z₁ (hball_sub hz₁) z₂ (hball_sub hz₂)
          continuousOn := fun z _ ↦ continuousOn_const.prodMk
            ((hg_cont.mono hsub_ab).sub continuousOn_const)
          norm_le := fun t ht z hz ↦ hnorm_v t (hsub_ab ht) z (hball_sub hz)
          mul_max_le := by
            change (LNN : ℝ) * max (tk1 - (tkIcc : ℝ)) ((tkIcc : ℝ) - tk) ≤ (δNN : ℝ) - 0
            have hmax : max (tk1 - (tkIcc : ℝ)) ((tkIcc : ℝ) - tk) = h := by
              change max (tk1 - tk) (tk - tk) = h
              rw [sub_self, show tk1 - tk = h by linarith, max_eq_left hh_pos.le]
            rw [hmax, sub_zero]
            exact hLh_le }
      obtain ⟨α, hα⟩ :=
        ODE.FunSpace.exists_isFixedPt_next hPL (mem_closedBall_self (le_rfl : (0 : ℝ) ≤ 0))
      have hα0 : α.compProj tk = zk := by
        change α.compProj (tkIcc : ℝ) = zk
        rw [ODE.FunSpace.compProj_val, ← hα, ODE.FunSpace.next_apply₀]
      have hα_deriv : ∀ t ∈ Icc tk tk1,
          HasDerivWithinAt α.compProj (predForcedField M C E A p g t (α.compProj t))
            (Icc tk tk1) t := fun t ht ↦ by
        apply ODE.hasDerivWithinAt_picard_Icc tkIcc.2 hPL.continuousOn_uncurry
          α.continuous_compProj.continuousOn
          (fun _ _ ↦ α.compProj_mem_closedBall hPL.mul_max_le) zk ht |>.congr_of_mem _ ht
        intro t' ht'
        nth_rw 1 [← hα]
        rw [ODE.FunSpace.compProj_of_mem ht', ODE.FunSpace.next_apply]
      let X_step : ℝ → ℝ := fun t ↦ (α.compProj t).1
      let Y_step : ℝ → ℝ := fun t ↦ (α.compProj t).2
      have hstep_pos : ∀ t ∈ Icc tk tk1, 0 < X_step t ∧ 0 < Y_step t := fun t _ ↦ by
        have hball := α.compProj_mem_closedBall hPL.mul_max_le (t := t)
        rw [mem_closedBall, dist_eq_norm] at hball
        have h1 : |X_step t - X tk| ≤ δ := Real.norm_eq_abs _ ▸ (norm_fst_le _).trans hball
        have h2 : |Y_step t - Y tk| ≤ δ := Real.norm_eq_abs _ ▸ (norm_snd_le _).trans hball
        have hδX : δ < mX := lt_of_le_of_lt
          (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)) (half_lt_self hmX)
        have hδY : δ < mY := lt_of_le_of_lt
          (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)) (half_lt_self hmY)
        exact ⟨by linarith [(abs_le.mp h1).1, hbnd.1], by linarith [(abs_le.mp h2).1, hbnd.2.2.1]⟩
      let X' : ℝ → ℝ := fun t ↦ if t ≤ tk then X t else X_step t
      let Y' : ℝ → ℝ := fun t ↦ if t ≤ tk then Y t else Y_step t
      have hX_eq : X tk = X_step tk := (congrArg Prod.fst hα0).symm
      have hY_eq : Y tk = Y_step tk := (congrArg Prod.snd hα0).symm
      refine ⟨X', Y', by simp [X', htk_ge, hXa], by simp [Y', htk_ge, hYa], fun t ht ↦ ?_,
        fun t ht ↦ ?_⟩
      · by_cases hle : t ≤ tk
        · simp only [X', Y', hle, ↓reduceIte]; exact hsol_k.1 t ⟨ht.1, hle⟩
        · simp only [X', Y', hle, ↓reduceIte]; exact hstep_pos t ⟨(not_le.mp hle).le, ht.2⟩
      · have hd1 : ∀ s ∈ Icc a tk,
            HasDerivWithinAt X (preyRhs 1 1 M C p (X' s) (Y' s)) (Icc a tk) s ∧
            HasDerivWithinAt Y (g s - E / (X' s + A) * Y' s ^ 2) (Icc a tk) s := fun s hs ↦ by
          simpa [X', Y', hs.2] using hsol_k.2 s hs
        have hd2 : ∀ s ∈ Icc tk tk1,
            HasDerivWithinAt X_step (preyRhs 1 1 M C p (X' s) (Y' s)) (Icc tk tk1) s ∧
            HasDerivWithinAt Y_step (g s - E / (X' s + A) * Y' s ^ 2) (Icc tk tk1) s :=
              fun s hs ↦ by
          have hXs : X' s = X_step s := by
            by_cases hle : s ≤ tk
            · rw [show s = tk from le_antisymm hle hs.1]; simp [X', hX_eq]
            · simp [X', hle]
          have hYs : Y' s = Y_step s := by
            by_cases hle : s ≤ tk
            · rw [show s = tk from le_antisymm hle hs.1]; simp [Y', hY_eq]
            · simp [Y', hle]
          rw [hXs, hYs]
          exact ⟨(hα_deriv s hs).fst, (hα_deriv s hs).snd⟩
        exact ⟨hasDerivWithinAt_piecewise_Icc htk_ge htk_le_tk1 hX_eq
            (fun s hs ↦ (hd1 s hs).1) (fun s hs ↦ (hd2 s hs).1) t ht,
          hasDerivWithinAt_piecewise_Icc htk_ge htk_le_tk1 hY_eq
            (fun s hs ↦ (hd1 s hs).2) (fun s hs ↦ (hd2 s hs).2) t ht⟩
  obtain ⟨X, Y, hXa, hYa, hsol⟩ := hstep N le_rfl
  have hNb : a + (N : ℝ) * h = b := by
    have : (N : ℝ) * h = b - a := mul_div_cancel₀ _ (Nat.cast_pos.mpr hN_pos).ne'
    linarith
  rw [hNb] at hsol
  exact ⟨X, Y, hXa, hYa, hsol⟩

/-- Global existence of a positive classical solution for the predator-delayed system
`\eqref{delay_model1}` (`Theorem 6`) via the Method of Steps: for any positive parameters and
continuous positive initial history `(φ₁, φ₂)` on `[-τ, 0]`, there exists a global positive
solution on `[0, ∞)` with no finite-time predator blow-up. -/
theorem exists_global_predator_delayed_solution {M C D E A p τ : ℝ} {φ₁ φ₂ : ℝ → ℝ}
    (hM : 0 < M) (hC : 0 < C) (hD : 0 < D) (hE : 0 < E) (hA : 0 < A)
    (hτ : 0 < τ)
    (hφ₁_cont : ContinuousOn φ₁ (Set.Icc (-τ) 0))
    (hφ₂_cont : ContinuousOn φ₂ (Set.Icc (-τ) 0))
    (hφ_pos : ∀ θ ∈ Set.Icc (-τ) 0, 0 < φ₁ θ ∧ 0 < φ₂ θ) :
    ∃ (X Y : ℝ → ℝ),
      (∀ θ ∈ Set.Icc (-τ) 0, X θ = φ₁ θ ∧ Y θ = φ₂ θ) ∧
      (∀ T : ℝ, 0 < T → IsPredatorDelayedSolution M C D E A p τ T X Y) ∧
      (∀ T : ℝ, 0 < T → ¬ BlowsUpAt Y T) := by
  let P (k : ℕ) (pair : (ℝ → ℝ) × (ℝ → ℝ)) : Prop :=
    (∀ θ ∈ Icc (-τ) 0, pair.1 θ = φ₁ θ ∧ pair.2 θ = φ₂ θ) ∧
    ContinuousOn pair.2 (Icc (-τ) ((k : ℝ) * τ)) ∧
    (∀ t ∈ Icc 0 ((k : ℝ) * τ), 0 < pair.1 t ∧ 0 < pair.2 t) ∧
    (∀ t ∈ Icc 0 ((k : ℝ) * τ),
      HasDerivWithinAt pair.1 (preyRhs 1 1 M C p (pair.1 t) (pair.2 t))
        (Icc 0 ((k : ℝ) * τ)) t ∧
      HasDerivWithinAt pair.2 (D * pair.2 (t - τ) ^ 2 - E / (pair.1 t + A) * pair.2 t ^ 2)
        (Icc 0 ((k : ℝ) * τ)) t)
  have hP0 : P 0 (φ₁, φ₂) := by
    refine ⟨fun _ _ ↦ ⟨rfl, rfl⟩, by simpa using hφ₂_cont, ?_, ?_⟩
    · simp only [Nat.cast_zero, zero_mul, Icc_self, mem_singleton_iff]
      rintro _ rfl; exact hφ_pos 0 ⟨by linarith, le_rfl⟩
    · simp only [Nat.cast_zero, zero_mul, Icc_self, mem_singleton_iff]
      rintro _ rfl
      exact ⟨hasDerivWithinAt_singleton_aux _ _ _, hasDerivWithinAt_singleton_aux _ _ _⟩
  have hstep_exists : ∀ (k : ℕ) (pair : (ℝ → ℝ) × (ℝ → ℝ)), P k pair →
      ∃ next : (ℝ → ℝ) × (ℝ → ℝ), P (k + 1) next ∧
        ∀ t ≤ (k : ℝ) * τ, next.1 t = pair.1 t ∧ next.2 t = pair.2 t := by
    intro k ⟨Xk, Yk⟩ ⟨hhist, hYcont, hpos, hderiv⟩
    set ak := (k : ℝ) * τ
    set bk := ((k + 1 : ℕ) : ℝ) * τ
    have hak_nonneg : 0 ≤ ak := mul_nonneg (Nat.cast_nonneg k) hτ.le
    have hbk_eq : bk = ak + τ := by dsimp [ak, bk]; push_cast; ring
    have hak_lt_bk : ak < bk := by linarith
    let g : ℝ → ℝ := fun t ↦ D * Yk (t - τ) ^ 2
    have hg_cont : ContinuousOn g (Icc ak bk) := by
      have hmaps : MapsTo (fun t ↦ t - τ) (Icc ak bk) (Icc (-τ) ak) := fun t ht ↦
        ⟨by linarith [ht.1, hak_nonneg], by linarith [ht.2, hbk_eq]⟩
      exact continuousOn_const.mul
        ((hYcont.comp (continuous_id.sub continuous_const).continuousOn hmaps).pow 2)
    have hg_nonneg : ∀ t ∈ Icc ak bk, 0 ≤ g t := fun _ _ ↦ mul_nonneg hD.le (sq_nonneg _)
    have hpos_ak := hpos ak ⟨hak_nonneg, le_rfl⟩
    obtain ⟨Xs, Ys, hXs_a, hYs_a, hsol_s⟩ := exists_predForcedSol_Icc hM hC hE hA
      hak_lt_bk hg_cont hg_nonneg hpos_ak.1 hpos_ak.2
    let Xn : ℝ → ℝ := fun t ↦ if t ≤ ak then Xk t else Xs t
    let Yn : ℝ → ℝ := fun t ↦ if t ≤ ak then Yk t else Ys t
    have hagree : ∀ t ≤ ak, Xn t = Xk t ∧ Yn t = Yk t := fun t ht ↦ by simp [Xn, Yn, ht]
    have hhist_n : ∀ θ ∈ Icc (-τ) 0, Xn θ = φ₁ θ ∧ Yn θ = φ₂ θ := fun θ hθ ↦ by
      have h := hagree θ (hθ.2.trans hak_nonneg)
      rw [h.1, h.2]; exact hhist θ hθ
    have hpos_n : ∀ t ∈ Icc 0 bk, 0 < Xn t ∧ 0 < Yn t := fun t ht ↦ by
      by_cases hle : t ≤ ak
      · simp only [Xn, Yn, hle, ↓reduceIte]; exact hpos t ⟨ht.1, hle⟩
      · simp only [Xn, Yn, hle, ↓reduceIte]; exact hsol_s.1 t ⟨(not_le.mp hle).le, ht.2⟩
    have hderiv_n : ∀ t ∈ Icc 0 bk,
        HasDerivWithinAt Xn (preyRhs 1 1 M C p (Xn t) (Yn t)) (Icc 0 bk) t ∧
        HasDerivWithinAt Yn (D * Yn (t - τ) ^ 2 - E / (Xn t + A) * Yn t ^ 2) (Icc 0 bk) t := by
      have hdel_eq : ∀ s ∈ Icc 0 bk, Yn (s - τ) = Yk (s - τ) := fun s hs ↦
        (hagree (s - τ) (by linarith [hs.2, hbk_eq])).2
      have hd1 : ∀ s ∈ Icc 0 ak,
          HasDerivWithinAt Xk (preyRhs 1 1 M C p (Xn s) (Yn s)) (Icc 0 ak) s ∧
          HasDerivWithinAt Yk (D * Yn (s - τ) ^ 2 - E / (Xn s + A) * Yn s ^ 2) (Icc 0 ak) s := by
        intro s hs
        rw [hdel_eq s ⟨hs.1, hs.2.trans hak_lt_bk.le⟩]
        simpa [Xn, Yn, hs.2] using hderiv s hs
      have hd2 : ∀ s ∈ Icc ak bk,
          HasDerivWithinAt Xs (preyRhs 1 1 M C p (Xn s) (Yn s)) (Icc ak bk) s ∧
          HasDerivWithinAt Ys (D * Yn (s - τ) ^ 2 - E / (Xn s + A) * Yn s ^ 2) (Icc ak bk) s := by
        intro s hs
        rw [hdel_eq s ⟨hak_nonneg.trans hs.1, hs.2⟩]
        have hXs : Xn s = Xs s := by
          by_cases hle : s ≤ ak
          · rw [show s = ak from le_antisymm hle hs.1]; simp [Xn, hXs_a]
          · simp [Xn, hle]
        have hYs : Yn s = Ys s := by
          by_cases hle : s ≤ ak
          · rw [show s = ak from le_antisymm hle hs.1]; simp [Yn, hYs_a]
          · simp [Yn, hle]
        rw [hXs, hYs]; exact hsol_s.2 s hs
      intro t ht
      exact ⟨hasDerivWithinAt_piecewise_Icc hak_nonneg hak_lt_bk.le hXs_a.symm
          (fun s hs ↦ (hd1 s hs).1) (fun s hs ↦ (hd2 s hs).1) t ht,
        hasDerivWithinAt_piecewise_Icc hak_nonneg hak_lt_bk.le hYs_a.symm
          (fun s hs ↦ (hd1 s hs).2) (fun s hs ↦ (hd2 s hs).2) t ht⟩
    have hYcont_n : ContinuousOn Yn (Icc (-τ) bk) := by
      have h1 : ContinuousOn Yn (Icc (-τ) ak) :=
        hYcont.congr fun t ht ↦ (hagree t ht.2).2
      have h2 : ContinuousOn Yn (Icc 0 bk) := fun t ht ↦ (hderiv_n t ht).2.continuousWithinAt
      have hcl : Icc (-τ) ak ∪ Icc 0 bk = Icc (-τ) bk := by
        ext s; simp only [mem_union, mem_Icc]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨h1, h2.trans hak_lt_bk.le⟩
          · exact ⟨by linarith, h2⟩
        · rintro ⟨h1, h2⟩
          by_cases hs : s ≤ ak
          · exact Or.inl ⟨h1, hs⟩
          · exact Or.inr ⟨by linarith, h2⟩
      rw [← hcl]
      exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
    exact ⟨(Xn, Yn), ⟨hhist_n, hYcont_n, hpos_n, hderiv_n⟩, hagree⟩
  let seq : (k : ℕ) → {pair : (ℝ → ℝ) × (ℝ → ℝ) // P k pair} :=
    Nat.rec (motive := fun k ↦ {pair : (ℝ → ℝ) × (ℝ → ℝ) // P k pair})
      ⟨(φ₁, φ₂), hP0⟩ fun k prev ↦
        ⟨Classical.choose (hstep_exists k prev.1 prev.2),
          (Classical.choose_spec (hstep_exists k prev.1 prev.2)).1⟩
  have hseq_step : ∀ (k : ℕ) (t : ℝ), t ≤ (k : ℝ) * τ →
      (seq (k + 1)).1.1 t = (seq k).1.1 t ∧ (seq (k + 1)).1.2 t = (seq k).1.2 t :=
    fun k t ht ↦ (Classical.choose_spec (hstep_exists k (seq k).1 (seq k).2)).2 t ht
  have hseq_agree : ∀ {m n : ℕ}, m ≤ n → ∀ t ≤ (m : ℝ) * τ,
      (seq n).1.1 t = (seq m).1.1 t ∧ (seq n).1.2 t = (seq m).1.2 t := by
    intro m n hmn
    induction hmn with
    | refl => intro _ _; exact ⟨rfl, rfl⟩
    | @step k hmk ih =>
      intro t ht
      have hkt : t ≤ (k : ℝ) * τ :=
        ht.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmk) hτ.le)
      exact ⟨(hseq_step k t hkt).1.trans (ih t ht).1, (hseq_step k t hkt).2.trans (ih t ht).2⟩
  let idx : ℝ → ℕ := fun t ↦ Nat.ceil (max t 0 / τ)
  let X : ℝ → ℝ := fun t ↦ (seq (idx t)).1.1 t
  let Y : ℝ → ℝ := fun t ↦ (seq (idx t)).1.2 t
  have hglobal_agree : ∀ (N : ℕ) (t : ℝ), t ≤ (N : ℝ) * τ →
      X t = (seq N).1.1 t ∧ Y t = (seq N).1.2 t := by
    intro N t ht
    have hidx_le : t ≤ ((idx t : ℕ) : ℝ) * τ := by
      have h1 : max t 0 / τ ≤ ((idx t : ℕ) : ℝ) := Nat.le_ceil _
      rw [div_le_iff₀ hτ] at h1
      exact (le_max_left t 0).trans h1
    rcases le_total (idx t) N with hle | hle
    · exact ⟨(hseq_agree hle t hidx_le).1.symm, (hseq_agree hle t hidx_le).2.symm⟩
    · exact hseq_agree hle t ht
  have hhist_XY : ∀ θ ∈ Icc (-τ) 0, X θ = φ₁ θ ∧ Y θ = φ₂ θ := fun θ hθ ↦ by
    have h := hglobal_agree 0 θ (by simpa using hθ.2)
    rw [h.1, h.2]; exact (seq 0).2.1 θ hθ
  have hsol_all : ∀ T : ℝ, 0 < T → IsPredatorDelayedSolution M C D E A p τ T X Y := by
    intro T hT
    obtain ⟨N, hN⟩ := exists_nat_gt (T / τ)
    have hTN : T ≤ (N : ℝ) * τ := ((div_lt_iff₀ hτ).mp hN).le
    have hsub : Ico 0 T ⊆ Icc 0 ((N : ℝ) * τ) := fun s hs ↦ ⟨hs.1, hs.2.le.trans hTN⟩
    refine ⟨hφ₁_cont.congr (fun θ hθ ↦ (hhist_XY θ hθ).1),
      hφ₂_cont.congr (fun θ hθ ↦ (hhist_XY θ hθ).2),
      fun θ hθ ↦ by rw [(hhist_XY θ hθ).1, (hhist_XY θ hθ).2]; exact hφ_pos θ hθ,
      fun t ht ↦ by
        have h := hglobal_agree N t (ht.2.le.trans hTN)
        rw [h.1, h.2]; exact (seq N).2.2.2.1 t (hsub ht),
      fun t ht ↦ ?_⟩
    have hN_spec := (seq N).2.2.2.2 t (hsub ht)
    have hXt := (hglobal_agree N t (ht.2.le.trans hTN)).1
    have hYt := (hglobal_agree N t (ht.2.le.trans hTN)).2
    have hYdel := (hglobal_agree N (t - τ) (by linarith [ht.2, hTN])).2
    rw [hXt, hYt, hYdel]
    exact ⟨(hN_spec.1.mono hsub).congr_of_mem
        (fun s hs ↦ (hglobal_agree N s (hs.2.le.trans hTN)).1) ht,
      (hN_spec.2.mono hsub).congr_of_mem
        (fun s hs ↦ (hglobal_agree N s (hs.2.le.trans hTN)).2) ht⟩
  exact ⟨X, Y, hhist_XY, hsol_all, fun T hT ↦
    predator_delayed_no_finite_time_blowup hD hE hA hτ hT (hsol_all T hT)⟩

/-- Unconditional counterexample to uniform boundedness on `[0, ∞)` for the supercritical
predator-delayed system (`M = C = E = A = τ = 1`, `D = p = 2`, unit constant history): there exists
a global positive solution whose predator population grows at least exponentially along integer
times (`Y n ≥ (9 / 8) ^ n`), diverges to `+∞`, and is unbounded on `[0, ∞)`. -/
theorem exists_predator_delayed_unbounded_counterexample :
    ∃ (X Y : ℝ → ℝ),
      (∀ θ ∈ Set.Icc (-1 : ℝ) 0, X θ = 1 ∧ Y θ = 1) ∧
      (∀ T : ℝ, 0 < T → IsPredatorDelayedSolution 1 1 2 1 1 2 1 T X Y) ∧
      (∀ n : ℕ, (9 / 8 : ℝ) ^ n ≤ Y (n : ℝ)) ∧
      Tendsto (fun n : ℕ ↦ Y (n : ℝ)) atTop atTop ∧
      ¬ BddAbove (Y '' Set.Ici 0) := by
  obtain ⟨X, Y, hhist, hglob, _⟩ := exists_global_predator_delayed_solution
    (M := 1) (C := 1) (D := 2) (E := 1) (A := 1) (p := 2) (τ := 1)
    (φ₁ := fun _ ↦ 1) (φ₂ := fun _ ↦ 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) continuousOn_const continuousOn_const (fun _ _ ↦ ⟨by norm_num, by norm_num⟩)
  obtain ⟨hexp, htend, hunbdd⟩ := predator_delayed_unbounded_as_tendsto_atTop hhist hglob
  exact ⟨X, Y, hhist, hglob, hexp, htend, hunbdd⟩

end

end Papers.arxiv_2306_13666
