module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan V. Fyodorov, "On the density of complex
   eigenvalues of Wigner reaction matrix in a disordered or chaotic system with absorption",
   arXiv:2308.05682 (v1), https://arxiv.org/abs/2308.05682. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_05682.Defs
import Papers.arxiv_2308_05682.SigmaModel
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Two-Dimensional Cartan-Coordinate Integration by Parts

Punctured and global two-dimensional integration by parts for functions of the Cartan variable
$x_\gamma(u, v) = (u^2 + v^2 + \gamma^2)/(2\gamma v)$ on $\mathbb{R} \times (0, \infty)$ against
compactly supported smooth test functions $\psi(u)\chi(v)$ avoiding the boundary singularity
$(0, \gamma)$ in Section 2.2 of Yan V. Fyodorov (`arXiv:2308.05682v1`).

## Main declarations

- `integral_planarLaplacian_cartanVar_ibp`: transfers
  $\psi(u)\chi''(v) + \psi''(u)\chi(v)$ onto the two-dimensional Laplacian
  $\Delta_{u,v} \Phi(x_\gamma(u, v))$ over $\mathbb{R} \times (0, \infty)$ whenever
  $\Phi \in C^2((1, \infty))$, $\psi \in C_c^2(\mathbb{R})$, $\chi \in C_c^2((0, \infty))$,
  and $(0, \gamma) \notin \mathrm{supp}\,\psi \times \mathrm{supp}\,\chi$.

## Source correspondence

- `K-eigenvalues.tex` (`arXiv:2308.05682v1`):
  Section 2.2 (lines 283–310, Eqs. `\ref{slitphiB}` and `\ref{denKcontA}`).
-/

namespace Papers.arxiv_2308_05682

public section

open scoped Interval

private lemma integral_Icc_mul_deriv_deriv_eq {a b : ℝ} (hab : a ≤ b) {U : Set ℝ}
    (hU : IsOpen U) (hsub : Set.Icc a b ⊆ U) {φ g : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 φ U) (hg : ContDiff ℝ 2 g)
    (hga : g =ᶠ[nhds a] 0) (hgb : g =ᶠ[nhds b] 0) :
    (∫ t in a..b, φ t * deriv (deriv g) t) = ∫ t in a..b, deriv (deriv φ) t * g t := by
  have hga0 : g a = 0 := hga.eq_of_nhds
  have hgb0 : g b = 0 := hgb.eq_of_nhds
  have hdga0 : deriv g a = 0 := by rw [hga.deriv_eq]; simp
  have hdgb0 : deriv g b = 0 := by rw [hgb.deriv_eq]; simp
  have hφ1 : ContDiffOn ℝ 1 φ U := hφ.of_le (by norm_num)
  have hφ_d : DifferentiableOn ℝ φ U := hφ1.differentiableOn one_ne_zero
  have hφ'_cd : ContDiffOn ℝ 1 (deriv φ) U :=
    (hφ.derivWithin hU.uniqueDiffOn (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).congr
      fun t ht ↦ (derivWithin_of_isOpen hU ht).symm
  have hφ'_d : DifferentiableOn ℝ (deriv φ) U := hφ'_cd.differentiableOn one_ne_zero
  have hφ''_cont : ContinuousOn (deriv (deriv φ)) U :=
    ((hφ'_cd.derivWithin hU.uniqueDiffOn (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).congr
      fun t ht ↦ (derivWithin_of_isOpen hU ht).symm).continuousOn
  have hg1 : ContDiff ℝ 1 (deriv g) := ((contDiff_succ_iff_deriv (n := (1 : ℕ))).mp hg).2.2
  have hg''_cont : Continuous (deriv (deriv g)) := hg1.continuous_deriv le_rfl
  have hsub' : Set.uIcc a b ⊆ U := by rwa [Set.uIcc_of_le hab]
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun t ht ↦ (hφ_d.differentiableAt (hU.mem_nhds (hsub' ht))).hasDerivAt)
    (fun t _ ↦ (hg1.differentiable one_ne_zero t).hasDerivAt)
    ((hφ'_cd.continuousOn.mono hsub').intervalIntegrable)
    (hg''_cont.intervalIntegrable a b)
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun t ht ↦ (hφ'_d.differentiableAt (hU.mem_nhds (hsub' ht))).hasDerivAt)
    (fun t _ ↦ (hg.differentiable (by norm_num) t).hasDerivAt)
    ((hφ''_cont.mono hsub').intervalIntegrable)
    (hg1.continuous.intervalIntegrable a b)
  rw [hibp1, hdgb0, hdga0, mul_zero, mul_zero, sub_self, zero_sub,
    hibp2, hgb0, hga0, mul_zero, mul_zero, sub_self, zero_sub, neg_neg]

private lemma exists_Ioo_bounds_of_compact_tsupport {g : ℝ → ℝ} (hg : HasCompactSupport g)
    {c₀ : ℝ} (hc₀ : tsupport g ⊆ Set.Ioi c₀) :
    ∃ a b : ℝ, c₀ < a ∧ a < b ∧ tsupport g ⊆ Set.Ioo a b := by
  by_cases hne : (tsupport g).Nonempty
  · obtain ⟨xmin, hxmin_mem, hxmin_le⟩ := hg.isCompact.exists_isMinOn hne continuousOn_id
    obtain ⟨xmax, hxmax_mem, hxmax_ge⟩ := hg.isCompact.exists_isMaxOn hne continuousOn_id
    have hc_lt : c₀ < xmin := hc₀ hxmin_mem
    have hle : xmin ≤ xmax := hxmin_le hxmax_mem
    refine ⟨(c₀ + xmin) / 2, xmax + 1, by linarith, by linarith, fun t ht ↦ ?_⟩
    have h1 : xmin ≤ t := hxmin_le ht
    have h2 : t ≤ xmax := hxmax_ge ht
    exact ⟨by linarith, by linarith⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨c₀ + 1, c₀ + 2, by linarith, by linarith, fun t ht ↦ by simp [hne] at ht⟩

private lemma exists_Ioo_bounds_real {g : ℝ → ℝ} (hg : HasCompactSupport g) :
    ∃ a b : ℝ, a < b ∧ tsupport g ⊆ Set.Ioo a b := by
  obtain ⟨R, hR⟩ := hg.isCompact.isBounded.subset_closedBall 0
  refine ⟨-(max R 0 + 1), max R 0 + 1, by linarith [le_max_right R 0], fun t ht ↦ ?_⟩
  have hd := Metric.mem_closedBall.mp (hR ht)
  rw [Real.dist_eq, sub_zero, abs_le] at hd
  exact ⟨by linarith [le_max_left R 0], by linarith [le_max_left R 0]⟩

private lemma integral_Icc_punctured_mul_deriv_deriv_eq {a b p₀ : ℝ} (hp₀_a : a < p₀)
    (hp₀_b : p₀ < b) {U : Set ℝ} (hU : IsOpen U) (hsub : Set.Icc a b \ {p₀} ⊆ U)
    {φ g : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ U) (hg : ContDiff ℝ 2 g)
    (hga : g =ᶠ[nhds a] 0) (hgb : g =ᶠ[nhds b] 0) (hp₀ : p₀ ∉ tsupport g) :
    (∫ t in a..b, φ t * deriv (deriv g) t) = ∫ t in a..b, deriv (deriv φ) t * g t := by
  have hopen_compl : IsOpen (tsupport g)ᶜ := isClosed_closure.isOpen_compl
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hopen_compl p₀ hp₀
  set δ' : ℝ := min (min (p₀ - a) (b - p₀)) δ / 2
  have hδ'_pos : 0 < δ' := by
    have h1 : 0 < min (p₀ - a) (b - p₀) := lt_min (by linarith) (by linarith)
    have h2 : 0 < min (min (p₀ - a) (b - p₀)) δ := lt_min h1 hδ_pos
    dsimp [δ']; linarith
  have ha_lt : a < p₀ - δ' := by
    have h1 : δ' ≤ (p₀ - a) / 2 :=
      div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) zero_le_two
    linarith
  have hb_gt : p₀ + δ' < b := by
    have h1 : δ' ≤ (b - p₀) / 2 :=
      div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) zero_le_two
    linarith
  have hδ'_lt : δ' < δ := by
    have h1 : δ' ≤ δ / 2 := div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
    linarith
  have hmid_zero : ∀ t ∈ Set.Icc (p₀ - δ') (p₀ + δ'), t ∉ tsupport g := fun t ht hmem ↦ by
    have hd : dist t p₀ < δ := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]
    exact hδ_ball hd hmem
  have hg_nhds : ∀ x ∉ tsupport g, g =ᶠ[nhds x] 0 := fun x hx ↦
    Filter.eventually_of_mem (hopen_compl.mem_nhds hx) fun y hy ↦
      image_eq_zero_of_notMem_tsupport hy
  have hmid_l : g =ᶠ[nhds (p₀ - δ')] 0 := hg_nhds _ (hmid_zero _ ⟨le_rfl, by linarith⟩)
  have hmid_r : g =ᶠ[nhds (p₀ + δ')] 0 := hg_nhds _ (hmid_zero _ ⟨by linarith, le_rfl⟩)
  have hsub_L : Set.Icc a (p₀ - δ') ⊆ U := fun t ht ↦
    hsub ⟨⟨ht.1, ht.2.trans (by linarith)⟩, ne_of_lt (ht.2.trans_lt (by linarith))⟩
  have hsub_R : Set.Icc (p₀ + δ') b ⊆ U := fun t ht ↦
    hsub ⟨⟨(by linarith : a ≤ p₀ + δ').trans ht.1, ht.2⟩,
      ne_of_gt ((by linarith : p₀ < p₀ + δ').trans_le ht.1)⟩
  have hibp_L := integral_Icc_mul_deriv_deriv_eq ha_lt.le hU hsub_L hφ hg hga hmid_l
  have hibp_R := integral_Icc_mul_deriv_deriv_eq hb_gt.le hU hsub_R hφ hg hmid_r hgb
  have hφ_cont : ContinuousOn φ U := hφ.continuousOn
  have hφ'_cd : ContDiffOn ℝ 1 (deriv φ) U :=
    (hφ.derivWithin hU.uniqueDiffOn (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).congr
      fun t ht ↦ (derivWithin_of_isOpen hU ht).symm
  have hφ''_cont : ContinuousOn (deriv (deriv φ)) U :=
    ((hφ'_cd.derivWithin hU.uniqueDiffOn (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).congr
      fun t ht ↦ (derivWithin_of_isOpen hU ht).symm).continuousOn
  have hg1 : ContDiff ℝ 1 (deriv g) := ((contDiff_succ_iff_deriv (n := (1 : ℕ))).mp hg).2.2
  have hg''_cont : Continuous (deriv (deriv g)) := hg1.continuous_deriv le_rfl
  have htsub_d2 : tsupport (deriv (deriv g)) ⊆ tsupport g :=
    fun _ hx ↦ tsupport_deriv_subset (tsupport_deriv_subset hx)
  have hint_L1 : IntervalIntegrable (fun t ↦ φ t * deriv (deriv g) t) MeasureTheory.volume
      a (p₀ - δ') := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ha_lt.le]
    exact (hφ_cont.mono hsub_L).mul hg''_cont.continuousOn |>.integrableOn_Icc
  have hint_R1 : IntervalIntegrable (fun t ↦ φ t * deriv (deriv g) t) MeasureTheory.volume
      (p₀ + δ') b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hb_gt.le]
    exact (hφ_cont.mono hsub_R).mul hg''_cont.continuousOn |>.integrableOn_Icc
  have hint_M1 : IntervalIntegrable (fun t ↦ φ t * deriv (deriv g) t) MeasureTheory.volume
      (p₀ - δ') (p₀ + δ') := by
    have heq0 : Set.EqOn (fun t ↦ φ t * deriv (deriv g) t) (fun _ ↦ 0)
        (Set.uIcc (p₀ - δ') (p₀ + δ')) := fun t ht ↦ by
      rw [Set.uIcc_of_le (by linarith : p₀ - δ' ≤ p₀ + δ')] at ht
      simp [image_eq_zero_of_notMem_tsupport (fun h ↦ hmid_zero t ht (htsub_d2 h))]
    exact (continuousOn_const.congr heq0).intervalIntegrable
  have hint_L2 : IntervalIntegrable (fun t ↦ deriv (deriv φ) t * g t) MeasureTheory.volume
      a (p₀ - δ') := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ha_lt.le]
    exact (hφ''_cont.mono hsub_L).mul hg.continuous.continuousOn |>.integrableOn_Icc
  have hint_R2 : IntervalIntegrable (fun t ↦ deriv (deriv φ) t * g t) MeasureTheory.volume
      (p₀ + δ') b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hb_gt.le]
    exact (hφ''_cont.mono hsub_R).mul hg.continuous.continuousOn |>.integrableOn_Icc
  have hint_M2 : IntervalIntegrable (fun t ↦ deriv (deriv φ) t * g t) MeasureTheory.volume
      (p₀ - δ') (p₀ + δ') := by
    have heq0 : Set.EqOn (fun t ↦ deriv (deriv φ) t * g t) (fun _ ↦ 0)
        (Set.uIcc (p₀ - δ') (p₀ + δ')) := fun t ht ↦ by
      rw [Set.uIcc_of_le (by linarith : p₀ - δ' ≤ p₀ + δ')] at ht
      simp [image_eq_zero_of_notMem_tsupport (hmid_zero t ht)]
    exact (continuousOn_const.congr heq0).intervalIntegrable
  have hM1_zero : ∫ t in (p₀ - δ')..(p₀ + δ'), φ t * deriv (deriv g) t = 0 := by
    refine (intervalIntegral.integral_congr fun t ht ↦ ?_).trans intervalIntegral.integral_zero
    rw [Set.uIcc_of_le (by linarith : p₀ - δ' ≤ p₀ + δ')] at ht
    simp [image_eq_zero_of_notMem_tsupport (fun h ↦ hmid_zero t ht (htsub_d2 h))]
  have hM2_zero : ∫ t in (p₀ - δ')..(p₀ + δ'), deriv (deriv φ) t * g t = 0 := by
    refine (intervalIntegral.integral_congr fun t ht ↦ ?_).trans intervalIntegral.integral_zero
    rw [Set.uIcc_of_le (by linarith : p₀ - δ' ≤ p₀ + δ')] at ht
    simp [image_eq_zero_of_notMem_tsupport (hmid_zero t ht)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint_L1.trans hint_M1) hint_R1,
    ← intervalIntegral.integral_add_adjacent_intervals hint_L1 hint_M1, hM1_zero, add_zero,
    ← intervalIntegral.integral_add_adjacent_intervals (hint_L2.trans hint_M2) hint_R2,
    ← intervalIntegral.integral_add_adjacent_intervals hint_L2 hint_M2, hM2_zero, add_zero,
    hibp_L, hibp_R]

private lemma integral_Ioi_mul_deriv_deriv_eq_of_punctured {p₀ : ℝ}
    (φ g : ℝ → ℝ) (hφ : ContDiffOn ℝ 2 φ (Set.Ioi 0 \ {p₀}))
    (hg : ContDiff ℝ 2 g) (hg_supp : HasCompactSupport g) (hg_pos : tsupport g ⊆ Set.Ioi 0)
    (hp₀ : p₀ ∉ tsupport g) :
    (∫ t in Set.Ioi (0 : ℝ), φ t * deriv (deriv g) t) =
      ∫ t in Set.Ioi (0 : ℝ), deriv (deriv φ) t * g t := by
  obtain ⟨a₀, b₀, ha₀_pos, hab₀, hsupp⟩ := exists_Ioo_bounds_of_compact_tsupport hg_supp hg_pos
  set a : ℝ := if p₀ ≤ 0 then a₀ else min (a₀ / 2) (p₀ / 2)
  set b : ℝ := max b₀ (p₀ + 1)
  have ha_pos : 0 < a := by
    dsimp [a]; split_ifs with h
    · exact ha₀_pos
    · exact lt_min (half_pos ha₀_pos) (half_pos (not_le.mp h))
  have ha_lt_b : a < b := by
    have ha_le : a ≤ a₀ := by
      dsimp [a]; split_ifs
      · exact le_rfl
      · exact (min_le_left _ _).trans (by linarith)
    exact lt_of_lt_of_le (ha_le.trans_lt hab₀) (le_max_left _ _)
  have hsupp_ab : tsupport g ⊆ Set.Ioo a b := fun t ht ↦ by
    have ht0 := hsupp ht
    have ha_le : a ≤ a₀ := by
      dsimp [a]; split_ifs
      · exact le_rfl
      · exact (min_le_left _ _).trans (by linarith)
    exact ⟨lt_of_le_of_lt ha_le ht0.1, lt_of_lt_of_le ht0.2 (le_max_left _ _)⟩
  have hopen_compl : IsOpen (tsupport g)ᶜ := isClosed_closure.isOpen_compl
  have htsub_d2 : tsupport (deriv (deriv g)) ⊆ tsupport g :=
    fun _ hx ↦ tsupport_deriv_subset (tsupport_deriv_subset hx)
  have hga : g =ᶠ[nhds a] 0 :=
    Filter.eventually_of_mem (hopen_compl.mem_nhds fun h ↦ lt_irrefl a (hsupp_ab h).1)
      fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
  have hgb : g =ᶠ[nhds b] 0 :=
    Filter.eventually_of_mem (hopen_compl.mem_nhds fun h ↦ lt_irrefl b (hsupp_ab h).2)
      fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
  have hint_eq : ∀ (k : ℝ → ℝ) (m : ℝ → ℝ), (tsupport m ⊆ Set.Ioo a b) →
      (∫ t in Set.Ioi (0 : ℝ), k t * m t) = ∫ t in a..b, k t * m t := fun k m hm ↦ by
    have hsub : Set.Ioc a b ⊆ Set.Ioi (0 : ℝ) := fun t ht ↦ ha_pos.trans ht.1
    rw [intervalIntegral.integral_of_le ha_lt_b.le,
      ← MeasureTheory.integral_indicator measurableSet_Ioc,
      ← MeasureTheory.integral_indicator measurableSet_Ioi]
    congr 1; ext t
    by_cases htm : t ∈ Set.Ioc a b
    · simp [htm, hsub htm]
    · have hnot : t ∉ tsupport m := fun h ↦ htm ⟨(hm h).1, (hm h).2.le⟩
      simp [htm, image_eq_zero_of_notMem_tsupport hnot]
  rw [hint_eq φ (deriv (deriv g)) (htsub_d2.trans hsupp_ab), hint_eq (deriv (deriv φ)) g hsupp_ab]
  have hU : IsOpen (Set.Ioi (0 : ℝ) \ {p₀}) := isOpen_Ioi.sdiff isClosed_singleton
  by_cases hp0 : p₀ ≤ 0
  · have hsub : Set.Icc a b ⊆ Set.Ioi (0 : ℝ) \ {p₀} := fun t ht ↦
      ⟨ha_pos.trans_le ht.1, fun heq ↦ by linarith [ht.1, Set.mem_singleton_iff.mp heq]⟩
    exact integral_Icc_mul_deriv_deriv_eq ha_lt_b.le hU hsub hφ hg hga hgb
  · have ha_lt_p : a < p₀ := by
      dsimp [a]
      split_ifs
      exact (min_le_right _ _).trans_lt (by linarith)
    have hp_lt_b : p₀ < b := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hsub : Set.Icc a b \ {p₀} ⊆ Set.Ioi (0 : ℝ) \ {p₀} := fun t ht ↦
      ⟨ha_pos.trans_le ht.1.1, ht.2⟩
    exact integral_Icc_punctured_mul_deriv_deriv_eq ha_lt_p hp_lt_b hU hsub hφ hg hga hgb hp₀

private lemma integral_real_mul_deriv_deriv_eq_of_punctured {p₀ : ℝ}
    (φ g : ℝ → ℝ) (hφ : ContDiffOn ℝ 2 φ ({p₀}ᶜ))
    (hg : ContDiff ℝ 2 g) (hg_supp : HasCompactSupport g) (hp₀ : p₀ ∉ tsupport g) :
    (∫ t : ℝ, φ t * deriv (deriv g) t) = ∫ t : ℝ, deriv (deriv φ) t * g t := by
  obtain ⟨a₀, b₀, hab₀, hsupp⟩ := exists_Ioo_bounds_real hg_supp
  set a : ℝ := min a₀ (p₀ - 1)
  set b : ℝ := max b₀ (p₀ + 1)
  have ha_lt_p : a < p₀ := (min_le_right _ _).trans_lt (by linarith)
  have hp_lt_b : p₀ < b := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have ha_lt_b : a < b := ha_lt_p.trans hp_lt_b
  have hsupp_ab : tsupport g ⊆ Set.Ioo a b := fun t ht ↦
    ⟨lt_of_le_of_lt (min_le_left _ _) (hsupp ht).1,
      lt_of_lt_of_le (hsupp ht).2 (le_max_left _ _)⟩
  have hopen_compl : IsOpen (tsupport g)ᶜ := isClosed_closure.isOpen_compl
  have htsub_d2 : tsupport (deriv (deriv g)) ⊆ tsupport g :=
    fun _ hx ↦ tsupport_deriv_subset (tsupport_deriv_subset hx)
  have hga : g =ᶠ[nhds a] 0 :=
    Filter.eventually_of_mem (hopen_compl.mem_nhds fun h ↦ lt_irrefl a (hsupp_ab h).1)
      fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
  have hgb : g =ᶠ[nhds b] 0 :=
    Filter.eventually_of_mem (hopen_compl.mem_nhds fun h ↦ lt_irrefl b (hsupp_ab h).2)
      fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
  have hint_eq : ∀ (k : ℝ → ℝ) (m : ℝ → ℝ), (tsupport m ⊆ Set.Ioo a b) →
      (∫ t : ℝ, k t * m t) = ∫ t in a..b, k t * m t := fun k m hm ↦ by
    rw [intervalIntegral.integral_of_le ha_lt_b.le]
    refine (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_).symm
    have hnot : t ∉ tsupport m := fun h ↦ ht ⟨(hm h).1, (hm h).2.le⟩
    simp [image_eq_zero_of_notMem_tsupport hnot]
  rw [hint_eq φ (deriv (deriv g)) (htsub_d2.trans hsupp_ab), hint_eq (deriv (deriv φ)) g hsupp_ab]
  exact integral_Icc_punctured_mul_deriv_deriv_eq ha_lt_p hp_lt_b isClosed_singleton.isOpen_compl
    (fun _ ht ↦ ht.2) hφ hg hga hgb hp₀

private lemma contDiffOn_cartanVar_fst (γ v : ℝ) :
    ContDiffOn ℝ 2 (fun u' : ℝ ↦ cartanVar γ u' v) Set.univ := by
  rw [show (fun u' : ℝ ↦ cartanVar γ u' v) = fun u' ↦ (u' ^ 2 + v ^ 2 + γ ^ 2) / (2 * γ * v) from
    funext fun u' ↦ cartanVar_def γ u' v]
  exact (by fun_prop : ContDiff ℝ 2 _).contDiffOn

private lemma contDiffOn_cartanVar_snd {γ u : ℝ} (hγ : 0 < γ) :
    ContDiffOn ℝ 2 (fun v' : ℝ ↦ cartanVar γ u v') (Set.Ioi 0) := by
  rw [show (fun v' : ℝ ↦ cartanVar γ u v') = fun v' ↦ (u ^ 2 + v' ^ 2 + γ ^ 2) / (2 * γ * v') from
    funext fun v' ↦ cartanVar_def γ u v']
  have hden : ∀ v' ∈ Set.Ioi (0 : ℝ), 2 * γ * v' ≠ 0 :=
    fun v' hv' ↦ mul_ne_zero (mul_ne_zero two_ne_zero hγ.ne') (Set.mem_Ioi.mp hv').ne'
  fun_prop (disch := assumption)

private lemma secondDeriv_cartanVar_snd_eq {γ u v : ℝ} (hγ : 0 < γ) (hv : 0 < v)
    {Φ : ℝ → ℝ} (hΦ : ContDiffAt ℝ 2 Φ (cartanVar γ u v)) :
    deriv (fun v' ↦ deriv (fun v'' ↦ Φ (cartanVar γ u v'')) v') v =
      deriv (deriv Φ) (cartanVar γ u v) * ((v ^ 2 - u ^ 2 - γ ^ 2) / (2 * γ * v ^ 2)) ^ 2 +
        deriv Φ (cartanVar γ u v) * ((u ^ 2 + γ ^ 2) / (γ * v ^ 3)) := by
  let g : ℝ → ℝ := fun v' ↦ cartanVar γ u v'
  have hg_cd : ContDiffAt ℝ 2 g v :=
    (contDiffOn_cartanVar_snd (u := u) hγ).contDiffAt (isOpen_Ioi.mem_nhds hv)
  have hdg1 : ∀ v' : ℝ, v' ≠ 0 →
      HasDerivAt g ((v' ^ 2 - u ^ 2 - γ ^ 2) / (2 * γ * v' ^ 2)) v' := fun v' hv' ↦ by
    have hfn : g = fun s : ℝ ↦ (u ^ 2 + s ^ 2 + γ ^ 2) / (2 * γ * s) :=
      funext fun s ↦ cartanVar_def γ u s
    rw [hfn]
    have hnum : HasDerivAt (fun s : ℝ ↦ u ^ 2 + s ^ 2 + γ ^ 2) (2 * v') v' := by
      convert (((hasDerivAt_pow 2 v').const_add (u ^ 2)).add_const (γ ^ 2)) using 1
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    have hden : HasDerivAt (fun s : ℝ ↦ 2 * γ * s) (2 * γ) v' := by
      simpa using (hasDerivAt_id v').const_mul (2 * γ)
    convert hnum.div hden (mul_ne_zero (mul_ne_zero two_ne_zero hγ.ne') hv') using 1
    field_simp [hγ.ne', hv']; ring
  have hdg2 : HasDerivAt (fun v' ↦ (v' ^ 2 - u ^ 2 - γ ^ 2) / (2 * γ * v' ^ 2))
      ((u ^ 2 + γ ^ 2) / (γ * v ^ 3)) v := by
    have hnum : HasDerivAt (fun v' : ℝ ↦ v' ^ 2 - u ^ 2 - γ ^ 2) (2 * v) v := by
      convert (((hasDerivAt_pow 2 v).sub_const (u ^ 2)).sub_const (γ ^ 2)) using 1
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    have hden : HasDerivAt (fun v' : ℝ ↦ 2 * γ * v' ^ 2) (2 * γ * (2 * v)) v := by
      convert (hasDerivAt_pow 2 v).const_mul (2 * γ) using 1
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    convert hnum.div hden (by positivity) using 1
    field_simp [hγ.ne', hv.ne']; ring
  have h1_ev : (fun v' ↦ deriv (fun v'' ↦ Φ (g v'')) v') =ᶠ[nhds v]
      fun v' ↦ deriv Φ (g v') * ((v' ^ 2 - u ^ 2 - γ ^ 2) / (2 * γ * v' ^ 2)) := by
    have hΦ_nhds : ∀ᶠ v' in nhds v, ContDiffAt ℝ 2 Φ (g v') :=
      hg_cd.continuousAt.preimage_mem_nhds (hΦ.eventually (by simp))
    filter_upwards [hΦ_nhds, eventually_ne_nhds hv.ne'] with v' hΦ' hv'
    exact ((hΦ'.differentiableAt (by norm_num)).hasDerivAt.comp v' (hdg1 v' hv')).deriv
  have hd_Φ : HasDerivAt (deriv Φ) (deriv (deriv Φ) (g v)) (g v) :=
    ((hΦ.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  have hmul := (hd_Φ.comp v (hdg1 v hv.ne')).mul hdg2
  have hfn_eq : (fun v' ↦ deriv Φ (g v') * ((v' ^ 2 - u ^ 2 - γ ^ 2) / (2 * γ * v' ^ 2))) =
      (deriv Φ ∘ g) * (fun v' ↦ (v' ^ 2 - u ^ 2 - γ ^ 2) / (2 * γ * v' ^ 2)) := rfl
  rw [h1_ev.deriv_eq, hfn_eq, hmul.deriv]
  dsimp only [g, Function.comp_apply]; ring

private lemma secondDeriv_cartanVar_fst_eq {γ u v : ℝ}
    {Φ : ℝ → ℝ} (hΦ : ContDiffAt ℝ 2 Φ (cartanVar γ u v)) :
    deriv (fun u' ↦ deriv (fun u'' ↦ Φ (cartanVar γ u'' v)) u') u =
      deriv (deriv Φ) (cartanVar γ u v) * (u / (γ * v)) ^ 2 +
        deriv Φ (cartanVar γ u v) * (1 / (γ * v)) := by
  let g : ℝ → ℝ := fun u' ↦ cartanVar γ u' v
  have hg_cd : ContDiffAt ℝ 2 g u := (contDiffOn_cartanVar_fst γ v).contDiffAt Filter.univ_mem
  have hdg1 : ∀ u' : ℝ, HasDerivAt g (u' / (γ * v)) u' := fun u' ↦ by
    have hfn : g = fun s : ℝ ↦ (s ^ 2 + v ^ 2 + γ ^ 2) / (2 * γ * v) :=
      funext fun s ↦ cartanVar_def γ s v
    rw [hfn]
    convert (((hasDerivAt_pow 2 u').add_const (v ^ 2)).add_const (γ ^ 2)).div_const
      (2 * γ * v) using 1
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
  have hdg2 : HasDerivAt (fun u' : ℝ ↦ u' / (γ * v)) (1 / (γ * v)) u := by
    simpa using (hasDerivAt_id u).div_const (γ * v)
  have h1_ev : (fun u' ↦ deriv (fun u'' ↦ Φ (g u'')) u') =ᶠ[nhds u]
      fun u' ↦ deriv Φ (g u') * (u' / (γ * v)) := by
    have hΦ_nhds : ∀ᶠ u' in nhds u, ContDiffAt ℝ 2 Φ (g u') :=
      hg_cd.continuousAt.preimage_mem_nhds (hΦ.eventually (by simp))
    filter_upwards [hΦ_nhds] with u' hΦ'
    exact ((hΦ'.differentiableAt (by norm_num)).hasDerivAt.comp u' (hdg1 u')).deriv
  have hd_Φ : HasDerivAt (deriv Φ) (deriv (deriv Φ) (g u)) (g u) :=
    ((hΦ.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  have hmul := (hd_Φ.comp u (hdg1 u)).mul hdg2
  have hfn_eq : (fun u' ↦ deriv Φ (g u') * (u' / (γ * v))) =
      (deriv Φ ∘ g) * (fun u' ↦ u' / (γ * v)) := rfl
  rw [h1_ev.deriv_eq, hfn_eq, hmul.deriv]
  dsimp only [g, Function.comp_apply]; ring

/-- Two-dimensional Cartan-coordinate integration by parts over $\mathbb{R} \times (0, \infty)$
against compactly supported test functions $\psi(u)\chi(v)$ avoiding the boundary singularity
$(0, \gamma)$. -/
theorem integral_planarLaplacian_cartanVar_ibp {γ : ℝ} (hγ : 0 < γ)
    {Φ : ℝ → ℝ} (hΦ : ContDiffOn ℝ 2 Φ (Set.Ioi 1))
    {ψ χ : ℝ → ℝ} (hψ_cd : ContDiff ℝ 2 ψ) (hψ_supp : HasCompactSupport ψ)
    (hχ_cd : ContDiff ℝ 2 χ) (hχ_supp : HasCompactSupport χ) (hχ_pos : tsupport χ ⊆ Set.Ioi 0)
    (havoid : ¬((0 : ℝ) ∈ tsupport ψ ∧ γ ∈ tsupport χ)) :
    (∫ v in Set.Ioi (0 : ℝ), ∫ u : ℝ,
      Φ (cartanVar γ u v) * (ψ u * deriv (deriv χ) v + deriv (deriv ψ) u * χ v)) =
      ∫ v in Set.Ioi (0 : ℝ), ∫ u : ℝ,
        planarLaplacian (fun u' v' ↦ Φ (cartanVar γ u' v')) u v * (ψ u * χ v) := by
  classical
  have hΦ_d1 : ContinuousOn (deriv Φ) (Set.Ioi 1) :=
    ((hΦ.derivWithin (uniqueDiffOn_Ioi 1)
      (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).congr
      fun t ht ↦ (derivWithin_of_isOpen isOpen_Ioi ht).symm).continuousOn
  have hΦ_d2 : ContinuousOn (deriv (deriv Φ)) (Set.Ioi 1) := by
    have h1 : ContDiffOn ℝ 1 (deriv Φ) (Set.Ioi 1) :=
      (hΦ.derivWithin (uniqueDiffOn_Ioi 1)
        (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).congr
        fun t ht ↦ (derivWithin_of_isOpen isOpen_Ioi ht).symm
    exact ((h1.derivWithin (uniqueDiffOn_Ioi 1)
      (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).congr
      fun t ht ↦ (derivWithin_of_isOpen isOpen_Ioi ht).symm).continuousOn
  have hψ1 : ContDiff ℝ 1 (deriv ψ) := ((contDiff_succ_iff_deriv (n := (1 : ℕ))).mp hψ_cd).2.2
  have hψ''_cont : Continuous (deriv (deriv ψ)) := hψ1.continuous_deriv le_rfl
  have hχ1 : ContDiff ℝ 1 (deriv χ) := ((contDiff_succ_iff_deriv (n := (1 : ℕ))).mp hχ_cd).2.2
  have hχ''_cont : Continuous (deriv (deriv χ)) := hχ1.continuous_deriv le_rfl
  obtain ⟨Bu0, hBu0⟩ := hψ_supp.isCompact.isBounded.subset_closedBall 0
  obtain ⟨Bv0, hBv0⟩ := hχ_supp.isCompact.isBounded.subset_closedBall 0
  set Bu : ℝ := max Bu0 0 + 1
  set Bv : ℝ := max Bv0 0 + 1
  have hu_box : ∀ u ∈ tsupport ψ, u ∈ Set.Icc (-Bu) Bu := fun u hu ↦ by
    have hd := Metric.mem_closedBall.mp (hBu0 hu)
    rw [Real.dist_eq, sub_zero, abs_le] at hd
    exact ⟨by linarith [le_max_left Bu0 0], by linarith [le_max_left Bu0 0]⟩
  have hv_box : ∀ v ∈ tsupport χ, v ∈ Set.Icc (0 : ℝ) Bv := fun v hv ↦ by
    have hd := Metric.mem_closedBall.mp (hBv0 hv)
    rw [Real.dist_eq, sub_zero, abs_le] at hd
    exact ⟨(hχ_pos hv).le, by linarith [le_max_left Bv0 0]⟩
  let K : Set (ℝ × ℝ) := tsupport χ ×ˢ tsupport ψ
  have hK_cpt : IsCompact K := hχ_supp.isCompact.prod hψ_supp.isCompact
  have hK_x : ∀ p ∈ K, 1 < cartanVar γ p.2 p.1 := fun p hp ↦
    one_lt_cartanVar hγ (hχ_pos hp.1) fun h0 ↦ havoid ⟨h0.1 ▸ hp.2, h0.2 ▸ hp.1⟩
  have hx_cont_K : ContinuousOn (fun p : ℝ × ℝ ↦ cartanVar γ p.2 p.1) K := by
    have hfn : (fun p : ℝ × ℝ ↦ cartanVar γ p.2 p.1) =
        fun p ↦ (p.2 ^ 2 + p.1 ^ 2 + γ ^ 2) / (2 * γ * p.1) :=
      funext fun p ↦ cartanVar_def γ p.2 p.1
    rw [hfn]
    exact ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp ↦ by
      have hv_pos : 0 < p.1 := hχ_pos hp.1; positivity
  have hΦ_K : ContinuousOn (fun p : ℝ × ℝ ↦ Φ (cartanVar γ p.2 p.1)) K :=
    hΦ.continuousOn.comp hx_cont_K fun p hp ↦ hK_x p hp
  have hD2u_expr : ContinuousOn (fun p : ℝ × ℝ ↦
      deriv (deriv Φ) (cartanVar γ p.2 p.1) * (p.2 / (γ * p.1)) ^ 2 +
        deriv Φ (cartanVar γ p.2 p.1) * (1 / (γ * p.1))) K := by
    have hden : ∀ p ∈ K, γ * p.1 ≠ 0 := fun p hp ↦ by
      have hv_pos : 0 < p.1 := Set.mem_Ioi.mp (hχ_pos (Set.mem_prod.mp hp).1)
      positivity
    exact ((hΦ_d2.comp hx_cont_K hK_x).mul (by fun_prop (disch := assumption))).add
      ((hΦ_d1.comp hx_cont_K hK_x).mul (by fun_prop (disch := assumption)))
  have hD2v_expr : ContinuousOn (fun p : ℝ × ℝ ↦
      deriv (deriv Φ) (cartanVar γ p.2 p.1) *
          ((p.1 ^ 2 - p.2 ^ 2 - γ ^ 2) / (2 * γ * p.1 ^ 2)) ^ 2 +
        deriv Φ (cartanVar γ p.2 p.1) * ((p.2 ^ 2 + γ ^ 2) / (γ * p.1 ^ 3))) K := by
    have hden1 : ∀ p ∈ K, 2 * γ * p.1 ^ 2 ≠ 0 := fun p hp ↦ by
      have hv_pos : 0 < p.1 := Set.mem_Ioi.mp (hχ_pos (Set.mem_prod.mp hp).1)
      positivity
    have hden2 : ∀ p ∈ K, γ * p.1 ^ 3 ≠ 0 := fun p hp ↦ by
      have hv_pos : 0 < p.1 := Set.mem_Ioi.mp (hχ_pos (Set.mem_prod.mp hp).1)
      positivity
    exact ((hΦ_d2.comp hx_cont_K hK_x).mul (by fun_prop (disch := assumption))).add
      ((hΦ_d1.comp hx_cont_K hK_x).mul (by fun_prop (disch := assumption)))
  have hintegrable_prod : ∀ {G : ℝ → ℝ → ℝ}, ContinuousOn (Function.uncurry G) K →
      (∀ v u : ℝ, (v ∉ tsupport χ ∨ u ∉ tsupport ψ) → G v u = 0) →
      MeasureTheory.Integrable (Function.uncurry G)
        ((MeasureTheory.volume.restrict (Set.Ioi 0)).prod MeasureTheory.volume) := by
    intro G hG_cont hG_zero
    have hG_eq : Function.uncurry G = K.piecewise (Function.uncurry G) 0 := by
      ext ⟨v, u⟩
      by_cases hmem : (v, u) ∈ K
      · rw [Set.piecewise_eq_of_mem _ _ _ hmem]
      · rw [Set.piecewise_eq_of_notMem _ _ _ hmem]
        exact hG_zero v u (not_and_or.mp hmem)
    have hmeas : Measurable (Function.uncurry G) := by
      rw [hG_eq]
      exact hG_cont.measurable_piecewise continuousOn_const
        (isClosed_closure.prod isClosed_closure).measurableSet
    obtain ⟨C0, hC0⟩ := hK_cpt.exists_bound_of_continuousOn hG_cont
    set C : ℝ := max C0 0
    have hbox_int : MeasureTheory.Integrable (fun p : ℝ × ℝ ↦
        if p.1 ∈ Set.Icc (0 : ℝ) Bv ∧ p.2 ∈ Set.Icc (-Bu) Bu then C else 0)
        ((MeasureTheory.volume.restrict (Set.Ioi 0)).prod MeasureTheory.volume) := by
      have h1 : MeasureTheory.Integrable (fun v : ℝ ↦ if v ∈ Set.Icc (0 : ℝ) Bv then C else 0)
          (MeasureTheory.volume.restrict (Set.Ioi 0)) := by
        have hset : (fun v : ℝ ↦ if v ∈ Set.Icc (0 : ℝ) Bv then C else 0) =
            (Set.Icc (0 : ℝ) Bv).indicator (fun _ ↦ C) := by
          ext v; by_cases hv : v ∈ Set.Icc (0 : ℝ) Bv <;> simp [hv]
        rw [hset]
        exact ((MeasureTheory.integrableOn_const (s := Set.Icc (0 : ℝ) Bv) (C := C)
          (hs := measure_Icc_lt_top.ne)).integrable_indicator
          measurableSet_Icc).mono_measure MeasureTheory.Measure.restrict_le_self
      have h2 : MeasureTheory.Integrable (fun u : ℝ ↦ if u ∈ Set.Icc (-Bu) Bu then (1 : ℝ) else 0)
          MeasureTheory.volume := by
        have hset : (fun u : ℝ ↦ if u ∈ Set.Icc (-Bu) Bu then (1 : ℝ) else 0) =
            (Set.Icc (-Bu) Bu).indicator (fun _ ↦ (1 : ℝ)) := by
          ext u; by_cases hu : u ∈ Set.Icc (-Bu) Bu <;> simp [hu]
        rw [hset]
        exact (MeasureTheory.integrableOn_const (s := Set.Icc (-Bu) Bu) (C := (1 : ℝ))
          (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
      refine (h1.mul_prod h2).congr (.of_forall fun p ↦ ?_)
      by_cases hp1 : p.1 ∈ Set.Icc (0 : ℝ) Bv <;> by_cases hp2 : p.2 ∈ Set.Icc (-Bu) Bu <;>
        simp [hp1, hp2]
    refine hbox_int.mono hmeas.aestronglyMeasurable (.of_forall fun p ↦ ?_)
    by_cases hmem : p ∈ K
    · have hp_box : p.1 ∈ Set.Icc (0 : ℝ) Bv ∧ p.2 ∈ Set.Icc (-Bu) Bu :=
        ⟨hv_box p.1 hmem.1, hu_box p.2 hmem.2⟩
      simp only [hp_box, and_self, ↓reduceIte]
      rw [Real.norm_of_nonneg (le_max_right C0 0)]
      exact (hC0 p hmem).trans (le_max_left _ _)
    · rw [Function.uncurry_apply_pair, hG_zero p.1 p.2 (not_and_or.mp hmem), norm_zero]
      split_ifs <;> simp
  let F_u : ℝ → ℝ → ℝ := fun v u ↦ Φ (cartanVar γ u v) * (deriv (deriv ψ) u * χ v)
  let F_v : ℝ → ℝ → ℝ := fun v u ↦ Φ (cartanVar γ u v) * (ψ u * deriv (deriv χ) v)
  let G_u : ℝ → ℝ → ℝ := fun v u ↦
    deriv (fun u' ↦ deriv (fun u'' ↦ Φ (cartanVar γ u'' v)) u') u * (ψ u * χ v)
  let G_v : ℝ → ℝ → ℝ := fun v u ↦
    deriv (fun v' ↦ deriv (fun v'' ↦ Φ (cartanVar γ u v'')) v') v * (ψ u * χ v)
  have htsub_ψ : tsupport (deriv (deriv ψ)) ⊆ tsupport ψ :=
    fun _ hx ↦ tsupport_deriv_subset (tsupport_deriv_subset hx)
  have htsub_χ : tsupport (deriv (deriv χ)) ⊆ tsupport χ :=
    fun _ hx ↦ tsupport_deriv_subset (tsupport_deriv_subset hx)
  have hFu_zero : ∀ v u, (v ∉ tsupport χ ∨ u ∉ tsupport ψ) → F_u v u = 0 := by
    intro v u h; rcases h with hv | hu
    · simp [F_u, image_eq_zero_of_notMem_tsupport hv]
    · simp [F_u, image_eq_zero_of_notMem_tsupport (fun hm ↦ hu (htsub_ψ hm))]
  have hFv_zero : ∀ v u, (v ∉ tsupport χ ∨ u ∉ tsupport ψ) → F_v v u = 0 := by
    intro v u h; rcases h with hv | hu
    · simp [F_v, image_eq_zero_of_notMem_tsupport (fun hm ↦ hv (htsub_χ hm))]
    · simp [F_v, image_eq_zero_of_notMem_tsupport hu]
  have hGu_zero : ∀ v u, (v ∉ tsupport χ ∨ u ∉ tsupport ψ) → G_u v u = 0 := by
    intro v u h; rcases h with hv | hu
    · simp [G_u, image_eq_zero_of_notMem_tsupport hv]
    · simp [G_u, image_eq_zero_of_notMem_tsupport hu]
  have hGv_zero : ∀ v u, (v ∉ tsupport χ ∨ u ∉ tsupport ψ) → G_v v u = 0 := by
    intro v u h; rcases h with hv | hu
    · simp [G_v, image_eq_zero_of_notMem_tsupport hv]
    · simp [G_v, image_eq_zero_of_notMem_tsupport hu]
  have hFu_cont : ContinuousOn (Function.uncurry F_u) K :=
    hΦ_K.mul ((hψ''_cont.comp continuous_snd).continuousOn.mul
      (hχ_cd.continuous.comp continuous_fst).continuousOn)
  have hFv_cont : ContinuousOn (Function.uncurry F_v) K :=
    hΦ_K.mul ((hψ_cd.continuous.comp continuous_snd).continuousOn.mul
      (hχ''_cont.comp continuous_fst).continuousOn)
  have hGu_cont : ContinuousOn (Function.uncurry G_u) K := by
    have heq : Set.EqOn (Function.uncurry G_u) (fun p : ℝ × ℝ ↦
        (deriv (deriv Φ) (cartanVar γ p.2 p.1) * (p.2 / (γ * p.1)) ^ 2 +
          deriv Φ (cartanVar γ p.2 p.1) * (1 / (γ * p.1))) * (ψ p.2 * χ p.1)) K := by
      intro p hp
      have hΦ_at := hΦ.contDiffAt (isOpen_Ioi.mem_nhds (hK_x p hp))
      exact congrArg (· * (ψ p.2 * χ p.1)) (secondDeriv_cartanVar_fst_eq hΦ_at)
    refine ContinuousOn.congr ?_ heq
    exact hD2u_expr.mul ((hψ_cd.continuous.comp continuous_snd).continuousOn.mul
      (hχ_cd.continuous.comp continuous_fst).continuousOn)
  have hGv_cont : ContinuousOn (Function.uncurry G_v) K := by
    have heq : Set.EqOn (Function.uncurry G_v) (fun p : ℝ × ℝ ↦
        (deriv (deriv Φ) (cartanVar γ p.2 p.1) *
            ((p.1 ^ 2 - p.2 ^ 2 - γ ^ 2) / (2 * γ * p.1 ^ 2)) ^ 2 +
          deriv Φ (cartanVar γ p.2 p.1) * ((p.2 ^ 2 + γ ^ 2) / (γ * p.1 ^ 3))) *
          (ψ p.2 * χ p.1)) K := by
      intro p hp
      have hΦ_at := hΦ.contDiffAt (isOpen_Ioi.mem_nhds (hK_x p hp))
      exact congrArg (· * (ψ p.2 * χ p.1)) (secondDeriv_cartanVar_snd_eq hγ (hχ_pos hp.1) hΦ_at)
    refine ContinuousOn.congr ?_ heq
    exact hD2v_expr.mul ((hψ_cd.continuous.comp continuous_snd).continuousOn.mul
      (hχ_cd.continuous.comp continuous_fst).continuousOn)
  have hFu_int := hintegrable_prod hFu_cont hFu_zero
  have hFv_int := hintegrable_prod hFv_cont hFv_zero
  have hGu_int := hintegrable_prod hGu_cont hGu_zero
  have hGv_int := hintegrable_prod hGv_cont hGv_zero
  have hFu_eq_Gu : (∫ v in Set.Ioi (0 : ℝ), ∫ u : ℝ, F_u v u) =
      ∫ v in Set.Ioi (0 : ℝ), ∫ u : ℝ, G_u v u := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
    have hv_pos : 0 < v := hv
    have hpull_L : (∫ u : ℝ, F_u v u) =
        (∫ u : ℝ, Φ (cartanVar γ u v) * deriv (deriv ψ) u) * χ v := by
      rw [← MeasureTheory.integral_mul_const]
      refine MeasureTheory.integral_congr_ae (.of_forall fun u ↦ ?_)
      dsimp [F_u]; ring
    have hpull_R : (∫ u : ℝ, G_u v u) =
        (∫ u : ℝ, deriv (fun u' ↦ deriv (fun u'' ↦ Φ (cartanVar γ u'' v)) u') u * ψ u) * χ v := by
      rw [← MeasureTheory.integral_mul_const]
      refine MeasureTheory.integral_congr_ae (.of_forall fun u ↦ ?_)
      dsimp [G_u]; ring
    rw [hpull_L, hpull_R]
    by_cases hv_supp : v ∈ tsupport χ
    · by_cases hvγ : v = γ
      · have h0_ψ : (0 : ℝ) ∉ tsupport ψ := fun h0 ↦ havoid ⟨h0, hvγ ▸ hv_supp⟩
        have hu_x : ∀ u ∈ ({(0 : ℝ)}ᶜ : Set ℝ), 1 < cartanVar γ u v := fun u hu ↦
          one_lt_cartanVar hγ hv_pos fun h0 ↦ hu h0.1
        have hφ_cd : ContDiffOn ℝ 2 (fun u' ↦ Φ (cartanVar γ u' v)) ({(0 : ℝ)}ᶜ) :=
          hΦ.comp ((contDiffOn_cartanVar_fst γ v).mono (Set.subset_univ _)) hu_x
        rw [integral_real_mul_deriv_deriv_eq_of_punctured _ ψ hφ_cd hψ_cd hψ_supp h0_ψ]
      · have hu_all : ∀ u : ℝ, 1 < cartanVar γ u v :=
          fun u ↦ one_lt_cartanVar hγ hv_pos fun h0 ↦ hvγ h0.2
        have hφ_all : ContDiffOn ℝ 2 (fun u' ↦ Φ (cartanVar γ u' v)) Set.univ :=
          hΦ.comp (contDiffOn_cartanVar_fst γ v) fun u _ ↦ hu_all u
        obtain ⟨a₀, b₀, hab₀, hsupp⟩ := exists_Ioo_bounds_real hψ_supp
        have hopen_compl : IsOpen (tsupport ψ)ᶜ := isClosed_closure.isOpen_compl
        have hga : ψ =ᶠ[nhds a₀] 0 :=
          Filter.eventually_of_mem (hopen_compl.mem_nhds fun h ↦ lt_irrefl a₀ (hsupp h).1)
            fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
        have hgb : ψ =ᶠ[nhds b₀] 0 :=
          Filter.eventually_of_mem (hopen_compl.mem_nhds fun h ↦ lt_irrefl b₀ (hsupp h).2)
            fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
        have hint_eq : ∀ (k : ℝ → ℝ) (m : ℝ → ℝ), (tsupport m ⊆ Set.Ioo a₀ b₀) →
            (∫ t : ℝ, k t * m t) = ∫ t in a₀..b₀, k t * m t := fun k m hm ↦ by
          rw [intervalIntegral.integral_of_le hab₀.le]
          refine (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_).symm
          have hnot : t ∉ tsupport m := fun h ↦ ht ⟨(hm h).1, (hm h).2.le⟩
          simp [image_eq_zero_of_notMem_tsupport hnot]
        rw [hint_eq _ (deriv (deriv ψ)) (htsub_ψ.trans hsupp), hint_eq _ ψ hsupp,
          integral_Icc_mul_deriv_deriv_eq hab₀.le isOpen_univ (Set.subset_univ _) hφ_all hψ_cd
            hga hgb]
    · simp [image_eq_zero_of_notMem_tsupport hv_supp]
  have hFv_eq_Gv : (∫ v in Set.Ioi (0 : ℝ), ∫ u : ℝ, F_v v u) =
      ∫ v in Set.Ioi (0 : ℝ), ∫ u : ℝ, G_v v u := by
    rw [MeasureTheory.integral_integral_swap hFv_int,
      MeasureTheory.integral_integral_swap hGv_int]
    refine MeasureTheory.integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only
    have hpull_L : (∫ v in Set.Ioi (0 : ℝ), F_v v u) =
        ψ u * ∫ v in Set.Ioi (0 : ℝ), Φ (cartanVar γ u v) * deriv (deriv χ) v := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
      dsimp [F_v]; ring
    have hpull_R : (∫ v in Set.Ioi (0 : ℝ), G_v v u) =
        ψ u * ∫ v in Set.Ioi (0 : ℝ),
          deriv (fun v' ↦ deriv (fun v'' ↦ Φ (cartanVar γ u v'')) v') v * χ v := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
      dsimp [G_v]; ring
    rw [hpull_L, hpull_R]
    by_cases hu_supp : u ∈ tsupport ψ
    · by_cases hu0 : u = 0
      · have hγ_out : γ ∉ tsupport χ := fun hγc ↦ havoid ⟨hu0 ▸ hu_supp, hγc⟩
        have hv_x : ∀ v ∈ Set.Ioi (0 : ℝ) \ {γ}, 1 < cartanVar γ u v := fun v hv ↦
          one_lt_cartanVar hγ hv.1 fun h0 ↦ hv.2 h0.2
        have hφ_cd : ContDiffOn ℝ 2 (fun v' ↦ Φ (cartanVar γ u v')) (Set.Ioi 0 \ {γ}) :=
          hΦ.comp ((contDiffOn_cartanVar_snd hγ).mono Set.sdiff_subset) hv_x
        rw [integral_Ioi_mul_deriv_deriv_eq_of_punctured _ χ hφ_cd hχ_cd hχ_supp hχ_pos hγ_out]
      · have hv_all : ∀ v ∈ Set.Ioi (0 : ℝ), 1 < cartanVar γ u v :=
          fun v hv ↦ one_lt_cartanVar hγ hv fun h0 ↦ hu0 h0.1
        have hφ_all : ContDiffOn ℝ 2 (fun v' ↦ Φ (cartanVar γ u v')) (Set.Ioi 0) :=
          hΦ.comp (contDiffOn_cartanVar_snd hγ) hv_all
        obtain ⟨a₀, b₀, ha₀_pos, hab₀, hsupp⟩ :=
          exists_Ioo_bounds_of_compact_tsupport hχ_supp hχ_pos
        have hopen_compl : IsOpen (tsupport χ)ᶜ := isClosed_closure.isOpen_compl
        have hga : χ =ᶠ[nhds a₀] 0 :=
          Filter.eventually_of_mem (hopen_compl.mem_nhds fun h ↦ lt_irrefl a₀ (hsupp h).1)
            fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
        have hgb : χ =ᶠ[nhds b₀] 0 :=
          Filter.eventually_of_mem (hopen_compl.mem_nhds fun h ↦ lt_irrefl b₀ (hsupp h).2)
            fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
        have hint_eq : ∀ (k : ℝ → ℝ) (m : ℝ → ℝ), (tsupport m ⊆ Set.Ioo a₀ b₀) →
            (∫ t in Set.Ioi (0 : ℝ), k t * m t) = ∫ t in a₀..b₀, k t * m t := fun k m hm ↦ by
          have hsub : Set.Ioc a₀ b₀ ⊆ Set.Ioi (0 : ℝ) := fun t ht ↦ ha₀_pos.trans ht.1
          rw [intervalIntegral.integral_of_le hab₀.le,
            ← MeasureTheory.integral_indicator measurableSet_Ioc,
            ← MeasureTheory.integral_indicator measurableSet_Ioi]
          congr 1; ext t
          by_cases htm : t ∈ Set.Ioc a₀ b₀
          · simp [htm, hsub htm]
          · have hnot : t ∉ tsupport m := fun h ↦ htm ⟨(hm h).1, (hm h).2.le⟩
            simp [htm, image_eq_zero_of_notMem_tsupport hnot]
        rw [hint_eq _ (deriv (deriv χ)) (htsub_χ.trans hsupp), hint_eq _ χ hsupp,
          integral_Icc_mul_deriv_deriv_eq hab₀.le isOpen_Ioi
            (fun t ht ↦ ha₀_pos.trans_le ht.1) hφ_all hχ_cd hga hgb]
    · simp [image_eq_zero_of_notMem_tsupport hu_supp]
  have hsum_L : (∫ v in Set.Ioi (0 : ℝ), ∫ u : ℝ,
      Φ (cartanVar γ u v) * (ψ u * deriv (deriv χ) v + deriv (deriv ψ) u * χ v)) =
      (∫ v in Set.Ioi (0 : ℝ), ∫ u : ℝ, F_v v u) +
        (∫ v in Set.Ioi (0 : ℝ), ∫ u : ℝ, F_u v u) := by
    have hrew : (fun v : ℝ ↦ ∫ u : ℝ,
        Φ (cartanVar γ u v) * (ψ u * deriv (deriv χ) v + deriv (deriv ψ) u * χ v)) =
        fun v ↦ ∫ u : ℝ, F_v v u + F_u v u := by
      ext v; refine MeasureTheory.integral_congr_ae (.of_forall fun u ↦ ?_)
      dsimp [F_v, F_u]; ring
    rw [hrew]
    exact (MeasureTheory.integral_fn_integral_add id hFv_int hFu_int).trans
      (MeasureTheory.integral_add hFv_int.integral_prod_left hFu_int.integral_prod_left)
  have hsum_R : (∫ v in Set.Ioi (0 : ℝ), ∫ u : ℝ,
      planarLaplacian (fun u' v' ↦ Φ (cartanVar γ u' v')) u v * (ψ u * χ v)) =
      (∫ v in Set.Ioi (0 : ℝ), ∫ u : ℝ, G_v v u) +
        (∫ v in Set.Ioi (0 : ℝ), ∫ u : ℝ, G_u v u) := by
    have hrew : (fun v : ℝ ↦ ∫ u : ℝ,
        planarLaplacian (fun u' v' ↦ Φ (cartanVar γ u' v')) u v * (ψ u * χ v)) =
        fun v ↦ ∫ u : ℝ, G_v v u + G_u v u := by
      ext v; refine MeasureTheory.integral_congr_ae (.of_forall fun u ↦ ?_)
      dsimp only; rw [planarLaplacian_def]; dsimp [G_v, G_u]; ring
    rw [hrew]
    exact (MeasureTheory.integral_fn_integral_add id hGv_int hGu_int).trans
      (MeasureTheory.integral_add hGv_int.integral_prod_left hGu_int.integral_prod_left)
  rw [hsum_L, hsum_R, hFv_eq_Gv, hFu_eq_Gu]

end

end Papers.arxiv_2308_05682
