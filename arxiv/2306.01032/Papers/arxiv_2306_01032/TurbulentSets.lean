module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanouil-Vasileios Vlatakis-Gkaragkounis,
   Konstantinos Metaxas, Lampros Flokas, Georgios Piliouras, "Chaos persists in large-scale
   multi-agent learning despite adaptive learning rates", arXiv:2306.01032 (v2),
   https://arxiv.org/abs/2306.01032. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_01032.FixedRate
public import PaperLib.Dynamics.Interval.Covering
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Period-Three Orbits, Turbulent Sets, and Decaying-Volume Covers for MWU

Formalization of Section 5.1 (`Body/Turbulence.tex`, lines 11--48) and Appendix C.1
(`Appendix/OmittedProofsTurbulence_new.tex`, lines 1--60) of `arXiv:2306.01032v2` under standard
Lean axioms: period-three orbits in `interior (perpetualSet a b)` (Theorem C.1), turbulent
intervals `turbulentSetK`/`turbulentSetJ` (Lemma 5.1), exponentially decaying covers
`decaySetV`/`decaySetU` (Lemma 5.2), and the `b = 1/2` counterexample (Errata 2).
-/

public section

namespace Papers.arxiv_2306_01032

open Set Function Filter Topology Dynamics Metric

/-! ### 1. Period-three orbit inside `interior (perpetualSet a b)` (Theorem C.1) -/

section PeriodThreeOrbit

private lemma tendsto_mwuMap_one_of_lt {b x : ℝ} (hx0 : 0 < x) (hxb : x < b) :
    Tendsto (fun a ↦ mwuMap a b x) atTop (𝓝 1) := by
  have hexp : Tendsto (fun a ↦ Real.exp (a * (x - b))) atTop (𝓝 0) :=
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp
      (tendsto_id.const_mul_atTop (sub_pos.mpr hxb))).congr fun _ ↦ by
        simp only [Function.comp_apply, id_eq, pow_zero, one_mul]; congr 1; ring
  have hden := (tendsto_const_nhds (x := x)).add ((tendsto_const_nhds (x := 1 - x)).mul hexp)
  rw [mul_zero, add_zero] at hden
  have hquot := (tendsto_const_nhds (x := x)).div hden hx0.ne'
  rw [div_self hx0.ne'] at hquot; exact hquot.congr fun a ↦ (mwuMap_def a b x).symm

private lemma minimalPeriod_eq_one_of_isFixedPt {f : ℝ → ℝ} {p : ℝ} (h : f p = p) :
    minimalPeriod f p = 1 :=
  Nat.le_antisymm ((show IsPeriodicPt f 1 p from h).minimalPeriod_le Nat.one_pos)
    ((show IsPeriodicPt f 1 p from h).minimalPeriod_pos Nat.one_pos)

private lemma minimalPeriod_eq_three_of_iterate_three {f : ℝ → ℝ} {p : ℝ}
    (hf3 : IsPeriodicPt f 3 p) (hfp : f p ≠ p) : minimalPeriod f p = 3 := by
  rcases Nat.Prime.eq_one_or_self_of_dvd Nat.prime_three _ hf3.minimalPeriod_dvd with h1 | h3
  · exact absurd (by simpa using (h1 ▸ isPeriodicPt_minimalPeriod f p).eq) hfp
  · exact h3

private lemma minimalPeriod_apply_eq_three {f : ℝ → ℝ} {p : ℝ}
    (hp : minimalPeriod f p = 3) : minimalPeriod f (f p) = 3 := by
  have hp3 : f^[3] p = p := (hp ▸ isPeriodicPt_minimalPeriod f p).eq
  refine minimalPeriod_eq_three_of_iterate_three (by
    change f^[3] (f p) = f p
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hp3]) fun hfix ↦ by
    have := minimalPeriod_eq_one_of_isFixedPt
      (hfix.symm.trans ((congrArg f hfix.symm).trans hp3))
    omega

private lemma exists_ordered_in_periodThree_orbit {f : ℝ → ℝ} {S : Set ℝ} {p₀ : ℝ}
    (hp₀ : p₀ ∈ S) (hf1 : f p₀ ∈ S) (hf2 : f^[2] p₀ ∈ S) (hper : minimalPeriod f p₀ = 3) :
    ∃ p ∈ S, minimalPeriod f p = 3 ∧ f p ∈ S ∧ f^[2] p ∈ S ∧
      ((f^[2] p < p ∧ p < f p) ∨ (f p < p ∧ p < f^[2] p)) := by
  let y₁ := f p₀; let y₂ := f^[2] p₀
  have hp3 : f^[3] p₀ = p₀ := (hper ▸ isPeriodicPt_minimalPeriod f p₀).eq
  have hy1_2 : f^[2] y₁ = p₀ := hp3
  have hfy2 : f y₂ = p₀ := by change f^[3] p₀ = p₀; exact hp3
  have hy2_2 : f^[2] y₂ = y₁ := by change f (f y₂) = y₁; rw [hfy2]
  have hne01 : p₀ ≠ y₁ := fun h ↦ by have := minimalPeriod_eq_one_of_isFixedPt h.symm; omega
  have hne02 : p₀ ≠ y₂ := fun h ↦ by
    have := (show IsPeriodicPt f 2 p₀ from h.symm).minimalPeriod_le (by omega); omega
  have hne12 : y₁ ≠ y₂ := fun h ↦
    hne02 (hfy2.symm.trans (congrArg f h.symm) |>.trans (show f y₁ = y₂ from rfl))
  have hp1 := minimalPeriod_apply_eq_three hper
  have hp2 : minimalPeriod f y₂ = 3 := minimalPeriod_apply_eq_three hp1
  rcases lt_or_gt_of_ne hne01 with h01 | h10 <;> rcases lt_or_gt_of_ne hne12 with h12 | h21
  · exact ⟨y₁, hf1, hp1, hf2, hy1_2 ▸ hp₀, Or.inl ⟨hy1_2 ▸ h01, h12⟩⟩
  · exact (lt_or_gt_of_ne hne02).elim
      (fun h02 ↦ ⟨y₂, hf2, hp2, hfy2 ▸ hp₀, hy2_2 ▸ hf1, Or.inr ⟨hfy2 ▸ h02, hy2_2 ▸ h21⟩⟩)
      (fun h20 ↦ ⟨p₀, hp₀, hper, hf1, hf2, Or.inl ⟨h20, h01⟩⟩)
  · exact (lt_or_gt_of_ne hne02).elim
      (fun h02 ↦ ⟨p₀, hp₀, hper, hf1, hf2, Or.inr ⟨h10, h02⟩⟩)
      (fun h20 ↦ ⟨y₂, hf2, hp2, hfy2 ▸ hp₀, hy2_2 ▸ hf1, Or.inl ⟨hy2_2 ▸ h12, hfy2 ▸ h20⟩⟩)
  · exact ⟨y₁, hf1, hp1, hf2, hy1_2 ▸ hp₀, Or.inr ⟨h21, hy1_2 ▸ h10⟩⟩

private lemma exists_periodThreeThreshold_lt_half (b : ℝ) :
    ∃ U > max (aThreshold b) (aThreshold (1 - b)), b ∈ Ioo (0 : ℝ) (1 / 2) →
      ∀ a > U, ∃ p ∈ interior (perpetualSet a b), minimalPeriod (mwuMap a b) p = 3 ∧
        mwuMap a b p ∈ interior (perpetualSet a b) ∧
        (mwuMap a b)^[2] p ∈ interior (perpetualSet a b) := by
  by_cases hb : b ∈ Ioo (0 : ℝ) (1 / 2)
  swap; · exact ⟨max (aThreshold b) (aThreshold (1 - b)) + 1, by linarith, fun h ↦ absurd h hb⟩
  have hb01 : b ∈ Ioo (0 : ℝ) 1 := ⟨hb.1, hb.2.trans (by norm_num)⟩
  let x₀ : ℝ := (max 0 (3 * b - 1) + b) / 2
  have hx₀_pos : 0 < x₀ := by simp only [x₀]; linarith [le_max_left (0 : ℝ) (3 * b - 1), hb.1]
  have hx₀_lt_b : x₀ < b := by
    simp only [x₀]; linarith [max_lt hb.1 (by linarith [hb.2] : 3 * b - 1 < b)]
  have hx₀01 : x₀ ∈ Ioo (0 : ℝ) 1 := ⟨hx₀_pos, hx₀_lt_b.trans hb01.2⟩
  have hmul_exp : Tendsto (fun a : ℝ ↦ (1 - x₀) * (a * Real.exp (-(b - x₀) * a)))
      atTop (𝓝 0) := by
    have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_id.const_mul_atTop (sub_pos.mpr hx₀_lt_b))).const_mul ((1 - x₀) / (b - x₀))
    rw [mul_zero] at h
    exact h.congr fun a ↦ by
      simp only [Function.comp_apply, id_eq, pow_one, neg_mul]
      field_simp [(sub_pos.mpr hx₀_lt_b).ne']
  obtain ⟨U₀, hU₀⟩ := eventually_atTop.mp
    ((eventually_gt_atTop (max (aThreshold b) (aThreshold (1 - b)))).and
    ((tendsto_xMax_zero.eventually (Iio_mem_nhds hx₀_pos)).and
    (((tendsto_mwuMap_one_of_lt hx₀_pos hx₀_lt_b).eventually (Ioi_mem_nhds (max_lt
      (by simp only [x₀]; linarith [le_max_right (0 : ℝ) (3 * b - 1), hb.2])
      (by linarith [hb.2]) : max (3 * b - x₀) (2 * b) < 1))).and
    (hmul_exp.eventually (Iio_mem_nhds hx₀_pos)))))
  refine ⟨max U₀ (max (aThreshold b) (aThreshold (1 - b))) + 1,
    by linarith [le_max_right U₀ (max (aThreshold b) (aThreshold (1 - b)))], fun _ a ha ↦ ?_⟩
  obtain ⟨ha_thresh, hxM_lt_x₀, hy_gt, haexp_lt⟩ :=
    hU₀ a (by linarith [le_max_left U₀ (max (aThreshold b) (aThreshold (1 - b)))])
  have ha_a : aThreshold b < a := (le_max_left _ _).trans_lt ha_thresh
  have ha4 : 4 < a := (four_lt_sThreshold hb01).trans ((sThreshold_lt_aThreshold hb01).trans ha_a)
  obtain ⟨_, hxM_lt_b, hb_lt_xMin, _⟩ := mwuMap_structure hb01 ha_a
  let f := mwuMap a b; let y := f x₀; let z := f^[2] x₀; let w := f^[3] x₀
  have hy01 : y ∈ Ioo (0 : ℝ) 1 := mwuMap_mem_Ioo hx₀01 a b
  have hz01 : z ∈ Ioo (0 : ℝ) 1 := mwuMap_mem_Ioo hy01 a b
  have hw01 : w ∈ Ioo (0 : ℝ) 1 := mwuMap_mem_Ioo hz01 a b
  have hx₀_lt_y : x₀ < y := lt_mwuMap_of_lt (by linarith) hx₀_pos hx₀_lt_b hx₀01.2
  have hy_lt_fMax : y < fMax a b := fMax_def a b ▸ strictAntiOn_mwuMap_decreasingInterval ha4 b
    (mem_decreasingInterval_iff.mpr ⟨le_rfl, (hxM_lt_b.trans hb_lt_xMin).le⟩)
    (mem_decreasingInterval_iff.mpr ⟨hxM_lt_x₀.le, (hx₀_lt_b.trans hb_lt_xMin).le⟩) hxM_lt_x₀
  have hxMin_lt_y : xMin a < y := by
    have h1 := one_sub_mwuMap_div_mwuMap hx₀01 a b; change (1 - y) / y = _ at h1
    have hdiv_lt : (1 - y) / y < 1 / a := (lt_div_iff₀ (by linarith)).mpr (by
      rw [h1, show a * (x₀ - b) = -(b - x₀) * a by ring, mul_assoc, mul_comm _ a,
        div_mul_eq_mul_div]
      exact (div_lt_one hx₀_pos).mpr haexp_lt)
    have : 1 - y < 1 / a := lt_trans ((lt_div_iff₀ hy01.1).mpr (by nlinarith [hy01.2])) hdiv_lt
    linarith [one_sub_xMin a, (inv_lt_xMax_and_xMax_lt_two_div ha4).1]
  have hfMin_lt_z : fMin a b < z := fMin_def a b ▸ strictMonoOn_mwuMap_xMin_Icc ha4 b
    ⟨le_rfl, (xMax_bounds ha4).2.2.2.le⟩ ⟨hxMin_lt_y.le, hy01.2.le⟩ hxMin_lt_y
  have h2z : (1 - z) / z = ((1 - x₀) / x₀) * Real.exp (a * (x₀ - b) + a * (y - b)) := by
    have h2 := one_sub_mwuMap_div_mwuMap hy01 a b
    change (1 - z) / z = (1 - y) / y * Real.exp (a * (y - b)) at h2
    rw [h2, one_sub_mwuMap_div_mwuMap hx₀01 a b, mul_assoc, ← Real.exp_add]
  have hlt_x₀ : ∀ {t : ℝ}, 0 < t → (1 - x₀) / x₀ < (1 - t) / t → t < x₀ :=
    fun ht0 hlt ↦ by linarith [(div_lt_div_iff₀ hx₀_pos ht0).mp hlt]
  have hz_lt_x₀ : z < x₀ := hlt_x₀ hz01.1 (h2z.symm ▸ lt_mul_of_one_lt_right
    (div_pos (sub_pos.mpr hx₀01.2) hx₀_pos) (Real.one_lt_exp_iff.mpr (by
      rw [← mul_add]
      have hy_gt' : 2 * b < y := (le_max_right (3 * b - x₀) (2 * b)).trans_lt hy_gt
      exact mul_pos (by linarith) (by linarith))))
  have hw_lt_x₀ : w < x₀ := by
    have hw' := one_sub_mwuMap_div_mwuMap hz01 a b
    change (1 - w) / w = (1 - z) / z * Real.exp (a * (z - b)) at hw'
    have hlt : (1 - x₀) / x₀ < (1 - w) / w := by
      rw [hw', h2z, mul_assoc, ← Real.exp_add, ← mul_add, ← mul_add]
      exact lt_mul_of_one_lt_right (div_pos (sub_pos.mpr hx₀01.2) hx₀_pos)
        (Real.one_lt_exp_iff.mpr (mul_pos (by linarith)
          (by linarith [hz01.1, (le_max_left (3 * b - x₀) (2 * b)).trans_lt hy_gt])))
    exact hlt_x₀ hw01.1 hlt
  let sL : ℕ → ℝ := fun k ↦ if k = 2 then z else x₀
  let sR : ℕ → ℝ := fun k ↦ if k = 2 then x₀ else y
  have hcont : ∀ k < 3, ContinuousOn f (Icc (sL k) (sR k)) := fun _ _ ↦
    (continuousOn_mwuMap a b).mono <| by
      simp only [sL, sR]; split_ifs
      exacts [Icc_subset_Icc hz01.1.le hx₀01.2.le, Icc_subset_Icc hx₀01.1.le hy01.2.le]
  have hcov : ∀ k < 3, IntervalCovers f (sL k) (sR k) (sL (k + 1)) (sR (k + 1)) := fun k hk ↦ by
    rcases k with _ | _ | _ | k <;> simp only [sL, sR]
    · exact intervalCovers_of_ge_of_ge hx₀_lt_y.le hx₀_lt_y.le (hcont 0 hk)
        (by simpa [y, z, Function.iterate_succ_apply'] using hz_lt_x₀.le) le_rfl
    · exact intervalCovers_of_ge_of_ge hx₀_lt_y.le hz_lt_x₀.le (hcont 1 hk) le_rfl hx₀_lt_y.le
    · exact intervalCovers_of_le_of_le hz_lt_x₀.le hx₀_lt_y.le (hcont 2 hk)
        (by simpa [w, z, Function.iterate_succ_apply'] using hw_lt_x₀.le) le_rfl
    · omega
  obtain ⟨p, hp0, hper3, hstep⟩ :=
    exists_periodic_orbit_of_cycle_intervalCovers (n := 3) (by omega) hcont hcov rfl rfl
  have hp012 : p ∈ Icc x₀ y ∧ f p ∈ Icc x₀ y ∧ f^[2] p ∈ Icc z x₀ :=
    ⟨by simpa [sL, sR] using hp0, by simpa [sL, sR] using hstep 1 (by omega),
     by simpa [sL, sR] using hstep 2 (by omega)⟩
  have hmin_p : minimalPeriod f p = 3 :=
    minimalPeriod_eq_three_of_iterate_three hper3 fun hfix ↦ by
      rcases (mwuMap_eq_self_iff (by linarith) hb01
        ⟨hx₀01.1.le.trans hp012.1.1, hp012.1.2.trans hy01.2.le⟩).mp hfix with h0 | hb_eq | h1
      · linarith [hx₀_pos, hp012.1.1]
      · rw [hb_eq] at hp012; linarith [hp012.2.2.2, Function.iterate_fixed (mwuMap_self a b) 2]
      · linarith [hy01.2, hp012.1.2]
  rw [perpetualSet_def, interior_Icc]
  exact ⟨p, ⟨hfMin_lt_z.trans (hz_lt_x₀.trans_le hp012.1.1), hp012.1.2.trans_lt hy_lt_fMax⟩,
    hmin_p, ⟨hfMin_lt_z.trans (hz_lt_x₀.trans_le hp012.2.1.1), hp012.2.1.2.trans_lt hy_lt_fMax⟩,
    ⟨hfMin_lt_z.trans_le hp012.2.2.1, hp012.2.2.2.trans_lt (hx₀_lt_y.trans hy_lt_fMax)⟩⟩

private noncomputable def periodThreeThresholdAux (b : ℝ) : ℝ :=
  Classical.choose (exists_periodThreeThreshold_lt_half b)

/-- Threshold $u_b > a_b$ above which `mwuMap a b` admits a period-three orbit in
`interior (perpetualSet a b)` for $b \in (0, 1) \setminus \{1 / 2\}$ (Theorem C.1). -/
noncomputable def periodThreeThreshold (b : ℝ) : ℝ :=
  if b ≤ 1 / 2 then periodThreeThresholdAux b else periodThreeThresholdAux (1 - b)

lemma periodThreeThreshold_one_sub (b : ℝ) :
    periodThreeThreshold (1 - b) = periodThreeThreshold b := by
  simp only [periodThreeThreshold]; split_ifs
  · rw [show b = 1 / 2 by linarith]; norm_num
  · rfl
  · rw [sub_sub_cancel]
  · exfalso; linarith

theorem aThreshold_lt_periodThreeThreshold (b : ℝ) : aThreshold b < periodThreeThreshold b := by
  simp only [periodThreeThreshold]; split_ifs
  · exact (le_max_left _ _).trans_lt
      (Classical.choose_spec (exists_periodThreeThreshold_lt_half b)).1
  · calc aThreshold b = aThreshold (1 - (1 - b)) := by rw [sub_sub_cancel]
      _ < periodThreeThresholdAux (1 - b) := (le_max_right _ _).trans_lt
        (Classical.choose_spec (exists_periodThreeThreshold_lt_half (1 - b))).1

theorem sThreshold_lt_periodThreeThreshold {b : ℝ} (hb : b ∈ Ioo 0 1) :
    sThreshold b < periodThreeThreshold b :=
  (sThreshold_lt_aThreshold hb).trans (aThreshold_lt_periodThreeThreshold b)

/-- **Theorem C.1 (ordered version)** (`Appendix/OmittedProofsTurbulence.tex`, lines 4--19):
for $b \in (0, 1) \setminus \{1/2\}$ and $a > u_b$, `mwuMap a b` has a period-three orbit
in `interior (perpetualSet a b)` with $f^2(p) < p < f(p)$ or $f(p) < p < f^2(p)$. -/
theorem exists_minimalPeriod_three_ordered_in_interior_perpetualSet {b a : ℝ}
    (hb : b ∈ Ioo 0 1) (hb_ne : b ≠ 1 / 2) (ha : periodThreeThreshold b < a) :
    ∃ p ∈ interior (perpetualSet a b), minimalPeriod (mwuMap a b) p = 3 ∧
      mwuMap a b p ∈ interior (perpetualSet a b) ∧
      (mwuMap a b)^[2] p ∈ interior (perpetualSet a b) ∧
      (((mwuMap a b)^[2] p < p ∧ p < mwuMap a b p) ∨
        (mwuMap a b p < p ∧ p < (mwuMap a b)^[2] p)) := by
  rcases lt_or_gt_of_ne hb_ne with hlt | hgt
  · obtain ⟨p₀, hp₀, hper₀, hfp₀, hf2p₀⟩ :=
      (Classical.choose_spec (exists_periodThreeThreshold_lt_half b)).2 ⟨hb.1, hlt⟩ a (by
        rwa [periodThreeThreshold, ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h] at ha)
    exact exists_ordered_in_periodThree_orbit hp₀ hfp₀ hf2p₀ hper₀
  · obtain ⟨p', hp', hper', hfp', hf2p'⟩ :=
      (Classical.choose_spec (exists_periodThreeThreshold_lt_half (1 - b))).2
        ⟨sub_pos.mpr hb.2, by linarith⟩ a (by
          rwa [periodThreeThreshold, ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith)] at ha)
    have ha4 : 4 < a :=
      (four_lt_sThreshold hb).trans ((sThreshold_lt_periodThreeThreshold hb).trans ha)
    obtain ⟨hfMin0, hfMax1⟩ := fMin_pos_and_fMax_lt_one ha4 b
    have hconj : ∀ t ∈ interior (perpetualSet a (1 - b)),
        t ∈ Icc (0 : ℝ) 1 ∧ 1 - t ∈ interior (perpetualSet a b) := fun t ht ↦ by
      rw [perpetualSet_def, interior_Icc, fMin_one_sub ha4, fMax_one_sub ha4] at ht
      rw [perpetualSet_def, interior_Icc]
      exact ⟨⟨by linarith [ht.1, hfMax1], by linarith [ht.2, hfMin0]⟩,
        ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩
    have hiter : ∀ n : ℕ, (mwuMap a b)^[n] (1 - p') = 1 - (mwuMap a (1 - b))^[n] p' := fun n ↦ by
      simpa [sub_sub_cancel] using iterate_mwuMap_one_sub (hconj p' hp').1 a (1 - b) n
    have h1 := hiter 1; rw [Function.iterate_one, Function.iterate_one] at h1
    have hp3 : (mwuMap a (1 - b))^[3] p' = p' :=
      (hper' ▸ isPeriodicPt_minimalPeriod (mwuMap a (1 - b)) p').eq
    exact exists_ordered_in_periodThree_orbit (hconj p' hp').2 (h1 ▸ (hconj _ hfp').2)
      ((hiter 2) ▸ (hconj _ hf2p').2) (minimalPeriod_eq_three_of_iterate_three
        (by change (mwuMap a b)^[3] (1 - p') = 1 - p'; rw [hiter 3, hp3]) fun _ ↦ by
          have := minimalPeriod_eq_one_of_isFixedPt (by linarith [h1] : mwuMap a (1 - b) p' = p')
          omega)

/-- **Theorem C.1** (`Appendix/OmittedProofsTurbulence.tex`, lines 4--19):
for $b \in (0, 1) \setminus \{1/2\}$ and $a > u_b$, `mwuMap a b` has a period-three orbit
in `interior (perpetualSet a b)`. -/
theorem exists_minimalPeriod_three_in_interior_perpetualSet {b a : ℝ}
    (hb : b ∈ Ioo 0 1) (hb_ne : b ≠ 1 / 2) (ha : periodThreeThreshold b < a) :
    ∃ p ∈ interior (perpetualSet a b), minimalPeriod (mwuMap a b) p = 3 ∧
      mwuMap a b p ∈ interior (perpetualSet a b) ∧
      (mwuMap a b)^[2] p ∈ interior (perpetualSet a b) :=
  let ⟨p, hp, hper, hfp, hf2p, _⟩ :=
    exists_minimalPeriod_three_ordered_in_interior_perpetualSet hb hb_ne ha
  ⟨p, hp, hper, hfp, hf2p⟩

end PeriodThreeOrbit

/-! ### 2. Turbulent intervals `K_a`, `J_a`, and strict turbulence (Lemma 5.1) -/

section TurbulentIntervals

private lemma exists_turbulent_intervals_of_periodThree_up {f : ℝ → ℝ} {L R x : ℝ}
    (hcont : ContinuousOn f (Icc L R)) (hcont2 : ContinuousOn (f^[2]) (Icc L R))
    (hL : L < f^[2] x) (hfx2 : f^[2] x < x) (hxf : x < f x) (hR : f x < R) (hf3 : f^[3] x = x) :
    ∃ k₁ k₂ j₁ j₂ : ℝ, k₁ < k₂ ∧ j₁ < j₂ ∧ Disjoint (Icc k₁ k₂) (Icc j₁ j₂) ∧
      Icc k₁ k₂ ∪ Icc j₁ j₂ ⊆ Ioo L R ∧ Icc k₁ k₂ ∪ Icc j₁ j₂ ⊆ interior (f^[2] '' Icc k₁ k₂) ∧
      Icc k₁ k₂ ∪ Icc j₁ j₂ ⊆ interior (f^[2] '' Icc j₁ j₂) := by
  obtain ⟨d, hd, hfd⟩ : ∃ d ∈ Icc x (f x), f d = x := intermediate_value_Icc' hxf.le
    (hcont.mono (Icc_subset_Icc (hL.le.trans hfx2.le) hR.le)) ⟨hfx2.le, hxf.le⟩
  have hxd : x < d := hd.1.lt_of_ne fun h ↦ hxf.ne (h ▸ hfd.symm)
  have hdfx : d < f x := hd.2.lt_of_ne fun h ↦ hfx2.ne (by change f (f x) = x; rw [← h, hfd])
  have hf2d : f^[2] d = f x := by change f (f d) = f x; rw [hfd]
  have hf4x : f^[2] (f^[2] x) = f x := by
    rw [← Function.iterate_add_apply, show 2 + 2 = 1 + 3 by rfl, Function.iterate_add_apply, hf3,
      Function.iterate_one]
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff.mp
    ((hcont2.continuousAt (Icc_mem_nhds hL (by linarith))).eventually
      (eventually_gt_nhds (hf4x ▸ hdfx)))
  let z : ℝ := f^[2] x + min ((x - f^[2] x) / 2) (δ₁ / 2)
  have hfx2_lt_z : f^[2] x < z := lt_add_of_pos_right _ (lt_min (by linarith) (by linarith))
  have hz_lt_x : z < x := by simp only [z]; linarith [min_le_left ((x - f^[2] x) / 2) (δ₁ / 2)]
  have hd_lt_f2z : d < f^[2] z := hball₁ (by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hfx2_lt_z)]
    simp only [z]; linarith [min_le_right ((x - f^[2] x) / 2) (δ₁ / 2)])
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.eventually_nhds_iff.mp
    ((hcont2.continuousAt (Icc_mem_nhds (hL.trans hfx2) (hxf.trans hR))).eventually
      (eventually_lt_nhds hfx2_lt_z))
  let r : ℝ := min (min ((x - z) / 2) ((d - x) / 2)) (δ₂ / 2)
  have hr0 : 0 < r := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
  have hr3 : r ≤ δ₂ / 2 := min_le_right _ _
  have hr1 : r ≤ (x - z) / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hr2 : r ≤ (d - x) / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hzq : z < x - r := by linarith
  have hcd : x + r < d := by linarith
  have hf2q_lt_z : f^[2] (x - r) < z := hball₂ (by
    rw [Real.dist_eq, show (x - r) - x = -r by ring, abs_neg, abs_of_pos hr0]; linarith)
  have hf2c_lt_z : f^[2] (x + r) < z :=
    hball₂ (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hr0]; linarith)
  have hunion : Icc (x + r) d ∪ Icc z (x - r) ⊆ Icc z d :=
    union_subset (Icc_subset_Icc_left (by linarith)) (Icc_subset_Icc_right (by linarith))
  refine ⟨x + r, d, z, x - r, hcd, hzq,
    disjoint_left.mpr fun _ htK htJ ↦ by linarith [htK.1, htJ.2],
    union_subset (Icc_subset_Ioo (by linarith) (hdfx.trans hR))
      (Icc_subset_Ioo (hL.trans hfx2_lt_z) (by linarith)),
    hunion.trans ((Icc_subset_Ioo hf2c_lt_z (hf2d ▸ hdfx)).trans
      (isOpen_Ioo.subset_interior_iff.mpr (Ioo_subset_Icc_self.trans (intermediate_value_Icc
        hcd.le (hcont2.mono (Icc_subset_Icc (by linarith) (hdfx.le.trans hR.le))))))),
    hunion.trans ((Icc_subset_Ioo hf2q_lt_z hd_lt_f2z).trans
      (isOpen_Ioo.subset_interior_iff.mpr (Ioo_subset_Icc_self.trans (intermediate_value_Icc'
        hzq.le (hcont2.mono (Icc_subset_Icc (hL.le.trans hfx2_lt_z.le) (by linarith)))))))⟩

private lemma exists_turbulent_intervals_of_periodThree_down {f : ℝ → ℝ} {L R x : ℝ}
    (hcont : ContinuousOn f (Icc L R)) (hcont2 : ContinuousOn (f^[2]) (Icc L R))
    (hL : L < f x) (hfx : f x < x) (hxf2 : x < f^[2] x) (hR : f^[2] x < R) (hf3 : f^[3] x = x) :
    ∃ k₁ k₂ j₁ j₂ : ℝ, k₁ < k₂ ∧ j₁ < j₂ ∧ Disjoint (Icc k₁ k₂) (Icc j₁ j₂) ∧
      Icc k₁ k₂ ∪ Icc j₁ j₂ ⊆ Ioo L R ∧ Icc k₁ k₂ ∪ Icc j₁ j₂ ⊆ interior (f^[2] '' Icc k₁ k₂) ∧
      Icc k₁ k₂ ∪ Icc j₁ j₂ ⊆ interior (f^[2] '' Icc j₁ j₂) := by
  let g : ℝ → ℝ := fun t ↦ -f (-t)
  have hg_iter : ∀ n t, g^[n] t = -f^[n] (-t) := Nat.rec (fun _ ↦ by simp) fun _ ih t ↦ by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; simp [g]
  have hneg_sub : MapsTo Neg.neg (Icc (-R) (-L)) (Icc L R) := fun _ h ↦
    ⟨by linarith [h.2], by linarith [h.1]⟩
  obtain ⟨k₁', k₂', j₁', j₂', hk', hj', hdisj', hLR', hcovK', hcovJ'⟩ :=
    exists_turbulent_intervals_of_periodThree_up (f := g) (x := -x)
      ((hcont.comp continuous_neg.continuousOn hneg_sub).neg)
      ((hcont2.comp continuous_neg.continuousOn hneg_sub).neg.congr fun t _ ↦ hg_iter 2 t)
      (by rw [hg_iter 2 (-x), neg_neg]; linarith) (by rw [hg_iter 2 (-x), neg_neg]; linarith)
      (by simp only [g, neg_neg]; linarith) (by simp only [g, neg_neg]; linarith)
      (by rw [hg_iter 3 (-x), neg_neg, hf3])
  have hneg : ∀ {u v t : ℝ}, t ∈ Icc (-v) (-u) → -t ∈ Icc u v :=
    fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩
  have hcov_neg : ∀ u v : ℝ, Icc k₁' k₂' ∪ Icc j₁' j₂' ⊆ interior (g^[2] '' Icc u v) →
      Icc (-k₂') (-k₁') ∪ Icc (-j₂') (-j₁') ⊆ interior (f^[2] '' Icc (-v) (-u)) := by
    intro u v hc t ht
    obtain ⟨U, hU_sub, hU_open, htU⟩ :=
      mem_interior.mp (hc (ht.elim (fun h ↦ Or.inl (hneg h)) (fun h ↦ Or.inr (hneg h))))
    exact mem_interior.mpr ⟨Neg.neg '' U, fun _ ⟨z, hz, hy⟩ ↦
      let ⟨w, hw, hgw⟩ := hU_sub hz
      ⟨-w, ⟨by linarith [hw.2], by linarith [hw.1]⟩, by rw [← hy, ← hgw, hg_iter 2 w, neg_neg]⟩,
      (Homeomorph.neg ℝ).isOpenMap U hU_open, ⟨-t, htU, neg_neg t⟩⟩
  refine ⟨-k₂', -k₁', -j₂', -j₁', by linarith, by linarith,
    disjoint_left.mpr fun _ hK hJ ↦ Disjoint.notMem_of_mem_left hdisj' (hneg hK) (hneg hJ),
    fun _ ht ↦ let h := hLR' (ht.elim (fun h ↦ Or.inl (hneg h)) (fun h ↦ Or.inr (hneg h)))
      ⟨by linarith [h.2], by linarith [h.1]⟩,
    hcov_neg k₁' k₂' hcovK', hcov_neg j₁' j₂' hcovJ'⟩

/-- Threshold $u_b > a_b$ for turbulence (`lemma:turbulence`), equal to
`periodThreeThreshold b`. -/
noncomputable def uThreshold (b : ℝ) : ℝ := periodThreeThreshold b

lemma uThreshold_def (b : ℝ) : uThreshold b = periodThreeThreshold b := by rfl

theorem aThreshold_lt_uThreshold (b : ℝ) : aThreshold b < uThreshold b :=
  aThreshold_lt_periodThreeThreshold b

theorem sThreshold_lt_uThreshold {b : ℝ} (hb : b ∈ Ioo 0 1) : sThreshold b < uThreshold b :=
  sThreshold_lt_periodThreeThreshold hb

/-- **Lemma 5.1 (existential form)** (`lemma:turbulence`, `Body/Turbulence.tex`, lines 18--21):
for $b \in (0, 1) \setminus \{1/2\}$ and $a > u_b$, there exist disjoint non-degenerate compact
intervals $K_a, J_a \subset \mathrm{int}(\mathcal{F}(a))$ whose $f^2$-images contain a
neighborhood of $K_a \cup J_a$. -/
theorem exists_turbulent_intervals {b a : ℝ} (hb : b ∈ Ioo 0 1) (hb_ne : b ≠ 1 / 2)
    (ha : uThreshold b < a) :
    ∃ k₁ k₂ j₁ j₂ : ℝ, k₁ < k₂ ∧ j₁ < j₂ ∧ Disjoint (Icc k₁ k₂) (Icc j₁ j₂) ∧
      Icc k₁ k₂ ∪ Icc j₁ j₂ ⊆ interior (perpetualSet a b) ∧
      Icc k₁ k₂ ∪ Icc j₁ j₂ ⊆ interior ((mwuMap a b)^[2] '' Icc k₁ k₂) ∧
      Icc k₁ k₂ ∪ Icc j₁ j₂ ⊆ interior ((mwuMap a b)^[2] '' Icc j₁ j₂) := by
  have ha4 : 4 < a := (four_lt_sThreshold hb).trans ((sThreshold_lt_uThreshold hb).trans ha)
  obtain ⟨hfMin0, hfMax1⟩ := fMin_pos_and_fMax_lt_one ha4 b
  have hperp01 : Icc (fMin a b) (fMax a b) ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hfMin0.le hfMax1.le
  obtain ⟨p, _, hper, hfp, hf2p, hord⟩ :=
    exists_minimalPeriod_three_ordered_in_interior_perpetualSet hb hb_ne ha
  rw [perpetualSet_def, interior_Icc] at hfp hf2p ⊢
  have hf3 : (mwuMap a b)^[3] p = p := (hper ▸ isPeriodicPt_minimalPeriod (mwuMap a b) p).eq
  rcases hord with ⟨h2p, hp1⟩ | ⟨h1p, hp2⟩
  · exact exists_turbulent_intervals_of_periodThree_up ((continuousOn_mwuMap a b).mono hperp01)
      ((continuousOn_iterate_mwuMap a b 2).mono hperp01) hf2p.1 h2p hp1 hfp.2 hf3
  · exact exists_turbulent_intervals_of_periodThree_down ((continuousOn_mwuMap a b).mono hperp01)
      ((continuousOn_iterate_mwuMap a b 2).mono hperp01) hfp.1 h1p hp2 hf2p.2 hf3

private lemma exists_turbulent_intervals_aux (a b : ℝ) :
    ∃ q : ℝ × ℝ × ℝ × ℝ, q.1 < q.2.1 ∧ q.2.2.1 < q.2.2.2 ∧
      (b ∈ Ioo 0 1 → b ≠ 1 / 2 → uThreshold b < a →
        Disjoint (Icc q.1 q.2.1) (Icc q.2.2.1 q.2.2.2) ∧
        Icc q.1 q.2.1 ∪ Icc q.2.2.1 q.2.2.2 ⊆ interior (perpetualSet a b) ∧
        Icc q.1 q.2.1 ∪ Icc q.2.2.1 q.2.2.2 ⊆ interior ((mwuMap a b)^[2] '' Icc q.1 q.2.1) ∧
        Icc q.1 q.2.1 ∪ Icc q.2.2.1 q.2.2.2 ⊆
          interior ((mwuMap a b)^[2] '' Icc q.2.2.1 q.2.2.2)) := by
  by_cases h : b ∈ Ioo 0 1 ∧ b ≠ 1 / 2 ∧ uThreshold b < a
  · obtain ⟨k₁, k₂, j₁, j₂, hk, hj, h1, h2, h3, h4⟩ := exists_turbulent_intervals h.1 h.2.1 h.2.2
    exact ⟨(k₁, k₂, j₁, j₂), hk, hj, fun _ _ _ ↦ ⟨h1, h2, h3, h4⟩⟩
  · exact ⟨(0, 1, 2, 3), zero_lt_one, by norm_num, fun hb hne ha ↦ absurd ⟨hb, hne, ha⟩ h⟩

/-- Left endpoint of `turbulentSetK a b`. -/
noncomputable def turbulentKLeft (a b : ℝ) : ℝ :=
  (Classical.choose (exists_turbulent_intervals_aux a b)).1

/-- Right endpoint of `turbulentSetK a b`. -/
noncomputable def turbulentKRight (a b : ℝ) : ℝ :=
  (Classical.choose (exists_turbulent_intervals_aux a b)).2.1

/-- Left endpoint of `turbulentSetJ a b`. -/
noncomputable def turbulentJLeft (a b : ℝ) : ℝ :=
  (Classical.choose (exists_turbulent_intervals_aux a b)).2.2.1

/-- Right endpoint of `turbulentSetJ a b`. -/
noncomputable def turbulentJRight (a b : ℝ) : ℝ :=
  (Classical.choose (exists_turbulent_intervals_aux a b)).2.2.2

/-- Canonical turbulent interval $K_a = [k_1, k_2]$ of Lemma 5.1. -/
noncomputable def turbulentSetK (a b : ℝ) : Set ℝ :=
  Icc (turbulentKLeft a b) (turbulentKRight a b)

/-- Canonical turbulent interval $J_a = [j_1, j_2]$ of Lemma 5.1. -/
noncomputable def turbulentSetJ (a b : ℝ) : Set ℝ :=
  Icc (turbulentJLeft a b) (turbulentJRight a b)

lemma turbulentSetK_def (a b : ℝ) :
    turbulentSetK a b = Icc (turbulentKLeft a b) (turbulentKRight a b) := by rfl

lemma turbulentSetJ_def (a b : ℝ) :
    turbulentSetJ a b = Icc (turbulentJLeft a b) (turbulentJRight a b) := by rfl

private lemma turbulent_intervals_spec (a b : ℝ) :
    turbulentKLeft a b < turbulentKRight a b ∧ turbulentJLeft a b < turbulentJRight a b ∧
    (b ∈ Ioo 0 1 → b ≠ 1 / 2 → uThreshold b < a →
      Disjoint (turbulentSetK a b) (turbulentSetJ a b) ∧
      turbulentSetK a b ∪ turbulentSetJ a b ⊆ interior (perpetualSet a b) ∧
      turbulentSetK a b ∪ turbulentSetJ a b ⊆ interior ((mwuMap a b)^[2] '' turbulentSetK a b) ∧
      turbulentSetK a b ∪ turbulentSetJ a b ⊆ interior ((mwuMap a b)^[2] '' turbulentSetJ a b)) :=
  Classical.choose_spec (exists_turbulent_intervals_aux a b)

theorem turbulentKLeft_lt_turbulentKRight (a b : ℝ) : turbulentKLeft a b < turbulentKRight a b :=
  (turbulent_intervals_spec a b).1

theorem turbulentJLeft_lt_turbulentJRight (a b : ℝ) : turbulentJLeft a b < turbulentJRight a b :=
  (turbulent_intervals_spec a b).2.1

theorem turbulentSetK_nonempty (a b : ℝ) : (turbulentSetK a b).Nonempty :=
  nonempty_Icc.mpr (turbulentKLeft_lt_turbulentKRight a b).le

theorem turbulentSetJ_nonempty (a b : ℝ) : (turbulentSetJ a b).Nonempty :=
  nonempty_Icc.mpr (turbulentJLeft_lt_turbulentJRight a b).le

theorem disjoint_turbulentSetK_turbulentSetJ {b a : ℝ} (hb : b ∈ Ioo 0 1) (hb_ne : b ≠ 1 / 2)
    (ha : uThreshold b < a) : Disjoint (turbulentSetK a b) (turbulentSetJ a b) :=
  ((turbulent_intervals_spec a b).2.2 hb hb_ne ha).1

theorem turbulentSetK_union_turbulentSetJ_subset_interior_perpetualSet {b a : ℝ}
    (hb : b ∈ Ioo 0 1) (hb_ne : b ≠ 1 / 2) (ha : uThreshold b < a) :
    turbulentSetK a b ∪ turbulentSetJ a b ⊆ interior (perpetualSet a b) :=
  ((turbulent_intervals_spec a b).2.2 hb hb_ne ha).2.1

theorem turbulentSetK_union_turbulentSetJ_subset_interior_image_K {b a : ℝ}
    (hb : b ∈ Ioo 0 1) (hb_ne : b ≠ 1 / 2) (ha : uThreshold b < a) :
    turbulentSetK a b ∪ turbulentSetJ a b ⊆ interior ((mwuMap a b)^[2] '' turbulentSetK a b) :=
  ((turbulent_intervals_spec a b).2.2 hb hb_ne ha).2.2.1

theorem turbulentSetK_union_turbulentSetJ_subset_interior_image_J {b a : ℝ}
    (hb : b ∈ Ioo 0 1) (hb_ne : b ≠ 1 / 2) (ha : uThreshold b < a) :
    turbulentSetK a b ∪ turbulentSetJ a b ⊆ interior ((mwuMap a b)^[2] '' turbulentSetJ a b) :=
  ((turbulent_intervals_spec a b).2.2 hb hb_ne ha).2.2.2

private lemma union_turbulent_subset_Ioo_zero_one {b a : ℝ} (hb : b ∈ Ioo 0 1) (hb_ne : b ≠ 1 / 2)
    (ha : uThreshold b < a) : turbulentSetK a b ∪ turbulentSetJ a b ⊆ Ioo (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := fMin_pos_and_fMax_lt_one
    ((four_lt_sThreshold hb).trans ((sThreshold_lt_uThreshold hb).trans ha)) b
  exact (turbulentSetK_union_turbulentSetJ_subset_interior_perpetualSet hb hb_ne ha).trans
    (by rw [perpetualSet_def, interior_Icc]; exact Ioo_subset_Ioo h0.le h1.le)

theorem turbulentSetK_subset_Ioo_zero_one {b a : ℝ} (hb : b ∈ Ioo 0 1) (hb_ne : b ≠ 1 / 2)
    (ha : uThreshold b < a) : turbulentSetK a b ⊆ Ioo (0 : ℝ) 1 :=
  subset_union_left.trans (union_turbulent_subset_Ioo_zero_one hb hb_ne ha)

theorem turbulentSetJ_subset_Ioo_zero_one {b a : ℝ} (hb : b ∈ Ioo 0 1) (hb_ne : b ≠ 1 / 2)
    (ha : uThreshold b < a) : turbulentSetJ a b ⊆ Ioo (0 : ℝ) 1 :=
  subset_union_right.trans (union_turbulent_subset_Ioo_zero_one hb hb_ne ha)

/-- **Lemma 5.1** (`lemma:turbulence`, `Body/Turbulence.tex`, lines 18--21):
for $b \in (0, 1) \setminus \{1/2\}$ and $a > u_b$, `turbulentSetK a b` and `turbulentSetJ a b`
form a strictly turbulent pair for `(mwuMap a b)^[2]` in `interior (perpetualSet a b)` with
neighborhood covering. -/
theorem lemma_turbulence {b a : ℝ} (hb : b ∈ Ioo 0 1) (hb_ne : b ≠ 1 / 2)
    (ha : uThreshold b < a) :
    IsStrictlyTurbulentPairOn ((mwuMap a b)^[2]) (perpetualSet a b)
      (turbulentSetK a b) (turbulentSetJ a b) ∧
    turbulentSetK a b ∪ turbulentSetJ a b ⊆ interior (perpetualSet a b) ∧
    turbulentSetK a b ∪ turbulentSetJ a b ⊆ interior ((mwuMap a b)^[2] '' turbulentSetK a b) ∧
    turbulentSetK a b ∪ turbulentSetJ a b ⊆ interior ((mwuMap a b)^[2] '' turbulentSetJ a b) :=
  let hperp := turbulentSetK_union_turbulentSetJ_subset_interior_perpetualSet hb hb_ne ha
  let hK := turbulentSetK_union_turbulentSetJ_subset_interior_image_K hb hb_ne ha
  let hJ := turbulentSetK_union_turbulentSetJ_subset_interior_image_J hb hb_ne ha
  ⟨isStrictlyTurbulentPairOn_iff.mpr
    ⟨⟨_, _, turbulentKLeft_lt_turbulentKRight a b, turbulentSetK_def a b⟩,
     ⟨_, _, turbulentJLeft_lt_turbulentJRight a b, turbulentSetJ_def a b⟩,
     (subset_union_left.trans hperp).trans interior_subset,
     (subset_union_right.trans hperp).trans interior_subset,
     disjoint_turbulentSetK_turbulentSetJ hb hb_ne ha,
     subset_inter (hK.trans interior_subset) (hJ.trans interior_subset)⟩,
   hperp, hK, hJ⟩

/-- Corollary of Lemma 5.1 bridging `Defs.lean`: for $b \in (0, 1) \setminus \{1/2\}$ and
$a > u_b$, `(mwuMap a b)^[2]` is strictly turbulent on `perpetualSet a b`. -/
theorem mwuMap_iterate_two_strictlyTurbulentOn {b a : ℝ} (hb : b ∈ Ioo 0 1) (hb_ne : b ≠ 1 / 2)
    (ha : uThreshold b < a) : IsStrictlyTurbulentOn ((mwuMap a b)^[2]) (perpetualSet a b) :=
  let ha_s : sThreshold b < a := (sThreshold_lt_uThreshold hb).trans ha
  let ⟨h0, h1⟩ := fMin_pos_and_fMax_lt_one ((four_lt_sThreshold hb).trans ha_s) b
  isStrictlyTurbulentOn_iff.mpr
    ⟨(continuousOn_iterate_mwuMap a b 2).mono (perpetualSet_def a b ▸ Icc_subset_Icc h0.le h1.le),
     (mapsTo_perpetualSet hb ha_s).iterate 2, turbulentSetK a b, turbulentSetJ a b,
     (lemma_turbulence hb hb_ne ha).1⟩

end TurbulentIntervals

/-! ### 3. Exponentially decaying turbulent sets `decaySetV` and `decaySetU` (Lemma 5.2) -/

section DecayingTurbulentSets

private lemma disjoint_Icc_gap {u₁ v₁ u₂ v₂ : ℝ} (h₁ : u₁ ≤ v₁) (h₂ : u₂ ≤ v₂)
    (hdisj : Disjoint (Icc u₁ v₁) (Icc u₂ v₂)) : v₁ < u₂ ∨ v₂ < u₁ := by
  by_contra! hboth
  exact Disjoint.notMem_of_mem_left hdisj
    ⟨le_max_left _ _, max_le h₁ hboth.1⟩ ⟨le_max_right _ _, max_le hboth.2 h₂⟩

private lemma exists_fat_margin {b a : ℝ} (hb : b ∈ Ioo 0 1) (hb_ne : b ≠ 1 / 2)
    (ha : uThreshold b < a) :
    ∃ ε > 0, Disjoint (Icc (turbulentKLeft a b - ε) (turbulentKRight a b + ε))
      (Icc (turbulentJLeft a b - ε) (turbulentJRight a b + ε)) ∧
      Icc (turbulentKLeft a b - ε) (turbulentKRight a b + ε) ∪
        Icc (turbulentJLeft a b - ε) (turbulentJRight a b + ε) ⊆
        (mwuMap a b)^[2] '' turbulentSetK a b ∩ (mwuMap a b)^[2] '' turbulentSetJ a b := by
  let kL := turbulentKLeft a b; let kR := turbulentKRight a b
  let jL := turbulentJLeft a b; let jR := turbulentJRight a b
  have hk_lt := turbulentKLeft_lt_turbulentKRight a b
  have hj_lt := turbulentJLeft_lt_turbulentJRight a b
  have hdisj : Disjoint (Icc kL kR) (Icc jL jR) := turbulentSetK_def a b ▸
    turbulentSetJ_def a b ▸ disjoint_turbulentSetK_turbulentSetJ hb hb_ne ha
  let gap := max (jL - kR) (kL - jR)
  have hgap : 0 < gap := (disjoint_Icc_gap hk_lt.le hj_lt.le hdisj).elim
    (fun h ↦ lt_of_lt_of_le (sub_pos.mpr h) (le_max_left _ _))
    (fun h ↦ lt_of_lt_of_le (sub_pos.mpr h) (le_max_right _ _))
  have himg : ∀ {S : Set ℝ} {u v : ℝ}, S = Icc u v → u ≤ v → S ⊆ Ioo (0 : ℝ) 1 →
      (mwuMap a b)^[2] '' S =
        Icc (sInf ((mwuMap a b)^[2] '' S)) (sSup ((mwuMap a b)^[2] '' S)) :=
    fun hS huv hs ↦ hS ▸ ((continuousOn_iterate_mwuMap a b 2).mono
      ((hS ▸ hs).trans Ioo_subset_Icc_self)).image_Icc huv
  have himg_K :=
    himg (turbulentSetK_def a b) hk_lt.le (turbulentSetK_subset_Ioo_zero_one hb hb_ne ha)
  have himg_J :=
    himg (turbulentSetJ_def a b) hj_lt.le (turbulentSetJ_subset_Ioo_zero_one hb hb_ne ha)
  have hcovK := himg_K ▸ turbulentSetK_union_turbulentSetJ_subset_interior_image_K hb hb_ne ha
  have hcovJ := himg_J ▸ turbulentSetK_union_turbulentSetJ_subset_interior_image_J hb hb_ne ha
  rw [interior_Icc] at hcovK hcovJ
  let L_max := max (sInf ((mwuMap a b)^[2] '' turbulentSetK a b))
    (sInf ((mwuMap a b)^[2] '' turbulentSetJ a b))
  let R_min := min (sSup ((mwuMap a b)^[2] '' turbulentSetK a b))
    (sSup ((mwuMap a b)^[2] '' turbulentSetJ a b))
  have hkL := left_mem_Icc.mpr hk_lt.le; have hjL := left_mem_Icc.mpr hj_lt.le
  have hkR := right_mem_Icc.mpr hk_lt.le; have hjR := right_mem_Icc.mpr hj_lt.le
  have hL_lt : L_max < min kL jL := max_lt
    (lt_min (hcovK (Or.inl hkL)).1 (hcovK (Or.inr hjL)).1)
    (lt_min (hcovJ (Or.inl hkL)).1 (hcovJ (Or.inr hjL)).1)
  have hR_gt : max kR jR < R_min := lt_min
    (max_lt (hcovK (Or.inl hkR)).2 (hcovK (Or.inr hjR)).2)
    (max_lt (hcovJ (Or.inl hkR)).2 (hcovJ (Or.inr hjR)).2)
  let ε := min (gap / 3) (min ((min kL jL - L_max) / 2) ((R_min - max kR jR) / 2))
  have hε_gap : ε ≤ gap / 3 := min_le_left _ _
  have hε_L : ε ≤ (min kL jL - L_max) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_R : ε ≤ (R_min - max kR jR) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hsub_union : Icc (kL - ε) (kR + ε) ∪ Icc (jL - ε) (jR + ε) ⊆ Ioo L_max R_min :=
    union_subset
      (Icc_subset_Ioo (by linarith [min_le_left kL jL]) (by linarith [le_max_left kR jR]))
      (Icc_subset_Ioo (by linarith [min_le_right kL jL]) (by linarith [le_max_right kR jR]))
  refine ⟨ε, lt_min (by linarith) (lt_min (by linarith) (by linarith)), ?_,
    hsub_union.trans fun _ ht ↦ by
      rw [himg_K, himg_J]
      exact ⟨⟨(le_max_left _ _).trans ht.1.le, ht.2.le.trans (min_le_left _ _)⟩,
        ⟨(le_max_right _ _).trans ht.1.le, ht.2.le.trans (min_le_right _ _)⟩⟩⟩
  rcases disjoint_Icc_gap hk_lt.le hj_lt.le hdisj with h | h
  · have : gap = jL - kR := max_eq_left (by linarith)
    exact disjoint_left.mpr fun _ htK htJ ↦ by linarith [htK.2, htJ.1]
  · have : gap = kL - jR := max_eq_right (by linarith)
    exact disjoint_left.mpr fun _ htK htJ ↦ by linarith [htK.1, htJ.2]

private noncomputable def fatMargin (a b : ℝ) : ℝ :=
  @dite _ _ (Classical.propDecidable _)
    (fun h : b ∈ Ioo 0 1 ∧ b ≠ 1 / 2 ∧ uThreshold b < a ↦
      Classical.choose (exists_fat_margin h.1 h.2.1 h.2.2))
    (fun _ ↦ 1)

private lemma fatMargin_spec {b a : ℝ} (hb : b ∈ Ioo 0 1) (hb_ne : b ≠ 1 / 2)
    (ha : uThreshold b < a) :
    0 < fatMargin a b ∧
    Disjoint (Icc (turbulentKLeft a b - fatMargin a b) (turbulentKRight a b + fatMargin a b))
      (Icc (turbulentJLeft a b - fatMargin a b) (turbulentJRight a b + fatMargin a b)) ∧
    Icc (turbulentKLeft a b - fatMargin a b) (turbulentKRight a b + fatMargin a b) ∪
      Icc (turbulentJLeft a b - fatMargin a b) (turbulentJRight a b + fatMargin a b) ⊆
      (mwuMap a b)^[2] '' turbulentSetK a b ∩ (mwuMap a b)^[2] '' turbulentSetJ a b := by
  classical
  rw [fatMargin]; split_ifs with h
  · exact Classical.choose_spec (exists_fat_margin h.1 h.2.1 h.2.2)
  · exact absurd ⟨hb, hb_ne, ha⟩ h

private noncomputable def pickShorter (p₁ p₂ : ℝ × ℝ) : ℝ × ℝ :=
  @ite (ℝ × ℝ) (p₁.2 - p₁.1 ≤ p₂.2 - p₂.1) (Classical.propDecidable _) p₁ p₂

private noncomputable def stepDecayInterval (a b : ℝ) (k : ℕ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let fatK := Icc (turbulentKLeft a b - fatMargin a b) (turbulentKRight a b + fatMargin a b)
  let fatJ := Icc (turbulentJLeft a b - fatMargin a b) (turbulentJRight a b + fatMargin a b)
  @dite _ _ (Classical.propDecidable _)
    (fun h : (∃ a₁ b₁ : ℝ, p.1 ≤ a₁ ∧ a₁ < b₁ ∧ b₁ ≤ p.2 ∧
          (mwuMap a b)^[2 * k + 2] '' Icc a₁ b₁ = fatK) ∧
        (∃ a₂ b₂ : ℝ, p.1 ≤ a₂ ∧ a₂ < b₂ ∧ b₂ ≤ p.2 ∧
          (mwuMap a b)^[2 * k + 2] '' Icc a₂ b₂ = fatJ) ↦
      pickShorter (Classical.choose h.1, Classical.choose (Classical.choose_spec h.1))
        (Classical.choose h.2, Classical.choose (Classical.choose_spec h.2)))
    (fun _ ↦ p)

private noncomputable def decayVPair (a b : ℝ) : ℕ → ℝ × ℝ
  | 0 => (turbulentKLeft a b, turbulentKRight a b)
  | k + 1 => stepDecayInterval a b k (decayVPair a b k)

private noncomputable def decayUPair (a b : ℝ) : ℕ → ℝ × ℝ
  | 0 => (turbulentJLeft a b, turbulentJRight a b)
  | k + 1 => stepDecayInterval a b k (decayUPair a b k)

/-- Left endpoint of `decaySetV a b k`. -/
noncomputable def decayVLeft (a b : ℝ) (k : ℕ) : ℝ := (decayVPair a b k).1

/-- Right endpoint of `decaySetV a b k`. -/
noncomputable def decayVRight (a b : ℝ) (k : ℕ) : ℝ := (decayVPair a b k).2

/-- Left endpoint of `decaySetU a b k`. -/
noncomputable def decayULeft (a b : ℝ) (k : ℕ) : ℝ := (decayUPair a b k).1

/-- Right endpoint of `decaySetU a b k`. -/
noncomputable def decayURight (a b : ℝ) (k : ℕ) : ℝ := (decayUPair a b k).2

/-- Exponentially decaying closed subinterval $V_a^k \subseteq K_a$ (Lemma 5.2). -/
noncomputable def decaySetV (a b : ℝ) (k : ℕ) : Set ℝ :=
  Icc (decayVLeft a b k) (decayVRight a b k)

/-- Exponentially decaying closed subinterval $U_a^k \subseteq J_a$ (Lemma 5.2). -/
noncomputable def decaySetU (a b : ℝ) (k : ℕ) : Set ℝ :=
  Icc (decayULeft a b k) (decayURight a b k)

lemma decaySetV_eq_Icc (a b : ℝ) (k : ℕ) :
    decaySetV a b k = Icc (decayVLeft a b k) (decayVRight a b k) := by rfl

lemma decaySetU_eq_Icc (a b : ℝ) (k : ℕ) :
    decaySetU a b k = Icc (decayULeft a b k) (decayURight a b k) := by rfl

lemma decaySetV_zero (a b : ℝ) : decaySetV a b 0 = turbulentSetK a b := by rfl

lemma decaySetU_zero (a b : ℝ) : decaySetU a b 0 = turbulentSetJ a b := by rfl

private lemma stepDecayInterval_sub {a b : ℝ} {k : ℕ} {p : ℝ × ℝ} (hp : p.1 < p.2) :
    (stepDecayInterval a b k p).1 < (stepDecayInterval a b k p).2 ∧
    Icc (stepDecayInterval a b k p).1 (stepDecayInterval a b k p).2 ⊆ Icc p.1 p.2 := by
  classical
  rw [stepDecayInterval]; split_ifs with h
  · rw [pickShorter]; split_ifs
    · have h1 := Classical.choose_spec (Classical.choose_spec h.1)
      exact ⟨h1.2.1, Icc_subset_Icc h1.1 h1.2.2.1⟩
    · have h2 := Classical.choose_spec (Classical.choose_spec h.2)
      exact ⟨h2.2.1, Icc_subset_Icc h2.1 h2.2.2.1⟩
  · exact ⟨hp, Subset.rfl⟩

theorem decayVLeft_lt_decayVRight (a b : ℝ) (k : ℕ) : decayVLeft a b k < decayVRight a b k :=
  Nat.rec (turbulentKLeft_lt_turbulentKRight a b) (fun _ ih ↦ (stepDecayInterval_sub ih).1) k

theorem decayULeft_lt_decayURight (a b : ℝ) (k : ℕ) : decayULeft a b k < decayURight a b k :=
  Nat.rec (turbulentJLeft_lt_turbulentJRight a b) (fun _ ih ↦ (stepDecayInterval_sub ih).1) k

theorem decaySetV_succ_subset (a b : ℝ) (k : ℕ) : decaySetV a b (k + 1) ⊆ decaySetV a b k :=
  (stepDecayInterval_sub (decayVLeft_lt_decayVRight a b k)).2

theorem decaySetU_succ_subset (a b : ℝ) (k : ℕ) : decaySetU a b (k + 1) ⊆ decaySetU a b k :=
  (stepDecayInterval_sub (decayULeft_lt_decayURight a b k)).2

theorem decaySetV_subset_K (a b : ℝ) (k : ℕ) : decaySetV a b k ⊆ turbulentSetK a b :=
  Nat.rec Subset.rfl (fun k ih ↦ (decaySetV_succ_subset a b k).trans ih) k

theorem decaySetU_subset_J (a b : ℝ) (k : ℕ) : decaySetU a b k ⊆ turbulentSetJ a b :=
  Nat.rec Subset.rfl (fun k ih ↦ (decaySetU_succ_subset a b k).trans ih) k

theorem disjoint_decaySetV_decaySetU {b a : ℝ} (hb : b ∈ Ioo 0 1) (hb_ne : b ≠ 1 / 2)
    (ha : uThreshold b < a) (k₁ k₂ : ℕ) : Disjoint (decaySetV a b k₁) (decaySetU a b k₂) :=
  (disjoint_turbulentSetK_turbulentSetJ hb hb_ne ha).mono
    (decaySetV_subset_K a b k₁) (decaySetU_subset_J a b k₂)

private lemma decayChain_invariant {b a : ℝ} (hb : b ∈ Ioo 0 1) (hb_ne : b ≠ 1 / 2)
    (ha : uThreshold b < a) (isK : Bool) (k : ℕ) :
    let seq := if isK then decayVPair a b else decayUPair a b
    (seq k).1 < (seq k).2 ∧ Icc (seq k).1 (seq k).2 ⊆ Icc (0 : ℝ) 1 ∧
    (seq k).2 - (seq k).1 ≤ (1 / 2 : ℝ) ^ k * ((seq 0).2 - (seq 0).1) ∧
    Icc (turbulentKLeft a b - fatMargin a b) (turbulentKRight a b + fatMargin a b) ∪
      Icc (turbulentJLeft a b - fatMargin a b) (turbulentJRight a b + fatMargin a b) ⊆
      (mwuMap a b)^[2 * k + 2] '' Icc (seq k).1 (seq k).2 := by
  classical
  intro seq
  obtain ⟨hε_pos, hfat_disj, hfat_cov⟩ := fatMargin_spec hb hb_ne ha
  induction k with
  | zero =>
    cases isK
    · exact ⟨turbulentJLeft_lt_turbulentJRight a b,
        (turbulentSetJ_subset_Ioo_zero_one hb hb_ne ha).trans Ioo_subset_Icc_self,
        by simp, turbulentSetJ_def a b ▸ hfat_cov.trans inter_subset_right⟩
    · exact ⟨turbulentKLeft_lt_turbulentKRight a b,
        (turbulentSetK_subset_Ioo_zero_one hb hb_ne ha).trans Ioo_subset_Icc_self,
        by simp, turbulentSetK_def a b ▸ hfat_cov.trans inter_subset_left⟩
  | succ k ih =>
    obtain ⟨hk_lt, hk_sub, hk_diam, hk_cov⟩ := ih
    let u := (seq k).1; let v := (seq k).2; let g := (mwuMap a b)^[2 * k + 2]
    let fatK := Icc (turbulentKLeft a b - fatMargin a b) (turbulentKRight a b + fatMargin a b)
    let fatJ := Icc (turbulentJLeft a b - fatMargin a b) (turbulentJRight a b + fatMargin a b)
    have hrec : seq (k + 1) = stepDecayInterval a b k (seq k) := by cases isK <;> rfl
    suffices ∃ a' b' : ℝ, seq (k + 1) = (a', b') ∧ u ≤ a' ∧ a' < b' ∧ b' ≤ v ∧
        2 * (b' - a') ≤ v - u ∧ fatK ∪ fatJ ⊆ (mwuMap a b)^[2] '' (g '' Icc a' b') by
      rcases this with ⟨a', b', heq, ha', hlt', hb', _, hcov'⟩
      rw [heq]; refine ⟨hlt', (Icc_subset_Icc ha' hb').trans hk_sub, ?_, ?_⟩
      · rw [pow_succ', mul_assoc]; linarith
      · rwa [show 2 * (k + 1) + 2 = 2 + (2 * k + 2) by omega, Function.iterate_add, image_comp]
    rw [hrec, stepDecayInterval]; split_ifs with h
    · let a₁ := Classical.choose h.1; let b₁ := Classical.choose (Classical.choose_spec h.1)
      let a₂ := Classical.choose h.2; let b₂ := Classical.choose (Classical.choose_spec h.2)
      have h1 := Classical.choose_spec (Classical.choose_spec h.1)
      have h2 := Classical.choose_spec (Classical.choose_spec h.2)
      have hZ_disj : Disjoint (Icc a₁ b₁) (Icc a₂ b₂) := disjoint_left.mpr fun _ x1 x2 ↦
        Disjoint.notMem_of_mem_left hfat_disj (h1.2.2.2 ▸ mem_image_of_mem g x1)
          (h2.2.2.2 ▸ mem_image_of_mem g x2)
      have hsum_len : (b₁ - a₁) + (b₂ - a₂) ≤ v - u := by
        rcases disjoint_Icc_gap h1.2.1.le h2.2.1.le hZ_disj with _ | _ <;>
          linarith [h1.1, h1.2.2.1, h2.1, h2.2.2.1]
      rw [pickShorter]; split_ifs with hle
      · exact ⟨a₁, b₁, rfl, h1.1, h1.2.1, h1.2.2.1, by linarith, h1.2.2.2 ▸
          (hfat_cov.trans inter_subset_left).trans (image_mono (turbulentSetK_def a b ▸
            Icc_subset_Icc (by linarith) (by linarith)))⟩
      · exact ⟨a₂, b₂, rfl, h2.1, h2.2.1, h2.2.2.1, by linarith, h2.2.2.2 ▸
          (hfat_cov.trans inter_subset_right).trans (image_mono (turbulentSetJ_def a b ▸
            Icc_subset_Icc (by linarith) (by linarith)))⟩
    · have hg_cont : ContinuousOn g (Icc u v) :=
        (continuousOn_iterate_mwuMap a b (2 * k + 2)).mono hk_sub
      have hK_lt : turbulentKLeft a b - fatMargin a b < turbulentKRight a b + fatMargin a b := by
        linarith [turbulentKLeft_lt_turbulentKRight a b]
      have hJ_lt : turbulentJLeft a b - fatMargin a b < turbulentJRight a b + fatMargin a b := by
        linarith [turbulentJLeft_lt_turbulentJRight a b]
      obtain ⟨a₁₀, b₁₀, ha₁₀, _, hb₁₀, hlt₁₀, himg₁₀, _⟩ := (intervalCovers_iff.mpr
        ⟨hk_lt.le, hK_lt.le, subset_union_left.trans hk_cov⟩).exists_exact_subinterval hg_cont
      obtain ⟨a₂₀, b₂₀, ha₂₀, _, hb₂₀, hlt₂₀, himg₂₀, _⟩ := (intervalCovers_iff.mpr
        ⟨hk_lt.le, hJ_lt.le, subset_union_right.trans hk_cov⟩).exists_exact_subinterval hg_cont
      exact absurd ⟨⟨a₁₀, b₁₀, ha₁₀, hlt₁₀ hK_lt, hb₁₀, himg₁₀⟩,
        ⟨a₂₀, b₂₀, ha₂₀, hlt₂₀ hJ_lt, hb₂₀, himg₂₀⟩⟩ h

theorem decaySetV_diam_le {b a : ℝ} (hb : b ∈ Ioo 0 1) (hb_ne : b ≠ 1 / 2)
    (ha : uThreshold b < a) (k : ℕ) :
    diam (decaySetV a b k) ≤ (1 / 2 : ℝ) ^ k * diam (turbulentSetK a b) := by
  rw [decaySetV_eq_Icc, turbulentSetK_def, Real.diam_Icc (decayVLeft_lt_decayVRight a b k).le,
    Real.diam_Icc (turbulentKLeft_lt_turbulentKRight a b).le]
  exact (decayChain_invariant hb hb_ne ha true k).2.2.1

theorem decaySetU_diam_le {b a : ℝ} (hb : b ∈ Ioo 0 1) (hb_ne : b ≠ 1 / 2)
    (ha : uThreshold b < a) (k : ℕ) :
    diam (decaySetU a b k) ≤ (1 / 2 : ℝ) ^ k * diam (turbulentSetJ a b) := by
  rw [decaySetU_eq_Icc, turbulentSetJ_def, Real.diam_Icc (decayULeft_lt_decayURight a b k).le,
    Real.diam_Icc (turbulentJLeft_lt_turbulentJRight a b).le]
  exact (decayChain_invariant hb hb_ne ha false k).2.2.1

private lemma tendsto_diam_of_le_half_pow {S : ℕ → Set ℝ} {c : ℝ}
    (hle : ∀ k, diam (S k) ≤ (1 / 2 : ℝ) ^ k * c) : Tendsto (fun k ↦ diam (S k)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).mul_const c) (fun _ ↦ diam_nonneg) hle

theorem decaySetV_diam_tendsto_zero {b a : ℝ} (hb : b ∈ Ioo 0 1) (hb_ne : b ≠ 1 / 2)
    (ha : uThreshold b < a) : Tendsto (fun k ↦ diam (decaySetV a b k)) atTop (𝓝 0) :=
  tendsto_diam_of_le_half_pow (decaySetV_diam_le hb hb_ne ha)

theorem decaySetU_diam_tendsto_zero {b a : ℝ} (hb : b ∈ Ioo 0 1) (hb_ne : b ≠ 1 / 2)
    (ha : uThreshold b < a) : Tendsto (fun k ↦ diam (decaySetU a b k)) atTop (𝓝 0) :=
  tendsto_diam_of_le_half_pow (decaySetU_diam_le hb hb_ne ha)

private lemma union_turbulent_subset_interior_fat {b a : ℝ} (hb : b ∈ Ioo 0 1)
    (hb_ne : b ≠ 1 / 2) (ha : uThreshold b < a) :
    turbulentSetK a b ∪ turbulentSetJ a b ⊆
      interior (Icc (turbulentKLeft a b - fatMargin a b) (turbulentKRight a b + fatMargin a b) ∪
        Icc (turbulentJLeft a b - fatMargin a b) (turbulentJRight a b + fatMargin a b)) :=
  have hε := (fatMargin_spec hb hb_ne ha).1
  (union_subset ((Icc_subset_Ioo (by linarith) (by linarith)).trans subset_union_left)
    ((Icc_subset_Ioo (by linarith) (by linarith)).trans subset_union_right)).trans
    ((isOpen_Ioo.union isOpen_Ioo).subset_interior_iff.mpr
      (union_subset (Ioo_subset_Icc_self.trans subset_union_left)
        (Ioo_subset_Icc_self.trans subset_union_right)))

theorem decaySetV_nhd_covering {b a : ℝ} (hb : b ∈ Ioo 0 1) (hb_ne : b ≠ 1 / 2)
    (ha : uThreshold b < a) (k : ℕ) :
    turbulentSetK a b ∪ turbulentSetJ a b ⊆
      interior ((mwuMap a b)^[2 * k + 2] '' decaySetV a b k) :=
  (union_turbulent_subset_interior_fat hb hb_ne ha).trans
    (interior_mono (decayChain_invariant hb hb_ne ha true k).2.2.2)

theorem decaySetU_nhd_covering {b a : ℝ} (hb : b ∈ Ioo 0 1) (hb_ne : b ≠ 1 / 2)
    (ha : uThreshold b < a) (k : ℕ) :
    turbulentSetK a b ∪ turbulentSetJ a b ⊆
      interior ((mwuMap a b)^[2 * k + 2] '' decaySetU a b k) :=
  (union_turbulent_subset_interior_fat hb hb_ne ha).trans
    (interior_mono (decayChain_invariant hb hb_ne ha false k).2.2.2)

/-- **Lemma 5.2** (`lemma:turbulence-advanced`, `Body/Turbulence.tex`, lines 26--32):
for $b \in (0, 1) \setminus \{1/2\}$ and $a > u_b$, `decaySetV a b k ⊆ turbulentSetK a b` and
`decaySetU a b k ⊆ turbulentSetJ a b` satisfy $\mathrm{diam} \to 0$ and cover a neighborhood
of $K_a \cup J_a$ under $f^{2k+2}$. -/
theorem lemma_turbulence_advanced {b a : ℝ} (hb : b ∈ Ioo 0 1) (hb_ne : b ≠ 1 / 2)
    (ha : uThreshold b < a) :
    (∀ k : ℕ, decaySetV a b k ⊆ turbulentSetK a b ∧ decaySetU a b k ⊆ turbulentSetJ a b ∧
      (∃ u₁ v₁ : ℝ, u₁ < v₁ ∧ decaySetV a b k = Icc u₁ v₁) ∧
      (∃ u₂ v₂ : ℝ, u₂ < v₂ ∧ decaySetU a b k = Icc u₂ v₂) ∧
      turbulentSetK a b ∪ turbulentSetJ a b ⊆
        interior ((mwuMap a b)^[2 * k + 2] '' decaySetV a b k) ∧
      turbulentSetK a b ∪ turbulentSetJ a b ⊆
        interior ((mwuMap a b)^[2 * k + 2] '' decaySetU a b k)) ∧
    Tendsto (fun k ↦ diam (decaySetV a b k)) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ diam (decaySetU a b k)) atTop (𝓝 0) :=
  ⟨fun k ↦ ⟨decaySetV_subset_K a b k, decaySetU_subset_J a b k,
    ⟨_, _, decayVLeft_lt_decayVRight a b k, decaySetV_eq_Icc a b k⟩,
    ⟨_, _, decayULeft_lt_decayURight a b k, decaySetU_eq_Icc a b k⟩,
    decaySetV_nhd_covering hb hb_ne ha k, decaySetU_nhd_covering hb hb_ne ha k⟩,
   decaySetV_diam_tendsto_zero hb hb_ne ha, decaySetU_diam_tendsto_zero hb hb_ne ha⟩

end DecayingTurbulentSets

/-! ### 4. Symmetric-equilibrium counterexample at `b = 1 / 2` (Errata 2) -/

section CounterexampleHalf

private lemma not_turbulentPair_half_of_large {a : ℝ} (ha_a : aThreshold (1 / 2) < a)
    (ha_l : lThreshold (1 / 2) < a) :
    ¬ ∃ K J : Set ℝ,
      (∃ k₁ k₂ : ℝ, k₁ < k₂ ∧ K = Icc k₁ k₂) ∧ (∃ j₁ j₂ : ℝ, j₁ < j₂ ∧ J = Icc j₁ j₂) ∧
      Disjoint K J ∧ K ∪ J ⊆ perpetualSet a (1 / 2) ∧
      K ∪ J ⊆ (mwuMap a (1 / 2))^[2] '' K ∧ K ∪ J ⊆ (mwuMap a (1 / 2))^[2] '' J := by
  have hb : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have ha_s : sThreshold (1 / 2) < a := (sThreshold_lt_aThreshold hb).trans ha_a
  have ha4 : 4 < a := (four_lt_sThreshold hb).trans ha_s
  let f := mwuMap a (1 / 2); let fM := fMin a (1 / 2); let fX := fMax a (1 / 2)
  obtain ⟨hfM, hxMb, hbxm, hxm_f⟩ := mwuMap_structure hb ha_a
  obtain ⟨hfMin0, hfMax1⟩ := fMin_pos_and_fMax_lt_one ha4 (1 / 2)
  obtain ⟨hxM0, hxM_half, _, hxm1⟩ := xMax_bounds ha4
  have hfMin01 : fM ∈ Ioo (0 : ℝ) 1 := ⟨hfMin0, hfM.trans (hxMb.trans (by norm_num))⟩
  have hfMax_eq : fX = 1 - fM := by convert fMax_one_sub ha4 (1 / 2) using 2; norm_num
  have hsym : ∀ {x : ℝ}, x ∈ Icc (0 : ℝ) 1 → f (1 - x) = 1 - f x := fun hx ↦ by
    have h := mwuMap_one_sub hx a (1 / 2); rwa [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
  have h_ffMin_gt : xMin a < f fM := by
    have h1 := one_sub_mwuMap_div_mwuMap hfMin01 a (1 / 2)
    have h2 := one_sub_mwuMap_div_mwuMap ⟨by linarith, hxm1⟩ a (1 / 2)
    rw [← fMin_def a (1 / 2)] at h2; change (1 - f fM) / f fM = _ at h1
    rw [h2, mul_assoc, ← Real.exp_add, show a * (xMin a - 1 / 2) + a * (fM - 1 / 2) =
      a * (fM - xMax a) by rw [← one_sub_xMin a]; ring] at h1
    have hfrac : (1 - f fM) / f fM < (1 - xMin a) / xMin a := h1 ▸ mul_lt_of_lt_one_right
      (div_pos (sub_pos.mpr hxm1) (by linarith))
      (Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg (by linarith) (sub_neg.mpr hfM)))
    linarith [(div_lt_div_iff₀ (mwuMap_mem_Ioo hfMin01 a (1 / 2)).1 (by linarith)).mp hfrac]
  have h_ffMax_lt : f fX < xMax a := by
    have h1s := hsym ⟨hfMin0.le.trans (fMin_lt_fMax ha4 _).le, hfMax1.le⟩
    rw [show 1 - fX = fM by rw [hfMax_eq]; ring] at h1s; rw [← one_sub_xMin a]; linarith
  obtain ⟨p, hp_mem, hfp⟩ : ∃ p ∈ Ioo (xMax a) (1 / 2), f p = xMin a := by
    have hiv := intermediate_value_Icc' hxMb.le
      ((continuousOn_mwuMap a (1 / 2)).mono (Icc_subset_Icc hxM0.le (by norm_num)))
    rw [← fMax_def, mwuMap_self] at hiv
    obtain ⟨p, hp, hfp⟩ := hiv ⟨hbxm.le, hxm_f.le⟩
    exact ⟨p, ⟨hp.1.lt_of_ne fun h ↦ by
        rw [← h, ← fMax_def] at hfp; change fX = xMin a at hfp; linarith,
      hp.2.lt_of_ne fun h ↦ by rw [h, mwuMap_self] at hfp; linarith⟩, hfp⟩
  have hdec : ∀ {x : ℝ}, xMax a ≤ x → x ≤ 1 / 2 → x ∈ decreasingInterval a :=
    fun h1 h2 ↦ mem_decreasingInterval_iff.mpr ⟨h1, h2.trans hbxm.le⟩
  have h_lo : ∀ {q : ℝ}, q ∈ Icc p (1 / 2) → ∀ x ∈ Icc fM q, f q ≤ f x := fun hq x hx ↦
    (le_or_gt x (xMax a)).elim
      (fun hle ↦ ((strictAntiOn_mwuMap_decreasingInterval ha4 (1 / 2)).antitoneOn
        (hdec hp_mem.1.le hp_mem.2.le) (hdec (hp_mem.1.trans_le hq.1).le hq.2) hq.1).trans
        (by change f p ≤ f x; rw [hfp]
            exact h_ffMin_gt.le.trans ((strictMonoOn_mwuMap_Icc_xMax ha4 (1 / 2)).monotoneOn
              ⟨hfMin0.le, hfM.le⟩ ⟨hfMin0.le.trans hx.1, hle⟩ hx.1)))
      (fun hgt ↦ (strictAntiOn_mwuMap_decreasingInterval ha4 (1 / 2)).antitoneOn
        (hdec hgt.le (hx.2.trans hq.2)) (hdec (hp_mem.1.trans_le hq.1).le hq.2) hx.2)
  have hmaps_left : MapsTo f (Icc fM (1 / 2)) (Icc (1 / 2) fX) := fun x hx ↦
    ⟨by have h := h_lo ⟨hp_mem.2.le, le_rfl⟩ x hx; dsimp only [f] at h; rwa [mwuMap_self] at h,
     (mem_perpetualSet_iff.mp (mapsTo_perpetualSet hb ha_s
       (mem_perpetualSet_iff.mpr ⟨hx.1, hx.2.trans (fMin_lt_and_lt_fMax hb ha_s).2.le⟩))).2⟩
  have hmaps_right : MapsTo f (Icc (1 / 2) fX) (Icc fM (1 / 2)) := fun x hx ↦ by
    have hy := hmaps_left (x := 1 - x) ⟨by linarith [hx.2, hfMax_eq], by linarith [hx.1]⟩
    rw [hsym ⟨by linarith [hx.1], hx.2.trans hfMax1.le⟩, hfMax_eq] at hy
    exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hf2_lt_xMax : ∀ x ∈ Icc fM p, f^[2] x < xMax a := fun x hx ↦ by
    have hlo := h_lo ⟨le_rfl, hp_mem.2.le⟩ x hx; rw [hfp] at hlo
    have hhi := (hmaps_left ⟨hx.1, hx.2.trans hp_mem.2.le⟩).2
    exact ((strictMonoOn_mwuMap_xMin_Icc ha4 (1 / 2)).monotoneOn
      ⟨hlo, hhi.trans hfMax1.le⟩ ⟨hxm_f.le, hfMax1.le⟩ hhi).trans_lt h_ffMax_lt
  have hf2_lt_self : ∀ x ∈ Ico p (1 / 2), f^[2] x < x := fun x hx ↦ by
    by_contra! hx_le
    have hf2p : f^[2] p < p := by
      change f (f p) < p; rw [hfp]; dsimp only [f]; rw [← fMin_def]; exact hfM.trans hp_mem.1
    obtain ⟨xS, hxS, hdiff⟩ := intermediate_value_Icc hx.1
      (((continuousOn_iterate_mwuMap a (1 / 2) 2).mono (Icc_subset_Icc
        (hxM0.le.trans hp_mem.1.le) (hx.2.le.trans (by norm_num)))).sub continuousOn_id)
      (show (0 : ℝ) ∈ Icc (f^[2] p - p) (f^[2] x - x) from ⟨by linarith, by linarith⟩)
    have hxS_dec := hdec (hp_mem.1.trans_le hxS.1).le (hxS.2.trans_lt hx.2).le
    have h1 := strictAntiOn_mwuMap_decreasingInterval ha4 (1 / 2) hxS_dec
      (hdec hxMb.le le_rfl) (hxS.2.trans_lt hx.2)
    have h2 := (strictAntiOn_mwuMap_decreasingInterval ha4 (1 / 2)).antitoneOn
      (hdec hp_mem.1.le hp_mem.2.le) hxS_dec hxS.1
    rw [mwuMap_self] at h1; change f xS ≤ f p at h2; rw [hfp] at h2
    rcases (mwuMap_eq_self_iff (by linarith) hb ⟨hxM0.le.trans (hp_mem.1.le.trans hxS.1),
      (hxS.2.trans_lt hx.2).le.trans (by norm_num)⟩).mp (no_periodTwo_in_decreasingInterval hb
      ha_l hxS_dec (mem_decreasingInterval_iff.mpr ⟨(hxMb.trans h1).le, h2⟩)
      (sub_eq_zero.mp hdiff)) with rfl | rfl | rfl <;> linarith [hxM0, hp_mem.1, hxS.1, hxS.2, hx.2]
  have hf2_inj_left : InjOn (f^[2]) (Icc fM (xMax a)) := by
    have hm1 := (strictMonoOn_mwuMap_Icc_xMax ha4 (1 / 2)).mono (Icc_subset_Icc_left hfMin0.le)
    exact ((strictMonoOn_mwuMap_xMin_Icc ha4 (1 / 2)).comp hm1 fun x hx ↦
      ⟨h_ffMin_gt.le.trans (hm1.monotoneOn ⟨le_rfl, hfM.le⟩ hx hx.1),
       (mwuMap_mem_Icc ⟨hfMin0.le.trans hx.1, hx.2.trans (hxM_half.le.trans (by norm_num))⟩
         a _).2⟩).injOn
  have hno_left : ∀ {k₁ k₂ j₁ j₂ : ℝ}, k₁ < k₂ → j₁ < j₂ →
      Icc k₁ k₂ ⊆ Icc fM (1 / 2) → Icc j₁ j₂ ⊆ Icc fM (1 / 2) →
      Disjoint (Icc k₁ k₂) (Icc j₁ j₂) → Icc k₁ k₂ ∪ Icc j₁ j₂ ⊆ f^[2] '' Icc k₁ k₂ →
      Icc k₁ k₂ ∪ Icc j₁ j₂ ⊆ f^[2] '' Icc j₁ j₂ → False := by
    intro k₁ k₂ j₁ j₂ hk hj hK_sub hJ_sub hdisj hcovK hcovJ
    wlog hkj : k₂ < j₁ generalizing k₁ k₂ j₁ j₂
    · exact this hj hk hJ_sub hK_sub hdisj.symm (union_comm _ _ ▸ hcovJ)
        (union_comm _ _ ▸ hcovK) ((disjoint_Icc_gap hk.le hj.le hdisj).resolve_left hkj)
    rcases le_or_gt k₂ p with hk₂_le | hp_lt_k₂
    · have hj₂_lt : j₂ < xMax a := by
        obtain ⟨x, hx, hfx⟩ := hcovK (Or.inr (right_mem_Icc.mpr hj.le))
        rw [← hfx]; exact hf2_lt_xMax x ⟨(hK_sub hx).1, hx.2.trans hk₂_le⟩
      obtain ⟨x, hx, hfx⟩ := hcovK (Or.inl (left_mem_Icc.mpr hk.le))
      obtain ⟨y, hy, hfy⟩ := hcovJ (Or.inl (left_mem_Icc.mpr hk.le))
      exact Disjoint.notMem_of_mem_left hdisj hx ((hf2_inj_left
        (Icc_subset_Icc (hK_sub (left_mem_Icc.mpr hk.le)).1 (hkj.trans (hj.trans hj₂_lt)).le hx)
        (Icc_subset_Icc (hJ_sub (left_mem_Icc.mpr hj.le)).1 hj₂_lt.le hy)
        (hfx.trans hfy.symm)) ▸ hy)
    · obtain ⟨x, hx, hfx⟩ := hcovK (Or.inr (left_mem_Icc.mpr hj.le))
      have hlt := (le_or_gt x p).elim
        (fun hxp ↦ (hf2_lt_xMax x ⟨(hK_sub hx).1, hxp⟩).trans (hp_mem.1.trans (hp_lt_k₂.trans hkj)))
        (fun hpx ↦ (hf2_lt_self x ⟨hpx.le, hx.2.trans_lt (hkj.trans (hj.trans_le
          (hJ_sub (right_mem_Icc.mpr hj.le)).2))⟩).trans_le (hx.2.trans hkj.le))
      linarith
  rintro ⟨K, J, ⟨k₁, k₂, hk, rfl⟩, ⟨j₁, j₂, hj, rfl⟩, hdisj, hperp, hcovK, hcovJ⟩
  have hperp' : Icc k₁ k₂ ∪ Icc j₁ j₂ ⊆ Icc fM fX :=
    hperp.trans (perpetualSet_def a (1 / 2) ▸ Subset.rfl)
  have hmaps2_L := mapsTo_iff_image_subset.mp (hmaps_right.comp hmaps_left)
  have hmaps2_R := mapsTo_iff_image_subset.mp (hmaps_left.comp hmaps_right)
  rcases le_or_gt k₂ (1 / 2) with hk2 | hk2
  · have hK_L := Icc_subset_Icc (hperp' (Or.inl (left_mem_Icc.mpr hk.le))).1 hk2
    exact hno_left hk hj hK_L (subset_union_right.trans (hcovK.trans ((image_mono hK_L).trans
      hmaps2_L))) hdisj hcovK hcovJ
  · rcases le_or_gt (1 / 2) k₁ with hk1 | hk1
    · have hK_R := Icc_subset_Icc hk1 (hperp' (Or.inl (right_mem_Icc.mpr hk.le))).2
      have hJ_R := subset_union_right.trans (hcovK.trans ((image_mono hK_R).trans hmaps2_R))
      have href_L : ∀ {u v : ℝ}, u ≤ v → Icc u v ⊆ Icc (1 / 2) fX →
          Icc (1 - v) (1 - u) ⊆ Icc fM (1 / 2) := fun huv hs _ ht ↦
        ⟨by linarith [hfMax_eq, (hs (right_mem_Icc.mpr huv)).2, ht.1],
         by linarith [(hs (left_mem_Icc.mpr huv)).1, ht.2]⟩
      have href_cov : ∀ {u₁ v₁ u₂ v₂ : ℝ}, Icc u₁ v₁ ⊆ Icc (1 / 2) fX →
          Icc u₁ v₁ ∪ Icc u₂ v₂ ⊆ f^[2] '' Icc u₁ v₁ →
          Icc (1 - v₁) (1 - u₁) ∪ Icc (1 - v₂) (1 - u₂) ⊆ f^[2] '' Icc (1 - v₁) (1 - u₁) := by
        intro u₁ v₁ u₂ v₂ hsub hcov y hy
        have hy1 : 1 - y ∈ Icc u₁ v₁ ∪ Icc u₂ v₂ :=
          hy.elim (fun h ↦ Or.inl ⟨by linarith [h.2], by linarith [h.1]⟩)
            fun h ↦ Or.inr ⟨by linarith [h.2], by linarith [h.1]⟩
        obtain ⟨x, hx, hfx⟩ := hcov hy1
        have heq : f^[2] (1 - x) = 1 - f^[2] x := by
          have h := iterate_mwuMap_one_sub
            ((hsub.trans (Icc_subset_Icc (by norm_num) hfMax1.le)) hx) a (1 / 2) 2
          rwa [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
        exact ⟨1 - x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, by linarith⟩
      exact hno_left (by linarith) (by linarith) (href_L hk.le hK_R) (href_L hj.le hJ_R)
        (disjoint_left.mpr fun t h1 h2 ↦ Disjoint.notMem_of_mem_left hdisj
          (show 1 - t ∈ Icc k₁ k₂ from ⟨by linarith [h1.2], by linarith [h1.1]⟩)
          (show 1 - t ∈ Icc j₁ j₂ from ⟨by linarith [h2.2], by linarith [h2.1]⟩))
        (href_cov hK_R hcovK) (union_comm _ _ ▸ href_cov hJ_R (union_comm _ _ ▸ hcovJ))
    · rcases disjoint_Icc_gap hk.le hj.le hdisj with h | h
      · have hJ_R := Icc_subset_Icc (hk2.trans h).le (hperp' (Or.inr (right_mem_Icc.mpr hj.le))).2
        linarith [((image_mono hJ_R).trans hmaps2_R (hcovJ (Or.inl (left_mem_Icc.mpr hk.le)))).1]
      · have hJ_L := Icc_subset_Icc (hperp' (Or.inr (left_mem_Icc.mpr hj.le))).1 (h.trans hk1).le
        linarith [((image_mono hJ_L).trans hmaps2_L (hcovJ (Or.inl (right_mem_Icc.mpr hk.le)))).2]

/-- **Errata 2 Counterexample** (`Body/Turbulence.tex`, lines 18--21 and 26--32 at $b = 1/2$):
for every threshold $u$, there exists $a > u$ for which `(mwuMap a (1/2))^[2]` admits no pair of
disjoint closed intervals in `interior (perpetualSet a (1/2))` each covering their union. -/
theorem counterexample_turbulence_half :
    ∀ u : ℝ, ∃ a > u, ¬ ∃ K J : Set ℝ,
      (∃ k₁ k₂ : ℝ, k₁ < k₂ ∧ K = Icc k₁ k₂) ∧ (∃ j₁ j₂ : ℝ, j₁ < j₂ ∧ J = Icc j₁ j₂) ∧
      Disjoint K J ∧ K ∪ J ⊆ interior (perpetualSet a (1 / 2)) ∧
      K ∪ J ⊆ (mwuMap a (1 / 2))^[2] '' K ∧ K ∪ J ⊆ (mwuMap a (1 / 2))^[2] '' J := fun u ↦
  ⟨max u (max (aThreshold (1 / 2)) (lThreshold (1 / 2))) + 1,
    lt_add_of_le_of_pos (le_max_left _ _) zero_lt_one, fun ⟨K, J, hK, hJ, hd, hp, hcK, hcJ⟩ ↦
      not_turbulentPair_half_of_large
        (lt_add_of_le_of_pos ((le_max_left _ _).trans (le_max_right _ _)) zero_lt_one)
        (lt_add_of_le_of_pos ((le_max_right _ _).trans (le_max_right _ _)) zero_lt_one)
        ⟨K, J, hK, hJ, hd, hp.trans interior_subset, hcK, hcJ⟩⟩

theorem not_isStrictlyTurbulentOn_mwuMap_iterate_two_half :
    ∀ u : ℝ, ∃ a > u,
      ¬ IsStrictlyTurbulentOn ((mwuMap a (1 / 2))^[2]) (perpetualSet a (1 / 2)) := by
  intro u
  refine ⟨max u (max (aThreshold (1 / 2)) (lThreshold (1 / 2))) + 1,
    lt_add_of_le_of_pos (le_max_left _ _) zero_lt_one, fun hst ↦ ?_⟩
  rw [isStrictlyTurbulentOn_iff] at hst; obtain ⟨_, _, J, K, hst_pair⟩ := hst
  rw [isStrictlyTurbulentPairOn_iff] at hst_pair
  obtain ⟨hJ, hK, hJI, hKI, hdisj, hcov⟩ := hst_pair
  exact not_turbulentPair_half_of_large
    (lt_add_of_le_of_pos ((le_max_left _ _).trans (le_max_right _ _)) zero_lt_one)
    (lt_add_of_le_of_pos ((le_max_right _ _).trans (le_max_right _ _)) zero_lt_one)
    ⟨K, J, hK, hJ, hdisj.symm, union_subset hKI hJI,
      union_comm K J ▸ hcov.trans inter_subset_right,
      union_comm K J ▸ hcov.trans inter_subset_left⟩

end CounterexampleHalf

end Papers.arxiv_2306_01032
