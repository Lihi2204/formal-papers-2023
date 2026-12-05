module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christof Schötz, "Variance Inequalities for
   Transformed Fréchet Means in Hadamard Spaces", arXiv:2310.13668 (v1),
   https://arxiv.org/abs/2310.13668. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_13668.Defs
public import Papers.arxiv_2310_13668.GeometryDefs

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Auxiliary $\mathcal{G}$-Convexity Lemmas and Basic Properties

Formalization of Appendices A.1–A.2 and the first half of Section 4.1 of Christof Schötz,
*Variance Inequalities for Transformed Fréchet Means in Hadamard Spaces* (`arXiv:2310.13668v1`):
one-sided secant approximation (`lmm:middleDeriv`), explicit two-point interpolation and
second derivatives in $\mathcal{G}$ (`lmm:gconv:solve`, `lmm:secondDerivInG`), and
elementary $\mathcal{G}$-convexity properties (`prp:gconv:set`, `prp:gconv:elem`,
`prp:gconv:fun`).
-/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal InnerProductSpace

namespace Papers.arxiv_2310_13668

noncomputable section

/-! ### Auxiliary lemmas on one-sided derivatives and $\mathcal{G}$ (§A.1–A.2) -/

private lemma exists_convex_comb_mem_Icc_min_max {l r v : ℝ}
    (hv : v ∈ Icc (min l r) (max l r)) : ∃ α ∈ Icc (0 : ℝ) 1, v = α * r + (1 - α) * l := by
  rcases eq_or_ne l r with rfl | hlr
  · simp only [min_self, max_self, Icc_self, mem_singleton_iff] at hv
    exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by linarith⟩
  refine ⟨(v - l) / (r - l), ?_, by field_simp [sub_ne_zero.2 hlr.symm]; ring⟩
  rcases lt_or_gt_of_ne hlr with h | h
  · rw [min_eq_left h.le, max_eq_right h.le, mem_Icc] at hv; exact ⟨div_nonneg
      (sub_nonneg.2 hv.1) (sub_pos.2 h).le, (div_le_one (sub_pos.2 h)).2 (sub_le_sub_right hv.2 l)⟩
  · rw [min_eq_right h.le, max_eq_left h.le, mem_Icc] at hv; exact ⟨div_nonneg_of_nonpos
      (sub_nonpos.2 hv.2) (sub_neg.2 h).le,
      (div_le_iff_of_neg (sub_neg.2 h)).2 (by linarith [hv.1])⟩

private lemma tendsto_slope_trim {f : ℝ → ℝ} {d t₀ : ℝ} {S : Set ℝ}
    (hs : HasDerivWithinAt f d S t₀) (ht₀ : t₀ ∉ S) {u : ℕ → ℝ} (hu : ∀ n, u n ∈ S)
    (hlim : Tendsto u atTop (𝓝 t₀)) :
    Tendsto (fun n ↦ (f (u n) - f t₀) / (u n - t₀)) atTop (𝓝 d) := by
  rw [hasDerivWithinAt_iff_tendsto_slope' ht₀] at hs
  simpa [Function.comp_def, slope_def_field] using
    hs.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall hu⟩)

private lemma tendsto_inv_add_two_mul_const (c : ℝ) :
    Tendsto (fun n : ℕ ↦ c / ((n : ℝ) + 2)) atTop (𝓝 0) := by
  simpa [div_eq_mul_inv] using tendsto_const_nhds.mul ((tendsto_natCast_atTop_atTop
    (R := ℝ)).atTop_add (tendsto_const_nhds (x := (2 : ℝ)))).inv_tendsto_atTop

/-- A point of a nontrivial set `I` outside `rightTrim I` belongs to `leftTrim I`. -/
lemma mem_leftTrim_of_not_rightTrim {I : Set ℝ} {t₀ : ℝ}
    (hnt : I.Nontrivial) (ht₀ : t₀ ∈ I) (hrt : t₀ ∉ rightTrim I) : t₀ ∈ leftTrim I := by
  obtain ⟨s, hs, hne⟩ := hnt.exists_ne t₀
  rcases lt_or_gt_of_ne hne with h | h
  · exact mem_leftTrim_iff.2 ⟨ht₀, s, hs, h⟩
  · exact absurd (mem_rightTrim_iff.2 ⟨ht₀, s, hs, h⟩) hrt

/-- Two-point secant approximation of any element of $\partial^\pm f(t_0)$ (`lmm:middleDeriv`). -/
theorem exists_seq_slope_tendsto_of_mem_semiDerivs {I : Set ℝ} {f : ℝ → ℝ} {t₀ v₀ : ℝ}
    (hI : Convex ℝ I) (hI_nt : I.Nontrivial) (ht₀ : t₀ ∈ I)
    (hr : t₀ ∈ rightTrim I → ∃ d, HasRightDerivAt f d t₀)
    (hl : t₀ ∈ leftTrim I → ∃ d, HasLeftDerivAt f d t₀) (hv₀ : v₀ ∈ semiDerivs f I t₀) :
    ∃ tPlus tMinus : ℕ → ℝ,
      (∀ n, tPlus n ∈ I) ∧ (∀ n, tMinus n ∈ I) ∧ (∀ n, tMinus n < tPlus n) ∧
        (∀ n, t₀ ∈ Icc (tMinus n) (tPlus n)) ∧
        Tendsto tPlus atTop (𝓝 t₀) ∧ Tendsto tMinus atTop (𝓝 t₀) ∧
        Tendsto (fun n ↦ (f (tPlus n) - f (tMinus n)) / (tPlus n - tMinus n)) atTop (𝓝 v₀) := by
  let S (v : ℝ) : Prop := ∃ tP tM : ℕ → ℝ, (∀ n, tP n ∈ I) ∧ (∀ n, tM n ∈ I) ∧
    (∀ n, tM n < tP n) ∧ (∀ n, t₀ ∈ Icc (tM n) (tP n)) ∧ Tendsto tP atTop (𝓝 t₀) ∧
    Tendsto tM atTop (𝓝 t₀) ∧ Tendsto (fun n ↦ (f (tP n) - f (tM n)) / (tP n - tM n)) atTop (𝓝 v)
  have h_lim_aux (c : ℝ) : Tendsto (fun n : ℕ ↦ t₀ + c / ((n : ℝ) + 2)) atTop (𝓝 t₀) := by
    simpa using tendsto_const_nhds.add (tendsto_inv_add_two_mul_const c)
  have of_right (hrt : t₀ ∈ rightTrim I) : S (rightDeriv f t₀) := by
    obtain ⟨_, hdR⟩ := hr hrt; obtain ⟨_, s₂, hs₂, hts₂⟩ := mem_rightTrim_iff.1 hrt
    let ε (n : ℕ) : ℝ := (s₂ - t₀) / ((n : ℝ) + 2)
    have hε n : 0 < ε n ∧ ε n ≤ s₂ - t₀ :=
      ⟨div_pos (sub_pos.2 hts₂) (by positivity), div_le_self (sub_pos.2 hts₂).le (by linarith)⟩
    exact ⟨fun n ↦ t₀ + ε n, fun _ ↦ t₀, fun n ↦ hI.ordConnected.out ht₀ hs₂
        ⟨by linarith [(hε n).1], by linarith [(hε n).2]⟩, fun _ ↦ ht₀,
      fun n ↦ by linarith [(hε n).1], fun n ↦ ⟨le_rfl, by linarith [(hε n).1]⟩,
      h_lim_aux (s₂ - t₀), tendsto_const_nhds,
      hdR.rightDeriv_eq ▸ tendsto_slope_trim (hasRightDerivAt_iff.1 hdR) self_notMem_Ioi
        (fun n ↦ by change t₀ < t₀ + ε n; linarith [(hε n).1]) (h_lim_aux (s₂ - t₀))⟩
  have of_left (hlt : t₀ ∈ leftTrim I) : S (leftDeriv f t₀) := by
    obtain ⟨_, hdL⟩ := hl hlt; obtain ⟨_, s₁, hs₁, hs₁t⟩ := mem_leftTrim_iff.1 hlt
    let ε (n : ℕ) : ℝ := (t₀ - s₁) / ((n : ℝ) + 2)
    have hε n : 0 < ε n ∧ ε n ≤ t₀ - s₁ :=
      ⟨div_pos (sub_pos.2 hs₁t) (by positivity), div_le_self (sub_pos.2 hs₁t).le (by linarith)⟩
    have hlim : Tendsto (fun n ↦ t₀ - ε n) atTop (𝓝 t₀) :=
      (h_lim_aux (-(t₀ - s₁))).congr fun n ↦ by dsimp [ε]; ring
    refine ⟨fun _ ↦ t₀, fun n ↦ t₀ - ε n, fun _ ↦ ht₀, fun n ↦ hI.ordConnected.out hs₁ ht₀
        ⟨by linarith [(hε n).2], by linarith [(hε n).1]⟩, fun n ↦ by linarith [(hε n).1],
      fun n ↦ ⟨by linarith [(hε n).1], le_rfl⟩, tendsto_const_nhds, hlim, ?_⟩
    rw [hdL.leftDeriv_eq]
    exact (tendsto_slope_trim (hasLeftDerivAt_iff.1 hdL) self_notMem_Iio
      (fun n ↦ by change t₀ - ε n < t₀; linarith [(hε n).1]) hlim).congr fun n ↦ by
        rw [sub_sub_cancel, sub_sub_cancel_left, div_neg, ← neg_div, neg_sub]
  by_cases hrt : t₀ ∈ rightTrim I
  · by_cases hlt : t₀ ∈ leftTrim I
    · rw [semiDerivs_of_mem_interiorInterval (mem_interiorInterval_iff.2 ⟨hlt, hrt⟩)] at hv₀
      obtain ⟨α, hα, hv_eq⟩ := exists_convex_comb_mem_Icc_min_max hv₀
      rcases hα.1.eq_or_lt with rfl | hp
      · exact (by linarith : leftDeriv f t₀ = v₀) ▸ of_left hlt
      rcases hα.2.eq_or_lt with rfl | ha
      · exact (by linarith : rightDeriv f t₀ = v₀) ▸ of_right hrt
      obtain ⟨_, hdR⟩ := hr hrt; obtain ⟨_, hdL⟩ := hl hlt
      obtain ⟨_, s₂, hs₂, hts₂⟩ := mem_rightTrim_iff.1 hrt
      obtain ⟨_, s₁, hs₁, hs₁t⟩ := mem_leftTrim_iff.1 hlt
      set δ := min (t₀ - s₁) (s₂ - t₀)
      have hδ : 0 < δ := lt_min (sub_pos.2 hs₁t) (sub_pos.2 hts₂)
      let ε (n : ℕ) : ℝ := δ / ((n : ℝ) + 2)
      have hε n : 0 < ε n ∧ ε n ≤ δ := ⟨div_pos hδ (by positivity), div_le_self hδ.le (by linarith)⟩
      let tP (n : ℕ) : ℝ := t₀ + α * ε n; let tM (n : ℕ) : ℝ := t₀ - (1 - α) * ε n
      have hdiff n : tP n - tM n = ε n := by dsimp [tP, tM]; ring
      have hp_lim : Tendsto tP atTop (𝓝 t₀) :=
        (h_lim_aux (α * δ)).congr fun n ↦ by dsimp [tP, ε]; ring
      have hm_lim : Tendsto tM atTop (𝓝 t₀) :=
        (h_lim_aux ((α - 1) * δ)).congr fun n ↦ by dsimp [tM, ε]; ring
      have hminR : δ ≤ s₂ - t₀ := min_le_right _ _; have hminL : δ ≤ t₀ - s₁ := min_le_left _ _
      refine ⟨tP, tM, fun n ↦ hI.ordConnected.out ht₀ hs₂ ⟨by nlinarith [hα.1, (hε n).1],
          by nlinarith [hα.2, (hε n).2, hminR]⟩,
        fun n ↦ hI.ordConnected.out hs₁ ht₀ ⟨by nlinarith [hα.1, (hε n).2, hminL],
          by nlinarith [hα.2, (hε n).1]⟩,
        fun n ↦ by rw [← sub_pos, hdiff]; exact (hε n).1,
        fun n ↦ ⟨by dsimp [tM]; nlinarith [hα.2, (hε n).1],
          by dsimp [tP]; nlinarith [hα.1, (hε n).1]⟩, hp_lim, hm_lim, ?_⟩
      rw [hv_eq, hdR.rightDeriv_eq, hdL.leftDeriv_eq]
      refine ((tendsto_const_nhds.mul (tendsto_slope_trim (hasRightDerivAt_iff.1 hdR)
          self_notMem_Ioi (fun n ↦ by change t₀ < t₀ + α * ε n; nlinarith [hp, (hε n).1])
          hp_lim)).add (tendsto_const_nhds.mul (tendsto_slope_trim (hasLeftDerivAt_iff.1 hdL)
          self_notMem_Iio (fun n ↦ by change t₀ - (1 - α) * ε n < t₀; nlinarith [ha, (hε n).1])
          hm_lim))).congr fun n ↦ by
        rw [hdiff]; dsimp [tP, tM]
        field_simp [hp.ne', (sub_pos.2 ha).ne', (hε n).1.ne']; ring
    · rw [semiDerivs_of_mem_rightTrim_not_leftTrim hrt hlt, mem_singleton_iff] at hv₀
      exact hv₀ ▸ of_right hrt
  · have hlt := mem_leftTrim_of_not_rightTrim hI_nt ht₀ hrt
    rw [semiDerivs_of_mem_leftTrim_not_rightTrim hlt hrt, mem_singleton_iff] at hv₀
    exact hv₀ ▸ of_left hlt

/-- Squaring identity for values of `inClassG s h`. -/
lemma inClassG_sq_eq {s h t x : ℝ} (hx : inClassG s h t = x) :
    (t - s) ^ 2 + h ^ 2 = x ^ 2 := by
  have := congrArg (· ^ 2) hx; rwa [inClassG_def, Real.sq_sqrt (by positivity)] at this

private lemma inClassG_solve_alg {t₁ t₂ x₁ x₂ : ℝ} (ht : t₁ ≠ t₂) :
    let δ := t₂ - t₁; let s := (t₂ ^ 2 - t₁ ^ 2 + x₁ ^ 2 - x₂ ^ 2) / (2 * δ)
    let disc := 2 * (x₁ ^ 2 + x₂ ^ 2) - δ ^ 2 - δ ^ (-2 : ℤ) * (x₁ ^ 2 - x₂ ^ 2) ^ 2
    (t₁ - s) ^ 2 + disc / 4 = x₁ ^ 2 ∧ (t₂ - s) ^ 2 + disc / 4 = x₂ ^ 2 ∧
      δ ^ 2 * disc = (δ ^ 2 - (x₁ - x₂) ^ 2) * ((x₁ + x₂) ^ 2 - δ ^ 2) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (rw [zpow_neg, show (t₂ - t₁) ^ (2 : ℕ) = (t₂ - t₁) ^ 2 from rfl]
     field_simp [sub_ne_zero.2 ht.symm]; ring)

/-- Explicit parameter recovery for two-point interpolation in $\mathcal{G}$ (`lmm:gconv:solve`).
-/
theorem inClassG_pair_params {t₁ t₂ x₁ x₂ s h : ℝ} (ht : t₁ ≠ t₂) (hh : 0 ≤ h)
    (h1 : inClassG s h t₁ = x₁) (h2 : inClassG s h t₂ = x₂) :
    s = (t₂ ^ 2 - t₁ ^ 2 + x₁ ^ 2 - x₂ ^ 2) / (2 * (t₂ - t₁)) ∧
      h = (1 / 2 : ℝ) * Real.sqrt (2 * (x₁ ^ 2 + x₂ ^ 2) - (t₂ - t₁) ^ 2 -
        (t₂ - t₁) ^ (-2 : ℤ) * (x₁ ^ 2 - x₂ ^ 2) ^ 2) := by
  have h1_sq := inClassG_sq_eq h1; have h2_sq := inClassG_sq_eq h2
  have hs : s = (t₂ ^ 2 - t₁ ^ 2 + x₁ ^ 2 - x₂ ^ 2) / (2 * (t₂ - t₁)) := by
    field_simp [sub_ne_zero.2 ht.symm]; linarith
  obtain ⟨h1_alg, -, -⟩ := inClassG_solve_alg (x₁ := x₁) (x₂ := x₂) ht
  have hh_sq : 4 * h ^ 2 = 2 * (x₁ ^ 2 + x₂ ^ 2) - (t₂ - t₁) ^ 2 -
      (t₂ - t₁) ^ (-2 : ℤ) * (x₁ ^ 2 - x₂ ^ 2) ^ 2 := by rw [← hs] at h1_alg; linarith
  exact ⟨hs, by rw [← hh_sq, show (4 : ℝ) * h ^ 2 = (2 * h) ^ 2 by ring,
    Real.sqrt_sq (by linarith)]; ring⟩

/-- Solvability criterion for interpolating two points by a function in $\mathcal{G}$
(`lmm:gconv:solve`). -/
theorem exists_inClassG_pair_iff {t₁ t₂ x₁ x₂ : ℝ}
    (ht : t₁ ≠ t₂) (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) :
    (∃ s h : ℝ, 0 ≤ h ∧ inClassG s h t₁ = x₁ ∧ inClassG s h t₂ = x₂) ↔
      |x₁ - x₂| ≤ |t₁ - t₂| ∧ |t₁ - t₂| ≤ x₁ + x₂ := by
  set disc := 2 * (x₁ ^ 2 + x₂ ^ 2) - (t₂ - t₁) ^ 2 - (t₂ - t₁) ^ (-2 : ℤ) * (x₁ ^ 2 - x₂ ^ 2) ^ 2
  obtain ⟨h1_alg, h2_alg, hdisc⟩ := inClassG_solve_alg (x₁ := x₁) (x₂ := x₂) ht
  constructor
  · rintro ⟨s, h, hh, h1, h2⟩
    obtain ⟨hs, -⟩ := inClassG_pair_params ht hh h1 h2; have h1_sq := inClassG_sq_eq h1
    have h4h : 0 ≤ (t₂ - t₁) ^ 2 * disc := by
      rw [← hs] at h1_alg; exact mul_nonneg (sq_nonneg _) (by linarith [sq_nonneg h])
    rw [hdisc] at h4h
    have hlo : (x₁ - x₂) ^ 2 ≤ (t₂ - t₁) ^ 2 := by
      by_contra! hlt
      exact absurd h4h (not_le.2 (mul_neg_of_neg_of_pos (sub_neg.2 hlt) (by nlinarith [hx₁, hx₂])))
    have hhi : (t₂ - t₁) ^ 2 ≤ (x₁ + x₂) ^ 2 := by
      by_contra! hgt
      exact absurd h4h (not_le.2 (mul_neg_of_pos_of_neg (by nlinarith [hx₁, hx₂]) (sub_neg.2 hgt)))
    exact ⟨by rw [← sq_le_sq]; linarith,
      by rw [← abs_of_nonneg (add_nonneg hx₁ hx₂), ← sq_le_sq]; linarith⟩
  · rintro ⟨h_lo, h_hi⟩
    have hdisc_nn : 0 ≤ disc := nonneg_of_mul_nonneg_right (hdisc ▸ mul_nonneg
      (sub_nonneg.2 (sq_le_sq.2 (by rwa [abs_sub_comm t₂ t₁])))
      (sub_nonneg.2 (sq_le_sq.2 (by rwa [abs_sub_comm t₂ t₁, abs_of_nonneg (add_nonneg hx₁ hx₂)]))))
      (sq_pos_of_ne_zero (sub_ne_zero.2 ht.symm))
    have hh_sq : ((1 / 2 : ℝ) * Real.sqrt disc) ^ 2 = disc / 4 := by
      rw [mul_pow, Real.sq_sqrt hdisc_nn]; ring
    exact ⟨_, (1 / 2 : ℝ) * Real.sqrt disc, mul_nonneg (by norm_num) (Real.sqrt_nonneg disc),
      by rw [inClassG_def, hh_sq, h1_alg, Real.sqrt_sq hx₁],
      by rw [inClassG_def, hh_sq, h2_alg, Real.sqrt_sq hx₂]⟩

/-- Criterion for the height parameter $h$ of an interpolating $\mathcal{G}$-function to vanish
(`lmm:gconv:solve`). -/
theorem height_eq_zero_iff {t₁ t₂ x₁ x₂ s h : ℝ}
    (ht : t₁ ≠ t₂) (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hh : 0 ≤ h)
    (h1 : inClassG s h t₁ = x₁) (h2 : inClassG s h t₂ = x₂) :
    h = 0 ↔ |t₂ - t₁| = |x₁ - x₂| ∨ |t₂ - t₁| = x₁ + x₂ := by
  set disc := 2 * (x₁ ^ 2 + x₂ ^ 2) - (t₂ - t₁) ^ 2 - (t₂ - t₁) ^ (-2 : ℤ) * (x₁ ^ 2 - x₂ ^ 2) ^ 2
  obtain ⟨hs, hh_eq⟩ := inClassG_pair_params ht hh h1 h2
  obtain ⟨h1_alg, -, hdisc⟩ := inClassG_solve_alg (x₁ := x₁) (x₂ := x₂) ht
  have h1_sq := inClassG_sq_eq h1
  rw [hh_eq, mul_eq_zero, or_iff_right (by norm_num),
    Real.sqrt_eq_zero (by rw [← hs] at h1_alg; linarith [sq_nonneg h]),
    show (disc = 0) ↔ (t₂ - t₁) ^ 2 * disc = 0 from
      (mul_eq_zero.trans (or_iff_right (pow_ne_zero 2 (sub_ne_zero.2 ht.symm)))).symm,
    hdisc, mul_eq_zero, sub_eq_zero, sub_eq_zero, eq_comm (a := (x₁ + x₂) ^ 2),
    sq_eq_sq_iff_abs_eq_abs, sq_eq_sq_iff_abs_eq_abs, abs_of_nonneg (add_nonneg hx₁ hx₂)]

/-- Strict positivity of `inClassG t₀ h s` persists on a neighborhood of `s`. -/
lemma eventually_inClassG_pos {t₀ h s : ℝ} (hpos : 0 < inClassG t₀ h s) :
    ∀ᶠ t in 𝓝 s, 0 < (t - t₀) ^ 2 + h ^ 2 := by
  rw [inClassG_def] at hpos
  exact (show Continuous (fun t : ℝ ↦ (t - t₀) ^ 2 + h ^ 2) by fun_prop).continuousAt.eventually
    (Ioi_mem_nhds (Real.sqrt_pos.1 hpos))

/-- First derivative of a positive function in $\mathcal{G}$ (`lmm:secondDerivInG`). -/
theorem hasDerivAt_inClassG {t₀ h s : ℝ} (hpos : 0 < inClassG t₀ h s) :
    HasDerivAt (inClassG t₀ h) ((s - t₀) / inClassG t₀ h s) s := by
  have hs_pos : 0 < (s - t₀) ^ 2 + h ^ 2 := by rw [inClassG_def] at hpos; exact Real.sqrt_pos.1 hpos
  rw [show inClassG t₀ h = fun t ↦ Real.sqrt ((t - t₀) ^ 2 + h ^ 2) from funext (inClassG_def t₀ h)]
  have hinner : HasDerivAt (fun t ↦ (t - t₀) ^ 2 + h ^ 2) (2 * (s - t₀)) s := by
    simpa using (((hasDerivAt_id s).sub_const t₀).fun_pow 2).add_const (h ^ 2)
  convert hinner.sqrt hs_pos.ne' using 1; dsimp; rw [← inClassG_def]; field_simp [hpos.ne']

/-- Second derivative of a positive function in $\mathcal{G}$ (`lmm:secondDerivInG`). -/
theorem hasDerivAt_deriv_inClassG {t₀ h s : ℝ} (hpos : 0 < inClassG t₀ h s) :
    HasDerivAt (deriv (inClassG t₀ h)) ((1 - deriv (inClassG t₀ h) s ^ 2) / inClassG t₀ h s) s := by
  have hderiv_ev : deriv (inClassG t₀ h) =ᶠ[𝓝 s] fun t ↦ (t - t₀) / inClassG t₀ h t :=
    (eventually_inClassG_pos hpos).mono fun _ ht ↦
      (hasDerivAt_inClassG (by rw [inClassG_def]; exact Real.sqrt_pos.2 ht)).deriv
  refine (((hasDerivAt_id' s).sub_const t₀).div (hasDerivAt_inClassG hpos)
    hpos.ne').congr_of_eventuallyEq hderiv_ev |>.congr_deriv ?_
  rw [(hasDerivAt_inClassG hpos).deriv]; field_simp [hpos.ne']

/-- Differential identity $g''(s) g(s) = 1 - g'(s)^2$ for positive $g \in \mathcal{G}$
(`lmm:secondDerivInG`). -/
theorem secondDeriv_mul_inClassG_eq {t₀ h s : ℝ} (hpos : 0 < inClassG t₀ h s) :
    deriv (deriv (inClassG t₀ h)) s * inClassG t₀ h s = 1 - deriv (inClassG t₀ h) s ^ 2 := by
  rw [(hasDerivAt_deriv_inClassG hpos).deriv, div_mul_cancel₀ _ hpos.ne']

/-! ### $\mathcal{G}$-convexity and characterization (§4.1) -/

/-- Every function `inClassG t₀ h` is everywhere nonnegative. -/
lemma inClassG_nonneg (t₀ h t : ℝ) : 0 ≤ inClassG t₀ h t := by
  rw [inClassG_def]; exact Real.sqrt_nonneg _

/-- At the vertex `t₀`, `inClassG t₀ h t₀ = h` whenever `0 ≤ h`. -/
lemma inClassG_self {t₀ h : ℝ} (hh : 0 ≤ h) : inClassG t₀ h t₀ = h := by
  rw [inClassG_def, sub_self, zero_pow two_ne_zero, zero_add, Real.sqrt_sq hh]

/-- Any nonnegative function on a subsingleton set is $\mathcal{G}$-convex there. -/
lemma isGConvexOn_of_not_nontrivial {I : Set ℝ} {f : ℝ → ℝ}
    (hf_nonneg : ∀ t ∈ I, 0 ≤ f t) (hnt : ¬ I.Nontrivial) : IsGConvexOn f I := by
  refine isGConvexOn_iff.2 fun t₀ ht₀ ↦ ⟨inClassG t₀ (f t₀),
    isInClassG_iff.2 ⟨t₀, f t₀, hf_nonneg t₀ ht₀, rfl⟩, inClassG_self (hf_nonneg t₀ ht₀),
    fun s hs ↦ ?_⟩
  obtain rfl : t₀ = s := by by_contra hne; exact hnt ⟨t₀, ht₀, s, hs, hne⟩
  exact (inClassG_self (hf_nonneg t₀ ht₀)).le

/-- Every generator `inClassG t₀ h` is `1`-Lipschitz on `ℝ`. -/
lemma lipschitzWith_one_inClassG (t₀ h : ℝ) : LipschitzWith 1 (inClassG t₀ h) := by
  refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, abs_le]
  have hle (a b : ℝ) : inClassG t₀ h a - inClassG t₀ h b ≤ |a - b| := by
    rw [sub_le_iff_le_add, inClassG_def, inClassG_def, Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hsq := Real.sq_sqrt (by positivity : 0 ≤ (b - t₀) ^ 2 + h ^ 2)
    have habs : (b - t₀) * (a - b) ≤ Real.sqrt ((b - t₀) ^ 2 + h ^ 2) * |a - b| :=
      (le_abs_self _).trans <| by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right
          (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg h]))
          (abs_nonneg _)
    nlinarith [sq_abs (a - b)]
  exact ⟨by have := hle t s; rw [abs_sub_comm] at this; linarith, hle s t⟩

/-- Every generator `inClassG t₀ h` is convex on `univ`. -/
lemma convexOn_univ_inClassG (t₀ h : ℝ) : ConvexOn ℝ univ (inClassG t₀ h) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, inClassG_def]; rw [Real.sqrt_le_iff]
  set A := Real.sqrt ((x - t₀) ^ 2 + h ^ 2); set B := Real.sqrt ((y - t₀) ^ 2 + h ^ 2)
  have hx := Real.sq_sqrt (by positivity : 0 ≤ (x - t₀) ^ 2 + h ^ 2)
  have hy := Real.sq_sqrt (by positivity : 0 ≤ (y - t₀) ^ 2 + h ^ 2)
  have hcs : (x - t₀) * (y - t₀) + h ^ 2 ≤ A * B := (abs_le_of_sq_le_sq' (by
    rw [mul_pow, hx, hy]; nlinarith [sq_nonneg (((x - t₀) - (y - t₀)) * h)])
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).2
  refine ⟨by positivity, ?_⟩
  rw [show (a * x + b * y - t₀) ^ 2 + h ^ 2 = (a * x + b * y - (a + b) * t₀) ^ 2 +
      (a + b) ^ 2 * h ^ 2 by rw [hab, one_mul, one_pow, one_mul],
    show (a * x + b * y - (a + b) * t₀) ^ 2 + (a + b) ^ 2 * h ^ 2 =
      a ^ 2 * A ^ 2 + b ^ 2 * B ^ 2 + 2 * (a * b) * ((x - t₀) * (y - t₀) + h ^ 2) by
        rw [hx, hy]; ring]
  nlinarith [mul_nonneg ha hb]

/-- Characterization of $\mathcal{G}$ as square roots of nonnegative monic quadratic polynomials
(`prp:gconv:set` (i)). -/
theorem isInClassG_iff_sqrt_quadratic {g : ℝ → ℝ} :
    IsInClassG g ↔ ∃ a b : ℝ, a ^ 2 / 4 ≤ b ∧ ∀ t, g t = Real.sqrt (t ^ 2 + a * t + b) := by
  rw [isInClassG_iff]; constructor
  · rintro ⟨t₀, h, -, rfl⟩
    exact ⟨-2 * t₀, t₀ ^ 2 + h ^ 2, by nlinarith [sq_nonneg h],
      fun t ↦ by rw [inClassG_def]; ring_nf⟩
  · rintro ⟨a, b, hab, hg⟩
    refine ⟨-a / 2, Real.sqrt (b - a ^ 2 / 4), Real.sqrt_nonneg _, funext fun t ↦ ?_⟩
    rw [hg t, inClassG_def, Real.sq_sqrt (sub_nonneg.2 hab)]; ring_nf

/-- Characterization of $\mathcal{G}$ as distances from a point to a unit-speed line in an inner
product space of dimension at least $2$ (`prp:gconv:set` (ii)). -/
theorem isInClassG_iff_dist_line_of_rank_ge_two {Q : Type*}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    (hdim : (2 : Cardinal) ≤ Module.rank ℝ Q) {g : ℝ → ℝ} :
    IsInClassG g ↔ ∃ y u v : Q, ‖v‖ = 1 ∧ ∀ t, g t = dist y (u + t • v) := by
  rw [isInClassG_iff]; constructor
  · rintro ⟨t₀, h, -, rfl⟩
    obtain ⟨v₀, hv₀⟩ := rank_pos_iff_exists_ne_zero.1
      ((by norm_num : (0 : Cardinal) < 2).trans_le hdim)
    set v : Q := ‖v₀‖⁻¹ • v₀; have hv_norm : ‖v‖ = 1 := norm_smul_inv_norm hv₀
    obtain ⟨w₀, hw₀⟩ : ∃ w₀ : Q, w₀ ∉ Submodule.span ℝ {v} := by
      by_contra! hall; have h2 : (2 : Cardinal) ≤ 1 := hdim.trans (by
        rw [← rank_top ℝ Q, ← Submodule.eq_top_iff'.2 hall]; exact (rank_span_le _).trans (by simp))
      norm_num at h2
    set w : Q := ‖w₀ - ⟪w₀, v⟫_ℝ • v‖⁻¹ • (w₀ - ⟪w₀, v⟫_ℝ • v)
    have hw_norm : ‖w‖ = 1 := norm_smul_inv_norm fun hz ↦ hw₀ (by
      rw [show w₀ = ⟪w₀, v⟫_ℝ • v from sub_eq_zero.1 hz]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_singleton v)))
    have hvw : ⟪v, w⟫_ℝ = 0 := by
      rw [real_inner_comm, real_inner_smul_left, inner_sub_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one, sub_self, mul_zero]
    refine ⟨t₀ • v + h • w, 0, v, hv_norm, fun t ↦ ?_⟩
    rw [zero_add, inClassG_def, dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _),
      show t₀ • v + h • w - t • v = (t₀ - t) • v + h • w by rw [sub_smul]; abel, norm_add_sq_real]
    simp only [norm_smul, Real.norm_eq_abs, hv_norm, hw_norm, mul_one, real_inner_smul_left,
      real_inner_smul_right, hvw, sq_abs]; ring_nf
  · rintro ⟨y, u, v, hv, hg⟩; set t₀ : ℝ := ⟪y - u, v⟫_ℝ; set w : Q := (y - u) - t₀ • v
    refine ⟨t₀, ‖w‖, norm_nonneg _, funext fun t ↦ ?_⟩
    have hwv : ⟪w, v⟫_ℝ = 0 := by
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hv,
        one_pow, mul_one, sub_self]
    rw [hg t, inClassG_def, dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _),
      show y - (u + t • v) = w + (t₀ - t) • v by dsimp [w]; rw [sub_smul]; abel, norm_add_sq_real]
    simp only [norm_smul, Real.norm_eq_abs, hv, mul_one, real_inner_smul_right, hwv, sq_abs]
    ring_nf

/-- Every element of $\mathcal{G}$ is $\mathcal{G}$-convex (`prp:gconv:elem` (i)). -/
theorem isGConvexOn_of_isInClassG {g : ℝ → ℝ} (hg : IsInClassG g) (I : Set ℝ) : IsGConvexOn g I :=
  isGConvexOn_iff.2 fun _ _ ↦ ⟨g, hg, rfl, fun _ _ ↦ le_rfl⟩

/-- Two functions in $\mathcal{G}$ agreeing at two distinct points are equal
(`prp:gconv:elem` (ii)). -/
theorem eq_of_isInClassG_eq_pair {g₁ g₂ : ℝ → ℝ} (hg₁ : IsInClassG g₁) (hg₂ : IsInClassG g₂)
    {s t : ℝ} (hst : s ≠ t) (hs : g₁ s = g₂ s) (ht : g₁ t = g₂ t) : g₁ = g₂ := by
  rcases isInClassG_iff.1 hg₁ with ⟨t₁, h₁, hh₁, rfl⟩
  rcases isInClassG_iff.1 hg₂ with ⟨t₂, h₂, hh₂, rfl⟩
  have hs1 := inClassG_sq_eq hs; rw [inClassG_def, Real.sq_sqrt (by positivity)] at hs1
  have ht1 := inClassG_sq_eq ht; rw [inClassG_def, Real.sq_sqrt (by positivity)] at ht1
  obtain rfl : t₁ = t₂ := sub_eq_zero.1 ((mul_eq_zero.1
    (by linarith : (t - s) * (t₁ - t₂) = 0)).resolve_left (sub_ne_zero.2 hst.symm))
  obtain rfl : h₁ = h₂ := by nlinarith [hh₁, hh₂]
  rfl

/-- Two functions in $\mathcal{G}$ cannot cross twice (`prp:gconv:elem` (iii)). -/
theorem eq_of_isInClassG_wiggle {g₁ g₂ : ℝ → ℝ} (hg₁ : IsInClassG g₁) (hg₂ : IsInClassG g₂)
    {r s t : ℝ} (hrs : r < s) (hst : s < t)
    (hr : g₁ r ≤ g₂ r) (hs : g₂ s ≤ g₁ s) (ht : g₁ t ≤ g₂ t) : g₁ = g₂ := by
  rcases isInClassG_iff.1 hg₁ with ⟨t₁, h₁, _, rfl⟩
  rcases isInClassG_iff.1 hg₂ with ⟨t₂, h₂, _, rfl⟩
  let φ (x : ℝ) : ℝ := inClassG t₂ h₂ x ^ 2 - inClassG t₁ h₁ x ^ 2
  have hφ x : φ x = 2 * (t₁ - t₂) * x + (t₂ ^ 2 + h₂ ^ 2 - t₁ ^ 2 - h₁ ^ 2) := by
    dsimp [φ]; rw [inClassG_def, inClassG_def, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]; ring
  have hrt_pos : 0 < t - r := sub_pos.2 (hrs.trans hst); set θ : ℝ := (t - s) / (t - r)
  have hθ : 0 < θ := div_pos (sub_pos.2 hst) hrt_pos
  have h1θ : 0 < 1 - θ := by rw [sub_pos, div_lt_one hrt_pos]; linarith
  have hcomb : φ s = θ * φ r + (1 - θ) * φ t := by
    rw [hφ s, hφ r, hφ t, show s = θ * r + (1 - θ) * t by dsimp [θ]; field_simp [hrt_pos.ne']; ring]
    ring
  have hnn₁ x := inClassG_nonneg t₁ h₁ x; have hnn₂ x := inClassG_nonneg t₂ h₂ x
  have h0 : φ r = 0 ∧ φ t = 0 := by
    have : 0 ≤ φ r := by dsimp [φ]; nlinarith [hnn₁ r, hnn₂ r]
    have : φ s ≤ 0 := by dsimp [φ]; nlinarith [hnn₁ s, hnn₂ s]
    have : 0 ≤ φ t := by dsimp [φ]; nlinarith [hnn₁ t, hnn₂ t]
    exact ⟨by nlinarith, by nlinarith⟩
  exact eq_of_isInClassG_eq_pair hg₁ hg₂ (hrs.trans hst).ne
    (by dsimp [φ] at h0; nlinarith [hnn₁ r, hnn₂ r])
    (by dsimp [φ] at h0; nlinarith [hnn₁ t, hnn₂ t])

/-- Existence of a function in $\mathcal{G}$ taking prescribed values at two distinct points
(`prp:gconv:elem` (iv)). -/
theorem exists_isInClassG_eq_pair {t₁ t₂ x₁ x₂ : ℝ} (ht : t₁ ≠ t₂) (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂)
    (hdiff : |x₁ - x₂| ≤ |t₁ - t₂|) (hsum : |t₁ - t₂| ≤ x₁ + x₂) :
    ∃ g, IsInClassG g ∧ g t₁ = x₁ ∧ g t₂ = x₂ := by
  obtain ⟨s, h, hh, h1, h2⟩ := (exists_inClassG_pair_iff ht hx₁ hx₂).2 ⟨hdiff, hsum⟩
  exact ⟨inClassG s h, isInClassG_iff.2 ⟨s, h, hh, rfl⟩, h1, h2⟩

/-- Function form of two-point interpolation in $\mathcal{G}$ for $1$-Lipschitz nonnegative
functions (`prp:gconv:elem` (iv)). -/
theorem exists_isInClassG_eq_pair_of_lipschitz {I : Set ℝ} {f : ℝ → ℝ}
    (hf_lip : LipschitzOnWith 1 f I) (hf_nonneg : ∀ t ∈ I, 0 ≤ f t)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) (hsum : |t₁ - t₂| ≤ f t₁ + f t₂) :
    ∃ g, IsInClassG g ∧ g t₁ = f t₁ ∧ g t₂ = f t₂ := by
  by_cases heq : t₁ = t₂
  · subst heq; exact ⟨inClassG t₁ (f t₁), isInClassG_iff.2 ⟨t₁, f t₁, hf_nonneg t₁ ht₁, rfl⟩,
      inClassG_self (hf_nonneg t₁ ht₁), inClassG_self (hf_nonneg t₁ ht₁)⟩
  · exact exists_isInClassG_eq_pair heq (hf_nonneg t₁ ht₁) (hf_nonneg t₂ ht₂)
      (by simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using
        hf_lip.dist_le_mul t₁ ht₁ t₂ ht₂) hsum

/-- Every $\mathcal{G}$-convex function is nonnegative (`prp:gconv:fun` (i)). -/
theorem nonneg_of_isGConvexOn {I : Set ℝ} {f : ℝ → ℝ} (hf : IsGConvexOn f I) :
    ∀ t ∈ I, 0 ≤ f t := fun t ht ↦ by
  obtain ⟨g, hg, hgt, -⟩ := (isGConvexOn_iff.1 hf) t ht
  rcases isInClassG_iff.1 hg with ⟨t₀, h, _, rfl⟩; rw [← hgt]; exact inClassG_nonneg t₀ h t

/-- Every $\mathcal{G}$-convex function is $1$-Lipschitz (`prp:gconv:fun` (ii)). -/
theorem lipschitzOnWith_one_of_isGConvexOn {I : Set ℝ} {f : ℝ → ℝ} (hf : IsGConvexOn f I) :
    LipschitzOnWith 1 f I := by
  refine LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
  have hle {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) : f b - f a ≤ |b - a| := by
    obtain ⟨g, hg, _, hle_g⟩ := (isGConvexOn_iff.1 hf) b hb
    rcases isInClassG_iff.1 hg with ⟨t₀, h, _, rfl⟩
    have hlip := (lipschitzWith_one_inClassG t₀ h).dist_le_mul b a
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at hlip
    exact (by linarith [hle_g a ha] : f b - f a ≤ inClassG t₀ h b - inClassG t₀ h a).trans
      ((le_abs_self _).trans hlip)
  rcases le_total (f t₁) (f t₂) with h12 | h21
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h12), abs_sub_comm]; exact hle ht₁ ht₂
  · rw [abs_of_nonneg (sub_nonneg.2 h21)]; exact hle ht₂ ht₁

/-- For any $\mathcal{G}$-convex function $f$ on $I$, $f(t_1) + f(t_2) \ge |t_1 - t_2|$
(`prp:gconv:fun` (iv)). -/
theorem abs_sub_le_add_of_isGConvexOn {I : Set ℝ} {f : ℝ → ℝ} (hf : IsGConvexOn f I)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) : |t₁ - t₂| ≤ f t₁ + f t₂ := by
  obtain ⟨g, hg, _, hle⟩ := (isGConvexOn_iff.1 hf) t₁ ht₁
  by_cases h12 : t₁ = t₂
  · subst h12; rw [sub_self, abs_zero]; linarith [nonneg_of_isGConvexOn hf t₁ ht₁]
  · rcases isInClassG_iff.1 hg with ⟨s, h, hh, rfl⟩
    have hpair := (exists_inClassG_pair_iff h12 (inClassG_nonneg s h t₁)
      (inClassG_nonneg s h t₂)).1 ⟨s, h, hh, rfl, rfl⟩
    linarith [hpair.2, hle t₂ ht₂]

/-- A $\mathcal{G}$-convex function vanishing at $t_0 \in I$ equals $t \mapsto |t - t_0|$ on $I$
(`prp:gconv:fun` (v)). -/
theorem eq_abs_sub_of_isGConvexOn_eq_zero {I : Set ℝ} {f : ℝ → ℝ} (hf : IsGConvexOn f I)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hf0 : f t₀ = 0) : ∀ t ∈ I, f t = |t - t₀| := fun t ht ↦ by
  have hlip := (lipschitzOnWith_one_of_isGConvexOn hf).dist_le_mul t ht t₀ ht₀
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, hf0, sub_zero] at hlip
  exact le_antisymm ((le_abs_self _).trans hlip)
    (by linarith [abs_sub_le_add_of_isGConvexOn hf ht ht₀])

/-- Remark after `def:Fconvex` (`sec_distfun.tex:15`): if $\mathcal{F}$ is the set of affine
functions on $\mathbb{R}$, then on any open interval $I$, $\mathcal{F}$-convexity is equivalent to
convexity. -/
theorem isFConvex_affine_iff_convexOn_of_isOpen {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) {f : ℝ → ℝ} :
    IsFConvex {g : ℝ → ℝ | ∃ a b : ℝ, ∀ t, g t = a * t + b} f I ↔ ConvexOn ℝ I f := by
  constructor
  · intro hf
    refine ⟨hI_conv, fun x hx y hy a b ha hb hab ↦ ?_⟩
    set z : ℝ := a • x + b • y
    have hz : z ∈ I := hI_conv hx hy ha hb hab
    obtain ⟨g, ⟨c, d, hg_eq⟩, hgz, hgle⟩ := (isFConvex_iff.1 hf) z hz
    have hzx : c * x + d ≤ f x := by simpa [hg_eq] using hgle x hx
    have hzy : c * y + d ≤ f y := by simpa [hg_eq] using hgle y hy
    have hzz : f z = c * z + d := by rw [← hgz, hg_eq]
    have hcd : a * (c * x + d) + b * (c * y + d) = c * z + d := by
      simp only [z, smul_eq_mul]
      calc a * (c * x + d) + b * (c * y + d)
          = c * (a * x + b * y) + (a + b) * d := by ring
        _ = c * (a * x + b * y) + d := by rw [hab, one_mul]
    simp only [smul_eq_mul]
    nlinarith
  · intro hf
    rw [isFConvex_iff]
    intro t₀ ht₀
    obtain ⟨r₀, hr₀_I, hr₀_lt⟩ : ∃ r₀ ∈ I, r₀ < t₀ := by
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hI_open t₀ ht₀
      refine ⟨t₀ - ε / 2, hball ?_, by linarith⟩
      rw [Metric.mem_ball, Real.dist_eq, show (t₀ - ε / 2) - t₀ = -(ε / 2) by ring,
        abs_neg, abs_of_pos (half_pos hε)]
      linarith
    obtain ⟨s₀, hs₀_I, hs₀_gt⟩ : ∃ s₀ ∈ I, t₀ < s₀ := by
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hI_open t₀ ht₀
      refine ⟨t₀ + ε / 2, hball ?_, by linarith⟩
      rw [Metric.mem_ball, Real.dist_eq, show (t₀ + ε / 2) - t₀ = ε / 2 by ring,
        abs_of_pos (half_pos hε)]
      linarith
    let S : Set ℝ := {q : ℝ | ∃ r ∈ I, r < t₀ ∧ q = (f t₀ - f r) / (t₀ - r)}
    have hS_ne : S.Nonempty := ⟨(f t₀ - f r₀) / (t₀ - r₀), r₀, hr₀_I, hr₀_lt, rfl⟩
    have hle_slope : ∀ r ∈ I, r < t₀ → ∀ s ∈ I, t₀ < s →
        (f t₀ - f r) / (t₀ - r) ≤ (f s - f t₀) / (s - t₀) := fun r hr hrt s hs hts ↦ by
      have hrs : 0 < s - r := sub_pos.2 (hrt.trans hts)
      have ha : 0 ≤ (s - t₀) / (s - r) := div_nonneg (sub_pos.2 hts).le hrs.le
      have hb : 0 ≤ (t₀ - r) / (s - r) := div_nonneg (sub_pos.2 hrt).le hrs.le
      have hab : (s - t₀) / (s - r) + (t₀ - r) / (s - r) = 1 := by
        field_simp [hrs.ne']; ring
      have hcomb : ((s - t₀) / (s - r)) • r + ((t₀ - r) / (s - r)) • s = t₀ := by
        simp only [smul_eq_mul]; field_simp [hrs.ne']; ring
      have hc := hf.2 hr hs ha hb hab
      rw [hcomb] at hc
      simp only [smul_eq_mul] at hc
      have hmul : (f t₀ - f r) * (s - t₀) ≤ (f s - f t₀) * (t₀ - r) := by
        have hc' := mul_le_mul_of_nonneg_right hc hrs.le
        field_simp [hrs.ne'] at hc'
        linarith
      exact (div_le_div_iff₀ (sub_pos.2 hrt) (sub_pos.2 hts)).2 hmul
    have hS_bdd : BddAbove S := ⟨(f s₀ - f t₀) / (s₀ - t₀), by
      rintro q ⟨r, hr, hrt, rfl⟩; exact hle_slope r hr hrt s₀ hs₀_I hs₀_gt⟩
    set m : ℝ := sSup S
    refine ⟨fun t ↦ m * (t - t₀) + f t₀, ⟨m, f t₀ - m * t₀, fun t ↦ by ring⟩,
      by simp, fun t ht ↦ ?_⟩
    rcases lt_trichotomy t t₀ with hlt | rfl | hgt
    · have hm_ge : (f t₀ - f t) / (t₀ - t) ≤ m := le_csSup hS_bdd ⟨t, ht, hlt, rfl⟩
      have hmul : f t₀ - f t ≤ m * (t₀ - t) := (div_le_iff₀ (sub_pos.2 hlt)).1 hm_ge
      linarith
    · simp
    · have hm_le : m ≤ (f t - f t₀) / (t - t₀) := by
        refine csSup_le hS_ne ?_
        rintro q ⟨r, hr, hrt, rfl⟩
        exact hle_slope r hr hrt t ht hgt
      have hmul : m * (t - t₀) ≤ f t - f t₀ := (le_div_iff₀ (sub_pos.2 hgt)).1 hm_le
      linarith

/-- Boundary caveat for the affine $\mathcal{F}$-convexity remark (`sec_distfun.tex:15`):
$f(t) = -\sqrt{t}$ is convex on the closed interval $[0, 1]$, yet fails to be affine
$\mathcal{F}$-convex at the boundary point $t_0 = 0$. -/
theorem not_isFConvex_affine_neg_sqrt_Icc :
    ConvexOn ℝ (Icc (0 : ℝ) 1) (fun t ↦ -Real.sqrt t) ∧
      ¬ IsFConvex {g : ℝ → ℝ | ∃ a b : ℝ, ∀ t, g t = a * t + b} (fun t ↦ -Real.sqrt t)
        (Icc (0 : ℝ) 1) := by
  have hsqrt_conc : ConcaveOn ℝ (Icc (0 : ℝ) 1) Real.sqrt := by
    refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hsqrt_le : a * Real.sqrt x + b * Real.sqrt y ≤ Real.sqrt (a * x + b * y) := by
      have hsq : (a * Real.sqrt x + b * Real.sqrt y) ^ 2 ≤ a * x + b * y := by
        have hx0 : 0 ≤ x := hx.1
        have hy0 : 0 ≤ y := hy.1
        have h1 : (a * Real.sqrt x + b * Real.sqrt y) ^ 2 =
            a ^ 2 * x + b ^ 2 * y + 2 * a * b * (Real.sqrt x * Real.sqrt y) := by
          ring_nf; rw [Real.sq_sqrt hx0, Real.sq_sqrt hy0]
        have h2 : 2 * Real.sqrt x * Real.sqrt y ≤ x + y := by
          nlinarith [sq_nonneg (Real.sqrt x - Real.sqrt y), Real.sq_sqrt hx0, Real.sq_sqrt hy0]
        nlinarith [mul_nonneg ha hb]
      exact Real.le_sqrt_of_sq_le hsq
    simpa [smul_eq_mul] using hsqrt_le
  refine ⟨hsqrt_conc.neg, fun hf ↦ ?_⟩
  obtain ⟨g, ⟨a, b, hg_eq⟩, hg0, hgle⟩ := (isFConvex_iff.1 hf) 0 (left_mem_Icc.2 zero_le_one)
  have hb : b = 0 := by
    have h0 := hg0
    rw [hg_eq 0, mul_zero, zero_add] at h0
    simpa using h0
  obtain ⟨n, hn⟩ := exists_nat_gt (|a| + 1)
  have hn_pos : (0 : ℝ) < n := by linarith [abs_nonneg a]
  set t : ℝ := 1 / (n : ℝ) ^ 2
  have ht_mem : t ∈ Icc (0 : ℝ) 1 := ⟨by positivity, by
    rw [div_le_one (sq_pos_of_pos hn_pos)]
    have hn1 : (1 : ℝ) ≤ n := by linarith [abs_nonneg a]
    nlinarith⟩
  have hle := hgle t ht_mem
  rw [hg_eq t, hb, add_zero] at hle
  have hsqrt_t : Real.sqrt t = 1 / (n : ℝ) := by
    dsimp [t]; rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hn_pos.le]
  rw [hsqrt_t] at hle
  have hna : a * (1 / (n : ℝ) ^ 2) ≤ -(1 / (n : ℝ)) := hle
  have hmul : a / (n : ℝ) ≤ -1 := by
    have := mul_le_mul_of_nonneg_right hna hn_pos.le
    field_simp [hn_pos.ne'] at this ⊢
    exact this
  have hneg_a : -(n : ℝ) < a := by linarith [neg_le_abs a]
  have : -1 < a / (n : ℝ) := by rw [lt_div_iff₀ hn_pos]; linarith
  linarith

end

end Papers.arxiv_2310_13668
