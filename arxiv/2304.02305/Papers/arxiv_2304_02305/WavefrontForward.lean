module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Berti, Andrea Corli, Luisa Malaguti,
   "The role of convection in the existence of wavefronts for biased movements",
   arXiv:2304.02305, https://arxiv.org/abs/2304.02305. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02305.Defs

import Papers.arxiv_2304_02305.BVPSubproblems
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Forward Reduction from the Singular BVP to Wavefront Profiles

This module proves the forward reduction from a solution `z` of the singular first-order boundary
value problem on `[0, 1]` to a decreasing wavefront profile `φ` normalized by `φ 0 = γ` and
`deriv φ 0 = z γ / D γ`, under standard Lean axioms.

## Main declarations

- `exists_isWavefront_of_isSingularBVP`: constructs a decreasing wavefront profile `φ` from any
  solution `z` of the singular first-order BVP on `[0, 1]`.

## Source correspondence

Formalizes the forward direction of the wavefront–BVP equivalence in Section 3 (`\label{s:tools}`,
Theorem `\ref{t:solvability}`) of `BCM5-arxiv-april2023.tex` (`arXiv:2304.02305v1`).

## Formalization notes

None.
-/

public section

noncomputable section

open Filter intervalIntegral MeasureTheory Set Topology

namespace Papers.arxiv_2304_02305

/-! ## Section 1: Private Analytical Helpers -/

private lemma derivWithin_f_continuousOn {α γ β : ℝ} {f D g : ℝ → ℝ}
    (hfb : IsForwardBackwardBistable α γ β f D g) :
    ContinuousOn (derivWithin f (Icc 0 1)) (Icc 0 1) :=
  (isForwardBackwardBistable_iff.mp hfb).2.2.2.2.1.continuousOn_derivWithin
    (uniqueDiffOn_Icc zero_lt_one) le_rfl

private lemma derivWithin_f_eq_deriv {f : ℝ → ℝ} {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    derivWithin f (Icc 0 1) u = deriv f u :=
  derivWithin_of_mem_nhds (Icc_mem_nhds hu.1 hu.2)

private lemma continuousOn_const_sub {c : ℝ} {s : Set ℝ} :
    ContinuousOn (fun t : ℝ ↦ c - t) s :=
  continuousOn_const.sub continuousOn_id

private lemma exists_abs_le_mul_dist_of_contDiffOn {F : ℝ → ℝ} {p : ℝ}
    (hF : ContDiffOn ℝ 1 F (Icc (0 : ℝ) 1)) (hp : p ∈ Icc (0 : ℝ) 1) (hFp : F p = 0) :
    ∃ L ≥ 0, ∀ u ∈ Icc (0 : ℝ) 1, |F u| ≤ L * |u - p| := by
  have hd_cont : ContinuousOn (derivWithin F (Icc 0 1)) (Icc 0 1) :=
    hF.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hd_cont
  refine ⟨max M 0, le_max_right M 0, fun u hu ↦ ?_⟩
  rcases eq_or_ne u p with rfl | hne
  · simp [hFp]
  · have hbound : ∀ {a b : ℝ}, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → a < b →
        |F b - F a| ≤ max M 0 * (b - a) := fun {a b} ha hb hab ↦ by
      have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha.1 hb.2
      obtain ⟨t, ht, hslope⟩ := exists_hasDerivAt_eq_slope F (deriv F) hab
        (hF.continuousOn.mono hsub) fun x hx ↦
          ((hF.differentiableOn one_ne_zero).differentiableAt
            (Icc_mem_nhds (ha.1.trans_lt hx.1) (hx.2.trans_le hb.2))).hasDerivAt
      have ht_ioo : t ∈ Ioo (0 : ℝ) 1 := ⟨ha.1.trans_lt ht.1, ht.2.trans_le hb.2⟩
      have hdt : |deriv F t| ≤ max M 0 := by
        rw [← derivWithin_of_mem_nhds (Icc_mem_nhds ht_ioo.1 ht_ioo.2)]
        have hM_t : |derivWithin F (Icc 0 1) t| ≤ M := by
          simpa [Real.norm_eq_abs] using hM t (Ioo_subset_Icc_self ht_ioo)
        exact hM_t.trans (le_max_left M 0)
      have heq : F b - F a = deriv F t * (b - a) := by
        have h1 := hslope.symm
        rwa [div_eq_iff (sub_pos.mpr hab).ne'] at h1
      rw [heq, abs_mul, abs_of_pos (sub_pos.mpr hab)]
      exact mul_le_mul_of_nonneg_right hdt (sub_pos.mpr hab).le
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hb := hbound hu hp hlt
      rw [hFp, zero_sub, abs_neg] at hb
      rwa [abs_of_neg (sub_neg.mpr hlt), neg_sub]
    · have hb := hbound hp hu hgt
      rw [hFp, sub_zero] at hb
      rwa [abs_of_pos (sub_pos.mpr hgt)]

private lemma intervalIntegrable_of_pos_bound_left {σ₁ φ₀ : ℝ} {F : ℝ → ℝ}
    (hσ : σ₁ < φ₀) (hcont : ContinuousOn F (Ioc σ₁ φ₀))
    (hnn : ∀ u ∈ Ioc σ₁ φ₀, 0 ≤ F u)
    (hbdd : ∃ C : ℝ, ∀ a ∈ Ioo σ₁ φ₀, ∫ u in a..φ₀, F u ≤ C) :
    IntervalIntegrable F volume σ₁ φ₀ := by
  obtain ⟨C, hC⟩ := hbdd
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hσ.le]
  let a : ℕ → ℝ := fun n ↦ σ₁ + (φ₀ - σ₁) / (2 * ((n : ℝ) + 1))
  have ha_mem : ∀ n : ℕ, a n ∈ Ioo σ₁ φ₀ := fun n ↦ by
    have hpos : 0 < (φ₀ - σ₁) / (2 * ((n : ℝ) + 1)) :=
      div_pos (sub_pos.mpr hσ) (by positivity)
    have hlt : (φ₀ - σ₁) / (2 * ((n : ℝ) + 1)) < φ₀ - σ₁ := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ((n : ℝ) + 1))]
      nlinarith [sub_pos.mpr hσ, Nat.cast_nonneg (α := ℝ) n]
    exact ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩
  have hfi : ∀ n : ℕ, IntegrableOn F (Ioc (a n) φ₀) := fun n ↦
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (ha_mem n).2.le).mp
      ((hcont.mono (Icc_subset_Ioc_left (ha_mem n).1)).intervalIntegrable_of_Icc (ha_mem n).2.le)
  have htend : Tendsto a atTop (𝓝 σ₁) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hzero : Tendsto (fun n : ℕ ↦ (φ₀ - σ₁) / (2 * ((n : ℝ) + 1))) atTop (𝓝 0) := by
      have hmul : Tendsto (fun n : ℕ ↦ ((φ₀ - σ₁) / 2) * ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
        simpa using hinv.const_mul ((φ₀ - σ₁) / 2)
      exact hmul.congr fun n ↦ by rw [div_eq_mul_inv, mul_assoc, ← mul_inv, ← div_eq_mul_inv]
    simpa using (tendsto_const_nhds (x := σ₁)).add hzero
  refine integrableOn_Ioc_of_intervalIntegral_norm_bounded_left (I := C) hfi htend ?_
  filter_upwards with n
  have hnorm : ∀ u ∈ Ioc (a n) φ₀, ‖F u‖ = F u := fun u hu ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn u ⟨(ha_mem n).1.trans hu.1, hu.2⟩)]
  rw [setIntegral_congr_fun measurableSet_Ioc hnorm,
    ← intervalIntegral.integral_of_le (ha_mem n).2.le]
  exact hC (a n) (ha_mem n)

private lemma const_of_const_on_three_intervals {x₁ x₂ : ℝ} {H : ℝ → ℝ}
    (hH : Continuous H) (hx : x₁ < x₂)
    (h1 : ∀ a < x₁, ∀ b < x₁, H b = H a)
    (h2 : ∀ a ∈ Ioo x₁ x₂, ∀ b ∈ Ioo x₁ x₂, H b = H a)
    (h3 : ∀ a > x₂, ∀ b > x₂, H b = H a) :
    ∀ a b : ℝ, H b = H a := by
  have hleft : ∀ a < x₁, H a = H x₁ := fun a ha ↦ by
    have ht1 : Tendsto H (𝓝[<] x₁) (𝓝 (H x₁)) :=
      (hH.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto H (𝓝[<] x₁) (𝓝 (H a)) :=
      tendsto_const_nhds.congr'
        (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy ↦ (h1 a ha y hy).symm)
    exact tendsto_nhds_unique ht2 ht1
  have hmid_l : ∀ a ∈ Ioo x₁ x₂, H a = H x₁ := fun a ha ↦ by
    have ht1 : Tendsto H (𝓝[>] x₁) (𝓝 (H x₁)) :=
      (hH.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto H (𝓝[>] x₁) (𝓝 (H a)) :=
      tendsto_const_nhds.congr'
        (Filter.eventually_of_mem (Ioo_mem_nhdsGT hx) fun y hy ↦ (h2 a ha y hy).symm)
    exact tendsto_nhds_unique ht2 ht1
  have hmid_r : ∀ a ∈ Ioo x₁ x₂, H a = H x₂ := fun a ha ↦ by
    have ht1 : Tendsto H (𝓝[<] x₂) (𝓝 (H x₂)) :=
      (hH.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto H (𝓝[<] x₂) (𝓝 (H a)) :=
      tendsto_const_nhds.congr'
        (Filter.eventually_of_mem (Ioo_mem_nhdsLT hx) fun y hy ↦ (h2 a ha y hy).symm)
    exact tendsto_nhds_unique ht2 ht1
  have hright : ∀ a > x₂, H a = H x₂ := fun a ha ↦ by
    have ht1 : Tendsto H (𝓝[>] x₂) (𝓝 (H x₂)) :=
      (hH.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto H (𝓝[>] x₂) (𝓝 (H a)) :=
      tendsto_const_nhds.congr'
        (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy ↦ (h3 a ha y hy).symm)
    exact tendsto_nhds_unique ht2 ht1
  have hm : (x₁ + x₂) / 2 ∈ Ioo x₁ x₂ := ⟨by linarith, by linarith⟩
  have hx12 : H x₂ = H x₁ := (hmid_r _ hm).symm.trans (hmid_l _ hm)
  have hall : ∀ a : ℝ, H a = H x₁ := fun a ↦ by
    rcases lt_trichotomy a x₁ with hlt | rfl | hgt
    · exact hleft a hlt
    · rfl
    · rcases lt_trichotomy a x₂ with hlt2 | rfl | hgt2
      · exact hmid_l a ⟨hgt, hlt2⟩
      · exact hx12
      · exact (hright a hgt2).trans hx12
  intro a b; rw [hall b, hall a]

private lemma isSingularSubSol_sub1_of_z {α γ β c : ℝ} {f D g z : ℝ → ℝ}
    (hfb : IsForwardBackwardBistable α γ β f D g)
    (hcont : ContinuousOn z (Icc 0 α))
    (hspec : ∀ u ∈ Ioo 0 α, z u < 0 ∧ HasDerivAt z (deriv f u - c - D u * g u / z u) u) :
    IsSingularSubSol 0 α (hSub1 α f) (QSub1 α D g) (-c) (fun t ↦ z (α - t)) := by
  have h := isForwardBackwardBistable_iff.mp hfb
  have hα1 : α < 1 := h.2.1.trans (h.2.2.1.trans h.2.2.2.1)
  rw [IsSingularSubSol_iff]
  refine ⟨hcont.comp continuousOn_const_sub
    (fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩), fun t ht ↦ ?_⟩
  have hu : α - t ∈ Ioo 0 α := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨(hspec (α - t) hu).1, ?_⟩
  have hd := (hspec (α - t) hu).2.comp t (by simpa using (hasDerivAt_id t).const_sub α)
  have hval : (deriv f (α - t) - c - D (α - t) * g (α - t) / z (α - t)) * (-1) =
      hSub1 α f t - (-c) - QSub1 α D g t / z (α - t) := by
    rw [hSub1_def, QSub1_def, DSub1_def, gSub1_def,
      derivWithin_f_eq_deriv ⟨hu.1, hu.2.trans hα1⟩]; ring
  rwa [hval] at hd

private lemma isSingularSubSol_sub2_of_z {α γ β c : ℝ} {f D g z : ℝ → ℝ}
    (hfb : IsForwardBackwardBistable α γ β f D g)
    (hcont : ContinuousOn z (Icc α γ))
    (hspec : ∀ u ∈ Ioo α γ, 0 < z u ∧ HasDerivAt z (deriv f u - c - D u * g u / z u) u) :
    IsSingularSubSol α γ (hSub2 f) (QSub2 D g) (-c) (fun t ↦ -z t) := by
  have h := isForwardBackwardBistable_iff.mp hfb
  have hγ1 : γ < 1 := h.2.2.1.trans h.2.2.2.1
  rw [IsSingularSubSol_iff]
  refine ⟨hcont.neg, fun t ht ↦ ⟨neg_lt_zero.mpr (hspec t ht).1, ?_⟩⟩
  have hd := (hspec t ht).2.neg
  have hval : -(deriv f t - c - D t * g t / z t) =
      hSub2 f t - (-c) - QSub2 D g t / (-z t) := by
    rw [hSub2_def, QSub2_def, DSub2_def, gSub2_def, neg_mul_neg,
      derivWithin_f_eq_deriv ⟨h.1.trans ht.1, ht.2.trans hγ1⟩, div_neg]; ring
  rwa [hval] at hd

private lemma isSingularSubSol_sub3_of_z {α γ β c : ℝ} {f D g z : ℝ → ℝ}
    (hfb : IsForwardBackwardBistable α γ β f D g)
    (hcont : ContinuousOn z (Icc γ β))
    (hspec : ∀ u ∈ Ioo γ β, 0 < z u ∧ HasDerivAt z (deriv f u - c - D u * g u / z u) u) :
    IsSingularSubSol γ β (hSub3 γ β f) (QSub3 γ β D g) c (fun t ↦ -z (γ + β - t)) := by
  have h := isForwardBackwardBistable_iff.mp hfb
  have h0γ : 0 < γ := h.1.trans h.2.1
  rw [IsSingularSubSol_iff]
  refine ⟨(hcont.comp continuousOn_const_sub
    (fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩)).neg, fun t ht ↦ ?_⟩
  have hu : γ + β - t ∈ Ioo γ β := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨neg_lt_zero.mpr (hspec (γ + β - t) hu).1, ?_⟩
  have hd := ((hspec (γ + β - t) hu).2.comp t
    (by simpa using (hasDerivAt_id t).const_sub (γ + β))).neg
  have hval : -((deriv f (γ + β - t) - c -
        D (γ + β - t) * g (γ + β - t) / z (γ + β - t)) * (-1)) =
      hSub3 γ β f t - c - QSub3 γ β D g t / (-z (γ + β - t)) := by
    rw [hSub3_def, QSub3_def, DSub3_def, gSub3_def, neg_mul,
      derivWithin_f_eq_deriv ⟨h0γ.trans hu.1, hu.2.trans h.2.2.2.1⟩, div_neg, neg_div]; ring
  rwa [hval] at hd

private lemma isSingularSubSol_sub4_of_z {α γ β c : ℝ} {f D g z : ℝ → ℝ}
    (hfb : IsForwardBackwardBistable α γ β f D g)
    (hcont : ContinuousOn z (Icc β 1))
    (hspec : ∀ u ∈ Ioo β 1, z u < 0 ∧ HasDerivAt z (deriv f u - c - D u * g u / z u) u) :
    IsSingularSubSol β 1 (hSub4 f) (QSub4 D g) c z := by
  have h := isForwardBackwardBistable_iff.mp hfb
  have h0β : 0 < β := h.1.trans (h.2.1.trans h.2.2.1)
  rw [IsSingularSubSol_iff]
  refine ⟨hcont, fun t ht ↦ ⟨(hspec t ht).1, ?_⟩⟩
  have hd := (hspec t ht).2
  have hval : deriv f t - c - D t * g t / z t = hSub4 f t - c - QSub4 D g t / z t := by
    rw [hSub4_def, QSub4_def, derivWithin_f_eq_deriv ⟨h0β.trans ht.1, ht.2⟩]
  rwa [hval] at hd

private lemma sub_h_cont {α γ β : ℝ} {f D g : ℝ → ℝ}
    (hfb : IsForwardBackwardBistable α γ β f D g) :
    ContinuousOn (hSub1 α f) (Icc 0 α) ∧ ContinuousOn (hSub2 f) (Icc α γ) ∧
      ContinuousOn (hSub3 γ β f) (Icc γ β) ∧ ContinuousOn (hSub4 f) (Icc β 1) := by
  have h := isForwardBackwardBistable_iff.mp hfb
  have h0α := h.1; have hαγ := h.2.1; have hγβ := h.2.2.1; have hβ1 := h.2.2.2.1
  have hfc := derivWithin_f_continuousOn hfb
  have h1 : hSub1 α f = fun t ↦ -derivWithin f (Icc 0 1) (α - t) := funext (hSub1_def α f)
  have h2 : hSub2 f = fun t ↦ -derivWithin f (Icc 0 1) t := funext (hSub2_def f)
  have h3 : hSub3 γ β f = fun t ↦ derivWithin f (Icc 0 1) (γ + β - t) :=
    funext (hSub3_def γ β f)
  have h4 : hSub4 f = derivWithin f (Icc 0 1) := funext (hSub4_def f)
  refine ⟨h1 ▸ (hfc.comp continuousOn_const_sub
      (fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1, hαγ, hγβ, hβ1]⟩)).neg,
    h2 ▸ (hfc.mono (Icc_subset_Icc h0α.le (hγβ.trans hβ1).le)).neg,
    h3 ▸ hfc.comp continuousOn_const_sub
      (fun t ht ↦ ⟨by linarith [ht.2, h0α, hαγ], by linarith [ht.1, hβ1]⟩),
    h4 ▸ hfc.mono (Icc_subset_Icc (h0α.trans (hαγ.trans hγβ)).le le_rfl)⟩

private lemma sub_Q_linear_bounds {α γ β : ℝ} {f D g : ℝ → ℝ}
    (hfb : IsForwardBackwardBistable α γ β f D g) :
    (∃ L ≥ 0, ∀ u ∈ Icc 0 α, QSub1 α D g u ≤ L * (α - u)) ∧
    (∃ L ≥ 0, ∀ u ∈ Icc γ β, QSub3 γ β D g u ≤ L * (β - u)) ∧
    (∃ L ≥ 0, ∀ u ∈ Icc β 1, QSub4 D g u ≤ L * (1 - u)) := by
  have h := isForwardBackwardBistable_iff.mp hfb
  have h0α := h.1; have hαγ := h.2.1; have hγβ := h.2.2.1; have hβ1 := h.2.2.2.1
  have hDg : ContDiffOn ℝ 1 (fun u ↦ D u * g u) (Icc 0 1) :=
    h.2.2.2.2.2.1.mul h.2.2.2.2.2.2.2.2.2.1
  obtain ⟨L0, hL0, hb0⟩ := exists_abs_le_mul_dist_of_contDiffOn hDg ⟨le_rfl, zero_le_one⟩
    (by simp [h.2.2.2.2.2.2.2.2.2.2.2.2.1])
  obtain ⟨Lγ, hLγ, hbγ⟩ := exists_abs_le_mul_dist_of_contDiffOn hDg
    ⟨(h0α.trans hαγ).le, (hγβ.trans hβ1).le⟩ (by simp [h.2.2.2.2.2.2.2.2.2.2.2.2.2.1])
  obtain ⟨L1, hL1, hb1⟩ := exists_abs_le_mul_dist_of_contDiffOn hDg ⟨zero_le_one, le_rfl⟩
    (by simp [h.2.2.2.2.2.2.2.2.2.2.2.2.2.2])
  refine ⟨⟨L0, hL0, fun u hu ↦ ?_⟩, ⟨Lγ, hLγ, fun u hu ↦ ?_⟩, ⟨L1, hL1, fun u hu ↦ ?_⟩⟩
  · rw [QSub1_def, DSub1_def, gSub1_def, mul_neg]
    have hle := hb0 (α - u) ⟨by linarith [hu.2], by linarith [hu.1, hαγ, hγβ, hβ1]⟩
    rw [sub_zero, abs_of_nonneg (sub_nonneg.mpr hu.2)] at hle
    exact (neg_le_abs _).trans hle
  · rw [QSub3_def, DSub3_def, gSub3_def, neg_mul]
    have hle := hbγ (γ + β - u) ⟨by linarith [hu.2, h0α, hαγ], by linarith [hu.1, hβ1]⟩
    rw [show γ + β - u - γ = β - u by ring, abs_of_nonneg (sub_nonneg.mpr hu.2)] at hle
    exact (neg_le_abs _).trans hle
  · rw [QSub4_def]
    have hle := hb1 u ⟨by linarith [hu.1, h0α, hαγ, hγβ], hu.2⟩
    rw [abs_of_nonpos (sub_nonpos.mpr hu.2), neg_sub] at hle
    exact (le_abs_self _).trans hle

/-! ## Section 2: Forward Reduction (`IsSingularBVP → IsWavefront`) -/

private lemma forward_K_nonneg_and_pos {α γ β c : ℝ} {f D g z : ℝ → ℝ}
    (hfb : IsForwardBackwardBistable α γ β f D g)
    (hz : IsSingularBVP α β f D g c z) :
    (∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ -D u / z u) ∧
    (∀ u ∈ Ioo 0 α ∪ Ioo α β ∪ Ioo β 1, 0 < -D u / z u) := by
  have h := isForwardBackwardBistable_iff.mp hfb
  obtain ⟨_, _, _, _, _, hz1, hz2, hz3, _⟩ := isSingularBVP_iff.mp hz
  have hpos : ∀ u ∈ Ioo 0 α ∪ Ioo α β ∪ Ioo β 1, 0 < -D u / z u := fun u hu ↦ by
    rcases hu with (h1 | h2) | h3
    · exact div_pos_of_neg_of_neg
        (neg_lt_zero.mpr (h.2.2.2.2.2.2.1 u ⟨h1.1.le, h1.2⟩)) (hz1 u h1)
    · exact div_pos (neg_pos.mpr (h.2.2.2.2.2.2.2.1 u h2)) (hz2 u h2)
    · exact div_pos_of_neg_of_neg
        (neg_lt_zero.mpr (h.2.2.2.2.2.2.2.2.1 u ⟨h3.1, h3.2.le⟩)) (hz3 u h3)
  refine ⟨fun u hu ↦ ?_, hpos⟩
  rcases lt_trichotomy u α with h1 | rfl | hgt
  · exact (hpos u (Or.inl (Or.inl ⟨hu.1, h1⟩))).le
  · simp [hfb.D_alpha_eq_zero]
  · rcases lt_trichotomy u β with h2 | rfl | h3
    · exact (hpos u (Or.inl (Or.inr ⟨hgt, h2⟩))).le
    · simp [hfb.D_beta_eq_zero]
    · exact (hpos u (Or.inr ⟨h3, hu.2⟩)).le

private lemma forward_intervalIntegrable_K {α γ β c : ℝ} {f D g z : ℝ → ℝ}
    (hfb : IsForwardBackwardBistable α γ β f D g)
    (hz : IsSingularBVP α β f D g c z) :
    ∀ a ∈ Ioo (0 : ℝ) 1, ∀ b ∈ Ioo (0 : ℝ) 1,
      IntervalIntegrable (fun s ↦ -D s / z s) volume a b := by
  have h := isForwardBackwardBistable_iff.mp hfb
  have h0α := h.1; have hαγ := h.2.1; have hγβ := h.2.2.1; have hβ1 := h.2.2.2.1
  have hαβ : α < β := hαγ.trans hγβ
  obtain ⟨hz_cont, hz0, hzα, hzβ, hz1, hz_neg1, hz_pos2, hz_neg3, _⟩ := isSingularBVP_iff.mp hz
  obtain ⟨hh1, hh2, hh3, hh4⟩ := sub_h_cont hfb
  have hw1 : IsSingularSubSol 0 α (hSub1 α f) (QSub1 α D g) (-c) (fun t ↦ z (α - t)) :=
    isSingularSubSol_sub1_of_z hfb (hz_cont.mono (Icc_subset_Icc_right (hαβ.trans hβ1).le))
      fun u hu ↦ ⟨hz_neg1 u hu, hz.hasDerivAt_of_mem hfb (Or.inl (Or.inl hu))⟩
  have hw2 : IsSingularSubSol α γ (hSub2 f) (QSub2 D g) (-c) (fun t ↦ -z t) :=
    isSingularSubSol_sub2_of_z hfb (hz_cont.mono (Icc_subset_Icc h0α.le (hγβ.trans hβ1).le))
      fun u hu ↦ ⟨hz_pos2 u ⟨hu.1, hu.2.trans hγβ⟩,
        hz.hasDerivAt_of_mem hfb (Or.inl (Or.inr ⟨hu.1, hu.2.trans hγβ⟩))⟩
  have hw3 : IsSingularSubSol γ β (hSub3 γ β f) (QSub3 γ β D g) c (fun t ↦ -z (γ + β - t)) :=
    isSingularSubSol_sub3_of_z hfb (hz_cont.mono (Icc_subset_Icc (h0α.trans hαγ).le hβ1.le))
      fun u hu ↦ ⟨hz_pos2 u ⟨hαγ.trans hu.1, hu.2⟩,
        hz.hasDerivAt_of_mem hfb (Or.inl (Or.inr ⟨hαγ.trans hu.1, hu.2⟩))⟩
  have hw4 : IsSingularSubSol β 1 (hSub4 f) (QSub4 D g) c z :=
    isSingularSubSol_sub4_of_z hfb (hz_cont.mono (Icc_subset_Icc_left (h0α.trans hαβ).le))
      fun u hu ↦ ⟨hz_neg3 u hu, hz.hasDerivAt_of_mem hfb (Or.inr hu)⟩
  have hK_cont1 : ContinuousOn (fun s ↦ -D s / z s) (Ioo 0 α) :=
    (hfb.continuousOn_D.mono (Ioo_subset_Icc_self.trans
      (Icc_subset_Icc_right (hαβ.trans hβ1).le))).neg.div
      (hz_cont.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right (hαβ.trans hβ1).le)))
      fun s hs ↦ (hz_neg1 s hs).ne
  have hK_cont2 : ContinuousOn (fun s ↦ -D s / z s) (Ioo α β) :=
    (hfb.continuousOn_D.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc h0α.le hβ1.le))).neg.div
      (hz_cont.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc h0α.le hβ1.le)))
      fun s hs ↦ (hz_pos2 s hs).ne'
  have hK_cont3 : ContinuousOn (fun s ↦ -D s / z s) (Ioo β 1) :=
    (hfb.continuousOn_D.mono (Ioo_subset_Icc_self.trans
      (Icc_subset_Icc_left (h0α.trans hαβ).le))).neg.div
      (hz_cont.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left (h0α.trans hαβ).le)))
      fun s hs ↦ (hz_neg3 s hs).ne
  have hint_seg1 : IntervalIntegrable (fun s ↦ -D s / z s) volume (α / 2) α := by
    have hD1 : ContinuousOn (DSub1 α D) (Icc 0 α) :=
      (funext (DSub1_def α D)) ▸ hfb.continuousOn_D.comp
        continuousOn_const_sub
        (fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1, hαβ, hβ1]⟩)
    have hg1 : ContinuousOn (gSub1 α g) (Icc 0 α) :=
      (funext (gSub1_def α g)) ▸ (hfb.continuousOn_g.comp
        continuousOn_const_sub
        (fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1, hαβ, hβ1]⟩)).neg
    have hbd := exists_bound_integral_div_neg_of_pos_left (φ₀ := α / 2) h0α hh1 hD1 hg1
      (by rw [gSub1_def, sub_zero]; exact neg_pos.mpr hfb.g_alpha_neg)
      (fun t ht ↦ ⟨by
          rw [DSub1_def]
          exact h.2.2.2.2.2.2.1 (α - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩,
        by
          rw [gSub1_def]
          exact neg_pos.mpr (h.2.2.2.2.2.2.2.2.2.2.1 (α - t)
            ⟨by linarith [ht.2], by linarith [ht.1, hαγ]⟩)⟩)
      (by convert hw1 using 1; funext t; rw [QSub1_def])
      (by simpa using hzα) ⟨by linarith, by linarith⟩
    have hI := intervalIntegrable_of_pos_bound_left (half_pos h0α)
      ((hD1.mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right (by linarith)))).div
        (hw1.continuousOn.mono
          (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right (by linarith)))).neg
        fun t ht ↦ (neg_pos.mpr (hw1.mem_spec t ⟨ht.1, by linarith [ht.2]⟩).1).ne')
      (fun t ht ↦ div_nonneg (by rw [DSub1_def]; exact (h.2.2.2.2.2.2.1 (α - t)
        ⟨by linarith [ht.2], by linarith [ht.1]⟩).le)
        (neg_pos.mpr (hw1.mem_spec t ⟨ht.1, by linarith [ht.2]⟩).1).le) hbd
    have hcomp := (hI.comp_sub_left α).symm
    rw [sub_zero, show α - α / 2 = α / 2 by ring] at hcomp
    refine hcomp.congr fun s hs ↦ ?_
    rw [uIoc_of_le (by linarith : α / 2 ≤ α)] at hs
    dsimp only [Pi.div_apply, Pi.neg_apply]
    rw [DSub1_def, sub_sub_cancel, div_neg, neg_div]
  have hint_seg2 : IntervalIntegrable (fun s ↦ -D s / z s) volume α γ := by
    have hD2 : ContinuousOn (DSub2 D) (Icc α γ) :=
      (funext (DSub2_def D)) ▸
        (hfb.continuousOn_D.mono (Icc_subset_Icc h0α.le (hγβ.trans hβ1).le)).neg
    have hg2 : ContinuousOn (gSub2 g) (Icc α γ) :=
      (funext (gSub2_def g)) ▸
        (hfb.continuousOn_g.mono (Icc_subset_Icc h0α.le (hγβ.trans hβ1).le)).neg
    let m : ℝ := (α + γ) / 2
    have hm : m ∈ Ioo α γ := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    have hbd := exists_bound_integral_div_neg_of_pos_left (φ₀ := m) hαγ hh2 hD2 hg2
      (by rw [gSub2_def]; exact neg_pos.mpr hfb.g_alpha_neg)
      (fun t ht ↦ ⟨by
          rw [DSub2_def]
          exact neg_pos.mpr (h.2.2.2.2.2.2.2.1 t ⟨ht.1, ht.2.trans hγβ⟩),
        by
          rw [gSub2_def]
          exact neg_pos.mpr (h.2.2.2.2.2.2.2.2.2.2.1 t ⟨h0α.trans ht.1, ht.2⟩)⟩)
      (by convert hw2 using 1; funext t; rw [QSub2_def]) (by simp [hzα]) hm
    have hI := intervalIntegrable_of_pos_bound_left hm.1
      ((hD2.mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hm.2.le))).div
        (hw2.continuousOn.mono
          (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hm.2.le))).neg
        fun t ht ↦ (neg_pos.mpr (hw2.mem_spec t ⟨ht.1, ht.2.trans_lt hm.2⟩).1).ne')
      (fun t ht ↦ div_nonneg (by rw [DSub2_def]; exact (neg_pos.mpr
        (h.2.2.2.2.2.2.2.1 t ⟨ht.1, (ht.2.trans_lt hm.2).trans hγβ⟩)).le)
        (neg_pos.mpr (hw2.mem_spec t ⟨ht.1, ht.2.trans_lt hm.2⟩).1).le) hbd
    have hI' : IntervalIntegrable (fun s ↦ -D s / z s) volume α m :=
      hI.congr fun s _ ↦ by dsimp only [Pi.div_apply, Pi.neg_apply]; rw [DSub2_def, neg_neg]
    have htail : IntervalIntegrable (fun s ↦ -D s / z s) volume m γ :=
      (hK_cont2.mono (fun s (hs : s ∈ Icc m γ) ↦
        ⟨hm.1.trans_le hs.1, hs.2.trans_lt hγβ⟩)).intervalIntegrable_of_Icc hm.2.le
    exact hI'.trans htail
  have hint_seg3 : IntervalIntegrable (fun s ↦ -D s / z s) volume γ β := by
    have hD3 : ContinuousOn (DSub3 γ β D) (Icc γ β) :=
      (funext (DSub3_def γ β D)) ▸ (hfb.continuousOn_D.comp
        continuousOn_const_sub
        (fun t ht ↦ ⟨by linarith [ht.2, h0α, hαγ], by linarith [ht.1, hβ1]⟩)).neg
    have hg3 : ContinuousOn (gSub3 γ β g) (Icc γ β) :=
      (funext (gSub3_def γ β g)) ▸ hfb.continuousOn_g.comp
        continuousOn_const_sub
        (fun t ht ↦ ⟨by linarith [ht.2, h0α, hαγ], by linarith [ht.1, hβ1]⟩)
    let m : ℝ := (γ + β) / 2
    have hm : m ∈ Ioo γ β := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    have hbd := exists_bound_integral_div_neg_of_pos_left (φ₀ := m) hγβ hh3 hD3 hg3
      (by rw [gSub3_def, show γ + β - γ = β by ring]; exact hfb.g_beta_pos)
      (fun t ht ↦ ⟨by
          rw [DSub3_def]
          exact neg_pos.mpr (h.2.2.2.2.2.2.2.1 (γ + β - t)
            ⟨by linarith [ht.2, hαγ], by linarith [ht.1]⟩),
        by
          rw [gSub3_def]
          exact h.2.2.2.2.2.2.2.2.2.2.2.1 (γ + β - t)
            ⟨by linarith [ht.2], by linarith [ht.1, hβ1]⟩⟩)
      (by convert hw3 using 1; funext t; rw [QSub3_def])
      (by rw [show γ + β - γ = β by ring, hzβ, neg_zero]) hm
    have hI := intervalIntegrable_of_pos_bound_left hm.1
      ((hD3.mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hm.2.le))).div
        (hw3.continuousOn.mono
          (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hm.2.le))).neg
        fun t ht ↦ (neg_pos.mpr (hw3.mem_spec t ⟨ht.1, ht.2.trans_lt hm.2⟩).1).ne')
      (fun t ht ↦ div_nonneg (by rw [DSub3_def]; exact (neg_pos.mpr (h.2.2.2.2.2.2.2.1
        (γ + β - t) ⟨by linarith [ht.2, hm.2, hαγ], by linarith [ht.1]⟩)).le)
        (neg_pos.mpr (hw3.mem_spec t ⟨ht.1, ht.2.trans_lt hm.2⟩).1).le) hbd
    have hcomp := (hI.comp_sub_left (γ + β)).symm
    rw [show γ + β - γ = β by ring, show γ + β - m = m by dsimp [m]; ring] at hcomp
    have hI' : IntervalIntegrable (fun s ↦ -D s / z s) volume m β :=
      hcomp.congr fun s _ ↦ by
        dsimp only [Pi.div_apply, Pi.neg_apply]
        rw [DSub3_def, show γ + β - (γ + β - s) = s by ring, neg_neg]
    have hhead : IntervalIntegrable (fun s ↦ -D s / z s) volume γ m :=
      (hK_cont2.mono (fun s (hs : s ∈ Icc γ m) ↦
        ⟨hαγ.trans_le hs.1, hs.2.trans_lt hm.2⟩)).intervalIntegrable_of_Icc hm.1.le
    exact hhead.trans hI'
  have hint_seg4 : IntervalIntegrable (fun s ↦ -D s / z s) volume β ((β + 1) / 2) := by
    have hD4 : ContinuousOn D (Icc β 1) :=
      hfb.continuousOn_D.mono (Icc_subset_Icc_left (h0α.trans hαβ).le)
    have hg4 : ContinuousOn g (Icc β 1) :=
      hfb.continuousOn_g.mono (Icc_subset_Icc_left (h0α.trans hαβ).le)
    let m : ℝ := (β + 1) / 2
    have hm : m ∈ Ioo β 1 := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    have hbd := exists_bound_integral_div_neg_of_pos_left (φ₀ := m) hβ1 hh4 hD4 hg4
      hfb.g_beta_pos
      (fun t ht ↦ ⟨h.2.2.2.2.2.2.2.2.1 t ⟨ht.1, ht.2.le⟩,
        h.2.2.2.2.2.2.2.2.2.2.2.1 t ⟨hγβ.trans ht.1, ht.2⟩⟩)
      (by convert hw4 using 1; funext t; rw [QSub4_def]) hzβ hm
    have hI := intervalIntegrable_of_pos_bound_left hm.1
      ((hD4.mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hm.2.le))).div
        (hw4.continuousOn.mono
          (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hm.2.le))).neg
        fun t ht ↦ (neg_pos.mpr (hw4.mem_spec t ⟨ht.1, ht.2.trans_lt hm.2⟩).1).ne')
      (fun t ht ↦ div_nonneg (h.2.2.2.2.2.2.2.2.1 t ⟨ht.1, (ht.2.trans_lt hm.2).le⟩).le
        (neg_pos.mpr (hw4.mem_spec t ⟨ht.1, ht.2.trans_lt hm.2⟩).1).le) hbd
    exact hI.congr fun s _ ↦ by dsimp only [Pi.div_apply, Pi.neg_apply]; rw [div_neg, neg_div]
  have hmid : IntervalIntegrable (fun s ↦ -D s / z s) volume (α / 2) ((β + 1) / 2) :=
    ((hint_seg1.trans hint_seg2).trans hint_seg3).trans hint_seg4
  have hpair : ∀ a b : ℝ, a ∈ Ioo (0 : ℝ) 1 → b ∈ Ioo (0 : ℝ) 1 → a ≤ b →
      IntervalIntegrable (fun s ↦ -D s / z s) volume a b := fun a b ha hb hab ↦ by
    let a' : ℝ := min a (α / 2)
    let b' : ℝ := max b ((β + 1) / 2)
    have ha'_lt : a' ≤ α / 2 := min_le_right _ _
    have hb'_ge : (β + 1) / 2 ≤ b' := le_max_right _ _
    have hleft : IntervalIntegrable (fun s ↦ -D s / z s) volume a' (α / 2) :=
      (hK_cont1.mono (fun s (hs : s ∈ Icc a' (α / 2)) ↦
        ⟨(lt_min ha.1 (half_pos h0α)).trans_le hs.1,
          hs.2.trans_lt (half_lt_self h0α)⟩)).intervalIntegrable_of_Icc ha'_lt
    have hright : IntervalIntegrable (fun s ↦ -D s / z s) volume ((β + 1) / 2) b' :=
      (hK_cont3.mono (fun s (hs : s ∈ Icc ((β + 1) / 2) b') ↦
        ⟨(by linarith : β < (β + 1) / 2).trans_le hs.1,
          hs.2.trans_lt (max_lt hb.2 (by linarith))⟩)).intervalIntegrable_of_Icc hb'_ge
    have hall : IntervalIntegrable (fun s ↦ -D s / z s) volume a' b' :=
      (hleft.trans hmid).trans hright
    have ha'b' : a' ≤ b' := ha'_lt.trans ((by linarith : α / 2 ≤ (β + 1) / 2).trans hb'_ge)
    exact hall.mono_set (by
      rw [uIcc_of_le ha'b', uIcc_of_le hab]
      exact Icc_subset_Icc (min_le_left _ _) (le_max_left _ _))
  intro a ha b hb
  rcases le_total a b with hab | hba
  · exact hpair a b ha hb hab
  · exact (hpair b a hb ha hba).symm

private lemma forward_Xi_props {α γ β c : ℝ} {f D g z : ℝ → ℝ}
    (hfb : IsForwardBackwardBistable α γ β f D g)
    (hz : IsSingularBVP α β f D g c z) :
    let Ξ : ℝ → ℝ := fun u ↦ ∫ s in u..γ, -D s / z s
    ContinuousOn Ξ (Ioo 0 1) ∧
    StrictAntiOn Ξ (Ioo 0 1) ∧
    Tendsto Ξ (𝓝[>] 0) atTop ∧
    Tendsto Ξ (𝓝[<] 1) atBot ∧
    (∀ u ∈ Ioo 0 α ∪ Ioo α β ∪ Ioo β 1, HasDerivAt Ξ (D u / z u) u) ∧
    (∀ ξ : ℝ, ∃ u ∈ Ioo (0 : ℝ) 1, Ξ u = ξ) := by
  have h := isForwardBackwardBistable_iff.mp hfb
  have h0α := h.1; have hαγ := h.2.1; have hγβ := h.2.2.1; have hβ1 := h.2.2.2.1
  have hαβ : α < β := hαγ.trans hγβ
  have hγ_ioo : γ ∈ Ioo (0 : ℝ) 1 := ⟨h0α.trans hαγ, hγβ.trans hβ1⟩
  obtain ⟨hz_cont, hz0, _, _, hz1, hz_neg1, hz_pos2, hz_neg3, _⟩ := isSingularBVP_iff.mp hz
  obtain ⟨hK_nn, hK_pos⟩ := forward_K_nonneg_and_pos hfb hz
  have hint_K := forward_intervalIntegrable_K hfb hz
  obtain ⟨hh1, _, _, hh4⟩ := sub_h_cont hfb
  obtain ⟨⟨L1, hL1, hQ1_le⟩, _, ⟨L4, hL4, hQ4_le⟩⟩ := sub_Q_linear_bounds hfb
  dsimp only
  let Ξ : ℝ → ℝ := fun u ↦ ∫ s in u..γ, -D s / z s
  have hΞ_cont : ContinuousOn Ξ (Ioo 0 1) := fun u hu ↦ by
    let a : ℝ := min u γ / 2
    let b : ℝ := (max u γ + 1) / 2
    have ha_ioo : a ∈ Ioo (0 : ℝ) 1 := ⟨by dsimp [a]; linarith [lt_min hu.1 hγ_ioo.1],
      by dsimp [a]; linarith [min_le_right u γ, hγ_ioo.2]⟩
    have hb_ioo : b ∈ Ioo (0 : ℝ) 1 := ⟨by dsimp [b]; linarith [le_max_right u γ, hγ_ioo.1],
      by dsimp [b]; linarith [max_lt hu.2 hγ_ioo.2]⟩
    have hab : a ≤ b := by
      dsimp [a, b]; linarith [min_le_left u γ, le_max_left u γ, hu.1, hu.2]
    have hγ_mem : γ ∈ uIcc a b := by
      rw [uIcc_of_le hab]
      exact ⟨by dsimp [a]; linarith [min_le_right u γ, hγ_ioo.1],
        by dsimp [b]; linarith [le_max_right u γ, hγ_ioo.2]⟩
    have hprim := (intervalIntegral.continuousOn_primitive_interval'
      (hint_K a ha_ioo b hb_ioo) hγ_mem).neg
    have hΞ_eq : EqOn Ξ (fun x ↦ -(∫ s in γ..x, -D s / z s)) (uIcc a b) := fun x _ ↦
      intervalIntegral.integral_symm γ x
    have hu_nhds : uIcc a b ∈ 𝓝 u := by
      rw [uIcc_of_le hab]
      exact Icc_mem_nhds (by dsimp [a]; linarith [min_le_left u γ, hu.1])
        (by dsimp [b]; linarith [le_max_left u γ, hu.2])
    exact ((hprim.congr hΞ_eq).continuousAt hu_nhds).continuousWithinAt
  have hΞ_anti : StrictAntiOn Ξ (Ioo 0 1) := fun u₁ hu₁ u₂ hu₂ hlt ↦ by
    have hdiff : Ξ u₁ - Ξ u₂ = ∫ s in u₁..u₂, -D s / z s := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hint_K u₁ hu₁ u₂ hu₂) (hint_K u₂ hu₂ γ hγ_ioo)
      dsimp [Ξ]; linarith
    suffices 0 < ∫ s in u₁..u₂, -D s / z s by linarith
    let v : ℝ := if u₁ < α then min u₂ α else if u₁ < β then min u₂ β else u₂
    have hv_gt : u₁ < v := by
      dsimp [v]
      split_ifs with h1 h2
      · exact lt_min hlt h1
      · exact lt_min hlt h2
      · exact hlt
    have hv_le : v ≤ u₂ := by
      dsimp [v]; split_ifs <;> simp
    let d₁ : ℝ := (2 * u₁ + v) / 3
    let d₂ : ℝ := (u₁ + 2 * v) / 3
    have hd_lt : d₁ < d₂ := by dsimp [d₁, d₂]; linarith
    have hd1_gt : u₁ < d₁ := by dsimp [d₁]; linarith
    have hd2_lt : d₂ < v := by dsimp [d₂]; linarith
    have hd1_ioo : d₁ ∈ Ioo (0 : ℝ) 1 :=
      ⟨hu₁.1.trans hd1_gt, (hd_lt.trans (hd2_lt.trans_le hv_le)).trans hu₂.2⟩
    have hd2_ioo : d₂ ∈ Ioo (0 : ℝ) 1 :=
      ⟨hu₁.1.trans (hd1_gt.trans hd_lt), (hd2_lt.trans_le hv_le).trans hu₂.2⟩
    have hsub_U : ∀ s ∈ Icc d₁ d₂, s ∈ Ioo 0 α ∪ Ioo α β ∪ Ioo β 1 := fun s hs ↦ by
      have hs1 : u₁ < s := hd1_gt.trans_le hs.1
      have hs2 : s < v := hs.2.trans_lt hd2_lt
      dsimp [v] at hs2
      split_ifs at hs2 with h1 h2
      · exact Or.inl (Or.inl ⟨hu₁.1.trans hs1, hs2.trans_le (min_le_right _ _)⟩)
      · exact Or.inl (Or.inr ⟨(not_lt.mp h1).trans_lt hs1, hs2.trans_le (min_le_right _ _)⟩)
      · exact Or.inr ⟨(not_lt.mp h2).trans_lt hs1, hs2.trans hu₂.2⟩
    have hcont_d : ContinuousOn (fun s ↦ -D s / z s) (Icc d₁ d₂) :=
      (hfb.continuousOn_D.mono (Icc_subset_Icc hd1_ioo.1.le hd2_ioo.2.le)).neg.div
        (hz_cont.mono (Icc_subset_Icc hd1_ioo.1.le hd2_ioo.2.le)) fun s hs ↦ by
          rcases hsub_U s hs with (h1 | h2) | h3
          · exact (hz_neg1 s h1).ne
          · exact (hz_pos2 s h2).ne'
          · exact (hz_neg3 s h3).ne
    have hpos_mid : 0 < ∫ s in d₁..d₂, -D s / z s :=
      intervalIntegral.integral_pos hd_lt hcont_d
        (fun s hs ↦ (hK_pos s (hsub_U s (Ioc_subset_Icc_self hs))).le)
        ⟨d₂, right_mem_Icc.mpr hd_lt.le, hK_pos d₂ (hsub_U d₂ (right_mem_Icc.mpr hd_lt.le))⟩
    have hnn1 : 0 ≤ ∫ s in u₁..d₁, -D s / z s :=
      intervalIntegral.integral_nonneg hd1_gt.le fun s hs ↦
        hK_nn s ⟨hu₁.1.trans_le hs.1, hs.2.trans_lt hd1_ioo.2⟩
    have hnn2 : 0 ≤ ∫ s in d₂..u₂, -D s / z s :=
      intervalIntegral.integral_nonneg (hd2_lt.le.trans hv_le) fun s hs ↦
        hK_nn s ⟨hd2_ioo.1.trans_le hs.1, hs.2.trans_lt hu₂.2⟩
    have hadd1 := intervalIntegral.integral_add_adjacent_intervals
      (hint_K u₁ hu₁ d₁ hd1_ioo) (hint_K d₁ hd1_ioo d₂ hd2_ioo)
    have hadd2 := intervalIntegral.integral_add_adjacent_intervals
      (hint_K u₁ hu₁ d₂ hd2_ioo) (hint_K d₂ hd2_ioo u₂ hu₂)
    linarith
  have hΞ_top : Tendsto Ξ (𝓝[>] 0) atTop := by
    have hw1 : IsSingularSubSol 0 α (hSub1 α f) (QSub1 α D g) (-c) (fun t ↦ z (α - t)) :=
      isSingularSubSol_sub1_of_z hfb (hz_cont.mono (Icc_subset_Icc_right (hαβ.trans hβ1).le))
        fun u hu ↦ ⟨hz_neg1 u hu, hz.hasDerivAt_of_mem hfb (Or.inl (Or.inl hu))⟩
    have hD1 : ContinuousOn (DSub1 α D) (Icc 0 α) :=
      (funext (DSub1_def α D)) ▸ hfb.continuousOn_D.comp
        continuousOn_const_sub
        (fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1, hαβ, hβ1]⟩)
    have hdiv := tendsto_integral_div_neg_atTop_of_pos_right (φ₀ := α / 2) h0α hh1 hL1 hQ1_le
      hD1 (by rw [DSub1_def, sub_self]; exact h.2.2.2.2.2.2.1 0 (left_mem_Ico.mpr h0α))
      (fun t ht ↦ by
        rw [DSub1_def]
        exact h.2.2.2.2.2.2.1 (α - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      hw1 (by simpa using hz0) ⟨by linarith, by linarith⟩
    have hmap : Tendsto (fun u : ℝ ↦ α - u) (𝓝[>] 0) (𝓝[<] α) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((show Tendsto (fun u : ℝ ↦ α - u) (𝓝 0) (𝓝 α) by
          simpa using (tendsto_const_nhds (x := α)).sub
            (tendsto_id (x := 𝓝 (0 : ℝ)))).mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun u hu ↦ sub_lt_self α hu)
    have hsum : Tendsto
        (fun u ↦ Ξ (α / 2) + ∫ t in (α / 2)..(α - u), DSub1 α D t / (-z (α - t)))
        (𝓝[>] 0) atTop :=
      tendsto_atTop_add_const_left _ (Ξ (α / 2)) (hdiv.comp hmap)
    refine hsum.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos h0α)] with u hu
    have hu_ioo : u ∈ Ioo (0 : ℝ) 1 :=
      ⟨hu.1, hu.2.trans ((half_lt_self h0α).trans (hαβ.trans hβ1))⟩
    have hmid_ioo : α / 2 ∈ Ioo (0 : ℝ) 1 :=
      ⟨half_pos h0α, (half_lt_self h0α).trans (hαβ.trans hβ1)⟩
    have hsub_eq : ∫ t in (α / 2)..(α - u), DSub1 α D t / (-z (α - t)) =
        ∫ s in u..(α / 2), -D s / z s := by
      have hrew : (fun t ↦ DSub1 α D t / (-z (α - t))) =
          fun t ↦ (fun s ↦ -D s / z s) (α - t) :=
        funext fun t ↦ by dsimp only; rw [DSub1_def, div_neg, neg_div]
      rw [hrew, intervalIntegral.integral_comp_sub_left (fun s ↦ -D s / z s) α,
        sub_sub_cancel, show α - α / 2 = α / 2 by ring]
    rw [hsub_eq]
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hint_K u hu_ioo (α / 2) hmid_ioo) (hint_K (α / 2) hmid_ioo γ hγ_ioo)
    dsimp [Ξ]; linarith
  have hΞ_bot : Tendsto Ξ (𝓝[<] 1) atBot := by
    have hw4 : IsSingularSubSol β 1 (hSub4 f) (QSub4 D g) c z :=
      isSingularSubSol_sub4_of_z hfb (hz_cont.mono (Icc_subset_Icc_left (h0α.trans hαβ).le))
        fun u hu ↦ ⟨hz_neg3 u hu, hz.hasDerivAt_of_mem hfb (Or.inr hu)⟩
    let m : ℝ := (β + 1) / 2
    have hm : m ∈ Ioo β 1 := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    have hdiv := tendsto_integral_div_neg_atTop_of_pos_right (φ₀ := m) hβ1 hh4 hL4 hQ4_le
      (hfb.continuousOn_D.mono (Icc_subset_Icc_left (h0α.trans hαβ).le))
      (h.2.2.2.2.2.2.2.2.1 1 (right_mem_Ioc.mpr hβ1))
      (fun t ht ↦ h.2.2.2.2.2.2.2.2.1 t ⟨ht.1, ht.2.le⟩) hw4 hz1 hm
    have hneg : Tendsto (fun u ↦ Ξ m + -(∫ s in m..u, D s / (-z s))) (𝓝[<] 1) atBot :=
      tendsto_atBot_add_const_left _ (Ξ m) (tendsto_neg_atTop_atBot.comp hdiv)
    refine hneg.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hm.2] with u hu
    have hm_ioo : m ∈ Ioo (0 : ℝ) 1 := ⟨(h0α.trans hαβ).trans hm.1, hm.2⟩
    have hu_ioo : u ∈ Ioo (0 : ℝ) 1 := ⟨hm_ioo.1.trans hu.1, hu.2⟩
    have hsub_eq : ∫ s in m..u, D s / (-z s) = ∫ s in m..u, -D s / z s :=
      intervalIntegral.integral_congr fun s _ ↦ by rw [div_neg, neg_div]
    rw [hsub_eq]
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hint_K γ hγ_ioo m hm_ioo) (hint_K m hm_ioo u hu_ioo)
    dsimp [Ξ]
    rw [intervalIntegral.integral_symm γ u, intervalIntegral.integral_symm γ m]
    linarith
  have hΞ_deriv : ∀ u ∈ Ioo 0 α ∪ Ioo α β ∪ Ioo β 1, HasDerivAt Ξ (D u / z u) u := fun u hu ↦ by
    have hopen : IsOpen (Ioo 0 α ∪ Ioo α β ∪ Ioo β 1) :=
      (isOpen_Ioo.union isOpen_Ioo).union isOpen_Ioo
    have hu_ioo : u ∈ Ioo (0 : ℝ) 1 := by
      rcases hu with (h1 | h2) | h3
      · exact ⟨h1.1, h1.2.trans (hαβ.trans hβ1)⟩
      · exact ⟨h0α.trans h2.1, h2.2.trans hβ1⟩
      · exact ⟨(h0α.trans hαβ).trans h3.1, h3.2⟩
    have hK_contU : ContinuousOn (fun s ↦ -D s / z s) (Ioo 0 α ∪ Ioo α β ∪ Ioo β 1) := by
      intro x hx
      have hx_ioo : x ∈ Ioo (0 : ℝ) 1 := by
        rcases hx with (h1 | h2) | h3
        · exact ⟨h1.1, h1.2.trans (hαβ.trans hβ1)⟩
        · exact ⟨h0α.trans h2.1, h2.2.trans hβ1⟩
        · exact ⟨(h0α.trans hαβ).trans h3.1, h3.2⟩
      have hzx : z x ≠ 0 := by
        rcases hx with (h1 | h2) | h3
        · exact (hz_neg1 x h1).ne
        · exact (hz_pos2 x h2).ne'
        · exact (hz_neg3 x h3).ne
      exact ((hfb.continuousOn_D.continuousAt (Icc_mem_nhds hx_ioo.1 hx_ioo.2)).neg.div
        (hz_cont.continuousAt (Icc_mem_nhds hx_ioo.1 hx_ioo.2)) hzx).continuousWithinAt
    have hd := (intervalIntegral.integral_hasDerivAt_right (hint_K γ hγ_ioo u hu_ioo)
      (hK_contU.stronglyMeasurableAtFilter hopen u hu)
      (hK_contU.continuousAt (hopen.mem_nhds hu))).neg
    have hval : -(-D u / z u) = D u / z u := by rw [neg_div, neg_neg]
    rw [hval] at hd
    exact hd.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ intervalIntegral.integral_symm γ x)
  have hΞ_surj : ∀ ξ : ℝ, ∃ u ∈ Ioo (0 : ℝ) 1, Ξ u = ξ := fun ξ ↦ by
    obtain ⟨u₁, hu₁_ge, hu₁_mem⟩ :=
      ((hΞ_top.eventually (eventually_ge_atTop ξ)).and
        (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))).exists
    obtain ⟨u₂, hu₂_le, hu₂_mem⟩ :=
      ((hΞ_bot.eventually (eventually_le_atBot ξ)).and
        (Ioo_mem_nhdsLT (show u₁ < 1 by linarith [hu₁_mem.2]))).exists
    have hsub : Icc u₁ u₂ ⊆ Ioo (0 : ℝ) 1 := fun x hx ↦
      ⟨hu₁_mem.1.trans_le hx.1, hx.2.trans_lt hu₂_mem.2⟩
    obtain ⟨u, hu_icc, hu_eq⟩ :=
      intermediate_value_Icc' hu₂_mem.1.le (hΞ_cont.mono hsub) ⟨hu₂_le, hu₁_ge⟩
    exact ⟨u, hsub hu_icc, hu_eq⟩
  exact ⟨hΞ_cont, hΞ_anti, hΞ_top, hΞ_bot, hΞ_deriv, hΞ_surj⟩

/-- Forward reduction: every solution `z` of the singular first-order BVP induces a decreasing
wavefront profile `φ` normalized by `φ 0 = γ` and `deriv φ 0 = z γ / D γ`. -/
theorem exists_isWavefront_of_isSingularBVP {α γ β c : ℝ} {f D g z : ℝ → ℝ}
    (hfb : IsForwardBackwardBistable α γ β f D g)
    (hz : IsSingularBVP α β f D g c z) :
    ∃ φ, IsWavefront f D g c φ ∧ φ 0 = γ ∧ deriv φ 0 = z γ / D γ := by
  have h := isForwardBackwardBistable_iff.mp hfb
  have h0α := h.1; have hαγ := h.2.1; have hγβ := h.2.2.1; have hβ1 := h.2.2.2.1
  have hαβ : α < β := hαγ.trans hγβ
  have hγ_ioo : γ ∈ Ioo (0 : ℝ) 1 := ⟨h0α.trans hαγ, hγβ.trans hβ1⟩
  have hα_ioo : α ∈ Ioo (0 : ℝ) 1 := ⟨h0α, hαβ.trans hβ1⟩
  have hβ_ioo : β ∈ Ioo (0 : ℝ) 1 := ⟨h0α.trans hαβ, hβ1⟩
  obtain ⟨hz_cont, _, hzα, hzβ, _, hz_neg1, hz_pos2, hz_neg3, hz_int⟩ := isSingularBVP_iff.mp hz
  let Ξ : ℝ → ℝ := fun u ↦ ∫ s in u..γ, -D s / z s
  obtain ⟨hΞ_cont, hΞ_anti, _, _, hΞ_deriv, hΞ_surj⟩ :
      ContinuousOn Ξ (Ioo 0 1) ∧ StrictAntiOn Ξ (Ioo 0 1) ∧
      Tendsto Ξ (𝓝[>] 0) atTop ∧ Tendsto Ξ (𝓝[<] 1) atBot ∧
      (∀ u ∈ Ioo 0 α ∪ Ioo α β ∪ Ioo β 1, HasDerivAt Ξ (D u / z u) u) ∧
      (∀ ξ : ℝ, ∃ u ∈ Ioo (0 : ℝ) 1, Ξ u = ξ) := forward_Xi_props hfb hz
  let φ : ℝ → ℝ := fun ξ ↦ (hΞ_surj ξ).choose
  have hφ_mem : ∀ ξ, φ ξ ∈ Ioo (0 : ℝ) 1 := fun ξ ↦ (hΞ_surj ξ).choose_spec.1
  have hΞ_φ : ∀ ξ, Ξ (φ ξ) = ξ := fun ξ ↦ (hΞ_surj ξ).choose_spec.2
  have hφ_Ξ : ∀ u ∈ Ioo (0 : ℝ) 1, φ (Ξ u) = u := fun u hu ↦
    hΞ_anti.injOn (hφ_mem (Ξ u)) hu (hΞ_φ (Ξ u))
  have hφ0 : φ 0 = γ := by
    have h0 : Ξ γ = 0 := by dsimp [Ξ]; simp
    rw [← h0]; exact hφ_Ξ γ hγ_ioo
  have hφ_strict : StrictAnti φ := fun ξ₁ ξ₂ hlt ↦ by
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with heq | hgt
    · exact hlt.ne (by rw [← hΞ_φ ξ₁, ← hΞ_φ ξ₂, heq])
    · exact hlt.not_gt (by simpa [hΞ_φ] using hΞ_anti (hφ_mem ξ₁) (hφ_mem ξ₂) hgt)
  have hφ_cont : Continuous φ := continuous_iff_continuousAt.mpr fun ξ ↦ by
    rw [Metric.continuousAt_iff]
    intro ε hε
    let u₁ : ℝ := max (φ ξ / 2) (φ ξ - ε / 2)
    let u₂ : ℝ := min ((φ ξ + 1) / 2) (φ ξ + ε / 2)
    have hu₁_ioo : u₁ ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_lt_of_le (half_pos (hφ_mem ξ).1) (le_max_left _ _),
        max_lt ((half_lt_self (hφ_mem ξ).1).trans (hφ_mem ξ).2) (by linarith [(hφ_mem ξ).2])⟩
    have hu₂_ioo : u₂ ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_min (by linarith [(hφ_mem ξ).1]) (by linarith [(hφ_mem ξ).1]),
        lt_of_le_of_lt (min_le_left _ _) (by linarith [(hφ_mem ξ).2])⟩
    have hu₁_lt : u₁ < φ ξ := max_lt (half_lt_self (hφ_mem ξ).1) (by linarith)
    have hu₂_gt : φ ξ < u₂ := lt_min (by linarith [(hφ_mem ξ).2]) (by linarith)
    have hξ1 : ξ < Ξ u₁ := by simpa [hΞ_φ] using hΞ_anti hu₁_ioo (hφ_mem ξ) hu₁_lt
    have hξ2 : Ξ u₂ < ξ := by simpa [hΞ_φ] using hΞ_anti (hφ_mem ξ) hu₂_ioo hu₂_gt
    refine ⟨min (Ξ u₁ - ξ) (ξ - Ξ u₂),
      lt_min (sub_pos.mpr hξ1) (sub_pos.mpr hξ2), fun y hy ↦ ?_⟩
    rw [Real.dist_eq, abs_lt] at hy ⊢
    have hy1 : y < Ξ u₁ := by linarith [min_le_left (Ξ u₁ - ξ) (ξ - Ξ u₂)]
    have hy2 : Ξ u₂ < y := by linarith [min_le_right (Ξ u₁ - ξ) (ξ - Ξ u₂)]
    have hφ1 : u₁ < φ y := by simpa [hφ_Ξ u₁ hu₁_ioo] using hφ_strict hy1
    have hφ2 : φ y < u₂ := by simpa [hφ_Ξ u₂ hu₂_ioo] using hφ_strict hy2
    exact ⟨by linarith [le_max_right (φ ξ / 2) (φ ξ - ε / 2)],
      by linarith [min_le_right ((φ ξ + 1) / 2) (φ ξ + ε / 2)]⟩
  have hφ_bot : Tendsto φ atBot (𝓝 1) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    rw [Filter.eventually_atBot]
    let u : ℝ := max (1 - ε / 2) (1 / 2)
    have hu : u ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le (by norm_num) (le_max_right _ _),
      max_lt (by linarith) (by norm_num)⟩
    refine ⟨Ξ u, fun ξ hξ ↦ ?_⟩
    have hge : u ≤ φ ξ := by simpa [hφ_Ξ u hu] using hφ_strict.antitone hξ
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [le_max_left (1 - ε / 2) (1 / 2)], by linarith [(hφ_mem ξ).2]⟩
  have hφ_top : Tendsto φ atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    rw [Filter.eventually_atTop]
    let u : ℝ := min (ε / 2) (1 / 2)
    have hu : u ∈ Ioo (0 : ℝ) 1 := ⟨lt_min (half_pos hε) (by norm_num),
      lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
    refine ⟨Ξ u, fun ξ hξ ↦ ?_⟩
    have hle : φ ξ ≤ u := by simpa [hφ_Ξ u hu] using hφ_strict.antitone hξ
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [(hφ_mem ξ).1], by linarith [min_le_left (ε / 2) (1 / 2)]⟩
  let U : Set ℝ := Ioo 0 α ∪ Ioo α β ∪ Ioo β 1
  have hU_open : IsOpen U := (isOpen_Ioo.union isOpen_Ioo).union isOpen_Ioo
  have hmem_U : ∀ {u : ℝ}, u ∈ Ioo (0 : ℝ) 1 → D u ≠ 0 → u ∈ U := fun {u} hu hDu ↦ by
    rcases lt_trichotomy u α with h1 | rfl | hgt
    · exact Or.inl (Or.inl ⟨hu.1, h1⟩)
    · exact False.elim (hDu hfb.D_alpha_eq_zero)
    · rcases lt_trichotomy u β with h2 | rfl | h3
      · exact Or.inl (Or.inr ⟨hgt, h2⟩)
      · exact False.elim (hDu hfb.D_beta_eq_zero)
      · exact Or.inr ⟨h3, hu.2⟩
  have hU_ne : ∀ u ∈ U, D u ≠ 0 ∧ z u ≠ 0 := fun u hu ↦ by
    rcases hu with (h1 | h2) | h3
    · exact ⟨(h.2.2.2.2.2.2.1 u ⟨h1.1.le, h1.2⟩).ne', (hz_neg1 u h1).ne⟩
    · exact ⟨(h.2.2.2.2.2.2.2.1 u h2).ne, (hz_pos2 u h2).ne'⟩
    · exact ⟨(h.2.2.2.2.2.2.2.2.1 u ⟨h3.1, h3.2.le⟩).ne', (hz_neg3 u h3).ne⟩
  have hφ_deriv : ∀ ξ, D (φ ξ) ≠ 0 → HasDerivAt φ (z (φ ξ) / D (φ ξ)) ξ := fun ξ hD ↦ by
    have hu : φ ξ ∈ U := hmem_U (hφ_mem ξ) hD
    have hne : D (φ ξ) / z (φ ξ) ≠ 0 := div_ne_zero hD (hU_ne (φ ξ) hu).2
    have hinv := (hΞ_deriv (φ ξ) hu).of_local_left_inverse hφ_cont.continuousAt hne
      (Filter.Eventually.of_forall hΞ_φ)
    rwa [inv_div] at hinv
  have hφ_c2 : ∀ ξ, D (φ ξ) ≠ 0 → ContDiffAt ℝ 2 φ ξ := fun ξ hD ↦ by
    let V : Set ℝ := φ ⁻¹' U
    have hV_open : IsOpen V := hU_open.preimage hφ_cont
    have hφ_diffV : DifferentiableOn ℝ φ V := fun y hy ↦
      (hφ_deriv y (hU_ne (φ y) hy).1).differentiableAt.differentiableWithinAt
    have hderiv_eqV : EqOn (deriv φ) (fun y ↦ z (φ y) / D (φ y)) V := fun y hy ↦
      (hφ_deriv y (hU_ne (φ y) hy).1).deriv
    have hU_sub : U ⊆ Icc (0 : ℝ) 1 := fun u hu ↦ by
      rcases hu with (h1 | h2) | h3
      · exact ⟨h1.1.le, (h1.2.trans (hαβ.trans hβ1)).le⟩
      · exact ⟨(h0α.trans h2.1).le, (h2.2.trans hβ1).le⟩
      · exact ⟨((h0α.trans hαβ).trans h3.1).le, h3.2.le⟩
    have hφ_c1 : ContDiffOn ℝ 1 φ V := by
      rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hV_open]
      refine ⟨hφ_diffV, by simp, contDiffOn_zero.mpr ?_⟩
      refine (((hz_cont.mono hU_sub).comp hφ_cont.continuousOn (fun _ hy ↦ hy)).div
        ((hfb.continuousOn_D.mono hU_sub).comp hφ_cont.continuousOn (fun _ hy ↦ hy))
        fun y hy ↦ (hU_ne (φ y) hy).1).congr hderiv_eqV
    have hz_c1 : ContDiffOn ℝ 1 z U := by
      rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hU_open]
      refine ⟨fun u hu ↦ (hz.hasDerivAt_of_mem hfb hu).differentiableAt.differentiableWithinAt,
        by simp, contDiffOn_zero.mpr ?_⟩
      have hU_ioo : U ⊆ Ioo (0 : ℝ) 1 := fun u hu ↦ by
        rcases hu with (h1 | h2) | h3
        · exact ⟨h1.1, h1.2.trans (hαβ.trans hβ1)⟩
        · exact ⟨h0α.trans h2.1, h2.2.trans hβ1⟩
        · exact ⟨(h0α.trans hαβ).trans h3.1, h3.2⟩
      refine (((hfb.continuousOn_deriv_f_Ioo.mono hU_ioo).sub continuousOn_const).sub
        (((hfb.continuousOn_D.mono hU_sub).mul (hfb.continuousOn_g.mono hU_sub)).div
          (hz_cont.mono hU_sub) fun u hu ↦ (hU_ne u hu).2)).congr fun u hu ↦
        (hz.hasDerivAt_of_mem hfb hu).deriv
    have hD_c1 : ContDiffOn ℝ 1 D U := h.2.2.2.2.2.1.mono hU_sub
    have hφ_c2V : ContDiffOn ℝ 2 φ V := by
      rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hV_open]
      refine ⟨hφ_diffV, by simp, ?_⟩
      exact ((hz_c1.comp hφ_c1 (fun _ hy ↦ hy)).div (hD_c1.comp hφ_c1 (fun _ hy ↦ hy))
        fun y hy ↦ (hU_ne (φ y) hy).1).congr hderiv_eqV
    exact hφ_c2V.contDiffAt (hV_open.mem_nhds (hmem_U (hφ_mem ξ) hD))
  have hflux_eq : ∀ ξ, D (φ ξ) * deriv φ ξ = z (φ ξ) := fun ξ ↦ by
    by_cases hD : D (φ ξ) = 0
    · have hcase : φ ξ = α ∨ φ ξ = β := by
        by_contra hnot; push Not at hnot
        have hu : φ ξ ∈ U := by
          rcases lt_trichotomy (φ ξ) α with h1 | h1 | hgt
          · exact Or.inl (Or.inl ⟨(hφ_mem ξ).1, h1⟩)
          · exact False.elim (hnot.1 h1)
          · rcases lt_trichotomy (φ ξ) β with h2 | h2 | h3
            · exact Or.inl (Or.inr ⟨hgt, h2⟩)
            · exact False.elim (hnot.2 h2)
            · exact Or.inr ⟨h3, (hφ_mem ξ).2⟩
        exact (hU_ne (φ ξ) hu).1 hD
      rcases hcase with hα | hβ
      · rw [hD, zero_mul, hα, hzα]
      · rw [hD, zero_mul, hβ, hzβ]
    · rw [(hφ_deriv ξ hD).deriv, mul_div_cancel₀ _ hD]
  have hflux_cont : Continuous (fun ξ ↦ D (φ ξ) * deriv φ ξ) := by
    simp_rw [hflux_eq]
    exact hz_cont.comp_continuous hφ_cont fun ξ ↦ Ioo_subset_Icc_self (hφ_mem ξ)
  have hint_id : ∀ a b : ℝ,
      D (φ b) * deriv φ b - D (φ a) * deriv φ a + c * (φ b - φ a) - (f (φ b) - f (φ a)) +
        ∫ ξ in a..b, g (φ ξ) = 0 := by
    have hint01 : IntervalIntegrable (fun σ ↦ D σ * g σ / z σ) volume 0 1 :=
      (hz_int 1 ⟨zero_le_one, le_rfl⟩).1
    have hint_sub : ∀ u v : ℝ, u ∈ Icc (0 : ℝ) 1 → v ∈ Icc (0 : ℝ) 1 →
        IntervalIntegrable (fun σ ↦ D σ * g σ / z σ) volume u v := fun u v hu hv ↦
      hint01.mono_set (by rw [uIcc_of_le zero_le_one]; exact uIcc_subset_Icc hu hv)
    let H : ℝ → ℝ := fun x ↦ (∫ ξ in (0 : ℝ)..x, g (φ ξ)) -
      ∫ u in (φ 0)..(φ x), D u * g u / z u
    have hgc : Continuous (fun ξ ↦ g (φ ξ)) :=
      hfb.continuousOn_g.comp_continuous hφ_cont fun ξ ↦ Ioo_subset_Icc_self (hφ_mem ξ)
    have hH_cont : Continuous H := by
      have h1 : Continuous (fun x ↦ ∫ ξ in (0 : ℝ)..x, g (φ ξ)) :=
        continuous_iff_continuousAt.mpr fun x ↦
          (hgc.integral_hasStrictDerivAt 0 x).hasDerivAt.continuousAt
      have h2 : ContinuousOn (fun v ↦ ∫ u in (φ 0)..v, D u * g u / z u) (Icc 0 1) := by
        have hprim := intervalIntegral.continuousOn_primitive_interval' (a := φ 0) hint01
          (by rw [uIcc_of_le zero_le_one, hφ0]; exact Ioo_subset_Icc_self hγ_ioo)
        rwa [uIcc_of_le zero_le_one] at hprim
      exact h1.sub (h2.comp_continuous hφ_cont fun ξ ↦ Ioo_subset_Icc_self (hφ_mem ξ))
    have hseg_eq : ∀ a' b' : ℝ, (∀ ξ ∈ uIcc a' b', φ ξ ∈ U) → H b' = H a' := fun a' b' hU' ↦ by
      have hcov : ∫ ξ in a'..b', g (φ ξ) = ∫ u in φ a'..φ b', D u * g u / z u := by
        have h1 : ∀ ξ ∈ uIcc a' b', HasDerivAt φ (z (φ ξ) / D (φ ξ)) ξ := fun ξ hξ ↦
          hφ_deriv ξ (hU_ne (φ ξ) (hU' ξ hξ)).1
        have h1' : ContinuousOn (fun ξ ↦ z (φ ξ) / D (φ ξ)) (uIcc a' b') :=
          (hz_cont.comp hφ_cont.continuousOn fun ξ _ ↦ Ioo_subset_Icc_self (hφ_mem ξ)).div
            (hfb.continuousOn_D.comp hφ_cont.continuousOn
              fun ξ _ ↦ Ioo_subset_Icc_self (hφ_mem ξ))
            fun ξ hξ ↦ (hU_ne (φ ξ) (hU' ξ hξ)).1
        have h2 : ContinuousOn (fun u ↦ D u * g u / z u) (φ '' uIcc a' b') := by
          intro u ⟨ξ, hξ, hu⟩; subst hu
          have hu_ioo := hφ_mem ξ
          exact (((hfb.continuousOn_D.continuousAt (Icc_mem_nhds hu_ioo.1 hu_ioo.2)).mul
            (hfb.continuousOn_g.continuousAt (Icc_mem_nhds hu_ioo.1 hu_ioo.2))).div
            (hz_cont.continuousAt (Icc_mem_nhds hu_ioo.1 hu_ioo.2))
            (hU_ne (φ ξ) (hU' ξ hξ)).2).continuousWithinAt
        have hcv := intervalIntegral.integral_comp_mul_deriv' h1 h1' h2
        rw [← hcv]
        refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
        have hne := hU_ne (φ ξ) (hU' ξ hξ)
        dsimp only [Function.comp_apply]; field_simp [hne.1, hne.2]
      have hadd1 := intervalIntegral.integral_add_adjacent_intervals
        (hgc.intervalIntegrable (μ := volume) 0 a') (hgc.intervalIntegrable (μ := volume) a' b')
      have hadd2 := intervalIntegral.integral_add_adjacent_intervals
        (hint_sub (φ 0) (φ a') (Ioo_subset_Icc_self (hφ_mem 0))
          (Ioo_subset_Icc_self (hφ_mem a')))
        (hint_sub (φ a') (φ b') (Ioo_subset_Icc_self (hφ_mem a'))
          (Ioo_subset_Icc_self (hφ_mem b')))
      dsimp [H]; linarith
    have hξβα : Ξ β < Ξ α := hΞ_anti hα_ioo hβ_ioo hαβ
    have hH_const : ∀ a b : ℝ, H b = H a :=
      const_of_const_on_three_intervals hH_cont hξβα
        (fun a ha b hb ↦ hseg_eq a b fun ξ hξ ↦ Or.inr
          ⟨by
              simpa [hφ_Ξ β hβ_ioo] using hφ_strict
                ((mem_uIcc.mp hξ).elim (fun h1 ↦ h1.2.trans_lt hb) (fun h1 ↦ h1.2.trans_lt ha)),
            (hφ_mem ξ).2⟩)
        (fun a ha b hb ↦ hseg_eq a b fun ξ hξ ↦ Or.inl (Or.inr
          ⟨by
              simpa [hφ_Ξ α hα_ioo] using hφ_strict
                ((mem_uIcc.mp hξ).elim
                  (fun h1 ↦ h1.2.trans_lt hb.2) (fun h1 ↦ h1.2.trans_lt ha.2)),
            by
              simpa [hφ_Ξ β hβ_ioo] using hφ_strict
                ((mem_uIcc.mp hξ).elim
                  (fun h1 ↦ ha.1.trans_le h1.1) (fun h1 ↦ hb.1.trans_le h1.1))⟩))
        (fun a ha b hb ↦ hseg_eq a b fun ξ hξ ↦ Or.inl (Or.inl
          ⟨(hφ_mem ξ).1,
            by
              simpa [hφ_Ξ α hα_ioo] using hφ_strict
                ((mem_uIcc.mp hξ).elim
                  (fun h1 ↦ ha.trans_le h1.1) (fun h1 ↦ hb.trans_le h1.1))⟩))
    intro a b
    have hba := hH_const a b
    have hadd1 := intervalIntegral.integral_add_adjacent_intervals
      (hgc.intervalIntegrable (μ := volume) 0 a) (hgc.intervalIntegrable (μ := volume) a b)
    have hadd2 := intervalIntegral.integral_add_adjacent_intervals
      (hint_sub (φ 0) (φ a) (Ioo_subset_Icc_self (hφ_mem 0)) (Ioo_subset_Icc_self (hφ_mem a)))
      (hint_sub (φ a) (φ b) (Ioo_subset_Icc_self (hφ_mem a)) (Ioo_subset_Icc_self (hφ_mem b)))
    have hcov : ∫ ξ in a..b, g (φ ξ) = ∫ u in φ a..φ b, D u * g u / z u := by
      dsimp [H] at hba; linarith
    have hz_a := (hz_int (φ a) (Ioo_subset_Icc_self (hφ_mem a))).2
    have hz_b := (hz_int (φ b) (Ioo_subset_Icc_self (hφ_mem b))).2
    have hadd3 := intervalIntegral.integral_add_adjacent_intervals
      (hint_sub 0 (φ a) ⟨le_rfl, zero_le_one⟩ (Ioo_subset_Icc_self (hφ_mem a)))
      (hint_sub (φ a) (φ b) (Ioo_subset_Icc_self (hφ_mem a)) (Ioo_subset_Icc_self (hφ_mem b)))
    rw [hflux_eq a, hflux_eq b, hcov]; linarith
  refine ⟨φ, isWavefront_iff.mpr
    ⟨hφ_cont, hφ_strict.antitone, fun ξ ↦ Ioo_subset_Icc_self (hφ_mem ξ),
      hφ_bot, hφ_top, hφ_c2, hflux_cont, hint_id⟩,
    hφ0, ?_⟩
  have hDγ : D (φ 0) ≠ 0 := by rw [hφ0]; exact (h.2.2.2.2.2.2.2.1 γ ⟨hαγ, hγβ⟩).ne
  rw [(hφ_deriv 0 hDγ).deriv, hφ0]

end Papers.arxiv_2304_02305
