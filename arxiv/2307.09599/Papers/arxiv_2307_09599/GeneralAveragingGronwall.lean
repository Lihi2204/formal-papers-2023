module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiago M. P. de Abreu, Ricardo Miranda
   Martins, "Sharp estimates for the number of limit cycles in discontinuous generalized
   Li\'enard equations", arXiv:2307.09599, https://arxiv.org/abs/2307.09599. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_09599.GeneralAveragingFlow

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Piecewise Crossing Gronwall Stability for Discontinuous Averaging

Establishes Lipschitz continuity of the switching function on closed balls, existence of
non-switching anchor times under transversality `H1`, and inductive piecewise Gronwall
stability across finitely many transverse switching crossings, supporting
`Papers.«arxiv-2307.09599».GeneralDiscontinuousAveraging`.

## Main declarations

* `Papers.«arxiv-2307.09599».localEffectiveRHS`: effective piecewise discontinuous vector field
  $\varepsilon F(t, x) + \varepsilon^2 R(t, x, \varepsilon)$.
* `Papers.«arxiv-2307.09599».switching_lip_closedBall`: joint space-time Lipschitz estimate for
  $h(t, x)$ on closed balls.
* `Papers.«arxiv-2307.09599».exists_anchor_time_h_ne_zero`: existence of a non-switching time
  $t_0 \in (0, T)$ under transversality `H1`.
* `Papers.«arxiv-2307.09599».constant_sign_on_Icc`: intermediate-value constant-sign lemma.
* `Papers.«arxiv-2307.09599».multi_crossing_gronwall`: inductive piecewise Gronwall Lipschitz
  stability across finitely many well-separated transverse crossings.

## Source correspondence

* `main.tex` (`arXiv:2307.09599`):
  - Section 2 (`\eqref{ns-aver-syst}`, `\label{aver-theo-2}`, `main.tex:140-178`): crossing
    transversality and continuous dependence of the $T$-return map.

-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped NNReal Topology

namespace Papers.arxiv_2307_09599

/-! ### 1. Zone Derivatives, Anchor Time, and Difference Bounds -/

private def localZoneRHS {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F₁ F₂ : ℝ → E → E) (R₁ R₂ : ℝ → ℝ → E → E) (σ : Bool) (ε t : ℝ) (x : E) : E :=
  if σ then ε • F₁ t x + ε ^ 2 • R₁ ε t x else ε • F₂ t x + ε ^ 2 • R₂ ε t x

/-- Effective piecewise discontinuous averaging right-hand side
$\varepsilon F(t, x) + \varepsilon^2 R(t, x, \varepsilon)$. -/
def localEffectiveRHS {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ℝ → E → ℝ) (F₁ F₂ : ℝ → E → E) (R₁ R₂ : ℝ → ℝ → E → E) (ε t : ℝ) (x : E) : E :=
  ε • piecewiseSwitchingFn h F₁ F₂ t x + ε ^ 2 • piecewiseSwitchingRem h R₁ R₂ ε t x

theorem localEffectiveRHS_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ℝ → E → ℝ) (F₁ F₂ : ℝ → E → E) (R₁ R₂ : ℝ → ℝ → E → E) (ε t : ℝ) (x : E) :
    localEffectiveRHS h F₁ F₂ R₁ R₂ ε t x =
      ε • piecewiseSwitchingFn h F₁ F₂ t x + ε ^ 2 • piecewiseSwitchingRem h R₁ R₂ ε t x := by
  rfl

@[simp]
theorem localEffectiveRHS_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ℝ → E → ℝ) (F₁ F₂ : ℝ → E → E) (R₁ R₂ : ℝ → ℝ → E → E) (ε t : ℝ) (x : E) :
    localEffectiveRHS h F₁ F₂ R₁ R₂ ε t x =
      ε • piecewiseSwitchingFn h F₁ F₂ t x + ε ^ 2 • piecewiseSwitchingRem h R₁ R₂ ε t x := by
  rfl

private lemma localEffectiveRHS_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : ℝ → E → ℝ} {F₁ F₂ : ℝ → E → E} {R₁ R₂ : ℝ → ℝ → E → E} {B : Set E} {ε₁ MF MR : ℝ}
    (hMF : 0 ≤ MF) (hMR : 0 ≤ MR)
    (hF_bd : ∀ t : ℝ, ∀ x ∈ B, ‖F₁ t x‖ ≤ MF ∧ ‖F₂ t x‖ ≤ MF)
    (hR_bd : ∀ ε ∈ Set.Ioo (-ε₁) ε₁, ∀ t : ℝ, ∀ x ∈ B, ‖R₁ ε t x‖ ≤ MR ∧ ‖R₂ ε t x‖ ≤ MR)
    {ε : ℝ} (hε : |ε| < ε₁) {t : ℝ} {x : E} (hx : x ∈ B) :
    ‖localEffectiveRHS h F₁ F₂ R₁ R₂ ε t x‖ ≤ |ε| * (MF + ε₁ * MR) := by
  have hε₁_nn : 0 ≤ ε₁ := (abs_nonneg ε).trans hε.le
  have hF : ‖piecewiseSwitchingFn h F₁ F₂ t x‖ ≤ MF := by
    rw [piecewiseSwitchingFn_apply]; split_ifs
    · exact (hF_bd t x hx).1
    · exact (hF_bd t x hx).2
    · simpa using hMF
  have hR : ‖piecewiseSwitchingRem h R₁ R₂ ε t x‖ ≤ MR := by
    rw [piecewiseSwitchingRem_apply]; split_ifs
    · exact (hR_bd ε (abs_lt.mp hε) t x hx).1
    · exact (hR_bd ε (abs_lt.mp hε) t x hx).2
    · simpa using hMR
  rw [localEffectiveRHS_apply]; refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, sq, mul_assoc]
  have h1 := mul_le_mul_of_nonneg_left hF (abs_nonneg ε)
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul hε.le hR (norm_nonneg _) hε₁_nn) (abs_nonneg ε)
  linarith

private lemma localZoneRHS_lipschitzOnWith {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F₁ F₂ : ℝ → E → E} {R₁ R₂ : ℝ → ℝ → E → E} {s : Set E} {ε₁ : ℝ} {KF KR : ℝ≥0} {ε : ℝ}
    (hF_lip : ∀ t : ℝ, LipschitzOnWith KF (F₁ t) s ∧ LipschitzOnWith KF (F₂ t) s)
    (hR_lip : ∀ t : ℝ, LipschitzOnWith KR (R₁ ε t) s ∧ LipschitzOnWith KR (R₂ ε t) s)
    (hε : |ε| < ε₁) (t : ℝ) (σ : Bool) :
    LipschitzOnWith (Real.toNNReal (|ε| * ((KF : ℝ) + ε₁ * (KR : ℝ))))
      (localZoneRHS F₁ F₂ R₁ R₂ σ ε t) s := by
  have hε₁_nn : 0 ≤ ε₁ := (abs_nonneg ε).trans hε.le
  have hKF : LipschitzOnWith KF (if σ then F₁ t else F₂ t) s := by
    cases σ <;> [exact (hF_lip t).2; exact (hF_lip t).1]
  have hKR : LipschitzOnWith KR (if σ then R₁ ε t else R₂ ε t) s := by
    cases σ <;> [exact (hR_lip t).2; exact (hR_lip t).1]
  refine LipschitzOnWith.of_dist_le_mul fun x₁ hx₁ x₂ hx₂ ↦ ?_
  rw [Real.coe_toNNReal _ (mul_nonneg (abs_nonneg _) (by positivity)), dist_eq_norm, dist_eq_norm]
  have hd1 := hKF.dist_le_mul x₁ hx₁ x₂ hx₂; have hd2 := hKR.dist_le_mul x₁ hx₁ x₂ hx₂
  simp only [dist_eq_norm] at hd1 hd2
  rw [show localZoneRHS F₁ F₂ R₁ R₂ σ ε t x₁ - localZoneRHS F₁ F₂ R₁ R₂ σ ε t x₂ =
      ε • ((if σ then F₁ t else F₂ t) x₁ - (if σ then F₁ t else F₂ t) x₂) +
        ε ^ 2 • ((if σ then R₁ ε t else R₂ ε t) x₁ - (if σ then R₁ ε t else R₂ ε t) x₂) by
    cases σ <;> simp only [localZoneRHS, ↓reduceIte, Bool.false_eq_true] <;> module]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, sq, mul_assoc]
  have h1 := mul_le_mul_of_nonneg_left hd1 (abs_nonneg ε)
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul hε.le hd2 (norm_nonneg _) hε₁_nn) (abs_nonneg ε)
  linarith

/-- Joint space-time Lipschitz estimate for the switching function $h$ on closed balls. -/
lemma switching_lip_closedBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D B : Set E} {h : ℝ → E → ℝ} {dh : ℝ × E → (ℝ × E) →L[ℝ] ℝ} {Mht Mhx r₀ : ℝ} {z : E}
    (hMhx : 0 ≤ Mhx) (hB_sub : B ⊆ D) (hBall_sub : Metric.closedBall z r₀ ⊆ B)
    (hh_diff : ∀ p ∈ Set.univ ×ˢ D, HasFDerivAt (Function.uncurry h) (dh p) p)
    (h_dh_bd : ∀ t : ℝ, ∀ x ∈ B, |dh (t, x) (1, 0)| ≤ Mht ∧
      ∀ v : E, |dh (t, x) (0, v)| ≤ Mhx * ‖v‖)
    {t₁ t₂ : ℝ} {x₁ x₂ : E} (hx₁ : x₁ ∈ Metric.closedBall z r₀)
    (hx₂ : x₂ ∈ Metric.closedBall z r₀) :
    |h t₂ x₂ - h t₁ x₁| ≤ Mht * |t₂ - t₁| + Mhx * ‖x₂ - x₁‖ := by
  have h1 : |h t₂ x₂ - h t₂ x₁| ≤ Mhx * ‖x₂ - x₁‖ := by
    have hderiv : ∀ x ∈ Metric.closedBall z r₀, HasFDerivWithinAt (h t₂)
        ((dh (t₂, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) (Metric.closedBall z r₀) x :=
      fun x hx ↦ ((hh_diff (t₂, x) ⟨Set.mem_univ t₂, hB_sub (hBall_sub hx)⟩).comp x
        (hasFDerivAt_prodMk_right t₂ x)).hasFDerivWithinAt
    have hbd : ∀ x ∈ Metric.closedBall z r₀,
        ‖(dh (t₂, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)‖ ≤ Mhx := fun x hx ↦
      ContinuousLinearMap.opNorm_le_bound _ hMhx fun v ↦ by
        simpa [Real.norm_eq_abs] using (h_dh_bd t₂ x (hBall_sub hx)).2 v
    simpa only [Real.norm_eq_abs] using
      (convex_closedBall z r₀).norm_image_sub_le_of_norm_hasFDerivWithin_le hderiv hbd hx₁ hx₂
  have h2 : |h t₂ x₁ - h t₁ x₁| ≤ Mht * |t₂ - t₁| := by
    have hderiv : ∀ t ∈ Set.univ,
        HasDerivWithinAt (fun u ↦ h u x₁) (dh (t, x₁) (1, 0)) Set.univ t := fun t _ ↦ by
      have hd : HasDerivAt (fun u ↦ h u x₁) (dh (t, x₁) (1, 0)) t := by
        simpa only [Function.comp_def, Function.uncurry_apply_pair, id_eq] using
          (hh_diff (t, x₁) ⟨Set.mem_univ t, hB_sub (hBall_sub hx₁)⟩).comp_hasDerivAt t
            (HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t x₁))
      exact hd.hasDerivWithinAt
    simpa only [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      hderiv (fun t _ ↦ by rw [Real.norm_eq_abs]; exact (h_dh_bd t x₁ (hBall_sub hx₁)).1)
      (Set.mem_univ t₁) (Set.mem_univ t₂)
  simpa only [show (h t₂ x₂ - h t₂ x₁) + (h t₂ x₁ - h t₁ x₁) = h t₂ x₂ - h t₁ x₁ by ring,
    add_comm (Mhx * ‖x₂ - x₁‖)] using
    (abs_add_le (h t₂ x₂ - h t₂ x₁) (h t₂ x₁ - h t₁ x₁)).trans (add_le_add h1 h2)

/-- Transversality `H1` produces a non-switching anchor time $t_0 \in (0, T)$ at any $a \in
\overline{C}$. -/
lemma exists_anchor_time_h_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D C : Set E} {h : ℝ → E → ℝ} {dh : ℝ × E → (ℝ × E) →L[ℝ] ℝ} {T : ℝ} {a : E}
    (hT : 0 < T) (ha_D : a ∈ D) (ha_cl : a ∈ closure C)
    (hh_diff : ∀ p ∈ Set.univ ×ˢ D, HasFDerivAt (Function.uncurry h) (dh p) p)
    (hH1 : ∀ z ∈ closure C, ∀ t : ℝ, h t z = 0 → dh (t, z) (1, 0) ≠ 0) :
    ∃ t₀ ∈ Set.Ioo 0 T, h t₀ a ≠ 0 := by
  by_contra h_all; push Not at h_all
  have ht_mem : T / 2 ∈ Set.Ioo 0 T := ⟨half_pos hT, half_lt_self hT⟩
  have hd1 := (hh_diff (T / 2, a) ⟨Set.mem_univ (T / 2), ha_D⟩).comp_hasDerivAt (T / 2)
    (HasDerivAt.prodMk (hasDerivAt_id (T / 2)) (hasDerivAt_const (T / 2) a))
  have hd0 : HasDerivAt (fun u ↦ h u a) 0 (T / 2) :=
    (hasDerivAt_const (T / 2) (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioo_mem_nhds ht_mem.1 ht_mem.2) fun u hu ↦ h_all u hu)
  exact hH1 a ha_cl (T / 2) (h_all (T / 2) ht_mem) (hd1.unique hd0)

/-! ### 2. Piecewise Gronwall Stability and Continuity of the Poincaré End-Point Map -/

private lemma integral_curve_norm_diff_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Set E} {h : ℝ → E → ℝ} {F₁ F₂ : ℝ → E → E} {R₁ R₂ : ℝ → ℝ → E → E}
    {ε₁ MF MR a₀ b₀ ε : ℝ} {y : ℝ → E} (hMF : 0 ≤ MF) (hMR : 0 ≤ MR)
    (hF_bd : ∀ t : ℝ, ∀ x ∈ B, ‖F₁ t x‖ ≤ MF ∧ ‖F₂ t x‖ ≤ MF)
    (hR_bd : ∀ ε ∈ Set.Ioo (-ε₁) ε₁, ∀ t : ℝ, ∀ x ∈ B, ‖R₁ ε t x‖ ≤ MR ∧ ‖R₂ ε t x‖ ≤ MR)
    (hε : |ε| < ε₁) (hy_B : ∀ t ∈ Set.Icc a₀ b₀, y t ∈ B)
    (hy_int : ∀ t₁ ∈ Set.Icc a₀ b₀, ∀ t₂ ∈ Set.Icc a₀ b₀,
      y t₂ - y t₁ = ∫ s in t₁..t₂, localEffectiveRHS h F₁ F₂ R₁ R₂ ε s (y s))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc a₀ b₀) (ht₂ : t₂ ∈ Set.Icc a₀ b₀) :
    dist (y t₂) (y t₁) ≤ |ε| * (MF + ε₁ * MR) * |t₂ - t₁| := by
  rw [dist_eq_norm, hy_int t₁ ht₁ t₂ ht₂]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦
    localEffectiveRHS_norm_le hMF hMR hF_bd hR_bd hε
      (hy_B s (Set.uIcc_subset_Icc ht₁ ht₂ (Set.uIoc_subset_uIcc hs)))

/-- A nonvanishing continuous function on `[a, b]` maintains constant strict sign. -/
lemma constant_sign_on_Icc {φ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hφ_cont : ContinuousOn φ (Set.Icc a b)) (hφ_ne : ∀ t ∈ Set.Icc a b, φ t ≠ 0) :
    let σ : Bool := decide (0 < φ a)
    ∀ t ∈ Set.Icc a b, if σ then 0 < φ t else φ t < 0 := by
  intro σ t ht
  have hiv := intermediate_value_uIcc (hφ_cont.mono (Set.uIcc_subset_Icc ⟨le_rfl, hab⟩ ht))
  rcases (hφ_ne t ht).lt_or_gt with htn | htp <;>
      rcases (hφ_ne a ⟨le_rfl, hab⟩).lt_or_gt with han | hap
  · simp [σ, not_lt.mpr han.le, htn]
  · obtain ⟨s, hs, hs0⟩ := hiv (Set.mem_uIcc.mpr (Or.inr ⟨htn.le, hap.le⟩))
    exact absurd hs0 (hφ_ne s (Set.uIcc_subset_Icc ⟨le_rfl, hab⟩ ht hs))
  · obtain ⟨s, hs, hs0⟩ := hiv (Set.mem_uIcc.mpr (Or.inl ⟨han.le, htp.le⟩))
    exact absurd hs0 (hφ_ne s (Set.uIcc_subset_Icc ⟨le_rfl, hab⟩ ht hs))
  · simp [σ, hap, htp]

private lemma zone_gronwall_of_sgn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {D B : Set E} {h : ℝ → E → ℝ} {F₁ F₂ : ℝ → E → E} {R₁ R₂ : ℝ → ℝ → E → E}
    {r₀ ε₁ εdom : ℝ} {KF KR : ℝ≥0} {z₁ : E} (hB_sub : B ⊆ D)
    (hBall_sub : Metric.closedBall z₁ r₀ ⊆ B)
    (hF₁_cont : ContinuousOn (Function.uncurry F₁) (Set.univ ×ˢ D))
    (hF₂_cont : ContinuousOn (Function.uncurry F₂) (Set.univ ×ˢ D))
    (hR₁_cont : ContinuousOn (fun p : ℝ × ℝ × E ↦ R₁ p.1 p.2.1 p.2.2)
      (Set.Ioo (-εdom) εdom ×ˢ Set.univ ×ˢ D))
    (hR₂_cont : ContinuousOn (fun p : ℝ × ℝ × E ↦ R₂ p.1 p.2.1 p.2.2)
      (Set.Ioo (-εdom) εdom ×ˢ Set.univ ×ˢ D))
    (hF_lip : ∀ t : ℝ, LipschitzOnWith KF (F₁ t) (Metric.closedBall z₁ r₀) ∧
      LipschitzOnWith KF (F₂ t) (Metric.closedBall z₁ r₀))
    (hR_lip : ∀ ε ∈ Set.Ioo (-ε₁) ε₁, ∀ t : ℝ,
      LipschitzOnWith KR (R₁ ε t) (Metric.closedBall z₁ r₀) ∧
      LipschitzOnWith KR (R₂ ε t) (Metric.closedBall z₁ r₀))
    (hε₁_lt : ε₁ < εdom) {ε p q : ℝ} {x₁ x₂ : ℝ → E} (hε : |ε| < ε₁) (hpq : p < q) (σ : Bool)
    (hx₁_c : ContinuousOn x₁ (Set.Icc p q))
    (hx₁_b : ∀ t ∈ Set.Icc p q, x₁ t ∈ Metric.closedBall z₁ r₀)
    (hx₁_i : ∀ t₁ ∈ Set.Icc p q, ∀ t₂ ∈ Set.Icc p q,
      x₁ t₂ - x₁ t₁ = ∫ s in t₁..t₂, localEffectiveRHS h F₁ F₂ R₁ R₂ ε s (x₁ s))
    (hs₁ : ∀ s ∈ Set.Ioo p q, if σ then 0 < h s (x₁ s) else h s (x₁ s) < 0)
    (hx₂_c : ContinuousOn x₂ (Set.Icc p q))
    (hx₂_b : ∀ t ∈ Set.Icc p q, x₂ t ∈ Metric.closedBall z₁ r₀)
    (hx₂_i : ∀ t₁ ∈ Set.Icc p q, ∀ t₂ ∈ Set.Icc p q,
      x₂ t₂ - x₂ t₁ = ∫ s in t₁..t₂, localEffectiveRHS h F₁ F₂ R₁ R₂ ε s (x₂ s))
    (hs₂ : ∀ s ∈ Set.Ioo p q, if σ then 0 < h s (x₂ s) else h s (x₂ s) < 0) :
    ∀ t ∈ Set.Icc p q, dist (x₂ t) (x₁ t) ≤ dist (x₂ p) (x₁ p) *
      Real.exp ((Real.toNNReal (|ε| * ((KF : ℝ) + ε₁ * (KR : ℝ))) : ℝ) * (t - p)) := by
  let K_ε := Real.toNNReal (|ε| * ((KF : ℝ) + ε₁ * (KR : ℝ)))
  have hlip : ∀ t ∈ Set.Ico p q, LipschitzOnWith K_ε
      (localZoneRHS F₁ F₂ R₁ R₂ σ ε t) (Metric.closedBall z₁ r₀) := fun t _ ↦
    localZoneRHS_lipschitzOnWith hF_lip (hR_lip ε (abs_lt.mp hε)) hε t σ
  have mk_hd : ∀ {y : ℝ → E}, ContinuousOn y (Set.Icc p q) →
      (∀ t ∈ Set.Icc p q, y t ∈ Metric.closedBall z₁ r₀) →
      (∀ t₁ ∈ Set.Icc p q, ∀ t₂ ∈ Set.Icc p q,
        y t₂ - y t₁ = ∫ s in t₁..t₂, localEffectiveRHS h F₁ F₂ R₁ R₂ ε s (y s)) →
      (∀ s ∈ Set.Ioo p q, if σ then 0 < h s (y s) else h s (y s) < 0) →
      ∀ t ∈ Set.Ico p q, HasDerivWithinAt y
        (localZoneRHS F₁ F₂ R₁ R₂ σ ε t (y t)) (Set.Ici t) t := fun {y} hc hb hi hs t ht ↦ by
    have hi' : ∀ t₁ ∈ Set.Icc p q, ∀ t₂ ∈ Set.Icc p q, y t₂ - y t₁ = ∫ s in t₁..t₂,
        (ε • piecewiseSwitchingFn h F₁ F₂ s (y s) +
          ε ^ 2 • piecewiseSwitchingRem h R₁ R₂ ε s (y s)) := fun t₁ ht₁ t₂ ht₂ ↦ by
      simpa [localEffectiveRHS_apply] using hi t₁ ht₁ t₂ ht₂
    have hd := hasDerivWithinAt_of_integral_zone_sign (σ := σ) hF₁_cont hF₂_cont hR₁_cont hR₂_cont
      (lt_trans hε hε₁_lt) hpq hc (fun u hu ↦ hB_sub (hBall_sub (hb u hu))) hi'
      (by cases σ <;> simpa using hs) t ht
    cases σ <;> exact hd
  exact dist_le_of_trajectories_ODE_of_mem hlip hx₂_c (mk_hd hx₂_c hx₂_b hx₂_i hs₂)
    (fun t ht ↦ hx₂_b t (Set.Ico_subset_Icc_self ht)) hx₁_c (mk_hd hx₁_c hx₁_b hx₁_i hs₁)
    (fun t ht ↦ hx₁_b t (Set.Ico_subset_Icc_self ht)) le_rfl

private lemma no_crossing_gronwall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {D B : Set E} {h : ℝ → E → ℝ} {dh : ℝ × E → (ℝ × E) →L[ℝ] ℝ}
    {F₁ F₂ : ℝ → E → E} {R₁ R₂ : ℝ → ℝ → E → E} {r₀ ε₁ εdom Mht Mhx : ℝ} {KF KR : ℝ≥0}
    {z₁ : E} (hMhx : 0 ≤ Mhx) (hB_sub : B ⊆ D) (hBall_sub : Metric.closedBall z₁ r₀ ⊆ B)
    (hh_diff : ∀ p ∈ Set.univ ×ˢ D, HasFDerivAt (Function.uncurry h) (dh p) p)
    (h_dh_bd : ∀ t : ℝ, ∀ x ∈ B, |dh (t, x) (1, 0)| ≤ Mht ∧
      ∀ v : E, |dh (t, x) (0, v)| ≤ Mhx * ‖v‖)
    (hF₁_cont : ContinuousOn (Function.uncurry F₁) (Set.univ ×ˢ D))
    (hF₂_cont : ContinuousOn (Function.uncurry F₂) (Set.univ ×ˢ D))
    (hR₁_cont : ContinuousOn (fun p : ℝ × ℝ × E ↦ R₁ p.1 p.2.1 p.2.2)
      (Set.Ioo (-εdom) εdom ×ˢ Set.univ ×ˢ D))
    (hR₂_cont : ContinuousOn (fun p : ℝ × ℝ × E ↦ R₂ p.1 p.2.1 p.2.2)
      (Set.Ioo (-εdom) εdom ×ˢ Set.univ ×ˢ D))
    (hF_lip : ∀ t : ℝ, LipschitzOnWith KF (F₁ t) (Metric.closedBall z₁ r₀) ∧
      LipschitzOnWith KF (F₂ t) (Metric.closedBall z₁ r₀))
    (hR_lip : ∀ ε ∈ Set.Ioo (-ε₁) ε₁, ∀ t : ℝ,
      LipschitzOnWith KR (R₁ ε t) (Metric.closedBall z₁ r₀) ∧
      LipschitzOnWith KR (R₂ ε t) (Metric.closedBall z₁ r₀))
    (hε₁_lt : ε₁ < εdom) {ε a₀ b₀ : ℝ} {x₁ : ℝ → E} (hε : |ε| < ε₁) (hab : a₀ < b₀)
    (hx₁_cont : ContinuousOn x₁ (Set.Icc a₀ b₀))
    (hx₁_ball : ∀ t ∈ Set.Icc a₀ b₀, x₁ t ∈ Metric.closedBall z₁ r₀)
    (hx₁_int : ∀ t₁ ∈ Set.Icc a₀ b₀, ∀ t₂ ∈ Set.Icc a₀ b₀,
      x₁ t₂ - x₁ t₁ = ∫ s in t₁..t₂, localEffectiveRHS h F₁ F₂ R₁ R₂ ε s (x₁ s))
    (hx₁_ne : ∀ t ∈ Set.Icc a₀ b₀, h t (x₁ t) ≠ 0) :
    let K_ε := Real.toNNReal (|ε| * ((KF : ℝ) + ε₁ * (KR : ℝ)))
    ∃ δ_loc > 0, ∀ {x₂ : ℝ → E}, ContinuousOn x₂ (Set.Icc a₀ b₀) →
      (∀ t ∈ Set.Icc a₀ b₀, x₂ t ∈ Metric.closedBall z₁ r₀) →
      (∀ t₁ ∈ Set.Icc a₀ b₀, ∀ t₂ ∈ Set.Icc a₀ b₀,
        x₂ t₂ - x₂ t₁ = ∫ s in t₁..t₂, localEffectiveRHS h F₁ F₂ R₁ R₂ ε s (x₂ s)) →
      dist (x₂ a₀) (x₁ a₀) < δ_loc → ∀ t ∈ Set.Icc a₀ b₀,
        dist (x₂ t) (x₁ t) ≤ dist (x₂ a₀) (x₁ a₀) * Real.exp ((K_ε : ℝ) * (t - a₀)) := by
  dsimp only; let K_ε := Real.toNNReal (|ε| * ((KF : ℝ) + ε₁ * (KR : ℝ)))
  have hh_c : ContinuousOn (Function.uncurry h) (Set.univ ×ˢ D) :=
    fun p hp ↦ (hh_diff p hp).continuousAt.continuousWithinAt
  have hh_x₁ : ContinuousOn (fun t ↦ h t (x₁ t)) (Set.Icc a₀ b₀) :=
    hh_c.comp (continuousOn_id.prodMk hx₁_cont) fun t ht ↦
      ⟨Set.mem_univ t, hB_sub (hBall_sub (hx₁_ball t ht))⟩
  obtain ⟨t_min, ht_min_mem, ht_min⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hab.le) hh_x₁.abs
  let η : ℝ := |h t_min (x₁ t_min)|
  have hη_pos : 0 < η := abs_pos.mpr (hx₁_ne t_min ht_min_mem)
  let σ : Bool := decide (0 < h a₀ (x₁ a₀))
  have hx₁_sgn : ∀ t ∈ Set.Icc a₀ b₀, if σ then 0 < h t (x₁ t) else h t (x₁ t) < 0 :=
    constant_sign_on_Icc hab.le hh_x₁ hx₁_ne
  have h_exp_ge : 1 ≤ Real.exp ((K_ε : ℝ) * (b₀ - a₀)) :=
    Real.one_le_exp (mul_nonneg K_ε.coe_nonneg (sub_nonneg.mpr hab.le))
  let δ_loc : ℝ := η / (2 * (Mhx + 1) * Real.exp ((K_ε : ℝ) * (b₀ - a₀)))
  refine ⟨δ_loc, by dsimp [δ_loc]; positivity, fun {x₂} hx₂_cont hx₂_ball hx₂_int hdist ↦ ?_⟩
  have hh_x₂ : ContinuousOn (fun t ↦ h t (x₂ t)) (Set.Icc a₀ b₀) :=
    hh_c.comp (continuousOn_id.prodMk hx₂_cont) fun t ht ↦
      ⟨Set.mem_univ t, hB_sub (hBall_sub (hx₂_ball t ht))⟩
  have hdiff_h : ∀ t ∈ Set.Icc a₀ b₀, |h t (x₂ t) - h t (x₁ t)| ≤ Mhx * dist (x₂ t) (x₁ t) :=
    fun t ht ↦ by
      simpa only [sub_self, abs_zero, mul_zero, zero_add, dist_eq_norm] using
        switching_lip_closedBall (t₁ := t) (t₂ := t) hMhx hB_sub hBall_sub hh_diff h_dh_bd
          (hx₁_ball t ht) (hx₂_ball t ht)
  have ha₀_sgn : if σ then 0 < h a₀ (x₂ a₀) else h a₀ (x₂ a₀) < 0 := by
    have h1 : |h a₀ (x₂ a₀) - h a₀ (x₁ a₀)| < η / 2 :=
      calc |h a₀ (x₂ a₀) - h a₀ (x₁ a₀)| ≤ (Mhx + 1) * dist (x₂ a₀) (x₁ a₀) :=
            (hdiff_h a₀ ⟨le_rfl, hab.le⟩).trans
              (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)
        _ < (Mhx + 1) * δ_loc := mul_lt_mul_of_pos_left hdist (by positivity)
        _ = η / (2 * Real.exp ((K_ε : ℝ) * (b₀ - a₀))) := by dsimp only [δ_loc]; field_simp
        _ ≤ η / 2 := div_le_div_of_nonneg_left hη_pos.le two_pos (by linarith)
    have hη_a : η ≤ |h a₀ (x₁ a₀)| := ht_min ⟨le_rfl, hab.le⟩
    have h1_s := abs_lt.mp h1; have hxs := hx₁_sgn a₀ ⟨le_rfl, hab.le⟩
    cases hσ : σ <;> simp only [hσ, Bool.false_eq_true, ↓reduceIte] at hxs ⊢
    · rw [abs_of_neg hxs] at hη_a; linarith
    · rw [abs_of_pos hxs] at hη_a; linarith
  have hx₂_sgn : ∀ t ∈ Set.Icc a₀ b₀, if σ then 0 < h t (x₂ t) else h t (x₂ t) < 0 := by
    by_contra hnot; push Not at hnot; obtain ⟨t_bad, ht_bad_mem, ht_bad⟩ := hnot
    let S : Set ℝ := {t ∈ Set.Icc a₀ b₀ | h t (x₂ t) = 0}
    have hS_ex : ∀ {u : ℝ}, u ∈ Set.Icc a₀ b₀ → ¬(if σ then 0 < h u (x₂ u) else h u (x₂ u) < 0) →
        ∃ w ∈ Set.Icc a₀ u, h w (x₂ w) = 0 := fun {u} hu hbad ↦ by
      cases hσ : σ <;> simp only [hσ, Bool.false_eq_true, ↓reduceIte] at ha₀_sgn hbad
      · exact intermediate_value_Icc hu.1 (hh_x₂.mono (Set.Icc_subset_Icc_right hu.2))
          ⟨ha₀_sgn.le, not_lt.mp hbad⟩
      · exact intermediate_value_Icc' hu.1 (hh_x₂.mono (Set.Icc_subset_Icc_right hu.2))
          ⟨not_lt.mp hbad, ha₀_sgn.le⟩
    have hS_ne : S.Nonempty := by
      obtain ⟨w, hw, hw0⟩ := hS_ex ht_bad_mem ht_bad
      exact ⟨w, ⟨hw.1, hw.2.trans ht_bad_mem.2⟩, hw0⟩
    let s := sInf S
    have hs_mem : s ∈ S :=
      (hh_x₂.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton).csInf_mem hS_ne
        ⟨a₀, fun _ hu ↦ hu.1.1⟩
    have ha₀_ne : h a₀ (x₂ a₀) ≠ 0 := by
      cases hσ : σ <;> simp only [hσ, Bool.false_eq_true, ↓reduceIte] at ha₀_sgn <;> linarith
    have ha₀_lt_s : a₀ < s := lt_of_le_of_ne hs_mem.1.1 (fun he ↦ ha₀_ne (he ▸ hs_mem.2))
    have hsgn_oo : ∀ u ∈ Set.Ioo a₀ s, if σ then 0 < h u (x₂ u) else h u (x₂ u) < 0 := by
      intro u hu; have hu_cc : u ∈ Set.Icc a₀ b₀ := ⟨hu.1.le, hu.2.le.trans hs_mem.1.2⟩
      by_contra hbad; obtain ⟨w, hw_cc, hw0⟩ := hS_ex hu_cc hbad
      have hws : s ≤ w :=
        csInf_le ⟨a₀, fun _ hq ↦ hq.1.1⟩ ⟨⟨hw_cc.1, hw_cc.2.trans hu_cc.2⟩, hw0⟩
      linarith [hw_cc.2, hu.2]
    have hsub : Set.Icc a₀ s ⊆ Set.Icc a₀ b₀ := Set.Icc_subset_Icc_right hs_mem.1.2
    have hgr := zone_gronwall_of_sgn hB_sub hBall_sub hF₁_cont hF₂_cont hR₁_cont hR₂_cont hF_lip
      hR_lip hε₁_lt hε ha₀_lt_s σ (hx₁_cont.mono hsub) (fun t ht ↦ hx₁_ball t (hsub ht))
      (fun t₁ ht₁ t₂ ht₂ ↦ hx₁_int t₁ (hsub ht₁) t₂ (hsub ht₂))
      (fun t ht ↦ hx₁_sgn t (hsub (Set.Ioo_subset_Icc_self ht))) (hx₂_cont.mono hsub)
      (fun t ht ↦ hx₂_ball t (hsub ht)) (fun t₁ ht₁ t₂ ht₂ ↦ hx₂_int t₁ (hsub ht₁) t₂ (hsub ht₂))
      hsgn_oo s ⟨ha₀_lt_s.le, le_rfl⟩
    have hexp_s : Real.exp ((K_ε : ℝ) * (s - a₀)) ≤ Real.exp ((K_ε : ℝ) * (b₀ - a₀)) :=
      Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (sub_le_sub_right hs_mem.1.2 a₀) K_ε.coe_nonneg)
    have hdist_s : dist (x₂ s) (x₁ s) < η / (2 * (Mhx + 1)) :=
      calc dist (x₂ s) (x₁ s) ≤ dist (x₂ a₀) (x₁ a₀) * Real.exp ((K_ε : ℝ) * (b₀ - a₀)) :=
            hgr.trans (mul_le_mul_of_nonneg_left hexp_s dist_nonneg)
        _ < δ_loc * Real.exp ((K_ε : ℝ) * (b₀ - a₀)) :=
            mul_lt_mul_of_pos_right hdist (Real.exp_pos _)
        _ = η / (2 * (Mhx + 1)) := by dsimp only [δ_loc]; field_simp
    have hcontra : |h s (x₂ s) - h s (x₁ s)| < η :=
      calc |h s (x₂ s) - h s (x₁ s)| ≤ (Mhx + 1) * dist (x₂ s) (x₁ s) :=
            (hdiff_h s hs_mem.1).trans (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)
        _ < (Mhx + 1) * (η / (2 * (Mhx + 1))) := mul_lt_mul_of_pos_left hdist_s (by positivity)
        _ = η / 2 := by field_simp
        _ < η := half_lt_self hη_pos
    rw [hs_mem.2, zero_sub, abs_neg] at hcontra; exact absurd hcontra (not_lt.mpr (ht_min hs_mem.1))
  exact zone_gronwall_of_sgn hB_sub hBall_sub hF₁_cont hF₂_cont hR₁_cont hR₂_cont hF_lip hR_lip
    hε₁_lt hε hab σ hx₁_cont hx₁_ball hx₁_int (fun t ht ↦ hx₁_sgn t (Set.Ioo_subset_Icc_self ht))
    hx₂_cont hx₂_ball hx₂_int (fun t ht ↦ hx₂_sgn t (Set.Ioo_subset_Icc_self ht))

section CrossingGronwall

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {D B : Set E} {h : ℝ → E → ℝ} {dh : ℝ × E → (ℝ × E) →L[ℝ] ℝ}
variable {F₁ F₂ : ℝ → E → E} {R₁ R₂ : ℝ → ℝ → E → E}
variable {r₀ ε₁ εdom δ₀ c MF MR Mht Mhx : ℝ} {KF KR : ℝ≥0} {z₁ : E}
variable (hc : 0 < c) (hMF : 0 ≤ MF) (hMR : 0 ≤ MR) (hMhx : 0 ≤ Mhx)
variable (hB_sub : B ⊆ D) (hBall_sub : Metric.closedBall z₁ r₀ ⊆ B)
variable (hh_diff : ∀ p ∈ Set.univ ×ˢ D, HasFDerivAt (Function.uncurry h) (dh p) p)
variable (h_dh_bd : ∀ t : ℝ, ∀ x ∈ B, |dh (t, x) (1, 0)| ≤ Mht ∧
  ∀ v : E, |dh (t, x) (0, v)| ≤ Mhx * ‖v‖)
variable (hF_bd : ∀ t : ℝ, ∀ x ∈ B, ‖F₁ t x‖ ≤ MF ∧ ‖F₂ t x‖ ≤ MF)
variable (hR_bd : ∀ ε ∈ Set.Ioo (-ε₁) ε₁, ∀ t : ℝ, ∀ x ∈ B, ‖R₁ ε t x‖ ≤ MR ∧ ‖R₂ ε t x‖ ≤ MR)
variable (hD_open : IsOpen D) (hdh_cont : ContinuousOn dh (Set.univ ×ˢ D))
variable (h_trans : ∀ t : ℝ, ∀ x ∈ B, |h t x| ≤ 2 * δ₀ → c ≤ |dh (t, x) (1, 0)|)
variable (hF₁_cont : ContinuousOn (Function.uncurry F₁) (Set.univ ×ˢ D))
variable (hF₂_cont : ContinuousOn (Function.uncurry F₂) (Set.univ ×ˢ D))
variable (hR₁_cont : ContinuousOn (fun p : ℝ × ℝ × E ↦ R₁ p.1 p.2.1 p.2.2)
  (Set.Ioo (-εdom) εdom ×ˢ Set.univ ×ˢ D))
variable (hR₂_cont : ContinuousOn (fun p : ℝ × ℝ × E ↦ R₂ p.1 p.2.1 p.2.2)
  (Set.Ioo (-εdom) εdom ×ˢ Set.univ ×ˢ D))
variable (hF_lip : ∀ t : ℝ, LipschitzOnWith KF (F₁ t) (Metric.closedBall z₁ r₀) ∧
  LipschitzOnWith KF (F₂ t) (Metric.closedBall z₁ r₀))
variable (hR_lip : ∀ ε ∈ Set.Ioo (-ε₁) ε₁, ∀ t : ℝ,
  LipschitzOnWith KR (R₁ ε t) (Metric.closedBall z₁ r₀) ∧
  LipschitzOnWith KR (R₂ ε t) (Metric.closedBall z₁ r₀))
variable (hε₁_lt : ε₁ < εdom) (hδ₀ : 0 < δ₀)

include hMF hMR hMhx hB_sub hBall_sub hh_diff h_dh_bd hF_bd hR_bd in
private lemma crossing_slope_bounds {ε τ tL tR r_dh s_sgn : ℝ} {x_ref : E} {y : ℝ → E}
    (hε : |ε| < ε₁) (hε_trans : Mhx * (MF + ε₁ * MR) * |ε| ≤ c / 8)
    (hs_abs : |s_sgn| = 1) (hw_r : ∀ t ∈ Set.Icc tL tR, dist t τ < r_dh)
    (hr_dh : ∀ ⦃p : ℝ × E⦄, dist p (τ, x_ref) < r_dh →
      dist (dh p (1, 0)) (dh (τ, x_ref) (1, 0)) < c / 16)
    (hy_b : ∀ t ∈ Set.Icc tL tR, y t ∈ Metric.closedBall z₁ r₀)
    (hy_i : ∀ t₁ ∈ Set.Icc tL tR, ∀ t₂ ∈ Set.Icc tL tR,
      y t₂ - y t₁ = ∫ s in t₁..t₂, localEffectiveRHS h F₁ F₂ R₁ R₂ ε s (y s))
    (hy_d : ∀ t ∈ Set.Icc tL tR, dist (y t) x_ref < r_dh) :
    ∀ (u v : ℝ), tL ≤ u → u ≤ v → v ≤ tR →
      (s_sgn * dh (τ, x_ref) (1, 0) - 3 * c / 16) * (v - u) ≤
        s_sgn * h v (y v) - s_sgn * h u (y u) ∧
      s_sgn * h v (y v) - s_sgn * h u (y u) ≤
        (s_sgn * dh (τ, x_ref) (1, 0) + 3 * c / 16) * (v - u) := by
  intro u v hu huv hv
  let D₀ : ℝ := s_sgn * dh (τ, x_ref) (1, 0)
  have hu_w : u ∈ Set.Icc tL tR := ⟨hu, huv.trans hv⟩
  have hv_w : v ∈ Set.Icc tL tR := ⟨hu.trans huv, hv⟩
  have hyu_D : y u ∈ D := hB_sub (hBall_sub (hy_b u hu_w))
  have hh_c : ContinuousOn (Function.uncurry h) (Set.univ ×ˢ D) :=
    fun p hp ↦ (hh_diff p hp).continuousAt.continuousWithinAt
  have hh_u : ContinuousOn (fun t ↦ h t (y u)) (Set.Icc u v) :=
    hh_c.comp (continuousOn_id.prodMk continuousOn_const) fun t _ ↦ ⟨Set.mem_univ t, hyu_D⟩
  have hdiff_d : ∀ t ∈ Set.Ioo u v, |s_sgn * dh (t, y u) (1, 0) - D₀| < c / 16 := fun t ht ↦ by
    have hd := hr_dh (show dist (t, y u) (τ, x_ref) < r_dh by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨hw_r t ⟨hu.trans ht.1.le, ht.2.le.trans hv⟩, hy_d u hu_w⟩)
    rw [Real.dist_eq] at hd
    rwa [← mul_sub, abs_mul, hs_abs, one_mul]
  have hd_u : ∀ t ∈ interior (Set.Icc u v),
      HasDerivAt (fun s ↦ s_sgn * h s (y u)) (s_sgn * dh (t, y u) (1, 0)) t := fun t _ ↦ by
    have hdh := (hh_diff (t, y u) ⟨Set.mem_univ t, hyu_D⟩).comp_hasDerivAt t
      (HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t (y u)))
    simpa only [Function.comp_def, Function.uncurry_apply_pair, id_eq] using hdh.const_mul s_sgn
  have hmono_lo : MonotoneOn (fun t ↦ s_sgn * h t (y u) - (D₀ - c / 16) * t) (Set.Icc u v) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc u v)
      ((continuousOn_const.mul hh_u).sub (continuousOn_const.mul continuousOn_id))
      (fun t ht ↦ ((hd_u t ht).sub
        ((hasDerivAt_id t).const_mul (D₀ - c / 16))).hasDerivWithinAt)
      fun t ht ↦ by rw [interior_Icc] at ht; linarith [(abs_lt.mp (hdiff_d t ht)).1]
  have hmono_hi : MonotoneOn (fun t ↦ (D₀ + c / 16) * t - s_sgn * h t (y u)) (Set.Icc u v) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc u v)
      ((continuousOn_const.mul continuousOn_id).sub (continuousOn_const.mul hh_u))
      (fun t ht ↦ (((hasDerivAt_id t).const_mul (D₀ + c / 16)).sub
        (hd_u t ht)).hasDerivWithinAt)
      fun t ht ↦ by rw [interior_Icc] at ht; linarith [(abs_lt.mp (hdiff_d t ht)).2]
  have hm_lo := hmono_lo ⟨le_rfl, huv⟩ ⟨huv, le_rfl⟩ huv
  have hm_hi := hmono_hi ⟨le_rfl, huv⟩ ⟨huv, le_rfl⟩ huv
  dsimp only at hm_lo hm_hi
  have hhl := switching_lip_closedBall (t₁ := v) (t₂ := v) hMhx hB_sub hBall_sub hh_diff h_dh_bd
    (hy_b u hu_w) (hy_b v hv_w)
  simp only [sub_self, abs_zero, mul_zero, zero_add, ← dist_eq_norm] at hhl
  have hy_step := integral_curve_norm_diff_le hMF hMR hF_bd hR_bd hε
    (fun s hs ↦ hBall_sub (hy_b s hs)) hy_i hu_w hv_w
  rw [abs_of_nonneg (sub_nonneg.mpr huv)] at hy_step
  have h_x_part : |s_sgn * (h v (y v) - h v (y u))| ≤ (c / 8) * (v - u) :=
    calc |s_sgn * (h v (y v) - h v (y u))| = |h v (y v) - h v (y u)| := by
          rw [abs_mul, hs_abs, one_mul]
      _ ≤ Mhx * dist (y v) (y u) := hhl
      _ ≤ Mhx * (|ε| * (MF + ε₁ * MR) * (v - u)) := mul_le_mul_of_nonneg_left hy_step hMhx
      _ = (Mhx * (MF + ε₁ * MR) * |ε|) * (v - u) := by ring
      _ ≤ (c / 8) * (v - u) := mul_le_mul_of_nonneg_right hε_trans (sub_nonneg.mpr huv)
  have hx_bd := abs_le.mp h_x_part
  exact ⟨by linarith, by linarith⟩

include hc hMF hMR hMhx hB_sub hBall_sub hh_diff h_dh_bd hF_bd hR_bd hD_open hdh_cont h_trans
  hF₁_cont hF₂_cont hR₁_cont hR₂_cont hF_lip hR_lip hε₁_lt hδ₀

private lemma one_crossing_gronwall [CompleteSpace E] {ε a₀ τ b₀ : ℝ} {x₁ : ℝ → E}
    (hε : |ε| < ε₁) (hε_trans : Mhx * (MF + ε₁ * MR) * |ε| ≤ c / 8)
    (haτ : a₀ < τ) (hτb : τ < b₀) (hx₁_cont : ContinuousOn x₁ (Set.Icc a₀ b₀))
    (hx₁_ball : ∀ t ∈ Set.Icc a₀ b₀, x₁ t ∈ Metric.closedBall z₁ r₀)
    (hx₁_int : ∀ t₁ ∈ Set.Icc a₀ b₀, ∀ t₂ ∈ Set.Icc a₀ b₀,
      x₁ t₂ - x₁ t₁ = ∫ s in t₁..t₂, localEffectiveRHS h F₁ F₂ R₁ R₂ ε s (x₁ s))
    (hx₁_0 : h τ (x₁ τ) = 0) (hx₁_ne : ∀ t ∈ Set.Icc a₀ b₀, t ≠ τ → h t (x₁ t) ≠ 0) :
    ∃ δ_loc > 0, ∃ L > 0, ∀ {x₂ : ℝ → E}, ContinuousOn x₂ (Set.Icc a₀ b₀) →
      (∀ t ∈ Set.Icc a₀ b₀, x₂ t ∈ Metric.closedBall z₁ r₀) →
      (∀ t₁ ∈ Set.Icc a₀ b₀, ∀ t₂ ∈ Set.Icc a₀ b₀,
        x₂ t₂ - x₂ t₁ = ∫ s in t₁..t₂, localEffectiveRHS h F₁ F₂ R₁ R₂ ε s (x₂ s)) →
      dist (x₂ a₀) (x₁ a₀) < δ_loc → dist (x₂ b₀) (x₁ b₀) ≤ L * dist (x₂ a₀) (x₁ a₀) := by
  have hε₁_nn : 0 ≤ ε₁ := (abs_nonneg ε).trans hε.le
  let CG : ℝ := MF + ε₁ * MR; let K_ε := Real.toNNReal (|ε| * ((KF : ℝ) + ε₁ * (KR : ℝ)))
  have hCG_nn : 0 ≤ CG := add_nonneg hMF (mul_nonneg hε₁_nn hMR)
  have hτ_mem : τ ∈ Set.Icc a₀ b₀ := ⟨haτ.le, hτb.le⟩
  have hc_τ : c ≤ |dh (τ, x₁ τ) (1, 0)| := h_trans τ (x₁ τ) (hBall_sub (hx₁_ball τ hτ_mem))
    (by rw [hx₁_0, abs_zero]; positivity)
  let s_sgn : ℝ := if 0 < dh (τ, x₁ τ) (1, 0) then 1 else -1
  have hs_abs : |s_sgn| = 1 := by dsimp [s_sgn]; split_ifs <;> simp
  have hdh_at : ContinuousAt (fun p : ℝ × E ↦ dh p (1, 0)) (τ, x₁ τ) :=
    ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : E))).continuous).continuousAt.comp
      (hdh_cont.continuousAt ((isOpen_univ.prod hD_open).mem_nhds
        ⟨Set.mem_univ τ, hB_sub (hBall_sub (hx₁_ball τ hτ_mem))⟩))
  obtain ⟨r_dh, hr_dh_pos, hr_dh⟩ := Metric.continuousAt_iff.mp hdh_at (c / 16) (by positivity)
  obtain ⟨w_x, hw_x_pos, hw_x⟩ := Metric.continuousWithinAt_iff.mp
    (hx₁_cont τ hτ_mem) (r_dh / 3) (by positivity)
  let w : ℝ := min ((τ - a₀) / 2) (min ((b₀ - τ) / 2)
    (min (r_dh / 2) (min (w_x / 2) (r_dh / (6 * (|ε| * CG + 1))))))
  have hw_pos : 0 < w := lt_min (by linarith) (lt_min (by linarith)
    (lt_min (half_pos hr_dh_pos) (lt_min (half_pos hw_x_pos) (by positivity))))
  have hw1 : w ≤ (τ - a₀) / 2 := min_le_left _ _
  have hw2 : w ≤ (b₀ - τ) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hw4 : w ≤ r_dh / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hw5 : w ≤ w_x / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hw6 : w ≤ r_dh / (6 * (|ε| * CG + 1)) :=
    (min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  let tL : ℝ := τ - w; let tR : ℝ := τ + w
  have ha_tL : a₀ < tL := by dsimp [tL]; linarith
  have htL_τ : tL < τ := by dsimp [tL]; linarith
  have hτ_tR : τ < tR := by dsimp [tR]; linarith
  have htR_b : tR < b₀ := by dsimp [tR]; linarith
  have hIcc_w : Set.Icc tL tR ⊆ Set.Icc a₀ b₀ := Set.Icc_subset_Icc ha_tL.le htR_b.le
  have hw_r : ∀ t ∈ Set.Icc tL tR, dist t τ < r_dh := fun t ht ↦ by
    rw [Real.dist_eq]; have h1 : |t - τ| ≤ w := abs_le.mpr
      ⟨by dsimp [tL] at ht; linarith [ht.1], by dsimp [tR] at ht; linarith [ht.2]⟩
    linarith [hw4, hr_dh_pos]
  have hw_eps : |ε| * CG * (2 * w) < r_dh / 3 :=
    calc |ε| * CG * (2 * w) ≤ |ε| * CG * (2 * (r_dh / (6 * (|ε| * CG + 1)))) :=
          mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (abs_nonneg _) hCG_nn)
      _ = (2 * (|ε| * CG) * r_dh) / (6 * (|ε| * CG + 1)) := by ring
      _ < r_dh / 3 := by rw [div_lt_div_iff₀ (by positivity) three_pos]; nlinarith
  have hx₁_w_dist : ∀ t ∈ Set.Icc tL tR, dist (x₁ t) (x₁ τ) < r_dh / 3 := fun t ht ↦ by
    have h1 : |t - τ| ≤ w := abs_le.mpr
      ⟨by dsimp [tL] at ht; linarith [ht.1], by dsimp [tR] at ht; linarith [ht.2]⟩
    exact hw_x (hIcc_w ht) (by rw [Real.dist_eq]; linarith [hw5, hw_x_pos])
  let D₀ : ℝ := s_sgn * dh (τ, x₁ τ) (1, 0)
  have hs_dh_τ : c ≤ D₀ := by
    dsimp [D₀, s_sgn]; split_ifs with hp
    · simpa [abs_of_pos hp] using hc_τ
    · rw [neg_one_mul]; simpa [abs_of_nonpos (not_lt.mp hp)] using hc_τ
  have hx₁_bounds := crossing_slope_bounds hMF hMR hMhx hB_sub hBall_sub hh_diff h_dh_bd hF_bd
    hR_bd hε hε_trans hs_abs hw_r hr_dh (fun t ht ↦ hx₁_ball t (hIcc_w ht))
    (fun t₁ ht₁ t₂ ht₂ ↦ hx₁_int t₁ (hIcc_w ht₁) t₂ (hIcc_w ht₂))
    fun t ht ↦ (hx₁_w_dist t ht).trans (by linarith [hr_dh_pos])
  have hx₁_slope : ∀ {u v : ℝ}, tL ≤ u → u ≤ v → v ≤ tR →
      (c / 2) * (v - u) ≤ s_sgn * h v (x₁ v) - s_sgn * h u (x₁ u) := fun {u v} hu huv hv ↦ by
    have hb := (hx₁_bounds u v hu huv hv).1
    have hc_le : c / 2 ≤ D₀ - 3 * c / 16 := by linarith
    exact (mul_le_mul_of_nonneg_right hc_le (sub_nonneg.mpr huv)).trans hb
  have hx₁_tL_neg : s_sgn * h tL (x₁ tL) ≤ -(c / 2) * w := by
    have hs := hx₁_slope le_rfl htL_τ.le hτ_tR.le
    rw [hx₁_0, mul_zero, zero_sub] at hs; linarith [show τ - tL = w by dsimp [tL]; ring]
  have hx₁_tL_ge : -(D₀ + 3 * c / 16) * w ≤ s_sgn * h tL (x₁ tL) := by
    have hb := (hx₁_bounds tL τ le_rfl htL_τ.le hτ_tR.le).2
    rw [hx₁_0, mul_zero, zero_sub] at hb
    linarith [show τ - tL = w by dsimp [tL]; ring]
  have hIcc_pre : Set.Icc a₀ tL ⊆ Set.Icc a₀ b₀ := Set.Icc_subset_Icc_right (htL_τ.le.trans hτb.le)
  have hIcc_post : Set.Icc tR b₀ ⊆ Set.Icc a₀ b₀ := Set.Icc_subset_Icc_left (haτ.le.trans hτ_tR.le)
  obtain ⟨δ_pre, hδ_pre, h_pre⟩ := no_crossing_gronwall hMhx hB_sub hBall_sub hh_diff h_dh_bd
    hF₁_cont hF₂_cont hR₁_cont hR₂_cont hF_lip hR_lip hε₁_lt hε ha_tL (hx₁_cont.mono hIcc_pre)
    (fun t ht ↦ hx₁_ball t (hIcc_pre ht)) (fun t₁ ht₁ t₂ ht₂ ↦ hx₁_int t₁ (hIcc_pre ht₁) t₂
      (hIcc_pre ht₂)) fun t ht h0 ↦ absurd h0 (hx₁_ne t (hIcc_pre ht) (by linarith [ht.2]))
  obtain ⟨δ_post, hδ_post, h_post⟩ := no_crossing_gronwall hMhx hB_sub hBall_sub hh_diff h_dh_bd
    hF₁_cont hF₂_cont hR₁_cont hR₂_cont hF_lip hR_lip hε₁_lt hε htR_b (hx₁_cont.mono hIcc_post)
    (fun t ht ↦ hx₁_ball t (hIcc_post ht)) (fun t₁ ht₁ t₂ ht₂ ↦ hx₁_int t₁ (hIcc_post ht₁) t₂
      (hIcc_post ht₂)) fun t ht h0 ↦ absurd h0 (hx₁_ne t (hIcc_post ht) (by linarith [ht.1]))
  let L_pre : ℝ := Real.exp ((K_ε : ℝ) * (tL - a₀))
  let L_mid : ℝ := (1 + 4 * |ε| * CG * Mhx / c) * Real.exp ((K_ε : ℝ) * (2 * w))
  let L_post : ℝ := Real.exp ((K_ε : ℝ) * (b₀ - tR))
  have hLpre_pos : 0 < L_pre := Real.exp_pos _
  have hLmid_pos : 0 < L_mid := mul_pos
    (add_pos_of_pos_of_nonneg zero_lt_one (by positivity)) (Real.exp_pos _)
  have hLpost_pos : 0 < L_post := Real.exp_pos _
  let δ_mid : ℝ := min (r_dh / 3) ((c * w) / (16 * (Mhx + 1)))
  have hδ_mid_pos : 0 < δ_mid :=
    lt_min (div_pos hr_dh_pos three_pos) (div_pos (mul_pos hc hw_pos) (by positivity))
  let δ_loc : ℝ := min δ_pre (min (δ_mid / L_pre) (δ_post / (L_pre * L_mid)))
  have hLmid_nn : 0 ≤ L_mid := hLmid_pos.le
  refine ⟨δ_loc, lt_min hδ_pre (lt_min (div_pos hδ_mid_pos hLpre_pos)
    (div_pos hδ_post (mul_pos hLpre_pos hLmid_pos))), L_pre * L_mid * L_post,
    mul_pos (mul_pos hLpre_pos hLmid_pos) hLpost_pos,
    fun {x₂} hx₂_cont hx₂_ball hx₂_int hdist ↦ ?_⟩
  have hd_tL := h_pre (hx₂_cont.mono hIcc_pre) (fun t ht ↦ hx₂_ball t (hIcc_pre ht))
    (fun t₁ ht₁ t₂ ht₂ ↦ hx₂_int t₁ (hIcc_pre ht₁) t₂ (hIcc_pre ht₂))
    (lt_of_lt_of_le hdist (min_le_left _ _)) tL ⟨ha_tL.le, le_rfl⟩
  have hd_tL_lt : dist (x₂ tL) (x₁ tL) < δ_mid :=
    calc dist (x₂ tL) (x₁ tL) ≤ dist (x₂ a₀) (x₁ a₀) * L_pre := hd_tL
      _ < (δ_mid / L_pre) * L_pre := mul_lt_mul_of_pos_right
          (lt_of_lt_of_le hdist ((min_le_right _ _).trans (min_le_left _ _))) hLpre_pos
      _ = δ_mid := div_mul_cancel₀ _ hLpre_pos.ne'
  have hx₂_tL_diff : |s_sgn * h tL (x₂ tL) - s_sgn * h tL (x₁ tL)| < c * w / 16 := by
    have hdiff := switching_lip_closedBall (t₁ := tL) (t₂ := tL) hMhx hB_sub hBall_sub hh_diff
      h_dh_bd (hx₁_ball tL (hIcc_w ⟨le_rfl, by linarith⟩))
      (hx₂_ball tL (hIcc_w ⟨le_rfl, by linarith⟩))
    simp only [sub_self, abs_zero, mul_zero, zero_add, ← dist_eq_norm] at hdiff
    have hlt : |h tL (x₂ tL) - h tL (x₁ tL)| < c * w / 16 :=
      calc |h tL (x₂ tL) - h tL (x₁ tL)| ≤ (Mhx + 1) * dist (x₂ tL) (x₁ tL) :=
            hdiff.trans (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)
        _ < (Mhx + 1) * ((c * w) / (16 * (Mhx + 1))) :=
            mul_lt_mul_of_pos_left (hd_tL_lt.trans_le (min_le_right _ _)) (by positivity)
        _ = c * w / 16 := by field_simp
    rwa [← mul_sub, abs_mul, hs_abs, one_mul]
  have hx₂_tL_neg : s_sgn * h tL (x₂ tL) < -(c / 4) * w := by
    linarith [(abs_lt.mp hx₂_tL_diff).2, hx₁_tL_neg, mul_pos hc hw_pos]
  have hx₂_bounds := crossing_slope_bounds hMF hMR hMhx hB_sub hBall_sub hh_diff h_dh_bd hF_bd
    hR_bd hε hε_trans hs_abs hw_r hr_dh (fun t ht ↦ hx₂_ball t (hIcc_w ht))
    (fun t₁ ht₁ t₂ ht₂ ↦ hx₂_int t₁ (hIcc_w ht₁) t₂ (hIcc_w ht₂)) fun t ht ↦ by
      have hx₂_step : dist (x₂ t) (x₂ tL) ≤ |ε| * CG * (t - tL) := by
        have hb := integral_curve_norm_diff_le hMF hMR hF_bd hR_bd hε
          (fun s hs ↦ hBall_sub (hx₂_ball s hs)) hx₂_int
          (hIcc_w ⟨le_rfl, by linarith⟩) (hIcc_w ht)
        rwa [abs_of_nonneg (sub_nonneg.mpr ht.1)] at hb
      have h2t : dist (x₂ t) (x₂ tL) < r_dh / 3 :=
        (hx₂_step.trans (mul_le_mul_of_nonneg_left (by dsimp [tL, tR] at ht; linarith [ht.2])
          (mul_nonneg (abs_nonneg _) hCG_nn))).trans_lt hw_eps
      calc dist (x₂ t) (x₁ τ) ≤ dist (x₂ t) (x₂ tL) + dist (x₂ tL) (x₁ tL) +
            dist (x₁ tL) (x₁ τ) := dist_triangle4 (x₂ t) (x₂ tL) (x₁ tL) (x₁ τ)
        _ < r_dh / 3 + r_dh / 3 + r_dh / 3 := add_lt_add (add_lt_add h2t
            (hd_tL_lt.trans_le (min_le_left _ _))) (hx₁_w_dist tL ⟨le_rfl, by linarith⟩)
        _ = r_dh := by ring
  have hx₂_slope : ∀ {u v : ℝ}, tL ≤ u → u ≤ v → v ≤ tR →
      (c / 2) * (v - u) ≤ s_sgn * h v (x₂ v) - s_sgn * h u (x₂ u) := fun {u v} hu huv hv ↦ by
    have hb := (hx₂_bounds u v hu huv hv).1
    have hc_le : c / 2 ≤ D₀ - 3 * c / 16 := by linarith
    exact (mul_le_mul_of_nonneg_right hc_le (sub_nonneg.mpr huv)).trans hb
  have hx₂_tR_pos : (c / 4) * w < s_sgn * h tR (x₂ tR) := by
    have hs := (hx₂_bounds tL tR le_rfl (by linarith) le_rfl).1
    have hdiff_2w : tR - tL = 2 * w := by dsimp [tL, tR]; ring
    rw [hdiff_2w] at hs
    have hlo_tL : -(D₀ + c / 4) * w < s_sgn * h tL (x₂ tL) := by
      linarith [(abs_lt.mp hx₂_tL_diff).1, hx₁_tL_ge]
    nlinarith [hs_dh_τ, hw_pos, hc]
  have hh_c : ContinuousOn (Function.uncurry h) (Set.univ ×ˢ D) :=
    fun p hp ↦ (hh_diff p hp).continuousAt.continuousWithinAt
  have hh_x₂_w : ContinuousOn (fun t ↦ h t (x₂ t)) (Set.Icc tL tR) :=
    hh_c.comp (continuousOn_id.prodMk (hx₂_cont.mono hIcc_w)) fun t ht ↦
      ⟨Set.mem_univ t, hB_sub (hBall_sub (hx₂_ball t (hIcc_w ht)))⟩
  obtain ⟨τ₂, hτ₂_oo, hτ₂_0⟩ : ∃ τ₂ ∈ Set.Ioo tL tR, h τ₂ (x₂ τ₂) = 0 := by
    have hcc : ∃ τ₂ ∈ Set.Icc tL tR, h τ₂ (x₂ τ₂) = 0 := by
      obtain h_eq | h_eq : s_sgn = 1 ∨ s_sgn = -1 := by dsimp [s_sgn]; split_ifs <;> simp
      · rw [h_eq, one_mul] at hx₂_tL_neg hx₂_tR_pos
        exact intermediate_value_Icc (by linarith) hh_x₂_w
          ⟨by linarith [mul_pos (div_pos hc four_pos) hw_pos],
           by linarith [mul_pos (div_pos hc four_pos) hw_pos]⟩
      · rw [h_eq] at hx₂_tL_neg hx₂_tR_pos
        exact intermediate_value_Icc' (by linarith) hh_x₂_w
          ⟨by linarith [mul_pos (div_pos hc four_pos) hw_pos],
           by linarith [mul_pos (div_pos hc four_pos) hw_pos]⟩
    obtain ⟨τ₂, hτ₂_cc, hτ₂_0⟩ := hcc
    exact ⟨τ₂, ⟨lt_of_le_of_ne hτ₂_cc.1 (fun he ↦ by
        rw [he, hτ₂_0, mul_zero] at hx₂_tL_neg; linarith [mul_pos (div_pos hc four_pos) hw_pos]),
      lt_of_le_of_ne hτ₂_cc.2 (fun he ↦ by
        rw [← he, hτ₂_0, mul_zero] at hx₂_tR_pos; linarith [mul_pos (div_pos hc four_pos) hw_pos])⟩,
      hτ₂_0⟩
  let u₁ := min τ τ₂; let u₂ := max τ τ₂
  have htL_u₁ : tL < u₁ := lt_min htL_τ hτ₂_oo.1; have hu₂_tR : u₂ < tR := max_lt hτ_tR hτ₂_oo.2
  have hsgn_before : ∀ t ∈ Set.Ioo tL u₁, s_sgn * h t (x₁ t) < 0 ∧ s_sgn * h t (x₂ t) < 0 :=
    fun t ht ↦ by
      have h1 := hx₁_slope ht.1.le (ht.2.le.trans (min_le_left _ _)) hτ_tR.le
      have h2 := hx₂_slope ht.1.le (ht.2.le.trans (min_le_right _ _)) hτ₂_oo.2.le
      rw [hx₁_0, mul_zero, zero_sub] at h1; rw [hτ₂_0, mul_zero, zero_sub] at h2
      have hc1 : 0 < (c / 2) * (τ - t) :=
        mul_pos (half_pos hc) (sub_pos.mpr (ht.2.trans_le (min_le_left _ _)))
      have hc2 : 0 < (c / 2) * (τ₂ - t) :=
        mul_pos (half_pos hc) (sub_pos.mpr (ht.2.trans_le (min_le_right _ _)))
      exact ⟨by linarith, by linarith⟩
  have hsgn_after : ∀ t ∈ Set.Ioo u₂ tR, 0 < s_sgn * h t (x₁ t) ∧ 0 < s_sgn * h t (x₂ t) :=
    fun t ht ↦ by
      have h1 := hx₁_slope htL_τ.le ((le_max_left _ _).trans ht.1.le) ht.2.le
      have h2 := hx₂_slope hτ₂_oo.1.le ((le_max_right _ _).trans ht.1.le) ht.2.le
      rw [hx₁_0, mul_zero, sub_zero] at h1; rw [hτ₂_0, mul_zero, sub_zero] at h2
      have hc1 : 0 < (c / 2) * (t - τ) :=
        mul_pos (half_pos hc) (sub_pos.mpr (lt_of_le_of_lt (le_max_left _ _) ht.1))
      have hc2 : 0 < (c / 2) * (t - τ₂) :=
        mul_pos (half_pos hc) (sub_pos.mpr (lt_of_le_of_lt (le_max_right _ _) ht.1))
      exact ⟨by linarith, by linarith⟩
  have hs_neg : ∀ {r : ℝ}, s_sgn * r < 0 → if decide (s_sgn < 0) then 0 < r else r < 0 :=
    fun hr ↦ by
      obtain h_eq | h_eq : s_sgn = 1 ∨ s_sgn = -1 := by dsimp [s_sgn]; split_ifs <;> simp
      · simp only [h_eq, show ¬(1 : ℝ) < 0 by norm_num, decide_false, Bool.false_eq_true,
          ↓reduceIte, one_mul] at hr ⊢
        exact hr
      · simp only [h_eq, show (-1 : ℝ) < 0 by norm_num, decide_true, ↓reduceIte] at hr ⊢
        linarith
  have hs_pos : ∀ {r : ℝ}, 0 < s_sgn * r → if decide (0 < s_sgn) then 0 < r else r < 0 :=
    fun hr ↦ by
      obtain h_eq | h_eq : s_sgn = 1 ∨ s_sgn = -1 := by dsimp [s_sgn]; split_ifs <;> simp
      · simp only [h_eq, zero_lt_one, decide_true, ↓reduceIte, one_mul] at hr ⊢
        exact hr
      · simp only [h_eq, show ¬(0 : ℝ) < -1 by norm_num, decide_false, Bool.false_eq_true,
          ↓reduceIte] at hr ⊢
        linarith
  have hIcc1 : Set.Icc tL u₁ ⊆ Set.Icc a₀ b₀ :=
    Set.Icc_subset_Icc ha_tL.le (min_le_max.trans (hu₂_tR.le.trans htR_b.le))
  have hIcc2 : Set.Icc u₂ tR ⊆ Set.Icc a₀ b₀ :=
    Set.Icc_subset_Icc (ha_tL.le.trans (htL_u₁.le.trans min_le_max)) htR_b.le
  have hgr_before := zone_gronwall_of_sgn hB_sub hBall_sub hF₁_cont hF₂_cont hR₁_cont hR₂_cont
    hF_lip hR_lip hε₁_lt hε htL_u₁ (decide (s_sgn < 0)) (hx₁_cont.mono hIcc1)
    (fun t ht ↦ hx₁_ball t (hIcc1 ht)) (fun t₁ ht₁ t₂ ht₂ ↦ hx₁_int t₁ (hIcc1 ht₁) t₂
      (hIcc1 ht₂)) (fun t ht ↦ hs_neg (hsgn_before t ht).1) (hx₂_cont.mono hIcc1)
    (fun t ht ↦ hx₂_ball t (hIcc1 ht)) (fun t₁ ht₁ t₂ ht₂ ↦ hx₂_int t₁ (hIcc1 ht₁) t₂
      (hIcc1 ht₂)) (fun t ht ↦ hs_neg (hsgn_before t ht).2) u₁ ⟨htL_u₁.le, le_rfl⟩
  have hgr_after := zone_gronwall_of_sgn hB_sub hBall_sub hF₁_cont hF₂_cont hR₁_cont hR₂_cont hF_lip
    hR_lip hε₁_lt hε hu₂_tR (decide (0 < s_sgn)) (hx₁_cont.mono hIcc2)
    (fun t ht ↦ hx₁_ball t (hIcc2 ht)) (fun t₁ ht₁ t₂ ht₂ ↦ hx₁_int t₁ (hIcc2 ht₁) t₂
      (hIcc2 ht₂)) (fun t ht ↦ hs_pos (hsgn_after t ht).1) (hx₂_cont.mono hIcc2)
    (fun t ht ↦ hx₂_ball t (hIcc2 ht)) (fun t₁ ht₁ t₂ ht₂ ↦ hx₂_int t₁ (hIcc2 ht₁) t₂
      (hIcc2 ht₂)) (fun t ht ↦ hs_pos (hsgn_after t ht).2) tR ⟨hu₂_tR.le, le_rfl⟩
  have hu_gap : u₂ - u₁ ≤ (2 * Mhx / c) * dist (x₂ u₁) (x₁ u₁) := by
    have hu₁_w : u₁ ∈ Set.Icc tL tR := ⟨htL_u₁.le, min_le_max.trans hu₂_tR.le⟩
    have hu₂_w : u₂ ∈ Set.Icc tL tR := ⟨htL_u₁.le.trans min_le_max, hu₂_tR.le⟩
    have hdiff_u₁ := switching_lip_closedBall (t₁ := u₁) (t₂ := u₁) hMhx hB_sub hBall_sub hh_diff
      h_dh_bd (hx₁_ball u₁ (hIcc_w hu₁_w)) (hx₂_ball u₁ (hIcc_w hu₁_w))
    simp only [sub_self, abs_zero, mul_zero, zero_add, ← dist_eq_norm] at hdiff_u₁
    have hcm : (c / 2) * (u₂ - u₁) ≤ Mhx * dist (x₂ u₁) (x₁ u₁) := by
      rcases le_total τ τ₂ with hle | hle
      · have eu₁ : u₁ = τ := min_eq_left hle; have eu₂ : u₂ = τ₂ := max_eq_right hle
        have hs : (c / 2) * (τ₂ - τ) ≤ -(s_sgn * h τ (x₂ τ)) := by
          have := hx₂_slope htL_τ.le hle hτ₂_oo.2.le
          rwa [hτ₂_0, mul_zero, zero_sub] at this
        have hbd : -(s_sgn * h τ (x₂ τ)) ≤ Mhx * dist (x₂ u₁) (x₁ u₁) := by
          calc -(s_sgn * h τ (x₂ τ)) ≤ |h τ (x₂ τ) - h τ (x₁ τ)| := by
                rw [hx₁_0, sub_zero]
                exact (le_abs_self _).trans_eq (by rw [abs_neg, abs_mul, hs_abs, one_mul])
            _ ≤ Mhx * dist (x₂ u₁) (x₁ u₁) := by rw [← eu₁]; exact hdiff_u₁
        have hgap_c : (c / 2) * (u₂ - u₁) = (c / 2) * (τ₂ - τ) := by rw [eu₁, eu₂]
        linarith [hs, hbd, hgap_c]
      · have eu₁ : u₁ = τ₂ := min_eq_right hle; have eu₂ : u₂ = τ := max_eq_left hle
        have hs : (c / 2) * (τ - τ₂) ≤ -(s_sgn * h τ₂ (x₁ τ₂)) := by
          have := hx₁_slope hτ₂_oo.1.le hle hτ_tR.le
          rwa [hx₁_0, mul_zero, zero_sub] at this
        have hbd : -(s_sgn * h τ₂ (x₁ τ₂)) ≤ Mhx * dist (x₂ u₁) (x₁ u₁) := by
          calc -(s_sgn * h τ₂ (x₁ τ₂)) ≤ |h τ₂ (x₂ τ₂) - h τ₂ (x₁ τ₂)| := by
                rw [hτ₂_0, zero_sub, abs_neg]
                exact (le_abs_self _).trans_eq (by rw [abs_neg, abs_mul, hs_abs, one_mul])
            _ ≤ Mhx * dist (x₂ u₁) (x₁ u₁) := by rw [← eu₁]; exact hdiff_u₁
        have hgap_c : (c / 2) * (u₂ - u₁) = (c / 2) * (τ - τ₂) := by rw [eu₁, eu₂]
        linarith [hs, hbd, hgap_c]
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]; linarith
  have hdist_u₂ : dist (x₂ u₂) (x₁ u₂) ≤ (1 + 4 * |ε| * CG * Mhx / c) * dist (x₂ u₁) (x₁ u₁) := by
    have hu₁_cc := hIcc_w ⟨htL_u₁.le, min_le_max.trans hu₂_tR.le⟩
    have hu₂_cc := hIcc_w ⟨htL_u₁.le.trans min_le_max, hu₂_tR.le⟩
    have hstep1 := integral_curve_norm_diff_le hMF hMR hF_bd hR_bd hε
      (fun t ht ↦ hBall_sub (hx₁_ball t ht)) hx₁_int hu₁_cc hu₂_cc
    have hstep2 := integral_curve_norm_diff_le hMF hMR hF_bd hR_bd hε
      (fun t ht ↦ hBall_sub (hx₂_ball t ht)) hx₂_int hu₁_cc hu₂_cc
    rw [abs_of_nonneg (sub_nonneg.mpr min_le_max)] at hstep1 hstep2
    have htri := dist_triangle4 (x₂ u₂) (x₂ u₁) (x₁ u₁) (x₁ u₂)
    rw [dist_comm (x₁ u₁) (x₁ u₂)] at htri
    calc dist (x₂ u₂) (x₁ u₂) ≤ dist (x₂ u₁) (x₁ u₁) + 2 * (|ε| * CG * (u₂ - u₁)) := by linarith
      _ ≤ dist (x₂ u₁) (x₁ u₁) + 2 * (|ε| * CG * ((2 * Mhx / c) * dist (x₂ u₁) (x₁ u₁))) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hu_gap (mul_nonneg (abs_nonneg _) hCG_nn)) zero_le_two)
      _ = (1 + 4 * |ε| * CG * Mhx / c) * dist (x₂ u₁) (x₁ u₁) := by ring
  have hLmid_fac_nn : 0 ≤ 1 + 4 * |ε| * CG * Mhx / c :=
    add_nonneg zero_le_one (div_nonneg (mul_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) hCG_nn) hMhx) hc.le)
  have hd_tR : dist (x₂ tR) (x₁ tR) ≤ L_mid * dist (x₂ tL) (x₁ tL) := by
    have hexp_sum : Real.exp ((K_ε : ℝ) * (u₁ - tL)) * Real.exp ((K_ε : ℝ) * (tR - u₂)) ≤
        Real.exp ((K_ε : ℝ) * (2 * w)) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      have h1 : (u₁ - tL) + (tR - u₂) ≤ 2 * w := by
        have := min_le_max (a := τ) (b := τ₂); dsimp [tL, tR] at *; linarith
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left h1 K_ε.coe_nonneg
    have hgr_before' : dist (x₂ u₁) (x₁ u₁) ≤
        dist (x₂ tL) (x₁ tL) * Real.exp ((K_ε : ℝ) * (u₁ - tL)) := hgr_before
    have hgr_after' : dist (x₂ tR) (x₁ tR) ≤
        dist (x₂ u₂) (x₁ u₂) * Real.exp ((K_ε : ℝ) * (tR - u₂)) := hgr_after
    have hstep_u2 : dist (x₂ u₂) (x₁ u₂) ≤
        (1 + 4 * |ε| * CG * Mhx / c) *
          (dist (x₂ tL) (x₁ tL) * Real.exp ((K_ε : ℝ) * (u₁ - tL))) :=
      hdist_u₂.trans (mul_le_mul_of_nonneg_left hgr_before' hLmid_fac_nn)
    calc dist (x₂ tR) (x₁ tR)
        ≤ dist (x₂ u₂) (x₁ u₂) * Real.exp ((K_ε : ℝ) * (tR - u₂)) := hgr_after'
      _ ≤ ((1 + 4 * |ε| * CG * Mhx / c) * (dist (x₂ tL) (x₁ tL) *
            Real.exp ((K_ε : ℝ) * (u₁ - tL)))) * Real.exp ((K_ε : ℝ) * (tR - u₂)) :=
          mul_le_mul_of_nonneg_right hstep_u2 (Real.exp_pos _).le
      _ = (1 + 4 * |ε| * CG * Mhx / c) * (Real.exp ((K_ε : ℝ) * (u₁ - tL)) *
            Real.exp ((K_ε : ℝ) * (tR - u₂))) * dist (x₂ tL) (x₁ tL) := by ring
      _ ≤ (1 + 4 * |ε| * CG * Mhx / c) * Real.exp ((K_ε : ℝ) * (2 * w)) *
            dist (x₂ tL) (x₁ tL) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_sum hLmid_fac_nn)
            dist_nonneg
      _ = L_mid * dist (x₂ tL) (x₁ tL) := rfl
  have hd_tR_lt : dist (x₂ tR) (x₁ tR) < δ_post :=
    calc dist (x₂ tR) (x₁ tR) ≤ L_mid * (dist (x₂ a₀) (x₁ a₀) * L_pre) :=
          hd_tR.trans (mul_le_mul_of_nonneg_left hd_tL hLmid_nn)
      _ = (L_pre * L_mid) * dist (x₂ a₀) (x₁ a₀) := by ring
      _ < (L_pre * L_mid) * (δ_post / (L_pre * L_mid)) := mul_lt_mul_of_pos_left
          (lt_of_lt_of_le hdist ((min_le_right _ _).trans (min_le_right _ _)))
          (mul_pos hLpre_pos hLmid_pos)
      _ = δ_post := mul_div_cancel₀ _ (mul_pos hLpre_pos hLmid_pos).ne'
  have hd_b₀ := h_post (hx₂_cont.mono hIcc_post) (fun t ht ↦ hx₂_ball t (hIcc_post ht))
    (fun t₁ ht₁ t₂ ht₂ ↦ hx₂_int t₁ (hIcc_post ht₁) t₂ (hIcc_post ht₂)) hd_tR_lt b₀
    ⟨htR_b.le, le_rfl⟩
  have hd_b₀' : dist (x₂ b₀) (x₁ b₀) ≤ dist (x₂ tR) (x₁ tR) * L_post := hd_b₀
  have hd_tL' : dist (x₂ tL) (x₁ tL) ≤ dist (x₂ a₀) (x₁ a₀) * L_pre := hd_tL
  calc dist (x₂ b₀) (x₁ b₀) ≤ dist (x₂ tR) (x₁ tR) * L_post := hd_b₀'
    _ ≤ (L_mid * (dist (x₂ a₀) (x₁ a₀) * L_pre)) * L_post :=
        mul_le_mul_of_nonneg_right (hd_tR.trans (mul_le_mul_of_nonneg_left hd_tL' hLmid_nn))
          hLpost_pos.le
    _ = (L_pre * L_mid * L_post) * dist (x₂ a₀) (x₁ a₀) := by ring

/-- Inductive piecewise Gronwall Lipschitz dependence across finitely many well-separated
transverse crossings on `[a₀, b₀]`. -/
lemma multi_crossing_gronwall [CompleteSpace E] {min_gap : ℝ} (hgap_pos : 0 < min_gap)
    {ε : ℝ} (hε : |ε| < ε₁) (hε_trans : Mhx * (MF + ε₁ * MR) * |ε| ≤ c / 8) :
    ∀ (n : ℕ) {a₀ b₀ : ℝ} {x₁ : ℝ → E}, a₀ < b₀ → b₀ - a₀ < (n : ℝ) * (min_gap / 2) →
      ContinuousOn x₁ (Set.Icc a₀ b₀) →
      (∀ t ∈ Set.Icc a₀ b₀, x₁ t ∈ Metric.closedBall z₁ r₀) →
      (∀ t₁ ∈ Set.Icc a₀ b₀, ∀ t₂ ∈ Set.Icc a₀ b₀,
        x₁ t₂ - x₁ t₁ = ∫ s in t₁..t₂, localEffectiveRHS h F₁ F₂ R₁ R₂ ε s (x₁ s)) →
      (∀ τ₁ ∈ Set.Icc a₀ b₀, ∀ τ₂ ∈ Set.Icc a₀ b₀,
        h τ₁ (x₁ τ₁) = 0 → h τ₂ (x₁ τ₂) = 0 → τ₁ < τ₂ → min_gap ≤ τ₂ - τ₁) →
      h a₀ (x₁ a₀) ≠ 0 → h b₀ (x₁ b₀) ≠ 0 →
      ∃ δ_loc > 0, ∃ L > 0, ∀ {x₂ : ℝ → E}, ContinuousOn x₂ (Set.Icc a₀ b₀) →
        (∀ t ∈ Set.Icc a₀ b₀, x₂ t ∈ Metric.closedBall z₁ r₀) →
        (∀ t₁ ∈ Set.Icc a₀ b₀, ∀ t₂ ∈ Set.Icc a₀ b₀,
          x₂ t₂ - x₂ t₁ = ∫ s in t₁..t₂, localEffectiveRHS h F₁ F₂ R₁ R₂ ε s (x₂ s)) →
        dist (x₂ a₀) (x₁ a₀) < δ_loc → dist (x₂ b₀) (x₁ b₀) ≤ L * dist (x₂ a₀) (x₁ a₀) := by
  intro n; induction n with
  | zero =>
      intro a₀ b₀ x₁ hab hlen _ _ _ _ _ _; simp only [Nat.cast_zero, zero_mul] at hlen; linarith
  | succ n ih =>
      intro a₀ b₀ x₁ hab hlen hx₁_c hx₁_b hx₁_i hx₁_sep ha_ne hb_ne
      let Z : Set ℝ := {t ∈ Set.Icc a₀ b₀ | h t (x₁ t) = 0}
      by_cases hZ : Z = ∅
      · have hne : ∀ t ∈ Set.Icc a₀ b₀, h t (x₁ t) ≠ 0 := fun t ht h0 ↦ by
          have hmem : t ∈ Z := ⟨ht, h0⟩; rw [hZ] at hmem; exact hmem
        obtain ⟨δ_loc, hδ_loc, hgr⟩ := no_crossing_gronwall hMhx hB_sub hBall_sub hh_diff h_dh_bd
          hF₁_cont hF₂_cont hR₁_cont hR₂_cont hF_lip hR_lip hε₁_lt hε hab hx₁_c hx₁_b hx₁_i hne
        let K_ε := Real.toNNReal (|ε| * ((KF : ℝ) + ε₁ * (KR : ℝ)))
        exact ⟨δ_loc, hδ_loc, Real.exp ((K_ε : ℝ) * (b₀ - a₀)), Real.exp_pos _,
          fun hx₂_c hx₂_b hx₂_i hd ↦ by
            simpa [K_ε, mul_comm] using hgr hx₂_c hx₂_b hx₂_i hd b₀ ⟨hab.le, le_rfl⟩⟩
      · have hZ_ne : Z.Nonempty := Set.nonempty_iff_ne_empty.mpr hZ
        have hh_c : ContinuousOn (Function.uncurry h) (Set.univ ×ˢ D) :=
          fun p hp ↦ (hh_diff p hp).continuousAt.continuousWithinAt
        have hh_x₁ : ContinuousOn (fun t ↦ h t (x₁ t)) (Set.Icc a₀ b₀) :=
          hh_c.comp (continuousOn_id.prodMk hx₁_c) fun t ht ↦
            ⟨Set.mem_univ t, hB_sub (hBall_sub (hx₁_b t ht))⟩
        have hZ_closed : IsClosed Z :=
          hh_x₁.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
        let τ := sInf Z
        have hτ_mem : τ ∈ Z := hZ_closed.csInf_mem hZ_ne ⟨a₀, fun _ hq ↦ hq.1.1⟩
        have haτ : a₀ < τ := lt_of_le_of_ne hτ_mem.1.1 (fun he ↦ ha_ne (he ▸ hτ_mem.2))
        have hτb : τ < b₀ := lt_of_le_of_ne hτ_mem.1.2 (fun he ↦ hb_ne (he ▸ hτ_mem.2))
        let Z' : Set ℝ := {t ∈ Set.Icc (τ + min_gap) b₀ | h t (x₁ t) = 0}
        by_cases hZ' : Z' = ∅
        · have hne : ∀ t ∈ Set.Icc a₀ b₀, t ≠ τ → h t (x₁ t) ≠ 0 := fun t ht hne h0 ↦ by
            have hle : τ ≤ t := csInf_le ⟨a₀, fun _ hq ↦ hq.1.1⟩ ⟨ht, h0⟩
            have hgap := hx₁_sep τ hτ_mem.1 t ht hτ_mem.2 h0 (lt_of_le_of_ne hle (Ne.symm hne))
            have hm : t ∈ Z' := ⟨⟨by linarith, ht.2⟩, h0⟩; rw [hZ'] at hm; exact hm
          exact one_crossing_gronwall hc hMF hMR hMhx hB_sub hBall_sub hh_diff h_dh_bd hF_bd
            hR_bd hD_open hdh_cont h_trans hF₁_cont hF₂_cont hR₁_cont hR₂_cont hF_lip hR_lip
            hε₁_lt hδ₀ hε hε_trans haτ hτb hx₁_c hx₁_b hx₁_i hτ_mem.2 hne
        · have hZ'_ne : Z'.Nonempty := Set.nonempty_iff_ne_empty.mpr hZ'
          have hZ'_closed : IsClosed Z' := (hh_x₁.mono (Set.Icc_subset_Icc_left
            (by linarith [hτ_mem.1.1]))).preimage_isClosed_of_isClosed isClosed_Icc
              isClosed_singleton
          let τ₂ := sInf Z'
          have hτ₂_mem : τ₂ ∈ Z' := hZ'_closed.csInf_mem hZ'_ne ⟨τ + min_gap, fun _ hq ↦ hq.1.1⟩
          let m : ℝ := τ + min_gap / 2
          have hτm : τ < m := by dsimp [m]; linarith
          have hmb : m < b₀ := by dsimp [m]; linarith [hτ₂_mem.1.1, hτ₂_mem.1.2]
          have hIcc1 : Set.Icc a₀ m ⊆ Set.Icc a₀ b₀ := Set.Icc_subset_Icc_right hmb.le
          have hIcc2 : Set.Icc m b₀ ⊆ Set.Icc a₀ b₀ := Set.Icc_subset_Icc_left (haτ.le.trans hτm.le)
          have hm_ne : h m (x₁ m) ≠ 0 := fun hm0 ↦ by
            have hgap := hx₁_sep τ hτ_mem.1 m ⟨haτ.le.trans hτm.le, hmb.le⟩ hτ_mem.2 hm0 hτm
            dsimp [m] at hgap; linarith
          have hne1 : ∀ t ∈ Set.Icc a₀ m, t ≠ τ → h t (x₁ t) ≠ 0 := fun t ht hne h0 ↦ by
            have hle : τ ≤ t := csInf_le ⟨a₀, fun _ hq ↦ hq.1.1⟩ ⟨hIcc1 ht, h0⟩
            have hgap := hx₁_sep τ hτ_mem.1 t (hIcc1 ht) hτ_mem.2 h0
              (lt_of_le_of_ne hle (Ne.symm hne))
            dsimp [m] at ht; linarith [ht.2]
          obtain ⟨δ₁, hδ₁, L₁, hL₁, hgr₁⟩ := one_crossing_gronwall hc hMF hMR hMhx hB_sub
            hBall_sub hh_diff h_dh_bd hF_bd hR_bd hD_open hdh_cont h_trans hF₁_cont hF₂_cont
            hR₁_cont hR₂_cont hF_lip hR_lip hε₁_lt hδ₀ hε hε_trans haτ hτm (hx₁_c.mono hIcc1)
            (fun t ht ↦ hx₁_b t (hIcc1 ht)) (fun t₁ ht₁ t₂ ht₂ ↦ hx₁_i t₁ (hIcc1 ht₁) t₂
              (hIcc1 ht₂)) hτ_mem.2 hne1
          have hlen2 : b₀ - m < (n : ℝ) * (min_gap / 2) := by
            rw [Nat.cast_succ] at hlen; dsimp [m]; linarith
          obtain ⟨δ₂, hδ₂, L₂, hL₂, hgr₂⟩ := ih hmb hlen2 (hx₁_c.mono hIcc2)
            (fun t ht ↦ hx₁_b t (hIcc2 ht)) (fun t₁ ht₁ t₂ ht₂ ↦ hx₁_i t₁ (hIcc2 ht₁) t₂
              (hIcc2 ht₂)) (fun τ₁ hτ₁ τ₂ hτ₂ ↦ hx₁_sep τ₁ (hIcc2 hτ₁) τ₂ (hIcc2 hτ₂))
            hm_ne hb_ne
          refine ⟨min δ₁ (δ₂ / L₁), lt_min hδ₁ (div_pos hδ₂ hL₁), L₁ * L₂, mul_pos hL₁ hL₂, ?_⟩
          intro x₂ hx₂_c hx₂_b hx₂_i hdist
          have h1 := hgr₁ (hx₂_c.mono hIcc1) (fun t ht ↦ hx₂_b t (hIcc1 ht))
            (fun t₁ ht₁ t₂ ht₂ ↦ hx₂_i t₁ (hIcc1 ht₁) t₂ (hIcc1 ht₂))
            (lt_of_lt_of_le hdist (min_le_left _ _))
          have h1_lt : dist (x₂ m) (x₁ m) < δ₂ :=
            calc dist (x₂ m) (x₁ m) ≤ L₁ * dist (x₂ a₀) (x₁ a₀) := h1
              _ < L₁ * (δ₂ / L₁) :=
                  mul_lt_mul_of_pos_left (lt_of_lt_of_le hdist (min_le_right _ _)) hL₁
              _ = δ₂ := mul_div_cancel₀ _ hL₁.ne'
          have h2 := hgr₂ (hx₂_c.mono hIcc2) (fun t ht ↦ hx₂_b t (hIcc2 ht))
            (fun t₁ ht₁ t₂ ht₂ ↦ hx₂_i t₁ (hIcc2 ht₁) t₂ (hIcc2 ht₂)) h1_lt
          calc dist (x₂ b₀) (x₁ b₀) ≤ L₂ * dist (x₂ m) (x₁ m) := h2
            _ ≤ L₂ * (L₁ * dist (x₂ a₀) (x₁ a₀)) := mul_le_mul_of_nonneg_left h1 hL₂.le
            _ = (L₁ * L₂) * dist (x₂ a₀) (x₁ a₀) := by ring

end CrossingGronwall

end Papers.arxiv_2307_09599
