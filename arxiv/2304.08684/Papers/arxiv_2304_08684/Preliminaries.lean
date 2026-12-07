module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pio Ong, Aaron D. Ames, "Intermittent
   Safety Filters for Event-Triggered Safety Maneuvers with Application to Satellite Orbit
   Transfers", arXiv:2304.08684 (v1), https://arxiv.org/abs/2304.08684. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.ControlBarrier
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ENat.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Preliminaries: Safety Filters, Event-Triggered Control, and Sample-and-Hold Lifting

Formalization of Section 2 ("Preliminaries", Eqs. (1)–(6) at `main.tex:204-255`, Eq. (7) at
`main.tex:274-279`, and sample-and-hold impulsive lifting at `main.tex:259-270`) of:
Pio Ong and Aaron D. Ames, *"Intermittent Safety Filters for Event-Triggered Safety Maneuvers with
Application to Satellite Orbit Transfers"*, `arXiv:2304.08684v1` (2023).

## Main declarations

* **Regular-value safe-set boundary and interior equalities (Eqs. (2a)–(2c), `main.tex:211-217`)**:
  `Papers.arxiv_2304_08684.interior_safeSet_eq_of_regular`,
  `Papers.arxiv_2304_08684.frontier_safeSet_eq_of_regular`.
* **Controlled nonlinear trajectories, barrier condition, and Euclidean QP safety filter
  (Eq. (1), Eq. (3), Eq. (4), `main.tex:204-228`)**:
  `Papers.arxiv_2304_08684.IsControlledTrajectory`,
  `Papers.arxiv_2304_08684.isControlledTrajectory_def`,
  `Papers.arxiv_2304_08684.isControlledTrajectory_iff`,
  `Papers.arxiv_2304_08684.mem_safeSet_of_isControlledTrajectory`,
  `Papers.arxiv_2304_08684.euclideanSafetyFilter`,
  `Papers.arxiv_2304_08684.euclideanSafetyFilter_def`,
  `Papers.arxiv_2304_08684.euclideanSafetyFilter_cbfCondition`,
  `Papers.arxiv_2304_08684.euclideanSafetyFilter_minimizer`,
  `Papers.arxiv_2304_08684.eq_euclideanSafetyFilter_of_minimizer`.
* **Intermittent switched nonlinear trajectories (Eq. (5), `main.tex:234-238`)**:
  `Papers.arxiv_2304_08684.IsIntermittentTrajectory`,
  `Papers.arxiv_2304_08684.isIntermittentTrajectory_def`,
  `Papers.arxiv_2304_08684.isIntermittentTrajectory_iff`,
  `Papers.arxiv_2304_08684.IsIntermittentTrajectory.tOn_le_tOff`,
  `Papers.arxiv_2304_08684.IsIntermittentTrajectory.tOff_le_tOn_succ`,
  `Papers.arxiv_2304_08684.IsIntermittentTrajectory.tOn_zero_le_tOn`,
  `Papers.arxiv_2304_08684.IsIntermittentTrajectory.tOn_zero_le_tOff`,
  `Papers.arxiv_2304_08684.IsIntermittentTrajectory.continuousOn_onPhase`,
  `Papers.arxiv_2304_08684.IsIntermittentTrajectory.continuousOn_offPhase`,
  `Papers.arxiv_2304_08684.IsIntermittentTrajectory.continuousOn_tail`,
  `Papers.arxiv_2304_08684.IsIntermittentTrajectory.exists_phase_mem`.
* **Event-trigger rule, impulsive arcs, and sample-and-hold lifting
  (Eq. (6), `main.tex:253-255`; Section 2.2–2.3, `main.tex:251-270`)**:
  `Papers.arxiv_2304_08684.IsEventTrigger`,
  `Papers.arxiv_2304_08684.isEventTrigger_def`,
  `Papers.arxiv_2304_08684.isEventTrigger_iff`,
  `Papers.arxiv_2304_08684.IsEventTrigger.le`,
  `Papers.arxiv_2304_08684.IsEventTrigger.nonpos`,
  `Papers.arxiv_2304_08684.IsEventTrigger.pos_of_mem_Ico`,
  `Papers.arxiv_2304_08684.IsEventTrigger.unique`,
  `Papers.arxiv_2304_08684.IsImpulsiveArc`,
  `Papers.arxiv_2304_08684.isImpulsiveArc_def`,
  `Papers.arxiv_2304_08684.isImpulsiveArc_iff`,
  `Papers.arxiv_2304_08684.IsImpulsiveArc.monotone`,
  `Papers.arxiv_2304_08684.norm_sub_le_of_hasDerivAt_of_le`,
  `Papers.arxiv_2304_08684.tendsto_atTop_of_step_ge`,
  `Papers.arxiv_2304_08684.exists_Icc_mem_of_tendsto`,
  `Papers.arxiv_2304_08684.sampleAndHoldFlow`,
  `Papers.arxiv_2304_08684.sampleAndHoldFlow_apply`,
  `Papers.arxiv_2304_08684.sampleAndHoldJump`,
  `Papers.arxiv_2304_08684.sampleAndHoldJump_apply`,
  `Papers.arxiv_2304_08684.isImpulsiveArc_sampleAndHold`.

## Formalization Notes

* Eq. (6) (`main.tex:254`) omits `\min` in its displayed right-hand side; matching Eqs. (11a),
  (13), (14a), and (15a), `IsEventTrigger` formalizes the intended minimum (`IsLeast`).
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_2304_08684

/-! ### Regular-Value Safe Set Interior and Boundary Equalities -/

section RegularSafeSet

/-- When `h : E → ℝ` is continuous and has nonvanishing Fréchet derivative along `{x | h x = 0}`,
the topological interior of `Dynamics.safeSet h` equals the strict superlevel set
`{x | 0 < h x}`. -/
theorem interior_safeSet_eq_of_regular {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : E → ℝ} (hhCont : Continuous h)
    (hhDiff : ∀ x : E, h x = 0 → DifferentiableAt ℝ h x)
    (hreg : ∀ x : E, h x = 0 → fderiv ℝ h x ≠ 0) :
    interior (Dynamics.safeSet h) = {x | 0 < h x} := by
  refine Subset.antisymm (fun x hx ↦ ?_) (Dynamics.interior_safeSet_supset hhCont)
  have hx_nonneg : 0 ≤ h x := (Dynamics.mem_safeSet_iff h x).mp (interior_subset hx)
  rcases eq_or_lt_of_le hx_nonneg with hx0 | hx_pos
  · exfalso
    have hne : fderiv ℝ h x ≠ 0 := hreg x hx0.symm
    obtain ⟨v, hv⟩ : ∃ v : E, fderiv ℝ h x v ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (ContinuousLinearMap.ext hall)
    let w : E := if fderiv ℝ h x v < 0 then v else -v
    have hw : fderiv ℝ h x w < 0 := by
      dsimp [w]
      split_ifs with hlt
      · exact hlt
      · rw [map_neg]
        exact neg_lt_zero.mpr (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hv))
    let γ : ℝ → E := fun t ↦ x + t • w
    have hγ0 : γ 0 ∈ interior (Dynamics.safeSet h) := by simpa [γ] using hx
    obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.isOpen_iff.mp isOpen_interior (γ 0) hγ0
    have hγ_deriv : HasDerivAt γ w 0 := by
      simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
    have hγ0_eq : γ 0 = x := by simp [γ]
    have hhFDeriv : HasFDerivAt h (fderiv ℝ h x) (γ 0) := by
      simpa [hγ0_eq] using (hhDiff x hx0.symm).hasFDerivAt
    have hcomp : HasDerivAt (fun t ↦ h (γ t)) (fderiv ℝ h x w) 0 :=
      hhFDeriv.comp_hasDerivAt 0 hγ_deriv
    have htend : Tendsto (fun t : ℝ ↦ t⁻¹ * (h (γ t) - h (γ 0))) (𝓝[>] 0)
        (𝓝 (fderiv ℝ h x w)) := by
      simpa [slope_def_module] using hcomp.tendsto_slope_zero_right
    obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.mem_nhdsWithin_iff.mp (htend (Iio_mem_nhds hw))
    let t : ℝ := min (δ₁ / (2 * (‖w‖ + 1))) (δ₂ / 2)
    have ht_pos : 0 < t := lt_min (by positivity) (half_pos hδ₂)
    have ht_mem_int : γ t ∈ interior (Dynamics.safeSet h) := by
      refine hball₁ ?_
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : γ t - γ 0 = t • w := by simp [γ]
      rw [hsub, norm_smul, Real.norm_of_nonneg ht_pos.le]
      have hmul1 : t * ‖w‖ ≤ (δ₁ / (2 * (‖w‖ + 1))) * (‖w‖ + 1) :=
        mul_le_mul (min_le_left _ _) (le_of_lt (lt_add_one _)) (norm_nonneg w) (by positivity)
      have hmul2 : (δ₁ / (2 * (‖w‖ + 1))) * (‖w‖ + 1) = δ₁ / 2 := by
        field_simp
      linarith
    have ht_nonneg : 0 ≤ h (γ t) :=
      (Dynamics.mem_safeSet_iff h (γ t)).mp (interior_subset ht_mem_int)
    have ht_neg_div : t⁻¹ * (h (γ t) - h (γ 0)) < 0 := by
      refine hball₂ ⟨?_, ht_pos⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ₂)
    have hγ0_val : h (γ 0) = 0 := by
      simp [γ, hx0.symm]
    rw [hγ0_val, sub_zero] at ht_neg_div
    exact not_le_of_gt ht_neg_div (mul_nonneg (inv_nonneg.mpr ht_pos.le) ht_nonneg)
  · exact hx_pos

/-- When `h : E → ℝ` is continuous and has nonvanishing Fréchet derivative along `{x | h x = 0}`,
the topological frontier of `Dynamics.safeSet h` equals the zero-level set `{x | h x = 0}`. -/
theorem frontier_safeSet_eq_of_regular {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : E → ℝ} (hhCont : Continuous h)
    (hhDiff : ∀ x : E, h x = 0 → DifferentiableAt ℝ h x)
    (hreg : ∀ x : E, h x = 0 → fderiv ℝ h x ≠ 0) :
    frontier (Dynamics.safeSet h) = {x | h x = 0} := by
  rw [frontier, (Dynamics.isClosed_safeSet hhCont).closure_eq,
    interior_safeSet_eq_of_regular hhCont hhDiff hreg]
  ext x
  change (0 ≤ h x ∧ ¬ (0 < h x)) ↔ h x = 0
  exact ⟨fun hx ↦ le_antisymm (not_lt.mp hx.2) hx.1, fun hx ↦ ⟨hx.ge, not_lt.mpr hx.le⟩⟩

end RegularSafeSet

/-! ### Controlled Trajectories, Barrier Condition, and Euclidean QP Safety Filter -/

section ControlledSystemAndFilter

/-- Solution trajectory `x : ℝ → E` of the closed-loop disturbed nonlinear control system
`x'(t) = f (x t) (k (x t)) + d t` on `[a, b]`. -/
@[expose] def IsControlledTrajectory {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → U → E) (k : E → U) (d : ℝ → E) (a b : ℝ) (x : ℝ → E) : Prop :=
  a ≤ b ∧ ContinuousOn x (Icc a b) ∧
    ∀ t ∈ Ioo a b, HasDerivAt x (f (x t) (k (x t)) + d t) t

/-- Definitional unfolding of `IsControlledTrajectory`. -/
theorem isControlledTrajectory_def {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → U → E) (k : E → U) (d : ℝ → E) (a b : ℝ) (x : ℝ → E) :
    IsControlledTrajectory f k d a b x =
      (a ≤ b ∧ ContinuousOn x (Icc a b) ∧
        ∀ t ∈ Ioo a b, HasDerivAt x (f (x t) (k (x t)) + d t) t) := rfl

/-- Characterization of `IsControlledTrajectory`. -/
@[simp, grind =]
theorem isControlledTrajectory_iff {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → U → E) (k : E → U) (d : ℝ → E) (a b : ℝ) (x : ℝ → E) :
    IsControlledTrajectory f k d a b x ↔
      (a ≤ b ∧ ContinuousOn x (Icc a b) ∧
        ∀ t ∈ Ioo a b, HasDerivAt x (f (x t) (k (x t)) + d t) t) := Iff.rfl

/-- Forward invariance of `Dynamics.safeSet h` along a closed-loop trajectory when `h` is
differentiable and `k` satisfies the CBF condition on an open neighborhood `V` of
`closure (Dynamics.safeSet h)`. -/
theorem mem_safeSet_of_isControlledTrajectory
    {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → U → E} {h : E → ℝ} {dBar : ℝ} {α : ℝ → ℝ} {V : Set E}
    (hV : IsOpen V) (hsub : closure (Dynamics.safeSet h) ⊆ V)
    (hhDiff : ∀ z ∈ V, DifferentiableAt ℝ h z)
    (hα : Dynamics.IsExtendedClassK α)
    {k : E → U} (hcbf : Dynamics.IsCbfControl f h dBar α V k)
    {d : ℝ → E} {a b : ℝ} {x : ℝ → E}
    (htraj : IsControlledTrajectory f k d a b x)
    (hxa : x a ∈ Dynamics.safeSet h)
    (hd : ∀ t ∈ Ioo a b, ‖d t‖ ≤ dBar) :
    ∀ t ∈ Icc a b, x t ∈ Dynamics.safeSet h := by
  intro t₁ ht₁
  by_contra ht₁_not
  have hat₁ : a < t₁ := lt_of_le_of_ne ht₁.1 (fun h0 ↦ by subst h0; exact ht₁_not hxa)
  set S : Set ℝ := {t ∈ Icc a t₁ | x t ∈ Dynamics.safeSet h}
  have hSne : S.Nonempty := ⟨a, ⟨le_rfl, hat₁.le⟩, hxa⟩
  have hSbdd : BddAbove S := ⟨t₁, fun _ ht ↦ ht.1.2⟩
  set s : ℝ := sSup S
  have has : a ≤ s := le_csSup hSbdd ⟨⟨le_rfl, hat₁.le⟩, hxa⟩
  have hst₁ : s ≤ t₁ := csSup_le hSne fun _ ht ↦ ht.1.2
  have hxs_closure : x s ∈ closure (Dynamics.safeSet h) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hxCont_at : ContinuousWithinAt x (Icc a t₁) s :=
      htraj.2.1.mono (Icc_subset_Icc_right ht₁.2) s ⟨has, hst₁⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp hxCont_at ε hε
    obtain ⟨t, htS, hst⟩ := exists_lt_of_lt_csSup hSne (sub_lt_self s hδ)
    refine ⟨x t, htS.2, ?_⟩
    rw [dist_comm]
    exact hball htS.1
      (by rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (le_csSup hSbdd htS))]; linarith)
  have hxs_V : x s ∈ V := hsub hxs_closure
  have hhCont_V : ContinuousOn h V := fun z hz ↦ (hhDiff z hz).continuousAt.continuousWithinAt
  have hxs_safe : x s ∈ Dynamics.safeSet h := by
    rw [Dynamics.mem_safeSet_iff]
    by_contra hlt
    have hneg : h (x s) < 0 := lt_of_not_ge hlt
    have hnhds : h ⁻¹' Iio (0 : ℝ) ∈ 𝓝[V] (x s) :=
      (hhCont_V (x s) hxs_V).preimage_mem_nhdsWithin (Iio_mem_nhds hneg)
    obtain ⟨ε, hε, hεball⟩ := Metric.mem_nhdsWithin_iff.mp hnhds
    have hxCont_at : ContinuousWithinAt x (Icc a t₁) s :=
      htraj.2.1.mono (Icc_subset_Icc_right ht₁.2) s ⟨has, hst₁⟩
    obtain ⟨δ, hδ, hδball⟩ := Metric.continuousWithinAt_iff.mp hxCont_at ε hε
    obtain ⟨t, htS, hst⟩ := exists_lt_of_lt_csSup hSne (sub_lt_self s hδ)
    have hdist : dist (x t) (x s) < ε := hδball htS.1
      (by rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (le_csSup hSbdd htS))]; linarith)
    have hlt0 : h (x t) < 0 := hεball ⟨hdist, hsub (subset_closure htS.2)⟩
    exact not_le_of_gt hlt0 htS.2
  have hst₁_lt : s < t₁ :=
    lt_of_le_of_ne hst₁ (fun h0 ↦ by rw [h0] at hxs_safe; exact ht₁_not hxs_safe)
  have hx_nhds : x ⁻¹' V ∈ 𝓝[Icc a b] s :=
    (htraj.2.1 s ⟨has, hst₁.trans ht₁.2⟩).preimage_mem_nhdsWithin (hV.mem_nhds hxs_V)
  obtain ⟨δ, hδ, hδball⟩ := Metric.mem_nhdsWithin_iff.mp hx_nhds
  let s₁ : ℝ := min t₁ (s + δ / 2)
  have hss₁ : s < s₁ := lt_min hst₁_lt (by linarith)
  have hs₁t₁ : s₁ ≤ t₁ := min_le_left _ _
  have himg_V : x '' Icc s s₁ ⊆ V := by
    rintro _ ⟨t, ht, rfl⟩
    refine hδball ⟨?_, ⟨has.trans ht.1, (ht.2.trans hs₁t₁).trans ht₁.2⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    have hle : t ≤ s + δ / 2 := ht.2.trans (min_le_right _ _)
    linarith
  have hs₁_safe : x s₁ ∈ Dynamics.safeSet h := by
    refine Dynamics.mem_safeSet_of_cbfCondition hss₁.le hα
      (htraj.2.1.mono (Icc_subset_Icc has (hs₁t₁.trans ht₁.2)))
      (hhCont_V.mono himg_V) hxs_safe
      (fun t ht ↦ htraj.2.2 t ⟨has.trans_lt ht.1, ht.2.trans_le (hs₁t₁.trans ht₁.2)⟩)
      (fun t ht ↦ hhDiff (x t) (himg_V (mem_image_of_mem x (Ioo_subset_Icc_self ht))))
      (fun t ht ↦ hd t ⟨has.trans_lt ht.1, ht.2.trans_le (hs₁t₁.trans ht₁.2)⟩)
      (fun t ht ↦ (Dynamics.isCbfControl_iff f h dBar α V k).mp hcbf (x t)
        (himg_V (mem_image_of_mem x (Ioo_subset_Icc_self ht))))
      s₁ (right_mem_Icc.mpr hss₁.le)
  have hs₁_mem : s₁ ∈ S := ⟨⟨has.trans hss₁.le, hs₁t₁⟩, hs₁_safe⟩
  exact not_lt_of_ge (le_csSup hSbdd hs₁_mem) hss₁

/-- Minimum-norm Euclidean QP safety filter on `EuclideanSpace ℝ (Fin n)` with input space
`EuclideanSpace ℝ (Fin m)` for a control-affine system `f(x, u) = f₀ x + g x u`. -/
@[expose] noncomputable def euclideanSafetyFilter {n m : ℕ}
    (f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (dBar : ℝ) (α : ℝ → ℝ)
    (kNom : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  Dynamics.affineSafetyFilter f₀ g h dBar α kNom x

/-- Definitional unfolding of `euclideanSafetyFilter`. -/
theorem euclideanSafetyFilter_def {n m : ℕ}
    (f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (dBar : ℝ) (α : ℝ → ℝ)
    (kNom : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    euclideanSafetyFilter f₀ g h dBar α kNom x =
      Dynamics.affineSafetyFilter f₀ g h dBar α kNom x := rfl

/-- Feasibility of `euclideanSafetyFilter` under the CBF condition. -/
theorem euclideanSafetyFilter_cbfCondition {n m : ℕ}
    (f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (dBar : ℝ) (α : ℝ → ℝ)
    (kNom : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n))
    (hfeas : 0 ≤ Dynamics.cbfCondition (fun y v ↦ f₀ y + g y v) h dBar α x (kNom x) ∨
      (fderiv ℝ h x).comp (g x) ≠ 0) :
    0 ≤ Dynamics.cbfCondition (fun y v ↦ f₀ y + g y v) h dBar α x
      (euclideanSafetyFilter f₀ g h dBar α kNom x) := by
  rw [euclideanSafetyFilter_def]
  exact Dynamics.cbfCondition_affineSafetyFilter f₀ g h dBar α kNom x hfeas

/-- Minimum-norm QP optimality of `euclideanSafetyFilter`. -/
theorem euclideanSafetyFilter_minimizer {n m : ℕ}
    (f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (dBar : ℝ) (α : ℝ → ℝ)
    (kNom : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n))
    (hfeas : 0 ≤ Dynamics.cbfCondition (fun y v ↦ f₀ y + g y v) h dBar α x (kNom x) ∨
      (fderiv ℝ h x).comp (g x) ≠ 0) :
    Dynamics.IsSafetyFilterMinimizer (fun y v ↦ f₀ y + g y v) h dBar α kNom x
      (euclideanSafetyFilter f₀ g h dBar α kNom x) := by
  rw [euclideanSafetyFilter_def]
  exact Dynamics.isSafetyFilterMinimizer_affineSafetyFilter f₀ g h dBar α kNom x hfeas

/-- Uniqueness of the Euclidean QP safety-filter minimizer. -/
theorem eq_euclideanSafetyFilter_of_minimizer {n m : ℕ}
    {f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {dBar : ℝ} {α : ℝ → ℝ}
    {kNom : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin m)}
    (hu : Dynamics.IsSafetyFilterMinimizer (fun y v ↦ f₀ y + g y v) h dBar α kNom x u) :
    u = euclideanSafetyFilter f₀ g h dBar α kNom x := by
  rw [euclideanSafetyFilter_def]
  exact Dynamics.eq_affineSafetyFilter_of_isSafetyFilterMinimizer hu

end ControlledSystemAndFilter

/-! ### Intermittent Switched Nonlinear Systems -/

section IntermittentSystem

/-- Continuous trajectory `x : ℝ → E` of the intermittent switched nonlinear system switching
between safety-filtered feedback `k` on `[tOn i, tOff i)` (`(i : ℕ∞) ≤ N`) and nominal feedback
`kNom` on `[tOff i, tOn (i + 1))` (`(i : ℕ∞) < N`), remaining under nominal control on
`[tOff n, ∞)` when `N = n` is finite. -/
@[expose] def IsIntermittentTrajectory {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → U → E) (k kNom : E → U) (d : ℝ → E)
    (N : ℕ∞) (tOn tOff : ℕ → ℝ) (x : ℝ → E) : Prop :=
  ContinuousOn x (Ici (tOn 0)) ∧
    (∀ i : ℕ, (i : ℕ∞) ≤ N →
      tOn i ≤ tOff i ∧
      ∀ s ∈ Ioo (tOn i) (tOff i), HasDerivAt x (f (x s) (k (x s)) + d s) s) ∧
    (∀ i : ℕ, (i : ℕ∞) < N →
      tOff i ≤ tOn (i + 1) ∧
      ∀ s ∈ Ioo (tOff i) (tOn (i + 1)), HasDerivAt x (f (x s) (kNom (x s)) + d s) s) ∧
    (∀ n : ℕ, N = n →
      ∀ s ∈ Ioi (tOff n), HasDerivAt x (f (x s) (kNom (x s)) + d s) s)

/-- Definitional unfolding of `IsIntermittentTrajectory`. -/
theorem isIntermittentTrajectory_def {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → U → E) (k kNom : E → U) (d : ℝ → E)
    (N : ℕ∞) (tOn tOff : ℕ → ℝ) (x : ℝ → E) :
    IsIntermittentTrajectory f k kNom d N tOn tOff x =
      (ContinuousOn x (Ici (tOn 0)) ∧
        (∀ i : ℕ, (i : ℕ∞) ≤ N →
          tOn i ≤ tOff i ∧
          ∀ s ∈ Ioo (tOn i) (tOff i), HasDerivAt x (f (x s) (k (x s)) + d s) s) ∧
        (∀ i : ℕ, (i : ℕ∞) < N →
          tOff i ≤ tOn (i + 1) ∧
          ∀ s ∈ Ioo (tOff i) (tOn (i + 1)), HasDerivAt x (f (x s) (kNom (x s)) + d s) s) ∧
        (∀ n : ℕ, N = n →
          ∀ s ∈ Ioi (tOff n), HasDerivAt x (f (x s) (kNom (x s)) + d s) s)) := rfl

/-- Characterization of `IsIntermittentTrajectory`. -/
@[simp, grind =]
theorem isIntermittentTrajectory_iff {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → U → E) (k kNom : E → U) (d : ℝ → E)
    (N : ℕ∞) (tOn tOff : ℕ → ℝ) (x : ℝ → E) :
    IsIntermittentTrajectory f k kNom d N tOn tOff x ↔
      (ContinuousOn x (Ici (tOn 0)) ∧
        (∀ i : ℕ, (i : ℕ∞) ≤ N →
          tOn i ≤ tOff i ∧
          ∀ s ∈ Ioo (tOn i) (tOff i), HasDerivAt x (f (x s) (k (x s)) + d s) s) ∧
        (∀ i : ℕ, (i : ℕ∞) < N →
          tOff i ≤ tOn (i + 1) ∧
          ∀ s ∈ Ioo (tOff i) (tOn (i + 1)), HasDerivAt x (f (x s) (kNom (x s)) + d s) s) ∧
        (∀ n : ℕ, N = n →
          ∀ s ∈ Ioi (tOff n), HasDerivAt x (f (x s) (kNom (x s)) + d s) s)) := Iff.rfl

namespace IsIntermittentTrajectory

/-- Along any `IsIntermittentTrajectory`, `tOn i ≤ tOff i` for every active cycle `i ≤ N`. -/
theorem tOn_le_tOff {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → U → E} {k kNom : E → U} {d : ℝ → E}
    {N : ℕ∞} {tOn tOff : ℕ → ℝ} {x : ℝ → E}
    (htraj : IsIntermittentTrajectory f k kNom d N tOn tOff x)
    {i : ℕ} (hi : (i : ℕ∞) ≤ N) : tOn i ≤ tOff i :=
  (htraj.2.1 i hi).1

/-- Along any `IsIntermittentTrajectory`, `tOff i ≤ tOn (i + 1)` for every `i < N`. -/
theorem tOff_le_tOn_succ {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → U → E} {k kNom : E → U} {d : ℝ → E}
    {N : ℕ∞} {tOn tOff : ℕ → ℝ} {x : ℝ → E}
    (htraj : IsIntermittentTrajectory f k kNom d N tOn tOff x)
    {i : ℕ} (hi : (i : ℕ∞) < N) : tOff i ≤ tOn (i + 1) :=
  (htraj.2.2.1 i hi).1

/-- Along any `IsIntermittentTrajectory`, `tOn 0 ≤ tOn i` for every `i ≤ N`. -/
theorem tOn_zero_le_tOn {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → U → E} {k kNom : E → U} {d : ℝ → E}
    {N : ℕ∞} {tOn tOff : ℕ → ℝ} {x : ℝ → E}
    (htraj : IsIntermittentTrajectory f k kNom d N tOn tOff x)
    {i : ℕ} (hi : (i : ℕ∞) ≤ N) : tOn 0 ≤ tOn i := by
  induction i with
  | zero => exact le_rfl
  | succ j ih =>
    have hj_lt : (j : ℕ∞) < N := lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self j)) hi
    exact ((ih hj_lt.le).trans (htraj.tOn_le_tOff hj_lt.le)).trans (htraj.tOff_le_tOn_succ hj_lt)

/-- Along any `IsIntermittentTrajectory`, `tOn 0 ≤ tOff i` for every `i ≤ N`. -/
theorem tOn_zero_le_tOff {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → U → E} {k kNom : E → U} {d : ℝ → E}
    {N : ℕ∞} {tOn tOff : ℕ → ℝ} {x : ℝ → E}
    (htraj : IsIntermittentTrajectory f k kNom d N tOn tOff x)
    {i : ℕ} (hi : (i : ℕ∞) ≤ N) : tOn 0 ≤ tOff i :=
  (htraj.tOn_zero_le_tOn hi).trans (htraj.tOn_le_tOff hi)

/-- Continuity of an intermittent trajectory on each active safety-filtered phase
`[tOn i, tOff i]`. -/
theorem continuousOn_onPhase {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → U → E} {k kNom : E → U} {d : ℝ → E}
    {N : ℕ∞} {tOn tOff : ℕ → ℝ} {x : ℝ → E}
    (htraj : IsIntermittentTrajectory f k kNom d N tOn tOff x)
    {i : ℕ} (hi : (i : ℕ∞) ≤ N) : ContinuousOn x (Icc (tOn i) (tOff i)) :=
  htraj.1.mono fun _ hs ↦ (htraj.tOn_zero_le_tOn hi).trans hs.1

/-- Continuity of an intermittent trajectory on each inactive nominal-control phase
`[tOff i, tOn (i + 1)]`. -/
theorem continuousOn_offPhase {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → U → E} {k kNom : E → U} {d : ℝ → E}
    {N : ℕ∞} {tOn tOff : ℕ → ℝ} {x : ℝ → E}
    (htraj : IsIntermittentTrajectory f k kNom d N tOn tOff x)
    {i : ℕ} (hi : (i : ℕ∞) < N) : ContinuousOn x (Icc (tOff i) (tOn (i + 1))) :=
  htraj.1.mono fun _ hs ↦ (htraj.tOn_zero_le_tOff hi.le).trans hs.1

/-- Continuity of a finite-switch intermittent trajectory on its terminal nominal-control ray
`[tOff n, ∞)`. -/
theorem continuousOn_tail {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → U → E} {k kNom : E → U} {d : ℝ → E}
    {n : ℕ} {tOn tOff : ℕ → ℝ} {x : ℝ → E}
    (htraj : IsIntermittentTrajectory f k kNom d n tOn tOff x) :
    ContinuousOn x (Ici (tOff n)) :=
  htraj.1.mono (Ici_subset_Ici.mpr (htraj.tOn_zero_le_tOff le_rfl))

/-- Every time `s ≥ tOn 0` along a complete intermittent trajectory (`N = n` finite or `N = ⊤`
with `tOff → ∞`) belongs to an active safety-filtered phase `[tOn i, tOff i]`, an active nominal
phase `[tOff i, tOn (i + 1)]`, or the finite-switch terminal nominal ray `[tOff n, ∞)`. -/
theorem exists_phase_mem {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → U → E} {k kNom : E → U} {d : ℝ → E}
    {N : ℕ∞} {tOn tOff : ℕ → ℝ} {x : ℝ → E}
    (htraj : IsIntermittentTrajectory f k kNom d N tOn tOff x)
    (htop : N = ⊤ → Tendsto tOff atTop atTop)
    {s : ℝ} (hs : tOn 0 ≤ s) :
    (∃ i : ℕ, (i : ℕ∞) ≤ N ∧ s ∈ Icc (tOn i) (tOff i)) ∨
    (∃ i : ℕ, (i : ℕ∞) < N ∧ s ∈ Icc (tOff i) (tOn (i + 1))) ∨
    (∃ n : ℕ, N = n ∧ s ∈ Ici (tOff n)) := by
  rcases eq_or_ne N ⊤ with rfl | hN_ne
  · have hbound : ∃ K : ℕ, (K : ℕ∞) ≤ ⊤ ∧ s ≤ tOff K := by
      obtain ⟨K, hK⟩ := (tendsto_atTop_atTop.mp (htop rfl)) s
      exact ⟨K, le_top, hK K le_rfl⟩
    classical
    let k : ℕ := Nat.find hbound
    have hk_spec : (k : ℕ∞) ≤ ⊤ ∧ s ≤ tOff k := Nat.find_spec hbound
    rcases hk_eq : k with _ | j
    · rw [hk_eq] at hk_spec
      exact Or.inl ⟨0, le_top, hs, hk_spec.2⟩
    · have hj_lt_k : j < Nat.find hbound := by
        change j < k
        rw [hk_eq]
        exact Nat.lt_succ_self j
      rw [hk_eq] at hk_spec
      have hj_lt_s : tOff j < s := by
        by_contra hle
        exact Nat.find_min hbound hj_lt_k ⟨le_top, not_lt.mp hle⟩
      rcases lt_or_ge s (tOn (j + 1)) with hlt_on | hge_on
      · exact Or.inr (Or.inl ⟨j, WithTop.coe_lt_top j, hj_lt_s.le, hlt_on.le⟩)
      · exact Or.inl ⟨j + 1, le_top, hge_on, hk_spec.2⟩
  · lift N to ℕ using hN_ne
    rcases le_total (tOff N) s with htail | hle
    · exact Or.inr (Or.inr ⟨N, rfl, htail⟩)
    · have hbound : ∃ K : ℕ, (K : ℕ∞) ≤ (N : ℕ∞) ∧ s ≤ tOff K := ⟨N, le_rfl, hle⟩
      classical
      let k : ℕ := Nat.find hbound
      have hk_spec : (k : ℕ∞) ≤ (N : ℕ∞) ∧ s ≤ tOff k := Nat.find_spec hbound
      rcases hk_eq : k with _ | j
      · rw [hk_eq] at hk_spec
        exact Or.inl ⟨0, hk_spec.1, hs, hk_spec.2⟩
      · have hj_lt_k : j < Nat.find hbound := by
          change j < k
          rw [hk_eq]
          exact Nat.lt_succ_self j
        rw [hk_eq] at hk_spec
        have hj_lt_N : (j : ℕ∞) < (N : ℕ∞) :=
          lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self j)) hk_spec.1
        have hj_lt_s : tOff j < s := by
          by_contra hle'
          exact Nat.find_min hbound hj_lt_k ⟨hj_lt_N.le, not_lt.mp hle'⟩
        rcases lt_or_ge s (tOn (j + 1)) with hlt_on | hge_on
        · exact Or.inr (Or.inl ⟨j, hj_lt_N, hj_lt_s.le, hlt_on.le⟩)
        · exact Or.inl ⟨j + 1, hk_spec.1, hge_on, hk_spec.2⟩

end IsIntermittentTrajectory

end IntermittentSystem

/-! ### Event-Triggered Sampling Rules, Impulsive Arcs, and Sample-and-Hold Lifting -/

section EventTriggerAndSampleAndHold

/-- Event-trigger time characterization `b = min {t ≥ a | Φ (y t) ≤ 0}` (Eq. (6),
`main.tex:253-255`) formalized via `IsLeast`. -/
@[expose] def IsEventTrigger {E : Type*} (Φ : E → ℝ) (y : ℝ → E) (a b : ℝ) : Prop :=
  IsLeast {t : ℝ | a ≤ t ∧ Φ (y t) ≤ 0} b

/-- Definitional unfolding of `IsEventTrigger`. -/
theorem isEventTrigger_def {E : Type*} (Φ : E → ℝ) (y : ℝ → E) (a b : ℝ) :
    IsEventTrigger Φ y a b = IsLeast {t : ℝ | a ≤ t ∧ Φ (y t) ≤ 0} b := rfl

/-- Characterization of `IsEventTrigger`. -/
@[simp, grind =]
theorem isEventTrigger_iff {E : Type*} (Φ : E → ℝ) (y : ℝ → E) (a b : ℝ) :
    IsEventTrigger Φ y a b ↔ IsLeast {t : ℝ | a ≤ t ∧ Φ (y t) ≤ 0} b := Iff.rfl

namespace IsEventTrigger

/-- An event-trigger time `b` after `a` satisfies `a ≤ b`. -/
theorem le {E : Type*} {Φ : E → ℝ} {y : ℝ → E} {a b : ℝ}
    (h : IsEventTrigger Φ y a b) : a ≤ b :=
  h.1.1

/-- At an event-trigger time `b`, the trigger functional satisfies `Φ (y b) ≤ 0`. -/
theorem nonpos {E : Type*} {Φ : E → ℝ} {y : ℝ → E} {a b : ℝ}
    (h : IsEventTrigger Φ y a b) : Φ (y b) ≤ 0 :=
  h.1.2

/-- Prior to an event-trigger time `b`, on `[a, b)`, the trigger functional remains strictly
positive: `0 < Φ (y t)`. -/
theorem pos_of_mem_Ico {E : Type*} {Φ : E → ℝ} {y : ℝ → E} {a b t : ℝ}
    (h : IsEventTrigger Φ y a b) (ht : t ∈ Ico a b) : 0 < Φ (y t) := by
  by_contra hle
  exact not_le_of_gt ht.2 (h.2 ⟨ht.1, le_of_not_gt hle⟩)

/-- Event-trigger times are unique. -/
theorem unique {E : Type*} {Φ : E → ℝ} {y : ℝ → E} {a b₁ b₂ : ℝ}
    (h₁ : IsEventTrigger Φ y a b₁) (h₂ : IsEventTrigger Φ y a b₂) : b₁ = b₂ :=
  IsLeast.unique h₁ h₂

end IsEventTrigger

/-- Impulsive trajectory arc family `(t, x)` with `N : ℕ∞` jump events (Eq. (7),
`main.tex:274-279`) for flow vector field `F : E → E`, jump map `G : E → U → E`, impulsive feedback
`K : E → U`, and disturbance `d : ℝ → E`. Each active flow interval `[t i, t (i + 1)]`
(`(i : ℕ∞) < N`) solves `x_i'(s) = F (x_i s) + d s` with reset
`x_{i+1}(t_{i+1}) = G (x_i(t_{i+1})) (K (x_i(t_{i+1})))`; if `N = (n : ℕ)` is finite, `x n`
evolves continuously along the flow ODE on `[t n, ∞)`. -/
@[expose] def IsImpulsiveArc {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (G : E → U → E) (K : E → U) (d : ℝ → E)
    (N : ℕ∞) (t : ℕ → ℝ) (x : ℕ → ℝ → E) : Prop :=
  (∀ i : ℕ, (i : ℕ∞) < N →
    t i ≤ t (i + 1) ∧
    ContinuousOn (x i) (Icc (t i) (t (i + 1))) ∧
    (∀ s ∈ Ioo (t i) (t (i + 1)), HasDerivAt (x i) (F (x i s) + d s) s) ∧
    x (i + 1) (t (i + 1)) = G (x i (t (i + 1))) (K (x i (t (i + 1))))) ∧
  (∀ n : ℕ, N = n →
    ContinuousOn (x n) (Ici (t n)) ∧
    (∀ s ∈ Ioi (t n), HasDerivAt (x n) (F (x n s) + d s) s))

/-- Definitional unfolding of `IsImpulsiveArc`. -/
theorem isImpulsiveArc_def {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (G : E → U → E) (K : E → U) (d : ℝ → E)
    (N : ℕ∞) (t : ℕ → ℝ) (x : ℕ → ℝ → E) :
    IsImpulsiveArc F G K d N t x =
      ((∀ i : ℕ, (i : ℕ∞) < N →
        t i ≤ t (i + 1) ∧
        ContinuousOn (x i) (Icc (t i) (t (i + 1))) ∧
        (∀ s ∈ Ioo (t i) (t (i + 1)), HasDerivAt (x i) (F (x i s) + d s) s) ∧
        x (i + 1) (t (i + 1)) = G (x i (t (i + 1))) (K (x i (t (i + 1))))) ∧
      (∀ n : ℕ, N = n →
        ContinuousOn (x n) (Ici (t n)) ∧
        (∀ s ∈ Ioi (t n), HasDerivAt (x n) (F (x n s) + d s) s))) := rfl

/-- Characterization of `IsImpulsiveArc`. -/
@[simp, grind =]
theorem isImpulsiveArc_iff {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (G : E → U → E) (K : E → U) (d : ℝ → E)
    (N : ℕ∞) (t : ℕ → ℝ) (x : ℕ → ℝ → E) :
    IsImpulsiveArc F G K d N t x ↔
      ((∀ i : ℕ, (i : ℕ∞) < N →
        t i ≤ t (i + 1) ∧
        ContinuousOn (x i) (Icc (t i) (t (i + 1))) ∧
        (∀ s ∈ Ioo (t i) (t (i + 1)), HasDerivAt (x i) (F (x i s) + d s) s) ∧
        x (i + 1) (t (i + 1)) = G (x i (t (i + 1))) (K (x i (t (i + 1))))) ∧
      (∀ n : ℕ, N = n →
        ContinuousOn (x n) (Ici (t n)) ∧
        (∀ s ∈ Ioi (t n), HasDerivAt (x n) (F (x n s) + d s) s))) := Iff.rfl

/-- Along any `IsImpulsiveArc`, jump times are monotone nondecreasing up to `N`. -/
theorem IsImpulsiveArc.monotone {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {G : E → U → E} {K : E → U} {d : ℝ → E}
    {N : ℕ∞} {t : ℕ → ℝ} {x : ℕ → ℝ → E}
    (harc : IsImpulsiveArc F G K d N t x) {i j : ℕ} (hij : i ≤ j) (hj : (j : ℕ∞) ≤ N) :
    t i ≤ t j := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := Nat.le_zero.mp hij
    exact le_rfl
  | succ k ih =>
    rcases eq_or_lt_of_le hij with rfl | hik
    · exact le_rfl
    · have hk_lt : (k : ℕ∞) < N := lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self k)) hj
      exact (ih (Nat.lt_succ_iff.mp hik) hk_lt.le).trans (harc.1 k hk_lt).1

/-- Mean-value displacement bound on `[a, b]`: if `y : ℝ → E` is continuous on `[a, b]` (`a ≤ b`)
and satisfies `HasDerivAt y (y' s) s` with `‖y' s‖ ≤ C` on `(a, b)`, then
`‖y b - y a‖ ≤ C * (b - a)`. -/
theorem norm_sub_le_of_hasDerivAt_of_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b C : ℝ} (hab : a ≤ b) {y y' : ℝ → E}
    (hyCont : ContinuousOn y (Icc a b))
    (hyDeriv : ∀ s ∈ Ioo a b, HasDerivAt y (y' s) s)
    (hbound : ∀ s ∈ Ioo a b, ‖y' s‖ ≤ C) :
    ‖y b - y a‖ ≤ C * (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · simp
  · let u : ℕ → ℝ := fun n ↦ a + (b - a) / ((n : ℝ) + 3)
    let v : ℕ → ℝ := fun n ↦ b - (b - a) / ((n : ℝ) + 3)
    have hstep_pos : ∀ n : ℕ, 0 < (b - a) / ((n : ℝ) + 3) := fun n ↦
      div_pos (sub_pos.mpr hab_lt) (by positivity)
    have hstep_lt : ∀ n : ℕ, (b - a) / ((n : ℝ) + 3) < (b - a) / 2 := fun n ↦
      div_lt_div_of_pos_left (sub_pos.mpr hab_lt) zero_lt_two (by linarith)
    have hu_mem : ∀ n : ℕ, u n ∈ Ioo a b := fun n ↦
      ⟨by dsimp [u]; linarith [hstep_pos n], by dsimp [u]; linarith [hstep_lt n]⟩
    have hv_mem : ∀ n : ℕ, v n ∈ Ioo a b := fun n ↦
      ⟨by dsimp [v]; linarith [hstep_lt n], by dsimp [v]; linarith [hstep_pos n]⟩
    have huv_le : ∀ n : ℕ, u n ≤ v n := fun n ↦ by
      dsimp [u, v]
      linarith [hstep_lt n]
    have hseg : ∀ n : ℕ, ‖y (v n) - y (u n)‖ ≤ C * (v n - u n) := fun n ↦
      norm_image_sub_le_of_norm_deriv_right_le_segment
        (hyCont.mono (Icc_subset_Icc (hu_mem n).1.le (hv_mem n).2.le))
        (fun s hs ↦ (hyDeriv s ⟨(hu_mem n).1.trans_le hs.1,
          hs.2.trans (hv_mem n).2⟩).hasDerivWithinAt)
        (fun s hs ↦ hbound s ⟨(hu_mem n).1.trans_le hs.1, hs.2.trans (hv_mem n).2⟩)
        (v n) (right_mem_Icc.mpr (huv_le n))
    have htend_step : Tendsto (fun n : ℕ ↦ (b - a) / ((n : ℝ) + 3)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hu_tend : Tendsto u atTop (𝓝 a) := by
      simpa only [u, add_zero] using tendsto_const_nhds.add htend_step
    have hv_tend : Tendsto v atTop (𝓝 b) := by
      simpa only [v, sub_zero] using tendsto_const_nhds.sub htend_step
    have hu_within : Tendsto u atTop (𝓝[Icc a b] a) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_tend
        (Eventually.of_forall fun n ↦ Ioo_subset_Icc_self (hu_mem n))
    have hv_within : Tendsto v atTop (𝓝[Icc a b] b) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within v hv_tend
        (Eventually.of_forall fun n ↦ Ioo_subset_Icc_self (hv_mem n))
    have hlim_lhs : Tendsto (fun n : ℕ ↦ ‖y (v n) - y (u n)‖) atTop (𝓝 ‖y b - y a‖) :=
      ((hyCont b (right_mem_Icc.mpr hab)).tendsto.comp hv_within).sub
        ((hyCont a (left_mem_Icc.mpr hab)).tendsto.comp hu_within) |>.norm
    have hlim_rhs : Tendsto (fun n : ℕ ↦ C * (v n - u n)) atTop (𝓝 (C * (b - a))) :=
      tendsto_const_nhds.mul (hv_tend.sub hu_tend)
    exact le_of_tendsto_of_tendsto' hlim_lhs hlim_rhs hseg

/-- Sequence divergence `t i → ∞` from uniform positive step lower bounds `τ ≤ t (i + 1) - t i`. -/
theorem tendsto_atTop_of_step_ge {t : ℕ → ℝ} {τ : ℝ} (hτ : 0 < τ)
    (hstep : ∀ i : ℕ, τ ≤ t (i + 1) - t i) :
    Tendsto t atTop atTop := by
  have hlin : ∀ i : ℕ, t 0 + (i : ℝ) * τ ≤ t i := by
    intro i
    induction i with
    | zero => simp
    | succ k ih =>
      have hk := hstep k
      push_cast
      linarith
  refine tendsto_atTop_mono hlin ?_
  exact tendsto_const_nhds.add_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const hτ)

/-- Interval covering of `[t 0, ∞)` by `[t i, t (i + 1)]` when `t` is monotone and divergent. -/
theorem exists_Icc_mem_of_tendsto {t : ℕ → ℝ} (ht_mono : ∀ i : ℕ, t i ≤ t (i + 1))
    (ht_top : Tendsto t atTop atTop) {s : ℝ} (hs : t 0 ≤ s) :
    ∃ i : ℕ, s ∈ Icc (t i) (t (i + 1)) := by
  obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp ht_top) (s + 1)
  have hs_lt : s < t N := lt_of_lt_of_le (lt_add_one s) (hN N le_rfl)
  let P : ℕ → Prop := fun k ↦ s ≤ t k
  have hP_ex : ∃ k : ℕ, P k := ⟨N, hs_lt.le⟩
  classical
  let k : ℕ := Nat.find hP_ex
  have hk_spec : s ≤ t k := Nat.find_spec hP_ex
  rcases hk_eq : k with _ | i
  · rw [hk_eq] at hk_spec
    exact ⟨0, hs, hk_spec.trans (ht_mono 0)⟩
  · have hi_lt_k : i < Nat.find hP_ex := by
      change i < k
      rw [hk_eq]
      exact Nat.lt_succ_self i
    have hi_lt : t i < s := lt_of_not_ge (Nat.find_min hP_ex hi_lt_k)
    rw [hk_eq] at hk_spec
    exact ⟨i, hi_lt.le, hk_spec⟩

/-- Augmented impulsive flow vector field `(y, v) ↦ (Fsh y v, 0)` for a sample-and-hold system
`y' = Fsh y v`. -/
@[expose] def sampleAndHoldFlow {E U : Type*} [Zero U] (Fsh : E → U → E) : E × U → E × U :=
  fun z ↦ (Fsh z.1 z.2, 0)

/-- Evaluation of `sampleAndHoldFlow`. -/
@[simp, grind =]
theorem sampleAndHoldFlow_apply {E U : Type*} [Zero U] (Fsh : E → U → E) (y : E) (v : U) :
    sampleAndHoldFlow Fsh (y, v) = (Fsh y v, 0) := rfl

/-- Augmented impulsive reset map `((y, v), Δv) ↦ (y, v + Δv)` for sample-and-hold input
updates. -/
@[expose] def sampleAndHoldJump {E U : Type*} [Add U] : (E × U) → U → (E × U) :=
  fun z dv ↦ (z.1, z.2 + dv)

/-- Evaluation of `sampleAndHoldJump`. -/
@[simp, grind =]
theorem sampleAndHoldJump_apply {E U : Type*} [Add U] (y : E) (v dv : U) :
    sampleAndHoldJump (y, v) dv = (y, v + dv) := rfl

/-- Any trajectory of a disturbed sample-and-hold system `y' = Fsh y (v i) + dy` with constant held
input `v i` on `[t i, t (i + 1))`, continuous state `y (i + 1) (t (i + 1)) = y i (t (i + 1))`,
and discrete input update `v (i + 1) = v i + K (y i (t (i + 1)), v i)` lifts to an
`IsImpulsiveArc` on `E × U`. -/
theorem isImpulsiveArc_sampleAndHold
    {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {Fsh : E → U → E} {K : E × U → U} {dy : ℝ → E}
    {N : ℕ∞} {t : ℕ → ℝ} {y : ℕ → ℝ → E} {v : ℕ → U}
    (hstep : ∀ i : ℕ, (i : ℕ∞) < N →
      t i ≤ t (i + 1) ∧
      ContinuousOn (y i) (Icc (t i) (t (i + 1))) ∧
      (∀ s ∈ Ioo (t i) (t (i + 1)), HasDerivAt (y i) (Fsh (y i s) (v i) + dy s) s) ∧
      y (i + 1) (t (i + 1)) = y i (t (i + 1)) ∧
      v (i + 1) = v i + K (y i (t (i + 1)), v i))
    (htail : ∀ n : ℕ, N = n →
      ContinuousOn (y n) (Ici (t n)) ∧
      (∀ s ∈ Ioi (t n), HasDerivAt (y n) (Fsh (y n s) (v n) + dy s) s)) :
    IsImpulsiveArc (sampleAndHoldFlow Fsh) sampleAndHoldJump K
      (fun s ↦ (dy s, (0 : U))) N t (fun i s ↦ (y i s, v i)) := by
  rw [isImpulsiveArc_iff]
  refine ⟨fun i hi ↦ ?_, fun n hn ↦ ?_⟩
  · obtain ⟨hle, hcont, hderiv, hy_eq, hv⟩ := hstep i hi
    refine ⟨hle, hcont.prodMk continuousOn_const, fun s hs ↦ ?_, ?_⟩
    · simpa [sampleAndHoldFlow_apply] using
        HasDerivAt.prodMk (hderiv s hs) (hasDerivAt_const s (v i))
    · simp only [sampleAndHoldJump_apply, hy_eq, hv]
  · obtain ⟨hcont, hderiv⟩ := htail n hn
    refine ⟨hcont.prodMk continuousOn_const, fun s hs ↦ ?_⟩
    simpa [sampleAndHoldFlow_apply] using HasDerivAt.prodMk (hderiv s hs) (hasDerivAt_const s (v n))

end EventTriggerAndSampleAndHold

end Papers.arxiv_2304_08684
