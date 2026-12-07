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

public import Papers.arxiv_2304_08684.Preliminaries

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Event-Triggered Impulsive Safety

Formalization of Section 3.1–3.2 ("Event-Triggered Impulsive Safety", Equations (7)–(11),
and Proposition 1) of:
Pio Ong and Aaron D. Ames, *"Intermittent Safety Filters for Event-Triggered Safety Maneuvers with
Application to Satellite Orbit Transfers"*, `arXiv:2304.08684v1` (2023).

## Main declarations

* **Greedy trigger functional, impulsive trajectories, and safeguarding controllers
  (Equations (7), (8), (10), (11))**:
  `Papers.arxiv_2304_08684.greedyTriggerFn`,
  `Papers.arxiv_2304_08684.greedyTriggerFn_def`,
  `Papers.arxiv_2304_08684.greedyTriggerFn_apply`,
  `Papers.arxiv_2304_08684.greedyTriggerFn_eq_cbfCondition`,
  `Papers.arxiv_2304_08684.IsGreedyImpulsiveTrajectory`,
  `Papers.arxiv_2304_08684.isGreedyImpulsiveTrajectory_def`,
  `Papers.arxiv_2304_08684.isGreedyImpulsiveTrajectory_iff`,
  `Papers.arxiv_2304_08684.IsSafeguardingController`,
  `Papers.arxiv_2304_08684.isSafeguardingController_def`,
  `Papers.arxiv_2304_08684.isSafeguardingController_iff`,
  `Papers.arxiv_2304_08684.IsSafeguardingController.jump_safe`,
  `Papers.arxiv_2304_08684.IsSafeguardingController.jump_buffered`.
* **Event-triggered impulsive safety and MIET (Proposition 1)**:
  `Papers.arxiv_2304_08684.mem_safeSet_of_pos_greedyTriggerFn`,
  `Papers.arxiv_2304_08684.mem_safeSet_of_pos_greedyTriggerFn_open`,
  `Papers.arxiv_2304_08684.mem_safeSet_Ici_of_pos_greedyTriggerFn_open`,
  `Papers.arxiv_2304_08684.sub_ge_of_greedyTriggerFn_le_zero`,
  `Papers.arxiv_2304_08684.eventTriggeredImpulsiveSafety`,
  `Papers.arxiv_2304_08684.eventTriggeredImpulsiveSafety_of_differentiable`,
  `Papers.arxiv_2304_08684.eventTriggeredImpulsiveSafety_of_preJump`,
  `Papers.arxiv_2304_08684.eventTriggeredImpulsiveSafety_of_contDiffOn`,
  `Papers.arxiv_2304_08684.greedyImpulsive_nonvacuity_witness`.

## Formalization Notes

None in Sections 3.1–3.2 (Proposition 1 at `main.tex:319-327` is formalized in post-jump buffered,
pre-jump, and C¹-derivative-bound forms).
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_2304_08684

/-! ### Greedy Trigger Functional, Safeguarding Impulsive Controllers, and Proposition 1 -/

section ImpulsiveMiet

/-- Greedy CBF event-trigger functional (Eqs. (11a)–(11b), `main.tex:305-311`)
`Ξ(x) = lieDeriv F h x - ‖fderiv ℝ h x‖ * dBar + α (h x)` for an autonomous flow vector field
`F : E → E`, barrier function `h : E → ℝ`, disturbance bound `dBar : ℝ`, and comparison function
`α : ℝ → ℝ`. -/
@[expose] noncomputable def greedyTriggerFn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (h : E → ℝ) (dBar : ℝ) (α : ℝ → ℝ) (x : E) : ℝ :=
  Dynamics.lieDeriv F h x - ‖fderiv ℝ h x‖ * dBar + α (h x)

/-- Definitional unfolding of `greedyTriggerFn`. -/
theorem greedyTriggerFn_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (h : E → ℝ) (dBar : ℝ) (α : ℝ → ℝ) :
    greedyTriggerFn F h dBar α =
      fun x ↦ Dynamics.lieDeriv F h x - ‖fderiv ℝ h x‖ * dBar + α (h x) := rfl

/-- Pointwise evaluation of `greedyTriggerFn`. -/
@[simp, grind =]
theorem greedyTriggerFn_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (h : E → ℝ) (dBar : ℝ) (α : ℝ → ℝ) (x : E) :
    greedyTriggerFn F h dBar α x =
      Dynamics.lieDeriv F h x - ‖fderiv ℝ h x‖ * dBar + α (h x) := rfl

/-- Bridge between `greedyTriggerFn` and `Dynamics.cbfCondition`. -/
theorem greedyTriggerFn_eq_cbfCondition {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (h : E → ℝ) (dBar : ℝ) (α : ℝ → ℝ) (x : E) :
    greedyTriggerFn F h dBar α x =
      Dynamics.cbfCondition (fun y (_ : Unit) ↦ F y) h dBar α x () := rfl

/-- Greedy event-triggered impulsive trajectory (Eq. (7) at `main.tex:274-279`, Eq. (11) at
`main.tex:305-311`): an `IsImpulsiveArc` whose jump times `t (i + 1)` are determined iteratively by
`IsEventTrigger (greedyTriggerFn F h dBar α) (x i) (t i) (t (i + 1))`, and whose terminal arc
(if `N = n` is finite) keeps `greedyTriggerFn F h dBar α` strictly positive on `[t n, ∞)`. -/
@[expose] def IsGreedyImpulsiveTrajectory {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (G : E → U → E) (K : E → U) (h : E → ℝ) (dBar : ℝ) (α : ℝ → ℝ)
    (d : ℝ → E) (N : ℕ∞) (t : ℕ → ℝ) (x : ℕ → ℝ → E) : Prop :=
  IsImpulsiveArc F G K d N t x ∧
  (∀ i : ℕ, (i : ℕ∞) < N → IsEventTrigger (greedyTriggerFn F h dBar α) (x i) (t i) (t (i + 1))) ∧
  (∀ n : ℕ, N = n → ∀ s ≥ t n, 0 < greedyTriggerFn F h dBar α (x n s))

/-- Definitional unfolding of `IsGreedyImpulsiveTrajectory`. -/
theorem isGreedyImpulsiveTrajectory_def {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (G : E → U → E) (K : E → U) (h : E → ℝ) (dBar : ℝ) (α : ℝ → ℝ)
    (d : ℝ → E) (N : ℕ∞) (t : ℕ → ℝ) (x : ℕ → ℝ → E) :
    IsGreedyImpulsiveTrajectory F G K h dBar α d N t x =
      (IsImpulsiveArc F G K d N t x ∧
      (∀ i : ℕ, (i : ℕ∞) < N →
        IsEventTrigger (greedyTriggerFn F h dBar α) (x i) (t i) (t (i + 1))) ∧
      (∀ n : ℕ, N = n → ∀ s ≥ t n, 0 < greedyTriggerFn F h dBar α (x n s))) := rfl

/-- Characterization of `IsGreedyImpulsiveTrajectory`. -/
@[simp, grind =]
theorem isGreedyImpulsiveTrajectory_iff {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (G : E → U → E) (K : E → U) (h : E → ℝ) (dBar : ℝ) (α : ℝ → ℝ)
    (d : ℝ → E) (N : ℕ∞) (t : ℕ → ℝ) (x : ℕ → ℝ → E) :
    IsGreedyImpulsiveTrajectory F G K h dBar α d N t x ↔
      (IsImpulsiveArc F G K d N t x ∧
      (∀ i : ℕ, (i : ℕ∞) < N →
        IsEventTrigger (greedyTriggerFn F h dBar α) (x i) (t i) (t (i + 1))) ∧
      (∀ n : ℕ, N = n → ∀ s ≥ t n, 0 < greedyTriggerFn F h dBar α (x n s))) := Iff.rfl

/-- An impulsive feedback controller `K : E → U` is a `c`-safeguarding controller for flow `F`,
jump map `G`, barrier `h`, disturbance bound `dBar`, and class-$\mathcal{K}$ gain `α` if every
jump from `Dynamics.safeSet h` lands in `Dynamics.safeSet h` with buffered trigger value
`c ≤ greedyTriggerFn F h dBar α (G x (K x))`. -/
@[expose] def IsSafeguardingController {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (G : E → U → E) (K : E → U) (h : E → ℝ) (dBar : ℝ) (α : ℝ → ℝ)
    (c : ℝ) : Prop :=
  (∀ x ∈ Dynamics.safeSet h, 0 ≤ h (G x (K x))) ∧
    (∀ x ∈ Dynamics.safeSet h, c ≤ greedyTriggerFn F h dBar α (G x (K x)))

/-- Definitional unfolding of `IsSafeguardingController`. -/
theorem isSafeguardingController_def {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (G : E → U → E) (K : E → U) (h : E → ℝ) (dBar : ℝ) (α : ℝ → ℝ)
    (c : ℝ) :
    IsSafeguardingController F G K h dBar α c =
      ((∀ x ∈ Dynamics.safeSet h, 0 ≤ h (G x (K x))) ∧
        (∀ x ∈ Dynamics.safeSet h, c ≤ greedyTriggerFn F h dBar α (G x (K x)))) := rfl

/-- Characterization of `IsSafeguardingController`. -/
@[simp, grind =]
theorem isSafeguardingController_iff {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (G : E → U → E) (K : E → U) (h : E → ℝ) (dBar : ℝ) (α : ℝ → ℝ)
    (c : ℝ) :
    IsSafeguardingController F G K h dBar α c ↔
      ((∀ x ∈ Dynamics.safeSet h, 0 ≤ h (G x (K x))) ∧
        (∀ x ∈ Dynamics.safeSet h, c ≤ greedyTriggerFn F h dBar α (G x (K x)))) := Iff.rfl

namespace IsSafeguardingController

/-- Every jump of a safeguarding controller from `Dynamics.safeSet h` lands in
`Dynamics.safeSet h`. -/
theorem jump_safe {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {G : E → U → E} {K : E → U} {h : E → ℝ} {dBar : ℝ} {α : ℝ → ℝ} {c : ℝ}
    (hsafe : IsSafeguardingController F G K h dBar α c)
    {x : E} (hx : x ∈ Dynamics.safeSet h) :
    G x (K x) ∈ Dynamics.safeSet h :=
  (Dynamics.mem_safeSet_iff h _).mpr (hsafe.1 x hx)

/-- Every jump of a safeguarding controller from `Dynamics.safeSet h` achieves the buffered trigger
lower bound `c ≤ greedyTriggerFn F h dBar α (G x (K x))`. -/
theorem jump_buffered {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {G : E → U → E} {K : E → U} {h : E → ℝ} {dBar : ℝ} {α : ℝ → ℝ} {c : ℝ}
    (hsafe : IsSafeguardingController F G K h dBar α c)
    {x : E} (hx : x ∈ Dynamics.safeSet h) :
    c ≤ greedyTriggerFn F h dBar α (G x (K x)) :=
  hsafe.2 x hx

end IsSafeguardingController

/-- Single-interval safety along a flow arc `[a, b]` where `greedyTriggerFn F h dBar α` stays
strictly positive on `[a, b)` and `h` is continuous and differentiable along `y ([a, b])`. -/
theorem mem_safeSet_of_pos_greedyTriggerFn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {h : E → ℝ} {dBar : ℝ} {α : ℝ → ℝ}
    {a b : ℝ} (hab : a ≤ b) (hα : Dynamics.IsExtendedClassK α)
    {y : ℝ → E} {d : ℝ → E}
    (hyCont : ContinuousOn y (Icc a b))
    (hhCont : ContinuousOn h (y '' Icc a b))
    (hya : y a ∈ Dynamics.safeSet h)
    (hyDeriv : ∀ s ∈ Ioo a b, HasDerivAt y (F (y s) + d s) s)
    (hhDiff : ∀ s ∈ Ioo a b, DifferentiableAt ℝ h (y s))
    (hd : ∀ s ∈ Ioo a b, ‖d s‖ ≤ dBar)
    (hpos : ∀ s ∈ Ico a b, 0 < greedyTriggerFn F h dBar α (y s)) :
    ∀ s ∈ Icc a b, y s ∈ Dynamics.safeSet h := by
  refine Dynamics.mem_safeSet_of_cbfCondition (f := fun z (_ : Unit) ↦ F z) hab hα hyCont hhCont hya
    (u := fun _ ↦ ()) hyDeriv hhDiff hd fun s hs ↦ ?_
  rw [← greedyTriggerFn_eq_cbfCondition]
  exact le_of_lt (hpos s ⟨hs.1.le, hs.2⟩)

/-- Single-interval safety along a flow arc `[a, b]` when `h` is differentiable on an open set
`U` containing `closure (Dynamics.safeSet h)` and `greedyTriggerFn F h dBar α` stays strictly
positive on `[a, b)`. -/
theorem mem_safeSet_of_pos_greedyTriggerFn_open
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {h : E → ℝ} {dBar : ℝ} {α : ℝ → ℝ} {U : Set E}
    (hU : IsOpen U) (hsub : closure (Dynamics.safeSet h) ⊆ U)
    (hhDiff : ∀ z ∈ U, DifferentiableAt ℝ h z)
    {a b : ℝ} (hα : Dynamics.IsExtendedClassK α)
    {y : ℝ → E} {d : ℝ → E}
    (hyCont : ContinuousOn y (Icc a b))
    (hya : y a ∈ Dynamics.safeSet h)
    (hyDeriv : ∀ s ∈ Ioo a b, HasDerivAt y (F (y s) + d s) s)
    (hd : ∀ s ∈ Ioo a b, ‖d s‖ ≤ dBar)
    (hpos : ∀ s ∈ Ico a b, 0 < greedyTriggerFn F h dBar α (y s)) :
    ∀ s ∈ Icc a b, y s ∈ Dynamics.safeSet h := by
  intro t₁ ht₁
  by_contra ht₁_not
  have hat₁ : a < t₁ := lt_of_le_of_ne ht₁.1 (fun h0 ↦ by subst h0; exact ht₁_not hya)
  set S : Set ℝ := {t ∈ Icc a t₁ | y t ∈ Dynamics.safeSet h}
  have hSne : S.Nonempty := ⟨a, ⟨le_rfl, hat₁.le⟩, hya⟩
  have hSbdd : BddAbove S := ⟨t₁, fun _ ht ↦ ht.1.2⟩
  set s : ℝ := sSup S
  have has : a ≤ s := le_csSup hSbdd ⟨⟨le_rfl, hat₁.le⟩, hya⟩
  have hst₁ : s ≤ t₁ := csSup_le hSne fun _ ht ↦ ht.1.2
  have hys_closure : y s ∈ closure (Dynamics.safeSet h) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hyCont_at : ContinuousWithinAt y (Icc a t₁) s :=
      hyCont.mono (Icc_subset_Icc_right ht₁.2) s ⟨has, hst₁⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp hyCont_at ε hε
    obtain ⟨t, htS, hst⟩ := exists_lt_of_lt_csSup hSne (sub_lt_self s hδ)
    refine ⟨y t, htS.2, ?_⟩
    rw [dist_comm]
    exact hball htS.1
      (by rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (le_csSup hSbdd htS))]; linarith)
  have hys_U : y s ∈ U := hsub hys_closure
  have hhCont_U : ContinuousOn h U := fun z hz ↦ (hhDiff z hz).continuousAt.continuousWithinAt
  have hys_safe : y s ∈ Dynamics.safeSet h := by
    rw [Dynamics.mem_safeSet_iff]
    by_contra hlt
    have hneg : h (y s) < 0 := lt_of_not_ge hlt
    have hnhds : h ⁻¹' Iio (0 : ℝ) ∈ 𝓝[U] (y s) :=
      (hhCont_U (y s) hys_U).preimage_mem_nhdsWithin (Iio_mem_nhds hneg)
    obtain ⟨ε, hε, hεball⟩ := Metric.mem_nhdsWithin_iff.mp hnhds
    have hyCont_at : ContinuousWithinAt y (Icc a t₁) s :=
      hyCont.mono (Icc_subset_Icc_right ht₁.2) s ⟨has, hst₁⟩
    obtain ⟨δ, hδ, hδball⟩ := Metric.continuousWithinAt_iff.mp hyCont_at ε hε
    obtain ⟨t, htS, hst⟩ := exists_lt_of_lt_csSup hSne (sub_lt_self s hδ)
    have hdist : dist (y t) (y s) < ε := hδball htS.1
      (by rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (le_csSup hSbdd htS))]; linarith)
    have hlt0 : h (y t) < 0 := hεball ⟨hdist, hsub (subset_closure htS.2)⟩
    exact not_le_of_gt hlt0 htS.2
  have hst₁_lt : s < t₁ :=
    lt_of_le_of_ne hst₁ (fun h0 ↦ by rw [h0] at hys_safe; exact ht₁_not hys_safe)
  have hy_nhds : y ⁻¹' U ∈ 𝓝[Icc a b] s :=
    (hyCont s ⟨has, hst₁.trans ht₁.2⟩).preimage_mem_nhdsWithin (hU.mem_nhds hys_U)
  obtain ⟨δ, hδ, hδball⟩ := Metric.mem_nhdsWithin_iff.mp hy_nhds
  let s₁ : ℝ := min t₁ (s + δ / 2)
  have hss₁ : s < s₁ := lt_min hst₁_lt (by linarith)
  have hs₁t₁ : s₁ ≤ t₁ := min_le_left _ _
  have himg_U : y '' Icc s s₁ ⊆ U := by
    rintro _ ⟨t, ht, rfl⟩
    refine hδball ⟨?_, ⟨has.trans ht.1, (ht.2.trans hs₁t₁).trans ht₁.2⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    have hle : t ≤ s + δ / 2 := ht.2.trans (min_le_right _ _)
    linarith
  have hs₁_safe : y s₁ ∈ Dynamics.safeSet h := by
    refine mem_safeSet_of_pos_greedyTriggerFn hss₁.le hα
      (hyCont.mono (Icc_subset_Icc has (hs₁t₁.trans ht₁.2)))
      (hhCont_U.mono himg_U)
      hys_safe
      (fun t ht ↦ hyDeriv t ⟨has.trans_lt ht.1, ht.2.trans_le (hs₁t₁.trans ht₁.2)⟩)
      (fun t ht ↦ hhDiff (y t) (himg_U (mem_image_of_mem y (Ioo_subset_Icc_self ht))))
      (fun t ht ↦ hd t ⟨has.trans_lt ht.1, ht.2.trans_le (hs₁t₁.trans ht₁.2)⟩)
      (fun t ht ↦ hpos t ⟨has.trans ht.1, ht.2.trans_le (hs₁t₁.trans ht₁.2)⟩)
      s₁ (right_mem_Icc.mpr hss₁.le)
  have hs₁_mem : s₁ ∈ S := ⟨⟨has.trans hss₁.le, hs₁t₁⟩, hs₁_safe⟩
  exact not_lt_of_ge (le_csSup hSbdd hs₁_mem) hss₁

/-- Infinite-horizon safety along a flow ray `[a, ∞)` when `h` is differentiable on an open set
`U` containing `closure (Dynamics.safeSet h)` and `greedyTriggerFn F h dBar α` stays strictly
positive on `[a, ∞)`. -/
theorem mem_safeSet_Ici_of_pos_greedyTriggerFn_open
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {h : E → ℝ} {dBar : ℝ} {α : ℝ → ℝ} {U : Set E}
    (hU : IsOpen U) (hsub : closure (Dynamics.safeSet h) ⊆ U)
    (hhDiff : ∀ z ∈ U, DifferentiableAt ℝ h z)
    {a : ℝ} (hα : Dynamics.IsExtendedClassK α)
    {y : ℝ → E} {d : ℝ → E}
    (hyCont : ContinuousOn y (Ici a))
    (hya : y a ∈ Dynamics.safeSet h)
    (hyDeriv : ∀ s ∈ Ioi a, HasDerivAt y (F (y s) + d s) s)
    (hd : ∀ s ∈ Ioi a, ‖d s‖ ≤ dBar)
    (hpos : ∀ s ≥ a, 0 < greedyTriggerFn F h dBar α (y s)) :
    ∀ s ≥ a, y s ∈ Dynamics.safeSet h := by
  intro b hb
  refine mem_safeSet_of_pos_greedyTriggerFn_open hU hsub hhDiff hα
    (hyCont.mono Icc_subset_Ici_self) hya
    (fun s hs ↦ hyDeriv s hs.1)
    (fun s hs ↦ hd s hs.1)
    (fun s hs ↦ hpos s hs.1)
    b (right_mem_Icc.mpr hb)

/-- Single-epoch inter-event time lower bound: if `y` flows from `y a` with
`c₀ ≤ greedyTriggerFn F h dBar α (y a)` (`0 < c₀`) to `y b` with
`greedyTriggerFn F h dBar α (y b) ≤ 0` while remaining in `Dynamics.safeSet h`, where `‖F z‖ ≤ B`
and `greedyTriggerFn F h dBar α` is `L`-Lipschitz on `Dynamics.safeSet h`, then
`0 < (L : ℝ) * (B + dBar)` and `c₀ / ((L : ℝ) * (B + dBar)) ≤ b - a`. -/
theorem sub_ge_of_greedyTriggerFn_le_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {h : E → ℝ} {dBar : ℝ} {α : ℝ → ℝ}
    {a b c₀ B : ℝ} {L : NNReal} (hab : a ≤ b) (hc₀ : 0 < c₀)
    {y : ℝ → E} {d : ℝ → E}
    (hyCont : ContinuousOn y (Icc a b))
    (hyDeriv : ∀ s ∈ Ioo a b, HasDerivAt y (F (y s) + d s) s)
    (hd : ∀ s ∈ Ioo a b, ‖d s‖ ≤ dBar)
    (hsafe : ∀ s ∈ Icc a b, y s ∈ Dynamics.safeSet h)
    (hstart : c₀ ≤ greedyTriggerFn F h dBar α (y a))
    (hend : greedyTriggerFn F h dBar α (y b) ≤ 0)
    (hF_bdd : ∀ z ∈ Dynamics.safeSet h, ‖F z‖ ≤ B)
    (hΞ_lip : LipschitzOnWith L (greedyTriggerFn F h dBar α) (Dynamics.safeSet h)) :
    0 < (L : ℝ) * (B + dBar) ∧ c₀ / ((L : ℝ) * (B + dBar)) ≤ b - a := by
  have hdisp : ‖y b - y a‖ ≤ (B + dBar) * (b - a) := by
    refine norm_sub_le_of_hasDerivAt_of_le hab hyCont hyDeriv fun s hs ↦ ?_
    calc
      ‖F (y s) + d s‖ ≤ ‖F (y s)‖ + ‖d s‖ := norm_add_le _ _
      _ ≤ B + dBar := add_le_add (hF_bdd (y s) (hsafe s (Ioo_subset_Icc_self hs))) (hd s hs)
  have hlip : greedyTriggerFn F h dBar α (y a) - greedyTriggerFn F h dBar α (y b) ≤
      (L : ℝ) * ‖y b - y a‖ := by
    have hdist := hΞ_lip.dist_le_mul (y a) (hsafe a (left_mem_Icc.mpr hab))
      (y b) (hsafe b (right_mem_Icc.mpr hab))
    rw [Real.dist_eq, dist_comm, dist_eq_norm] at hdist
    exact (le_abs_self _).trans hdist
  have hprod_ge : c₀ ≤ (L : ℝ) * (B + dBar) * (b - a) := by
    calc
      c₀ ≤ greedyTriggerFn F h dBar α (y a) - greedyTriggerFn F h dBar α (y b) := by linarith
      _ ≤ (L : ℝ) * ‖y b - y a‖ := hlip
      _ ≤ (L : ℝ) * ((B + dBar) * (b - a)) :=
        mul_le_mul_of_nonneg_left hdisp L.coe_nonneg
      _ = (L : ℝ) * (B + dBar) * (b - a) := by ring
  have hrate_pos : 0 < (L : ℝ) * (B + dBar) := by
    by_contra hle
    have hnonpos : (L : ℝ) * (B + dBar) ≤ 0 := le_of_not_gt hle
    have hmul_nonpos : (L : ℝ) * (B + dBar) * (b - a) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hnonpos (sub_nonneg.mpr hab)
    linarith
  exact ⟨hrate_pos, (div_le_iff₀ hrate_pos).mpr (by linarith)⟩

/-- **Proposition 1**: Event-triggered impulsive safety and uniform
positive MIET from a buffered post-jump initial state `x 0 (t 0) ∈ Dynamics.safeSet h` with
`c ≤ greedyTriggerFn F h dBar α (x 0 (t 0))`: establishes a uniform positive MIET `τ > 0` across
all active jump intervals, divergence `t i → ∞` (ruling out Zeno accumulation) when `N = ⊤`, and
forward invariance of `Dynamics.safeSet h` along all active arcs and any terminal ray. -/
theorem eventTriggeredImpulsiveSafety
    {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {G : E → U → E} {K : E → U} {h : E → ℝ} {dBar : ℝ} {α : ℝ → ℝ}
    {V : Set E} (hV : IsOpen V) (hsub : closure (Dynamics.safeSet h) ⊆ V)
    (hhDiff : ∀ z ∈ V, DifferentiableAt ℝ h z)
    {c B : ℝ} {L : NNReal} (hα : Dynamics.IsExtendedClassK α) (hc : 0 < c)
    (hsafeCtrl : IsSafeguardingController F G K h dBar α c)
    (hF_bdd : ∀ z ∈ Dynamics.safeSet h, ‖F z‖ ≤ B)
    (hΞ_lip : LipschitzOnWith L (greedyTriggerFn F h dBar α) (Dynamics.safeSet h))
    {d : ℝ → E} (hd : ∀ s : ℝ, ‖d s‖ ≤ dBar)
    {N : ℕ∞} {t : ℕ → ℝ} {x : ℕ → ℝ → E}
    (htraj : IsGreedyImpulsiveTrajectory F G K h dBar α d N t x)
    (hx0_safe : x 0 (t 0) ∈ Dynamics.safeSet h)
    (hx0_buf : c ≤ greedyTriggerFn F h dBar α (x 0 (t 0))) :
    (∃ τ > 0,
      (∀ i : ℕ, (i : ℕ∞) < N → τ ≤ t (i + 1) - t i) ∧
      (N = ⊤ → Tendsto t atTop atTop ∧
        ∀ s ≥ t 0, ∃ i : ℕ, s ∈ Icc (t i) (t (i + 1)) ∧ x i s ∈ Dynamics.safeSet h)) ∧
    (∀ i : ℕ, (i : ℕ∞) < N → ∀ s ∈ Icc (t i) (t (i + 1)), x i s ∈ Dynamics.safeSet h) ∧
    (∀ n : ℕ, N = n → ∀ s ≥ t n, x n s ∈ Dynamics.safeSet h) := by
  have harc := htraj.1
  have htrig := htraj.2.1
  have htail := htraj.2.2
  have hinv_epoch : ∀ i : ℕ, (i : ℕ∞) ≤ N →
      x i (t i) ∈ Dynamics.safeSet h ∧ c ≤ greedyTriggerFn F h dBar α (x i (t i)) := by
    intro i
    induction i with
    | zero =>
      intro _
      exact ⟨hx0_safe, hx0_buf⟩
    | succ k ih =>
      intro hk_succ
      have hk_lt : (k : ℕ∞) < N := lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self k)) hk_succ
      obtain ⟨hxk_safe, _⟩ := ih hk_lt.le
      have hk_arc := harc.1 k hk_lt
      have hk_safe_Icc : ∀ s ∈ Icc (t k) (t (k + 1)), x k s ∈ Dynamics.safeSet h :=
        mem_safeSet_of_pos_greedyTriggerFn_open hV hsub hhDiff hα hk_arc.2.1 hxk_safe
          hk_arc.2.2.1 (fun s _ ↦ hd s) (fun s hs ↦ (htrig k hk_lt).pos_of_mem_Ico hs)
      have hpre_safe : x k (t (k + 1)) ∈ Dynamics.safeSet h :=
        hk_safe_Icc (t (k + 1)) (right_mem_Icc.mpr hk_arc.1)
      rw [hk_arc.2.2.2]
      exact ⟨hsafeCtrl.jump_safe hpre_safe, hsafeCtrl.jump_buffered hpre_safe⟩
  have hsafe_Icc : ∀ i : ℕ, (i : ℕ∞) < N → ∀ s ∈ Icc (t i) (t (i + 1)),
      x i s ∈ Dynamics.safeSet h := by
    intro i hi
    have hi_arc := harc.1 i hi
    exact mem_safeSet_of_pos_greedyTriggerFn_open hV hsub hhDiff hα hi_arc.2.1
      (hinv_epoch i hi.le).1 hi_arc.2.2.1 (fun s _ ↦ hd s)
      (fun s hs ↦ (htrig i hi).pos_of_mem_Ico hs)
  have hsafe_ray : ∀ n : ℕ, N = n → ∀ s ≥ t n, x n s ∈ Dynamics.safeSet h := by
    intro n hn
    subst hn
    have hn_arc := harc.2 n rfl
    exact mem_safeSet_Ici_of_pos_greedyTriggerFn_open hV hsub hhDiff hα hn_arc.1
      (hinv_epoch n le_rfl).1 hn_arc.2 (fun s _ ↦ hd s) (htail n rfl)
  let τ : ℝ := if (L : ℝ) * (B + dBar) = 0 then 1 else c / ((L : ℝ) * (B + dBar))
  have hτ_pos : 0 < τ := by
    dsimp [τ]
    split_ifs with h0
    · exact zero_lt_one
    · by_cases hN0 : N = 0
      · have hB : 0 ≤ B := (norm_nonneg (F (x 0 (t 0)))).trans (hF_bdd _ hx0_safe)
        have hdBar : 0 ≤ dBar := (norm_nonneg (d 0)).trans (hd 0)
        exact div_pos hc
          (lt_of_le_of_ne (mul_nonneg L.coe_nonneg (add_nonneg hB hdBar)) (Ne.symm h0))
      · have h0_lt : (0 : ℕ∞) < N := pos_iff_ne_zero.mpr hN0
        have h0_arc := harc.1 0 h0_lt
        have hrate := (sub_ge_of_greedyTriggerFn_le_zero h0_arc.1 hc h0_arc.2.1 h0_arc.2.2.1
          (fun s _ ↦ hd s) (hsafe_Icc 0 h0_lt) hx0_buf (htrig 0 h0_lt).nonpos hF_bdd hΞ_lip).1
        exact div_pos hc hrate
  refine ⟨⟨τ, hτ_pos, ?_, ?_⟩, hsafe_Icc, hsafe_ray⟩
  · intro i hi
    have hi_arc := harc.1 i hi
    have hsub_ge := sub_ge_of_greedyTriggerFn_le_zero hi_arc.1 hc hi_arc.2.1 hi_arc.2.2.1
      (fun s _ ↦ hd s) (hsafe_Icc i hi) (hinv_epoch i hi.le).2 (htrig i hi).nonpos hF_bdd hΞ_lip
    dsimp [τ]
    split_ifs with h0
    · exact absurd h0 hsub_ge.1.ne'
    · exact hsub_ge.2
  · intro htop
    have hstep : ∀ i : ℕ, τ ≤ t (i + 1) - t i := by
      intro i
      have hi : (i : ℕ∞) < N := by rw [htop]; exact WithTop.coe_lt_top i
      have hi_arc := harc.1 i hi
      have hsub_ge := sub_ge_of_greedyTriggerFn_le_zero hi_arc.1 hc hi_arc.2.1 hi_arc.2.2.1
        (fun s _ ↦ hd s) (hsafe_Icc i hi) (hinv_epoch i hi.le).2 (htrig i hi).nonpos hF_bdd
        hΞ_lip
      dsimp [τ]
      split_ifs with h0
      · exact absurd h0 hsub_ge.1.ne'
      · exact hsub_ge.2
    have ht_top : Tendsto t atTop atTop := tendsto_atTop_of_step_ge hτ_pos hstep
    refine ⟨ht_top, fun s hs ↦ ?_⟩
    have ht_mono : ∀ i : ℕ, t i ≤ t (i + 1) := fun i ↦
      (harc.1 i (by rw [htop]; exact WithTop.coe_lt_top i)).1
    obtain ⟨i, hi_mem⟩ := exists_Icc_mem_of_tendsto ht_mono ht_top hs
    exact ⟨i, hi_mem, hsafe_Icc i (by rw [htop]; exact WithTop.coe_lt_top i) s hi_mem⟩

/-- Global-differentiability specialization of `eventTriggeredImpulsiveSafety` when
`Differentiable ℝ h`. -/
theorem eventTriggeredImpulsiveSafety_of_differentiable
    {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {G : E → U → E} {K : E → U} {h : E → ℝ} {dBar : ℝ} {α : ℝ → ℝ}
    (hhDiff : Differentiable ℝ h)
    {c B : ℝ} {L : NNReal} (hα : Dynamics.IsExtendedClassK α) (hc : 0 < c)
    (hsafeCtrl : IsSafeguardingController F G K h dBar α c)
    (hF_bdd : ∀ z ∈ Dynamics.safeSet h, ‖F z‖ ≤ B)
    (hΞ_lip : LipschitzOnWith L (greedyTriggerFn F h dBar α) (Dynamics.safeSet h))
    {d : ℝ → E} (hd : ∀ s : ℝ, ‖d s‖ ≤ dBar)
    {N : ℕ∞} {t : ℕ → ℝ} {x : ℕ → ℝ → E}
    (htraj : IsGreedyImpulsiveTrajectory F G K h dBar α d N t x)
    (hx0_safe : x 0 (t 0) ∈ Dynamics.safeSet h)
    (hx0_buf : c ≤ greedyTriggerFn F h dBar α (x 0 (t 0))) :
    (∃ τ > 0,
      (∀ i : ℕ, (i : ℕ∞) < N → τ ≤ t (i + 1) - t i) ∧
      (N = ⊤ → Tendsto t atTop atTop ∧
        ∀ s ≥ t 0, ∃ i : ℕ, s ∈ Icc (t i) (t (i + 1)) ∧ x i s ∈ Dynamics.safeSet h)) ∧
    (∀ i : ℕ, (i : ℕ∞) < N → ∀ s ∈ Icc (t i) (t (i + 1)), x i s ∈ Dynamics.safeSet h) ∧
    (∀ n : ℕ, N = n → ∀ s ≥ t n, x n s ∈ Dynamics.safeSet h) :=
  eventTriggeredImpulsiveSafety isOpen_univ (subset_univ _) (fun z _ ↦ hhDiff z) hα hc
    hsafeCtrl hF_bdd hΞ_lip hd htraj hx0_safe hx0_buf

/-- Event-triggered impulsive safety and post-jump MIET from an arbitrary pre-jump initial state
`x 0 (t 0) ∈ Dynamics.safeSet h`: establishes a uniform positive MIET `τ > 0` for all post-jump
intervals `1 ≤ i`, divergence `t i → ∞` when `N = ⊤`, and global forward invariance of
`Dynamics.safeSet h` across all intervals including `[t 0, t 1]`. -/
theorem eventTriggeredImpulsiveSafety_of_preJump
    {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {G : E → U → E} {K : E → U} {h : E → ℝ} {dBar : ℝ} {α : ℝ → ℝ}
    {V : Set E} (hV : IsOpen V) (hsub : closure (Dynamics.safeSet h) ⊆ V)
    (hhDiff : ∀ z ∈ V, DifferentiableAt ℝ h z)
    {c B : ℝ} {L : NNReal} (hα : Dynamics.IsExtendedClassK α) (hc : 0 < c)
    (hsafeCtrl : IsSafeguardingController F G K h dBar α c)
    (hF_bdd : ∀ z ∈ Dynamics.safeSet h, ‖F z‖ ≤ B)
    (hΞ_lip : LipschitzOnWith L (greedyTriggerFn F h dBar α) (Dynamics.safeSet h))
    {d : ℝ → E} (hd : ∀ s : ℝ, ‖d s‖ ≤ dBar)
    {N : ℕ∞} {t : ℕ → ℝ} {x : ℕ → ℝ → E}
    (htraj : IsGreedyImpulsiveTrajectory F G K h dBar α d N t x)
    (hx0_safe : x 0 (t 0) ∈ Dynamics.safeSet h) :
    (∃ τ > 0,
      (∀ i : ℕ, 1 ≤ i → (i : ℕ∞) < N → τ ≤ t (i + 1) - t i) ∧
      (N = ⊤ → Tendsto t atTop atTop ∧
        ∀ s ≥ t 0, ∃ i : ℕ, s ∈ Icc (t i) (t (i + 1)) ∧ x i s ∈ Dynamics.safeSet h)) ∧
    (∀ i : ℕ, (i : ℕ∞) < N → ∀ s ∈ Icc (t i) (t (i + 1)), x i s ∈ Dynamics.safeSet h) ∧
    (∀ n : ℕ, N = n → ∀ s ≥ t n, x n s ∈ Dynamics.safeSet h) := by
  have harc := htraj.1
  have htrig := htraj.2.1
  have htail := htraj.2.2
  rcases eq_or_ne N 0 with rfl | hN0
  · refine ⟨⟨1, zero_lt_one, fun i _ hi ↦ (not_lt_zero hi).elim,
      fun htop ↦ by simp at htop⟩,
      fun i hi ↦ (not_lt_zero hi).elim, fun n hn ↦ ?_⟩
    obtain rfl : n = 0 := Nat.cast_eq_zero.mp hn.symm
    have hn_arc := harc.2 0 rfl
    exact mem_safeSet_Ici_of_pos_greedyTriggerFn_open hV hsub hhDiff hα hn_arc.1 hx0_safe
      hn_arc.2 (fun s _ ↦ hd s) (htail 0 rfl)
  · have h0_lt : (0 : ℕ∞) < N := pos_iff_ne_zero.mpr hN0
    have h0_arc := harc.1 0 h0_lt
    have hsafe0 : ∀ s ∈ Icc (t 0) (t 1), x 0 s ∈ Dynamics.safeSet h :=
      mem_safeSet_of_pos_greedyTriggerFn_open hV hsub hhDiff hα h0_arc.2.1 hx0_safe
        h0_arc.2.2.1 (fun s _ ↦ hd s) (fun s hs ↦ (htrig 0 h0_lt).pos_of_mem_Ico hs)
    have hpre1_safe : x 0 (t 1) ∈ Dynamics.safeSet h := hsafe0 (t 1) (right_mem_Icc.mpr h0_arc.1)
    have hx1_safe : x 1 (t 1) ∈ Dynamics.safeSet h := by
      rw [h0_arc.2.2.2]
      exact hsafeCtrl.jump_safe hpre1_safe
    have hx1_buf : c ≤ greedyTriggerFn F h dBar α (x 1 (t 1)) := by
      rw [h0_arc.2.2.2]
      exact hsafeCtrl.jump_buffered hpre1_safe
    have hinv_tail : ∀ k : ℕ, ((k + 1 : ℕ) : ℕ∞) ≤ N →
        x (k + 1) (t (k + 1)) ∈ Dynamics.safeSet h ∧
          c ≤ greedyTriggerFn F h dBar α (x (k + 1) (t (k + 1))) := by
      intro k
      induction k with
      | zero =>
        intro _
        exact ⟨hx1_safe, hx1_buf⟩
      | succ m ih =>
        intro hm_succ
        have hm_lt : ((m + 1 : ℕ) : ℕ∞) < N :=
          lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self (m + 1))) hm_succ
        obtain ⟨hxm_safe, _⟩ := ih hm_lt.le
        have hm_arc := harc.1 (m + 1) hm_lt
        have hm_safe_Icc : ∀ s ∈ Icc (t (m + 1)) (t (m + 2)), x (m + 1) s ∈ Dynamics.safeSet h :=
          mem_safeSet_of_pos_greedyTriggerFn_open hV hsub hhDiff hα hm_arc.2.1
            hxm_safe hm_arc.2.2.1 (fun s _ ↦ hd s)
            (fun s hs ↦ (htrig (m + 1) hm_lt).pos_of_mem_Ico hs)
        have hpre_safe : x (m + 1) (t (m + 2)) ∈ Dynamics.safeSet h :=
          hm_safe_Icc (t (m + 2)) (right_mem_Icc.mpr hm_arc.1)
        rw [hm_arc.2.2.2]
        exact ⟨hsafeCtrl.jump_safe hpre_safe, hsafeCtrl.jump_buffered hpre_safe⟩
    have hsafe_Icc : ∀ i : ℕ, (i : ℕ∞) < N → ∀ s ∈ Icc (t i) (t (i + 1)),
        x i s ∈ Dynamics.safeSet h := by
      intro i hi
      cases i with
      | zero => exact hsafe0
      | succ k =>
        have hk_arc := harc.1 (k + 1) hi
        exact mem_safeSet_of_pos_greedyTriggerFn_open hV hsub hhDiff hα hk_arc.2.1
          (hinv_tail k hi.le).1 hk_arc.2.2.1 (fun s _ ↦ hd s)
          (fun s hs ↦ (htrig (k + 1) hi).pos_of_mem_Ico hs)
    have hsafe_ray : ∀ n : ℕ, N = n → ∀ s ≥ t n, x n s ∈ Dynamics.safeSet h := by
      intro n hn
      cases n with
      | zero => exact absurd hn hN0
      | succ k =>
        subst hn
        have hk_arc := harc.2 (k + 1) rfl
        exact mem_safeSet_Ici_of_pos_greedyTriggerFn_open hV hsub hhDiff hα hk_arc.1
          (hinv_tail k le_rfl).1 hk_arc.2 (fun s _ ↦ hd s) (htail (k + 1) rfl)
    let τ : ℝ := if (L : ℝ) * (B + dBar) = 0 then 1 else c / ((L : ℝ) * (B + dBar))
    have hτ_pos : 0 < τ := by
      dsimp [τ]
      split_ifs with h0
      · exact zero_lt_one
      · have hB : 0 ≤ B := (norm_nonneg (F (x 1 (t 1)))).trans (hF_bdd _ hx1_safe)
        have hdBar : 0 ≤ dBar := (norm_nonneg (d 0)).trans (hd 0)
        exact div_pos hc
          (lt_of_le_of_ne (mul_nonneg L.coe_nonneg (add_nonneg hB hdBar)) (Ne.symm h0))
    refine ⟨⟨τ, hτ_pos, ?_, ?_⟩, hsafe_Icc, hsafe_ray⟩
    · intro i hi1 hiN
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi1
      have hk_arc := harc.1 (k + 1) hiN
      have hsub_ge := sub_ge_of_greedyTriggerFn_le_zero hk_arc.1 hc hk_arc.2.1 hk_arc.2.2.1
        (fun s _ ↦ hd s) (hsafe_Icc (k + 1) hiN) (hinv_tail k hiN.le).2
        (htrig (k + 1) hiN).nonpos hF_bdd hΞ_lip
      dsimp [τ]
      split_ifs with h0
      · exact absurd h0 hsub_ge.1.ne'
      · exact hsub_ge.2
    · intro htop
      have hstep : ∀ k : ℕ, τ ≤ t (k + 2) - t (k + 1) := by
        intro k
        have hk : ((k + 1 : ℕ) : ℕ∞) < N := by rw [htop]; exact WithTop.coe_lt_top (k + 1)
        have hk_arc := harc.1 (k + 1) hk
        have hsub_ge := sub_ge_of_greedyTriggerFn_le_zero hk_arc.1 hc hk_arc.2.1 hk_arc.2.2.1
          (fun s _ ↦ hd s) (hsafe_Icc (k + 1) hk) (hinv_tail k hk.le).2
          (htrig (k + 1) hk).nonpos hF_bdd hΞ_lip
        dsimp [τ]
        split_ifs with h0
        · exact absurd h0 hsub_ge.1.ne'
        · exact hsub_ge.2
      have ht'_top : Tendsto (fun k : ℕ ↦ t (k + 1)) atTop atTop :=
        tendsto_atTop_of_step_ge hτ_pos hstep
      have ht_top : Tendsto t atTop atTop := (tendsto_add_atTop_iff_nat 1).mp ht'_top
      refine ⟨ht_top, fun s hs ↦ ?_⟩
      have ht_mono : ∀ i : ℕ, t i ≤ t (i + 1) := fun i ↦
        (harc.1 i (by rw [htop]; exact WithTop.coe_lt_top i)).1
      obtain ⟨i, hi_mem⟩ := exists_Icc_mem_of_tendsto ht_mono ht_top hs
      exact ⟨i, hi_mem, hsafe_Icc i (by rw [htop]; exact WithTop.coe_lt_top i) s hi_mem⟩

/-- Variant of `eventTriggeredImpulsiveSafety` on a convex safe set when `greedyTriggerFn`
is continuously differentiable on an open neighborhood `V` with derivative norm bounded by `L` on
`Dynamics.safeSet h`. -/
theorem eventTriggeredImpulsiveSafety_of_contDiffOn
    {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {G : E → U → E} {K : E → U} {h : E → ℝ} {dBar : ℝ} {α : ℝ → ℝ}
    {V : Set E} (hV : IsOpen V) (hsub : closure (Dynamics.safeSet h) ⊆ V)
    (hconv : Convex ℝ (Dynamics.safeSet h))
    (hhDiff : ∀ z ∈ V, DifferentiableAt ℝ h z)
    (hΞDiff : ∀ z ∈ V, DifferentiableAt ℝ (greedyTriggerFn F h dBar α) z)
    {c B : ℝ} {L : NNReal} (hα : Dynamics.IsExtendedClassK α) (hc : 0 < c)
    (hsafeCtrl : IsSafeguardingController F G K h dBar α c)
    (hF_bdd : ∀ z ∈ Dynamics.safeSet h, ‖F z‖ ≤ B)
    (hΞ_deriv : ∀ z ∈ Dynamics.safeSet h,
      ‖fderiv ℝ (greedyTriggerFn F h dBar α) z‖₊ ≤ L)
    {d : ℝ → E} (hd : ∀ s : ℝ, ‖d s‖ ≤ dBar)
    {N : ℕ∞} {t : ℕ → ℝ} {x : ℕ → ℝ → E}
    (htraj : IsGreedyImpulsiveTrajectory F G K h dBar α d N t x)
    (hx0_safe : x 0 (t 0) ∈ Dynamics.safeSet h)
    (hx0_buf : c ≤ greedyTriggerFn F h dBar α (x 0 (t 0))) :
    (∃ τ > 0,
      (∀ i : ℕ, (i : ℕ∞) < N → τ ≤ t (i + 1) - t i) ∧
      (N = ⊤ → Tendsto t atTop atTop ∧
        ∀ s ≥ t 0, ∃ i : ℕ, s ∈ Icc (t i) (t (i + 1)) ∧ x i s ∈ Dynamics.safeSet h)) ∧
    (∀ i : ℕ, (i : ℕ∞) < N → ∀ s ∈ Icc (t i) (t (i + 1)), x i s ∈ Dynamics.safeSet h) ∧
    (∀ n : ℕ, N = n → ∀ s ≥ t n, x n s ∈ Dynamics.safeSet h) := by
  have hΞ_lip : LipschitzOnWith L (greedyTriggerFn F h dBar α) (Dynamics.safeSet h) :=
    hconv.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (fun z hz ↦ (hΞDiff z (hsub (subset_closure hz))).hasFDerivAt.hasFDerivWithinAt)
      hΞ_deriv
  exact eventTriggeredImpulsiveSafety hV hsub hhDiff hα hc hsafeCtrl hF_bdd hΞ_lip hd htraj
    hx0_safe hx0_buf

end ImpulsiveMiet

/-! ### Concrete Non-Vacuity Witness for Proposition 1 (`dBar > 0`, `N = ⊤`) -/

section Proposition1Witness

private lemma greedyWitness_vec_norm :
    ‖(WithLp.toLp 2 ![-1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  have hsq : ‖(WithLp.toLp 2 ![-1, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    norm_num
  nlinarith [norm_nonneg (WithLp.toLp 2 ![-1, 0] : EuclideanSpace ℝ (Fin 2))]

private lemma greedyWitness_dist_norm :
    ‖(WithLp.toLp 2 ![-1 / 2, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 / 2 := by
  have hsq : ‖(WithLp.toLp 2 ![-1 / 2, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 / 4 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    norm_num
  nlinarith [norm_nonneg (WithLp.toLp 2 ![-1 / 2, 0] : EuclideanSpace ℝ (Fin 2))]

/-- Concrete non-vacuity and sharpness witness for Proposition 1 (`eventTriggeredImpulsiveSafety`)
on `EuclideanSpace ℝ (Fin 2)` with nonzero disturbance bound `dBar = 1 / 2`, `B = 1`, `L = 1`,
`c = 1`, and infinitely many jumps (`N = ⊤`): every inter-event step achieves the exact sharp MIET
`t (i + 1) - t i = 2 / 3 = c / (L * (B + dBar))`, `t i → ∞`, and all active arcs remain in
`Dynamics.safeSet h`. -/
theorem greedyImpulsive_nonvacuity_witness :
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ WithLp.toLp 2 ![-1, 0]
    let G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ u ↦ u
    let K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ WithLp.toLp 2 ![3 / 2, 0]
    let h : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 1 + x 0
    let α : ℝ → ℝ := fun r ↦ r
    let d : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![-1 / 2, 0]
    let t : ℕ → ℝ := fun i ↦ (2 / 3 : ℝ) * (i : ℝ)
    let x : ℕ → ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun i s ↦ WithLp.toLp 2 ![3 / 2 - (3 / 2) * (s - t i), 0]
    Dynamics.IsExtendedClassK α ∧
      IsSafeguardingController F G K h (1 / 2) α 1 ∧
      IsGreedyImpulsiveTrajectory F G K h (1 / 2) α d ⊤ t x ∧
      (∀ i : ℕ, t (i + 1) - t i = 2 / 3) ∧
      Tendsto t atTop atTop ∧
      (∀ i : ℕ, ∀ s ∈ Icc (t i) (t (i + 1)), x i s ∈ Dynamics.safeSet h) := by
  intro F G K h α d t x
  have hhFDeriv : ∀ z : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt h (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) z :=
    fun z ↦ (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.const_add (1 : ℝ)
  have hlie : ∀ z : EuclideanSpace ℝ (Fin 2), Dynamics.lieDeriv F h z = -1 := by
    intro z
    rw [Dynamics.lieDeriv_def, (hhFDeriv z).fderiv]
    simp [F]
  have hop : ∀ z : EuclideanSpace ℝ (Fin 2), ‖fderiv ℝ h z‖ = 1 := by
    intro z
    rw [(hhFDeriv z).fderiv]
    refine ContinuousLinearMap.opNorm_eq_of_bounds zero_le_one (fun δ ↦ ?_) (fun N _ hN ↦ ?_)
    · simpa using (PiLp.norm_apply_le (p := 2) δ 0).trans_eq (by ring)
    · have hspec := hN (WithLp.toLp 2 ![-1, 0])
      rw [greedyWitness_vec_norm, mul_one] at hspec
      simpa using hspec
  have hΞ : ∀ z : EuclideanSpace ℝ (Fin 2), greedyTriggerFn F h (1 / 2) α z = z 0 - 1 / 2 := by
    intro z
    rw [greedyTriggerFn_apply, hlie z, hop z]
    dsimp only [α, h]
    ring
  have hα : Dynamics.IsExtendedClassK α := ⟨rfl, strictMono_id⟩
  have hsafeCtrl : IsSafeguardingController F G K h (1 / 2) α 1 := by
    rw [isSafeguardingController_iff]
    refine ⟨fun _ _ ↦ ?_, fun _ _ ↦ ?_⟩
    · dsimp [G, K, h]; norm_num
    · rw [hΞ]; dsimp [G, K]; norm_num
  have hstep : ∀ i : ℕ, t (i + 1) - t i = 2 / 3 := fun i ↦ by
    dsimp [t]; push_cast; ring
  have hx_deriv : ∀ i s, HasDerivAt (x i) (F (x i s) + d s) s := by
    intro i s
    have hcomp : HasDerivAt (fun τ : ℝ ↦ (3 / 2 - (3 / 2) * (τ - t i)) •
        (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)))
        ((-3 / 2 : ℝ) • WithLp.toLp 2 ![1, 0]) s := by
      have hs : HasDerivAt (fun τ : ℝ ↦ 3 / 2 - (3 / 2) * (τ - t i)) (-(3 / 2)) s := by
        have h1 : HasDerivAt (fun τ : ℝ ↦ (3 / 2 : ℝ) * (τ - t i)) (3 / 2) s := by
          simpa using ((hasDerivAt_id s).sub_const (t i)).const_mul (3 / 2 : ℝ)
        simpa using h1.const_sub (3 / 2 : ℝ)
      exact (hs.congr_deriv (by norm_num)).smul_const _
    have hfun : (fun τ : ℝ ↦ (3 / 2 - (3 / 2) * (τ - t i)) •
        (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))) = x i := by
      ext τ j
      fin_cases j <;> simp [x]
    rw [hfun] at hcomp
    refine hcomp.congr_deriv ?_
    ext j
    fin_cases j
    · simp [F, d]; norm_num
    · simp [F, d]
  have htraj : IsGreedyImpulsiveTrajectory F G K h (1 / 2) α d ⊤ t x := by
    rw [isGreedyImpulsiveTrajectory_iff]
    refine ⟨⟨fun i _ ↦ ?_, fun n hn ↦ by simp at hn⟩, fun i _ ↦ ?_, fun n hn ↦ by simp at hn⟩
    · refine ⟨by linarith [hstep i],
        Continuous.continuousOn (continuous_iff_continuousAt.mpr fun s ↦
          (hx_deriv i s).continuousAt),
        fun s _ ↦ hx_deriv i s, ?_⟩
      simp [x, G, K]
    · refine ⟨⟨by linarith [hstep i], ?_⟩, fun s ⟨_, hsle⟩ ↦ ?_⟩
      · rw [hΞ]
        have hx0 : x i (t (i + 1)) 0 = 3 / 2 - (3 / 2) * (t (i + 1) - t i) := by simp [x]
        rw [hx0, hstep i]
        norm_num
      · rw [hΞ] at hsle
        have hx0 : x i s 0 = 3 / 2 - (3 / 2) * (s - t i) := by simp [x]
        rw [hx0] at hsle
        linarith [hstep i]
  have hF_bdd : ∀ z ∈ Dynamics.safeSet h, ‖F z‖ ≤ 1 := fun z _ ↦ by
    rw [show F z = WithLp.toLp 2 ![-1, 0] from rfl, greedyWitness_vec_norm]
  have hΞ_lip : LipschitzOnWith 1 (greedyTriggerFn F h (1 / 2) α) (Dynamics.safeSet h) := by
    refine lipschitzOnWith_iff_norm_sub_le.mpr fun z₁ _ z₂ _ ↦ ?_
    rw [hΞ, hΞ, NNReal.coe_one, one_mul, Real.norm_eq_abs]
    have hsub : (z₁ 0 - 1 / 2) - (z₂ 0 - 1 / 2) = (z₁ - z₂) 0 := by simp
    rw [hsub]
    simpa [EuclideanSpace.proj] using PiLp.norm_apply_le (p := 2) (z₁ - z₂) 0
  have hx0_safe : x 0 (t 0) ∈ Dynamics.safeSet h := by
    rw [Dynamics.mem_safeSet_iff]; simp [h, x]; norm_num
  have hx0_buf : 1 ≤ greedyTriggerFn F h (1 / 2) α (x 0 (t 0)) := by
    rw [hΞ]; simp [x]; norm_num
  obtain ⟨⟨_, _, _, htop⟩, hsafe, _⟩ := eventTriggeredImpulsiveSafety (V := Set.univ) isOpen_univ
    (subset_univ _) (fun z _ ↦ (hhFDeriv z).differentiableAt) hα zero_lt_one hsafeCtrl hF_bdd
    hΞ_lip (fun s ↦ by rw [show d s = WithLp.toLp 2 ![-1 / 2, 0] from rfl, greedyWitness_dist_norm])
    htraj hx0_safe hx0_buf
  exact ⟨hα, hsafeCtrl, htraj, hstep, (htop rfl).1,
    fun i s hs ↦ hsafe i (WithTop.coe_lt_top i) s hs⟩

end Proposition1Witness

end Papers.arxiv_2304_08684
