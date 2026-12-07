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

public import Papers.arxiv_2304_08684.SafetyManeuvers

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Basic.Real.Basic

/-!
# Event-Triggered Intermittent Safety Filters

Formalization of Section 5 ("Event-Triggered Intermittent Safety Filter", Eqs. (14)–(16) at
`main.tex:481-499`, Assumption 5 at `main.tex:502-509`, and Theorem 6 at `main.tex:513-525`) of:
Pio Ong and Aaron D. Ames, *"Intermittent Safety Filters for Event-Triggered Safety Maneuvers with
Application to Satellite Orbit Transfers"*, `arXiv:2304.08684v1` (2023).

## Main declarations

* **Filter-on and filter-off event-trigger functionals (Eq. (14) at `main.tex:481-486`,
  Eq. (15) at `main.tex:489-494`)**:
  `Papers.arxiv_2304_08684.filterOnTriggerFn`,
  `Papers.arxiv_2304_08684.filterOnTriggerFn_def`,
  `Papers.arxiv_2304_08684.filterOnTriggerFn_apply`,
  `Papers.arxiv_2304_08684.filterOnTriggerFn_eq_greedyTriggerFn`,
  `Papers.arxiv_2304_08684.literalFilterOffTriggerFn`,
  `Papers.arxiv_2304_08684.literalFilterOffTriggerFn_def`,
  `Papers.arxiv_2304_08684.literalFilterOffTriggerFn_apply`,
  `Papers.arxiv_2304_08684.filterOffTriggerFn`,
  `Papers.arxiv_2304_08684.filterOffTriggerFn_def`,
  `Papers.arxiv_2304_08684.filterOffTriggerFn_apply`,
  `Papers.arxiv_2304_08684.filterOffTriggerFn_nonpos_iff`.
* **Safety-promoting QP filter and Nominal Safety assumption (Eq. (16) at `main.tex:496-499`,
  Assumption 5 at `main.tex:502-509`)**:
  `Papers.arxiv_2304_08684.IsSafetyPromotingControl`,
  `Papers.arxiv_2304_08684.isSafetyPromotingControl_def`,
  `Papers.arxiv_2304_08684.isSafetyPromotingControl_iff`,
  `Papers.arxiv_2304_08684.IsSafetyPromotingMinimizer`,
  `Papers.arxiv_2304_08684.isSafetyPromotingMinimizer_def`,
  `Papers.arxiv_2304_08684.isSafetyPromotingMinimizer_iff`,
  `Papers.arxiv_2304_08684.IsSafetyPromotingMinimizer.isSafetyPromotingControl`,
  `Papers.arxiv_2304_08684.safetyPromotingFilter`,
  `Papers.arxiv_2304_08684.safetyPromotingFilter_def`,
  `Papers.arxiv_2304_08684.safetyPromotingFilter_buffered`,
  `Papers.arxiv_2304_08684.safetyPromotingFilter_minimizer`,
  `Papers.arxiv_2304_08684.eq_safetyPromotingFilter_of_minimizer`,
  `Papers.arxiv_2304_08684.NominalSafetyAssumption`,
  `Papers.arxiv_2304_08684.nominalSafetyAssumption_def`,
  `Papers.arxiv_2304_08684.nominalSafetyAssumption_iff`.
* **Intermittent event-triggered trajectories and Theorem 6 (`main.tex:513-525`)**:
  `Papers.arxiv_2304_08684.IsEventTriggeredIntermittentTrajectory`,
  `Papers.arxiv_2304_08684.IsLiteralEventTriggeredIntermittentTrajectory`,
  `Papers.arxiv_2304_08684.exists_filterOffTrigger_of_bufferedFilter`,
  `Papers.arxiv_2304_08684.exists_filterOffTrigger_of_lipschitz`,
  `Papers.arxiv_2304_08684.intermittentSafetyFilter_miet_and_safety`,
  `Papers.arxiv_2304_08684.intermittentSafetyFilter_of_minimizer`.

## Formalization Notes

* **`arXiv:2304.08684v1` Section 5, Eq. (15) (specifically Eq. (15b), `main.tex:487-494`)**:
  The printed off-trigger function `Ξ_off(x) = Ξ_on(x) - c` with `t_i^off = min {t ≥ t_i^on |
  Ξ_off(x(t)) ≤ 0}` triggers whenever `Ξ_on(x(t)) ≤ c` rather than `Ξ_on(x(t)) ≥ c`.
  Consequently: (1) starting from a safe state with `Ξ_on(x(t_0^on)) > c`, the safety-promoting
  controller drives `h` and `Ξ_on` upward so `Ξ_off(x(t)) > 0` for all `t ≥ t_0^on`, and
  `t_0^off` fails to exist; (2) at any on-trigger time `t_i^on` (`i ≥ 1`) where
  `Ξ_on(x(t_i^on)) ≤ 0 < c`, the literal off-trigger fires immediately with `t_i^off = t_i^on` and
  `Ξ_on(x(t_i^off)) ≤ 0 < c`, causing Zeno accumulation `t_{i+1}^on = t_i^off = 1` and zero
  off-period MIET. Formal counterexamples and the sign-repaired periodic witness are given in
  `IntermittentFilterCounterexamples.lean`
  (`Papers.arxiv_2304_08684.literalFilterOffTrigger_nonexistence_counterexample`,
  `Papers.arxiv_2304_08684.literalFilterOffTrigger_counterexample`, and
  `Papers.arxiv_2304_08684.repairedFilterOffTrigger_witness`). Sign-repaired trigger
  `filterOffTriggerFn` (`c - Ξ_on(x)`) and Theorem 6 proofs:
  `exists_filterOffTrigger_of_bufferedFilter`, `exists_filterOffTrigger_of_lipschitz`,
  `intermittentSafetyFilter_miet_and_safety`, `intermittentSafetyFilter_of_minimizer`.
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_2304_08684

/-! ### Intermittent Filter Trigger Functionals and Safety-Promoting QP Filter -/

section FilterTriggerAndQpDefs

/-- Filter-on trigger functional (Eq. (14), `main.tex:481-486`):
`Ξ_on(x) = lieDeriv (fun y ↦ f y (kNom x)) h x - ‖fderiv ℝ h x‖ * dBar + α (h x)`. -/
@[expose] noncomputable def filterOnTriggerFn {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → U → E) (kNom : E → U) (h : E → ℝ) (dBar : ℝ) (α : ℝ → ℝ) (x : E) : ℝ :=
  Dynamics.cbfCondition f h dBar α x (kNom x)

/-- Definitional unfolding of `filterOnTriggerFn`. -/
theorem filterOnTriggerFn_def {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → U → E) (kNom : E → U) (h : E → ℝ) (dBar : ℝ) (α : ℝ → ℝ) :
    filterOnTriggerFn f kNom h dBar α =
      fun x ↦ Dynamics.cbfCondition f h dBar α x (kNom x) := rfl

/-- Pointwise evaluation of `filterOnTriggerFn`. -/
@[simp, grind =]
theorem filterOnTriggerFn_apply {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → U → E) (kNom : E → U) (h : E → ℝ) (dBar : ℝ) (α : ℝ → ℝ) (x : E) :
    filterOnTriggerFn f kNom h dBar α x =
      Dynamics.lieDeriv (fun y ↦ f y (kNom x)) h x - ‖fderiv ℝ h x‖ * dBar + α (h x) := rfl

/-- Bridge identifying `filterOnTriggerFn f kNom` with `greedyTriggerFn` of the closed-loop
nominal vector field `fun y ↦ f y (kNom y)`. -/
theorem filterOnTriggerFn_eq_greedyTriggerFn
    {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → U → E) (kNom : E → U) (h : E → ℝ) (dBar : ℝ) (α : ℝ → ℝ) (x : E) :
    filterOnTriggerFn f kNom h dBar α x =
      greedyTriggerFn (fun y ↦ f y (kNom y)) h dBar α x := rfl

/-- Literal filter-off trigger functional printed in `arXiv:2304.08684v1`
Eq. (15b) (`main.tex:492`): `Ξ_on(x) - c` (see `literalFilterOffTrigger_counterexample`). -/
@[expose] noncomputable def literalFilterOffTriggerFn
    {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → U → E) (kNom : E → U) (h : E → ℝ) (dBar : ℝ) (α : ℝ → ℝ)
    (c : ℝ) (x : E) : ℝ :=
  filterOnTriggerFn f kNom h dBar α x - c

/-- Definitional unfolding of `literalFilterOffTriggerFn`. -/
theorem literalFilterOffTriggerFn_def
    {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → U → E) (kNom : E → U) (h : E → ℝ) (dBar : ℝ) (α : ℝ → ℝ) (c : ℝ) :
    literalFilterOffTriggerFn f kNom h dBar α c =
      fun x ↦ filterOnTriggerFn f kNom h dBar α x - c := rfl

/-- Pointwise evaluation of `literalFilterOffTriggerFn`. -/
@[simp, grind =]
theorem literalFilterOffTriggerFn_apply
    {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → U → E) (kNom : E → U) (h : E → ℝ) (dBar : ℝ) (α : ℝ → ℝ)
    (c : ℝ) (x : E) :
    literalFilterOffTriggerFn f kNom h dBar α c x =
      filterOnTriggerFn f kNom h dBar α x - c := rfl

/-- Sign-repaired filter-off trigger functional `c - Ξ_on(x)` so that `Ξ_off(x) ≤ 0` iff
`c ≤ Ξ_on(x)`. -/
@[expose] noncomputable def filterOffTriggerFn
    {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → U → E) (kNom : E → U) (h : E → ℝ) (dBar : ℝ) (α : ℝ → ℝ)
    (c : ℝ) (x : E) : ℝ :=
  c - filterOnTriggerFn f kNom h dBar α x

/-- Definitional unfolding of `filterOffTriggerFn`. -/
theorem filterOffTriggerFn_def
    {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → U → E) (kNom : E → U) (h : E → ℝ) (dBar : ℝ) (α : ℝ → ℝ) (c : ℝ) :
    filterOffTriggerFn f kNom h dBar α c =
      fun x ↦ c - filterOnTriggerFn f kNom h dBar α x := rfl

/-- Pointwise evaluation of `filterOffTriggerFn`. -/
@[simp, grind =]
theorem filterOffTriggerFn_apply
    {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → U → E) (kNom : E → U) (h : E → ℝ) (dBar : ℝ) (α : ℝ → ℝ)
    (c : ℝ) (x : E) :
    filterOffTriggerFn f kNom h dBar α c x =
      c - filterOnTriggerFn f kNom h dBar α x := rfl

/-- Equivalence `filterOffTriggerFn f kNom h dBar α c x ≤ 0 ↔
c ≤ filterOnTriggerFn f kNom h dBar α x`. -/
theorem filterOffTriggerFn_nonpos_iff
    {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → U → E) (kNom : E → U) (h : E → ℝ) (dBar : ℝ) (α : ℝ → ℝ)
    (c : ℝ) (x : E) :
    filterOffTriggerFn f kNom h dBar α c x ≤ 0 ↔
      c ≤ filterOnTriggerFn f kNom h dBar α x := by
  rw [filterOffTriggerFn_apply, sub_nonpos]

/-- Feedback controller `k` satisfying the buffered safety-promoting constraint
`b ≤ lieDeriv (fun y ↦ f y (k x)) h x - ‖fderiv ℝ h x‖ * dBar` on `S`
(Eq. (16), `main.tex:496-499`). -/
@[expose] def IsSafetyPromotingControl {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → U → E) (h : E → ℝ) (dBar b : ℝ) (S : Set E) (k : E → U) : Prop :=
  ∀ x ∈ S, b ≤ Dynamics.lieDeriv (fun y ↦ f y (k x)) h x - ‖fderiv ℝ h x‖ * dBar

/-- Definitional unfolding of `IsSafetyPromotingControl`. -/
theorem isSafetyPromotingControl_def {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → U → E) (h : E → ℝ) (dBar b : ℝ) (S : Set E) (k : E → U) :
    IsSafetyPromotingControl f h dBar b S k =
      (∀ x ∈ S, b ≤ Dynamics.lieDeriv (fun y ↦ f y (k x)) h x - ‖fderiv ℝ h x‖ * dBar) := rfl

/-- Characterization of `IsSafetyPromotingControl`. -/
@[simp, grind =]
theorem isSafetyPromotingControl_iff {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → U → E) (h : E → ℝ) (dBar b : ℝ) (S : Set E) (k : E → U) :
    IsSafetyPromotingControl f h dBar b S k ↔
      ∀ x ∈ S, b ≤ Dynamics.lieDeriv (fun y ↦ f y (k x)) h x - ‖fderiv ℝ h x‖ * dBar := Iff.rfl

/-- A control input `uStar : U` is a minimum-norm safety-promoting QP filter minimizer
(Eq. (16), `main.tex:496-499`) at state `x : E` if it satisfies the buffered Lie-derivative
constraint `b ≤ lieDeriv (fun y ↦ f y uStar) h x - ‖fderiv ℝ h x‖ * dBar` and minimizes
`‖u - kNom x‖ ^ 2` among all feasible controls `u`. -/
@[expose] def IsSafetyPromotingMinimizer {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup U] (f : E → U → E) (h : E → ℝ) (dBar b : ℝ)
    (kNom : E → U) (x : E) (uStar : U) : Prop :=
  (b ≤ Dynamics.lieDeriv (fun y ↦ f y uStar) h x - ‖fderiv ℝ h x‖ * dBar) ∧
    ∀ u : U,
      b ≤ Dynamics.lieDeriv (fun y ↦ f y u) h x - ‖fderiv ℝ h x‖ * dBar →
      ‖uStar - kNom x‖ ^ 2 ≤ ‖u - kNom x‖ ^ 2

/-- Definitional unfolding of `IsSafetyPromotingMinimizer`. -/
theorem isSafetyPromotingMinimizer_def {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup U] (f : E → U → E) (h : E → ℝ) (dBar b : ℝ)
    (kNom : E → U) (x : E) (uStar : U) :
    IsSafetyPromotingMinimizer f h dBar b kNom x uStar =
      ((b ≤ Dynamics.lieDeriv (fun y ↦ f y uStar) h x - ‖fderiv ℝ h x‖ * dBar) ∧
        ∀ u : U,
          b ≤ Dynamics.lieDeriv (fun y ↦ f y u) h x - ‖fderiv ℝ h x‖ * dBar →
          ‖uStar - kNom x‖ ^ 2 ≤ ‖u - kNom x‖ ^ 2) := rfl

/-- Characterization of `IsSafetyPromotingMinimizer`. -/
@[simp, grind =]
theorem isSafetyPromotingMinimizer_iff {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup U] (f : E → U → E) (h : E → ℝ) (dBar b : ℝ)
    (kNom : E → U) (x : E) (uStar : U) :
    IsSafetyPromotingMinimizer f h dBar b kNom x uStar ↔
      (b ≤ Dynamics.lieDeriv (fun y ↦ f y uStar) h x - ‖fderiv ℝ h x‖ * dBar) ∧
        ∀ u : U,
          b ≤ Dynamics.lieDeriv (fun y ↦ f y u) h x - ‖fderiv ℝ h x‖ * dBar →
          ‖uStar - kNom x‖ ^ 2 ≤ ‖u - kNom x‖ ^ 2 := Iff.rfl

/-- Any feedback law `k` solving Eq. (16) (`main.tex:496-499`) pointwise on `S` satisfies
`IsSafetyPromotingControl f h dBar b S k`. -/
theorem IsSafetyPromotingMinimizer.isSafetyPromotingControl
    {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [SeminormedAddCommGroup U]
    {f : E → U → E} {h : E → ℝ} {dBar b : ℝ} {kNom k : E → U} {S : Set E}
    (hk : ∀ x ∈ S, IsSafetyPromotingMinimizer f h dBar b kNom x (k x)) :
    IsSafetyPromotingControl f h dBar b S k :=
  fun x hx ↦ (hk x hx).1

/-- Closed-form minimum-norm Euclidean QP safety-promoting filter (Eq. (16) (`main.tex:496-499`)):
minimizes `‖u - kNom x‖ ^ 2` subject to `b ≤ lieDeriv (fun y ↦ f₀ y + g y u) h x -
‖fderiv ℝ h x‖ * dBar`. -/
@[expose] noncomputable def safetyPromotingFilter {n m : ℕ}
    (f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (dBar b : ℝ)
    (kNom : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  Dynamics.affineSafetyFilter f₀ g h dBar (fun _ ↦ -b) kNom x

/-- Definitional unfolding of `safetyPromotingFilter`. -/
theorem safetyPromotingFilter_def {n m : ℕ}
    (f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (dBar b : ℝ)
    (kNom : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    safetyPromotingFilter f₀ g h dBar b kNom x =
      Dynamics.affineSafetyFilter f₀ g h dBar (fun _ ↦ -b) kNom x := rfl

/-- Feasibility of `safetyPromotingFilter` for the buffered Lie-derivative constraint
`b ≤ lieDeriv (fun y ↦ f₀ y + g y u) h x - ‖fderiv ℝ h x‖ * dBar`. -/
theorem safetyPromotingFilter_buffered {n m : ℕ}
    (f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (dBar b : ℝ)
    (kNom : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n))
    (hfeas : b ≤ Dynamics.lieDeriv (fun y ↦ f₀ y + g y (kNom x)) h x - ‖fderiv ℝ h x‖ * dBar ∨
      (fderiv ℝ h x).comp (g x) ≠ 0) :
    b ≤ Dynamics.lieDeriv (fun y ↦ f₀ y + g y (safetyPromotingFilter f₀ g h dBar b kNom x)) h x -
      ‖fderiv ℝ h x‖ * dBar := by
  have hfeas' :
      0 ≤ Dynamics.cbfCondition (fun y v ↦ f₀ y + g y v) h dBar (fun _ ↦ -b) x (kNom x) ∨
        (fderiv ℝ h x).comp (g x) ≠ 0 := by
    rcases hfeas with hb | hne
    · left
      rw [Dynamics.cbfCondition_apply]
      linarith
    · exact Or.inr hne
  have hres := Dynamics.cbfCondition_affineSafetyFilter f₀ g h dBar (fun _ ↦ -b) kNom x hfeas'
  rw [Dynamics.cbfCondition_apply] at hres
  rw [safetyPromotingFilter_def]
  linarith

/-- Minimum-norm QP optimality of `safetyPromotingFilter` for Eq. (16) (`main.tex:496-499`). -/
theorem safetyPromotingFilter_minimizer {n m : ℕ}
    (f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (dBar b : ℝ)
    (kNom : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n))
    (hfeas : b ≤ Dynamics.lieDeriv (fun y ↦ f₀ y + g y (kNom x)) h x - ‖fderiv ℝ h x‖ * dBar ∨
      (fderiv ℝ h x).comp (g x) ≠ 0) :
    IsSafetyPromotingMinimizer (fun y v ↦ f₀ y + g y v) h dBar b kNom x
      (safetyPromotingFilter f₀ g h dBar b kNom x) := by
  have hfeas' :
      0 ≤ Dynamics.cbfCondition (fun y v ↦ f₀ y + g y v) h dBar (fun _ ↦ -b) x (kNom x) ∨
        (fderiv ℝ h x).comp (g x) ≠ 0 := by
    rcases hfeas with hb | hne
    · left
      rw [Dynamics.cbfCondition_apply]
      linarith
    · exact Or.inr hne
  have hmin :=
    Dynamics.isSafetyFilterMinimizer_affineSafetyFilter f₀ g h dBar (fun _ ↦ -b) kNom x hfeas'
  refine ⟨safetyPromotingFilter_buffered f₀ g h dBar b kNom x hfeas, fun u hu ↦ ?_⟩
  refine hmin.2 u ?_
  rw [Dynamics.cbfCondition_apply]
  linarith

/-- Uniqueness of the control-affine safety-promoting QP minimizer for Eq. (16)
(`main.tex:496-499`). -/
theorem eq_safetyPromotingFilter_of_minimizer {n m : ℕ}
    {f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {dBar b : ℝ}
    {kNom : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin m)}
    (hu : IsSafetyPromotingMinimizer (fun y v ↦ f₀ y + g y v) h dBar b kNom x u) :
    u = safetyPromotingFilter f₀ g h dBar b kNom x := by
  rw [safetyPromotingFilter_def]
  refine Dynamics.eq_affineSafetyFilter_of_isSafetyFilterMinimizer ⟨?_, fun v hv ↦ ?_⟩
  · rw [Dynamics.cbfCondition_apply]
    linarith [hu.1]
  · refine hu.2 v ?_
    rw [Dynamics.cbfCondition_apply] at hv
    linarith

/-- Assumption 5 (Nominal Safety, `main.tex:502-509`): there exists `hBar > 0` such that
`c ≤ filterOnTriggerFn f kNom h dBar α x` for every `x ∈ Dynamics.safeSet h` with `hBar ≤ h x`. -/
@[expose] def NominalSafetyAssumption {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → U → E) (kNom : E → U) (h : E → ℝ) (dBar : ℝ) (α : ℝ → ℝ)
    (c hBar : ℝ) : Prop :=
  0 < hBar ∧
    ∀ x ∈ Dynamics.safeSet h, hBar ≤ h x → c ≤ filterOnTriggerFn f kNom h dBar α x

/-- Definitional unfolding of `NominalSafetyAssumption`. -/
theorem nominalSafetyAssumption_def {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → U → E) (kNom : E → U) (h : E → ℝ) (dBar : ℝ) (α : ℝ → ℝ)
    (c hBar : ℝ) :
    NominalSafetyAssumption f kNom h dBar α c hBar =
      (0 < hBar ∧
        ∀ x ∈ Dynamics.safeSet h, hBar ≤ h x →
          c ≤ filterOnTriggerFn f kNom h dBar α x) := rfl

/-- Characterization of `NominalSafetyAssumption` in explicit Lie-derivative inequality form
`-α (h x) + c ≤ lieDeriv (fun y ↦ f y (kNom x)) h x - ‖fderiv ℝ h x‖ * dBar`. -/
theorem nominalSafetyAssumption_iff {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → U → E) (kNom : E → U) (h : E → ℝ) (dBar : ℝ) (α : ℝ → ℝ)
    (c hBar : ℝ) :
    NominalSafetyAssumption f kNom h dBar α c hBar ↔
      0 < hBar ∧
        ∀ x ∈ Dynamics.safeSet h, hBar ≤ h x →
          -α (h x) + c ≤
            Dynamics.lieDeriv (fun y ↦ f y (kNom x)) h x - ‖fderiv ℝ h x‖ * dBar := by
  rw [nominalSafetyAssumption_def]
  refine and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ forall_congr' fun _ ↦ ?_
  rw [filterOnTriggerFn_apply]
  constructor <;> intro hle <;> linarith

end FilterTriggerAndQpDefs

/-! ### Event-Triggered Intermittent Trajectories and Theorem 6 -/

section IntermittentFilterTheorems

/-- Event-triggered intermittent safety-filtered trajectory (with sign-repaired off-trigger
`filterOffTriggerFn`): an `IsIntermittentTrajectory f k kNom d N tOn tOff x` whose filter-off times
`tOff i` are determined by `IsEventTrigger (filterOffTriggerFn f kNom h dBar α c) x
(tOn i) (tOff i)`, whose filter-on times `tOn (i + 1)` are determined by
`IsEventTrigger (filterOnTriggerFn f kNom h dBar α) x (tOff i) (tOn (i + 1))`, and whose
finite-switch terminal ray keeps `0 < filterOnTriggerFn f kNom h dBar α (x s)` for all
`s ≥ tOff n`. -/
@[expose] def IsEventTriggeredIntermittentTrajectory
    {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → U → E) (k kNom : E → U) (h : E → ℝ) (dBar : ℝ) (α : ℝ → ℝ)
    (c : ℝ) (d : ℝ → E) (N : ℕ∞) (tOn tOff : ℕ → ℝ) (x : ℝ → E) : Prop :=
  IsIntermittentTrajectory f k kNom d N tOn tOff x ∧
  (∀ i : ℕ, (i : ℕ∞) ≤ N →
    IsEventTrigger (filterOffTriggerFn f kNom h dBar α c) x (tOn i) (tOff i)) ∧
  (∀ i : ℕ, (i : ℕ∞) < N →
    IsEventTrigger (filterOnTriggerFn f kNom h dBar α) x (tOff i) (tOn (i + 1))) ∧
  (∀ n : ℕ, N = n → ∀ s ≥ tOff n, 0 < filterOnTriggerFn f kNom h dBar α (x s))

/-- Event-triggered intermittent safety-filtered trajectory using the literal printed off-trigger
`literalFilterOffTriggerFn` (`Ξ_on - c`) from `arXiv:2304.08684v1` Eq. (15b) (`main.tex:492`). -/
@[expose] def IsLiteralEventTriggeredIntermittentTrajectory
    {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → U → E) (k kNom : E → U) (h : E → ℝ) (dBar : ℝ) (α : ℝ → ℝ)
    (c : ℝ) (d : ℝ → E) (N : ℕ∞) (tOn tOff : ℕ → ℝ) (x : ℝ → E) : Prop :=
  IsIntermittentTrajectory f k kNom d N tOn tOff x ∧
  (∀ i : ℕ, (i : ℕ∞) ≤ N →
    IsEventTrigger (literalFilterOffTriggerFn f kNom h dBar α c) x (tOn i) (tOff i)) ∧
  (∀ i : ℕ, (i : ℕ∞) < N →
    IsEventTrigger (filterOnTriggerFn f kNom h dBar α) x (tOff i) (tOn (i + 1))) ∧
  (∀ n : ℕ, N = n → ∀ s ≥ tOff n, 0 < filterOnTriggerFn f kNom h dBar α (x s))

private lemma mem_safeSet_of_safetyPromotingControl_open
    {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → U → E} {h : E → ℝ} {dBar b : ℝ} {V : Set E}
    (hV : IsOpen V) (hsub : closure (Dynamics.safeSet h) ⊆ V)
    (hhDiff : ∀ z ∈ V, DifferentiableAt ℝ h z)
    (hb : 0 < b)
    {k : E → U} (hk : IsSafetyPromotingControl f h dBar b V k)
    {d : ℝ → E} {t₀ t₁ : ℝ} {x : ℝ → E}
    (htraj : IsControlledTrajectory f k d t₀ t₁ x)
    (hx0 : x t₀ ∈ Dynamics.safeSet h)
    (hd : ∀ s ∈ Ioo t₀ t₁, ‖d s‖ ≤ dBar) :
    ∀ s ∈ Icc t₀ t₁, x s ∈ Dynamics.safeSet h := by
  intro t₂ ht₂
  by_contra ht₂_not
  have ht02 : t₀ < t₂ := lt_of_le_of_ne ht₂.1 (fun h0 ↦ by subst h0; exact ht₂_not hx0)
  set S : Set ℝ := {s ∈ Icc t₀ t₂ | x s ∈ Dynamics.safeSet h}
  have hSne : S.Nonempty := ⟨t₀, ⟨le_rfl, ht02.le⟩, hx0⟩
  have hSbdd : BddAbove S := ⟨t₂, fun _ hs ↦ hs.1.2⟩
  set s : ℝ := sSup S
  have ht0s : t₀ ≤ s := le_csSup hSbdd ⟨⟨le_rfl, ht02.le⟩, hx0⟩
  have hst₂ : s ≤ t₂ := csSup_le hSne fun _ hs ↦ hs.1.2
  have hxs_closure : x s ∈ closure (Dynamics.safeSet h) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hxCont_at : ContinuousWithinAt x (Icc t₀ t₂) s :=
      htraj.2.1.mono (Icc_subset_Icc_right ht₂.2) s ⟨ht0s, hst₂⟩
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
    have hxCont_at : ContinuousWithinAt x (Icc t₀ t₂) s :=
      htraj.2.1.mono (Icc_subset_Icc_right ht₂.2) s ⟨ht0s, hst₂⟩
    obtain ⟨δ, hδ, hδball⟩ := Metric.continuousWithinAt_iff.mp hxCont_at ε hε
    obtain ⟨t, htS, hst⟩ := exists_lt_of_lt_csSup hSne (sub_lt_self s hδ)
    have hdist : dist (x t) (x s) < ε := hδball htS.1
      (by rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (le_csSup hSbdd htS))]; linarith)
    have hlt0 : h (x t) < 0 := hεball ⟨hdist, hsub (subset_closure htS.2)⟩
    exact not_le_of_gt hlt0 htS.2
  have hst₂_lt : s < t₂ :=
    lt_of_le_of_ne hst₂ (fun h0 ↦ by rw [h0] at hxs_safe; exact ht₂_not hxs_safe)
  have hx_nhds : x ⁻¹' V ∈ 𝓝[Icc t₀ t₁] s :=
    (htraj.2.1 s ⟨ht0s, hst₂.trans ht₂.2⟩).preimage_mem_nhdsWithin (hV.mem_nhds hxs_V)
  obtain ⟨δ, hδ, hδball⟩ := Metric.mem_nhdsWithin_iff.mp hx_nhds
  let s₁ : ℝ := min t₂ (s + δ / 2)
  have hss₁ : s < s₁ := lt_min hst₂_lt (by linarith)
  have hs₁t₂ : s₁ ≤ t₂ := min_le_left _ _
  have himg_V : x '' Icc s s₁ ⊆ V := by
    rintro _ ⟨t, ht, rfl⟩
    refine hδball ⟨?_, ⟨ht0s.trans ht.1, (ht.2.trans hs₁t₂).trans ht₂.2⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    have hle : t ≤ s + δ / 2 := ht.2.trans (min_le_right _ _)
    linarith
  have hgrow := Dynamics.add_mul_le_of_bufferedCbfCondition (u := fun t ↦ k (x t)) hss₁.le
    (htraj.2.1.mono (Icc_subset_Icc ht0s (hs₁t₂.trans ht₂.2)))
    (hhCont_V.mono himg_V)
    (fun t ht ↦ htraj.2.2 t ⟨ht0s.trans_lt ht.1, ht.2.trans_le (hs₁t₂.trans ht₂.2)⟩)
    (fun t ht ↦ hhDiff (x t) (himg_V (mem_image_of_mem x (Ioo_subset_Icc_self ht))))
    (fun t ht ↦ hd t ⟨ht0s.trans_lt ht.1, ht.2.trans_le (hs₁t₂.trans ht₂.2)⟩)
    (fun t ht ↦ hk (x t) (himg_V (mem_image_of_mem x (Ioo_subset_Icc_self ht))))
    s₁ (right_mem_Icc.mpr hss₁.le)
  have hs_nonneg : 0 ≤ h (x s) := (Dynamics.mem_safeSet_iff h (x s)).mp hxs_safe
  have hs₁_safe : x s₁ ∈ Dynamics.safeSet h := by
    rw [Dynamics.mem_safeSet_iff]
    nlinarith
  have hs₁_mem : s₁ ∈ S := ⟨⟨ht0s.trans hss₁.le, hs₁t₂⟩, hs₁_safe⟩
  exact not_lt_of_ge (le_csSup hSbdd hs₁_mem) hss₁

/-- **Theorem 6, Part 1 (Finite-Time Occurrence of `t_i^off`)**:
Under a safety-promoting controller `IsSafetyPromotingControl f h dBar b V k` (`0 < b`) and
`NominalSafetyAssumption f kNom h dBar α c hBar`, along any closed-loop trajectory of `k`
starting from `x tOn ∈ Dynamics.safeSet h`, the barrier value reaches `hBar` within time
`T = max 0 ((hBar - h (x tOn)) / b)`, and whenever `filterOnTriggerFn f kNom h dBar α ∘ x` is
continuous along `[tOn, tOn + T]`, there exists `tOff ∈ [tOn, tOn + T]` satisfying
`IsEventTrigger (filterOffTriggerFn f kNom h dBar α c) x tOn tOff`, with
`c ≤ filterOnTriggerFn f kNom h dBar α (x tOff)` and `x s ∈ Dynamics.safeSet h` for all
`s ∈ [tOn, tOff]`. -/
theorem exists_filterOffTrigger_of_bufferedFilter
    {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → U → E} {k kNom : E → U} {h : E → ℝ} {dBar b c hBar : ℝ} {α : ℝ → ℝ}
    {V : Set E} (hV : IsOpen V) (hsub : closure (Dynamics.safeSet h) ⊆ V)
    (hhDiff : ∀ z ∈ V, DifferentiableAt ℝ h z)
    (hb : 0 < b)
    (hk : IsSafetyPromotingControl f h dBar b V k)
    (hnom : NominalSafetyAssumption f kNom h dBar α c hBar)
    {d : ℝ → E} {tOn : ℝ} {x : ℝ → E}
    (hxOn : x tOn ∈ Dynamics.safeSet h)
    (hflow : IsControlledTrajectory f k d tOn
      (tOn + max 0 ((hBar - h (x tOn)) / b)) x)
    (hd : ∀ s ∈ Ioo tOn (tOn + max 0 ((hBar - h (x tOn)) / b)), ‖d s‖ ≤ dBar)
    (hΞCont : ContinuousOn (fun s ↦ filterOnTriggerFn f kNom h dBar α (x s))
      (Icc tOn (tOn + max 0 ((hBar - h (x tOn)) / b)))) :
    ∃ tOff ∈ Icc tOn (tOn + max 0 ((hBar - h (x tOn)) / b)),
      IsEventTrigger (filterOffTriggerFn f kNom h dBar α c) x tOn tOff ∧
      c ≤ filterOnTriggerFn f kNom h dBar α (x tOff) ∧
      ∀ s ∈ Icc tOn tOff, x s ∈ Dynamics.safeSet h := by
  let T : ℝ := max 0 ((hBar - h (x tOn)) / b)
  have hT_nonneg : 0 ≤ T := le_max_left 0 _
  have hsafe_Icc : ∀ s ∈ Icc tOn (tOn + T), x s ∈ Dynamics.safeSet h :=
    mem_safeSet_of_safetyPromotingControl_open hV hsub hhDiff hb hk hflow hxOn hd
  have hhCont_img : ContinuousOn h (x '' Icc tOn (tOn + T)) := by
    rintro _ ⟨s, hs, rfl⟩
    exact (hhDiff (x s) (hsub (subset_closure (hsafe_Icc s hs)))).continuousAt.continuousWithinAt
  have hgrow0 :=
    Dynamics.add_mul_le_of_bufferedCbfCondition (u := fun s ↦ k (x s))
      (le_add_of_nonneg_right hT_nonneg) hflow.2.1 hhCont_img hflow.2.2
      (fun s hs ↦ hhDiff (x s) (hsub (subset_closure (hsafe_Icc s (Ioo_subset_Icc_self hs)))))
      hd
      (fun s hs ↦ hk (x s) (hsub (subset_closure (hsafe_Icc s (Ioo_subset_Icc_self hs)))))
      (tOn + T) (right_mem_Icc.mpr (le_add_of_nonneg_right hT_nonneg))
  have hgrow : h (x tOn) + b * T ≤ h (x (tOn + T)) := by linarith
  have hhBar_le : hBar ≤ h (x (tOn + T)) := by
    have h1 : (hBar - h (x tOn)) / b ≤ T := le_max_right 0 _
    have h2 : hBar - h (x tOn) ≤ b * T := (div_le_iff₀' hb).mp h1
    linarith
  have hxT_safe : x (tOn + T) ∈ Dynamics.safeSet h :=
    hsafe_Icc (tOn + T) (right_mem_Icc.mpr (le_add_of_nonneg_right hT_nonneg))
  have hxT_off : filterOffTriggerFn f kNom h dBar α c (x (tOn + T)) ≤ 0 :=
    (filterOffTriggerFn_nonpos_iff f kNom h dBar α c (x (tOn + T))).mpr
      (hnom.2 (x (tOn + T)) hxT_safe hhBar_le)
  let A : Set ℝ := {s ∈ Icc tOn (tOn + T) | filterOffTriggerFn f kNom h dBar α c (x s) ≤ 0}
  have hA_closed : IsClosed A := by
    have hcont_off : ContinuousOn (fun s ↦ filterOffTriggerFn f kNom h dBar α c (x s))
        (Icc tOn (tOn + T)) :=
      continuousOn_const.sub hΞCont
    exact hcont_off.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hA_ne : A.Nonempty :=
    ⟨tOn + T, right_mem_Icc.mpr (le_add_of_nonneg_right hT_nonneg), hxT_off⟩
  have hA_bdd : BddBelow A := ⟨tOn, fun _ hs ↦ hs.1.1⟩
  let tOff : ℝ := sInf A
  have htOff_least : IsLeast A tOff :=
    ⟨hA_closed.csInf_mem hA_ne hA_bdd, fun _ hs ↦ csInf_le hA_bdd hs⟩
  refine ⟨tOff, htOff_least.1.1, ⟨⟨htOff_least.1.1.1, htOff_least.1.2⟩, fun s ⟨hts, hsoff⟩ ↦ ?_⟩,
    (filterOffTriggerFn_nonpos_iff f kNom h dBar α c (x tOff)).mp htOff_least.1.2,
    fun s hs ↦ hsafe_Icc s ⟨hs.1, hs.2.trans htOff_least.1.1.2⟩⟩
  rcases le_total s (tOn + T) with hs_le | hs_gt
  · exact htOff_least.2 ⟨⟨hts, hs_le⟩, hsoff⟩
  · exact htOff_least.1.1.2.trans hs_gt

/-- **Theorem 6, Part 1 under Proposition 1's Lipschitz hypothesis**:
derives continuity of `filterOnTriggerFn f kNom h dBar α ∘ x` along `[tOn, tOn + T]` directly
from `LipschitzOnWith L (filterOnTriggerFn f kNom h dBar α) (Dynamics.safeSet h)` and forward
invariance under `IsSafetyPromotingControl`, yielding `tOff ∈ [tOn, tOn + T]` with no separate
continuity hypothesis. -/
theorem exists_filterOffTrigger_of_lipschitz
    {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → U → E} {k kNom : E → U} {h : E → ℝ} {dBar b c hBar : ℝ} {α : ℝ → ℝ}
    {V : Set E} (hV : IsOpen V) (hsub : closure (Dynamics.safeSet h) ⊆ V)
    (hhDiff : ∀ z ∈ V, DifferentiableAt ℝ h z)
    {L : NNReal} (hb : 0 < b)
    (hk : IsSafetyPromotingControl f h dBar b V k)
    (hnom : NominalSafetyAssumption f kNom h dBar α c hBar)
    (hΞ_lip : LipschitzOnWith L (filterOnTriggerFn f kNom h dBar α) (Dynamics.safeSet h))
    {d : ℝ → E} {tOn : ℝ} {x : ℝ → E}
    (hxOn : x tOn ∈ Dynamics.safeSet h)
    (hflow : IsControlledTrajectory f k d tOn
      (tOn + max 0 ((hBar - h (x tOn)) / b)) x)
    (hd : ∀ s ∈ Ioo tOn (tOn + max 0 ((hBar - h (x tOn)) / b)), ‖d s‖ ≤ dBar) :
    ∃ tOff ∈ Icc tOn (tOn + max 0 ((hBar - h (x tOn)) / b)),
      IsEventTrigger (filterOffTriggerFn f kNom h dBar α c) x tOn tOff ∧
      c ≤ filterOnTriggerFn f kNom h dBar α (x tOff) ∧
      ∀ s ∈ Icc tOn tOff, x s ∈ Dynamics.safeSet h := by
  have hsafe : ∀ s ∈ Icc tOn (tOn + max 0 ((hBar - h (x tOn)) / b)),
      x s ∈ Dynamics.safeSet h :=
    mem_safeSet_of_safetyPromotingControl_open hV hsub hhDiff hb hk hflow hxOn hd
  have hΞCont : ContinuousOn (fun s ↦ filterOnTriggerFn f kNom h dBar α (x s))
      (Icc tOn (tOn + max 0 ((hBar - h (x tOn)) / b))) :=
    hΞ_lip.continuousOn.comp hflow.2.1 hsafe
  exact exists_filterOffTrigger_of_bufferedFilter hV hsub hhDiff hb hk hnom hxOn hflow hd hΞCont

/-- **Theorem 6, Part 2 (Off-Period MIET and Global Forward Invariance)**:
Along any event-triggered intermittent trajectory `htraj` under a safety-promoting controller
`IsSafetyPromotingControl f h dBar b V k` (`0 < b`), bounded closed-loop nominal dynamics
`‖f z (kNom z)‖ ≤ B` on `Dynamics.safeSet h`, and `L`-Lipschitz filter-on trigger functional
`filterOnTriggerFn f kNom h dBar α` on `Dynamics.safeSet h`, starting from
`x (tOn 0) ∈ Dynamics.safeSet h`:
1. Every switch-off state satisfies `x (tOff i) ∈ Dynamics.safeSet h` and the buffered trigger
   lower bound `c ≤ filterOnTriggerFn f kNom h dBar α (x (tOff i))`;
2. There exists a uniform positive off-period MIET `τ > 0` such that `τ ≤ tOn (i + 1) - tOff i`
   for all `(i : ℕ∞) < N`, and when `N = ⊤`, both `tOff i → ∞` and `tOn i → ∞` (ruling out Zeno
   accumulation);
3. For every `N : ℕ∞`, the trajectory remains in `Dynamics.safeSet h` for all `s ≥ tOn 0`. -/
theorem intermittentSafetyFilter_miet_and_safety
    {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → U → E} {k kNom : E → U} {h : E → ℝ} {dBar b c : ℝ} {α : ℝ → ℝ}
    {V : Set E} (hV : IsOpen V) (hsub : closure (Dynamics.safeSet h) ⊆ V)
    (hhDiff : ∀ z ∈ V, DifferentiableAt ℝ h z)
    {B : ℝ} {L : NNReal} (hα : Dynamics.IsExtendedClassK α) (hc : 0 < c) (hb : 0 < b)
    (hk : IsSafetyPromotingControl f h dBar b V k)
    (hFnom_bdd : ∀ z ∈ Dynamics.safeSet h, ‖f z (kNom z)‖ ≤ B)
    (hΞ_lip : LipschitzOnWith L (filterOnTriggerFn f kNom h dBar α) (Dynamics.safeSet h))
    {d : ℝ → E} (hd : ∀ s : ℝ, ‖d s‖ ≤ dBar)
    {N : ℕ∞} {tOn tOff : ℕ → ℝ} {x : ℝ → E}
    (htraj : IsEventTriggeredIntermittentTrajectory f k kNom h dBar α c d N tOn tOff x)
    (hx0 : x (tOn 0) ∈ Dynamics.safeSet h) :
    (∀ i : ℕ, (i : ℕ∞) ≤ N →
      x (tOff i) ∈ Dynamics.safeSet h ∧ c ≤ filterOnTriggerFn f kNom h dBar α (x (tOff i))) ∧
    (∃ τ > 0,
      (∀ i : ℕ, (i : ℕ∞) < N → τ ≤ tOn (i + 1) - tOff i) ∧
      (N = ⊤ → Tendsto tOff atTop atTop ∧ Tendsto tOn atTop atTop)) ∧
    (∀ s ≥ tOn 0, x s ∈ Dynamics.safeSet h) := by
  have hint := htraj.1
  have hoff_trig := htraj.2.1
  have hon_trig := htraj.2.2.1
  have htail_trig := htraj.2.2.2
  have hon_safe_of_start : ∀ i : ℕ, (i : ℕ∞) ≤ N → x (tOn i) ∈ Dynamics.safeSet h →
      ∀ s ∈ Icc (tOn i) (tOff i), x s ∈ Dynamics.safeSet h := by
    intro i hi hxi
    exact mem_safeSet_of_safetyPromotingControl_open hV hsub hhDiff hb hk
      ⟨hint.tOn_le_tOff hi, hint.continuousOn_onPhase hi, (hint.2.1 i hi).2⟩
      hxi (fun s _ ↦ hd s)
  have hoff_safe_of_start : ∀ i : ℕ, (i : ℕ∞) < N → x (tOff i) ∈ Dynamics.safeSet h →
      ∀ s ∈ Icc (tOff i) (tOn (i + 1)), x s ∈ Dynamics.safeSet h := by
    intro i hi hxi
    refine mem_safeSet_of_pos_greedyTriggerFn_open
      (F := fun y ↦ f y (kNom y)) hV hsub hhDiff hα (hint.continuousOn_offPhase hi) hxi
      (hint.2.2.1 i hi).2 (fun s _ ↦ hd s) fun s hs ↦ ?_
    rw [← filterOnTriggerFn_eq_greedyTriggerFn]
    exact (hon_trig i hi).pos_of_mem_Ico hs
  have hinv : ∀ i : ℕ, (i : ℕ∞) ≤ N →
      x (tOn i) ∈ Dynamics.safeSet h ∧
      x (tOff i) ∈ Dynamics.safeSet h ∧
      c ≤ filterOnTriggerFn f kNom h dBar α (x (tOff i)) := by
    intro i
    induction i with
    | zero =>
      intro hi
      have hxoff0 : x (tOff 0) ∈ Dynamics.safeSet h :=
        hon_safe_of_start 0 hi hx0 (tOff 0) (right_mem_Icc.mpr (hint.tOn_le_tOff hi))
      have hbuf0 : c ≤ filterOnTriggerFn f kNom h dBar α (x (tOff 0)) :=
        (filterOffTriggerFn_nonpos_iff f kNom h dBar α c (x (tOff 0))).mp
          (hoff_trig 0 hi).nonpos
      exact ⟨hx0, hxoff0, hbuf0⟩
    | succ m ih =>
      intro hm_succ
      have hm_lt : (m : ℕ∞) < N := lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self m)) hm_succ
      obtain ⟨_, hxm_off, _⟩ := ih hm_lt.le
      have hxm1_on : x (tOn (m + 1)) ∈ Dynamics.safeSet h :=
        hoff_safe_of_start m hm_lt hxm_off (tOn (m + 1))
          (right_mem_Icc.mpr (hint.tOff_le_tOn_succ hm_lt))
      have hxm1_off : x (tOff (m + 1)) ∈ Dynamics.safeSet h :=
        hon_safe_of_start (m + 1) hm_succ hxm1_on (tOff (m + 1))
          (right_mem_Icc.mpr (hint.tOn_le_tOff hm_succ))
      have hbuf1 : c ≤ filterOnTriggerFn f kNom h dBar α (x (tOff (m + 1))) :=
        (filterOffTriggerFn_nonpos_iff f kNom h dBar α c (x (tOff (m + 1)))).mp
          (hoff_trig (m + 1) hm_succ).nonpos
      exact ⟨hxm1_on, hxm1_off, hbuf1⟩
  have hΞ_lip' : LipschitzOnWith L
      (greedyTriggerFn (fun y ↦ f y (kNom y)) h dBar α) (Dynamics.safeSet h) :=
    hΞ_lip
  let τ : ℝ := if (L : ℝ) * (B + dBar) = 0 then 1 else c / ((L : ℝ) * (B + dBar))
  have hτ_pos : 0 < τ := by
    dsimp [τ]
    split_ifs with h0
    · exact zero_lt_one
    · have hxoff0 : x (tOff 0) ∈ Dynamics.safeSet h := (hinv 0 bot_le).2.1
      have hB : 0 ≤ B := (norm_nonneg _).trans (hFnom_bdd _ hxoff0)
      have hdBar : 0 ≤ dBar := (norm_nonneg (d 0)).trans (hd 0)
      exact div_pos hc
        (lt_of_le_of_ne (mul_nonneg L.coe_nonneg (add_nonneg hB hdBar)) (Ne.symm h0))
  have hmiet : ∀ i : ℕ, (i : ℕ∞) < N → τ ≤ tOn (i + 1) - tOff i := by
    intro i hi
    have hoff_Icc : ∀ s ∈ Icc (tOff i) (tOn (i + 1)), x s ∈ Dynamics.safeSet h :=
      hoff_safe_of_start i hi (hinv i hi.le).2.1
    have hsub_ge := sub_ge_of_greedyTriggerFn_le_zero
      (F := fun y ↦ f y (kNom y)) (hint.tOff_le_tOn_succ hi) hc
      (hint.continuousOn_offPhase hi) (hint.2.2.1 i hi).2 (fun s _ ↦ hd s) hoff_Icc
      (by rw [← filterOnTriggerFn_eq_greedyTriggerFn]; exact (hinv i hi.le).2.2)
      (by rw [← filterOnTriggerFn_eq_greedyTriggerFn]; exact (hon_trig i hi).nonpos)
      hFnom_bdd hΞ_lip'
    dsimp [τ]
    split_ifs with h0
    · exact absurd h0 hsub_ge.1.ne'
    · exact hsub_ge.2
  have htop_lim : N = ⊤ → Tendsto tOff atTop atTop ∧ Tendsto tOn atTop atTop := by
    intro htop
    have hoff_step : ∀ i : ℕ, τ ≤ tOff (i + 1) - tOff i := by
      intro i
      have hi : (i : ℕ∞) < N := by rw [htop]; exact WithTop.coe_lt_top i
      have h1 : τ ≤ tOn (i + 1) - tOff i := hmiet i hi
      have h2 : tOn (i + 1) ≤ tOff (i + 1) :=
        hint.tOn_le_tOff (by rw [htop]; exact le_top)
      linarith
    have hon_step : ∀ i : ℕ, τ ≤ tOn (i + 1) - tOn i := by
      intro i
      have hi : (i : ℕ∞) < N := by rw [htop]; exact WithTop.coe_lt_top i
      have h1 : tOn i ≤ tOff i := hint.tOn_le_tOff hi.le
      have h2 : τ ≤ tOn (i + 1) - tOff i := hmiet i hi
      linarith
    exact ⟨tendsto_atTop_of_step_ge hτ_pos hoff_step,
      tendsto_atTop_of_step_ge hτ_pos hon_step⟩
  refine ⟨fun i hi ↦ (hinv i hi).2, ⟨τ, hτ_pos, hmiet, htop_lim⟩, fun s hs ↦ ?_⟩
  rcases hint.exists_phase_mem (fun htop ↦ (htop_lim htop).1) hs with
    ⟨i, hi, hs_on⟩ | ⟨i, hi, hs_off⟩ | ⟨n, rfl, hs_tail⟩
  · exact hon_safe_of_start i hi (hinv i hi).1 s hs_on
  · exact hoff_safe_of_start i hi (hinv i hi.le).2.1 s hs_off
  · refine mem_safeSet_Ici_of_pos_greedyTriggerFn_open
      (F := fun y ↦ f y (kNom y)) hV hsub hhDiff hα hint.continuousOn_tail
      (hinv n le_rfl).2.1 (hint.2.2.2 n rfl) (fun t _ ↦ hd t) (fun t ht ↦ ?_) s hs_tail
    rw [← filterOnTriggerFn_eq_greedyTriggerFn]
    exact htail_trig n rfl t ht

/-- **Theorem 6 (Unifying Minimizer Formulation)**:
Combines Theorem 6 Parts 1 and 2 directly under the pointwise safety-promoting QP minimizer
hypothesis `∀ z ∈ V, IsSafetyPromotingMinimizer f h dBar b kNom z (k z)` and
`NominalSafetyAssumption f kNom h dBar α c hBar`:
1. Every switch-off state satisfies `x (tOff i) ∈ Dynamics.safeSet h` and
   `c ≤ filterOnTriggerFn f kNom h dBar α (x (tOff i))`;
2. There exists a uniform positive off-period MIET `τ > 0` with `τ ≤ tOn (i + 1) - tOff i`
   for `(i : ℕ∞) < N`, and when `N = ⊤` both `tOff i → ∞` and `tOn i → ∞`;
3. For every `N : ℕ∞`, the trajectory remains in `Dynamics.safeSet h` for all `s ≥ tOn 0`;
4. For any closed-loop trajectory `y` of `k` starting from `y t ∈ Dynamics.safeSet h` over
   `[t, t + max 0 ((hBar - h (y t)) / b)]`, there exists a finite-time filter-off trigger
   `tOffCand ∈ [t, t + max 0 ((hBar - h (y t)) / b)]` with
   `c ≤ filterOnTriggerFn f kNom h dBar α (y tOffCand)` and `y s ∈ Dynamics.safeSet h` along
   `[t, tOffCand]`. -/
theorem intermittentSafetyFilter_of_minimizer
    {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [SeminormedAddCommGroup U]
    {f : E → U → E} {k kNom : E → U} {h : E → ℝ} {dBar b c hBar : ℝ} {α : ℝ → ℝ}
    {V : Set E} (hV : IsOpen V) (hsub : closure (Dynamics.safeSet h) ⊆ V)
    (hhDiff : ∀ z ∈ V, DifferentiableAt ℝ h z)
    {B : ℝ} {L : NNReal} (hα : Dynamics.IsExtendedClassK α) (hc : 0 < c) (hb : 0 < b)
    (hk_min : ∀ z ∈ V, IsSafetyPromotingMinimizer f h dBar b kNom z (k z))
    (hnom : NominalSafetyAssumption f kNom h dBar α c hBar)
    (hFnom_bdd : ∀ z ∈ Dynamics.safeSet h, ‖f z (kNom z)‖ ≤ B)
    (hΞ_lip : LipschitzOnWith L (filterOnTriggerFn f kNom h dBar α) (Dynamics.safeSet h))
    {d : ℝ → E} (hd : ∀ s : ℝ, ‖d s‖ ≤ dBar)
    {N : ℕ∞} {tOn tOff : ℕ → ℝ} {x : ℝ → E}
    (htraj : IsEventTriggeredIntermittentTrajectory f k kNom h dBar α c d N tOn tOff x)
    (hx0 : x (tOn 0) ∈ Dynamics.safeSet h) :
    (∀ i : ℕ, (i : ℕ∞) ≤ N →
      x (tOff i) ∈ Dynamics.safeSet h ∧ c ≤ filterOnTriggerFn f kNom h dBar α (x (tOff i))) ∧
    (∃ τ > 0,
      (∀ i : ℕ, (i : ℕ∞) < N → τ ≤ tOn (i + 1) - tOff i) ∧
      (N = ⊤ → Tendsto tOff atTop atTop ∧ Tendsto tOn atTop atTop)) ∧
    (∀ s ≥ tOn 0, x s ∈ Dynamics.safeSet h) ∧
    (∀ (t : ℝ) (y : ℝ → E),
      y t ∈ Dynamics.safeSet h →
      IsControlledTrajectory f k d t (t + max 0 ((hBar - h (y t)) / b)) y →
      ∃ tOffCand ∈ Icc t (t + max 0 ((hBar - h (y t)) / b)),
        IsEventTrigger (filterOffTriggerFn f kNom h dBar α c) y t tOffCand ∧
        c ≤ filterOnTriggerFn f kNom h dBar α (y tOffCand) ∧
        ∀ s ∈ Icc t tOffCand, y s ∈ Dynamics.safeSet h) := by
  have hk : IsSafetyPromotingControl f h dBar b V k :=
    IsSafetyPromotingMinimizer.isSafetyPromotingControl hk_min
  obtain ⟨hswitch, hmiet, hsafe⟩ :=
    intermittentSafetyFilter_miet_and_safety hV hsub hhDiff hα hc hb hk hFnom_bdd hΞ_lip hd
      htraj hx0
  exact ⟨hswitch, hmiet, hsafe, fun t y hy hflow ↦
    exists_filterOffTrigger_of_lipschitz hV hsub hhDiff hb hk hnom hΞ_lip hy hflow
      (fun s _ ↦ hd s)⟩

end IntermittentFilterTheorems

end Papers.arxiv_2304_08684
