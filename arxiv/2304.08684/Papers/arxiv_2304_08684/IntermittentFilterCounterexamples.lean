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

public import Papers.arxiv_2304_08684.IntermittentFilter

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Section 5 Filter-Off Trigger Counterexamples and Repaired Witness

Formal counterexamples and sign-repaired witness on `EuclideanSpace ℝ (Fin 1)` for Section 5
(Eq. (15b) at `main.tex:492` and Theorem 6 at `main.tex:513-525`) of:
Pio Ong and Aaron D. Ames, *"Intermittent Safety Filters for Event-Triggered Safety Maneuvers with
Application to Satellite Orbit Transfers"*, `arXiv:2304.08684v1` (2023).

## Main declarations

* **Shared 1D counterexample and witness system**:
  `Papers.arxiv_2304_08684.erratumUnitVec`,
  `Papers.arxiv_2304_08684.erratumUnitVec_def`,
  `Papers.arxiv_2304_08684.erratumBarrier`,
  `Papers.arxiv_2304_08684.erratumBarrier_def`,
  `Papers.arxiv_2304_08684.erratumBarrier_apply`,
  `Papers.arxiv_2304_08684.erratumFlow`,
  `Papers.arxiv_2304_08684.erratumFlow_def`,
  `Papers.arxiv_2304_08684.erratumFlow_apply`,
  `Papers.arxiv_2304_08684.erratumNomControl`,
  `Papers.arxiv_2304_08684.erratumNomControl_def`,
  `Papers.arxiv_2304_08684.erratumNomControl_apply`,
  `Papers.arxiv_2304_08684.erratumFilter`,
  `Papers.arxiv_2304_08684.erratumFilter_def`,
  `Papers.arxiv_2304_08684.erratumFilter_eq`.
* **Literal filter-off trigger counterexamples and sign-repaired periodic witness**:
  `Papers.arxiv_2304_08684.literalFilterOffTrigger_nonexistence_counterexample`,
  `Papers.arxiv_2304_08684.literalFilterOffTrigger_counterexample`,
  `Papers.arxiv_2304_08684.repairedFilterOffTrigger_witness`.

## Formalization Notes

* **`arXiv:2304.08684v1` Section 5, Eq. (15b) (`main.tex:489-494`)**:
  The printed off-trigger function `Ξ_off(x) = Ξ_on(x) - c` triggers when `Ξ_on(x) ≤ c`
  instead of `Ξ_on(x) ≥ c`, causing both non-existence of `t_0^off` from states with
  `Ξ_on(x_0) > c` (`literalFilterOffTrigger_nonexistence_counterexample`) and Zeno collapse
  `t_i^off = t_i^on = 1` with zero off-period MIET (`literalFilterOffTrigger_counterexample`).
  Under the sign-repaired trigger `filterOffTriggerFn` (`c - Ξ_on(x)`), the same 1D system
  exhibits a periodic switching trajectory with uniform off-period MIET `τ = 1`, divergent
  switching times, and global safety (`repairedFilterOffTrigger_witness`).
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_2304_08684

/-! ### Shared 1D Counterexample System and Helper Lemmas -/

section SharedErratumSystem

/-- Standard unit basis vector `e₀ = (1)` in `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def erratumUnitVec : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![1]

/-- Definitional unfolding of `erratumUnitVec`. -/
theorem erratumUnitVec_def : erratumUnitVec = WithLp.toLp 2 ![1] := by rfl

private lemma erratumUnitVec_norm : ‖erratumUnitVec‖ = 1 := by
  have hsq : ‖erratumUnitVec‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
    simp [erratumUnitVec]
  nlinarith [norm_nonneg erratumUnitVec]

private lemma inner_erratumUnitVec_self : inner ℝ erratumUnitVec erratumUnitVec = 1 := by
  rw [real_inner_self_eq_norm_sq, erratumUnitVec_norm, one_pow]

/-- Affine halfline barrier `h(x) = 1 - ⟨e₀, x⟩` on `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def erratumBarrier (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  1 - inner ℝ erratumUnitVec x

/-- Definitional unfolding of `erratumBarrier`. -/
theorem erratumBarrier_def :
    erratumBarrier = fun x : EuclideanSpace ℝ (Fin 1) ↦ 1 - inner ℝ erratumUnitVec x := by rfl

/-- Pointwise evaluation of `erratumBarrier`. -/
@[simp]
theorem erratumBarrier_apply (x : EuclideanSpace ℝ (Fin 1)) :
    erratumBarrier x = 1 - inner ℝ erratumUnitVec x := by rfl

private lemma erratumBarrier_hasFDerivAt (x : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt erratumBarrier (-(innerSL ℝ erratumUnitVec)) x := by
  have h2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ inner ℝ erratumUnitVec z)
      (innerSL ℝ erratumUnitVec) x :=
    (innerSL ℝ erratumUnitVec).hasFDerivAt
  exact h2.const_sub (1 : ℝ)

private lemma erratumBarrier_opNorm (x : EuclideanSpace ℝ (Fin 1)) :
    ‖fderiv ℝ erratumBarrier x‖ = 1 := by
  rw [(erratumBarrier_hasFDerivAt x).fderiv, norm_neg, innerSL_apply_norm, erratumUnitVec_norm]

private lemma erratumBarrier_lieDeriv
    (f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
    (u : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
    (x : EuclideanSpace ℝ (Fin 1)) :
    Dynamics.lieDeriv (fun y ↦ f y (u x)) erratumBarrier x =
      -inner ℝ erratumUnitVec (f x (u x)) := by
  rw [Dynamics.lieDeriv_def, (erratumBarrier_hasFDerivAt x).fderiv]
  simp

/-- Single-integrator dynamics `f(x, u) = e₀ + u` on `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def erratumFlow (_ u : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  erratumUnitVec + u

/-- Definitional unfolding of `erratumFlow`. -/
theorem erratumFlow_def :
    erratumFlow = fun (_ u : EuclideanSpace ℝ (Fin 1)) ↦ erratumUnitVec + u := by rfl

/-- Pointwise evaluation of `erratumFlow`. -/
@[simp]
theorem erratumFlow_apply (x u : EuclideanSpace ℝ (Fin 1)) :
    erratumFlow x u = erratumUnitVec + u := by rfl

/-- Zero nominal controller `k_nom(x) = 0` on `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def erratumNomControl (_ : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) :=
  0

/-- Definitional unfolding of `erratumNomControl`. -/
theorem erratumNomControl_def :
    erratumNomControl = fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : EuclideanSpace ℝ (Fin 1)) := by
  rfl

/-- Pointwise evaluation of `erratumNomControl`. -/
@[simp]
theorem erratumNomControl_apply (x : EuclideanSpace ℝ (Fin 1)) :
    erratumNomControl x = 0 := by rfl

/-- Safety-promoting QP filter (Eq. (16), `main.tex:496-499`) for the 1D counterexample system
with `dBar = 0`, `b = 1`, and `kNom = erratumNomControl`. -/
noncomputable def erratumFilter (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  safetyPromotingFilter (fun _ ↦ erratumUnitVec)
    (fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))
    erratumBarrier 0 1 erratumNomControl x

/-- Definitional unfolding of `erratumFilter`. -/
theorem erratumFilter_def :
    erratumFilter =
      safetyPromotingFilter (fun _ ↦ erratumUnitVec)
        (fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))
        erratumBarrier 0 1 erratumNomControl := by rfl

/-- Closed-form evaluation `erratumFilter x = -((2 : ℝ) • erratumUnitVec)`. -/
@[simp]
theorem erratumFilter_eq (x : EuclideanSpace ℝ (Fin 1)) :
    erratumFilter x = -((2 : ℝ) • erratumUnitVec) := by
  rw [erratumFilter_def, safetyPromotingFilter_def, Dynamics.affineSafetyFilter_def]
  have ha : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).symm
      ((fderiv ℝ erratumBarrier x).comp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))) =
      -erratumUnitVec := by
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, (erratumBarrier_hasFDerivAt x).fderiv, neg_apply,
      innerSL_apply_apply, inner_neg_left]
  have hlie0 : Dynamics.lieDeriv (fun _ : EuclideanSpace ℝ (Fin 1) ↦ erratumUnitVec)
      erratumBarrier x = -1 := by
    rw [Dynamics.lieDeriv_def, (erratumBarrier_hasFDerivAt x).fderiv, neg_apply,
      innerSL_apply_apply, inner_erratumUnitVec_self]
  rw [ha, hlie0, erratumBarrier_opNorm, mul_zero, Dynamics.halfspaceProj_def,
    erratumNomControl_apply]
  split_ifs with hle
  · exfalso
    rw [inner_zero_right] at hle
    norm_num at hle
  · have hnorm_neg : ‖-erratumUnitVec‖ ^ 2 = 1 := by
      rw [norm_neg, erratumUnitVec_norm, one_pow]
    rw [inner_zero_right, sub_zero, zero_add, hnorm_neg, div_one, smul_neg]
    norm_num [smul_smul]

private lemma erratumBarrier_differentiable : Differentiable ℝ erratumBarrier :=
  fun z ↦ (erratumBarrier_hasFDerivAt z).differentiableAt

private lemma erratumExtendedClassK_id : Dynamics.IsExtendedClassK (fun r : ℝ ↦ r) :=
  ⟨rfl, strictMono_id⟩

private lemma erratumFilterOnTrigger_eq (z : EuclideanSpace ℝ (Fin 1)) :
    filterOnTriggerFn erratumFlow erratumNomControl erratumBarrier 0 (fun r ↦ r) z =
      -inner ℝ erratumUnitVec z := by
  rw [filterOnTriggerFn_apply, erratumBarrier_lieDeriv, erratumBarrier_opNorm, mul_zero,
    sub_zero, erratumFlow_apply, erratumNomControl_apply, add_zero,
    inner_erratumUnitVec_self, erratumBarrier_apply]
  ring

private lemma erratumNominalSafety :
    NominalSafetyAssumption erratumFlow erratumNomControl erratumBarrier 0 (fun r ↦ r) 1 2 := by
  refine ⟨zero_lt_two, fun z _ hz2 ↦ ?_⟩
  rw [erratumFilterOnTrigger_eq]
  have hz_bar : 2 ≤ 1 - inner ℝ erratumUnitVec z := hz2
  linarith

private lemma erratumFilter_minimizer (z : EuclideanSpace ℝ (Fin 1)) :
    IsSafetyPromotingMinimizer erratumFlow erratumBarrier 0 1 erratumNomControl z
      (erratumFilter z) := by
  rw [erratumFilter_def]
  refine safetyPromotingFilter_minimizer (fun _ ↦ erratumUnitVec)
    (fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))
    erratumBarrier 0 1 erratumNomControl z (Or.inr ?_)
  intro hcomp0
  have hv := DFunLike.congr_fun hcomp0 erratumUnitVec
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    (erratumBarrier_hasFDerivAt z).fderiv, neg_apply, innerSL_apply_apply,
    inner_erratumUnitVec_self, zero_apply] at hv
  norm_num at hv

private lemma erratumFilter_isSafetyPromotingControl :
    IsSafetyPromotingControl erratumFlow erratumBarrier 0 1 Set.univ erratumFilter :=
  IsSafetyPromotingMinimizer.isSafetyPromotingControl fun z _ ↦ erratumFilter_minimizer z

private lemma erratumFlow_nom_bdd :
    ∀ z ∈ Dynamics.safeSet erratumBarrier,
      ‖erratumFlow z (erratumNomControl z)‖ ≤ 1 := by
  intro z _
  simp [erratumUnitVec_norm]

private lemma erratumFilterOnTrigger_lipschitz :
    LipschitzOnWith 1
      (filterOnTriggerFn erratumFlow erratumNomControl erratumBarrier 0 (fun r ↦ r))
      (Dynamics.safeSet erratumBarrier) := by
  refine lipschitzOnWith_iff_norm_sub_le.mpr fun z₁ _ z₂ _ ↦ ?_
  rw [erratumFilterOnTrigger_eq, erratumFilterOnTrigger_eq, NNReal.coe_one, one_mul,
    Real.norm_eq_abs]
  have hsub : -inner ℝ erratumUnitVec z₁ - -inner ℝ erratumUnitVec z₂ =
      inner ℝ erratumUnitVec (z₂ - z₁) := by
    rw [inner_sub_right]
    ring
  rw [hsub]
  calc
    |inner ℝ erratumUnitVec (z₂ - z₁)| ≤ ‖erratumUnitVec‖ * ‖z₂ - z₁‖ :=
      abs_real_inner_le_norm _ _
    _ = ‖z₁ - z₂‖ := by rw [erratumUnitVec_norm, one_mul, norm_sub_rev]

end SharedErratumSystem

/-! ### Section 5 Counterexamples and Sign-Repaired Periodic Witness -/

section CounterexamplesAndWitness

/-- **Section 5 Sign-Discrepancy Counterexample, Part 1 (`arXiv:2304.08684v1` Section 5, Eq. (15b)
at `main.tex:492` and Theorem 6 at `main.tex:513-525`)**:
On `EuclideanSpace ℝ (Fin 1)` with `f = erratumFlow`, `h = erratumBarrier`, `dBar = 0`, `α r = r`,
`kNom = erratumNomControl`, `b = 1`, `c = 1`, `hBar = 2`, and `k = erratumFilter`:
1. Every standing and local hypothesis of Theorem 6 holds;
2. Starting at `x 0 = (-2 : ℝ) • erratumUnitVec ∈ Dynamics.safeSet erratumBarrier`, the closed-loop
   trajectory `x t = (-2 - t) • erratumUnitVec` of `erratumFilter` satisfies
   `HasDerivAt x (erratumFlow (x t) (erratumFilter (x t)) + 0) t` for all `t : ℝ`, yet
   `literalFilterOffTriggerFn erratumFlow erratumNomControl erratumBarrier 0 α 1 (x t) = 1 + t > 0`
   for all `t ≥ 0`;
3. Consequently, no off-trigger time `tOff` exists, refuting Theorem 6's first claim under the
   literal printed sign. -/
theorem literalFilterOffTrigger_nonexistence_counterexample :
    let α : ℝ → ℝ := fun r ↦ r
    let d : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let x : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ (-2 - t) • erratumUnitVec
    Differentiable ℝ erratumBarrier ∧
      Dynamics.IsExtendedClassK α ∧
      NominalSafetyAssumption erratumFlow erratumNomControl erratumBarrier 0 α 1 2 ∧
      (∀ z, IsSafetyPromotingMinimizer erratumFlow erratumBarrier 0 1 erratumNomControl z
        (erratumFilter z)) ∧
      IsSafetyPromotingControl erratumFlow erratumBarrier 0 1 Set.univ erratumFilter ∧
      (∀ z ∈ Dynamics.safeSet erratumBarrier, ‖erratumFlow z (erratumNomControl z)‖ ≤ 1) ∧
      LipschitzOnWith 1
        (filterOnTriggerFn erratumFlow erratumNomControl erratumBarrier 0 α)
        (Dynamics.safeSet erratumBarrier) ∧
      x 0 ∈ Dynamics.safeSet erratumBarrier ∧
      (∀ t : ℝ, HasDerivAt x (erratumFlow (x t) (erratumFilter (x t)) + d t) t) ∧
      (∀ t ≥ 0,
        0 < literalFilterOffTriggerFn erratumFlow erratumNomControl erratumBarrier 0 α 1 (x t)) ∧
      (¬ ∃ tOff : ℝ,
        IsEventTrigger
          (literalFilterOffTriggerFn erratumFlow erratumNomControl erratumBarrier 0 α 1)
          x 0 tOff) := by
  intro α d x
  have hx0_safe : x 0 ∈ Dynamics.safeSet erratumBarrier := by
    rw [Dynamics.mem_safeSet_iff, erratumBarrier_apply]
    dsimp only [x]
    rw [inner_smul_right, inner_erratumUnitVec_self]
    norm_num
  have hx_deriv : ∀ t : ℝ, HasDerivAt x (erratumFlow (x t) (erratumFilter (x t)) + d t) t := by
    intro t
    have h1 : HasDerivAt (fun τ : ℝ ↦ (-2 - τ) • erratumUnitVec) ((-1 : ℝ) • erratumUnitVec) t :=
      ((hasDerivAt_id t).const_sub (-2 : ℝ)).smul_const erratumUnitVec
    refine h1.congr_deriv ?_
    simp [d]
    module
  have hlit_pos : ∀ t ≥ 0,
      0 < literalFilterOffTriggerFn erratumFlow erratumNomControl erratumBarrier 0 α 1 (x t) := by
    intro t ht
    rw [literalFilterOffTriggerFn_apply, erratumFilterOnTrigger_eq]
    dsimp only [x]
    rw [inner_smul_right, inner_erratumUnitVec_self]
    linarith
  have hno_tOff : ¬ ∃ tOff : ℝ,
      IsEventTrigger
        (literalFilterOffTriggerFn erratumFlow erratumNomControl erratumBarrier 0 α 1)
        x 0 tOff := by
    rintro ⟨tOff, htOff⟩
    exact not_le_of_gt (hlit_pos tOff htOff.le) htOff.nonpos
  exact ⟨erratumBarrier_differentiable, erratumExtendedClassK_id, erratumNominalSafety,
    erratumFilter_minimizer, erratumFilter_isSafetyPromotingControl, erratumFlow_nom_bdd,
    erratumFilterOnTrigger_lipschitz, hx0_safe, hx_deriv, hlit_pos, hno_tOff⟩

/-- **Section 5 Sign-Discrepancy Counterexample, Part 2 (`arXiv:2304.08684v1` Section 5, Eq. (15b)
at `main.tex:492` and Theorem 6 at `main.tex:513-525`)**:
On the same 1D system (`erratumFlow`, `erratumBarrier`, `erratumNomControl`, `erratumFilter`):
1. Every standing and local hypothesis of Theorem 6 holds;
2. Starting at `x (tOn 0) = -erratumUnitVec ∈ Dynamics.safeSet erratumBarrier`, the trajectory
   `x t = (t - 1) • erratumUnitVec` with `tOn i = if i = 0 then 0 else 1` and
   `tOff i = if i = 0 then 0 else 1` is an exact infinite-switch
   `IsLiteralEventTriggeredIntermittentTrajectory` under `literalFilterOffTriggerFn`;
3. Yet the off-period MIET fails, `tOff` and `tOn` fail to tend to `∞` (Zeno accumulation at
   `t = 1`), and `filterOnTriggerFn ... (x (tOff 1)) = 0 < 1`. -/
theorem literalFilterOffTrigger_counterexample :
    let α : ℝ → ℝ := fun r ↦ r
    let d : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let tOn : ℕ → ℝ := fun i ↦ if i = 0 then 0 else 1
    let tOff : ℕ → ℝ := fun i ↦ if i = 0 then 0 else 1
    let x : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ (t - 1) • erratumUnitVec
    Differentiable ℝ erratumBarrier ∧
      Dynamics.IsExtendedClassK α ∧
      NominalSafetyAssumption erratumFlow erratumNomControl erratumBarrier 0 α 1 2 ∧
      (∀ z, IsSafetyPromotingMinimizer erratumFlow erratumBarrier 0 1 erratumNomControl z
        (erratumFilter z)) ∧
      IsSafetyPromotingControl erratumFlow erratumBarrier 0 1 Set.univ erratumFilter ∧
      (∀ z ∈ Dynamics.safeSet erratumBarrier, ‖erratumFlow z (erratumNomControl z)‖ ≤ 1) ∧
      LipschitzOnWith 1
        (filterOnTriggerFn erratumFlow erratumNomControl erratumBarrier 0 α)
        (Dynamics.safeSet erratumBarrier) ∧
      x (tOn 0) ∈ Dynamics.safeSet erratumBarrier ∧
      IsLiteralEventTriggeredIntermittentTrajectory erratumFlow erratumFilter erratumNomControl
        erratumBarrier 0 α 1 d ⊤ tOn tOff x ∧
      (¬ ∃ τ > 0, ∀ i : ℕ, τ ≤ tOn (i + 1) - tOff i) ∧
      (¬ Tendsto tOff atTop atTop) ∧
      (¬ Tendsto tOn atTop atTop) ∧
      filterOnTriggerFn erratumFlow erratumNomControl erratumBarrier 0 α (x (tOff 1)) < 1 := by
  intro α d tOn tOff x
  have hx0_safe : x (tOn 0) ∈ Dynamics.safeSet erratumBarrier := by
    rw [Dynamics.mem_safeSet_iff, erratumBarrier_apply]
    dsimp only [x, tOn]
    simp only [↓reduceIte, inner_smul_right, inner_erratumUnitVec_self]
    norm_num
  have hx_nom_deriv :
      ∀ t : ℝ, HasDerivAt x (erratumFlow (x t) (erratumNomControl (x t)) + d t) t := by
    intro t
    have h1 : HasDerivAt (fun τ : ℝ ↦ (τ - 1) • erratumUnitVec) ((1 : ℝ) • erratumUnitVec) t :=
      ((hasDerivAt_id t).sub_const 1).smul_const erratumUnitVec
    refine h1.congr_deriv ?_
    simp [d]
  have hΞon_x :
      ∀ t : ℝ,
        filterOnTriggerFn erratumFlow erratumNomControl erratumBarrier 0 α (x t) = 1 - t := by
    intro t
    rw [erratumFilterOnTrigger_eq]
    dsimp only [x]
    rw [inner_smul_right, inner_erratumUnitVec_self]
    ring
  have htraj : IsLiteralEventTriggeredIntermittentTrajectory erratumFlow erratumFilter
      erratumNomControl erratumBarrier 0 α 1 d ⊤ tOn tOff x := by
    refine ⟨⟨Continuous.continuousOn (continuous_iff_continuousAt.mpr fun t ↦
        (hx_nom_deriv t).continuousAt),
      fun i _ ↦ ?_, fun i _ ↦ ?_, fun n hn ↦ by simp at hn⟩,
      fun i _ ↦ ?_, fun i _ ↦ ?_, fun n hn ↦ by simp at hn⟩
    · cases i <;> exact ⟨le_rfl, fun _ hs ↦ (lt_irrefl _ (hs.1.trans hs.2)).elim⟩
    · cases i with
      | zero => exact ⟨zero_le_one, fun s _ ↦ hx_nom_deriv s⟩
      | succ _ => exact ⟨le_rfl, fun _ hs ↦ (lt_irrefl _ (hs.1.trans hs.2)).elim⟩
    · cases i <;>
        exact ⟨⟨le_rfl, by rw [literalFilterOffTriggerFn_apply, hΞon_x]; simp [tOff]⟩,
          fun _ ⟨hs, _⟩ ↦ hs⟩
    · cases i with
      | zero =>
        refine ⟨⟨zero_le_one, by rw [hΞon_x]; simp [tOn]⟩, fun s ⟨_, hsle⟩ ↦ ?_⟩
        rw [hΞon_x] at hsle
        simp only [tOn, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        linarith
      | succ _ =>
        exact ⟨⟨le_rfl, by rw [hΞon_x]; simp [tOn]⟩, fun _ ⟨hs, _⟩ ↦ hs⟩
  have hno_miet : ¬ ∃ τ > 0, ∀ i : ℕ, τ ≤ tOn (i + 1) - tOff i := by
    rintro ⟨τ, hτ, hstep⟩
    have h1 := hstep 1
    simp only [tOn, tOff, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, sub_self] at h1
    linarith
  have hno_top_on : ¬ Tendsto tOn atTop atTop := by
    intro htop
    obtain ⟨M, hM⟩ := (tendsto_atTop_atTop.mp htop) 2
    have h1 := hM (M + 1) (Nat.le_succ M)
    simp only [tOn, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at h1
    norm_num at h1
  have hno_top_off : ¬ Tendsto tOff atTop atTop := hno_top_on
  have hbuf_fail :
      filterOnTriggerFn erratumFlow erratumNomControl erratumBarrier 0 α (x (tOff 1)) < 1 := by
    rw [hΞon_x]
    simp [tOff]
  exact ⟨erratumBarrier_differentiable, erratumExtendedClassK_id, erratumNominalSafety,
    erratumFilter_minimizer, erratumFilter_isSafetyPromotingControl, erratumFlow_nom_bdd,
    erratumFilterOnTrigger_lipschitz, hx0_safe, htraj, hno_miet, hno_top_off, hno_top_on,
    hbuf_fail⟩

/-- **Sign-Repaired Witness on `EuclideanSpace ℝ (Fin 1)`**:
On the exact same system as `literalFilterOffTrigger_counterexample`, replacing
`literalFilterOffTriggerFn` by `filterOffTriggerFn` (`c - Ξ_on(x)`) yields a periodic
event-triggered intermittent trajectory oscillating between `0` and `-erratumUnitVec` with uniform
positive off-period MIET `1 ≤ tOn (i + 1) - tOff i` for all `i : ℕ`, divergence `tOff i → ∞`,
`tOn i → ∞`, and global safety `∀ s ≥ 0, x s ∈ Dynamics.safeSet erratumBarrier`. -/
theorem repairedFilterOffTrigger_witness :
    let α : ℝ → ℝ := fun r ↦ r
    let d : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let tOn : ℕ → ℝ := fun i ↦ 2 * (i : ℝ)
    let tOff : ℕ → ℝ := fun i ↦ 2 * (i : ℝ) + 1
    let x : ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun s ↦
        (let q := ⌊s / 2⌋
        let r := s - 2 * (q : ℝ)
        if r ≤ 1 then -r else r - 2) • erratumUnitVec
    x (tOn 0) ∈ Dynamics.safeSet erratumBarrier ∧
      IsEventTriggeredIntermittentTrajectory erratumFlow erratumFilter erratumNomControl
        erratumBarrier 0 α 1 d ⊤ tOn tOff x ∧
      (∀ i : ℕ, 1 ≤ tOn (i + 1) - tOff i) ∧
      Tendsto tOff atTop atTop ∧
      Tendsto tOn atTop atTop ∧
      (∀ s ≥ 0, x s ∈ Dynamics.safeSet erratumBarrier) := by
  intro α d tOn tOff x
  have hcoord_nonpos : ∀ s : ℝ,
      (let q := ⌊s / 2⌋
      let r := s - 2 * (q : ℝ)
      if r ≤ 1 then -r else r - 2) ≤ 0 := by
    intro s
    dsimp only
    split_ifs with hr
    · have h1 : (⌊s / 2⌋ : ℝ) ≤ s / 2 := Int.floor_le (s / 2)
      linarith
    · have h2 : s / 2 < (⌊s / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one (s / 2)
      linarith
  have hsafe_all : ∀ s ≥ 0, x s ∈ Dynamics.safeSet erratumBarrier := by
    intro s _
    rw [Dynamics.mem_safeSet_iff, erratumBarrier_apply]
    dsimp only [x]
    rw [inner_smul_right, inner_erratumUnitVec_self]
    linarith [hcoord_nonpos s]
  have hx0_safe : x (tOn 0) ∈ Dynamics.safeSet erratumBarrier :=
    hsafe_all (tOn 0) (by dsimp [tOn]; norm_num)
  have hfl_div2 : ∀ (m : ℤ) (s : ℝ),
      2 * (m : ℝ) ≤ s → s < 2 * ((m : ℝ) + 1) → ⌊s / 2⌋ = m := by
    intro m s hlo hhi
    rw [Int.floor_eq_iff]
    exact ⟨by linarith, by linarith⟩
  have hx_eq_on : ∀ i : ℕ, ∀ s ∈ Icc (tOn i) (tOff i), x s = (tOn i - s) • erratumUnitVec := by
    intro i s ⟨hlo, hhi⟩
    have hton : tOn i = 2 * (i : ℝ) := rfl
    have htoff : tOff i = 2 * (i : ℝ) + 1 := rfl
    have hfl : ⌊s / 2⌋ = (i : ℤ) :=
      hfl_div2 (i : ℤ) s (by push_cast; linarith) (by push_cast; linarith)
    dsimp only [x]
    rw [hfl]
    push_cast
    have hr : s - 2 * (i : ℝ) ≤ 1 := by linarith
    rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hr hnot]
    congr 1
    linarith
  have hx_eq_off : ∀ i : ℕ, ∀ s ∈ Icc (tOff i) (tOn (i + 1)),
      x s = (s - tOn (i + 1)) • erratumUnitVec := by
    intro i s ⟨hlo, hhi⟩
    have htoff : tOff i = 2 * (i : ℝ) + 1 := rfl
    have hton1 : tOn (i + 1) = 2 * ((i : ℝ) + 1) := by dsimp [tOn]; push_cast; ring
    rcases eq_or_lt_of_le hhi with rfl | hs_lt
    · have hfl : ⌊tOn (i + 1) / 2⌋ = ((i + 1 : ℕ) : ℤ) :=
        hfl_div2 ((i + 1 : ℕ) : ℤ) (tOn (i + 1)) (by push_cast; linarith) (by push_cast; linarith)
      dsimp only [x]
      rw [hfl]
      push_cast
      have hr : tOn (i + 1) - 2 * ((i : ℝ) + 1) ≤ 1 := by linarith
      rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hr hnot]
      congr 1
      linarith
    · have hfl : ⌊s / 2⌋ = (i : ℤ) :=
        hfl_div2 (i : ℤ) s (by push_cast; linarith) (by push_cast; linarith)
      dsimp only [x]
      rw [hfl]
      push_cast
      by_cases hr : s - 2 * (i : ℝ) ≤ 1
      · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hr hnot]
        congr 1
        linarith
      · rw [ite_eq_right_iff.mpr fun hle ↦ absurd hle hr]
        congr 1
        linarith
  have hx_cont_Icc : ∀ n : ℕ, ContinuousOn x (Icc 0 (tOn n)) := by
    intro n
    induction n with
    | zero =>
      have hton0 : tOn 0 = 0 := by dsimp [tOn]; ring
      rw [hton0, Icc_self]
      exact continuousOn_singleton x 0
    | succ m ih =>
      have h0m : 0 ≤ tOn m := by dsimp [tOn]; positivity
      have hm_le1 : tOn m ≤ tOff m := by dsimp [tOn, tOff]; linarith
      have hm_le2 : tOff m ≤ tOn (m + 1) := by dsimp [tOn, tOff]; push_cast; linarith
      have hunion1 : Icc 0 (tOn m) ∪ Icc (tOn m) (tOff m) = Icc 0 (tOff m) :=
        Icc_union_Icc_eq_Icc h0m hm_le1
      have hunion2 : Icc 0 (tOff m) ∪ Icc (tOff m) (tOn (m + 1)) = Icc 0 (tOn (m + 1)) :=
        Icc_union_Icc_eq_Icc (h0m.trans hm_le1) hm_le2
      have hon_cont : ContinuousOn x (Icc (tOn m) (tOff m)) :=
        ((continuous_const.sub continuous_id).smul continuous_const).continuousOn.congr
          fun s hs ↦ hx_eq_on m s hs
      have hoff_cont : ContinuousOn x (Icc (tOff m) (tOn (m + 1))) :=
        ((continuous_id.sub continuous_const).smul continuous_const).continuousOn.congr
          fun s hs ↦ hx_eq_off m s hs
      have hc1 : ContinuousOn x (Icc 0 (tOff m)) := by
        rw [← hunion1]
        exact ih.union_of_isClosed hon_cont isClosed_Icc isClosed_Icc
      rw [← hunion2]
      exact hc1.union_of_isClosed hoff_cont isClosed_Icc isClosed_Icc
  have hx_cont : ContinuousOn x (Ici (tOn 0)) := by
    intro s hs
    have hton0 : tOn 0 = 0 := by dsimp [tOn]; ring
    rw [hton0] at hs ⊢
    obtain ⟨n, hn⟩ := exists_nat_gt s
    have hsn : s < tOn (n + 1) := by
      dsimp [tOn]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      push_cast
      linarith
    have hnhds : Icc 0 (tOn (n + 1)) ∈ 𝓝[Ici (0 : ℝ)] s := by
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      refine ⟨Iio (tOn (n + 1)), Iio_mem_nhds hsn, fun τ ⟨hτ_lt, hτ_ge⟩ ↦ ⟨hτ_ge, hτ_lt.le⟩⟩
    exact (hx_cont_Icc (n + 1) s ⟨hs, hsn.le⟩).mono_of_mem_nhdsWithin hnhds
  have htraj : IsEventTriggeredIntermittentTrajectory erratumFlow erratumFilter erratumNomControl
      erratumBarrier 0 α 1 d ⊤ tOn tOff x := by
    refine ⟨⟨hx_cont, fun i _ ↦ ?_, fun i _ ↦ ?_, fun n hn ↦ by simp at hn⟩,
      fun i _ ↦ ?_, fun i _ ↦ ?_, fun n hn ↦ by simp at hn⟩
    · have hle : tOn i ≤ tOff i := by dsimp [tOn, tOff]; linarith
      refine ⟨hle, fun s hs ↦ ?_⟩
      have hev : x =ᶠ[𝓝 s] fun τ : ℝ ↦ (tOn i - τ) • erratumUnitVec :=
        eventually_of_mem (Ioo_mem_nhds hs.1 hs.2) fun τ hτ ↦
          hx_eq_on i τ (Ioo_subset_Icc_self hτ)
      have hd0 : HasDerivAt (fun τ : ℝ ↦ (tOn i - τ) • erratumUnitVec)
          ((-1 : ℝ) • erratumUnitVec) s :=
        ((hasDerivAt_id s).const_sub (tOn i)).smul_const erratumUnitVec
      refine (hd0.congr_of_eventuallyEq hev).congr_deriv ?_
      simp [d]
      module
    · have hle : tOff i ≤ tOn (i + 1) := by dsimp [tOn, tOff]; push_cast; linarith
      refine ⟨hle, fun s hs ↦ ?_⟩
      have hev : x =ᶠ[𝓝 s] fun τ : ℝ ↦ (τ - tOn (i + 1)) • erratumUnitVec :=
        eventually_of_mem (Ioo_mem_nhds hs.1 hs.2) fun τ hτ ↦
          hx_eq_off i τ (Ioo_subset_Icc_self hτ)
      have hd0 : HasDerivAt (fun τ : ℝ ↦ (τ - tOn (i + 1)) • erratumUnitVec)
          ((1 : ℝ) • erratumUnitVec) s :=
        ((hasDerivAt_id s).sub_const (tOn (i + 1))).smul_const erratumUnitVec
      refine (hd0.congr_of_eventuallyEq hev).congr_deriv ?_
      simp [d]
    · have hle : tOn i ≤ tOff i := by dsimp [tOn, tOff]; linarith
      have htoff_val : x (tOff i) = (-1 : ℝ) • erratumUnitVec := by
        rw [hx_eq_on i (tOff i) (right_mem_Icc.mpr hle)]
        congr 1
        dsimp [tOn, tOff]
        ring
      refine ⟨⟨hle, ?_⟩, fun s ⟨hs_ge, hs_off⟩ ↦ ?_⟩
      · rw [filterOffTriggerFn_apply, erratumFilterOnTrigger_eq, htoff_val,
          inner_smul_right, inner_erratumUnitVec_self]
        norm_num
      · by_contra hlt
        have hs_lt : s < tOff i := lt_of_not_ge hlt
        rw [filterOffTriggerFn_apply, erratumFilterOnTrigger_eq,
          hx_eq_on i s ⟨hs_ge, hs_lt.le⟩, inner_smul_right, inner_erratumUnitVec_self] at hs_off
        have hdiff : tOff i - tOn i = 1 := by dsimp [tOn, tOff]; ring
        linarith
    · have hle : tOff i ≤ tOn (i + 1) := by dsimp [tOn, tOff]; push_cast; linarith
      have hton_val : x (tOn (i + 1)) = 0 := by
        rw [hx_eq_off i (tOn (i + 1)) (right_mem_Icc.mpr hle), sub_self, zero_smul]
      refine ⟨⟨hle, ?_⟩, fun s ⟨hs_ge, hs_on⟩ ↦ ?_⟩
      · rw [erratumFilterOnTrigger_eq, hton_val, inner_zero_right, neg_zero]
      · by_contra hlt
        have hs_lt : s < tOn (i + 1) := lt_of_not_ge hlt
        rw [erratumFilterOnTrigger_eq, hx_eq_off i s ⟨hs_ge, hs_lt.le⟩,
          inner_smul_right, inner_erratumUnitVec_self] at hs_on
        linarith
  have hstep : ∀ i : ℕ, 1 ≤ tOn (i + 1) - tOff i := fun i ↦ by
    dsimp [tOn, tOff]; push_cast; linarith
  have htOff_top : Tendsto tOff atTop atTop :=
    tendsto_atTop_of_step_ge zero_lt_two fun i ↦ by dsimp [tOff]; push_cast; linarith
  have htOn_top : Tendsto tOn atTop atTop :=
    tendsto_atTop_of_step_ge zero_lt_two fun i ↦ by dsimp [tOn]; push_cast; linarith
  exact ⟨hx0_safe, htraj, hstep, htOff_top, htOn_top, hsafe_all⟩

end CounterexamplesAndWitness

end Papers.arxiv_2304_08684
