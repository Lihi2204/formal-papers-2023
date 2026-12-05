module

public import PaperLib.Analysis.Convex.DirectionalDerivative
public import PaperLib.Optimization.Minimax.CompactDanskinSubdiff
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Error-Bound Moduli, Perturbation Slopes, and Semi-Infinite Convex Constraint Systems

Foundational definitions, extended-nonnegative-real perturbation slopes, primal
directional-derivative quantities, and semi-infinite convex constraint system carriers for Zhou Wei,
Michel Théra, and Jen-Chih Yao, *Primal Characterizations of Stability of Error Bounds for
Semi-infinite Convex Constraint Systems in Banach Spaces* (`arXiv:2302.02279v1`).

## Main declarations

* **Convex directional-derivative and subdifferential bridges**:
  `Papers.arxiv_2302_02279.tendsto_rightDirDeriv`,
  `Papers.arxiv_2302_02279.secant_mono_of_convexOn`,
  `Papers.arxiv_2302_02279.rightDirDeriv_eq_sInf`,
  `Papers.arxiv_2302_02279.rightDirDeriv_le_secant_of_pos`,
  `Papers.arxiv_2302_02279.rightDirDeriv_le_sub`,
  `Papers.arxiv_2302_02279.mem_subdifferential_iff_forall_le_sub`,
  `Papers.arxiv_2302_02279.nonempty_subdifferential_of_continuousAt`,
  `Papers.arxiv_2302_02279.mem_subdifferential_iff_forall_le_rightDirDeriv`,
  `Papers.arxiv_2302_02279.subdifferential_eq_setOf_le_rightDirDeriv`,
  `Papers.arxiv_2302_02279.isGreatest_subdifferential_eval`,
  `Papers.arxiv_2302_02279.rightDirDeriv_eq_sSup_subdifferential`.
* **Lipschitz constant and local perturbation slope**:
  `Papers.arxiv_2302_02279.lipConst`, `Papers.arxiv_2302_02279.lipConst_def`,
  `Papers.arxiv_2302_02279.lipConst_comm`, `Papers.arxiv_2302_02279.lipConst_le_iff`,
  `Papers.arxiv_2302_02279.norm_sub_le_of_lipConst_le`,
  `Papers.arxiv_2302_02279.lipConst_lt_iff`,
  `Papers.arxiv_2302_02279.lipConst_zero`, `Papers.arxiv_2302_02279.lipConst_self_sub_eq_zero`,
  `Papers.arxiv_2302_02279.lipConst_linear_tilt_le`,
  `Papers.arxiv_2302_02279.localPerturbSlope`, `Papers.arxiv_2302_02279.localPerturbSlope_def`,
  `Papers.arxiv_2302_02279.localPerturbSlope_comm`,
  `Papers.arxiv_2302_02279.localPerturbSlope_le_lipConst`,
  `Papers.arxiv_2302_02279.localPerturbSlope_le_of_lipConst_le`,
  `Papers.arxiv_2302_02279.localPerturbSlope_linear_tilt_le`,
  `Papers.arxiv_2302_02279.abs_rightDirDeriv_sub_le_of_localPerturbSlope_le`.
* **Single-function error bounds, moduli, primal slopes, and linear tilts**:
  `Papers.arxiv_2302_02279.sublevelZero`, `Papers.arxiv_2302_02279.sublevelZero_def`,
  `Papers.arxiv_2302_02279.mem_sublevelZero_iff`,
  `Papers.arxiv_2302_02279.notMem_sublevelZero_iff`,
  `Papers.arxiv_2302_02279.isClosed_sublevelZero`,
  `Papers.arxiv_2302_02279.apply_eq_zero_of_mem_frontier_sublevelZero`,
  `Papers.arxiv_2302_02279.HasGlobalErrorBound`,
  `Papers.arxiv_2302_02279.hasGlobalErrorBound_def`,
  `Papers.arxiv_2302_02279.hasGlobalErrorBound_iff`,
  `Papers.arxiv_2302_02279.globalErrorModulus`,
  `Papers.arxiv_2302_02279.globalErrorModulus_def`,
  `Papers.arxiv_2302_02279.HasLocalErrorBoundAt`,
  `Papers.arxiv_2302_02279.hasLocalErrorBoundAt_def`,
  `Papers.arxiv_2302_02279.hasLocalErrorBoundAt_iff`,
  `Papers.arxiv_2302_02279.localErrorModulus`, `Papers.arxiv_2302_02279.localErrorModulus_def`,
  `Papers.arxiv_2302_02279.globalErrorModulus_eq_zero_of_sublevelZero_eq_empty`,
  `Papers.arxiv_2302_02279.le_globalErrorModulus_iff`,
  `Papers.arxiv_2302_02279.hasGlobalErrorBound_iff_pos_globalErrorModulus`,
  `Papers.arxiv_2302_02279.hasGlobalErrorBound_iff_infDist`,
  `Papers.arxiv_2302_02279.ofReal_le_localErrorModulus_of_ball`,
  `Papers.arxiv_2302_02279.hasLocalErrorBoundAt_iff_pos_localErrorModulus`,
  `Papers.arxiv_2302_02279.minUnitDirDeriv`, `Papers.arxiv_2302_02279.minUnitDirDeriv_def`,
  `Papers.arxiv_2302_02279.primalGlobalSlope`, `Papers.arxiv_2302_02279.primalGlobalSlope_def`,
  `Papers.arxiv_2302_02279.primalLocalSlope`, `Papers.arxiv_2302_02279.primalLocalSlope_def`,
  `Papers.arxiv_2302_02279.linearTiltFun`, `Papers.arxiv_2302_02279.linearTiltFun_def`,
  `Papers.arxiv_2302_02279.linearTiltFun_apply`,
  `Papers.arxiv_2302_02279.convexOn_linearTiltFun`,
  `Papers.arxiv_2302_02279.rightDirDeriv_linearTiltFun`,
  `Papers.arxiv_2302_02279.nonempty_unitSphere`,
  `Papers.arxiv_2302_02279.bddBelow_rightDirDeriv_unitSphere`,
  `Papers.arxiv_2302_02279.minUnitDirDeriv_le_rightDirDeriv`,
  `Papers.arxiv_2302_02279.le_minUnitDirDeriv_iff`,
  `Papers.arxiv_2302_02279.minUnitDirDeriv_mul_norm_le_sub`,
  `Papers.arxiv_2302_02279.abs_minUnitDirDeriv_sub_le_of_localPerturbSlope_le`.
* **Semi-infinite convex constraint system carriers and equivalence bridges**:
  `Papers.arxiv_2302_02279.constraintSlice`, `Papers.arxiv_2302_02279.constraintSlice_def`,
  `Papers.arxiv_2302_02279.constraintSlice_apply`,
  `Papers.arxiv_2302_02279.systemSolSet`, `Papers.arxiv_2302_02279.systemSolSet_def`,
  `Papers.arxiv_2302_02279.mem_systemSolSet_iff`,
  `Papers.arxiv_2302_02279.isClosed_systemSolSet`,
  `Papers.arxiv_2302_02279.maxConstraintFun`, `Papers.arxiv_2302_02279.maxConstraintFun_def`,
  `Papers.arxiv_2302_02279.maxConstraintFun_apply_eq_sSup`,
  `Papers.arxiv_2302_02279.le_maxConstraintFun`,
  `Papers.arxiv_2302_02279.maxConstraintFun_le_iff`,
  `Papers.arxiv_2302_02279.exists_apply_eq_maxConstraintFun`,
  `Papers.arxiv_2302_02279.continuous_maxConstraintFun`,
  `Papers.arxiv_2302_02279.maxConstraint`, `Papers.arxiv_2302_02279.maxConstraint_def`,
  `Papers.arxiv_2302_02279.coe_maxConstraint`, `Papers.arxiv_2302_02279.maxConstraint_apply`,
  `Papers.arxiv_2302_02279.convexOn_maxConstraint`,
  `Papers.arxiv_2302_02279.systemActiveSet`, `Papers.arxiv_2302_02279.systemActiveSet_def`,
  `Papers.arxiv_2302_02279.mem_systemActiveSet_iff`,
  `Papers.arxiv_2302_02279.isCompact_systemActiveSet`,
  `Papers.arxiv_2302_02279.nonempty_systemActiveSet`,
  `Papers.arxiv_2302_02279.SystemHasGlobalErrorBound`,
  `Papers.arxiv_2302_02279.systemHasGlobalErrorBound_def`,
  `Papers.arxiv_2302_02279.systemGlobalErrorModulus`,
  `Papers.arxiv_2302_02279.systemGlobalErrorModulus_def`,
  `Papers.arxiv_2302_02279.SystemHasLocalErrorBoundAt`,
  `Papers.arxiv_2302_02279.systemHasLocalErrorBoundAt_def`,
  `Papers.arxiv_2302_02279.systemLocalErrorModulus`,
  `Papers.arxiv_2302_02279.systemLocalErrorModulus_def`,
  `Papers.arxiv_2302_02279.systemMinimaxVal`, `Papers.arxiv_2302_02279.systemMinimaxVal_def`,
  `Papers.arxiv_2302_02279.systemLinearTilt`, `Papers.arxiv_2302_02279.systemLinearTilt_def`,
  `Papers.arxiv_2302_02279.systemLinearTilt_apply`,
  `Papers.arxiv_2302_02279.constraintSlice_systemLinearTilt`,
  `Papers.arxiv_2302_02279.maxConstraintFun_systemLinearTilt`,
  `Papers.arxiv_2302_02279.maxConstraint_systemLinearTilt`,
  `Papers.arxiv_2302_02279.systemActiveSet_systemLinearTilt`,
  `Papers.arxiv_2302_02279.systemSolSet_eq_sublevelZero`,
  `Papers.arxiv_2302_02279.apply_eq_zero_of_mem_frontier_systemSolSet`,
  `Papers.arxiv_2302_02279.notMem_systemSolSet_iff_pos`,
  `Papers.arxiv_2302_02279.systemHasGlobalErrorBound_iff`,
  `Papers.arxiv_2302_02279.systemGlobalErrorModulus_eq_globalErrorModulus`,
  `Papers.arxiv_2302_02279.systemHasLocalErrorBoundAt_iff`,
  `Papers.arxiv_2302_02279.systemLocalErrorModulus_eq_localErrorModulus`.

## Source correspondence

Read against `stability_of_error_bound_for_SCC.tex`
(`arXiv:2302.02279v1`):

* Section 2 Preliminaries (lines 346–388):
  `\label{2.1}` (`tendsto_rightDirDeriv`), `\label{2.2}` (`secant_mono_of_convexOn`,
  `rightDirDeriv_eq_sInf`, `rightDirDeriv_le_secant_of_pos`, `rightDirDeriv_le_sub`),
  subdifferential definition and nonemptiness (`mem_subdifferential_iff_forall_le_sub`,
  `nonempty_subdifferential_of_continuousAt`), `\label{2.3}`
  (`mem_subdifferential_iff_forall_le_rightDirDeriv`,
  `subdifferential_eq_setOf_le_rightDirDeriv`), `\label{2.4}` (`isGreatest_subdifferential_eval`,
  `rightDirDeriv_eq_sSup_subdifferential`), and Lipschitz modulus (`lipConst`, `lipConst_le_iff`,
  `lipConst_lt_iff`, `lipConst_self_sub_eq_zero`, `lipConst_linear_tilt_le`).
* Section 3 local perturbation slope (`\label{3.9}`, lines 453 & 628):
  `localPerturbSlope`, `localPerturbSlope_le_lipConst`, `localPerturbSlope_le_of_lipConst_le`,
  `localPerturbSlope_linear_tilt_le`, `abs_rightDirDeriv_sub_le_of_localPerturbSlope_le`,
  `abs_minUnitDirDeriv_sub_le_of_localPerturbSlope_le`.
* Section 3 single-function error bounds and primal slopes (`\label{1.1}`, lines 511–547, 631, 960):
  `sublevelZero`, `HasGlobalErrorBound`, `globalErrorModulus`, `HasLocalErrorBoundAt`,
  `localErrorModulus`, `minUnitDirDeriv`, `primalGlobalSlope`, `primalLocalSlope`, `linearTiltFun`.
* Section 3 semi-infinite convex constraint systems (`\label{4.1}`–`\label{4.5}`, lines 396–511):
  `constraintSlice`, `systemSolSet`, `maxConstraintFun`, `maxConstraint`, `systemActiveSet`,
  `SystemHasGlobalErrorBound`, `systemGlobalErrorModulus`, `SystemHasLocalErrorBoundAt`,
  `systemLocalErrorModulus`, `systemMinimaxVal`, `systemLinearTilt`, and the single-function
  equivalence bridges (`systemSolSet_eq_sublevelZero` through
  `systemLocalErrorModulus_eq_localErrorModulus`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal

namespace Papers.arxiv_2302_02279

/-! ### Section 2: Convex directional derivatives and subdifferential bridges -/

section ConvexBridges

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Right-hand limit characterization of `TauCeti.rightDirDeriv` for a function convex on the
whole space: `(φ (x₀ + t • h) - φ x₀) / t` converges to `TauCeti.rightDirDeriv φ x₀ h` as
`t → 0⁺`. -/
theorem tendsto_rightDirDeriv {φ : X → ℝ} (hφ : ConvexOn ℝ Set.univ φ) (x₀ h : X) :
    Tendsto (fun t : ℝ ↦ (φ (x₀ + t • h) - φ x₀) / t)
      (𝓝[>] 0) (𝓝 (TauCeti.rightDirDeriv φ x₀ h)) := by
  rw [← TauCeti.rightDirDerivOn_univ]
  exact TauCeti.tendsto_rightDirDerivOn hφ (mem_univ x₀)
    ⟨1, zero_lt_one, mem_univ _, mem_univ _⟩

/-- Monotonicity of positive forward difference quotients `(φ (x₀ + t • h) - φ x₀) / t` in `t > 0`
for a globally convex function `φ : X → ℝ`. -/
theorem secant_mono_of_convexOn {φ : X → ℝ} (hφ : ConvexOn ℝ Set.univ φ) (x₀ h : X)
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    (φ (x₀ + s • h) - φ x₀) / s ≤ (φ (x₀ + t • h) - φ x₀) / t :=
  TauCeti.secant_mono_forward hφ (mem_univ x₀) hs hst (mem_univ _)

/-- Infimum representation of `TauCeti.rightDirDeriv φ x₀ h` over positive step lengths `t > 0`. -/
theorem rightDirDeriv_eq_sInf (φ : X → ℝ) (x₀ h : X) :
    TauCeti.rightDirDeriv φ x₀ h =
      sInf ((fun t : ℝ ↦ (φ (x₀ + t • h) - φ x₀) / t) '' Ioi (0 : ℝ)) :=
  TauCeti.rightDirDeriv_def φ x₀ h

/-- Lower bound of positive secant slopes by `TauCeti.rightDirDeriv` for a globally convex function
`φ : X → ℝ`. -/
theorem rightDirDeriv_le_secant_of_pos {φ : X → ℝ} (hφ : ConvexOn ℝ Set.univ φ) (x₀ h : X)
    {t : ℝ} (ht : 0 < t) :
    TauCeti.rightDirDeriv φ x₀ h ≤ (φ (x₀ + t • h) - φ x₀) / t := by
  rw [← TauCeti.rightDirDerivOn_univ]
  exact TauCeti.rightDirDerivOn_le_secant hφ ⟨1, zero_lt_one, mem_univ _⟩ ht (mem_univ _)

/-- Unit-step secant inequality `TauCeti.rightDirDeriv φ x₀ (y - x₀) ≤ φ y - φ x₀` for a globally
convex function `φ : X → ℝ`. -/
theorem rightDirDeriv_le_sub {φ : X → ℝ} (hφ : ConvexOn ℝ Set.univ φ) (x₀ y : X) :
    TauCeti.rightDirDeriv φ x₀ (y - x₀) ≤ φ y - φ x₀ := by
  simpa using rightDirDeriv_le_secant_of_pos hφ x₀ (y - x₀) zero_lt_one

/-- Subgradient characterization in continuous-dual pairing form: `xStar` belongs to the convex
subdifferential of `φ : X → ℝ` at `x₀` if and only if `xStar (x - x₀) ≤ φ x - φ x₀` for all
`x : X`. -/
theorem mem_subdifferential_iff_forall_le_sub (φ : X → ℝ) (x₀ : X) (xStar : StrongDual ℝ X) :
    xStar ∈ TauCeti.subdifferential (topDualPairing ℝ X).flip (fun x ↦ (φ x : EReal)) x₀ ↔
      ∀ x : X, xStar (x - x₀) ≤ φ x - φ x₀ := by
  rw [TauCeti.mem_subdifferential_coe_iff]
  exact forall_congr' fun x ↦ by
    change φ x₀ + xStar (x - x₀) ≤ φ x ↔ xStar (x - x₀) ≤ φ x - φ x₀
    constructor <;> intro h <;> linarith

/-- Nonemptiness of the continuous-dual subdifferential of a globally convex function `φ : X → ℝ`
at any point `x₀` where `φ` is continuous. -/
theorem nonempty_subdifferential_of_continuousAt {φ : X → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    {x₀ : X} (hcont : ContinuousAt φ x₀) :
    (TauCeti.subdifferential (topDualPairing ℝ X).flip (fun x ↦ (φ x : EReal)) x₀).Nonempty := by
  obtain ⟨xStar, hxStar, -⟩ := (TauCeti.isGreatest_eval_subdifferential_coe hφ hcont 0).1
  exact ⟨xStar, hxStar⟩

/-- Directional-derivative characterization of subgradients for a globally convex function
`φ : X → ℝ`: `xStar` lies in the subdifferential at `x₀` if and only if
`xStar h ≤ TauCeti.rightDirDeriv φ x₀ h` for all directions `h : X`. -/
theorem mem_subdifferential_iff_forall_le_rightDirDeriv {φ : X → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    {x₀ : X} {xStar : StrongDual ℝ X} :
    xStar ∈ TauCeti.subdifferential (topDualPairing ℝ X).flip (fun x ↦ (φ x : EReal)) x₀ ↔
      ∀ h : X, xStar h ≤ TauCeti.rightDirDeriv φ x₀ h :=
  TauCeti.mem_subdifferential_coe_iff_forall_le_rightDirDeriv hφ

/-- Set equality identifying the continuous-dual subdifferential of a globally convex function
`φ : X → ℝ` at `x₀` with `{xStar | ∀ h, xStar h ≤ TauCeti.rightDirDeriv φ x₀ h}`. -/
theorem subdifferential_eq_setOf_le_rightDirDeriv {φ : X → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    (x₀ : X) :
    TauCeti.subdifferential (topDualPairing ℝ X).flip (fun x ↦ (φ x : EReal)) x₀ =
      {xStar : StrongDual ℝ X | ∀ h : X, xStar h ≤ TauCeti.rightDirDeriv φ x₀ h} := by
  ext xStar
  exact mem_subdifferential_iff_forall_le_rightDirDeriv hφ

/-- Attainment of the Moreau–Rockafellar support-function maximum: when `φ : X → ℝ` is globally
convex and continuous at `x₀`, `TauCeti.rightDirDeriv φ x₀ h` is the greatest value of `xStar h`
over `xStar` in the subdifferential of `φ` at `x₀`. -/
theorem isGreatest_subdifferential_eval {φ : X → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    {x₀ : X} (hcont : ContinuousAt φ x₀) (h : X) :
    IsGreatest
      ((fun xStar : StrongDual ℝ X ↦ xStar h) ''
        TauCeti.subdifferential (topDualPairing ℝ X).flip (fun x ↦ (φ x : EReal)) x₀)
      (TauCeti.rightDirDeriv φ x₀ h) :=
  TauCeti.isGreatest_eval_subdifferential_coe hφ hcont h

/-- Moreau–Rockafellar support-function representation of `TauCeti.rightDirDeriv φ x₀ h` as the
supremum of `xStar h` over `xStar` in the subdifferential of `φ` at `x₀` when `φ` is globally
convex and continuous at `x₀`. -/
theorem rightDirDeriv_eq_sSup_subdifferential {φ : X → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    {x₀ : X} (hcont : ContinuousAt φ x₀) (h : X) :
    TauCeti.rightDirDeriv φ x₀ h =
      sSup ((fun xStar : StrongDual ℝ X ↦ xStar h) ''
        TauCeti.subdifferential (topDualPairing ℝ X).flip (fun x ↦ (φ x : EReal)) x₀) :=
  (isGreatest_subdifferential_eval hφ hcont h).csSup_eq.symm

end ConvexBridges

/-! ### Section 2 & 3: Lipschitz modulus and local perturbation slope -/

section LipConst

variable {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]

/-- Extended-nonnegative-real Lipschitz constant `sup_{u ≠ v} ‖φ u - φ v‖ / ‖u - v‖` of a map
`φ : X → Y` between normed additive commutative groups, taking value `⊤` when `φ` is not globally
Lipschitz and `0` on subsingleton domains. -/
def lipConst (φ : X → Y) : ℝ≥0∞ :=
  ⨆ (u : X) (v : {v : X // u ≠ v}), ENNReal.ofReal (‖φ u - φ v.1‖ / ‖u - v.1‖)

/-- Definitional formula for `lipConst`. -/
theorem lipConst_def (φ : X → Y) :
    lipConst φ =
      ⨆ (u : X) (v : {v : X // u ≠ v}), ENNReal.ofReal (‖φ u - φ v.1‖ / ‖u - v.1‖) :=
  rfl

/-- Symmetry of the Lipschitz constant of a difference `x ↦ f x - g x` under swapping `f` and
`g`. -/
theorem lipConst_comm (f g : X → Y) :
    lipConst (fun x ↦ f x - g x) = lipConst (fun x ↦ g x - f x) := by
  simp only [lipConst_def]
  refine iSup_congr fun u ↦ iSup_congr fun v ↦ ?_
  rw [← norm_neg ((f u - g u) - (f v.1 - g v.1))]
  have heq : -((f u - g u) - (f v.1 - g v.1)) = (g u - f u) - (g v.1 - f v.1) := by abel
  rw [heq]

/-- For `0 ≤ K`, `lipConst φ ≤ ENNReal.ofReal K` if and only if `‖φ u - φ v‖ ≤ K * ‖u - v‖` holds
for all `u, v : X`. -/
theorem lipConst_le_iff {φ : X → Y} {K : ℝ} (hK : 0 ≤ K) :
    lipConst φ ≤ ENNReal.ofReal K ↔ ∀ u v : X, ‖φ u - φ v‖ ≤ K * ‖u - v‖ := by
  rw [lipConst_def, iSup₂_le_iff]
  constructor
  · intro h u v
    by_cases huv : u = v
    · simp [huv]
    · have hpos : 0 < ‖u - v‖ := norm_pos_iff.2 (sub_ne_zero.2 huv)
      have hdiv := (ENNReal.ofReal_le_ofReal_iff hK).1 (h u ⟨v, huv⟩)
      exact (div_le_iff₀ hpos).1 hdiv
  · intro h u v
    have hpos : 0 < ‖u - v.1‖ := norm_pos_iff.2 (sub_ne_zero.2 v.2)
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hpos).2 (h u v.1))

/-- Pointwise norm-difference bound extracted from `lipConst φ ≤ ENNReal.ofReal K` with `0 ≤ K`. -/
theorem norm_sub_le_of_lipConst_le {φ : X → Y} {K : ℝ} (hK : 0 ≤ K)
    (h : lipConst φ ≤ ENNReal.ofReal K) (u v : X) :
    ‖φ u - φ v‖ ≤ K * ‖u - v‖ :=
  (lipConst_le_iff hK).1 h u v

/-- For `0 < ε`, `lipConst φ < ENNReal.ofReal ε` holds if and only if there exists a nonnegative
real Lipschitz modulus `K < ε` satisfying `‖φ u - φ v‖ ≤ K * ‖u - v‖` for all `u, v : X`. -/
theorem lipConst_lt_iff {φ : X → Y} {ε : ℝ} (hε : 0 < ε) :
    lipConst φ < ENNReal.ofReal ε ↔
      ∃ K : ℝ, 0 ≤ K ∧ K < ε ∧ ∀ u v : X, ‖φ u - φ v‖ ≤ K * ‖u - v‖ := by
  constructor
  · intro hlt
    have hne_top : lipConst φ ≠ ⊤ := (hlt.trans_le le_top).ne
    refine ⟨(lipConst φ).toReal, ENNReal.toReal_nonneg, ?_, ?_⟩
    · exact (ENNReal.ofReal_lt_ofReal_iff hε).1 (by rwa [ENNReal.ofReal_toReal hne_top])
    · exact (lipConst_le_iff ENNReal.toReal_nonneg).1 (by rw [ENNReal.ofReal_toReal hne_top])
  · rintro ⟨K, hK0, hKε, hlip⟩
    exact ((lipConst_le_iff hK0).2 hlip).trans_lt (ENNReal.ofReal_lt_ofReal_iff hε |>.2 hKε)

/-- The Lipschitz constant of the constant zero map vanishes. -/
@[simp, grind =]
theorem lipConst_zero : lipConst (fun _ : X ↦ (0 : Y)) = 0 :=
  nonpos_iff_eq_zero.1 <| by
    simpa using ((lipConst_le_iff (φ := fun _ : X ↦ (0 : Y)) (K := 0) le_rfl).2 fun u v ↦ by simp)

/-- The Lipschitz constant of `x ↦ φ x - φ x` vanishes identically. -/
theorem lipConst_self_sub_eq_zero (φ : X → Y) :
    lipConst (fun x ↦ φ x - φ x) = 0 := by
  simp

end LipConst

section LinearTiltLip

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Upper bound `lipConst (fun x ↦ f x - (f x + ε * uStar (x - x₀))) ≤ ENNReal.ofReal (ε * ‖uStar‖)`
for any linear perturbation of `f : X → ℝ` by `ε ≥ 0` and `uStar : StrongDual ℝ X`. -/
theorem lipConst_linear_tilt_le (f : X → ℝ) (x₀ : X) (uStar : StrongDual ℝ X) {ε : ℝ}
    (hε : 0 ≤ ε) :
    lipConst (fun x ↦ f x - (f x + ε * uStar (x - x₀))) ≤ ENNReal.ofReal (ε * ‖uStar‖) := by
  refine (lipConst_le_iff (mul_nonneg hε (norm_nonneg uStar))).2 fun u v ↦ ?_
  have hlin : uStar (u - x₀) - uStar (v - x₀) = uStar (u - v) := by
    rw [← map_sub]
    congr 1
    abel
  have hdiff :
      (f u - (f u + ε * uStar (u - x₀))) - (f v - (f v + ε * uStar (v - x₀))) =
        -(ε * uStar (u - v)) := by
    calc
      (f u - (f u + ε * uStar (u - x₀))) - (f v - (f v + ε * uStar (v - x₀)))
          = -(ε * (uStar (u - x₀) - uStar (v - x₀))) := by ring
      _ = -(ε * uStar (u - v)) := by rw [hlin]
  rw [hdiff, norm_neg, Real.norm_eq_abs, abs_mul, abs_of_nonneg hε, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using uStar.le_opNorm (u - v)) hε

end LinearTiltLip

section LocalPerturbSlope

variable {X : Type*} [NormedAddCommGroup X]

/-- Local perturbation slope of `f, g : X → ℝ` at `x₀ : X`, defined in `ℝ≥0∞` as the punctured
neighborhood `limsup` of `|(f x - g x) - (f x₀ - g x₀)| / ‖x - x₀‖` as `x → x₀` (`x ≠ x₀`). -/
def localPerturbSlope (f g : X → ℝ) (x₀ : X) : ℝ≥0∞ :=
  Filter.limsup
    (fun x ↦ ENNReal.ofReal (|(f x - g x) - (f x₀ - g x₀)| / ‖x - x₀‖))
    (𝓝[≠] x₀)

/-- Definitional formula for `localPerturbSlope`. -/
theorem localPerturbSlope_def (f g : X → ℝ) (x₀ : X) :
    localPerturbSlope f g x₀ =
      Filter.limsup
        (fun x ↦ ENNReal.ofReal (|(f x - g x) - (f x₀ - g x₀)| / ‖x - x₀‖))
        (𝓝[≠] x₀) :=
  rfl

/-- Symmetry of `localPerturbSlope f g x₀` under swapping `f` and `g`. -/
theorem localPerturbSlope_comm (f g : X → ℝ) (x₀ : X) :
    localPerturbSlope f g x₀ = localPerturbSlope g f x₀ := by
  rw [localPerturbSlope_def, localPerturbSlope_def]
  congr 1
  ext x
  have heq : (f x - g x) - (f x₀ - g x₀) = -((g x - f x) - (g x₀ - f x₀)) := by ring
  rw [heq, abs_neg]

/-- Global-to-local dominance: `localPerturbSlope f g x₀` never exceeds the global Lipschitz
constant `lipConst (fun x ↦ f x - g x)`. -/
theorem localPerturbSlope_le_lipConst (f g : X → ℝ) (x₀ : X) :
    localPerturbSlope f g x₀ ≤ lipConst (fun x ↦ f x - g x) := by
  rw [localPerturbSlope_def]
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ x₀)
  rw [lipConst_def, ← Real.norm_eq_abs]
  exact le_iSup₂ (f := fun (u : X) (v : {v : X // u ≠ v}) ↦
    ENNReal.ofReal (‖(f u - g u) - (f v.1 - g v.1)‖ / ‖u - v.1‖)) x ⟨x₀, hx⟩

/-- Any upper bound on `lipConst (fun x ↦ f x - g x)` bounds `localPerturbSlope f g x₀`. -/
theorem localPerturbSlope_le_of_lipConst_le {f g : X → ℝ} {x₀ : X} {C : ℝ≥0∞}
    (h : lipConst (fun x ↦ f x - g x) ≤ C) :
    localPerturbSlope f g x₀ ≤ C :=
  (localPerturbSlope_le_lipConst f g x₀).trans h

end LocalPerturbSlope

section LocalPerturbDirDeriv

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Upper bound
`localPerturbSlope f (fun x ↦ f x + ε * uStar (x - x₀)) x₀ ≤ ENNReal.ofReal (ε * ‖uStar‖)`
for a linear perturbation with `0 ≤ ε`. -/
theorem localPerturbSlope_linear_tilt_le (f : X → ℝ) (x₀ : X) (uStar : StrongDual ℝ X)
    {ε : ℝ} (hε : 0 ≤ ε) :
    localPerturbSlope f (fun x ↦ f x + ε * uStar (x - x₀)) x₀ ≤
      ENNReal.ofReal (ε * ‖uStar‖) :=
  localPerturbSlope_le_of_lipConst_le (lipConst_linear_tilt_le f x₀ uStar hε)

/-- Directional-derivative stability under small local perturbation slope: if `f` and `g` are
globally convex on `X` and `localPerturbSlope f g x₀ ≤ ENNReal.ofReal ε` with `0 ≤ ε`, then
`|TauCeti.rightDirDeriv f x₀ h - TauCeti.rightDirDeriv g x₀ h| ≤ ε` for every unit vector
`h ∈ Metric.sphere (0 : X) 1`. -/
theorem abs_rightDirDeriv_sub_le_of_localPerturbSlope_le {f g : X → ℝ} {x₀ : X} {ε : ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hg : ConvexOn ℝ Set.univ g) (hε : 0 ≤ ε)
    (hslope : localPerturbSlope f g x₀ ≤ ENNReal.ofReal ε)
    {h : X} (hh : h ∈ Metric.sphere (0 : X) 1) :
    |TauCeti.rightDirDeriv f x₀ h - TauCeti.rightDirDeriv g x₀ h| ≤ ε := by
  have hh_norm : ‖h‖ = 1 := by simpa using hh
  have hh_ne : h ≠ 0 := fun h0 ↦ by simp [h0] at hh_norm
  have hray : Tendsto (fun t : ℝ ↦ x₀ + t • h) (𝓝[>] (0 : ℝ)) (𝓝[≠] x₀) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hcont : Continuous (fun t : ℝ ↦ x₀ + t • h) := by fun_prop
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp [ht.ne', hh_ne]
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hεδ_pos : 0 < ε + δ := by linarith
  have hlt : localPerturbSlope f g x₀ < ENNReal.ofReal (ε + δ) :=
    hslope.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hεδ_pos).2 (by linarith))
  have hev_x : ∀ᶠ x in 𝓝[≠] x₀,
      ENNReal.ofReal (|(f x - g x) - (f x₀ - g x₀)| / ‖x - x₀‖) < ENNReal.ofReal (ε + δ) :=
    Filter.eventually_lt_of_limsup_lt hlt
  have hev_t : ∀ᶠ t : ℝ in 𝓝[>] 0,
      |(f (x₀ + t • h) - f x₀) / t - (g (x₀ + t • h) - g x₀) / t| ≤ ε + δ := by
    filter_upwards [hray.eventually hev_x, self_mem_nhdsWithin] with t ht (ht_pos : 0 < t)
    have hnorm_t : ‖(x₀ + t • h) - x₀‖ = t := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le, hh_norm, mul_one]
    rw [hnorm_t] at ht
    have hreal : |((f (x₀ + t • h) - g (x₀ + t • h)) - (f x₀ - g x₀))| / t < ε + δ :=
      (ENNReal.ofReal_lt_ofReal_iff hεδ_pos).1 ht
    have hquot :
        |(f (x₀ + t • h) - f x₀) / t - (g (x₀ + t • h) - g x₀) / t| =
          |((f (x₀ + t • h) - g (x₀ + t • h)) - (f x₀ - g x₀))| / t := by
      rw [← sub_div, abs_div, abs_of_pos ht_pos]
      congr 2
      ring
    exact hquot ▸ hreal.le
  have htend :
      Tendsto (fun t : ℝ ↦ |(f (x₀ + t • h) - f x₀) / t - (g (x₀ + t • h) - g x₀) / t|)
        (𝓝[>] 0) (𝓝 |TauCeti.rightDirDeriv f x₀ h - TauCeti.rightDirDeriv g x₀ h|) :=
    ((tendsto_rightDirDeriv hf x₀ h).sub (tendsto_rightDirDeriv hg x₀ h)).abs
  exact le_of_tendsto htend hev_t

end LocalPerturbDirDeriv

/-! ### Section 3: Single-function error bounds, moduli, primal slopes, and linear tilts -/

section SublevelZero

/-- Zero sublevel set `{x : X | f x ≤ 0}` of a real-valued function `f : X → ℝ`. -/
def sublevelZero {X : Type*} (f : X → ℝ) : Set X :=
  {x : X | f x ≤ 0}

/-- Definitional equality for `sublevelZero`. -/
theorem sublevelZero_def {X : Type*} (f : X → ℝ) :
    sublevelZero f = {x : X | f x ≤ 0} :=
  rfl

@[simp, grind =]
theorem mem_sublevelZero_iff {X : Type*} {f : X → ℝ} {x : X} :
    x ∈ sublevelZero f ↔ f x ≤ 0 :=
  Iff.rfl

/-- Complement membership in `sublevelZero f`: `x ∉ sublevelZero f` if and only if `0 < f x`. -/
theorem notMem_sublevelZero_iff {X : Type*} {f : X → ℝ} {x : X} :
    x ∉ sublevelZero f ↔ 0 < f x := by
  rw [mem_sublevelZero_iff, not_le]

/-- For a continuous function `f : X → ℝ`, the sublevel set `sublevelZero f` is closed. -/
theorem isClosed_sublevelZero {X : Type*} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f) :
    IsClosed (sublevelZero f) :=
  isClosed_le hf continuous_const

/-- Every boundary point of `sublevelZero f` for a continuous function `f : X → ℝ` satisfies
`f x = 0`. -/
theorem apply_eq_zero_of_mem_frontier_sublevelZero {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (hf : Continuous f) {x : X} (hx : x ∈ frontier (sublevelZero f)) :
    f x = 0 := by
  have hle : f x ≤ 0 := by
    have hxcl : x ∈ closure (sublevelZero f) := hx.1
    rwa [(isClosed_sublevelZero hf).closure_eq] at hxcl
  refine le_antisymm hle (not_lt.1 fun hlt ↦ hx.2 ?_)
  exact mem_interior.2 ⟨{y : X | f y < 0}, fun _ hy ↦ mem_sublevelZero_iff.2 (le_of_lt hy),
    isOpen_lt hf continuous_const, hlt⟩

end SublevelZero

section SingleErrorBounds

/-- Global error-bound property for `f : X → ℝ` on an extended pseudometric space: there exists
`c > 0` such that `ENNReal.ofReal c * Metric.infEDist x (sublevelZero f)` is bounded above by
`ENNReal.ofReal (max (f x) 0)` for all `x : X`, respecting `Metric.infEDist x ∅ = ⊤`. -/
def HasGlobalErrorBound {X : Type*} [PseudoEMetricSpace X] (f : X → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ x : X,
    ENNReal.ofReal c * Metric.infEDist x (sublevelZero f) ≤ ENNReal.ofReal (max (f x) 0)

/-- Definitional equality for `HasGlobalErrorBound`. -/
theorem hasGlobalErrorBound_def {X : Type*} [PseudoEMetricSpace X] (f : X → ℝ) :
    HasGlobalErrorBound f =
      (∃ c : ℝ, 0 < c ∧ ∀ x : X,
        ENNReal.ofReal c * Metric.infEDist x (sublevelZero f) ≤ ENNReal.ofReal (max (f x) 0)) :=
  rfl

@[simp, grind =]
theorem hasGlobalErrorBound_iff {X : Type*} [PseudoEMetricSpace X] {f : X → ℝ} :
    HasGlobalErrorBound f ↔
      ∃ c : ℝ, 0 < c ∧ ∀ x : X,
        ENNReal.ofReal c * Metric.infEDist x (sublevelZero f) ≤ ENNReal.ofReal (max (f x) 0) :=
  Iff.rfl

/-- Global error-bound modulus
`⨅_{f x > 0} ENNReal.ofReal (f x) / Metric.infEDist x (sublevelZero f)` of `f : X → ℝ`, valued in
`ℝ≥0∞`. -/
def globalErrorModulus {X : Type*} [PseudoEMetricSpace X] (f : X → ℝ) : ℝ≥0∞ :=
  ⨅ (x : X) (_ : 0 < f x), ENNReal.ofReal (f x) / Metric.infEDist x (sublevelZero f)

/-- Definitional equality for `globalErrorModulus`. -/
theorem globalErrorModulus_def {X : Type*} [PseudoEMetricSpace X] (f : X → ℝ) :
    globalErrorModulus f =
      ⨅ (x : X) (_ : 0 < f x), ENNReal.ofReal (f x) / Metric.infEDist x (sublevelZero f) :=
  rfl

/-- Local error-bound property for `f : X → ℝ` at `x₀ : X` on a pseudometric space: there exist
`c > 0` and `δ > 0` such that
`ENNReal.ofReal c * Metric.infEDist x (sublevelZero f) ≤ ENNReal.ofReal (max (f x) 0)` holds on
`Metric.ball x₀ δ`. -/
def HasLocalErrorBoundAt {X : Type*} [PseudoMetricSpace X] (f : X → ℝ) (x₀ : X) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Metric.ball x₀ δ,
    ENNReal.ofReal c * Metric.infEDist x (sublevelZero f) ≤ ENNReal.ofReal (max (f x) 0)

/-- Definitional equality for `HasLocalErrorBoundAt`. -/
theorem hasLocalErrorBoundAt_def {X : Type*} [PseudoMetricSpace X] (f : X → ℝ) (x₀ : X) :
    HasLocalErrorBoundAt f x₀ =
      (∃ c : ℝ, 0 < c ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Metric.ball x₀ δ,
        ENNReal.ofReal c * Metric.infEDist x (sublevelZero f) ≤ ENNReal.ofReal (max (f x) 0)) :=
  rfl

@[simp, grind =]
theorem hasLocalErrorBoundAt_iff {X : Type*} [PseudoMetricSpace X] {f : X → ℝ} {x₀ : X} :
    HasLocalErrorBoundAt f x₀ ↔
      ∃ c : ℝ, 0 < c ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Metric.ball x₀ δ,
        ENNReal.ofReal c * Metric.infEDist x (sublevelZero f) ≤ ENNReal.ofReal (max (f x) 0) :=
  Iff.rfl

/-- Local error-bound modulus of `f : X → ℝ` at `x₀ : X`, defined as the `liminf` in `ℝ≥0∞` of
`ENNReal.ofReal (f x) / Metric.infEDist x (sublevelZero f)` along `𝓝[{x | 0 < f x}] x₀`. -/
def localErrorModulus {X : Type*} [PseudoEMetricSpace X] (f : X → ℝ) (x₀ : X) : ℝ≥0∞ :=
  Filter.liminf
    (fun x ↦ ENNReal.ofReal (f x) / Metric.infEDist x (sublevelZero f))
    (𝓝[{x : X | 0 < f x}] x₀)

/-- Definitional equality for `localErrorModulus`. -/
theorem localErrorModulus_def {X : Type*} [PseudoEMetricSpace X] (f : X → ℝ) (x₀ : X) :
    localErrorModulus f x₀ =
      Filter.liminf
        (fun x ↦ ENNReal.ofReal (f x) / Metric.infEDist x (sublevelZero f))
        (𝓝[{x : X | 0 < f x}] x₀) :=
  rfl

/-- On a nonempty space, if `sublevelZero f = ∅`, then `globalErrorModulus f = 0` because
`Metric.infEDist x ∅ = ⊤` for any point `x : X`. -/
theorem globalErrorModulus_eq_zero_of_sublevelZero_eq_empty {X : Type*} [PseudoEMetricSpace X]
    [Nonempty X] {f : X → ℝ} (h : sublevelZero f = ∅) :
    globalErrorModulus f = 0 := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hx₀ : 0 < f x₀ := by
    rw [← notMem_sublevelZero_iff, h]
    exact notMem_empty x₀
  refine nonpos_iff_eq_zero.1 ?_
  rw [globalErrorModulus_def]
  exact (iInf₂_le x₀ hx₀).trans (by simp [h])

/-- For `0 < c`, `ENNReal.ofReal c ≤ globalErrorModulus f` holds if and only if
`ENNReal.ofReal c * Metric.infEDist x (sublevelZero f) ≤ ENNReal.ofReal (max (f x) 0)` holds for
every `x : X`. -/
theorem le_globalErrorModulus_iff {X : Type*} [PseudoEMetricSpace X] {f : X → ℝ} {c : ℝ}
    (hc : 0 < c) :
    ENNReal.ofReal c ≤ globalErrorModulus f ↔
      ∀ x : X, ENNReal.ofReal c * Metric.infEDist x (sublevelZero f) ≤
        ENNReal.ofReal (max (f x) 0) := by
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hc).ne'
  rw [globalErrorModulus_def, le_iInf₂_iff]
  constructor
  · intro h x
    by_cases hfx : 0 < f x
    · rw [max_eq_left hfx.le]
      rcases eq_or_ne (Metric.infEDist x (sublevelZero f)) ⊤ with htop | hne
      · exfalso
        have hle := h x hfx
        rw [htop, ENNReal.div_top, nonpos_iff_eq_zero] at hle
        exact hc0 hle
      · exact (ENNReal.le_div_iff_mul_le
          (Or.inr (ENNReal.ofReal_pos.2 hfx).ne') (Or.inl hne)).1 (h x hfx)
    · have hx : x ∈ sublevelZero f := not_lt.1 hfx
      simp [Metric.infEDist_zero_of_mem hx]
  · intro h x hfx
    have hx := h x
    rw [max_eq_left hfx.le] at hx
    exact (ENNReal.le_div_iff_mul_le
      (Or.inr (ENNReal.ofReal_pos.2 hfx).ne') (Or.inr ENNReal.ofReal_ne_top)).2 hx

/-- `HasGlobalErrorBound f` holds if and only if the global error-bound modulus
`globalErrorModulus f` is strictly positive. -/
theorem hasGlobalErrorBound_iff_pos_globalErrorModulus {X : Type*} [PseudoEMetricSpace X]
    {f : X → ℝ} :
    HasGlobalErrorBound f ↔ 0 < globalErrorModulus f := by
  rw [hasGlobalErrorBound_iff]
  constructor
  · rintro ⟨c, hc, hbound⟩
    exact (ENNReal.ofReal_pos.2 hc).trans_le ((le_globalErrorModulus_iff hc).2 hbound)
  · intro hpos
    set m : ℝ≥0∞ := min (globalErrorModulus f) 1
    have hm_pos : 0 < m := lt_min hpos zero_lt_one
    have hm_ne_top : m ≠ ⊤ := (lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top).ne
    have hc : 0 < m.toReal := ENNReal.toReal_pos hm_pos.ne' hm_ne_top
    refine ⟨m.toReal, hc, (le_globalErrorModulus_iff hc).1 ?_⟩
    rw [ENNReal.ofReal_toReal hm_ne_top]
    exact min_le_left _ _

/-- When `(sublevelZero f).Nonempty` and `0 ≤ c`, the `ℝ≥0∞` distance error-bound inequality is
equivalent to the real `Metric.infDist` inequality
`c * Metric.infDist x (sublevelZero f) ≤ max (f x) 0`. -/
theorem hasGlobalErrorBound_iff_infDist {X : Type*} [PseudoMetricSpace X] {f : X → ℝ}
    (hs : (sublevelZero f).Nonempty) {c : ℝ} (hc : 0 ≤ c) (x : X) :
    ENNReal.ofReal c * Metric.infEDist x (sublevelZero f) ≤ ENNReal.ofReal (max (f x) 0) ↔
      c * Metric.infDist x (sublevelZero f) ≤ max (f x) 0 := by
  have hed : Metric.infEDist x (sublevelZero f) =
      ENNReal.ofReal (Metric.infDist x (sublevelZero f)) := by
    rw [Metric.infDist, ENNReal.ofReal_toReal (Metric.infEDist_ne_top hs)]
  rw [hed, ← ENNReal.ofReal_mul hc, ENNReal.ofReal_le_ofReal_iff (le_max_right (f x) 0)]

/-- A local error bound with slope `c > 0` on `Metric.ball x₀ δ` (`δ > 0`) implies
`ENNReal.ofReal c ≤ localErrorModulus f x₀`. -/
theorem ofReal_le_localErrorModulus_of_ball {X : Type*} [PseudoMetricSpace X] {f : X → ℝ}
    {x₀ : X} {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (hball : ∀ x ∈ Metric.ball x₀ δ,
      ENNReal.ofReal c * Metric.infEDist x (sublevelZero f) ≤ ENNReal.ofReal (max (f x) 0)) :
    ENNReal.ofReal c ≤ localErrorModulus f x₀ := by
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hc).ne'
  rw [localErrorModulus_def]
  refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds x₀ hδ), self_mem_nhdsWithin]
    with x hx_ball (hfx : 0 < f x)
  have hx := hball x hx_ball
  rw [max_eq_left hfx.le] at hx
  rcases eq_or_ne (Metric.infEDist x (sublevelZero f)) ⊤ with htop | hne
  · exfalso
    rw [htop, ENNReal.mul_top hc0, top_le_iff] at hx
    exact ENNReal.ofReal_ne_top hx
  · exact (ENNReal.le_div_iff_mul_le
      (Or.inr (ENNReal.ofReal_pos.2 hfx).ne') (Or.inl hne)).2 hx

/-- `HasLocalErrorBoundAt f x₀` holds if and only if the local error-bound modulus
`localErrorModulus f x₀` is strictly positive. -/
theorem hasLocalErrorBoundAt_iff_pos_localErrorModulus {X : Type*} [PseudoMetricSpace X]
    {f : X → ℝ} {x₀ : X} :
    HasLocalErrorBoundAt f x₀ ↔ 0 < localErrorModulus f x₀ := by
  constructor
  · rintro ⟨c, hc, δ, hδ, hball⟩
    exact (ENNReal.ofReal_pos.2 hc).trans_le (ofReal_le_localErrorModulus_of_ball hc hδ hball)
  · intro hpos
    rw [localErrorModulus_def, Filter.liminf_eq, lt_sSup_iff] at hpos
    obtain ⟨a, ha_ev, ha_pos⟩ := hpos
    set m : ℝ≥0∞ := min a 1
    have hm_pos : 0 < m := lt_min ha_pos zero_lt_one
    have hm_ne_top : m ≠ ⊤ := (lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top).ne
    have hc : 0 < m.toReal := ENNReal.toReal_pos hm_pos.ne' hm_ne_top
    have hm_ev : ∀ᶠ x in 𝓝[{x : X | 0 < f x}] x₀,
        ENNReal.ofReal m.toReal ≤ ENNReal.ofReal (f x) / Metric.infEDist x (sublevelZero f) := by
      rw [ENNReal.ofReal_toReal hm_ne_top]
      exact ha_ev.mono fun _ hx ↦ (min_le_left a 1).trans hx
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hm_ev
    refine ⟨m.toReal, hc, δ, hδ, fun x hx_ball ↦ ?_⟩
    by_cases hfx : 0 < f x
    · rw [max_eq_left hfx.le]
      exact (ENNReal.le_div_iff_mul_le
        (Or.inr (ENNReal.ofReal_pos.2 hfx).ne')
        (Or.inr ENNReal.ofReal_ne_top)).1 (hsub ⟨hx_ball, hfx⟩)
    · have hx : x ∈ sublevelZero f := not_lt.1 hfx
      simp [Metric.infEDist_zero_of_mem hx]

end SingleErrorBounds

section PrimalSlopesAndTilts

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Steepest unit-sphere directional derivative `inf_{‖h‖ = 1} TauCeti.rightDirDeriv f x h` of
`f : X → ℝ` at `x : X`. -/
def minUnitDirDeriv (f : X → ℝ) (x : X) : ℝ :=
  sInf ((TauCeti.rightDirDeriv f x) '' Metric.sphere (0 : X) 1)

/-- Definitional equality for `minUnitDirDeriv`. -/
theorem minUnitDirDeriv_def (f : X → ℝ) (x : X) :
    minUnitDirDeriv f x = sInf ((TauCeti.rightDirDeriv f x) '' Metric.sphere (0 : X) 1) :=
  rfl

/-- Primal global slope `⨅_{f x > 0} ENNReal.ofReal (-minUnitDirDeriv f x)` of `f : X → ℝ`. -/
def primalGlobalSlope (f : X → ℝ) : ℝ≥0∞ :=
  ⨅ (x : X) (_ : 0 < f x), ENNReal.ofReal (-minUnitDirDeriv f x)

/-- Definitional equality for `primalGlobalSlope`. -/
theorem primalGlobalSlope_def (f : X → ℝ) :
    primalGlobalSlope f =
      ⨅ (x : X) (_ : 0 < f x), ENNReal.ofReal (-minUnitDirDeriv f x) :=
  rfl

/-- Primal local slope of `f : X → ℝ` at `x₀ : X`, defined as the `liminf` in `ℝ≥0∞` of
`ENNReal.ofReal (-minUnitDirDeriv f x)` along `𝓝[{x | 0 < f x}] x₀`. -/
def primalLocalSlope (f : X → ℝ) (x₀ : X) : ℝ≥0∞ :=
  Filter.liminf (fun x ↦ ENNReal.ofReal (-minUnitDirDeriv f x)) (𝓝[{x : X | 0 < f x}] x₀)

/-- Definitional equality for `primalLocalSlope`. -/
theorem primalLocalSlope_def (f : X → ℝ) (x₀ : X) :
    primalLocalSlope f x₀ =
      Filter.liminf (fun x ↦ ENNReal.ofReal (-minUnitDirDeriv f x)) (𝓝[{x : X | 0 < f x}] x₀) :=
  rfl

/-- Bundled continuous linear tilt `x ↦ f x + ε * uStar (x - x₀)` of `f : C(X, ℝ)` anchored at
`x₀ : X` along `uStar : StrongDual ℝ X` with amplitude `ε : ℝ`. -/
def linearTiltFun (f : C(X, ℝ)) (x₀ : X) (uStar : StrongDual ℝ X) (ε : ℝ) : C(X, ℝ) :=
  ⟨fun x ↦ f x + ε * uStar (x - x₀), by fun_prop⟩

/-- Definitional equality for `linearTiltFun`. -/
theorem linearTiltFun_def (f : C(X, ℝ)) (x₀ : X) (uStar : StrongDual ℝ X) (ε : ℝ) :
    linearTiltFun f x₀ uStar ε = ⟨fun x ↦ f x + ε * uStar (x - x₀), by fun_prop⟩ :=
  rfl

@[simp, grind =]
theorem linearTiltFun_apply (f : C(X, ℝ)) (x₀ : X) (uStar : StrongDual ℝ X) (ε : ℝ) (x : X) :
    linearTiltFun f x₀ uStar ε x = f x + ε * uStar (x - x₀) :=
  rfl

/-- Adding a continuous linear tilt preserves global convexity of `f : C(X, ℝ)`. -/
theorem convexOn_linearTiltFun {f : C(X, ℝ)} (hf : ConvexOn ℝ Set.univ (f : X → ℝ))
    (x₀ : X) (uStar : StrongDual ℝ X) (ε : ℝ) :
    ConvexOn ℝ Set.univ (linearTiltFun f x₀ uStar ε : X → ℝ) := by
  have hlin : ConvexOn ℝ Set.univ (fun x : X ↦ ε * uStar (x - x₀)) := by
    have heq : (fun x : X ↦ ε * uStar (x - x₀)) =
        (fun x : X ↦ (ε • uStar.toLinearMap) x) + fun _ : X ↦ -(ε * uStar x₀) := by
      ext x
      simp only [Pi.add_apply, map_sub, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
        smul_eq_mul]
      ring
    rw [heq]
    exact ((ε • uStar.toLinearMap).convexOn convex_univ).add (convexOn_const _ convex_univ)
  exact hf.add hlin

/-- Right directional derivative of `linearTiltFun f x₀ uStar ε` for a globally convex function
`f : C(X, ℝ)`: the directional derivative shifts additively by `ε * uStar h`. -/
theorem rightDirDeriv_linearTiltFun {f : C(X, ℝ)} (hf : ConvexOn ℝ Set.univ (f : X → ℝ))
    (x₀ : X) (uStar : StrongDual ℝ X) (ε : ℝ) (x h : X) :
    TauCeti.rightDirDeriv (linearTiltFun f x₀ uStar ε) x h =
      TauCeti.rightDirDeriv f x h + ε * uStar h := by
  have ht1 := tendsto_rightDirDeriv (convexOn_linearTiltFun hf x₀ uStar ε) x h
  have ht2 :
      Tendsto (fun t : ℝ ↦ (f (x + t • h) - f x) / t + ε * uStar h)
        (𝓝[>] 0) (𝓝 (TauCeti.rightDirDeriv f x h + ε * uStar h)) :=
    (tendsto_rightDirDeriv hf x h).add tendsto_const_nhds
  refine tendsto_nhds_unique ht1 (ht2.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp only [linearTiltFun_apply]
  have hsub : uStar (x + t • h - x₀) - uStar (x - x₀) = t * uStar h := by
    rw [← map_sub, show (x + t • h - x₀) - (x - x₀) = t • h by abel, map_smul, smul_eq_mul]
  calc
    (f (x + t • h) - f x) / t + ε * uStar h
        = ((f (x + t • h) - f x) + ε * (t * uStar h)) / t := by
            field_simp [ht.ne']
    _ = ((f (x + t • h) - f x) + ε * (uStar (x + t • h - x₀) - uStar (x - x₀))) / t := by
          rw [← hsub]
    _ = ((f (x + t • h) + ε * uStar (x + t • h - x₀)) - (f x + ε * uStar (x - x₀))) / t := by
          ring

/-- On any nontrivial real normed space `X`, the unit sphere `Metric.sphere (0 : X) 1` is
nonempty. -/
theorem nonempty_unitSphere [Nontrivial X] : (Metric.sphere (0 : X) 1).Nonempty := by
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
  refine ⟨(‖v‖⁻¹) • v, ?_⟩
  simp [norm_smul, inv_mul_cancel₀ hv_pos.ne']

/-- When `f : X → ℝ` is globally convex and continuous at `x : X`, its directional derivatives
over the unit sphere `Metric.sphere (0 : X) 1` are bounded below. -/
theorem bddBelow_rightDirDeriv_unitSphere {f : X → ℝ} {x : X} (hf : ConvexOn ℝ Set.univ f)
    (hcont : ContinuousAt f x) :
    BddBelow ((TauCeti.rightDirDeriv f x) '' Metric.sphere (0 : X) 1) := by
  obtain ⟨xStar, hxStar⟩ := nonempty_subdifferential_of_continuousAt hf hcont
  refine ⟨-‖xStar‖, ?_⟩
  rintro _ ⟨h, hh, rfl⟩
  have hh_norm : ‖h‖ = 1 := by simpa using hh
  have hle := (mem_subdifferential_iff_forall_le_rightDirDeriv hf).1 hxStar h
  have hdual : -‖xStar‖ ≤ xStar h := by
    have hnorm : |xStar h| ≤ ‖xStar‖ := by
      simpa [Real.norm_eq_abs, hh_norm] using xStar.le_opNorm h
    exact (neg_le_neg hnorm).trans (neg_abs_le (xStar h))
  exact hdual.trans hle

/-- Every unit-sphere directional derivative bounds `minUnitDirDeriv f x` from above when `f` is
globally convex and continuous at `x`. -/
theorem minUnitDirDeriv_le_rightDirDeriv {f : X → ℝ} {x h : X} (hf : ConvexOn ℝ Set.univ f)
    (hcont : ContinuousAt f x) (hh : h ∈ Metric.sphere (0 : X) 1) :
    minUnitDirDeriv f x ≤ TauCeti.rightDirDeriv f x h :=
  csInf_le (bddBelow_rightDirDeriv_unitSphere hf hcont) ⟨h, hh, rfl⟩

/-- On a nontrivial real normed space, for globally convex `f : X → ℝ` continuous at `x`,
`c ≤ minUnitDirDeriv f x` if and only if `c ≤ TauCeti.rightDirDeriv f x h` for every unit vector
`h ∈ Metric.sphere (0 : X) 1`. -/
theorem le_minUnitDirDeriv_iff [Nontrivial X] {f : X → ℝ} {x : X} {c : ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hcont : ContinuousAt f x) :
    c ≤ minUnitDirDeriv f x ↔
      ∀ h ∈ Metric.sphere (0 : X) 1, c ≤ TauCeti.rightDirDeriv f x h := by
  refine ⟨fun hc h hh ↦ hc.trans (minUnitDirDeriv_le_rightDirDeriv hf hcont hh), fun hc ↦ ?_⟩
  rw [minUnitDirDeriv_def]
  refine le_csInf (nonempty_unitSphere.image _) ?_
  rintro _ ⟨h, hh, rfl⟩
  exact hc h hh

/-- First-order radial growth inequality `minUnitDirDeriv f x * ‖y - x‖ ≤ f y - f x` for any
globally convex function `f : X → ℝ` continuous at `x`. -/
theorem minUnitDirDeriv_mul_norm_le_sub {f : X → ℝ} {x : X} (hf : ConvexOn ℝ Set.univ f)
    (hcont : ContinuousAt f x) (y : X) :
    minUnitDirDeriv f x * ‖y - x‖ ≤ f y - f x := by
  by_cases hyx : y = x
  · simp [hyx]
  · have hpos : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hyx)
    set u : X := (‖y - x‖⁻¹) • (y - x)
    have hu : u ∈ Metric.sphere (0 : X) 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ hpos.ne']
    have hmin := minUnitDirDeriv_le_rightDirDeriv hf hcont hu
    have hmul := mul_le_mul_of_nonneg_right hmin hpos.le
    have hhom : TauCeti.rightDirDeriv f x u * ‖y - x‖ = TauCeti.rightDirDeriv f x (y - x) := by
      rw [mul_comm, ← TauCeti.rightDirDeriv_smul_of_nonneg f x u hpos.le,
        smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    exact (hmul.trans_eq hhom).trans (rightDirDeriv_le_sub hf x y)

/-- Stability of `minUnitDirDeriv` under small `localPerturbSlope` on a nontrivial real normed
space when both `f` and `g` are globally convex and continuous at `x₀`. -/
theorem abs_minUnitDirDeriv_sub_le_of_localPerturbSlope_le [Nontrivial X] {f g : X → ℝ}
    {x₀ : X} {ε : ℝ} (hf : ConvexOn ℝ Set.univ f) (hcont_f : ContinuousAt f x₀)
    (hg : ConvexOn ℝ Set.univ g) (hcont_g : ContinuousAt g x₀) (hε : 0 ≤ ε)
    (hslope : localPerturbSlope f g x₀ ≤ ENNReal.ofReal ε) :
    |minUnitDirDeriv f x₀ - minUnitDirDeriv g x₀| ≤ ε := by
  have hgf : minUnitDirDeriv g x₀ - ε ≤ minUnitDirDeriv f x₀ := by
    refine (le_minUnitDirDeriv_iff hf hcont_f).2 fun h hh ↦ ?_
    have hbd := (abs_sub_le_iff.1
      (abs_rightDirDeriv_sub_le_of_localPerturbSlope_le hf hg hε hslope hh)).2
    linarith [minUnitDirDeriv_le_rightDirDeriv hg hcont_g hh]
  have hfg : minUnitDirDeriv f x₀ - ε ≤ minUnitDirDeriv g x₀ := by
    refine (le_minUnitDirDeriv_iff hg hcont_g).2 fun h hh ↦ ?_
    have hbd := (abs_sub_le_iff.1
      (abs_rightDirDeriv_sub_le_of_localPerturbSlope_le hf hg hε hslope hh)).1
    linarith [minUnitDirDeriv_le_rightDirDeriv hf hcont_f hh]
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

end PrimalSlopesAndTilts

/-! ### Section 3: Semi-infinite convex constraint system carriers and equivalence bridges -/

section SystemTopological

variable {T X : Type*} [TopologicalSpace T] [TopologicalSpace X]

/-- Component slice `f_t = F(t, ·) : C(X, ℝ)` of a continuous semi-infinite constraint family
`F : C(T × X, ℝ)` at parameter `t : T`. -/
def constraintSlice (F : C(T × X, ℝ)) (t : T) : C(X, ℝ) :=
  F.comp (.prodMk (.const X t) (.id X))

/-- Definitional equality for `constraintSlice`. -/
theorem constraintSlice_def (F : C(T × X, ℝ)) (t : T) :
    constraintSlice F t = F.comp (.prodMk (.const X t) (.id X)) :=
  rfl

@[simp, grind =]
theorem constraintSlice_apply (F : C(T × X, ℝ)) (t : T) (x : X) :
    constraintSlice F t x = F (t, x) :=
  rfl

/-- Solution set `{x : X | ∀ t : T, F (t, x) ≤ 0}` of a semi-infinite constraint system
`F : C(T × X, ℝ)`. -/
def systemSolSet (F : C(T × X, ℝ)) : Set X :=
  {x : X | ∀ t : T, F (t, x) ≤ 0}

/-- Definitional equality for `systemSolSet`. -/
theorem systemSolSet_def (F : C(T × X, ℝ)) :
    systemSolSet F = {x : X | ∀ t : T, F (t, x) ≤ 0} :=
  rfl

@[simp, grind =]
theorem mem_systemSolSet_iff {F : C(T × X, ℝ)} {x : X} :
    x ∈ systemSolSet F ↔ ∀ t : T, F (t, x) ≤ 0 :=
  Iff.rfl

/-- The solution set `systemSolSet F` of a continuous constraint family `F : C(T × X, ℝ)` is
closed. -/
theorem isClosed_systemSolSet (F : C(T × X, ℝ)) : IsClosed (systemSolSet F) := by
  have heq : systemSolSet F = ⋂ t : T, {x : X | constraintSlice F t x ≤ 0} := by
    ext x
    simp
  rw [heq]
  exact isClosed_iInter fun t ↦ isClosed_le (constraintSlice F t).continuous continuous_const

/-- Pointwise supremum constraint function
`x ↦ Optimization.supEnvelope Set.univ (fun t y ↦ F (t, y)) x` associated with `F : C(T × X, ℝ)`. -/
def maxConstraintFun (F : C(T × X, ℝ)) : X → ℝ :=
  Optimization.supEnvelope Set.univ (fun t x ↦ F (t, x))

/-- Definitional equality for `maxConstraintFun`. -/
theorem maxConstraintFun_def (F : C(T × X, ℝ)) :
    maxConstraintFun F = Optimization.supEnvelope Set.univ (fun t x ↦ F (t, x)) :=
  rfl

/-- Pointwise `sSup` formula for `maxConstraintFun F x`. -/
theorem maxConstraintFun_apply_eq_sSup (F : C(T × X, ℝ)) (x : X) :
    maxConstraintFun F x = sSup ((fun t : T ↦ F (t, x)) '' Set.univ) := by
  rw [maxConstraintFun_def, Optimization.supEnvelope_def]

/-- Active index set `{t : T | F (t, x) = maxConstraintFun F x}` attaining the maximum constraint
at `x : X`, defined via `Optimization.activeSupSet`. -/
def systemActiveSet (F : C(T × X, ℝ)) (x : X) : Set T :=
  Optimization.activeSupSet Set.univ (fun t y ↦ F (t, y)) x

/-- Definitional equality for `systemActiveSet`. -/
theorem systemActiveSet_def (F : C(T × X, ℝ)) (x : X) :
    systemActiveSet F x = Optimization.activeSupSet Set.univ (fun t y ↦ F (t, y)) x :=
  rfl

@[simp, grind =]
theorem mem_systemActiveSet_iff {F : C(T × X, ℝ)} {x : X} {t : T} :
    t ∈ systemActiveSet F x ↔ F (t, x) = maxConstraintFun F x := by
  rw [systemActiveSet_def, Optimization.mem_activeSupSet_iff, maxConstraintFun_def]
  simp

private lemma continuousOn_paramSlice (F : C(T × X, ℝ)) (x : X) :
    ContinuousOn (fun t : T ↦ F (t, x)) Set.univ := by
  have hcont : Continuous (fun t : T ↦ F (t, x)) := by fun_prop
  exact hcont.continuousOn

/-- Over a compact index space `T`, every constraint slice `F (t, x)` is bounded above by
`maxConstraintFun F x`. -/
theorem le_maxConstraintFun [CompactSpace T] (F : C(T × X, ℝ)) (t : T) (x : X) :
    F (t, x) ≤ maxConstraintFun F x := by
  rw [maxConstraintFun_def]
  exact Optimization.le_supEnvelope (Φ := fun t y ↦ F (t, y)) (x := x) isCompact_univ
    (continuousOn_paramSlice F x) (mem_univ t)

/-- Over a compact index space `T`, the active index set `systemActiveSet F x` is compact for
every `x : X`. -/
theorem isCompact_systemActiveSet [CompactSpace T] (F : C(T × X, ℝ)) (x : X) :
    IsCompact (systemActiveSet F x) :=
  Optimization.isCompact_activeSupSet (Φ := fun t y ↦ F (t, y)) (x := x) isCompact_univ
    (continuousOn_paramSlice F x)

/-- Over a nonempty compact index space `T`, `maxConstraintFun F x ≤ b` holds if and only if
`F (t, x) ≤ b` for all `t : T`. -/
theorem maxConstraintFun_le_iff [CompactSpace T] [Nonempty T] (F : C(T × X, ℝ)) (x : X) {b : ℝ} :
    maxConstraintFun F x ≤ b ↔ ∀ t : T, F (t, x) ≤ b := by
  rw [maxConstraintFun_def, Optimization.supEnvelope_le_iff (Φ := fun t y ↦ F (t, y)) (x := x)
    univ_nonempty isCompact_univ (continuousOn_paramSlice F x)]
  simp

/-- Over a nonempty compact index space `T`, `maxConstraintFun F x` is attained at some `t : T`. -/
theorem exists_apply_eq_maxConstraintFun [CompactSpace T] [Nonempty T] (F : C(T × X, ℝ)) (x : X) :
    ∃ t : T, F (t, x) = maxConstraintFun F x := by
  rw [maxConstraintFun_def]
  simpa using Optimization.exists_mem_supEnvelope_eq (Φ := fun t y ↦ F (t, y)) (x := x)
    univ_nonempty isCompact_univ (continuousOn_paramSlice F x)

/-- Over a nonempty compact index space `T`, `systemActiveSet F x` is nonempty for every
`x : X`. -/
theorem nonempty_systemActiveSet [CompactSpace T] [Nonempty T] (F : C(T × X, ℝ)) (x : X) :
    (systemActiveSet F x).Nonempty :=
  Optimization.nonempty_activeSupSet (Φ := fun t y ↦ F (t, y)) (x := x) univ_nonempty
    isCompact_univ (continuousOn_paramSlice F x)

/-- Over a nonempty compact index space `T`, the pointwise maximum `maxConstraintFun F` of any
jointly continuous family `F : C(T × X, ℝ)` is continuous on `X`. -/
theorem continuous_maxConstraintFun [CompactSpace T] [Nonempty T] (F : C(T × X, ℝ)) :
    Continuous (maxConstraintFun F) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨t₀, ht₀⟩ := exists_apply_eq_maxConstraintFun F x₀
  have hlo : ∀ᶠ x in 𝓝 x₀, maxConstraintFun F x₀ - ε < maxConstraintFun F x := by
    have ht₀_cont : ContinuousAt (fun x : X ↦ F (t₀, x)) x₀ :=
      (constraintSlice F t₀).continuous.continuousAt
    have hlt₀ : F (t₀, x₀) - ε < F (t₀, x₀) := by linarith
    filter_upwards [ht₀_cont.eventually (Ioi_mem_nhds hlt₀)] with x
      (hx : F (t₀, x₀) - ε < F (t₀, x))
    rw [← ht₀]
    exact hx.trans_le (le_maxConstraintFun F t₀ x)
  have hhi : ∀ᶠ x in 𝓝 x₀, maxConstraintFun F x < maxConstraintFun F x₀ + ε := by
    have hhalf : 0 < ε / 2 := half_pos hε
    have htube : ∀ t ∈ (Set.univ : Set T), ∀ᶠ z : X × T in 𝓝 (x₀, t),
        F (z.2, z.1) ≤ maxConstraintFun F x₀ + ε / 2 := by
      intro t _
      have hswap : ContinuousAt (fun z : X × T ↦ F (z.2, z.1)) (x₀, t) :=
        (F.continuous.comp continuous_swap).continuousAt
      have hlt : F (t, x₀) < maxConstraintFun F x₀ + ε / 2 := by
        linarith [le_maxConstraintFun F t x₀]
      exact (hswap.eventually (Iio_mem_nhds hlt)).mono fun _ (hz : F _ < _) ↦ hz.le
    filter_upwards [isCompact_univ.eventually_forall_of_forall_eventually
      (P := fun y s ↦ F (s, y) ≤ maxConstraintFun F x₀ + ε / 2) htube] with x hx
    have hle : maxConstraintFun F x ≤ maxConstraintFun F x₀ + ε / 2 :=
      (maxConstraintFun_le_iff F x).2 fun t ↦ hx t (mem_univ t)
    linarith
  filter_upwards [hlo, hhi] with x hx_lo hx_hi
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Bundled continuous supremum constraint `maxConstraint F : C(X, ℝ)` over a nonempty compact
index space `T`. -/
def maxConstraint [CompactSpace T] [Nonempty T] (F : C(T × X, ℝ)) : C(X, ℝ) :=
  ⟨maxConstraintFun F, continuous_maxConstraintFun F⟩

/-- Definitional equality for `maxConstraint`. -/
theorem maxConstraint_def [CompactSpace T] [Nonempty T] (F : C(T × X, ℝ)) :
    maxConstraint F = ⟨maxConstraintFun F, continuous_maxConstraintFun F⟩ :=
  rfl

/-- Coercion of `maxConstraint F` to a bare function equals `maxConstraintFun F`. -/
theorem coe_maxConstraint [CompactSpace T] [Nonempty T] (F : C(T × X, ℝ)) :
    (maxConstraint F : X → ℝ) = maxConstraintFun F :=
  rfl

@[simp, grind =]
theorem maxConstraint_apply [CompactSpace T] [Nonempty T] (F : C(T × X, ℝ)) (x : X) :
    maxConstraint F x = maxConstraintFun F x :=
  rfl

/-- Equivalence of solution sets over a nonempty compact index space `T`:
`systemSolSet F = sublevelZero (maxConstraintFun F)`. -/
theorem systemSolSet_eq_sublevelZero [CompactSpace T] [Nonempty T] (F : C(T × X, ℝ)) :
    systemSolSet F = sublevelZero (maxConstraintFun F) := by
  ext x
  rw [mem_systemSolSet_iff, mem_sublevelZero_iff, maxConstraintFun_le_iff]

/-- Over a nonempty compact index space `T`, `x ∉ systemSolSet F` holds if and only if
`0 < maxConstraintFun F x`. -/
theorem notMem_systemSolSet_iff_pos [CompactSpace T] [Nonempty T] {F : C(T × X, ℝ)} {x : X} :
    x ∉ systemSolSet F ↔ 0 < maxConstraintFun F x := by
  rw [systemSolSet_eq_sublevelZero, notMem_sublevelZero_iff]

/-- Over a nonempty compact index space `T`, every boundary point `x ∈ frontier (systemSolSet F)`
satisfies `maxConstraintFun F x = 0`. -/
theorem apply_eq_zero_of_mem_frontier_systemSolSet [CompactSpace T] [Nonempty T]
    {F : C(T × X, ℝ)} {x : X} (hx : x ∈ frontier (systemSolSet F)) :
    maxConstraintFun F x = 0 := by
  rw [systemSolSet_eq_sublevelZero] at hx
  exact apply_eq_zero_of_mem_frontier_sublevelZero (continuous_maxConstraintFun F) hx

end SystemTopological

section SystemConvex

variable {T X : Type*} [TopologicalSpace T] [CompactSpace T] [Nonempty T]
  [AddCommMonoid X] [Module ℝ X] [TopologicalSpace X]

/-- When every slice `constraintSlice F t` is convex on `X`, the bundled supremum constraint
`maxConstraint F` is convex on `X`. -/
theorem convexOn_maxConstraint {F : C(T × X, ℝ)}
    (hconv : ∀ t : T, ConvexOn ℝ Set.univ (constraintSlice F t)) :
    ConvexOn ℝ Set.univ (maxConstraint F : X → ℝ) := by
  rw [coe_maxConstraint, maxConstraintFun_def]
  exact Optimization.convexOn_supEnvelope convex_univ univ_nonempty isCompact_univ
    (fun t _ ↦ hconv t) fun x _ ↦ continuousOn_paramSlice F x

end SystemConvex

section SystemErrorBounds

/-- Global error-bound property for a semi-infinite constraint system `F : C(T × X, ℝ)`: there
exists `c > 0` such that `ENNReal.ofReal c * Metric.infEDist x (systemSolSet F)` is bounded above
by `ENNReal.ofReal (max (maxConstraintFun F x) 0)` for all `x : X`. -/
def SystemHasGlobalErrorBound {T X : Type*} [TopologicalSpace T] [PseudoEMetricSpace X]
    (F : C(T × X, ℝ)) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ x : X,
    ENNReal.ofReal c * Metric.infEDist x (systemSolSet F) ≤
      ENNReal.ofReal (max (maxConstraintFun F x) 0)

/-- Definitional equality for `SystemHasGlobalErrorBound`. -/
theorem systemHasGlobalErrorBound_def {T X : Type*} [TopologicalSpace T] [PseudoEMetricSpace X]
    (F : C(T × X, ℝ)) :
    SystemHasGlobalErrorBound F =
      (∃ c : ℝ, 0 < c ∧ ∀ x : X,
        ENNReal.ofReal c * Metric.infEDist x (systemSolSet F) ≤
          ENNReal.ofReal (max (maxConstraintFun F x) 0)) :=
  rfl

/-- Global error-bound modulus of a semi-infinite constraint system `F : C(T × X, ℝ)`, defined in
`ℝ≥0∞` over `x ∉ systemSolSet F`. -/
def systemGlobalErrorModulus {T X : Type*} [TopologicalSpace T] [PseudoEMetricSpace X]
    (F : C(T × X, ℝ)) : ℝ≥0∞ :=
  ⨅ (x : X) (_ : x ∉ systemSolSet F),
    ENNReal.ofReal (maxConstraintFun F x) / Metric.infEDist x (systemSolSet F)

/-- Definitional equality for `systemGlobalErrorModulus`. -/
theorem systemGlobalErrorModulus_def {T X : Type*} [TopologicalSpace T] [PseudoEMetricSpace X]
    (F : C(T × X, ℝ)) :
    systemGlobalErrorModulus F =
      ⨅ (x : X) (_ : x ∉ systemSolSet F),
        ENNReal.ofReal (maxConstraintFun F x) / Metric.infEDist x (systemSolSet F) :=
  rfl

/-- Local error-bound property for a semi-infinite constraint system `F : C(T × X, ℝ)` at `x₀ : X`
on a pseudometric space. -/
def SystemHasLocalErrorBoundAt {T X : Type*} [TopologicalSpace T] [PseudoMetricSpace X]
    (F : C(T × X, ℝ)) (x₀ : X) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Metric.ball x₀ δ,
    ENNReal.ofReal c * Metric.infEDist x (systemSolSet F) ≤
      ENNReal.ofReal (max (maxConstraintFun F x) 0)

/-- Definitional equality for `SystemHasLocalErrorBoundAt`. -/
theorem systemHasLocalErrorBoundAt_def {T X : Type*} [TopologicalSpace T] [PseudoMetricSpace X]
    (F : C(T × X, ℝ)) (x₀ : X) :
    SystemHasLocalErrorBoundAt F x₀ =
      (∃ c : ℝ, 0 < c ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Metric.ball x₀ δ,
        ENNReal.ofReal c * Metric.infEDist x (systemSolSet F) ≤
          ENNReal.ofReal (max (maxConstraintFun F x) 0)) :=
  rfl

/-- Local error-bound modulus of a semi-infinite constraint system `F : C(T × X, ℝ)` at `x₀ : X`,
defined as the `liminf` in `ℝ≥0∞` along `𝓝[(systemSolSet F)ᶜ] x₀`. -/
def systemLocalErrorModulus {T X : Type*} [TopologicalSpace T] [PseudoEMetricSpace X]
    (F : C(T × X, ℝ)) (x₀ : X) : ℝ≥0∞ :=
  Filter.liminf
    (fun x ↦ ENNReal.ofReal (maxConstraintFun F x) / Metric.infEDist x (systemSolSet F))
    (𝓝[(systemSolSet F)ᶜ] x₀)

/-- Definitional equality for `systemLocalErrorModulus`. -/
theorem systemLocalErrorModulus_def {T X : Type*} [TopologicalSpace T] [PseudoEMetricSpace X]
    (F : C(T × X, ℝ)) (x₀ : X) :
    systemLocalErrorModulus F x₀ =
      Filter.liminf
        (fun x ↦ ENNReal.ofReal (maxConstraintFun F x) / Metric.infEDist x (systemSolSet F))
        (𝓝[(systemSolSet F)ᶜ] x₀) :=
  rfl

/-- Over a nonempty compact index space `T`, `SystemHasGlobalErrorBound F` is equivalent to the
single-function property `HasGlobalErrorBound (maxConstraintFun F)`. -/
theorem systemHasGlobalErrorBound_iff {T X : Type*} [TopologicalSpace T] [CompactSpace T]
    [Nonempty T] [PseudoEMetricSpace X] {F : C(T × X, ℝ)} :
    SystemHasGlobalErrorBound F ↔ HasGlobalErrorBound (maxConstraintFun F) := by
  rw [systemHasGlobalErrorBound_def, hasGlobalErrorBound_def, systemSolSet_eq_sublevelZero]

/-- Over a nonempty compact index space `T`, `systemGlobalErrorModulus F` equals the
single-function modulus `globalErrorModulus (maxConstraintFun F)`. -/
theorem systemGlobalErrorModulus_eq_globalErrorModulus {T X : Type*} [TopologicalSpace T]
    [CompactSpace T] [Nonempty T] [PseudoEMetricSpace X] (F : C(T × X, ℝ)) :
    systemGlobalErrorModulus F = globalErrorModulus (maxConstraintFun F) := by
  rw [systemGlobalErrorModulus_def, globalErrorModulus_def, systemSolSet_eq_sublevelZero]
  refine iInf_congr fun x ↦ iInf_congr_Prop notMem_sublevelZero_iff fun _ ↦ rfl

/-- Over a nonempty compact index space `T`, `SystemHasLocalErrorBoundAt F x₀` is equivalent to
the single-function property `HasLocalErrorBoundAt (maxConstraintFun F) x₀`. -/
theorem systemHasLocalErrorBoundAt_iff {T X : Type*} [TopologicalSpace T] [CompactSpace T]
    [Nonempty T] [PseudoMetricSpace X] {F : C(T × X, ℝ)} {x₀ : X} :
    SystemHasLocalErrorBoundAt F x₀ ↔ HasLocalErrorBoundAt (maxConstraintFun F) x₀ := by
  rw [systemHasLocalErrorBoundAt_def, hasLocalErrorBoundAt_def, systemSolSet_eq_sublevelZero]

/-- Over a nonempty compact index space `T`, `systemLocalErrorModulus F x₀` equals the
single-function modulus `localErrorModulus (maxConstraintFun F) x₀`. -/
theorem systemLocalErrorModulus_eq_localErrorModulus {T X : Type*} [TopologicalSpace T]
    [CompactSpace T] [Nonempty T] [PseudoEMetricSpace X] (F : C(T × X, ℝ)) (x₀ : X) :
    systemLocalErrorModulus F x₀ = localErrorModulus (maxConstraintFun F) x₀ := by
  have hcompl : (systemSolSet F)ᶜ = {x : X | 0 < maxConstraintFun F x} := by
    ext x
    exact notMem_systemSolSet_iff_pos
  rw [systemLocalErrorModulus_def, localErrorModulus_def, hcompl, systemSolSet_eq_sublevelZero]

end SystemErrorBounds

section SystemMinimaxAndTilt

variable {T X : Type*} [TopologicalSpace T] [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Minimax directional-derivative value
`inf_{‖h‖ = 1} sup_{t ∈ systemActiveSet F x} TauCeti.rightDirDeriv (constraintSlice F t) x h`
associated with `F : C(T × X, ℝ)` at `x : X`. -/
def systemMinimaxVal (F : C(T × X, ℝ)) (x : X) : ℝ :=
  sInf ((fun h : X ↦
    sSup ((fun t : T ↦ TauCeti.rightDirDeriv (constraintSlice F t) x h) ''
      systemActiveSet F x)) '' Metric.sphere (0 : X) 1)

/-- Definitional equality for `systemMinimaxVal`. -/
theorem systemMinimaxVal_def (F : C(T × X, ℝ)) (x : X) :
    systemMinimaxVal F x =
      sInf ((fun h : X ↦
        sSup ((fun t : T ↦ TauCeti.rightDirDeriv (constraintSlice F t) x h) ''
          systemActiveSet F x)) '' Metric.sphere (0 : X) 1) :=
  rfl

/-- Uniform continuous linear perturbation `(t, x) ↦ F (t, x) + ε * uStar (x - x₀)` of all
component constraints in `F : C(T × X, ℝ)`. -/
def systemLinearTilt (F : C(T × X, ℝ)) (x₀ : X) (uStar : StrongDual ℝ X) (ε : ℝ) : C(T × X, ℝ) :=
  ⟨fun p ↦ F p + ε * uStar (p.2 - x₀), by fun_prop⟩

/-- Definitional equality for `systemLinearTilt`. -/
theorem systemLinearTilt_def (F : C(T × X, ℝ)) (x₀ : X) (uStar : StrongDual ℝ X) (ε : ℝ) :
    systemLinearTilt F x₀ uStar ε = ⟨fun p ↦ F p + ε * uStar (p.2 - x₀), by fun_prop⟩ :=
  rfl

@[simp, grind =]
theorem systemLinearTilt_apply (F : C(T × X, ℝ)) (x₀ : X) (uStar : StrongDual ℝ X) (ε : ℝ)
    (p : T × X) :
    systemLinearTilt F x₀ uStar ε p = F p + ε * uStar (p.2 - x₀) :=
  rfl

@[simp, grind =]
theorem constraintSlice_systemLinearTilt (F : C(T × X, ℝ)) (x₀ : X) (uStar : StrongDual ℝ X)
    (ε : ℝ) (t : T) :
    constraintSlice (systemLinearTilt F x₀ uStar ε) t =
      linearTiltFun (constraintSlice F t) x₀ uStar ε := by
  ext x
  simp

/-- Pointwise identity
`maxConstraintFun (systemLinearTilt F x₀ uStar ε) x = maxConstraintFun F x + ε * uStar (x - x₀)`
over a nonempty compact index space `T`. -/
theorem maxConstraintFun_systemLinearTilt [CompactSpace T] [Nonempty T] (F : C(T × X, ℝ))
    (x₀ : X) (uStar : StrongDual ℝ X) (ε : ℝ) (x : X) :
    maxConstraintFun (systemLinearTilt F x₀ uStar ε) x =
      maxConstraintFun F x + ε * uStar (x - x₀) := by
  refine le_antisymm ?_ ?_
  · refine (maxConstraintFun_le_iff _ x).2 fun t ↦ ?_
    simp only [systemLinearTilt_apply]
    linarith [le_maxConstraintFun F t x]
  · obtain ⟨t₀, ht₀⟩ := exists_apply_eq_maxConstraintFun F x
    rw [← ht₀]
    simpa [systemLinearTilt_apply] using
      le_maxConstraintFun (systemLinearTilt F x₀ uStar ε) t₀ x

/-- Bundled identity
`maxConstraint (systemLinearTilt F x₀ uStar ε) = linearTiltFun (maxConstraint F) x₀ uStar ε`
over a nonempty compact index space `T`. -/
@[simp, grind =]
theorem maxConstraint_systemLinearTilt [CompactSpace T] [Nonempty T] (F : C(T × X, ℝ))
    (x₀ : X) (uStar : StrongDual ℝ X) (ε : ℝ) :
    maxConstraint (systemLinearTilt F x₀ uStar ε) =
      linearTiltFun (maxConstraint F) x₀ uStar ε := by
  ext x
  exact maxConstraintFun_systemLinearTilt F x₀ uStar ε x

/-- Adding a uniform linear perturbation in `x` leaves the active parameter set unchanged at every
`x : X` when `T` is nonempty and compact. -/
@[simp, grind =]
theorem systemActiveSet_systemLinearTilt [CompactSpace T] [Nonempty T] (F : C(T × X, ℝ))
    (x₀ : X) (uStar : StrongDual ℝ X) (ε : ℝ) (x : X) :
    systemActiveSet (systemLinearTilt F x₀ uStar ε) x = systemActiveSet F x := by
  ext t
  simp only [mem_systemActiveSet_iff, maxConstraintFun_systemLinearTilt,
    systemLinearTilt_apply, add_left_inj]

end SystemMinimaxAndTilt

end Papers.arxiv_2302_02279

end

end
