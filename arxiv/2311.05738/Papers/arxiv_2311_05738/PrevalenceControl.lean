module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandra Smirnova, Xiaojing Ye, "On
   Optimal Control at the Onset of a New Viral Outbreak", arXiv:2311.05738,
   https://arxiv.org/abs/2311.05738. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_05738.BarrierCost
public import Papers.arxiv_2311_05738.SIRModel

import PaperLib.Optimization.Control.TrajectoryCompactness
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Covering.OneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Alternative Prevalence Objective Functional, Pontryagin Optimality, and Terminal Decline

This module formalizes under standard Lean axioms the optimal control theory of the alternative
running-prevalence objective functional
$$
  \tilde{J}(\mathbf{x}, u)
    = \int_0^T \{I(t) + \lambda c(u(t))\}\,dt
    = \frac{R(T) - R(0)}{\gamma} + \lambda \int_0^T c(u(t))\,dt
$$
and its terminal control-decline property studied by Alexandra Smirnova and Xiaojing Ye in
*On Optimal Control at the Onset of a New Viral Outbreak* (`arXiv:2311.05738`).

## Main declarations

* `Papers.arxiv_2311_05738.IsOptimalClassicalPrevalenceControl`,
  `Papers.arxiv_2311_05738.IsOptimalAdmissiblePrevalenceControl`: optimality predicates for
  continuous admissible controls and measurable $L^1$ admissible controls with respect to
  `sirPrevalenceObjective`, together with equivalence to minimizing
  `sirPrevalenceObjectiveRunning`.
* `Papers.arxiv_2311_05738.prevalenceTerminalCostate`,
  `Papers.arxiv_2311_05738.prevalenceAdjoint`,
  `Papers.arxiv_2311_05738.prevalenceSwitchingSignal`: terminal costate $[0, 0, 1/\gamma]^\top$,
  backward $L^1$ Carathéodory costate trajectory $\tilde{\mathbf{p}}$, constant third-coordinate
  law $\tilde{p}_3(t) = 1 / \gamma$, coordinate and difference ODEs, and switching signal
  $\tilde{\psi}(t) = \beta S(t) I(t) (\tilde{p}_2(t) - \tilde{p}_1(t))$ with control-independent
  derivative $\tilde{\psi}'(t) = \beta (\gamma \tilde{p}_1(t) - 1) S(t) I(t)$ on $[0, T]$.
* `Papers.arxiv_2311_05738.prevTent`,
  `Papers.arxiv_2311_05738.tendsto_inv_mul_integral_prevTent_of_continuousOn`,
  `Papers.arxiv_2311_05738.ae_tendsto_inv_mul_integral_prevTent`,
  `Papers.arxiv_2311_05738.terminal_removed_sub_eq_adjoint_pairing`: localized continuous
  tent perturbations, interior and Lebesgue-point approximate-identity convergence, $L^1$-Grönwall
  trajectory stability, second-order SIR Taylor remainder bounds, and the $L^1$-AC adjoint
  duality formula for $(R_v(T) - R_u(T)) / \gamma$. The resulting Pontryagin/KKT theorems, global
  existence, and terminal-decline theorems are formalized in
  `Papers.arxiv_2311_05738.PrevalenceControlExistence`.

## Source correspondence

* Source file: `control_revised.tex` (`arXiv:2311.05738`).
* Remark 3.2, Eq. (3.10) (, lines 214–218):
  `IsOptimalClassicalPrevalenceControl`, `IsOptimalAdmissiblePrevalenceControl`,
  `isOptimalClassicalPrevalenceControl_iff_running`,
  `isOptimalAdmissiblePrevalenceControl_iff_running`.
* Remark 3.2, adjoint / switching cancellation and variation duality (lines 219–220, adapting
  Eqs. , , ):
  `prevalenceTerminalCostate`, `prevalenceAdjoint`, `prevalenceSwitchingSignal`,
  `hasDerivWithinAt_prevalenceSwitchingSignal`,
  `terminal_removed_sub_eq_adjoint_pairing`.

## Formalization Notes

None (uses the two-sided barrier cost predicate `IsBarrierCost` established in
`Papers.arxiv_2311_05738.BarrierCost`).
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2311_05738

private noncomputable def projCoord (i : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) i

/-! ### Section 1: Prevalence Optimality Predicates and Running-Cost Equivalence -/

/-- Optimality of a continuous admissible control $u \in C([0, T], [0, 1))$ for the Bolza
prevalence objective $\tilde{J}(\mathbf{x}, u) = (R(T) - R(0)) / \gamma + \lambda \int_0^T c(u)$. -/
def IsOptimalClassicalPrevalenceControl (β γ lam T : ℝ) (c : ℝ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 3)) (u : ℝ → ℝ) : Prop :=
  IsClassicalAdmissibleControl T u ∧
    ∀ v, IsClassicalAdmissibleControl T v →
      sirPrevalenceObjective γ lam T c (sirTraj β γ T x₀ u) u ≤
        sirPrevalenceObjective γ lam T c (sirTraj β γ T x₀ v) v

theorem isOptimalClassicalPrevalenceControl_def (β γ lam T : ℝ) (c : ℝ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 3)) (u : ℝ → ℝ) :
    IsOptimalClassicalPrevalenceControl β γ lam T c x₀ u ↔
      IsClassicalAdmissibleControl T u ∧
        ∀ v, IsClassicalAdmissibleControl T v →
          sirPrevalenceObjective γ lam T c (sirTraj β γ T x₀ u) u ≤
            sirPrevalenceObjective γ lam T c (sirTraj β γ T x₀ v) v := by
  rfl

@[simp, grind =]
theorem isOptimalClassicalPrevalenceControl_iff {β γ lam T : ℝ} {c : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {u : ℝ → ℝ} :
    IsOptimalClassicalPrevalenceControl β γ lam T c x₀ u ↔
      IsClassicalAdmissibleControl T u ∧
        ∀ v, IsClassicalAdmissibleControl T v →
          sirPrevalenceObjective γ lam T c (sirTraj β γ T x₀ u) u ≤
            sirPrevalenceObjective γ lam T c (sirTraj β γ T x₀ v) v := by
  rfl

/-- Optimality of a measurable $L^1$ admissible control $u \in \mathcal{U}$ with integrable running
cost $c \circ u \in L^1([0, T])$ for the prevalence objective $\tilde{J}(\mathbf{x}, u)$. -/
def IsOptimalAdmissiblePrevalenceControl (β γ lam T : ℝ) (c : ℝ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 3)) (u : ℝ → ℝ) : Prop :=
  IsAdmissibleControl T u ∧ IntegrableOn (fun t ↦ c (u t)) (Icc 0 T) ∧
    ∀ v, IsAdmissibleControl T v → IntegrableOn (fun t ↦ c (v t)) (Icc 0 T) →
      sirPrevalenceObjective γ lam T c (sirTraj β γ T x₀ u) u ≤
        sirPrevalenceObjective γ lam T c (sirTraj β γ T x₀ v) v

theorem isOptimalAdmissiblePrevalenceControl_def (β γ lam T : ℝ) (c : ℝ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 3)) (u : ℝ → ℝ) :
    IsOptimalAdmissiblePrevalenceControl β γ lam T c x₀ u ↔
      IsAdmissibleControl T u ∧ IntegrableOn (fun t ↦ c (u t)) (Icc 0 T) ∧
        ∀ v, IsAdmissibleControl T v → IntegrableOn (fun t ↦ c (v t)) (Icc 0 T) →
          sirPrevalenceObjective γ lam T c (sirTraj β γ T x₀ u) u ≤
            sirPrevalenceObjective γ lam T c (sirTraj β γ T x₀ v) v := by
  rfl

@[simp, grind =]
theorem isOptimalAdmissiblePrevalenceControl_iff {β γ lam T : ℝ} {c : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {u : ℝ → ℝ} :
    IsOptimalAdmissiblePrevalenceControl β γ lam T c x₀ u ↔
      IsAdmissibleControl T u ∧ IntegrableOn (fun t ↦ c (u t)) (Icc 0 T) ∧
        ∀ v, IsAdmissibleControl T v → IntegrableOn (fun t ↦ c (v t)) (Icc 0 T) →
          sirPrevalenceObjective γ lam T c (sirTraj β γ T x₀ u) u ≤
            sirPrevalenceObjective γ lam T c (sirTraj β γ T x₀ v) v := by
  rfl

/-- Every continuous admissible control $v$ has integrable barrier running cost $c \circ v$ on
$[0, T]$. -/
theorem integrableOn_cost_of_isClassicalAdmissibleControl {T : ℝ} {c : ℝ → ℝ} {D : Set ℝ}
    {v : ℝ → ℝ} (hc : IsNonnegMarginalBarrierCost c D) (hv : IsClassicalAdmissibleControl T v) :
    IntegrableOn (fun t ↦ c (v t)) (Icc 0 T) :=
  (hc.continuousOn.comp hv.continuousOn fun t ht ↦ hc.Ico_subset (hv.2 t ht)).integrableOn_Icc

/-- Equivalence between `IsOptimalClassicalPrevalenceControl` and minimizing the running-prevalence
functional $\int_0^T (I(t) + \lambda c(u(t)))\,dt$ over continuous admissible controls. -/
theorem isOptimalClassicalPrevalenceControl_iff_running {β γ lam T : ℝ} {c : ℝ → ℝ} {D : Set ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {u : ℝ → ℝ}
    (hγ : 0 < γ) (hT : 0 ≤ T) (hx₀ : x₀ ∈ probSimplex)
    (hc : IsNonnegMarginalBarrierCost c D) :
    IsOptimalClassicalPrevalenceControl β γ lam T c x₀ u ↔
      IsClassicalAdmissibleControl T u ∧
        ∀ v, IsClassicalAdmissibleControl T v →
          sirPrevalenceObjectiveRunning lam T c (sirTraj β γ T x₀ u) u ≤
            sirPrevalenceObjectiveRunning lam T c (sirTraj β γ T x₀ v) v := by
  rw [isOptimalClassicalPrevalenceControl_def]
  refine and_congr_right fun hu ↦ forall₂_congr fun v hv ↦ ?_
  rw [sirPrevalenceObjectiveRunning_eq_sirPrevalenceObjective_of_isClassical hγ.ne' hT
      (integrableOn_cost_of_isClassicalAdmissibleControl hc hu)
      (isClassicalSIRSolution_sirTraj (β := β) hT hγ.le hx₀ hu.continuousOn),
    sirPrevalenceObjectiveRunning_eq_sirPrevalenceObjective_of_isClassical hγ.ne' hT
      (integrableOn_cost_of_isClassicalAdmissibleControl hc hv)
      (isClassicalSIRSolution_sirTraj (β := β) hT hγ.le hx₀ hv.continuousOn)]

/-- Equivalence between `IsOptimalAdmissiblePrevalenceControl` and minimizing the running-prevalence
functional $\int_0^T (I(t) + \lambda c(u(t)))\,dt$ over measurable admissible controls with
integrable running cost. -/
theorem isOptimalAdmissiblePrevalenceControl_iff_running {β γ lam T : ℝ} {c : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {u : ℝ → ℝ}
    (hγ : 0 < γ) (hT : 0 ≤ T) (hx₀ : x₀ ∈ probSimplex) :
    IsOptimalAdmissiblePrevalenceControl β γ lam T c x₀ u ↔
      IsAdmissibleControl T u ∧ IntegrableOn (fun t ↦ c (u t)) (Icc 0 T) ∧
        ∀ v, IsAdmissibleControl T v → IntegrableOn (fun t ↦ c (v t)) (Icc 0 T) →
          sirPrevalenceObjectiveRunning lam T c (sirTraj β γ T x₀ u) u ≤
            sirPrevalenceObjectiveRunning lam T c (sirTraj β γ T x₀ v) v := by
  rw [isOptimalAdmissiblePrevalenceControl_def]
  refine and_congr_right fun hu ↦ and_congr_right fun hcu ↦ forall₂_congr fun v hv ↦
    imp_congr_right fun hcv ↦ ?_
  rw [sirPrevalenceObjectiveRunning_eq_sirPrevalenceObjective hγ.ne' hT hcu
      (isCaratheodorySIRSolution_sirTraj (β := β) hT hγ.le hx₀ hu.integrableOn),
    sirPrevalenceObjectiveRunning_eq_sirPrevalenceObjective hγ.ne' hT hcv
      (isCaratheodorySIRSolution_sirTraj (β := β) hT hγ.le hx₀ hv.integrableOn)]

/-- Any continuous admissible control that is optimal among all $L^1$ admissible controls is also
optimal among classical continuous admissible controls. -/
theorem IsOptimalAdmissiblePrevalenceControl.isOptimalClassicalPrevalenceControl
    {β γ lam T : ℝ} {c : ℝ → ℝ} {D : Set ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)} {u : ℝ → ℝ}
    (hc : IsNonnegMarginalBarrierCost c D) (hu_cont : ContinuousOn u (Icc 0 T))
    (hu : IsOptimalAdmissiblePrevalenceControl β γ lam T c x₀ u) :
    IsOptimalClassicalPrevalenceControl β γ lam T c x₀ u :=
  ⟨⟨hu_cont, hu.1.2⟩, fun v hv ↦
    hu.2.2 v hv.isAdmissibleControl (integrableOn_cost_of_isClassicalAdmissibleControl hc hv)⟩

/-! ### Section 2: Prevalence Backward Adjoint $\tilde{\mathbf{p}}$ and Switching Cancellation -/

/-- Terminal costate $[0, 0, 1 / \gamma]^\top$ for the Bolza terminal prevalence term
$(R(T) - R(0)) / \gamma$. -/
noncomputable def prevalenceTerminalCostate (γ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  sirVec 0 0 (1 / γ)

theorem prevalenceTerminalCostate_def (γ : ℝ) :
    prevalenceTerminalCostate γ = sirVec 0 0 (1 / γ) := by rfl

@[simp, grind =]
theorem prevalenceTerminalCostate_apply_zero (γ : ℝ) : prevalenceTerminalCostate γ 0 = 0 := by
  rw [prevalenceTerminalCostate_def, sirVec_apply_zero]

@[simp, grind =]
theorem prevalenceTerminalCostate_apply_one (γ : ℝ) : prevalenceTerminalCostate γ 1 = 0 := by
  rw [prevalenceTerminalCostate_def, sirVec_apply_one]

@[simp, grind =]
theorem prevalenceTerminalCostate_apply_two (γ : ℝ) : prevalenceTerminalCostate γ 2 = 1 / γ := by
  rw [prevalenceTerminalCostate_def, sirVec_apply_two]

@[simp]
theorem inner_prevalenceTerminalCostate (γ : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (prevalenceTerminalCostate γ) y = y 2 / γ := by
  rw [prevalenceTerminalCostate_def, inner_euclideanThree, sirVec_apply_zero,
    sirVec_apply_one, sirVec_apply_two]
  ring

private lemma integrableOn_sirStateJacobian (β γ : ℝ) {T : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} {u : ℝ → ℝ}
    (hx : ContinuousOn x (Icc 0 T)) (hu : IntegrableOn u (Icc 0 T)) :
    IntegrableOn (fun t ↦ sirStateJacobian β γ (x t) (u t)) (Icc 0 T) := by
  have h1u : IntegrableOn (fun t ↦ 1 - u t) (Icc 0 T) :=
    (continuousOn_const (c := (1 : ℝ)).integrableOn_Icc).sub hu
  have hx0 : ContinuousOn (fun t ↦ x t 0) (Icc 0 T) := (projCoord 0).continuous.comp_continuousOn hx
  have hx1 : ContinuousOn (fun t ↦ x t 1) (Icc 0 T) := (projCoord 1).continuous.comp_continuousOn hx
  have h1u_x0 : IntegrableOn (fun t ↦ (1 - u t) * x t 0) (Icc 0 T) :=
    h1u.mul_continuousOn hx0 isCompact_Icc
  have h1u_x1 : IntegrableOn (fun t ↦ (1 - u t) * x t 1) (Icc 0 T) :=
    h1u.mul_continuousOn hx1 isCompact_Icc
  let L00 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (projCoord 0).smulRight (sirVec 1 0 0)
  let L01 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (projCoord 1).smulRight (sirVec 1 0 0)
  let L10 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (projCoord 0).smulRight (sirVec 0 1 0)
  let L11 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (projCoord 1).smulRight (sirVec 0 1 0)
  let L21 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (projCoord 1).smulRight (sirVec 0 0 1)
  have hsum :=
    (((((h1u_x1.const_mul (-β)).smul_const L00).add
      ((h1u_x0.const_mul (-β)).smul_const L01)).add
      ((h1u_x1.const_mul β).smul_const L10)).add
      (((h1u_x0.const_mul β).sub (continuousOn_const (c := γ).integrableOn_Icc)).smul_const
        L11)).add
      ((continuousOn_const (c := γ).integrableOn_Icc).smul_const L21)
  refine hsum.congr (ae_restrict_of_forall_mem measurableSet_Icc fun t _ ↦ ?_)
  ext dx i
  fin_cases i <;> simp [L00, L01, L10, L11, L21, projCoord, sirStateJacobian_apply] <;> ring

private def HasPrevalenceAdjointSetup (β γ T : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3))
    (u : ℝ → ℝ) : Prop :=
  0 ≤ T ∧
    AEStronglyMeasurable (fun t ↦ sirStateJacobian β γ (sirTraj β γ T x₀ u t) (u t))
      (volume.restrict (Icc 0 T)) ∧
    IntegrableOn (fun t ↦ ‖sirStateJacobian β γ (sirTraj β γ T x₀ u t) (u t)‖) (Icc 0 T)

private lemma hasPrevalenceAdjointSetup_of_integrableOn {β γ T : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {u : ℝ → ℝ}
    (hT : 0 ≤ T) (hγ : 0 ≤ γ) (hx₀ : x₀ ∈ probSimplex) (hu : IntegrableOn u (Icc 0 T)) :
    HasPrevalenceAdjointSetup β γ T x₀ u := by
  have hx_cont := (isCaratheodorySIRSolution_sirTraj (β := β) hT hγ hx₀ hu).continuousOn hT
  have hA := integrableOn_sirStateJacobian β γ hx_cont hu
  exact ⟨hT, hA.aestronglyMeasurable, hA.norm⟩

/-- Backward Carathéodory costate trajectory $\tilde{\mathbf{p}} : \mathbb{R} \to \mathbb{R}^3$
for the prevalence functional, solving
$\tilde{\mathbf{p}}(t) = [0, 0, 1/\gamma]^\top + \int_t^T (\partial_x f(x(s), u(s)))^*
\tilde{\mathbf{p}}(s)\,ds$ on $[0, T]$. -/
noncomputable def prevalenceAdjoint (β γ T : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3))
    (u : ℝ → ℝ) : ℝ → EuclideanSpace ℝ (Fin 3) := by
  classical
  exact if h : HasPrevalenceAdjointSetup β γ T x₀ u then
    (ODE.existsUnique_backwardAdjointSol h.1 h.2.1 h.2.2
      (integrableOn_zero (μ := volume) (s := Icc 0 T)) (prevalenceTerminalCostate γ)).choose
  else fun _ ↦ prevalenceTerminalCostate γ

@[simp, grind =]
theorem prevalenceAdjoint_terminal (β γ T : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) (u : ℝ → ℝ) :
    prevalenceAdjoint β γ T x₀ u T = prevalenceTerminalCostate γ := by
  classical
  simp only [prevalenceAdjoint]
  split_ifs with h
  · exact (ODE.existsUnique_backwardAdjointSol h.1 h.2.1 h.2.2
      (integrableOn_zero (μ := volume) (s := Icc 0 T))
      (prevalenceTerminalCostate γ)).choose_spec.2.1
  · rfl

@[grind =]
theorem prevalenceAdjoint_terminal_zero (β γ T : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) (u : ℝ → ℝ) :
    prevalenceAdjoint β γ T x₀ u T 0 = 0 := by
  rw [prevalenceAdjoint_terminal, prevalenceTerminalCostate_apply_zero]

@[grind =]
theorem prevalenceAdjoint_terminal_one (β γ T : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) (u : ℝ → ℝ) :
    prevalenceAdjoint β γ T x₀ u T 1 = 0 := by
  rw [prevalenceAdjoint_terminal, prevalenceTerminalCostate_apply_one]

@[grind =]
theorem prevalenceAdjoint_terminal_two (β γ T : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) (u : ℝ → ℝ) :
    prevalenceAdjoint β γ T x₀ u T 2 = 1 / γ := by
  rw [prevalenceAdjoint_terminal, prevalenceTerminalCostate_apply_two]

/-- Because $(\partial_x f(\mathbf{x}, u))^* \mathbf{p}$ has vanishing third component, the third
costate coordinate satisfies $\tilde{p}_3(t) = 1 / \gamma$ identically on $[0, T]$. -/
theorem prevalenceAdjoint_apply_two (β γ T : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) (u : ℝ → ℝ)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    prevalenceAdjoint β γ T x₀ u t 2 = 1 / γ := by
  classical
  simp only [prevalenceAdjoint]
  split_ifs with h
  · set spec := (ODE.existsUnique_backwardAdjointSol h.1 h.2.1 h.2.2
      (integrableOn_zero (μ := volume) (s := Icc 0 T)) (prevalenceTerminalCostate γ)).choose_spec
    set p := (ODE.existsUnique_backwardAdjointSol h.1 h.2.1 h.2.2
      (integrableOn_zero (μ := volume) (s := Icc 0 T)) (prevalenceTerminalCostate γ)).choose
    have hp_cont : ContinuousOn p (Icc 0 T) := by
      simpa only [uIcc_of_le h.1] using spec.1.continuousOn
    have hf := ODE.isCaratheodoryLipschitzOn_neg_adjoint h.1 h.2.1 h.2.2
      (integrableOn_zero (μ := volume) (s := Icc 0 T))
    have hadj_int : IntegrableOn
        (fun s ↦ (sirStateJacobian β γ (sirTraj β γ T x₀ u s) (u s)).adjoint (p s))
        (Icc 0 T) :=
      (hf.integrableOn_comp hp_cont).neg.congr_fun (fun _ _ ↦ by simp) measurableSet_Icc
    have hadj_ii : IntervalIntegrable
        (fun s ↦ (sirStateJacobian β γ (sirTraj β γ T x₀ u s) (u s)).adjoint (p s))
        volume t T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
        (hadj_int.mono_set (Icc_subset_Icc_left ht.1))
    have hpt := spec.2.2.1 t ht
    simp only [add_zero] at hpt
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hpt
    simp only [PiLp.add_apply, prevalenceTerminalCostate_apply_two] at h2
    have hcomm :
        (∫ s in t..T, (sirStateJacobian β γ (sirTraj β γ T x₀ u s) (u s)).adjoint (p s)) 2 =
          ∫ s in t..T, (sirStateJacobian β γ (sirTraj β γ T x₀ u s) (u s)).adjoint (p s) 2 :=
      ((projCoord 2).intervalIntegral_comp_comm hadj_ii).symm
    rw [h2, hcomm]
    have hzero : ∀ s, (sirStateJacobian β γ (sirTraj β γ T x₀ u s) (u s)).adjoint (p s) 2 = 0 :=
      fun s ↦ by rw [adjoint_sirStateJacobian_apply]; rfl
    simp [hzero]
  · rfl

/-- Absolute continuity of `prevalenceAdjoint` on $[0, T]$. -/
theorem absolutelyContinuousOnInterval_prevalenceAdjoint {β γ T : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {u : ℝ → ℝ}
    (hT : 0 ≤ T) (hγ : 0 ≤ γ) (hx₀ : x₀ ∈ probSimplex) (hu : IntegrableOn u (Icc 0 T)) :
    AbsolutelyContinuousOnInterval (prevalenceAdjoint β γ T x₀ u) 0 T := by
  have h := hasPrevalenceAdjointSetup_of_integrableOn (β := β) hT hγ hx₀ hu
  classical
  simp only [prevalenceAdjoint, dite_eq_left h]
  exact (ODE.existsUnique_backwardAdjointSol h.1 h.2.1 h.2.2
    (integrableOn_zero (μ := volume) (s := Icc 0 T)) (prevalenceTerminalCostate γ)).choose_spec.1

/-- Continuity of `prevalenceAdjoint` on $[0, T]$. -/
theorem continuousOn_prevalenceAdjoint {β γ T : ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)} {u : ℝ → ℝ}
    (hT : 0 ≤ T) (hγ : 0 ≤ γ) (hx₀ : x₀ ∈ probSimplex) (hu : IntegrableOn u (Icc 0 T)) :
    ContinuousOn (prevalenceAdjoint β γ T x₀ u) (Icc 0 T) := by
  simpa only [uIcc_of_le hT] using
    (absolutelyContinuousOnInterval_prevalenceAdjoint (β := β) hT hγ hx₀ hu).continuousOn

/-- Backward integral equation satisfied by `prevalenceAdjoint` on $[0, T]$. -/
theorem prevalenceAdjoint_eq_add_intervalIntegral {β γ T : ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)}
    {u : ℝ → ℝ} (hT : 0 ≤ T) (hγ : 0 ≤ γ) (hx₀ : x₀ ∈ probSimplex)
    (hu : IntegrableOn u (Icc 0 T)) :
    ∀ t ∈ Icc 0 T, prevalenceAdjoint β γ T x₀ u t = prevalenceTerminalCostate γ +
      ∫ s in t..T,
        (sirStateJacobian β γ (sirTraj β γ T x₀ u s) (u s)).adjoint
          (prevalenceAdjoint β γ T x₀ u s) := by
  have h := hasPrevalenceAdjointSetup_of_integrableOn (β := β) hT hγ hx₀ hu
  intro t ht
  classical
  simp only [prevalenceAdjoint, dite_eq_left h]
  simpa only [add_zero] using
    (ODE.existsUnique_backwardAdjointSol h.1 h.2.1 h.2.2
      (integrableOn_zero (μ := volume) (s := Icc 0 T))
      (prevalenceTerminalCostate γ)).choose_spec.2.2.1 t ht

/-- Almost-everywhere vector differential equation for `prevalenceAdjoint` on $[0, T]$. -/
theorem ae_hasDerivAt_prevalenceAdjoint {β γ T : ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)} {u : ℝ → ℝ}
    (hT : 0 ≤ T) (hγ : 0 ≤ γ) (hx₀ : x₀ ∈ probSimplex) (hu : IntegrableOn u (Icc 0 T)) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt (prevalenceAdjoint β γ T x₀ u)
        (-(sirStateJacobian β γ (sirTraj β γ T x₀ u t) (u t)).adjoint
          (prevalenceAdjoint β γ T x₀ u t)) t := by
  have h := hasPrevalenceAdjointSetup_of_integrableOn (β := β) hT hγ hx₀ hu
  classical
  simp only [prevalenceAdjoint, dite_eq_left h]
  filter_upwards [(ODE.existsUnique_backwardAdjointSol h.1 h.2.1 h.2.2
    (integrableOn_zero (μ := volume) (s := Icc 0 T))
    (prevalenceTerminalCostate γ)).choose_spec.2.2.2.1] with t ht
  simpa only [sub_zero] using ht

/-- Uniqueness of continuous solutions to the backward prevalence adjoint integral equation. -/
theorem eqOn_prevalenceAdjoint_of_eq_add_intervalIntegral {β γ T : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {u : ℝ → ℝ} {q : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hT : 0 ≤ T) (hγ : 0 ≤ γ) (hx₀ : x₀ ∈ probSimplex) (hu : IntegrableOn u (Icc 0 T))
    (hq_cont : ContinuousOn q (Icc 0 T))
    (hq_eq : ∀ t ∈ Icc 0 T, q t = prevalenceTerminalCostate γ +
      ∫ s in t..T, (sirStateJacobian β γ (sirTraj β γ T x₀ u s) (u s)).adjoint (q s)) :
    EqOn q (prevalenceAdjoint β γ T x₀ u) (Icc 0 T) := by
  have h := hasPrevalenceAdjointSetup_of_integrableOn (β := β) hT hγ hx₀ hu
  classical
  simp only [prevalenceAdjoint, dite_eq_left h]
  exact (ODE.existsUnique_backwardAdjointSol h.1 h.2.1 h.2.2
    (integrableOn_zero (μ := volume) (s := Icc 0 T))
    (prevalenceTerminalCostate γ)).choose_spec.2.2.2.2 q hq_cont fun t ht ↦ by
    simpa only [add_zero] using hq_eq t ht

/-- First coordinate ODE $\dot{\tilde{p}}_1 = -\beta (\tilde{p}_2 - \tilde{p}_1)(1 - u) I$ for
a.e. $t \in [0, T]$. -/
theorem ae_hasDerivAt_prevalenceAdjoint_zero {β γ T : ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)}
    {u : ℝ → ℝ} (hT : 0 ≤ T) (hγ : 0 ≤ γ) (hx₀ : x₀ ∈ probSimplex)
    (hu : IntegrableOn u (Icc 0 T)) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt (fun s ↦ prevalenceAdjoint β γ T x₀ u s 0)
        (-β * (prevalenceAdjoint β γ T x₀ u t 1 - prevalenceAdjoint β γ T x₀ u t 0) *
          (1 - u t) * sirTraj β γ T x₀ u t 1) t := by
  filter_upwards [ae_hasDerivAt_prevalenceAdjoint hT hγ hx₀ hu] with t ht
  refine ((projCoord 0).hasFDerivAt.comp_hasDerivAt t ht).congr_deriv ?_
  rw [projCoord, neg_adjoint_sirStateJacobian_apply]
  rfl

/-- Second coordinate ODE
$\dot{\tilde{p}}_2 = -\beta (\tilde{p}_2 - \tilde{p}_1)(1 - u) S + \gamma \tilde{p}_2 - 1$ for
a.e. $t \in [0, T]$ when $\gamma > 0$ (using $\gamma \tilde{p}_3(t) = \gamma (1 / \gamma) = 1$). -/
theorem ae_hasDerivAt_prevalenceAdjoint_one {β γ T : ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)}
    {u : ℝ → ℝ} (hT : 0 ≤ T) (hγ : 0 < γ) (hx₀ : x₀ ∈ probSimplex)
    (hu : IntegrableOn u (Icc 0 T)) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt (fun s ↦ prevalenceAdjoint β γ T x₀ u s 1)
        (-β * (prevalenceAdjoint β γ T x₀ u t 1 - prevalenceAdjoint β γ T x₀ u t 0) *
          (1 - u t) * sirTraj β γ T x₀ u t 0 +
          γ * prevalenceAdjoint β γ T x₀ u t 1 - 1) t := by
  filter_upwards [ae_hasDerivAt_prevalenceAdjoint hT hγ.le hx₀ hu,
    ae_restrict_mem measurableSet_Icc] with t ht ht_mem
  refine ((projCoord 1).hasFDerivAt.comp_hasDerivAt t ht).congr_deriv ?_
  have hp2 := prevalenceAdjoint_apply_two β γ T x₀ u ht_mem
  change (-(sirStateJacobian β γ (sirTraj β γ T x₀ u t) (u t)).adjoint
    (prevalenceAdjoint β γ T x₀ u t)) 1 = _
  rw [neg_adjoint_sirStateJacobian_apply, sirVec_apply_one, hp2, mul_one_div_cancel hγ.ne']

/-- Costate difference ODE
$\dot{\tilde{p}}_2 - \dot{\tilde{p}}_1 =
\beta (\tilde{p}_2 - \tilde{p}_1)(1 - u)(I - S) + \gamma \tilde{p}_2 - 1$ for a.e.
$t \in [0, T]$. -/
theorem ae_hasDerivAt_prevalenceAdjoint_sub {β γ T : ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)}
    {u : ℝ → ℝ} (hT : 0 ≤ T) (hγ : 0 < γ) (hx₀ : x₀ ∈ probSimplex)
    (hu : IntegrableOn u (Icc 0 T)) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt (fun s ↦ prevalenceAdjoint β γ T x₀ u s 1 - prevalenceAdjoint β γ T x₀ u s 0)
        (β * (prevalenceAdjoint β γ T x₀ u t 1 - prevalenceAdjoint β γ T x₀ u t 0) *
          (1 - u t) * (sirTraj β γ T x₀ u t 1 - sirTraj β γ T x₀ u t 0) +
          γ * prevalenceAdjoint β γ T x₀ u t 1 - 1) t := by
  filter_upwards [ae_hasDerivAt_prevalenceAdjoint_one hT hγ hx₀ hu,
    ae_hasDerivAt_prevalenceAdjoint_zero hT hγ.le hx₀ hu] with t h1 h0
  exact (h1.sub h0).congr_deriv (by ring)

/-- Upgrade an absolutely continuous Banach-space curve on $[0, T]$ whose almost-everywhere
derivative is continuous on $[0, T]$ to classical `HasDerivWithinAt` at every $t \in [0, T]$. -/
private lemma hasDerivWithinAt_of_ac_ae_continuousOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f g : ℝ → E} {T : ℝ} (hT : 0 ≤ T)
    (hf_ac : AbsolutelyContinuousOnInterval f 0 T) (hg_cont : ContinuousOn g (Icc 0 T))
    (hderiv : ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt f (g t) t) :
    ∀ t ∈ Icc 0 T, HasDerivWithinAt f (g t) (Icc 0 T) t := by
  have hf_int := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hT hg_cont.integrableOn_Icc).mp ⟨hf_ac, hderiv⟩
  let v : ℝ → E → E := fun t _ ↦ g t
  let dom : Set (ℝ × E) := Icc 0 T ×ˢ univ
  have hv_uc : ContinuousOn (uncurry v) dom :=
    hg_cont.comp (continuousOn_fst (s := dom)) fun _ hp ↦ hp.1
  have hf_cont : ContinuousOn f (Icc 0 T) := by simpa only [uIcc_of_le hT] using hf_ac.continuousOn
  have hf_pic : ∀ t ∈ Icc 0 T, f t = ODE.picard v 0 (f 0) f t := fun t ht ↦ by
    simpa only [ODE.picard_apply, v] using hf_int t ht
  intro t ht
  exact (ODE.hasDerivWithinAt_picard_Icc ⟨le_rfl, hT⟩ hv_uc hf_cont (fun _ _ ↦ mem_univ _)
    (f 0) ht).congr hf_pic (hf_pic t ht)

/-- Classical `HasDerivWithinAt` of `prevalenceAdjoint` on $[0, T]$ when $u$ is continuous on
$[0, T]$. -/
theorem hasDerivWithinAt_prevalenceAdjoint {β γ T : ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)}
    {u : ℝ → ℝ} (hT : 0 ≤ T) (hγ : 0 ≤ γ) (hx₀ : x₀ ∈ probSimplex)
    (hu : ContinuousOn u (Icc 0 T)) :
    ∀ t ∈ Icc 0 T, HasDerivWithinAt (prevalenceAdjoint β γ T x₀ u)
      (-(sirStateJacobian β γ (sirTraj β γ T x₀ u t) (u t)).adjoint
        (prevalenceAdjoint β γ T x₀ u t)) (Icc 0 T) t := by
  have hx_cont := (isClassicalSIRSolution_sirTraj (β := β) hT hγ hx₀ hu).2.1
  have hp_cont := continuousOn_prevalenceAdjoint (β := β) hT hγ hx₀ hu.integrableOn_Icc
  have hg_cont : ContinuousOn
      (fun t ↦ -(sirStateJacobian β γ (sirTraj β γ T x₀ u t) (u t)).adjoint
        (prevalenceAdjoint β γ T x₀ u t)) (Icc 0 T) := by
    have h0 : ContinuousOn (fun t ↦ -β * (prevalenceAdjoint β γ T x₀ u t 1 -
        prevalenceAdjoint β γ T x₀ u t 0) * (1 - u t) * sirTraj β γ T x₀ u t 1) (Icc 0 T) :=
      (((continuousOn_const.mul (((projCoord 1).continuous.comp_continuousOn hp_cont).sub
        ((projCoord 0).continuous.comp_continuousOn hp_cont))).mul
        (continuousOn_const.sub hu)).mul ((projCoord 1).continuous.comp_continuousOn hx_cont))
    have h1 : ContinuousOn (fun t ↦ -β * (prevalenceAdjoint β γ T x₀ u t 1 -
        prevalenceAdjoint β γ T x₀ u t 0) * (1 - u t) * sirTraj β γ T x₀ u t 0 +
        γ * prevalenceAdjoint β γ T x₀ u t 1 - γ * prevalenceAdjoint β γ T x₀ u t 2) (Icc 0 T) :=
      (((((continuousOn_const.mul (((projCoord 1).continuous.comp_continuousOn hp_cont).sub
        ((projCoord 0).continuous.comp_continuousOn hp_cont))).mul
        (continuousOn_const.sub hu)).mul ((projCoord 0).continuous.comp_continuousOn hx_cont)).add
        (continuousOn_const.mul ((projCoord 1).continuous.comp_continuousOn hp_cont))).sub
        (continuousOn_const.mul ((projCoord 2).continuous.comp_continuousOn hp_cont)))
    exact (continuousOn_sirVec_iff.mpr ⟨h0, h1, continuousOn_const⟩).congr fun t _ ↦
      neg_adjoint_sirStateJacobian_apply β γ _ _ _
  exact hasDerivWithinAt_of_ac_ae_continuousOn hT
    (absolutelyContinuousOnInterval_prevalenceAdjoint (β := β) hT hγ hx₀ hu.integrableOn_Icc)
    hg_cont (ae_hasDerivAt_prevalenceAdjoint (β := β) hT hγ hx₀ hu.integrableOn_Icc)

/-- Classical first-coordinate costate derivative on $[0, T]$ for continuous $u$. -/
theorem hasDerivWithinAt_prevalenceAdjoint_zero {β γ T : ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)}
    {u : ℝ → ℝ} (hT : 0 ≤ T) (hγ : 0 ≤ γ) (hx₀ : x₀ ∈ probSimplex)
    (hu : ContinuousOn u (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s ↦ prevalenceAdjoint β γ T x₀ u s 0)
      (-β * (prevalenceAdjoint β γ T x₀ u t 1 - prevalenceAdjoint β γ T x₀ u t 0) *
        (1 - u t) * sirTraj β γ T x₀ u t 1) (Icc 0 T) t := by
  refine ((projCoord 0).hasFDerivAt.comp_hasDerivWithinAt t
    (hasDerivWithinAt_prevalenceAdjoint hT hγ hx₀ hu t ht)).congr_deriv ?_
  rw [projCoord, neg_adjoint_sirStateJacobian_apply]
  rfl

/-- Classical second-coordinate costate derivative on $[0, T]$ for continuous $u$ and
$\gamma > 0$. -/
theorem hasDerivWithinAt_prevalenceAdjoint_one {β γ T : ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)}
    {u : ℝ → ℝ} (hT : 0 ≤ T) (hγ : 0 < γ) (hx₀ : x₀ ∈ probSimplex)
    (hu : ContinuousOn u (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s ↦ prevalenceAdjoint β γ T x₀ u s 1)
      (-β * (prevalenceAdjoint β γ T x₀ u t 1 - prevalenceAdjoint β γ T x₀ u t 0) *
        (1 - u t) * sirTraj β γ T x₀ u t 0 +
        γ * prevalenceAdjoint β γ T x₀ u t 1 - 1) (Icc 0 T) t := by
  refine ((projCoord 1).hasFDerivAt.comp_hasDerivWithinAt t
    (hasDerivWithinAt_prevalenceAdjoint hT hγ.le hx₀ hu t ht)).congr_deriv ?_
  have hp2 := prevalenceAdjoint_apply_two β γ T x₀ u ht
  change (-(sirStateJacobian β γ (sirTraj β γ T x₀ u t) (u t)).adjoint
    (prevalenceAdjoint β γ T x₀ u t)) 1 = _
  rw [neg_adjoint_sirStateJacobian_apply, sirVec_apply_one, hp2, mul_one_div_cancel hγ.ne']

/-- Classical costate-difference derivative on $[0, T]$ for continuous $u$ and $\gamma > 0$. -/
theorem hasDerivWithinAt_prevalenceAdjoint_sub {β γ T : ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)}
    {u : ℝ → ℝ} (hT : 0 ≤ T) (hγ : 0 < γ) (hx₀ : x₀ ∈ probSimplex)
    (hu : ContinuousOn u (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s ↦ prevalenceAdjoint β γ T x₀ u s 1 - prevalenceAdjoint β γ T x₀ u s 0)
      (β * (prevalenceAdjoint β γ T x₀ u t 1 - prevalenceAdjoint β γ T x₀ u t 0) *
        (1 - u t) * (sirTraj β γ T x₀ u t 1 - sirTraj β γ T x₀ u t 0) +
        γ * prevalenceAdjoint β γ T x₀ u t 1 - 1) (Icc 0 T) t :=
  ((hasDerivWithinAt_prevalenceAdjoint_one hT hγ hx₀ hu ht).sub
    (hasDerivWithinAt_prevalenceAdjoint_zero hT hγ.le hx₀ hu ht)).congr_deriv (by ring)

/-- Prevalence switching signal
$\tilde{\psi}(t) = \beta S(t) I(t) (\tilde{p}_2(t) - \tilde{p}_1(t))
= -\langle \tilde{\mathbf{p}}(t), \partial_u f(\mathbf{x}(t), u(t)) \rangle$. -/
noncomputable def prevalenceSwitchingSignal (β γ T : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3))
    (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  β * sirTraj β γ T x₀ u t 0 * sirTraj β γ T x₀ u t 1 *
    (prevalenceAdjoint β γ T x₀ u t 1 - prevalenceAdjoint β γ T x₀ u t 0)

theorem prevalenceSwitchingSignal_def (β γ T : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3))
    (u : ℝ → ℝ) (t : ℝ) :
    prevalenceSwitchingSignal β γ T x₀ u t =
      β * sirTraj β γ T x₀ u t 0 * sirTraj β γ T x₀ u t 1 *
        (prevalenceAdjoint β γ T x₀ u t 1 - prevalenceAdjoint β γ T x₀ u t 0) := by rfl

/-- Pairing identity $\langle \tilde{\mathbf{p}}(t), \partial_u f(\mathbf{x}(t), u(t)) \rangle =
-\tilde{\psi}(t)$. -/
theorem inner_prevalenceAdjoint_sirControlDeriv (β γ T : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3))
    (u : ℝ → ℝ) (t : ℝ) :
    inner ℝ (prevalenceAdjoint β γ T x₀ u t) (sirControlDeriv β (sirTraj β γ T x₀ u t)) =
      -prevalenceSwitchingSignal β γ T x₀ u t := by
  rw [inner_sirControlDeriv, prevalenceSwitchingSignal_def]
  ring

/-- Because $\tilde{p}_1(T) = \tilde{p}_2(T) = 0$, the prevalence switching signal vanishes at the
terminal horizon $t = T$. -/
@[simp, grind =]
theorem prevalenceSwitchingSignal_terminal (β γ T : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3))
    (u : ℝ → ℝ) :
    prevalenceSwitchingSignal β γ T x₀ u T = 0 := by
  simp [prevalenceSwitchingSignal]

/-- Continuity of `prevalenceSwitchingSignal` on $[0, T]$ for any $u \in L^1([0, T])$. -/
theorem continuousOn_prevalenceSwitchingSignal {β γ T : ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)}
    {u : ℝ → ℝ} (hT : 0 ≤ T) (hγ : 0 ≤ γ) (hx₀ : x₀ ∈ probSimplex)
    (hu : IntegrableOn u (Icc 0 T)) :
    ContinuousOn (prevalenceSwitchingSignal β γ T x₀ u) (Icc 0 T) := by
  have hx := (isCaratheodorySIRSolution_sirTraj (β := β) hT hγ hx₀ hu).continuousOn hT
  have hp := continuousOn_prevalenceAdjoint (β := β) hT hγ hx₀ hu
  exact (((continuousOn_const.mul ((projCoord 0).continuous.comp_continuousOn hx)).mul
    ((projCoord 1).continuous.comp_continuousOn hx)).mul
    (((projCoord 1).continuous.comp_continuousOn hp).sub
      ((projCoord 0).continuous.comp_continuousOn hp)))

/-- Exact cancellation of $u(t)$ in the derivative of `prevalenceSwitchingSignal`: even for a
merely $L^1$ control $u$, `prevalenceSwitchingSignal` is everywhere classically differentiable on
$[0, T]$ with control-independent derivative
$\beta (\gamma \tilde{p}_1(t) - 1) S(t) I(t)$. -/
theorem hasDerivWithinAt_prevalenceSwitchingSignal {β γ T : ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)}
    {u : ℝ → ℝ} (hT : 0 ≤ T) (hγ : 0 < γ) (hx₀ : x₀ ∈ probSimplex)
    (hu : IntegrableOn u (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (prevalenceSwitchingSignal β γ T x₀ u)
      (β * (γ * prevalenceAdjoint β γ T x₀ u t 0 - 1) *
        sirTraj β γ T x₀ u t 0 * sirTraj β γ T x₀ u t 1) (Icc 0 T) t := by
  have hx_sol := isCaratheodorySIRSolution_sirTraj (β := β) hT hγ.le hx₀ hu
  have hp_ac := absolutelyContinuousOnInterval_prevalenceAdjoint (β := β) hT hγ.le hx₀ hu
  have hS_ac : AbsolutelyContinuousOnInterval (fun s ↦ sirTraj β γ T x₀ u s 0) 0 T :=
    (projCoord 0).lipschitzWith.comp_absolutelyContinuousOnInterval hx_sol.2.1
  have hI_ac : AbsolutelyContinuousOnInterval (fun s ↦ sirTraj β γ T x₀ u s 1) 0 T :=
    (projCoord 1).lipschitzWith.comp_absolutelyContinuousOnInterval hx_sol.2.1
  have hdp_ac : AbsolutelyContinuousOnInterval
      (fun s ↦ prevalenceAdjoint β γ T x₀ u s 1 - prevalenceAdjoint β γ T x₀ u s 0) 0 T :=
    ((projCoord 1).lipschitzWith.comp_absolutelyContinuousOnInterval hp_ac).sub
      ((projCoord 0).lipschitzWith.comp_absolutelyContinuousOnInterval hp_ac)
  have hψ_ac : AbsolutelyContinuousOnInterval (prevalenceSwitchingSignal β γ T x₀ u) 0 T :=
    (((hS_ac.const_mul β).mul hI_ac).mul hdp_ac).congr fun s _ ↦ by
      simp only [prevalenceSwitchingSignal_def, Pi.mul_apply]
  have hx_cont := hx_sol.continuousOn hT
  have hp_cont := continuousOn_prevalenceAdjoint (β := β) hT hγ.le hx₀ hu
  have hg_cont : ContinuousOn
      (fun s ↦ β * (γ * prevalenceAdjoint β γ T x₀ u s 0 - 1) *
        sirTraj β γ T x₀ u s 0 * sirTraj β γ T x₀ u s 1) (Icc 0 T) :=
    (((continuousOn_const.mul
      ((continuousOn_const.mul ((projCoord 0).continuous.comp_continuousOn hp_cont)).sub
        continuousOn_const)).mul
      ((projCoord 0).continuous.comp_continuousOn hx_cont)).mul
      ((projCoord 1).continuous.comp_continuousOn hx_cont))
  have hae : ∀ᵐ s ∂volume.restrict (Icc 0 T),
      HasDerivAt (prevalenceSwitchingSignal β γ T x₀ u)
        (β * (γ * prevalenceAdjoint β γ T x₀ u s 0 - 1) *
          sirTraj β γ T x₀ u s 0 * sirTraj β γ T x₀ u s 1) s := by
    filter_upwards [hx_sol.2.2, ae_hasDerivAt_prevalenceAdjoint_sub hT hγ hx₀ hu] with s hxs hdps
    have hS : HasDerivAt (fun r ↦ sirTraj β γ T x₀ u r 0)
        (-β * (1 - u s) * sirTraj β γ T x₀ u s 0 * sirTraj β γ T x₀ u s 1) s :=
      (projCoord 0).hasFDerivAt.comp_hasDerivAt s hxs
    have hI : HasDerivAt (fun r ↦ sirTraj β γ T x₀ u r 1)
        (β * (1 - u s) * sirTraj β γ T x₀ u s 0 * sirTraj β γ T x₀ u s 1 -
          γ * sirTraj β γ T x₀ u s 1) s :=
      (projCoord 1).hasFDerivAt.comp_hasDerivAt s hxs
    exact ((((hS.const_mul β).mul hI).mul hdps).congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ by
        change prevalenceSwitchingSignal β γ T x₀ u r =
          β * sirTraj β γ T x₀ u r 0 * sirTraj β γ T x₀ u r 1 *
            (prevalenceAdjoint β γ T x₀ u r 1 - prevalenceAdjoint β γ T x₀ u r 0)
        rw [prevalenceSwitchingSignal_def])).congr_deriv
      (by simp only [Pi.mul_apply]; ring)
  exact hasDerivWithinAt_of_ac_ae_continuousOn hT hψ_ac hg_cont hae t ht

/-- At the terminal horizon $t = T$, $\gamma \tilde{p}_1(T) - 1 = -1$, so the switching derivative
equals $-\beta S(T) I(T)$. -/
theorem hasDerivWithinAt_prevalenceSwitchingSignal_terminal {β γ T : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {u : ℝ → ℝ}
    (hT : 0 ≤ T) (hγ : 0 < γ) (hx₀ : x₀ ∈ probSimplex) (hu : IntegrableOn u (Icc 0 T)) :
    HasDerivWithinAt (prevalenceSwitchingSignal β γ T x₀ u)
      (-β * sirTraj β γ T x₀ u T 0 * sirTraj β γ T x₀ u T 1) (Icc 0 T) T := by
  refine (hasDerivWithinAt_prevalenceSwitchingSignal hT hγ hx₀ hu ⟨hT, le_rfl⟩).congr_deriv ?_
  rw [prevalenceAdjoint_terminal_zero]
  ring

/-! ### Section 3: Localized Tent Perturbations and Pontryagin / KKT Conditions -/

/-- Continuous symmetric tent kernel $\max(0, 1 - |t - \tau| / \varepsilon)$ centered at $\tau$
with half-width $\varepsilon$. -/
@[expose] noncomputable def prevTent (τ ε t : ℝ) : ℝ :=
  max 0 (1 - |t - τ| / ε)

theorem prevTent_def (τ ε t : ℝ) : prevTent τ ε t = max 0 (1 - |t - τ| / ε) := rfl

theorem continuous_prevTent (τ ε : ℝ) : Continuous (prevTent τ ε) :=
  continuous_const.max (continuous_const.sub ((continuous_id.sub continuous_const).abs.div_const ε))

theorem prevTent_nonneg (τ ε t : ℝ) : 0 ≤ prevTent τ ε t :=
  le_max_left 0 _

theorem prevTent_le_one {τ ε : ℝ} (hε : 0 < ε) (t : ℝ) : prevTent τ ε t ≤ 1 := by
  refine max_le zero_le_one ?_
  linarith [div_nonneg (abs_nonneg (t - τ)) hε.le]

private lemma prevTent_eq_zero_of_abs_ge {τ ε t : ℝ} (hε : 0 < ε) (h : ε ≤ |t - τ|) :
    prevTent τ ε t = 0 := by
  have h1 : 1 ≤ |t - τ| / ε := (one_le_div hε).mpr h
  exact max_eq_left (by linarith)

private lemma integral_prevTent_subinterval {τ ε : ℝ} (hε : 0 < ε) :
    (∫ t in (τ - ε)..(τ + ε), prevTent τ ε t) = ε := by
  have h1 : IntervalIntegrable (prevTent τ ε) volume (τ - ε) τ :=
    (continuous_prevTent τ ε).intervalIntegrable _ _
  have h2 : IntervalIntegrable (prevTent τ ε) volume τ (τ + ε) :=
    (continuous_prevTent τ ε).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hleft_eq : EqOn (prevTent τ ε) (fun t ↦ 1 + (t - τ) / ε) (uIcc (τ - ε) τ) := by
    rw [uIcc_of_le (by linarith)]
    intro t ht
    have habs : |t - τ| = τ - t := by rw [abs_of_nonpos (by linarith [ht.2])]; ring
    have hge : 0 ≤ 1 - (τ - t) / ε := by
      have : (τ - t) / ε ≤ 1 := (div_le_one hε).mpr (by linarith [ht.1])
      linarith
    calc prevTent τ ε t = 1 - (τ - t) / ε := by simp [prevTent, habs, max_eq_right hge]
      _ = 1 + (t - τ) / ε := by ring
  have hright_eq : EqOn (prevTent τ ε) (fun t ↦ 1 - (t - τ) / ε) (uIcc τ (τ + ε)) := by
    rw [uIcc_of_le (by linarith)]
    intro t ht
    have habs : |t - τ| = t - τ := abs_of_nonneg (by linarith [ht.1])
    have hge : 0 ≤ 1 - (t - τ) / ε := by
      have : (t - τ) / ε ≤ 1 := (div_le_one hε).mpr (by linarith [ht.2])
      linarith
    simp [prevTent, habs, max_eq_right hge]
  rw [intervalIntegral.integral_congr hleft_eq, intervalIntegral.integral_congr hright_eq]
  have hd1 : ∀ t, HasDerivAt (fun s ↦ s + (s - τ) ^ 2 / (2 * ε)) (1 + (t - τ) / ε) t := fun t ↦ by
    have hp := (((hasDerivAt_id' t).sub_const τ).pow 2).div_const (2 * ε)
    exact ((hasDerivAt_id' t).add hp).congr_deriv (by field_simp [hε.ne']; ring)
  have hd2 : ∀ t, HasDerivAt (fun s ↦ s - (s - τ) ^ 2 / (2 * ε)) (1 - (t - τ) / ε) t := fun t ↦ by
    have hp := (((hasDerivAt_id' t).sub_const τ).pow 2).div_const (2 * ε)
    exact ((hasDerivAt_id' t).sub hp).congr_deriv (by field_simp [hε.ne']; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd1 t)
      ((continuous_const.add ((continuous_id.sub continuous_const).div_const ε)).intervalIntegrable
        _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd2 t)
      ((continuous_const.sub ((continuous_id.sub continuous_const).div_const ε)).intervalIntegrable
        _ _)]
  field_simp [hε.ne']
  ring

private lemma integral_prevTent_mul_eq_subinterval {T τ ε : ℝ} {g : ℝ → ℝ}
    (hε : 0 < ε) (hleft : 0 ≤ τ - ε) (hright : τ + ε ≤ T) (hg : IntegrableOn g (Icc 0 T)) :
    (∫ t in 0..T, prevTent τ ε t * g t) = ∫ t in (τ - ε)..(τ + ε), prevTent τ ε t * g t := by
  have hT : 0 ≤ T := by linarith
  have hfg : IntegrableOn (fun t ↦ prevTent τ ε t * g t) (Icc 0 T) :=
    hg.continuousOn_mul (continuous_prevTent τ ε).continuousOn isCompact_Icc
  have hii (a b : ℝ) (hab : a ≤ b) (ha : 0 ≤ a) (hb : b ≤ T) :
      IntervalIntegrable (fun t ↦ prevTent τ ε t * g t) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (hfg.mono_set (Icc_subset_Icc ha hb))
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (hii 0 (τ - ε) hleft le_rfl (by linarith))
    (hii (τ - ε) T (by linarith) hleft le_rfl)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (hii (τ - ε) (τ + ε) (by linarith) hleft hright)
    (hii (τ + ε) T hright (by linarith) le_rfl)
  have hz1 : (∫ t in 0..(τ - ε), prevTent τ ε t * g t) = 0 := by
    have heq : EqOn (fun t ↦ prevTent τ ε t * g t) (fun _ ↦ (0 : ℝ)) (uIcc 0 (τ - ε)) := by
      rw [uIcc_of_le hleft]; intro t ht
      change prevTent τ ε t * g t = 0
      rw [prevTent_eq_zero_of_abs_ge hε
        (by rw [abs_of_nonpos (by linarith [ht.2])]; linarith [ht.2]), zero_mul]
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero]
  have hz2 : (∫ t in (τ + ε)..T, prevTent τ ε t * g t) = 0 := by
    have heq : EqOn (fun t ↦ prevTent τ ε t * g t) (fun _ ↦ (0 : ℝ)) (uIcc (τ + ε) T) := by
      rw [uIcc_of_le hright]; intro t ht
      change prevTent τ ε t * g t = 0
      rw [prevTent_eq_zero_of_abs_ge hε
        (by rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.1]), zero_mul]
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero]
  linarith

private lemma integral_prevTent_eq {T τ ε : ℝ} (hε : 0 < ε) (hleft : 0 ≤ τ - ε)
    (hright : τ + ε ≤ T) :
    (∫ t in 0..T, prevTent τ ε t) = ε := by
  have h := integral_prevTent_mul_eq_subinterval (g := fun _ ↦ (1 : ℝ)) hε hleft hright
    (continuousOn_const.integrableOn_Icc)
  simp only [mul_one] at h
  exact h.trans (integral_prevTent_subinterval hε)

theorem integral_prevTent_le {T τ ε : ℝ} (hT : 0 ≤ T) (hε : 0 < ε) :
    (∫ t in 0..T, prevTent τ ε t) ≤ ε := by
  have ha : min 0 (τ - ε) ≤ 0 := min_le_left _ _
  have hb : T ≤ max T (τ + ε) := le_max_left _ _
  have h1 := intervalIntegral.integral_mono_interval ha hT hb
    (Eventually.of_forall fun t ↦ prevTent_nonneg τ ε t)
    ((continuous_prevTent τ ε).intervalIntegrable (μ := volume) _ _)
  have h2 := integral_prevTent_eq (T := max T (τ + ε) - min 0 (τ - ε)) (τ := τ - min 0 (τ - ε)) hε
    (by linarith [min_le_right 0 (τ - ε)]) (by linarith [le_max_right T (τ + ε)])
  have hshift := intervalIntegral.integral_comp_add_right (fun t ↦ prevTent τ ε t) (min 0 (τ - ε))
    (a := 0) (b := max T (τ + ε) - min 0 (τ - ε))
  simp only [zero_add, sub_add_cancel] at hshift
  have hcongr : (∫ t in 0..(max T (τ + ε) - min 0 (τ - ε)), prevTent τ ε (t + min 0 (τ - ε))) =
      ∫ t in 0..(max T (τ + ε) - min 0 (τ - ε)), prevTent (τ - min 0 (τ - ε)) ε t :=
    intervalIntegral.integral_congr fun t _ ↦ by
      simp only [prevTent, show t + min 0 (τ - ε) - τ = t - (τ - min 0 (τ - ε)) by ring]
  linarith

/-- Approximate-identity convergence of tent averages at every interior point for continuous
functions on $[0, T]$. -/
theorem tendsto_inv_mul_integral_prevTent_of_continuousOn {T τ : ℝ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 T)) (hτ : τ ∈ Ioo 0 T) :
    Tendsto (fun ε : ℝ ↦ ε⁻¹ * ∫ t in 0..T, prevTent τ ε t * g t) (𝓝[>] 0) (𝓝 (g τ)) := by
  have hg_at : ContinuousAt g τ := hg.continuousAt (Icc_mem_nhds hτ.1 hτ.2)
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp hg_at (δ / 2) (half_pos hδ)
  set r : ℝ := min η (min τ (T - τ))
  have hr_pos : 0 < r := lt_min hη_pos (lt_min hτ.1 (sub_pos.mpr hτ.2))
  filter_upwards [Ioo_mem_nhdsGT hr_pos] with ε hε
  have hε_pos : 0 < ε := hε.1
  have hleft : 0 ≤ τ - ε := by
    linarith [hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))]
  have hright : τ + ε ≤ T := by
    linarith [hε.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))]
  have hε_η : ε ≤ η := hε.2.le.trans (min_le_left _ _)
  have hint_g : IntegrableOn g (Icc 0 T) := hg.integrableOn_Icc
  have h1 : ε⁻¹ * (∫ t in 0..T, prevTent τ ε t * g t) - g τ =
      ε⁻¹ * ∫ t in (τ - ε)..(τ + ε), prevTent τ ε t * (g t - g τ) := by
    have h_eq1 := integral_prevTent_mul_eq_subinterval hε_pos hleft hright hint_g
    have h_eq2 : g τ = ε⁻¹ * ∫ t in (τ - ε)..(τ + ε), prevTent τ ε t * g τ := by
      rw [intervalIntegral.integral_mul_const, integral_prevTent_subinterval hε_pos,
        inv_mul_cancel_left₀ hε_pos.ne']
    have hi1 : IntervalIntegrable (fun t ↦ prevTent τ ε t * g t) volume (τ - ε) (τ + ε) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr
        ((hint_g.continuousOn_mul (continuous_prevTent τ ε).continuousOn isCompact_Icc).mono_set
          (Icc_subset_Icc hleft hright))
    have hi2 : IntervalIntegrable (fun t ↦ prevTent τ ε t * g τ) volume (τ - ε) (τ + ε) :=
      ((continuous_prevTent τ ε).mul continuous_const).intervalIntegrable _ _
    rw [h_eq1]
    conv_lhs => rw [h_eq2]
    rw [← mul_sub, ← intervalIntegral.integral_sub hi1 hi2]
    congr 1; exact intervalIntegral.integral_congr fun t _ ↦ (mul_sub _ _ _).symm
  rw [Real.dist_eq, h1, abs_mul, abs_of_pos (inv_pos.mpr hε_pos)]
  have hbnd : |∫ t in (τ - ε)..(τ + ε), prevTent τ ε t * (g t - g τ)| ≤
      ∫ t in (τ - ε)..(τ + ε), prevTent τ ε t * (δ / 2) := by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_
      (((continuous_prevTent τ ε).mul continuous_const).intervalIntegrable _ _)
    refine Eventually.of_forall fun t ht ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (prevTent_nonneg τ ε t)]
    refine mul_le_mul_of_nonneg_left ?_ (prevTent_nonneg τ ε t)
    have hlt : |t - τ| < η := by
      rcases ht.2.eq_or_lt with rfl | ht2
      · rw [add_sub_cancel_left, abs_of_pos hε_pos]
        exact hε.2.trans_le (min_le_left _ _)
      · rw [abs_lt]
        exact ⟨by linarith [ht.1, hε_η], by linarith [ht2, hε_η]⟩
    simpa only [Real.dist_eq] using (hη hlt).le
  calc ε⁻¹ * |∫ t in (τ - ε)..(τ + ε), prevTent τ ε t * (g t - g τ)|
    _ ≤ ε⁻¹ * ∫ t in (τ - ε)..(τ + ε), prevTent τ ε t * (δ / 2) :=
        mul_le_mul_of_nonneg_left hbnd (inv_nonneg.mpr hε_pos.le)
    _ = δ / 2 := by
        rw [intervalIntegral.integral_mul_const, integral_prevTent_subinterval hε_pos,
          inv_mul_cancel_left₀ hε_pos.ne']
    _ < δ := half_lt_self hδ

/-- Almost-everywhere approximate-identity convergence of tent averages on $[0, T]$ for arbitrary
$g \in L^1([0, T])$ via Lebesgue differentiation. -/
theorem ae_tendsto_inv_mul_integral_prevTent {T : ℝ} {g : ℝ → ℝ}
    (hT : 0 ≤ T) (hg : IntegrableOn g (Icc 0 T)) :
    ∀ᵐ τ ∂volume.restrict (Icc 0 T),
      Tendsto (fun ε : ℝ ↦ ε⁻¹ * ∫ t in 0..T, prevTent τ ε t * g t) (𝓝[>] 0) (𝓝 (g τ)) := by
  rcases hT.eq_or_lt with rfl | hT_pos
  · simp [Icc_self]
  let gExt : ℝ → ℝ := (Icc 0 T).indicator g
  have hgExt_int : Integrable gExt volume := (integrable_indicator_iff measurableSet_Icc).mpr hg
  have hLDT := IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub
    (μ := volume) hgExt_int.locallyIntegrable 1
  have h0 : ∀ᵐ τ : ℝ, τ ≠ 0 := by simp [ae_iff, measure_singleton]
  have h1 : ∀ᵐ τ : ℝ, τ ≠ T := by simp [ae_iff, measure_singleton]
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hLDT, h0, h1] with τ hτ_avg hτ0 hτT hτ_mem
  have hτ_ioo : τ ∈ Ioo 0 T := ⟨hτ_mem.1.lt_of_ne' hτ0, hτ_mem.2.lt_of_ne hτT⟩
  have hball_mem : ∀ᶠ ε : ℝ in 𝓝[>] 0, τ ∈ Metric.closedBall τ (1 * ε) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [Metric.mem_closedBall, dist_self]; positivity
  have havg_tend : Tendsto
      (fun ε : ℝ ↦ ⨍ y in Metric.closedBall τ ε, ‖gExt y - gExt τ‖ ∂volume) (𝓝[>] 0) (𝓝 0) :=
    hτ_avg (fun _ : ℝ ↦ τ) id tendsto_id hball_mem
  set r : ℝ := min τ (T - τ)
  have hr_pos : 0 < r := lt_min hτ_ioo.1 (sub_pos.mpr hτ_ioo.2)
  have hnorm_tend : Tendsto
      (fun ε : ℝ ↦ ε⁻¹ * ∫ t in (τ - ε)..(τ + ε), |g t - g τ|) (𝓝[>] 0) (𝓝 0) := by
    have h2 : Tendsto
        (fun ε : ℝ ↦ 2 * ⨍ y in Metric.closedBall τ ε, ‖gExt y - gExt τ‖ ∂volume)
        (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using havg_tend.const_mul 2
    refine h2.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hr_pos] with ε hε
    have hε_pos : 0 < ε := hε.1
    have hleft : 0 ≤ τ - ε := by linarith [hε.2.trans_le (min_le_left _ _)]
    have hright : τ + ε ≤ T := by linarith [hε.2.trans_le (min_le_right _ _)]
    have hball_eq : Metric.closedBall τ ε = Icc (τ - ε) (τ + ε) := Real.closedBall_eq_Icc
    rw [hball_eq, setAverage_eq, Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith), show (τ + ε) - (τ - ε) = 2 * ε by ring,
      smul_eq_mul, show 2 * ((2 * ε)⁻¹ * ∫ x in Icc (τ - ε) (τ + ε), ‖gExt x - gExt τ‖) =
        ε⁻¹ * ∫ x in Icc (τ - ε) (τ + ε), ‖gExt x - gExt τ‖ by field_simp [hε_pos.ne'],
      intervalIntegral.integral_of_le (by linarith),
      Measure.restrict_congr_set Ioc_ae_eq_Icc]
    congr 1
    refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
    have ht_mem : t ∈ Icc 0 T := ⟨hleft.trans ht.1, ht.2.trans hright⟩
    simp [gExt, Set.indicator_of_mem ht_mem, Set.indicator_of_mem hτ_mem, Real.norm_eq_abs]
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hnorm_tend)
  filter_upwards [Ioo_mem_nhdsGT hr_pos] with ε hε
  have hε_pos : 0 < ε := hε.1
  have hleft : 0 ≤ τ - ε := by linarith [hε.2.trans_le (min_le_left _ _)]
  have hright : τ + ε ≤ T := by linarith [hε.2.trans_le (min_le_right _ _)]
  have h_eq1 := integral_prevTent_mul_eq_subinterval hε_pos hleft hright hg
  have h_eq2 : g τ = ε⁻¹ * ∫ t in (τ - ε)..(τ + ε), prevTent τ ε t * g τ := by
    rw [intervalIntegral.integral_mul_const, integral_prevTent_subinterval hε_pos,
      inv_mul_cancel_left₀ hε_pos.ne']
  have hi1 : IntervalIntegrable (fun t ↦ prevTent τ ε t * g t) volume (τ - ε) (τ + ε) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr
      ((hg.continuousOn_mul (continuous_prevTent τ ε).continuousOn isCompact_Icc).mono_set
        (Icc_subset_Icc hleft hright))
  have hi2 : IntervalIntegrable (fun t ↦ prevTent τ ε t * g τ) volume (τ - ε) (τ + ε) :=
    ((continuous_prevTent τ ε).mul continuous_const).intervalIntegrable _ _
  have hsub_int : IntervalIntegrable (fun t ↦ |g t - g τ|) volume (τ - ε) (τ + ε) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr
      (((hg.mono_set (Icc_subset_Icc hleft hright)).sub
        (continuousOn_const.integrableOn_Icc)).norm)
  have hdiff : ε⁻¹ * (∫ t in 0..T, prevTent τ ε t * g t) - g τ =
      ε⁻¹ * ∫ t in (τ - ε)..(τ + ε), prevTent τ ε t * (g t - g τ) := by
    rw [h_eq1]
    conv_lhs => rw [h_eq2]
    rw [← mul_sub, ← intervalIntegral.integral_sub hi1 hi2]
    congr 1; exact intervalIntegral.integral_congr fun t _ ↦ (mul_sub _ _ _).symm
  rw [hdiff, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hε_pos), ← Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hε_pos.le)
  refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_ hsub_int
  refine Eventually.of_forall fun t _ ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (prevTent_nonneg τ ε t)]
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right (prevTent_le_one hε_pos t) (abs_nonneg (g t - g τ))

theorem integrableOn_sirField_comp (β γ : ℝ) {T : ℝ} {u : ℝ → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} (hu : IntegrableOn u (Icc 0 T))
    (hx : ContinuousOn x (Icc 0 T)) :
    IntegrableOn (fun t ↦ sirField β γ (x t) (u t)) (Icc 0 T) := by
  have h1u : IntegrableOn (fun t ↦ 1 - u t) (Icc 0 T) :=
    (continuousOn_const (c := (1 : ℝ)).integrableOn_Icc).sub hu
  have hx0 : ContinuousOn (fun t ↦ x t 0) (Icc 0 T) := (projCoord 0).continuous.comp_continuousOn hx
  have hx1 : ContinuousOn (fun t ↦ x t 1) (Icc 0 T) := (projCoord 1).continuous.comp_continuousOn hx
  have hprod : IntegrableOn (fun t ↦ (1 - u t) * (x t 0 * x t 1)) (Icc 0 T) :=
    h1u.mul_continuousOn (hx0.mul hx1) isCompact_Icc
  have hf0 : IntegrableOn (fun t ↦ (-β * ((1 - u t) * (x t 0 * x t 1))) • sirVec 1 0 0)
      (Icc 0 T) := (hprod.const_mul (-β)).smul_const (sirVec 1 0 0)
  have hf1 : IntegrableOn (fun t ↦ (β * ((1 - u t) * (x t 0 * x t 1)) - γ * x t 1) • sirVec 0 1 0)
      (Icc 0 T) :=
    ((hprod.const_mul β).sub ((hx1.const_mul γ).integrableOn_Icc)).smul_const (sirVec 0 1 0)
  have hf2 : IntegrableOn (fun t ↦ (γ * x t 1) • sirVec 0 0 1) (Icc 0 T) :=
    ((hx1.const_mul γ).integrableOn_Icc).smul_const (sirVec 0 0 1)
  refine ((hf0.add hf1).add hf2).congr (ae_restrict_of_forall_mem measurableSet_Icc fun t _ ↦ ?_)
  ext i; fin_cases i <;> simp <;> ring

/-- Quantitative $L^1$-Grönwall stability bound for `sirTraj` on $[0, T]$. -/
theorem sirTraj_norm_sub_le {β γ T : ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)}
    {u v : ℝ → ℝ} (hT : 0 ≤ T) (hγ : 0 ≤ γ) (hx₀ : x₀ ∈ probSimplex)
    (hu : IsAdmissibleControl T u) (hv : IsAdmissibleControl T v) :
    ∀ t ∈ Icc 0 T, ‖sirTraj β γ T x₀ v t - sirTraj β γ T x₀ u t‖ ≤
      (2 * |β| * ∫ s in 0..T, |v s - u s|) * Real.exp ((4 * |β| + 2 * |γ|) * t) := by
  have hx_mem := sirTraj_mem_probSimplex (β := β) hT hγ hx₀ hu.integrableOn
  have hy_mem := sirTraj_mem_probSimplex (β := β) hT hγ hx₀ hv.integrableOn
  have hx_sol := isCaratheodorySIRSolution_sirTraj (β := β) hT hγ hx₀ hu.integrableOn
  have hy_sol := isCaratheodorySIRSolution_sirTraj (β := β) hT hγ hx₀ hv.integrableOn
  have hxy_cont : ContinuousOn (fun t ↦ sirTraj β γ T x₀ v t - sirTraj β γ T x₀ u t) (Icc 0 T) :=
    (hy_sol.continuousOn hT).sub (hx_sol.continuousOn hT)
  have hx_int := hx_sol.eq_add_intervalIntegral hT hu.integrableOn
  have hy_int := hy_sol.eq_add_intervalIntegral hT hv.integrableOn
  let k : ℝ → ℝ := fun _ ↦ 4 * |β| + 2 * |γ|
  have hk_int : IntegrableOn k (Icc 0 T) := continuousOn_const.integrableOn_Icc
  have hC_nn : 0 ≤ 2 * |β| * ∫ s in 0..T, |v s - u s| :=
    mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hT fun _ _ ↦ abs_nonneg _)
  have h_le : ∀ t ∈ Icc 0 T, ‖sirTraj β γ T x₀ v t - sirTraj β γ T x₀ u t‖ ≤
      (2 * |β| * ∫ s in 0..T, |v s - u s|) +
        ∫ s in 0..t, k s * ‖sirTraj β γ T x₀ v s - sirTraj β γ T x₀ u s‖ := by
    intro t ht
    rw [hy_int t ht, hx_int t ht, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub]
    · have hb_int : IntervalIntegrable (fun s ↦ 2 * |β| * |v s - u s| +
          k s * ‖sirTraj β γ T x₀ v s - sirTraj β γ T x₀ u s‖) volume 0 t := by
        have hvu_ii : IntervalIntegrable (fun s ↦ 2 * |β| * |v s - u s|) volume 0 t :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
            (IntegrableOn.mono_set
              ((hv.integrableOn.sub hu.integrableOn).norm.const_mul (2 * |β|))
              (Icc_subset_Icc_right ht.2))
        have hkx_ii : IntervalIntegrable (fun s ↦ k s * ‖sirTraj β γ T x₀ v s -
            sirTraj β γ T x₀ u s‖) volume 0 t :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
            (IntegrableOn.mono_set (hk_int.mul_continuousOn hxy_cont.norm isCompact_Icc)
              (Icc_subset_Icc_right ht.2))
        exact hvu_ii.add hkx_ii
      have hsplit : ∀ s ∈ Icc 0 t, ‖sirField β γ (sirTraj β γ T x₀ v s) (v s) -
          sirField β γ (sirTraj β γ T x₀ u s) (u s)‖ ≤ 2 * |β| * |v s - u s| +
          k s * ‖sirTraj β γ T x₀ v s - sirTraj β γ T x₀ u s‖ := by
        intro s hs
        have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
        have htri : ‖sirField β γ (sirTraj β γ T x₀ v s) (v s) -
            sirField β γ (sirTraj β γ T x₀ u s) (u s)‖ ≤
            ‖sirField β γ (sirTraj β γ T x₀ v s) (v s) -
              sirField β γ (sirTraj β γ T x₀ v s) (u s)‖ +
            ‖sirField β γ (sirTraj β γ T x₀ v s) (u s) -
              sirField β γ (sirTraj β γ T x₀ u s) (u s)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        have hctl : ‖sirField β γ (sirTraj β γ T x₀ v s) (v s) -
            sirField β γ (sirTraj β γ T x₀ v s) (u s)‖ ≤ 2 * |β| * |v s - u s| := by
          have hmem := hy_mem s hsT
          have h0 : |sirTraj β γ T x₀ v s 0| ≤ 1 :=
            abs_le.mpr ⟨by linarith [hmem.1], coord_le_one_of_mem_probSimplex hmem 0⟩
          have h1 : |sirTraj β γ T x₀ v s 1| ≤ 1 :=
            abs_le.mpr ⟨by linarith [hmem.2.1], coord_le_one_of_mem_probSimplex hmem 1⟩
          have hfd_eq : sirField β γ (sirTraj β γ T x₀ v s) (v s) -
              sirField β γ (sirTraj β γ T x₀ v s) (u s) =
              sirVec (β * (v s - u s) * sirTraj β γ T x₀ v s 0 * sirTraj β γ T x₀ v s 1)
                (-β * (v s - u s) * sirTraj β γ T x₀ v s 0 * sirTraj β γ T x₀ v s 1) 0 := by
            ext i; fin_cases i <;> simp <;> ring
          rw [hfd_eq]
          refine (norm_sirVec_le_add_abs _ _ _).trans ?_
          simp only [abs_zero, add_zero, abs_mul, abs_neg]
          have hb1 : |β| * |v s - u s| * |sirTraj β γ T x₀ v s 0| * |sirTraj β γ T x₀ v s 1| ≤
              |β| * |v s - u s| * 1 * 1 := by
            gcongr
          linarith
        have hst : ‖sirField β γ (sirTraj β γ T x₀ v s) (u s) -
            sirField β γ (sirTraj β γ T x₀ u s) (u s)‖ ≤
            k s * ‖sirTraj β γ T x₀ v s - sirTraj β γ T x₀ u s‖ := by
          set Y := sirTraj β γ T x₀ v s
          set X := sirTraj β γ T x₀ u s
          have hY := hy_mem s hsT
          have hX := hx_mem s hsT
          have hcoord (i : Fin 3) : |Y i - X i| ≤ ‖Y - X‖ := by
            simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (Y - X) i
          have hY1 : |Y 1| ≤ 1 :=
            abs_le.mpr ⟨by linarith [hY.2.1], coord_le_one_of_mem_probSimplex hY 1⟩
          have hX0 : |X 0| ≤ 1 :=
            abs_le.mpr ⟨by linarith [hX.1], coord_le_one_of_mem_probSimplex hX 0⟩
          have hprod : |Y 0 * Y 1 - X 0 * X 1| ≤ 2 * ‖Y - X‖ := by
            calc |Y 0 * Y 1 - X 0 * X 1|
              _ ≤ |(Y 0 - X 0) * Y 1| + |X 0 * (Y 1 - X 1)| := by
                  rw [show Y 0 * Y 1 - X 0 * X 1 = (Y 0 - X 0) * Y 1 + X 0 * (Y 1 - X 1) by ring]
                  exact abs_add_le _ _
              _ ≤ ‖Y - X‖ * 1 + 1 * ‖Y - X‖ := by
                  rw [abs_mul, abs_mul]
                  exact add_le_add (mul_le_mul (hcoord 0) hY1 (abs_nonneg _) (norm_nonneg _))
                    (mul_le_mul hX0 (hcoord 1) (abs_nonneg _) zero_le_one)
              _ = 2 * ‖Y - X‖ := by ring
          have h1u : |1 - u s| ≤ 1 :=
            abs_le.mpr ⟨by linarith [(hu.lt_one hsT).le], by linarith [hu.nonneg hsT]⟩
          have hst_eq : sirField β γ Y (u s) - sirField β γ X (u s) =
              sirVec (-β * (1 - u s) * (Y 0 * Y 1 - X 0 * X 1))
                (β * (1 - u s) * (Y 0 * Y 1 - X 0 * X 1) - γ * (Y 1 - X 1))
                (γ * (Y 1 - X 1)) := by
            ext i; fin_cases i <;> simp <;> ring
          rw [hst_eq]
          refine (norm_sirVec_le_add_abs _ _ _).trans ?_
          have hb0 : |-β * (1 - u s) * (Y 0 * Y 1 - X 0 * X 1)| ≤ 2 * |β| * ‖Y - X‖ := by
            rw [abs_mul, abs_mul, abs_neg]
            calc |β| * |1 - u s| * |Y 0 * Y 1 - X 0 * X 1|
              _ ≤ |β| * 1 * (2 * ‖Y - X‖) := by gcongr
              _ = 2 * |β| * ‖Y - X‖ := by ring
          have hb1 : |β * (1 - u s) * (Y 0 * Y 1 - X 0 * X 1) - γ * (Y 1 - X 1)| ≤
              2 * |β| * ‖Y - X‖ + |γ| * ‖Y - X‖ := by
            have hta := abs_sub (β * (1 - u s) * (Y 0 * Y 1 - X 0 * X 1)) (γ * (Y 1 - X 1))
            rw [abs_mul, abs_mul, abs_mul] at hta
            have hq1 : |β| * |1 - u s| * |Y 0 * Y 1 - X 0 * X 1| ≤ 2 * |β| * ‖Y - X‖ := by
              calc |β| * |1 - u s| * |Y 0 * Y 1 - X 0 * X 1|
                _ ≤ |β| * 1 * (2 * ‖Y - X‖) := by gcongr
                _ = 2 * |β| * ‖Y - X‖ := by ring
            have hq2 : |γ| * |Y 1 - X 1| ≤ |γ| * ‖Y - X‖ := by gcongr; exact hcoord 1
            linarith
          have hb2 : |γ * (Y 1 - X 1)| ≤ |γ| * ‖Y - X‖ := by
            rw [abs_mul]; gcongr; exact hcoord 1
          dsimp only [k]; linarith
        linarith
      calc ‖∫ s in 0..t, (sirField β γ (sirTraj β γ T x₀ v s) (v s) -
            sirField β γ (sirTraj β γ T x₀ u s) (u s))‖
        _ ≤ ∫ s in 0..t, (2 * |β| * |v s - u s| +
            k s * ‖sirTraj β γ T x₀ v s - sirTraj β γ T x₀ u s‖) :=
            intervalIntegral.norm_integral_le_of_norm_le ht.1
              (Eventually.of_forall fun s hs ↦ hsplit s ⟨hs.1.le, hs.2⟩) hb_int
        _ = (∫ s in 0..t, 2 * |β| * |v s - u s|) +
            ∫ s in 0..t, k s * ‖sirTraj β γ T x₀ v s - sirTraj β γ T x₀ u s‖ :=
            intervalIntegral.integral_add
              ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
                (IntegrableOn.mono_set
                  ((hv.integrableOn.sub hu.integrableOn).norm.const_mul (2 * |β|))
                  (Icc_subset_Icc_right ht.2)))
              ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
                (IntegrableOn.mono_set (hk_int.mul_continuousOn hxy_cont.norm isCompact_Icc)
                  (Icc_subset_Icc_right ht.2)))
        _ ≤ (2 * |β| * ∫ s in 0..T, |v s - u s|) +
            ∫ s in 0..t, k s * ‖sirTraj β γ T x₀ v s - sirTraj β γ T x₀ u s‖ := by
            gcongr
            rw [intervalIntegral.integral_const_mul]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
              (Eventually.of_forall fun _ ↦ abs_nonneg _)
              ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
                (hv.integrableOn.sub hu.integrableOn).norm)
    · exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        ((integrableOn_sirField_comp β γ hv.integrableOn (hy_sol.continuousOn hT)).mono_set
          (Icc_subset_Icc_right ht.2))
    · exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        ((integrableOn_sirField_comp β γ hu.integrableOn (hx_sol.continuousOn hT)).mono_set
          (Icc_subset_Icc_right ht.2))
  intro t ht
  have hgr := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hxy_cont.norm hk_int
    (Eventually.of_forall fun _ ↦ by dsimp only [k]; positivity) h_le t ht
  simpa only [k, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm t] using hgr

/-- Second-order Taylor remainder bound for `sirField` on `probSimplex`. -/
theorem norm_sirTaylorRemainder_le {β γ : ℝ} {x y : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ probSimplex) (hy : y ∈ probSimplex) (u v : ℝ) :
    ‖sirField β γ y v - sirField β γ x u - sirStateJacobian β γ x u (y - x) -
        (v - u) • sirControlDeriv β x‖ ≤
      2 * |β| * (|1 - u| * ‖y - x‖ ^ 2 + 4 * |v - u| * ‖y - x‖) := by
  have hcoord (i : Fin 3) : |y i - x i| ≤ ‖y - x‖ := by
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (y - x) i
  have hid : sirField β γ y v - sirField β γ x u - sirStateJacobian β γ x u (y - x) -
      (v - u) • sirControlDeriv β x =
      sirVec (-(β * ((1 - u) * ((y 0 - x 0) * (y 1 - x 1)) -
          (v - u) * ((y 0 - x 0) * x 1 + x 0 * (y 1 - x 1) +
            (y 0 - x 0) * (y 1 - x 1)))))
        (β * ((1 - u) * ((y 0 - x 0) * (y 1 - x 1)) -
          (v - u) * ((y 0 - x 0) * x 1 + x 0 * (y 1 - x 1) +
            (y 0 - x 0) * (y 1 - x 1)))) 0 := by
    ext i; fin_cases i <;> simp [sirStateJacobian_apply, sirControlDeriv_def] <;> ring
  rw [hid]
  refine (norm_sirVec_le_add_abs _ _ _).trans ?_
  rw [abs_zero, add_zero, abs_neg, abs_mul]
  have hx0 : |x 0| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], coord_le_one_of_mem_probSimplex hx 0⟩
  have hx1 : |x 1| ≤ 1 := abs_le.mpr ⟨by linarith [hx.2.1], coord_le_one_of_mem_probSimplex hx 1⟩
  have hyx1 : |y 1 - x 1| ≤ 2 := by
    have h1 := coord_le_one_of_mem_probSimplex hy 1
    have h2 := coord_le_one_of_mem_probSimplex hx 1
    exact abs_le.mpr ⟨by linarith [hy.2.1], by linarith [hx.2.1]⟩
  have hquad : |(1 - u) * ((y 0 - x 0) * (y 1 - x 1))| ≤ |1 - u| * ‖y - x‖ ^ 2 := by
    rw [abs_mul, abs_mul, sq]
    gcongr
    · exact hcoord 0
    · exact hcoord 1
  have hlin : |(y 0 - x 0) * x 1 + x 0 * (y 1 - x 1) + (y 0 - x 0) * (y 1 - x 1)| ≤
      4 * ‖y - x‖ := by
    have ht1 : |(y 0 - x 0) * x 1 + x 0 * (y 1 - x 1) + (y 0 - x 0) * (y 1 - x 1)| ≤
        |(y 0 - x 0) * x 1| + |x 0 * (y 1 - x 1)| + |(y 0 - x 0) * (y 1 - x 1)| := by
      linarith [abs_add_le ((y 0 - x 0) * x 1 + x 0 * (y 1 - x 1)) ((y 0 - x 0) * (y 1 - x 1)),
        abs_add_le ((y 0 - x 0) * x 1) (x 0 * (y 1 - x 1))]
    rw [abs_mul, abs_mul, abs_mul] at ht1
    have ha : |y 0 - x 0| * |x 1| ≤ ‖y - x‖ * 1 := by gcongr; exact hcoord 0
    have hb : |x 0| * |y 1 - x 1| ≤ 1 * ‖y - x‖ := by gcongr; exact hcoord 1
    have hc : |y 0 - x 0| * |y 1 - x 1| ≤ ‖y - x‖ * 2 := by gcongr; exact hcoord 0
    linarith
  have hsub : |(1 - u) * ((y 0 - x 0) * (y 1 - x 1)) -
      (v - u) * ((y 0 - x 0) * x 1 + x 0 * (y 1 - x 1) + (y 0 - x 0) * (y 1 - x 1))| ≤
      |1 - u| * ‖y - x‖ ^ 2 + 4 * |v - u| * ‖y - x‖ := by
    refine (abs_sub _ _).trans (add_le_add hquad ?_)
    rw [abs_mul]
    calc |v - u| * |(y 0 - x 0) * x 1 + x 0 * (y 1 - x 1) + (y 0 - x 0) * (y 1 - x 1)|
      _ ≤ |v - u| * (4 * ‖y - x‖) := by gcongr
      _ = 4 * |v - u| * ‖y - x‖ := by ring
  nlinarith [abs_nonneg β]

/-- Exact $L^1$-AC adjoint duality formula for the Bolza terminal-removed difference
$(R_v(T) - R_u(T)) / \gamma$. -/
theorem terminal_removed_sub_eq_adjoint_pairing {β γ T : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {u v : ℝ → ℝ}
    (hT : 0 ≤ T) (hγ : 0 < γ) (hx₀ : x₀ ∈ probSimplex)
    (hu : IsAdmissibleControl T u) (hv : IsAdmissibleControl T v) :
    (sirTraj β γ T x₀ v T 2 - sirTraj β γ T x₀ u T 2) / γ =
      ∫ t in 0..T, ((-prevalenceSwitchingSignal β γ T x₀ u t) * (v t - u t) +
        inner ℝ (prevalenceAdjoint β γ T x₀ u t)
          (sirField β γ (sirTraj β γ T x₀ v t) (v t) -
            sirField β γ (sirTraj β γ T x₀ u t) (u t) -
            sirStateJacobian β γ (sirTraj β γ T x₀ u t) (u t)
              (sirTraj β γ T x₀ v t - sirTraj β γ T x₀ u t) -
            (v t - u t) • sirControlDeriv β (sirTraj β γ T x₀ u t))) := by
  set x := sirTraj β γ T x₀ u
  set y := sirTraj β γ T x₀ v
  set p := prevalenceAdjoint β γ T x₀ u
  let A : ℝ → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    fun t ↦ sirStateJacobian β γ (x t) (u t)
  let q : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦
    sirField β γ (y t) (v t) - sirField β γ (x t) (u t) - A t (y t - x t)
  have hx_sol := isCaratheodorySIRSolution_sirTraj (β := β) hT hγ.le hx₀ hu.integrableOn
  have hy_sol := isCaratheodorySIRSolution_sirTraj (β := β) hT hγ.le hx₀ hv.integrableOn
  have hp_cont := continuousOn_prevalenceAdjoint (β := β) hT hγ.le hx₀ hu.integrableOn
  have hxy_cont : ContinuousOn (fun t ↦ y t - x t) (Icc 0 T) :=
    (hy_sol.continuousOn hT).sub (hx_sol.continuousOn hT)
  have hA_int := integrableOn_sirStateJacobian β γ (hx_sol.continuousOn hT) hu.integrableOn
  have hf_x := integrableOn_sirField_comp β γ hu.integrableOn (hx_sol.continuousOn hT)
  have hf_y := integrableOn_sirField_comp β γ hv.integrableOn (hy_sol.continuousOn hT)
  have hA_comp : IntegrableOn (fun t ↦ A t (y t - x t)) (Icc 0 T) := by
    have h1u : IntegrableOn (fun t ↦ 1 - u t) (Icc 0 T) :=
      (continuousOn_const (c := (1 : ℝ)).integrableOn_Icc).sub hu.integrableOn
    have hc_prod : ContinuousOn
        (fun t ↦ x t 1 * (y t 0 - x t 0) + x t 0 * (y t 1 - x t 1)) (Icc 0 T) :=
      (((projCoord 1).continuous.comp_continuousOn (hx_sol.continuousOn hT)).mul
        ((projCoord 0).continuous.comp_continuousOn hxy_cont)).add
        (((projCoord 0).continuous.comp_continuousOn (hx_sol.continuousOn hT)).mul
          ((projCoord 1).continuous.comp_continuousOn hxy_cont))
    have hterm : IntegrableOn
        (fun t ↦ -β * (1 - u t) * (x t 1 * (y t 0 - x t 0) + x t 0 * (y t 1 - x t 1)))
        (Icc 0 T) :=
      IntegrableOn.mul_continuousOn (h1u.const_mul (-β)) hc_prod isCompact_Icc
    have hdy1 : IntegrableOn (fun t ↦ γ * (y t 1 - x t 1)) (Icc 0 T) :=
      (((projCoord 1).continuous.comp_continuousOn hxy_cont).const_mul γ).integrableOn_Icc
    have hf0 := hterm.smul_const (sirVec 1 0 0)
    have hf1 := (hterm.neg.sub hdy1).smul_const (sirVec 0 1 0)
    have hf2 := hdy1.smul_const (sirVec 0 0 1)
    refine ((hf0.add hf1).add hf2).congr (ae_restrict_of_forall_mem measurableSet_Icc fun t _ ↦ ?_)
    ext i; fin_cases i <;> simp [A, sirStateJacobian_apply]
  have hq_int : IntegrableOn q (Icc 0 T) := (hf_y.sub hf_x).sub hA_comp
  have hy_eq : ∀ t ∈ Icc 0 T, (y t - x t) = (y 0 - x 0) +
      ∫ s in 0..t, (A s (y s - x s) + q s) := by
    intro t ht
    dsimp only [x, y]
    rw [hy_sol.eq_add_intervalIntegral hT hv.integrableOn t ht,
      hx_sol.eq_add_intervalIntegral hT hu.integrableOn t ht]
    have h0 : sirTraj β γ T x₀ u 0 = x₀ := hx_sol.1
    have h0' : sirTraj β γ T x₀ v 0 = x₀ := hy_sol.1
    have hadj : (∫ s in 0..t, (A s (y s - x s) + q s)) =
        (∫ s in 0..t, sirField β γ (y s) (v s)) -
          ∫ s in 0..t, sirField β γ (x s) (u s) := by
      have hsub : (fun s ↦ A s (y s - x s) + q s) =
          fun s ↦ sirField β γ (y s) (v s) - sirField β γ (x s) (u s) := by
        ext s; dsimp only [q]; abel
      rw [hsub, intervalIntegral.integral_sub]
      · exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (hf_y.mono_set (Icc_subset_Icc_right ht.2))
      · exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (hf_x.mono_set (Icc_subset_Icc_right ht.2))
    rw [hadj, h0, h0', sub_self, zero_add]; abel
  have hdual := ODE.inner_adjoint_sub_eq_integral hT hA_int.aestronglyMeasurable hA_int.norm hq_int
    (integrableOn_zero (μ := volume)) hxy_cont hp_cont hy_eq
    (fun t ht ↦ by
      rw [prevalenceAdjoint_terminal]
      simpa only [add_zero] using
        prevalenceAdjoint_eq_add_intervalIntegral (β := β) hT hγ.le hx₀ hu.integrableOn t ht)
  have h0_eq : y 0 - x 0 = 0 := by simp [x, y]
  have hT_inner : inner ℝ (p T) (y T - x T) = (y T 2 - x T 2) / γ := by
    dsimp only [p, x, y]
    rw [prevalenceAdjoint_terminal, inner_prevalenceTerminalCostate, PiLp.sub_apply]
  rw [h0_eq, inner_zero_right, sub_zero, hT_inner] at hdual
  simp only [inner_zero_left, sub_zero] at hdual
  rw [hdual]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards with t _
  have hsplit : inner ℝ (p t) (q t) = (-prevalenceSwitchingSignal β γ T x₀ u t) * (v t - u t) +
      inner ℝ (p t) (q t - (v t - u t) • sirControlDeriv β (x t)) := by
    rw [inner_sub_right (y := q t), inner_smul_right, inner_prevalenceAdjoint_sirControlDeriv]
    ring
  simpa only [q, A] using hsplit

end Papers.arxiv_2311_05738
