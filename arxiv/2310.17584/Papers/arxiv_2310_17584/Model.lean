module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristina Cipriani, Alessandro Scagliotti,
   Tobias Wöhrer, "A minimax optimal control approach for robust neural ODEs", arXiv:2310.17584,
   https://arxiv.org/abs/2310.17584. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Caratheodory
public import PaperLib.Optimization.VariationalAnalysis.ConvexTaylor
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Robust Neural ODE Control Model, Carathéodory Trajectories, and Minimax PMP Formulations

Formalization of Section 2 ("Robust control model") of Cipriani, Scagliotti, and Wöhrer,
"A minimax optimal control approach for robust neural ODEs" (`arXiv:2310.17584`):

1. **Canonical Euclidean and $L^2$ carriers**: `StateVec`, `ControlVec`, `PerturbedStates`,
   `EnsembleState`, `ControlLp`, and the metric space `AdmissibleControl T m U`.
2. **Standing regularity hypotheses `(A1)` and `(A2)`**: `IsRegularDynamics` and
   `IsAdmissibleTerminalCost`, together with their definitional unfoldings and accessors.
3. **Ensemble vector field and Carathéodory trajectories**: `ensembleField`, $L^1$-Carathéodory
   well-posedness (`isCaratheodoryLipschitzOn_particle`, `isCaratheodoryLipschitzOn_ensemble`),
   unique forward trajectories (`particleTraj`, `ensembleTraj`), uniform $C^0$ a priori bounds,
   and $L^2$-to-$C^0$ continuity (`exists_ball_subset_c0_ball_ensembleTraj`).
4. **Admissible processes, minimax functional, strong local minimizers, and PMP predicates**:
   `IsAdmissibleProcess`, `ensembleTerminalCost`, `minimaxCost`, `convexOn_ensembleTerminalCost`,
   the max-sum interchange identity `minimaxCost_eq_sup_multiIndex`, `IsStrongLocalMin` and its
   metric-ball consequence `IsStrongLocalMin.metric_local_min`, `ensembleHamiltonian`, the repaired
   backward adjoint extremal predicate `IsMinimaxPMPExtremal`, the literal compiled-source
   sign-unrepaired predicate `IsMinimaxPMPExtremalUnrepaired`, and the weighted smooth problem
   `weightedSmoothCost` / `IsWeightedSmoothPMPExtremal`.
-/

@[expose] public section

open Filter Function MeasureTheory Set Topology
open scoped BigOperators NNReal RealInnerProductSpace

namespace Papers.arxiv_2310_17584

/-! ### 1. Canonical Euclidean and $L^2$ Carriers -/

section Carriers

/-- State vector in `ℝ^d` equipped with the standard Euclidean inner product. -/
abbrev StateVec (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- Control vector in `ℝ^m` equipped with the standard Euclidean inner product. -/
abbrev ControlVec (m : ℕ) : Type := EuclideanSpace ℝ (Fin m)

/-- Collection of `N` perturbed states in `(ℝ^d)^N` with the `ℓ²` product inner product. -/
abbrev PerturbedStates (N d : ℕ) : Type :=
  PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d))

/-- Whole ensemble state in `((ℝ^d)^N)^M` with the nested `ℓ²` inner product. -/
abbrev EnsembleState (M N d : ℕ) : Type :=
  PiLp 2 (fun _ : Fin M ↦ PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)))

/-- Ambient control space `L²([0, T], ℝ^m)`. -/
abbrev ControlLp (T : ℝ) (m : ℕ) : Type :=
  MeasureTheory.Lp (EuclideanSpace ℝ (Fin m)) 2
    (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) T))

/-- Admissible control `u ∈ L²([0, T], U)` taking values in `U` almost everywhere on `[0, T]`. -/
@[ext]
structure AdmissibleControl (T : ℝ) (m : ℕ) (U : Set (ControlVec m)) : Type where
  /-- Underlying `L²([0, T], ℝ^m)` element. -/
  toLp : ControlLp T m
  /-- Almost-everywhere membership of `u(t)` in `U` on `[0, T]`. -/
  ae_mem : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) T)), toLp t ∈ U

/-- The coercion `AdmissibleControl.toLp` is injective. -/
theorem AdmissibleControl.toLp_injective {T : ℝ} {m : ℕ} {U : Set (ControlVec m)} :
    Function.Injective (AdmissibleControl.toLp (T := T) (m := m) (U := U)) :=
  fun _ _ h ↦ AdmissibleControl.ext h

/-- Metric space structure on `AdmissibleControl T m U` induced by `L²([0, T], ℝ^m)`. -/
noncomputable instance instMetricSpaceAdmissibleControl
    (T : ℝ) (m : ℕ) (U : Set (ControlVec m)) :
    MetricSpace (AdmissibleControl T m U) :=
  MetricSpace.induced AdmissibleControl.toLp AdmissibleControl.toLp_injective inferInstance

/-- Distance on `AdmissibleControl T m U` is the `L²` norm of the difference. -/
@[simp, grind =]
theorem AdmissibleControl.dist_def {T : ℝ} {m : ℕ} {U : Set (ControlVec m)}
    (u v : AdmissibleControl T m U) : dist u v = ‖u.toLp - v.toLp‖ :=
  dist_eq_norm u.toLp v.toLp

end Carriers

/-! ### 2. Standing Regularity Assumptions `(A1)` and `(A2)` -/

section Assumptions

/-- Standing assumption `(A1)`: `F : E × ℝ^m → E` is jointly continuous, `C²` in the state
variable for each control, and satisfies `‖F(x, ω) - F(y, ω)‖ ≤ C (‖ω‖ + 1) ‖x - y‖` for some
`C > 0` uniformly over `x, y ∈ E` and `ω ∈ ℝ^m`. -/
def IsRegularDynamics {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
    (F : E → ControlVec m → E) : Prop :=
  Continuous (Function.uncurry F) ∧
    (∀ ω, ContDiff ℝ 2 (fun x ↦ F x ω)) ∧
    ∃ C > 0, ∀ x y ω, ‖F x ω - F y ω‖ ≤ C * (‖ω‖ + 1) * ‖x - y‖

/-- Definitional unfolding of `IsRegularDynamics`. -/
theorem isRegularDynamics_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
    (F : E → ControlVec m → E) :
    IsRegularDynamics F =
      (Continuous (Function.uncurry F) ∧
        (∀ ω, ContDiff ℝ 2 (fun x ↦ F x ω)) ∧
        ∃ C > 0, ∀ x y ω, ‖F x ω - F y ω‖ ≤ C * (‖ω‖ + 1) * ‖x - y‖) := rfl

/-- Characterization of `IsRegularDynamics`. -/
@[simp, grind =]
theorem isRegularDynamics_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
    (F : E → ControlVec m → E) :
    IsRegularDynamics F ↔
      Continuous (Function.uncurry F) ∧
        (∀ ω, ContDiff ℝ 2 (fun x ↦ F x ω)) ∧
        ∃ C > 0, ∀ x y ω, ‖F x ω - F y ω‖ ≤ C * (‖ω‖ + 1) * ‖x - y‖ := Iff.rfl

namespace IsRegularDynamics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
  {F : E → ControlVec m → E}

/-- Joint continuity of `F` on `E × ℝ^m`. -/
theorem continuous (hF : IsRegularDynamics F) : Continuous (Function.uncurry F) := hF.1

/-- `C²` regularity of `x ↦ F(x, ω)` for each `ω ∈ ℝ^m`. -/
theorem contDiff_state (hF : IsRegularDynamics F) (ω : ControlVec m) :
    ContDiff ℝ 2 (fun x ↦ F x ω) := hF.2.1 ω

/-- `C¹` regularity of `x ↦ F(x, ω)` for each `ω ∈ ℝ^m`. -/
theorem contDiff_one_state (hF : IsRegularDynamics F) (ω : ControlVec m) :
    ContDiff ℝ 1 (fun x ↦ F x ω) :=
  (hF.contDiff_state ω).of_le one_le_two

/-- Fréchet differentiability of `x ↦ F(x, ω)` for each `ω ∈ ℝ^m`. -/
theorem differentiable_state (hF : IsRegularDynamics F) (ω : ControlVec m) :
    Differentiable ℝ (fun x ↦ F x ω) :=
  (hF.contDiff_one_state ω).differentiable one_ne_zero

/-- Existence of a positive Lipschitz constant `C` in
`‖F(x, ω) - F(y, ω)‖ ≤ C (‖ω‖ + 1) ‖x - y‖`. -/
theorem exists_lipschitz_const (hF : IsRegularDynamics F) :
    ∃ C > 0, ∀ x y ω, ‖F x ω - F y ω‖ ≤ C * (‖ω‖ + 1) * ‖x - y‖ := hF.2.2

/-- Operator norm bound on the state Fréchet derivative `D_x F(x, ω)`. -/
theorem norm_fderiv_le (_hF : IsRegularDynamics F) {C : ℝ} (hC : 0 ≤ C)
    (hLip : ∀ x y ω, ‖F x ω - F y ω‖ ≤ C * (‖ω‖ + 1) * ‖x - y‖)
    (x : E) (ω : ControlVec m) :
    ‖fderiv ℝ (fun z ↦ F z ω) x‖ ≤ C * (‖ω‖ + 1) := by
  have hK : 0 ≤ C * (‖ω‖ + 1) := by positivity
  have hL : LipschitzWith ⟨C * (‖ω‖ + 1), hK⟩ (fun z ↦ F z ω) :=
    LipschitzWith.of_dist_le_mul fun z y ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      exact hLip z y ω
  exact norm_fderiv_le_of_lipschitz ℝ hL

/-- Uniform affine growth bound `‖F(x, ω)‖ ≤ K (‖x‖ + 1)` on a compact control set `U`. -/
theorem norm_le_affine (hF : IsRegularDynamics F) {U : Set (ControlVec m)} (hU : IsCompact U) :
    ∃ K ≥ 0, ∀ x : E, ∀ ω ∈ U, ‖F x ω‖ ≤ K * (‖x‖ + 1) := by
  obtain ⟨C, hC_pos, hLip⟩ := hF.exists_lipschitz_const
  obtain ⟨R_U, hR_U⟩ := hU.isBounded.exists_norm_le
  have hcont0 : Continuous (fun ω : ControlVec m ↦ F 0 ω) :=
    hF.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨B₀, hB₀⟩ := hU.exists_bound_of_continuousOn hcont0.continuousOn
  set K : ℝ := max (C * (max R_U 0 + 1)) (max B₀ 0)
  refine ⟨K, le_trans (le_max_right _ _) (le_max_right _ _), fun x ω hω ↦ ?_⟩
  have hω_le : ‖ω‖ ≤ max R_U 0 := (hR_U ω hω).trans (le_max_left _ _)
  have h0_le : ‖F 0 ω‖ ≤ max B₀ 0 := (hB₀ ω hω).trans (le_max_left _ _)
  have hC_le : C * (‖ω‖ + 1) ≤ K :=
    (mul_le_mul_of_nonneg_left (by linarith) hC_pos.le).trans (le_max_left _ _)
  have h0_le' : ‖F 0 ω‖ ≤ K := h0_le.trans (le_max_right _ _)
  calc ‖F x ω‖
      = ‖(F x ω - F 0 ω) + F 0 ω‖ := by abel_nf
    _ ≤ ‖F x ω - F 0 ω‖ + ‖F 0 ω‖ := norm_add_le _ _
    _ ≤ C * (‖ω‖ + 1) * ‖x - 0‖ + ‖F 0 ω‖ := by gcongr; exact hLip x 0 ω
    _ = C * (‖ω‖ + 1) * ‖x‖ + ‖F 0 ω‖ := by rw [sub_zero]
    _ ≤ K * ‖x‖ + K := by gcongr
    _ = K * (‖x‖ + 1) := by ring

end IsRegularDynamics

/-- Standing assumption `(A2)`: each terminal cost `g_i : ℝ^d → ℝ` is globally convex, `C¹`, and
bounded from below. -/
def IsAdmissibleTerminalCost {M d : ℕ} (g : Fin M → StateVec d → ℝ) : Prop :=
  ∀ i, ConvexOn ℝ Set.univ (g i) ∧ ContDiff ℝ 1 (g i) ∧ BddBelow (Set.range (g i))

/-- Definitional unfolding of `IsAdmissibleTerminalCost`. -/
theorem isAdmissibleTerminalCost_def {M d : ℕ} (g : Fin M → StateVec d → ℝ) :
    IsAdmissibleTerminalCost g =
      (∀ i, ConvexOn ℝ Set.univ (g i) ∧ ContDiff ℝ 1 (g i) ∧ BddBelow (Set.range (g i))) := rfl

/-- Characterization of `IsAdmissibleTerminalCost`. -/
@[simp, grind =]
theorem isAdmissibleTerminalCost_iff {M d : ℕ} (g : Fin M → StateVec d → ℝ) :
    IsAdmissibleTerminalCost g ↔
      ∀ i, ConvexOn ℝ Set.univ (g i) ∧ ContDiff ℝ 1 (g i) ∧ BddBelow (Set.range (g i)) :=
  Iff.rfl

namespace IsAdmissibleTerminalCost

variable {M d : ℕ} {g : Fin M → StateVec d → ℝ}

/-- Global convexity of `g i`. -/
theorem convexOn (hg : IsAdmissibleTerminalCost g) (i : Fin M) :
    ConvexOn ℝ Set.univ (g i) := (hg i).1

/-- `C¹` regularity of `g i`. -/
theorem contDiff (hg : IsAdmissibleTerminalCost g) (i : Fin M) :
    ContDiff ℝ 1 (g i) := (hg i).2.1

/-- Fréchet differentiability of `g i`. -/
theorem differentiable (hg : IsAdmissibleTerminalCost g) (i : Fin M) :
    Differentiable ℝ (g i) :=
  (hg.contDiff i).differentiable one_ne_zero

/-- Continuity of `g i`. -/
theorem continuous (hg : IsAdmissibleTerminalCost g) (i : Fin M) :
    Continuous (g i) :=
  (hg.differentiable i).continuous

/-- Lower boundedness of the range of `g i`. -/
theorem bddBelow (hg : IsAdmissibleTerminalCost g) (i : Fin M) :
    BddBelow (Set.range (g i)) := (hg i).2.2

end IsAdmissibleTerminalCost

end Assumptions

/-! ### 3. Ensemble Vector Field and Carathéodory ODE Trajectories -/

section Trajectories

/-- Componentwise ensemble vector field `ℱ(X, ω)` on `((ℝ^d)^N)^M`. -/
def ensembleField {M N d m : ℕ} (F : StateVec d → ControlVec m → StateVec d)
    (X : EnsembleState M N d) (ω : ControlVec m) : EnsembleState M N d :=
  WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun j ↦ F (X i j) ω

/-- Definitional unfolding of `ensembleField`. -/
theorem ensembleField_def {M N d m : ℕ} (F : StateVec d → ControlVec m → StateVec d)
    (X : EnsembleState M N d) (ω : ControlVec m) :
    ensembleField F X ω = WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun j ↦ F (X i j) ω := rfl

/-- Coordinate evaluation of `ensembleField`. -/
@[simp, grind =]
theorem ensembleField_apply {M N d m : ℕ} (F : StateVec d → ControlVec m → StateVec d)
    (X : EnsembleState M N d) (ω : ControlVec m) (i : Fin M) (j : Fin N) :
    ensembleField F X ω i j = F (X i j) ω := rfl

private noncomputable def ensembleToPiCLM (M N d : ℕ) :
    EnsembleState M N d →L[ℝ] (Fin M → Fin N → StateVec d) :=
  ContinuousLinearMap.pi fun i ↦
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ StateVec d)).toContinuousLinearMap.comp
      ((ContinuousLinearMap.proj (R := ℝ) i).comp
        (PiLp.continuousLinearEquiv 2 ℝ
          (fun _ : Fin M ↦ PerturbedStates N d)).toContinuousLinearMap)

private noncomputable def piToEnsembleCLM (M N d : ℕ) :
    (Fin M → Fin N → StateVec d) →L[ℝ] EnsembleState M N d :=
  (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin M ↦ PerturbedStates N d)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i ↦
      (PiLp.continuousLinearEquiv 2 ℝ
        (fun _ : Fin N ↦ StateVec d)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.proj i))

private noncomputable def ensembleEvalCLM (M N d : ℕ) (i : Fin M) (j : Fin N) :
    EnsembleState M N d →L[ℝ] StateVec d :=
  (ContinuousLinearMap.proj j).comp ((ContinuousLinearMap.proj i).comp (ensembleToPiCLM M N d))

@[simp]
private lemma ensembleEvalCLM_apply (M N d : ℕ) (i : Fin M) (j : Fin N)
    (X : EnsembleState M N d) : ensembleEvalCLM M N d i j X = X i j := rfl

/-- Regularity `(A1)` is preserved under lifting `F` to `ensembleField F`. -/
theorem isRegularDynamics_ensembleField {M N d m : ℕ}
    {F : StateVec d → ControlVec m → StateVec d} (hF : IsRegularDynamics F) :
    IsRegularDynamics (ensembleField (M := M) (N := N) F) := by
  refine ⟨?_, fun ω ↦ ?_, ?_⟩
  · have hcoord : Continuous (fun p : EnsembleState M N d × ControlVec m ↦
        fun i : Fin M ↦ fun j : Fin N ↦ F (p.1 i j) p.2) :=
      continuous_pi fun i ↦ continuous_pi fun j ↦
        hF.continuous.comp
          ((((PiLp.continuous_apply 2 (fun _ : Fin N ↦ StateVec d) j).comp
            (PiLp.continuous_apply 2 (fun _ : Fin M ↦ PerturbedStates N d) i)).comp
              continuous_fst).prodMk continuous_snd)
    exact (piToEnsembleCLM M N d).continuous.comp hcoord
  · have hpi : ContDiff ℝ 2 (fun X : EnsembleState M N d ↦
        fun i : Fin M ↦ fun j : Fin N ↦ F (X i j) ω) :=
      contDiff_pi.2 fun i ↦ contDiff_pi.2 fun j ↦
        (hF.contDiff_state ω).comp (ensembleEvalCLM M N d i j).contDiff
    exact (piToEnsembleCLM M N d).contDiff.comp hpi
  · obtain ⟨C, hC_pos, hLip⟩ := hF.exists_lipschitz_const
    refine ⟨C, hC_pos, fun X Y ω ↦ ?_⟩
    have hsq : ‖ensembleField F X ω - ensembleField F Y ω‖ ^ 2 ≤
        (C * (‖ω‖ + 1) * ‖X - Y‖) ^ 2 := by
      rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      have hL : ∀ i : Fin M,
          ‖(ensembleField F X ω - ensembleField F Y ω).ofLp i‖ ^ 2 =
            ∑ j : Fin N, ‖F (X i j) ω - F (Y i j) ω‖ ^ 2 := fun i ↦ by
        rw [PiLp.norm_sq_eq_of_L2]
        rfl
      have hR : ∀ i : Fin M,
          ‖(X - Y).ofLp i‖ ^ 2 = ∑ j : Fin N, ‖X i j - Y i j‖ ^ 2 := fun i ↦ by
        rw [PiLp.norm_sq_eq_of_L2]
        rfl
      simp_rw [hL, hR]
      calc ∑ i : Fin M, ∑ j : Fin N, ‖F (X i j) ω - F (Y i j) ω‖ ^ 2
          ≤ ∑ i : Fin M, ∑ j : Fin N, (C * (‖ω‖ + 1) * ‖X i j - Y i j‖) ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
              have hnn : 0 ≤ C * (‖ω‖ + 1) * ‖X i j - Y i j‖ := by positivity
              exact sq_le_sq' (by linarith [norm_nonneg (F (X i j) ω - F (Y i j) ω)])
                (hLip (X i j) (Y i j) ω)
        _ = (C * (‖ω‖ + 1)) ^ 2 * ∑ i : Fin M, ∑ j : Fin N, ‖X i j - Y i j‖ ^ 2 := by
              simp_rw [mul_pow, ← Finset.mul_sum]
    exact le_of_sq_le_sq hsq (by positivity)

/-- `L¹`-Carathéodory-Lipschitz property of a controlled vector field with explicit constant
`C > 0`. -/
theorem isCaratheodoryLipschitzOn_particle_of_const
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
    {F : E → ControlVec m → E} (hF : IsRegularDynamics F)
    {C : ℝ} (hC : 0 < C) (hLip : ∀ x y ω, ‖F x ω - F y ω‖ ≤ C * (‖ω‖ + 1) * ‖x - y‖)
    {T : ℝ} (hT : 0 ≤ T) {U : Set (ControlVec m)} (hU : IsCompact U)
    (u : AdmissibleControl T m U) :
    ODE.IsCaratheodoryLipschitzOn (fun t x ↦ F x (u.toLp t)) 0 T
      (fun t ↦ C * (‖u.toLp t‖ + 1)) := by
  have : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) T)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  have hu_int : Integrable u.toLp (volume.restrict (Set.Icc (0 : ℝ) T)) :=
    (Lp.memLp u.toLp).integrable one_le_two
  have hk_int : IntegrableOn (fun t ↦ C * (‖u.toLp t‖ + 1)) (Set.Icc (0 : ℝ) T) :=
    (hu_int.norm.add (integrable_const (1 : ℝ))).const_mul C
  have hmeas : ∀ x, AEStronglyMeasurable (fun t ↦ F x (u.toLp t))
      (volume.restrict (Set.Icc (0 : ℝ) T)) := fun x ↦
    (hF.continuous.comp (continuous_const.prodMk continuous_id)).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable u.toLp)
  have hcont0 : Continuous (fun ω : ControlVec m ↦ F 0 ω) :=
    hF.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨B₀, hB₀⟩ := hU.exists_bound_of_continuousOn hcont0.continuousOn
  have h0_int : IntegrableOn (fun t ↦ F 0 (u.toLp t)) (Set.Icc (0 : ℝ) T) := by
    refine (integrable_const B₀).mono' (hmeas 0) ?_
    filter_upwards [u.ae_mem] with t ht
    exact hB₀ (u.toLp t) ht
  exact (ODE.isCaratheodoryLipschitzOn_iff _ _ _ _).2
    ⟨hT, hk_int, Eventually.of_forall fun t ↦ by positivity, hmeas, h0_int,
      Eventually.of_forall fun t x y ↦ hLip x y (u.toLp t)⟩

/-- `L¹`-Carathéodory-Lipschitz property of the single-particle controlled vector field on
`[0, T]`. -/
theorem isCaratheodoryLipschitzOn_particle {d m : ℕ}
    {F : StateVec d → ControlVec m → StateVec d} (hF : IsRegularDynamics F)
    {T : ℝ} (hT : 0 ≤ T) {U : Set (ControlVec m)} (hU : IsCompact U)
    (u : AdmissibleControl T m U) :
    ∃ C > 0, ODE.IsCaratheodoryLipschitzOn (fun t x ↦ F x (u.toLp t)) 0 T
      (fun t ↦ C * (‖u.toLp t‖ + 1)) := by
  obtain ⟨C, hC, hLip⟩ := hF.exists_lipschitz_const
  exact ⟨C, hC, isCaratheodoryLipschitzOn_particle_of_const hF hC hLip hT hU u⟩

/-- `L¹`-Carathéodory-Lipschitz property of the ensemble controlled vector field on `[0, T]`. -/
theorem isCaratheodoryLipschitzOn_ensemble {M N d m : ℕ}
    {F : StateVec d → ControlVec m → StateVec d} (hF : IsRegularDynamics F)
    {T : ℝ} (hT : 0 ≤ T) {U : Set (ControlVec m)} (hU : IsCompact U)
    (u : AdmissibleControl T m U) :
    ∃ C > 0, ODE.IsCaratheodoryLipschitzOn
      (fun t X ↦ ensembleField (M := M) (N := N) F X (u.toLp t)) 0 T
      (fun t ↦ C * (‖u.toLp t‖ + 1)) := by
  have hensF := isRegularDynamics_ensembleField (M := M) (N := N) hF
  obtain ⟨C, hC, hLip⟩ := hensF.exists_lipschitz_const
  exact ⟨C, hC, isCaratheodoryLipschitzOn_particle_of_const hensF hC hLip hT hU u⟩

/-- Unique global Carathéodory solution on `[0, T]` of `x'(t) = F(x(t), u(t))` with
`x(0) = x₀`. -/
noncomputable def particleTraj {d m : ℕ} {F : StateVec d → ControlVec m → StateVec d}
    (hF : IsRegularDynamics F) {T : ℝ} (hT : 0 ≤ T) {U : Set (ControlVec m)}
    (hU : IsCompact U) (u : AdmissibleControl T m U) (x₀ : StateVec d) : ℝ → StateVec d :=
  (isCaratheodoryLipschitzOn_particle hF hT hU u).choose_spec.2.forwardSol x₀

/-- Initial condition `particleTraj hF hT hU u x₀ 0 = x₀`. -/
@[simp, grind =]
theorem particleTraj_initial {d m : ℕ} {F : StateVec d → ControlVec m → StateVec d}
    (hF : IsRegularDynamics F) {T : ℝ} (hT : 0 ≤ T) {U : Set (ControlVec m)}
    (hU : IsCompact U) (u : AdmissibleControl T m U) (x₀ : StateVec d) :
    particleTraj hF hT hU u x₀ 0 = x₀ :=
  (isCaratheodoryLipschitzOn_particle hF hT hU u).choose_spec.2.forwardSol_initial x₀

/-- Continuity of `particleTraj hF hT hU u x₀` on `[0, T]`. -/
theorem continuousOn_particleTraj {d m : ℕ} {F : StateVec d → ControlVec m → StateVec d}
    (hF : IsRegularDynamics F) {T : ℝ} (hT : 0 ≤ T) {U : Set (ControlVec m)}
    (hU : IsCompact U) (u : AdmissibleControl T m U) (x₀ : StateVec d) :
    ContinuousOn (particleTraj hF hT hU u x₀) (Set.Icc 0 T) :=
  (isCaratheodoryLipschitzOn_particle hF hT hU u).choose_spec.2.continuousOn_forwardSol x₀

/-- Absolute continuity of `particleTraj hF hT hU u x₀` on `[0, T]`. -/
theorem absolutelyContinuousOnInterval_particleTraj {d m : ℕ}
    {F : StateVec d → ControlVec m → StateVec d} (hF : IsRegularDynamics F)
    {T : ℝ} (hT : 0 ≤ T) {U : Set (ControlVec m)} (hU : IsCompact U)
    (u : AdmissibleControl T m U) (x₀ : StateVec d) :
    AbsolutelyContinuousOnInterval (particleTraj hF hT hU u x₀) 0 T :=
  (isCaratheodoryLipschitzOn_particle hF hT hU u).choose_spec.2
    |>.absolutelyContinuousOnInterval_forwardSol x₀

/-- Integral equation satisfied by `particleTraj hF hT hU u x₀` on `[0, T]`. -/
theorem particleTraj_eq_add_intervalIntegral {d m : ℕ}
    {F : StateVec d → ControlVec m → StateVec d} (hF : IsRegularDynamics F)
    {T : ℝ} (hT : 0 ≤ T) {U : Set (ControlVec m)} (hU : IsCompact U)
    (u : AdmissibleControl T m U) (x₀ : StateVec d) :
    ∀ t ∈ Set.Icc 0 T,
      particleTraj hF hT hU u x₀ t =
        x₀ + ∫ s in 0..t, F (particleTraj hF hT hU u x₀ s) (u.toLp s) :=
  (isCaratheodoryLipschitzOn_particle hF hT hU u).choose_spec.2
    |>.forwardSol_eq_add_intervalIntegral x₀

/-- Almost-everywhere differential equation `x'(t) = F(x(t), u(t))` on `[0, T]`. -/
theorem ae_hasDerivAt_particleTraj {d m : ℕ}
    {F : StateVec d → ControlVec m → StateVec d} (hF : IsRegularDynamics F)
    {T : ℝ} (hT : 0 ≤ T) {U : Set (ControlVec m)} (hU : IsCompact U)
    (u : AdmissibleControl T m U) (x₀ : StateVec d) :
    ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) T)),
      HasDerivAt (particleTraj hF hT hU u x₀)
        (F (particleTraj hF hT hU u x₀ t) (u.toLp t)) t :=
  (isCaratheodoryLipschitzOn_particle hF hT hU u).choose_spec.2.ae_hasDerivAt_forwardSol x₀

/-- Uniqueness of continuous integral solutions to the single-particle ODE on `[0, T]`. -/
theorem eqOn_particleTraj_of_integral {d m : ℕ}
    {F : StateVec d → ControlVec m → StateVec d} (hF : IsRegularDynamics F)
    {T : ℝ} (hT : 0 ≤ T) {U : Set (ControlVec m)} (hU : IsCompact U)
    (u : AdmissibleControl T m U) {x₀ : StateVec d} {x : ℝ → StateVec d}
    (hx : ContinuousOn x (Set.Icc 0 T))
    (hsol : ∀ t ∈ Set.Icc 0 T, x t = x₀ + ∫ s in 0..t, F (x s) (u.toLp s)) :
    Set.EqOn x (particleTraj hF hT hU u x₀) (Set.Icc 0 T) :=
  (isCaratheodoryLipschitzOn_particle hF hT hU u).choose_spec.2
    |>.eqOn_forwardSol_of_eq_add_intervalIntegral hx hsol

/-- Uniform `C⁰([0, T])` a priori bound on `particleTraj` independent of the control `u`. -/
theorem norm_particleTraj_le_uniform {d m : ℕ}
    {F : StateVec d → ControlVec m → StateVec d} (hF : IsRegularDynamics F)
    {T : ℝ} (hT : 0 ≤ T) {U : Set (ControlVec m)} (hU : IsCompact U)
    (x₀ : StateVec d) :
    ∃ R ≥ 0, ∀ (u : AdmissibleControl T m U) (t : ℝ), t ∈ Set.Icc 0 T →
      ‖particleTraj hF hT hU u x₀ t‖ ≤ R := by
  obtain ⟨K, hK_nn, haff⟩ := hF.norm_le_affine hU
  set C₀ : ℝ := ‖x₀‖ + K * T
  have hC₀_nn : 0 ≤ C₀ := by positivity
  refine ⟨C₀ * Real.exp (K * T), by positivity, fun u t ht ↦ ?_⟩
  set γ := particleTraj hF hT hU u x₀
  have hle : ∀ r ∈ Set.Icc 0 T, ‖γ r‖ ≤ C₀ + ∫ s in 0..r, K * ‖γ s‖ := by
    intro r hr
    have hsub : Set.Icc 0 r ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right hr.2
    have hi2 : IntervalIntegrable (fun s ↦ K * ‖γ s‖ + K) volume 0 r :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
        (((continuousOn_particleTraj hF hT hU u x₀).mono hsub).norm.const_mul K |>.add
          continuousOn_const |>.integrableOn_Icc)
    have hpt : ∀ᵐ s, s ∈ Set.Ioc 0 r → ‖F (γ s) (u.toLp s)‖ ≤ K * ‖γ s‖ + K := by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp u.ae_mem] with s hs_mem hsr
      have hsT : s ∈ Set.Icc 0 T := ⟨hsr.1.le, hsr.2.trans hr.2⟩
      simpa only [mul_add, mul_one] using haff (γ s) (u.toLp s) (hs_mem hsT)
    have hint_le : ‖∫ s in 0..r, F (γ s) (u.toLp s)‖ ≤ ∫ s in 0..r, (K * ‖γ s‖ + K) :=
      intervalIntegral.norm_integral_le_of_norm_le hr.1 hpt hi2
    have hi_mul : IntervalIntegrable (fun s ↦ K * ‖γ s‖) volume 0 r :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
        (((continuousOn_particleTraj hF hT hU u x₀).mono hsub).norm.const_mul K |>.integrableOn_Icc)
    have hsplit : (∫ s in 0..r, (K * ‖γ s‖ + K)) = (∫ s in 0..r, K * ‖γ s‖) + K * r := by
      rw [intervalIntegral.integral_add hi_mul intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm r K]
    have hγ_eq : γ r = x₀ + ∫ s in 0..r, F (γ s) (u.toLp s) :=
      particleTraj_eq_add_intervalIntegral hF hT hU u x₀ r hr
    calc ‖γ r‖
        = ‖x₀ + ∫ s in 0..r, F (γ s) (u.toLp s)‖ := by rw [hγ_eq]
      _ ≤ ‖x₀‖ + ‖∫ s in 0..r, F (γ s) (u.toLp s)‖ := norm_add_le _ _
      _ ≤ ‖x₀‖ + ((∫ s in 0..r, K * ‖γ s‖) + K * r) := by linarith
      _ ≤ ‖x₀‖ + K * T + ∫ s in 0..r, K * ‖γ s‖ := by
            nlinarith [hr.2, hK_nn]
  have hgr := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1
    (continuousOn_particleTraj hF hT hU u x₀).norm
    (integrableOn_const (C := K) (hs := measure_Icc_lt_top.ne))
    (Eventually.of_forall fun _ ↦ hK_nn) hle t ht
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm t K] at hgr
  exact hgr.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hK_nn)) hC₀_nn)

/-- Uniform `C⁰([0, T])` continuity of `u ↦ particleTraj hF hT hU u x₀` with respect to the `L²`
metric on `AdmissibleControl T m U`. -/
theorem exists_ball_subset_c0_ball_particleTraj {d m : ℕ}
    {F : StateVec d → ControlVec m → StateVec d} (hF : IsRegularDynamics F)
    {T : ℝ} (hT : 0 ≤ T) {U : Set (ControlVec m)} (hU : IsCompact U)
    (x₀ : StateVec d) (u_bar : AdmissibleControl T m U) {ε : ℝ} (hε : 0 < ε) :
    ∃ ε₀ > 0, ∀ u ∈ Metric.ball u_bar ε₀, ∀ t ∈ Set.Icc 0 T,
      ‖particleTraj hF hT hU u x₀ t - particleTraj hF hT hU u_bar x₀ t‖ ≤ ε := by
  obtain ⟨R, _hR_nn, hR⟩ := norm_particleTraj_le_uniform hF hT hU x₀
  obtain ⟨C, hC_pos, hLip⟩ := hF.exists_lipschitz_const
  obtain ⟨R_U, hR_U⟩ := hU.isBounded.exists_norm_le
  set R_U' : ℝ := max R_U 0
  set k_max : ℝ := C * (R_U' + 1)
  have hk_pos : 0 < k_max := by positivity
  have hexp_pos : 0 < Real.exp (k_max * T) := Real.exp_pos _
  set K_comp : Set (StateVec d × ControlVec m) := Metric.closedBall 0 R ×ˢ U
  have hK_comp : IsCompact K_comp := (isCompact_closedBall 0 R).prod hU
  obtain ⟨M_F, hM_F⟩ := hK_comp.exists_bound_of_continuousOn hF.continuous.continuousOn
  set M_F' : ℝ := max M_F 0
  set η : ℝ := ε / (2 * (T + 1) * Real.exp (k_max * T))
  have hη_pos : 0 < η := by positivity
  have hunif := hK_comp.uniformContinuousOn_of_continuous hF.continuous.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨δ, hδ_pos, hδ⟩ := hunif η hη_pos
  set ε₀ : ℝ := Real.sqrt (ε * δ ^ 2 / (4 * (M_F' + 1) * Real.exp (k_max * T)))
  have hε₀_pos : 0 < ε₀ := Real.sqrt_pos.mpr (by positivity)
  refine ⟨ε₀, hε₀_pos, fun u hu t ht ↦ ?_⟩
  rw [Metric.mem_ball, AdmissibleControl.dist_def] at hu
  set γ := particleTraj hF hT hU u x₀
  set γ_bar := particleTraj hF hT hU u_bar x₀
  have hcar_u := (isCaratheodoryLipschitzOn_particle hF hT hU u).choose_spec.2
  have hcar_bar := (isCaratheodoryLipschitzOn_particle hF hT hU u_bar).choose_spec.2
  have hcar_const : ODE.IsCaratheodoryLipschitzOn (fun s x ↦ F x (u.toLp s)) 0 T
      (fun _ ↦ k_max) := by
    refine (ODE.isCaratheodoryLipschitzOn_iff _ _ _ _).2 ⟨hT,
      integrableOn_const (C := k_max) (hs := measure_Icc_lt_top.ne),
      Eventually.of_forall fun _ ↦ hk_pos.le, hcar_u.aestronglyMeasurable,
      hcar_u.integrableOn_zero, ?_⟩
    filter_upwards [u.ae_mem] with s hs x y
    have hω : ‖u.toLp s‖ ≤ R_U' := (hR_U (u.toLp s) hs).trans (le_max_left _ _)
    exact (hLip x y (u.toLp s)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hC_pos.le)
        (norm_nonneg _))
  have hgr := ODE.norm_sub_le_of_eq_add_intervalIntegral
    (f₁ := fun s x ↦ F x (u.toLp s)) (f₂ := fun s x ↦ F x (u_bar.toLp s)) hcar_const
    (continuousOn_particleTraj hF hT hU u x₀) (continuousOn_particleTraj hF hT hU u_bar x₀)
    (hcar_bar.integrableOn_comp (continuousOn_particleTraj hF hT hU u_bar x₀))
    (fun r hr ↦ by
      rw [particleTraj_initial]; exact particleTraj_eq_add_intervalIntegral hF hT hU u x₀ r hr)
    (fun r hr ↦ by
      rw [particleTraj_initial]; exact particleTraj_eq_add_intervalIntegral hF hT hU u_bar x₀ r hr)
    t ht
  rw [particleTraj_initial, particleTraj_initial, sub_self, norm_zero, zero_add,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm t k_max] at hgr
  set μ : Measure ℝ := volume.restrict (Set.Icc 0 T)
  let diffF : ℝ → ℝ := fun s ↦ ‖F (γ_bar s) (u.toLp s) - F (γ_bar s) (u_bar.toLp s)‖
  have hdiffF_int : IntegrableOn diffF (Set.Icc 0 T) :=
    ((hcar_u.integrableOn_comp (continuousOn_particleTraj hF hT hU u_bar x₀)).sub
      (hcar_bar.integrableOn_comp (continuousOn_particleTraj hF hT hU u_bar x₀))).norm
  have hint_t_le : (∫ s in 0..t, diffF s) ≤ ∫ s in 0..T, diffF s :=
    intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hdiffF_int)
  let B : Set ℝ := {s : ℝ | δ ≤ ‖u.toLp s - u_bar.toLp s‖}
  have hB_meas : MeasurableSet B :=
    measurableSet_le measurable_const
      ((Lp.stronglyMeasurable u.toLp).sub (Lp.stronglyMeasurable u_bar.toLp)).norm.measurable
  have hmarkov : μ.real B ≤ ε₀ ^ 2 / δ ^ 2 := by
    have hmark := Lp.meas_ge_le_mul_pow_eNorm (u.toLp - u_bar.toLp)
      (by norm_num) ENNReal.coe_ne_top (ε := ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ_pos).ne'
    have hcoe : μ B ≤ μ {s | ENNReal.ofReal δ ≤ ‖(u.toLp - u_bar.toLp) s‖ₑ} := by
      refine measure_mono_ae ?_
      filter_upwards [Lp.coeFn_sub u.toLp u_bar.toLp] with s hs hBs
      change δ ≤ ‖u.toLp s - u_bar.toLp s‖ at hBs
      rw [Pi.sub_apply] at hs
      rw [← hs] at hBs
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal hBs
    have hle_enn : μ B ≤ ENNReal.ofReal (ε₀ ^ 2 / δ ^ 2) := by
      refine hcoe.trans (hmark.trans ?_)
      simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
      rw [div_eq_mul_inv, mul_comm (ε₀ ^ 2), ← inv_pow,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (inv_nonneg.mpr hδ_pos.le),
        ENNReal.ofReal_inv_of_pos hδ_pos, ENNReal.ofReal_pow hε₀_pos.le]
      gcongr
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hle_enn
  have hbound_all : ∀ᵐ s ∂μ, diffF s ≤ 2 * M_F' := by
    filter_upwards [u.ae_mem, u_bar.ae_mem, ae_restrict_mem measurableSet_Icc] with s hsu hsub hsT
    have hγ_mem : γ_bar s ∈ Metric.closedBall 0 R := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hR u_bar s hsT
    have h1 : ‖F (γ_bar s) (u.toLp s)‖ ≤ M_F' :=
      (hM_F (γ_bar s, u.toLp s) ⟨hγ_mem, hsu⟩).trans (le_max_left _ _)
    have h2 : ‖F (γ_bar s) (u_bar.toLp s)‖ ≤ M_F' :=
      (hM_F (γ_bar s, u_bar.toLp s) ⟨hγ_mem, hsub⟩).trans (le_max_left _ _)
    exact (norm_sub_le _ _).trans (by linarith)
  have hbound_good : ∀ᵐ s ∂μ, s ∉ B → diffF s ≤ η := by
    filter_upwards [u.ae_mem, u_bar.ae_mem, ae_restrict_mem measurableSet_Icc]
      with s hsu hsub hsT hsB
    have hγ_mem : γ_bar s ∈ Metric.closedBall 0 R := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hR u_bar s hsT
    have hdist_prod : dist (γ_bar s, u.toLp s) (γ_bar s, u_bar.toLp s) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm]
      exact not_le.mp hsB
    exact (hδ (γ_bar s, u.toLp s) ⟨hγ_mem, hsu⟩ (γ_bar s, u_bar.toLp s) ⟨hγ_mem, hsub⟩
      hdist_prod).le
  have hpt_split : ∀ᵐ s ∂μ, diffF s ≤ η + B.indicator (fun _ ↦ 2 * M_F') s := by
    filter_upwards [hbound_all, hbound_good] with s hall hgood
    by_cases hsB : s ∈ B
    · simp only [Set.indicator_of_mem hsB]
      linarith
    · simp only [Set.indicator_of_notMem hsB, add_zero]
      exact hgood hsB
  have hIcc_eq : (∫ s in 0..T, diffF s) = ∫ s, diffF s ∂μ := by
    rw [intervalIntegral.integral_of_le hT, ← setIntegral_congr_set Ioc_ae_eq_Icc]
  have : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  have hind_int : Integrable (B.indicator fun _ : ℝ ↦ 2 * M_F') μ :=
    (integrable_const (2 * M_F')).indicator hB_meas
  have hint_bound : (∫ s in 0..T, diffF s) ≤ η * T + 2 * M_F' * μ.real B := by
    rw [hIcc_eq]
    have hm := integral_mono_ae hdiffF_int ((integrable_const η).add hind_int) hpt_split
    have hadd_eq : (∫ s, ((fun _ : ℝ ↦ η) + B.indicator fun _ : ℝ ↦ 2 * M_F') s ∂μ) =
        η * T + 2 * M_F' * μ.real B := by
      simp only [Pi.add_apply]
      rw [integral_add (integrable_const η) hind_int, integral_const, integral_indicator hB_meas,
        integral_const]
      simp [μ, Measure.real, Real.volume_Icc, hT, mul_comm]
    exact hm.trans_eq hadd_eq
  have h1_le : η * T ≤ ε / (2 * Real.exp (k_max * T)) := by
    dsimp only [η]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hε, hexp_pos, hT]
  have h2_le : 2 * M_F' * μ.real B ≤ ε / (2 * Real.exp (k_max * T)) := by
    have hε₀_sq : ε₀ ^ 2 = ε * δ ^ 2 / (4 * (M_F' + 1) * Real.exp (k_max * T)) :=
      Real.sq_sqrt (by positivity)
    have hle1 : 2 * M_F' * μ.real B ≤ 2 * (M_F' + 1) * (ε₀ ^ 2 / δ ^ 2) := by
      have hM_nn : 0 ≤ M_F' := le_max_right _ _
      exact mul_le_mul (by linarith) hmarkov (by positivity) (by positivity)
    have hsimp : 2 * (M_F' + 1) * (ε₀ ^ 2 / δ ^ 2) = ε / (2 * Real.exp (k_max * T)) := by
      rw [hε₀_sq]
      field_simp [hδ_pos.ne', hexp_pos.ne', (show (M_F' + 1 : ℝ) ≠ 0 by positivity)]
      ring
    linarith
  have hhalf :
      ε / (2 * Real.exp (k_max * T)) + ε / (2 * Real.exp (k_max * T)) =
        ε / Real.exp (k_max * T) := by
    ring
  have htot : (∫ s in 0..t, diffF s) ≤ ε / Real.exp (k_max * T) := by
    linarith [hint_t_le, hint_bound, h1_le, h2_le, hhalf]
  calc ‖γ t - γ_bar t‖
      ≤ (∫ s in 0..t, diffF s) * Real.exp (k_max * t) := hgr
    _ ≤ (ε / Real.exp (k_max * T)) * Real.exp (k_max * T) := by
          gcongr; exact ht.2
    _ = ε := div_mul_cancel₀ ε hexp_pos.ne'

/-- Whole ensemble trajectory `X(t) = (x_i^j(t))_{i,j}` steered by `u` from `x₀ i + α i j`. -/
noncomputable def ensembleTraj {M N d m : ℕ} {F : StateVec d → ControlVec m → StateVec d}
    (hF : IsRegularDynamics F) {T : ℝ} (hT : 0 ≤ T) {U : Set (ControlVec m)}
    (hU : IsCompact U) (u : AdmissibleControl T m U)
    (x₀ : Fin M → StateVec d) (α : Fin M → Fin N → StateVec d) (t : ℝ) :
    EnsembleState M N d :=
  WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun j ↦ particleTraj hF hT hU u (x₀ i + α i j) t

/-- Coordinate evaluation of `ensembleTraj`. -/
@[simp, grind =]
theorem ensembleTraj_apply {M N d m : ℕ} {F : StateVec d → ControlVec m → StateVec d}
    (hF : IsRegularDynamics F) {T : ℝ} (hT : 0 ≤ T) {U : Set (ControlVec m)}
    (hU : IsCompact U) (u : AdmissibleControl T m U)
    (x₀ : Fin M → StateVec d) (α : Fin M → Fin N → StateVec d)
    (t : ℝ) (i : Fin M) (j : Fin N) :
    ensembleTraj hF hT hU u x₀ α t i j = particleTraj hF hT hU u (x₀ i + α i j) t := rfl

/-- Initial state of `ensembleTraj` at `t = 0`. -/
@[simp, grind =]
theorem ensembleTraj_initial {M N d m : ℕ} {F : StateVec d → ControlVec m → StateVec d}
    (hF : IsRegularDynamics F) {T : ℝ} (hT : 0 ≤ T) {U : Set (ControlVec m)}
    (hU : IsCompact U) (u : AdmissibleControl T m U)
    (x₀ : Fin M → StateVec d) (α : Fin M → Fin N → StateVec d) :
    ensembleTraj hF hT hU u x₀ α 0 =
      WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun j ↦ x₀ i + α i j := by
  refine PiLp.ext fun i ↦ PiLp.ext fun j ↦ ?_
  simp

/-- Continuity of `ensembleTraj` on `[0, T]`. -/
theorem continuousOn_ensembleTraj {M N d m : ℕ} {F : StateVec d → ControlVec m → StateVec d}
    (hF : IsRegularDynamics F) {T : ℝ} (hT : 0 ≤ T) {U : Set (ControlVec m)}
    (hU : IsCompact U) (u : AdmissibleControl T m U)
    (x₀ : Fin M → StateVec d) (α : Fin M → Fin N → StateVec d) :
    ContinuousOn (ensembleTraj hF hT hU u x₀ α) (Set.Icc 0 T) := by
  have hpi : ContinuousOn (fun t ↦ fun i : Fin M ↦ fun j : Fin N ↦
      particleTraj hF hT hU u (x₀ i + α i j) t) (Set.Icc 0 T) :=
    continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦
      continuousOn_particleTraj hF hT hU u (x₀ i + α i j)
  exact (piToEnsembleCLM M N d).continuous.comp_continuousOn hpi

private theorem eqOn_ensembleTraj_forwardSol {M N d m : ℕ}
    {F : StateVec d → ControlVec m → StateVec d} (hF : IsRegularDynamics F)
    {T : ℝ} (hT : 0 ≤ T) {U : Set (ControlVec m)} (hU : IsCompact U)
    (u : AdmissibleControl T m U)
    (x₀ : Fin M → StateVec d) (α : Fin M → Fin N → StateVec d) :
    Set.EqOn (ensembleTraj hF hT hU u x₀ α)
      ((isCaratheodoryLipschitzOn_ensemble (M := M) (N := N) hF hT hU u).choose_spec.2.forwardSol
        (WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun j ↦ x₀ i + α i j))
      (Set.Icc 0 T) := by
  set X₀ : EnsembleState M N d := WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun j ↦ x₀ i + α i j
  have hens := (isCaratheodoryLipschitzOn_ensemble (M := M) (N := N) hF hT hU u).choose_spec.2
  let Y : ℝ → EnsembleState M N d := hens.forwardSol X₀
  intro t ht
  refine PiLp.ext fun i ↦ PiLp.ext fun j ↦ ?_
  have hcont_ij : ContinuousOn (fun s ↦ Y s i j) (Set.Icc 0 T) :=
    (ensembleEvalCLM M N d i j).continuous.comp_continuousOn (hens.continuousOn_forwardSol X₀)
  have hint_ij : ∀ r ∈ Set.Icc 0 T,
      Y r i j = (x₀ i + α i j) + ∫ s in 0..r, F (Y s i j) (u.toLp s) := by
    intro r hr
    have hY_eq : Y r = X₀ + ∫ s in 0..r, ensembleField F (Y s) (u.toLp s) :=
      hens.forwardSol_eq_add_intervalIntegral X₀ r hr
    have hY_int : IntervalIntegrable (fun s ↦ ensembleField F (Y s) (u.toLp s)) volume 0 r :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
        ((hens.integrableOn_comp (hens.continuousOn_forwardSol X₀)).mono_set
          (Set.Icc_subset_Icc_right hr.2))
    have hcomm := (ensembleEvalCLM M N d i j).intervalIntegral_comp_comm hY_int
    rw [← ensembleEvalCLM_apply M N d i j (Y r), hY_eq, map_add, ensembleEvalCLM_apply, ← hcomm]
    rfl
  exact (eqOn_particleTraj_of_integral hF hT hU u hcont_ij hint_ij ht).symm

/-- Ensemble integral equation satisfied by `ensembleTraj` on `[0, T]`. -/
theorem ensembleTraj_eq_add_intervalIntegral {M N d m : ℕ}
    {F : StateVec d → ControlVec m → StateVec d} (hF : IsRegularDynamics F)
    {T : ℝ} (hT : 0 ≤ T) {U : Set (ControlVec m)} (hU : IsCompact U)
    (u : AdmissibleControl T m U)
    (x₀ : Fin M → StateVec d) (α : Fin M → Fin N → StateVec d) :
    ∀ t ∈ Set.Icc 0 T,
      ensembleTraj hF hT hU u x₀ α t =
        ensembleTraj hF hT hU u x₀ α 0 +
          ∫ s in 0..t, ensembleField F (ensembleTraj hF hT hU u x₀ α s) (u.toLp s) := by
  set X₀ : EnsembleState M N d := WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun j ↦ x₀ i + α i j
  have hens := (isCaratheodoryLipschitzOn_ensemble (M := M) (N := N) hF hT hU u).choose_spec.2
  have heq := eqOn_ensembleTraj_forwardSol hF hT hU u x₀ α
  intro t ht
  rw [heq ht, hens.forwardSol_eq_add_intervalIntegral X₀ t ht, ensembleTraj_initial]
  congr 1
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs ↦ ?_)
  rw [Set.uIoc_of_le ht.1] at hs
  rw [heq ⟨hs.1.le, hs.2.trans ht.2⟩]

/-- Almost-everywhere ensemble ODE `X'(t) = ℱ(X(t), u(t))` on `[0, T]`. -/
theorem ae_hasDerivAt_ensembleTraj {M N d m : ℕ}
    {F : StateVec d → ControlVec m → StateVec d} (hF : IsRegularDynamics F)
    {T : ℝ} (hT : 0 ≤ T) {U : Set (ControlVec m)} (hU : IsCompact U)
    (u : AdmissibleControl T m U)
    (x₀ : Fin M → StateVec d) (α : Fin M → Fin N → StateVec d) :
    ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) T)),
      HasDerivAt (ensembleTraj hF hT hU u x₀ α)
        (ensembleField F (ensembleTraj hF hT hU u x₀ α t) (u.toLp t)) t := by
  set X₀ : EnsembleState M N d := WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun j ↦ x₀ i + α i j
  have hens := (isCaratheodoryLipschitzOn_ensemble (M := M) (N := N) hF hT hU u).choose_spec.2
  have heq := eqOn_ensembleTraj_forwardSol hF hT hU u x₀ α
  have hne0 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff, measure_singleton]
  have hneT : ∀ᵐ t : ℝ, t ≠ T := by simp [ae_iff, measure_singleton]
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (hens.ae_hasDerivAt_forwardSol X₀),
    hne0, hneT] with t hderiv ht0 htT ht
  have ht_oo : t ∈ Set.Ioo 0 T := ⟨ht.1.lt_of_ne' ht0, ht.2.lt_of_ne htT⟩
  have hev : ensembleTraj hF hT hU u x₀ α =ᶠ[𝓝 t] hens.forwardSol X₀ := by
    filter_upwards [Ioo_mem_nhds ht_oo.1 ht_oo.2] with s hs
    exact heq (Set.Ioo_subset_Icc_self hs)
  rw [heq ht]
  exact (hderiv ht).congr_of_eventuallyEq hev

/-- Uniqueness of continuous integral solutions to the ensemble ODE on `[0, T]`. -/
theorem eqOn_ensembleTraj_of_integral {M N d m : ℕ}
    {F : StateVec d → ControlVec m → StateVec d} (hF : IsRegularDynamics F)
    {T : ℝ} (hT : 0 ≤ T) {U : Set (ControlVec m)} (hU : IsCompact U)
    (u : AdmissibleControl T m U)
    {x₀ : Fin M → StateVec d} {α : Fin M → Fin N → StateVec d}
    {X : ℝ → EnsembleState M N d} (hX : ContinuousOn X (Set.Icc 0 T))
    (hsol : ∀ t ∈ Set.Icc 0 T,
      X t = ensembleTraj hF hT hU u x₀ α 0 +
        ∫ s in 0..t, ensembleField F (X s) (u.toLp s)) :
    Set.EqOn X (ensembleTraj hF hT hU u x₀ α) (Set.Icc 0 T) := by
  set X₀ : EnsembleState M N d := WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun j ↦ x₀ i + α i j
  have hens := (isCaratheodoryLipschitzOn_ensemble (M := M) (N := N) hF hT hU u).choose_spec.2
  have heq := eqOn_ensembleTraj_forwardSol hF hT hU u x₀ α
  have hsol' : ∀ t ∈ Set.Icc 0 T,
      X t = X₀ + ∫ s in 0..t, ensembleField F (X s) (u.toLp s) := by
    intro t ht
    simpa only [X₀, ensembleTraj_initial] using hsol t ht
  exact (hens.eqOn_forwardSol_of_eq_add_intervalIntegral hX hsol').trans heq.symm

/-- Uniform `C⁰([0, T])` a priori bound on `ensembleTraj` independent of the control `u`. -/
theorem norm_ensembleTraj_le_uniform {M N d m : ℕ}
    {F : StateVec d → ControlVec m → StateVec d} (hF : IsRegularDynamics F)
    {T : ℝ} (hT : 0 ≤ T) {U : Set (ControlVec m)} (hU : IsCompact U)
    (x₀ : Fin M → StateVec d) (α : Fin M → Fin N → StateVec d) :
    ∃ R ≥ 0, ∀ (u : AdmissibleControl T m U) (t : ℝ), t ∈ Set.Icc 0 T →
      ‖ensembleTraj hF hT hU u x₀ α t‖ ≤ R := by
  choose R_ij hR_nn hR_ij using fun i j ↦ norm_particleTraj_le_uniform hF hT hU (x₀ i + α i j)
  refine ⟨∑ i : Fin M, ∑ j : Fin N, R_ij i j,
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hR_nn i j, fun u t ht ↦ ?_⟩
  have hsq : ‖ensembleTraj hF hT hU u x₀ α t‖ ^ 2 ≤
      (∑ i : Fin M, ∑ j : Fin N, R_ij i j) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hinner : ∀ i : Fin M,
        ‖(ensembleTraj hF hT hU u x₀ α t).ofLp i‖ ^ 2 =
          ∑ j : Fin N, ‖particleTraj hF hT hU u (x₀ i + α i j) t‖ ^ 2 := fun i ↦ by
      rw [PiLp.norm_sq_eq_of_L2]
      rfl
    simp_rw [hinner]
    calc ∑ i : Fin M, ∑ j : Fin N, ‖particleTraj hF hT hU u (x₀ i + α i j) t‖ ^ 2
        ≤ ∑ i : Fin M, ∑ j : Fin N, R_ij i j ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            exact sq_le_sq'
              (by linarith [norm_nonneg (particleTraj hF hT hU u (x₀ i + α i j) t), hR_nn i j])
              (hR_ij i j u t ht)
      _ ≤ ∑ i : Fin M, (∑ j : Fin N, R_ij i j) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦
              Finset.sum_sq_le_sq_sum_of_nonneg fun j _ ↦ hR_nn i j
      _ ≤ (∑ i : Fin M, ∑ j : Fin N, R_ij i j) ^ 2 :=
            Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦
              Finset.sum_nonneg fun j _ ↦ hR_nn i j
  exact le_of_sq_le_sq hsq (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hR_nn i j)

/-- Uniform `C⁰([0, T])` continuity of `u ↦ ensembleTraj hF hT hU u x₀ α` with respect to the
`L²` metric on `AdmissibleControl T m U`. -/
theorem exists_ball_subset_c0_ball_ensembleTraj {M N d m : ℕ}
    {F : StateVec d → ControlVec m → StateVec d} (hF : IsRegularDynamics F)
    {T : ℝ} (hT : 0 ≤ T) {U : Set (ControlVec m)} (hU : IsCompact U)
    (x₀ : Fin M → StateVec d) (α : Fin M → Fin N → StateVec d)
    (u_bar : AdmissibleControl T m U) {ε : ℝ} (hε : 0 < ε) :
    ∃ ε₀ > 0, ∀ u ∈ Metric.ball u_bar ε₀, ∀ t ∈ Set.Icc 0 T,
      ‖ensembleTraj hF hT hU u x₀ α t - ensembleTraj hF hT hU u_bar x₀ α t‖ ≤ ε := by
  set η : ℝ := ε / Real.sqrt ((M * N : ℕ) + 1)
  have hη_pos : 0 < η := div_pos hε (Real.sqrt_pos.mpr (by positivity))
  choose ε_ij hε_ij_pos hball_ij using fun i j ↦
    exists_ball_subset_c0_ball_particleTraj hF hT hU (x₀ i + α i j) u_bar hη_pos
  let s : Finset (Fin M × Fin N) := Finset.univ
  have hs_ne : (insert (1 : ℝ) (s.image fun p ↦ ε_ij p.1 p.2)).Nonempty :=
    Finset.insert_nonempty _ _
  set ε₀ : ℝ := (insert (1 : ℝ) (s.image fun p ↦ ε_ij p.1 p.2)).min' hs_ne
  have hε₀_pos : 0 < ε₀ := by
    rw [Finset.lt_min'_iff]
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr_img
    · exact zero_lt_one
    · obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_image.mp hr_img
      exact hε_ij_pos i j
  have hε₀_le : ∀ i j, ε₀ ≤ ε_ij i j := fun i j ↦
    Finset.min'_le _ _
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j))))
  refine ⟨ε₀, hε₀_pos, fun u hu t ht ↦ ?_⟩
  have hsq :
      ‖ensembleTraj hF hT hU u x₀ α t - ensembleTraj hF hT hU u_bar x₀ α t‖ ^ 2 ≤ ε ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hinner : ∀ i : Fin M,
        ‖(ensembleTraj hF hT hU u x₀ α t - ensembleTraj hF hT hU u_bar x₀ α t).ofLp i‖ ^ 2 =
          ∑ j : Fin N,
            ‖particleTraj hF hT hU u (x₀ i + α i j) t -
              particleTraj hF hT hU u_bar (x₀ i + α i j) t‖ ^ 2 := fun i ↦ by
      rw [PiLp.norm_sq_eq_of_L2]
      rfl
    simp_rw [hinner]
    have hcoord : ∀ i j,
        ‖particleTraj hF hT hU u (x₀ i + α i j) t -
          particleTraj hF hT hU u_bar (x₀ i + α i j) t‖ ^ 2 ≤ η ^ 2 := fun i j ↦ by
      have hu_ij : u ∈ Metric.ball u_bar (ε_ij i j) :=
        Metric.ball_subset_ball (hε₀_le i j) hu
      exact sq_le_sq' (by linarith [norm_nonneg (particleTraj hF hT hU u (x₀ i + α i j) t -
        particleTraj hF hT hU u_bar (x₀ i + α i j) t), hη_pos]) (hball_ij i j u hu_ij t ht)
    calc ∑ i : Fin M, ∑ j : Fin N,
          ‖particleTraj hF hT hU u (x₀ i + α i j) t -
            particleTraj hF hT hU u_bar (x₀ i + α i j) t‖ ^ 2
        ≤ ∑ _i : Fin M, ∑ _j : Fin N, η ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hcoord i j
      _ = ((M * N : ℕ) : ℝ) * η ^ 2 := by
            simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_mul]; ring
      _ ≤ (((M * N : ℕ) : ℝ) + 1) * η ^ 2 := by
            gcongr; linarith
      _ = ε ^ 2 := by
            dsimp only [η]
            rw [div_pow, Real.sq_sqrt (by positivity)]
            field_simp [(show (((M * N : ℕ) : ℝ) + 1) ≠ 0 by positivity)]
  exact le_of_sq_le_sq hsq hε.le

end Trajectories

/-! ### 4. Admissible Processes, Minimax Functional, Strong Local Minimizers, and PMP Predicates -/

section MinimaxAndPMP

/-- An admissible process `(u, X)` consists of an admissible control `u ∈ L²([0, T], U)` and a
continuous ensemble trajectory `X : [0, T] → ((ℝ^d)^N)^M` solving the integral ODE from
`x₀ i + α i j`. -/
def IsAdmissibleProcess {M N d m : ℕ}
    (F : StateVec d → ControlVec m → StateVec d) (T : ℝ)
    (U : Set (ControlVec m)) (x₀ : Fin M → StateVec d) (α : Fin M → Fin N → StateVec d)
    (u : AdmissibleControl T m U) (X : ℝ → EnsembleState M N d) : Prop :=
  ContinuousOn X (Set.Icc 0 T) ∧
    ∀ t ∈ Set.Icc 0 T, ∀ i j,
      X t i j = (x₀ i + α i j) + ∫ s in 0..t, F (X s i j) (u.toLp s)

/-- Definitional unfolding of `IsAdmissibleProcess`. -/
theorem isAdmissibleProcess_def {M N d m : ℕ}
    (F : StateVec d → ControlVec m → StateVec d) (T : ℝ)
    (U : Set (ControlVec m)) (x₀ : Fin M → StateVec d) (α : Fin M → Fin N → StateVec d)
    (u : AdmissibleControl T m U) (X : ℝ → EnsembleState M N d) :
    IsAdmissibleProcess F T U x₀ α u X =
      (ContinuousOn X (Set.Icc 0 T) ∧
        ∀ t ∈ Set.Icc 0 T, ∀ i j,
          X t i j = (x₀ i + α i j) + ∫ s in 0..t, F (X s i j) (u.toLp s)) := rfl

/-- Characterization of `IsAdmissibleProcess`. -/
@[simp, grind =]
theorem isAdmissibleProcess_iff {M N d m : ℕ}
    (F : StateVec d → ControlVec m → StateVec d) (T : ℝ)
    (U : Set (ControlVec m)) (x₀ : Fin M → StateVec d) (α : Fin M → Fin N → StateVec d)
    (u : AdmissibleControl T m U) (X : ℝ → EnsembleState M N d) :
    IsAdmissibleProcess F T U x₀ α u X ↔
      ContinuousOn X (Set.Icc 0 T) ∧
        ∀ t ∈ Set.Icc 0 T, ∀ i j,
          X t i j = (x₀ i + α i j) + ∫ s in 0..t, F (X s i j) (u.toLp s) := Iff.rfl

/-- Any admissible process `(u, X)` agrees with `ensembleTraj hF hT hU u x₀ α` on `[0, T]`. -/
theorem IsAdmissibleProcess.eqOn_ensembleTraj {M N d m : ℕ}
    {F : StateVec d → ControlVec m → StateVec d} (hF : IsRegularDynamics F)
    {T : ℝ} (hT : 0 ≤ T) {U : Set (ControlVec m)} (hU : IsCompact U)
    {x₀ : Fin M → StateVec d} {α : Fin M → Fin N → StateVec d}
    {u : AdmissibleControl T m U} {X : ℝ → EnsembleState M N d}
    (hproc : IsAdmissibleProcess F T U x₀ α u X) :
    Set.EqOn X (ensembleTraj hF hT hU u x₀ α) (Set.Icc 0 T) := by
  intro t ht
  refine PiLp.ext fun i ↦ PiLp.ext fun j ↦ ?_
  have hcont_ij : ContinuousOn (fun s ↦ X s i j) (Set.Icc 0 T) :=
    (ensembleEvalCLM M N d i j).continuous.comp_continuousOn hproc.1
  exact eqOn_particleTraj_of_integral hF hT hU u hcont_ij
    (fun r hr ↦ hproc.2 r hr i j) ht

/-- The canonical Carathéodory trajectory `ensembleTraj hF hT hU u x₀ α` forms an admissible
process with `u`. -/
theorem isAdmissibleProcess_ensembleTraj {M N d m : ℕ}
    {F : StateVec d → ControlVec m → StateVec d} (hF : IsRegularDynamics F)
    {T : ℝ} (hT : 0 ≤ T) {U : Set (ControlVec m)} (hU : IsCompact U)
    (u : AdmissibleControl T m U)
    (x₀ : Fin M → StateVec d) (α : Fin M → Fin N → StateVec d) :
    IsAdmissibleProcess F T U x₀ α u (ensembleTraj hF hT hU u x₀ α) :=
  ⟨continuousOn_ensembleTraj hF hT hU u x₀ α, fun t ht i j ↦
    particleTraj_eq_add_intervalIntegral hF hT hU u (x₀ i + α i j) t ht⟩

/-- Nonsmooth ensemble terminal cost `Ψ(X) = (1 / M) ∑_{i=1}^M max_{j=1..N} g_i(x_i^j)`. -/
noncomputable def ensembleTerminalCost {M N d : ℕ} [NeZero N]
    (g : Fin M → StateVec d → ℝ) (X : EnsembleState M N d) : ℝ :=
  (M : ℝ)⁻¹ * ∑ i : Fin M,
    Finset.univ.sup' (Finset.univ_nonempty (α := Fin N)) (fun j : Fin N ↦ g i (X i j))

/-- Definitional unfolding of `ensembleTerminalCost`. -/
theorem ensembleTerminalCost_def {M N d : ℕ} [NeZero N]
    (g : Fin M → StateVec d → ℝ) (X : EnsembleState M N d) :
    ensembleTerminalCost g X =
      (M : ℝ)⁻¹ * ∑ i : Fin M,
        Finset.univ.sup' (Finset.univ_nonempty (α := Fin N)) (fun j : Fin N ↦ g i (X i j)) := rfl

/-- Minimax control objective `J(u) = (1 / M) ∑_{i=1}^M max_{j=1..N} g_i(x_i^j(T))`. -/
noncomputable def minimaxCost {M N d m : ℕ} [NeZero N]
    {F : StateVec d → ControlVec m → StateVec d} (hF : IsRegularDynamics F)
    {T : ℝ} (hT : 0 ≤ T) {U : Set (ControlVec m)} (hU : IsCompact U)
    (g : Fin M → StateVec d → ℝ) (x₀ : Fin M → StateVec d)
    (α : Fin M → Fin N → StateVec d) (u : AdmissibleControl T m U) : ℝ :=
  ensembleTerminalCost g (ensembleTraj hF hT hU u x₀ α T)

/-- Definitional unfolding of `minimaxCost`. -/
theorem minimaxCost_def {M N d m : ℕ} [NeZero N]
    {F : StateVec d → ControlVec m → StateVec d} (hF : IsRegularDynamics F)
    {T : ℝ} (hT : 0 ≤ T) {U : Set (ControlVec m)} (hU : IsCompact U)
    (g : Fin M → StateVec d → ℝ) (x₀ : Fin M → StateVec d)
    (α : Fin M → Fin N → StateVec d) (u : AdmissibleControl T m U) :
    minimaxCost hF hT hU g x₀ α u =
      ensembleTerminalCost g (ensembleTraj hF hT hU u x₀ α T) := rfl

/-- Global convexity of the nonsmooth ensemble terminal cost `ensembleTerminalCost g`. -/
theorem convexOn_ensembleTerminalCost {M N d : ℕ} [NeZero N]
    {g : Fin M → StateVec d → ℝ} (hg : ∀ i, ConvexOn ℝ Set.univ (g i)) :
    ConvexOn ℝ Set.univ (ensembleTerminalCost (N := N) g) := by
  refine ⟨convex_univ, fun X _ Y _ a b ha hb hab ↦ ?_⟩
  simp only [ensembleTerminalCost_def, smul_eq_mul]
  have hsup : ∀ i : Fin M,
      Finset.univ.sup' (Finset.univ_nonempty (α := Fin N))
          (fun j : Fin N ↦ g i ((a • X + b • Y) i j)) ≤
        a * Finset.univ.sup' (Finset.univ_nonempty (α := Fin N))
          (fun j : Fin N ↦ g i (X i j)) +
        b * Finset.univ.sup' (Finset.univ_nonempty (α := Fin N))
          (fun j : Fin N ↦ g i (Y i j)) := by
    intro i
    refine Finset.sup'_le (Finset.univ_nonempty (α := Fin N)) _ fun j _ ↦ ?_
    have hconv := (hg i).2 (Set.mem_univ (X i j)) (Set.mem_univ (Y i j)) ha hb hab
    have hleX : g i (X i j) ≤
        Finset.univ.sup' (Finset.univ_nonempty (α := Fin N)) (fun k : Fin N ↦ g i (X i k)) :=
      Finset.le_sup' (fun k : Fin N ↦ g i (X i k)) (Finset.mem_univ j)
    have hleY : g i (Y i j) ≤
        Finset.univ.sup' (Finset.univ_nonempty (α := Fin N)) (fun k : Fin N ↦ g i (Y i k)) :=
      Finset.le_sup' (fun k : Fin N ↦ g i (Y i k)) (Finset.mem_univ j)
    have hxy : (a • X + b • Y) i j = a • X i j + b • Y i j := rfl
    rw [hxy]
    calc g i (a • X i j + b • Y i j)
        ≤ a • g i (X i j) + b • g i (Y i j) := hconv
      _ = a * g i (X i j) + b * g i (Y i j) := rfl
      _ ≤ a * Finset.univ.sup' (Finset.univ_nonempty (α := Fin N))
              (fun k : Fin N ↦ g i (X i k)) +
          b * Finset.univ.sup' (Finset.univ_nonempty (α := Fin N))
              (fun k : Fin N ↦ g i (Y i k)) := by
          gcongr
  have hsum : (∑ i : Fin M,
      Finset.univ.sup' (Finset.univ_nonempty (α := Fin N))
        (fun j : Fin N ↦ g i ((a • X + b • Y) i j))) ≤
      a * (∑ i : Fin M, Finset.univ.sup' (Finset.univ_nonempty (α := Fin N))
        (fun j : Fin N ↦ g i (X i j))) +
      b * (∑ i : Fin M, Finset.univ.sup' (Finset.univ_nonempty (α := Fin N))
        (fun j : Fin N ↦ g i (Y i j))) := by
    calc (∑ i : Fin M,
          Finset.univ.sup' (Finset.univ_nonempty (α := Fin N))
            (fun j : Fin N ↦ g i ((a • X + b • Y) i j)))
        ≤ ∑ i : Fin M,
          (a * Finset.univ.sup' (Finset.univ_nonempty (α := Fin N))
              (fun j : Fin N ↦ g i (X i j)) +
           b * Finset.univ.sup' (Finset.univ_nonempty (α := Fin N))
              (fun j : Fin N ↦ g i (Y i j))) :=
          Finset.sum_le_sum fun i _ ↦ hsup i
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  calc (M : ℝ)⁻¹ * ∑ i : Fin M,
        Finset.univ.sup' (Finset.univ_nonempty (α := Fin N))
          (fun j : Fin N ↦ g i ((a • X + b • Y) i j))
      ≤ (M : ℝ)⁻¹ *
          (a * (∑ i : Fin M, Finset.univ.sup' (Finset.univ_nonempty (α := Fin N))
              (fun j : Fin N ↦ g i (X i j))) +
           b * (∑ i : Fin M, Finset.univ.sup' (Finset.univ_nonempty (α := Fin N))
              (fun j : Fin N ↦ g i (Y i j)))) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = a * ((M : ℝ)⁻¹ *
          ∑ i : Fin M, Finset.univ.sup' (Finset.univ_nonempty (α := Fin N))
            (fun j : Fin N ↦ g i (X i j))) +
        b * ((M : ℝ)⁻¹ *
          ∑ i : Fin M, Finset.univ.sup' (Finset.univ_nonempty (α := Fin N))
            (fun j : Fin N ↦ g i (Y i j))) := by
        ring

/-- Exact max-sum interchange identity `\eqref{eq:def_funct}`:
`(1 / M) max_{j_1..j_M} ∑_i g_i(x_i^{j_i}(T)) = (1 / M) ∑_i max_j g_i(x_i^j(T))`. -/
theorem minimaxCost_eq_sup_multiIndex {M N d m : ℕ} [NeZero N]
    {F : StateVec d → ControlVec m → StateVec d} (hF : IsRegularDynamics F)
    {T : ℝ} (hT : 0 ≤ T) {U : Set (ControlVec m)} (hU : IsCompact U)
    (g : Fin M → StateVec d → ℝ) (x₀ : Fin M → StateVec d)
    (α : Fin M → Fin N → StateVec d) (u : AdmissibleControl T m U) :
    (M : ℝ)⁻¹ * Finset.univ.sup' (Finset.univ_nonempty (α := Fin M → Fin N))
      (fun idx : Fin M → Fin N ↦
        ∑ i : Fin M, g i (ensembleTraj hF hT hU u x₀ α T i (idx i))) =
      minimaxCost hF hT hU g x₀ α u := by
  set X := ensembleTraj hF hT hU u x₀ α T
  rw [minimaxCost_def, ensembleTerminalCost_def]
  congr 1
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le (Finset.univ_nonempty (α := Fin M → Fin N)) _ fun idx _ ↦ ?_
    exact Finset.sum_le_sum fun i _ ↦
      Finset.le_sup' (fun j : Fin N ↦ g i (X i j)) (Finset.mem_univ (idx i))
  · choose idx₀ hidx₀ using fun i : Fin M ↦
      Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin N)) (fun j : Fin N ↦ g i (X i j))
    calc ∑ i : Fin M,
          Finset.univ.sup' (Finset.univ_nonempty (α := Fin N)) (fun j : Fin N ↦ g i (X i j))
        = ∑ i : Fin M, g i (X i (idx₀ i)) :=
          Finset.sum_congr rfl fun i _ ↦ (hidx₀ i).2
      _ ≤ Finset.univ.sup' (Finset.univ_nonempty (α := Fin M → Fin N))
            (fun idx : Fin M → Fin N ↦ ∑ i : Fin M, g i (X i (idx i))) :=
          Finset.le_sup' (fun idx : Fin M → Fin N ↦ ∑ i : Fin M, g i (X i (idx i)))
            (Finset.mem_univ idx₀)

/-- Strong local minimizer: `u_bar` minimizes `minimaxCost` over all
admissible processes `(u, X)` whose trajectories stay within `ε` of `X_bar` in `C⁰([0, T])`. -/
def IsStrongLocalMin {M N d m : ℕ} [NeZero N]
    {F : StateVec d → ControlVec m → StateVec d} (hF : IsRegularDynamics F)
    {T : ℝ} (hT : 0 ≤ T) {U : Set (ControlVec m)} (hU : IsCompact U)
    (g : Fin M → StateVec d → ℝ) (x₀ : Fin M → StateVec d)
    (α : Fin M → Fin N → StateVec d) (u_bar : AdmissibleControl T m U) : Prop :=
  ∃ ε > 0, ∀ (u : AdmissibleControl T m U) (X : ℝ → EnsembleState M N d),
    IsAdmissibleProcess F T U x₀ α u X →
    (∀ t ∈ Set.Icc 0 T, ‖X t - ensembleTraj hF hT hU u_bar x₀ α t‖ ≤ ε) →
    minimaxCost hF hT hU g x₀ α u_bar ≤ ensembleTerminalCost g (X T)

/-- Definitional unfolding of `IsStrongLocalMin`. -/
theorem isStrongLocalMin_def {M N d m : ℕ} [NeZero N]
    {F : StateVec d → ControlVec m → StateVec d} (hF : IsRegularDynamics F)
    {T : ℝ} (hT : 0 ≤ T) {U : Set (ControlVec m)} (hU : IsCompact U)
    (g : Fin M → StateVec d → ℝ) (x₀ : Fin M → StateVec d)
    (α : Fin M → Fin N → StateVec d) (u_bar : AdmissibleControl T m U) :
    IsStrongLocalMin hF hT hU g x₀ α u_bar =
      (∃ ε > 0, ∀ (u : AdmissibleControl T m U) (X : ℝ → EnsembleState M N d),
        IsAdmissibleProcess F T U x₀ α u X →
        (∀ t ∈ Set.Icc 0 T, ‖X t - ensembleTraj hF hT hU u_bar x₀ α t‖ ≤ ε) →
        minimaxCost hF hT hU g x₀ α u_bar ≤ ensembleTerminalCost g (X T)) := rfl

/-- Characterization of `IsStrongLocalMin`. -/
@[simp, grind =]
theorem isStrongLocalMin_iff {M N d m : ℕ} [NeZero N]
    {F : StateVec d → ControlVec m → StateVec d} (hF : IsRegularDynamics F)
    {T : ℝ} (hT : 0 ≤ T) {U : Set (ControlVec m)} (hU : IsCompact U)
    (g : Fin M → StateVec d → ℝ) (x₀ : Fin M → StateVec d)
    (α : Fin M → Fin N → StateVec d) (u_bar : AdmissibleControl T m U) :
    IsStrongLocalMin hF hT hU g x₀ α u_bar ↔
      ∃ ε > 0, ∀ (u : AdmissibleControl T m U) (X : ℝ → EnsembleState M N d),
        IsAdmissibleProcess F T U x₀ α u X →
        (∀ t ∈ Set.Icc 0 T, ‖X t - ensembleTraj hF hT hU u_bar x₀ α t‖ ≤ ε) →
        minimaxCost hF hT hU g x₀ α u_bar ≤ ensembleTerminalCost g (X T) := Iff.rfl

/-- Every strong local minimizer is a local minimizer in the `L²` metric space
`AdmissibleControl T m U`. -/
theorem IsStrongLocalMin.metric_local_min {M N d m : ℕ} [NeZero N]
    {F : StateVec d → ControlVec m → StateVec d} {hF : IsRegularDynamics F}
    {T : ℝ} {hT : 0 ≤ T} {U : Set (ControlVec m)} {hU : IsCompact U}
    {g : Fin M → StateVec d → ℝ} {x₀ : Fin M → StateVec d}
    {α : Fin M → Fin N → StateVec d} {u_bar : AdmissibleControl T m U}
    (hmin : IsStrongLocalMin hF hT hU g x₀ α u_bar) :
    ∃ ε₀ > 0, ∀ u ∈ Metric.ball u_bar ε₀,
      minimaxCost hF hT hU g x₀ α u_bar ≤ minimaxCost hF hT hU g x₀ α u := by
  obtain ⟨ε, hε, hmin_c0⟩ := hmin
  obtain ⟨ε₀, hε₀, hball⟩ := exists_ball_subset_c0_ball_ensembleTraj hF hT hU x₀ α u_bar hε
  exact ⟨ε₀, hε₀, fun u hu ↦
    hmin_c0 u (ensembleTraj hF hT hU u x₀ α)
      (isAdmissibleProcess_ensembleTraj hF hT hU u x₀ α) (hball u hu)⟩

/-- Ensemble Pontryagin Hamiltonian `H(X, P, ω) = ⟨P, ℱ(X, ω)⟩`. -/
noncomputable def ensembleHamiltonian {M N d m : ℕ}
    (F : StateVec d → ControlVec m → StateVec d)
    (X P : EnsembleState M N d) (ω : ControlVec m) : ℝ :=
  inner ℝ P (ensembleField F X ω)

/-- Definitional unfolding of `ensembleHamiltonian`. -/
theorem ensembleHamiltonian_def {M N d m : ℕ}
    (F : StateVec d → ControlVec m → StateVec d)
    (X P : EnsembleState M N d) (ω : ControlVec m) :
    ensembleHamiltonian F X P ω = inner ℝ P (ensembleField F X ω) := rfl

/-- Coordinate sum formula `H(X, P, ω) = ∑_i ∑_j ⟨p_i^j, F(x_i^j, ω)⟩`. -/
@[simp, grind =]
theorem ensembleHamiltonian_eq_sum {M N d m : ℕ}
    (F : StateVec d → ControlVec m → StateVec d)
    (X P : EnsembleState M N d) (ω : ControlVec m) :
    ensembleHamiltonian F X P ω =
      ∑ i : Fin M, ∑ j : Fin N, inner ℝ (P i j) (F (X i j) ω) := by
  simp [ensembleHamiltonian, PiLp.inner_apply]

/-- Repaired minimax PMP extremal predicate (Theorem `\label{thm:pmpfinite}`): there exist
simplex weights `γ_i^j ≥ 0` (`∑_j γ_i^j = 1`) supported on active terminal indices and an
absolutely continuous adjoint trajectory `P` solving the backward adjoint ODE
`ṗ_i^j(t) = -D_x F(x̄_i^j(t), ū(t))* p_i^j(t)` with terminal condition
`p_i^j(T) = -(1 / M) γ_i^j ∇g_i(x̄_i^j(T))` and maximizing `H(X̄(t), P(t), ·)` over `U` a.e. -/
def IsMinimaxPMPExtremal {M N d m : ℕ} [NeZero N]
    (F : StateVec d → ControlVec m → StateVec d) (T : ℝ)
    (U : Set (ControlVec m)) (g : Fin M → StateVec d → ℝ)
    (u_bar : AdmissibleControl T m U) (X_bar : ℝ → EnsembleState M N d) : Prop :=
  ∃ (γ : Fin M → Fin N → ℝ) (P : ℝ → EnsembleState M N d),
    (∀ i j, 0 ≤ γ i j) ∧
    (∀ i, ∑ j : Fin N, γ i j = 1) ∧
    (∀ i j, AbsolutelyContinuousOnInterval (fun t ↦ P t i j) 0 T) ∧
    (∀ i j, P T i j = -((M : ℝ)⁻¹ * γ i j) • gradient (g i) (X_bar T i j)) ∧
    (∀ i j, ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) T)),
      HasDerivAt (fun s ↦ P s i j)
        (-(fderiv ℝ (fun z ↦ F z (u_bar.toLp t)) (X_bar t i j)).adjoint (P t i j)) t) ∧
    (∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) T)),
      ∀ ω ∈ U, ensembleHamiltonian F (X_bar t) (P t) ω ≤
        ensembleHamiltonian F (X_bar t) (P t) (u_bar.toLp t)) ∧
    (∀ i j, 0 < γ i j →
      g i (X_bar T i j) =
        Finset.univ.sup' (Finset.univ_nonempty (α := Fin N)) (fun k : Fin N ↦ g i (X_bar T i k)))

/-- Definitional unfolding of `IsMinimaxPMPExtremal`. -/
theorem isMinimaxPMPExtremal_def {M N d m : ℕ} [NeZero N]
    (F : StateVec d → ControlVec m → StateVec d) (T : ℝ)
    (U : Set (ControlVec m)) (g : Fin M → StateVec d → ℝ)
    (u_bar : AdmissibleControl T m U) (X_bar : ℝ → EnsembleState M N d) :
    IsMinimaxPMPExtremal F T U g u_bar X_bar =
      (∃ (γ : Fin M → Fin N → ℝ) (P : ℝ → EnsembleState M N d),
        (∀ i j, 0 ≤ γ i j) ∧
        (∀ i, ∑ j : Fin N, γ i j = 1) ∧
        (∀ i j, AbsolutelyContinuousOnInterval (fun t ↦ P t i j) 0 T) ∧
        (∀ i j, P T i j = -((M : ℝ)⁻¹ * γ i j) • gradient (g i) (X_bar T i j)) ∧
        (∀ i j, ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) T)),
          HasDerivAt (fun s ↦ P s i j)
            (-(fderiv ℝ (fun z ↦ F z (u_bar.toLp t)) (X_bar t i j)).adjoint (P t i j)) t) ∧
        (∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) T)),
          ∀ ω ∈ U, ensembleHamiltonian F (X_bar t) (P t) ω ≤
            ensembleHamiltonian F (X_bar t) (P t) (u_bar.toLp t)) ∧
        (∀ i j, 0 < γ i j →
          g i (X_bar T i j) =
            Finset.univ.sup' (Finset.univ_nonempty (α := Fin N))
              (fun k : Fin N ↦ g i (X_bar T i k)))) := rfl

/-- Characterization of `IsMinimaxPMPExtremal`. -/
@[simp, grind =]
theorem isMinimaxPMPExtremal_iff {M N d m : ℕ} [NeZero N]
    (F : StateVec d → ControlVec m → StateVec d) (T : ℝ)
    (U : Set (ControlVec m)) (g : Fin M → StateVec d → ℝ)
    (u_bar : AdmissibleControl T m U) (X_bar : ℝ → EnsembleState M N d) :
    IsMinimaxPMPExtremal F T U g u_bar X_bar ↔
      ∃ (γ : Fin M → Fin N → ℝ) (P : ℝ → EnsembleState M N d),
        (∀ i j, 0 ≤ γ i j) ∧
        (∀ i, ∑ j : Fin N, γ i j = 1) ∧
        (∀ i j, AbsolutelyContinuousOnInterval (fun t ↦ P t i j) 0 T) ∧
        (∀ i j, P T i j = -((M : ℝ)⁻¹ * γ i j) • gradient (g i) (X_bar T i j)) ∧
        (∀ i j, ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) T)),
          HasDerivAt (fun s ↦ P s i j)
            (-(fderiv ℝ (fun z ↦ F z (u_bar.toLp t)) (X_bar t i j)).adjoint (P t i j)) t) ∧
        (∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) T)),
          ∀ ω ∈ U, ensembleHamiltonian F (X_bar t) (P t) ω ≤
            ensembleHamiltonian F (X_bar t) (P t) (u_bar.toLp t)) ∧
        (∀ i j, 0 < γ i j →
          g i (X_bar T i j) =
            Finset.univ.sup' (Finset.univ_nonempty (α := Fin N))
              (fun k : Fin N ↦ g i (X_bar T i k))) :=
  Iff.rfl

/-- Literal compiled-source minimax PMP extremal predicate (`root.tex` Eq. `\eqref{eq:pmp_covect}`)
with the omitted minus sign on `ṗ_i^j(t) = +D_x F(x̄_i^j(t), ū(t))* p_i^j(t)`. -/
def IsMinimaxPMPExtremalUnrepaired {M N d m : ℕ} [NeZero N]
    (F : StateVec d → ControlVec m → StateVec d) (T : ℝ)
    (U : Set (ControlVec m)) (g : Fin M → StateVec d → ℝ)
    (u_bar : AdmissibleControl T m U) (X_bar : ℝ → EnsembleState M N d) : Prop :=
  ∃ (γ : Fin M → Fin N → ℝ) (P : ℝ → EnsembleState M N d),
    (∀ i j, 0 ≤ γ i j) ∧
    (∀ i, ∑ j : Fin N, γ i j = 1) ∧
    (∀ i j, AbsolutelyContinuousOnInterval (fun t ↦ P t i j) 0 T) ∧
    (∀ i j, P T i j = -((M : ℝ)⁻¹ * γ i j) • gradient (g i) (X_bar T i j)) ∧
    (∀ i j, ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) T)),
      HasDerivAt (fun s ↦ P s i j)
        ((fderiv ℝ (fun z ↦ F z (u_bar.toLp t)) (X_bar t i j)).adjoint (P t i j)) t) ∧
    (∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) T)),
      ∀ ω ∈ U, ensembleHamiltonian F (X_bar t) (P t) ω ≤
        ensembleHamiltonian F (X_bar t) (P t) (u_bar.toLp t)) ∧
    (∀ i j, 0 < γ i j →
      g i (X_bar T i j) =
        Finset.univ.sup' (Finset.univ_nonempty (α := Fin N)) (fun k : Fin N ↦ g i (X_bar T i k)))

/-- Definitional unfolding of `IsMinimaxPMPExtremalUnrepaired`. -/
theorem isMinimaxPMPExtremalUnrepaired_def {M N d m : ℕ} [NeZero N]
    (F : StateVec d → ControlVec m → StateVec d) (T : ℝ)
    (U : Set (ControlVec m)) (g : Fin M → StateVec d → ℝ)
    (u_bar : AdmissibleControl T m U) (X_bar : ℝ → EnsembleState M N d) :
    IsMinimaxPMPExtremalUnrepaired F T U g u_bar X_bar =
      (∃ (γ : Fin M → Fin N → ℝ) (P : ℝ → EnsembleState M N d),
        (∀ i j, 0 ≤ γ i j) ∧
        (∀ i, ∑ j : Fin N, γ i j = 1) ∧
        (∀ i j, AbsolutelyContinuousOnInterval (fun t ↦ P t i j) 0 T) ∧
        (∀ i j, P T i j = -((M : ℝ)⁻¹ * γ i j) • gradient (g i) (X_bar T i j)) ∧
        (∀ i j, ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) T)),
          HasDerivAt (fun s ↦ P s i j)
            ((fderiv ℝ (fun z ↦ F z (u_bar.toLp t)) (X_bar t i j)).adjoint (P t i j)) t) ∧
        (∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) T)),
          ∀ ω ∈ U, ensembleHamiltonian F (X_bar t) (P t) ω ≤
            ensembleHamiltonian F (X_bar t) (P t) (u_bar.toLp t)) ∧
        (∀ i j, 0 < γ i j →
          g i (X_bar T i j) =
            Finset.univ.sup' (Finset.univ_nonempty (α := Fin N))
              (fun k : Fin N ↦ g i (X_bar T i k)))) := rfl

/-- Characterization of `IsMinimaxPMPExtremalUnrepaired`. -/
@[simp, grind =]
theorem isMinimaxPMPExtremalUnrepaired_iff {M N d m : ℕ} [NeZero N]
    (F : StateVec d → ControlVec m → StateVec d) (T : ℝ)
    (U : Set (ControlVec m)) (g : Fin M → StateVec d → ℝ)
    (u_bar : AdmissibleControl T m U) (X_bar : ℝ → EnsembleState M N d) :
    IsMinimaxPMPExtremalUnrepaired F T U g u_bar X_bar ↔
      ∃ (γ : Fin M → Fin N → ℝ) (P : ℝ → EnsembleState M N d),
        (∀ i j, 0 ≤ γ i j) ∧
        (∀ i, ∑ j : Fin N, γ i j = 1) ∧
        (∀ i j, AbsolutelyContinuousOnInterval (fun t ↦ P t i j) 0 T) ∧
        (∀ i j, P T i j = -((M : ℝ)⁻¹ * γ i j) • gradient (g i) (X_bar T i j)) ∧
        (∀ i j, ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) T)),
          HasDerivAt (fun s ↦ P s i j)
            ((fderiv ℝ (fun z ↦ F z (u_bar.toLp t)) (X_bar t i j)).adjoint (P t i j)) t) ∧
        (∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) T)),
          ∀ ω ∈ U, ensembleHamiltonian F (X_bar t) (P t) ω ≤
            ensembleHamiltonian F (X_bar t) (P t) (u_bar.toLp t)) ∧
        (∀ i j, 0 < γ i j →
          g i (X_bar T i j) =
            Finset.univ.sup' (Finset.univ_nonempty (α := Fin N))
              (fun k : Fin N ↦ g i (X_bar T i k))) :=
  Iff.rfl

/-- Smooth weighted terminal cost `Ψ_Γ(X) = (1 / M) ∑_{i,j} γ_i^j g_i(x_i^j)` (Section 2.2). -/
noncomputable def weightedSmoothTerminalCost {M N d : ℕ}
    (γ : Fin M → Fin N → ℝ) (g : Fin M → StateVec d → ℝ)
    (X : EnsembleState M N d) : ℝ :=
  (M : ℝ)⁻¹ * ∑ i : Fin M, ∑ j : Fin N, γ i j * g i (X i j)

/-- Definitional unfolding of `weightedSmoothTerminalCost`. -/
theorem weightedSmoothTerminalCost_def {M N d : ℕ}
    (γ : Fin M → Fin N → ℝ) (g : Fin M → StateVec d → ℝ)
    (X : EnsembleState M N d) :
    weightedSmoothTerminalCost γ g X =
      (M : ℝ)⁻¹ * ∑ i : Fin M, ∑ j : Fin N, γ i j * g i (X i j) := rfl

/-- Smooth weighted optimal control functional
`J_Γ(u) = (1 / M) ∑_{i,j} γ_i^j g_i(x_i^j(T))`. -/
noncomputable def weightedSmoothCost {M N d m : ℕ}
    {F : StateVec d → ControlVec m → StateVec d} (hF : IsRegularDynamics F)
    {T : ℝ} (hT : 0 ≤ T) {U : Set (ControlVec m)} (hU : IsCompact U)
    (γ : Fin M → Fin N → ℝ) (g : Fin M → StateVec d → ℝ)
    (x₀ : Fin M → StateVec d) (α : Fin M → Fin N → StateVec d)
    (u : AdmissibleControl T m U) : ℝ :=
  weightedSmoothTerminalCost γ g (ensembleTraj hF hT hU u x₀ α T)

/-- Definitional unfolding of `weightedSmoothCost`. -/
theorem weightedSmoothCost_def {M N d m : ℕ}
    {F : StateVec d → ControlVec m → StateVec d} (hF : IsRegularDynamics F)
    {T : ℝ} (hT : 0 ≤ T) {U : Set (ControlVec m)} (hU : IsCompact U)
    (γ : Fin M → Fin N → ℝ) (g : Fin M → StateVec d → ℝ)
    (x₀ : Fin M → StateVec d) (α : Fin M → Fin N → StateVec d)
    (u : AdmissibleControl T m U) :
    weightedSmoothCost hF hT hU γ g x₀ α u =
      weightedSmoothTerminalCost γ g (ensembleTraj hF hT hU u x₀ α T) := rfl

/-- Smoothness (`C¹` regularity) of `weightedSmoothTerminalCost γ g` when each `g_i` is `C¹`. -/
theorem contDiff_weightedSmoothTerminalCost {M N d : ℕ}
    (γ : Fin M → Fin N → ℝ) {g : Fin M → StateVec d → ℝ} (hg : ∀ i, ContDiff ℝ 1 (g i)) :
    ContDiff ℝ 1 (weightedSmoothTerminalCost γ g) := by
  have hsum : ContDiff ℝ 1 (fun X : EnsembleState M N d ↦
      ∑ i : Fin M, ∑ j : Fin N, γ i j * g i (X i j)) :=
    ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
      contDiff_const.mul ((hg i).comp (ensembleEvalCLM M N d i j).contDiff)
  exact contDiff_const.mul hsum

/-- PMP extremal predicate for the smooth weighted problem `J_Γ` with fixed weights `γ`. -/
def IsWeightedSmoothPMPExtremal {M N d m : ℕ}
    (F : StateVec d → ControlVec m → StateVec d) (T : ℝ)
    (U : Set (ControlVec m)) (g : Fin M → StateVec d → ℝ)
    (γ : Fin M → Fin N → ℝ)
    (u_bar : AdmissibleControl T m U) (X_bar : ℝ → EnsembleState M N d) : Prop :=
  ∃ P : ℝ → EnsembleState M N d,
    (∀ i j, AbsolutelyContinuousOnInterval (fun t ↦ P t i j) 0 T) ∧
    (∀ i j, P T i j = -((M : ℝ)⁻¹ * γ i j) • gradient (g i) (X_bar T i j)) ∧
    (∀ i j, ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) T)),
      HasDerivAt (fun s ↦ P s i j)
        (-(fderiv ℝ (fun z ↦ F z (u_bar.toLp t)) (X_bar t i j)).adjoint (P t i j)) t) ∧
    (∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) T)),
      ∀ ω ∈ U, ensembleHamiltonian F (X_bar t) (P t) ω ≤
        ensembleHamiltonian F (X_bar t) (P t) (u_bar.toLp t))

/-- Definitional unfolding of `IsWeightedSmoothPMPExtremal`. -/
theorem isWeightedSmoothPMPExtremal_def {M N d m : ℕ}
    (F : StateVec d → ControlVec m → StateVec d) (T : ℝ)
    (U : Set (ControlVec m)) (g : Fin M → StateVec d → ℝ)
    (γ : Fin M → Fin N → ℝ)
    (u_bar : AdmissibleControl T m U) (X_bar : ℝ → EnsembleState M N d) :
    IsWeightedSmoothPMPExtremal F T U g γ u_bar X_bar =
      (∃ P : ℝ → EnsembleState M N d,
        (∀ i j, AbsolutelyContinuousOnInterval (fun t ↦ P t i j) 0 T) ∧
        (∀ i j, P T i j = -((M : ℝ)⁻¹ * γ i j) • gradient (g i) (X_bar T i j)) ∧
        (∀ i j, ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) T)),
          HasDerivAt (fun s ↦ P s i j)
            (-(fderiv ℝ (fun z ↦ F z (u_bar.toLp t)) (X_bar t i j)).adjoint (P t i j)) t) ∧
        (∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) T)),
          ∀ ω ∈ U, ensembleHamiltonian F (X_bar t) (P t) ω ≤
            ensembleHamiltonian F (X_bar t) (P t) (u_bar.toLp t))) := rfl

/-- Characterization of `IsWeightedSmoothPMPExtremal`. -/
@[simp, grind =]
theorem isWeightedSmoothPMPExtremal_iff {M N d m : ℕ}
    (F : StateVec d → ControlVec m → StateVec d) (T : ℝ)
    (U : Set (ControlVec m)) (g : Fin M → StateVec d → ℝ)
    (γ : Fin M → Fin N → ℝ)
    (u_bar : AdmissibleControl T m U) (X_bar : ℝ → EnsembleState M N d) :
    IsWeightedSmoothPMPExtremal F T U g γ u_bar X_bar ↔
      ∃ P : ℝ → EnsembleState M N d,
        (∀ i j, AbsolutelyContinuousOnInterval (fun t ↦ P t i j) 0 T) ∧
        (∀ i j, P T i j = -((M : ℝ)⁻¹ * γ i j) • gradient (g i) (X_bar T i j)) ∧
        (∀ i j, ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) T)),
          HasDerivAt (fun s ↦ P s i j)
            (-(fderiv ℝ (fun z ↦ F z (u_bar.toLp t)) (X_bar t i j)).adjoint (P t i j)) t) ∧
        (∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) T)),
          ∀ ω ∈ U, ensembleHamiltonian F (X_bar t) (P t) ω ≤
            ensembleHamiltonian F (X_bar t) (P t) (u_bar.toLp t)) := Iff.rfl

/-- Every minimax PMP extremal `(u_bar, X_bar)` is a PMP extremal for the smooth weighted control
problem `J_Γ` with the simplex weights `γ` prescribed by the minimax extremal condition. -/
theorem IsMinimaxPMPExtremal.to_weightedSmooth {M N d m : ℕ} [NeZero N]
    {F : StateVec d → ControlVec m → StateVec d} {T : ℝ}
    {U : Set (ControlVec m)} {g : Fin M → StateVec d → ℝ}
    {u_bar : AdmissibleControl T m U} {X_bar : ℝ → EnsembleState M N d}
    (hext : IsMinimaxPMPExtremal F T U g u_bar X_bar) :
    ∃ γ : Fin M → Fin N → ℝ,
      (∀ i j, 0 ≤ γ i j) ∧
      (∀ i, ∑ j : Fin N, γ i j = 1) ∧
      (∀ i j, 0 < γ i j →
        g i (X_bar T i j) =
          Finset.univ.sup' (Finset.univ_nonempty (α := Fin N))
            (fun k : Fin N ↦ g i (X_bar T i k))) ∧
      IsWeightedSmoothPMPExtremal F T U g γ u_bar X_bar := by
  obtain ⟨γ, P, hγ_nn, hγ_sum, hP_ac, hP_T, hP_ode, hH, hcomp⟩ := hext
  exact ⟨γ, hγ_nn, hγ_sum, hcomp, P, hP_ac, hP_T, hP_ode, hH⟩

/-- Strong measurability and `L¹([0, T])` integrability of the state Jacobian
`t ↦ D_x F(x(t), u(t))` along any continuous state curve `x` and admissible control `u`. -/
theorem aestronglyMeasurable_and_integrableOn_fderiv_state {d m : ℕ}
    {F : StateVec d → ControlVec m → StateVec d} (hF : IsRegularDynamics F)
    {T : ℝ} (_hT : 0 ≤ T) {U : Set (ControlVec m)}
    (u : AdmissibleControl T m U) {x : ℝ → StateVec d} (hx : ContinuousOn x (Set.Icc 0 T)) :
    AEStronglyMeasurable (fun t ↦ fderiv ℝ (fun z ↦ F z (u.toLp t)) (x t))
        (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) T)) ∧
      IntegrableOn (fun t ↦ ‖fderiv ℝ (fun z ↦ F z (u.toLp t)) (x t)‖) (Set.Icc 0 T) := by
  have : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) T)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  set b := EuclideanSpace.basisFun (Fin d) ℝ
  let coordCLM : Fin d → StrongDual ℝ (StateVec d) := fun r ↦
    (InnerProductSpace.toDual ℝ (StateVec d)) (b r)
  let approx : ℕ → ℝ → (StateVec d →L[ℝ] StateVec d) := fun k t ↦
    ∑ r : Fin d,
      (coordCLM r).smulRight
        (((k : ℝ) + 1) • (F (x t + ((1 : ℝ) / ((k : ℝ) + 1)) • b r) (u.toLp t) -
          F (x t) (u.toLp t)))
  have hmeas_approx : ∀ k : ℕ, AEStronglyMeasurable (approx k)
      (volume.restrict (Set.Icc (0 : ℝ) T)) := by
    intro k
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun r _ ↦ ?_
    have hcont_smul : Continuous (fun v : StateVec d ↦
        (coordCLM r).smulRight (((k : ℝ) + 1) • v)) :=
      (ContinuousLinearMap.smulRightL ℝ (StateVec d) (StateVec d)
        (coordCLM r)).continuous.comp (continuous_const_smul _)
    have harg1 : AEStronglyMeasurable
        (fun t ↦ (x t + ((1 : ℝ) / ((k : ℝ) + 1)) • b r, u.toLp t))
        (volume.restrict (Set.Icc (0 : ℝ) T)) :=
      ((hx.add continuousOn_const).aestronglyMeasurable measurableSet_Icc).prodMk
        (Lp.aestronglyMeasurable u.toLp)
    have harg2 : AEStronglyMeasurable (fun t ↦ (x t, u.toLp t))
        (volume.restrict (Set.Icc (0 : ℝ) T)) :=
      (hx.aestronglyMeasurable measurableSet_Icc).prodMk (Lp.aestronglyMeasurable u.toLp)
    exact hcont_smul.comp_aestronglyMeasurable
      ((hF.continuous.comp_aestronglyMeasurable harg1).sub
        (hF.continuous.comp_aestronglyMeasurable harg2))
  have htend : ∀ t : ℝ,
      Tendsto (fun k ↦ approx k t) atTop (𝓝 (fderiv ℝ (fun z ↦ F z (u.toLp t)) (x t))) := by
    intro t
    have hsum_eq : fderiv ℝ (fun z ↦ F z (u.toLp t)) (x t) =
        ∑ r : Fin d, (coordCLM r).smulRight
          (fderiv ℝ (fun z ↦ F z (u.toLp t)) (x t) (b r)) := by
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
        coordCLM, InnerProductSpace.toDual_apply_apply]
      simp_rw [← map_smul, ← map_sum, b.sum_repr']
    rw [hsum_eq]
    refine tendsto_finsetSum Finset.univ fun r _ ↦ ?_
    have hcont_smul : Continuous (fun v : StateVec d ↦ (coordCLM r).smulRight v) :=
      (ContinuousLinearMap.smulRightL ℝ (StateVec d) (StateVec d) (coordCLM r)).continuous
    refine hcont_smul.continuousAt.tendsto.comp ?_
    have hline : HasDerivAt (fun s : ℝ ↦ x t + s • b r) (b r) 0 := by
      convert ((hasDerivAt_id (0 : ℝ)).smul_const (b r)).const_add (x t) using 1 <;> simp
    have hd : HasDerivAt (fun s : ℝ ↦ F (x t + s • b r) (u.toLp t))
        (fderiv ℝ (fun z ↦ F z (u.toLp t)) (x t) (b r)) 0 :=
      (hF.differentiable_state (u.toLp t) (x t)).hasFDerivAt.comp_hasDerivAt_of_eq
        0 hline (by simp)
    have hsl := hd.tendsto_slope_zero
    have ht_nat : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝[≠] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        (Eventually.of_forall fun k ↦ one_div_ne_zero (by positivity))
    refine (hsl.comp ht_nat).congr' (Eventually.of_forall fun k ↦ ?_)
    simp only [Function.comp_apply, zero_add, zero_smul, add_zero, one_div, inv_inv]
  have hmeas : AEStronglyMeasurable (fun t ↦ fderiv ℝ (fun z ↦ F z (u.toLp t)) (x t))
      (volume.restrict (Set.Icc (0 : ℝ) T)) :=
    aestronglyMeasurable_of_tendsto_ae atTop hmeas_approx (ae_of_all _ htend)
  refine ⟨hmeas, ?_⟩
  obtain ⟨C, hC_pos, hLip⟩ := hF.exists_lipschitz_const
  have hu_int : Integrable u.toLp (volume.restrict (Set.Icc (0 : ℝ) T)) :=
    (Lp.memLp u.toLp).integrable one_le_two
  have hk_int : IntegrableOn (fun t ↦ C * (‖u.toLp t‖ + 1)) (Set.Icc (0 : ℝ) T) :=
    (hu_int.norm.add (integrable_const (1 : ℝ))).const_mul C
  refine hk_int.mono' hmeas.norm ?_
  filter_upwards with t
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact hF.norm_fderiv_le hC_pos.le hLip (x t) (u.toLp t)

end MinimaxAndPMP

end Papers.arxiv_2310_17584

end
