module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuaiyu Zhou, Yiheng Wei, Jinde Cao, Yang
   Liu, "Multi/Single-stage structured zero-gradient-sum approach for prescribed-time
   optimization", arXiv:2310.18915, https://arxiv.org/abs/2310.18915. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_18915.MultiStageExistence
public import Papers.arxiv_2310_18915.SingleStageExistence

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import TauCeti.Analysis.Calculus.Gradient

/-!
# Section IV Simulation Benchmark (`MS-PTZGS` & `SS-PTZGS`)

This module formalizes Section IV of Zhou, Wei, Cao, and Liu,
"Multi/Single-stage structured zero-gradient-sum approach for prescribed-time optimization"
(`arXiv:2310.18915v1`), under standard Lean axioms.

## Main declarations

- `simObjectives`: the six 2-variable quadratic local objectives `f₁, ..., f₆ : ℝ² → ℝ` from
  Section IV.
- `simGlobalMinimizer`: the unique global minimizer `(1, 3 / 2) ∈ ℝ²`, verified by
  `globalMinimizer_simObjectives`.
- `localObjectiveAssumptions_simObjectives`: explicit verification of `LocalObjectiveAssumptions`
  with strong-convexity and smoothness moduli `γ = ![2, 2, 2, 2, 2, 4]` and
  `Γ = ![2, 2, 2, 4, 4, 6]`.
- `simMSParams`, `simSSParams`: the Table II tuning parameters for MS-PTZGS and SS-PTZGS.
- `simMS_convergence`, `simSS_convergence`: existence and prescribed-time convergence (`t₁ = 0.1`,
  `t₂ = 0.3` for MS-PTZGS; `t₁ = 0.3` for SS-PTZGS) over **any** connected undirected 6-agent
  graph `A : Matrix (Fin 6) (Fin 6) ℝ`, together with a concrete 6-agent witness
  `simSampleGraph6` (`SimpleGraph.completeGraph`, noting that `fig1-eps-converted-to.pdf` is not
  present in the staged LaTeX directory).

## Source correspondence

- Section IV, local objectives and parameter table: `simObjectives`,
  `simGlobalMinimizer`, `simMSParams`, `simSSParams`, `localObjectiveAssumptions_simObjectives`,
  `globalMinimizer_simObjectives`, `simMS_convergence`, `simSS_convergence`.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2310_18915

section SimulationBenchmark

/-- Diagonal quadratic function `f(x) = a (x₀ - b)² + c (x₁ - d)²` on `ℝ²`. -/
def diagQuad2 (a b c d : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  a * (x 0 - b) ^ 2 + c * (x 1 - d) ^ 2

/-- Definitional unfolding of `diagQuad2`. -/
lemma diagQuad2_def (a b c d : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    diagQuad2 a b c d x = a * (x 0 - b) ^ 2 + c * (x 1 - d) ^ 2 := rfl

private noncomputable def coordCLM2 (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap

private lemma contDiff_diagQuad2 (a b c d : ℝ) : ContDiff ℝ 2 (diagQuad2 a b c d) := by
  have heq : diagQuad2 a b c d = fun x ↦
      a * (coordCLM2 0 x - b) ^ 2 + c * (coordCLM2 1 x - d) ^ 2 := rfl
  rw [heq]
  exact (contDiff_const.mul (((coordCLM2 0).contDiff.sub contDiff_const).pow 2)).add
    (contDiff_const.mul (((coordCLM2 1).contDiff.sub contDiff_const).pow 2))

private lemma hasGradientAt_diagQuad2 (a b c d : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (diagQuad2 a b c d)
      (WithLp.toLp 2 ![2 * a * (x 0 - b), 2 * c * (x 1 - d)]) x := by
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero]
  have hdiff : (fun h : EuclideanSpace ℝ (Fin 2) ↦
      diagQuad2 a b c d (x + h) - diagQuad2 a b c d x -
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
          (WithLp.toLp 2 ![2 * a * (x 0 - b), 2 * c * (x 1 - d)])) h) =
      fun h ↦ a * (h 0) ^ 2 + c * (h 1) ^ 2 := by
    funext h
    change diagQuad2 a b c d (x + h) - diagQuad2 a b c d x -
        ⟪WithLp.toLp 2 ![2 * a * (x 0 - b), 2 * c * (x 1 - d)], h⟫_ℝ =
      a * (h 0) ^ 2 + c * (h 1) ^ 2
    simp only [diagQuad2, PiLp.add_apply, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  rw [hdiff]
  have hO : (fun h : EuclideanSpace ℝ (Fin 2) ↦ a * (h 0) ^ 2 + c * (h 1) ^ 2) =O[𝓝 0]
      fun h ↦ ‖h‖ * ‖h‖ := by
    refine Asymptotics.IsBigO.of_bound (|a| + |c|) (Eventually.of_forall fun h ↦ ?_)
    have h0 : |h 0| ≤ ‖h‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) h 0
    have h1 : |h 1| ≤ ‖h‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) h 1
    have hsq0 : (h 0) ^ 2 ≤ ‖h‖ * ‖h‖ := by
      calc (h 0) ^ 2 = |h 0| * |h 0| := by rw [← sq_abs, sq]
        _ ≤ ‖h‖ * ‖h‖ := mul_le_mul h0 h0 (abs_nonneg _) (norm_nonneg _)
    have hsq1 : (h 1) ^ 2 ≤ ‖h‖ * ‖h‖ := by
      calc (h 1) ^ 2 = |h 1| * |h 1| := by rw [← sq_abs, sq]
        _ ≤ ‖h‖ * ‖h‖ := mul_le_mul h1 h1 (abs_nonneg _) (norm_nonneg _)
    calc ‖a * (h 0) ^ 2 + c * (h 1) ^ 2‖
          ≤ ‖a * (h 0) ^ 2‖ + ‖c * (h 1) ^ 2‖ := norm_add_le _ _
      _ = |a| * (h 0) ^ 2 + |c| * (h 1) ^ 2 := by
          simp [Real.norm_eq_abs]
      _ ≤ |a| * (‖h‖ * ‖h‖) + |c| * (‖h‖ * ‖h‖) := by gcongr
      _ = (|a| + |c|) * ‖‖h‖ * ‖h‖‖ := by
          rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]; ring
  have ho : (fun h : EuclideanSpace ℝ (Fin 2) ↦ ‖h‖ * ‖h‖) =o[𝓝 0] fun h ↦ h := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 2)) hc] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_comm]
    exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg _)
  exact hO.trans_isLittleO ho

private lemma gradient_diagQuad2 (a b c d : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (diagQuad2 a b c d) x =
      WithLp.toLp 2 ![2 * a * (x 0 - b), 2 * c * (x 1 - d)] :=
  (hasGradientAt_diagQuad2 a b c d x).gradient

private lemma hessianOperator_diagQuad2 (a b c d : ℝ) (x v : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.hessianOperator (diagQuad2 a b c d) x v =
      WithLp.toLp 2 ![2 * a * v 0, 2 * c * v 1] := by
  let φ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ gradient (diagQuad2 a b c d) (x + t • v)
  have hpath : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have h1 : HasDerivAt φ (TauCeti.hessianOperator (diagQuad2 a b c d) x v) 0 := by
    have hf0 : ContDiffAt ℝ 2 (diagQuad2 a b c d) (x + (0 : ℝ) • v) := by
      simpa only [zero_smul, add_zero] using (contDiff_diagQuad2 a b c d).contDiffAt (x := x)
    simpa only [zero_smul, add_zero] using hf0.hasDerivAt_gradient_comp hpath
  have hφ_eq : φ = fun t ↦ WithLp.toLp 2 ![2 * a * (x 0 - b), 2 * c * (x 1 - d)] +
      t • WithLp.toLp 2 ![2 * a * v 0, 2 * c * v 1] := by
    funext t
    rw [show φ t = gradient (diagQuad2 a b c d) (x + t • v) from rfl, gradient_diagQuad2]
    ext i
    fin_cases i <;> simp <;> ring
  have h2 : HasDerivAt φ (WithLp.toLp 2 ![2 * a * v 0, 2 * c * v 1]) 0 := by
    rw [hφ_eq]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (WithLp.toLp 2 ![2 * a * v 0, 2 * c * v 1])).const_add
        (WithLp.toLp 2 ![2 * a * (x 0 - b), 2 * c * (x 1 - d)])
  exact h1.unique h2

private lemma inner_hessianOperator_diagQuad2 (a b c d : ℝ) (x v : EuclideanSpace ℝ (Fin 2)) :
    ⟪TauCeti.hessianOperator (diagQuad2 a b c d) x v, v⟫_ℝ =
      2 * a * (v 0) ^ 2 + 2 * c * (v 1) ^ 2 := by
  rw [hessianOperator_diagQuad2]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

private lemma norm_sq_fin2 (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two]
  ring

/-- The six local objective functions `f₁, ..., f₆ : ℝ² → ℝ` in the simulation benchmark. -/
def simObjectives : Fin 6 → EuclideanSpace ℝ (Fin 2) → ℝ
  | 0 => diagQuad2 1 1 1 2
  | 1 => diagQuad2 1 3 1 4
  | 2 => diagQuad2 1 5 1 6
  | 3 => diagQuad2 1 0 2 0
  | 4 => diagQuad2 2 0 1 0
  | 5 => diagQuad2 3 0 2 0

/-- Explicit strong-convexity lower moduli `γ = ![2, 2, 2, 2, 2, 4]` for `simObjectives`. -/
def simGamma : Fin 6 → ℝ := ![2, 2, 2, 2, 2, 4]

/-- Explicit Hessian upper / smoothness moduli `Γ = ![2, 2, 2, 4, 4, 6]` for `simObjectives`. -/
def simBigGamma : Fin 6 → ℝ := ![2, 2, 2, 4, 4, 6]

/-- Exact global minimizer `x^* = (1, 3 / 2)` of `∑_{i=1}^6 f_i`. -/
noncomputable def simGlobalMinimizer : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, (3 / 2 : ℝ)]

/-- Verification that `simObjectives` satisfies `LocalObjectiveAssumptions`. -/
theorem localObjectiveAssumptions_simObjectives :
    LocalObjectiveAssumptions simObjectives simGamma simBigGamma simBigGamma := by
  refine localObjectiveAssumptions_of_hessian_bounds ?_ ?_ ?_ ?_
  · intro i; fin_cases i <;> norm_num [simGamma]
  · intro i; fin_cases i <;> norm_num [simGamma, simBigGamma]
  · intro i; fin_cases i <;> exact contDiff_diagQuad2 _ _ _ _
  · intro i x v
    fin_cases i <;>
      simp only [simObjectives] <;>
      rw [inner_hessianOperator_diagQuad2, norm_sq_fin2] <;>
      simp [simGamma, simBigGamma] <;>
      constructor <;>
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]

/-- Verification that `globalMinimizer simObjectives = (1, 3 / 2)`. -/
theorem globalMinimizer_simObjectives :
    globalMinimizer simObjectives = simGlobalMinimizer := by
  symm
  rw [← sum_gradient_eq_zero_iff_eq_globalMinimizer localObjectiveAssumptions_simObjectives]
  rw [Fin.sum_univ_six]
  simp only [simObjectives, gradient_diagQuad2, simGlobalMinimizer]
  ext k
  fin_cases k <;> simp <;> norm_num

/-- Multi-stage simulation tuning parameters: `t₀ = 0`, `T₁ = 0.1`, `T₂ = 0.2`, `h₁ = 3`,
`h₂ = 2.5`, `c = 1`, `κ₁ = 2`, `κ₂ = 3`. -/
noncomputable def simMSParams : MSPTZGSParams where
  t₀ := 0
  T₁ := 1 / 10
  T₂ := 1 / 5
  h₁ := 3
  h₂ := 5 / 2
  c := 1
  κ₁ := 2
  κ₂ := 3
  ht₀ := le_rfl
  hT₁ := by norm_num
  hT₂ := by norm_num
  hh₁ := by norm_num
  hh₂ := by norm_num
  hc := by norm_num
  hκ₁ := by norm_num
  hκ₂ := by norm_num

/-- Single-stage simulation tuning parameters: `t₀ = 0`, `T₁ = 0.3`, `h₁ = 2.3`, `c = 1`,
`κ₁ = 2`, `κ₂ = 3`. -/
noncomputable def simSSParams : SSPTZGSParams where
  t₀ := 0
  T₁ := 3 / 10
  h₁ := 23 / 10
  c := 1
  κ₁ := 2
  κ₂ := 3
  ht₀ := le_rfl
  hT₁ := by norm_num
  hh₁ := by norm_num
  hc := by norm_num
  hκ₁ := by norm_num
  hκ₂ := by norm_num

/-- Concrete 6-agent connected undirected graph witness (`K₆`), since `fig1-eps-converted-to.pdf`
is not staged in the source directory. -/
noncomputable def simSampleGraph6 : Matrix (Fin 6) (Fin 6) ℝ :=
  (⊤ : SimpleGraph (Fin 6)).adjMatrix ℝ

/-- Verification that `simSampleGraph6` satisfies `IsConnectedUndirectedGraph`. -/
theorem isConnectedUndirectedGraph_simSampleGraph6 :
    IsConnectedUndirectedGraph simSampleGraph6 := by
  have hconn : (⊤ : SimpleGraph (Fin 6)).Connected := by
    refine ⟨fun u v ↦ ?_⟩
    by_cases huv : u = v
    · subst huv; exact SimpleGraph.Walk.nil.reachable
    · exact SimpleGraph.Adj.reachable (by simp [huv])
  exact isConnectedUndirectedGraph_adjMatrix (⊤ : SimpleGraph (Fin 6)) hconn

/-- Multi-stage simulation convergence benchmark: for any connected undirected 6-agent graph `A`
and any initial state `x₀`, there exists an MS-PTZGS trajectory converging to `(1, 3 / 2)` by
prescribed deadline `t₂ = 3 / 10`. -/
theorem simMS_convergence {A : Matrix (Fin 6) (Fin 6) ℝ} (hG : IsConnectedUndirectedGraph A)
    (x₀ : Fin 6 → EuclideanSpace ℝ (Fin 2)) :
    ∃ x φ : ℝ → Fin 6 → EuclideanSpace ℝ (Fin 2),
      IsMSPTZGSTrajectory A simObjectives simMSParams x₀ x φ ∧
      ∀ i : Fin 6,
        Tendsto (fun t ↦ x t i) (𝓝[<] (3 / 10 : ℝ)) (𝓝 simGlobalMinimizer) ∧
        ∀ t ∈ Ici (3 / 10 : ℝ), x t i = simGlobalMinimizer := by
  obtain ⟨x, φ, htraj⟩ := exists_msPTZGSTrajectory hG localObjectiveAssumptions_simObjectives
    simMSParams x₀
  refine ⟨x, φ, htraj, fun i ↦ ?_⟩
  have hconv := msPTZGS_prescribedTime_convergence hG localObjectiveAssumptions_simObjectives
    htraj i
  have ht2 : simMSParams.t₂ = (3 / 10 : ℝ) := by
    rw [MSPTZGSParams.t₂_def]; simp [simMSParams]; norm_num
  rwa [ht2, globalMinimizer_simObjectives] at hconv

/-- Single-stage simulation convergence benchmark: for any connected undirected 6-agent graph `A`
and any initial state `x₀`, there exists an SS-PTZGS trajectory converging to `(1, 3 / 2)` in a
single stage by prescribed deadline `t₁ = 3 / 10`. -/
theorem simSS_convergence {A : Matrix (Fin 6) (Fin 6) ℝ} (hG : IsConnectedUndirectedGraph A)
    (x₀ : Fin 6 → EuclideanSpace ℝ (Fin 2)) :
    ∃ x : ℝ → Fin 6 → EuclideanSpace ℝ (Fin 2),
      IsSSPTZGSTrajectory A simObjectives simSSParams x₀ x ∧
      ∀ i : Fin 6,
        Tendsto (fun t ↦ x t i) (𝓝[<] (3 / 10 : ℝ)) (𝓝 simGlobalMinimizer) ∧
        ∀ t ∈ Ici (3 / 10 : ℝ), x t i = simGlobalMinimizer := by
  obtain ⟨x, htraj⟩ := exists_ssPTZGSTrajectory hG localObjectiveAssumptions_simObjectives
    simSSParams x₀
  refine ⟨x, htraj, fun i ↦ ?_⟩
  have hconv := ssPTZGS_prescribedTime_convergence hG localObjectiveAssumptions_simObjectives
    htraj i
  have ht1 : simSSParams.t₁ = (3 / 10 : ℝ) := by
    rw [SSPTZGSParams.t₁_def]; simp [simSSParams]
  rwa [ht1, globalMinimizer_simObjectives] at hconv

/-- Counterexample showing why the MS-PTZGS stage-two Lyapunov bound must reference the stage-two
start time `t₁` rather than the initial time `t₀`: starting from `x₀ i = simGlobalMinimizer` gives
`V_M(t₀) = 0`, whereas Stage 1 drives `x t₁ 0` to `(1, 2) ≠ (1, 3 / 2)` with `φ t₁ 0 = 0`, so
`V_M(t₁) > 0 = V_M(t₀) * ϱ₂(t₁)^(-α)` for every `α : ℝ`. -/
theorem not_msPTZGS_bregmanSum_le_initial :
    let x₀ : Fin 6 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ simGlobalMinimizer
    ∃ x φ : ℝ → Fin 6 → EuclideanSpace ℝ (Fin 2),
      IsMSPTZGSTrajectory simSampleGraph6 simObjectives simMSParams x₀ x φ ∧
      ∀ α : ℝ, ¬ (bregmanSum simObjectives (globalMinimizer simObjectives) (x simMSParams.t₁) ≤
        bregmanSum simObjectives (globalMinimizer simObjectives) (x simMSParams.t₀) *
          (prescribedTimeScale simMSParams.t₁ simMSParams.T₂ simMSParams.h₂
            simMSParams.t₁) ^ (-α)) := by
  intro x₀
  obtain ⟨x, φ, htraj⟩ := exists_msPTZGSTrajectory isConnectedUndirectedGraph_simSampleGraph6
    localObjectiveAssumptions_simObjectives simMSParams x₀
  refine ⟨x, φ, htraj, fun α hle ↦ ?_⟩
  have ht₀_eq : x simMSParams.t₀ = fun _ ↦ globalMinimizer simObjectives := by
    rw [htraj.2.2.1, globalMinimizer_simObjectives]
  have hV0 : bregmanSum simObjectives (globalMinimizer simObjectives) (x simMSParams.t₀) = 0 := by
    rw [ht₀_eq, bregmanSum_const]
  have hphi0 : φ simMSParams.t₁ 0 = 0 :=
    msPTZGS_phi_eq_zero_of_le_t₁ htraj ⟨simMSParams.t₀_lt_t₁.le, le_rfl⟩ 0
  have hs0 : msPTZGSSlidingSurface simObjectives simMSParams.c
      (x simMSParams.t₁) (φ simMSParams.t₁) 0 = 0 :=
    (msPTZGS_sliding_surface_prescribedTimeStable localObjectiveAssumptions_simObjectives
      htraj 0).2.1 simMSParams.t₁ le_rfl
  have hgrad0 : gradient (simObjectives 0) (x simMSParams.t₁ 0) = 0 := by
    simpa [msPTZGSSlidingSurface_apply, hphi0] using hs0
  have hx0_1 : (x simMSParams.t₁ 0) 1 = 2 := by
    have hcomp := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hgrad0
    change (gradient (diagQuad2 1 1 1 2) (x simMSParams.t₁ 0)) 1 = 0 at hcomp
    rw [gradient_diagQuad2] at hcomp
    simp at hcomp
    linarith
  have hlow := bregmanSum_ge (f := simObjectives) (γ := simGamma)
    localObjectiveAssumptions_simObjectives (γ_min := 2)
    (fun i ↦ by fin_cases i <;> norm_num [simGamma])
    (globalMinimizer simObjectives) (x simMSParams.t₁)
  have hsingle : ‖x simMSParams.t₁ 0 - globalMinimizer simObjectives‖ ^ 2 ≤
      ∑ i : Fin 6, ‖x simMSParams.t₁ i - globalMinimizer simObjectives‖ ^ 2 :=
    Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖x simMSParams.t₁ i - globalMinimizer simObjectives‖)
      (Finset.mem_univ 0)
  have hcoord : (1 / 2 : ℝ) ^ 2 ≤ ‖x simMSParams.t₁ 0 - globalMinimizer simObjectives‖ ^ 2 := by
    rw [norm_sq_fin2]
    have hdiff1 :
        ((x simMSParams.t₁ 0 - globalMinimizer simObjectives) 1) ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      rw [PiLp.sub_apply, hx0_1, globalMinimizer_simObjectives]
      simp [simGlobalMinimizer]; norm_num
    linarith [sq_nonneg ((x simMSParams.t₁ 0 - globalMinimizer simObjectives) 0)]
  rw [hV0, zero_mul] at hle
  linarith

end SimulationBenchmark

end Papers.arxiv_2310_18915
