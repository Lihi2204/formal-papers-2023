module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clara Leparoux, Riccardo Bonalli, Bruno
   Hérissé, Frédéric Jean, "Statistical Linearization for Robust Motion Planning",
   arXiv:2303.01288 (v1), https://arxiv.org/abs/2303.01288. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.LinearQuadraticGaussian.LinearItoMoment
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Problem Formulation: Deterministic & Stochastic Open-Loop Optimal Control

This module formalizes under standard Lean axioms the deterministic and stochastic open-loop
robust motion planning problem formulations, Euclidean moment operators, and PSD spectral-norm
bounds from Section 2 (`\label{se:robustMP}`) of `arXiv:2303.01288v1`:

1. **Admissible open-loop controls, spatial Jacobian, and Euclidean moments**:
   Square-integrable constraint-admissible controls `IsAdmissibleControl` on `[0, tf]`; the spatial
   Jacobian matrix `spatialJacobian` of a controlled vector field `f : ℝⁿ × ℝᵏ → ℝⁿ` together with
   its `Matrix.toEuclideanCLM` and `L2Operator` norm identifications; the mean vector `meanVec` and
   centered covariance matrix `covMat`, their symmetry, positive semidefiniteness, trace-variance
   identity, second-moment decomposition, quadratic-form expectation identity, and sharp
   positive-semidefinite spectral-norm versus trace bounds (`‖P‖ ≤ P.trace` and
   `P.trace ≤ n * ‖P‖`, together with the `Fin 2` identity counterexample to `P.trace ≤ ‖P‖`).
2. **Deterministic motion planning**:
   Carathéodory ODE trajectories `IsDetTrajectory`, classical Fundamental Theorem of Calculus
   solutions, `L¹`-Lipschitz trajectory uniqueness, deterministic Bolza cost `detCost`, and
   feasibility / optimality predicates `IsDetFeasible` and `IsDetOptimal`.
3. **Stochastic open-loop optimal control**:
   Finite-horizon multi-Brownian Itô stochastic control solutions `IsControlledSDESolution`, mean
   and covariance curves `trueMean` and `trueCov` (with continuity, initial-condition
   identification, and integral evolution), robust variance-penalized cost `stochRobustCost`, and
   stochastic feasibility / optimality predicates `IsStochFeasible` and `IsStochOptimal`.

## Main declarations

* `Papers.«arxiv-2303.01288».IsAdmissibleControl`, `Papers.«arxiv-2303.01288».spatialJacobian`,
  `Papers.«arxiv-2303.01288».meanVec`, `Papers.«arxiv-2303.01288».covMat`
* `Papers.«arxiv-2303.01288».l2_opNorm_le_trace_of_posSemidef`,
  `Papers.«arxiv-2303.01288».trace_le_card_mul_l2_opNorm_of_posSemidef`
* `Papers.«arxiv-2303.01288».IsDetTrajectory`, `Papers.«arxiv-2303.01288».detCost`,
  `Papers.«arxiv-2303.01288».IsDetFeasible`, `Papers.«arxiv-2303.01288».IsDetOptimal`
* `Papers.«arxiv-2303.01288».IsControlledSDESolution`, `Papers.«arxiv-2303.01288».trueMean`,
  `Papers.«arxiv-2303.01288».trueCov`, `Papers.«arxiv-2303.01288».stochRobustCost`,
  `Papers.«arxiv-2303.01288».IsStochFeasible`, `Papers.«arxiv-2303.01288».IsStochOptimal`

## Source correspondence

`arXiv:2303.01288v1`, Section 2 (`Introduction.tex`,
`\label{se:robustMP}`):
* `\label{eq:dyn}`, Problem 1 (`\label{prob1}`): `IsAdmissibleControl`, `IsDetTrajectory`,
  `detCost`, `IsDetFeasible`, `IsDetOptimal`.
* `\label{eq:sde}`, Problem 2 (`\label{pb:sto}`): `IsControlledSDESolution`, `trueMean`, `trueCov`,
  `stochRobustCost`, `IsStochFeasible`, `IsStochOptimal`.

-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset Matrix TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology Matrix Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2303_01288

/-! ### 1. Private Measure, Matrix Norm, Bochner Projection, and Grönwall Helpers -/

private lemma setIntegral_Ioc_coe_nnvolume {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) (t : ℝ≥0) :
    ∫ s in Set.Ioc 0 t, g (s : ℝ) ∂nnvolume = ∫ r in (0 : ℝ)..(t : ℝ), g r := by
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (0 : ℝ) (t : ℝ) = Set.Ioc 0 t := by
    ext s; simp [Set.mem_Ioc]
  rw [intervalIntegral.integral_of_le t.coe_nonneg, ← hpre,
    ← NNReal.isClosedEmbedding_coe.measurableEmbedding.setIntegral_map g (Set.Ioc 0 (t : ℝ)),
    map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_left.mpr fun r (hr : r ∈ Set.Ioc (0 : ℝ) (t : ℝ)) ↦ hr.1.le]

private lemma integrableOn_Icc_iff_integrable_timeMeasure {E : Type*}
    [NormedAddCommGroup E] {g : ℝ → E} (T : ℝ≥0) :
    IntegrableOn g (Set.Icc (0 : ℝ) (T : ℝ)) volume ↔
      Integrable (fun s : ℝ≥0 ↦ g (s : ℝ)) (timeMeasure T) := by
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (0 : ℝ) (T : ℝ) = Set.Ioc 0 T := by
    ext s; simp [Set.mem_Ioc]
  have hmap : (nnvolume.map ((↑) : ℝ≥0 → ℝ)).restrict (Set.Ioc (0 : ℝ) (T : ℝ)) =
      volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ)) := by
    rw [map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr fun r (hr : r ∈ Set.Ioc (0 : ℝ) (T : ℝ)) ↦ hr.1.le]
  rw [IntegrableOn, ← Measure.restrict_congr_set Ioc_ae_eq_Icc, ← hmap, ← IntegrableOn,
    NNReal.isClosedEmbedding_coe.measurableEmbedding.integrableOn_map_iff,
    IntegrableOn, hpre, ← timeMeasure_eq_nnvolume_restrict, Function.comp_def]

private def euclideanCoordCLM {n : ℕ} (i : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp
    (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearEquiv.toContinuousLinearMap

private lemma euclideanCoordCLM_apply {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    euclideanCoordCLM i x = x.ofLp i := rfl

private lemma abs_ofLp_le_norm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |x.ofLp i| ≤ ‖x‖ := by
  have hsq : (x.ofLp i) ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa only [Real.norm_eq_abs, sq_abs] using
      Finset.single_le_sum (f := fun j : Fin n ↦ (x.ofLp j) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq

private lemma integrable_euclidean_iff {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    {n : ℕ} {f : α → EuclideanSpace ℝ (Fin n)} :
    Integrable f μ ↔ ∀ i : Fin n, Integrable (fun x ↦ (f x).ofLp i) μ := by
  constructor
  · intro hf i
    exact (euclideanCoordCLM i).integrable_comp hf
  · intro hf
    have hrew : f = fun x ↦ ∑ i : Fin n, (f x).ofLp i • EuclideanSpace.single i 1 := by
      ext x j
      simp [PiLp.ofLp_single, Pi.single_apply]
    rw [hrew]
    exact integrable_finsetSum Finset.univ fun i _ ↦ (hf i).smul_const _

private lemma ofLp_integral {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    {n : ℕ} {f : α → EuclideanSpace ℝ (Fin n)} (hf : Integrable f μ) (i : Fin n) :
    (∫ x, f x ∂μ).ofLp i = ∫ x, (f x).ofLp i ∂μ := by
  simpa only [euclideanCoordCLM_apply] using ((euclideanCoordCLM i).integral_comp_comm hf).symm

private lemma ofLp_intervalIntegral {n : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin n)} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (i : Fin n) :
    (∫ s in a..b, f s).ofLp i = ∫ s in a..b, (f s).ofLp i := by
  simpa only [euclideanCoordCLM_apply] using
    ((euclideanCoordCLM i).intervalIntegral_comp_comm hf).symm


/-- Elementary uniform-continuity contraction step proving uniqueness `φ ≡ 0` on `[0, tf]` for any
nonnegative continuous function satisfying `φ b ≤ ∫_a^b |L s| * φ s` whenever `φ a = 0` and
`L ∈ L¹([0, tf])`. -/
private lemma eqOn_zero_of_le_integral_mul
    {φ L : ℝ → ℝ} {tf : ℝ} (htf : 0 ≤ tf)
    (hφ_cont : ContinuousOn φ (Set.Icc 0 tf))
    (hφ_nn : ∀ t ∈ Set.Icc 0 tf, 0 ≤ φ t)
    (hL_int : IntegrableOn L (Set.Icc 0 tf) volume)
    (hbound : ∀ a b, a ∈ Set.Icc 0 tf → b ∈ Set.Icc 0 tf → a ≤ b →
      φ a = 0 → φ b ≤ ∫ s in a..b, |L s| * φ s)
    (hφ0 : φ 0 = 0) :
    ∀ t ∈ Set.Icc 0 tf, φ t = 0 := by
  rcases htf.eq_or_lt with rfl | htf_pos
  · intro t ht
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    rwa [ht0]
  · have habsL_int : IntegrableOn (fun s ↦ |L s|) (Set.Icc 0 tf) volume := hL_int.abs
    let Φ (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, |L s|
    have hΦ_cont : ContinuousOn Φ (Set.Icc 0 tf) := by
      have hc := intervalIntegral.continuousOn_primitive_interval (μ := volume)
        (a := 0) (b := tf) (by rwa [uIcc_of_le htf] : IntegrableOn (fun s ↦ |L s|) (uIcc 0 tf))
      rwa [uIcc_of_le htf] at hc
    have hΦ_uc : UniformContinuousOn Φ (Set.Icc 0 tf) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hΦ_cont
    rw [Metric.uniformContinuousOn_iff] at hΦ_uc
    obtain ⟨δ, hδ_pos, hδ⟩ := hΦ_uc (1 / 2) (by norm_num)
    obtain ⟨N, hN⟩ := exists_nat_gt (tf / δ)
    have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hstep_lt : tf / ((N : ℝ) + 1) < δ := by
      rw [div_lt_iff₀ hN_pos]
      have h1 : tf < δ * (N : ℝ) := by
        have := (div_lt_iff₀ hδ_pos).mp hN
        linarith
      linarith [hδ_pos]
    let grid (j : ℕ) : ℝ := (j : ℝ) * tf / ((N : ℝ) + 1)
    have hgrid_mem {j : ℕ} (hj : j ≤ N + 1) : grid j ∈ Set.Icc 0 tf := by
      have hj_le : (j : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hj
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ hN_pos]
      nlinarith
    have hlocal {a b : ℝ} (ha : a ∈ Set.Icc 0 tf) (hb : b ∈ Set.Icc 0 tf)
        (hab : a ≤ b) (hdist : b - a < δ) (ha0 : φ a = 0) :
        ∀ t ∈ Set.Icc a b, φ t = 0 := by
      have hsub : Set.Icc a b ⊆ Set.Icc 0 tf := Set.Icc_subset_Icc ha.1 hb.2
      have hbdd : BddAbove (φ '' Set.Icc a b) :=
        (isCompact_Icc.image_of_continuousOn (hφ_cont.mono hsub)).bddAbove
      let M : ℝ := sSup (φ '' Set.Icc a b)
      have hM_nn : 0 ≤ M :=
        (hφ_nn a (hsub ⟨le_rfl, hab⟩)).trans (le_csSup hbdd ⟨a, ⟨le_rfl, hab⟩, rfl⟩)
      have hint_ab : ∫ s in a..b, |L s| ≤ 1 / 2 := by
        have h0a : IntervalIntegrable (fun s ↦ |L s|) volume 0 a :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le ha.1).mpr
            (habsL_int.mono_set (Set.Icc_subset_Icc_right ha.2))
        have hab_ii : IntervalIntegrable (fun s ↦ |L s|) volume a b :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (habsL_int.mono_set hsub)
        have hdiff : Φ b - Φ a = ∫ s in a..b, |L s| := by
          dsimp only [Φ]
          linarith [intervalIntegral.integral_add_adjacent_intervals h0a hab_ii]
        have hd : dist b a < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hab)]; exact hdist
        have hlt := hδ b hb a ha hd
        rw [Real.dist_eq, hdiff] at hlt
        exact (le_abs_self _).trans hlt.le
      have hM_le : M ≤ (1 / 2) * M := by
        refine csSup_le ⟨φ a, a, ⟨le_rfl, hab⟩, rfl⟩ ?_
        rintro _ ⟨t, ht, rfl⟩
        have ht_mem : t ∈ Set.Icc 0 tf := hsub ht
        have h1 : φ t ≤ ∫ s in a..t, |L s| * φ s := hbound a t ha ht_mem ht.1 ha0
        have hsub_at : Set.Icc a t ⊆ Set.Icc a b := Set.Icc_subset_Icc_right ht.2
        have hL_at : IntervalIntegrable (fun s ↦ |L s|) volume a t :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
            (habsL_int.mono_set (hsub_at.trans hsub))
        have hLφ_at : IntervalIntegrable (fun s ↦ |L s| * φ s) volume a t :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
            ((habsL_int.mono_set (hsub_at.trans hsub)).mul_continuousOn
              (hφ_cont.mono (hsub_at.trans hsub)) isCompact_Icc)
        have h2 : ∫ s in a..t, |L s| * φ s ≤ ∫ s in a..t, |L s| * M :=
          intervalIntegral.integral_mono_on ht.1 hLφ_at (hL_at.mul_const M) fun s hs ↦
            mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨s, hsub_at hs, rfl⟩) (abs_nonneg _)
        have hL_tb : IntervalIntegrable (fun s ↦ |L s|) volume t b :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
            (habsL_int.mono_set ((Set.Icc_subset_Icc_left ht.1).trans hsub))
        have h3 : ∫ s in a..t, |L s| ≤ ∫ s in a..b, |L s| := by
          have hadj := (intervalIntegral.integral_add_adjacent_intervals hL_at hL_tb).symm
          have hnn_tb : 0 ≤ ∫ s in t..b, |L s| :=
            intervalIntegral.integral_nonneg ht.2 fun s _ ↦ abs_nonneg _
          linarith
        calc φ t ≤ ∫ s in a..t, |L s| * M := h1.trans h2
          _ = (∫ s in a..t, |L s|) * M := intervalIntegral.integral_mul_const M _
          _ ≤ (∫ s in a..b, |L s|) * M := mul_le_mul_of_nonneg_right h3 hM_nn
          _ ≤ (1 / 2) * M := mul_le_mul_of_nonneg_right hint_ab hM_nn
      have hM_zero : M = 0 := le_antisymm (by linarith) hM_nn
      intro t ht
      exact le_antisymm ((le_csSup hbdd ⟨t, ht, rfl⟩).trans_eq hM_zero) (hφ_nn t (hsub ht))
    have hind : ∀ j : ℕ, j ≤ N + 1 → ∀ t ∈ Set.Icc 0 (grid j), φ t = 0 := by
      intro j
      induction j with
      | zero =>
        intro _ t ht
        have hg0 : grid 0 = 0 := by simp [grid]
        have ht0 : t = 0 := le_antisymm (ht.2.trans_eq hg0) ht.1
        rwa [ht0]
      | succ j ih =>
        intro hj1 t ht
        have hj : j ≤ N + 1 := Nat.le_of_succ_le hj1
        have hgj_zero : φ (grid j) = 0 :=
          ih hj (grid j) ⟨(hgrid_mem hj).1, le_rfl⟩
        have hstep_le : grid j ≤ grid (j + 1) := by
          dsimp only [grid]
          refine div_le_div_of_nonneg_right ?_ hN_pos.le
          have : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ j
          exact mul_le_mul_of_nonneg_right this htf
        have hstep_diff : grid (j + 1) - grid j < δ := by
          have heq : grid (j + 1) - grid j = tf / ((N : ℝ) + 1) := by
            dsimp only [grid]; push_cast; ring
          rwa [heq]
        by_cases htle : t ≤ grid j
        · exact ih hj t ⟨ht.1, htle⟩
        · push Not at htle
          exact hlocal (hgrid_mem hj) (hgrid_mem hj1) hstep_le hstep_diff hgj_zero t
            ⟨htle.le, ht.2⟩
    have hgrid_end : grid (N + 1) = tf := by
      dsimp only [grid]; push_cast; field_simp
    simpa only [hgrid_end] using hind (N + 1) le_rfl

/-! ### 2. Admissible Open-Loop Controls, Spatial Jacobian, Euclidean Moments, and PSD Bounds -/

/-- Open-loop control admissibility $u \in L^2([0, t_f], \mathcal{U})$: nonnegativity of the
horizon `tf`, square-integrability of `u` on `[0, tf]`, and almost-everywhere membership
`u t ∈ U` on `[0, tf]`. -/
def IsAdmissibleControl {k : ℕ} (U : Set (EuclideanSpace ℝ (Fin k))) (tf : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin k)) : Prop :=
  0 ≤ tf ∧ MemLp u 2 (volume.restrict (Set.Icc 0 tf)) ∧
    ∀ᵐ t ∂volume.restrict (Set.Icc 0 tf), u t ∈ U

/-- Definitional unfolding of `IsAdmissibleControl`. -/
theorem isAdmissibleControl_def {k : ℕ} (U : Set (EuclideanSpace ℝ (Fin k))) (tf : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin k)) :
    IsAdmissibleControl U tf u =
      (0 ≤ tf ∧ MemLp u 2 (volume.restrict (Set.Icc 0 tf)) ∧
        ∀ᵐ t ∂volume.restrict (Set.Icc 0 tf), u t ∈ U) := rfl

/-- Characterization of `IsAdmissibleControl`. -/
@[simp, grind =]
theorem isAdmissibleControl_iff {k : ℕ} {U : Set (EuclideanSpace ℝ (Fin k))} {tf : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin k)} :
    IsAdmissibleControl U tf u ↔
      0 ≤ tf ∧ MemLp u 2 (volume.restrict (Set.Icc 0 tf)) ∧
        ∀ᵐ t ∂volume.restrict (Set.Icc 0 tf), u t ∈ U := Iff.rfl

/-- Horizon nonnegativity projection of `IsAdmissibleControl`. -/
theorem IsAdmissibleControl.tf_nonneg {k : ℕ} {U : Set (EuclideanSpace ℝ (Fin k))} {tf : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin k)} (hu : IsAdmissibleControl U tf u) : 0 ≤ tf := hu.1

/-- `L²([0, tf])` membership projection of `IsAdmissibleControl`. -/
theorem IsAdmissibleControl.memLp {k : ℕ} {U : Set (EuclideanSpace ℝ (Fin k))} {tf : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin k)} (hu : IsAdmissibleControl U tf u) :
    MemLp u 2 (volume.restrict (Set.Icc 0 tf)) := hu.2.1

/-- Almost-everywhere control-constraint projection of `IsAdmissibleControl`. -/
theorem IsAdmissibleControl.ae_mem {k : ℕ} {U : Set (EuclideanSpace ℝ (Fin k))} {tf : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin k)} (hu : IsAdmissibleControl U tf u) :
    ∀ᵐ t ∂volume.restrict (Set.Icc 0 tf), u t ∈ U := hu.2.2

/-- Every admissible control in $L^2([0, t_f], \mathcal{U})$ is Bochner integrable on `[0, tf]`. -/
theorem IsAdmissibleControl.integrableOn {k : ℕ} {U : Set (EuclideanSpace ℝ (Fin k))} {tf : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin k)} (hu : IsAdmissibleControl U tf u) :
    IntegrableOn u (Set.Icc 0 tf) volume :=
  hu.memLp.integrable one_le_two

/-- Every constant control taking values in `U` is admissible on `[0, tf]` for `0 ≤ tf`. -/
theorem isAdmissibleControl_const {k : ℕ} {U : Set (EuclideanSpace ℝ (Fin k))} {tf : ℝ}
    {u₀ : EuclideanSpace ℝ (Fin k)} (htf : 0 ≤ tf) (hu₀ : u₀ ∈ U) :
    IsAdmissibleControl U tf (fun _ ↦ u₀) :=
  ⟨htf, memLp_const u₀, .of_forall fun _ ↦ hu₀⟩

/-- Spatial Jacobian matrix $D_x f(x, u) \in \mathbb{R}^{n \times n}$ of a controlled vector field
`f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)` with respect
to the state variable `x` in the standard orthonormal basis of `EuclideanSpace ℝ (Fin n)`. -/
def spatialJacobian {n k : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin k)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (fderiv ℝ (fun y ↦ f y u) x (EuclideanSpace.single j 1)).ofLp i

/-- Definitional unfolding of `spatialJacobian`. -/
theorem spatialJacobian_def {n k : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin k)) :
    spatialJacobian f x u =
      Matrix.of fun i j ↦ (fderiv ℝ (fun y ↦ f y u) x (EuclideanSpace.single j 1)).ofLp i := rfl

/-- Entry `(i, j)` of `spatialJacobian f x u`. -/
@[simp, grind =]
theorem spatialJacobian_apply {n k : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin k)) (i j : Fin n) :
    spatialJacobian f x u i j =
      (fderiv ℝ (fun y ↦ f y u) x (EuclideanSpace.single j 1)).ofLp i := rfl

/-- Under `Matrix.toEuclideanCLM`, `spatialJacobian f x u` represents the spatial Fréchet
derivative `fderiv ℝ (fun y ↦ f y u) x`. -/
@[simp, grind =]
theorem toEuclideanCLM_spatialJacobian {n k : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin k)) :
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (spatialJacobian f x u) =
      fderiv ℝ (fun y ↦ f y u) x := by
  ext v i
  have hv : v = ∑ j : Fin n, v.ofLp j • EuclideanSpace.single j 1 := by
    ext j; simp [WithLp.ofLp_sum, WithLp.ofLp_smul, PiLp.ofLp_single, Pi.single_apply]
  conv_rhs => rw [hv]
  rw [map_sum]
  simp only [map_smul, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, spatialJacobian_apply]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Action of `spatialJacobian f x u` on coordinate vectors matches `fderiv ℝ (fun y ↦ f y u) x`. -/
@[simp, grind =]
theorem spatialJacobian_mulVec_ofLp {n k : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (x v : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin k)) :
    spatialJacobian f x u *ᵥ v.ofLp = (fderiv ℝ (fun y ↦ f y u) x v).ofLp := by
  rw [← Matrix.ofLp_toEuclideanCLM, toEuclideanCLM_spatialJacobian]

/-- Euclidean `L2Operator` norm of `spatialJacobian f x u` equals the operator norm of the spatial
Fréchet derivative `fderiv ℝ (fun y ↦ f y u) x`. -/
@[simp, grind =]
theorem norm_spatialJacobian {n k : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin k)) :
    ‖spatialJacobian f x u‖ = ‖fderiv ℝ (fun y ↦ f y u) x‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM, toEuclideanCLM_spatialJacobian]

/-- Spatial Jacobian of an affine-linear state vector field $f(x, u) = A(u) x + b(u)$ is $A(u)$. -/
theorem spatialJacobian_affine {n k : ℕ}
    (A : EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin k)) :
    spatialJacobian (fun y v ↦ WithLp.toLp 2 (A v *ᵥ y.ofLp) + b v) x u = A u := by
  have hfn : (fun y : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (A u *ᵥ y.ofLp) + b u) =
      fun y ↦ Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (A u) y + b u := rfl
  have hfderiv : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦
      WithLp.toLp 2 (A u *ᵥ y.ofLp) + b u) x =
      Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (A u) := by
    rw [hfn]
    simpa only [add_zero] using
      (((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (A u)).hasFDerivAt).add_const (b u)).fderiv
  apply (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).injective
  change Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
      (spatialJacobian (fun y v ↦ WithLp.toLp 2 (A v *ᵥ y.ofLp) + b v) x u) =
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (A u)
  rw [toEuclideanCLM_spatialJacobian, hfderiv]

/-- Mean vector $\mathbb{E}_P[X] \in \mathbb{R}^n$ of a random vector
`X : Ω → EuclideanSpace ℝ (Fin n)` with respect to `P : Measure Ω`. -/
def meanVec {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) (X : Ω → EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ ∫ ω, (X ω).ofLp i ∂P

/-- Definitional unfolding of `meanVec`. -/
theorem meanVec_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) (X : Ω → EuclideanSpace ℝ (Fin n)) :
    meanVec P X = WithLp.toLp 2 fun i ↦ ∫ ω, (X ω).ofLp i ∂P := rfl

/-- Coordinate `i` of `meanVec P X`. -/
@[simp, grind =]
theorem ofLp_meanVec {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) (X : Ω → EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (meanVec P X).ofLp i = ∫ ω, (X ω).ofLp i ∂P := rfl

/-- For Bochner-integrable `X`, `meanVec P X` coincides with the Bochner integral
`∫ ω, X ω ∂P`. -/
theorem meanVec_eq_integral {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ (Fin n)} (hX : Integrable X P) :
    meanVec P X = ∫ ω, X ω ∂P := by
  ext i
  rw [ofLp_meanVec, ofLp_integral hX]

/-- Almost-everywhere congruence for `meanVec`. -/
theorem meanVec_congr_ae {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} {X₁ X₂ : Ω → EuclideanSpace ℝ (Fin n)} (h : X₁ =ᵐ[P] X₂) :
    meanVec P X₁ = meanVec P X₂ := by
  ext i
  exact integral_congr_ae (h.mono fun _ hω ↦ congrArg (fun x ↦ x.ofLp i) hω)

/-- On a probability space, the mean of a constant vector `x₀` is `x₀`. -/
@[simp]
theorem meanVec_const {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (x₀ : EuclideanSpace ℝ (Fin n)) :
    meanVec P (fun _ ↦ x₀) = x₀ := by
  ext i; simp [ofLp_meanVec]

/-- Centered covariance matrix
$\mathrm{Cov}_P(X) = \mathbb{E}_P[(X - \mathbb{E}_P[X])(X - \mathbb{E}_P[X])^\top]$ of a random
vector `X : Ω → EuclideanSpace ℝ (Fin n)`. -/
def covMat {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) (X : Ω → EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  ProbabilityTheory.vecCrossMoment P (fun ω ↦ X ω - meanVec P X)
    (fun ω ↦ X ω - meanVec P X)

/-- Definitional unfolding of `covMat`. -/
theorem covMat_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) (X : Ω → EuclideanSpace ℝ (Fin n)) :
    covMat P X = ProbabilityTheory.vecCrossMoment P (fun ω ↦ X ω - meanVec P X)
      (fun ω ↦ X ω - meanVec P X) := rfl

/-- Entry `(i, j)` of `covMat P X`. -/
@[simp, grind =]
theorem covMat_apply {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) (X : Ω → EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    covMat P X i j =
      ∫ ω, (X ω - meanVec P X).ofLp i * (X ω - meanVec P X).ofLp j ∂P := rfl

/-- Almost-everywhere congruence for `covMat`. -/
theorem covMat_congr_ae {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} {X₁ X₂ : Ω → EuclideanSpace ℝ (Fin n)} (h : X₁ =ᵐ[P] X₂) :
    covMat P X₁ = covMat P X₂ := by
  have hm := meanVec_congr_ae h
  exact ProbabilityTheory.vecCrossMoment_congr_ae
    (h.mono fun _ hω ↦ by dsimp only; rw [hω, hm])
    (h.mono fun _ hω ↦ by dsimp only; rw [hω, hm])

/-- Symmetry of the centered covariance matrix `covMat P X`. -/
theorem isSymm_covMat {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) (X : Ω → EuclideanSpace ℝ (Fin n)) :
    (covMat P X).IsSymm :=
  ProbabilityTheory.isSymm_vecCrossMoment_self P _

/-- Centered square-integrability `X - meanVec P X ∈ L²(P)` for `X ∈ L²(P)` on a finite measure
space. -/
theorem memLp_sub_meanVec {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → EuclideanSpace ℝ (Fin n)} (hX : MemLp X 2 P) :
    MemLp (fun ω ↦ X ω - meanVec P X) 2 P :=
  hX.sub (memLp_const (meanVec P X))

/-- Positive semidefiniteness of `covMat P X` ($\mathrm{Cov}_P(X) \in \mathrm{Sym}_+(\mathbb{R}^n)$)
for `X ∈ L²(P)` on a probability space. -/
theorem posSemidef_covMat {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ (Fin n)}
    (hX : MemLp X 2 P) :
    (covMat P X).PosSemidef :=
  ProbabilityTheory.posSemidef_vecCrossMoment_self (memLp_sub_meanVec hX)

/-- Trace-variance identity
$\mathrm{tr}(\mathrm{Cov}_P(X)) = \mathbb{E}_P[\|X - \mathbb{E}_P[X]\|^2]$
for `X ∈ L²(P)` on a probability space. -/
theorem trace_covMat_eq_integral_norm_sub_sq {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ (Fin n)}
    (hX : MemLp X 2 P) :
    (covMat P X).trace = ∫ ω, ‖X ω - meanVec P X‖ ^ 2 ∂P :=
  ProbabilityTheory.trace_vecCrossMoment_self (memLp_sub_meanVec hX)

/-- Deterministic random vectors have identically zero covariance matrix. -/
@[simp]
theorem covMat_const {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (x₀ : EuclideanSpace ℝ (Fin n)) :
    covMat P (fun _ ↦ x₀) = 0 := by
  ext i j; simp [covMat_apply]

/-- Centered covariance expressed as raw second moment minus outer product of the mean:
$\mathrm{Cov}_P(X) = \mathbb{E}_P[X X^\top] - \mathbb{E}_P[X]\mathbb{E}_P[X]^\top$. -/
theorem covMat_eq_vecCrossMoment_sub {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ (Fin n)}
    (hX : MemLp X 2 P) :
    covMat P X =
      ProbabilityTheory.vecCrossMoment P X X -
        Matrix.vecMulVec (meanVec P X).ofLp (meanVec P X).ofLp := by
  have hXc := ProbabilityTheory.memLp_two_euclidean_iff.mp hX
  ext i j
  have hXi : Integrable (fun ω ↦ (X ω).ofLp i) P := (hXc i).integrable one_le_two
  have hXj : Integrable (fun ω ↦ (X ω).ofLp j) P := (hXc j).integrable one_le_two
  have hXij : Integrable (fun ω ↦ (X ω).ofLp i * (X ω).ofLp j) P :=
    (hXc i).integrable_mul (hXc j)
  let mi : ℝ := (meanVec P X).ofLp i
  let mj : ℝ := (meanVec P X).ofLp j
  have hrew : (fun ω ↦ (X ω - meanVec P X).ofLp i * (X ω - meanVec P X).ofLp j) =
      fun ω ↦ ((X ω).ofLp i * (X ω).ofLp j - mi * (X ω).ofLp j - mj * (X ω).ofLp i) + mi * mj := by
    ext ω; simp only [WithLp.ofLp_sub, Pi.sub_apply, mi, mj]; ring
  have h1 : Integrable (fun ω ↦ (X ω).ofLp i * (X ω).ofLp j - mi * (X ω).ofLp j) P :=
    hXij.sub (hXj.const_mul mi)
  have h2 : Integrable
      (fun ω ↦ (X ω).ofLp i * (X ω).ofLp j - mi * (X ω).ofLp j - mj * (X ω).ofLp i) P :=
    h1.sub (hXi.const_mul mj)
  rw [covMat_apply, hrew, integral_add h2 (integrable_const _),
    integral_sub h1 (hXi.const_mul mj), integral_sub hXij (hXj.const_mul mi),
    integral_const_mul, integral_const_mul, integral_const, smul_eq_mul]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_mul, Matrix.sub_apply,
    ProbabilityTheory.vecCrossMoment_apply, Matrix.vecMulVec_apply, ofLp_meanVec, mi, mj]
  ring

/-- Parallel-axis / raw second-moment decomposition
$\mathbb{E}_P[X X^\top] = \mathrm{Cov}_P(X) + \mathbb{E}_P[X]\mathbb{E}_P[X]^\top$. -/
theorem vecCrossMoment_self_eq_covMat_add {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ (Fin n)}
    (hX : MemLp X 2 P) :
    ProbabilityTheory.vecCrossMoment P X X =
      covMat P X + Matrix.vecMulVec (meanVec P X).ofLp (meanVec P X).ofLp := by
  rw [covMat_eq_vecCrossMoment_sub hX, sub_add_cancel]

/-- Expectation of a quadratic form $X^\top Q X$ in terms of `meanVec` and `covMat`:
$\mathbb{E}_P[X^\top Q X] =
\mathbb{E}_P[X]^\top Q\,\mathbb{E}_P[X] + \mathrm{tr}(Q\,\mathrm{Cov}_P(X))$. -/
theorem integral_dotProduct_mulVec_eq_meanVec_add_trace_covMat
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    (Q : Matrix (Fin n) (Fin n) ℝ) {X : Ω → EuclideanSpace ℝ (Fin n)} (hX : MemLp X 2 P) :
    ∫ ω, (X ω).ofLp ⬝ᵥ (Q *ᵥ (X ω).ofLp) ∂P =
      (meanVec P X).ofLp ⬝ᵥ (Q *ᵥ (meanVec P X).ofLp) + (Q * covMat P X).trace := by
  have htr : (Q * Matrix.vecMulVec (meanVec P X).ofLp (meanVec P X).ofLp).trace =
      (meanVec P X).ofLp ⬝ᵥ (Q *ᵥ (meanVec P X).ofLp) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
      dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [ProbabilityTheory.integral_dotProduct_mulVec_eq_trace_vecCrossMoment Q hX,
    vecCrossMoment_self_eq_covMat_add hX, Matrix.mul_add, Matrix.trace_add, htr, add_comm]

/-- Spectral-norm identity for real symmetric (`IsHermitian`) matrices under
`Matrix.Norms.L2Operator`: `‖P‖` equals the sup-norm `‖hP.eigenvalues‖` of its eigenvalues. -/
theorem l2_opNorm_eq_norm_eigenvalues {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.IsHermitian) :
    ‖P‖ = ‖hP.eigenvalues‖ := by
  let U : Matrix (Fin n) (Fin n) ℝ := hP.eigenvectorUnitary
  have h1_le : ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by norm_num
  have hU_sq : ‖U‖ * ‖U‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self U]
    have hunit : Uᴴ * U = 1 := by
      simpa only [U, Matrix.star_eq_conjTranspose] using
        Unitary.coe_star_mul_self hP.eigenvectorUnitary
    rwa [hunit]
  have hU_le : ‖U‖ ≤ 1 := by
    by_contra! hgt
    have : 1 < ‖U‖ * ‖U‖ := by nlinarith
    linarith
  have hUt_le : ‖Uᴴ‖ ≤ 1 := by rwa [Matrix.l2_opNorm_conjTranspose]
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal hP.eigenvalues
  have hD_norm : ‖D‖ = ‖hP.eigenvalues‖ := Matrix.l2_opNorm_diagonal hP.eigenvalues
  have hspec : P = U * D * Uᴴ := by
    simpa only [U, D, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      RCLike.ofReal_real_eq_id, Function.id_comp] using hP.spectral_theorem
  have hinv : D = Uᴴ * P * U := by
    have h1 := hP.conjStarAlgAut_star_eigenvectorUnitary.symm
    simpa only [U, D, Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose,
      RCLike.ofReal_real_eq_id, Function.id_comp] using h1
  rw [← hD_norm]
  refine le_antisymm ?_ ?_
  · calc ‖P‖ = ‖U * D * Uᴴ‖ := by rw [hspec]
      _ ≤ ‖U * D‖ * ‖Uᴴ‖ := Matrix.l2_opNorm_mul (U * D) Uᴴ
      _ ≤ (‖U‖ * ‖D‖) * ‖Uᴴ‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul U D) (norm_nonneg _)
      _ ≤ (1 * ‖D‖) * 1 := by
          exact mul_le_mul (mul_le_mul_of_nonneg_right hU_le (norm_nonneg D)) hUt_le
            (norm_nonneg _) (by positivity)
      _ = ‖D‖ := by ring
  · calc ‖D‖ = ‖Uᴴ * P * U‖ := by rw [hinv]
      _ ≤ ‖Uᴴ * P‖ * ‖U‖ := Matrix.l2_opNorm_mul (Uᴴ * P) U
      _ ≤ (‖Uᴴ‖ * ‖P‖) * ‖U‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul Uᴴ P) (norm_nonneg _)
      _ ≤ (1 * ‖P‖) * 1 := by
          exact mul_le_mul (mul_le_mul_of_nonneg_right hUt_le (norm_nonneg P)) hU_le
            (norm_nonneg _) (by positivity)
      _ = ‖P‖ := by ring

/-- For any positive-semidefinite matrix $P \in \mathrm{Sym}_+(\mathbb{R}^n)$, the spectral
(`L2Operator`) norm is bounded above by the trace: $\|P\| \le \mathrm{tr}(P)$. -/
theorem l2_opNorm_le_trace_of_posSemidef {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) :
    ‖P‖ ≤ P.trace := by
  have htr : P.trace = ∑ i : Fin n, hP.isHermitian.eigenvalues i := by
    simpa using hP.isHermitian.trace_eq_sum_eigenvalues
  have htr_nn : 0 ≤ P.trace := by
    rw [htr]; exact Finset.sum_nonneg fun i _ ↦ hP.eigenvalues_nonneg i
  rw [l2_opNorm_eq_norm_eigenvalues hP.isHermitian]
  refine (pi_norm_le_iff_of_nonneg htr_nn).mpr fun i ↦ ?_
  rw [Real.norm_of_nonneg (hP.eigenvalues_nonneg i), htr]
  exact Finset.single_le_sum (fun j _ ↦ hP.eigenvalues_nonneg j) (Finset.mem_univ i)

/-- For any positive-semidefinite matrix $P \in \mathrm{Sym}_+(\mathbb{R}^n)$, the trace is bounded
above by $n$ times the spectral (`L2Operator`) norm: $\mathrm{tr}(P) \le n\,\|P\|$. -/
theorem trace_le_card_mul_l2_opNorm_of_posSemidef {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) :
    P.trace ≤ (n : ℝ) * ‖P‖ := by
  have htr : P.trace = ∑ i : Fin n, hP.isHermitian.eigenvalues i := by
    simpa using hP.isHermitian.trace_eq_sum_eigenvalues
  rw [htr, l2_opNorm_eq_norm_eigenvalues hP.isHermitian]
  calc ∑ i : Fin n, hP.isHermitian.eigenvalues i
      ≤ ∑ _i : Fin n, ‖hP.isHermitian.eigenvalues‖ :=
        Finset.sum_le_sum fun i _ ↦
          (Real.le_norm_self _).trans (norm_le_pi_norm hP.isHermitian.eigenvalues i)
    _ = (n : ℝ) * ‖hP.isHermitian.eigenvalues‖ := by simp

/-- Sharpness witness for the dimensional factor in `trace_le_card_mul_l2_opNorm_of_posSemidef`:
for the $2 \times 2$ identity matrix $I_2 \in \mathrm{Sym}_+(\mathbb{R}^2)$,
$\mathrm{tr}(I_2) = 2 > 1 = \|I_2\|$. -/
theorem not_trace_le_l2_opNorm_one_fin_two :
    Matrix.PosSemidef (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      ((1 : Matrix (Fin 2) (Fin 2) ℝ).trace = 2) ∧
      ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 ∧
      ¬ ((1 : Matrix (Fin 2) (Fin 2) ℝ).trace ≤ ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖) := by
  have htr : (1 : Matrix (Fin 2) (Fin 2) ℝ).trace = 2 := by
    simp [Matrix.trace]
  have hnrm : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by norm_num) ?_
    exact (Real.le_norm_self 1).trans (norm_le_pi_norm (fun _ : Fin 2 ↦ (1 : ℝ)) 0)
  exact ⟨Matrix.PosSemidef.one, htr, hnrm, by linarith⟩

/-! ### 3. Deterministic Motion Planning -/

/-- Carathéodory ODE trajectory predicate for $\dot{x}(t) = f(x(t), u(t))$ a.e. on $[0, t_f]$ with
initial state $x(0) = x_0$: `x` is continuous on `[0, tf]`, `s ↦ f (x s) (u s)` is Bochner
integrable on `[0, tf]`, and $x(t) = x_0 + \int_0^t f(x(s), u(s))\,ds$ for all $t \in [0, t_f]$. -/
def IsDetTrajectory {n k : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (u : ℝ → EuclideanSpace ℝ (Fin k)) (tf : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (x : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ContinuousOn x (Set.Icc 0 tf) ∧
    IntegrableOn (fun s ↦ f (x s) (u s)) (Set.Icc 0 tf) volume ∧
    ∀ t ∈ Set.Icc 0 tf, x t = x₀ + ∫ s in (0 : ℝ)..t, f (x s) (u s)

/-- Definitional unfolding of `IsDetTrajectory`. -/
theorem isDetTrajectory_def {n k : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (u : ℝ → EuclideanSpace ℝ (Fin k)) (tf : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (x : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsDetTrajectory f u tf x₀ x =
      (ContinuousOn x (Set.Icc 0 tf) ∧
        IntegrableOn (fun s ↦ f (x s) (u s)) (Set.Icc 0 tf) volume ∧
        ∀ t ∈ Set.Icc 0 tf, x t = x₀ + ∫ s in (0 : ℝ)..t, f (x s) (u s)) := rfl

/-- Characterization of `IsDetTrajectory`. -/
@[simp, grind =]
theorem isDetTrajectory_iff {n k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {tf : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsDetTrajectory f u tf x₀ x ↔
      ContinuousOn x (Set.Icc 0 tf) ∧
        IntegrableOn (fun s ↦ f (x s) (u s)) (Set.Icc 0 tf) volume ∧
        ∀ t ∈ Set.Icc 0 tf, x t = x₀ + ∫ s in (0 : ℝ)..t, f (x s) (u s) := Iff.rfl

/-- Continuity of `x` on `[0, tf]` from `IsDetTrajectory`. -/
theorem IsDetTrajectory.continuousOn {n k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {tf : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : IsDetTrajectory f u tf x₀ x) :
    ContinuousOn x (Set.Icc 0 tf) := hx.1

/-- Integrability of `s ↦ f (x s) (u s)` on `[0, tf]` from `IsDetTrajectory`. -/
theorem IsDetTrajectory.integrableOn {n k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {tf : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : IsDetTrajectory f u tf x₀ x) :
    IntegrableOn (fun s ↦ f (x s) (u s)) (Set.Icc 0 tf) volume := hx.2.1

/-- Integral representation $x(t) = x_0 + \int_0^t f(x(s), u(s))\,ds$ for $t \in [0, t_f]$. -/
theorem IsDetTrajectory.eq_add_integral {n k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {tf : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : IsDetTrajectory f u tf x₀ x) {t : ℝ} (ht : t ∈ Set.Icc 0 tf) :
    x t = x₀ + ∫ s in (0 : ℝ)..t, f (x s) (u s) := hx.2.2 t ht

/-- Initial-condition evaluation `x 0 = x₀` for `0 ≤ tf`. -/
theorem IsDetTrajectory.init {n k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {tf : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : IsDetTrajectory f u tf x₀ x) (htf : 0 ≤ tf) :
    x 0 = x₀ := by
  simpa using hx.eq_add_integral ⟨le_rfl, htf⟩

/-- Increment formula $x(b) - x(a) = \int_a^b f(x(s), u(s))\,ds$ on subintervals of `[0, tf]`. -/
theorem IsDetTrajectory.sub_eq {n k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {tf : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : IsDetTrajectory f u tf x₀ x) {a b : ℝ}
    (ha : a ∈ Set.Icc 0 tf) (hb : b ∈ Set.Icc 0 tf) (hab : a ≤ b) :
    x b - x a = ∫ s in a..b, f (x s) (u s) := by
  have h0a : IntervalIntegrable (fun s ↦ f (x s) (u s)) volume 0 a :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ha.1).mpr
      (hx.integrableOn.mono_set (Set.Icc_subset_Icc_right ha.2))
  have hab_ii : IntervalIntegrable (fun s ↦ f (x s) (u s)) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (hx.integrableOn.mono_set (Set.Icc_subset_Icc ha.1 hb.2))
  rw [hx.eq_add_integral ha, hx.eq_add_integral hb, add_sub_add_left_eq_sub,
    ← intervalIntegral.integral_add_adjacent_intervals h0a hab_ii, add_sub_cancel_left]

/-- Any continuous trajectory on `[0, tf]` (`0 ≤ tf`) starting at `x₀` that is differentiable on
`(0, tf)` with integrable derivative `f (x t) (u t)` satisfies `IsDetTrajectory`. -/
theorem isDetTrajectory_of_hasDerivAt {n k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {tf : ℝ} (_htf : 0 ≤ tf)
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx_cont : ContinuousOn x (Set.Icc 0 tf)) (hx_init : x 0 = x₀)
    (hf_int : IntegrableOn (fun s ↦ f (x s) (u s)) (Set.Icc 0 tf) volume)
    (hderiv : ∀ t ∈ Set.Ioo 0 tf, HasDerivAt x (f (x t) (u t)) t) :
    IsDetTrajectory f u tf x₀ x := by
  refine ⟨hx_cont, hf_int, fun t ht ↦ ?_⟩
  have hsub : Set.Icc 0 t ⊆ Set.Icc 0 tf := Set.Icc_subset_Icc_right ht.2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (hx_cont.mono hsub) (fun s hs ↦ hderiv s ⟨hs.1, hs.2.trans_le ht.2⟩)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hf_int.mono_set hsub))
  rw [hftc, hx_init, add_sub_cancel]

/-- Carathéodory uniqueness for `IsDetTrajectory` under an integrable time-dependent Lipschitz
modulus `L ∈ L¹([0, tf])`. -/
theorem IsDetTrajectory.eqOn_of_ae_lipschitz {n k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {tf : ℝ} (htf : 0 ≤ tf)
    {x₀ : EuclideanSpace ℝ (Fin n)} {x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx₁ : IsDetTrajectory f u tf x₀ x₁) (hx₂ : IsDetTrajectory f u tf x₀ x₂)
    {L : ℝ → ℝ} (hL_int : IntegrableOn L (Set.Icc 0 tf) volume)
    (hlip : ∀ᵐ s ∂volume.restrict (Set.Icc 0 tf),
      ‖f (x₁ s) (u s) - f (x₂ s) (u s)‖ ≤ L s * ‖x₁ s - x₂ s‖) :
    Set.EqOn x₁ x₂ (Set.Icc 0 tf) := by
  let φ (t : ℝ) : ℝ := ‖x₁ t - x₂ t‖
  have hφ_cont : ContinuousOn φ (Set.Icc 0 tf) := (hx₁.continuousOn.sub hx₂.continuousOn).norm
  have hzero := eqOn_zero_of_le_integral_mul htf hφ_cont (fun _ _ ↦ norm_nonneg _) hL_int
    (fun a b ha hb hab ha0 ↦ by
      have hsub : Set.Icc a b ⊆ Set.Icc 0 tf := Set.Icc_subset_Icc ha.1 hb.2
      have hdiff_eq : x₁ b - x₂ b - (x₁ a - x₂ a) =
          ∫ s in a..b, (f (x₁ s) (u s) - f (x₂ s) (u s)) := by
        have h1 := hx₁.sub_eq ha hb hab
        have h2 := hx₂.sub_eq ha hb hab
        have hi1 : IntervalIntegrable (fun s ↦ f (x₁ s) (u s)) volume a b :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (hx₁.integrableOn.mono_set hsub)
        have hi2 : IntervalIntegrable (fun s ↦ f (x₂ s) (u s)) volume a b :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (hx₂.integrableOn.mono_set hsub)
        rw [intervalIntegral.integral_sub hi1 hi2, ← h1, ← h2]
        abel
      have hi_diff : IntervalIntegrable (fun s ↦ f (x₁ s) (u s) - f (x₂ s) (u s)) volume a b :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
          ((hx₁.integrableOn.sub hx₂.integrableOn).mono_set hsub)
      have hLφ_int : IntervalIntegrable (fun s ↦ |L s| * φ s) volume a b := by
        have hLabs : IntegrableOn (fun s ↦ |L s|) (Set.Icc a b) volume :=
          (hL_int.mono_set hsub).abs
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
          (hLabs.mul_continuousOn (hφ_cont.mono hsub) isCompact_Icc)
      have hae_le : ∀ᵐ s ∂volume.restrict (Set.Icc a b),
          ‖f (x₁ s) (u s) - f (x₂ s) (u s)‖ ≤ |L s| * φ s := by
        filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) hlip] with s hs
        exact hs.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
      have hsub0 : x₁ b - x₂ b = ∫ s in a..b, (f (x₁ s) (u s) - f (x₂ s) (u s)) := by
        have ha0' : x₁ a - x₂ a = 0 := norm_eq_zero.mp ha0
        rw [ha0', sub_zero] at hdiff_eq
        exact hdiff_eq
      calc φ b = ‖∫ s in a..b, (f (x₁ s) (u s) - f (x₂ s) (u s))‖ := by
            simp only [φ, hsub0]
        _ ≤ ∫ s in a..b, ‖f (x₁ s) (u s) - f (x₂ s) (u s)‖ :=
            intervalIntegral.norm_integral_le_integral_norm hab
        _ ≤ ∫ s in a..b, |L s| * φ s :=
            intervalIntegral.integral_mono_ae_restrict hab hi_diff.norm hLφ_int hae_le)
    (by simp [φ, hx₁.init htf, hx₂.init htf])
  intro t ht
  exact sub_eq_zero.mp (norm_eq_zero.mp (hzero t ht))

/-- Deterministic Bolza optimal-control cost functional
$C(u) = \psi(x(t_f)) + \int_0^{t_f} L(x(t), u(t))\,dt$. -/
def detCost {n k : ℕ} (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ) (tf : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (u : ℝ → EuclideanSpace ℝ (Fin k)) : ℝ :=
  ψ (x tf) + ∫ t in (0 : ℝ)..tf, L (x t) (u t)

/-- Definitional unfolding of `detCost`. -/
theorem detCost_def {n k : ℕ} (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ) (tf : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (u : ℝ → EuclideanSpace ℝ (Fin k)) :
    detCost ψ L tf x u = ψ (x tf) + ∫ t in (0 : ℝ)..tf, L (x t) (u t) := rfl

/-- Characterization of `detCost`. -/
@[simp, grind =]
theorem detCost_apply {n k : ℕ} (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ) (tf : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (u : ℝ → EuclideanSpace ℝ (Fin k)) :
    detCost ψ L tf x u = ψ (x tf) + ∫ t in (0 : ℝ)..tf, L (x t) (u t) := rfl

/-- Feasibility predicate for the deterministic motion planning problem: `u` is admissible in
$L^2([0, t_f], \mathcal{U})$, `x` solves the deterministic dynamics from `x₀`, `x tf ∈ S`, and the
running cost $t \mapsto L(x(t), u(t))$ is integrable on `[0, tf]`. -/
def IsDetFeasible {n k : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin k))) (S : Set (EuclideanSpace ℝ (Fin n))) (tf : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n))
    (u : ℝ → EuclideanSpace ℝ (Fin k)) (x : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  IsAdmissibleControl U tf u ∧ IsDetTrajectory f u tf x₀ x ∧ x tf ∈ S ∧
    IntervalIntegrable (fun t ↦ L (x t) (u t)) volume 0 tf

/-- Definitional unfolding of `IsDetFeasible`. -/
theorem isDetFeasible_def {n k : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin k))) (S : Set (EuclideanSpace ℝ (Fin n))) (tf : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n))
    (u : ℝ → EuclideanSpace ℝ (Fin k)) (x : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsDetFeasible f L U S tf x₀ u x =
      (IsAdmissibleControl U tf u ∧ IsDetTrajectory f u tf x₀ x ∧ x tf ∈ S ∧
        IntervalIntegrable (fun t ↦ L (x t) (u t)) volume 0 tf) := rfl

/-- Characterization of `IsDetFeasible`. -/
@[simp, grind =]
theorem isDetFeasible_iff {n k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin k))} {S : Set (EuclideanSpace ℝ (Fin n))} {tf : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {x : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsDetFeasible f L U S tf x₀ u x ↔
      IsAdmissibleControl U tf u ∧ IsDetTrajectory f u tf x₀ x ∧ x tf ∈ S ∧
        IntervalIntegrable (fun t ↦ L (x t) (u t)) volume 0 tf := Iff.rfl

/-- Optimality predicate for the deterministic motion planning problem: `(u, x)` is
`IsDetFeasible` and minimizes `detCost ψ L tf x u` among all feasible pairs `(u', x')`. -/
def IsDetOptimal {n k : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin k))) (S : Set (EuclideanSpace ℝ (Fin n))) (tf : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n))
    (u : ℝ → EuclideanSpace ℝ (Fin k)) (x : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  IsDetFeasible f L U S tf x₀ u x ∧
    ∀ u' x', IsDetFeasible f L U S tf x₀ u' x' → detCost ψ L tf x u ≤ detCost ψ L tf x' u'

/-- Definitional unfolding of `IsDetOptimal`. -/
theorem isDetOptimal_def {n k : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin k))) (S : Set (EuclideanSpace ℝ (Fin n))) (tf : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n))
    (u : ℝ → EuclideanSpace ℝ (Fin k)) (x : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsDetOptimal f ψ L U S tf x₀ u x =
      (IsDetFeasible f L U S tf x₀ u x ∧
        ∀ u' x', IsDetFeasible f L U S tf x₀ u' x' →
          detCost ψ L tf x u ≤ detCost ψ L tf x' u') := rfl

/-- Characterization of `IsDetOptimal`. -/
@[simp, grind =]
theorem isDetOptimal_iff {n k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin k))} {S : Set (EuclideanSpace ℝ (Fin n))} {tf : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {x : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsDetOptimal f ψ L U S tf x₀ u x ↔
      IsDetFeasible f L U S tf x₀ u x ∧
        ∀ u' x', IsDetFeasible f L U S tf x₀ u' x' →
          detCost ψ L tf x u ≤ detCost ψ L tf x' u' := Iff.rfl

/-! ### 4. Stochastic Control SDE, True Moments, and Robust Optimal Control -/

/-- Horizon-clamped drift coefficient `t, ω ↦ f (X t ω) (u t)` for `t ≤ tf` and `0` beyond `tf`.
This enables embedding finite-horizon SDE solutions on `[0, tf]` cleanly inside
`ProbabilityTheory.IsVectorMultiItoProcess` on `ℝ≥0`. -/
def clampedDrift {Ω : Type*} {n k : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (u : ℝ → EuclideanSpace ℝ (Fin k)) (tf : ℝ) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) :
    ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n) :=
  fun t ω ↦ if (t : ℝ) ≤ tf then f (X t ω) (u t) else 0

/-- Horizon-clamped `j`-th Brownian diffusion column vector
`t, ω ↦ (g (X t ω) (u t))_·,j` for `t ≤ tf` and `0` beyond `tf`. -/
def clampedDispersion {Ω : Type*} {n k d : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin k)) (tf : ℝ) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) :
    Fin d → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n) :=
  fun j t ω ↦ if (t : ℝ) ≤ tf then WithLp.toLp 2 (fun i ↦ g (X t ω) (u t) i j) else 0

/-- Definitional unfolding of `clampedDrift`. -/
theorem clampedDrift_def {Ω : Type*} {n k : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (u : ℝ → EuclideanSpace ℝ (Fin k)) (tf : ℝ) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) :
    clampedDrift f u tf X = fun (t : ℝ≥0) ω ↦
      if (t : ℝ) ≤ tf then f (X t ω) (u t) else 0 := rfl

/-- Coordinatewise evaluation of `clampedDrift` for `t ≤ tf`. -/
@[simp, grind =]
theorem clampedDrift_apply_of_le {Ω : Type*} {n k : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (u : ℝ → EuclideanSpace ℝ (Fin k)) {tf : ℝ}
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) {t : ℝ≥0} (ht : (t : ℝ) ≤ tf) (ω : Ω) :
    clampedDrift f u tf X t ω = f (X t ω) (u t) := by
  simp [clampedDrift, ht]

/-- Vanishing of `clampedDrift` for `tf < t`. -/
@[simp, grind =]
theorem clampedDrift_apply_of_gt {Ω : Type*} {n k : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (u : ℝ → EuclideanSpace ℝ (Fin k)) {tf : ℝ}
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) {t : ℝ≥0} (ht : tf < (t : ℝ)) (ω : Ω) :
    clampedDrift f u tf X t ω = 0 := by
  simp [clampedDrift, not_le.mpr ht]

/-- Definitional unfolding of `clampedDispersion`. -/
theorem clampedDispersion_def {Ω : Type*} {n k d : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin k)) (tf : ℝ) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) :
    clampedDispersion g u tf X = fun j (t : ℝ≥0) ω ↦
      if (t : ℝ) ≤ tf then WithLp.toLp 2 (fun i ↦ g (X t ω) (u t) i j) else 0 := rfl

/-- Coordinatewise evaluation of `clampedDispersion` for `t ≤ tf`. -/
@[simp, grind =]
theorem clampedDispersion_apply_of_le {Ω : Type*} {n k d : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin k)) {tf : ℝ}
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (j : Fin d) {t : ℝ≥0} (ht : (t : ℝ) ≤ tf)
    (ω : Ω) (i : Fin n) :
    (clampedDispersion g u tf X j t ω).ofLp i = g (X t ω) (u t) i j := by
  simp [clampedDispersion, ht]

/-- Vanishing of `clampedDispersion` for `tf < t`. -/
@[simp, grind =]
theorem clampedDispersion_apply_of_gt {Ω : Type*} {n k d : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin k)) {tf : ℝ}
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (j : Fin d) {t : ℝ≥0} (ht : tf < (t : ℝ))
    (ω : Ω) :
    clampedDispersion g u tf X j t ω = 0 := by
  simp [clampedDispersion, not_le.mpr ht]

/-- Strong $L^2$ solution predicate on `[0, tf]` for the controlled multi-Brownian Itô SDE
$dx_t = f(x_t, u(t))\,dt + g(x_t, u(t))\,dW_t$, $x_0 = x^0$: `0 ≤ tf` and `X` is a
`ProbabilityTheory.IsVectorMultiItoProcess` on `ℝ≥0` with drift `clampedDrift f u tf X` and
channel-`j` diffusion `clampedDispersion g u tf X j`. -/
def IsControlledSDESolution {Ω : Type*} {mΩ : MeasurableSpace Ω} {n k d : ℕ}
    (ℱ : Filtration ℝ≥0 mΩ) (W : Fin d → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ j : Fin d, IsFilteredPreBrownianReal ℱ (W j) P)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin k)) (tf : ℝ)
    (x₀ : Ω → EuclideanSpace ℝ (Fin n)) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) : Prop :=
  0 ≤ tf ∧ ProbabilityTheory.IsVectorMultiItoProcess ℱ W P hW X x₀
    (clampedDrift f u tf X) (clampedDispersion g u tf X)

/-- Definitional unfolding of `IsControlledSDESolution`. -/
theorem isControlledSDESolution_def {Ω : Type*} {mΩ : MeasurableSpace Ω} {n k d : ℕ}
    (ℱ : Filtration ℝ≥0 mΩ) (W : Fin d → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ j : Fin d, IsFilteredPreBrownianReal ℱ (W j) P)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin k)) (tf : ℝ)
    (x₀ : Ω → EuclideanSpace ℝ (Fin n)) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) :
    IsControlledSDESolution ℱ W P hW f g u tf x₀ X =
      (0 ≤ tf ∧ ProbabilityTheory.IsVectorMultiItoProcess ℱ W P hW X x₀
        (clampedDrift f u tf X) (clampedDispersion g u tf X)) := rfl

/-- Characterization of `IsControlledSDESolution`. -/
@[simp, grind =]
theorem isControlledSDESolution_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {n k d : ℕ}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : ∀ j : Fin d, IsFilteredPreBrownianReal ℱ (W j) P}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {tf : ℝ}
    {x₀ : Ω → EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} :
    IsControlledSDESolution ℱ W P hW f g u tf x₀ X ↔
      0 ≤ tf ∧ ProbabilityTheory.IsVectorMultiItoProcess ℱ W P hW X x₀
        (clampedDrift f u tf X) (clampedDispersion g u tf X) := Iff.rfl

/-- Horizon nonnegativity projection of `IsControlledSDESolution`. -/
theorem IsControlledSDESolution.tf_nonneg {Ω : Type*} {mΩ : MeasurableSpace Ω} {n k d : ℕ}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : ∀ j : Fin d, IsFilteredPreBrownianReal ℱ (W j) P}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {tf : ℝ}
    {x₀ : Ω → EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsControlledSDESolution ℱ W P hW f g u tf x₀ X) : 0 ≤ tf := hX.1

/-- Underlying `IsVectorMultiItoProcess` projection of `IsControlledSDESolution`. -/
theorem IsControlledSDESolution.isVectorMultiItoProcess
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {n k d : ℕ}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : ∀ j : Fin d, IsFilteredPreBrownianReal ℱ (W j) P}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {tf : ℝ}
    {x₀ : Ω → EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsControlledSDESolution ℱ W P hW f g u tf x₀ X) :
    ProbabilityTheory.IsVectorMultiItoProcess ℱ W P hW X x₀
      (clampedDrift f u tf X) (clampedDispersion g u tf X) := hX.2

/-- Pointwise-in-time `L²(P)` membership of `X t.toNNReal` for any `IsControlledSDESolution`. -/
theorem IsControlledSDESolution.memLp {Ω : Type*} {mΩ : MeasurableSpace Ω} {n k d : ℕ}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : ∀ j : Fin d, IsFilteredPreBrownianReal ℱ (W j) P}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {tf : ℝ}
    {x₀ : Ω → EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsControlledSDESolution ℱ W P hW f g u tf x₀ X) (t : ℝ) :
    MemLp (X t.toNNReal) 2 P :=
  hX.isVectorMultiItoProcess.memLp t.toNNReal

/-- True mean trajectory $\bm{m}(t) = \mathbb{E}_P[x_t]$ of a stochastic process `X` indexed
by `t : ℝ` (via `t.toNNReal`). -/
def trueMean {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (P : Measure Ω)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  meanVec P (X t.toNNReal)

/-- True covariance matrix trajectory $\bm{P}(t) = \mathrm{Cov}_P(x_t)$ of a stochastic process
`X` indexed by `t : ℝ` (via `t.toNNReal`). -/
def trueCov {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (P : Measure Ω)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  covMat P (X t.toNNReal)

/-- Definitional unfolding of `trueMean`. -/
theorem trueMean_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (P : Measure Ω)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    trueMean P X t = meanVec P (X t.toNNReal) := rfl

/-- Definitional unfolding of `trueCov`. -/
theorem trueCov_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (P : Measure Ω)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    trueCov P X t = covMat P (X t.toNNReal) := rfl

/-- Coordinatewise evaluation of `trueMean`. -/
@[simp, grind =]
theorem ofLp_trueMean {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (P : Measure Ω)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (t : ℝ) (i : Fin n) :
    (trueMean P X t).ofLp i = ∫ ω, (X t.toNNReal ω).ofLp i ∂P := rfl

/-- Entrywise evaluation of `trueCov`. -/
@[simp, grind =]
theorem trueCov_apply {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (P : Measure Ω)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (t : ℝ) (i j : Fin n) :
    trueCov P X t i j =
      ∫ ω, (X t.toNNReal ω - meanVec P (X t.toNNReal)).ofLp i *
        (X t.toNNReal ω - meanVec P (X t.toNNReal)).ofLp j ∂P := rfl

/-- Symmetry of `trueCov P X t`. -/
theorem isSymm_trueCov {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (P : Measure Ω)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    (trueCov P X t).IsSymm :=
  isSymm_covMat P (X t.toNNReal)

/-- Positive semidefiniteness of `trueCov P X t` for any `IsControlledSDESolution`. -/
theorem IsControlledSDESolution.posSemidef_trueCov {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n k d : ℕ} {ℱ : Filtration ℝ≥0 mΩ} {W : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {hW : ∀ j : Fin d, IsFilteredPreBrownianReal ℱ (W j) P}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {tf : ℝ}
    {x₀ : Ω → EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsControlledSDESolution ℱ W P hW f g u tf x₀ X) (t : ℝ) :
    (trueCov P X t).PosSemidef :=
  posSemidef_covMat (hX.memLp t)

/-- At `t = 0`, `trueMean P X 0 = meanVec P x₀` and `trueCov P X 0 = covMat P x₀`. -/
theorem IsControlledSDESolution.trueMean_zero_and_trueCov_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {n k d : ℕ}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : ∀ j : Fin d, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {tf : ℝ}
    {x₀ : Ω → EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsControlledSDESolution ℱ W P hW f g u tf x₀ X) :
    trueMean P X 0 = meanVec P x₀ ∧ trueCov P X 0 = covMat P x₀ := by
  have h0 : X 0 =ᵐ[P] x₀ := hX.isVectorMultiItoProcess.zero_ae_eq hW_cont
  refine ⟨?_, ?_⟩
  · simpa only [trueMean, Real.toNNReal_zero] using meanVec_congr_ae h0
  · simpa only [trueCov, Real.toNNReal_zero] using covMat_congr_ae h0

/-- Mean integral equation $\bm{m}(t) = \mathbb{E}[x^0] + \int_0^t \mathbb{E}[f(x_s, u(s))]\,ds$
on $[0, t_f]$ for any `IsControlledSDESolution`. -/
theorem IsControlledSDESolution.trueMean_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {n k d : ℕ}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {hW : ∀ j : Fin d, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {tf : ℝ}
    {x₀ : Ω → EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsControlledSDESolution ℱ W P hW f g u tf x₀ X)
    {t : ℝ} (ht : t ∈ Set.Icc 0 tf) :
    trueMean P X t = meanVec P x₀ +
      ∫ s in (0 : ℝ)..t, meanVec P (fun ω ↦ f (X s.toNNReal ω) (u s)) := by
  let T : ℝ≥0 := t.toNNReal
  have htT : (T : ℝ) = t := Real.coe_toNNReal t ht.1
  have hs_int : Integrable (fun s : ℝ≥0 ↦ meanVec P (fun ω ↦ clampedDrift f u tf X s ω))
      (timeMeasure T) := by
    refine integrable_euclidean_iff.mpr fun i ↦ ?_
    have hi_int :=
      (((hX.isVectorMultiItoProcess.coord i).brownianIntegrable_drift.memLp_timeMeasure
        T).integrable one_le_two).integral_prod_left
    simpa only [ofLp_meanVec, Function.uncurry_apply_pair] using hi_int
  have hcl_eq : ∀ s ∈ Set.Icc (0 : ℝ) t,
      meanVec P (fun ω ↦ clampedDrift f u tf X s.toNNReal ω) =
        meanVec P (fun ω ↦ f (X s.toNNReal ω) (u s)) := fun s hs ↦ by
    have hst : s ≤ tf := hs.2.trans ht.2
    ext i
    simp [ofLp_meanVec, clampedDrift, Real.coe_toNNReal s hs.1, hst]
  have hs_int_real : IntegrableOn
      (fun s : ℝ ↦ meanVec P (fun ω ↦ f (X s.toNNReal ω) (u s))) (Set.Icc 0 t) volume := by
    have hs_cl : IntegrableOn
        (fun s : ℝ ↦ meanVec P (fun ω ↦ clampedDrift f u tf X s.toNNReal ω))
        (Set.Icc (0 : ℝ) (T : ℝ)) volume :=
      (integrableOn_Icc_iff_integrable_timeMeasure (g := fun s : ℝ ↦
        meanVec P (fun ω ↦ clampedDrift f u tf X s.toNNReal ω)) T).mpr (by
          simpa only [Real.toNNReal_coe] using hs_int)
    rw [htT] at hs_cl
    exact hs_cl.congr_fun hcl_eq measurableSet_Icc
  have hii : IntervalIntegrable
      (fun s : ℝ ↦ meanVec P (fun ω ↦ f (X s.toNNReal ω) (u s))) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr hs_int_real
  ext i
  have hcoord := (hX.isVectorMultiItoProcess.coord i).integral_eq hW_cont T
  rw [WithLp.ofLp_add, Pi.add_apply, ofLp_intervalIntegral hii]
  have hL : (trueMean P X t).ofLp i = (meanVec P (X T)).ofLp i := rfl
  have hR : (meanVec P x₀).ofLp i = ∫ ω, (x₀ ω).ofLp i ∂P := rfl
  rw [hL, hR, ofLp_meanVec, hcoord]
  congr 1
  have hreal_i : (∫ s in Set.Ioc 0 T, (∫ ω, (clampedDrift f u tf X s ω).ofLp i ∂P) ∂nnvolume) =
      ∫ s in (0 : ℝ)..t, (meanVec P (fun ω ↦ clampedDrift f u tf X s.toNNReal ω)).ofLp i := by
    rw [← htT, ← setIntegral_Ioc_coe_nnvolume]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    simp [ofLp_meanVec, Real.toNNReal_coe]
  rw [hreal_i]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards with s hs
  rw [Set.uIoc_of_le ht.1] at hs
  rw [hcl_eq s ⟨hs.1.le, hs.2⟩]

/-- Continuity on `ℝ` of `t ↦ trueMean P X t` for any `IsControlledSDESolution`. -/
theorem IsControlledSDESolution.continuous_trueMean
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {n k d : ℕ}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {hW : ∀ j : Fin d, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {tf : ℝ}
    {x₀ : Ω → EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsControlledSDESolution ℱ W P hW f g u tf x₀ X) :
    Continuous (trueMean P X) := by
  have hm_nn : Continuous (fun t : ℝ≥0 ↦ meanVec P (X t)) := by
    refine continuous_iff_continuousAt.mpr fun _ ↦ ?_
    have hpi : Continuous (fun t : ℝ≥0 ↦ fun i : Fin n ↦ (meanVec P (X t)).ofLp i) := by
      refine continuous_pi fun i ↦ ?_
      let hi (s : ℝ≥0) : ℝ := ∫ ω, (clampedDrift f u tf X s ω).ofLp i ∂P
      have hrep : (fun t : ℝ≥0 ↦ (meanVec P (X t)).ofLp i) =
          fun t ↦ (meanVec P x₀).ofLp i + ∫ s in Set.Ioc 0 t, hi s ∂nnvolume := by
        ext t
        simpa only [ofLp_meanVec] using (hX.isVectorMultiItoProcess.coord i).integral_eq hW_cont t
      rw [hrep]
      refine continuous_const.add (continuous_integral_Ioc_of_forall_integrable fun T ↦ ?_)
      have hi_int :=
        (((hX.isVectorMultiItoProcess.coord i).brownianIntegrable_drift.memLp_timeMeasure
          T).integrable one_le_two).integral_prod_left
      simpa only [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict, hi,
        Function.uncurry_apply_pair] using hi_int
    exact ((PiLp.continuous_toLp 2 fun _ : Fin n ↦ ℝ).comp hpi).continuousAt
  exact hm_nn.comp continuous_real_toNNReal

/-- Continuity on `ℝ` of `t ↦ trueCov P X t` for any `IsControlledSDESolution` driven by
cross-orthogonal Brownian motions. -/
theorem IsControlledSDESolution.continuous_trueCov
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {n k d : ℕ}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {hW : ∀ j : Fin d, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {tf : ℝ}
    {x₀ : Ω → EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsControlledSDESolution ℱ W P hW f g u tf x₀ X) :
    Continuous (trueCov P X) := by
  have hraw : Continuous (fun t : ℝ ↦ ProbabilityTheory.vecCrossMoment P (X t.toNNReal)
      (X t.toNNReal)) :=
    (hX.isVectorMultiItoProcess.continuous_vecCrossMoment hW_cont hW_orth
      hX.isVectorMultiItoProcess).comp continuous_real_toNNReal
  have hm := hX.continuous_trueMean hW_cont
  have houter : Continuous (fun t : ℝ ↦ Matrix.vecMulVec (trueMean P X t).ofLp
      (trueMean P X t).ofLp) := by
    refine continuous_matrix fun i j ↦ ?_
    have hi : Continuous (fun t : ℝ ↦ (trueMean P X t).ofLp i) :=
      (euclideanCoordCLM i).continuous.comp hm
    have hj : Continuous (fun t : ℝ ↦ (trueMean P X t).ofLp j) :=
      (euclideanCoordCLM j).continuous.comp hm
    exact hi.mul hj
  have heq : trueCov P X = fun t ↦
      ProbabilityTheory.vecCrossMoment P (X t.toNNReal) (X t.toNNReal) -
        Matrix.vecMulVec (trueMean P X t).ofLp (trueMean P X t).ofLp := by
    ext t i j
    rw [trueCov_def, covMat_eq_vecCrossMoment_sub (hX.memLp t), trueMean_def]
  rw [heq]
  exact hraw.sub houter

/-- Robust stochastic open-loop optimal-control cost functional
$J(u) = \mathbb{E}_P[C(u)] + \mathrm{tr}(\bar{Q}_f \bm{P}(t_f))
+ \int_0^{t_f} \mathrm{tr}(\bar{Q}\,\bm{P}(t))\,dt$. -/
def stochRobustCost {Ω : Type*} [MeasurableSpace Ω] {n k : ℕ}
    (P : Measure Ω) (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ)
    (Qbarf Qbar : Matrix (Fin n) (Fin n) ℝ) (tf : ℝ)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (u : ℝ → EuclideanSpace ℝ (Fin k)) : ℝ :=
  (∫ ω, detCost ψ L tf (fun t ↦ X t.toNNReal ω) u ∂P) +
    (Qbarf * trueCov P X tf).trace +
    ∫ t in (0 : ℝ)..tf, (Qbar * trueCov P X t).trace

/-- Definitional unfolding of `stochRobustCost`. -/
theorem stochRobustCost_def {Ω : Type*} [MeasurableSpace Ω] {n k : ℕ}
    (P : Measure Ω) (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ)
    (Qbarf Qbar : Matrix (Fin n) (Fin n) ℝ) (tf : ℝ)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (u : ℝ → EuclideanSpace ℝ (Fin k)) :
    stochRobustCost P ψ L Qbarf Qbar tf X u =
      (∫ ω, detCost ψ L tf (fun t ↦ X t.toNNReal ω) u ∂P) +
        (Qbarf * trueCov P X tf).trace +
        ∫ t in (0 : ℝ)..tf, (Qbar * trueCov P X t).trace := rfl

/-- Characterization of `stochRobustCost`. -/
@[simp, grind =]
theorem stochRobustCost_apply {Ω : Type*} [MeasurableSpace Ω] {n k : ℕ}
    (P : Measure Ω) (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ)
    (Qbarf Qbar : Matrix (Fin n) (Fin n) ℝ) (tf : ℝ)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (u : ℝ → EuclideanSpace ℝ (Fin k)) :
    stochRobustCost P ψ L Qbarf Qbar tf X u =
      (∫ ω, detCost ψ L tf (fun t ↦ X t.toNNReal ω) u ∂P) +
        (Qbarf * trueCov P X tf).trace +
        ∫ t in (0 : ℝ)..tf, (Qbar * trueCov P X t).trace := rfl

/-- Feasibility predicate for the robust stochastic optimal control problem: `P` is a probability
measure, `u` is admissible in $L^2([0, t_f], \mathcal{U})$, `X` is a strong $L^2$ solution of
the controlled SDE starting from `x₀`, $\mathbb{E}_P[x_{t_f}] \in \mathcal{S}$, the pathwise
running cost $t \mapsto L(X_t(\omega), u(t))$ is $P$-a.s. integrable, $\omega \mapsto C(u)$
is $P$-integrable, and $t \mapsto \mathrm{Cov}_P(X_t)$ is integrable on `[0, tf]`. -/
def IsStochFeasible {Ω : Type*} {mΩ : MeasurableSpace Ω} {n k d : ℕ}
    (ℱ : Filtration ℝ≥0 mΩ) (W : Fin d → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ j : Fin d, IsFilteredPreBrownianReal ℱ (W j) P)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ)
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin k))) (S : Set (EuclideanSpace ℝ (Fin n))) (tf : ℝ)
    (x₀ : Ω → EuclideanSpace ℝ (Fin n))
    (u : ℝ → EuclideanSpace ℝ (Fin k)) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) : Prop :=
  IsProbabilityMeasure P ∧
    IsAdmissibleControl U tf u ∧ IsControlledSDESolution ℱ W P hW f g u tf x₀ X ∧
    trueMean P X tf ∈ S ∧
    (∀ᵐ ω ∂P, IntervalIntegrable (fun t ↦ L (X t.toNNReal ω) (u t)) volume 0 tf) ∧
    Integrable (fun ω ↦ detCost ψ L tf (fun t ↦ X t.toNNReal ω) u) P ∧
    IntervalIntegrable (fun t ↦ trueCov P X t) volume 0 tf

/-- Definitional unfolding of `IsStochFeasible`. -/
theorem isStochFeasible_def {Ω : Type*} {mΩ : MeasurableSpace Ω} {n k d : ℕ}
    (ℱ : Filtration ℝ≥0 mΩ) (W : Fin d → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ j : Fin d, IsFilteredPreBrownianReal ℱ (W j) P)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ)
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin k))) (S : Set (EuclideanSpace ℝ (Fin n))) (tf : ℝ)
    (x₀ : Ω → EuclideanSpace ℝ (Fin n))
    (u : ℝ → EuclideanSpace ℝ (Fin k)) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) :
    IsStochFeasible ℱ W P hW f g ψ L U S tf x₀ u X =
      (IsProbabilityMeasure P ∧
        IsAdmissibleControl U tf u ∧ IsControlledSDESolution ℱ W P hW f g u tf x₀ X ∧
        trueMean P X tf ∈ S ∧
        (∀ᵐ ω ∂P, IntervalIntegrable (fun t ↦ L (X t.toNNReal ω) (u t)) volume 0 tf) ∧
        Integrable (fun ω ↦ detCost ψ L tf (fun t ↦ X t.toNNReal ω) u) P ∧
        IntervalIntegrable (fun t ↦ trueCov P X t) volume 0 tf) := rfl

/-- Characterization of `IsStochFeasible`. -/
@[simp, grind =]
theorem isStochFeasible_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {n k d : ℕ}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : ∀ j : Fin d, IsFilteredPreBrownianReal ℱ (W j) P}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin k))} {S : Set (EuclideanSpace ℝ (Fin n))} {tf : ℝ}
    {x₀ : Ω → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} :
    IsStochFeasible ℱ W P hW f g ψ L U S tf x₀ u X ↔
      IsProbabilityMeasure P ∧
        IsAdmissibleControl U tf u ∧ IsControlledSDESolution ℱ W P hW f g u tf x₀ X ∧
        trueMean P X tf ∈ S ∧
        (∀ᵐ ω ∂P, IntervalIntegrable (fun t ↦ L (X t.toNNReal ω) (u t)) volume 0 tf) ∧
        Integrable (fun ω ↦ detCost ψ L tf (fun t ↦ X t.toNNReal ω) u) P ∧
        IntervalIntegrable (fun t ↦ trueCov P X t) volume 0 tf := Iff.rfl

/-- Optimality predicate for the robust stochastic optimal control problem: `Qbarf` and `Qbar`
are positive semidefinite, `(u, X)` is `IsStochFeasible`, and it minimizes
`stochRobustCost P ψ L Qbarf Qbar tf X u` among all feasible pairs `(u', X')`. -/
def IsStochOptimal {Ω : Type*} {mΩ : MeasurableSpace Ω} {n k d : ℕ}
    (ℱ : Filtration ℝ≥0 mΩ) (W : Fin d → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ j : Fin d, IsFilteredPreBrownianReal ℱ (W j) P)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ)
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ)
    (Qbarf Qbar : Matrix (Fin n) (Fin n) ℝ)
    (U : Set (EuclideanSpace ℝ (Fin k))) (S : Set (EuclideanSpace ℝ (Fin n))) (tf : ℝ)
    (x₀ : Ω → EuclideanSpace ℝ (Fin n))
    (u : ℝ → EuclideanSpace ℝ (Fin k)) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) : Prop :=
  Qbarf.PosSemidef ∧ Qbar.PosSemidef ∧
    IsStochFeasible ℱ W P hW f g ψ L U S tf x₀ u X ∧
    ∀ u' X', IsStochFeasible ℱ W P hW f g ψ L U S tf x₀ u' X' →
      stochRobustCost P ψ L Qbarf Qbar tf X u ≤ stochRobustCost P ψ L Qbarf Qbar tf X' u'

/-- Definitional unfolding of `IsStochOptimal`. -/
theorem isStochOptimal_def {Ω : Type*} {mΩ : MeasurableSpace Ω} {n k d : ℕ}
    (ℱ : Filtration ℝ≥0 mΩ) (W : Fin d → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ j : Fin d, IsFilteredPreBrownianReal ℱ (W j) P)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ)
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ)
    (Qbarf Qbar : Matrix (Fin n) (Fin n) ℝ)
    (U : Set (EuclideanSpace ℝ (Fin k))) (S : Set (EuclideanSpace ℝ (Fin n))) (tf : ℝ)
    (x₀ : Ω → EuclideanSpace ℝ (Fin n))
    (u : ℝ → EuclideanSpace ℝ (Fin k)) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) :
    IsStochOptimal ℱ W P hW f g ψ L Qbarf Qbar U S tf x₀ u X =
      (Qbarf.PosSemidef ∧ Qbar.PosSemidef ∧
        IsStochFeasible ℱ W P hW f g ψ L U S tf x₀ u X ∧
        ∀ u' X', IsStochFeasible ℱ W P hW f g ψ L U S tf x₀ u' X' →
          stochRobustCost P ψ L Qbarf Qbar tf X u ≤
            stochRobustCost P ψ L Qbarf Qbar tf X' u') := rfl

/-- Characterization of `IsStochOptimal`. -/
@[simp, grind =]
theorem isStochOptimal_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {n k d : ℕ}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : ∀ j : Fin d, IsFilteredPreBrownianReal ℱ (W j) P}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ}
    {Qbarf Qbar : Matrix (Fin n) (Fin n) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin k))} {S : Set (EuclideanSpace ℝ (Fin n))} {tf : ℝ}
    {x₀ : Ω → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} :
    IsStochOptimal ℱ W P hW f g ψ L Qbarf Qbar U S tf x₀ u X ↔
      Qbarf.PosSemidef ∧ Qbar.PosSemidef ∧
        IsStochFeasible ℱ W P hW f g ψ L U S tf x₀ u X ∧
        ∀ u' X', IsStochFeasible ℱ W P hW f g ψ L U S tf x₀ u' X' →
          stochRobustCost P ψ L Qbarf Qbar tf X u ≤
            stochRobustCost P ψ L Qbarf Qbar tf X' u' := Iff.rfl

end arxiv_2303_01288

end Papers
