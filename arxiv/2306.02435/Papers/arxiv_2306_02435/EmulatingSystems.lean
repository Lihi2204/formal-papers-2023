module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Wendel, John Baillieul, Joseph
   Hollmann, "On the complexity of linear systems: an approach via rate distortion theory and
   emulating systems", arXiv:2306.02435 (v1), https://arxiv.org/abs/2306.02435v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Caratheodory
public import PaperLib.Analysis.ODE.NonautonomousFlow
public import PaperLib.InformationTheory.RateDistortion.BasicExtra
public import PaperLib.Optimization.LinearProgramming.StandardForm
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Probability.Distributions.Multinomial.Basic

import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Order.Compact
import TauCeti.Algebra.Order.Antidiag.Moments
import TauCeti.Probability.Distributions.Multinomial.Moments
import TauCeti.Probability.Distributions.Multinomial.Support

/-!
# Emulating Systems, Source Families, and Data-Based Emulation

This module formalizes Section IV ("Emulating systems and source families") of Wendel,
Baillieul, and Hollmann (`arXiv:2306.02435v1`) on canonical `EuclideanSpace`, `BlockSourceCode`,
`StdSimplex`, `LinearProgramming`, and `multinomialMeasure` carriers under standard Lean axioms:
1. **Emulating systems and endpoint maps**: binary activation patterns, finitely-switched binary
   controls on $[t, t + \Delta t]$, Carathéodory and right-differentiable trajectories, the
   integral endpoint map, attainable sets/increments, and zero-distortion characterization.
2. **Elementary controls and flow-composition codes**: global autonomous flows, flow-composition
   endpoint reduction, and $(K^N, L)$ versus $((K^N)^L, L)$ uniform-switching block source codes.
3. **Constant vector fields and simplex decompression**: dwell-time reduction, sharp dwell bounds,
   simplex decompression/realizability, and weak-composition codes (`card_piAntidiag_fin`).
4. **Data-based emulation via LP and multinomial sampling**: minimum-$\ell_1$ dwell-time LP,
   compactness proof of primal-optimal existence, lossless LP compression, empirical simplex
   averaging, multinomial unbiasedness, and 2D conic spanning by the 24-vector integer grid.

## Formalization Notes
1. **Attainable-increment bound variable** (Section IV, after (5)): display reuses initial time
   $t \in [t, t + \Delta t]$ where duration $\tau \in [0, \Delta t]$ is intended.
2. **Coordinatewise block-extension rate** (Section IV-A): coordinatewise $I^L \in ([K]^N)^L$ has
   $(K^N)^L$ codewords and rate $N \log_2 K$, not $\frac{N}{L}\log_2 K$
   (`uniformSwitching_rate_counterexample`).
3. **Total dwell-time bound** (Section IV-A): general binary controls satisfy the sharp bound
   $Z(t) \le K \Delta t$ rather than $Z(t) \le \Delta t$ (`exists_binaryControl_totalDwellTime_gt`);
   $Z(t) \le \Delta t$ holds under elementary controls (`totalDwellTime_le_of_elementary`).
-/

public section

open Convexity InformationTheory.RateDistortion MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2306_02435

local notation "E[" n "]" => EuclideanSpace ℝ (Fin n)

/-! ### 1. Binary Activation Patterns, Finitely-Switched Controls, and Emulating Systems -/

/-- A vector `w : Fin K → ℝ` is a binary activation pattern if every entry lies in `{0, 1}`. -/
def IsBinaryPattern {K : ℕ} (w : Fin K → ℝ) : Prop := ∀ i : Fin K, w i = 0 ∨ w i = 1
/-- Definitional unfolding of `IsBinaryPattern`. -/
theorem isBinaryPattern_def {K : ℕ} :
    IsBinaryPattern (K := K) = fun w ↦ ∀ i : Fin K, w i = 0 ∨ w i = 1 := (rfl)
/-- Pointwise characterization of `IsBinaryPattern`. -/
@[simp, grind =] theorem isBinaryPattern_iff {K : ℕ} {w : Fin K → ℝ} :
    IsBinaryPattern w ↔ ∀ i : Fin K, w i = 0 ∨ w i = 1 := Iff.rfl
/-- Canonical embedding of Boolean vectors `Fin K → Bool` as `{0, 1}`-valued patterns in `ℝ^K`. -/
def boolActivation {K : ℕ} (b : Fin K → Bool) : Fin K → ℝ := fun i ↦ if b i then 1 else 0
/-- Definitional unfolding of `boolActivation`. -/
theorem boolActivation_def {K : ℕ} :
    boolActivation (K := K) = fun b i ↦ if b i then 1 else 0 := (rfl)
/-- Coordinate evaluation of `boolActivation`. -/
@[simp, grind =] theorem boolActivation_apply {K : ℕ} (b : Fin K → Bool) (i : Fin K) :
    boolActivation b i = if b i then 1 else 0 := (rfl)
/-- Every Boolean vector induces a binary activation pattern. -/
theorem isBinaryPattern_boolActivation {K : ℕ} (b : Fin K → Bool) :
    IsBinaryPattern (boolActivation b) := fun i ↦ by cases b i <;> simp
/-- `IsBinaryPattern w` holds iff `w` comes from `Fin K → Bool` via `boolActivation`. -/
theorem isBinaryPattern_iff_exists_boolActivation {K : ℕ} {w : Fin K → ℝ} :
    IsBinaryPattern w ↔ ∃ b : Fin K → Bool, w = boolActivation b := by
  classical
  exact ⟨fun hw ↦ ⟨fun i ↦ decide (w i = 1), funext fun i ↦ by rcases hw i with h | h <;> simp [h]⟩,
    fun ⟨b, hb⟩ ↦ hb ▸ isBinaryPattern_boolActivation b⟩
private lemma isBinaryPattern_nonneg {K : ℕ} {w : Fin K → ℝ} (hw : IsBinaryPattern w)
    (i : Fin K) : 0 ≤ w i := by rcases hw i with h | h <;> linarith
private lemma isBinaryPattern_le_one {K : ℕ} {w : Fin K → ℝ} (hw : IsBinaryPattern w)
    (i : Fin K) : w i ≤ 1 := by rcases hw i with h | h <;> linarith
private lemma isBinaryPattern_abs_eq {K : ℕ} {w : Fin K → ℝ} (hw : IsBinaryPattern w)
    (i : Fin K) : |w i| = w i := abs_of_nonneg (isBinaryPattern_nonneg hw i)
private lemma isBinaryPattern_abs_le_one {K : ℕ} {w : Fin K → ℝ} (hw : IsBinaryPattern w)
    (i : Fin K) : |w i| ≤ 1 := by rcases hw i with h | h <;> simp [h]

/-- A control `u : ℝ → Fin K → ℝ` on `[t, t + Δt]` is a finitely-switched binary control if
`0 ≤ Δt`, `u τ ∈ {0, 1}^K` on `[t, t + Δt]`, and there is a finite monotone partition
`t = s_0 ≤ … ≤ s_m = t + Δt` with constant binary patterns `w_k` on `[s_k, s_{k+1})`. -/
def IsFinitelySwitchedBinaryControl {K : ℕ} (t Δt : ℝ) (u : ℝ → Fin K → ℝ) : Prop :=
  0 ≤ Δt ∧ (∀ τ ∈ Icc t (t + Δt), IsBinaryPattern (u τ)) ∧
    ∃ (m : ℕ) (s : Fin (m + 1) → ℝ) (w : Fin m → Fin K → ℝ),
      s 0 = t ∧ s (Fin.last m) = t + Δt ∧ Monotone s ∧ (∀ k : Fin m, IsBinaryPattern (w k)) ∧
      ∀ k : Fin m, ∀ τ ∈ Ico (s k.castSucc) (s k.succ), u τ = w k
/-- Definitional unfolding of `IsFinitelySwitchedBinaryControl`. -/
theorem isFinitelySwitchedBinaryControl_def {K : ℕ} (t Δt : ℝ) (u : ℝ → Fin K → ℝ) :
    IsFinitelySwitchedBinaryControl t Δt u =
      (0 ≤ Δt ∧ (∀ τ ∈ Icc t (t + Δt), IsBinaryPattern (u τ)) ∧
        ∃ (m : ℕ) (s : Fin (m + 1) → ℝ) (w : Fin m → Fin K → ℝ),
          s 0 = t ∧ s (Fin.last m) = t + Δt ∧ Monotone s ∧ (∀ k : Fin m, IsBinaryPattern (w k)) ∧
          ∀ k : Fin m, ∀ τ ∈ Ico (s k.castSucc) (s k.succ), u τ = w k) := (rfl)
/-- Equivalence characterization of `IsFinitelySwitchedBinaryControl`. -/
@[simp] theorem isFinitelySwitchedBinaryControl_iff {K : ℕ} {t Δt : ℝ} {u : ℝ → Fin K → ℝ} :
    IsFinitelySwitchedBinaryControl t Δt u ↔
      0 ≤ Δt ∧ (∀ τ ∈ Icc t (t + Δt), IsBinaryPattern (u τ)) ∧
        ∃ (m : ℕ) (s : Fin (m + 1) → ℝ) (w : Fin m → Fin K → ℝ),
          s 0 = t ∧ s (Fin.last m) = t + Δt ∧ Monotone s ∧ (∀ k : Fin m, IsBinaryPattern (w k)) ∧
          ∀ k : Fin m, ∀ τ ∈ Ico (s k.castSucc) (s k.succ), u τ = w k := Iff.rfl

private lemma iUnion_Ico_monotone :
    ∀ (m : ℕ) (s : Fin (m + 1) → ℝ), Monotone s →
      (⋃ k : Fin m, Ico (s k.castSucc) (s k.succ)) = Ico (s 0) (s (Fin.last m))
  | 0, _, _ => by simp [Fin.last]
  | m + 1, s, hs => by
    let s' : Fin (m + 1) → ℝ := fun k ↦ s k.castSucc
    have hsplit : (⋃ k : Fin (m + 1), Ico (s k.castSucc) (s k.succ)) =
        (⋃ k : Fin m, Ico (s' k.castSucc) (s' k.succ)) ∪
          Ico (s (Fin.last m).castSucc) (s (Fin.last m).succ) := by
      ext x; simp only [mem_iUnion, mem_union, s']
      refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun h ↦
        h.elim (fun ⟨j, hj⟩ ↦ ⟨j.castSucc, hj⟩) (⟨Fin.last m, ·⟩)⟩
      rcases Fin.eq_castSucc_or_eq_last k with ⟨j, rfl⟩ | rfl
      · exact Or.inl ⟨j, hk⟩
      · exact Or.inr hk
    rw [hsplit, iUnion_Ico_monotone m s' (hs.comp fun _ _ h ↦ Fin.castSucc_le_castSucc_iff.mpr h)]
    exact Ico_union_Ico_eq_Ico (hs (Fin.zero_le _)) (hs (Fin.le_last _))

private lemma pairwise_disjoint_Ico_monotone {m : ℕ} {s : Fin (m + 1) → ℝ} (hs : Monotone s) :
    Pairwise fun k₁ k₂ : Fin m ↦
      Disjoint (Ico (s k₁.castSucc) (s k₁.succ)) (Ico (s k₂.castSucc) (s k₂.succ)) := by
  intro k₁ k₂ hk
  wlog hlt : k₁ < k₂ generalizing k₁ k₂
  · exact (this hk.symm (lt_of_le_of_ne (not_lt.mp hlt) hk.symm)).symm
  have hle : s k₁.succ ≤ s k₂.castSucc := hs hlt
  exact Set.disjoint_left.mpr fun _ h₁ h₂ ↦ by linarith [h₁.2, h₂.1]

private lemma aestronglyMeasurable_finitelySwitched {K : ℕ} {t Δt : ℝ} {u : ℝ → Fin K → ℝ}
    (hu : IsFinitelySwitchedBinaryControl t Δt u) (i : Fin K) :
    AEStronglyMeasurable (fun τ ↦ u τ i) (volume.restrict (Icc t (t + Δt))) := by
  rcases hu with ⟨_, _, m, s, w, hs0, hslast, hmono, _, hconst⟩
  have hg : Measurable fun τ ↦ ∑ k : Fin m, (Ico (s k.castSucc) (s k.succ)).indicator
      (fun _ ↦ w k i) τ := Finset.measurable_sum _ fun _ _ ↦
    measurable_const.indicator measurableSet_Ico
  refine hg.aestronglyMeasurable.congr ?_
  have hae_ne : ∀ᵐ τ ∂volume.restrict (Icc t (t + Δt)), τ ≠ t + Δt := by
    rw [ae_iff, Measure.restrict_apply' measurableSet_Icc]
    exact measure_mono_null (fun τ hτ ↦ by
      simp only [mem_inter_iff, mem_ofPred_eq, not_not] at hτ; exact hτ.1) (measure_singleton _)
  filter_upwards [ae_restrict_mem measurableSet_Icc, hae_ne] with τ hτ hne
  have hcov := iUnion_Ico_monotone m s hmono; rw [hs0, hslast] at hcov
  have hτ_Ico : τ ∈ Ico t (t + Δt) := ⟨hτ.1, lt_of_le_of_ne hτ.2 hne⟩
  rcases mem_iUnion.mp (hcov.symm ▸ hτ_Ico) with ⟨k₀, hk₀⟩
  rw [Finset.sum_eq_single k₀ (fun k _ hk ↦ indicator_of_notMem
    (Set.disjoint_left.mp (pairwise_disjoint_Ico_monotone hmono hk.symm) hk₀) _)
    (fun h ↦ False.elim (h (Finset.mem_univ k₀))), indicator_of_mem hk₀, hconst k₀ τ hk₀]

private lemma integrableOn_finitelySwitched {K : ℕ} {t Δt : ℝ} {u : ℝ → Fin K → ℝ}
    (hu : IsFinitelySwitchedBinaryControl t Δt u) (i : Fin K) :
    IntegrableOn (fun τ ↦ u τ i) (Icc t (t + Δt)) :=
  Integrable.mono' (integrableOn_const (C := (1 : ℝ)) measure_Icc_lt_top.ne)
    (aestronglyMeasurable_finitelySwitched hu i)
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
        simpa [Real.norm_eq_abs] using isBinaryPattern_abs_le_one (hu.2.1 τ hτ) i)

/-- An **emulating system** on `ℝ^n` with `K` globally Lipschitz autonomous source vector fields
and an admissible family of finitely-switched binary controls. -/
public structure EmulatingSystem (n K : ℕ) where
  /-- Source family of `K` autonomous vector fields on `ℝ^n`. -/
  vectorFields : Fin K → E[n] → E[n]
  /-- Global Lipschitz regularity of each vector field in the source family. -/
  lipschitz_vectorFields : ∀ i : Fin K, ∃ L : ℝ≥0, LipschitzWith L (vectorFields i)
  /-- Admissible control family indexed by initial time `t` and horizon `Δt`. -/
  admissibleControls : ℝ → ℝ → Set (ℝ → Fin K → ℝ)
  /-- Every admissible control on `[t, t + Δt]` is a finitely-switched binary control. -/
  admissible_finitelySwitched : ∀ {t Δt : ℝ} {u : ℝ → Fin K → ℝ},
    u ∈ admissibleControls t Δt → IsFinitelySwitchedBinaryControl t Δt u

section ControlledTrajectories

variable {n K : ℕ}

/-- Time-dependent controlled vector field `∑_{i=1}^K u_i(τ) V_i(x)` of an emulating system. -/
def controlledField (V : Fin K → E[n] → E[n]) (u : ℝ → Fin K → ℝ) (τ : ℝ) (x : E[n]) : E[n] :=
  ∑ i : Fin K, u τ i • V i x
/-- Definitional unfolding of `controlledField`. -/
theorem controlledField_def (V : Fin K → E[n] → E[n]) (u : ℝ → Fin K → ℝ) :
    controlledField V u = fun τ x ↦ ∑ i : Fin K, u τ i • V i x := (rfl)
/-- Evaluation of `controlledField`. -/
@[simp, grind =] theorem controlledField_apply (V : Fin K → E[n] → E[n]) (u : ℝ → Fin K → ℝ)
    (τ : ℝ) (x : E[n]) : controlledField V u τ x = ∑ i : Fin K, u τ i • V i x := (rfl)

private lemma norm_controlledField_sub_le {V : Fin K → E[n] → E[n]} {L : Fin K → ℝ≥0}
    (hL : ∀ i, LipschitzWith (L i) (V i)) {w : Fin K → ℝ} (hw : IsBinaryPattern w) (x y : E[n]) :
    ‖∑ i : Fin K, w i • V i x - ∑ i : Fin K, w i • V i y‖ ≤
      (∑ i : Fin K, (L i : ℝ)) * ‖x - y‖ := by
  simp only [← Finset.sum_sub_distrib, ← smul_sub]
  calc
    ‖∑ i : Fin K, w i • (V i x - V i y)‖
      ≤ ∑ i : Fin K, |w i| * ‖V i x - V i y‖ := (norm_sum_le _ _).trans (by simp [norm_smul])
    _ ≤ ∑ i : Fin K, 1 * ((L i : ℝ) * ‖x - y‖) := Finset.sum_le_sum fun i _ ↦ mul_le_mul
        (isBinaryPattern_abs_le_one hw i)
        (by simpa [dist_eq_norm] using (hL i).dist_le_mul x y) (norm_nonneg _) zero_le_one
    _ = (∑ i : Fin K, (L i : ℝ)) * ‖x - y‖ := by simp [Finset.sum_mul]

private lemma exists_caratheodory_controlledField {V : Fin K → E[n] → E[n]}
    (hV : ∀ i : Fin K, ∃ L : ℝ≥0, LipschitzWith L (V i))
    {t Δt : ℝ} {u : ℝ → Fin K → ℝ} (hu : IsFinitelySwitchedBinaryControl t Δt u) :
    ∃ k : ℝ → ℝ, ODE.IsCaratheodoryLipschitzOn (controlledField V u) t (t + Δt) k := by
  rcases Classical.axiomOfChoice hV with ⟨L, hL⟩
  refine ⟨fun _ ↦ ∑ i : Fin K, (L i : ℝ), ?_⟩
  rw [ODE.isCaratheodoryLipschitzOn_iff]
  refine ⟨by linarith [hu.1], integrableOn_const measure_Icc_lt_top.ne,
    Filter.Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun i _ ↦ (L i).coe_nonneg,
    fun x ↦ Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
      (aestronglyMeasurable_finitelySwitched hu i).smul_const (V i x),
    MeasureTheory.integrable_finsetSum _ fun i _ ↦
      (integrableOn_finitelySwitched hu i).smul_const _, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ x y
  exact norm_controlledField_sub_le hL (hu.2.1 τ hτ) x y

/-- Unique Carathéodory trajectory of `(V, u)` on `[t, t + Δt]` starting from `x₀` at time `t`. -/
noncomputable def trajectory (V : Fin K → E[n] → E[n]) (t Δt : ℝ) (x₀ : E[n])
    (u : ℝ → Fin K → ℝ) : ℝ → E[n] :=
  @dite _ (∃ k, ODE.IsCaratheodoryLipschitzOn (controlledField V u) t (t + Δt) k)
    (Classical.propDecidable _) (fun h ↦ h.choose_spec.forwardSol x₀) (fun _ ↦ fun _ ↦ x₀)
/-- Definitional unfolding of `trajectory`. -/
theorem trajectory_def (V : Fin K → E[n] → E[n]) (t Δt : ℝ) (x₀ : E[n]) (u : ℝ → Fin K → ℝ) :
    trajectory V t Δt x₀ u =
      @dite _ (∃ k, ODE.IsCaratheodoryLipschitzOn (controlledField V u) t (t + Δt) k)
        (Classical.propDecidable _) (fun h ↦ h.choose_spec.forwardSol x₀)
        (fun _ ↦ fun _ ↦ x₀) := (rfl)
/-- Endpoint map `ϕ(x₀, Δt, u) = x(t + Δt)` of `(V, u)` starting from `(t, x₀)`. -/
noncomputable def endpointMap (V : Fin K → E[n] → E[n]) (t Δt : ℝ) (x₀ : E[n])
    (u : ℝ → Fin K → ℝ) : E[n] := trajectory V t Δt x₀ u (t + Δt)
/-- Definitional unfolding of `endpointMap`. -/
theorem endpointMap_def (V : Fin K → E[n] → E[n]) :
    endpointMap V = fun t Δt x₀ u ↦ trajectory V t Δt x₀ u (t + Δt) := (rfl)
/-- Evaluation of `endpointMap`. -/
@[simp, grind =] theorem endpointMap_apply (V : Fin K → E[n] → E[n]) (t Δt : ℝ) (x₀ : E[n])
    (u : ℝ → Fin K → ℝ) : endpointMap V t Δt x₀ u = trajectory V t Δt x₀ u (t + Δt) := (rfl)
/-- Initial condition `trajectory V t Δt x₀ u t = x₀`. -/
@[simp, grind =] theorem trajectory_init (V : Fin K → E[n] → E[n]) (t Δt : ℝ) (x₀ : E[n])
    (u : ℝ → Fin K → ℝ) : trajectory V t Δt x₀ u t = x₀ := by
  rw [trajectory_def]; split_ifs with h
  · exact h.choose_spec.forwardSol_initial x₀
  · rfl
/-- Zero-horizon evaluation `endpointMap V t 0 x₀ u = x₀`. -/
theorem endpointMap_zero_horizon (V : Fin K → E[n] → E[n]) (t : ℝ) (x₀ : E[n])
    (u : ℝ → Fin K → ℝ) : endpointMap V t 0 x₀ u = x₀ := by simp
/-- Continuity of `trajectory V t Δt x₀ u` on `[t, t + Δt]`. -/
theorem continuousOn_trajectory {V : Fin K → E[n] → E[n]}
    (hV : ∀ i : Fin K, ∃ L : ℝ≥0, LipschitzWith L (V i)) {t Δt : ℝ} (x₀ : E[n])
    {u : ℝ → Fin K → ℝ} (hu : IsFinitelySwitchedBinaryControl t Δt u) :
    ContinuousOn (trajectory V t Δt x₀ u) (Icc t (t + Δt)) := by
  have hex := exists_caratheodory_controlledField hV hu
  rw [trajectory_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact hex.choose_spec.continuousOn_forwardSol x₀

/-- Integral equation for `trajectory V t Δt x₀ u` on `[t, t + Δt]`. -/
theorem trajectory_eq_add_sum_integral {V : Fin K → E[n] → E[n]}
    (hV : ∀ i : Fin K, ∃ L : ℝ≥0, LipschitzWith L (V i)) {t Δt : ℝ} (x₀ : E[n])
    {u : ℝ → Fin K → ℝ} (hu : IsFinitelySwitchedBinaryControl t Δt u)
    {τ : ℝ} (hτ : τ ∈ Icc t (t + Δt)) :
    trajectory V t Δt x₀ u τ =
      x₀ + ∑ i : Fin K, ∫ s in t..τ, u s i • V i (trajectory V t Δt x₀ u s) := by
  have hex := exists_caratheodory_controlledField hV hu
  have hsol : trajectory V t Δt x₀ u = hex.choose_spec.forwardSol x₀ := by
    rw [trajectory_def]; exact dite_eq_left_of_eq_true (eq_true hex)
  rcases Classical.axiomOfChoice hV with ⟨L, hL⟩
  have hfwd := hsol ▸ hex.choose_spec.forwardSol_eq_add_intervalIntegral x₀ τ hτ
  rw [hfwd]; congr 1
  simp_rw [intervalIntegral.integral_of_le hτ.1, controlledField_apply]
  refine MeasureTheory.integral_finsetSum _ fun i _ ↦ ?_
  have hVi := (hL i).continuous.comp_continuousOn (continuousOn_trajectory hV x₀ hu)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hVi
  have hprod : IntegrableOn (fun s ↦ u s i • V i (trajectory V t Δt x₀ u s))
      (Icc t (t + Δt)) := by
    refine Integrable.mono' (integrableOn_const (C := max C 0) measure_Icc_lt_top.ne)
      ((aestronglyMeasurable_finitelySwitched hu i).smul
        (hVi.aestronglyMeasurable measurableSet_Icc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [norm_smul, Real.norm_eq_abs, isBinaryPattern_abs_eq (hu.2.1 s hs) i]
    exact (mul_le_mul (isBinaryPattern_le_one (hu.2.1 s hs) i) (hC s hs)
      (norm_nonneg _) zero_le_one).trans (by simp)
  exact hprod.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hτ.2))
/-- Integral formula `ϕ(x₀, Δt, u) = x₀ + ∑_{i=1}^K ∫_t^{t + Δt} u_i(τ) V_i(x(τ)) dτ`. -/
theorem endpointMap_eq_add_sum_integral {V : Fin K → E[n] → E[n]}
    (hV : ∀ i : Fin K, ∃ L : ℝ≥0, LipschitzWith L (V i)) {t Δt : ℝ} (x₀ : E[n])
    {u : ℝ → Fin K → ℝ} (hu : IsFinitelySwitchedBinaryControl t Δt u) :
    endpointMap V t Δt x₀ u =
      x₀ + ∑ i : Fin K, ∫ τ in t..(t + Δt), u τ i • V i (trajectory V t Δt x₀ u τ) :=
  trajectory_eq_add_sum_integral hV x₀ hu ⟨by linarith [hu.1], le_rfl⟩

/-- Right-hand ODE derivative of `trajectory V t Δt x₀ u` at every `τ ∈ [t, t + Δt)`. -/
theorem hasDerivWithinAt_trajectory_Ici {V : Fin K → E[n] → E[n]}
    (hV : ∀ i : Fin K, ∃ L : ℝ≥0, LipschitzWith L (V i)) {t Δt : ℝ} (x₀ : E[n])
    {u : ℝ → Fin K → ℝ} (hu : IsFinitelySwitchedBinaryControl t Δt u)
    {τ : ℝ} (hτ : τ ∈ Ico t (t + Δt)) :
    HasDerivWithinAt (trajectory V t Δt x₀ u)
      (∑ i : Fin K, u τ i • V i (trajectory V t Δt x₀ u τ)) (Ici τ) τ := by
  have hex := exists_caratheodory_controlledField hV hu
  have hsol : trajectory V t Δt x₀ u = hex.choose_spec.forwardSol x₀ := by
    rw [trajectory_def]; exact dite_eq_left_of_eq_true (eq_true hex)
  rcases hu.2.2 with ⟨m, s, w, hs0, hslast, hmono, _, hconst⟩
  have hcov := iUnion_Ico_monotone m s hmono; rw [hs0, hslast] at hcov
  rcases mem_iUnion.mp (hcov.symm ▸ hτ) with ⟨k, hk⟩
  rcases Classical.axiomOfChoice hV with ⟨L, hL⟩
  let proj : ℝ → ℝ := fun r ↦ max t (min (t + Δt) r)
  have hproj_mem : ∀ r, proj r ∈ Icc t (t + Δt) := fun _ ↦
    ⟨le_max_left _ _, max_le (by linarith [hu.1]) (min_le_left _ _)⟩
  have hproj_id : ∀ r ∈ Icc t (t + Δt), proj r = r := fun r hr ↦ by
    simp [proj, min_eq_right hr.2, max_eq_right hr.1]
  let g : ℝ → E[n] := fun r ↦ ∑ i : Fin K, w k i • V i (trajectory V t Δt x₀ u (proj r))
  have hg_cont : Continuous g := by
    have h_each : ∀ i : Fin K, Continuous fun r ↦ w k i • V i (trajectory V t Δt x₀ u (proj r)) :=
      fun i ↦ ((hL i).continuous.comp ((continuousOn_trajectory hV x₀ hu).comp_continuous
        (continuous_const.max (continuous_const.min continuous_id)) hproj_mem)).const_smul (w k i)
    fun_prop
  have hs_succ_le : s k.succ ≤ t + Δt := hslast ▸ hmono (Fin.le_last k.succ)
  have hτ_Icc : τ ∈ Icc t (t + Δt) := ⟨hτ.1, hτ.2.le⟩
  have hint := hsol ▸
    hex.choose_spec.integrableOn_comp (hex.choose_spec.continuousOn_forwardSol x₀)
  have hsub_eq : ∀ r ∈ Ico τ (s k.succ),
      trajectory V t Δt x₀ u r = trajectory V t Δt x₀ u τ + ∫ q in τ..r, g q := by
    intro r hr
    have hr_Icc : r ∈ Icc t (t + Δt) := ⟨hτ.1.trans hr.1, hr.2.le.trans hs_succ_le⟩
    have h1 := hsol ▸ hex.choose_spec.forwardSol_eq_add_intervalIntegral x₀ τ hτ_Icc
    have h2 := hsol ▸ hex.choose_spec.forwardSol_eq_add_intervalIntegral x₀ r hr_Icc
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hτ_Icc.1).mpr
        (hint.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hτ_Icc.2))))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr.1).mpr
        (hint.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc hτ.1 hr_Icc.2))))
    have hcongr : (∫ q in τ..r, controlledField V u q (trajectory V t Δt x₀ u q)) =
        ∫ q in τ..r, g q := by
      refine intervalIntegral.integral_congr_ae ?_; rw [uIoc_of_le hr.1]
      exact Filter.Eventually.of_forall fun q hq ↦ by
        simp [controlledField_apply, g, hconst k q ⟨hk.1.trans hq.1.le, hq.2.trans_lt hr.2⟩,
          hproj_id q ⟨hτ.1.trans hq.1.le, hq.2.trans hr_Icc.2⟩]
    rw [hcongr] at hadj; rw [h2, ← hadj, ← add_assoc, ← h1]
  have hda : HasDerivAt (fun r ↦ trajectory V t Δt x₀ u τ + ∫ q in τ..r, g q) (g τ) τ := by
    simpa using (intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable τ τ)
      (hg_cont.stronglyMeasurableAtFilter volume (𝓝 τ))
      hg_cont.continuousAt).const_add (trajectory V t Δt x₀ u τ)
  have hgτ : g τ = ∑ i : Fin K, u τ i • V i (trajectory V t Δt x₀ u τ) := by
    simp [g, hconst k τ hk, hproj_id τ hτ_Icc]
  have hftc := hgτ ▸ hda.hasDerivWithinAt (s := Ico τ (s k.succ))
  exact (hftc.congr hsub_eq (by simp)).mono_of_mem_nhdsWithin
    (mem_nhdsWithin.mpr ⟨Iio (s k.succ), isOpen_Iio, hk.2, fun _ hr ↦ ⟨hr.2, hr.1⟩⟩)

/-- Uniqueness of continuous right-differentiable trajectories of `(V, u)` on `[t, t + Δt]`. -/
theorem eqOn_trajectory_of_hasDerivWithinAt {V : Fin K → E[n] → E[n]}
    (hV : ∀ i : Fin K, ∃ L : ℝ≥0, LipschitzWith L (V i)) {t Δt : ℝ} {x₀ : E[n]}
    {u : ℝ → Fin K → ℝ} (hu : IsFinitelySwitchedBinaryControl t Δt u)
    {y : ℝ → E[n]} (hy_cont : ContinuousOn y (Icc t (t + Δt))) (hy_init : y t = x₀)
    (hy_deriv : ∀ τ ∈ Ico t (t + Δt),
      HasDerivWithinAt y (∑ i : Fin K, u τ i • V i (y τ)) (Ici τ) τ) :
    EqOn y (trajectory V t Δt x₀ u) (Icc t (t + Δt)) := by
  classical
  rcases Classical.axiomOfChoice hV with ⟨L, hL⟩
  let v : ℝ → E[n] → E[n] := fun τ x ↦ if τ ∈ Icc t (t + Δt) then controlledField V u τ x else 0
  have hv_lip : ∀ τ : ℝ, LipschitzWith (∑ i : Fin K, L i) (v τ) := fun τ ↦ by
    dsimp only [v]; split_ifs with hτ
    · exact lipschitzWith_iff_norm_sub_le.mpr fun x z ↦ by
        simpa [controlledField_apply, NNReal.coe_sum] using
          norm_controlledField_sub_le hL (hu.2.1 τ hτ) x z
    · exact (LipschitzWith.const 0).weaken bot_le
  refine ODE_solution_unique hv_lip hy_cont (fun τ hτ ↦ ?_)
    (continuousOn_trajectory hV x₀ hu) (fun τ hτ ↦ ?_)
    (hy_init.trans (trajectory_init V t Δt x₀ u).symm)
  · simpa only [v, ite_eq_left_iff.mpr fun h ↦ False.elim (h (Ico_subset_Icc_self hτ)),
      controlledField_apply] using hy_deriv τ hτ
  · simpa only [v, ite_eq_left_iff.mpr fun h ↦ False.elim (h (Ico_subset_Icc_self hτ)),
      controlledField_apply] using hasDerivWithinAt_trajectory_Ici hV x₀ hu hτ

end ControlledTrajectories

namespace EmulatingSystem

variable {n K : ℕ}

/-- Controlled trajectory of an `EmulatingSystem`. -/
noncomputable def trajectory (sys : EmulatingSystem n K) (t Δt : ℝ) (x₀ : E[n])
    (u : ℝ → Fin K → ℝ) : ℝ → E[n] :=
  Papers.arxiv_2306_02435.trajectory sys.vectorFields t Δt x₀ u
/-- Definitional unfolding of `EmulatingSystem.trajectory`. -/
theorem trajectory_def (sys : EmulatingSystem n K) :
    sys.trajectory = Papers.arxiv_2306_02435.trajectory sys.vectorFields := (rfl)

/-- Endpoint map of an `EmulatingSystem`. -/
noncomputable def endpointMap (sys : EmulatingSystem n K) (t Δt : ℝ) (x₀ : E[n])
    (u : ℝ → Fin K → ℝ) : E[n] :=
  Papers.arxiv_2306_02435.endpointMap sys.vectorFields t Δt x₀ u
/-- Definitional unfolding of `EmulatingSystem.endpointMap`. -/
theorem endpointMap_def (sys : EmulatingSystem n K) :
    sys.endpointMap = Papers.arxiv_2306_02435.endpointMap sys.vectorFields := (rfl)
/-- Pointwise evaluation of `EmulatingSystem.endpointMap`. -/
@[simp, grind =] theorem endpointMap_apply (sys : EmulatingSystem n K) (t Δt : ℝ) (x₀ : E[n])
    (u : ℝ → Fin K → ℝ) : sys.endpointMap t Δt x₀ u =
      Papers.arxiv_2306_02435.endpointMap sys.vectorFields t Δt x₀ u := (rfl)

/-- Attainable set from `x₀` at time `t` over horizons `τ ∈ [0, Δt]` via admissible controls. -/
def attainableSet (sys : EmulatingSystem n K) (x₀ : E[n]) (t Δt : ℝ) : Set E[n] :=
  { y | ∃ τ ∈ Icc (0 : ℝ) Δt, ∃ u ∈ sys.admissibleControls t τ, y = sys.endpointMap t τ x₀ u }
/-- Definitional unfolding of `EmulatingSystem.attainableSet`. -/
theorem attainableSet_def (sys : EmulatingSystem n K) (x₀ : E[n]) (t Δt : ℝ) :
    sys.attainableSet x₀ t Δt =
      { y | ∃ τ ∈ Icc (0 : ℝ) Δt, ∃ u ∈ sys.admissibleControls t τ,
        y = sys.endpointMap t τ x₀ u } := (rfl)
/-- Membership characterization of `EmulatingSystem.attainableSet`. -/
@[simp, grind =] theorem mem_attainableSet_iff (sys : EmulatingSystem n K) {x₀ y : E[n]}
    {t Δt : ℝ} : y ∈ sys.attainableSet x₀ t Δt ↔
      ∃ τ ∈ Icc (0 : ℝ) Δt, ∃ u ∈ sys.admissibleControls t τ,
        y = sys.endpointMap t τ x₀ u := Iff.rfl

/-- Set of attainable increments from `x₀` at time `t` up to horizon `Δt`. -/
def attainableIncrements (sys : EmulatingSystem n K) (x₀ : E[n]) (t Δt : ℝ) : Set E[n] :=
  { Δx | ∃ τ ∈ Icc (0 : ℝ) Δt, ∃ u ∈ sys.admissibleControls t τ,
    Δx = sys.endpointMap t τ x₀ u - x₀ }
/-- Definitional unfolding of `EmulatingSystem.attainableIncrements`. -/
theorem attainableIncrements_def (sys : EmulatingSystem n K) (x₀ : E[n]) (t Δt : ℝ) :
    sys.attainableIncrements x₀ t Δt =
      { Δx | ∃ τ ∈ Icc (0 : ℝ) Δt, ∃ u ∈ sys.admissibleControls t τ,
        Δx = sys.endpointMap t τ x₀ u - x₀ } := (rfl)
/-- Membership characterization of `EmulatingSystem.attainableIncrements`. -/
@[simp, grind =] theorem mem_attainableIncrements_iff (sys : EmulatingSystem n K) {x₀ Δx : E[n]}
    {t Δt : ℝ} : Δx ∈ sys.attainableIncrements x₀ t Δt ↔
      ∃ τ ∈ Icc (0 : ℝ) Δt, ∃ u ∈ sys.admissibleControls t τ,
        Δx = sys.endpointMap t τ x₀ u - x₀ := Iff.rfl
/-- Translation equivalence between `attainableIncrements` and `attainableSet`. -/
theorem mem_attainableIncrements_iff_add_mem_attainableSet (sys : EmulatingSystem n K)
    {x₀ Δx : E[n]} {t Δt : ℝ} :
    Δx ∈ sys.attainableIncrements x₀ t Δt ↔ x₀ + Δx ∈ sys.attainableSet x₀ t Δt := by
  simp only [mem_attainableIncrements_iff, mem_attainableSet_iff]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h ↦ by rw [h, add_sub_cancel], eq_sub_of_add_eq'⟩
/-- Zero-distortion reproduction of `Δx` over `[0, Δt]` holds iff `Δx ∈ attainableIncrements`. -/
theorem exists_zero_dist_iff_mem_attainableIncrements (sys : EmulatingSystem n K) (x₀ Δx : E[n])
    (t Δt : ℝ) : (∃ τ ∈ Icc (0 : ℝ) Δt, ∃ u ∈ sys.admissibleControls t τ,
      dist Δx (sys.endpointMap t τ x₀ u - x₀) = 0) ↔ Δx ∈ sys.attainableIncrements x₀ t Δt := by
  simp only [dist_eq_zero, mem_attainableIncrements_iff]

end EmulatingSystem

/-! ### 2. Elementary ("One-Hot") Activation Patterns, Flow Composition, and Block Codes -/

section FlowAndUniformCodes

variable {n K : ℕ}

/-- Global autonomous flow `φ_{δt}(x₀)` of a vector field `v` on `ℝ^n`. -/
noncomputable def autonomousFlow (v : E[n] → E[n]) (δt : ℝ) (x₀ : E[n]) : E[n] :=
  ODE.nonautFlowGlobal (fun _ x ↦ v x) 0 x₀ δt
/-- Definitional unfolding of `autonomousFlow`. -/
theorem autonomousFlow_def (v : E[n] → E[n]) (δt : ℝ) (x₀ : E[n]) :
    autonomousFlow v δt x₀ = ODE.nonautFlowGlobal (fun _ x ↦ v x) 0 x₀ δt := (rfl)
/-- Zero-time identity `φ_0(x₀) = x₀` for `autonomousFlow`. -/
@[simp, grind =] theorem autonomousFlow_zero (v : E[n] → E[n]) (x₀ : E[n]) :
    autonomousFlow v 0 x₀ = x₀ := by simp [autonomousFlow_def]
/-- Time derivative of `autonomousFlow` for a globally Lipschitz vector field `v`. -/
theorem hasDerivAt_autonomousFlow {v : E[n] → E[n]} {L : ℝ≥0} (hv : LipschitzWith L v)
    (x₀ : E[n]) (δt : ℝ) :
    HasDerivAt (fun τ ↦ autonomousFlow v τ x₀) (v (autonomousFlow v δt x₀)) δt := by
  have hcont : Continuous (Function.uncurry fun _ : ℝ ↦ v) := hv.continuous.comp continuous_snd
  have hfn : (fun τ ↦ autonomousFlow v τ x₀) = ODE.nonautFlowGlobal (fun _ x ↦ v x) 0 x₀ :=
    funext fun τ ↦ autonomousFlow_def v τ x₀
  rw [hfn, autonomousFlow_def]
  exact ODE.hasDerivAt_nonautFlowGlobal hcont
    (fun _ x y ↦ by simpa [dist_eq_norm] using hv.dist_le_mul x y) 0 x₀ δt
/-- Flow group property `φ_{s + t}(x₀) = φ_t(φ_s(x₀))` for a globally Lipschitz vector field `v`. -/
theorem autonomousFlow_add {v : E[n] → E[n]} {L : ℝ≥0} (hv : LipschitzWith L v) (s t : ℝ)
    (x₀ : E[n]) : autonomousFlow v (s + t) x₀ = autonomousFlow v t (autonomousFlow v s x₀) := by
  have hcont : Continuous (Function.uncurry fun _ : ℝ ↦ v) := hv.continuous.comp continuous_snd
  rw [autonomousFlow_def v t (autonomousFlow v s x₀)]
  refine ODE.eq_nonautFlowGlobal_of_hasDerivAt hcont
    (fun _ x y ↦ by simpa [dist_eq_norm] using hv.dist_le_mul x y)
    (γ := fun τ ↦ autonomousFlow v (s + τ) x₀) (by simp) (fun τ ↦ ?_) t
  simpa [Function.comp_def] using
    (hasDerivAt_autonomousFlow hv x₀ (s + τ)).scomp τ ((hasDerivAt_id' τ).const_add s)

private lemma autonomousFlow_const (c : E[n]) (δt : ℝ) (x₀ : E[n]) :
    autonomousFlow (fun _ ↦ c) δt x₀ = x₀ + δt • c := by
  have hcont : Continuous (Function.uncurry fun _ : ℝ ↦ fun _ : E[n] ↦ c) := continuous_const
  have hsol := ODE.eq_nonautFlowGlobal_of_hasDerivAt hcont
    (fun _ x y ↦ by simp : ∀ _ : ℝ, ∀ x y : E[n], ‖c - c‖ ≤ (0 : ℝ) * ‖x - y‖)
    (γ := fun τ : ℝ ↦ x₀ + τ • c) (by rw [zero_smul, add_zero])
    (fun τ ↦ by simpa using ((hasDerivAt_id' τ).smul_const c).const_add x₀) δt
  simpa [autonomousFlow_def] using hsol.symm

/-- `ℓ₁` norm `∑_{i=1}^K |w_i|` of an activation vector `w : Fin K → ℝ`. -/
def l1NormVec (w : Fin K → ℝ) : ℝ := ∑ i : Fin K, |w i|
/-- Definitional unfolding of `l1NormVec`. -/
theorem l1NormVec_def : l1NormVec (K := K) = fun w ↦ ∑ i : Fin K, |w i| := (rfl)
/-- Pointwise formula for `l1NormVec`. -/
@[simp, grind =] theorem l1NormVec_apply (w : Fin K → ℝ) : l1NormVec w = ∑ i : Fin K, |w i| :=
  (rfl)

/-- An activation vector `w : Fin K → ℝ` is elementary if `w ∈ {0, 1}^K` and `‖w‖₁ ≤ 1`. -/
def IsElementaryActivation (w : Fin K → ℝ) : Prop := IsBinaryPattern w ∧ l1NormVec w ≤ 1
/-- Definitional unfolding of `IsElementaryActivation`. -/
theorem isElementaryActivation_def :
    IsElementaryActivation (K := K) = fun w ↦ IsBinaryPattern w ∧ l1NormVec w ≤ 1 := (rfl)
/-- Equivalence characterization of `IsElementaryActivation`. -/
@[simp] theorem isElementaryActivation_iff {w : Fin K → ℝ} :
    IsElementaryActivation w ↔ IsBinaryPattern w ∧ l1NormVec w ≤ 1 := Iff.rfl
/-- `w` is an elementary activation pattern if and only if `w = 0` or `w = Pi.single i 1`. -/
theorem isElementaryActivation_iff_eq_zero_or_exists_single {w : Fin K → ℝ} :
    IsElementaryActivation w ↔ w = 0 ∨ ∃ i : Fin K, w = Pi.single i 1 := by
  refine ⟨fun ⟨hbin, hl1⟩ ↦ ?_, ?_⟩
  · by_cases hw0 : w = 0
    · exact Or.inl hw0
    · rcases Function.ne_iff.mp hw0 with ⟨i, hi_ne⟩
      have hi1 : w i = 1 := (hbin i).resolve_left hi_ne
      refine Or.inr ⟨i, funext fun j ↦ ?_⟩
      by_cases hji : j = i
      · subst hji; simp [hi1]
      · rw [Pi.single_eq_of_ne hji]; by_contra hj_ne
        have hj1 : w j = 1 := (hbin j).resolve_left hj_ne
        have hpair : |w i| + |w j| ≤ ∑ m : Fin K, |w m| := by
          simpa [Finset.sum_pair (Ne.symm hji)] using Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.subset_univ ({i, j} : Finset (Fin K))) (fun m _ _ ↦ abs_nonneg (w m))
        rw [l1NormVec_apply] at hl1; rw [hi1, hj1] at hpair; norm_num at hpair; linarith
  · rintro (rfl | ⟨i, rfl⟩)
    · simp [IsElementaryActivation, IsBinaryPattern]
    · refine ⟨fun j ↦ by by_cases hji : j = i <;> simp [hji], ?_⟩
      rw [l1NormVec_apply, Finset.sum_eq_single i (fun j _ hji ↦ by simp [Pi.single_eq_of_ne hji])
        (fun hi ↦ False.elim (hi (Finset.mem_univ i)))]; simp

/-- Iterated composition `φ^{(i_N)}_{δt_N} ∘ ⋯ ∘ φ^{(i_1)}_{δt_1}(x₀)` of autonomous flows. -/
noncomputable def composedAutonomousFlow (V : Fin K → E[n] → E[n]) {N : ℕ} (idx : Fin N → Fin K)
    (δt : Fin N → ℝ) (x₀ : E[n]) : E[n] :=
  Fin.foldl N (fun x k ↦ autonomousFlow (V (idx k)) (δt k) x) x₀
/-- Definitional unfolding of `composedAutonomousFlow`. -/
theorem composedAutonomousFlow_def (V : Fin K → E[n] → E[n]) {N : ℕ} (idx : Fin N → Fin K)
    (δt : Fin N → ℝ) (x₀ : E[n]) :
    composedAutonomousFlow V idx δt x₀ =
      Fin.foldl N (fun x k ↦ autonomousFlow (V (idx k)) (δt k) x) x₀ := (rfl)
/-- Empty composition of autonomous flows is the identity. -/
@[simp, grind =] theorem composedAutonomousFlow_zero (V : Fin K → E[n] → E[n])
    (idx : Fin 0 → Fin K) (δt : Fin 0 → ℝ) (x₀ : E[n]) :
    composedAutonomousFlow V idx δt x₀ = x₀ := by simp [composedAutonomousFlow_def]
/-- Stepwise recursion for `composedAutonomousFlow`. -/
@[simp] theorem composedAutonomousFlow_succ (V : Fin K → E[n] → E[n]) {N : ℕ}
    (idx : Fin (N + 1) → Fin K) (δt : Fin (N + 1) → ℝ) (x₀ : E[n]) :
    composedAutonomousFlow V idx δt x₀ =
      autonomousFlow (V (idx (Fin.last N))) (δt (Fin.last N))
        (composedAutonomousFlow V (idx ∘ Fin.castSucc) (δt ∘ Fin.castSucc) x₀) := by
  simp [composedAutonomousFlow_def, Fin.foldl_succ_last]

private lemma finitelySwitched_restrict_Icc {t Δt : ℝ} {u : ℝ → Fin K → ℝ}
    (hu : IsFinitelySwitchedBinaryControl t Δt u) (t₁ Δt₁ : ℝ)
    (hΔt₁ : 0 ≤ Δt₁) (ht₁ : t ≤ t₁) (hend : t₁ + Δt₁ ≤ t + Δt) :
    IsFinitelySwitchedBinaryControl t₁ Δt₁ u := by
  rcases hu with ⟨_, hbin, m, s, w, hs0, hslast, hmono, hwbin, hconst⟩
  let clamp : ℝ → ℝ := fun r ↦ max t₁ (min (t₁ + Δt₁) r)
  have hcm : Monotone clamp := fun _ _ hab ↦ max_le_max_left _ (min_le_min_left _ hab)
  refine ⟨hΔt₁, fun τ hτ ↦ hbin τ (Icc_subset_Icc ht₁ hend hτ), m, clamp ∘ s, w, ?_, ?_,
    hcm.comp hmono, hwbin, ?_⟩
  · dsimp only [Function.comp_apply, clamp]
    rw [hs0, min_eq_right (ht₁.trans (by linarith)), max_eq_left ht₁]
  · dsimp only [Function.comp_apply, clamp]
    rw [hslast, min_eq_left hend, max_eq_right (by linarith)]
  · intro k τ hτ; simp only [Function.comp_apply, clamp] at hτ
    refine hconst k τ ⟨?_, ?_⟩
    · by_cases hlt : t₁ + Δt₁ < s k.castSucc
      · have h1 := hτ.1; have h2 := hτ.2
        rw [min_eq_left hlt.le] at h1
        rw [min_eq_left (hlt.le.trans (hmono k.castSucc_le_succ))] at h2
        linarith [le_max_right t₁ (t₁ + Δt₁), max_le (by linarith : t₁ ≤ t₁ + Δt₁) le_rfl]
      · have h1 := hτ.1; rw [min_eq_right (not_lt.mp hlt)] at h1; exact (le_max_right _ _).trans h1
    · by_cases hgt : s k.succ < t₁
      · have h2 := hτ.2; rw [min_eq_right (hgt.le.trans (by linarith)), max_eq_left hgt.le] at h2
        linarith [hτ.1, le_max_left t₁ (min (t₁ + Δt₁) (s k.castSucc))]
      · by_cases htop : t₁ + Δt₁ ≤ s k.succ
        · exact (hτ.2.trans_le (max_le (by linarith) (min_le_left _ _))).trans_le htop
        · have h2 := hτ.2
          rwa [min_eq_right (not_le.mp htop).le, max_eq_right (not_lt.mp hgt)] at h2

private lemma endpointMap_add_horizon {V : Fin K → E[n] → E[n]}
    (hV : ∀ i : Fin K, ∃ L : ℝ≥0, LipschitzWith L (V i)) {t Δt₁ Δt₂ : ℝ}
    (h₁ : 0 ≤ Δt₁) (h₂ : 0 ≤ Δt₂) (x₀ : E[n]) {u : ℝ → Fin K → ℝ}
    (hu : IsFinitelySwitchedBinaryControl t (Δt₁ + Δt₂) u) :
    endpointMap V t (Δt₁ + Δt₂) x₀ u =
      endpointMap V (t + Δt₁) Δt₂ (endpointMap V t Δt₁ x₀ u) u := by
  have hu₁ := finitelySwitched_restrict_Icc hu t Δt₁ h₁ le_rfl (by linarith)
  have hu₂ := finitelySwitched_restrict_Icc hu (t + Δt₁) Δt₂ h₂ (by linarith) (by linarith)
  have hx₁ := eqOn_trajectory_of_hasDerivWithinAt (x₀ := x₀) hV hu₁
    ((continuousOn_trajectory hV x₀ hu).mono (Icc_subset_Icc_right (by linarith)))
    (trajectory_init V t (Δt₁ + Δt₂) x₀ u) fun _ hτ ↦
      hasDerivWithinAt_trajectory_Ici hV x₀ hu ⟨hτ.1, hτ.2.trans_le (by linarith)⟩
  have hx₂ := eqOn_trajectory_of_hasDerivWithinAt hV hu₂
    ((continuousOn_trajectory hV x₀ hu).mono (Icc_subset_Icc (by linarith) (by linarith)))
    (hx₁ ⟨by linarith, le_rfl⟩) fun _ hτ ↦
      hasDerivWithinAt_trajectory_Ici hV x₀ hu ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  simpa [endpointMap_apply, add_assoc] using hx₂ ⟨by linarith, le_rfl⟩

private lemma endpointMap_const_single {V : Fin K → E[n] → E[n]}
    (hV : ∀ i : Fin K, ∃ L : ℝ≥0, LipschitzWith L (V i)) {t δt : ℝ} (hδt : 0 ≤ δt) (i : Fin K)
    (x₀ : E[n]) {u : ℝ → Fin K → ℝ} (hu : IsFinitelySwitchedBinaryControl t δt u)
    (hsingle : ∀ τ ∈ Ico t (t + δt), u τ = Pi.single i 1) :
    endpointMap V t δt x₀ u = autonomousFlow (V i) δt x₀ := by
  rcases hV i with ⟨L, hL⟩
  let γ : ℝ → E[n] := fun τ ↦ autonomousFlow (V i) (τ - t) x₀
  have hγ_deriv : ∀ τ : ℝ, HasDerivAt γ (V i (γ τ)) τ := fun τ ↦ by
    simpa [γ, Function.comp_def] using
      (hasDerivAt_autonomousFlow hL x₀ (τ - t)).scomp τ ((hasDerivAt_id' τ).sub_const t)
  have heq := eqOn_trajectory_of_hasDerivWithinAt (x₀ := x₀) hV hu
    (fun τ _ ↦ (hγ_deriv τ).continuousAt.continuousWithinAt) (by simp [γ]) fun τ hτ ↦ by
      rw [hsingle τ hτ, Finset.sum_eq_single i (fun j _ hji ↦ by simp [Pi.single_eq_of_ne hji])
        (fun hi ↦ False.elim (hi (Finset.mem_univ i))), Pi.single_eq_same, one_smul]
      exact (hγ_deriv τ).hasDerivWithinAt
  simpa [γ, endpointMap_apply] using (heq ⟨by linarith, le_rfl⟩).symm

/-- Flow-composition formula for piecewise one-hot binary controls on `[t, t + Δt]`. -/
theorem endpointMap_piecewiseOneHot_eq_composedAutonomousFlow
    {V : Fin K → E[n] → E[n]} (hV : ∀ i : Fin K, ∃ L : ℝ≥0, LipschitzWith L (V i)) :
    ∀ {N : ℕ} {t Δt : ℝ} (x₀ : E[n]) {u : ℝ → Fin K → ℝ}
      (s : Fin (N + 1) → ℝ) (idx : Fin N → Fin K),
      (∀ τ ∈ Icc t (t + Δt), IsBinaryPattern (u τ)) →
      s 0 = t → s (Fin.last N) = t + Δt → Monotone s →
      (∀ k : Fin N, ∀ τ ∈ Ico (s k.castSucc) (s k.succ), u τ = Pi.single (idx k) 1) →
      endpointMap V t Δt x₀ u =
        composedAutonomousFlow V idx (fun k ↦ s k.succ - s k.castSucc) x₀
  | 0, _, Δt, _, _, s, _, _, hs0, hslast, _, _ => by
    obtain rfl : Δt = 0 := by have h : s 0 = s (Fin.last 0) := rfl; linarith
    simp
  | N + 1, t, Δt, x₀, u, s, idx, hbin, hs0, hslast, hmono, hconst => by
    let Δt₁ : ℝ := s (Fin.castSucc (Fin.last N)) - t
    let Δt₂ : ℝ := s (Fin.last (N + 1)) - s (Fin.castSucc (Fin.last N))
    have h₁ : 0 ≤ Δt₁ := by dsimp [Δt₁]; rw [← hs0]; exact sub_nonneg.mpr (hmono (Fin.zero_le _))
    have h₂ : 0 ≤ Δt₂ := sub_nonneg.mpr (hmono (Fin.castSucc_le_succ (Fin.last N)))
    have hsum_Δt : Δt = Δt₁ + Δt₂ := by dsimp [Δt₁, Δt₂]; linarith
    have hu_fin : IsFinitelySwitchedBinaryControl t (Δt₁ + Δt₂) u := by
      rw [← hsum_Δt]; exact ⟨by linarith, hbin, N + 1, s, fun k ↦ Pi.single (idx k) 1, hs0, hslast,
        hmono, fun k j ↦ by by_cases hjk : j = idx k <;> simp [hjk], hconst⟩
    have hs_mid : t + Δt₁ = s (Fin.castSucc (Fin.last N)) := by dsimp [Δt₁]; ring
    rw [hsum_Δt, endpointMap_add_horizon hV h₁ h₂ x₀ hu_fin]
    have ih := endpointMap_piecewiseOneHot_eq_composedAutonomousFlow hV x₀
      (s ∘ Fin.castSucc) (idx ∘ Fin.castSucc)
      (fun τ hτ ↦ hbin τ ⟨hτ.1, hτ.2.trans (by linarith)⟩) hs0 hs_mid.symm
      (hmono.comp fun _ _ hab ↦ Fin.castSucc_le_castSucc_iff.mpr hab)
      (fun k τ hτ ↦ hconst k.castSucc τ hτ)
    have hlast := endpointMap_const_single hV h₂ (idx (Fin.last N)) (endpointMap V t Δt₁ x₀ u)
      (finitelySwitched_restrict_Icc hu_fin (t + Δt₁) Δt₂ h₂ (by linarith) (by linarith))
      fun τ hτ ↦ hconst (Fin.last N) τ ⟨by linarith [hτ.1], by rw [Fin.succ_last]; linarith [hτ.2]⟩
    rw [hlast, ih, composedAutonomousFlow_succ]
    have heq_δt₂ : Δt₂ = s (Fin.last N).succ - s (Fin.last N).castSucc := by simp [Δt₂]
    rw [heq_δt₂]; rfl

/-- Uniform switching grid `t + k * (Δt / N)` for `k ∈ {0, …, N}`. -/
noncomputable def uniformSwitchTimes (t Δt : ℝ) (N : ℕ) (k : Fin (N + 1)) : ℝ :=
  t + (k.val : ℝ) * (Δt / N)
/-- Definitional unfolding of `uniformSwitchTimes`. -/
theorem uniformSwitchTimes_def (t Δt : ℝ) (N : ℕ) (k : Fin (N + 1)) :
    uniformSwitchTimes t Δt N k = t + (k.val : ℝ) * (Δt / N) := (rfl)
/-- Piecewise-constant one-hot control switching uniformly on `[t + k Δt/N, t + (k+1) Δt/N)`. -/
noncomputable def uniformSwitchControl (t Δt : ℝ) {N : ℕ} (idx : Fin N → Fin K) (τ : ℝ) :
    Fin K → ℝ :=
  @dite _ (∃ k : Fin N,
      τ ∈ Ico (uniformSwitchTimes t Δt N k.castSucc) (uniformSwitchTimes t Δt N k.succ))
    (Classical.propDecidable _) (fun h ↦ Pi.single (idx h.choose) 1) (fun _ ↦ 0)
/-- Definitional unfolding of `uniformSwitchControl`. -/
theorem uniformSwitchControl_def (t Δt : ℝ) {N : ℕ} (idx : Fin N → Fin K) (τ : ℝ) :
    uniformSwitchControl t Δt idx τ =
      @dite _ (∃ k : Fin N,
          τ ∈ Ico (uniformSwitchTimes t Δt N k.castSucc) (uniformSwitchTimes t Δt N k.succ))
        (Classical.propDecidable _) (fun h ↦ Pi.single (idx h.choose) 1) (fun _ ↦ 0) := (rfl)
private lemma monotone_uniformSwitchTimes (t : ℝ) {Δt : ℝ} (hΔt : 0 ≤ Δt) (N : ℕ) :
    Monotone (uniformSwitchTimes t Δt N) := fun _ _ hab ↦ add_le_add_right
  (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab) (div_nonneg hΔt (Nat.cast_nonneg N))) t
private lemma uniformSwitchControl_eq_single (t : ℝ) {Δt : ℝ} {N : ℕ} (hΔt : 0 ≤ Δt)
    (idx : Fin N → Fin K) (k : Fin N) {τ : ℝ}
    (hτ : τ ∈ Ico (uniformSwitchTimes t Δt N k.castSucc) (uniformSwitchTimes t Δt N k.succ)) :
    uniformSwitchControl t Δt idx τ = Pi.single (idx k) 1 := by
  have hex : ∃ j : Fin N,
      τ ∈ Ico (uniformSwitchTimes t Δt N j.castSucc) (uniformSwitchTimes t Δt N j.succ) := ⟨k, hτ⟩
  rw [uniformSwitchControl_def, dite_eq_left_of_eq_true (eq_true hex)]
  have hk_eq : hex.choose = k := by
    by_contra hne
    exact Set.disjoint_left.mp (pairwise_disjoint_Ico_monotone
      (monotone_uniformSwitchTimes t hΔt N) hne) hex.choose_spec hτ
  rw [hk_eq]
/-- Every uniform `N`-switching one-hot control (`0 < N`, `0 ≤ Δt`) is finitely-switched binary. -/
theorem isFinitelySwitchedBinaryControl_uniformSwitchControl (t : ℝ) {Δt : ℝ} {N : ℕ} (hN : 0 < N)
    (hΔt : 0 ≤ Δt) (idx : Fin N → Fin K) :
    IsFinitelySwitchedBinaryControl t Δt (uniformSwitchControl t Δt idx) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hbin : ∀ τ : ℝ, IsBinaryPattern (uniformSwitchControl t Δt idx τ) := fun τ ↦ by
    rw [uniformSwitchControl_def]; split_ifs with h
    · exact (isElementaryActivation_iff_eq_zero_or_exists_single.mpr (Or.inr ⟨_, rfl⟩)).1
    · exact fun _ ↦ Or.inl rfl
  refine ⟨hΔt, fun τ _ ↦ hbin τ, N, uniformSwitchTimes t Δt N, fun k ↦ Pi.single (idx k) 1,
    by simp [uniformSwitchTimes_def], by simp [uniformSwitchTimes_def, mul_div_cancel₀ _ hN_ne],
    monotone_uniformSwitchTimes t hΔt N, fun k i ↦ by by_cases hi : i = idx k <;> simp [hi],
    fun k _ hτ ↦ uniformSwitchControl_eq_single t hΔt idx k hτ⟩
/-- Uniform-switching endpoint map reduces to `N`-fold composition of `Δt / N` autonomous flows. -/
theorem endpointMap_uniformSwitchControl {V : Fin K → E[n] → E[n]}
    (hV : ∀ i : Fin K, ∃ L : ℝ≥0, LipschitzWith L (V i)) {t Δt : ℝ} {N : ℕ} (hN : 0 < N)
    (hΔt : 0 ≤ Δt) (x₀ : E[n]) (idx : Fin N → Fin K) :
    endpointMap V t Δt x₀ (uniformSwitchControl t Δt idx) =
      composedAutonomousFlow V idx (fun _ ↦ Δt / N) x₀ := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hu := isFinitelySwitchedBinaryControl_uniformSwitchControl t hN hΔt idx
  have hstep : (fun k : Fin N ↦
      uniformSwitchTimes t Δt N k.succ - uniformSwitchTimes t Δt N k.castSucc) =
      fun _ ↦ Δt / N := funext fun k ↦ by
    simp only [uniformSwitchTimes_def, Fin.val_succ, Fin.val_castSucc, Nat.cast_add,
      Nat.cast_one]; ring
  rw [← hstep]
  exact endpointMap_piecewiseOneHot_eq_composedAutonomousFlow hV x₀ (uniformSwitchTimes t Δt N)
    idx hu.2.1 (by simp [uniformSwitchTimes_def])
    (by simp [uniformSwitchTimes_def, mul_div_cancel₀ _ hN_ne])
    (monotone_uniformSwitchTimes t hΔt N)
    fun k _ hτ ↦ uniformSwitchControl_eq_single t hΔt idx k hτ

/-- Increment decompressor `g(i_1, …, i_N) = φ^{(i_N)}_{Δt/N} ∘ ⋯ ∘ φ^{(i_1)}_{Δt/N}(x₀) - x₀`. -/
noncomputable def uniformFlowDecompressor (V : Fin K → E[n] → E[n]) (Δt : ℝ) (x₀ : E[n]) {N : ℕ}
    (idx : Fin N → Fin K) : E[n] :=
  composedAutonomousFlow V idx (fun _ ↦ Δt / N) x₀ - x₀
/-- Definitional unfolding of `uniformFlowDecompressor`. -/
theorem uniformFlowDecompressor_def (V : Fin K → E[n] → E[n]) (Δt : ℝ) (x₀ : E[n]) {N : ℕ} :
    uniformFlowDecompressor V Δt x₀ (N := N) =
      fun idx ↦ composedAutonomousFlow V idx (fun _ ↦ Δt / N) x₀ - x₀ := (rfl)
/-- Pointwise evaluation of `uniformFlowDecompressor`. -/
@[simp, grind =] theorem uniformFlowDecompressor_apply (V : Fin K → E[n] → E[n]) (Δt : ℝ)
    (x₀ : E[n]) {N : ℕ} (idx : Fin N → Fin K) :
    uniformFlowDecompressor V Δt x₀ idx =
      composedAutonomousFlow V idx (fun _ ↦ Δt / N) x₀ - x₀ := (rfl)
/-- Every codeword of `uniformFlowDecompressor` lies in `sys.attainableIncrements x₀ t Δt` when
uniform `N`-switching controls are admissible. -/
theorem uniformFlowDecompressor_mem_attainableIncrements (sys : EmulatingSystem n K)
    {t Δt : ℝ} {N : ℕ} (hN : 0 < N) (hΔt : 0 ≤ Δt) (x₀ : E[n]) (idx : Fin N → Fin K)
    (hadm : uniformSwitchControl t Δt idx ∈ sys.admissibleControls t Δt) :
    uniformFlowDecompressor sys.vectorFields Δt x₀ idx ∈ sys.attainableIncrements x₀ t Δt :=
  ⟨Δt, ⟨hΔt, le_rfl⟩, uniformSwitchControl t Δt idx, hadm, by
    rw [EmulatingSystem.endpointMap_apply,
      endpointMap_uniformSwitchControl sys.lipschitz_vectorFields hN hΔt x₀ idx,
      uniformFlowDecompressor_apply]⟩
/-- `(K^N, L)` block source code encoding an entire `L`-block of increments into `[K]^N`. -/
noncomputable def uniformSwitchingBlockCode {N L : ℕ} (enc : (Fin L → E[n]) → (Fin N → Fin K))
    (dec : (Fin N → Fin K) → (Fin L → E[n])) (henc : Measurable enc) :
    BlockSourceCode E[n] E[n] (K ^ N) L :=
  let e : (Fin N → Fin K) ≃ Fin (K ^ N) := Fintype.equivOfCardEq (by simp)
  { encode := ⇑e ∘ enc
    decode c := dec (e.symm c)
    measurable_encode := Measurable.of_discrete.comp henc }
/-- Code rate of a `(K^N, L)` `uniformSwitchingBlockCode` is `(N / L) * log_2(K)` bits/symbol. -/
theorem uniformSwitchingBlockCode_rateBits {N L : ℕ} (enc : (Fin L → E[n]) → (Fin N → Fin K))
    (dec : (Fin N → Fin K) → (Fin L → E[n])) (henc : Measurable enc) :
    (uniformSwitchingBlockCode enc dec henc).rateBits = ((N : ℝ) / L) * Real.logb 2 K := by
  rw [BlockSourceCode.rateBits_def, Nat.cast_pow, Real.logb, Real.log_pow,
    Real.logb]; ring
/-- Coordinatewise `L`-block extension `(f^L, g^L)` on `([K]^N)^L` (`M = (K^N)^L` codewords). -/
noncomputable def productUniformSwitchingBlockCode (V : Fin K → E[n] → E[n]) (Δt : ℝ) (x₀ : E[n])
    {N : ℕ} (L : ℕ) (f : E[n] → (Fin N → Fin K)) (hf : Measurable f) :
    BlockSourceCode E[n] E[n] ((K ^ N) ^ L) L :=
  let e : (Fin L → Fin N → Fin K) ≃ Fin ((K ^ N) ^ L) := Fintype.equivOfCardEq (by simp)
  { encode := ⇑e ∘ fun x j ↦ f (x j)
    decode c j := uniformFlowDecompressor V Δt x₀ (e.symm c j)
    measurable_encode :=
      Measurable.of_discrete.comp (Measurable.of_eval fun j ↦ hf.comp (measurable_pi_apply j)) }
/-- Coordinatewise reconstruction formula for `productUniformSwitchingBlockCode`. -/
@[simp, grind =] theorem productUniformSwitchingBlockCode_reconstruct (V : Fin K → E[n] → E[n])
    (Δt : ℝ) (x₀ : E[n]) {N : ℕ} (L : ℕ) (f : E[n] → (Fin N → Fin K)) (hf : Measurable f)
    (x : Fin L → E[n]) (j : Fin L) :
    (productUniformSwitchingBlockCode V Δt x₀ L f hf).reconstruct x j =
      uniformFlowDecompressor V Δt x₀ (f (x j)) := by
  simp [productUniformSwitchingBlockCode, BlockSourceCode.reconstruct_apply]
/-- For `0 < L`, `productUniformSwitchingBlockCode` has rate `N * log_2(K)` bits/symbol. -/
theorem productUniformSwitchingBlockCode_rateBits (V : Fin K → E[n] → E[n]) (Δt : ℝ) (x₀ : E[n])
    {N L : ℕ} (hL : 0 < L) (f : E[n] → (Fin N → Fin K)) (hf : Measurable f) :
    (productUniformSwitchingBlockCode V Δt x₀ L f hf).rateBits = (N : ℝ) * Real.logb 2 K := by
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  rw [BlockSourceCode.rateBits_def, Nat.cast_pow, Nat.cast_pow, Real.logb,
    Real.log_pow, Real.log_pow, Real.logb]
  field_simp [hL_ne]

end FlowAndUniformCodes

/-- Genuine counterexample separating coordinatewise `((K^N)^L, L)` extensions from `(K^N, L)`
block source codes at `n = 1, K = 2, N = 1, L = 2`. -/
theorem uniformSwitching_rate_counterexample :
    ∃ (V : Fin 2 → E[1] → E[1]) (μ : Measure E[1]) (_ : IsProbabilityMeasure μ)
      (f : E[1] → (Fin 1 → Fin 2)) (hf : Measurable f),
      (∀ i, LipschitzWith 0 (V i)) ∧
      (productUniformSwitchingBlockCode V 1 0 2 f hf).IsAdmissible
        μ (fun x y ↦ ‖x - y‖ ^ 2) 0 ∧
      (productUniformSwitchingBlockCode V 1 0 2 f hf).rateBits = 1 ∧
      ∀ C : BlockSourceCode E[1] E[1] (2 ^ 1) 2,
        ¬ C.IsAdmissible μ (fun x y ↦ ‖x - y‖ ^ 2) 0 := by
  classical
  let e1 : E[1] := EuclideanSpace.single 0 1
  have he1_norm : ‖e1‖ = 1 := by simp [e1]
  have he1_ne : e1 ≠ 0 := fun h ↦ by simp [h] at he1_norm
  let V : Fin 2 → E[1] → E[1] := fun i _ ↦ if i = 0 then 0 else e1
  let μ : Measure E[1] := (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac e1
  have hμ_prob : IsProbabilityMeasure μ := ⟨by simp [μ, ENNReal.inv_two_add_inv_two]⟩
  let f : E[1] → (Fin 1 → Fin 2) := fun x _ ↦ if x = 0 then 0 else 1
  have hf : Measurable f :=
    Measurable.of_eval fun _ ↦ measurable_const.ite (measurableSet_singleton 0) measurable_const
  let ρ : E[1] → E[1] → ℝ := fun x y ↦ ‖x - y‖ ^ 2
  have hmeas_ρ : Measurable fun p : E[1] × E[1] ↦ ENNReal.ofReal (ρ p.1 p.2) :=
    ENNReal.measurable_ofReal.comp ((continuous_fst.sub continuous_snd).norm.pow 2).measurable
  refine ⟨V, μ, hμ_prob, f, hf, fun _ ↦ LipschitzWith.const _, ?_, ?_, ?_⟩
  · rw [BlockSourceCode.isAdmissible_iff,
      BlockSourceCode.expectedDistortion_def, ENNReal.ofReal_zero,
      nonpos_iff_eq_zero]
    have hsum_zero : ∀ j : Fin 2, expectedDistortion ρ
        ((Measure.pi fun _ : Fin 2 ↦ μ).map fun x ↦
          (x j, (productUniformSwitchingBlockCode V 1 0 2 f hf).reconstruct x j)) = 0 := by
      intro j
      have hmp : Measurable fun x : Fin 2 → E[1] ↦
          (x j, (productUniformSwitchingBlockCode V 1 0 2 f hf).reconstruct x j) :=
        (measurable_pi_apply j).prodMk ((measurable_pi_apply j).comp
          (productUniformSwitchingBlockCode V 1 0 2 f hf).measurable_reconstruct)
      rw [expectedDistortion_def, lintegral_map hmeas_ρ hmp]
      have hae_μ : ∀ᵐ z ∂μ, z = 0 ∨ z = e1 := by rw [ae_iff]; simp [μ, not_or]
      have hae : ∀ᵐ x ∂Measure.pi (fun _ : Fin 2 ↦ μ), x j = 0 ∨ x j = e1 :=
        (MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ μ) j).quasiMeasurePreserving.ae
          hae_μ
      refine (lintegral_eq_zero_iff (hmeas_ρ.comp hmp)).mpr ?_
      filter_upwards [hae] with x hx
      rcases hx with h | h <;> simp [h, he1_ne, f, V, autonomousFlow_const, ρ]
    rw [Fin.sum_univ_two, hsum_zero 0, hsum_zero 1]; simp
  · rw [productUniformSwitchingBlockCode_rateBits V 1 0 (by decide) f hf]; norm_num
  · intro C hAdm
    rw [BlockSourceCode.isAdmissible_iff, ENNReal.ofReal_zero,
      nonpos_iff_eq_zero, BlockSourceCode.expectedDistortion_def] at hAdm
    let emb : (Fin 2 → Bool) → (Fin 2 → E[1]) := fun b j ↦ if b j then e1 else 0
    obtain ⟨b₁, b₂, hb_ne, henc_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun b ↦ C.encode (emb b)) (by decide : Fintype.card (Fin (2 ^ 1)) < Fintype.card _)
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hb_ne
    have hemb_ne : emb b₁ j₀ ≠ emb b₂ j₀ := by
      cases h1 : b₁ j₀ <;> cases h2 : b₂ j₀ <;>
        simp [emb, h1, h2, he1_ne, he1_ne.symm] at hj₀ ⊢
    have hrec_eq : C.reconstruct (emb b₁) j₀ = C.reconstruct (emb b₂) j₀ := by
      simp [BlockSourceCode.reconstruct_apply, henc_eq]
    obtain ⟨b₀, hb₀_ne⟩ : ∃ b₀, emb b₀ j₀ ≠ C.reconstruct (emb b₀) j₀ :=
      if h : emb b₁ j₀ = C.reconstruct (emb b₁) j₀ then
        ⟨b₂, fun h2 ↦ hemb_ne (h.trans (hrec_eq.trans h2.symm))⟩
      else ⟨b₁, h⟩
    have hsing_pos : 0 < (Measure.pi fun _ : Fin 2 ↦ μ) {emb b₀} := by
      rw [Measure.pi_singleton, Fin.prod_univ_two]
      have hc : ∀ j : Fin 2, 0 < μ {emb b₀ j} := fun j ↦ by
        dsimp only [emb]; cases b₀ j <;>
          simp [μ, Measure.dirac_apply' _ (MeasurableSingletonClass.measurableSet_singleton _)]
      exact ENNReal.mul_pos (hc 0).ne' (hc 1).ne'
    have hmp : Measurable fun x : Fin 2 → E[1] ↦ (x j₀, C.reconstruct x j₀) :=
      (measurable_pi_apply j₀).prodMk ((measurable_pi_apply j₀).comp C.measurable_reconstruct)
    have hj₀_pos : 0 < expectedDistortion ρ
        ((Measure.pi fun _ : Fin 2 ↦ μ).map fun x ↦ (x j₀, C.reconstruct x j₀)) := by
      rw [expectedDistortion_def, lintegral_map hmeas_ρ hmp]
      refine (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr
        (sq_pos_of_pos (norm_sub_pos_iff.mpr hb₀_ne))).ne' hsing_pos.ne').trans_le ?_
      rw [← lintegral_indicator_const (MeasurableSingletonClass.measurableSet_singleton (emb b₀))
        (ENNReal.ofReal (ρ (emb b₀ j₀) (C.reconstruct (emb b₀) j₀)))]
      exact lintegral_mono fun x ↦ by by_cases hx : x = emb b₀ <;> simp [hx]
    have hsum_zero := (mul_eq_zero.mp hAdm).resolve_left
      (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top 2))
    rw [Fin.sum_univ_two] at hsum_zero
    fin_cases j₀
    · exact hj₀_pos.ne' (add_eq_zero.mp hsum_zero).1
    · exact hj₀_pos.ne' (add_eq_zero.mp hsum_zero).2

/-! ### 3. Constant Vector Field Approximations, Simplex Decompression, and Weak Compositions -/

section ConstantVectorFields

variable {n K : ℕ}

/-- Emulating system of `K` constant vector fields with all finitely-switched binary controls. -/
def constEmulatingSystem (v : Fin K → E[n]) : EmulatingSystem n K where
  vectorFields i _ := v i
  lipschitz_vectorFields i := ⟨0, LipschitzWith.const (v i)⟩
  admissibleControls t Δt := { u | IsFinitelySwitchedBinaryControl t Δt u }
  admissible_finitelySwitched hu := hu

/-- Emulating system of `K` constant vector fields restricted to elementary controls. -/
def elementaryConstEmulatingSystem (v : Fin K → E[n]) : EmulatingSystem n K where
  vectorFields i _ := v i
  lipschitz_vectorFields i := ⟨0, LipschitzWith.const (v i)⟩
  admissibleControls t Δt :=
    { u | IsFinitelySwitchedBinaryControl t Δt u ∧
        ∀ τ ∈ Ico t (t + Δt), IsElementaryActivation (u τ) }
  admissible_finitelySwitched hu := hu.1

/-- Dwell time `δt_i = ∫_t^{t + Δt} u_i(τ) dτ` spent activating vector field `V_i`. -/
noncomputable def dwellTime (u : ℝ → Fin K → ℝ) (t Δt : ℝ) (i : Fin K) : ℝ :=
  ∫ τ in t..(t + Δt), u τ i
/-- Definitional unfolding of `dwellTime`. -/
theorem dwellTime_def (u : ℝ → Fin K → ℝ) (t Δt : ℝ) :
    dwellTime u t Δt = fun i ↦ ∫ τ in t..(t + Δt), u τ i := (rfl)
/-- Evaluation of `dwellTime`. -/
@[simp, grind =] theorem dwellTime_apply (u : ℝ → Fin K → ℝ) (t Δt : ℝ) (i : Fin K) :
    dwellTime u t Δt i = ∫ τ in t..(t + Δt), u τ i := (rfl)
/-- Total dwell time `Z(t) = ∑_{i=1}^K δt_i` across all `K` source vector fields. -/
noncomputable def totalDwellTime (u : ℝ → Fin K → ℝ) (t Δt : ℝ) : ℝ :=
  ∑ i : Fin K, dwellTime u t Δt i
/-- Definitional unfolding of `totalDwellTime`. -/
theorem totalDwellTime_def (u : ℝ → Fin K → ℝ) :
    totalDwellTime u = fun t Δt ↦ ∑ i : Fin K, dwellTime u t Δt i := (rfl)
/-- Pointwise formula for `totalDwellTime`. -/
@[simp, grind =] theorem totalDwellTime_apply (u : ℝ → Fin K → ℝ) (t Δt : ℝ) :
    totalDwellTime u t Δt = ∑ i : Fin K, dwellTime u t Δt i := (rfl)
/-- Constant vector field endpoint increment equals `∑_{i=1}^K δt_i V_i`. -/
theorem endpointMap_const_sub_eq_sum_dwellTime (v : Fin K → E[n]) {t Δt : ℝ} (x₀ : E[n])
    {u : ℝ → Fin K → ℝ} (hu : IsFinitelySwitchedBinaryControl t Δt u) :
    endpointMap (fun i _ ↦ v i) t Δt x₀ u - x₀ = ∑ i : Fin K, dwellTime u t Δt i • v i := by
  rw [endpointMap_eq_add_sum_integral (fun i ↦ ⟨0, LipschitzWith.const (v i)⟩) x₀ hu,
    add_sub_cancel_left]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dwellTime_apply, intervalIntegral.integral_of_le (by linarith [hu.1]),
    intervalIntegral.integral_of_le (by linarith [hu.1]), integral_smul_const]
/-- Nonnegativity `0 ≤ dwellTime u t Δt i` for any finitely-switched binary control. -/
theorem dwellTime_nonneg {t Δt : ℝ} {u : ℝ → Fin K → ℝ}
    (hu : IsFinitelySwitchedBinaryControl t Δt u) (i : Fin K) : 0 ≤ dwellTime u t Δt i :=
  intervalIntegral.integral_nonneg (by linarith [hu.1]) fun τ hτ ↦
    isBinaryPattern_nonneg (hu.2.1 τ hτ) i
/-- Coordinate upper bound `dwellTime u t Δt i ≤ Δt` for any finitely-switched binary control. -/
theorem dwellTime_le {t Δt : ℝ} {u : ℝ → Fin K → ℝ}
    (hu : IsFinitelySwitchedBinaryControl t Δt u) (i : Fin K) : dwellTime u t Δt i ≤ Δt := by
  have hint := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [hu.1])).mpr
    ((integrableOn_finitelySwitched hu i).mono_set Ioc_subset_Icc_self)
  exact (intervalIntegral.integral_mono_on (by linarith [hu.1]) hint intervalIntegrable_const
    fun τ hτ ↦ isBinaryPattern_le_one (hu.2.1 τ hτ) i).trans (by simp)
/-- Nonnegativity `0 ≤ totalDwellTime u t Δt`. -/
theorem totalDwellTime_nonneg {t Δt : ℝ} {u : ℝ → Fin K → ℝ}
    (hu : IsFinitelySwitchedBinaryControl t Δt u) : 0 ≤ totalDwellTime u t Δt :=
  Finset.sum_nonneg fun i _ ↦ dwellTime_nonneg hu i
/-- Sharp general binary-control bound `totalDwellTime u t Δt ≤ K * Δt`. -/
theorem totalDwellTime_le_card_mul {t Δt : ℝ} {u : ℝ → Fin K → ℝ}
    (hu : IsFinitelySwitchedBinaryControl t Δt u) : totalDwellTime u t Δt ≤ K * Δt :=
  (Finset.sum_le_sum fun i _ ↦ dwellTime_le hu i).trans (by simp)
/-- Under elementary binary controls, `totalDwellTime u t Δt ≤ Δt`. -/
theorem totalDwellTime_le_of_elementary {t Δt : ℝ} {u : ℝ → Fin K → ℝ}
    (hu : IsFinitelySwitchedBinaryControl t Δt u)
    (helem : ∀ τ ∈ Ico t (t + Δt), IsElementaryActivation (u τ)) :
    totalDwellTime u t Δt ≤ Δt := by
  have hle : t ≤ t + Δt := by linarith [hu.1]
  simp only [totalDwellTime_apply, dwellTime_apply, intervalIntegral.integral_of_le hle]
  rw [← MeasureTheory.integral_finsetSum _ fun i _ ↦
    (integrableOn_finitelySwitched hu i).mono_set Ioc_subset_Icc_self]
  have hae_ne : ∀ᵐ τ ∂volume.restrict (Ioc t (t + Δt)), τ ≠ t + Δt := by
    rw [ae_iff, Measure.restrict_apply' measurableSet_Ioc]
    exact measure_mono_null (fun τ hτ ↦ by
      simp only [mem_inter_iff, mem_ofPred_eq, not_not] at hτ; exact hτ.1) (measure_singleton _)
  refine (integral_mono_ae (MeasureTheory.integrable_finsetSum _ fun i _ ↦
    (integrableOn_finitelySwitched hu i).mono_set Ioc_subset_Icc_self)
    (integrableOn_const (C := (1 : ℝ)) measure_Ioc_lt_top.ne) ?_).trans
    (by rw [← intervalIntegral.integral_of_le hle]; simp)
  filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_ne] with τ hτ hne
  have hτ_Ico : τ ∈ Ico t (t + Δt) := ⟨hτ.1.le, lt_of_le_of_ne hτ.2 hne⟩
  have hl1 := (helem τ hτ_Ico).2; rw [l1NormVec_apply] at hl1
  exact (Finset.sum_congr rfl fun i _ ↦
    (isBinaryPattern_abs_eq (hu.2.1 τ (Ico_subset_Icc_self hτ_Ico)) i).symm) ▸ hl1

/-- Simplex decompressor `g(p, Z) = Z ∑_{i=1}^K p_i V_i`. -/
def simplexDecompressor (v : Fin K → E[n]) (p : Fin K → ℝ) (Z : ℝ) : E[n] :=
  Z • ∑ i : Fin K, p i • v i
/-- Definitional unfolding of `simplexDecompressor`. -/
theorem simplexDecompressor_def (v : Fin K → E[n]) :
    simplexDecompressor v = fun p Z ↦ Z • ∑ i : Fin K, p i • v i := (rfl)
/-- Evaluation of `simplexDecompressor`. -/
@[simp, grind =] theorem simplexDecompressor_apply (v : Fin K → E[n]) (p : Fin K → ℝ) (Z : ℝ) :
    simplexDecompressor v p Z = Z • ∑ i : Fin K, p i • v i := (rfl)
private noncomputable def mkStdSimplex (w : Fin K → ℝ) (hnn : ∀ i, 0 ≤ w i)
    (htot : ∑ i, w i = 1) : StdSimplex ℝ (Fin K) where
  weights := Finsupp.equivFunOnFinite.symm w
  nonneg i := by simpa using hnn i
  total := by simpa [Finsupp.sum_fintype] using htot
@[simp] private lemma weights_mkStdSimplex (w : Fin K → ℝ) (hnn : ∀ i, 0 ≤ w i)
    (htot : ∑ i, w i = 1) (i : Fin K) : (mkStdSimplex w hnn htot).weights i = w i := by
  simp [mkStdSimplex]
/-- Relative dwell-time vector `p_i = δt_i / Z` in `StdSimplex ℝ (Fin K)` (vertex `0` at `0`). -/
noncomputable def dwellStdSimplex (hK : 0 < K) {t Δt : ℝ} {u : ℝ → Fin K → ℝ}
    (hu : IsFinitelySwitchedBinaryControl t Δt u) : StdSimplex ℝ (Fin K) :=
  @dite _ (totalDwellTime u t Δt = 0) (Classical.propDecidable _)
    (fun _ ↦ StdSimplex.single ⟨0, hK⟩) fun hZ ↦
      mkStdSimplex (fun i ↦ dwellTime u t Δt i / totalDwellTime u t Δt)
        (fun i ↦ div_nonneg (dwellTime_nonneg hu i) (totalDwellTime_nonneg hu))
        (by rw [← Finset.sum_div, ← totalDwellTime_apply, div_self hZ])
/-- Simplex decompression identity for constant vector fields (`0 < K`). -/
theorem simplexDecompressor_dwellStdSimplex_eq (hK : 0 < K) (v : Fin K → E[n]) {t Δt : ℝ}
    (x₀ : E[n]) {u : ℝ → Fin K → ℝ} (hu : IsFinitelySwitchedBinaryControl t Δt u) :
    simplexDecompressor v (dwellStdSimplex hK hu).weights (totalDwellTime u t Δt) =
      endpointMap (fun i _ ↦ v i) t Δt x₀ u - x₀ := by
  rw [endpointMap_const_sub_eq_sum_dwellTime v x₀ hu, simplexDecompressor_apply]
  by_cases hZ : totalDwellTime u t Δt = 0
  · have hall : ∀ i : Fin K, dwellTime u t Δt i = 0 := fun i ↦ le_antisymm
      (by linarith [Finset.single_le_sum (fun j _ ↦ dwellTime_nonneg hu j) (Finset.mem_univ i),
            totalDwellTime_apply u t Δt]) (dwellTime_nonneg hu i)
    simp only [hZ, zero_smul, hall, Finset.sum_const_zero]
  · dsimp only [dwellStdSimplex]
    rw [dite_eq_right_of_eq_false (eq_false hZ), Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [weights_mkStdSimplex, smul_smul, mul_div_cancel₀ _ hZ]
private lemma composedAutonomousFlow_const (v : Fin K → E[n]) :
    ∀ {N : ℕ} (idx : Fin N → Fin K) (δt : Fin N → ℝ) (x₀ : E[n]),
      composedAutonomousFlow (fun i _ ↦ v i) idx δt x₀ = x₀ + ∑ k : Fin N, δt k • v (idx k)
  | 0, _, _, x₀ => by simp
  | _ + 1, idx, δt, x₀ => by
    rw [composedAutonomousFlow_succ, composedAutonomousFlow_const v (idx ∘ Fin.castSucc),
      autonomousFlow_const, Fin.sum_univ_castSucc, add_assoc]; rfl

/-- Sequential-switching realizability of `simplexDecompressor v p.weights Z` (`Z ∈ [0, Δt]`) in
`(elementaryConstEmulatingSystem v).attainableIncrements`. -/
theorem simplexDecompressor_mem_elementary_attainableIncrements (v : Fin K → E[n]) (x₀ : E[n])
    (t : ℝ) {Δt Z : ℝ} (p : StdSimplex ℝ (Fin K)) (hZ : Z ∈ Icc (0 : ℝ) Δt) :
    simplexDecompressor v p.weights Z ∈
      (elementaryConstEmulatingSystem v).attainableIncrements x₀ t Δt := by
  classical
  let cum : ℕ → ℝ := fun m ↦ ∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ i.val < m), p.weights i
  have hcum_K : cum K = 1 := by
    dsimp only [cum]; rw [Finset.filter_true_of_mem fun i _ ↦ i.isLt]; exact p.total_of_fintype
  have hcum_step : ∀ k : Fin K, cum (k.val + 1) - cum k.val = p.weights k := fun k ↦ by
    have hsplit : Finset.univ.filter (fun i : Fin K ↦ i.val < k.val + 1) =
        insert k (Finset.univ.filter (fun i : Fin K ↦ i.val < k.val)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact ⟨fun h ↦ (Nat.lt_succ_iff_lt_or_eq.mp h).symm.imp Fin.ext id,
        fun h ↦ h.elim (fun heq ↦ by simp [heq]) Nat.lt_succ_of_lt⟩
    dsimp only [cum]; rw [hsplit, Finset.sum_insert (by simp), add_sub_cancel_right]
  let s : Fin (K + 1) → ℝ := fun j ↦ t + Z * cum j.val
  have hs_mono : Monotone s := fun _ _ hab ↦ add_le_add_right (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.trans_le hab)
      fun i _ _ ↦ p.weights_nonneg i) hZ.1) t
  let u : ℝ → Fin K → ℝ := fun τ ↦
    if h : ∃ k : Fin K, τ ∈ Ico (s k.castSucc) (s k.succ) then Pi.single h.choose 1 else 0
  have hu_const : ∀ k : Fin K, ∀ τ ∈ Ico (s k.castSucc) (s k.succ), u τ = Pi.single k 1 := by
    intro k τ hτ; have hex : ∃ j : Fin K, τ ∈ Ico (s j.castSucc) (s j.succ) := ⟨k, hτ⟩
    dsimp only [u]; rw [dite_eq_left_of_eq_true (eq_true hex)]
    have hjk : hex.choose = k := by
      by_contra hne
      exact Set.disjoint_left.mp (pairwise_disjoint_Ico_monotone hs_mono hne) hex.choose_spec hτ
    rw [hjk]
  have hu_elem : ∀ τ : ℝ, IsElementaryActivation (u τ) := fun τ ↦ by
    dsimp only [u]; split_ifs with h
    · exact isElementaryActivation_iff_eq_zero_or_exists_single.mpr (Or.inr ⟨h.choose, rfl⟩)
    · exact isElementaryActivation_iff_eq_zero_or_exists_single.mpr (Or.inl rfl)
  refine ⟨Z, hZ, u, ⟨⟨hZ.1, fun τ _ ↦ (hu_elem τ).1, K, s, fun k ↦ Pi.single k 1,
    by simp [s, cum], by simp [s, hcum_K], hs_mono,
    fun k ↦ (isElementaryActivation_iff_eq_zero_or_exists_single.mpr (Or.inr ⟨k, rfl⟩)).1,
    hu_const⟩, fun τ _ ↦ hu_elem τ⟩, ?_⟩
  change simplexDecompressor v p.weights Z = endpointMap (fun i _ ↦ v i) t Z x₀ u - x₀
  rw [endpointMap_piecewiseOneHot_eq_composedAutonomousFlow
    (fun i ↦ ⟨0, LipschitzWith.const (v i)⟩) x₀ s id (fun τ _ ↦ (hu_elem τ).1) (by simp [s, cum])
    (by simp [s, hcum_K]) hs_mono hu_const, composedAutonomousFlow_const, add_sub_cancel_left,
    simplexDecompressor_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hdiff : s k.succ - s k.castSucc = Z * p.weights k :=
    (by ring : t + Z * cum (k.val + 1) - (t + Z * cum k.val) =
      Z * (cum (k.val + 1) - cum k.val)).trans (by rw [hcum_step k])
  rw [hdiff, smul_smul]; rfl
/-- Counterexample showing `totalDwellTime u 0 1 = 2 > 1` for binary controls (`K = 2`). -/
theorem exists_binaryControl_totalDwellTime_gt :
    ∃ u : ℝ → Fin 2 → ℝ, IsFinitelySwitchedBinaryControl 0 1 u ∧
      totalDwellTime u 0 1 = 2 ∧ ¬ totalDwellTime u 0 1 ≤ 1 :=
  ⟨fun _ _ ↦ 1, ⟨zero_le_one, fun _ _ _ ↦ Or.inr rfl, 1, ![0, 1], fun _ _ ↦ 1, rfl, by simp,
    fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp at hab ⊢,
    fun _ _ ↦ Or.inr rfl, fun _ _ _ ↦ rfl⟩, by simp [totalDwellTime_apply, dwellTime_apply],
    by norm_num⟩
/-- Rational simplex weights `n_i / N` associated with integer counts `counts : Fin K → ℕ`. -/
noncomputable def rationalSimplexWeights (N : ℕ) (counts : Fin K → ℕ) : Fin K → ℝ :=
  fun i ↦ (counts i : ℝ) / N
/-- Definitional unfolding of `rationalSimplexWeights`. -/
theorem rationalSimplexWeights_def (N : ℕ) :
    rationalSimplexWeights (K := K) N = fun counts i ↦ (counts i : ℝ) / N := (rfl)
/-- Coordinate evaluation of `rationalSimplexWeights`. -/
@[simp, grind =] theorem rationalSimplexWeights_apply (N : ℕ) (counts : Fin K → ℕ) (i : Fin K) :
    rationalSimplexWeights N counts i = (counts i : ℝ) / N := (rfl)
/-- Weak composition `counts` (`∑_i counts_i = N`, `0 < N`) embedded in `StdSimplex ℝ (Fin K)`. -/
noncomputable def rationalStdSimplex {N : ℕ} (hN : 0 < N) {counts : Fin K → ℕ}
    (hc : counts ∈ Finset.piAntidiag (Finset.univ : Finset (Fin K)) N) : StdSimplex ℝ (Fin K) :=
  mkStdSimplex (rationalSimplexWeights N counts)
    (fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (by
      have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      simp [rationalSimplexWeights_apply, ← Finset.sum_div, ← Nat.cast_sum,
        (Finset.mem_piAntidiag.mp hc).1, div_self hN_ne])

/-- Weak-composition decompressor `g(n) = Δt ∑_{i=1}^K (n_i / N) V_i`. -/
noncomputable def compositionDecompressor (v : Fin K → E[n]) (Δt : ℝ) (N : ℕ)
    (counts : Fin K → ℕ) : E[n] :=
  simplexDecompressor v (rationalSimplexWeights N counts) Δt
/-- Definitional unfolding of `compositionDecompressor`. -/
theorem compositionDecompressor_def (v : Fin K → E[n]) (Δt : ℝ) (N : ℕ) :
    compositionDecompressor v Δt N =
      fun counts ↦ simplexDecompressor v (rationalSimplexWeights N counts) Δt := (rfl)
/-- Pointwise evaluation of `compositionDecompressor`. -/
@[simp, grind =] theorem compositionDecompressor_apply (v : Fin K → E[n]) (Δt : ℝ) (N : ℕ)
    (counts : Fin K → ℕ) :
    compositionDecompressor v Δt N counts =
      simplexDecompressor v (rationalSimplexWeights N counts) Δt := (rfl)
/-- Every weak composition `∑_i n_i = N` (`0 < N`, `0 ≤ Δt`) decompresses into
`(elementaryConstEmulatingSystem v).attainableIncrements x₀ t Δt`. -/
theorem compositionDecompressor_mem_elementary_attainableIncrements (v : Fin K → E[n]) (x₀ : E[n])
    (t : ℝ) {Δt : ℝ} (hΔt : 0 ≤ Δt) {N : ℕ} (hN : 0 < N) {counts : Fin K → ℕ}
    (hc : counts ∈ Finset.piAntidiag (Finset.univ : Finset (Fin K)) N) :
    compositionDecompressor v Δt N counts ∈
      (elementaryConstEmulatingSystem v).attainableIncrements x₀ t Δt := by
  have hw : ⇑(rationalStdSimplex hN hc).weights = rationalSimplexWeights N counts :=
    funext fun i ↦ weights_mkStdSimplex _ _ _ i
  simpa [compositionDecompressor_apply, hw] using
    simplexDecompressor_mem_elementary_attainableIncrements v x₀ t
      (rationalStdSimplex hN hc) (Z := Δt) ⟨hΔt, le_rfl⟩
/-- Stars-and-bars cardinality of `Finset.piAntidiag Finset.univ N` on `Fin K` (`0 < K`). -/
theorem card_piAntidiag_fin {K : ℕ} (hK : 0 < K) (N : ℕ) :
    (Finset.piAntidiag (Finset.univ : Finset (Fin K)) N).card = (N + K - 1).choose (K - 1) := by
  simpa using Finset.sum_piAntidiag_choose (Finset.mem_univ (⟨0, hK⟩ : Fin K)) N 0
/-- Block source code of size `Nat.choose (N + K - 1) (K - 1)` (`0 < K`) built from weak
compositions `n_1 + ⋯ + n_K = N`. -/
noncomputable def compositionBlockCode (hK : 0 < K) {N L : ℕ}
    (enc : (Fin L → E[n]) → ↥(Finset.piAntidiag (Finset.univ : Finset (Fin K)) N))
    (dec : ↥(Finset.piAntidiag (Finset.univ : Finset (Fin K)) N) → (Fin L → E[n]))
    (henc : Measurable enc) :
    BlockSourceCode E[n] E[n] ((N + K - 1).choose (K - 1)) L :=
  have hcard : Fintype.card ↥(Finset.piAntidiag (Finset.univ : Finset (Fin K)) N) =
      Fintype.card (Fin ((N + K - 1).choose (K - 1))) := by
    rw [Fintype.card_coe, Fintype.card_fin, card_piAntidiag_fin hK N]
  { encode := ⇑(Fintype.equivOfCardEq hcard) ∘ enc
    decode c := dec ((Fintype.equivOfCardEq hcard).symm c)
    measurable_encode := Measurable.of_discrete.comp henc }
/-- Code rate of `compositionBlockCode` in bits/symbol. -/
theorem compositionBlockCode_rateBits (hK : 0 < K) {N L : ℕ}
    (enc : (Fin L → E[n]) → ↥(Finset.piAntidiag (Finset.univ : Finset (Fin K)) N))
    (dec : ↥(Finset.piAntidiag (Finset.univ : Finset (Fin K)) N) → (Fin L → E[n]))
    (henc : Measurable enc) :
    (compositionBlockCode hK enc dec henc).rateBits =
      Real.logb 2 ((N + K - 1).choose (K - 1)) / L :=
  BlockSourceCode.rateBits_def _

end ConstantVectorFields

/-! ### 4. Data-Based Emulation via Linear Programming and Multinomial Sampling -/

section DataBasedEmulation

variable {n K : ℕ}

/-- Matrix `A ∈ ℝ^{n × K}` whose `j`-th column is the constant vector field `v_j`. -/
def sourceFamilyMatrix (v : Fin K → E[n]) : Matrix (Fin n) (Fin K) ℝ :=
  Matrix.of fun r j ↦ (v j).ofLp r
/-- Definitional unfolding of `sourceFamilyMatrix`. -/
theorem sourceFamilyMatrix_def (v : Fin K → E[n]) :
    sourceFamilyMatrix v = Matrix.of fun r j ↦ (v j).ofLp r := (rfl)
/-- Entry evaluation of `sourceFamilyMatrix`. -/
@[simp, grind =] theorem sourceFamilyMatrix_apply (v : Fin K → E[n]) (r : Fin n) (j : Fin K) :
    sourceFamilyMatrix v r j = (v j).ofLp r := (rfl)
/-- Unit LP objective vector `c = (1, …, 1) ∈ ℝ^K` measuring total dwell time `∑_j δt_j`. -/
def unitDwellCost (K : ℕ) : Fin K → ℝ := fun _ ↦ 1
/-- Definitional unfolding of `unitDwellCost`. -/
theorem unitDwellCost_def (K : ℕ) : unitDwellCost K = fun _ ↦ 1 := (rfl)
/-- Coordinate evaluation of `unitDwellCost`. -/
@[simp, grind =] theorem unitDwellCost_apply (j : Fin K) : unitDwellCost K j = 1 := (rfl)
/-- Conic hull `{ ∑_j δt_j v_j | δt ≥ 0 }` of a constant source family `v`. -/
def conicHullIncrements (v : Fin K → E[n]) : Set E[n] :=
  { Δx | ∃ δt : Fin K → ℝ, (∀ j, 0 ≤ δt j) ∧ ∑ j : Fin K, δt j • v j = Δx }
/-- Definitional unfolding of `conicHullIncrements`. -/
theorem conicHullIncrements_def (v : Fin K → E[n]) :
    conicHullIncrements v =
      { Δx | ∃ δt : Fin K → ℝ, (∀ j, 0 ≤ δt j) ∧ ∑ j : Fin K, δt j • v j = Δx } := (rfl)
/-- Membership characterization of `conicHullIncrements`. -/
@[simp, grind =] theorem mem_conicHullIncrements_iff {v : Fin K → E[n]} {Δx : E[n]} :
    Δx ∈ conicHullIncrements v ↔
      ∃ δt : Fin K → ℝ, (∀ j, 0 ≤ δt j) ∧ ∑ j : Fin K, δt j • v j = Δx := Iff.rfl
/-- Every attainable increment of `constEmulatingSystem v` lies in `conicHullIncrements v`. -/
theorem attainableIncrements_const_subset_conicHullIncrements (v : Fin K → E[n]) (x₀ : E[n])
    (t Δt : ℝ) : (constEmulatingSystem v).attainableIncrements x₀ t Δt ⊆ conicHullIncrements v :=
  fun _ ⟨τ, _, u, hu, hEq⟩ ↦ hEq ▸ ⟨dwellTime u t τ, dwellTime_nonneg hu,
    (endpointMap_const_sub_eq_sum_dwellTime v x₀ hu).symm⟩
/-- Equivalence between `IsPrimalFeasible (sourceFamilyMatrix v) Δx.ofLp δt` and conic synthesis. -/
theorem isPrimalFeasible_sourceFamilyMatrix_iff (v : Fin K → E[n]) (Δx : E[n]) (δt : Fin K → ℝ) :
    LinearProgramming.IsPrimalFeasible (sourceFamilyMatrix v) Δx.ofLp δt ↔
      (∑ j : Fin K, δt j • v j = Δx) ∧ ∀ j : Fin K, 0 ≤ δt j := by
  rw [LinearProgramming.isPrimalFeasible_iff]
  refine and_congr_left fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext r; simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun h r
  · ext r; rw [← h]; simp [Matrix.mulVec, dotProduct, mul_comm]
/-- On `δt ≥ 0`, `unitDwellCost K ⬝ᵥ δt` equals `∑_j δt_j = l1NormVec δt`. -/
theorem unitDwellCost_dotProduct_eq_l1NormVec {δt : Fin K → ℝ} (hnn : ∀ j, 0 ≤ δt j) :
    unitDwellCost K ⬝ᵥ δt = ∑ j : Fin K, δt j ∧ ∑ j : Fin K, δt j = l1NormVec δt :=
  ⟨by simp [dotProduct], Finset.sum_congr rfl fun j _ ↦ (abs_of_nonneg (hnn j)).symm⟩

/-- Existence of a primal-optimal minimum-`ℓ₁` dwell-time vector on `conicHullIncrements v`. -/
theorem exists_isPrimalOptimal_sourceFamilyMatrix (v : Fin K → E[n]) {Δx : E[n]}
    (hΔx : Δx ∈ conicHullIncrements v) :
    ∃ δtStar : Fin K → ℝ, LinearProgramming.IsPrimalOptimal
      (sourceFamilyMatrix v) Δx.ofLp (unitDwellCost K) δtStar := by
  rcases hΔx with ⟨δt₀, hnn₀, hsum₀⟩
  let B : ℝ := ∑ j : Fin K, δt₀ j
  let S : Set (Fin K → ℝ) := (⋂ j : Fin K, { x | 0 ≤ x j }) ∩
    ({ x | (∑ j : Fin K, x j) ≤ B } ∩ { x | (∑ j : Fin K, x j • v j) = Δx })
  have hcont_sum : Continuous fun x : Fin K → ℝ ↦ ∑ j : Fin K, x j := by fun_prop
  have hcont_lin : Continuous fun x : Fin K → ℝ ↦ ∑ j : Fin K, x j • v j := by fun_prop
  have hS_comp : IsCompact S := (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
    ((isClosed_iInter fun j ↦ isClosed_le continuous_const (continuous_apply j)).inter
      ((isClosed_le hcont_sum continuous_const).inter (isClosed_eq hcont_lin continuous_const)))
    fun x hx j _ ↦ ⟨mem_iInter.mp hx.1 j,
      (Finset.single_le_sum (fun i _ ↦ mem_iInter.mp hx.1 i) (Finset.mem_univ j)).trans hx.2.1⟩
  have h0_mem : δt₀ ∈ S := ⟨mem_iInter.mpr hnn₀, (le_rfl : ∑ j, δt₀ j ≤ B), hsum₀⟩
  obtain ⟨δtStar, hStar_mem, hStar_min⟩ :=
    hS_comp.exists_isMinOn ⟨δt₀, h0_mem⟩ hcont_sum.continuousOn
  refine ⟨δtStar, LinearProgramming.isPrimalOptimal_iff.mpr
    ⟨(isPrimalFeasible_sourceFamilyMatrix_iff v Δx δtStar).mpr
      ⟨hStar_mem.2.2, fun j ↦ mem_iInter.mp hStar_mem.1 j⟩, fun x' hx' ↦ ?_⟩⟩
  rcases (isPrimalFeasible_sourceFamilyMatrix_iff v Δx x').mp hx' with ⟨hx'_eq, hx'_nn⟩
  simp only [dotProduct, unitDwellCost_apply, one_mul]
  by_cases hle : ∑ j : Fin K, x' j ≤ B
  · exact hStar_min ⟨mem_iInter.mpr hx'_nn, hle, hx'_eq⟩
  · exact (hStar_min h0_mem).trans (le_of_lt (not_le.mp hle))
/-- Chosen LP-optimal dwell-time vector `δt*` for `Δx` (or `0` outside `conicHullIncrements v`). -/
noncomputable def lpOptimalDwellTimes (v : Fin K → E[n]) (Δx : E[n]) : Fin K → ℝ :=
  @dite _ (∃ δt, LinearProgramming.IsPrimalOptimal
      (sourceFamilyMatrix v) Δx.ofLp (unitDwellCost K) δt)
    (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0)
/-- Definitional unfolding of `lpOptimalDwellTimes`. -/
theorem lpOptimalDwellTimes_def (v : Fin K → E[n]) (Δx : E[n]) :
    lpOptimalDwellTimes v Δx =
      @dite _ (∃ δt, LinearProgramming.IsPrimalOptimal
          (sourceFamilyMatrix v) Δx.ofLp (unitDwellCost K) δt)
        (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0) := (rfl)
/-- `lpOptimalDwellTimes v Δx` is primal-optimal whenever `Δx ∈ conicHullIncrements v`. -/
theorem isPrimalOptimal_lpOptimalDwellTimes (v : Fin K → E[n]) {Δx : E[n]}
    (hΔx : Δx ∈ conicHullIncrements v) :
    LinearProgramming.IsPrimalOptimal (sourceFamilyMatrix v) Δx.ofLp (unitDwellCost K)
      (lpOptimalDwellTimes v Δx) := by
  have hex := exists_isPrimalOptimal_sourceFamilyMatrix v hΔx
  rw [lpOptimalDwellTimes_def, dite_eq_left_of_eq_true (eq_true hex)]; exact hex.choose_spec
private lemma lpOptimalDwellTimes_nonneg (v : Fin K → E[n]) (Δx : E[n]) (j : Fin K) :
    0 ≤ lpOptimalDwellTimes v Δx j := by
  rw [lpOptimalDwellTimes_def]; split_ifs with h
  · exact h.choose_spec.isPrimalFeasible.nonneg j
  · exact le_rfl
/-- Linear-programming compressor `f(Δx) = (δt* / Z, Z) ∈ StdSimplex ℝ (Fin K) × ℝ` (`0 < K`). -/
noncomputable def lpCompressor (hK : 0 < K) (v : Fin K → E[n]) (Δx : E[n]) :
    StdSimplex ℝ (Fin K) × ℝ :=
  let δt := lpOptimalDwellTimes v Δx
  let Z := ∑ j : Fin K, δt j
  (@dite _ (Z = 0) (Classical.propDecidable _) (fun _ ↦ StdSimplex.single ⟨0, hK⟩) fun hZ ↦
    mkStdSimplex (fun j ↦ δt j / Z)
      (fun j ↦ div_nonneg (lpOptimalDwellTimes_nonneg v Δx j)
        (Finset.sum_nonneg fun i _ ↦ lpOptimalDwellTimes_nonneg v Δx i))
      (by rw [← Finset.sum_div, div_self hZ]), Z)
/-- Definitional unfolding of `(lpCompressor hK v Δx).2`. -/
theorem lpCompressor_snd_def (hK : 0 < K) (v : Fin K → E[n]) (Δx : E[n]) :
    (lpCompressor hK v Δx).2 = ∑ j : Fin K, lpOptimalDwellTimes v Δx j := (rfl)
/-- Nonnegativity `0 ≤ (lpCompressor hK v Δx).2` of the LP normalizing scale. -/
theorem lpCompressor_snd_nonneg (hK : 0 < K) (v : Fin K → E[n]) (Δx : E[n]) :
    0 ≤ (lpCompressor hK v Δx).2 := by
  rw [lpCompressor_snd_def]; exact Finset.sum_nonneg fun j _ ↦ lpOptimalDwellTimes_nonneg v Δx j
/-- Lossless LP compression–decompression on `conicHullIncrements v` (`0 < K`). -/
theorem simplexDecompressor_lpCompressor (hK : 0 < K) (v : Fin K → E[n]) {Δx : E[n]}
    (hΔx : Δx ∈ conicHullIncrements v) :
    simplexDecompressor v (lpCompressor hK v Δx).1.weights (lpCompressor hK v Δx).2 = Δx := by
  have hfeas := (isPrimalFeasible_sourceFamilyMatrix_iff v Δx (lpOptimalDwellTimes v Δx)).mp
    (isPrimalOptimal_lpOptimalDwellTimes v hΔx).isPrimalFeasible
  dsimp only [lpCompressor]; rw [simplexDecompressor_apply]; conv_rhs => rw [← hfeas.1]
  by_cases hZ : (∑ j : Fin K, lpOptimalDwellTimes v Δx j) = 0
  · have hall : ∀ j : Fin K, lpOptimalDwellTimes v Δx j = 0 := fun j ↦ le_antisymm
      (by linarith [Finset.single_le_sum (fun i _ ↦ hfeas.2 i) (Finset.mem_univ j)]) (hfeas.2 j)
    simp [hall]
  · rw [dite_eq_right_of_eq_false (eq_false hZ), Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [weights_mkStdSimplex, smul_smul, mul_div_cancel₀ _ hZ]

/-- Empirical average `p̃ = (1 / L) ∑_{i=1}^L p^{(i)}` in `StdSimplex ℝ (Fin K)` (`0 < L`). -/
noncomputable def empiricalStdSimplex {L : ℕ} (hL : 0 < L)
    (p : Fin L → StdSimplex ℝ (Fin K)) : StdSimplex ℝ (Fin K) :=
  mkStdSimplex (fun j ↦ (L : ℝ)⁻¹ * ∑ i : Fin L, (p i).weights j)
    (fun j ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg L))
      (Finset.sum_nonneg fun i _ ↦ (p i).weights_nonneg j))
    (by
      have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp [StdSimplex.total_of_fintype, inv_mul_cancel₀ hL_ne])
/-- Coordinate evaluation of `empiricalStdSimplex`. -/
@[simp, grind =] theorem weights_empiricalStdSimplex {L : ℕ} (hL : 0 < L)
    (p : Fin L → StdSimplex ℝ (Fin K)) (j : Fin K) :
    (empiricalStdSimplex hL p).weights j = (L : ℝ)⁻¹ * ∑ i : Fin L, (p i).weights j :=
  weights_mkStdSimplex _ _ _ j
/-- Empirical normalizing scale `Z̃ = (1 / L) ∑_{i=1}^L Z^{(i)}`. -/
noncomputable def empiricalScale {L : ℕ} (Z : Fin L → ℝ) : ℝ := (L : ℝ)⁻¹ * ∑ i : Fin L, Z i
/-- Definitional unfolding of `empiricalScale`. -/
theorem empiricalScale_def {L : ℕ} :
    empiricalScale (L := L) = fun Z ↦ (L : ℝ)⁻¹ * ∑ i : Fin L, Z i := (rfl)
/-- Pointwise formula for `empiricalScale`. -/
@[simp, grind =] theorem empiricalScale_apply {L : ℕ} (Z : Fin L → ℝ) :
    empiricalScale Z = (L : ℝ)⁻¹ * ∑ i : Fin L, Z i := (rfl)
/-- Canonical equivalence between `StdSimplex ℝ (Fin K)` and `StdSimplex ℝ≥0 (Fin K)`. -/
noncomputable def stdSimplexRealEquivNNReal : StdSimplex ℝ (Fin K) ≃ StdSimplex ℝ≥0 (Fin K) where
  toFun p :=
    { weights := Finsupp.equivFunOnFinite.symm fun j ↦ ⟨p.weights j, p.weights_nonneg j⟩
      nonneg _ := bot_le
      total := by
        rw [Finsupp.sum_fintype _ _ (by simp)]; ext
        simp only [NNReal.coe_sum, NNReal.coe_one]; exact p.total_of_fintype }
  invFun q := mkStdSimplex (fun j ↦ (q.weights j : ℝ)) (fun _ ↦ NNReal.coe_nonneg _)
    (by exact_mod_cast q.total_of_fintype)
  left_inv p := by ext j; exact weights_mkStdSimplex _ _ _ j
  right_inv q := by ext j; change ((Finsupp.equivFunOnFinite.symm _) j : ℝ) = _; simp
/-- Coordinate preservation of `stdSimplexRealEquivNNReal`. -/
@[simp, grind =] theorem coe_weights_stdSimplexRealEquivNNReal (p : StdSimplex ℝ (Fin K))
    (j : Fin K) : ((stdSimplexRealEquivNNReal p).weights j : ℝ) = p.weights j := by
  change ((Finsupp.equivFunOnFinite.symm
    (fun i : Fin K ↦ (⟨p.weights i, p.weights_nonneg i⟩ : ℝ≥0)) j) : ℝ) = p.weights j; simp

/-- Step-3 multinomial outcome map `ñ ↦ g(ñ / N, Z̃)`. -/
noncomputable def emulatedIncrementMap (v : Fin K → E[n]) (N : ℕ) (Z : ℝ)
    (counts : Fin K → ℕ) : E[n] :=
  simplexDecompressor v (rationalSimplexWeights N counts) Z
/-- Definitional unfolding of `emulatedIncrementMap`. -/
theorem emulatedIncrementMap_def (v : Fin K → E[n]) (N : ℕ) (Z : ℝ) :
    emulatedIncrementMap v N Z =
      fun counts ↦ simplexDecompressor v (rationalSimplexWeights N counts) Z := (rfl)
/-- Pointwise evaluation of `emulatedIncrementMap`. -/
@[simp, grind =] theorem emulatedIncrementMap_apply (v : Fin K → E[n]) (N : ℕ) (Z : ℝ)
    (counts : Fin K → ℕ) :
    emulatedIncrementMap v N Z counts =
      simplexDecompressor v (rationalSimplexWeights N counts) Z := (rfl)
/-- Probability law of `Δx̃ = g(ñ / N, Z̃)` for `ñ ~ Mult(N, p̃)`. -/
noncomputable def emulatedIncrementLaw (v : Fin K → E[n]) (N : ℕ) (p : StdSimplex ℝ≥0 (Fin K))
    (Z : ℝ) : Measure E[n] :=
  (TauCeti.Probability.multinomialMeasure N p).map (emulatedIncrementMap v N Z)
/-- Definitional unfolding of `emulatedIncrementLaw`. -/
theorem emulatedIncrementLaw_def (v : Fin K → E[n]) (N : ℕ) (p : StdSimplex ℝ≥0 (Fin K))
    (Z : ℝ) : emulatedIncrementLaw v N p Z =
      (TauCeti.Probability.multinomialMeasure N p).map (emulatedIncrementMap v N Z) := (rfl)
/-- `emulatedIncrementLaw v N p Z` is a genuine probability measure on `ℝ^n`. -/
theorem isProbabilityMeasure_emulatedIncrementLaw (v : Fin K → E[n]) (N : ℕ)
    (p : StdSimplex ℝ≥0 (Fin K)) (Z : ℝ) :
    IsProbabilityMeasure (emulatedIncrementLaw v N p Z) := by
  have _ := TauCeti.Probability.isProbabilityMeasure_multinomialMeasure N p
  exact ⟨by rw [emulatedIncrementLaw_def,
    Measure.map_apply Measurable.of_discrete MeasurableSet.univ, preimage_univ, measure_univ]⟩
/-- For `0 < N`, the support of `emulatedIncrementLaw v N p Z` lies in the `Z`-scaled simplex. -/
theorem support_emulatedIncrementLaw_subset (v : Fin K → E[n]) {N : ℕ} (hN : 0 < N)
    (p : StdSimplex ℝ≥0 (Fin K)) (Z : ℝ) :
    (emulatedIncrementLaw v N p Z).support ⊆
      { y | ∃ q : StdSimplex ℝ (Fin K), y = simplexDecompressor v q.weights Z } := by
  rw [emulatedIncrementLaw_def, TauCeti.Probability.support_map_multinomialMeasure]
  rintro _ ⟨counts, ⟨hsum, _⟩, rfl⟩
  have hc := Finset.mem_piAntidiag.mpr ⟨hsum, fun _ _ ↦ Finset.mem_univ _⟩
  have hw : ⇑(rationalStdSimplex hN hc).weights = rationalSimplexWeights N counts :=
    funext fun i ↦ weights_mkStdSimplex _ _ _ i
  exact ⟨rationalStdSimplex hN hc, by rw [emulatedIncrementMap_apply, hw]⟩
/-- Multinomial emulation unbiasedness: for `0 < N`, the expected emulated increment equals
`simplexDecompressor v (fun j ↦ (p.weights j : ℝ)) Z`. -/
theorem integral_emulatedIncrementLaw (v : Fin K → E[n]) {N : ℕ} (hN : 0 < N)
    (p : StdSimplex ℝ≥0 (Fin K)) (Z : ℝ) :
    ∫ y, y ∂emulatedIncrementLaw v N p Z =
      simplexDecompressor v (fun j ↦ (p.weights j : ℝ)) Z := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [emulatedIncrementLaw_def,
    integral_map Measurable.of_discrete.aemeasurable (f := fun y ↦ y) aestronglyMeasurable_id]
  simp only [emulatedIncrementMap_apply, simplexDecompressor_apply, rationalSimplexWeights_apply]
  rw [integral_smul, MeasureTheory.integral_finsetSum _ fun j _ ↦
    TauCeti.Probability.integrable_multinomialMeasure _ N p]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_smul_const, integral_div,
    TauCeti.Probability.integral_cast_apply_multinomialMeasure, mul_div_cancel_left₀ _ hN_ne]

/-- Three-step non-parametric data-based emulation law constructed from `L` training increments. -/
noncomputable def dataBasedEmulationLaw {L : ℕ} (hK : 0 < K) (hL : 0 < L) (v : Fin K → E[n])
    (N : ℕ) (ΔxTrain : Fin L → E[n]) : Measure E[n] :=
  emulatedIncrementLaw v N
    (stdSimplexRealEquivNNReal (empiricalStdSimplex hL fun i ↦ (lpCompressor hK v (ΔxTrain i)).1))
    (empiricalScale fun i ↦ (lpCompressor hK v (ΔxTrain i)).2)
/-- Definitional unfolding of `dataBasedEmulationLaw`. -/
theorem dataBasedEmulationLaw_def {L : ℕ} (hK : 0 < K) (hL : 0 < L) (v : Fin K → E[n]) (N : ℕ)
    (ΔxTrain : Fin L → E[n]) :
    dataBasedEmulationLaw hK hL v N ΔxTrain =
      emulatedIncrementLaw v N
        (stdSimplexRealEquivNNReal
          (empiricalStdSimplex hL fun i ↦ (lpCompressor hK v (ΔxTrain i)).1))
        (empiricalScale fun i ↦ (lpCompressor hK v (ΔxTrain i)).2) := (rfl)
/-- Sample-mean unbiasedness under common normalizing budget `Z₀` (`0 < K, L, N`). -/
theorem integral_dataBasedEmulationLaw_of_const_scale {L : ℕ} (hK : 0 < K) (hL : 0 < L)
    (v : Fin K → E[n]) {N : ℕ} (hN : 0 < N) {ΔxTrain : Fin L → E[n]}
    (hmem : ∀ i, ΔxTrain i ∈ conicHullIncrements v)
    {Z₀ : ℝ} (hZ : ∀ i, (lpCompressor hK v (ΔxTrain i)).2 = Z₀) :
    ∫ y, y ∂dataBasedEmulationLaw hK hL v N ΔxTrain = (L : ℝ)⁻¹ • ∑ i : Fin L, ΔxTrain i := by
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  rw [dataBasedEmulationLaw_def, integral_emulatedIncrementLaw v hN]
  have hZ_emp : (empiricalScale fun i ↦ (lpCompressor hK v (ΔxTrain i)).2) = Z₀ := by
    simp [empiricalScale_apply, hZ, inv_mul_cancel_left₀ hL_ne Z₀]
  rw [hZ_emp, simplexDecompressor_apply]
  simp only [coe_weights_stdSimplexRealEquivNNReal, weights_empiricalStdSimplex]
  have hswap : Z₀ • ∑ j : Fin K, ((L : ℝ)⁻¹ * ∑ i : Fin L,
      (lpCompressor hK v (ΔxTrain i)).1.weights j) • v j =
      (L : ℝ)⁻¹ • ∑ i : Fin L, simplexDecompressor v (lpCompressor hK v (ΔxTrain i)).1.weights
        (lpCompressor hK v (ΔxTrain i)).2 := by
    ext r
    simp only [hZ, simplexDecompressor_apply, WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hswap]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ simplexDecompressor_lpCompressor hK v (hmem i)

end DataBasedEmulation

/-- Enumeration of the 24 nonzero integer grid vectors in `{-2, -1, 0, 1, 2}² \ {(0, 0)}`. -/
def sunGridCoords : Fin 24 → ℤ × ℤ := fun k ↦
  let idx := if k.val < 12 then k.val else k.val + 1
  ((idx / 5 : ℕ) - 2, (idx % 5 : ℕ) - 2)
/-- The 24 constant 2D source vector fields `𝒱 ⊂ ℝ²` of the data-based emulation benchmark. -/
noncomputable def sunGridSourceFamily (k : Fin 24) : E[2] :=
  WithLp.toLp 2 ![((sunGridCoords k).1 : ℝ), ((sunGridCoords k).2 : ℝ)]
/-- `sunGridCoords` bijects `Fin 24` onto `({-2, …, 2} × {-2, …, 2}) \ {(0, 0)}`. -/
theorem image_sunGridCoords_eq_grid :
    Function.Injective sunGridCoords ∧ Finset.univ.image sunGridCoords =
      (Finset.Icc (-2 : ℤ) 2 ×ˢ Finset.Icc (-2 : ℤ) 2).erase (0, 0) :=
  ⟨by decide, by decide⟩
/-- Global conic spanning of `sunGridSourceFamily` on `ℝ²` and universal lossless LP compression. -/
theorem conicHullIncrements_sunGridSourceFamily :
    conicHullIncrements sunGridSourceFamily = Set.univ ∧
      ∀ Δx : E[2], simplexDecompressor sunGridSourceFamily
        (lpCompressor (by decide) sunGridSourceFamily Δx).1.weights
        (lpCompressor (by decide) sunGridSourceFamily Δx).2 = Δx := by
  have h_univ : conicHullIncrements sunGridSourceFamily = Set.univ :=
    eq_univ_of_forall fun Δx ↦ by
      let δt : Fin 24 → ℝ := Pi.single 16 (max (Δx.ofLp 0) 0) + Pi.single 7 (max (-Δx.ofLp 0) 0) +
        Pi.single 12 (max (Δx.ofLp 1) 0) + Pi.single 11 (max (-Δx.ofLp 1) 0)
      have hmax (a : ℝ) : max a 0 - max (-a) 0 = a := by
        rcases le_total 0 a with h | h <;>
          [rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)];
            rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]] <;> ring
      refine ⟨δt, fun j ↦ ?_, ?_⟩
      · simp only [δt, Pi.add_apply, Pi.single_apply]
        refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_ <;>
          (split_ifs <;> [exact le_max_right _ _; exact le_rfl])
      · have hsum : (∑ j : Fin 24, δt j • sunGridSourceFamily j) =
            max (Δx.ofLp 0) 0 • sunGridSourceFamily 16 +
              max (-Δx.ofLp 0) 0 • sunGridSourceFamily 7 +
              max (Δx.ofLp 1) 0 • sunGridSourceFamily 12 +
              max (-Δx.ofLp 1) 0 • sunGridSourceFamily 11 := by
          simp only [δt, Pi.add_apply, Pi.single_apply, add_smul, Finset.sum_add_distrib,
            ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hc : sunGridCoords 7 = (-1, 0) ∧ sunGridCoords 11 = (0, -1) ∧
            sunGridCoords 12 = (0, 1) ∧ sunGridCoords 16 = (1, 0) := by decide
        rw [hsum]; ext r; fin_cases r <;>
          simp [sunGridSourceFamily, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2] <;>
          linarith [hmax (Δx.ofLp 0), hmax (Δx.ofLp 1)]
  exact ⟨h_univ, fun Δx ↦ simplexDecompressor_lpCompressor (by decide) sunGridSourceFamily
    (h_univ ▸ mem_univ Δx)⟩

end Papers.arxiv_2306_02435
