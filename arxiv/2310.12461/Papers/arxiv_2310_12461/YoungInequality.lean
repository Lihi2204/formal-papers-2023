module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youngkyu Lee, Jongho Park, Chang-Ock Lee,
   "Balanced Group Convolution: An Improved Group Convolution Based on Approximability
   Estimates", arXiv:2310.12461 (v1), https://arxiv.org/abs/2310.12461v1, DOI:
   https://doi.org/10.1007/s10044-025-01542-6. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_12461.Defs
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Distributional Assumptions and Young-Type Convolution Inequalities

Formalizes Assumptions `ass:data` and `ass:input`, Lemma `lem:Young` (both deterministic and
in expectation `\eqref{eqn:Young}`), and Lemma `lem:Young_improved` from Section 3.2 of
Lee, Park, and Lee (`arXiv:2310.12461v1`).

## Main declarations

- `DataAssumptions`: standing distributional assumptions on `(W, x)`.
- `InputAssumptions`: zero-mean i.i.d. filter assumptions on `W`.
- `single_channel_conv_norm_le`: single-channel Young bound `\eqref{lem2:Young}`.
- `young_conv_norm_le` and `young_conv_norm_sq_le`: deterministic Young inequality.
- `young_conv_expectation_le`: expectation Young bound `\eqref{eqn:Young}`.
- `young_conv_improved_expectation_le`: improved `1/n` expectation Young bound under zero-mean
  i.i.d. filters.

## Source correspondence

- `elsarticle-template-harv.tex` (`\label{ass:data}`, `\eqref{eqn:Young}`).
-/

namespace Papers.arxiv_2310_12461

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

public section

/-- Distributional assumptions on the standard convolution `W = [W_{ij}]` and `n`-channel input
`x = [x_j]`:
(i) `{W_{ij}}` are identically distributed,
(ii) `{x_j}` are independent and identically distributed,
(iii) `W` and `x` are independent,
with finite second moments (`MemLp · 2 P`). -/
structure DataAssumptions {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {m n K D : ℕ} (W : Ω → StdConvWeights m n K) (x : Ω → MultiChannelVec n D) : Prop where
  /-- Measurability of the random filter tensor `W`. -/
  measurable_W : Measurable W
  /-- Measurability of the random input vector `x`. -/
  measurable_x : Measurable x
  /-- Finite second moments of every filter vector `W_{ij}`. -/
  memLp_W : ∀ (i : Fin m) (j : Fin n), MemLp (fun ω ↦ W ω i j) 2 P
  /-- Finite second moments of every input channel `x_j`. -/
  memLp_x : ∀ j : Fin n, MemLp (fun ω ↦ (x ω).ofLp j) 2 P
  /-- `(i)` The filter vectors `{W_{ij}}` are identically distributed. -/
  identDistrib_W : ∀ (i₁ : Fin m) (j₁ : Fin n) (i₂ : Fin m) (j₂ : Fin n),
    IdentDistrib (fun ω ↦ W ω i₁ j₁) (fun ω ↦ W ω i₂ j₂) P P
  /-- `(ii)` The input channels `{x_j}` are mutually independent. -/
  indep_x : iIndepFun (fun (j : Fin n) (ω : Ω) ↦ (x ω).ofLp j) P
  /-- `(ii)` The input channels `{x_j}` are identically distributed. -/
  identDistrib_x : ∀ j₁ j₂ : Fin n,
    IdentDistrib (fun ω ↦ (x ω).ofLp j₁) (fun ω ↦ (x ω).ofLp j₂) P P
  /-- `(iii)` The convolution `W` and input `x` are independent. -/
  indep_W_x : IndepFun W x P

/-- Additional distributional assumptions on the standard convolution `W = [W_{ij}]`: `{W_{ij}}`
are independent and identically distributed with
`𝔼[W_{ij}] = 0`. -/
structure InputAssumptions {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {m n K : ℕ} (W : Ω → StdConvWeights m n K) : Prop where
  /-- Mutual independence of all filter blocks `{W_{ij}}`. -/
  indep_W : iIndepFun (fun (ij : Fin m × Fin n) (ω : Ω) ↦ W ω ij.1 ij.2) P
  /-- Identical distribution of all filter blocks `{W_{ij}}`. -/
  identDistrib_W : ∀ (i₁ : Fin m) (j₁ : Fin n) (i₂ : Fin m) (j₂ : Fin n),
    IdentDistrib (fun ω ↦ W ω i₁ j₁) (fun ω ↦ W ω i₂ j₂) P P
  /-- Zero mean `𝔼[W_{ij}] = 0` for every filter block `W_{ij}`. -/
  zero_mean_W : ∀ (i : Fin m) (j : Fin n), ∫ ω, W ω i j ∂P = 0

/-- Single-channel Young-type inequality (`\eqref{lem2:Young}`): for a single-channel convolution
`spec` with `K` parameters, `‖W(w) x‖ ≤ √K ‖w‖ ‖x‖`. -/
theorem single_channel_conv_norm_le {D K : ℕ} (spec : ConvKernelSpec D K)
    (w : EuclideanSpace ℝ (Fin K)) (x : ChannelVec D) :
    ‖spec.op w x‖ ≤ Real.sqrt K * ‖w‖ * ‖x‖ := by
  have hsq : ‖spec.op w x‖ ^ 2 ≤ (K : ℝ) * ‖w‖ ^ 2 * ‖x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hcoord : ∀ d : Fin D,
        ‖(spec.op w x).ofLp d‖ ^ 2 ≤
          (∑ k : Fin K, paramMatrix spec x d k ^ 2) * ‖w‖ ^ 2 := by
      intro d
      rw [convKernelSpec_op_apply, Real.norm_eq_abs, sq_abs]
      calc (∑ k : Fin K, paramMatrix spec x d k * w.ofLp k) ^ 2
          ≤ (∑ k : Fin K, paramMatrix spec x d k ^ 2) * ∑ k : Fin K, w.ofLp k ^ 2 :=
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
        _ = (∑ k : Fin K, paramMatrix spec x d k ^ 2) * ‖w‖ ^ 2 := by
            rw [PiLp.norm_sq_eq_of_L2]
            simp only [Real.norm_eq_abs, sq_abs]
    calc ∑ d : Fin D, ‖(spec.op w x).ofLp d‖ ^ 2
        ≤ ∑ d : Fin D, (∑ k : Fin K, paramMatrix spec x d k ^ 2) * ‖w‖ ^ 2 :=
          Finset.sum_le_sum fun d _ ↦ hcoord d
      _ = (∑ k : Fin K, ∑ d : Fin D, paramMatrix spec x d k ^ 2) * ‖w‖ ^ 2 := by
          rw [← Finset.sum_mul, Finset.sum_comm]
      _ ≤ (∑ _k : Fin K, ‖x‖ ^ 2) * ‖w‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hcol := spec.col_norm_le x k
          have hcol_sq :
              ‖(WithLp.toLp 2 (fun d : Fin D ↦
                (spec.op (EuclideanSpace.single k 1) x).ofLp d) : ChannelVec D)‖ ^ 2 ≤
              ‖x‖ ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hcol 2
          rw [PiLp.norm_sq_eq_of_L2] at hcol_sq
          simpa [paramMatrix_apply, Real.norm_eq_abs, sq_abs] using hcol_sq
      _ = (K : ℝ) * ‖w‖ ^ 2 * ‖x‖ ^ 2 := by
          simp [mul_assoc, mul_left_comm, mul_comm]
  have hrhs : (K : ℝ) * ‖w‖ ^ 2 * ‖x‖ ^ 2 = (Real.sqrt K * ‖w‖ * ‖x‖) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg K)]
  rw [hrhs] at hsq
  have hnonneg : 0 ≤ Real.sqrt K * ‖w‖ * ‖x‖ := by
    positivity
  nlinarith [norm_nonneg (spec.op w x)]

/-- Squared Young-type inequality for a standard convolution:
`‖W x‖² ≤ K ‖W‖_{par}² ‖x‖²`. -/
theorem young_conv_norm_sq_le {D K m n : ℕ} (spec : ConvKernelSpec D K)
    (W : StdConvWeights m n K) (x : MultiChannelVec n D) :
    ‖stdConvApply spec W x‖ ^ 2 ≤ (K : ℝ) * paramNormSq W * ‖x‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  have hrow : ∀ i : Fin m,
      ‖(stdConvApply spec W x).ofLp i‖ ^ 2 ≤
        (K : ℝ) * (∑ j : Fin n, ‖W i j‖ ^ 2) * ‖x‖ ^ 2 := by
    intro i
    rw [stdConvApply_apply]
    have htri : ‖∑ j : Fin n, spec.op (W i j) (x.ofLp j)‖ ≤
        ∑ j : Fin n, Real.sqrt K * ‖W i j‖ * ‖x.ofLp j‖ :=
      (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun j _ ↦ single_channel_conv_norm_le spec (W i j) (x.ofLp j))
    have hsq1 : ‖∑ j : Fin n, spec.op (W i j) (x.ofLp j)‖ ^ 2 ≤
        (Real.sqrt K * ∑ j : Fin n, ‖W i j‖ * ‖x.ofLp j‖) ^ 2 := by
      have hfactor : (∑ j : Fin n, Real.sqrt K * ‖W i j‖ * ‖x.ofLp j‖) =
          Real.sqrt K * ∑ j : Fin n, ‖W i j‖ * ‖x.ofLp j‖ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [← hfactor]
      exact pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hcs : (∑ j : Fin n, ‖W i j‖ * ‖x.ofLp j‖) ^ 2 ≤
        (∑ j : Fin n, ‖W i j‖ ^ 2) * ‖x‖ ^ 2 := by
      calc (∑ j : Fin n, ‖W i j‖ * ‖x.ofLp j‖) ^ 2
          ≤ (∑ j : Fin n, ‖W i j‖ ^ 2) * ∑ j : Fin n, ‖x.ofLp j‖ ^ 2 :=
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
        _ = (∑ j : Fin n, ‖W i j‖ ^ 2) * ‖x‖ ^ 2 := by
            rw [PiLp.norm_sq_eq_of_L2]
    calc ‖∑ j : Fin n, spec.op (W i j) (x.ofLp j)‖ ^ 2
        ≤ (Real.sqrt K * ∑ j : Fin n, ‖W i j‖ * ‖x.ofLp j‖) ^ 2 := hsq1
      _ = (K : ℝ) * (∑ j : Fin n, ‖W i j‖ * ‖x.ofLp j‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg K)]
      _ ≤ (K : ℝ) * ((∑ j : Fin n, ‖W i j‖ ^ 2) * ‖x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (Nat.cast_nonneg K)
      _ = (K : ℝ) * (∑ j : Fin n, ‖W i j‖ ^ 2) * ‖x‖ ^ 2 := by ring
  calc ∑ i : Fin m, ‖(stdConvApply spec W x).ofLp i‖ ^ 2
      ≤ ∑ i : Fin m, (K : ℝ) * (∑ j : Fin n, ‖W i j‖ ^ 2) * ‖x‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ hrow i
    _ = (K : ℝ) * paramNormSq W * ‖x‖ ^ 2 := by
        rw [paramNormSq_def, Finset.mul_sum]
        simp_rw [← Finset.sum_mul]

/-- Young-type inequality for a standard convolution:
`‖W x‖ ≤ √K ‖W‖_{par} ‖x‖`. -/
theorem young_conv_norm_le {D K m n : ℕ} (spec : ConvKernelSpec D K)
    (W : StdConvWeights m n K) (x : MultiChannelVec n D) :
    ‖stdConvApply spec W x‖ ≤ Real.sqrt K * Real.sqrt (paramNormSq W) * ‖x‖ := by
  have hsq := young_conv_norm_sq_le spec W x
  have hrhs : (K : ℝ) * paramNormSq W * ‖x‖ ^ 2 =
      (Real.sqrt K * Real.sqrt (paramNormSq W) * ‖x‖) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg K),
      Real.sq_sqrt (paramNormSq_nonneg W)]
  rw [hrhs] at hsq
  have hnonneg : 0 ≤ Real.sqrt K * Real.sqrt (paramNormSq W) * ‖x‖ := by
    positivity
  nlinarith [norm_nonneg (stdConvApply spec W x)]

end

private lemma continuous_sum_finset {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert i s hi ih =>
    have h1 : Continuous (f i) := hf i (Finset.mem_insert_self i s)
    have h2 : Continuous (fun a ↦ ∑ j ∈ s, f j a) :=
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hsum : (fun a ↦ ∑ j ∈ insert i s, f j a) = fun a ↦ f i a + ∑ j ∈ s, f j a := by
      ext a
      exact Finset.sum_insert hi
    rw [hsum]
    exact h1.add h2

private lemma continuous_convOp_pair {D K : ℕ} (spec : ConvKernelSpec D K) :
    Continuous (fun q : EuclideanSpace ℝ (Fin K) × ChannelVec D ↦ spec.op q.1 q.2) := by
  have heq : (fun q : EuclideanSpace ℝ (Fin K) × ChannelVec D ↦ spec.op q.1 q.2) =
      fun q ↦ WithLp.toLp 2 fun d : Fin D ↦
        ∑ k : Fin K, paramMatrix spec q.2 d k * q.1.ofLp k := by
    ext q d
    exact convKernelSpec_op_apply spec q.1 q.2 d
  rw [heq]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin D ↦ ℝ)).comp (continuous_pi fun d ↦ ?_)
  refine continuous_sum_finset Finset.univ fun k _ ↦ ?_
  have hlin : Continuous (fun v : ChannelVec D ↦ paramMatrix spec v d k) := by
    have h1 : (fun v : ChannelVec D ↦ paramMatrix spec v d k) =
        fun v ↦ (spec.op (EuclideanSpace.single k 1) v).ofLp d := by
      ext v
      exact paramMatrix_apply spec v d k
    rw [h1]
    exact (continuous_apply d).comp ((PiLp.continuous_ofLp 2 _).comp
      (LinearMap.continuous_of_finiteDimensional (spec.op (EuclideanSpace.single k 1))))
  exact (hlin.comp continuous_snd).mul
    ((continuous_apply k).comp ((PiLp.continuous_ofLp 2 _).comp continuous_fst))

private lemma continuous_stdConvApply_pair {D K m n : ℕ} (spec : ConvKernelSpec D K) :
    Continuous (fun p : StdConvWeights m n K × MultiChannelVec n D ↦
      stdConvApply spec p.1 p.2) := by
  have heq : (fun p : StdConvWeights m n K × MultiChannelVec n D ↦
      stdConvApply spec p.1 p.2) =
      fun p ↦ WithLp.toLp 2 fun i : Fin m ↦
        WithLp.toLp 2 fun d : Fin D ↦ ∑ j : Fin n, (spec.op (p.1 i j) (p.2.ofLp j)).ofLp d := by
    ext p i d
    simp [stdConvApply_apply, WithLp.ofLp_sum, Finset.sum_apply]
  rw [heq]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ChannelVec D)).comp (continuous_pi fun i ↦ ?_)
  refine (PiLp.continuous_toLp 2 (fun _ : Fin D ↦ ℝ)).comp (continuous_pi fun d ↦ ?_)
  refine continuous_sum_finset (Finset.univ : Finset (Fin n)) fun j _ ↦ ?_
  have hw : Continuous (fun p : StdConvWeights m n K × MultiChannelVec n D ↦ p.1 i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp continuous_fst)
  have hop : Continuous (fun p : StdConvWeights m n K × MultiChannelVec n D ↦
      spec.op (p.1 i j) (p.2.ofLp j)) :=
    (continuous_convOp_pair spec).comp
      (hw.prodMk ((continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)))
  exact (continuous_apply d).comp ((PiLp.continuous_ofLp 2 _).comp hop)

private lemma measurable_norm_sq {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {f : α → E} (hf : Measurable f) :
    Measurable (fun a ↦ ‖f a‖ ^ 2) :=
  (continuous_norm.pow 2).measurable.comp hf

private lemma measurable_paramNormSq {m n K : ℕ} :
    Measurable (fun w : StdConvWeights m n K ↦ paramNormSq w) := by
  have heq : (fun w : StdConvWeights m n K ↦ paramNormSq w) =
      fun w ↦ ∑ i : Fin m, ∑ j : Fin n, ‖w i j‖ ^ 2 := by
    ext w
    exact paramNormSq_def w
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
  exact measurable_norm_sq ((measurable_pi_apply j).comp (measurable_pi_apply i))

private lemma measurable_ofLp_coord {α : Type*} [MeasurableSpace α] {n D : ℕ}
    {x : α → MultiChannelVec n D} (hx : Measurable x) (j : Fin n) :
    Measurable (fun a ↦ (x a).ofLp j) :=
  (measurable_pi_apply j).comp ((PiLp.continuous_ofLp 2 _).measurable.comp hx)

private lemma integrable_paramNormSq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {m n K : ℕ} (W : Ω → StdConvWeights m n K)
    (hW : ∀ (i : Fin m) (j : Fin n), MemLp (fun ω ↦ W ω i j) 2 P) :
    Integrable (fun ω ↦ paramNormSq (W ω)) P := by
  simp_rw [paramNormSq_def]
  refine integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ ?_
  exact (hW i j).integrable_norm_pow'

private lemma integrable_multiChannel_norm_sq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {n D : ℕ} (x : Ω → MultiChannelVec n D)
    (hx : ∀ j : Fin n, MemLp (fun ω ↦ (x ω).ofLp j) 2 P) :
    Integrable (fun ω ↦ ‖x ω‖ ^ 2) P := by
  have heq : (fun ω ↦ ‖x ω‖ ^ 2) = fun ω ↦ ∑ j : Fin n, ‖(x ω).ofLp j‖ ^ 2 := by
    ext ω
    exact PiLp.norm_sq_eq_of_L2 (fun _ : Fin n ↦ ChannelVec D) (x ω)
  rw [heq]
  exact integrable_finsetSum _ fun j _ ↦ (hx j).integrable_norm_pow'

private noncomputable def coordCLM {D K : ℕ} (spec : ConvKernelSpec D K)
    (u : ChannelVec D) (d : Fin D) : EuclideanSpace ℝ (Fin K) →L[ℝ] ℝ :=
  let L : EuclideanSpace ℝ (Fin K) →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ (spec.op v u).ofLp d
      map_add' := fun a b ↦ by simp [map_add]
      map_smul' := fun c a ↦ by simp [map_smul] }
  ⟨L, LinearMap.continuous_of_finiteDimensional L⟩

private lemma coordCLM_apply {D K : ℕ} (spec : ConvKernelSpec D K)
    (u : ChannelVec D) (d : Fin D) (v : EuclideanSpace ℝ (Fin K)) :
    coordCLM spec u d v = (spec.op v u).ofLp d :=
  rfl

private lemma integral_inner_indep_zero_mean {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {D K : ℕ} (spec : ConvKernelSpec D K)
    {w₁ w₂ : Ω → EuclideanSpace ℝ (Fin K)}
    (hind : IndepFun w₁ w₂ P)
    (hw₁_mem : MemLp w₁ 2 P) (hw₂_mem : MemLp w₂ 2 P)
    (hw₁_zero : ∫ ω, w₁ ω ∂P = 0)
    (u₁ u₂ : ChannelVec D) :
    ∫ ω, inner ℝ (spec.op (w₁ ω) u₁) (spec.op (w₂ ω) u₂) ∂P = 0 := by
  have hinner_eq : ∀ ω : Ω,
      inner ℝ (spec.op (w₁ ω) u₁) (spec.op (w₂ ω) u₂) =
        ∑ d : Fin D, coordCLM spec u₁ d (w₁ ω) * coordCLM spec u₂ d (w₂ ω) := by
    intro ω
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp [coordCLM_apply, mul_comm]
  simp_rw [hinner_eq]
  have hterm : ∀ d : Fin D,
      ∫ ω, coordCLM spec u₁ d (w₁ ω) * coordCLM spec u₂ d (w₂ ω) ∂P = 0 := by
    intro d
    let φ₁ := coordCLM spec u₁ d
    let φ₂ := coordCLM spec u₂ d
    have hind_d : IndepFun (fun ω ↦ φ₁ (w₁ ω)) (fun ω ↦ φ₂ (w₂ ω)) P :=
      hind.comp φ₁.continuous.measurable φ₂.continuous.measurable
    have hm₁ : AEStronglyMeasurable (fun ω ↦ φ₁ (w₁ ω)) P :=
      (φ₁.continuous.measurable.comp_aemeasurable
        hw₁_mem.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    have hm₂ : AEStronglyMeasurable (fun ω ↦ φ₂ (w₂ ω)) P :=
      (φ₂.continuous.measurable.comp_aemeasurable
        hw₂_mem.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    have hmul : ∫ ω, φ₁ (w₁ ω) * φ₂ (w₂ ω) ∂P =
        (∫ ω, φ₁ (w₁ ω) ∂P) * ∫ ω, φ₂ (w₂ ω) ∂P :=
      hind_d.integral_mul_eq_mul_integral hm₁ hm₂
    have hzero₁ : ∫ ω, φ₁ (w₁ ω) ∂P = 0 := by
      have hint₁ : Integrable w₁ P := hw₁_mem.integrable one_le_two
      rw [φ₁.integral_comp_comm hint₁, hw₁_zero, map_zero]
    change ∫ ω, φ₁ (w₁ ω) * φ₂ (w₂ ω) ∂P = 0
    rw [hmul, hzero₁, zero_mul]
  have hint_term : ∀ d ∈ (Finset.univ : Finset (Fin D)),
      Integrable (fun ω ↦ coordCLM spec u₁ d (w₁ ω) * coordCLM spec u₂ d (w₂ ω)) P := by
    intro d _
    have h1 : MemLp (fun ω ↦ coordCLM spec u₁ d (w₁ ω)) 2 P :=
      hw₁_mem.continuousLinearMap_comp (coordCLM spec u₁ d)
    have h2 : MemLp (fun ω ↦ coordCLM spec u₂ d (w₂ ω)) 2 P :=
      hw₂_mem.continuousLinearMap_comp (coordCLM spec u₂ d)
    exact h1.integrable_mul h2
  rw [integral_finsetSum _ hint_term]
  exact Finset.sum_eq_zero fun d _ ↦ hterm d

public section

/-- Expectation Young-type inequality (`\eqref{eqn:Young}`): if `W` and `x` are independent with
finite second moments, then `𝔼[‖W x‖²] ≤ K 𝔼[‖W‖_{par}²] 𝔼[‖x‖²]`. -/
theorem young_conv_expectation_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {D K m n : ℕ} (spec : ConvKernelSpec D K)
    {W : Ω → StdConvWeights m n K} {x : Ω → MultiChannelVec n D}
    (hmW : Measurable W) (hmx : Measurable x)
    (hW_mem : ∀ (i : Fin m) (j : Fin n), MemLp (fun ω ↦ W ω i j) 2 P)
    (hx_mem : ∀ j : Fin n, MemLp (fun ω ↦ (x ω).ofLp j) 2 P)
    (hind : IndepFun W x P) :
    ∫ ω, ‖stdConvApply spec (W ω) (x ω)‖ ^ 2 ∂P ≤
      (K : ℝ) * (∫ ω, paramNormSq (W ω) ∂P) * (∫ ω, ‖x ω‖ ^ 2 ∂P) := by
  have hint_W : Integrable (fun ω ↦ paramNormSq (W ω)) P :=
    integrable_paramNormSq P W hW_mem
  have hint_x : Integrable (fun ω ↦ ‖x ω‖ ^ 2) P :=
    integrable_multiChannel_norm_sq P x hx_mem
  have hind_norm : IndepFun (fun ω ↦ paramNormSq (W ω)) (fun ω ↦ ‖x ω‖ ^ 2) P :=
    hind.comp measurable_paramNormSq (measurable_norm_sq measurable_id)
  have hprod_int : Integrable (fun ω ↦ paramNormSq (W ω) * ‖x ω‖ ^ 2) P :=
    hind_norm.integrable_mul hint_W hint_x
  have hbound_int : Integrable (fun ω ↦ (K : ℝ) * (paramNormSq (W ω) * ‖x ω‖ ^ 2)) P :=
    hprod_int.const_mul (K : ℝ)
  have haesm_lhs : AEStronglyMeasurable (fun ω ↦ ‖stdConvApply spec (W ω) (x ω)‖ ^ 2) P :=
    (((continuous_stdConvApply_pair spec).norm.pow 2).measurable.comp
      (hmW.prodMk hmx)).aestronglyMeasurable
  have hmul_int : ∫ ω, paramNormSq (W ω) * ‖x ω‖ ^ 2 ∂P =
      (∫ ω, paramNormSq (W ω) ∂P) * (∫ ω, ‖x ω‖ ^ 2 ∂P) :=
    hind_norm.integral_mul_eq_mul_integral hint_W.aestronglyMeasurable
      hint_x.aestronglyMeasurable
  calc ∫ ω, ‖stdConvApply spec (W ω) (x ω)‖ ^ 2 ∂P
      ≤ ∫ ω, (K : ℝ) * (paramNormSq (W ω) * ‖x ω‖ ^ 2) ∂P := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) hbound_int ?_
        filter_upwards with ω
        linarith [young_conv_norm_sq_le spec (W ω) (x ω)]
    _ = (K : ℝ) * ∫ ω, paramNormSq (W ω) * ‖x ω‖ ^ 2 ∂P :=
        integral_const_mul _ _
    _ = (K : ℝ) * ((∫ ω, paramNormSq (W ω) ∂P) * (∫ ω, ‖x ω‖ ^ 2 ∂P)) := by
        rw [hmul_int]
    _ = (K : ℝ) * (∫ ω, paramNormSq (W ω) ∂P) * (∫ ω, ‖x ω‖ ^ 2 ∂P) := by ring

/-- Improved expectation Young-type inequality: under zero-mean
i.i.d. filters `W = [W_{ij}]`, identically distributed input channels `x = [x_j]`, and
independence of `W` and `x`,
`𝔼[‖W x‖²] ≤ (K / n) 𝔼[‖W‖_{par}²] 𝔼[‖x‖²]`. -/
theorem young_conv_improved_expectation_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {D K m n : ℕ} (spec : ConvKernelSpec D K)
    {W : Ω → StdConvWeights m n K} {x : Ω → MultiChannelVec n D}
    (hmW : Measurable W) (hmx : Measurable x)
    (hW_mem : ∀ (i : Fin m) (j : Fin n), MemLp (fun ω ↦ W ω i j) 2 P)
    (hx_mem : ∀ j : Fin n, MemLp (fun ω ↦ (x ω).ofLp j) 2 P)
    (hW_inp : InputAssumptions P W)
    (hx_id : ∀ j₁ j₂ : Fin n,
      IdentDistrib (fun ω ↦ (x ω).ofLp j₁) (fun ω ↦ (x ω).ofLp j₂) P P)
    (hind_Wx : IndepFun W x P) :
    ∫ ω, ‖stdConvApply spec (W ω) (x ω)‖ ^ 2 ∂P ≤
      ((K : ℝ) / (n : ℝ)) * (∫ ω, paramNormSq (W ω) ∂P) * (∫ ω, ‖x ω‖ ^ 2 ∂P) := by
  by_cases hn0 : n = 0
  · subst hn0
    have hzero : ∀ ω : Ω, stdConvApply spec (W ω) (x ω) = 0 := by
      intro ω
      ext i d
      simp [stdConvApply_apply]
    simp [hzero]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
  have hx_chan_eq : ∀ j : Fin n,
      ∫ ω, ‖x ω‖ ^ 2 ∂P = (n : ℝ) * ∫ ω, ‖(x ω).ofLp j‖ ^ 2 ∂P := by
    intro j
    have heq : (fun ω ↦ ‖x ω‖ ^ 2) = fun ω ↦ ∑ j' : Fin n, ‖(x ω).ofLp j'‖ ^ 2 := by
      ext ω
      exact PiLp.norm_sq_eq_of_L2 (fun _ : Fin n ↦ ChannelVec D) (x ω)
    rw [heq, integral_finsetSum _ fun j' _ ↦ (hx_mem j').integrable_norm_pow']
    have hsame : ∀ j' : Fin n,
        ∫ ω, ‖(x ω).ofLp j'‖ ^ 2 ∂P = ∫ ω, ‖(x ω).ofLp j‖ ^ 2 ∂P := by
      intro j'
      have hid_norm : IdentDistrib (fun ω ↦ ‖(x ω).ofLp j'‖ ^ 2)
          (fun ω ↦ ‖(x ω).ofLp j‖ ^ 2) P P :=
        (hx_id j' j).comp (measurable_norm_sq measurable_id)
      exact hid_norm.integral_eq
    simp_rw [hsame]
    simp [Finset.sum_const, Finset.card_univ]
  have hrow_exp : ∀ i : Fin m,
      ∫ ω, ‖∑ j : Fin n, spec.op (W ω i j) ((x ω).ofLp j)‖ ^ 2 ∂P ≤
        ((K : ℝ) / (n : ℝ)) * (∑ j : Fin n, ∫ ω, ‖W ω i j‖ ^ 2 ∂P) *
          (∫ ω, ‖x ω‖ ^ 2 ∂P) := by
    intro i
    have hexpand : ∀ ω : Ω,
        ‖∑ j : Fin n, spec.op (W ω i j) ((x ω).ofLp j)‖ ^ 2 =
          ∑ j₁ : Fin n, ∑ j₂ : Fin n,
            inner ℝ (spec.op (W ω i j₁) ((x ω).ofLp j₁))
              (spec.op (W ω i j₂) ((x ω).ofLp j₂)) := by
      intro ω
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      rw [inner_sum]
    simp_rw [hexpand]
    have hterm_int : ∀ j₁ j₂ : Fin n,
        Integrable (fun ω ↦
          inner ℝ (spec.op (W ω i j₁) ((x ω).ofLp j₁))
            (spec.op (W ω i j₂) ((x ω).ofLp j₂))) P := by
      intro j₁ j₂
      have hm1 : Measurable (fun ω ↦ W ω i j₁) :=
        (measurable_pi_apply j₁).comp ((measurable_pi_apply i).comp hmW)
      have hm2 : Measurable (fun ω ↦ W ω i j₂) :=
        (measurable_pi_apply j₂).comp ((measurable_pi_apply i).comp hmW)
      have hmx1 : Measurable (fun ω ↦ (x ω).ofLp j₁) := measurable_ofLp_coord hmx j₁
      have hmx2 : Measurable (fun ω ↦ (x ω).ofLp j₂) := measurable_ofLp_coord hmx j₂
      have hop1 : Measurable (fun ω ↦ spec.op (W ω i j₁) ((x ω).ofLp j₁)) :=
        (continuous_convOp_pair spec).measurable.comp (hm1.prodMk hmx1)
      have hop2 : Measurable (fun ω ↦ spec.op (W ω i j₂) ((x ω).ofLp j₂)) :=
        (continuous_convOp_pair spec).measurable.comp (hm2.prodMk hmx2)
      have hind_j₁ : IndepFun (fun ω ↦ W ω i j₁) (fun ω ↦ (x ω).ofLp j₁) P :=
        hind_Wx.comp ((measurable_pi_apply j₁).comp (measurable_pi_apply i))
          (measurable_ofLp_coord measurable_id j₁)
      have hind_j₂ : IndepFun (fun ω ↦ W ω i j₂) (fun ω ↦ (x ω).ofLp j₂) P :=
        hind_Wx.comp ((measurable_pi_apply j₂).comp (measurable_pi_apply i))
          (measurable_ofLp_coord measurable_id j₂)
      have hnorm1 : Integrable (fun ω ↦ ‖spec.op (W ω i j₁) ((x ω).ofLp j₁)‖ ^ 2) P := by
        have hdom : Integrable (fun ω ↦ (K : ℝ) * (‖W ω i j₁‖ ^ 2 * ‖(x ω).ofLp j₁‖ ^ 2)) P := by
          have hiw : Integrable (fun ω ↦ ‖W ω i j₁‖ ^ 2) P := (hW_mem i j₁).integrable_norm_pow'
          have hix : Integrable (fun ω ↦ ‖(x ω).ofLp j₁‖ ^ 2) P := (hx_mem j₁).integrable_norm_pow'
          have hindn : IndepFun (fun ω ↦ ‖W ω i j₁‖ ^ 2) (fun ω ↦ ‖(x ω).ofLp j₁‖ ^ 2) P :=
            hind_j₁.comp (measurable_norm_sq measurable_id) (measurable_norm_sq measurable_id)
          exact (hindn.integrable_mul hiw hix).const_mul (K : ℝ)
        refine Integrable.mono' hdom (measurable_norm_sq hop1).aestronglyMeasurable ?_
        filter_upwards with ω
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have h1 := single_channel_conv_norm_le spec (W ω i j₁) ((x ω).ofLp j₁)
        have h2 : ‖spec.op (W ω i j₁) ((x ω).ofLp j₁)‖ ^ 2 ≤
            (Real.sqrt K * ‖W ω i j₁‖ * ‖(x ω).ofLp j₁‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
        rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg K)] at h2
        linarith
      have hnorm2 : Integrable (fun ω ↦ ‖spec.op (W ω i j₂) ((x ω).ofLp j₂)‖ ^ 2) P := by
        have hdom : Integrable (fun ω ↦ (K : ℝ) * (‖W ω i j₂‖ ^ 2 * ‖(x ω).ofLp j₂‖ ^ 2)) P := by
          have hiw : Integrable (fun ω ↦ ‖W ω i j₂‖ ^ 2) P := (hW_mem i j₂).integrable_norm_pow'
          have hix : Integrable (fun ω ↦ ‖(x ω).ofLp j₂‖ ^ 2) P := (hx_mem j₂).integrable_norm_pow'
          have hindn : IndepFun (fun ω ↦ ‖W ω i j₂‖ ^ 2) (fun ω ↦ ‖(x ω).ofLp j₂‖ ^ 2) P :=
            hind_j₂.comp (measurable_norm_sq measurable_id) (measurable_norm_sq measurable_id)
          exact (hindn.integrable_mul hiw hix).const_mul (K : ℝ)
        refine Integrable.mono' hdom (measurable_norm_sq hop2).aestronglyMeasurable ?_
        filter_upwards with ω
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have h1 := single_channel_conv_norm_le spec (W ω i j₂) ((x ω).ofLp j₂)
        have h2 : ‖spec.op (W ω i j₂) ((x ω).ofLp j₂)‖ ^ 2 ≤
            (Real.sqrt K * ‖W ω i j₂‖ * ‖(x ω).ofLp j₂‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
        rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg K)] at h2
        linarith
      have haesm : AEStronglyMeasurable (fun ω ↦
          inner ℝ (spec.op (W ω i j₁) ((x ω).ofLp j₁))
            (spec.op (W ω i j₂) ((x ω).ofLp j₂))) P :=
        (continuous_inner.measurable.comp (hop1.prodMk hop2)).aestronglyMeasurable
      have hsum_int : Integrable (fun ω ↦
          ‖spec.op (W ω i j₁) ((x ω).ofLp j₁)‖ ^ 2 +
            ‖spec.op (W ω i j₂) ((x ω).ofLp j₂)‖ ^ 2) P :=
        hnorm1.add hnorm2
      refine Integrable.mono' hsum_int haesm ?_
      filter_upwards with ω
      have hcs := abs_real_inner_le_norm (spec.op (W ω i j₁) ((x ω).ofLp j₁))
        (spec.op (W ω i j₂) ((x ω).ofLp j₂))
      have hsq := two_mul_le_add_sq ‖spec.op (W ω i j₁) ((x ω).ofLp j₁)‖
        ‖spec.op (W ω i j₂) ((x ω).ofLp j₂)‖
      rw [Real.norm_eq_abs]
      nlinarith
    rw [integral_finsetSum _ fun j₁ _ ↦
      integrable_finsetSum _ fun j₂ _ ↦ hterm_int j₁ j₂]
    simp_rw [integral_finsetSum _ fun j₂ _ ↦ hterm_int _ j₂]
    have hoff_zero : ∀ j₁ j₂ : Fin n, j₁ ≠ j₂ →
        ∫ ω, inner ℝ (spec.op (W ω i j₁) ((x ω).ofLp j₁))
          (spec.op (W ω i j₂) ((x ω).ofLp j₂)) ∂P = 0 := by
      intro j₁ j₂ hne
      have hmap_prod : P.map (fun ω ↦ (W ω, x ω)) = (P.map W).prod (P.map x) :=
        (indepFun_iff_map_prod_eq_prod_map_map hmW.aemeasurable hmx.aemeasurable).mp hind_Wx
      let f : StdConvWeights m n K × MultiChannelVec n D → ℝ := fun p ↦
        inner ℝ (spec.op (p.1 i j₁) (p.2.ofLp j₁)) (spec.op (p.1 i j₂) (p.2.ofLp j₂))
      have hf_meas : Measurable f := by
        have hw1 : Measurable (fun p : StdConvWeights m n K × MultiChannelVec n D ↦ p.1 i j₁) :=
          (measurable_pi_apply j₁).comp ((measurable_pi_apply i).comp measurable_fst)
        have hw2 : Measurable (fun p : StdConvWeights m n K × MultiChannelVec n D ↦ p.1 i j₂) :=
          (measurable_pi_apply j₂).comp ((measurable_pi_apply i).comp measurable_fst)
        have h1 : Measurable (fun p : StdConvWeights m n K × MultiChannelVec n D ↦
            spec.op (p.1 i j₁) (p.2.ofLp j₁)) :=
          (continuous_convOp_pair spec).measurable.comp
            (hw1.prodMk (measurable_ofLp_coord measurable_snd j₁))
        have h2 : Measurable (fun p : StdConvWeights m n K × MultiChannelVec n D ↦
            spec.op (p.1 i j₂) (p.2.ofLp j₂)) :=
          (continuous_convOp_pair spec).measurable.comp
            (hw2.prodMk (measurable_ofLp_coord measurable_snd j₂))
        exact continuous_inner.measurable.comp (h1.prodMk h2)
      have hf_int_map : Integrable f (P.map (fun ω ↦ (W ω, x ω))) :=
        (integrable_map_measure hf_meas.aestronglyMeasurable
          (hmW.prodMk hmx).aemeasurable).mpr (hterm_int j₁ j₂)
      have hf_int_prod : Integrable f ((P.map W).prod (P.map x)) := by
        rwa [← hmap_prod]
      have hrewrite : ∫ ω, f (W ω, x ω) ∂P = ∫ p, f p ∂(P.map (fun ω ↦ (W ω, x ω))) :=
        (integral_map (hmW.prodMk hmx).aemeasurable hf_meas.aestronglyMeasurable).symm
      change ∫ ω, f (W ω, x ω) ∂P = 0
      rw [hrewrite, hmap_prod, integral_prod_symm f hf_int_prod]
      have hinner_zero : ∀ v : MultiChannelVec n D,
          ∫ w, f (w, v) ∂(P.map W) = 0 := by
        intro v
        have hm_slice : AEStronglyMeasurable (fun w ↦ f (w, v)) (P.map W) :=
          (hf_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        rw [integral_map hmW.aemeasurable hm_slice]
        have hind_w : IndepFun (fun ω ↦ W ω i j₁) (fun ω ↦ W ω i j₂) P := by
          have hij : (⟨i, j₁⟩ : Fin m × Fin n) ≠ ⟨i, j₂⟩ := by
            intro h
            exact hne (congrArg Prod.snd h)
          exact hW_inp.indep_W.indepFun hij
        exact integral_inner_indep_zero_mean P spec hind_w (hW_mem i j₁) (hW_mem i j₂)
          (hW_inp.zero_mean_W i j₁) (v.ofLp j₁) (v.ofLp j₂)
      simp_rw [hinner_zero]
      simp
    have hdiag_le : ∀ j : Fin n,
        ∫ ω, inner ℝ (spec.op (W ω i j) ((x ω).ofLp j))
          (spec.op (W ω i j) ((x ω).ofLp j)) ∂P ≤
          ((K : ℝ) / (n : ℝ)) * (∫ ω, ‖W ω i j‖ ^ 2 ∂P) * (∫ ω, ‖x ω‖ ^ 2 ∂P) := by
      intro j
      simp_rw [real_inner_self_eq_norm_sq]
      have hind_j : IndepFun (fun ω ↦ W ω i j) (fun ω ↦ (x ω).ofLp j) P :=
        hind_Wx.comp ((measurable_pi_apply j).comp (measurable_pi_apply i))
          (measurable_ofLp_coord measurable_id j)
      have hiw : Integrable (fun ω ↦ ‖W ω i j‖ ^ 2) P := (hW_mem i j).integrable_norm_pow'
      have hix : Integrable (fun ω ↦ ‖(x ω).ofLp j‖ ^ 2) P := (hx_mem j).integrable_norm_pow'
      have hindn : IndepFun (fun ω ↦ ‖W ω i j‖ ^ 2) (fun ω ↦ ‖(x ω).ofLp j‖ ^ 2) P :=
        hind_j.comp (measurable_norm_sq measurable_id) (measurable_norm_sq measurable_id)
      have hdom : Integrable (fun ω ↦ (K : ℝ) * (‖W ω i j‖ ^ 2 * ‖(x ω).ofLp j‖ ^ 2)) P :=
        (hindn.integrable_mul hiw hix).const_mul (K : ℝ)
      have hmul_int : ∫ ω, ‖W ω i j‖ ^ 2 * ‖(x ω).ofLp j‖ ^ 2 ∂P =
          (∫ ω, ‖W ω i j‖ ^ 2 ∂P) * ∫ ω, ‖(x ω).ofLp j‖ ^ 2 ∂P :=
        hindn.integral_mul_eq_mul_integral hiw.aestronglyMeasurable hix.aestronglyMeasurable
      calc ∫ ω, ‖spec.op (W ω i j) ((x ω).ofLp j)‖ ^ 2 ∂P
          ≤ ∫ ω, (K : ℝ) * (‖W ω i j‖ ^ 2 * ‖(x ω).ofLp j‖ ^ 2) ∂P := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) hdom ?_
            filter_upwards with ω
            have h1 := single_channel_conv_norm_le spec (W ω i j) ((x ω).ofLp j)
            have h2 : ‖spec.op (W ω i j) ((x ω).ofLp j)‖ ^ 2 ≤
                (Real.sqrt K * ‖W ω i j‖ * ‖(x ω).ofLp j‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) h1 2
            rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg K)] at h2
            linarith
        _ = (K : ℝ) * ∫ ω, ‖W ω i j‖ ^ 2 * ‖(x ω).ofLp j‖ ^ 2 ∂P :=
            integral_const_mul _ _
        _ = (K : ℝ) * ((∫ ω, ‖W ω i j‖ ^ 2 ∂P) * ∫ ω, ‖(x ω).ofLp j‖ ^ 2 ∂P) := by
            rw [hmul_int]
        _ = ((K : ℝ) / (n : ℝ)) * (∫ ω, ‖W ω i j‖ ^ 2 ∂P) * (∫ ω, ‖x ω‖ ^ 2 ∂P) := by
            rw [hx_chan_eq j]
            field_simp [hn_pos.ne']
    have hsum_j₁ : ∀ j₁ : Fin n,
        (∑ j₂ : Fin n, ∫ ω, inner ℝ (spec.op (W ω i j₁) ((x ω).ofLp j₁))
          (spec.op (W ω i j₂) ((x ω).ofLp j₂)) ∂P) =
        ∫ ω, inner ℝ (spec.op (W ω i j₁) ((x ω).ofLp j₁))
          (spec.op (W ω i j₁) ((x ω).ofLp j₁)) ∂P := by
      intro j₁
      refine Finset.sum_eq_single j₁ ?_ ?_
      · intro j₂ _ hne
        exact hoff_zero j₁ j₂ hne.symm
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ j₁))
    simp_rw [hsum_j₁]
    calc ∑ j : Fin n, ∫ ω, inner ℝ (spec.op (W ω i j) ((x ω).ofLp j))
          (spec.op (W ω i j) ((x ω).ofLp j)) ∂P
        ≤ ∑ j : Fin n, ((K : ℝ) / (n : ℝ)) * (∫ ω, ‖W ω i j‖ ^ 2 ∂P) * (∫ ω, ‖x ω‖ ^ 2 ∂P) :=
          Finset.sum_le_sum fun j _ ↦ hdiag_le j
      _ = ((K : ℝ) / (n : ℝ)) * (∑ j : Fin n, ∫ ω, ‖W ω i j‖ ^ 2 ∂P) *
            (∫ ω, ‖x ω‖ ^ 2 ∂P) := by
          rw [← Finset.sum_mul, Finset.mul_sum]
  have hout_int : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      Integrable (fun ω ↦ ‖(stdConvApply spec (W ω) (x ω)).ofLp i‖ ^ 2) P := by
    intro i _
    have hdom : Integrable (fun ω ↦ (K : ℝ) * (paramNormSq (W ω) * ‖x ω‖ ^ 2)) P := by
      have hint_W := integrable_paramNormSq P W hW_mem
      have hint_x := integrable_multiChannel_norm_sq P x hx_mem
      have hind_norm : IndepFun (fun ω ↦ paramNormSq (W ω)) (fun ω ↦ ‖x ω‖ ^ 2) P :=
        hind_Wx.comp measurable_paramNormSq (measurable_norm_sq measurable_id)
      exact (hind_norm.integrable_mul hint_W hint_x).const_mul (K : ℝ)
    have haesm : AEStronglyMeasurable
        (fun ω ↦ ‖(stdConvApply spec (W ω) (x ω)).ofLp i‖ ^ 2) P :=
      (measurable_norm_sq (measurable_ofLp_coord
        ((continuous_stdConvApply_pair spec).measurable.comp (hmW.prodMk hmx))
        i)).aestronglyMeasurable
    refine Integrable.mono' hdom haesm ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 := young_conv_norm_sq_le spec (W ω) (x ω)
    rw [PiLp.norm_sq_eq_of_L2] at h1
    have hle_sum : ‖(stdConvApply spec (W ω) (x ω)).ofLp i‖ ^ 2 ≤
        ∑ i' : Fin m, ‖(stdConvApply spec (W ω) (x ω)).ofLp i'‖ ^ 2 :=
      Finset.single_le_sum (f := fun i' : Fin m ↦ ‖(stdConvApply spec (W ω) (x ω)).ofLp i'‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    linarith
  have hlhs_eq : (fun ω ↦ ‖stdConvApply spec (W ω) (x ω)‖ ^ 2) =
      fun ω ↦ ∑ i : Fin m, ‖(stdConvApply spec (W ω) (x ω)).ofLp i‖ ^ 2 := by
    ext ω
    exact PiLp.norm_sq_eq_of_L2 (fun _ : Fin m ↦ ChannelVec D) (stdConvApply spec (W ω) (x ω))
  rw [hlhs_eq, integral_finsetSum _ hout_int]
  simp_rw [stdConvApply_apply]
  calc ∑ i : Fin m, ∫ ω, ‖∑ j : Fin n, spec.op (W ω i j) ((x ω).ofLp j)‖ ^ 2 ∂P
      ≤ ∑ i : Fin m, ((K : ℝ) / (n : ℝ)) * (∑ j : Fin n, ∫ ω, ‖W ω i j‖ ^ 2 ∂P) *
          (∫ ω, ‖x ω‖ ^ 2 ∂P) :=
        Finset.sum_le_sum fun i _ ↦ hrow_exp i
    _ = ((K : ℝ) / (n : ℝ)) * (∫ ω, paramNormSq (W ω) ∂P) * (∫ ω, ‖x ω‖ ^ 2 ∂P) := by
        have hint_W_ij : ∀ (i : Fin m) (j : Fin n),
            Integrable (fun ω ↦ ‖W ω i j‖ ^ 2) P := fun i j ↦ (hW_mem i j).integrable_norm_pow'
        simp_rw [paramNormSq_def]
        rw [integral_finsetSum _ fun i _ ↦
          integrable_finsetSum _ fun j _ ↦ hint_W_ij i j]
        simp_rw [integral_finsetSum _ fun j _ ↦ hint_W_ij _ j]
        rw [← Finset.sum_mul, Finset.mul_sum]

end

end Papers.arxiv_2310_12461
