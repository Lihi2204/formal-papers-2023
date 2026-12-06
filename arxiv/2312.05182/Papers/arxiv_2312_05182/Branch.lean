module

/- Source paper attribution (adapted work):
   Adapted from: Lukas Schoug, "Scaling properties of a random Yule tree embedded in R^D",
   arXiv:2312.05182, https://arxiv.org/abs/2312.05182. Copyright (c) 2023 Lukas Schoug,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the preprint;
   no endorsement by the original author is implied.
-/

public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
public import TauCeti.Probability.Renewal.Exponential.Basic

import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Uniform.Sphere.Moments
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Branches and Approximate Coordinate Projections

This module formalizes Definitions 3.1–3.2 and Lemma 3.3 of Section 3 ("Branches and their
approximate projections") of Lukas Schoug, *Scaling properties of a random
Yule tree embedded in $\mathbb{R}^{\mathfrak{D}}$* (`arXiv:2312.05182`,
`random_tree_mprf_revised.tex`, revised 2024-06-24). The approximate radius bounds and Hausdorff
convergence in probability (Eq. (3.1) and Lemma 3.4) are developed in
`Papers.arxiv_2312_05182.BranchCollapse`.

## Main declarations

### Canonical sample space, branch process, and equivalence of Definitions 3.1 and 3.2
* `Papers.arxiv_2312_05182.BranchSampleSpace`, `Papers.arxiv_2312_05182.branchMeasure`:
  canonical i.i.d. sample space `ℕ → ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1` and
  product law `(expMeasure lam).prod (TauCeti.Probability.uniformSphereMeasure _)`.
* `Papers.arxiv_2312_05182.branchJumpCount`: renewal jump count on `[0, t]` via
  `TauCeti.Probability.renewalCountNat`, with Poisson law
  `poissonMeasure (Real.toNNReal (lam * t))`.
* `Papers.arxiv_2312_05182.branchProcess`, `Papers.arxiv_2312_05182.branchStepAt`,
  `Papers.arxiv_2312_05182.branchRange`: continuous-time unit-speed piecewise-linear branch
  process, conditional residual-step representation, and traced range
  `branchProcess '' Set.Icc s₁ s₂`.
* `Papers.arxiv_2312_05182.lipschitzWith_branchProcess`,
  `Papers.arxiv_2312_05182.norm_branchProcess_le`:
  Lipschitz-1 path regularity and unit-speed norm bound `‖branchProcess tSeq νSeq t‖ ≤ t`.
* `Papers.arxiv_2312_05182.branchProcess_eq_sum_branchStepAt`,
  `Papers.arxiv_2312_05182.hasLaw_branchJumpCount_branchMeasure`: equivalence of Definitions 3.1
  and 3.2.
* `Papers.arxiv_2312_05182.erratum_def_branch1_literal_index_empty`: witness for the `0`-indexing
  offset in Definition 3.1.

### Approximate projections and Lemma 3.3
* `Papers.arxiv_2312_05182.approxBranchVec`, `Papers.arxiv_2312_05182.approxBranchProj`,
  `Papers.arxiv_2312_05182.branchFiltration`, `Papers.arxiv_2312_05182.printedBranchFiltration`,
  `Papers.arxiv_2312_05182.printedBranchFiltrationFromOne`.
* `Papers.arxiv_2312_05182.memLp_approxBranchProj`,
  `Papers.arxiv_2312_05182.integral_approxBranchProj_eq_zero`,
  `Papers.arxiv_2312_05182.variance_approxBranchProj_eq`,
  `Papers.arxiv_2312_05182.variance_approxBranchProj_le`,
  `Papers.arxiv_2312_05182.covariance_approxBranchProj_eq_zero`,
  `Papers.arxiv_2312_05182.martingale_approxBranchProj`: all four parts of Lemma 3.3.
* `Papers.arxiv_2312_05182.erratum_lem_projections_not_stronglyMeasurable_printedFiltration`,
  `Papers.arxiv_2312_05182.erratum_lem_projections_not_martingale_printedFiltration`: witnesses
  showing that omitting `j = 0` in the printed filtration `1 ≤ j ≤ k` violates adaptedness at
  every `k ≥ 1` and hence violates the martingale property for `(X_k^n)_{k ≥ 1}`.

## Source correspondence

* Section 3, Definitions 3.1–3.2 (lines 242–256), and Lemma 3.3 (lines 269–277) of
  `random_tree_mprf_revised.tex`.

## Formalization notes

1. Definition 3.1 (lines 245–247): the literal index set
   `{j ≥ 0 : ∑_{i=0}^j t_i ≤ t < ∑_{i=0}^{j+1} t_i}` is empty whenever `t < t_0` (which occurs with
   positive probability `exp (-lam * t)`), because `j = 0` requires `t_0 ≤ t`. Using the standard
   renewal jump count `N_B(t) = #{n ≥ 1 : ∑_{i < n} t_i ≤ t}` resolves this; witnessed by
   `Papers.arxiv_2312_05182.erratum_def_branch1_literal_index_empty`.
2. Section 3 / Lemma 3.3(iv) (lines 268, 275): the printed text defines
   `ℱ_k = σ(t_j, ν_j : 1 ≤ j ≤ k)` omitting `j = 0`, under which `X_k^n = ∑_{i=0}^k t_i ν_i^n` is
   not adapted to `ℱ_k` for any `k ≥ 1` and hence `(X_k^n)_{k ≥ 1}` is not a martingale; witnessed
   by `Papers.arxiv_2312_05182.erratum_lem_projections_not_stronglyMeasurable_printedFiltration`
   and `Papers.arxiv_2312_05182.erratum_lem_projections_not_martingale_printedFiltration`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators RealInnerProductSpace

namespace Papers.arxiv_2312_05182

/-! ### 1. Canonical Branch Sample Space and Definitions 3.1–3.2 -/

section SampleSpace

private lemma nontrivial_euclideanSpace_fin (D : ℕ) [NeZero D] :
    Nontrivial (EuclideanSpace ℝ (Fin D)) :=
  Module.nontrivial_of_finrank_pos (R := ℝ) (M := EuclideanSpace ℝ (Fin D))
    (by simpa [finrank_euclideanSpace_fin] using Nat.pos_of_ne_zero (NeZero.ne D))

/-- Canonical sample space for a single branch in `ℝ^D`: a sequence of pairs `(t_i, ν_i)`
representing exponential step durations and unit-sphere directions. -/
abbrev BranchSampleSpace (D : ℕ) : Type :=
  ℕ → ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1

/-- Canonical probability law on `BranchSampleSpace D` for intensity `lam : ℝ`: the infinite product
of `(expMeasure lam).prod (TauCeti.Probability.uniformSphereMeasure _)`. -/
@[expose] def branchMeasure (D : ℕ) (lam : ℝ) : Measure (BranchSampleSpace D) :=
  Measure.infinitePi (fun _ : ℕ ↦
    (expMeasure lam).prod (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D))))

lemma branchMeasure_def (D : ℕ) (lam : ℝ) :
    branchMeasure D lam = Measure.infinitePi (fun _ : ℕ ↦
      (expMeasure lam).prod
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D)))) :=
  rfl

private lemma isProbabilityMeasure_stepPair (D : ℕ) [NeZero D] {lam : ℝ} (hlam : 0 < lam) :
    IsProbabilityMeasure ((expMeasure lam).prod
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D)))) :=
  have : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  have : Nontrivial (EuclideanSpace ℝ (Fin D)) := nontrivial_euclideanSpace_fin D
  have : IsProbabilityMeasure
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D))) :=
    TauCeti.Probability.isProbabilityMeasure_uniformSphereMeasure
  inferInstance

/-- `branchMeasure D lam` is a probability measure whenever `D ≠ 0` and `0 < lam`. -/
theorem isProbabilityMeasure_branchMeasure (D : ℕ) [NeZero D] {lam : ℝ} (hlam : 0 < lam) :
    IsProbabilityMeasure (branchMeasure D lam) := by
  have := isProbabilityMeasure_stepPair D hlam
  rw [branchMeasure_def]
  infer_instance

/-- Coordinate pairs `ω ↦ ((ω i).1, (ω i).2)` are mutually independent under `branchMeasure`. -/
theorem iIndepFun_branchMeasure (D : ℕ) [NeZero D] {lam : ℝ} (hlam : 0 < lam) :
    iIndepFun (fun i (ω : BranchSampleSpace D) ↦ ω i) (branchMeasure D lam) := by
  have := isProbabilityMeasure_stepPair D hlam
  rw [branchMeasure_def]
  exact iIndepFun_infinitePi (X := fun _ x ↦ x) (fun _ ↦ measurable_id)

/-- Each step time `ω ↦ (ω i).1` has law `expMeasure lam` under `branchMeasure D lam`. -/
theorem hasLaw_fst_branchMeasure (D : ℕ) [NeZero D] {lam : ℝ} (hlam : 0 < lam) (i : ℕ) :
    HasLaw (fun ω : BranchSampleSpace D ↦ (ω i).1) (expMeasure lam) (branchMeasure D lam) := by
  have := isProbabilityMeasure_stepPair D hlam
  refine ⟨(measurable_fst.comp (measurable_pi_apply i)).aemeasurable, ?_⟩
  rw [← Function.comp_def Prod.fst, ← Measure.map_map measurable_fst (measurable_pi_apply i),
    branchMeasure_def, Measure.infinitePi_map_eval, Measure.map_fst_prod, measure_univ, one_smul]

/-- Each direction `ω ↦ (ω i).2` has law `uniformSphereMeasure` under `branchMeasure D lam`. -/
theorem hasLaw_snd_branchMeasure (D : ℕ) [NeZero D] {lam : ℝ} (hlam : 0 < lam) (i : ℕ) :
    HasLaw (fun ω : BranchSampleSpace D ↦ (ω i).2)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D)))
      (branchMeasure D lam) := by
  have : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  have := isProbabilityMeasure_stepPair D hlam
  refine ⟨(measurable_snd.comp (measurable_pi_apply i)).aemeasurable, ?_⟩
  rw [← Function.comp_def Prod.snd, ← Measure.map_map measurable_snd (measurable_pi_apply i),
    branchMeasure_def, Measure.infinitePi_map_eval, Measure.map_snd_prod, measure_univ, one_smul]

/-- At each step `i`, the duration `(ω i).1` and direction `(ω i).2` are independent under
`branchMeasure D lam`. -/
theorem indepFun_fst_snd_branchMeasure (D : ℕ) [NeZero D] {lam : ℝ} (hlam : 0 < lam) (i : ℕ) :
    IndepFun (fun ω : BranchSampleSpace D ↦ (ω i).1)
      (fun ω : BranchSampleSpace D ↦ (ω i).2) (branchMeasure D lam) := by
  have := isProbabilityMeasure_branchMeasure D hlam
  have := isProbabilityMeasure_stepPair D hlam
  have hlaw_i : HasLaw (fun ω : BranchSampleSpace D ↦ ((ω i).1, (ω i).2))
      ((expMeasure lam).prod (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D))))
      (branchMeasure D lam) := ⟨(measurable_pi_apply i).aemeasurable, by
    rw [branchMeasure_def, Measure.infinitePi_map_eval]⟩
  exact (indepFun_iff_hasLaw_prodMk_prod (hasLaw_fst_branchMeasure D hlam i)
    (hasLaw_snd_branchMeasure D hlam i)).2 hlaw_i

end SampleSpace

section BranchProcess

variable {D : ℕ}

/-- The renewal jump count `N_B(t)` for a branch with step lengths `tSeq`: the number of
completed steps in `[0, t]`, computed via `TauCeti.Probability.renewalCountNat` on
`fun i ↦ Real.toNNReal (tSeq i)`. -/
@[expose] def branchJumpCount (tSeq : ℕ → ℝ) (t : ℝ) : ℕ :=
  TauCeti.Probability.renewalCountNat (fun i (_ : Unit) ↦ Real.toNNReal (tSeq i))
    (Real.toNNReal t) ()

lemma branchJumpCount_def (tSeq : ℕ → ℝ) (t : ℝ) :
    branchJumpCount tSeq t =
      TauCeti.Probability.renewalCountNat (fun i (_ : Unit) ↦ Real.toNNReal (tSeq i))
        (Real.toNNReal t) () := rfl

lemma branchJumpCount_eq_renewalCountNat {Ω : Type*} (tSeq : ℕ → Ω → ℝ) (t : ℝ) (ω : Ω) :
    branchJumpCount (fun i ↦ tSeq i ω) t =
      TauCeti.Probability.renewalCountNat (fun i ω' ↦ Real.toNNReal (tSeq i ω'))
        (Real.toNNReal t) ω := by
  have harr : (fun n ↦ TauCeti.Probability.arrival
      (fun i (_ : Unit) ↦ Real.toNNReal (tSeq i ω)) n ()) =
      (fun n ↦ TauCeti.Probability.arrival (fun i ω' ↦ Real.toNNReal (tSeq i ω')) n ω) := by
    funext n; simp [TauCeti.Probability.arrival_def]
  have hrc :
      TauCeti.Probability.renewalCount (fun i (_ : Unit) ↦ Real.toNNReal (tSeq i ω))
          (Real.toNNReal t) () =
        TauCeti.Probability.renewalCount (fun i ω' ↦ Real.toNNReal (tSeq i ω'))
          (Real.toNNReal t) ω := by
    simp [TauCeti.Probability.renewalCount_def, funext_iff.1 harr]
  rw [branchJumpCount_def, TauCeti.Probability.renewalCountNat_def,
    TauCeti.Probability.renewalCountNat_def, harr, hrc]

lemma branchJumpCount_eq_zero_of_lt_first {tSeq : ℕ → ℝ} {t : ℝ} (ht : max 0 t < max 0 (tSeq 0)) :
    branchJumpCount tSeq t = 0 := by
  by_cases hlim : Tendsto (fun n ↦ TauCeti.Probability.arrival
      (fun i (_ : Unit) ↦ Real.toNNReal (tSeq i)) n ()) atTop atTop
  · apply (TauCeti.Probability.renewalCountNat_eq_iff hlim).2
    refine ⟨by simp, ?_⟩
    simpa [TauCeti.Probability.arrival_def, ← NNReal.coe_lt_coe, max_comm] using ht
  · exact TauCeti.Probability.renewalCountNat_eq_zero_of_not_tendsto _ hlim _

@[simp, grind =]
lemma branchJumpCount_nonpos (tSeq : ℕ → ℝ) {t : ℝ} (ht : t ≤ 0) (h0 : 0 < tSeq 0) :
    branchJumpCount tSeq t = 0 :=
  branchJumpCount_eq_zero_of_lt_first (by simpa [ht] using h0)

/-- If arrival times tend to infinity, `branchJumpCount tSeq t = n` characterizes the renewal
interval `∑ i < n, max 0 (tSeq i) ≤ max 0 t < ∑ i < n + 1, max 0 (tSeq i)`. -/
lemma branchJumpCount_eq_iff_of_tendsto {tSeq : ℕ → ℝ}
    (htend : Tendsto (fun n ↦ ∑ i ∈ Finset.range n, Real.toNNReal (tSeq i)) atTop atTop)
    {t : ℝ} {n : ℕ} :
    branchJumpCount tSeq t = n ↔
      ∑ i ∈ Finset.range n, max 0 (tSeq i) ≤ max 0 t ∧
        max 0 t < ∑ i ∈ Finset.range (n + 1), max 0 (tSeq i) := by
  have hlim : Tendsto (fun k ↦ TauCeti.Probability.arrival
      (fun i (_ : Unit) ↦ Real.toNNReal (tSeq i)) k ()) atTop atTop := by
    simpa [TauCeti.Probability.arrival_def] using htend
  rw [branchJumpCount_def, TauCeti.Probability.renewalCountNat_eq_iff hlim]
  simp only [TauCeti.Probability.arrival_def, ← NNReal.coe_le_coe, ← NNReal.coe_lt_coe,
    NNReal.coe_sum, Real.coe_toNNReal', max_comm]

lemma sum_range_branchJumpCount_le {tSeq : ℕ → ℝ}
    (htend : Tendsto (fun n ↦ ∑ i ∈ Finset.range n, Real.toNNReal (tSeq i)) atTop atTop)
    (t : ℝ) :
    ∑ i ∈ Finset.range (branchJumpCount tSeq t), max 0 (tSeq i) ≤ max 0 t :=
  ((branchJumpCount_eq_iff_of_tendsto htend).1 rfl).1

lemma lt_sum_range_branchJumpCount_succ {tSeq : ℕ → ℝ}
    (htend : Tendsto (fun n ↦ ∑ i ∈ Finset.range n, Real.toNNReal (tSeq i)) atTop atTop)
    (t : ℝ) :
    max 0 t < ∑ i ∈ Finset.range (branchJumpCount tSeq t + 1), max 0 (tSeq i) :=
  ((branchJumpCount_eq_iff_of_tendsto htend).1 rfl).2

lemma branchJumpCount_mono {tSeq : ℕ → ℝ} :
    Monotone (branchJumpCount tSeq) := by
  intro s t hst
  simpa [branchJumpCount_def] using
    TauCeti.Probability.monotone_renewalCountNat
      (fun i (_ : Unit) ↦ Real.toNNReal (tSeq i)) () (Real.toNNReal_le_toNNReal hst)

/-- For general sequences of independent `Exp(lam)` durations on a probability space `(Ω, P)`,
`branchJumpCount (tSeq · ω) t` has the Poisson law `poissonMeasure (Real.toNNReal (lam * t))`
for `0 < lam` and `0 ≤ t`. -/
theorem hasLaw_branchJumpCount_poissonMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {tSeq : ℕ → Ω → ℝ}
    (ht_indep : iIndepFun tSeq P) {lam : ℝ} (ht_law : ∀ i, HasLaw (tSeq i) (expMeasure lam) P)
    (hlam : 0 < lam) {t : ℝ} (ht : 0 ≤ t) :
    HasLaw (fun ω ↦ branchJumpCount (fun i ↦ tSeq i ω) t)
      (poissonMeasure (Real.toNNReal (lam * t))) P := by
  have hT_indep : iIndepFun (fun i ω ↦ Real.toNNReal (tSeq i ω)) P :=
    ht_indep.comp (fun _ ↦ Real.toNNReal) (fun _ ↦ measurable_real_toNNReal)
  have hT_law : ∀ i, HasLaw (fun ω ↦ ((Real.toNNReal (tSeq i ω) : ℝ≥0) : ℝ))
      (expMeasure (Real.toNNReal lam : ℝ≥0)) P := by
    intro i
    rw [Real.coe_toNNReal lam hlam.le]
    refine (ht_law i).congr ?_
    filter_upwards [TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (ht_law i)] with ω hω
    exact Real.coe_toNNReal _ hω.le
  have hpoi := TauCeti.Probability.hasLaw_renewalCountNat_poissonMeasure hT_indep hT_law
    (Real.toNNReal t)
  have hmul : Real.toNNReal lam * Real.toNNReal t = Real.toNNReal (lam * t) := by
    ext
    simp [Real.coe_toNNReal _ hlam.le, Real.coe_toNNReal _ ht,
      Real.coe_toNNReal _ (mul_nonneg hlam.le ht)]
  rw [hmul] at hpoi
  simpa only [branchJumpCount_eq_renewalCountNat] using hpoi

/-- On the canonical sample space, `branchJumpCount (fun i ↦ (ω i).1) t` has the Poisson law
`poissonMeasure (Real.toNNReal (lam * t))`. -/
theorem hasLaw_branchJumpCount_branchMeasure (D : ℕ) [NeZero D] {lam : ℝ} (hlam : 0 < lam)
    {t : ℝ} (ht : 0 ≤ t) :
    HasLaw (fun ω : BranchSampleSpace D ↦ branchJumpCount (fun i ↦ (ω i).1) t)
      (poissonMeasure (Real.toNNReal (lam * t))) (branchMeasure D lam) := by
  have hindep : iIndepFun (fun i (ω : BranchSampleSpace D) ↦ (ω i).1) (branchMeasure D lam) :=
    (iIndepFun_branchMeasure D hlam).comp (fun _ p ↦ p.1) (fun _ ↦ measurable_fst)
  exact hasLaw_branchJumpCount_poissonMeasure hindep (hasLaw_fst_branchMeasure D hlam) hlam ht

/-- Continuous-time unit-speed branch process `B_λ(t)` in `ℝ^D` from step durations `tSeq` and
directions `νSeq` (Definition 3.1). With `n = branchJumpCount tSeq t`, it sums the completed
steps `max 0 (tSeq i) • νSeq i` for `i < n` plus the residual increment
`(max 0 t - ∑ i < n, max 0 (tSeq i)) • νSeq n`. -/
@[expose]
def branchProcess (tSeq : ℕ → ℝ) (νSeq : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1)
    (t : ℝ) : EuclideanSpace ℝ (Fin D) :=
  let n := branchJumpCount tSeq t
  ∑ i ∈ Finset.range n, max 0 (tSeq i) • (νSeq i : EuclideanSpace ℝ (Fin D)) +
    (max 0 t - ∑ i ∈ Finset.range n, max 0 (tSeq i)) • (νSeq n : EuclideanSpace ℝ (Fin D))

lemma branchProcess_def (tSeq : ℕ → ℝ)
    (νSeq : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1) (t : ℝ) :
    branchProcess tSeq νSeq t =
      ∑ i ∈ Finset.range (branchJumpCount tSeq t),
          max 0 (tSeq i) • (νSeq i : EuclideanSpace ℝ (Fin D)) +
        (max 0 t - ∑ i ∈ Finset.range (branchJumpCount tSeq t), max 0 (tSeq i)) •
          (νSeq (branchJumpCount tSeq t) : EuclideanSpace ℝ (Fin D)) :=
  rfl

lemma branchProcess_of_nonpos (tSeq : ℕ → ℝ)
    (νSeq : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1) {t : ℝ} (ht : t ≤ 0) :
    branchProcess tSeq νSeq t = 0 := by
  rw [branchProcess_def]
  set n := branchJumpCount tSeq t
  have hsum : ∑ i ∈ Finset.range n, max 0 (tSeq i) = 0 := by
    by_cases hlim : Tendsto (fun k ↦ TauCeti.Probability.arrival
        (fun i (_ : Unit) ↦ Real.toNNReal (tSeq i)) k ()) atTop atTop
    · have hle : ∑ i ∈ Finset.range n, max 0 (tSeq i) ≤ max 0 t :=
        sum_range_branchJumpCount_le (by simpa [TauCeti.Probability.arrival_def] using hlim) t
      have hge : 0 ≤ ∑ i ∈ Finset.range n, max 0 (tSeq i) :=
        Finset.sum_nonneg fun _ _ ↦ le_max_left _ _
      linarith [max_eq_left ht]
    · have hn0 : n = 0 := TauCeti.Probability.renewalCountNat_eq_zero_of_not_tendsto _ hlim _
      simp [hn0]
  have heach : ∀ i ∈ Finset.range n, max 0 (tSeq i) = 0 := by
    intro i hi
    have hnonneg : ∀ j ∈ Finset.range n, 0 ≤ max 0 (tSeq j) := fun _ _ ↦ le_max_left _ _
    exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).1 hsum i hi
  have hvec : ∑ i ∈ Finset.range n, max 0 (tSeq i) • (νSeq i : EuclideanSpace ℝ (Fin D)) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by simp [heach i hi]
  simp [hvec, hsum, max_eq_left ht]

@[simp, grind =]
theorem branchProcess_zero (tSeq : ℕ → ℝ)
    (νSeq : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1) :
    branchProcess tSeq νSeq 0 = 0 :=
  branchProcess_of_nonpos tSeq νSeq le_rfl

/-- Every branch trajectory `t ↦ branchProcess tSeq νSeq t` is `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_branchProcess (tSeq : ℕ → ℝ)
    (νSeq : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1) :
    LipschitzWith 1 (branchProcess tSeq νSeq) := by
  refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
  simp only [NNReal.coe_one, one_mul]
  wlog hst : s ≤ t generalizing s t
  · rw [dist_comm, dist_comm s t]
    exact this t s (le_of_not_ge hst)
  rw [dist_eq_norm, Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hst), neg_sub]
  by_cases hlim : Tendsto (fun k ↦ TauCeti.Probability.arrival
      (fun i (_ : Unit) ↦ Real.toNNReal (tSeq i)) k ()) atTop atTop
  · have htend : Tendsto (fun k ↦ ∑ i ∈ Finset.range k, Real.toNNReal (tSeq i)) atTop atTop := by
      simpa [TauCeti.Probability.arrival_def] using hlim
    have hdiff_nonneg {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
        ‖branchProcess tSeq νSeq v - branchProcess tSeq νSeq u‖ ≤ v - u := by
      have hv : 0 ≤ v := hu.trans huv
      set m := branchJumpCount tSeq u; set n := branchJumpCount tSeq v
      have hu_lt := lt_sum_range_branchJumpCount_succ htend u
      have hv_le := sum_range_branchJumpCount_le htend v
      rw [max_eq_right hu] at hu_lt; rw [max_eq_right hv] at hv_le
      rcases eq_or_lt_of_le (branchJumpCount_mono huv) with h_eq | h_lt
      · rw [branchProcess_def, branchProcess_def, ← h_eq, max_eq_right hu, max_eq_right hv]
        have hsub : (∑ i ∈ Finset.range m, max 0 (tSeq i) • (νSeq i : EuclideanSpace ℝ (Fin D)) +
              (v - ∑ i ∈ Finset.range m, max 0 (tSeq i)) • (νSeq m : EuclideanSpace ℝ (Fin D))) -
            (∑ i ∈ Finset.range m, max 0 (tSeq i) • (νSeq i : EuclideanSpace ℝ (Fin D)) +
              (u - ∑ i ∈ Finset.range m, max 0 (tSeq i)) • (νSeq m : EuclideanSpace ℝ (Fin D))) =
            (v - u) • (νSeq m : EuclideanSpace ℝ (Fin D)) := by
          rw [add_sub_add_left_eq_sub, ← sub_smul]; congr 1; ring
        rw [hsub, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 huv), norm_eq_of_mem_sphere, mul_one]
      · have hsplit_vec :
            ∑ i ∈ Finset.range n, max 0 (tSeq i) • (νSeq i : EuclideanSpace ℝ (Fin D)) =
              (∑ i ∈ Finset.range m, max 0 (tSeq i) • (νSeq i : EuclideanSpace ℝ (Fin D))) +
                max 0 (tSeq m) • (νSeq m : EuclideanSpace ℝ (Fin D)) +
                ∑ i ∈ Finset.Ico (m + 1) n,
                  max 0 (tSeq i) • (νSeq i : EuclideanSpace ℝ (Fin D)) := by
          rw [← Finset.sum_range_succ, ← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_of_lt h_lt)]
        have hsplit_real : ∑ i ∈ Finset.range n, max 0 (tSeq i) =
            (∑ i ∈ Finset.range (m + 1), max 0 (tSeq i)) +
              ∑ i ∈ Finset.Ico (m + 1) n, max 0 (tSeq i) :=
          (Finset.sum_range_add_sum_Ico _ (Nat.succ_le_of_lt h_lt)).symm
        have hdiff_eq : branchProcess tSeq νSeq v - branchProcess tSeq νSeq u =
            ((∑ i ∈ Finset.range (m + 1), max 0 (tSeq i)) - u) •
              (νSeq m : EuclideanSpace ℝ (Fin D)) +
            (∑ i ∈ Finset.Ico (m + 1) n, max 0 (tSeq i) • (νSeq i : EuclideanSpace ℝ (Fin D))) +
            (v - ∑ i ∈ Finset.range n, max 0 (tSeq i)) •
              (νSeq n : EuclideanSpace ℝ (Fin D)) := by
          rw [branchProcess_def, branchProcess_def, max_eq_right hu, max_eq_right hv,
            hsplit_vec, Finset.sum_range_succ]
          simp only [add_smul, sub_smul]; abel
        rw [hdiff_eq]
        have hc1 : 0 ≤ (∑ i ∈ Finset.range (m + 1), max 0 (tSeq i)) - u := sub_nonneg.2 hu_lt.le
        have hc3 : 0 ≤ v - ∑ i ∈ Finset.range n, max 0 (tSeq i) := sub_nonneg.2 hv_le
        calc ‖((∑ i ∈ Finset.range (m + 1), max 0 (tSeq i)) - u) •
                (νSeq m : EuclideanSpace ℝ (Fin D)) +
              (∑ i ∈ Finset.Ico (m + 1) n, max 0 (tSeq i) • (νSeq i : EuclideanSpace ℝ (Fin D))) +
              (v - ∑ i ∈ Finset.range n, max 0 (tSeq i)) •
                (νSeq n : EuclideanSpace ℝ (Fin D))‖
            ≤ ‖((∑ i ∈ Finset.range (m + 1), max 0 (tSeq i)) - u) •
                  (νSeq m : EuclideanSpace ℝ (Fin D))‖ +
              ‖∑ i ∈ Finset.Ico (m + 1) n, max 0 (tSeq i) • (νSeq i : EuclideanSpace ℝ (Fin D))‖ +
              ‖(v - ∑ i ∈ Finset.range n, max 0 (tSeq i)) •
                (νSeq n : EuclideanSpace ℝ (Fin D))‖ :=
              (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
          _ ≤ ((∑ i ∈ Finset.range (m + 1), max 0 (tSeq i)) - u) +
              (∑ i ∈ Finset.Ico (m + 1) n, max 0 (tSeq i)) +
              (v - ∑ i ∈ Finset.range n, max 0 (tSeq i)) := by
              refine add_le_add (add_le_add ?_ ?_) ?_
              · simp [norm_smul, Real.norm_of_nonneg hc1, norm_eq_of_mem_sphere]
              · refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_))
                simp [norm_smul, Real.norm_of_nonneg (le_max_left _ _), norm_eq_of_mem_sphere]
              · simp [norm_smul, Real.norm_of_nonneg hc3, norm_eq_of_mem_sphere]
          _ = v - u := by linarith [hsplit_real]
    rcases le_or_gt t 0 with ht0 | ht0
    · rw [branchProcess_of_nonpos tSeq νSeq (hst.trans ht0),
        branchProcess_of_nonpos tSeq νSeq ht0, sub_self, norm_zero]; linarith
    · rcases le_or_gt s 0 with hs0 | hs0
      · rw [branchProcess_of_nonpos tSeq νSeq hs0, ← branchProcess_zero tSeq νSeq, norm_sub_rev]
        exact (hdiff_nonneg le_rfl ht0.le).trans (by linarith)
      · rw [norm_sub_rev]; exact hdiff_nonneg hs0.le hst
  · have hn_s : branchJumpCount tSeq s = 0 :=
      TauCeti.Probability.renewalCountNat_eq_zero_of_not_tendsto _ hlim _
    have hn_t : branchJumpCount tSeq t = 0 :=
      TauCeti.Probability.renewalCountNat_eq_zero_of_not_tendsto _ hlim _
    rw [branchProcess_def, branchProcess_def, hn_s, hn_t]
    simp only [Finset.range_zero, Finset.sum_empty, zero_add, sub_zero, ← sub_smul, norm_smul,
      norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs]
    rw [abs_of_nonpos (sub_nonpos.2 (max_le_max le_rfl hst)), neg_sub]
    rcases le_total 0 t with ht0 | ht0
    · rw [max_eq_right ht0]; linarith [le_max_right 0 s]
    · rw [max_eq_left ht0, max_eq_left (hst.trans ht0), sub_zero]; linarith

theorem continuous_branchProcess (tSeq : ℕ → ℝ)
    (νSeq : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1) :
    Continuous (branchProcess tSeq νSeq) :=
  (lipschitzWith_branchProcess tSeq νSeq).continuous

/-- Unit-speed norm bound `‖branchProcess tSeq νSeq t‖ ≤ t` for all `t ≥ 0`. -/
theorem norm_branchProcess_le (tSeq : ℕ → ℝ)
    (νSeq : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1) {t : ℝ} (ht : 0 ≤ t) :
    ‖branchProcess tSeq νSeq t‖ ≤ t := by
  have hlip := (lipschitzWith_branchProcess tSeq νSeq).dist_le_mul t 0
  simpa [branchProcess_zero, dist_zero_right, Real.dist_eq, abs_of_nonneg ht] using hlip

/-- Arrival-time coupling: if `∀ i, 0 < tSeq i` and arrival times tend to infinity, then at the
`(k + 1)`-st arrival time `∑ i ∈ Finset.range (k + 1), tSeq i`, the branch position equals
`∑ i ∈ Finset.range (k + 1), tSeq i • (νSeq i : EuclideanSpace ℝ (Fin D))`. -/
theorem branchProcess_sum_range_succ {tSeq : ℕ → ℝ}
    (νSeq : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1)
    (ht_pos : ∀ i, 0 < tSeq i)
    (htend : Tendsto (fun n ↦ ∑ i ∈ Finset.range n, Real.toNNReal (tSeq i)) atTop atTop)
    (k : ℕ) :
    branchProcess tSeq νSeq (∑ i ∈ Finset.range (k + 1), tSeq i) =
      ∑ i ∈ Finset.range (k + 1), tSeq i • (νSeq i : EuclideanSpace ℝ (Fin D)) := by
  have hmax : ∀ i, max 0 (tSeq i) = tSeq i := fun i ↦ max_eq_right (ht_pos i).le
  have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.range (k + 1), tSeq i :=
    Finset.sum_nonneg fun i _ ↦ (ht_pos i).le
  have hN : branchJumpCount tSeq (∑ i ∈ Finset.range (k + 1), tSeq i) = k + 1 := by
    refine (branchJumpCount_eq_iff_of_tendsto htend).2 ?_
    simp_rw [hmax, max_eq_right hsum_nonneg]
    refine ⟨le_rfl, ?_⟩
    rw [Finset.sum_range_succ (f := tSeq) (k + 1)]
    linarith [ht_pos (k + 1)]
  rw [branchProcess_def, hN]
  simp_rw [hmax, max_eq_right hsum_nonneg, sub_self, zero_smul, add_zero]

/-- Set of points traced by a branch over the time interval `[s₁, s₂]`. -/
@[expose] def branchRange (tSeq : ℕ → ℝ)
    (νSeq : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1)
    (s₁ s₂ : ℝ) : Set (EuclideanSpace ℝ (Fin D)) :=
  branchProcess tSeq νSeq '' Set.Icc s₁ s₂

lemma branchRange_def (tSeq : ℕ → ℝ)
    (νSeq : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1) (s₁ s₂ : ℝ) :
    branchRange tSeq νSeq s₁ s₂ = branchProcess tSeq νSeq '' Set.Icc s₁ s₂ :=
  rfl

/-- Conditional residual step lengths of Definition 3.2: given `n` completed jumps in `[0, t]`,
`branchStepAt tSeq t n i` is `max 0 (tSeq i)` for `i < n` and `max 0 t - ∑ j < n, max 0 (tSeq j)`
for `i = n`. -/
@[expose] def branchStepAt (tSeq : ℕ → ℝ) (t : ℝ) (n i : ℕ) : ℝ :=
  if i < n then max 0 (tSeq i) else max 0 t - ∑ j ∈ Finset.range n, max 0 (tSeq j)

lemma branchStepAt_def (tSeq : ℕ → ℝ) (t : ℝ) (n i : ℕ) :
    branchStepAt tSeq t n i =
      if i < n then max 0 (tSeq i) else max 0 t - ∑ j ∈ Finset.range n, max 0 (tSeq j) :=
  rfl

/-- **Equivalence of Definitions 3.1 and 3.2**: `branchProcess tSeq νSeq t` equals the sum over
`i ≤ N_B(t)` of `branchStepAt tSeq t (branchJumpCount tSeq t) i • νSeq i`. -/
theorem branchProcess_eq_sum_branchStepAt (tSeq : ℕ → ℝ)
    (νSeq : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1) (t : ℝ) :
    branchProcess tSeq νSeq t =
      ∑ i ∈ Finset.range (branchJumpCount tSeq t + 1),
        branchStepAt tSeq t (branchJumpCount tSeq t) i • (νSeq i : EuclideanSpace ℝ (Fin D)) := by
  rw [branchProcess_def, Finset.sum_range_succ]
  set n := branchJumpCount tSeq t
  congr 1
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp [branchStepAt_def, Finset.mem_range.1 hi]
  · simp [branchStepAt_def]

/-- **Erratum witness for Definition 3.1 (line 247)**:
under `branchMeasure D lam` (`0 < lam`, `0 < t`), almost surely every step time `(ω i).1` is
positive, and the event `{ω | t < (ω 0).1}` has positive probability `exp (-lam * t)` and lies
(a.s.) inside the event where the literal `0`-indexed set
`{j : ℕ | ∑ i ∈ Finset.range (j + 1), (ω i).1 ≤ t ∧
t < ∑ i ∈ Finset.range (j + 2), (ω i).1}` is empty. -/
theorem erratum_def_branch1_literal_index_empty (D : ℕ) [NeZero D] {lam : ℝ} (hlam : 0 < lam)
    {t : ℝ} (ht : 0 < t) :
    0 < (branchMeasure D lam).real {ω : BranchSampleSpace D |
      {j : ℕ | ∑ i ∈ Finset.range (j + 1), (ω i).1 ≤ t ∧
        t < ∑ i ∈ Finset.range (j + 2), (ω i).1} = ∅} ∧
    (branchMeasure D lam).real {ω : BranchSampleSpace D | t < (ω 0).1} = Real.exp (-(lam * t)) := by
  have : IsProbabilityMeasure (branchMeasure D lam) :=
    isProbabilityMeasure_branchMeasure D hlam
  have hlaw : ∀ i, HasLaw (fun ω : BranchSampleSpace D ↦ (ω i).1)
      (expMeasure lam) (branchMeasure D lam) := hasLaw_fst_branchMeasure D hlam
  have htail : (branchMeasure D lam).real {ω : BranchSampleSpace D | t < (ω 0).1} =
      Real.exp (-(lam * t)) := by
    rw [(hlaw 0).measureReal_eq (p := fun x : ℝ ↦ t < x) measurableSet_Ioi,
      show {x : ℝ | t < x} = Set.Ioi t from rfl,
      TauCeti.Probability.measureReal_Ioi_expMeasure hlam t, ite_eq_left ht.le]
  refine ⟨?_, htail⟩
  have hae_pos : ∀ᵐ ω ∂branchMeasure D lam, ∀ i, 0 < (ω i).1 :=
    ae_all_iff.2 fun i ↦ TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hlaw i)
  let A : Set (BranchSampleSpace D) :=
    {ω | t < (ω 0).1} ∩ {ω | ∀ i, 0 < (ω i).1}
  have hA_eq : A =ᵐ[branchMeasure D lam] {ω : BranchSampleSpace D | t < (ω 0).1} := by
    filter_upwards [hae_pos] with ω hω
    simp [A, hω]
  have hA_sub : A ⊆ {ω : BranchSampleSpace D |
      ({j : ℕ | ∑ i ∈ Finset.range (j + 1), (ω i).1 ≤ t ∧
        t < ∑ i ∈ Finset.range (j + 2), (ω i).1} : Set ℕ) = ∅} := by
    intro ω ⟨h0, hall⟩
    ext j
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hle
    exfalso
    have h0' : t < (ω 0).1 := h0
    have hpos_sum : (ω 0).1 ≤ ∑ i ∈ Finset.range (j + 1), (ω i).1 :=
      Finset.single_le_sum (fun i _ ↦ (hall i).le) (Finset.mem_range.2 (Nat.succ_pos j))
    linarith
  have hA_pos : 0 < (branchMeasure D lam).real A := by
    rw [measureReal_congr hA_eq, htail]
    exact Real.exp_pos _
  exact hA_pos.trans_le (measureReal_mono hA_sub)

end BranchProcess

/-! ### 2. Approximate Coordinate Projections and Lemma 3.3 -/

section ApproximateProjections

/-- Approximate branch vector `X_k = ∑_{i=0}^k t_i ν_i` in `ℝ^D`. -/
@[expose] def approxBranchVec {Ω : Type*} {D : ℕ} (tSeq : ℕ → Ω → ℝ)
    (νSeq : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1)
    (k : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin D) :=
  ∑ i ∈ Finset.range (k + 1), tSeq i ω • (νSeq i ω : EuclideanSpace ℝ (Fin D))

lemma approxBranchVec_def {Ω : Type*} {D : ℕ} (tSeq : ℕ → Ω → ℝ)
    (νSeq : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1) (k : ℕ) (ω : Ω) :
    approxBranchVec tSeq νSeq k ω =
      ∑ i ∈ Finset.range (k + 1), tSeq i ω • (νSeq i ω : EuclideanSpace ℝ (Fin D)) :=
  rfl

/-- Approximate `n`-th coordinate projection `X_k^n = (X_k)_n = ∑_{i=0}^k t_i ν_i^n`. -/
@[expose] def approxBranchProj {Ω : Type*} {D : ℕ} (tSeq : ℕ → Ω → ℝ)
    (νSeq : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1)
    (n : Fin D) (k : ℕ) (ω : Ω) : ℝ :=
  (approxBranchVec tSeq νSeq k ω) n

lemma approxBranchProj_def {Ω : Type*} {D : ℕ} (tSeq : ℕ → Ω → ℝ)
    (νSeq : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1)
    (n : Fin D) (k : ℕ) (ω : Ω) :
    approxBranchProj tSeq νSeq n k ω = (approxBranchVec tSeq νSeq k ω) n :=
  rfl

lemma approxBranchProj_eq_sum {Ω : Type*} {D : ℕ} (tSeq : ℕ → Ω → ℝ)
    (νSeq : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1)
    (n : Fin D) (k : ℕ) (ω : Ω) :
    approxBranchProj tSeq νSeq n k ω =
      ∑ i ∈ Finset.range (k + 1), tSeq i ω * (νSeq i ω : EuclideanSpace ℝ (Fin D)) n := by
  simp [approxBranchProj_def, approxBranchVec_def, Finset.sum_apply]

/-- Natural filtration `ℱ_k = σ(t_j, ν_j : 0 ≤ j ≤ k)` generated by the first `k + 1` branch
steps. -/
@[expose] def branchFiltration {Ω : Type*} [mΩ : MeasurableSpace Ω] {D : ℕ}
    (tSeq : ℕ → Ω → ℝ) (νSeq : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1)
    (ht : ∀ i, Measurable (tSeq i)) (hν : ∀ i, Measurable (νSeq i)) :
    Filtration ℕ mΩ where
  seq k := ⨆ j ≤ k, MeasurableSpace.comap (fun ω ↦ (tSeq j ω, νSeq j ω)) inferInstance
  mono' _ _ hkl := biSup_mono fun _ hj ↦ hj.trans hkl
  le' _ := iSup₂_le fun j _ ↦ ((ht j).prodMk (hν j)).comap_le

lemma branchFiltration_apply {Ω : Type*} [mΩ : MeasurableSpace Ω] {D : ℕ}
    (tSeq : ℕ → Ω → ℝ) (νSeq : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1)
    (ht : ∀ i, Measurable (tSeq i)) (hν : ∀ i, Measurable (νSeq i)) (k : ℕ) :
    branchFiltration tSeq νSeq ht hν k =
      ⨆ j ≤ k, MeasurableSpace.comap (fun ω ↦ (tSeq j ω, νSeq j ω)) inferInstance :=
  rfl

/-- Printed `1 ≤ j ≤ k` filtration `⨆ j ∈ Set.Icc 1 k, σ(t_j, ν_j)` from line 268 of the source,
omitting the `j = 0` step `(t_0, ν_0)`. -/
@[expose] def printedBranchFiltration {Ω : Type*} [mΩ : MeasurableSpace Ω] {D : ℕ}
    (tSeq : ℕ → Ω → ℝ) (νSeq : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1)
    (ht : ∀ i, Measurable (tSeq i)) (hν : ∀ i, Measurable (νSeq i)) :
    Filtration ℕ mΩ where
  seq k := ⨆ j ∈ Set.Icc 1 k, MeasurableSpace.comap (fun ω ↦ (tSeq j ω, νSeq j ω)) inferInstance
  mono' _ _ hkl := iSup_le_iSup_of_subset fun _ hj ↦ ⟨hj.1, hj.2.trans hkl⟩
  le' _ := iSup₂_le fun j _ ↦ ((ht j).prodMk (hν j)).comap_le

lemma printedBranchFiltration_apply {Ω : Type*} [mΩ : MeasurableSpace Ω] {D : ℕ}
    (tSeq : ℕ → Ω → ℝ) (νSeq : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1)
    (ht : ∀ i, Measurable (tSeq i)) (hν : ∀ i, Measurable (νSeq i)) (k : ℕ) :
    printedBranchFiltration tSeq νSeq ht hν k =
      ⨆ j ∈ Set.Icc 1 k, MeasurableSpace.comap (fun ω ↦ (tSeq j ω, νSeq j ω)) inferInstance :=
  rfl

/-- One-indexed printed filtration `k ↦ ℱ_{k + 1} = σ(t_j, ν_j : 1 ≤ j ≤ k + 1)` representing
`(ℱ_k)_{k ≥ 1}` from line 268 of the source, omitting `(t_0, ν_0)` at every index `k ≥ 1`. -/
@[expose] def printedBranchFiltrationFromOne {Ω : Type*} [mΩ : MeasurableSpace Ω] {D : ℕ}
    (tSeq : ℕ → Ω → ℝ) (νSeq : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1)
    (ht : ∀ i, Measurable (tSeq i)) (hν : ∀ i, Measurable (νSeq i)) :
    Filtration ℕ mΩ where
  seq k := printedBranchFiltration tSeq νSeq ht hν (k + 1)
  mono' _ _ hkl := (printedBranchFiltration tSeq νSeq ht hν).mono (Nat.add_le_add_right hkl 1)
  le' k := (printedBranchFiltration tSeq νSeq ht hν).le (k + 1)

lemma printedBranchFiltrationFromOne_apply {Ω : Type*} [mΩ : MeasurableSpace Ω] {D : ℕ}
    (tSeq : ℕ → Ω → ℝ) (νSeq : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1)
    (ht : ∀ i, Measurable (tSeq i)) (hν : ∀ i, Measurable (νSeq i)) (k : ℕ) :
    printedBranchFiltrationFromOne tSeq νSeq ht hν k =
      ⨆ j ∈ Set.Icc 1 (k + 1),
        MeasurableSpace.comap (fun ω ↦ (tSeq j ω, νSeq j ω)) inferInstance :=
  rfl

section Lemma33

private lemma measurable_sphereCoord {D : ℕ} (n : Fin D) :
    Measurable (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1 ↦
      (x : EuclideanSpace ℝ (Fin D)) n) :=
  ((EuclideanSpace.proj n).continuous.comp continuous_subtype_val).measurable

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {D : ℕ} [NeZero D]
  {tSeq : ℕ → Ω → ℝ} {νSeq : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1}

private lemma memLp_sphereCoord
    {ν : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1}
    (hν : HasLaw ν (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D))) P)
    (n : Fin D) (p : ℝ≥0∞) :
    MemLp (fun ω ↦ (ν ω : EuclideanSpace ℝ (Fin D)) n) p P := by
  have : IsProbabilityMeasure P := hν.isProbabilityMeasure
  have hm : AEStronglyMeasurable (fun ω ↦ (ν ω : EuclideanSpace ℝ (Fin D)) n) P :=
    ((measurable_sphereCoord n).comp_aemeasurable hν.aemeasurable).aestronglyMeasurable
  refine MemLp.of_bound hm 1 (Filter.Eventually.of_forall fun ω ↦ ?_)
  simpa [norm_eq_of_mem_sphere] using PiLp.norm_apply_le (ν ω : EuclideanSpace ℝ (Fin D)) n

private lemma memLp_stepCoord {lam : ℝ} (hlam : 0 < lam) {i : ℕ}
    (ht : HasLaw (tSeq i) (expMeasure lam) P)
    (hν : HasLaw (νSeq i) (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D))) P)
    (n : Fin D) :
    MemLp (fun ω ↦ tSeq i ω * (νSeq i ω : EuclideanSpace ℝ (Fin D)) n) 2 P := by
  have : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  have h1 : MemLp (tSeq i) 2 P := ht.memLp (TauCeti.Probability.memLp_id_expMeasure hlam)
  have hm : AEStronglyMeasurable (fun ω ↦ tSeq i ω * (νSeq i ω : EuclideanSpace ℝ (Fin D)) n) P :=
    ht.aemeasurable.aestronglyMeasurable.mul (memLp_sphereCoord hν n 2).aestronglyMeasurable
  refine MemLp.of_le h1 hm (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hcoord : |(νSeq i ω : EuclideanSpace ℝ (Fin D)) n| ≤ 1 := by
    simpa [norm_eq_of_mem_sphere] using PiLp.norm_apply_le (νSeq i ω : EuclideanSpace ℝ (Fin D)) n
  simpa [norm_mul] using
    (mul_le_mul_of_nonneg_left hcoord (norm_nonneg (tSeq i ω))).trans_eq (mul_one _)

/-- Each approximate coordinate projection `approxBranchProj tSeq νSeq n k` lies in `L²(P)`. -/
theorem memLp_approxBranchProj {lam : ℝ} (hlam : 0 < lam)
    (ht_law : ∀ i, HasLaw (tSeq i) (expMeasure lam) P)
    (hν_law : ∀ i,
      HasLaw (νSeq i) (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D))) P)
    (n : Fin D) (k : ℕ) :
    MemLp (approxBranchProj tSeq νSeq n k) 2 P := by
  have hsum : approxBranchProj tSeq νSeq n k =
      ∑ i ∈ Finset.range (k + 1),
        (fun ω ↦ tSeq i ω * (νSeq i ω : EuclideanSpace ℝ (Fin D)) n) := by
    ext ω; simp [approxBranchProj_eq_sum]
  rw [hsum]
  exact memLp_finsetSum' _ fun i _ ↦ memLp_stepCoord hlam (ht_law i) (hν_law i) n

omit [NeZero D] in
private lemma integral_sphereCoord_eq_zero
    {ν : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1}
    (hν : HasLaw ν (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D))) P)
    (n : Fin D) :
    ∫ ω, (ν ω : EuclideanSpace ℝ (Fin D)) n ∂P = 0 := by
  have hcoord : (fun ω ↦ (ν ω : EuclideanSpace ℝ (Fin D)) n) =
      (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1 ↦
        (x : EuclideanSpace ℝ (Fin D)) n) ∘ ν := rfl
  rw [hcoord, hν.integral_comp (measurable_sphereCoord n).aestronglyMeasurable]
  have hinner : (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1 ↦
      (x : EuclideanSpace ℝ (Fin D)) n) =
      fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1 ↦
        ⟪EuclideanSpace.single n (1 : ℝ), (x : EuclideanSpace ℝ (Fin D))⟫ := by
    ext x; simp [EuclideanSpace.inner_single_left]
  rw [hinner,
    integral_inner ((TauCeti.Probability.memLp_coe_uniformSphereMeasure 1).integrable le_rfl),
    TauCeti.Probability.integral_coe_uniformSphereMeasure, inner_zero_right]

omit [NeZero D] in
private lemma integral_mul_sphereCoord_eq
    {ν : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1}
    (hν : HasLaw ν (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D))) P)
    (m n : Fin D) :
    ∫ ω, (ν ω : EuclideanSpace ℝ (Fin D)) m * (ν ω : EuclideanSpace ℝ (Fin D)) n ∂P =
      if m = n then (1 : ℝ) / D else 0 := by
  have hcomp : (fun ω ↦ (ν ω : EuclideanSpace ℝ (Fin D)) m *
        (ν ω : EuclideanSpace ℝ (Fin D)) n) =
      (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1 ↦
        (x : EuclideanSpace ℝ (Fin D)) m * (x : EuclideanSpace ℝ (Fin D)) n) ∘ ν := rfl
  have hm_prod : AEStronglyMeasurable
      (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1 ↦
        (x : EuclideanSpace ℝ (Fin D)) m * (x : EuclideanSpace ℝ (Fin D)) n)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D))) :=
    ((measurable_sphereCoord m).mul (measurable_sphereCoord n)).aestronglyMeasurable
  rw [hcomp, hν.integral_comp hm_prod]
  have hinner (r : Fin D) (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1) :
      (x : EuclideanSpace ℝ (Fin D)) r =
        ⟪EuclideanSpace.single r (1 : ℝ), (x : EuclideanSpace ℝ (Fin D))⟫ := by
    simp [EuclideanSpace.inner_single_left]
  simp_rw [hinner, TauCeti.Probability.integral_inner_mul_inner_uniformSphereMeasure]
  simp only [EuclideanSpace.inner_single_left, finrank_euclideanSpace_fin,
    conj_trivial, one_mul, EuclideanSpace.single, PiLp.single_apply]
  by_cases hmn : m = n
  · subst hmn; simp
  · rw [ite_eq_right hmn, ite_eq_right hmn, zero_div]

private lemma integral_stepCoord_eq_zero {lam : ℝ} (hlam : 0 < lam) {i : ℕ}
    (ht_indep_ν : IndepFun (tSeq i) (νSeq i) P)
    (ht_law : HasLaw (tSeq i) (expMeasure lam) P)
    (hν_law : HasLaw (νSeq i)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D))) P)
    (n : Fin D) :
    ∫ ω, tSeq i ω * (νSeq i ω : EuclideanSpace ℝ (Fin D)) n ∂P = 0 := by
  have : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  have : IsProbabilityMeasure P := ht_law.isProbabilityMeasure
  have hind : IndepFun (tSeq i) (fun ω ↦ (νSeq i ω : EuclideanSpace ℝ (Fin D)) n) P :=
    ht_indep_ν.comp measurable_id (measurable_sphereCoord n)
  rw [hind.integral_fun_mul_eq_mul_integral ht_law.aemeasurable.aestronglyMeasurable
      (memLp_sphereCoord hν_law n 1).aestronglyMeasurable,
    integral_sphereCoord_eq_zero hν_law n, mul_zero]

/-- **Lemma 3.3(i):** For `0 < lam`, `E[X_k^n] = 0`. -/
theorem integral_approxBranchProj_eq_zero {lam : ℝ} (hlam : 0 < lam)
    (ht_indep_ν : ∀ i, IndepFun (tSeq i) (νSeq i) P)
    (ht_law : ∀ i, HasLaw (tSeq i) (expMeasure lam) P)
    (hν_law : ∀ i,
      HasLaw (νSeq i) (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D))) P)
    (n : Fin D) (k : ℕ) :
    ∫ ω, approxBranchProj tSeq νSeq n k ω ∂P = 0 := by
  have : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  have : IsProbabilityMeasure P := (ht_law 0).isProbabilityMeasure
  simp_rw [approxBranchProj_eq_sum]
  rw [integral_finsetSum _ fun i _ ↦
    (memLp_stepCoord hlam (ht_law i) (hν_law i) n).integrable one_le_two]
  exact Finset.sum_eq_zero fun i _ ↦
    integral_stepCoord_eq_zero hlam (ht_indep_ν i) (ht_law i) (hν_law i) n

/-- **Lemma 3.3(ii) (exact formula):**
`Var[X_k^n; P] = 2 * (k + 1) / (D * lam ^ 2)`. -/
theorem variance_approxBranchProj_eq {lam : ℝ} (hlam : 0 < lam)
    (hp_indep : iIndepFun (fun i ω ↦ (tSeq i ω, νSeq i ω)) P)
    (ht_indep_ν : ∀ i, IndepFun (tSeq i) (νSeq i) P)
    (ht_law : ∀ i, HasLaw (tSeq i) (expMeasure lam) P)
    (hν_law : ∀ i,
      HasLaw (νSeq i) (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D))) P)
    (n : Fin D) (k : ℕ) :
    Var[approxBranchProj tSeq νSeq n k; P] = 2 * ((k : ℝ) + 1) / ((D : ℝ) * lam ^ 2) := by
  have : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  have : IsProbabilityMeasure P := (ht_law 0).isProbabilityMeasure
  have hsum : approxBranchProj tSeq νSeq n k =
      ∑ i ∈ Finset.range (k + 1),
        (fun ω ↦ tSeq i ω * (νSeq i ω : EuclideanSpace ℝ (Fin D)) n) := by
    ext ω; simp [approxBranchProj_eq_sum]
  have hmem (i : ℕ) := memLp_stepCoord hlam (ht_law i) (hν_law i) n
  have hpair : Set.Pairwise ↑(Finset.range (k + 1)) fun i j ↦
      IndepFun (fun ω ↦ tSeq i ω * (νSeq i ω : EuclideanSpace ℝ (Fin D)) n)
        (fun ω ↦ tSeq j ω * (νSeq j ω : EuclideanSpace ℝ (Fin D)) n) P := by
    intro i _ j _ hij
    have hm_step : Measurable (fun p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1 ↦
        p.1 * (p.2 : EuclideanSpace ℝ (Fin D)) n) :=
      measurable_fst.mul ((measurable_sphereCoord n).comp measurable_snd)
    exact (hp_indep.indepFun hij).comp hm_step hm_step
  rw [hsum, IndepFun.variance_sum (fun i _ ↦ hmem i) hpair]
  have hterm (i : ℕ) :
      Var[fun ω ↦ tSeq i ω * (νSeq i ω : EuclideanSpace ℝ (Fin D)) n; P] =
        2 / ((D : ℝ) * lam ^ 2) := by
    rw [variance_of_integral_eq_zero (hmem i).aemeasurable
      (integral_stepCoord_eq_zero hlam (ht_indep_ν i) (ht_law i) (hν_law i) n)]
    have hsq : (fun ω ↦ (tSeq i ω * (νSeq i ω : EuclideanSpace ℝ (Fin D)) n) ^ 2) =
        fun ω ↦ tSeq i ω ^ 2 * ((νSeq i ω : EuclideanSpace ℝ (Fin D)) n) ^ 2 := by
      ext ω; ring
    have hind_sq : IndepFun (fun ω ↦ tSeq i ω ^ 2)
        (fun ω ↦ ((νSeq i ω : EuclideanSpace ℝ (Fin D)) n) ^ 2) P :=
      (ht_indep_ν i).comp (continuous_pow 2).measurable
        ((continuous_pow 2).measurable.comp (measurable_sphereCoord n))
    rw [hsq, hind_sq.integral_fun_mul_eq_mul_integral
      ((ht_law i).aemeasurable.pow_const 2).aestronglyMeasurable
      ((memLp_sphereCoord (hν_law i) n 2).aemeasurable.pow_const 2).aestronglyMeasurable]
    have ht_sq_val : ∫ ω, tSeq i ω ^ 2 ∂P = 2 / lam ^ 2 := by
      rw [show (fun ω ↦ tSeq i ω ^ 2) = (fun x : ℝ ↦ x ^ 2) ∘ tSeq i from rfl,
        (ht_law i).integral_comp (by fun_prop), TauCeti.Probability.integral_sq_expMeasure hlam]
    have hν_sq_val : ∫ ω, ((νSeq i ω : EuclideanSpace ℝ (Fin D)) n) ^ 2 ∂P = (1 : ℝ) / D := by
      rw [show (fun ω ↦ ((νSeq i ω : EuclideanSpace ℝ (Fin D)) n) ^ 2) = fun ω ↦
          (νSeq i ω : EuclideanSpace ℝ (Fin D)) n * (νSeq i ω : EuclideanSpace ℝ (Fin D)) n
          from funext fun _ ↦ sq _,
        integral_mul_sphereCoord_eq (hν_law i) n n, ite_eq_left rfl]
    rw [ht_sq_val, hν_sq_val]; ring
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast; ring

/-- **Lemma 3.3(ii) (paper's upper bound):**
`Var[X_k^n; P] ≤ 2 * (k + 1) / lam ^ 2`. -/
theorem variance_approxBranchProj_le {lam : ℝ} (hlam : 0 < lam)
    (hp_indep : iIndepFun (fun i ω ↦ (tSeq i ω, νSeq i ω)) P)
    (ht_indep_ν : ∀ i, IndepFun (tSeq i) (νSeq i) P)
    (ht_law : ∀ i, HasLaw (tSeq i) (expMeasure lam) P)
    (hν_law : ∀ i,
      HasLaw (νSeq i) (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D))) P)
    (n : Fin D) (k : ℕ) :
    Var[approxBranchProj tSeq νSeq n k; P] ≤ 2 * ((k : ℝ) + 1) / lam ^ 2 := by
  rw [variance_approxBranchProj_eq hlam hp_indep ht_indep_ν ht_law hν_law n k]
  have hD : (1 : ℝ) ≤ D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hlam)
    (le_mul_of_one_le_left (sq_nonneg _) hD)

/-- **Lemma 3.3(iii):**
`cov[X_k^m, X_k^n; P] = 0` for `m ≠ n`. -/
theorem covariance_approxBranchProj_eq_zero {lam : ℝ} (hlam : 0 < lam)
    (hp_indep : iIndepFun (fun i ω ↦ (tSeq i ω, νSeq i ω)) P)
    (ht_indep_ν : ∀ i, IndepFun (tSeq i) (νSeq i) P)
    (ht_law : ∀ i, HasLaw (tSeq i) (expMeasure lam) P)
    (hν_law : ∀ i,
      HasLaw (νSeq i) (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D))) P)
    {m n : Fin D} (hmn : m ≠ n) (k : ℕ) :
    cov[approxBranchProj tSeq νSeq m k, approxBranchProj tSeq νSeq n k; P] = 0 := by
  have : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  have : IsProbabilityMeasure P := (ht_law 0).isProbabilityMeasure
  rw [covariance_eq_sub (memLp_approxBranchProj hlam ht_law hν_law m k)
      (memLp_approxBranchProj hlam ht_law hν_law n k),
    integral_approxBranchProj_eq_zero hlam ht_indep_ν ht_law hν_law m k,
    integral_approxBranchProj_eq_zero hlam ht_indep_ν ht_law hν_law n k, mul_zero, sub_zero]
  have hstep_m (i : ℕ) := memLp_stepCoord hlam (ht_law i) (hν_law i) m
  have hstep_n (j : ℕ) := memLp_stepCoord hlam (ht_law j) (hν_law j) n
  have hprod_int (i j : ℕ) : Integrable (fun ω ↦
      (tSeq i ω * (νSeq i ω : EuclideanSpace ℝ (Fin D)) m) *
        (tSeq j ω * (νSeq j ω : EuclideanSpace ℝ (Fin D)) n)) P :=
    (hstep_m i).integrable_mul (hstep_n j)
  have hexpand : approxBranchProj tSeq νSeq m k * approxBranchProj tSeq νSeq n k =
      fun ω ↦ ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1),
        (tSeq i ω * (νSeq i ω : EuclideanSpace ℝ (Fin D)) m) *
          (tSeq j ω * (νSeq j ω : EuclideanSpace ℝ (Fin D)) n) := by
    ext ω
    simp only [Pi.mul_apply, approxBranchProj_eq_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  rw [hexpand, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hprod_int i j]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hprod_int i j]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hij : i = j
  · subst hij
    have hmul : (fun ω ↦ (tSeq i ω * (νSeq i ω : EuclideanSpace ℝ (Fin D)) m) *
          (tSeq i ω * (νSeq i ω : EuclideanSpace ℝ (Fin D)) n)) =
        fun ω ↦ tSeq i ω ^ 2 *
          ((νSeq i ω : EuclideanSpace ℝ (Fin D)) m * (νSeq i ω : EuclideanSpace ℝ (Fin D)) n) := by
      ext ω; ring
    have hind : IndepFun (fun ω ↦ tSeq i ω ^ 2)
        (fun ω ↦ (νSeq i ω : EuclideanSpace ℝ (Fin D)) m *
          (νSeq i ω : EuclideanSpace ℝ (Fin D)) n) P :=
      (ht_indep_ν i).comp (continuous_pow 2).measurable
        ((measurable_sphereCoord m).mul (measurable_sphereCoord n))
    rw [hmul, hind.integral_fun_mul_eq_mul_integral
      ((ht_law i).aemeasurable.pow_const 2).aestronglyMeasurable
      ((memLp_sphereCoord (hν_law i) m 2).aestronglyMeasurable.mul
        (memLp_sphereCoord (hν_law i) n 2).aestronglyMeasurable),
      integral_mul_sphereCoord_eq (hν_law i) m n, ite_eq_right hmn, mul_zero]
  · have hm_step (r : Fin D) :
        Measurable (fun p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1 ↦
          p.1 * (p.2 : EuclideanSpace ℝ (Fin D)) r) :=
      measurable_fst.mul ((measurable_sphereCoord r).comp measurable_snd)
    have hind : IndepFun (fun ω ↦ tSeq i ω * (νSeq i ω : EuclideanSpace ℝ (Fin D)) m)
        (fun ω ↦ tSeq j ω * (νSeq j ω : EuclideanSpace ℝ (Fin D)) n) P :=
      (hp_indep.indepFun hij).comp (hm_step m) (hm_step n)
    rw [hind.integral_fun_mul_eq_mul_integral
      (hstep_m i).aestronglyMeasurable (hstep_n j).aestronglyMeasurable,
      integral_stepCoord_eq_zero hlam (ht_indep_ν i) (ht_law i) (hν_law i) m, zero_mul]

/-- **Lemma 3.3(iv):**
`approxBranchProj tSeq νSeq n` is a martingale with respect to `branchFiltration`. -/
theorem martingale_approxBranchProj {lam : ℝ} (hlam : 0 < lam)
    (ht_meas : ∀ i, Measurable (tSeq i)) (hν_meas : ∀ i, Measurable (νSeq i))
    (hp_indep : iIndepFun (fun i ω ↦ (tSeq i ω, νSeq i ω)) P)
    (ht_indep_ν : ∀ i, IndepFun (tSeq i) (νSeq i) P)
    (ht_law : ∀ i, HasLaw (tSeq i) (expMeasure lam) P)
    (hν_law : ∀ i,
      HasLaw (νSeq i) (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D))) P)
    (n : Fin D) :
    Martingale (approxBranchProj tSeq νSeq n)
      (branchFiltration tSeq νSeq ht_meas hν_meas) P := by
  have : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  have : IsProbabilityMeasure P := (ht_law 0).isProbabilityMeasure
  let ℱ := branchFiltration tSeq νSeq ht_meas hν_meas
  have hstep_meas (i : ℕ) :
      StronglyMeasurable[MeasurableSpace.comap (fun ω ↦ (tSeq i ω, νSeq i ω)) inferInstance]
        (fun ω ↦ tSeq i ω * (νSeq i ω : EuclideanSpace ℝ (Fin D)) n) :=
    ((measurable_fst.mul ((measurable_sphereCoord n).comp measurable_snd)).comp
      (comap_measurable _)).stronglyMeasurable
  have hadp : StronglyAdapted ℱ (approxBranchProj tSeq νSeq n) := by
    intro k
    have hsum : approxBranchProj tSeq νSeq n k = ∑ i ∈ Finset.range (k + 1),
        (fun ω ↦ tSeq i ω * (νSeq i ω : EuclideanSpace ℝ (Fin D)) n) := by
      ext ω; simp [approxBranchProj_eq_sum]
    rw [hsum]
    exact Finset.stronglyMeasurable_sum _ fun i hi ↦
      (hstep_meas i).mono (le_iSup₂_of_le i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) le_rfl)
  have hint (k : ℕ) : Integrable (approxBranchProj tSeq νSeq n k) P :=
    (memLp_approxBranchProj hlam ht_law hν_law n k).integrable one_le_two
  refine martingale_nat hadp hint fun k ↦ ?_
  have hdiff : approxBranchProj tSeq νSeq n (k + 1) =
      approxBranchProj tSeq νSeq n k +
        fun ω ↦ tSeq (k + 1) ω * (νSeq (k + 1) ω : EuclideanSpace ℝ (Fin D)) n := by
    ext ω; simp [approxBranchProj_eq_sum, Finset.sum_range_succ]
  rw [hdiff]
  have hindep_next :
      Indep (MeasurableSpace.comap (fun ω ↦ (tSeq (k + 1) ω, νSeq (k + 1) ω)) inferInstance)
        (ℱ k) P := by
    let Z : ℕ → Ω → ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1 :=
      fun i ω ↦ (tSeq i ω, νSeq i ω)
    have hdisj : Disjoint ({k + 1} : Set ℕ) (Set.Iic k) := by
      rw [Set.disjoint_singleton_left, Set.mem_Iic]; omega
    have hblk := TauCeti.Probability.indep_blockSigma_of_disjoint hp_indep
      (fun i ↦ (ht_meas i).prodMk (hν_meas i)) hdisj
    have h1 : TauCeti.Probability.blockSigma Z {k + 1} =
        MeasurableSpace.comap (fun ω ↦ (tSeq (k + 1) ω, νSeq (k + 1) ω)) inferInstance := by
      simp [TauCeti.Probability.blockSigma_def, Z]
    have h2 : TauCeti.Probability.blockSigma Z (Set.Iic k) = ℱ k := by
      simp [TauCeti.Probability.blockSigma_def, ℱ, branchFiltration_apply, Z, Set.mem_Iic]
    rwa [h1, h2] at hblk
  have hcond_next :
      P[fun ω ↦ tSeq (k + 1) ω * (νSeq (k + 1) ω : EuclideanSpace ℝ (Fin D)) n | ℱ k] =ᵐ[P]
        fun _ ↦ 0 := by
    simpa only [integral_stepCoord_eq_zero hlam (ht_indep_ν (k + 1)) (ht_law (k + 1))
      (hν_law (k + 1)) n] using condExp_indep_eq
      ((ht_meas (k + 1)).prodMk (hν_meas (k + 1))).comap_le (ℱ.le k) (hstep_meas (k + 1))
      hindep_next
  have hnext_int :
      Integrable (fun ω ↦ tSeq (k + 1) ω * (νSeq (k + 1) ω : EuclideanSpace ℝ (Fin D)) n) P :=
    (memLp_stepCoord hlam (ht_law (k + 1)) (hν_law (k + 1)) n).integrable one_le_two
  filter_upwards [condExp_add (hint k) hnext_int (ℱ k),
    EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱ.le k) (hadp k) (hint k)),
    hcond_next] with ω hadd hself h0
  rw [hadd, Pi.add_apply, hself, h0, add_zero]

end Lemma33

/-- **Formalization note witness for Section 3 / Lemma 3.3(iv) (lines 268, 275)**:
for every `k : ℕ` (in particular every `k ≥ 1`), under `branchMeasure D lam` (`0 < lam`,
`[NeZero D]`), `approxBranchProj ... n k = ∑_{i=0}^k t_i ν_i^n` is not strongly measurable
with respect to `printedBranchFiltration ... k = σ(t_j, ν_j : 1 ≤ j ≤ k)`. Subtracting the
`printedBranchFiltration ... k`-measurable partial sum over `1 ≤ i ≤ k` would make
`t_0 ν_0^n` strongly measurable with respect to an independent σ-algebra, forcing
`t_0 ν_0^n = 0` a.e. and contradicting `Var[t_0 ν_0^n] = 2 / (D * lam ^ 2) > 0`. -/
theorem erratum_lem_projections_not_stronglyMeasurable_printedFiltration
    (D : ℕ) [NeZero D] {lam : ℝ} (hlam : 0 < lam) (n : Fin D) (k : ℕ) :
    ¬ StronglyMeasurable[printedBranchFiltration
        (fun i (ω : BranchSampleSpace D) ↦ (ω i).1)
        (fun i (ω : BranchSampleSpace D) ↦ (ω i).2)
        (fun i ↦ measurable_fst.comp (measurable_pi_apply i))
        (fun i ↦ measurable_snd.comp (measurable_pi_apply i)) k]
        (approxBranchProj (fun i (ω : BranchSampleSpace D) ↦ (ω i).1)
          (fun i (ω : BranchSampleSpace D) ↦ (ω i).2) n k) := by
  intro hmeas
  let P := branchMeasure D lam
  have : IsProbabilityMeasure P := isProbabilityMeasure_branchMeasure D hlam
  let tSeq : ℕ → BranchSampleSpace D → ℝ := fun i ω ↦ (ω i).1
  let νSeq : ℕ → BranchSampleSpace D → Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1 :=
    fun i ω ↦ (ω i).2
  have ht_meas : ∀ i, Measurable (tSeq i) := fun i ↦ measurable_fst.comp (measurable_pi_apply i)
  have hν_meas : ∀ i, Measurable (νSeq i) := fun i ↦ measurable_snd.comp (measurable_pi_apply i)
  let ℱ := printedBranchFiltration tSeq νSeq ht_meas hν_meas
  let step : ℕ → BranchSampleSpace D → ℝ :=
    fun i ω ↦ tSeq i ω * (νSeq i ω : EuclideanSpace ℝ (Fin D)) n
  have hstep_meas (i : ℕ) :
      StronglyMeasurable[MeasurableSpace.comap (fun ω ↦ (tSeq i ω, νSeq i ω)) inferInstance]
        (step i) :=
    ((measurable_fst.mul ((measurable_sphereCoord n).comp measurable_snd)).comp
      (comap_measurable _)).stronglyMeasurable
  have htail_meas : StronglyMeasurable[ℱ k] (fun ω ↦ ∑ i ∈ Finset.Icc 1 k, step i ω) := by
    have hsum : (fun ω ↦ ∑ i ∈ Finset.Icc 1 k, step i ω) = ∑ i ∈ Finset.Icc 1 k, step i := by
      ext ω; simp
    rw [hsum]
    exact Finset.stronglyMeasurable_sum _ fun i hi ↦
      (hstep_meas i).mono (le_iSup₂_of_le i (Finset.mem_Icc.1 hi) le_rfl)
  have hsplit : step 0 = approxBranchProj tSeq νSeq n k -
      (fun ω ↦ ∑ i ∈ Finset.Icc 1 k, step i ω) := by
    ext ω
    have hrange : Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) := by
      ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have h0_not : (0 : ℕ) ∉ Finset.Icc 1 k := by simp
    simp only [Pi.sub_apply, approxBranchProj_eq_sum, hrange, Finset.sum_insert h0_not, step]
    ring
  have h0_meas : StronglyMeasurable[ℱ k] (step 0) := by
    rw [hsplit]; exact hmeas.sub htail_meas
  have hindep0 :
      Indep (MeasurableSpace.comap (fun ω ↦ (tSeq 0 ω, νSeq 0 ω)) inferInstance) (ℱ k) P := by
    let Z : ℕ → BranchSampleSpace D → ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1 :=
      fun i ω ↦ (tSeq i ω, νSeq i ω)
    have hdisj : Disjoint ({0} : Set ℕ) (Set.Icc 1 k) := by
      rw [Set.disjoint_singleton_left, Set.mem_Icc]; omega
    have hblk := TauCeti.Probability.indep_blockSigma_of_disjoint
      (iIndepFun_branchMeasure D hlam) (fun i ↦ (ht_meas i).prodMk (hν_meas i)) hdisj
    have h1 : TauCeti.Probability.blockSigma Z {0} =
        MeasurableSpace.comap (fun ω ↦ (tSeq 0 ω, νSeq 0 ω)) inferInstance := by
      simp [TauCeti.Probability.blockSigma_def, Z]
    have h2 : TauCeti.Probability.blockSigma Z (Set.Icc 1 k) = ℱ k := by
      simp [TauCeti.Probability.blockSigma_def, ℱ, printedBranchFiltration_apply, Z]
    rwa [h1, h2] at hblk
  have h0_eq : approxBranchProj tSeq νSeq n 0 = step 0 := by
    ext ω; simp [approxBranchProj_eq_sum, step]
  have hint0 : Integrable (step 0) P := by
    rw [← h0_eq]
    exact (memLp_approxBranchProj hlam (hasLaw_fst_branchMeasure D hlam)
      (hasLaw_snd_branchMeasure D hlam) n 0).integrable one_le_two
  have hint0_zero : ∫ ω, step 0 ω ∂P = 0 := by
    rw [← h0_eq]
    exact integral_approxBranchProj_eq_zero hlam (indepFun_fst_snd_branchMeasure D hlam)
      (hasLaw_fst_branchMeasure D hlam) (hasLaw_snd_branchMeasure D hlam) n 0
  have hcond_self : P[step 0 | ℱ k] = step 0 :=
    condExp_of_stronglyMeasurable (ℱ.le k) h0_meas hint0
  have hcond_zero : P[step 0 | ℱ k] =ᵐ[P] fun _ ↦ (0 : ℝ) := by
    simpa only [hint0_zero] using condExp_indep_eq
      ((ht_meas 0).prodMk (hν_meas 0)).comap_le (ℱ.le k) (hstep_meas 0) hindep0
  have hae0 : approxBranchProj tSeq νSeq n 0 =ᵐ[P] fun _ ↦ (0 : ℝ) := by
    rw [h0_eq, ← hcond_self]; exact hcond_zero
  have hvar0 : Var[approxBranchProj tSeq νSeq n 0; P] = 0 := by
    rw [variance_congr hae0, variance_eq_integral (aestronglyMeasurable_const.aemeasurable)]
    simp
  have hvar_pos : Var[approxBranchProj tSeq νSeq n 0; P] = 2 / ((D : ℝ) * lam ^ 2) := by
    simpa using variance_approxBranchProj_eq hlam (iIndepFun_branchMeasure D hlam)
      (indepFun_fst_snd_branchMeasure D hlam)
      (hasLaw_fst_branchMeasure D hlam) (hasLaw_snd_branchMeasure D hlam) n 0
  have hpos : 0 < 2 / ((D : ℝ) * lam ^ 2) := by
    have hD : (0 : ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
    positivity
  linarith

/-- **Formalization note witness for Section 3 / Lemma 3.3(iv) (lines 268, 275)**:
under `branchMeasure D lam` (`0 < lam`, `[NeZero D]`), the `k ≥ 1`-indexed process
`k ↦ X_{k+1}^n = approxBranchProj ... n (k + 1)` is not a martingale with respect to the
`k ≥ 1`-indexed printed filtration `k ↦ ℱ_{k+1} = σ(t_j, ν_j : 1 ≤ j ≤ k + 1)`
(`printedBranchFiltrationFromOne`), because already at `k = 1` the process `X_1^n` is not
`ℱ_1`-strongly measurable. -/
theorem erratum_lem_projections_not_martingale_printedFiltration
    (D : ℕ) [NeZero D] {lam : ℝ} (hlam : 0 < lam) (n : Fin D) :
    ¬ Martingale
        (fun k ↦ approxBranchProj (fun i (ω : BranchSampleSpace D) ↦ (ω i).1)
          (fun i (ω : BranchSampleSpace D) ↦ (ω i).2) n (k + 1))
        (printedBranchFiltrationFromOne (fun i (ω : BranchSampleSpace D) ↦ (ω i).1)
          (fun i (ω : BranchSampleSpace D) ↦ (ω i).2)
          (fun i ↦ measurable_fst.comp (measurable_pi_apply i))
          (fun i ↦ measurable_snd.comp (measurable_pi_apply i)))
        (branchMeasure D lam) :=
  fun hM ↦ erratum_lem_projections_not_stronglyMeasurable_printedFiltration D hlam n 1
    (hM.stronglyAdapted 0)

end ApproximateProjections

end Papers.arxiv_2312_05182

