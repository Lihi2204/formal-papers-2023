module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nouman Khan, Kangle Mu, Mehrdad Moharrami,
   Vijay Subramanian, "Backward and Forward Inference in Interacting Independent-Cascade
   Processes: A Scalable and Convergent Message-Passing Approach", arXiv:2310.19138 (v1),
   https://arxiv.org/abs/2310.19138v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Bandwidth.DistancePowers
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.Probability.GraphicalModel.ClusterTreeExactness
public import PaperLib.Probability.GraphicalModel.FactorGraph
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2310_19138.ExactMarginalization

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FinCases

/-!
# Section VII-A & VII-B: Additional Information Structures and Spread Estimation

This module formalizes Subsections VII-A and VII-B of Section VII (`Sections/discussion.tex`) of
the interacting two-process independent-cascade inference framework under standard Lean axioms.
Sections VII-C through VII-G (anti-contagion and protector nodes, `T_max` bounds and the
`cycleGraph 5` counterexample, unique sources with uniform priors, single-process reduction, and
multi-process complexity) are formalized in `Papers.arxiv_2310_19138.ModelSpecializations`.

1. **Additional information structures (`eq:i1`–`eq:i3`)**: `infoEventT`, `infoEventS`,
   `infoEventW`, tail-consistent reduction `IsTailConsistentW` and `canonicalRedW`, restricted
   `globalGamma` and `globalGammaPrime` joint and conditional posteriors, zero-measure
   inconsistency characterization (`resampledMeasure_infoEvents_eq_zero_iff`), and cluster-tree
   all-zeros message and belief collapse via `ClusterTreeExactness`.
2. **Spread estimation**: `spreadCount`, integrability (`integrable_spreadCount`), conditional
   expectation linearity over infection times (`integral_spreadCount_cond_eq_sum`),
   deterministic/noiseless specialization (`P_W = PMF.pure 0`, `P_X0 = PMF.pure x0`,
   `P_obs _ x = PMF.pure x`), and approximation error bound from pseudo-marginals
   (`abs_sub_integral_spreadCount_le`).

## Source correspondence

* Section `sec:discussion` (VII-A): `infoEventT` (`eq:i1`), `infoEventS` (`eq:i2`),
  `infoEventW` (`eq:i3`), `IsTailConsistentW`, `canonicalRedW`,
  `toReal_diffusionMeasure_init_obsEvent_infoEvents_eq_sum_globalGamma`,
  `toReal_diffusionMeasure_init_obsEvent_infoEvents_tmaxEvent_eq_sum_globalGammaPrime`,
  `cond_resampledMeasure_init_given_info_eq_div_sum_globalGammaPrime`,
  `resampledMeasure_infoEvents_eq_zero_iff`,
  `rawClusterBelief_iterate_eq_zero_of_globalFactorWeight_eq_zero`,
  `iterate_rawSumProductFactorStep_eq_zero_of_subtree_zero`.
* Section `sec:disc:influencemaximization` (VII-B): `spreadCount`, `integrable_spreadCount`,
  `integral_spreadCount_cond_eq_sum`, `cond_diffusionMeasure_obsEvent_eq_self_of_deterministic`,
  `abs_sub_integral_spreadCount_le`.
* Sections VII-C through VII-G: formalized in `Papers.arxiv_2310_19138.ModelSpecializations`.
-/

namespace Papers.arxiv_2310_19138

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal

public section

/-! ### 1. Additional Information Structures (`eq:i1`–`eq:i3`) and Inconsistency -/

section AdditionalInfo

/-- Event `ℐ_1 = ⋂_{i, I} {T_i^I ∈ T_sub i I}` restricting node infection times (`eq:i1`). -/
def infoEventT {V : Type*} (G : SimpleGraph V) (T_sub : V → CascadeProcess → Set ℕ∞) :
    Set (DiffusionSample V G) :=
  {ω | ∀ i I, infectionTime G ω.init ω.delays i I ∈ T_sub i I}

/-- Unapplied definitional equality for `infoEventT`. -/
theorem infoEventT_def {V : Type*} (G : SimpleGraph V) (T_sub : V → CascadeProcess → Set ℕ∞) :
    infoEventT G T_sub = {ω | ∀ i I, infectionTime G ω.init ω.delays i I ∈ T_sub i I} := by rfl

/-- Membership characterization for `infoEventT`. -/
@[simp] theorem mem_infoEventT_iff {V : Type*} {G : SimpleGraph V}
    {T_sub : V → CascadeProcess → Set ℕ∞} {ω : DiffusionSample V G} :
    ω ∈ infoEventT G T_sub ↔ ∀ i I, infectionTime G ω.init ω.delays i I ∈ T_sub i I := Iff.rfl

/-- Event `ℐ_2 = ⋂_{e, I} {σ(T_{e.fst → e.snd}^I; T_{e.snd}^I) ∈ S_sub e I}` restricting
relative-timing signs (`eq:i2`). -/
def infoEventS {V : Type*} (G : SimpleGraph V) (S_sub : G.Dart → CascadeProcess → Set ℤ) :
    Set (DiffusionSample V G) :=
  {ω | ∀ e I,
    sigmaCmp (propTime (infectionTime G ω.init ω.delays) ω.delays e I)
      (infectionTime G ω.init ω.delays e.snd I) ∈ S_sub e I}

/-- Unapplied definitional equality for `infoEventS`. -/
theorem infoEventS_def {V : Type*} (G : SimpleGraph V)
    (S_sub : G.Dart → CascadeProcess → Set ℤ) :
    infoEventS G S_sub = {ω | ∀ e I,
      sigmaCmp (propTime (infectionTime G ω.init ω.delays) ω.delays e I)
        (infectionTime G ω.init ω.delays e.snd I) ∈ S_sub e I} := by rfl

/-- Membership characterization for `infoEventS`. -/
@[simp] theorem mem_infoEventS_iff {V : Type*} {G : SimpleGraph V}
    {S_sub : G.Dart → CascadeProcess → Set ℤ} {ω : DiffusionSample V G} :
    ω ∈ infoEventS G S_sub ↔ ∀ e I,
      sigmaCmp (propTime (infectionTime G ω.init ω.delays) ω.delays e I)
        (infectionTime G ω.init ω.delays e.snd I) ∈ S_sub e I := Iff.rfl

/-- Event `ℐ_3 = {W ∈ W_sub}` restricting the unknown observation time (`eq:i3`). -/
def infoEventW {V : Type*} (G : SimpleGraph V) (W_sub : Set ℕ) : Set (DiffusionSample V G) :=
  {ω | ω.obsTime ∈ W_sub}

/-- Unapplied definitional equality for `infoEventW`. -/
theorem infoEventW_def {V : Type*} (G : SimpleGraph V) (W_sub : Set ℕ) :
    infoEventW G W_sub = {ω | ω.obsTime ∈ W_sub} := by rfl

/-- Membership characterization for `infoEventW`. -/
@[simp] theorem mem_infoEventW_iff {V : Type*} {G : SimpleGraph V} {W_sub : Set ℕ}
    {ω : DiffusionSample V G} : ω ∈ infoEventW G W_sub ↔ ω.obsTime ∈ W_sub := Iff.rfl

/-- Consistency predicate on `W_sub ⊆ ℕ` for reducing `W` to `ReducedObsTime wMin wMax N`:
within `[wMin, wMax]` all tail times `w ≥ N` simultaneously satisfy `w ∈ W_sub ↔ none ∈ W_red`,
and finite times `u < N` satisfy `u.1 ∈ W_sub ↔ some u ∈ W_red`. -/
def IsTailConsistentW {wMin : ℕ} {wMax : ℕ∞} {N : ℕ}
    (W_sub : Set ℕ) (W_red : Set (ReducedObsTime wMin wMax N)) : Prop :=
  (∀ u : {w : ℕ // w ∈ (Finset.Ico wMin N).filter (fun w : ℕ ↦ (w : ℕ∞) ≤ wMax)},
    u.1 ∈ W_sub ↔ (some u : ReducedObsTime wMin wMax N) ∈ W_red) ∧
  (∀ w : ℕ, wMin ≤ w → N ≤ w → (w : ℕ∞) ≤ wMax →
    (w ∈ W_sub ↔ (none : ReducedObsTime wMin wMax N) ∈ W_red))

/-- Definitional equality for `IsTailConsistentW`. -/
theorem isTailConsistentW_def {wMin : ℕ} {wMax : ℕ∞} {N : ℕ}
    (W_sub : Set ℕ) (W_red : Set (ReducedObsTime wMin wMax N)) :
    IsTailConsistentW W_sub W_red =
      ((∀ u : {w : ℕ // w ∈ (Finset.Ico wMin N).filter (fun w : ℕ ↦ (w : ℕ∞) ≤ wMax)},
        u.1 ∈ W_sub ↔ (some u : ReducedObsTime wMin wMax N) ∈ W_red) ∧
      (∀ w : ℕ, wMin ≤ w → N ≤ w → (w : ℕ∞) ≤ wMax →
        (w ∈ W_sub ↔ (none : ReducedObsTime wMin wMax N) ∈ W_red))) := by rfl

/-- Characterization of `IsTailConsistentW`. -/
theorem isTailConsistentW_iff {wMin : ℕ} {wMax : ℕ∞} {N : ℕ}
    {W_sub : Set ℕ} {W_red : Set (ReducedObsTime wMin wMax N)} :
    IsTailConsistentW W_sub W_red ↔
      ((∀ u : {w : ℕ // w ∈ (Finset.Ico wMin N).filter (fun w : ℕ ↦ (w : ℕ∞) ≤ wMax)},
        u.1 ∈ W_sub ↔ (some u : ReducedObsTime wMin wMax N) ∈ W_red) ∧
      (∀ w : ℕ, wMin ≤ w → N ≤ w → (w : ℕ∞) ≤ wMax →
        (w ∈ W_sub ↔ (none : ReducedObsTime wMin wMax N) ∈ W_red))) := Iff.rfl

/-- Canonical reduced observation set `W_red` built from `W_sub : Set ℕ` by restricting on
`[wMin, N - 1]` and sampling `N` at the tail symbol `none`. -/
def canonicalRedW (wMin : ℕ) (wMax : ℕ∞) (N : ℕ) (W_sub : Set ℕ) :
    Set (ReducedObsTime wMin wMax N) :=
  {w | match w with | some u => u.1 ∈ W_sub | none => N ∈ W_sub}

/-- Evaluation of `canonicalRedW` at `some u`. -/
@[simp] theorem mem_canonicalRedW_some (wMin : ℕ) (wMax : ℕ∞) (N : ℕ) (W_sub : Set ℕ)
    (u : {w : ℕ // w ∈ (Finset.Ico wMin N).filter (fun w : ℕ ↦ (w : ℕ∞) ≤ wMax)}) :
    (some u : ReducedObsTime wMin wMax N) ∈ canonicalRedW wMin wMax N W_sub ↔ u.1 ∈ W_sub :=
  Iff.rfl

/-- Evaluation of `canonicalRedW` at `none`. -/
@[simp] theorem mem_canonicalRedW_none (wMin : ℕ) (wMax : ℕ∞) (N : ℕ) (W_sub : Set ℕ) :
    (none : ReducedObsTime wMin wMax N) ∈ canonicalRedW wMin wMax N W_sub ↔ N ∈ W_sub := Iff.rfl

/-- If `W_sub` is constant on `{w | wMin ≤ w ∧ N ≤ w ∧ w ≤ wMax}`, then
`IsTailConsistentW W_sub (canonicalRedW wMin wMax N W_sub)` holds. -/
theorem isTailConsistentW_canonicalRedW {wMin : ℕ} {wMax : ℕ∞} {N : ℕ} (W_sub : Set ℕ)
    (hconst : ∀ w : ℕ, wMin ≤ w → N ≤ w → (w : ℕ∞) ≤ wMax → (w ∈ W_sub ↔ N ∈ W_sub)) :
    IsTailConsistentW W_sub (canonicalRedW wMin wMax N W_sub) :=
  ⟨fun _ ↦ Iff.rfl, hconst⟩

private theorem gammaObs_tsum_filter_eq_sum_reduced {V : Type*} [Fintype V]
    (P_W : PMF ℕ) {wMin : ℕ} {wMax : ℕ∞}
    (hPW : ∀ w : ℕ, (w < wMin ∨ wMax < (w : ℕ∞)) → P_W w = 0)
    (fObs : V → Finset CascadeProcess → Finset CascadeProcess → ℝ)
    (N : ℕ) (t : V → CascadeProcess → BoundedTime N) (xTilde : V → Finset CascadeProcess)
    (W_sub : Set ℕ) (W_red : Set (ReducedObsTime wMin wMax N))
    [DecidablePred (· ∈ W_sub)] [DecidablePred (· ∈ W_red)]
    (hW : IsTailConsistentW W_sub W_red) :
    (∑' w : ℕ, (if w ∈ W_sub then (P_W w).toReal else 0) *
        ∏ i : V, gammaObs fObs i w (fun I ↦ (t i I).toENat) (xTilde i)) =
      ∑ w : ReducedObsTime wMin wMax N,
        if w ∈ W_red then
          reducedObsPrior (fun u ↦ (P_W u).toReal) wMin wMax N w *
            ∏ i : V, reducedGamma fObs N i w (fun I ↦ (t i I).toENat) (xTilde i)
        else 0 := by
  classical
  let fW : ℕ → ℝ := fun u ↦ (P_W u).toReal
  let fW_sub : ℕ → ℝ := fun u ↦ if u ∈ W_sub then fW u else 0
  let G_val : ℕ → ℝ := fun w ↦ ∏ i : V, gammaObs fObs i w (fun I ↦ (t i I).toENat) (xTilde i)
  have hfW_sum : Summable fW := (ENNReal.hasSum_toReal P_W.tsum_coe_ne_top).summable
  have hfW_sub_sum : Summable fW_sub :=
    hfW_sum.of_norm_bounded (g := fW) fun w ↦ by
      dsimp only [fW_sub, fW]; split_ifs
      · simp
      · simp [ENNReal.toReal_nonneg]
  have hG_add (k : ℕ) : fW_sub (k + N) * G_val (k + N) = fW_sub (k + N) * G_val N :=
    congrArg (fW_sub (k + N) * ·) (Finset.prod_congr rfl fun i _ ↦ gammaObs_eq_of_ge fObs i
      (Nat.le_add_left N k) (fun I ↦ BoundedTime.toENat_le_or_eq_top (t i I)) (xTilde i))
  have hprod_sum : Summable (fun w ↦ fW_sub w * G_val w) := by
    rw [← summable_nat_add_iff N]; simp_rw [hG_add]
    exact ((summable_nat_add_iff N).mpr hfW_sub_sum).mul_right (G_val N)
  have hout_zero {w : ℕ} (h : ¬ (wMin ≤ w ∧ (w : ℕ∞) ≤ wMax)) : fW_sub w = 0 := by
    have hlt : w < wMin ∨ wMax < (w : ℕ∞) := by by_contra h'; push Not at h'; exact h h'
    dsimp only [fW_sub, fW]; split_ifs <;> simp [hPW w hlt]
  let F_sub := (Finset.Ico wMin N).filter (fun w : ℕ ↦ (w : ℕ∞) ≤ wMax)
  have hhead : ∑ w ∈ Finset.range N, fW_sub w * G_val w =
      ∑ u : {w : ℕ // w ∈ F_sub},
        if (some u : ReducedObsTime wMin wMax N) ∈ W_red then
          reducedObsPrior fW wMin wMax N (some u) *
            ∏ i : V, reducedGamma fObs N i (some u) (fun I ↦ (t i I).toENat) (xTilde i)
        else 0 := by
    rw [← Finset.sum_subset (fun w hw ↦
        Finset.mem_range.mpr (Finset.mem_Ico.mp (Finset.mem_filter.mp hw).1).2)
      fun w hw_r hw_n ↦ by rw [hout_zero fun ⟨h1, h2⟩ ↦ hw_n (Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨h1, Finset.mem_range.mp hw_r⟩, h2⟩), zero_mul],
      ← Finset.sum_coe_sort F_sub]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hu_iff := hW.1 u
    by_cases hu : (some u : ReducedObsTime wMin wMax N) ∈ W_red
    · have hu_sub : u.1 ∈ W_sub := hu_iff.mpr hu
      simp only [hu, ↓reduceIte, reducedObsPrior_some, fW_sub, hu_sub, fW]
      congr 1; exact Finset.prod_congr rfl fun i _ ↦ (reducedGamma_some fObs N i u _ _).symm
    · have hu_sub : u.1 ∉ W_sub := fun hm ↦ hu (hu_iff.mp hm)
      simp [hu, fW_sub, hu_sub]
  have htail : (∑' k : ℕ, fW_sub (k + N) * G_val (k + N)) =
      if (none : ReducedObsTime wMin wMax N) ∈ W_red then
        reducedObsPrior fW wMin wMax N none *
          ∏ i : V, reducedGamma fObs N i (none : ReducedObsTime wMin wMax N)
            (fun I ↦ (t i I).toENat) (xTilde i)
      else 0 := by
    simp_rw [hG_add]; rw [tsum_mul_right]
    by_cases hnone : (none : ReducedObsTime wMin wMax N) ∈ W_red
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hnone h, reducedObsPrior_none,
        show G_val N = ∏ i : V, reducedGamma fObs N i (none : ReducedObsTime wMin wMax N)
          (fun I ↦ (t i I).toENat) (xTilde i) from
          Finset.prod_congr rfl fun i _ ↦ (reducedGamma_none fObs wMin wMax N i _ _).symm]
      congr 1; let S_tail : Set ℕ := {w : ℕ | wMin ≤ w ∧ N ≤ w ∧ (w : ℕ∞) ≤ wMax}
      change (∑' k : ℕ, fW_sub (k + N)) = ∑' w : ↑S_tail, fW w.1
      rw [tsum_subtype, ← (hfW_sum.indicator S_tail).sum_add_tsum_nat_add N,
        Finset.sum_eq_zero fun w hw ↦ Set.indicator_of_notMem
          (fun hm : w ∈ S_tail ↦ not_le_of_gt (Finset.mem_range.mp hw) hm.2.1) fW, zero_add]
      refine tsum_congr fun k ↦ ?_
      by_cases hm : k + N ∈ S_tail
      · rw [Set.indicator_of_mem hm]
        have hk_sub : k + N ∈ W_sub := (hW.2 (k + N) hm.1 hm.2.1 hm.2.2).mpr hnone
        simp [fW_sub, hk_sub, fW]
      · rw [Set.indicator_of_notMem hm]
        exact hout_zero fun ⟨h1, h2⟩ ↦ hm ⟨h1, Nat.le_add_left N k, h2⟩
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnone]
      have hzero_tail : ∀ k : ℕ, fW_sub (k + N) = 0 := fun k ↦ by
        by_cases hm : wMin ≤ k + N ∧ ((k + N : ℕ) : ℕ∞) ≤ wMax
        · have hk_not : k + N ∉ W_sub := fun hsub ↦
            hnone ((hW.2 (k + N) hm.1 (Nat.le_add_left N k) hm.2).mp hsub)
          simp [fW_sub, hk_not]
        · exact hout_zero hm
      simp [hzero_tail]
  change (∑' w, fW_sub w * G_val w) = _
  rw [← hprod_sum.sum_add_tsum_nat_add N, hhead, htail, add_comm,
    (Fintype.sum_option fun w : ReducedObsTime wMin wMax N ↦
      if w ∈ W_red then
        reducedObsPrior fW wMin wMax N w *
          ∏ i : V, reducedGamma fObs N i w (fun I ↦ (t i I).toENat) (xTilde i)
      else 0).symm]

private theorem diffusionMeasure_sample_equiv_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (P_X0 : PMF (V → Finset CascadeProcess)) (P_W : PMF ℕ)
    (lam : G.Dart → CascadeProcess → Bool → ℝ) (hlam : ∀ e I b, lam e I b ∈ Set.Icc 0 1)
    (P_obs : V → Finset CascadeProcess → PMF (Finset CascadeProcess))
    (x0 xTilde : V → Finset CascadeProcess) (W_sub : Set ℕ) [DecidablePred (· ∈ W_sub)]
    (R : (G.Dart → CascadeProcess → Bool → TransferDuration) → Prop) [DecidablePred R] :
    (diffusionMeasure G P_X0 P_W lam hlam P_obs
        {ω | ω.init = x0 ∧ ω.obsTime ∈ W_sub ∧ ω.snapshot = xTilde ∧ R ω.delays}).toReal =
      ∑' w : ℕ, ∑ d : G.Dart → CascadeProcess → Bool → TransferDuration,
        if w ∈ W_sub ∧ R d then
          (P_X0 x0).toReal * (P_W w).toReal * fullActivationKernel lam d *
            obsSnapshotKernel (fun i y x ↦ (P_obs i x y).toReal) xTilde (icState G x0 d w)
        else 0 := by
  classical
  let e : DiffusionSample V G ≃ (V → Finset CascadeProcess) × ℕ ×
      (G.Dart → CascadeProcess → Bool → TransferDuration) × (V → Finset CascadeProcess) :=
    ⟨fun ω ↦ (ω.init, ω.obsTime, ω.delays, ω.snapshot), fun q ↦ ⟨q.1, q.2.1, q.2.2.1, q.2.2.2⟩,
      fun ω ↦ by cases ω; rfl, fun q ↦ by rcases q with ⟨_, _, _, _⟩; rfl⟩
  let E : Set (DiffusionSample V G) :=
    {ω | ω.init = x0 ∧ ω.obsTime ∈ W_sub ∧ ω.snapshot = xTilde ∧ R ω.delays}
  have henn : diffusionMeasure G P_X0 P_W lam hlam P_obs E =
      ∑' w : ℕ, ∑ d : G.Dart → CascadeProcess → Bool → TransferDuration,
        if w ∈ W_sub ∧ R d then
          P_X0 x0 * P_W w * activationPMF G lam hlam d *
            obsSnapshotPMF P_obs (icState G x0 d w) xTilde else 0 := by
    rw [diffusionMeasure_apply, ← e.symm.tsum_eq, tsum_prod', tsum_eq_single x0]
    · rw [tsum_prod']; refine tsum_congr fun w ↦ ?_
      rw [tsum_prod', tsum_fintype (L := .unconditional _)]
      refine Finset.sum_congr rfl fun d _ ↦ ?_; rw [tsum_eq_single xTilde]
      · by_cases hw : w ∈ W_sub <;> by_cases hR : R d <;>
          simp [E, e, Set.indicator, hw, hR]
      · intro xTilde' hxt; simp [E, e, Set.indicator, hxt]
    · intro x0' hx; exact tsum_eq_zero_iff.mpr fun q ↦ by simp [E, e, Set.indicator, hx]
  have hfin (w : ℕ) (d : G.Dart → CascadeProcess → Bool → TransferDuration) :
      (if w ∈ W_sub ∧ R d then P_X0 x0 * P_W w * activationPMF G lam hlam d *
        obsSnapshotPMF P_obs (icState G x0 d w) xTilde else 0) ≠ ⊤ := by
    split_ifs <;> [exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)) (PMF.apply_ne_top _ _))
      (PMF.apply_ne_top _ _); exact ENNReal.zero_ne_top]
  rw [henn, ENNReal.tsum_toReal_eq fun w ↦ ENNReal.sum_ne_top.mpr fun d _ ↦ hfin w d]
  refine tsum_congr fun w ↦ ?_; rw [ENNReal.toReal_sum fun d _ ↦ hfin w d]
  refine Finset.sum_congr rfl fun d _ ↦ ?_; split_ifs with hcond
  · rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, toReal_activationPMF_apply,
      toReal_obsSnapshotPMF_apply]
  · simp

private theorem step1_bounded_info {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : HasNontrivialComponents G)
    (P_X0 : PMF (V → Finset CascadeProcess)) (P_W : PMF ℕ)
    (lam : G.Dart → CascadeProcess → Bool → ℝ)
    (P_obs : V → Finset CascadeProcess → PMF (Finset CascadeProcess))
    (N : ℕ) (x0 xTilde : V → Finset CascadeProcess)
    (T_sub : V → CascadeProcess → Set ℕ∞) (S_sub : G.Dart → CascadeProcess → Set ℤ)
    (W_sub : Set ℕ) (Q_b : (V → CascadeProcess → ℕ∞) → Prop)
    (q_b : (V → CascadeProcess → BoundedTime N) → Prop)
    [DecidablePred (· ∈ W_sub)] [DecidablePred Q_b] [DecidablePred q_b]
    [∀ i I, DecidablePred (· ∈ T_sub i I)] [∀ e I, DecidablePred (· ∈ S_sub e I)]
    (hq_b : ∀ t : V → CascadeProcess → BoundedTime N, q_b t ↔ Q_b (fun i I ↦ (t i I).toENat))
    (hBnd : ∀ d, Q_b (infectionTime G x0 d) →
      ∀ j J, infectionTime G x0 d j J < (N : ℕ∞) ∨ infectionTime G x0 d j J = ⊤) (w : ℕ) :
    (∑ d : G.Dart → CascadeProcess → Bool → TransferDuration,
        if w ∈ W_sub ∧ Q_b (infectionTime G x0 d) ∧
            (∀ i I, infectionTime G x0 d i I ∈ T_sub i I) ∧
            (∀ e I, sigmaCmp (propTime (infectionTime G x0 d) d e I)
              (infectionTime G x0 d e.snd I) ∈ S_sub e I) then
          (P_X0 x0).toReal * (P_W w).toReal * fullActivationKernel lam d *
            obsSnapshotKernel (fun i y x ↦ (P_obs i x y).toReal) xTilde (icState G x0 d w)
        else 0) =
      ∑ t : V → CascadeProcess → BoundedTime N, ∑ s : G.Dart → CascadeProcess → Fin 2,
        if q_b t ∧ (∀ i I, (t i I).toENat ∈ T_sub i I) ∧
            (∀ e I, ((s e I).val : ℤ) ∈ S_sub e I) then
          ((if w ∈ W_sub then (P_W w).toReal else 0) *
            ∏ i : V, gammaObs (fun i y x ↦ (P_obs i x y).toReal) i w
              (fun I ↦ (t i I).toENat) (xTilde i)) *
          ((P_X0 x0).toReal *
            (∏ i : V, zetaNode (x0 i) (fun I ↦ (t i I).toENat) *
              psiIn G i (fun I ↦ (t i I).toENat) s) *
            (∏ u : G.edgeSet, psiUndirEdge G lam (fun j J ↦ (t j J).toENat) s u)) else 0 := by
  classical
  let fObs := fun i y x ↦ (P_obs i x y).toReal
  let R : (G.Dart → CascadeProcess → Bool → TransferDuration) → Prop := fun d ↦
    Q_b (infectionTime G x0 d) ∧ (∀ i I, infectionTime G x0 d i I ∈ T_sub i I) ∧
      (∀ e I, sigmaCmp (propTime (infectionTime G x0 d) d e I)
        (infectionTime G x0 d e.snd I) ∈ S_sub e I)
  let tsBase (t : V → CascadeProcess → BoundedTime N) (s : G.Dart → CascadeProcess → Fin 2) : ℝ :=
    (P_X0 x0).toReal *
      (∏ i : V, zetaNode (x0 i) (fun I ↦ (t i I).toENat) * psiIn G i (fun I ↦ (t i I).toENat) s) *
      (∏ u : G.edgeSet, psiUndirEdge G lam (fun j J ↦ (t j J).toENat) s u)
  let wObs (w : ℕ) (t : V → CascadeProcess → BoundedTime N) : ℝ :=
    (if w ∈ W_sub then (P_W w).toReal else 0) *
      ∏ i : V, gammaObs fObs i w (fun I ↦ (t i I).toENat) (xTilde i)
  have hd_rw (d) : (if w ∈ W_sub ∧ R d then (P_X0 x0).toReal * (P_W w).toReal *
        fullActivationKernel lam d * obsSnapshotKernel fObs xTilde (icState G x0 d w) else 0) =
      ∑ t : V → CascadeProcess → BoundedTime N,
        if q_b t ∧ (∀ i I, (t i I).toENat ∈ T_sub i I) then
          (if w ∈ W_sub then (P_W w).toReal else 0) * (P_X0 x0).toReal *
            fullActivationKernel lam d *
            ((∏ i : V, fTiKernel G (fun I ↦ (t i I).toENat) (x0 i)
                (fun j I ↦ (t j I).toENat) d i) *
              (∏ i : V, gammaObs fObs i w (fun I ↦ (t i I).toENat) (xTilde i))) *
            (if ∀ e I, sigmaCmp (propTime (fun j J ↦ (t j J).toENat) d e I)
                ((t e.snd I).toENat) ∈ S_sub e I then 1 else 0) else 0 := by
    have ht_exists (hR : R d) :
        ∃ t₀ : V → CascadeProcess → BoundedTime N,
          (fun i I ↦ (t₀ i I).toENat) = infectionTime G x0 d := by
      have hb := hBnd d hR.1
      let t₀ : V → CascadeProcess → BoundedTime N := fun i I ↦
        if htop : infectionTime G x0 d i I = ⊤ then none
        else some ⟨(infectionTime G x0 d i I).toNat, by
          rcases hb i I with hlt | h
          · rw [← ENat.natCast_toNat htop] at hlt; exact Nat.cast_lt.mp hlt
          · exact absurd h htop⟩
      refine ⟨t₀, funext fun i ↦ funext fun I ↦ ?_⟩
      dsimp only [t₀]; split_ifs with htop <;>
        simp [BoundedTime.toENat_none, BoundedTime.toENat_some, htop]
    by_cases hRd : R d
    · obtain ⟨t₀, ht₀⟩ := ht_exists hRd
      rw [Finset.sum_eq_single t₀]
      · rw [prod_fTiKernel_eq_ite, ht₀, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, one_mul]
        have hq₀ : q_b t₀ ∧ (∀ i I, (t₀ i I).toENat ∈ T_sub i I) :=
          ⟨(hq_b t₀).mpr (ht₀.symm ▸ hRd.1), fun i I ↦ by
            change (fun j J ↦ (t₀ j J).toENat) i I ∈ T_sub i I; rw [ht₀]; exact hRd.2.1 i I⟩
        have hS₀ : ∀ e I, sigmaCmp (propTime (fun j J ↦ (t₀ j J).toENat) d e I)
            ((t₀ e.snd I).toENat) ∈ S_sub e I := fun e I ↦ by
          change sigmaCmp (propTime (fun j J ↦ (t₀ j J).toENat) d e I)
            ((fun j J ↦ (t₀ j J).toENat) e.snd I) ∈ S_sub e I
          rw [ht₀]; exact hRd.2.2 e I
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hq₀ h]
        have heq_ite : (if ∀ e I, sigmaCmp (propTime (infectionTime G x0 d) d e I)
            ((t₀ e.snd I).toENat) ∈ S_sub e I then (1 : ℝ) else 0) = 1 := by
          refine ite_eq_left_iff.mpr fun h ↦ absurd ?_ h
          simpa [ht₀] using hS₀
        rw [heq_ite, mul_one,
          obsSnapshotKernel_apply, show (∏ i : V, gammaObs fObs i w (fun I ↦ (t₀ i I).toENat)
            (xTilde i)) = ∏ i : V, (P_obs i (icState G x0 d w i) (xTilde i)).toReal from
            Finset.prod_congr rfl fun i _ ↦ by
              rw [gammaObs_eq, congrFun ht₀ i, stateFromTimes_infectionTime]]
        by_cases hw : w ∈ W_sub
        · simp only [hw, true_and, hRd, ↓reduceIte]; ring
        · simp only [hw, false_and, ↓reduceIte, zero_mul]
      · intro t _ hne
        have hne_e : (fun i I ↦ (t i I).toENat) ≠ infectionTime G x0 d := fun heq ↦ hne <|
          funext fun i ↦ funext fun I ↦ BoundedTime.toENat_injective N
            ((congrFun (congrFun heq i) I).trans (congrFun (congrFun ht₀ i) I).symm)
        rw [prod_fTiKernel_eq_ite, ite_eq_right_iff.mpr fun h ↦ absurd h hne_e]; simp
      · exact fun habs ↦ absurd (Finset.mem_univ t₀) habs
    · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc.2 hRd]; symm
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      by_cases hqt : q_b t ∧ (∀ i I, (t i I).toENat ∈ T_sub i I)
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hqt h]
        by_cases hteq : (fun i I ↦ (t i I).toENat) = infectionTime G x0 d
        · have hnotS : ¬ ∀ e I, sigmaCmp (propTime (fun j J ↦ (t j J).toENat) d e I)
              ((t e.snd I).toENat) ∈ S_sub e I := fun hS ↦ by
            apply hRd; refine ⟨hteq ▸ (hq_b t).mp hqt.1, fun i I ↦ hteq ▸ hqt.2 i I, ?_⟩
            intro e I; have hS' := hS e I
            change sigmaCmp (propTime (fun j J ↦ (t j J).toENat) d e I)
              ((fun j J ↦ (t j J).toENat) e.snd I) ∈ S_sub e I at hS'
            rw [hteq] at hS'; exact hS'
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnotS, mul_zero]
        · rw [prod_fTiKernel_eq_ite, ite_eq_right_iff.mpr fun h ↦ absurd h hteq]; simp
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hqt]
  rw [Finset.sum_congr rfl fun d _ ↦ hd_rw d, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases hqt : q_b t ∧ (∀ i I, (t i I).toENat ∈ T_sub i I)
  · simp_rw [ite_eq_left_iff.mpr fun h ↦ absurd hqt h]
    have hprod_s (d) :
        (∏ i : V, fTiKernel G (fun I ↦ (t i I).toENat) (x0 i)
            (fun j I ↦ (t j I).toENat) d i) *
          (if ∀ e I, sigmaCmp (propTime (fun j J ↦ (t j J).toENat) d e I)
              ((t e.snd I).toENat) ∈ S_sub e I then (1 : ℝ) else 0) =
        ∑ s : G.Dart → CascadeProcess → Fin 2,
          (if ∀ e I, ((s e I).val : ℤ) ∈ S_sub e I then
            (∏ i : V, zetaNode (x0 i) (fun I ↦ (t i I).toENat) *
                psiIn G i (fun I ↦ (t i I).toENat) s) *
              (∏ e : G.Dart, ∏ I : CascadeProcess,
                if ((s e I).val : ℤ) =
                    sigmaCmp (propTime (fun j J ↦ (t j J).toENat) d e I) ((t e.snd I).toENat)
                  then 1 else 0) else 0) := by
      rw [prod_fTiKernel_eq_sum_psiIn_sigmaCmp hG x0 d (fun j J ↦ (t j J).toENat),
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases hS : ∀ e I, ((s e I).val : ℤ) ∈ S_sub e I
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hS h]
        by_cases hmatch : ∀ e I, ((s e I).val : ℤ) =
            sigmaCmp (propTime (fun j J ↦ (t j J).toENat) d e I) ((t e.snd I).toENat)
        · have hSd : ∀ e I, sigmaCmp (propTime (fun j J ↦ (t j J).toENat) d e I)
              ((t e.snd I).toENat) ∈ S_sub e I := fun e I ↦ hmatch e I ▸ hS e I
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hSd h, mul_one]
        · push Not at hmatch; obtain ⟨e₀, I₀, hne₀⟩ := hmatch
          rw [Finset.prod_eq_zero (Finset.mem_univ e₀) (Finset.prod_eq_zero (Finset.mem_univ I₀)
            (ite_eq_right_iff.mpr fun h ↦ absurd h hne₀)), mul_zero, zero_mul]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hS]
        by_cases hmatch : ∀ e I, ((s e I).val : ℤ) =
            sigmaCmp (propTime (fun j J ↦ (t j J).toENat) d e I) ((t e.snd I).toENat)
        · have hnotSd : ¬ ∀ e I, sigmaCmp (propTime (fun j J ↦ (t j J).toENat) d e I)
              ((t e.snd I).toENat) ∈ S_sub e I := fun hSd ↦
            hS fun e I ↦ (hmatch e I).symm ▸ hSd e I
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnotSd, mul_zero]
        · push Not at hmatch; obtain ⟨e₀, I₀, hne₀⟩ := hmatch
          rw [Finset.prod_eq_zero (Finset.mem_univ e₀) (Finset.prod_eq_zero (Finset.mem_univ I₀)
            (ite_eq_right_iff.mpr fun h ↦ absurd h hne₀)), mul_zero, zero_mul]
    have hd_factor (d) :
        (if w ∈ W_sub then (P_W w).toReal else 0) * (P_X0 x0).toReal *
          fullActivationKernel lam d *
          ((∏ i : V, fTiKernel G (fun I ↦ (t i I).toENat) (x0 i)
              (fun j I ↦ (t j I).toENat) d i) *
            (∏ i : V, gammaObs fObs i w (fun I ↦ (t i I).toENat) (xTilde i))) *
          (if ∀ e I, sigmaCmp (propTime (fun j J ↦ (t j J).toENat) d e I)
              ((t e.snd I).toENat) ∈ S_sub e I then 1 else 0) =
        ∑ s : G.Dart → CascadeProcess → Fin 2,
          if ∀ e I, ((s e I).val : ℤ) ∈ S_sub e I then
            wObs w t * (P_X0 x0).toReal * fullActivationKernel lam d *
              (∏ i : V, zetaNode (x0 i) (fun I ↦ (t i I).toENat) *
                psiIn G i (fun I ↦ (t i I).toENat) s) *
              (∏ e : G.Dart, ∏ I : CascadeProcess,
                if ((s e I).val : ℤ) =
                    sigmaCmp (propTime (fun j J ↦ (t j J).toENat) d e I) ((t e.snd I).toENat)
                  then 1 else 0) else 0 := by
      have hlin : (if w ∈ W_sub then (P_W w).toReal else 0) * (P_X0 x0).toReal *
          fullActivationKernel lam d *
          ((∏ i : V, fTiKernel G (fun I ↦ (t i I).toENat) (x0 i)
              (fun j I ↦ (t j I).toENat) d i) *
            (∏ i : V, gammaObs fObs i w (fun I ↦ (t i I).toENat) (xTilde i))) *
          (if ∀ e I, sigmaCmp (propTime (fun j J ↦ (t j J).toENat) d e I)
              ((t e.snd I).toENat) ∈ S_sub e I then 1 else 0) =
          wObs w t * (P_X0 x0).toReal * fullActivationKernel lam d *
            ((∏ i : V, fTiKernel G (fun I ↦ (t i I).toENat) (x0 i)
                (fun j I ↦ (t j I).toENat) d i) *
              (if ∀ e I, sigmaCmp (propTime (fun j J ↦ (t j J).toENat) d e I)
                  ((t e.snd I).toENat) ∈ S_sub e I then 1 else 0)) := by
        dsimp only [wObs]; ring
      rw [hlin, hprod_s d, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_; split_ifs <;> ring
    simp_rw [hd_factor]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hS : ∀ e I, ((s e I).val : ℤ) ∈ S_sub e I
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hqt.1, hqt.2, hS⟩ h]
      simp_rw [ite_eq_left_iff.mpr fun h ↦ absurd hS h]
      rw [← sum_fullActivationKernel_eq_prod_psiUndirEdge G lam (fun j J ↦ (t j J).toENat) s,
        Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ ↦ by ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2.2 hS]
      exact Finset.sum_eq_zero fun d _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hS
  · simp_rw [ite_eq_right_iff.mpr fun h ↦ absurd h hqt, Finset.sum_const_zero]; symm
    exact Finset.sum_eq_zero fun s _ ↦ by
      rw [ite_eq_right_iff]; exact fun h ↦ absurd ⟨h.1, h.2.1⟩ hqt

private theorem restricted_bounded_sum_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : HasNontrivialComponents G)
    (P_X0 : PMF (V → Finset CascadeProcess)) (P_W : PMF ℕ) {wMin : ℕ} {wMax : ℕ∞}
    (hPW : ∀ w : ℕ, (w < wMin ∨ wMax < (w : ℕ∞)) → P_W w = 0)
    (lam : G.Dart → CascadeProcess → Bool → ℝ) (hlam : ∀ e I b, lam e I b ∈ Set.Icc 0 1)
    (P_obs : V → Finset CascadeProcess → PMF (Finset CascadeProcess))
    (N : ℕ) (x0 xTilde : V → Finset CascadeProcess)
    (T_sub : V → CascadeProcess → Set ℕ∞) (S_sub : G.Dart → CascadeProcess → Set ℤ)
    (W_sub : Set ℕ) (W_red : Set (ReducedObsTime wMin wMax N))
    [DecidablePred (· ∈ W_red)]
    [∀ i I, DecidablePred (· ∈ T_sub i I)] [∀ e I, DecidablePred (· ∈ S_sub e I)]
    (hW : IsTailConsistentW W_sub W_red)
    (Q_b : (V → CascadeProcess → ℕ∞) → Prop)
    (q_b : (V → CascadeProcess → BoundedTime N) → Prop) [DecidablePred q_b]
    (hq_b : ∀ t : V → CascadeProcess → BoundedTime N, q_b t ↔ Q_b (fun i I ↦ (t i I).toENat))
    (hBnd : ∀ d, Q_b (infectionTime G x0 d) →
      ∀ j J, infectionTime G x0 d j J < (N : ℕ∞) ∨ infectionTime G x0 d j J = ⊤) :
    (diffusionMeasure G P_X0 P_W lam hlam P_obs
        ({ω | ω.init = x0 ∧ Q_b (infectionTime G ω.init ω.delays)} ∩
          (obsEvent xTilde ∩ infoEventT G T_sub ∩ infoEventS G S_sub ∩
            infoEventW G W_sub))).toReal =
      ∑ w : ReducedObsTime wMin wMax N, ∑ t : V → CascadeProcess → BoundedTime N,
        ∑ s : G.Dart → CascadeProcess → Fin 2,
          if w ∈ W_red ∧ q_b t ∧ (∀ i I, (t i I).toENat ∈ T_sub i I) ∧
              (∀ e I, ((s e I).val : ℤ) ∈ S_sub e I) then
            reducedObsPrior (fun u ↦ (P_W u).toReal) wMin wMax N w * (P_X0 x0).toReal *
              (∏ i : V, zetaNode (x0 i) (fun I ↦ (t i I).toENat) *
                reducedGamma (fun j y x ↦ (P_obs j x y).toReal) N i w
                  (fun I ↦ (t i I).toENat) (xTilde i) * psiIn G i (fun I ↦ (t i I).toENat) s) *
              (∏ u : G.edgeSet, psiUndirEdge G lam (fun j J ↦ (t j J).toENat) s u) else 0 := by
  classical
  let fObs := fun i y x ↦ (P_obs i x y).toReal
  let R : (G.Dart → CascadeProcess → Bool → TransferDuration) → Prop := fun d ↦
    Q_b (infectionTime G x0 d) ∧ (∀ i I, infectionTime G x0 d i I ∈ T_sub i I) ∧
      (∀ e I, sigmaCmp (propTime (infectionTime G x0 d) d e I)
        (infectionTime G x0 d e.snd I) ∈ S_sub e I)
  have hEv :
      ({ω : DiffusionSample V G | ω.init = x0 ∧ Q_b (infectionTime G ω.init ω.delays)} ∩
        (obsEvent xTilde ∩ infoEventT G T_sub ∩ infoEventS G S_sub ∩ infoEventW G W_sub)) =
      {ω | ω.init = x0 ∧ ω.obsTime ∈ W_sub ∧ ω.snapshot = xTilde ∧ R ω.delays} := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_obsEvent_iff, mem_infoEventT_iff,
      mem_infoEventS_iff, mem_infoEventW_iff, R]
    exact ⟨fun ⟨⟨h1, h2⟩, ⟨⟨⟨h3, h4⟩, h5⟩, h6⟩⟩ ↦ ⟨h1, h6, h3, h1 ▸ h2, h1 ▸ h4, h1 ▸ h5⟩,
      fun ⟨h1, h6, h3, h2, h4, h5⟩ ↦ ⟨⟨h1, h1.symm ▸ h2⟩, ⟨⟨⟨h3, h1.symm ▸ h4⟩, h1.symm ▸ h5⟩, h6⟩⟩⟩
  rw [hEv, diffusionMeasure_sample_equiv_sum G P_X0 P_W lam hlam P_obs x0 xTilde W_sub R]
  let tsBase (t : V → CascadeProcess → BoundedTime N) (s : G.Dart → CascadeProcess → Fin 2) : ℝ :=
    (P_X0 x0).toReal *
      (∏ i : V, zetaNode (x0 i) (fun I ↦ (t i I).toENat) * psiIn G i (fun I ↦ (t i I).toENat) s) *
      (∏ u : G.edgeSet, psiUndirEdge G lam (fun j J ↦ (t j J).toENat) s u)
  let wObs (w : ℕ) (t : V → CascadeProcess → BoundedTime N) : ℝ :=
    (if w ∈ W_sub then (P_W w).toReal else 0) *
      ∏ i : V, gammaObs fObs i w (fun I ↦ (t i I).toENat) (xTilde i)
  have hsum_w (t : V → CascadeProcess → BoundedTime N) (s : G.Dart → CascadeProcess → Fin 2) :
      Summable (fun w ↦ if q_b t ∧ (∀ i I, (t i I).toENat ∈ T_sub i I) ∧
          (∀ e I, ((s e I).val : ℤ) ∈ S_sub e I) then wObs w t * tsBase t s else 0) := by
    by_cases hcond : q_b t ∧ (∀ i I, (t i I).toENat ∈ T_sub i I) ∧
        (∀ e I, ((s e I).val : ℤ) ∈ S_sub e I)
    · have heq_fn : (fun w ↦ if q_b t ∧ (∀ i I, (t i I).toENat ∈ T_sub i I) ∧
            (∀ e I, ((s e I).val : ℤ) ∈ S_sub e I) then wObs w t * tsBase t s else 0) =
          fun w ↦ wObs w t * tsBase t s :=
        funext fun w ↦ ite_eq_left_iff.mpr fun h ↦ absurd hcond h
      rw [heq_fn, ← summable_nat_add_iff N]
      have h_step (m : ℕ) : wObs (m + N) t * tsBase t s =
          (if m + N ∈ W_sub then (P_W (m + N)).toReal else 0) *
            ((∏ i : V, gammaObs fObs i N (fun I ↦ (t i I).toENat) (xTilde i)) * tsBase t s) := by
        dsimp only [wObs]; rw [mul_assoc]; congr 2
        exact Finset.prod_congr rfl fun i _ ↦ gammaObs_eq_of_ge fObs i (Nat.le_add_left N m)
          (fun I ↦ BoundedTime.toENat_le_or_eq_top (t i I)) (xTilde i)
      simp_rw [h_step]
      have hsub_sum : Summable (fun w ↦ if w ∈ W_sub then (P_W w).toReal else 0) :=
        ((ENNReal.hasSum_toReal P_W.tsum_coe_ne_top).summable).of_norm_bounded
          (g := fun w ↦ (P_W w).toReal) fun w ↦ by split_ifs <;> simp [ENNReal.toReal_nonneg]
      exact ((summable_nat_add_iff N).mpr hsub_sum).mul_right _
    · have heq_fn : (fun w ↦ if q_b t ∧ (∀ i I, (t i I).toENat ∈ T_sub i I) ∧
            (∀ e I, ((s e I).val : ℤ) ∈ S_sub e I) then wObs w t * tsBase t s else 0) =
          fun _ ↦ 0 := funext fun w ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hcond
      rw [heq_fn]; exact summable_zero
  have hsum_t : ∀ t ∈ Finset.univ, Summable fun w ↦ ∑ s : G.Dart → CascadeProcess → Fin 2,
      if q_b t ∧ (∀ i I, (t i I).toENat ∈ T_sub i I) ∧
          (∀ e I, ((s e I).val : ℤ) ∈ S_sub e I) then wObs w t * tsBase t s else 0 :=
    fun t _ ↦ summable_sum fun s _ ↦ hsum_w t s
  have hstep1 : ∀ w : ℕ, (∑ d : G.Dart → CascadeProcess → Bool → TransferDuration,
        if w ∈ W_sub ∧ R d then (P_X0 x0).toReal * (P_W w).toReal * fullActivationKernel lam d *
          obsSnapshotKernel fObs xTilde (icState G x0 d w) else 0) =
      ∑ t : V → CascadeProcess → BoundedTime N, ∑ s : G.Dart → CascadeProcess → Fin 2,
        if q_b t ∧ (∀ i I, (t i I).toENat ∈ T_sub i I) ∧
            (∀ e I, ((s e I).val : ℤ) ∈ S_sub e I) then wObs w t * tsBase t s else 0 :=
    fun w ↦ step1_bounded_info hG P_X0 P_W lam P_obs N x0 xTilde T_sub S_sub W_sub Q_b q_b
      hq_b hBnd w
  rw [tsum_congr hstep1, Summable.tsum_finsetSum hsum_t, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases hqt : q_b t ∧ (∀ i I, (t i I).toENat ∈ T_sub i I)
  · rw [Summable.tsum_finsetSum fun s _ ↦ hsum_w t s, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hS : ∀ e I, ((s e I).val : ℤ) ∈ S_sub e I
    · have hcond : q_b t ∧ (∀ i I, (t i I).toENat ∈ T_sub i I) ∧
          (∀ e I, ((s e I).val : ℤ) ∈ S_sub e I) := ⟨hqt.1, hqt.2, hS⟩
      simp_rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
      rw [tsum_mul_right,
        gammaObs_tsum_filter_eq_sum_reduced P_W hPW fObs N t xTilde W_sub W_red hW, Finset.sum_mul]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      by_cases hw : w ∈ W_red
      · have hAll : w ∈ W_red ∧ q_b t ∧ (∀ i I, (t i I).toENat ∈ T_sub i I) ∧
            (∀ e I, ((s e I).val : ℤ) ∈ S_sub e I) := ⟨hw, hqt.1, hqt.2, hS⟩
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hw h,
          ite_eq_left_iff.mpr fun h ↦ absurd hAll h]
        dsimp only [tsBase]
        rw [mul_assoc (reducedObsPrior _ _ _ _ w), ← mul_assoc (∏ i, _),
          mul_left_comm (∏ i, reducedGamma fObs N i w (fun I ↦ (t i I).toENat) (xTilde i)),
          ← Finset.prod_mul_distrib,
          show (∏ i, reducedGamma fObs N i w (fun I ↦ (t i I).toENat) (xTilde i) *
            (zetaNode (x0 i) (fun I ↦ (t i I).toENat) * psiIn G i (fun I ↦ (t i I).toENat) s)) =
            ∏ i, zetaNode (x0 i) (fun I ↦ (t i I).toENat) * reducedGamma fObs N i w
              (fun I ↦ (t i I).toENat) (xTilde i) * psiIn G i (fun I ↦ (t i I).toENat) s from
            Finset.prod_congr rfl fun _ _ ↦ by ring]
        dsimp only [fObs]; ring
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hw, zero_mul,
          ite_eq_right_iff.mpr fun h ↦ absurd h.1 hw]
    · have hcond : ¬ (q_b t ∧ (∀ i I, (t i I).toENat ∈ T_sub i I) ∧
          (∀ e I, ((s e I).val : ℤ) ∈ S_sub e I)) := fun h ↦ hS h.2.2
      simp_rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
      rw [tsum_zero]; symm
      exact Finset.sum_eq_zero fun w _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.2.2.2 hS
  · have h_lhs : (∑' w : ℕ, ∑ s : G.Dart → CascadeProcess → Fin 2,
        if q_b t ∧ (∀ i I, (t i I).toENat ∈ T_sub i I) ∧
            (∀ e I, ((s e I).val : ℤ) ∈ S_sub e I) then wObs w t * tsBase t s else 0) = 0 := by
      have hz (w : ℕ) : (∑ s : G.Dart → CascadeProcess → Fin 2,
          if q_b t ∧ (∀ i I, (t i I).toENat ∈ T_sub i I) ∧
              (∀ e I, ((s e I).val : ℤ) ∈ S_sub e I) then wObs w t * tsBase t s else 0) = 0 :=
        Finset.sum_eq_zero fun s _ ↦
          ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1, h.2.1⟩ hqt
      simp [hz]
    rw [h_lhs]; symm
    refine Finset.sum_eq_zero fun w _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
    exact ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.2.1, h.2.2.1⟩ hqt

/-- Restricted joint probability `ℙ(X^(0) = x0, 𝒪_n, ℐ_1, ℐ_2, ℐ_3)` expressed by restricting the
summation domains of `globalGamma` (`eq:i1`–`eq:i3`). -/
theorem toReal_diffusionMeasure_init_obsEvent_infoEvents_eq_sum_globalGamma
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : HasNontrivialComponents G)
    (P_X0 : PMF (V → Finset CascadeProcess)) (P_W : PMF ℕ) {wMin : ℕ} {wMax : ℕ∞}
    (hPW : ∀ w : ℕ, (w < wMin ∨ wMax < (w : ℕ∞)) → P_W w = 0)
    (lam : G.Dart → CascadeProcess → Bool → ℝ) (hlam : ∀ e I b, lam e I b ∈ Set.Icc 0 1)
    (P_obs : V → Finset CascadeProcess → PMF (Finset CascadeProcess))
    (x0 xTilde : V → Finset CascadeProcess)
    (T_sub : V → CascadeProcess → Set ℕ∞) (S_sub : G.Dart → CascadeProcess → Set ℤ)
    (W_sub : Set ℕ) (W_red : Set (SmallObsTime V wMin wMax))
    [DecidablePred (· ∈ W_red)]
    [∀ i I, DecidablePred (· ∈ T_sub i I)] [∀ e I, DecidablePred (· ∈ S_sub e I)]
    (hW : IsTailConsistentW W_sub W_red) :
    (diffusionMeasure G P_X0 P_W lam hlam P_obs
        ({ω | ω.init = x0} ∩ obsEvent xTilde ∩ infoEventT G T_sub ∩ infoEventS G S_sub ∩
          infoEventW G W_sub)).toReal =
      ∑ w : SmallObsTime V wMin wMax, ∑ t : V → CascadeProcess → SmallTime V,
        ∑ s : G.Dart → CascadeProcess → Fin 2,
          if w ∈ W_red ∧ (∀ i I, (t i I).toENat ∈ T_sub i I) ∧
              (∀ e I, ((s e I).val : ℤ) ∈ S_sub e I) then
            globalGamma G (fun u ↦ (P_W u).toReal) wMin wMax (fun x ↦ (P_X0 x).toReal)
              lam (fun i y x ↦ (P_obs i x y).toReal) xTilde w x0 t s
          else 0 := by
  classical
  have hInt :
      ({ω : DiffusionSample V G | ω.init = x0} ∩ obsEvent xTilde ∩ infoEventT G T_sub ∩
          infoEventS G S_sub ∩ infoEventW G W_sub) =
        ({ω : DiffusionSample V G | ω.init = x0 ∧ True} ∩
          (obsEvent xTilde ∩ infoEventT G T_sub ∩ infoEventS G S_sub ∩ infoEventW G W_sub)) := by
    ext ω; simp [Set.inter_assoc]
  rw [hInt, restricted_bounded_sum_eq hG P_X0 P_W hPW lam hlam P_obs (Fintype.card V) x0 xTilde
    T_sub S_sub W_sub W_red hW (fun _ ↦ True) (fun _ ↦ True) (fun _ ↦ Iff.rfl)
    fun d _ i I ↦ (infectionTime_le_card_sub_one G x0 d i I).imp (fun hle ↦ lt_of_le_of_lt hle
      (Nat.cast_lt.mpr (Nat.sub_lt (Fintype.card_pos_iff.mpr ⟨i⟩) Nat.one_pos))) id]
  refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun t _ ↦
    Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hc : w ∈ W_red ∧ (∀ i I, (t i I).toENat ∈ T_sub i I) ∧
      (∀ e I, ((s e I).val : ℤ) ∈ S_sub e I)
  · have hc' : w ∈ W_red ∧ True ∧ (∀ i I, (t i I).toENat ∈ T_sub i I) ∧
        (∀ e I, ((s e I).val : ℤ) ∈ S_sub e I) := ⟨hc.1, trivial, hc.2⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hc' h, ite_eq_left_iff.mpr fun h ↦ absurd hc h,
      globalGamma_apply]
    congr 2; exact Finset.prod_congr rfl fun i _ ↦ (smallNodeFactor_apply G _ xTilde i w _ _ s).symm
  · have hc' : ¬ (w ∈ W_red ∧ True ∧ (∀ i I, (t i I).toENat ∈ T_sub i I) ∧
        (∀ e I, ((s e I).val : ℤ) ∈ S_sub e I)) := fun h ↦ hc ⟨h.1, h.2.2.1, h.2.2.2⟩
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc', ite_eq_right_iff.mpr fun h ↦ absurd h hc]

/-- Restricted joint probability `ℙ(X^(0) = x0, 𝒪_n, ℐ_1, ℐ_2, ℐ_3, tmaxEvent G T_max)`
expressed over the restricted domain of `globalGammaPrime` (`eq:i1`–`eq:i3`). -/
theorem toReal_diffusionMeasure_init_obsEvent_infoEvents_tmaxEvent_eq_sum_globalGammaPrime
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : HasNontrivialComponents G)
    (P_X0 : PMF (V → Finset CascadeProcess)) (P_W : PMF ℕ) {wMin : ℕ} {wMax : ℕ∞}
    (hPW : ∀ w : ℕ, (w < wMin ∨ wMax < (w : ℕ∞)) → P_W w = 0)
    (lam : G.Dart → CascadeProcess → Bool → ℝ) (hlam : ∀ e I b, lam e I b ∈ Set.Icc 0 1)
    (P_obs : V → Finset CascadeProcess → PMF (Finset CascadeProcess))
    (T_max : ℕ) (fX0_node : V → Finset CascadeProcess → ℝ)
    (hX0 : ∀ x0, (P_X0 x0).toReal = factorizedInitPrior fX0_node x0)
    (x0 xTilde : V → Finset CascadeProcess)
    (T_sub : V → CascadeProcess → Set ℕ∞) (S_sub : G.Dart → CascadeProcess → Set ℤ)
    (W_sub : Set ℕ) (W_red : Set (TruncObsTime wMin wMax T_max))
    [DecidablePred (· ∈ W_red)]
    [∀ i I, DecidablePred (· ∈ T_sub i I)] [∀ e I, DecidablePred (· ∈ S_sub e I)]
    (hW : IsTailConsistentW W_sub W_red) :
    (diffusionMeasure G P_X0 P_W lam hlam P_obs
        ({ω | ω.init = x0} ∩ obsEvent xTilde ∩ infoEventT G T_sub ∩ infoEventS G S_sub ∩
          infoEventW G W_sub ∩ tmaxEvent G T_max)).toReal =
      ∑ w : TruncObsTime wMin wMax T_max, ∑ t : V → CascadeProcess → TruncTime T_max,
        ∑ s : G.Dart → CascadeProcess → Fin 2,
          if w ∈ W_red ∧ (∀ i I, (t i I).toENat ∈ T_sub i I) ∧
              (∀ e I, ((s e I).val : ℤ) ∈ S_sub e I) then
            globalGammaPrime G (fun u ↦ (P_W u).toReal) wMin wMax T_max fX0_node lam
              (fun i y x ↦ (P_obs i x y).toReal) xTilde w x0 t s
          else 0 := by
  classical
  let Q_b : (V → CascadeProcess → ℕ∞) → Prop :=
    fun T ↦ ∀ j J, T j J ≤ (T_max : ℕ∞) ∨ T j J = ⊤
  let q_b : (V → CascadeProcess → TruncTime T_max) → Prop := fun _ ↦ True
  have hlt_succ (a : ℕ∞) : a < ((T_max + 1 : ℕ) : ℕ∞) ↔ a ≤ (T_max : ℕ∞) := by
    rcases eq_top_or_lt_top a with rfl | ha
    · simp
    · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp ha.ne; rw [← hm]; norm_cast; omega
  have hq_b (t : V → CascadeProcess → TruncTime T_max) :
      q_b t ↔ Q_b (fun i I ↦ (t i I).toENat) := by
    simp only [q_b, Q_b, true_iff]; intro j J
    rcases t j J with _ | k
    · exact Or.inr (BoundedTime.toENat_none (N := T_max + 1))
    · left; rw [BoundedTime.toENat_some, Nat.cast_le]; omega
  have hInt :
      ({ω : DiffusionSample V G | ω.init = x0} ∩ obsEvent xTilde ∩ infoEventT G T_sub ∩
          infoEventS G S_sub ∩ infoEventW G W_sub ∩ tmaxEvent G T_max) =
        ({ω : DiffusionSample V G | ω.init = x0 ∧ Q_b (infectionTime G ω.init ω.delays)} ∩
          (obsEvent xTilde ∩ infoEventT G T_sub ∩ infoEventS G S_sub ∩ infoEventW G W_sub)) := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_obsEvent_iff, mem_infoEventT_iff,
      mem_infoEventS_iff, mem_infoEventW_iff, mem_tmaxEvent_iff, Q_b]
    exact ⟨fun ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ ↦ ⟨⟨h1, h6⟩, ⟨⟨⟨h2, h3⟩, h4⟩, h5⟩⟩,
      fun ⟨⟨h1, h6⟩, ⟨⟨⟨h2, h3⟩, h4⟩, h5⟩⟩ ↦ ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩⟩
  rw [hInt, restricted_bounded_sum_eq hG P_X0 P_W hPW lam hlam P_obs (T_max + 1) x0 xTilde
    T_sub S_sub W_sub W_red hW Q_b q_b hq_b fun d hd j J ↦ (hd j J).imp (hlt_succ _).mpr id]
  refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun t _ ↦
    Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hc : w ∈ W_red ∧ (∀ i I, (t i I).toENat ∈ T_sub i I) ∧
      (∀ e I, ((s e I).val : ℤ) ∈ S_sub e I)
  · have hc' : w ∈ W_red ∧ q_b t ∧ (∀ i I, (t i I).toENat ∈ T_sub i I) ∧
        (∀ e I, ((s e I).val : ℤ) ∈ S_sub e I) := ⟨hc.1, trivial, hc.2⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hc' h, ite_eq_left_iff.mpr fun h ↦ absurd hc h,
      hX0 x0, factorizedInitPrior_apply, globalGammaPrime_apply,
      mul_assoc (reducedObsPrior _ _ _ _ _), ← Finset.prod_mul_distrib]
    congr 2; exact Finset.prod_congr rfl fun i _ ↦ by rw [truncNodeFactor_apply]; ring
  · have hc' : ¬ (w ∈ W_red ∧ q_b t ∧ (∀ i I, (t i I).toENat ∈ T_sub i I) ∧
        (∀ e I, ((s e I).val : ℤ) ∈ S_sub e I)) := fun h ↦ hc ⟨h.1, h.2.2.1, h.2.2.2⟩
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc', ite_eq_right_iff.mpr fun h ↦ absurd h hc]

/-- Resampled posterior `ℙ'(X^(0) = x0 | 𝒪_n, ℐ_1, ℐ_2, ℐ_3)` expressed over the restricted
domain of `globalGammaPrime` (`eq:i1`–`eq:i3`). -/
theorem cond_resampledMeasure_init_given_info_eq_div_sum_globalGammaPrime
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : HasNontrivialComponents G)
    (P_X0 : PMF (V → Finset CascadeProcess)) (P_W : PMF ℕ) {wMin : ℕ} {wMax : ℕ∞}
    (hPW : ∀ w : ℕ, (w < wMin ∨ wMax < (w : ℕ∞)) → P_W w = 0)
    (lam : G.Dart → CascadeProcess → Bool → ℝ) (hlam : ∀ e I b, lam e I b ∈ Set.Icc 0 1)
    (P_obs : V → Finset CascadeProcess → PMF (Finset CascadeProcess))
    (T_max : ℕ) (fX0_node : V → Finset CascadeProcess → ℝ)
    (hX0 : ∀ x0, (P_X0 x0).toReal = factorizedInitPrior fX0_node x0)
    (x0 xTilde : V → Finset CascadeProcess)
    (T_sub : V → CascadeProcess → Set ℕ∞) (S_sub : G.Dart → CascadeProcess → Set ℤ)
    (W_sub : Set ℕ) (W_red : Set (TruncObsTime wMin wMax T_max))
    [DecidablePred (· ∈ W_red)]
    [∀ i I, DecidablePred (· ∈ T_sub i I)] [∀ e I, DecidablePred (· ∈ S_sub e I)]
    (hW : IsTailConsistentW W_sub W_red)
    (hpos : resampledMeasure G P_X0 P_W lam hlam P_obs T_max
      (obsEvent xTilde ∩ infoEventT G T_sub ∩ infoEventS G S_sub ∩ infoEventW G W_sub) ≠ 0) :
    (ProbabilityTheory.cond (resampledMeasure G P_X0 P_W lam hlam P_obs T_max)
        (obsEvent xTilde ∩ infoEventT G T_sub ∩ infoEventS G S_sub ∩ infoEventW G W_sub)
        {ω | ω.init = x0}).toReal =
      (∑ w : TruncObsTime wMin wMax T_max, ∑ t : V → CascadeProcess → TruncTime T_max,
        ∑ s : G.Dart → CascadeProcess → Fin 2,
          if w ∈ W_red ∧ (∀ i I, (t i I).toENat ∈ T_sub i I) ∧
              (∀ e I, ((s e I).val : ℤ) ∈ S_sub e I) then
            globalGammaPrime G (fun u ↦ (P_W u).toReal) wMin wMax T_max fX0_node lam
              (fun i y x ↦ (P_obs i x y).toReal) xTilde w x0 t s
          else 0) /
        (diffusionMeasure G P_X0 P_W lam hlam P_obs
          (obsEvent xTilde ∩ infoEventT G T_sub ∩ infoEventS G S_sub ∩
            infoEventW G W_sub ∩ tmaxEvent G T_max)).toReal := by
  let μ := diffusionMeasure G P_X0 P_W lam hlam P_obs
  let μ' := resampledMeasure G P_X0 P_W lam hlam P_obs T_max
  let E := obsEvent xTilde ∩ infoEventT G T_sub ∩ infoEventS G S_sub ∩ infoEventW G W_sub
  have hμ'_eq (B) : μ' B = (μ (tmaxEvent G T_max))⁻¹ * μ (B ∩ tmaxEvent G T_max) := by
    dsimp only [μ']; rw [resampledMeasure_def,
      ProbabilityTheory.cond_apply (s := tmaxEvent G T_max) trivial μ B, Set.inter_comm]
  have hT_ne : μ (tmaxEvent G T_max) ≠ 0 := fun hz ↦ hpos <| by
    have hle := (measure_mono (μ := μ) Set.inter_subset_right :
      μ (E ∩ tmaxEvent G T_max) ≤ μ (tmaxEvent G T_max))
    rw [hz, nonpos_iff_eq_zero] at hle; rw [hμ'_eq, hle, mul_zero]
  have hcond : (ProbabilityTheory.cond μ' E {ω | ω.init = x0}).toReal =
      (μ ({ω | ω.init = x0} ∩ E ∩ tmaxEvent G T_max)).toReal /
        (μ (E ∩ tmaxEvent G T_max)).toReal := by
    rw [ProbabilityTheory.cond_apply (s := E) trivial μ' _, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ← div_eq_inv_mul, hμ'_eq (E ∩ _), hμ'_eq E,
      ENNReal.toReal_mul, ENNReal.toReal_mul,
      show E ∩ {ω : DiffusionSample V G | ω.init = x0} ∩ tmaxEvent G T_max =
        {ω | ω.init = x0} ∩ E ∩ tmaxEvent G T_max from Set.ext fun _ ↦ by simp [and_comm]]
    exact mul_div_mul_left _ _ <| by
      rw [ENNReal.toReal_inv]; exact inv_ne_zero (ENNReal.toReal_pos hT_ne (measure_ne_top μ _)).ne'
  rw [hcond]
  congr 1
  dsimp only [μ, E]; simp only [← Set.inter_assoc]
  exact toReal_diffusionMeasure_init_obsEvent_infoEvents_tmaxEvent_eq_sum_globalGammaPrime hG P_X0
    P_W hPW lam hlam P_obs T_max fX0_node hX0 x0 xTilde T_sub S_sub W_sub W_red hW

/-- **Inconsistency characterization**: the enriched event `𝒪_n ∩ ℐ_1 ∩ ℐ_2 ∩ ℐ_3` has zero
resampled measure `ℙ'` if and only if every configuration `(x0, w, t, s)` in the restricted domain
has `globalGammaPrime = 0` (`Sections/discussion.tex:15`). -/
theorem resampledMeasure_infoEvents_eq_zero_iff
    {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : HasNontrivialComponents G)
    (P_X0 : PMF (V → Finset CascadeProcess)) (P_W : PMF ℕ) {wMin : ℕ} {wMax : ℕ∞}
    (hPW : ∀ w : ℕ, (w < wMin ∨ wMax < (w : ℕ∞)) → P_W w = 0)
    (lam : G.Dart → CascadeProcess → Bool → ℝ) (hlam : ∀ e I b, lam e I b ∈ Set.Icc 0 1)
    (P_obs : V → Finset CascadeProcess → PMF (Finset CascadeProcess))
    (T_max : ℕ) (fX0_node : V → Finset CascadeProcess → ℝ) (hfX0 : ∀ i x0i, 0 ≤ fX0_node i x0i)
    (hX0 : ∀ x0, (P_X0 x0).toReal = factorizedInitPrior fX0_node x0)
    (xTilde : V → Finset CascadeProcess)
    (T_sub : V → CascadeProcess → Set ℕ∞) (S_sub : G.Dart → CascadeProcess → Set ℤ)
    (W_sub : Set ℕ) (W_red : Set (TruncObsTime wMin wMax T_max))
    (hW : IsTailConsistentW W_sub W_red) :
    resampledMeasure G P_X0 P_W lam hlam P_obs T_max
        (obsEvent xTilde ∩ infoEventT G T_sub ∩ infoEventS G S_sub ∩ infoEventW G W_sub) = 0 ↔
      ∀ (x0 : V → Finset CascadeProcess) (w : TruncObsTime wMin wMax T_max)
        (t : V → CascadeProcess → TruncTime T_max) (s : G.Dart → CascadeProcess → Fin 2),
        w ∈ W_red → (∀ i I, (t i I).toENat ∈ T_sub i I) →
        (∀ e I, ((s e I).val : ℤ) ∈ S_sub e I) →
        globalGammaPrime G (fun u ↦ (P_W u).toReal) wMin wMax T_max fX0_node lam
          (fun i y x ↦ (P_obs i x y).toReal) xTilde w x0 t s = 0 := by
  classical
  let μ := diffusionMeasure G P_X0 P_W lam hlam P_obs
  let E := obsEvent xTilde ∩ infoEventT G T_sub ∩ infoEventS G S_sub ∩ infoEventW G W_sub
  have hsum_eq : (μ (E ∩ tmaxEvent G T_max)).toReal =
      ∑ x0 : V → Finset CascadeProcess, ∑ w : TruncObsTime wMin wMax T_max,
        ∑ t : V → CascadeProcess → TruncTime T_max, ∑ s : G.Dart → CascadeProcess → Fin 2,
          if w ∈ W_red ∧ (∀ i I, (t i I).toENat ∈ T_sub i I) ∧
              (∀ e I, ((s e I).val : ℤ) ∈ S_sub e I) then
            globalGammaPrime G (fun u ↦ (P_W u).toReal) wMin wMax T_max fX0_node lam
              (fun i y x ↦ (P_obs i x y).toReal) xTilde w x0 t s
          else 0 := by
    rw [sum_init_toReal_diffusionMeasure]
    refine Finset.sum_congr rfl fun x0 _ ↦ ?_
    rw [show {ω : DiffusionSample V G | ω.init = x0} ∩ (E ∩ tmaxEvent G T_max) =
      {ω | ω.init = x0} ∩ obsEvent xTilde ∩ infoEventT G T_sub ∩ infoEventS G S_sub ∩
        infoEventW G W_sub ∩ tmaxEvent G T_max from Set.ext fun _ ↦ by simp [E, Set.inter_assoc]]
    exact toReal_diffusionMeasure_init_obsEvent_infoEvents_tmaxEvent_eq_sum_globalGammaPrime hG
      P_X0 P_W hPW lam hlam P_obs T_max fX0_node hX0 x0 xTilde T_sub S_sub W_sub W_red hW
  have hnn (x0 : V → Finset CascadeProcess) (w : TruncObsTime wMin wMax T_max)
      (t : V → CascadeProcess → TruncTime T_max) (s : G.Dart → CascadeProcess → Fin 2) :
      0 ≤ (if w ∈ W_red ∧ (∀ i I, (t i I).toENat ∈ T_sub i I) ∧
          (∀ e I, ((s e I).val : ℤ) ∈ S_sub e I) then
        globalGammaPrime G (fun u ↦ (P_W u).toReal) wMin wMax T_max fX0_node lam
          (fun i y x ↦ (P_obs i x y).toReal) xTilde w x0 t s else 0) := by
    split_ifs
    · exact globalGammaPrime_nonneg G (fun _ ↦ ENNReal.toReal_nonneg) wMin wMax T_max hfX0 hlam
        (fun _ _ _ ↦ ENNReal.toReal_nonneg) xTilde w x0 t s
    · exact le_rfl
  have hμ'_zero_iff : resampledMeasure G P_X0 P_W lam hlam P_obs T_max E = 0 ↔
      (μ (E ∩ tmaxEvent G T_max)).toReal = 0 := by
    have hinv_ne : (μ (tmaxEvent G T_max))⁻¹ ≠ 0 :=
      ENNReal.inv_ne_zero.mpr (measure_ne_top μ (tmaxEvent G T_max))
    rw [resampledMeasure_def, ProbabilityTheory.cond_apply (s := tmaxEvent G T_max) trivial μ E,
      Set.inter_comm, mul_eq_zero, or_iff_right hinv_ne]
    exact ⟨fun h ↦ by simp [h], fun h ↦ by
      rcases (ENNReal.toReal_eq_zero_iff _).mp h with hz | htop
      · exact hz
      · exact absurd htop (measure_ne_top μ _)⟩
  rw [hμ'_zero_iff, hsum_eq]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun x0 _ ↦ Finset.sum_nonneg fun w _ ↦
    Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun s _ ↦ hnn x0 w t s]
  constructor
  · intro h x0 w t s hw hT hS
    have h4 := h x0 (Finset.mem_univ _)
    rw [Finset.sum_eq_zero_iff_of_nonneg fun w' _ ↦ Finset.sum_nonneg fun t' _ ↦
      Finset.sum_nonneg fun s' _ ↦ hnn x0 w' t' s'] at h4
    have h3 := h4 w (Finset.mem_univ _)
    rw [Finset.sum_eq_zero_iff_of_nonneg fun t' _ ↦
      Finset.sum_nonneg fun s' _ ↦ hnn x0 w t' s'] at h3
    have h2 := h3 t (Finset.mem_univ _)
    rw [Finset.sum_eq_zero_iff_of_nonneg fun s' _ ↦ hnn x0 w t s'] at h2
    simpa [hw, hT, hS] using h2 s (Finset.mem_univ _)
  · intro hall x0 _
    refine Finset.sum_eq_zero fun w _ ↦ Finset.sum_eq_zero fun t _ ↦
      Finset.sum_eq_zero fun s _ ↦ ?_
    split_ifs with h
    · exact hall x0 w t s h.1 h.2.1 h.2.2
    · rfl

/-- **All-zeros collapse on inconsistent factor trees (`Sections/discussion.tex:15`)**: on any
tree `ClusterFactorGraph` satisfying running intersection and scope coverage, if the global
partition vanishes identically (`∀ z, globalFactorWeight G φ z = 0`), then after
`(G.toSimpleGraph.diam + 1) / 2` lazy sum-product steps every variable-cluster belief vector
collapses identically to the all-zeros vector. -/
theorem rawClusterBelief_iterate_eq_zero_of_globalFactorWeight_eq_zero
    {I V F : Type*} {α : I → Type*} [Fintype I] [Fintype V] [Fintype F]
    [∀ i, Fintype (α i)]
    {G : ClusterFactorGraph I V F} (hTree : G.toSimpleGraph.IsTree)
    (hRIP : G.HasRunningIntersection) (hCover : (⋃ u : V, G.varScope u) = Set.univ)
    {φ : FactorPotential G α} (hz : ∀ z : ∀ i : I, α i, globalFactorWeight G φ z = 0)
    {k : ℕ} (hk : (G.toSimpleGraph.diam + 1) / 2 ≤ k) (v : V) :
    rawClusterBelief G ((rawSumProductFactorStep G φ)^[k] unitFactorMessage) v = fun _ ↦ 0 := by
  classical
  ext zv
  rw [rawClusterBelief_apply]
  have heq : (∏ f ∈ Finset.univ with G.adj f v,
      ((rawSumProductFactorStep G φ)^[k] unitFactorMessage) f v zv) =
      rawClusterBelief G (subtreeFactorMessage G φ) v zv := by
    rw [rawClusterBelief_apply]
    exact Finset.prod_congr rfl fun f hf ↦ by
      rw [iterate_rawSumProductFactorStep_eq_of_diam_le hTree hRIP φ hk (Finset.mem_filter.mp hf).2]
  rw [heq, rawClusterBelief_subtreeFactorMessage_eq_sum_ite hTree hRIP hCover φ v zv]
  exact Finset.sum_eq_zero fun z _ ↦ by
    split_ifs
    · simpa [globalFactorWeight_apply] using hz z
    · rfl

/-- Subtree inconsistency variant: if all global extensions in the subtree rooted at `(f, v)`
vanish, then the stabilized unnormalized factor-to-variable message along `(f, v)` is zero. -/
theorem iterate_rawSumProductFactorStep_eq_zero_of_subtree_zero
    {I V F : Type*} {α : I → Type*} [Fintype I] [Fintype V] [Fintype F]
    [∀ i, Fintype (α i)]
    {G : ClusterFactorGraph I V F} (hTree : G.toSimpleGraph.IsTree)
    (hRIP : G.HasRunningIntersection) {φ : FactorPotential G α}
    {f : F} {v : V} (hadj : G.adj f v)
    [Fintype {h : F // Sum.inr h ∈ G.nodeSubtree (Sum.inr f) (Sum.inl v)}]
    (hz : ∀ (zv : ScopedCfg α (G.varScope v))
      (zRest : ScopedCfg α (G.subtreeScope f v \ G.varScope v)),
      (∏ h : {h : F // Sum.inr h ∈ G.nodeSubtree (Sum.inr f) (Sum.inl v)},
        φ h.1 (subRestrictCfg (G.factorScope_subset_subtreeScope h.2) (glueCfg zv zRest))) = 0)
    {k : ℕ} (hk : (G.toSimpleGraph.diam + 1) / 2 ≤ k) :
    ((rawSumProductFactorStep G φ)^[k] unitFactorMessage) f v = fun _ ↦ 0 := by
  classical
  ext zv
  rw [iterate_rawSumProductFactorStep_eq_of_diam_le hTree hRIP φ hk hadj, subtreeFactorMessage_def]
  exact Finset.sum_eq_zero fun zRest _ ↦ by convert hz zv zRest

end AdditionalInfo

/-! ### 2. Spread Estimation (Section VII-B) -/

section SpreadEstimation

/-- Number of nodes infected with process `I` by horizon `H` in sample `ω`. -/
noncomputable def spreadCount {V : Type*} [Fintype V] (G : SimpleGraph V)
    (ω : DiffusionSample V G) (I : CascadeProcess) (H : ℕ) : ℝ := by
  classical exact ∑ i : V, if infectionTime G ω.init ω.delays i I ≤ (H : ℕ∞) then (1 : ℝ) else 0

/-- Unapplied definitional equality for `spreadCount`. -/
theorem spreadCount_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    (I : CascadeProcess) (H : ℕ) :
    (fun ω ↦ spreadCount G ω I H) =
      fun ω ↦ ∑ i : V, if infectionTime G ω.init ω.delays i I ≤ (H : ℕ∞) then (1 : ℝ) else 0 := by
  ext ω; unfold spreadCount; convert rfl

/-- Evaluation formula for `spreadCount`. -/
@[simp] theorem spreadCount_apply {V : Type*} [Fintype V] (G : SimpleGraph V)
    (ω : DiffusionSample V G) (I : CascadeProcess) (H : ℕ) :
    spreadCount G ω I H =
      ∑ i : V, if infectionTime G ω.init ω.delays i I ≤ (H : ℕ∞) then (1 : ℝ) else 0 := by
  unfold spreadCount; convert rfl

/-- Integrability of `spreadCount` against any finite measure. -/
theorem integrable_spreadCount {V : Type*} [Fintype V] (G : SimpleGraph V)
    (μ : Measure (DiffusionSample V G)) [IsFiniteMeasure μ] (I : CascadeProcess) (H : ℕ) :
    Integrable (fun ω ↦ spreadCount G ω I H) μ := by
  classical
  refine Integrable.of_mem_Icc (0 : ℝ) (Fintype.card V : ℝ) Measurable.of_discrete.aemeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [spreadCount_apply, Set.mem_Icc]
  refine ⟨Finset.sum_nonneg fun i _ ↦ by split_ifs <;> norm_num, ?_⟩
  exact (Finset.sum_le_card_nsmul Finset.univ _ 1 fun i _ ↦ by split_ifs <;> norm_num).trans
    (by simp)

/-- Exact conditional expectation of `spreadCount` given an observation event `obsEvent xTilde`,
decomposing into nodewise sums of infection-time posterior probabilities up to horizon `H`. -/
theorem integral_spreadCount_cond_eq_sum {V : Type*} [Fintype V] (G : SimpleGraph V)
    (μ : Measure (DiffusionSample V G))
    (xTilde : V → Finset CascadeProcess) (I : CascadeProcess) (H : ℕ) :
    ∫ ω, spreadCount G ω I H ∂(ProbabilityTheory.cond μ (obsEvent xTilde)) =
      ∑ i : V, ∑ h ∈ Finset.range (H + 1),
        (ProbabilityTheory.cond μ (obsEvent xTilde)
          {ω | infectionTime G ω.init ω.delays i I = (h : ℕ∞)}).toReal := by
  classical
  have hfin (i : V) (h : ℕ) : MeasurableSet {ω : DiffusionSample V G |
      infectionTime G ω.init ω.delays i I = (h : ℕ∞)} := trivial
  have hind (ω : DiffusionSample V G) (i : V) :
      (if infectionTime G ω.init ω.delays i I ≤ (H : ℕ∞) then (1 : ℝ) else 0) =
        ∑ h ∈ Finset.range (H + 1),
          Set.indicator {ω' : DiffusionSample V G |
            infectionTime G ω'.init ω'.delays i I = (h : ℕ∞)} (fun _ ↦ (1 : ℝ)) ω := by
    by_cases hle : infectionTime G ω.init ω.delays i I ≤ (H : ℕ∞)
    · have hne : infectionTime G ω.init ω.delays i I ≠ ⊤ :=
        (lt_of_le_of_lt hle (ENat.natCast_lt_top H)).ne
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
      have hmH : m < H + 1 := Nat.lt_succ_of_le (Nat.cast_le.mp (hm ▸ hle))
      rw [ite_eq_left_iff.mpr fun hc ↦ absurd hle hc, Finset.sum_eq_single m]
      · simp [Set.indicator, hm.symm]
      · intro h _ hne'; rw [Set.indicator_of_notMem]; simp [← hm, hne'.symm]
      · intro hm'; exact absurd (Finset.mem_range.mpr hmH) hm'
    · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hle]; symm
      refine Finset.sum_eq_zero fun h hh ↦ Set.indicator_of_notMem (fun hm ↦ hle ?_) _
      rw [Set.mem_ofPred_eq] at hm; rw [hm]
      exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hh))
  have hfun : (fun ω ↦ spreadCount G ω I H) =
      fun ω ↦ ∑ i : V, ∑ h ∈ Finset.range (H + 1),
        Set.indicator {ω' : DiffusionSample V G |
          infectionTime G ω'.init ω'.delays i I = (h : ℕ∞)} (fun _ ↦ (1 : ℝ)) ω :=
    funext fun ω ↦ by rw [spreadCount_apply]; exact Finset.sum_congr rfl fun i _ ↦ hind ω i
  rw [hfun, integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum _ fun h _ ↦
    Integrable.indicator (integrable_const (1 : ℝ)) (hfin i h)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun h _ ↦ Integrable.indicator (integrable_const (1 : ℝ)) (hfin i h)]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  have hone : {ω' : DiffusionSample V G |
      infectionTime G ω'.init ω'.delays i I = (h : ℕ∞)}.indicator (fun _ ↦ (1 : ℝ)) =
      Set.indicator {ω' : DiffusionSample V G |
        infectionTime G ω'.init ω'.delays i I = (h : ℕ∞)} (1 : DiffusionSample V G → ℝ) := rfl
  rw [hone, integral_indicator_one (hfin i h), Measure.real_def]

/-- When `P_W = PMF.pure 0`, `P_X0 = PMF.pure x0`, and `P_obs _ x = PMF.pure x`, the snapshot
observation event `obsEvent x0` has full measure `1`, so conditioning on `obsEvent x0` recovers
`diffusionMeasure` identically (`Sections/discussion.tex:22`). -/
theorem cond_diffusionMeasure_obsEvent_eq_self_of_deterministic {V : Type*} [Fintype V]
    (G : SimpleGraph V) (x0 : V → Finset CascadeProcess)
    (lam : G.Dart → CascadeProcess → Bool → ℝ) (hlam : ∀ e I b, lam e I b ∈ Set.Icc 0 1) :
    ProbabilityTheory.cond
        (diffusionMeasure G (PMF.pure x0) (PMF.pure 0) lam hlam (fun _ x ↦ PMF.pure x))
        (obsEvent x0) =
      diffusionMeasure G (PMF.pure x0) (PMF.pure 0) lam hlam (fun _ x ↦ PMF.pure x) := by
  classical
  let μ := diffusionMeasure G (PMF.pure x0) (PMF.pure 0) lam hlam (fun _ x ↦ PMF.pure x)
  have hcomp : μ (obsEvent x0)ᶜ = 0 := by
    rw [diffusionMeasure_apply]
    refine tsum_eq_zero_iff.mpr fun ω ↦ ?_
    by_cases hmem : ω ∈ (obsEvent x0)ᶜ
    · rw [Set.indicator_of_mem hmem, diffusionPMF_apply]
      by_cases hx : ω.init = x0
      · by_cases hw : ω.obsTime = 0
        · have hsnap : ω.snapshot ≠ x0 := fun heq ↦ hmem ((mem_obsEvent_iff).mpr heq)
          have hobs_zero : obsSnapshotPMF (fun (_ : V) x ↦ PMF.pure x)
              (icState G ω.init ω.delays ω.obsTime) ω.snapshot = 0 := by
            rw [obsSnapshotPMF_apply]
            have hne_i : ∃ i : V, ω.snapshot i ≠ x0 i := by
              by_contra h'; push Not at h'; exact hsnap (funext h')
            obtain ⟨i, hi⟩ := hne_i
            refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
            rw [hx, hw, icState_zero, PMF.pure_apply]
            split_ifs with h
            · exact absurd h hi
            · rfl
          simp [hobs_zero]
        · simp [PMF.pure_apply, hw]
      · simp [PMF.pure_apply, hx]
    · simp [Set.indicator_of_notMem hmem]
  have hmem_one : μ (obsEvent x0) = 1 := by
    have hsum := measure_add_measure_compl (μ := μ) (s := obsEvent x0) trivial
    rw [hcomp, add_zero, measure_univ] at hsum; exact hsum
  ext s hs
  rw [ProbabilityTheory.cond_apply (s := obsEvent x0) trivial μ s, hmem_one, inv_one, one_mul]
  refine le_antisymm (measure_mono Set.inter_subset_right) ?_
  have hle := measure_union_le (obsEvent x0 ∩ s) ((obsEvent x0)ᶜ ∩ s) (μ := μ)
  have hun : obsEvent x0 ∩ s ∪ (obsEvent x0)ᶜ ∩ s = s := by
    ext ω; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]; tauto
  have hzero : μ ((obsEvent x0)ᶜ ∩ s) = 0 :=
    le_antisymm ((measure_mono Set.inter_subset_left).trans hcomp.le) zero_le
  rw [hun, hzero, add_zero] at hle; exact hle

/-- Approximation error bound comparing a sum of pseudo-marginal infection-time estimates `q'` to
the exact conditional expectation of `spreadCount`. -/
theorem abs_sub_integral_spreadCount_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    (μ : Measure (DiffusionSample V G))
    (xTilde : V → Finset CascadeProcess) (I : CascadeProcess) (H : ℕ)
    (q' : V → ℕ → ℝ) :
    |∫ ω, spreadCount G ω I H ∂(ProbabilityTheory.cond μ (obsEvent xTilde)) -
        ∑ i : V, ∑ h ∈ Finset.range (H + 1), q' i h| ≤
      ∑ i : V, ∑ h ∈ Finset.range (H + 1),
        |(ProbabilityTheory.cond μ (obsEvent xTilde)
          {ω | infectionTime G ω.init ω.delays i I = (h : ℕ∞)}).toReal - q' i h| := by
  rw [integral_spreadCount_cond_eq_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [← Finset.sum_sub_distrib]; exact Finset.abs_sum_le_sum_abs _ _

end SpreadEstimation

end

end Papers.arxiv_2310_19138

