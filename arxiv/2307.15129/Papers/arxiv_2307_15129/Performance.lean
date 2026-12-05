module
/- Source paper attribution (adapted work):
   Adapted from Thomas Caleb et al. (https://arxiv.org/abs/2307.15129v1); copyright (c) 2023 the
   author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   Papers/arxiv_2307_15129/README.md. -/
public import PaperLib.Statistics.ClopperPearson.Basic
public import Papers.arxiv_2307_15129.Classification
public import Papers.arxiv_2307_15129.DifferentialAlgebra
import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2307_15129.SearchSpace
/-!
# Consistency, Quality, Confidence Bounds, and Post-Capture Orbit Regularity
Performance criteria, exact finite-sample and asymptotic confidence bounds, schematic verification,
and post-capture orbit regularity metrics for Taylor differential-algebra (DA) ballistic capture
mapping:
1. **Consistency criterion**: point-wise consistency indicators (`pointConsistency`), size-weighted
   finite sub-domain consistency (`subdomainWeightedConsistency`), exact connection to `runADS`
   leaf partitions (`runADSConsistency`), global measure-theoretic consistency
   (`globalConsistency`) with zero-step, complementarity, and propagation-antitonicity theorems,
   and finite-sample consistency (`sampleConsistency`).
2. **Quality criterion and classification bridge**: point-wise quality indicators
   (`pointQuality`), finite-sample quality (`qualityCriterion`), bridge-specialized quality
   (`bridgeQuality`), empty-set conventions (`moonCrash`, `inconsistent`), acrobatic zero-quality
   law, exact equality `bridgeQuality ... (.domain i) = sampleConsistency ... i`, and global
   multi-period classification accuracy (`accuratelyMappedSet`, `globalSampleQuality`) bounded
   above by consistency.
3. **Schematic figure verification**: explicit 8-point, 3-subdomain benchmark verifying
   `q_A = 1 / 2`, `q_B = 1 / 2`, `q_C = 1`, and `#(D) = 0` with `q_D = 1`.
4. **Confidence bounds**: two-sided Clopper--Pearson confidence intervals
   (`qualityClopperPearsonInterval`), exact binomial coverage, the Hanley--Lippman-Hand rule of
   three (`clopperPearsonUpper 0 n (1 / 20) < 3 / n`), and Wald normal-approximation half-widths
   (`waldHalfWidth`) including the 95% worst-case bound at sample size $10^5$.
5. **Post-capture orbit regularity**: mean observable (`orbitMean`), regularity index $S$
   (`regularityIndex`), and scale-invariant regularity coefficient $\Delta S_{\%}$
   (`regularityCoeffPct`).
6. **Mars domain instantiation**: concrete evaluation of `sampleConsistency`, `bridgeQuality`, and
   `globalSampleQuality` on `marsPeriapsisCrown`, `marsTrajectoryPointwiseHierarchy`, and
   `marsAlgoDAHierarchy`.
## Main declarations
* `Dynamics.BallisticCapture.pointConsistency`,
  `Dynamics.BallisticCapture.subdomainWeightedConsistency`,
  `Dynamics.BallisticCapture.runADSConsistency`,
  `Dynamics.BallisticCapture.globalConsistency`,
  `Dynamics.BallisticCapture.sampleConsistency`.
* `Dynamics.BallisticCapture.filterMem`, `Dynamics.BallisticCapture.pointQuality`,
  `Dynamics.BallisticCapture.qualityCriterion`, `Dynamics.BallisticCapture.bridgeQuality`,
  `Dynamics.BallisticCapture.accuratelyMappedSet`,
  `Dynamics.BallisticCapture.globalSampleQuality`,
  `Dynamics.BallisticCapture.globalSampleQuality_le_sampleConsistency`.
* `Dynamics.BallisticCapture.qualitySchemeExample`.
* `Dynamics.BallisticCapture.qualityClopperPearsonInterval`,
  `Dynamics.BallisticCapture.hanley_rule_of_three`,
  `Dynamics.BallisticCapture.waldHalfWidth`.
* `Dynamics.BallisticCapture.orbitMean`, `Dynamics.BallisticCapture.regularityIndex`,
  `Dynamics.BallisticCapture.regularityCoeffPct`.
* `Dynamics.BallisticCapture.marsBenchmarkSample`,
  `Dynamics.BallisticCapture.marsBenchmark_performance`.
## Source correspondence

Formalizes the performance criteria, schematic verification, confidence-interval evaluation, and
orbit-regularity indices of T. Caleb, G. Merisio, P. Di Lizia, and F. Topputo, *Stable sets
mapping with Taylor differential algebra with application to ballistic capture orbits around Mars*,
`arXiv:2307.15129v1`: , , ,
, , ,
, , ,
, .

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ProbabilityTheory unitInterval

namespace Dynamics.BallisticCapture

/-! ### 1. Pointwise Indicator, Sub-domain Consistency, and Global Consistency Criterion -/

section ConsistencyCriterion

/-- Point-wise consistency indicator of `H` after `i` periods: `1` on `H.consistentDomain i` and
`0` outside. -/
noncomputable def pointConsistency {α : Type*} {omega : Set α} (H : DAHierarchy omega)
    (i : ℤ) (x : α) : ℝ :=
  @ite _ (x ∈ H.consistentDomain i) (Classical.propDecidable _) 1 0

theorem pointConsistency_def {α : Type*} {omega : Set α} (H : DAHierarchy omega)
    (i : ℤ) (x : α) :
    pointConsistency H i x =
      @ite _ (x ∈ H.consistentDomain i) (Classical.propDecidable _) 1 0 := rfl

@[simp, grind =] theorem pointConsistency_of_mem {α : Type*} {omega : Set α}
    {H : DAHierarchy omega} {i : ℤ} {x : α} (hx : x ∈ H.consistentDomain i) :
    pointConsistency H i x = 1 := by rw [pointConsistency_def, ite_eq_left hx]

@[simp, grind =] theorem pointConsistency_of_not_mem {α : Type*} {omega : Set α}
    {H : DAHierarchy omega} {i : ℤ} {x : α} (hx : x ∉ H.consistentDomain i) :
    pointConsistency H i x = 0 := by rw [pointConsistency_def, ite_eq_right hx]

/-- At zero periods, every point of `omega` has consistency `1`. -/
theorem pointConsistency_zero {α : Type*} {omega : Set α} (H : DAHierarchy omega)
    {x : α} (hx : x ∈ omega) : pointConsistency H 0 x = 1 :=
  pointConsistency_of_mem (by simpa [H.consistentDomain_zero] using hx)

/-- Point-wise consistency takes values in `[0, 1]`. -/
theorem pointConsistency_mem_Icc {α : Type*} {omega : Set α} (H : DAHierarchy omega)
    (i : ℤ) (x : α) : pointConsistency H i x ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hx : x ∈ H.consistentDomain i <;> simp [hx]

/-- Size-weighted mean consistency over a finite collection `S` of sub-domains with weights
`size` and consistency flags `isConsistent`. -/
noncomputable def subdomainWeightedConsistency {ι : Type*} (S : Finset ι) (size : ι → ℝ)
    (isConsistent : ι → Bool) : ℝ :=
  (∑ s ∈ S, if isConsistent s then size s else 0) / (∑ s ∈ S, size s)

theorem subdomainWeightedConsistency_def {ι : Type*} (S : Finset ι) (size : ι → ℝ)
    (isConsistent : ι → Bool) :
    subdomainWeightedConsistency S size isConsistent =
      (∑ s ∈ S, if isConsistent s then size s else 0) / (∑ s ∈ S, size s) := rfl

/-- Nonnegativity of `subdomainWeightedConsistency` when every sub-domain size is nonnegative. -/
theorem subdomainWeightedConsistency_nonneg {ι : Type*} {S : Finset ι} {size : ι → ℝ}
    (isConsistent : ι → Bool) (hsize : ∀ s ∈ S, 0 ≤ size s) :
    0 ≤ subdomainWeightedConsistency S size isConsistent := by
  rw [subdomainWeightedConsistency_def]
  refine div_nonneg (Finset.sum_nonneg fun s hs ↦ ?_) (Finset.sum_nonneg hsize)
  split_ifs; exacts [hsize s hs, le_rfl]

/-- Upper bound `subdomainWeightedConsistency ≤ 1` under nonnegative sub-domain sizes and strictly
positive total size. -/
theorem subdomainWeightedConsistency_le_one {ι : Type*} {S : Finset ι} {size : ι → ℝ}
    (isConsistent : ι → Bool) (hsize : ∀ s ∈ S, 0 ≤ size s) (htot : 0 < ∑ s ∈ S, size s) :
    subdomainWeightedConsistency S size isConsistent ≤ 1 := by
  rw [subdomainWeightedConsistency_def]
  refine div_le_one_of_le₀ (Finset.sum_le_sum fun s hs ↦ ?_) htot.le
  split_ifs; exacts [le_rfl, hsize s hs]

/-- All-consistent characterization: `subdomainWeightedConsistency = 1` if and only if every
sub-domain with strictly positive size is consistent. -/
theorem subdomainWeightedConsistency_eq_one_iff {ι : Type*} {S : Finset ι} {size : ι → ℝ}
    {isConsistent : ι → Bool} (hsize : ∀ s ∈ S, 0 ≤ size s) (htot : 0 < ∑ s ∈ S, size s) :
    subdomainWeightedConsistency S size isConsistent = 1 ↔
      ∀ s ∈ S, 0 < size s → isConsistent s = true := by
  rw [subdomainWeightedConsistency_def, div_eq_one_iff_eq htot.ne']
  have hle : ∀ s ∈ S, (if isConsistent s = true then size s else 0) ≤ size s := fun s hs ↦ by
    split_ifs <;> [exact le_rfl; exact hsize s hs]
  have hiff := Finset.sum_eq_sum_iff_of_le (s := S)
    (f := fun s ↦ if isConsistent s = true then size s else 0) (g := size) hle
  constructor
  · intro heq s hs hpos; have hs_eq := hiff.mp heq s hs
    by_contra hfalse; simp only [hfalse, ↓reduceIte] at hs_eq; linarith
  · intro hall; refine hiff.mpr fun s hs ↦ ?_
    rcases eq_or_lt_of_le (hsize s hs) with h0 | hpos
    · split_ifs <;> linarith
    · simp [hall s hs hpos]

/-- Complementary decomposition: consistent plus inconsistent size-weighted ratios sum to `1`
when the total size is nonzero. -/
theorem subdomainWeightedConsistency_add_inconsistent {ι : Type*} {S : Finset ι} {size : ι → ℝ}
    (isConsistent : ι → Bool) (htot : ∑ s ∈ S, size s ≠ 0) :
    subdomainWeightedConsistency S size isConsistent +
        (∑ s ∈ S, if !isConsistent s then size s else 0) / (∑ s ∈ S, size s) = 1 := by
  rw [subdomainWeightedConsistency_def, ← add_div, ← Finset.sum_add_distrib]
  have hsum : ∑ s ∈ S, ((if isConsistent s = true then size s else 0) +
      (if (!isConsistent s) = true then size s else 0)) = ∑ s ∈ S, size s :=
    Finset.sum_congr rfl fun s _ ↦ by cases isConsistent s <;> simp
  rw [hsum, div_self htot]

/-- Global consistency of an `ADSTree` produced by `runADS`, weighting each leaf sub-domain's
consistency flag by the Lebesgue volume of its half-open box `l.1.iocSet` divided by the total
box volume `volume B.iocSet`. -/
noncomputable def runADSConsistency {v : ℕ} (errEst : BoxDomain v → ℝ)
    (axisChoice : BoxDomain v → Fin v) (tol : ℝ) (maxSplits : ℕ) (B : BoxDomain v) : ℝ :=
  ((runADS errEst axisChoice tol maxSplits B).leaves.map
    (fun l ↦ if l.2.1 then (MeasureTheory.volume l.1.iocSet).toReal else 0)).sum /
    (MeasureTheory.volume B.iocSet).toReal

theorem runADSConsistency_def {v : ℕ} (errEst : BoxDomain v → ℝ)
    (axisChoice : BoxDomain v → Fin v) (tol : ℝ) (maxSplits : ℕ) (B : BoxDomain v) :
    runADSConsistency errEst axisChoice tol maxSplits B =
      ((runADS errEst axisChoice tol maxSplits B).leaves.map
        (fun l ↦ if l.2.1 then (MeasureTheory.volume l.1.iocSet).toReal else 0)).sum /
        (MeasureTheory.volume B.iocSet).toReal := rfl

private lemma list_sum_ne_top {α : Type*} (L : List α) (f : α → ENNReal)
    (hf : ∀ x ∈ L, f x ≠ ⊤) : (L.map f).sum ≠ ⊤ := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons]
    exact ENNReal.add_ne_top.mpr ⟨hf a List.mem_cons_self,
      ih fun x hx ↦ hf x (List.mem_cons_of_mem a hx)⟩

private lemma list_sum_toReal {α : Type*} (L : List α) (f : α → ENNReal)
    (hf : ∀ x ∈ L, f x ≠ ⊤) :
    (L.map (fun x ↦ (f x).toReal)).sum = (L.map f).sum.toReal := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    have hf_tl : ∀ x ∈ tl, f x ≠ ⊤ := fun x hx ↦ hf x (List.mem_cons_of_mem a hx)
    simp only [List.map_cons, List.sum_cons]
    rw [ENNReal.toReal_add (hf a List.mem_cons_self) (list_sum_ne_top tl f hf_tl), ih hf_tl]

private lemma sum_toReal_runADS_leaves_iocSet {v : ℕ} (errEst : BoxDomain v → ℝ)
    (axisChoice : BoxDomain v → Fin v) (tol : ℝ) (maxSplits : ℕ) (B : BoxDomain v) :
    ((runADS errEst axisChoice tol maxSplits B).leaves.map
        (fun l ↦ (MeasureTheory.volume l.1.iocSet).toReal)).sum =
      (MeasureTheory.volume B.iocSet).toReal := by
  rw [list_sum_toReal _ _ (fun l _ ↦ l.1.volume_iocSet_lt_top.ne),
    sum_volume_runADS_leaves_iocSet]

/-- Bounds `0 ≤ runADSConsistency ... ≤ 1` for every ADS box partition. -/
theorem runADSConsistency_mem_Icc {v : ℕ} (errEst : BoxDomain v → ℝ)
    (axisChoice : BoxDomain v → Fin v) (tol : ℝ) (maxSplits : ℕ) (B : BoxDomain v) :
    runADSConsistency errEst axisChoice tol maxSplits B ∈ Set.Icc (0 : ℝ) 1 := by
  rw [runADSConsistency_def]
  have hnum_nonneg : 0 ≤ ((runADS errEst axisChoice tol maxSplits B).leaves.map
      (fun l ↦ if l.2.1 then (MeasureTheory.volume l.1.iocSet).toReal else 0)).sum :=
    List.sum_nonneg fun y hy ↦ by
      rcases List.mem_map.mp hy with ⟨l, _, rfl⟩
      split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
  have hle : ((runADS errEst axisChoice tol maxSplits B).leaves.map
      (fun l ↦ if l.2.1 then (MeasureTheory.volume l.1.iocSet).toReal else 0)).sum ≤
      (MeasureTheory.volume B.iocSet).toReal := by
    rw [← sum_toReal_runADS_leaves_iocSet errEst axisChoice tol maxSplits B]
    induction (runADS errEst axisChoice tol maxSplits B).leaves with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons]
      refine add_le_add ?_ ih; split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
  exact ⟨div_nonneg hnum_nonneg ENNReal.toReal_nonneg,
    div_le_one_of_le₀ hle ENNReal.toReal_nonneg⟩

private lemma list_sum_map_le_of_le {α : Type*} (L : List α) (f g : α → ℝ)
    (h : ∀ x ∈ L, f x ≤ g x) : (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a List.mem_cons_self) (ih fun x hx ↦ h x (List.mem_cons_of_mem a hx))

private lemma list_sum_map_eq_sum_map_iff {α : Type*} (L : List α) (f g : α → ℝ)
    (h : ∀ x ∈ L, f x ≤ g x) : (L.map f).sum = (L.map g).sum ↔ ∀ x ∈ L, f x = g x := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, List.mem_cons, forall_eq_or_imp]
    have ha := h a List.mem_cons_self
    have htl : (tl.map f).sum ≤ (tl.map g).sum :=
      list_sum_map_le_of_le tl f g fun x hx ↦ h x (List.mem_cons_of_mem a hx)
    constructor
    · intro heq; have h1 : f a = g a := by linarith
      exact ⟨h1, (ih fun x hx ↦ h x (List.mem_cons_of_mem a hx)).mp (by linarith)⟩
    · rintro ⟨h1, h2⟩; rw [h1, (ih fun x hx ↦ h x (List.mem_cons_of_mem a hx)).mpr h2]

/-- Complementary leaf volume identity for `runADS`: the consistent leaf ratio plus the
inconsistent leaf volume ratio equals `1`. -/
theorem runADSConsistency_add_inconsistent {v : ℕ} (errEst : BoxDomain v → ℝ)
    (axisChoice : BoxDomain v → Fin v) (tol : ℝ) (maxSplits : ℕ) (B : BoxDomain v) :
    runADSConsistency errEst axisChoice tol maxSplits B +
        ((runADS errEst axisChoice tol maxSplits B).leaves.map
          (fun l ↦ if !l.2.1 then (MeasureTheory.volume l.1.iocSet).toReal else 0)).sum /
          (MeasureTheory.volume B.iocSet).toReal = 1 := by
  have hBpos : 0 < (MeasureTheory.volume B.iocSet).toReal :=
    ENNReal.toReal_pos B.volume_iocSet_pos.ne' B.volume_iocSet_lt_top.ne
  rw [runADSConsistency_def, ← add_div]
  have hadd : ((runADS errEst axisChoice tol maxSplits B).leaves.map
        (fun l ↦ if l.2.1 then (MeasureTheory.volume l.1.iocSet).toReal else 0)).sum +
      ((runADS errEst axisChoice tol maxSplits B).leaves.map
        (fun l ↦ if !l.2.1 then (MeasureTheory.volume l.1.iocSet).toReal else 0)).sum =
      (MeasureTheory.volume B.iocSet).toReal := by
    rw [← sum_toReal_runADS_leaves_iocSet errEst axisChoice tol maxSplits B]
    induction (runADS errEst axisChoice tol maxSplits B).leaves with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons]
      have hhd : (if hd.2.1 = true then (MeasureTheory.volume hd.1.iocSet).toReal else 0) +
          (if (!hd.2.1) = true then (MeasureTheory.volume hd.1.iocSet).toReal else 0) =
          (MeasureTheory.volume hd.1.iocSet).toReal := by cases hd.2.1 <;> simp
      linarith
  rw [hadd, div_self hBpos.ne']

/-- Exact equivalence `runADSConsistency = 1` if and only if every ADS leaf satisfies
`errEst l.1 ≤ tol`. -/
theorem runADSConsistency_eq_one_iff {v : ℕ} (errEst : BoxDomain v → ℝ)
    (axisChoice : BoxDomain v → Fin v) (tol : ℝ) (maxSplits : ℕ) (B : BoxDomain v) :
    runADSConsistency errEst axisChoice tol maxSplits B = 1 ↔
      ∀ l ∈ (runADS errEst axisChoice tol maxSplits B).leaves, errEst l.1 ≤ tol := by
  have hBpos : 0 < (MeasureTheory.volume B.iocSet).toReal :=
    ENNReal.toReal_pos B.volume_iocSet_pos.ne' B.volume_iocSet_lt_top.ne
  rw [runADSConsistency_def, div_eq_one_iff_eq hBpos.ne',
    ← sum_toReal_runADS_leaves_iocSet errEst axisChoice tol maxSplits B,
    list_sum_map_eq_sum_map_iff _ _ _ (fun l _ ↦ by
      split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg])]
  constructor
  · intro hall l hl; have hl_eq := hall l hl
    have hlpos : 0 < (MeasureTheory.volume l.1.iocSet).toReal :=
      ENNReal.toReal_pos l.1.volume_iocSet_pos.ne' l.1.volume_iocSet_lt_top.ne
    have hcons : l.2.1 = true := by
      by_contra hfalse; simp only [hfalse, ↓reduceIte] at hl_eq; linarith
    exact (mem_runADS_leaves_consistent_iff hl).mp hcons
  · intro hall l hl; simp [(mem_runADS_leaves_consistent_iff hl).mpr (hall l hl)]

/-- Measure-theoretic global consistency after `i` periods: ratio of the measure of the consistent
domain `H.consistentDomain i` to the ambient search space measure `μ omega`. -/
noncomputable def globalConsistency {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {omega : Set α} (H : DAHierarchy omega) (i : ℤ) : ℝ :=
  (μ (H.consistentDomain i)).toReal / (μ omega).toReal

theorem globalConsistency_def {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {omega : Set α} (H : DAHierarchy omega) (i : ℤ) :
    globalConsistency μ H i = (μ (H.consistentDomain i)).toReal / (μ omega).toReal := rfl

/-- At zero periods, global consistency equals `1` whenever `0 < μ omega` and `μ omega ≠ ⊤`. -/
theorem globalConsistency_zero {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {omega : Set α} (H : DAHierarchy omega) (hpos : 0 < μ omega) (hfin : μ omega ≠ ⊤) :
    globalConsistency μ H 0 = 1 := by
  rw [globalConsistency_def, H.consistentDomain_zero,
    div_self (ENNReal.toReal_pos hpos.ne' hfin).ne']

/-- Nonnegativity of `globalConsistency`. -/
theorem globalConsistency_nonneg {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {omega : Set α} (H : DAHierarchy omega) (i : ℤ) : 0 ≤ globalConsistency μ H i :=
  div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- Upper bound `globalConsistency μ H i ≤ 1` under finite ambient measure `μ omega ≠ ⊤`. -/
theorem globalConsistency_le_one {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {omega : Set α} (H : DAHierarchy omega) (i : ℤ) (hfin : μ omega ≠ ⊤) :
    globalConsistency μ H i ≤ 1 :=
  div_le_one_of_le₀
    (ENNReal.toReal_mono hfin (measure_mono (H.consistentDomain_subset_omega i)))
    ENNReal.toReal_nonneg

private lemma iUnion_Icc_stepIndex_subset_omega {α : Type*} {omega : Set α}
    (H : DAHierarchy omega) (i : ℤ) :
    (⋃ j ∈ Finset.Icc (1 : ℕ) i.natAbs, H.I (stepIndex i j)) ⊆ omega := by
  intro x hx; rw [Set.mem_iUnion₂] at hx; rcases hx with ⟨j, hj, hxI⟩; rw [Finset.mem_Icc] at hj
  have hi : i ≠ 0 := by omega
  have hne : stepIndex i j ≠ 0 := by
    rcases hi.lt_or_gt with h | h <;>
      [rw [stepIndex_def, intSign_of_neg h]; rw [stepIndex_def, intSign_of_pos h]] <;> omega
  exact H.branch_subset_omega hne .inconsistent hxI

private lemma pairwiseDisjoint_I_stepIndex {α : Type*} {omega : Set α}
    (H : DAHierarchy omega) (i : ℤ) :
    (Finset.Icc (1 : ℕ) i.natAbs : Set ℕ).PairwiseDisjoint (fun j ↦ H.I (stepIndex i j)) := by
  intro j₁ hj₁ j₂ hj₂ hne; rw [Finset.mem_coe, Finset.mem_Icc] at hj₁ hj₂
  have hi : i ≠ 0 := by omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact H.disjoint_I_stepIndex hi hj₁.1 hlt
  · exact (H.disjoint_I_stepIndex hi hj₂.1 hgt).symm

private lemma measure_biUnion_I_stepIndex {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {omega : Set α} (H : DAHierarchy omega) (i : ℤ)
    (hI : ∀ j ∈ Finset.Icc (1 : ℕ) i.natAbs, MeasurableSet (H.I (stepIndex i j))) :
    μ (⋃ j ∈ Finset.Icc (1 : ℕ) i.natAbs, H.I (stepIndex i j)) =
      ∑ j ∈ Finset.Icc (1 : ℕ) i.natAbs, μ (H.I (stepIndex i j)) :=
  measure_biUnion_finset (pairwiseDisjoint_I_stepIndex H i) hI

/-- Complementary measure identity: `globalConsistency μ H i` plus the sum of inconsistent-branch
measure fractions equals `1` when `μ omega ∈ (0, ∞)` and all inconsistent branches are
measurable. -/
theorem globalConsistency_add_inconsistent {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {omega : Set α} (H : DAHierarchy omega) (i : ℤ) (hpos : 0 < μ omega) (hfin : μ omega ≠ ⊤)
    (hI : ∀ j ∈ Finset.Icc (1 : ℕ) i.natAbs, MeasurableSet (H.I (stepIndex i j))) :
    globalConsistency μ H i +
        (∑ j ∈ Finset.Icc (1 : ℕ) i.natAbs, (μ (H.I (stepIndex i j))).toReal) /
          (μ omega).toReal = 1 := by
  let U := ⋃ j ∈ Finset.Icc (1 : ℕ) i.natAbs, H.I (stepIndex i j)
  have hU_sub : U ⊆ omega := iUnion_Icc_stepIndex_subset_omega H i
  have hU_meas : MeasurableSet U := Finset.measurableSet_biUnion (Finset.Icc (1 : ℕ) i.natAbs) hI
  have hU_fin : μ U ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono hU_sub)
  have hdiff : μ (H.consistentDomain i) = μ omega - μ U := by
    rw [H.consistentDomain_def]; exact measure_sdiff hU_sub hU_meas.nullMeasurableSet hU_fin
  have hU_toReal : (μ U).toReal =
      ∑ j ∈ Finset.Icc (1 : ℕ) i.natAbs, (μ (H.I (stepIndex i j))).toReal := by
    change (μ (⋃ j ∈ Finset.Icc (1 : ℕ) i.natAbs, H.I (stepIndex i j))).toReal = _
    rw [measure_biUnion_I_stepIndex μ H i hI]
    exact ENNReal.toReal_sum fun j hj ↦
      ne_top_of_le_ne_top hfin (measure_mono ((Set.subset_biUnion_of_mem hj).trans hU_sub))
  have hcons_toReal : (μ (H.consistentDomain i)).toReal = (μ omega).toReal - (μ U).toReal := by
    rw [hdiff, ENNReal.toReal_sub_of_le (measure_mono hU_sub) hfin]
  have hω_pos : 0 < (μ omega).toReal := ENNReal.toReal_pos hpos.ne' hfin
  rw [globalConsistency_def, ← add_div, hcons_toReal, hU_toReal, sub_add_cancel,
    div_self hω_pos.ne']

/-- Exact equivalence `87 / 100 ≤ globalConsistency μ H i` if and only if the total inconsistent
fraction is at most `13 / 100`. -/
theorem globalConsistency_ge_87_pct_iff {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {omega : Set α} (H : DAHierarchy omega) (i : ℤ) (hpos : 0 < μ omega) (hfin : μ omega ≠ ⊤)
    (hI : ∀ j ∈ Finset.Icc (1 : ℕ) i.natAbs, MeasurableSet (H.I (stepIndex i j))) :
    87 / 100 ≤ globalConsistency μ H i ↔
      (μ (⋃ j ∈ Finset.Icc (1 : ℕ) i.natAbs, H.I (stepIndex i j))).toReal /
        (μ omega).toReal ≤ 13 / 100 := by
  have hadd := globalConsistency_add_inconsistent μ H i hpos hfin hI
  have hU_toReal : (μ (⋃ j ∈ Finset.Icc (1 : ℕ) i.natAbs, H.I (stepIndex i j))).toReal =
      ∑ j ∈ Finset.Icc (1 : ℕ) i.natAbs, (μ (H.I (stepIndex i j))).toReal := by
    rw [measure_biUnion_I_stepIndex μ H i hI]
    exact ENNReal.toReal_sum fun j hj ↦ ne_top_of_le_ne_top hfin
      (measure_mono ((Set.subset_biUnion_of_mem hj).trans
        (iUnion_Icc_stepIndex_subset_omega H i)))
  rw [hU_toReal]; constructor <;> intro h <;> linarith

/-- Advancing one step in the propagation direction cannot increase `globalConsistency`. -/
theorem globalConsistency_nextStep_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {omega : Set α} (H : DAHierarchy omega) (i : ℤ) (hfin : μ omega ≠ ⊤) :
    globalConsistency μ H (nextStep i) ≤ globalConsistency μ H i := by
  have hfin_i : μ (H.consistentDomain i) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (measure_mono (H.consistentDomain_subset_omega i))
  exact div_le_div_of_nonneg_right
    (ENNReal.toReal_mono hfin_i (measure_mono (H.consistentDomain_nextStep_subset i)))
    ENNReal.toReal_nonneg

private lemma globalConsistency_antitone_dir {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {omega : Set α} (H : DAHierarchy omega) (hfin : μ omega ≠ ⊤) (neg : Bool) {m n : ℕ}
    (h : m ≤ n) :
    globalConsistency μ H (if neg then -(n : ℤ) else (n : ℤ)) ≤
      globalConsistency μ H (if neg then -(m : ℤ) else (m : ℤ)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep : globalConsistency μ H (if neg then -((m + (d + 1) : ℕ) : ℤ)
          else ((m + (d + 1) : ℕ) : ℤ)) ≤
        globalConsistency μ H (if neg then -((m + d : ℕ) : ℤ) else ((m + d : ℕ) : ℤ)) := by
      rcases Nat.eq_zero_or_pos (m + d) with h0 | hpos
      · have hm : m = 0 := by omega
        have hd : d = 0 := by omega
        subst hm; subst hd
        cases neg <;> simpa [globalConsistency_def] using
          div_le_div_of_nonneg_right
            (ENNReal.toReal_mono (by simpa [H.consistentDomain_zero] using hfin)
              (measure_mono (H.consistentDomain_subset_omega _))) ENNReal.toReal_nonneg
      · cases neg
        · have hnext : nextStep ((m + d : ℕ) : ℤ) = ((m + (d + 1) : ℕ) : ℤ) := by
            rw [nextStep_of_pos (by omega)]; omega
          simpa [← hnext] using globalConsistency_nextStep_le μ H ((m + d : ℕ) : ℤ) hfin
        · have hnext : nextStep (-((m + d : ℕ) : ℤ)) = -((m + (d + 1) : ℕ) : ℤ) := by
            rw [nextStep_of_neg (by omega)]; omega
          have hle := globalConsistency_nextStep_le μ H (-((m + d : ℕ) : ℤ)) hfin
          rw [hnext] at hle
          simpa [show -((m + (d + 1) : ℕ) : ℤ) = -((m + d : ℕ) : ℤ) - 1 by omega] using hle
    exact hstep.trans (ih (by omega))

/-- Forward-time antitonicity of `globalConsistency μ H` in the period count `n : ℕ`. -/
theorem globalConsistency_antitone_nat {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {omega : Set α} (H : DAHierarchy omega) (hfin : μ omega ≠ ⊤) {m n : ℕ} (h : m ≤ n) :
    globalConsistency μ H (n : ℤ) ≤ globalConsistency μ H (m : ℤ) := by
  simpa using globalConsistency_antitone_dir μ H hfin false h

/-- Backward-time antitonicity of `globalConsistency μ H` in the period count `n : ℕ`. -/
theorem globalConsistency_antitone_neg_nat {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {omega : Set α} (H : DAHierarchy omega) (hfin : μ omega ≠ ⊤) {m n : ℕ} (h : m ≤ n) :
    globalConsistency μ H (-(n : ℤ)) ≤ globalConsistency μ H (-(m : ℤ)) := by
  simpa using globalConsistency_antitone_dir μ H hfin true h

/-- Filters a finite sample `sample : Finset α` by classical membership in a set `S : Set α`. -/
noncomputable def filterMem {α : Type*} (sample : Finset α) (S : Set α) : Finset α :=
  @Finset.filter α (fun x ↦ x ∈ S) (fun x ↦ Classical.propDecidable (x ∈ S)) sample

theorem filterMem_def {α : Type*} (sample : Finset α) (S : Set α) :
    filterMem sample S =
      @Finset.filter α (fun x ↦ x ∈ S) (fun x ↦ Classical.propDecidable (x ∈ S)) sample := rfl

@[simp, grind =] theorem mem_filterMem_iff {α : Type*} {sample : Finset α} {S : Set α}
    {x : α} : x ∈ filterMem sample S ↔ x ∈ sample ∧ x ∈ S := by
  rw [filterMem_def]; exact @Finset.mem_filter α (fun x ↦ x ∈ S)
    (fun x ↦ Classical.propDecidable (x ∈ S)) sample x

@[simp, grind =] theorem filterMem_empty_set {α : Type*} (sample : Finset α) :
    filterMem sample (∅ : Set α) = ∅ := by ext x; simp

theorem filterMem_subset_filterMem {α : Type*} (sample : Finset α) {S T : Set α} (h : S ⊆ T) :
    filterMem sample S ⊆ filterMem sample T := fun _ hx ↦ by
  rw [mem_filterMem_iff] at hx ⊢; exact ⟨hx.1, h hx.2⟩

theorem filterMem_inter {α : Type*} (sample : Finset α) (S T : Set α) :
    filterMem sample (S ∩ T) = filterMem (filterMem sample S) T := by ext x; simp [and_assoc]

private lemma card_filterMem_eq_sum_ite {α : Type*} (S : Finset α) (T : Set α) :
    ((filterMem S T).card : ℝ) = ∑ x ∈ S, @ite _ (x ∈ T) (Classical.propDecidable _) (1 : ℝ) 0 := by
  rw [filterMem_def]
  have hcard := @Finset.card_filter α (fun x ↦ x ∈ T) (fun x ↦ Classical.propDecidable (x ∈ T)) S
  rw [hcard, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases h : x ∈ T <;> simp [h]

/-- Finite-sample consistency of `H` after `i` periods over `sample`, defaulting to `1` when
no sample point lies in `omega`. -/
noncomputable def sampleConsistency {α : Type*} {omega : Set α} (sample : Finset α)
    (H : DAHierarchy omega) (i : ℤ) : ℝ :=
  if (filterMem sample omega).card = 0 then 1
  else ((filterMem sample (H.consistentDomain i)).card : ℝ) / ((filterMem sample omega).card : ℝ)

theorem sampleConsistency_def {α : Type*} {omega : Set α} (sample : Finset α)
    (H : DAHierarchy omega) (i : ℤ) :
    sampleConsistency sample H i =
      if (filterMem sample omega).card = 0 then 1
      else ((filterMem sample (H.consistentDomain i)).card : ℝ) /
        ((filterMem sample omega).card : ℝ) := rfl

/-- Sample consistency equals the sum of point-wise consistencies divided by the sample count in
`omega` whenever `filterMem sample omega` is nonempty. -/
theorem sampleConsistency_eq_sum_pointConsistency {α : Type*} {omega : Set α}
    {sample : Finset α} (H : DAHierarchy omega) (i : ℤ)
    (hne : (filterMem sample omega).Nonempty) :
    sampleConsistency sample H i =
      (∑ x ∈ filterMem sample omega, pointConsistency H i x) /
        ((filterMem sample omega).card : ℝ) := by
  have hcard : (filterMem sample omega).card ≠ 0 := hne.card_pos.ne'
  rw [sampleConsistency_def, ite_eq_right hcard]
  have hfilter : filterMem sample (H.consistentDomain i) =
      filterMem (filterMem sample omega) (H.consistentDomain i) := by
    ext x; simp only [mem_filterMem_iff, and_assoc]
    exact ⟨fun ⟨hx, hc⟩ ↦ ⟨hx, H.consistentDomain_subset_omega i hc, hc⟩,
      fun ⟨hx, _, hc⟩ ↦ ⟨hx, hc⟩⟩
  rw [hfilter, card_filterMem_eq_sum_ite]; rfl

end ConsistencyCriterion

/-! ### 2. Point-wise and Set-level Quality Criterion & Classification Bridge -/

section QualityCriterion

/-- Point-wise quality indicator of a sample point with respect to a DA set `daSet`: `1` if
`x ∈ daSet` and `0` otherwise. -/
noncomputable def pointQuality {α : Type*} (daSet : Set α) (x : α) : ℝ :=
  @ite _ (x ∈ daSet) (Classical.propDecidable _) 1 0

theorem pointQuality_def {α : Type*} (daSet : Set α) (x : α) :
    pointQuality daSet x = @ite _ (x ∈ daSet) (Classical.propDecidable _) 1 0 := rfl

@[simp, grind =] theorem pointQuality_of_mem {α : Type*} {daSet : Set α} {x : α}
    (hx : x ∈ daSet) : pointQuality daSet x = 1 := by rw [pointQuality_def, ite_eq_left hx]

@[simp, grind =] theorem pointQuality_of_not_mem {α : Type*} {daSet : Set α} {x : α}
    (hx : x ∉ daSet) : pointQuality daSet x = 0 := by rw [pointQuality_def, ite_eq_right hx]

/-- Finite-sample quality criterion comparing point-wise reference set `pwSet` against DA set
`daSet` over `sample`, defaulting to `1` when `filterMem sample pwSet` is empty. -/
noncomputable def qualityCriterion {α : Type*} (sample : Finset α) (pwSet daSet : Set α) : ℝ :=
  if (filterMem sample pwSet).card = 0 then 1
  else ((filterMem sample (pwSet ∩ daSet)).card : ℝ) / ((filterMem sample pwSet).card : ℝ)

theorem qualityCriterion_def {α : Type*} (sample : Finset α) (pwSet daSet : Set α) :
    qualityCriterion sample pwSet daSet =
      if (filterMem sample pwSet).card = 0 then 1
      else ((filterMem sample (pwSet ∩ daSet)).card : ℝ) /
        ((filterMem sample pwSet).card : ℝ) := rfl

/-- Quality criterion specialized to a `BridgeClass` pairing `Hpw.bridgeSet c` with
`Hda.bridgeSet c`. -/
noncomputable def bridgeQuality {α : Type*} {omega : Set α} (sample : Finset α)
    (Hpw : PointwiseHierarchy omega) (Hda : DAHierarchy omega) (c : BridgeClass) : ℝ :=
  qualityCriterion sample (Hpw.bridgeSet c) (Hda.bridgeSet c)

theorem bridgeQuality_def {α : Type*} {omega : Set α} (sample : Finset α)
    (Hpw : PointwiseHierarchy omega) (Hda : DAHierarchy omega) (c : BridgeClass) :
    bridgeQuality sample Hpw Hda c =
      qualityCriterion sample (Hpw.bridgeSet c) (Hda.bridgeSet c) := rfl

/-- Mean-of-point-qualities representation of `qualityCriterion` on nonempty sampled sets. -/
theorem qualityCriterion_eq_mean_pointQuality {α : Type*} {sample : Finset α}
    {pwSet daSet : Set α} (hne : (filterMem sample pwSet).Nonempty) :
    qualityCriterion sample pwSet daSet =
      (∑ x ∈ filterMem sample pwSet, pointQuality daSet x) /
        ((filterMem sample pwSet).card : ℝ) := by
  have hcard : (filterMem sample pwSet).card ≠ 0 := hne.card_pos.ne'
  rw [qualityCriterion_def, ite_eq_right hcard, filterMem_inter, card_filterMem_eq_sum_ite]; rfl

/-- Empty-set convention: when no element of `sample` belongs to `pwSet`,
`qualityCriterion sample pwSet daSet = 1`. -/
theorem qualityCriterion_of_empty {α : Type*} {sample : Finset α} {pwSet daSet : Set α}
    (hempty : filterMem sample pwSet = ∅) : qualityCriterion sample pwSet daSet = 1 := by
  simp [qualityCriterion_def, hempty]

/-- Empty-set convention in pointwise form: if `∀ x ∈ sample, x ∉ pwSet`, then
`qualityCriterion sample pwSet daSet = 1`. -/
theorem qualityCriterion_of_disjoint {α : Type*} {sample : Finset α} {pwSet daSet : Set α}
    (hdisj : ∀ x ∈ sample, x ∉ pwSet) : qualityCriterion sample pwSet daSet = 1 :=
  qualityCriterion_of_empty (Finset.eq_empty_of_forall_notMem fun x hx ↦
    let ⟨h1, h2⟩ := mem_filterMem_iff.mp hx; hdisj x h1 h2)

/-- Empty-set quality convention for moon-crash sets: whenever no sampled point crashes on a moon
at step `i`, `bridgeQuality sample Hpw Hda (.moonCrash i) = 1`. -/
theorem bridgeQuality_moonCrash_of_disjoint {α : Type*} {omega : Set α} {sample : Finset α}
    (Hpw : PointwiseHierarchy omega) (Hda : DAHierarchy omega) (i : ℤ)
    (hnone : ∀ x ∈ sample, x ∉ Hpw.M i) :
    bridgeQuality sample Hpw Hda (.moonCrash i) = 1 := by
  rw [bridgeQuality_def, Hpw.bridgeSet_moonCrash]; exact qualityCriterion_of_disjoint hnone

/-- Unconditional quality `1` for the `.inconsistent i` bridge class (`Hpw.bridgeSet = ∅`). -/
@[simp] theorem bridgeQuality_inconsistent {α : Type*} {omega : Set α} (sample : Finset α)
    (Hpw : PointwiseHierarchy omega) (Hda : DAHierarchy omega) (i : ℤ) :
    bridgeQuality sample Hpw Hda (.inconsistent i) = 1 := by
  rw [bridgeQuality_def, Hpw.bridgeSet_inconsistent]
  exact qualityCriterion_of_empty (filterMem_empty_set sample)

/-- Bounds `0 ≤ qualityCriterion sample pwSet daSet ≤ 1`. -/
theorem qualityCriterion_mem_Icc {α : Type*} (sample : Finset α) (pwSet daSet : Set α) :
    qualityCriterion sample pwSet daSet ∈ Set.Icc (0 : ℝ) 1 := by
  rw [qualityCriterion_def]
  split_ifs with h0
  · exact ⟨zero_le_one, le_rfl⟩
  · have hle : (filterMem sample (pwSet ∩ daSet)).card ≤ (filterMem sample pwSet).card :=
      Finset.card_le_card (filterMem_subset_filterMem sample Set.inter_subset_left)
    refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), div_le_one_of_le₀ ?_
      (Nat.cast_nonneg _)⟩
    exact_mod_cast hle

/-- Acrobatic zero-quality law: when `filterMem sample (Hpw.D i)` is nonempty,
`bridgeQuality sample Hpw Hda (.acrobatic i) = 0`. -/
theorem bridgeQuality_acrobatic_eq_zero {α : Type*} {omega : Set α} {sample : Finset α}
    (Hpw : PointwiseHierarchy omega) (Hda : DAHierarchy omega) (i : ℤ)
    (hne : (filterMem sample (Hpw.D i)).Nonempty) :
    bridgeQuality sample Hpw Hda (.acrobatic i) = 0 := by
  rw [bridgeQuality_def, Hpw.bridgeSet_acrobatic, Hda.bridgeSet_acrobatic, qualityCriterion_def,
    ite_eq_right hne.card_pos.ne', Set.inter_empty, filterMem_empty_set, Finset.card_empty,
    Nat.cast_zero, zero_div]

/-- Exact dichotomy for the acrobatic bridge quality: `0` if sampled, `1` if empty. -/
theorem bridgeQuality_acrobatic_eq_ite {α : Type*} {omega : Set α} (sample : Finset α)
    (Hpw : PointwiseHierarchy omega) (Hda : DAHierarchy omega) (i : ℤ) :
    bridgeQuality sample Hpw Hda (.acrobatic i) =
      @ite _ (filterMem sample (Hpw.D i)).Nonempty (Classical.propDecidable _) 0 1 := by
  by_cases hne : (filterMem sample (Hpw.D i)).Nonempty
  · rw [ite_eq_left hne]; exact bridgeQuality_acrobatic_eq_zero Hpw Hda i hne
  · rw [ite_eq_right hne, bridgeQuality_def, Hpw.bridgeSet_acrobatic]
    exact qualityCriterion_of_empty (Finset.not_nonempty_iff_eq_empty.mp hne)

/-- Exact identity between domain-bridge quality and sample consistency. -/
theorem bridgeQuality_domain_eq_sampleConsistency {α : Type*} {omega : Set α}
    (sample : Finset α) (Hpw : PointwiseHierarchy omega) (Hda : DAHierarchy omega) (i : ℤ) :
    bridgeQuality sample Hpw Hda (.domain i) = sampleConsistency sample Hda i := by
  rw [bridgeQuality_def, Hpw.bridgeSet_domain, Hda.bridgeSet_domain, qualityCriterion_def,
    sampleConsistency_def, Set.inter_eq_right.mpr (Hda.consistentDomain_subset_omega i)]

/-- Subset of `omega` consisting of initial conditions accurately classified across `|i|` periods:
weakly stable points in `W i ∩ \hat{W}_i` together with points exiting identically into `X`, `K`,
or `M` at the same step `1 ≤ j ≤ |i|`. -/
def accuratelyMappedSet {α : Type*} {omega : Set α} (Hpw : PointwiseHierarchy omega)
    (Hda : DAHierarchy omega) (i : ℤ) : Set α :=
  (Hpw.W i ∩ Hda.W i) ∪
    ⋃ j ∈ Finset.Icc (1 : ℕ) i.natAbs,
      ((Hpw.X (stepIndex i j) ∩ Hda.X (stepIndex i j)) ∪
        (Hpw.K (stepIndex i j) ∩ Hda.K (stepIndex i j)) ∪
        (Hpw.M (stepIndex i j) ∩ Hda.M (stepIndex i j)))

theorem accuratelyMappedSet_def {α : Type*} {omega : Set α} (Hpw : PointwiseHierarchy omega)
    (Hda : DAHierarchy omega) (i : ℤ) :
    accuratelyMappedSet Hpw Hda i =
      (Hpw.W i ∩ Hda.W i) ∪
        ⋃ j ∈ Finset.Icc (1 : ℕ) i.natAbs,
          ((Hpw.X (stepIndex i j) ∩ Hda.X (stepIndex i j)) ∪
            (Hpw.K (stepIndex i j) ∩ Hda.K (stepIndex i j)) ∪
            (Hpw.M (stepIndex i j) ∩ Hda.M (stepIndex i j))) := rfl

/-- Every accurately mapped point after `i` periods lies inside `Hda.consistentDomain i`. -/
theorem accuratelyMappedSet_subset_consistentDomain {α : Type*} {omega : Set α}
    (Hpw : PointwiseHierarchy omega) (Hda : DAHierarchy omega) (i : ℤ) :
    accuratelyMappedSet Hpw Hda i ⊆ Hda.consistentDomain i := by
  rw [accuratelyMappedSet_def, Hda.consistentDomain_eq_union i]
  refine Set.union_subset (Set.inter_subset_right.trans Set.subset_union_left)
    (Set.Subset.trans ?_ Set.subset_union_right)
  refine Set.iUnion₂_mono fun j _ ↦ ?_
  exact Set.union_subset (Set.union_subset
    (Set.inter_subset_right.trans (Set.subset_union_left.trans Set.subset_union_left))
    (Set.inter_subset_right.trans (Set.subset_union_right.trans Set.subset_union_left)))
    (Set.inter_subset_right.trans Set.subset_union_right)

/-- Measure-theoretic inequality: the measure fraction of accurately mapped points after `i` periods
is at most `globalConsistency μ Hda i`. -/
theorem measure_accuratelyMappedSet_div_le_globalConsistency {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {omega : Set α} (Hpw : PointwiseHierarchy omega) (Hda : DAHierarchy omega)
    (i : ℤ) (hfin : μ omega ≠ ⊤) :
    (μ (accuratelyMappedSet Hpw Hda i)).toReal / (μ omega).toReal ≤
      globalConsistency μ Hda i := by
  have hfin_cons : μ (Hda.consistentDomain i) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (measure_mono (Hda.consistentDomain_subset_omega i))
  exact div_le_div_of_nonneg_right
    (ENNReal.toReal_mono hfin_cons
      (measure_mono (accuratelyMappedSet_subset_consistentDomain Hpw Hda i)))
    ENNReal.toReal_nonneg

/-- Global sample quality `q_{\Omega_i}` of the search space after `i` periods. -/
noncomputable def globalSampleQuality {α : Type*} {omega : Set α} (sample : Finset α)
    (Hpw : PointwiseHierarchy omega) (Hda : DAHierarchy omega) (i : ℤ) : ℝ :=
  qualityCriterion sample omega (accuratelyMappedSet Hpw Hda i)

theorem globalSampleQuality_def {α : Type*} {omega : Set α} (sample : Finset α)
    (Hpw : PointwiseHierarchy omega) (Hda : DAHierarchy omega) (i : ℤ) :
    globalSampleQuality sample Hpw Hda i =
      qualityCriterion sample omega (accuratelyMappedSet Hpw Hda i) := rfl

/-- Fundamental sample inequality (`q_{\Omega_i} ≤ consistency_i`): because `\hat{\mathcal{I}}_i`
and `\mathcal{D}_i` never yield accurate classifications, global sample quality is bounded above by
sample consistency. -/
theorem globalSampleQuality_le_sampleConsistency {α : Type*} {omega : Set α}
    (sample : Finset α) (Hpw : PointwiseHierarchy omega) (Hda : DAHierarchy omega) (i : ℤ) :
    globalSampleQuality sample Hpw Hda i ≤ sampleConsistency sample Hda i := by
  rw [globalSampleQuality_def, qualityCriterion_def, sampleConsistency_def]
  split_ifs with h0
  · exact le_rfl
  · have hsub : omega ∩ accuratelyMappedSet Hpw Hda i ⊆ Hda.consistentDomain i :=
      Set.inter_subset_right.trans (accuratelyMappedSet_subset_consistentDomain Hpw Hda i)
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_card (filterMem_subset_filterMem sample hsub)))
      (Nat.cast_nonneg _)

/-- Exact error-rate equivalence: the global sample error rate is at most 20% if and only if
global sample quality is at least 80%. -/
theorem globalSampleQuality_error_le_20_pct_iff {α : Type*} {omega : Set α}
    (sample : Finset α) (Hpw : PointwiseHierarchy omega) (Hda : DAHierarchy omega) (i : ℤ) :
    1 - globalSampleQuality sample Hpw Hda i ≤ 20 / 100 ↔
      80 / 100 ≤ globalSampleQuality sample Hpw Hda i := by
  constructor <;> intro h <;> linarith

private lemma filterMem_accuratelyMappedSet_disjoint_W_exit {α : Type*} {omega : Set α}
    (sample : Finset α) (Hpw : PointwiseHierarchy omega) (Hda : DAHierarchy omega) (i : ℤ) :
    Disjoint (filterMem sample (Hpw.W i ∩ Hda.W i))
      (filterMem sample (⋃ j ∈ Finset.Icc (1 : ℕ) i.natAbs,
        ((Hpw.X (stepIndex i j) ∩ Hda.X (stepIndex i j)) ∪
          (Hpw.K (stepIndex i j) ∩ Hda.K (stepIndex i j)) ∪
          (Hpw.M (stepIndex i j) ∩ Hda.M (stepIndex i j))))) := by
  rw [Finset.disjoint_left]; intro x hxW hxU; rw [mem_filterMem_iff] at hxW hxU
  have hx_disj := Hda.global_partition_disjoint i; rw [Set.disjoint_left] at hx_disj
  rcases Set.mem_iUnion₂.mp hxU.2 with ⟨j, hj, hmem⟩
  refine hx_disj hxW.2.2 (Set.mem_iUnion₂.mpr ⟨j, hj, ?_⟩)
  rcases hmem with (⟨_, hX⟩ | ⟨_, hK⟩) | ⟨_, hM⟩
  · exact Or.inl (Or.inl (Or.inr hX))
  · exact Or.inl (Or.inr hK)
  · exact Or.inr hM

private lemma pairwiseDisjoint_accurate_exit_step {α : Type*} {omega : Set α}
    (sample : Finset α) (Hpw : PointwiseHierarchy omega) (Hda : DAHierarchy omega) (i : ℤ) :
    (Finset.Icc (1 : ℕ) i.natAbs : Set ℕ).PairwiseDisjoint (fun j ↦
      filterMem sample ((Hpw.X (stepIndex i j) ∩ Hda.X (stepIndex i j)) ∪
        (Hpw.K (stepIndex i j) ∩ Hda.K (stepIndex i j)) ∪
        (Hpw.M (stepIndex i j) ∩ Hda.M (stepIndex i j)))) := by
  intro j₁ hj₁ j₂ hj₂ hne; rw [Finset.mem_coe, Finset.mem_Icc] at hj₁ hj₂
  have hi : i ≠ 0 := by omega
  change Disjoint _ _; rw [Finset.disjoint_left]; intro x hx₁ hx₂
  rw [mem_filterMem_iff] at hx₁ hx₂
  have hbranch₁ : ∃ t₁ ≠ TrajectoryStepTag.stable, x ∈ Hpw.branch t₁ (stepIndex i j₁) := by
    rcases hx₁.2 with (⟨hX, _⟩ | ⟨hK, _⟩) | ⟨hM, _⟩
    · exact ⟨.escaped, by decide, hX⟩
    · exact ⟨.targetCrash, by decide, hK⟩
    · exact ⟨.moonCrash, by decide, hM⟩
  rcases hbranch₁ with ⟨t₁, ht₁, hx₁'⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rcases hx₂.2 with (⟨hX, _⟩ | ⟨hK, _⟩) | ⟨hM, _⟩
    · exact Set.disjoint_left.mp
        (Hpw.disjoint_branch_stepIndex hi hj₁.1 hlt ht₁ (t₂ := .escaped)) hx₁' hX
    · exact Set.disjoint_left.mp
        (Hpw.disjoint_branch_stepIndex hi hj₁.1 hlt ht₁ (t₂ := .targetCrash)) hx₁' hK
    · exact Set.disjoint_left.mp
        (Hpw.disjoint_branch_stepIndex hi hj₁.1 hlt ht₁ (t₂ := .moonCrash)) hx₁' hM
  · rcases hx₂.2 with (⟨hX, _⟩ | ⟨hK, _⟩) | ⟨hM, _⟩
    · exact Set.disjoint_left.mp
        (Hpw.disjoint_branch_stepIndex hi hj₂.1 hgt (t₁ := .escaped) (t₂ := t₁) (by decide))
        hX hx₁'
    · exact Set.disjoint_left.mp
        (Hpw.disjoint_branch_stepIndex hi hj₂.1 hgt (t₁ := .targetCrash) (t₂ := t₁) (by decide))
        hK hx₁'
    · exact Set.disjoint_left.mp
        (Hpw.disjoint_branch_stepIndex hi hj₂.1 hgt (t₁ := .moonCrash) (t₂ := t₁) (by decide))
        hM hx₁'

private lemma filterMem_union {α : Type*} [DecidableEq α] (sample : Finset α) (S T : Set α) :
    filterMem sample (S ∪ T) = filterMem sample S ∪ filterMem sample T := by
  ext x; simp only [mem_filterMem_iff, Finset.mem_union, Set.mem_union]
  exact ⟨fun ⟨hx, h⟩ ↦ h.elim (fun hS ↦ Or.inl ⟨hx, hS⟩) (fun hT ↦ Or.inr ⟨hx, hT⟩),
    fun h ↦ h.elim (fun ⟨hx, hS⟩ ↦ ⟨hx, Or.inl hS⟩) (fun ⟨hx, hT⟩ ↦ ⟨hx, Or.inr hT⟩)⟩

/-- Partition decomposition of the accurately mapped sample count across `W i` and the three
consistent exit classes `X`, `K`, `M` over steps `1 ≤ j ≤ |i|`. -/
theorem card_filterMem_accuratelyMappedSet {α : Type*} {omega : Set α} (sample : Finset α)
    (Hpw : PointwiseHierarchy omega) (Hda : DAHierarchy omega) (i : ℤ) :
    (filterMem sample (accuratelyMappedSet Hpw Hda i)).card =
      (filterMem sample (Hpw.W i ∩ Hda.W i)).card +
        ∑ j ∈ Finset.Icc (1 : ℕ) i.natAbs,
          ((filterMem sample (Hpw.X (stepIndex i j) ∩ Hda.X (stepIndex i j))).card +
            (filterMem sample (Hpw.K (stepIndex i j) ∩ Hda.K (stepIndex i j))).card +
            (filterMem sample (Hpw.M (stepIndex i j) ∩ Hda.M (stepIndex i j))).card) := by
  classical
  let E : ℕ → Set α := fun j ↦
    (Hpw.X (stepIndex i j) ∩ Hda.X (stepIndex i j)) ∪
      (Hpw.K (stepIndex i j) ∩ Hda.K (stepIndex i j)) ∪
      (Hpw.M (stepIndex i j) ∩ Hda.M (stepIndex i j))
  have hunion : filterMem sample (accuratelyMappedSet Hpw Hda i) =
      filterMem sample (Hpw.W i ∩ Hda.W i) ∪
        filterMem sample (⋃ j ∈ Finset.Icc (1 : ℕ) i.natAbs, E j) :=
    filterMem_union sample _ _
  have hbi : filterMem sample (⋃ j ∈ Finset.Icc (1 : ℕ) i.natAbs, E j) =
      (Finset.Icc (1 : ℕ) i.natAbs).biUnion (fun j ↦ filterMem sample (E j)) := by
    ext x; simp only [mem_filterMem_iff, Set.mem_iUnion, Finset.mem_biUnion, Finset.mem_Icc]
    exact ⟨fun ⟨hx, j, hj, hE⟩ ↦ ⟨j, hj, hx, hE⟩, fun ⟨j, hj, hx, hE⟩ ↦ ⟨hx, j, hj, hE⟩⟩
  rw [hunion, Finset.card_union_of_disjoint (filterMem_accuratelyMappedSet_disjoint_W_exit _ _ _ _),
    hbi, Finset.card_biUnion (pairwiseDisjoint_accurate_exit_step sample Hpw Hda i)]
  congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjne : stepIndex i j ≠ 0 := by
    rw [Finset.mem_Icc] at hj; have hi : i ≠ 0 := by omega
    rcases hi.lt_or_gt with h | h <;>
      [rw [stepIndex_def, intSign_of_neg h]; rw [stepIndex_def, intSign_of_pos h]] <;> omega
  have hdXK : Disjoint (filterMem sample (Hpw.X (stepIndex i j) ∩ Hda.X (stepIndex i j)))
      (filterMem sample (Hpw.K (stepIndex i j) ∩ Hda.K (stepIndex i j))) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; rw [mem_filterMem_iff] at hx1 hx2
    exact Set.disjoint_left.mp
      (Hpw.step_disjoint hjne (by decide : TrajectoryStepTag.escaped ≠ .targetCrash))
      hx1.2.1 hx2.2.1
  have hdXKM : Disjoint (filterMem sample (Hpw.X (stepIndex i j) ∩ Hda.X (stepIndex i j) ∪
      Hpw.K (stepIndex i j) ∩ Hda.K (stepIndex i j)))
      (filterMem sample (Hpw.M (stepIndex i j) ∩ Hda.M (stepIndex i j))) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; rw [mem_filterMem_iff] at hx1 hx2
    rcases hx1.2 with hX | hK
    · exact Set.disjoint_left.mp
        (Hpw.step_disjoint hjne (by decide : TrajectoryStepTag.escaped ≠ .moonCrash)) hX.1 hx2.2.1
    · exact Set.disjoint_left.mp
        (Hpw.step_disjoint hjne (by decide : TrajectoryStepTag.targetCrash ≠ .moonCrash))
        hK.1 hx2.2.1
  have hsplit1 : filterMem sample (E j) =
      filterMem sample (Hpw.X (stepIndex i j) ∩ Hda.X (stepIndex i j) ∪
        Hpw.K (stepIndex i j) ∩ Hda.K (stepIndex i j)) ∪
        filterMem sample (Hpw.M (stepIndex i j) ∩ Hda.M (stepIndex i j)) :=
    filterMem_union sample _ _
  have hsplit2 : filterMem sample (Hpw.X (stepIndex i j) ∩ Hda.X (stepIndex i j) ∪
      Hpw.K (stepIndex i j) ∩ Hda.K (stepIndex i j)) =
      filterMem sample (Hpw.X (stepIndex i j) ∩ Hda.X (stepIndex i j)) ∪
        filterMem sample (Hpw.K (stepIndex i j) ∩ Hda.K (stepIndex i j)) :=
    filterMem_union sample _ _
  rw [hsplit1, Finset.card_union_of_disjoint hdXKM, hsplit2, Finset.card_union_of_disjoint hdXK]

end QualityCriterion

/-! ### 3. Schematic Figure Verification (`fig:quality_criterion_scheme`) -/

section SchematicExample

/-- Coordinate points of the 8-point, 3-subdomain schematic quality benchmark in `ℝ × ℝ`. -/
noncomputable def schemePts : Fin 8 → ℝ × ℝ
  | 0 => (6 / 5, 13 / 10)
  | 1 => (26 / 5, 11 / 10)
  | 2 => (37 / 10, 2)
  | 3 => (1 / 2, 51 / 10)
  | 4 => (5 / 2, 7)
  | 5 => (43 / 10, 67 / 10)
  | 6 => (77 / 10, 4)
  | 7 => (26 / 5, 24 / 5)

private lemma schemePts_injective : Function.Injective schemePts := by
  intro i j h; fin_cases i <;> fin_cases j <;> try rfl
  all_goals simp only [schemePts, Prod.mk.injEq] at h; exfalso; linarith

/-- Explicit 8-point, 3-subdomain schematic verification: with $\hat{\mathcal{A}} = [0, 4] \times
[0, 4]$, $\hat{\mathcal{B}} = [0, 4] \times [4, 8]$, $\hat{\mathcal{C}} = [4, 8] \times [0, 8]$,
2 points in $\mathcal{A}$, 4 points in $\mathcal{B}$, 2 points in $\mathcal{C}$, and $\mathcal{D}
= \emptyset$, the quality criteria satisfy $q_{\mathcal{A}} = 1/2$, $q_{\mathcal{B}} = 1/2$,
$q_{\mathcal{C}} = 1$, and $\#(\mathcal{D}) = 0$ with $q_{\mathcal{D}} = 1$. -/
theorem qualitySchemeExample :
    let sample : Finset (ℝ × ℝ) := Finset.univ.image schemePts
    let pwA : Set (ℝ × ℝ) := {schemePts 0, schemePts 1}
    let pwB : Set (ℝ × ℝ) := {schemePts 2, schemePts 3, schemePts 4, schemePts 5}
    let pwC : Set (ℝ × ℝ) := {schemePts 6, schemePts 7}
    let pwD : Set (ℝ × ℝ) := ∅
    let daA : Set (ℝ × ℝ) := Set.Icc 0 4 ×ˢ Set.Icc 0 4
    let daB : Set (ℝ × ℝ) := Set.Icc 0 4 ×ˢ Set.Icc 4 8
    let daC : Set (ℝ × ℝ) := Set.Icc 4 8 ×ˢ Set.Icc 0 8
    let daD : Set (ℝ × ℝ) := ∅
    qualityCriterion sample pwA daA = 1 / 2 ∧ qualityCriterion sample pwB daB = 1 / 2 ∧
      qualityCriterion sample pwC daC = 1 ∧ (filterMem sample pwD).card = 0 ∧
      qualityCriterion sample pwD daD = 1 := by
  intro sample pwA pwB pwC pwD daA daB daC daD
  have hmem : ∀ k : Fin 8, schemePts k ∈ sample := fun k ↦
    Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩
  have h0A : schemePts 0 ∈ daA := by simp only [daA, schemePts, Set.mem_prod, Set.mem_Icc]; norm_num
  have h1A : schemePts 1 ∉ daA := by simp only [daA, schemePts, Set.mem_prod, Set.mem_Icc]; norm_num
  have h2B : schemePts 2 ∉ daB := by simp only [daB, schemePts, Set.mem_prod, Set.mem_Icc]; norm_num
  have h3B : schemePts 3 ∈ daB := by simp only [daB, schemePts, Set.mem_prod, Set.mem_Icc]; norm_num
  have h4B : schemePts 4 ∈ daB := by simp only [daB, schemePts, Set.mem_prod, Set.mem_Icc]; norm_num
  have h5B : schemePts 5 ∉ daB := by simp only [daB, schemePts, Set.mem_prod, Set.mem_Icc]; norm_num
  have h6C : schemePts 6 ∈ daC := by simp only [daC, schemePts, Set.mem_prod, Set.mem_Icc]; norm_num
  have h7C : schemePts 7 ∈ daC := by simp only [daC, schemePts, Set.mem_prod, Set.mem_Icc]; norm_num
  have hpA : filterMem sample pwA = {schemePts 0, schemePts 1} := by
    ext x; simp only [mem_filterMem_iff, pwA, Set.mem_insert_iff, Set.mem_singleton_iff,
      Finset.mem_insert, Finset.mem_singleton]
    exact ⟨And.right, fun h ↦ ⟨h.elim (· ▸ hmem 0) (· ▸ hmem 1), h⟩⟩
  have hiA : filterMem sample (pwA ∩ daA) = {schemePts 0} := by
    ext x; simp only [mem_filterMem_iff, Set.mem_inter_iff, pwA, Set.mem_insert_iff,
      Set.mem_singleton_iff, Finset.mem_singleton]
    exact ⟨fun ⟨_, hx, hda⟩ ↦ hx.elim id (fun h1 ↦ absurd (h1 ▸ hda) h1A),
      fun h0 ↦ ⟨h0 ▸ hmem 0, Or.inl h0, h0 ▸ h0A⟩⟩
  have hpB : filterMem sample pwB = {schemePts 2, schemePts 3, schemePts 4, schemePts 5} := by
    ext x; simp only [mem_filterMem_iff, pwB, Set.mem_insert_iff, Set.mem_singleton_iff,
      Finset.mem_insert, Finset.mem_singleton]
    exact ⟨And.right, fun h ↦ ⟨by rcases h with rfl | rfl | rfl | rfl <;> exact hmem _, h⟩⟩
  have hiB : filterMem sample (pwB ∩ daB) = {schemePts 3, schemePts 4} := by
    ext x; simp only [mem_filterMem_iff, Set.mem_inter_iff, pwB, Set.mem_insert_iff,
      Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨_, hx, hda⟩ ↦ ?_, fun hx ↦ ?_⟩
    · rcases hx with rfl | rfl | rfl | rfl
      · exact absurd hda h2B
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hda h5B
    · rcases hx with rfl | rfl
      · exact ⟨hmem 3, Or.inr (Or.inl rfl), h3B⟩
      · exact ⟨hmem 4, Or.inr (Or.inr (Or.inl rfl)), h4B⟩
  have hpC : filterMem sample pwC = {schemePts 6, schemePts 7} := by
    ext x; simp only [mem_filterMem_iff, pwC, Set.mem_insert_iff, Set.mem_singleton_iff,
      Finset.mem_insert, Finset.mem_singleton]
    exact ⟨And.right, fun h ↦ ⟨h.elim (· ▸ hmem 6) (· ▸ hmem 7), h⟩⟩
  have hiC : filterMem sample (pwC ∩ daC) = {schemePts 6, schemePts 7} := by
    ext x; simp only [mem_filterMem_iff, Set.mem_inter_iff, pwC, Set.mem_insert_iff,
      Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨_, h⟩ ↦ h.1, fun h ↦ h.elim
      (fun h6 ↦ ⟨h6 ▸ hmem 6, Or.inl h6, h6 ▸ h6C⟩)
      (fun h7 ↦ ⟨h7 ▸ hmem 7, Or.inr h7, h7 ▸ h7C⟩)⟩
  have hne : ∀ {i j : Fin 8}, i ≠ j → schemePts i ≠ schemePts j := fun hij h ↦
    hij (schemePts_injective h)
  have hcardB : ({schemePts 2, schemePts 3, schemePts 4, schemePts 5} : Finset (ℝ × ℝ)).card =
      4 := by
    rw [Finset.card_insert_of_notMem (by simp [hne (by decide : (2 : Fin 8) ≠ 3),
        hne (by decide : (2 : Fin 8) ≠ 4), hne (by decide : (2 : Fin 8) ≠ 5)]),
      Finset.card_insert_of_notMem (by simp [hne (by decide : (3 : Fin 8) ≠ 4),
        hne (by decide : (3 : Fin 8) ≠ 5)]),
      Finset.card_insert_of_notMem (by simp [hne (by decide : (4 : Fin 8) ≠ 5)]),
      Finset.card_singleton]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [qualityCriterion_def, hpA, hiA, Finset.card_pair (hne (by decide)), Finset.card_singleton]
    norm_num
  · rw [qualityCriterion_def, hpB, hiB, hcardB, Finset.card_pair (hne (by decide))]; norm_num
  · rw [qualityCriterion_def, hpC, hiC, Finset.card_pair (hne (by decide))]; norm_num
  · simp [pwD]
  · simp [qualityCriterion_def, pwD]

end SchematicExample

/-! ### 4. Confidence Intervals on Quality Estimators (Clopper--Pearson, Rule of Three, Wald) -/

section ConfidenceBounds

/-- Equal-tailed two-sided Clopper--Pearson confidence interval `(L, U)` at total error level
`α` for `k` accurately mapped points out of `n` sampled points in a set `A`. -/
noncomputable def qualityClopperPearsonInterval (k n : ℕ) (α : ℝ) : ℝ × ℝ :=
  (Statistics.clopperPearsonLower k n (α / 2), Statistics.clopperPearsonUpper k n (α / 2))

theorem qualityClopperPearsonInterval_def (k n : ℕ) (α : ℝ) :
    qualityClopperPearsonInterval k n α =
      (Statistics.clopperPearsonLower k n (α / 2), Statistics.clopperPearsonUpper k n (α / 2)) :=
  rfl

/-- Endpoint ordering `L ≤ U` for the two-sided Clopper--Pearson confidence interval. -/
theorem qualityClopperPearsonInterval_le (k n : ℕ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    (qualityClopperPearsonInterval k n α).1 ≤ (qualityClopperPearsonInterval k n α).2 := by
  have hhalf : α / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hα.1], by linarith [hα.2]⟩
  exact Statistics.clopperPearsonLower_le_upper k n hhalf hhalf (by linarith [hα.2])

/-- Both endpoints of `qualityClopperPearsonInterval` lie in `[0, 1]`. -/
theorem qualityClopperPearsonInterval_mem_Icc (k n : ℕ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    (qualityClopperPearsonInterval k n α).1 ∈ Set.Icc (0 : ℝ) 1 ∧
      (qualityClopperPearsonInterval k n α).2 ∈ Set.Icc (0 : ℝ) 1 := by
  have hhalf : α / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hα.1], by linarith [hα.2]⟩
  exact ⟨Statistics.clopperPearsonLower_mem_Icc k n hhalf,
    Statistics.clopperPearsonUpper_mem_Icc k n hhalf⟩

/-- Exact two-sided binomial coverage `1 - α ≤ Bin(n, p).real {k | p ∈ [L, U]}` for the
Clopper--Pearson quality interval. -/
theorem qualityClopperPearsonInterval_coverage (n : ℕ) (p : unitInterval) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    1 - α ≤ Bin(n, p).real
      {k : ℕ | (p : ℝ) ∈ Set.Icc (qualityClopperPearsonInterval k n α).1
        (qualityClopperPearsonInterval k n α).2} :=
  Statistics.clopperPearsonInterval_coverage n p hα

/-- Specialization of `qualityClopperPearsonInterval_coverage` to 95% confidence (`α = 1 / 20`). -/
theorem qualityClopperPearsonInterval_coverage_95 (n : ℕ) (p : unitInterval) :
    19 / 20 ≤ Bin(n, p).real
      {k : ℕ | (p : ℝ) ∈ Set.Icc (qualityClopperPearsonInterval k n (1 / 20)).1
        (qualityClopperPearsonInterval k n (1 / 20)).2} := by
  have h := qualityClopperPearsonInterval_coverage n p (by norm_num : (1 / 20 : ℝ) ∈ Set.Ioo 0 1)
  linarith

/-- Closed-form endpoints of `qualityClopperPearsonInterval` when all `n > 0` sampled points are
accurately mapped (`k = n`) or when all fail (`k = 0`). -/
theorem qualityClopperPearsonInterval_boundary {n : ℕ} (hn : 0 < n) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    qualityClopperPearsonInterval n n α = ((α / 2) ^ ((n : ℝ)⁻¹), 1) ∧
      qualityClopperPearsonInterval 0 n α = (0, 1 - (α / 2) ^ ((n : ℝ)⁻¹)) := by
  have hhalf : α / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hα.1], by linarith [hα.2]⟩
  rw [qualityClopperPearsonInterval_def, qualityClopperPearsonInterval_def,
    Statistics.clopperPearsonLower_self hn hhalf, Statistics.clopperPearsonUpper_self,
    Statistics.clopperPearsonLower_zero, Statistics.clopperPearsonUpper_zero hn hhalf]
  exact ⟨rfl, rfl⟩

/-- **Hanley & Lippman-Hand (1983) zero-failure rule of three**: when `n ≥ 1` sampled points
in a set incur zero classification failures (`0` out of `n` errors, equivalently `n` out of `n`
successes), the exact one-sided 95% Clopper--Pearson upper bound on the error probability `1 - p`
equals `1 - (1 / 20 : ℝ) ^ (n : ℝ)⁻¹`, coincides with `1 - clopperPearsonLower n n (1 / 20)`, and
strictly satisfies `0 < Statistics.clopperPearsonUpper 0 n (1 / 20) < 3 / (n : ℝ)`. -/
theorem hanley_rule_of_three {n : ℕ} (hn : 0 < n) :
    Statistics.clopperPearsonUpper 0 n (1 / 20) = 1 - (1 / 20 : ℝ) ^ ((n : ℝ)⁻¹) ∧
      Statistics.clopperPearsonUpper 0 n (1 / 20) =
        1 - Statistics.clopperPearsonLower n n (1 / 20) ∧
      0 < Statistics.clopperPearsonUpper 0 n (1 / 20) ∧
      Statistics.clopperPearsonUpper 0 n (1 / 20) < 3 / (n : ℝ) := by
  have hα : (1 / 20 : ℝ) ∈ Set.Ioo 0 1 := by norm_num
  have h0 := Statistics.clopperPearsonUpper_zero hn hα
  have hn_self := Statistics.clopperPearsonLower_self hn hα
  have hpos : 0 < Statistics.clopperPearsonUpper 0 n (1 / 20) :=
    (Statistics.clopperPearsonUpper_mem_Ioo hn hα).1
  have hlt : Statistics.clopperPearsonUpper 0 n (1 / 20) < 3 / (n : ℝ) := by
    rw [h0]; have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    by_cases hn3 : n ≤ 3
    · have h13 : (1 : ℝ) ≤ 3 / (n : ℝ) := by rw [one_le_div hnR]; exact_mod_cast hn3
      linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 20) (n : ℝ)⁻¹]
    · have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast (by omega : 4 ≤ n)
      have hsub_pos : 0 < 1 - 3 / (n : ℝ) := by rw [sub_pos, div_lt_one hnR]; linarith
      have hexp3_gt : (20 : ℝ) < Real.exp 3 := by
        have hpow : (2.7182818283 : ℝ) ^ 3 < (Real.exp 1) ^ 3 :=
          pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num)
        rw [← Real.exp_nat_mul] at hpow; norm_num at hpow; linarith
      have hexp_neg3 : Real.exp (-3) < 1 / 20 := by
        rw [Real.exp_neg, inv_eq_one_div, div_lt_div_iff₀ (Real.exp_pos 3) (by norm_num)]; linarith
      have hpow_le : (1 - 3 / (n : ℝ)) ^ n ≤ Real.exp (-3) := by
        have hstep : 1 - 3 / (n : ℝ) ≤ Real.exp (-3 / (n : ℝ)) := by
          linarith [Real.add_one_le_exp (-3 / (n : ℝ)),
            show -3 / (n : ℝ) + 1 = 1 - 3 / (n : ℝ) by ring]
        calc (1 - 3 / (n : ℝ)) ^ n ≤ (Real.exp (-3 / (n : ℝ))) ^ n :=
              pow_le_pow_left₀ hsub_pos.le hstep n
          _ = Real.exp ((n : ℝ) * (-3 / (n : ℝ))) := by rw [← Real.exp_nat_mul]
          _ = Real.exp (-3) := by congr 1; field_simp [hnR.ne']
      have hrpow_lt := Real.rpow_lt_rpow (pow_nonneg hsub_pos.le n)
        (lt_of_le_of_lt hpow_le hexp_neg3) (inv_pos.mpr hnR)
      have hcancel : ((1 - 3 / (n : ℝ)) ^ (n : ℕ)) ^ ((n : ℝ)⁻¹) = 1 - 3 / (n : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hsub_pos.le, mul_inv_cancel₀ hnR.ne',
          Real.rpow_one]
      rw [hcancel] at hrpow_lt; linarith
  exact ⟨h0, by rw [h0, hn_self], hpos, hlt⟩

/-- Asymptotic normal-approximation (Wald) confidence interval half-width
`z * √(q * (1 - q) / n)` for an empirical quality proportion `q` on `n` trials. -/
noncomputable def waldHalfWidth (z q : ℝ) (n : ℕ) : ℝ :=
  z * Real.sqrt (q * (1 - q) / (n : ℝ))

theorem waldHalfWidth_def (z q : ℝ) (n : ℕ) :
    waldHalfWidth z q n = z * Real.sqrt (q * (1 - q) / (n : ℝ)) := rfl

/-- Nonnegativity of `waldHalfWidth z q n` whenever `0 ≤ z`. -/
theorem waldHalfWidth_nonneg {z : ℝ} (hz : 0 ≤ z) (q : ℝ) (n : ℕ) :
    0 ≤ waldHalfWidth z q n :=
  mul_nonneg hz (Real.sqrt_nonneg _)

/-- Sharp worst-case upper bound `waldHalfWidth z q n ≤ z / (2 * √n)` for any `q ∈ [0, 1]`,
`0 ≤ z`, and `0 < n`. -/
theorem waldHalfWidth_le_worst_case {z q : ℝ} (hz : 0 ≤ z) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    {n : ℕ} (hn : 0 < n) : waldHalfWidth z q n ≤ z / (2 * Real.sqrt (n : ℝ)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hq0 : 0 ≤ q := hq.1
  have hq1 : q ≤ 1 := hq.2
  have hq14 : q * (1 - q) ≤ 1 / 4 := by nlinarith [sq_nonneg (q - 1 / 2)]
  have hrad : q * (1 - q) / (n : ℝ) ≤ (1 / (2 * Real.sqrt (n : ℝ))) ^ 2 := by
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hnR.le]
    calc q * (1 - q) / (n : ℝ) ≤ (1 / 4) / (n : ℝ) := div_le_div_of_nonneg_right hq14 hnR.le
      _ = 1 / (2 ^ 2 * (n : ℝ)) := by ring
  have hsqrt_le : Real.sqrt (q * (1 - q) / (n : ℝ)) ≤ 1 / (2 * Real.sqrt (n : ℝ)) :=
    Real.sqrt_le_iff.mpr ⟨by positivity, hrad⟩
  calc waldHalfWidth z q n = z * Real.sqrt (q * (1 - q) / (n : ℝ)) := rfl
    _ ≤ z * (1 / (2 * Real.sqrt (n : ℝ))) := mul_le_mul_of_nonneg_left hsqrt_le hz
    _ = z / (2 * Real.sqrt (n : ℝ)) := by ring

/-- Worst-case 95% Wald half-width at the Mars GRATIS sample size `n = 10^5` (`z = 1.96`) is
strictly less than `0.32%` (`32 / 10000`). -/
theorem waldHalfWidth_mars_sample_lt {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    waldHalfWidth (196 / 100) q 100000 < 32 / 10000 := by
  have hle := waldHalfWidth_le_worst_case (z := 196 / 100) (by norm_num) hq (n := 100000)
    (by norm_num)
  have hsqrt : (316 : ℝ) < Real.sqrt 100000 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hbound : (196 / 100 : ℝ) / (2 * Real.sqrt 100000) < 32 / 10000 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  exact lt_of_le_of_lt hle hbound

end ConfidenceBounds

/-! ### 5. Post-Capture Orbit Regularity Index `S` and Regularity Coefficient `ΔS%` -/

section OrbitRegularity

/-- Mean value of an orbital observable `obs : Fin (n + 1) → ℝ` across `n + 1` post-capture
legs. -/
noncomputable def orbitMean {n : ℕ} (obs : Fin (n + 1) → ℝ) : ℝ :=
  (∑ j, obs j) / ((n + 1 : ℕ) : ℝ)

theorem orbitMean_def {n : ℕ} (obs : Fin (n + 1) → ℝ) :
    orbitMean obs = (∑ j, obs j) / ((n + 1 : ℕ) : ℝ) := rfl

/-- Post-capture orbit regularity index `S = max_j obs j - min_j obs j` measuring spread across
post-capture revolution observables. -/
noncomputable def regularityIndex {n : ℕ} (obs : Fin (n + 1) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty obs - Finset.univ.inf' Finset.univ_nonempty obs

theorem regularityIndex_def {n : ℕ} (obs : Fin (n + 1) → ℝ) :
    regularityIndex obs =
      Finset.univ.sup' Finset.univ_nonempty obs - Finset.univ.inf' Finset.univ_nonempty obs := rfl

/-- Post-capture orbit regularity coefficient `ΔS% = 100 * (S / orbitMean obs)`. -/
noncomputable def regularityCoeffPct {n : ℕ} (obs : Fin (n + 1) → ℝ) : ℝ :=
  100 * (regularityIndex obs / orbitMean obs)

theorem regularityCoeffPct_def {n : ℕ} (obs : Fin (n + 1) → ℝ) :
    regularityCoeffPct obs = 100 * (regularityIndex obs / orbitMean obs) := rfl

/-- Nonnegativity of `regularityIndex obs`. -/
theorem regularityIndex_nonneg {n : ℕ} (obs : Fin (n + 1) → ℝ) : 0 ≤ regularityIndex obs := by
  rw [regularityIndex_def, sub_nonneg]
  exact (Finset.inf'_le obs (Finset.mem_univ 0)).trans (Finset.le_sup' obs (Finset.mem_univ 0))

/-- Ideal regular post-capture characterization: `regularityIndex obs = 0` if and only if all
post-capture revolution observables are equal. -/
theorem regularityIndex_eq_zero_iff {n : ℕ} (obs : Fin (n + 1) → ℝ) :
    regularityIndex obs = 0 ↔ ∀ i j : Fin (n + 1), obs i = obs j := by
  rw [regularityIndex_def, sub_eq_zero]
  constructor
  · intro heq i j
    linarith [Finset.inf'_le obs (Finset.mem_univ i), Finset.le_sup' obs (Finset.mem_univ i),
      Finset.inf'_le obs (Finset.mem_univ j), Finset.le_sup' obs (Finset.mem_univ j)]
  · intro hall
    have hsup : Finset.univ.sup' Finset.univ_nonempty obs = obs 0 :=
      le_antisymm (Finset.sup'_le _ _ fun j _ ↦ (hall j 0).le)
        (Finset.le_sup' obs (Finset.mem_univ 0))
    have hinf : Finset.univ.inf' Finset.univ_nonempty obs = obs 0 :=
      le_antisymm (Finset.inf'_le obs (Finset.mem_univ 0))
        (Finset.le_inf' _ _ fun j _ ↦ (hall j 0).ge)
    rw [hsup, hinf]

/-- Positive homogeneity of `orbitMean`: scaling observables by `c` scales `orbitMean` by `c`. -/
theorem orbitMean_const_mul {n : ℕ} (c : ℝ) (obs : Fin (n + 1) → ℝ) :
    orbitMean (fun j ↦ c * obs j) = c * orbitMean obs := by
  rw [orbitMean_def, orbitMean_def, ← Finset.mul_sum, mul_div_assoc']

/-- Positive homogeneity of `regularityIndex`: scaling observables by `c ≥ 0` scales
`regularityIndex` by `c`. -/
theorem regularityIndex_const_mul {n : ℕ} {c : ℝ} (hc : 0 ≤ c) (obs : Fin (n + 1) → ℝ) :
    regularityIndex (fun j ↦ c * obs j) = c * regularityIndex obs := by
  obtain ⟨jmax, _, hjmax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty obs
  obtain ⟨jmin, _, hjmin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty obs
  have hsup : Finset.univ.sup' Finset.univ_nonempty (fun j ↦ c * obs j) = c * obs jmax := by
    refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_)
      (Finset.le_sup' (fun j ↦ c * obs j) (Finset.mem_univ jmax))
    exact mul_le_mul_of_nonneg_left (hjmax ▸ Finset.le_sup' obs (Finset.mem_univ j)) hc
  have hinf : Finset.univ.inf' Finset.univ_nonempty (fun j ↦ c * obs j) = c * obs jmin := by
    refine le_antisymm (Finset.inf'_le (fun j ↦ c * obs j) (Finset.mem_univ jmin))
      (Finset.le_inf' _ _ fun j _ ↦ ?_)
    exact mul_le_mul_of_nonneg_left (hjmin ▸ Finset.inf'_le obs (Finset.mem_univ j)) hc
  rw [regularityIndex_def, regularityIndex_def, hsup, hinf, ← hjmax, ← hjmin, mul_sub]

/-- Scale invariance of `regularityCoeffPct` under any strictly positive unit rescaling `c > 0`
(such as nondimensionalization by `NondimUnits.lu`). -/
theorem regularityCoeffPct_const_mul {n : ℕ} {c : ℝ} (hc : 0 < c) (obs : Fin (n + 1) → ℝ) :
    regularityCoeffPct (fun j ↦ c * obs j) = regularityCoeffPct obs := by
  rw [regularityCoeffPct_def, regularityCoeffPct_def, regularityIndex_const_mul hc.le,
    orbitMean_const_mul, mul_div_mul_left _ _ hc.ne']

/-- Invariance of `regularityCoeffPct` under rescaling by `1 / U.lu` for any `U : NondimUnits`. -/
theorem regularityCoeffPct_nondim {n : ℕ} (U : NondimUnits) (obs : Fin (n + 1) → ℝ) :
    regularityCoeffPct (fun j ↦ (1 / U.lu) * obs j) = regularityCoeffPct obs :=
  regularityCoeffPct_const_mul (one_div_pos.mpr U.lu_pos) obs

end OrbitRegularity

/-! ### 6. Concrete Non-Vacuity & Intended-Domain Instantiation on Mars -/

section MarsInstantiation

/-- Concrete three-point Mars benchmark sample in `marsPeriapsisCrown`: a capture orbit
`(15000, 0)`, a Phobos moon-crash orbit `(9376, 0)`, and a low-periapsis orbit `(3500, 0)` that
impacts Mars in the point-wise hierarchy while triggering split-budget inconsistency in DA. -/
noncomputable def marsBenchmarkSample : Finset (ℝ × ℝ) :=
  insert (15000, 0) (insert (9376, 0) (insert (3500, 0) ∅))

theorem marsBenchmarkSample_def :
    marsBenchmarkSample = insert (15000, 0) (insert (9376, 0) (insert (3500, 0) ∅)) := rfl

private lemma mem_marsPeriapsisCrown_of_rp {r : ℝ} (hr1 : 3496 ≤ r) (hr2 : r ≤ 16980) :
    (r, (0 : ℝ)) ∈ marsPeriapsisCrown := by
  rw [marsPeriapsisCrown_def, mem_periapsisSearchSpace_iff, marsRadiusKm_def]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩⟩

private lemma norm_planar3 {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    ‖(WithLp.equiv 2 (Fin 3 → ℝ)).symm ![r * Real.cos θ, r * Real.sin θ, 0]‖ = r := by
  have hsq : ‖(WithLp.equiv 2 (Fin 3 → ℝ)).symm ![r * Real.cos θ, r * Real.sin θ, 0]‖ ^ 2 =
      r ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    simp only [Fin.isValue, Real.norm_eq_abs, sq_abs]; dsimp
    calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 + 0 ^ 2
        = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  exact (sq_eq_sq₀ (norm_nonneg _) hr).mp hsq

private lemma norm_xvec {a : ℝ} (ha : 0 ≤ a) :
    ‖(WithLp.equiv 2 (Fin 3 → ℝ)).symm ![a, 0, 0]‖ = a := by
  simpa using norm_planar3 ha 0

private lemma marsCrown_not_impactsMoon {r : Space3D} {t : ℝ}
    (hfar : ‖r‖ = 15000 ∨ ‖r‖ = 600000) : ¬ impactsMoon marsTargetEnv t r := by
  rw [impactsMoon_iff]; rintro ⟨m, _, hm⟩
  have htri := abs_norm_sub_norm_le r (marsTargetEnv.moonPos m t)
  cases m
  · have hmoon : ‖marsTargetEnv.moonPos false t‖ = 9376 := norm_planar3 (by norm_num) _
    have hrad : marsTargetEnv.moonRadius false = 11267 / 1000 := rfl
    rcases hfar with hr | hr <;> linarith [abs_le.mp (htri.trans hm)]
  · have hmoon : ‖marsTargetEnv.moonPos true t‖ = 23463 := norm_planar3 (by norm_num) _
    have hrad : marsTargetEnv.moonRadius true = 62 / 10 := rfl
    rcases hfar with hr | hr <;> linarith [abs_le.mp (htri.trans hm)]

private lemma norm_marsCrownTraj_pos {r : ℝ} (hr : 3550 < r) {i : ℤ} (hi : 0 < i)
    {t : ℝ} (ht : t ∈ marsCrownWindow i (r, 0)) : ‖(marsCrownTraj (r, 0) t).1‖ = r := by
  rw [marsCrownWindow_def] at ht; simp only [hi, ↓reduceIte] at ht
  have h0 : (0 : ℝ) ≤ ((i - 1 : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ i - 1)
  rw [marsCrownTraj_def]; simp only [not_lt.mpr (h0.trans ht.1), ↓reduceIte, not_le.mpr hr]
  exact norm_xvec (by linarith)

private lemma mem_pw_capture6_15000 :
    (15000, 0) ∈ marsTrajectoryPointwiseHierarchy.captureSet 6 := by
  have hc15 := mem_marsPeriapsisCrown_of_rp (by norm_num : (3496 : ℝ) ≤ 15000) (by norm_num)
  rw [PointwiseHierarchy.mem_captureSet_iff, marsTrajectoryPointwiseHierarchy_def,
    trajectoryPointwiseHierarchy_def, mkPointwiseHierarchy_mem_W_iff]
  refine ⟨⟨hc15, fun j hj1 _ ↦ ?_⟩, ?_⟩
  · have hstep : stepIndex (↑(6 : ℕ)) j = (j : ℤ) := by
      rw [stepIndex_def, intSign_of_pos (by decide), one_mul]
    rw [hstep]
    have hnorm : ∀ t ∈ marsCrownWindow (j : ℤ) (15000, 0),
        ‖(marsCrownTraj (15000, 0) t).1‖ = 15000 := fun t ht ↦
      norm_marsCrownTraj_pos (by norm_num) (by omega) ht
    have hnoK : ¬ ∃ t ∈ marsCrownWindow (j : ℤ) (15000, 0),
        impactsTarget marsTargetEnv (marsCrownTraj (15000, 0) t).1 := fun ⟨t, ht, h⟩ ↦ by
      rw [impactsTarget_iff, hnorm t ht, marsTargetEnv_rTarget, marsRadiusKm_def] at h
      norm_num at h
    have hnoM : ¬ ∃ t ∈ marsCrownWindow (j : ℤ) (15000, 0),
        impactsMoon marsTargetEnv t (marsCrownTraj (15000, 0) t).1 := fun ⟨t, ht, h⟩ ↦
      marsCrown_not_impactsMoon (Or.inl (hnorm t ht)) h
    have hnoX : ¬ ∃ t ∈ marsCrownWindow (j : ℤ) (15000, 0),
        escapesTarget marsTargetEnv (marsCrownTraj (15000, 0) t).1
          (marsCrownTraj (15000, 0) t).2 := fun ⟨t, ht, h⟩ ↦ by
      rw [escapesTarget_iff, hnorm t ht, marsTargetEnv_rSOI] at h; norm_num at h
    rw [trajectoryStepOutcome_def]; simp only [hnoK, hnoM, hnoX, ↓reduceIte]
  · have hbr := mkPointwiseHierarchy_branch_of_ne_zero marsPeriapsisCrown
      (trajectoryStepOutcome marsTargetEnv marsCrownTraj marsCrownWindow (fun _ _ ↦ True))
      (by decide : (-1 : ℤ) ≠ 0) .escaped
    rw [PointwiseHierarchy.branch_escaped, prevStep_of_neg (by decide),
      show (-1 : ℤ) + 1 = 0 by ring, mkPointwiseHierarchy_W_zero] at hbr
    rw [hbr]; refine ⟨hc15, ?_⟩
    have hstate : ∀ t ∈ marsCrownWindow (-1) (15000, 0), marsCrownTraj (15000, 0) t =
        ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![600000, 0, 0],
          (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, 1, 0]) := fun t ht ↦ by
      rw [marsCrownWindow_def] at ht; simp only [show ¬ (0 : ℤ) < -1 by omega, ↓reduceIte] at ht
      have h0 : ((-1 + 1 : ℤ) : ℝ) = 0 := by norm_num
      rw [h0] at ht; rw [marsCrownTraj_def]; simp [ht.2, show (12000 : ℝ) < 15000 by norm_num]
    have hn600 : ‖(WithLp.equiv 2 (Fin 3 → ℝ)).symm ![600000, 0, 0]‖ = 600000 :=
      norm_xvec (by norm_num)
    have hn01 : ‖(WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, 1, 0]‖ = 1 := by
      simpa [Real.cos_pi_div_two, Real.sin_pi_div_two] using norm_planar3 zero_le_one (Real.pi / 2)
    have hnK : ¬ ∃ t ∈ marsCrownWindow (-1) (15000, 0),
        impactsTarget marsTargetEnv (marsCrownTraj (15000, 0) t).1 := fun ⟨t, ht, hK⟩ ↦ by
      rw [impactsTarget_iff, hstate t ht, hn600, marsTargetEnv_rTarget, marsRadiusKm_def] at hK
      norm_num at hK
    have hnM : ¬ ∃ t ∈ marsCrownWindow (-1) (15000, 0),
        impactsMoon marsTargetEnv t (marsCrownTraj (15000, 0) t).1 := fun ⟨t, ht, hM⟩ ↦ by
      rw [hstate t ht] at hM; exact marsCrown_not_impactsMoon (Or.inr hn600) hM
    have hX : ∃ t ∈ marsCrownWindow (-1) (15000, 0), escapesTarget marsTargetEnv
        (marsCrownTraj (15000, 0) t).1 (marsCrownTraj (15000, 0) t).2 := by
      refine ⟨-1, by rw [marsCrownWindow_def]; simp, ?_⟩
      rw [hstate (-1) (by rw [marsCrownWindow_def]; simp), escapesTarget_iff, hn600, hn01,
        marsTargetEnv_rSOI, marsTargetEnv_muTarget, marsGravParamKm3S2_def]
      constructor <;> norm_num
    rw [trajectoryStepOutcome_def]; simp only [hnK, hnM, hX, ↓reduceIte]

private lemma mem_pw_M1_9376 : (9376, 0) ∈ marsTrajectoryPointwiseHierarchy.M 1 := by
  have hc9376 := mem_marsPeriapsisCrown_of_rp (by norm_num : (3496 : ℝ) ≤ 9376) (by norm_num)
  rw [marsTrajectoryPointwiseHierarchy_def, trajectoryPointwiseHierarchy_def]
  have hbr := mkPointwiseHierarchy_branch_of_ne_zero marsPeriapsisCrown
    (trajectoryStepOutcome marsTargetEnv marsCrownTraj marsCrownWindow (fun _ _ ↦ True))
    (by decide : (1 : ℤ) ≠ 0) .moonCrash
  rw [PointwiseHierarchy.branch_moonCrash, prevStep_of_pos one_pos, sub_self,
    mkPointwiseHierarchy_W_zero] at hbr
  rw [hbr]; refine ⟨hc9376, ?_⟩
  have hnK : ¬ ∃ t ∈ marsCrownWindow 1 (9376, 0),
      impactsTarget marsTargetEnv (marsCrownTraj (9376, 0) t).1 := fun ⟨t, ht, hK⟩ ↦ by
    rw [impactsTarget_iff, norm_marsCrownTraj_pos (by norm_num) one_pos ht, marsTargetEnv_rTarget,
      marsRadiusKm_def] at hK; norm_num at hK
  have hM : ∃ t ∈ marsCrownWindow 1 (9376, 0),
      impactsMoon marsTargetEnv t (marsCrownTraj (9376, 0) t).1 := by
    refine ⟨0, by rw [marsCrownWindow_def]; simp, ?_⟩
    rw [marsCrownTraj_def]; simp only [lt_irrefl, ↓reduceIte,
      show ¬ (9376 : ℝ) ≤ 3550 by norm_num, impactsMoon_iff]
    refine ⟨false, by rw [marsTargetEnv_moons]; simp, ?_⟩
    have hpos : marsTargetEnv.moonPos false 0 =
        (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![9376, 0, 0] := by
      change (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![9376 * Real.cos _, 9376 * Real.sin _, 0] = _; simp
    have hrad : marsTargetEnv.moonRadius false = 11267 / 1000 := rfl
    rw [← hpos, sub_self, norm_zero, hrad]; norm_num
  rw [trajectoryStepOutcome_def]; simp only [hnK, hM, ↓reduceIte]
private lemma mem_pw_K1_3500 : (3500, 0) ∈ marsTrajectoryPointwiseHierarchy.K 1 := by
  have hc3500 := mem_marsPeriapsisCrown_of_rp (by norm_num : (3496 : ℝ) ≤ 3500) (by norm_num)
  rw [marsTrajectoryPointwiseHierarchy_def, trajectoryPointwiseHierarchy_def]
  have hbr := mkPointwiseHierarchy_branch_of_ne_zero marsPeriapsisCrown
    (trajectoryStepOutcome marsTargetEnv marsCrownTraj marsCrownWindow (fun _ _ ↦ True))
    (by decide : (1 : ℤ) ≠ 0) .targetCrash
  rw [PointwiseHierarchy.branch_targetCrash, prevStep_of_pos one_pos, sub_self,
    mkPointwiseHierarchy_W_zero] at hbr
  rw [hbr]; refine ⟨hc3500, ?_⟩
  have hK : ∃ t ∈ marsCrownWindow 1 (3500, 0),
      impactsTarget marsTargetEnv (marsCrownTraj (3500, 0) t).1 := by
    refine ⟨0, by rw [marsCrownWindow_def]; simp, ?_⟩
    rw [marsCrownTraj_def]; simp only [lt_irrefl, ↓reduceIte, show (3500 : ℝ) ≤ 3550 by norm_num,
      impactsTarget_iff, norm_xvec (by norm_num : (0 : ℝ) ≤ 3300), marsTargetEnv_rTarget,
      marsRadiusKm_def]; norm_num
  rw [trajectoryStepOutcome_def]; simp only [hK, ↓reduceIte]
private lemma marsCrown_I (i : ℤ) (p : ℝ × ℝ) :
    marsCrownStepClassifier.isInconsistent i p = (p.1 < marsRadiusKm + 200 ∧ i.natAbs = 1) := rfl
private lemma marsCrown_K (i : ℤ) (p : ℝ × ℝ) :
    marsCrownStepClassifier.isTargetCrash i p = (p.1 ≤ marsRadiusKm) := rfl
private lemma marsCrown_M (i : ℤ) (p : ℝ × ℝ) :
    marsCrownStepClassifier.isMoonCrash i p = (|p.1 - 9376| ≤ 12 ∧ i.natAbs = 1) := rfl
private lemma marsCrown_X (i : ℤ) (p : ℝ × ℝ) :
    marsCrownStepClassifier.isEscaped i p = (i = -1 ∧ 12000 < p.1) := rfl
private lemma mem_da_capture6_15000 : (15000, 0) ∈ marsAlgoDAHierarchy.captureSet 6 := by
  have hc15 := mem_marsPeriapsisCrown_of_rp (by norm_num : (3496 : ℝ) ≤ 15000) (by norm_num)
  rw [marsAlgoDAHierarchy_def, DAHierarchy.mem_captureSet_iff]
  have hW_nat : ∀ k : ℕ, (15000, 0) ∈ (runClassificationAlgo marsPeriapsisCrown
      marsCrownStepClassifier).W (k : ℤ) := fun k ↦ by
    induction k with
    | zero => simp [hc15]
    | succ k ih =>
      rw [runClassificationAlgo_W_eq _ _ (by omega : ((k + 1 : ℕ) : ℤ) ≠ 0),
        prevStep_of_pos (by omega), show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega,
        runClassificationAlgo_I_eq _ _ (by omega), runClassificationAlgo_K_eq _ _ (by omega),
        runClassificationAlgo_M_eq _ _ (by omega), runClassificationAlgo_X_eq _ _ (by omega)]
      simp only [Set.mem_sdiff, Set.mem_union, Set.mem_ofPred_eq, marsCrown_I, marsCrown_K,
        marsCrown_M, marsCrown_X, marsRadiusKm_def]
      refine ⟨ih, fun h ↦ ?_⟩
      rcases h with (((⟨_, hI⟩ | ⟨_, hK⟩) | ⟨_, hM⟩) | ⟨_, hX⟩) <;>
        [norm_num at hI; norm_num at hK; norm_num [abs_of_nonneg] at hM; omega]
  refine ⟨hW_nat 6, ?_⟩
  rw [runClassificationAlgo_X_eq _ _ (by decide : (-1 : ℤ) ≠ 0),
    runClassificationAlgo_I_eq _ _ (by decide : (-1 : ℤ) ≠ 0),
    runClassificationAlgo_K_eq _ _ (by decide : (-1 : ℤ) ≠ 0),
    runClassificationAlgo_M_eq _ _ (by decide : (-1 : ℤ) ≠ 0),
    prevStep_of_neg (by decide), neg_add_cancel, runClassificationAlgo_W_zero]
  simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_union, marsCrown_I, marsCrown_K,
    marsCrown_M, marsCrown_X, marsRadiusKm_def]
  refine ⟨⟨hc15, fun h ↦ ?_⟩, by norm_num⟩
  rcases h with (⟨_, hI⟩ | ⟨_, hK⟩) | ⟨_, hM⟩ <;>
    [norm_num at hI; norm_num at hK; norm_num [abs_of_nonneg] at hM]
private lemma mem_da_M1_9376 : (9376, 0) ∈ marsAlgoDAHierarchy.M 1 := by
  have hc9376 := mem_marsPeriapsisCrown_of_rp (by norm_num : (3496 : ℝ) ≤ 9376) (by norm_num)
  rw [marsAlgoDAHierarchy_def, runClassificationAlgo_M_eq _ _ (by decide : (1 : ℤ) ≠ 0),
    runClassificationAlgo_I_eq _ _ (by decide : (1 : ℤ) ≠ 0),
    runClassificationAlgo_K_eq _ _ (by decide : (1 : ℤ) ≠ 0),
    runClassificationAlgo_I_eq _ _ (by decide : (1 : ℤ) ≠ 0),
    prevStep_of_pos one_pos, sub_self, runClassificationAlgo_W_zero]
  simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_union, marsCrown_I, marsCrown_K,
    marsCrown_M, marsRadiusKm_def]
  refine ⟨⟨hc9376, fun h ↦ ?_⟩, by norm_num⟩
  rcases h with ⟨_, hI⟩ | ⟨_, hK⟩ <;> [norm_num at hI; norm_num at hK]
private lemma mem_da_I1_3500 : (3500, 0) ∈ marsAlgoDAHierarchy.I 1 := by
  have hc3500 := mem_marsPeriapsisCrown_of_rp (by norm_num : (3496 : ℝ) ≤ 3500) (by norm_num)
  rw [marsAlgoDAHierarchy_def, runClassificationAlgo_I_eq _ _ (by decide : (1 : ℤ) ≠ 0),
    prevStep_of_pos one_pos, sub_self, runClassificationAlgo_W_zero, Set.mem_ofPred_eq,
    marsCrown_I, marsRadiusKm_def]
  exact ⟨hc3500, by norm_num⟩
private lemma mem_da_consistent_9376 : (9376, 0) ∈ marsAlgoDAHierarchy.consistentDomain 6 := by
  rw [marsAlgoDAHierarchy.consistentDomain_eq_union 6]
  refine Set.mem_union_right _ (Set.mem_iUnion₂.mpr ⟨1, by simp, Or.inr ?_⟩)
  rw [stepIndex_def, intSign_of_pos (by decide), one_mul]; exact mem_da_M1_9376
private lemma not_mem_da_consistent_3500 : (3500, 0) ∉ marsAlgoDAHierarchy.consistentDomain 6 := by
  rw [DAHierarchy.mem_consistentDomain_iff]; intro ⟨_, h⟩
  have h1 := h 1 le_rfl (by decide)
  rw [stepIndex_def, intSign_of_pos (by decide), one_mul] at h1; exact h1 mem_da_I1_3500
private lemma not_mem_pw_M1_3500 : (3500, 0) ∉ marsTrajectoryPointwiseHierarchy.M 1 := fun h ↦
  Set.disjoint_left.mp (marsTrajectoryPointwiseHierarchy.step_disjoint (i := 1) (by decide)
    (by decide : TrajectoryStepTag.targetCrash ≠ .moonCrash)) mem_pw_K1_3500 h

private lemma mem_mars_acc6 :
    (15000, 0) ∈ accuratelyMappedSet marsTrajectoryPointwiseHierarchy marsAlgoDAHierarchy 6 ∧
      (9376, 0) ∈ accuratelyMappedSet marsTrajectoryPointwiseHierarchy marsAlgoDAHierarchy 6 := by
  have hda := mem_da_capture6_15000; rw [DAHierarchy.captureSet_def] at hda
  refine ⟨Or.inl ⟨(marsTrajectoryPointwiseHierarchy.captureSet_subset_W 6) mem_pw_capture6_15000,
      hda.1⟩,
    Or.inr (Set.mem_iUnion₂.mpr ⟨1, by simp, Or.inr ?_⟩)⟩
  rw [stepIndex_def, intSign_of_pos (by decide), one_mul]; exact ⟨mem_pw_M1_9376, mem_da_M1_9376⟩

private lemma filterMem_mars_of_pair (S : Set (ℝ × ℝ))
    (h15 : ((15000 : ℝ), (0 : ℝ)) ∈ S) (h93 : ((9376 : ℝ), (0 : ℝ)) ∈ S)
    (h35 : ((3500 : ℝ), (0 : ℝ)) ∉ S) :
    filterMem marsBenchmarkSample S = insert (15000, 0) (insert (9376, 0) ∅) := by
  ext p; simp only [mem_filterMem_iff, marsBenchmarkSample_def, Finset.mem_insert,
    Finset.notMem_empty, or_false]
  exact ⟨fun ⟨hp, hs⟩ ↦ hp.elim Or.inl (fun h ↦ h.elim Or.inr (fun h' ↦ absurd (h' ▸ hs) h35)),
    fun hp ↦ hp.elim (fun h ↦ ⟨Or.inl h, h ▸ h15⟩) (fun h ↦ ⟨Or.inr (Or.inl h), h ▸ h93⟩)⟩

private lemma filterMem_mars_of_15000 (S : Set (ℝ × ℝ))
    (h15 : ((15000 : ℝ), (0 : ℝ)) ∈ S) (h93 : ((9376 : ℝ), (0 : ℝ)) ∉ S)
    (h35 : ((3500 : ℝ), (0 : ℝ)) ∉ S) :
    filterMem marsBenchmarkSample S = {(15000, 0)} := by
  ext p; simp only [mem_filterMem_iff, marsBenchmarkSample_def, Finset.mem_insert,
    Finset.notMem_empty, or_false, Finset.mem_singleton]
  exact ⟨fun ⟨hp, hs⟩ ↦ hp.elim id (fun h ↦ h.elim (fun h9 ↦ absurd (h9 ▸ hs) h93)
      (fun h3 ↦ absurd (h3 ▸ hs) h35)), fun hp ↦ ⟨Or.inl hp, hp ▸ h15⟩⟩

private lemma filterMem_mars_of_9376 (S : Set (ℝ × ℝ))
    (h15 : ((15000 : ℝ), (0 : ℝ)) ∉ S) (h93 : ((9376 : ℝ), (0 : ℝ)) ∈ S)
    (h35 : ((3500 : ℝ), (0 : ℝ)) ∉ S) :
    filterMem marsBenchmarkSample S = {(9376, 0)} := by
  ext p; simp only [mem_filterMem_iff, marsBenchmarkSample_def, Finset.mem_insert,
    Finset.notMem_empty, or_false, Finset.mem_singleton]
  exact ⟨fun ⟨hp, hs⟩ ↦ hp.elim (fun h1 ↦ absurd (h1 ▸ hs) h15)
      (fun h ↦ h.elim id (fun h3 ↦ absurd (h3 ▸ hs) h35)), fun hp ↦ ⟨Or.inr (Or.inl hp), hp ▸ h93⟩⟩

/-- Concrete Mars performance evaluation on `marsBenchmarkSample`,
`marsTrajectoryPointwiseHierarchy`, and `marsAlgoDAHierarchy`:
the three sample points lie in `marsPeriapsisCrown`, `sampleConsistency` at 6 periods equals
`2 / 3`, 6-revolution `.capture` quality equals `1`, step-1 `.moonCrash` quality equals `1`, and
6-period global sample quality equals `2 / 3` (`≤ 2 / 3`). -/
theorem marsBenchmark_performance :
    (marsBenchmarkSample : Set (ℝ × ℝ)) ⊆ marsPeriapsisCrown ∧
      marsBenchmarkSample.card = 3 ∧
      sampleConsistency marsBenchmarkSample marsAlgoDAHierarchy 6 = 2 / 3 ∧
      bridgeQuality marsBenchmarkSample marsTrajectoryPointwiseHierarchy
        marsAlgoDAHierarchy (.capture 6) = 1 ∧
      bridgeQuality marsBenchmarkSample marsTrajectoryPointwiseHierarchy
        marsAlgoDAHierarchy (.moonCrash 1) = 1 ∧
      globalSampleQuality marsBenchmarkSample marsTrajectoryPointwiseHierarchy
        marsAlgoDAHierarchy 6 = 2 / 3 := by
  have hc15 := mem_marsPeriapsisCrown_of_rp (by norm_num : (3496 : ℝ) ≤ 15000) (by norm_num)
  have hc9376 := mem_marsPeriapsisCrown_of_rp (by norm_num : (3496 : ℝ) ≤ 9376) (by norm_num)
  have hc3500 := mem_marsPeriapsisCrown_of_rp (by norm_num : (3496 : ℝ) ≤ 3500) (by norm_num)
  have hd_pos := marsTrajectoryPointwiseHierarchy.disjoint_captureSet_pos_branches
    (n := 6) (j := 1) le_rfl (by decide)
  have not_cap93 : (9376, 0) ∉ marsTrajectoryPointwiseHierarchy.captureSet 6 := fun h ↦
    Set.disjoint_left.mp hd_pos.2.2.1 h mem_pw_M1_9376
  have not_cap35 : (3500, 0) ∉ marsTrajectoryPointwiseHierarchy.captureSet 6 := fun h ↦
    Set.disjoint_left.mp hd_pos.2.1 h mem_pw_K1_3500
  have not_M15 : (15000, 0) ∉ marsTrajectoryPointwiseHierarchy.M 1 := fun h ↦
    Set.disjoint_left.mp hd_pos.2.2.1 mem_pw_capture6_15000 h
  have not_acc35 :
      (3500, 0) ∉ accuratelyMappedSet marsTrajectoryPointwiseHierarchy marsAlgoDAHierarchy 6 :=
    fun h ↦ not_mem_da_consistent_3500 (accuratelyMappedSet_subset_consistentDomain _ _ 6 h)
  have mem_cons15 : (15000, 0) ∈ marsAlgoDAHierarchy.consistentDomain 6 :=
    (marsAlgoDAHierarchy.captureSet_subset_consistentDomain 6 mem_da_capture6_15000).1
  have hsub : (marsBenchmarkSample : Set (ℝ × ℝ)) ⊆ marsPeriapsisCrown := fun p hp ↦ by
    simp only [Finset.mem_coe, marsBenchmarkSample_def, Finset.mem_insert,
      Finset.notMem_empty, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  have h15_93 : ((15000 : ℝ), (0 : ℝ)) ≠ (9376, 0) := by intro h; norm_num at h
  have h15_35 : ((15000 : ℝ), (0 : ℝ)) ≠ (3500, 0) := by intro h; norm_num at h
  have h93_35 : ((9376 : ℝ), (0 : ℝ)) ≠ (3500, 0) := by intro h; norm_num at h
  have hcard : marsBenchmarkSample.card = 3 := by
    rw [marsBenchmarkSample_def, Finset.card_insert_of_notMem (by simp [h15_93, h15_35]),
      Finset.card_insert_of_notMem (by simp [h93_35])]; simp
  have hω : filterMem marsBenchmarkSample marsPeriapsisCrown = marsBenchmarkSample := by
    ext p; simp only [mem_filterMem_iff, and_iff_left_iff_imp]; exact fun hp ↦ hsub hp
  have hcons := filterMem_mars_of_pair (marsAlgoDAHierarchy.consistentDomain 6)
    mem_cons15 mem_da_consistent_9376 not_mem_da_consistent_3500
  have hcap_pw := filterMem_mars_of_15000 (marsTrajectoryPointwiseHierarchy.captureSet 6)
    mem_pw_capture6_15000 not_cap93 not_cap35
  have hcap_int := filterMem_mars_of_15000
    (marsTrajectoryPointwiseHierarchy.captureSet 6 ∩ marsAlgoDAHierarchy.captureSet 6)
    ⟨mem_pw_capture6_15000, mem_da_capture6_15000⟩
    (fun h ↦ not_cap93 h.1) (fun h ↦ not_cap35 h.1)
  have hM1_pw := filterMem_mars_of_9376 (marsTrajectoryPointwiseHierarchy.M 1)
    not_M15 mem_pw_M1_9376 not_mem_pw_M1_3500
  have hM1_int := filterMem_mars_of_9376
    (marsTrajectoryPointwiseHierarchy.M 1 ∩ marsAlgoDAHierarchy.M 1)
    (fun h ↦ not_M15 h.1) ⟨mem_pw_M1_9376, mem_da_M1_9376⟩ (fun h ↦ not_mem_pw_M1_3500 h.1)
  have hacc := filterMem_mars_of_pair
    (marsPeriapsisCrown ∩
      accuratelyMappedSet marsTrajectoryPointwiseHierarchy marsAlgoDAHierarchy 6)
    ⟨hc15, mem_mars_acc6.1⟩ ⟨hc9376, mem_mars_acc6.2⟩ (fun h ↦ not_acc35 h.2)
  have hcard2 : (insert ((15000 : ℝ), (0 : ℝ)) (insert ((9376 : ℝ), (0 : ℝ)) ∅) :
      Finset (ℝ × ℝ)).card = 2 := by
    rw [Finset.card_insert_of_notMem (by simp [h15_93])]; simp
  refine ⟨hsub, hcard, ?_, ?_, ?_, ?_⟩
  · rw [sampleConsistency_def, hω, hcard, hcons, hcard2]; norm_num
  · rw [bridgeQuality_def, PointwiseHierarchy.bridgeSet_capture, DAHierarchy.bridgeSet_capture,
      qualityCriterion_def, hcap_pw, hcap_int, Finset.card_singleton]; norm_num
  · rw [bridgeQuality_def, PointwiseHierarchy.bridgeSet_moonCrash, DAHierarchy.bridgeSet_moonCrash,
      qualityCriterion_def, hM1_pw, hM1_int, Finset.card_singleton]; norm_num
  · rw [globalSampleQuality_def, qualityCriterion_def, hω, hcard, hacc, hcard2]; norm_num
end MarsInstantiation
end Dynamics.BallisticCapture
