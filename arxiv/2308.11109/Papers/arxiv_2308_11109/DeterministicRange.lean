module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maher Boudabra, Binghao Wu, "A note on a
   deterministic property to obtain the long run behavior of the range of a stochastic process",
   arXiv:2308.11109, https://arxiv.org/abs/2308.11109. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Filter.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.Monotone.Defs
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.Defs.Filter

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Data.Int.Interval
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Order.Real
import Mathlib.Topology.UniformSpace.Compact

/-!
# Deterministic Asymptotics for the Range and Running Supremum

This module formalizes the deterministic core of Boudabra and Wu's note on the long-run
behavior of the range and running supremum of a process. Given a locally bounded function
`f : ℝ → ℝ` (or `f : ℝ≥0 → ℝ`) and a positive, nondecreasing normalizing scale `ψ` diverging to
`+∞`, the scaled continuous-time range `contRange f t / ψ t` converges to `|ℓ|` whenever
`f t / ψ t → ℓ` (for every real `ℓ`, including `ℓ = 0`), and diverges to `+∞` whenever
`f t / ψ t → ±∞`. Under `ℓ ≥ 0`, the scaled running supremum `runningSup f t / ψ t` and the
range of the running supremum `contRange (runningSup f) t / ψ t` also converge to `ℓ`, and for
`ℓ > 0` the ratio `runningSup f t / f t` converges to `1`. We also formalize the counterexample
showing that the `ℓ > 0` hypothesis in the ratio `runningSup f t / f t → 1` cannot be relaxed
to `ℓ = 0` with `f > 0`, and derive the discrete nearest-neighbor walk range theorem by
piecewise-linear interpolation.

## Main declarations

* `Papers.«arxiv-2308.11109».contRange`, `Papers.«arxiv-2308.11109».runningSup`,
  `Papers.«arxiv-2308.11109».nnRange`, `Papers.«arxiv-2308.11109».nnRunningSup`:
  continuous-time range and running supremum on `ℝ` and `ℝ≥0`, together with symmetry,
  nonnegativity, monotonicity, and continuity APIs.
* `Papers.«arxiv-2308.11109».tendsto_contRange_div_of_tendsto`,
  `Papers.«arxiv-2308.11109».tendsto_contRange_div_zero_of_tendsto`,
  `Papers.«arxiv-2308.11109».tendsto_contRange_div_of_tendsto'`,
  `Papers.«arxiv-2308.11109».tendsto_contRange_div_atTop_of_tendsto`,
  `Papers.«arxiv-2308.11109».tendsto_contRange_div_atTop_of_tendsto_atBot`,
  `Papers.«arxiv-2308.11109».tendsto_nnRange_div_of_tendsto`,
  `Papers.«arxiv-2308.11109».tendsto_nnRange_div_id_of_tendsto`:
  main deterministic range asymptotics for finite and infinite limits.
* `Papers.«arxiv-2308.11109».tendsto_runningSup_div_self`,
  `Papers.«arxiv-2308.11109».tendsto_runningSup_div_psi`,
  `Papers.«arxiv-2308.11109».tendsto_contRange_runningSup_div_psi`,
  `Papers.«arxiv-2308.11109».exists_counterexample_runningSup_div_self_zero`:
  asymptotic equivalence of the function, its running supremum, and the ranges for `ℓ ≥ 0`, the
  ratio limit `1` for `ℓ > 0`, and the counterexample for `ℓ = 0`.
* `Papers.«arxiv-2308.11109».discreteRange`, `Papers.«arxiv-2308.11109».interpWalk`,
  `Papers.«arxiv-2308.11109».discreteRange_eq_max_sub_min_add_one`,
  `Papers.«arxiv-2308.11109».abs_contRange_interpWalk_sub_discreteRange_le`,
  `Papers.«arxiv-2308.11109».tendsto_discreteRange_div_iff_tendsto_contRange_interpWalk`,
  `Papers.«arxiv-2308.11109».tendsto_discreteRange_div_of_tendsto`:
  discrete walk range as a contiguous integer interval cardinality, piecewise-linear
  interpolation comparison, and the discrete nearest-neighbor range limit theorem.

## Source correspondence

* Section 1 and Section 2 of Boudabra–Wu (`arXiv:2308.11109`): continuous range definition,
  monotonicity, continuity, symmetry `R_t(f) = R_t(-f)`, the main deterministic limit theorems
  for nonzero, zero, and infinite limits, the running supremum ratio proposition and its
  corollaries, and the discrete nearest-neighbor walk range theorem via piecewise-linear
  interpolation.
-/

@[expose] public section

namespace Papers.arxiv_2308_11109

open Filter
open scoped NNReal Topology Pointwise

/-! ### Continuous-time range and running supremum -/

/-- Continuous-time range of `f : ℝ → ℝ` up to time `t`, defined as
`sSup (f '' Set.Icc 0 t) - sInf (f '' Set.Icc 0 t)`. -/
noncomputable def contRange (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  sSup (f '' Set.Icc 0 t) - sInf (f '' Set.Icc 0 t)

/-- Running supremum of `f : ℝ → ℝ` up to time `t`, defined as `sSup (f '' Set.Icc 0 t)`. -/
noncomputable def runningSup (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  sSup (f '' Set.Icc 0 t)

/-- Continuous-time range of `f : ℝ≥0 → ℝ` up to time `t : ℝ≥0`. -/
noncomputable def nnRange (f : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  sSup (f '' Set.Icc 0 t) - sInf (f '' Set.Icc 0 t)

/-- Running supremum of `f : ℝ≥0 → ℝ` up to time `t : ℝ≥0`. -/
noncomputable def nnRunningSup (f : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  sSup (f '' Set.Icc 0 t)

/-- Unfolding identity for `contRange`. -/
theorem contRange_def (f : ℝ → ℝ) (t : ℝ) :
    contRange f t = sSup (f '' Set.Icc 0 t) - sInf (f '' Set.Icc 0 t) :=
  rfl

/-- Unfolding identity for `runningSup`. -/
theorem runningSup_def (f : ℝ → ℝ) (t : ℝ) :
    runningSup f t = sSup (f '' Set.Icc 0 t) :=
  rfl

/-- Unfolding identity for `nnRange`. -/
theorem nnRange_def (f : ℝ≥0 → ℝ) (t : ℝ≥0) :
    nnRange f t = sSup (f '' Set.Icc 0 t) - sInf (f '' Set.Icc 0 t) :=
  rfl

/-- Unfolding identity for `nnRunningSup`. -/
theorem nnRunningSup_def (f : ℝ≥0 → ℝ) (t : ℝ≥0) :
    nnRunningSup f t = sSup (f '' Set.Icc 0 t) :=
  rfl

/-- At `t = 0`, the continuous-time range `contRange f 0` vanishes. -/
@[simp, grind =]
theorem contRange_zero (f : ℝ → ℝ) : contRange f 0 = 0 := by
  simp [contRange]

/-- At `t = 0`, the running supremum `runningSup f 0` equals `f 0`. -/
@[simp, grind =]
theorem runningSup_zero (f : ℝ → ℝ) : runningSup f 0 = f 0 := by
  simp [runningSup]

/-- At `t = 0`, the nonnegative-time range `nnRange f 0` vanishes. -/
@[simp, grind =]
theorem nnRange_zero (f : ℝ≥0 → ℝ) : nnRange f 0 = 0 := by
  simp [nnRange]

/-- At `t = 0`, the nonnegative-time running supremum `nnRunningSup f 0` equals `f 0`. -/
@[simp, grind =]
theorem nnRunningSup_zero (f : ℝ≥0 → ℝ) : nnRunningSup f 0 = f 0 := by
  simp [nnRunningSup]

private theorem neg_image_eq (S : Set ℝ) : (fun x : ℝ ↦ -x) '' S = -S := by
  ext y
  simp [Set.mem_neg]

/-- Sign symmetry of the continuous-time range: `contRange (-f) t = contRange f t`. -/
@[simp]
theorem contRange_neg (f : ℝ → ℝ) (t : ℝ) : contRange (-f) t = contRange f t := by
  have him : (-f) '' Set.Icc 0 t = -(f '' Set.Icc 0 t) := by
    rw [← neg_image_eq, Set.image_image]
    rfl
  rw [contRange, him, Real.sSup_neg, Real.sInf_neg, contRange]
  ring

/-- Sign symmetry of `contRange` in lambda form. -/
@[simp]
theorem contRange_neg' (f : ℝ → ℝ) (t : ℝ) :
    contRange (fun s ↦ -f s) t = contRange f t :=
  contRange_neg f t

/-- Relation between `contRange` and `runningSup`:
`contRange f t = runningSup f t + runningSup (-f) t`. -/
theorem contRange_eq_runningSup_add_runningSup_neg (f : ℝ → ℝ) (t : ℝ) :
    contRange f t = runningSup f t + runningSup (-f) t := by
  have him : (-f) '' Set.Icc 0 t = -(f '' Set.Icc 0 t) := by
    rw [← neg_image_eq, Set.image_image]
    rfl
  rw [contRange, runningSup, runningSup, him, Real.sSup_neg]
  ring

/-- Any value `f s` with `0 ≤ s ≤ t` is bounded above by `runningSup f t` when the image is
bounded above. -/
theorem le_runningSup {f : ℝ → ℝ} {s t : ℝ} (hs : s ∈ Set.Icc 0 t)
    (hba : BddAbove (f '' Set.Icc 0 t)) : f s ≤ runningSup f t :=
  le_csSup hba ⟨s, hs, rfl⟩

/-- Nonnegativity of `contRange f t` for `0 ≤ t` when `f '' Set.Icc 0 t` is bounded. -/
theorem contRange_nonneg {f : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hba : BddAbove (f '' Set.Icc 0 t)) (hbb : BddBelow (f '' Set.Icc 0 t)) :
    0 ≤ contRange f t := by
  have hmem : f 0 ∈ f '' Set.Icc 0 t := ⟨0, ⟨le_rfl, ht⟩, rfl⟩
  rw [contRange, sub_nonneg]
  exact (csInf_le hbb hmem).trans (le_csSup hba hmem)

/-- Lower bound `f t - f 0 ≤ contRange f t` for `0 ≤ t` when `f '' Set.Icc 0 t` is bounded. -/
theorem sub_zero_le_contRange {f : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hba : BddAbove (f '' Set.Icc 0 t)) (hbb : BddBelow (f '' Set.Icc 0 t)) :
    f t - f 0 ≤ contRange f t := by
  have hsup : f t ≤ sSup (f '' Set.Icc 0 t) := le_csSup hba ⟨t, ⟨ht, le_rfl⟩, rfl⟩
  have hinf : sInf (f '' Set.Icc 0 t) ≤ f 0 := csInf_le hbb ⟨0, ⟨le_rfl, ht⟩, rfl⟩
  rw [contRange]
  linarith

/-- A function continuous on `[0, ∞)` is bounded above and below on every compact interval
`[0, T]` with `T ≥ 0`. -/
theorem bddAbove_bddBelow_Icc_of_continuousOn {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0)) :
    ∀ T ≥ 0, BddAbove (f '' Set.Icc 0 T) ∧ BddBelow (f '' Set.Icc 0 T) := by
  intro T _
  have hc : IsCompact (f '' Set.Icc 0 T) :=
    isCompact_Icc.image_of_continuousOn (hf.mono Set.Icc_subset_Ici_self)
  exact ⟨hc.bddAbove, hc.bddBelow⟩

/-- The running supremum `runningSup f` is nondecreasing on `[0, ∞)` when `f` is bounded above
on every compact interval `[0, T]`. -/
theorem monotoneOn_runningSup {f : ℝ → ℝ} (hf : ∀ T ≥ 0, BddAbove (f '' Set.Icc 0 T)) :
    MonotoneOn (runningSup f) (Set.Ici 0) := by
  intro s hs t ht hst
  have hne : (f '' Set.Icc 0 s).Nonempty := ⟨f 0, 0, ⟨le_rfl, hs⟩, rfl⟩
  exact csSup_le_csSup (hf t ht) hne (Set.image_mono (Set.Icc_subset_Icc_right hst))

/-- The continuous-time range `contRange f` is nondecreasing on `[0, ∞)` when `f` is bounded on
every compact interval `[0, T]`. -/
theorem monotoneOn_contRange {f : ℝ → ℝ}
    (hf : ∀ T ≥ 0, BddAbove (f '' Set.Icc 0 T) ∧ BddBelow (f '' Set.Icc 0 T)) :
    MonotoneOn (contRange f) (Set.Ici 0) := by
  intro s hs t ht hst
  have hne : (f '' Set.Icc 0 s).Nonempty := ⟨f 0, 0, ⟨le_rfl, hs⟩, rfl⟩
  have hsub : f '' Set.Icc 0 s ⊆ f '' Set.Icc 0 t :=
    Set.image_mono (Set.Icc_subset_Icc_right hst)
  have hsup : sSup (f '' Set.Icc 0 s) ≤ sSup (f '' Set.Icc 0 t) :=
    csSup_le_csSup (hf t ht).1 hne hsub
  have hinf : sInf (f '' Set.Icc 0 t) ≤ sInf (f '' Set.Icc 0 s) :=
    csInf_le_csInf (hf t ht).2 hne hsub
  rw [contRange, contRange]
  linarith

/-- If `f` is continuous on `[0, ∞)`, then its running supremum `runningSup f` is continuous on
`[0, ∞)`. -/
theorem continuousOn_runningSup {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0)) :
    ContinuousOn (runningSup f) (Set.Ici 0) := by
  intro t₀ ht₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have huc : UniformContinuousOn f (Set.Icc 0 (t₀ + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (hf.mono Set.Icc_subset_Ici_self)
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ₀, hδ₀, huc⟩ := huc (ε / 2) (half_pos hε)
  refine ⟨min δ₀ 1, lt_min hδ₀ one_pos, fun t ht hdist ↦ ?_⟩
  have ht_nonneg : 0 ≤ t := ht
  have ht₀_nonneg : 0 ≤ t₀ := ht₀
  have hdist_real : |t - t₀| < min δ₀ 1 := by simpa [Real.dist_eq] using hdist
  have hδ : |t - t₀| < δ₀ := lt_of_lt_of_le hdist_real (min_le_left _ _)
  have h1 : |t - t₀| < 1 := lt_of_lt_of_le hdist_real (min_le_right _ _)
  have ht_le : t ≤ t₀ + 1 := by linarith [(abs_lt.mp h1).2]
  have hba_t : BddAbove (f '' Set.Icc 0 t) :=
    (bddAbove_bddBelow_Icc_of_continuousOn hf t ht_nonneg).1
  have hba_t₀ : BddAbove (f '' Set.Icc 0 t₀) :=
    (bddAbove_bddBelow_Icc_of_continuousOn hf t₀ ht₀_nonneg).1
  have hbound : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ t₀ + 1 → |b - a| < δ₀ →
      runningSup f b ≤ runningSup f a + ε / 2 := by
    intro a b ha hab hb hba_dist
    have hne_b : (f '' Set.Icc 0 b).Nonempty := ⟨f 0, 0, ⟨le_rfl, ha.trans hab⟩, rfl⟩
    have hba_a : BddAbove (f '' Set.Icc 0 a) :=
      (bddAbove_bddBelow_Icc_of_continuousOn hf a ha).1
    refine csSup_le hne_b ?_
    rintro _ ⟨s, ⟨hs0, hsb⟩, rfl⟩
    by_cases hsa : s ≤ a
    · exact le_trans (le_runningSup ⟨hs0, hsa⟩ hba_a) (by linarith)
    · push Not at hsa
      have ha_mem : a ∈ Set.Icc 0 (t₀ + 1) := ⟨ha, hab.trans hb⟩
      have hs_mem : s ∈ Set.Icc 0 (t₀ + 1) := ⟨hs0, hsb.trans hb⟩
      have hds : dist s a < δ₀ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hsa.le)]
        have : s - a ≤ b - a := by linarith
        have hba_nonneg : 0 ≤ b - a := sub_nonneg.mpr hab
        rw [abs_of_nonneg hba_nonneg] at hba_dist
        exact lt_of_le_of_lt this hba_dist
      have hfd : |f s - f a| < ε / 2 := by simpa [Real.dist_eq] using huc s hs_mem a ha_mem hds
      have hfa : f a ≤ runningSup f a := le_runningSup ⟨ha, le_rfl⟩ hba_a
      linarith [(abs_lt.mp hfd).2]
  have hmono := monotoneOn_runningSup (fun T hT ↦ (bddAbove_bddBelow_Icc_of_continuousOn hf T hT).1)
  have hdiff_le : |runningSup f t - runningSup f t₀| ≤ ε / 2 := by
    rcases le_total t₀ t with hle | hle
    · have h1' : runningSup f t₀ ≤ runningSup f t := hmono ht₀ ht hle
      have h2' : runningSup f t ≤ runningSup f t₀ + ε / 2 := by
        apply hbound ht₀_nonneg hle ht_le
        simpa [abs_sub_comm] using hδ
      rw [abs_of_nonneg (sub_nonneg.mpr h1')]
      linarith
    · have h1' : runningSup f t ≤ runningSup f t₀ := hmono ht ht₀ hle
      have h2' : runningSup f t₀ ≤ runningSup f t + ε / 2 :=
        hbound ht_nonneg hle (by linarith) (by simpa [abs_sub_comm] using hδ)
      rw [abs_of_nonpos (sub_nonpos.mpr h1')]
      linarith
  simpa [Real.dist_eq] using lt_of_le_of_lt hdiff_le (half_lt_self hε)

/-- If `f` is continuous on `[0, ∞)`, then its range `contRange f` is continuous on `[0, ∞)`. -/
theorem continuousOn_contRange {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0)) :
    ContinuousOn (contRange f) (Set.Ici 0) := by
  have heq : contRange f = fun t ↦ runningSup f t + runningSup (-f) t := by
    ext t
    exact contRange_eq_runningSup_add_runningSup_neg f t
  rw [heq]
  exact (continuousOn_runningSup hf).add (continuousOn_runningSup hf.neg)

private theorem image_toNNReal_Icc (f : ℝ≥0 → ℝ) (t : ℝ≥0) :
    (fun s : ℝ ↦ f s.toNNReal) '' Set.Icc (0 : ℝ) (t : ℝ) = f '' Set.Icc 0 t := by
  ext y
  constructor
  · rintro ⟨s, ⟨hs0, hst⟩, rfl⟩
    refine ⟨s.toNNReal, ⟨Subtype.prop s.toNNReal, ?_⟩, rfl⟩
    exact Real.toNNReal_le_iff_le_coe.mpr hst
  · rintro ⟨u, ⟨_, hut⟩, rfl⟩
    refine ⟨(u : ℝ), ⟨NNReal.coe_nonneg u, NNReal.coe_le_coe.mpr hut⟩, ?_⟩
    simp

/-- Bridge identifying `nnRunningSup f t` with `runningSup (fun s : ℝ ↦ f s.toNNReal) t`. -/
theorem nnRunningSup_eq_runningSup (f : ℝ≥0 → ℝ) (t : ℝ≥0) :
    nnRunningSup f t = runningSup (fun s : ℝ ↦ f s.toNNReal) t := by
  rw [nnRunningSup, runningSup, image_toNNReal_Icc]

/-- Bridge identifying `nnRange f t` with `contRange (fun s : ℝ ↦ f s.toNNReal) t`. -/
theorem nnRange_eq_contRange (f : ℝ≥0 → ℝ) (t : ℝ≥0) :
    nnRange f t = contRange (fun s : ℝ ↦ f s.toNNReal) t := by
  rw [nnRange, contRange, image_toNNReal_Icc]

/-- Sign symmetry of `nnRange`: `nnRange (-f) t = nnRange f t`. -/
@[simp]
theorem nnRange_neg (f : ℝ≥0 → ℝ) (t : ℝ≥0) : nnRange (-f) t = nnRange f t := by
  rw [nnRange_eq_contRange, nnRange_eq_contRange]
  exact contRange_neg (fun s : ℝ ↦ f s.toNNReal) t

/-- Nonnegativity of `nnRange f t` when `f '' Set.Icc 0 t` is bounded above and below. -/
theorem nnRange_nonneg {f : ℝ≥0 → ℝ} {t : ℝ≥0}
    (hba : BddAbove (f '' Set.Icc 0 t)) (hbb : BddBelow (f '' Set.Icc 0 t)) :
    0 ≤ nnRange f t := by
  rw [nnRange_eq_contRange]
  refine contRange_nonneg (NNReal.coe_nonneg t) ?_ ?_
  · rwa [image_toNNReal_Icc]
  · rwa [image_toNNReal_Icc]

/-- A continuous function `f : ℝ≥0 → ℝ` is bounded above and below on every interval `[0, T]`. -/
theorem bddAbove_bddBelow_nnIcc_of_continuous {f : ℝ≥0 → ℝ} (hf : Continuous f) :
    ∀ T : ℝ≥0, BddAbove (f '' Set.Icc 0 T) ∧ BddBelow (f '' Set.Icc 0 T) := by
  intro T
  have hc : IsCompact (f '' Set.Icc 0 T) := isCompact_Icc.image hf
  exact ⟨hc.bddAbove, hc.bddBelow⟩

/-- Monotonicity of `nnRunningSup f` when `f` is bounded above on every `[0, T]`. -/
theorem monotone_nnRunningSup {f : ℝ≥0 → ℝ} (hf : ∀ T : ℝ≥0, BddAbove (f '' Set.Icc 0 T)) :
    Monotone (nnRunningSup f) := by
  intro s t hst
  rw [nnRunningSup_eq_runningSup, nnRunningSup_eq_runningSup]
  refine monotoneOn_runningSup ?_ (NNReal.coe_nonneg s) (NNReal.coe_nonneg t)
    (NNReal.coe_le_coe.mpr hst)
  intro T hT
  have hT_eq : T = ((T.toNNReal : ℝ≥0) : ℝ) := (Real.coe_toNNReal T hT).symm
  rw [hT_eq, image_toNNReal_Icc]
  exact hf T.toNNReal

/-- Monotonicity of `nnRange f` when `f` is bounded above and below on every `[0, T]`. -/
theorem monotone_nnRange {f : ℝ≥0 → ℝ}
    (hf : ∀ T : ℝ≥0, BddAbove (f '' Set.Icc 0 T) ∧ BddBelow (f '' Set.Icc 0 T)) :
    Monotone (nnRange f) := by
  intro s t hst
  rw [nnRange_eq_contRange, nnRange_eq_contRange]
  refine monotoneOn_contRange ?_ (NNReal.coe_nonneg s) (NNReal.coe_nonneg t)
    (NNReal.coe_le_coe.mpr hst)
  intro T hT
  have hT_eq : T = ((T.toNNReal : ℝ≥0) : ℝ) := (Real.coe_toNNReal T hT).symm
  rw [hT_eq, image_toNNReal_Icc]
  exact hf T.toNNReal

/-- Continuity of `nnRunningSup f` when `f : ℝ≥0 → ℝ` is continuous. -/
theorem continuous_nnRunningSup {f : ℝ≥0 → ℝ} (hf : Continuous f) :
    Continuous (nnRunningSup f) := by
  have heq : nnRunningSup f = fun t : ℝ≥0 ↦ runningSup (fun s : ℝ ↦ f s.toNNReal) t := by
    ext t
    exact nnRunningSup_eq_runningSup f t
  rw [heq]
  have hf_ext : Continuous (fun s : ℝ ↦ f s.toNNReal) := hf.comp continuous_real_toNNReal
  have hc_on : ContinuousOn (runningSup (fun s : ℝ ↦ f s.toNNReal)) (Set.Ici 0) :=
    continuousOn_runningSup hf_ext.continuousOn
  exact hc_on.comp_continuous NNReal.continuous_coe NNReal.coe_nonneg

/-- Continuity of `nnRange f` when `f : ℝ≥0 → ℝ` is continuous. -/
theorem continuous_nnRange {f : ℝ≥0 → ℝ} (hf : Continuous f) :
    Continuous (nnRange f) := by
  have heq : nnRange f = fun t : ℝ≥0 ↦ contRange (fun s : ℝ ↦ f s.toNNReal) t := by
    ext t
    exact nnRange_eq_contRange f t
  rw [heq]
  have hf_ext : Continuous (fun s : ℝ ↦ f s.toNNReal) := hf.comp continuous_real_toNNReal
  have hc_on : ContinuousOn (contRange (fun s : ℝ ↦ f s.toNNReal)) (Set.Ici 0) :=
    continuousOn_contRange hf_ext.continuousOn
  exact hc_on.comp_continuous NNReal.continuous_coe NNReal.coe_nonneg

/-! ### Main deterministic range limit theorems -/

private theorem tendsto_const_div_zero {ψ : ℝ → ℝ} (hψ_top : Tendsto ψ atTop atTop) (c : ℝ) :
    Tendsto (fun t ↦ c / ψ t) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop hψ_top

private theorem tendsto_contRange_div_pos {f ψ : ℝ → ℝ} {ℓ : ℝ}
    (hf : ∀ T ≥ 0, BddAbove (f '' Set.Icc 0 T) ∧ BddBelow (f '' Set.Icc 0 T))
    (hψ_mono : MonotoneOn ψ (Set.Ici 0)) (hψ_pos : ∀ t > 0, 0 < ψ t)
    (hψ_top : Tendsto ψ atTop atTop)
    (hℓ : 0 < ℓ) (htend : Tendsto (fun t ↦ f t / ψ t) atTop (𝓝 ℓ)) :
    Tendsto (fun t ↦ contRange f t / ψ t) atTop (𝓝 ℓ) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ : ℝ := min (ε / 2) (ℓ / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos hℓ)
  have hδ_lt_ℓ : δ < ℓ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hℓ)
  have hδ_le_half : δ ≤ ε / 2 := min_le_left _ _
  have hnear : ∀ᶠ t in atTop, |f t / ψ t - ℓ| < δ := by
    simpa [Real.dist_eq] using (Metric.tendsto_nhds.mp htend) δ hδ_pos
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hnear
  let T : ℝ := max T₀ 1
  have hT_pos : 0 < T := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hT_nonneg : 0 ≤ T := hT_pos.le
  let M_T : ℝ := sSup (f '' Set.Icc 0 T)
  let m_T : ℝ := sInf (f '' Set.Icc 0 T)
  have hlarge_sup : ∀ᶠ t in atTop, M_T ≤ (ℓ + δ) * ψ t := by
    have hlim : Tendsto (fun t ↦ (ℓ + δ) * ψ t) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (by linarith) hψ_top
    exact hlim.eventually_ge_atTop M_T
  have hlarge_inf : ∀ᶠ t in atTop, dist (|min m_T 0| / ψ t) 0 < ε / 2 :=
    (Metric.tendsto_nhds.mp (tendsto_const_div_zero hψ_top |min m_T 0|)) (ε / 2) (half_pos hε)
  have hlarge_f0 : ∀ᶠ t in atTop, dist (|f 0| / ψ t) 0 < ε / 2 :=
    (Metric.tendsto_nhds.mp (tendsto_const_div_zero hψ_top |f 0|)) (ε / 2) (half_pos hε)
  filter_upwards [eventually_ge_atTop T, hnear, hlarge_sup, hlarge_inf, hlarge_f0] with t ht
    ht_near hM_T hm_T_dist hf0_dist
  have ht_pos : 0 < t := lt_of_lt_of_le hT_pos ht
  have ht_nonneg : 0 ≤ t := ht_pos.le
  have hψt_pos : 0 < ψ t := hψ_pos t ht_pos
  have hm_T : |min m_T 0| / ψ t < ε / 2 := by
    have hnn : 0 ≤ |min m_T 0| / ψ t := div_nonneg (abs_nonneg _) hψt_pos.le
    simpa [Real.dist_eq, abs_of_nonneg hnn] using hm_T_dist
  have hf0_div : |f 0| / ψ t < ε / 2 := by
    have hnn : 0 ≤ |f 0| / ψ t := div_nonneg (abs_nonneg _) hψt_pos.le
    simpa [Real.dist_eq, abs_of_nonneg hnn] using hf0_dist
  have hba_t : BddAbove (f '' Set.Icc 0 t) := (hf t ht_nonneg).1
  have hbb_t : BddBelow (f '' Set.Icc 0 t) := (hf t ht_nonneg).2
  have hne_t : (f '' Set.Icc 0 t).Nonempty := ⟨f 0, 0, ⟨le_rfl, ht_nonneg⟩, rfl⟩
  have hlow_range : f t - f 0 ≤ contRange f t := sub_zero_le_contRange ht_nonneg hba_t hbb_t
  have hlow_div : ℓ - ε < contRange f t / ψ t := by
    have hft_div : ℓ - δ < f t / ψ t := by linarith [(abs_lt.mp ht_near).1]
    have hf0_bound : -(ε / 2) < -(f 0 / ψ t) := by
      have h1 : f 0 / ψ t ≤ |f 0| / ψ t := by
        rw [div_le_div_iff_of_pos_right hψt_pos]
        exact le_abs_self _
      linarith
    have hcalc : f t / ψ t - f 0 / ψ t ≤ contRange f t / ψ t := by
      rw [← sub_div]
      exact div_le_div_of_nonneg_right hlow_range hψt_pos.le
    linarith
  have hsup_le : sSup (f '' Set.Icc 0 t) ≤ (ℓ + δ) * ψ t := by
    refine csSup_le hne_t ?_
    rintro _ ⟨s, ⟨hs0, hst⟩, rfl⟩
    by_cases hsT : s ≤ T
    · have hle_MT : f s ≤ M_T := le_csSup (hf T hT_nonneg).1 ⟨s, ⟨hs0, hsT⟩, rfl⟩
      exact hle_MT.trans hM_T
    · push Not at hsT
      have hs_ge_T₀ : T₀ ≤ s := le_trans (le_max_left _ _) hsT.le
      have hs_pos : 0 < s := hT_pos.trans hsT
      have hψs_pos : 0 < ψ s := hψ_pos s hs_pos
      have hfs_near : |f s / ψ s - ℓ| < δ := hT₀ s hs_ge_T₀
      have hfs_le : f s ≤ (ℓ + δ) * ψ s := by
        have : f s / ψ s ≤ ℓ + δ := by linarith [(abs_lt.mp hfs_near).2]
        exact (div_le_iff₀ hψs_pos).mp this
      have hψs_le_ψt : ψ s ≤ ψ t := hψ_mono hs0 ht_nonneg hst
      exact hfs_le.trans (mul_le_mul_of_nonneg_left hψs_le_ψt (by linarith))
  have hinf_ge : min m_T 0 ≤ sInf (f '' Set.Icc 0 t) := by
    refine le_csInf hne_t ?_
    rintro _ ⟨s, ⟨hs0, _⟩, rfl⟩
    by_cases hsT : s ≤ T
    · have hm_le : m_T ≤ f s := csInf_le (hf T hT_nonneg).2 ⟨s, ⟨hs0, hsT⟩, rfl⟩
      exact (min_le_left _ _).trans hm_le
    · push Not at hsT
      have hs_ge_T₀ : T₀ ≤ s := le_trans (le_max_left _ _) hsT.le
      have hs_pos : 0 < s := hT_pos.trans hsT
      have hψs_pos : 0 < ψ s := hψ_pos s hs_pos
      have hfs_near : |f s / ψ s - ℓ| < δ := hT₀ s hs_ge_T₀
      have hfs_pos : 0 ≤ f s := by
        have : ℓ - δ < f s / ψ s := by linarith [(abs_lt.mp hfs_near).1]
        have : 0 < f s / ψ s := lt_trans (sub_pos.mpr hδ_lt_ℓ) this
        exact (mul_pos this hψs_pos).le.trans_eq (div_mul_cancel₀ (f s) hψs_pos.ne')
      exact (min_le_right _ _).trans hfs_pos
  have hhigh_div : contRange f t / ψ t < ℓ + ε := by
    have hr_le : contRange f t ≤ (ℓ + δ) * ψ t - min m_T 0 := by
      rw [contRange]
      linarith
    have hr_div : contRange f t / ψ t ≤ ℓ + δ + (-min m_T 0) / ψ t := by
      have hcalc : ((ℓ + δ) * ψ t - min m_T 0) / ψ t = ℓ + δ + (-min m_T 0) / ψ t := by
        field_simp [hψt_pos.ne']
        ring
      exact (div_le_div_of_nonneg_right hr_le hψt_pos.le).trans_eq hcalc
    have hmin_bound : (-min m_T 0) / ψ t ≤ |min m_T 0| / ψ t := by
      rw [div_le_div_iff_of_pos_right hψt_pos]
      exact neg_le_abs _
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Deterministic range limit theorem for a zero limit (`ℓ = 0`): if `f t / ψ t → 0`, then
`contRange f t / ψ t → 0`. -/
theorem tendsto_contRange_div_zero_of_tendsto {f ψ : ℝ → ℝ}
    (hf : ∀ T ≥ 0, BddAbove (f '' Set.Icc 0 T) ∧ BddBelow (f '' Set.Icc 0 T))
    (hψ_mono : MonotoneOn ψ (Set.Ici 0)) (hψ_pos : ∀ t > 0, 0 < ψ t)
    (hψ_top : Tendsto ψ atTop atTop)
    (htend : Tendsto (fun t ↦ f t / ψ t) atTop (𝓝 0)) :
    Tendsto (fun t ↦ contRange f t / ψ t) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ : ℝ := ε / 3
  have hδ_pos : 0 < δ := by positivity
  have hnear : ∀ᶠ t in atTop, |f t / ψ t| < δ := by
    simpa [Real.dist_eq, sub_zero] using (Metric.tendsto_nhds.mp htend) δ hδ_pos
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hnear
  let T : ℝ := max T₀ 1
  have hT_pos : 0 < T := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hT_nonneg : 0 ≤ T := hT_pos.le
  let M_T : ℝ := sSup (f '' Set.Icc 0 T)
  let m_T : ℝ := sInf (f '' Set.Icc 0 T)
  have hlarge_sup : ∀ᶠ t in atTop, M_T ≤ δ * ψ t :=
    (Filter.Tendsto.const_mul_atTop hδ_pos hψ_top).eventually_ge_atTop M_T
  have hlarge_inf : ∀ᶠ t in atTop, -m_T ≤ δ * ψ t :=
    (Filter.Tendsto.const_mul_atTop hδ_pos hψ_top).eventually_ge_atTop (-m_T)
  filter_upwards [eventually_ge_atTop T, hlarge_sup, hlarge_inf] with t ht hM_T hm_T
  have ht_pos : 0 < t := lt_of_lt_of_le hT_pos ht
  have ht_nonneg : 0 ≤ t := ht_pos.le
  have hψt_pos : 0 < ψ t := hψ_pos t ht_pos
  have hba_t : BddAbove (f '' Set.Icc 0 t) := (hf t ht_nonneg).1
  have hbb_t : BddBelow (f '' Set.Icc 0 t) := (hf t ht_nonneg).2
  have hne_t : (f '' Set.Icc 0 t).Nonempty := ⟨f 0, 0, ⟨le_rfl, ht_nonneg⟩, rfl⟩
  have hsup_le : sSup (f '' Set.Icc 0 t) ≤ δ * ψ t := by
    refine csSup_le hne_t ?_
    rintro _ ⟨s, ⟨hs0, hst⟩, rfl⟩
    by_cases hsT : s ≤ T
    · exact (le_csSup (hf T hT_nonneg).1 ⟨s, ⟨hs0, hsT⟩, rfl⟩).trans hM_T
    · push Not at hsT
      have hs_pos : 0 < s := hT_pos.trans hsT
      have hψs_pos : 0 < ψ s := hψ_pos s hs_pos
      have hfs_near : |f s / ψ s| < δ := hT₀ s (le_trans (le_max_left _ _) hsT.le)
      have hfs_le : f s ≤ δ * ψ s := (div_le_iff₀ hψs_pos).mp (abs_lt.mp hfs_near).2.le
      exact hfs_le.trans (mul_le_mul_of_nonneg_left (hψ_mono hs0 ht_nonneg hst) hδ_pos.le)
  have hinf_ge : -(δ * ψ t) ≤ sInf (f '' Set.Icc 0 t) := by
    refine le_csInf hne_t ?_
    rintro _ ⟨s, ⟨hs0, hst⟩, rfl⟩
    by_cases hsT : s ≤ T
    · have hm_le : m_T ≤ f s := csInf_le (hf T hT_nonneg).2 ⟨s, ⟨hs0, hsT⟩, rfl⟩
      linarith
    · push Not at hsT
      have hs_pos : 0 < s := hT_pos.trans hsT
      have hψs_pos : 0 < ψ s := hψ_pos s hs_pos
      have hfs_near : |f s / ψ s| < δ := hT₀ s (le_trans (le_max_left _ _) hsT.le)
      have hfs_ge : -(δ * ψ s) ≤ f s := by
        have h1 : -δ ≤ f s / ψ s := (abs_lt.mp hfs_near).1.le
        have h2 : -δ * ψ s ≤ f s := (le_div_iff₀ hψs_pos).mp h1
        linarith
      have hψs_le_ψt : ψ s ≤ ψ t := hψ_mono hs0 ht_nonneg hst
      have hmul : δ * ψ s ≤ δ * ψ t := mul_le_mul_of_nonneg_left hψs_le_ψt hδ_pos.le
      linarith
  have hr_nonneg : 0 ≤ contRange f t := contRange_nonneg ht_nonneg hba_t hbb_t
  have hr_le : contRange f t ≤ 2 * δ * ψ t := by
    rw [contRange]
    linarith
  have hdiv_nonneg : 0 ≤ contRange f t / ψ t := div_nonneg hr_nonneg hψt_pos.le
  have hdiv_lt : contRange f t / ψ t < ε := by
    have h1 : contRange f t / ψ t ≤ 2 * δ := (div_le_iff₀ hψt_pos).mpr hr_le
    have h2δ : 2 * δ < ε := by dsimp [δ]; linarith
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hdiv_nonneg]
  exact hdiv_lt

/-- Deterministic range limit theorem for a nonzero real limit `ℓ ≠ 0`: if `f t / ψ t → ℓ`,
then `contRange f t / ψ t → |ℓ|`. -/
theorem tendsto_contRange_div_of_tendsto {f ψ : ℝ → ℝ} {ℓ : ℝ}
    (hf : ∀ T ≥ 0, BddAbove (f '' Set.Icc 0 T) ∧ BddBelow (f '' Set.Icc 0 T))
    (hψ_mono : MonotoneOn ψ (Set.Ici 0)) (hψ_pos : ∀ t > 0, 0 < ψ t)
    (hψ_top : Tendsto ψ atTop atTop) (hℓ : ℓ ≠ 0)
    (htend : Tendsto (fun t ↦ f t / ψ t) atTop (𝓝 ℓ)) :
    Tendsto (fun t ↦ contRange f t / ψ t) atTop (𝓝 |ℓ|) := by
  rcases lt_or_gt_of_ne hℓ with hlt | hgt
  · rw [abs_of_neg hlt]
    have hf_neg : ∀ T ≥ 0, BddAbove ((-f) '' Set.Icc 0 T) ∧ BddBelow ((-f) '' Set.Icc 0 T) := by
      intro T hT
      obtain ⟨B_up, hB_up⟩ := (hf T hT).1
      obtain ⟨B_lo, hB_lo⟩ := (hf T hT).2
      refine ⟨⟨-B_lo, ?_⟩, ⟨-B_up, ?_⟩⟩
      · rintro _ ⟨s, hs, rfl⟩
        exact neg_le_neg (hB_lo ⟨s, hs, rfl⟩)
      · rintro _ ⟨s, hs, rfl⟩
        exact neg_le_neg (hB_up ⟨s, hs, rfl⟩)
    have htend_neg : Tendsto (fun t ↦ (-f) t / ψ t) atTop (𝓝 (-ℓ)) :=
      htend.neg.congr (fun t ↦ by simp [neg_div])
    have hres := tendsto_contRange_div_pos hf_neg hψ_mono hψ_pos hψ_top (neg_pos.mpr hlt) htend_neg
    simpa [contRange_neg] using hres
  · rw [abs_of_pos hgt]
    exact tendsto_contRange_div_pos hf hψ_mono hψ_pos hψ_top hgt htend

/-- Deterministic range limit theorem for any real limit `ℓ : ℝ`: if `f t / ψ t → ℓ`, then
`contRange f t / ψ t → |ℓ|`. -/
theorem tendsto_contRange_div_of_tendsto' {f ψ : ℝ → ℝ} {ℓ : ℝ}
    (hf : ∀ T ≥ 0, BddAbove (f '' Set.Icc 0 T) ∧ BddBelow (f '' Set.Icc 0 T))
    (hψ_mono : MonotoneOn ψ (Set.Ici 0)) (hψ_pos : ∀ t > 0, 0 < ψ t)
    (hψ_top : Tendsto ψ atTop atTop)
    (htend : Tendsto (fun t ↦ f t / ψ t) atTop (𝓝 ℓ)) :
    Tendsto (fun t ↦ contRange f t / ψ t) atTop (𝓝 |ℓ|) := by
  rcases eq_or_ne ℓ 0 with rfl | hℓ
  · rw [abs_zero]
    exact tendsto_contRange_div_zero_of_tendsto hf hψ_mono hψ_pos hψ_top htend
  · exact tendsto_contRange_div_of_tendsto hf hψ_mono hψ_pos hψ_top hℓ htend

/-- Specialization of `tendsto_contRange_div_of_tendsto'` to the identity scale `ψ t = t`. -/
theorem tendsto_contRange_div_id_of_tendsto {f : ℝ → ℝ} {ℓ : ℝ}
    (hf : ∀ T ≥ 0, BddAbove (f '' Set.Icc 0 T) ∧ BddBelow (f '' Set.Icc 0 T))
    (htend : Tendsto (fun t ↦ f t / t) atTop (𝓝 ℓ)) :
    Tendsto (fun t ↦ contRange f t / t) atTop (𝓝 |ℓ|) :=
  tendsto_contRange_div_of_tendsto' hf monotoneOn_id (fun _ ht ↦ ht) tendsto_id htend

/-- Infinite-limit version of the deterministic range theorem: if `f t / ψ t → +∞`, then
`contRange f t / ψ t → +∞`. -/
theorem tendsto_contRange_div_atTop_of_tendsto {f ψ : ℝ → ℝ}
    (hf : ∀ T ≥ 0, BddAbove (f '' Set.Icc 0 T) ∧ BddBelow (f '' Set.Icc 0 T))
    (hψ_pos : ∀ t > 0, 0 < ψ t) (hψ_top : Tendsto ψ atTop atTop)
    (htend : Tendsto (fun t ↦ f t / ψ t) atTop atTop) :
    Tendsto (fun t ↦ contRange f t / ψ t) atTop atTop := by
  have hdiff : Tendsto (fun t ↦ f t / ψ t - f 0 / ψ t) atTop atTop := by
    have hsub : Tendsto (fun t ↦ f t / ψ t + -(f 0 / ψ t)) atTop atTop :=
      htend.atTop_add (tendsto_const_div_zero hψ_top (f 0)).neg
    simpa [sub_eq_add_neg] using hsub
  refine tendsto_atTop_mono' atTop ?_ hdiff
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hle : f t - f 0 ≤ contRange f t :=
    sub_zero_le_contRange ht.le (hf t ht.le).1 (hf t ht.le).2
  rw [← sub_div]
  exact div_le_div_of_nonneg_right hle (hψ_pos t ht).le

/-- Infinite-limit version for `-∞`: if `f t / ψ t → -∞`, then `contRange f t / ψ t → +∞`. -/
theorem tendsto_contRange_div_atTop_of_tendsto_atBot {f ψ : ℝ → ℝ}
    (hf : ∀ T ≥ 0, BddAbove (f '' Set.Icc 0 T) ∧ BddBelow (f '' Set.Icc 0 T))
    (hψ_pos : ∀ t > 0, 0 < ψ t) (hψ_top : Tendsto ψ atTop atTop)
    (htend : Tendsto (fun t ↦ f t / ψ t) atTop atBot) :
    Tendsto (fun t ↦ contRange f t / ψ t) atTop atTop := by
  have hf_neg : ∀ T ≥ 0, BddAbove ((-f) '' Set.Icc 0 T) ∧ BddBelow ((-f) '' Set.Icc 0 T) := by
    intro T hT
    obtain ⟨B_up, hB_up⟩ := (hf T hT).1
    obtain ⟨B_lo, hB_lo⟩ := (hf T hT).2
    refine ⟨⟨-B_lo, ?_⟩, ⟨-B_up, ?_⟩⟩
    · rintro _ ⟨s, hs, rfl⟩
      exact neg_le_neg (hB_lo ⟨s, hs, rfl⟩)
    · rintro _ ⟨s, hs, rfl⟩
      exact neg_le_neg (hB_up ⟨s, hs, rfl⟩)
  have htend_neg : Tendsto (fun t ↦ (-f) t / ψ t) atTop atTop :=
    (tendsto_neg_atBot_atTop.comp htend).congr (fun t ↦ by simp [neg_div])
  have hres := tendsto_contRange_div_atTop_of_tendsto hf_neg hψ_pos hψ_top htend_neg
  simpa [contRange_neg] using hres

private theorem tendsto_real_toNNReal_atTop :
    Tendsto Real.toNNReal atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨(b : ℝ), fun x hx ↦ ?_⟩
  have hcoe : (x.toNNReal : ℝ) = x := Real.coe_toNNReal x (le_trans (NNReal.coe_nonneg b) hx)
  exact NNReal.coe_le_coe.mp (hcoe.symm ▸ hx)

private theorem nn_bdd_to_real_bdd {f : ℝ≥0 → ℝ}
    (hf : ∀ T : ℝ≥0, BddAbove (f '' Set.Icc 0 T) ∧ BddBelow (f '' Set.Icc 0 T)) :
    ∀ T ≥ 0, BddAbove ((fun s : ℝ ↦ f s.toNNReal) '' Set.Icc 0 T) ∧
      BddBelow ((fun s : ℝ ↦ f s.toNNReal) '' Set.Icc 0 T) := by
  intro T hT
  have hT_eq : T = ((T.toNNReal : ℝ≥0) : ℝ) := (Real.coe_toNNReal T hT).symm
  rw [hT_eq, image_toNNReal_Icc]
  exact hf T.toNNReal

private theorem nn_scale_to_real_scale {ψ : ℝ≥0 → ℝ}
    (hψ_mono : Monotone ψ) (hψ_pos : ∀ t > 0, 0 < ψ t) (hψ_top : Tendsto ψ atTop atTop) :
    MonotoneOn (fun s : ℝ ↦ ψ s.toNNReal) (Set.Ici 0) ∧
      (∀ t : ℝ, 0 < t → 0 < ψ t.toNNReal) ∧
      Tendsto (fun s : ℝ ↦ ψ s.toNNReal) atTop atTop := by
  refine ⟨fun s _ t _ hst ↦ hψ_mono (Real.toNNReal_le_toNNReal hst), ?_,
    hψ_top.comp tendsto_real_toNNReal_atTop⟩
  intro t ht
  exact hψ_pos t.toNNReal (Real.toNNReal_pos.mpr ht)

/-- Nonnegative-time deterministic range limit theorem for `f : ℝ≥0 → ℝ` and a general scale
`ψ : ℝ≥0 → ℝ`. -/
theorem tendsto_nnRange_div_of_tendsto {f ψ : ℝ≥0 → ℝ} {ℓ : ℝ}
    (hf : ∀ T : ℝ≥0, BddAbove (f '' Set.Icc 0 T) ∧ BddBelow (f '' Set.Icc 0 T))
    (hψ_mono : Monotone ψ) (hψ_pos : ∀ t > 0, 0 < ψ t) (hψ_top : Tendsto ψ atTop atTop)
    (htend : Tendsto (fun t : ℝ≥0 ↦ f t / ψ t) atTop (𝓝 ℓ)) :
    Tendsto (fun t : ℝ≥0 ↦ nnRange f t / ψ t) atTop (𝓝 |ℓ|) := by
  obtain ⟨hmono', hpos', htop'⟩ := nn_scale_to_real_scale hψ_mono hψ_pos hψ_top
  have htend' : Tendsto (fun s : ℝ ↦ f s.toNNReal / ψ s.toNNReal) atTop (𝓝 ℓ) :=
    htend.comp tendsto_real_toNNReal_atTop
  have hres := tendsto_contRange_div_of_tendsto' (nn_bdd_to_real_bdd hf) hmono' hpos' htop' htend'
  have hcomp := hres.comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  simpa [Function.comp_def, nnRange_eq_contRange, Real.toNNReal_coe] using hcomp

/-- Nonnegative-time deterministic range limit theorem with linear scale `ψ t = (t : ℝ)`. -/
theorem tendsto_nnRange_div_id_of_tendsto {f : ℝ≥0 → ℝ} {ℓ : ℝ}
    (hf : ∀ T : ℝ≥0, BddAbove (f '' Set.Icc 0 T) ∧ BddBelow (f '' Set.Icc 0 T))
    (htend : Tendsto (fun t : ℝ≥0 ↦ f t / (t : ℝ)) atTop (𝓝 ℓ)) :
    Tendsto (fun t : ℝ≥0 ↦ nnRange f t / (t : ℝ)) atTop (𝓝 |ℓ|) :=
  tendsto_nnRange_div_of_tendsto hf (fun _ _ h ↦ h) (fun _ ht ↦ NNReal.coe_pos.mpr ht)
    (NNReal.tendsto_coe_atTop.mpr tendsto_id) htend

/-- Nonnegative-time infinite-limit deterministic range theorem for `f t / ψ t → +∞`. -/
theorem tendsto_nnRange_div_atTop_of_tendsto {f ψ : ℝ≥0 → ℝ}
    (hf : ∀ T : ℝ≥0, BddAbove (f '' Set.Icc 0 T) ∧ BddBelow (f '' Set.Icc 0 T))
    (hψ_pos : ∀ t > 0, 0 < ψ t) (hψ_top : Tendsto ψ atTop atTop)
    (htend : Tendsto (fun t : ℝ≥0 ↦ f t / ψ t) atTop atTop) :
    Tendsto (fun t : ℝ≥0 ↦ nnRange f t / ψ t) atTop atTop := by
  have hpos' : ∀ t : ℝ, 0 < t → 0 < ψ t.toNNReal :=
    fun t ht ↦ hψ_pos t.toNNReal (Real.toNNReal_pos.mpr ht)
  have htop' : Tendsto (fun s : ℝ ↦ ψ s.toNNReal) atTop atTop :=
    hψ_top.comp tendsto_real_toNNReal_atTop
  have htend' : Tendsto (fun s : ℝ ↦ f s.toNNReal / ψ s.toNNReal) atTop atTop :=
    htend.comp tendsto_real_toNNReal_atTop
  have hres := tendsto_contRange_div_atTop_of_tendsto (nn_bdd_to_real_bdd hf) hpos' htop' htend'
  have hcomp := hres.comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  simpa [Function.comp_def, nnRange_eq_contRange, Real.toNNReal_coe] using hcomp

/-- Nonnegative-time infinite-limit deterministic range theorem for `f t / ψ t → -∞`. -/
theorem tendsto_nnRange_div_atTop_of_tendsto_atBot {f ψ : ℝ≥0 → ℝ}
    (hf : ∀ T : ℝ≥0, BddAbove (f '' Set.Icc 0 T) ∧ BddBelow (f '' Set.Icc 0 T))
    (hψ_pos : ∀ t > 0, 0 < ψ t) (hψ_top : Tendsto ψ atTop atTop)
    (htend : Tendsto (fun t : ℝ≥0 ↦ f t / ψ t) atTop atBot) :
    Tendsto (fun t : ℝ≥0 ↦ nnRange f t / ψ t) atTop atTop := by
  have hpos' : ∀ t : ℝ, 0 < t → 0 < ψ t.toNNReal :=
    fun t ht ↦ hψ_pos t.toNNReal (Real.toNNReal_pos.mpr ht)
  have htop' : Tendsto (fun s : ℝ ↦ ψ s.toNNReal) atTop atTop :=
    hψ_top.comp tendsto_real_toNNReal_atTop
  have htend' : Tendsto (fun s : ℝ ↦ f s.toNNReal / ψ s.toNNReal) atTop atBot :=
    htend.comp tendsto_real_toNNReal_atTop
  have hres :=
    tendsto_contRange_div_atTop_of_tendsto_atBot (nn_bdd_to_real_bdd hf) hpos' htop' htend'
  have hcomp := hres.comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  simpa [Function.comp_def, nnRange_eq_contRange, Real.toNNReal_coe] using hcomp

/-! ### Running supremum asymptotics and counterexample -/

/-- Scaled running supremum limit: if `ℓ ≥ 0` and `f t / ψ t → ℓ`, then
`runningSup f t / ψ t → ℓ`. -/
theorem tendsto_runningSup_div_psi {f ψ : ℝ → ℝ} {ℓ : ℝ}
    (hf : ∀ T ≥ 0, BddAbove (f '' Set.Icc 0 T))
    (hψ_mono : MonotoneOn ψ (Set.Ici 0)) (hψ_pos : ∀ t > 0, 0 < ψ t)
    (hψ_top : Tendsto ψ atTop atTop)
    (hℓ : 0 ≤ ℓ) (htend : Tendsto (fun t ↦ f t / ψ t) atTop (𝓝 ℓ)) :
    Tendsto (fun t ↦ runningSup f t / ψ t) atTop (𝓝 ℓ) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hnear : ∀ᶠ t in atTop, |f t / ψ t - ℓ| < ε / 2 := by
    simpa [Real.dist_eq] using (Metric.tendsto_nhds.mp htend) (ε / 2) (half_pos hε)
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hnear
  let T : ℝ := max T₀ 1
  have hT_pos : 0 < T := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hT_nonneg : 0 ≤ T := hT_pos.le
  have hℓ_pos : 0 < ℓ + ε / 2 := by linarith
  have hlarge : ∀ᶠ t in atTop, runningSup f T ≤ (ℓ + ε / 2) * ψ t :=
    (Filter.Tendsto.const_mul_atTop hℓ_pos hψ_top).eventually_ge_atTop (runningSup f T)
  filter_upwards [eventually_ge_atTop T, hnear, hlarge] with t ht ht_near hM_T
  have ht_pos : 0 < t := lt_of_lt_of_le hT_pos ht
  have ht_nonneg : 0 ≤ t := ht_pos.le
  have hψt_pos : 0 < ψ t := hψ_pos t ht_pos
  have hlow : ℓ - ε < runningSup f t / ψ t := by
    have h1 : ℓ - ε / 2 < f t / ψ t := by linarith [(abs_lt.mp ht_near).1]
    have h2 : f t ≤ runningSup f t := le_runningSup ⟨ht_nonneg, le_rfl⟩ (hf t ht_nonneg)
    have h3 : f t / ψ t ≤ runningSup f t / ψ t := div_le_div_of_nonneg_right h2 hψt_pos.le
    linarith
  have hsup_le : runningSup f t ≤ (ℓ + ε / 2) * ψ t := by
    have hne : (f '' Set.Icc 0 t).Nonempty := ⟨f 0, 0, ⟨le_rfl, ht_nonneg⟩, rfl⟩
    refine csSup_le hne ?_
    rintro _ ⟨s, ⟨hs0, hst⟩, rfl⟩
    by_cases hsT : s ≤ T
    · exact (le_runningSup ⟨hs0, hsT⟩ (hf T hT_nonneg)).trans hM_T
    · push Not at hsT
      have hs_pos : 0 < s := hT_pos.trans hsT
      have hψs_pos : 0 < ψ s := hψ_pos s hs_pos
      have hfs_near : |f s / ψ s - ℓ| < ε / 2 := hT₀ s (le_trans (le_max_left _ _) hsT.le)
      have hfs_le : f s ≤ (ℓ + ε / 2) * ψ s :=
        (div_le_iff₀ hψs_pos).mp (by linarith [(abs_lt.mp hfs_near).2])
      exact hfs_le.trans (mul_le_mul_of_nonneg_left (hψ_mono hs0 ht_nonneg hst) hℓ_pos.le)
  have hhigh : runningSup f t / ψ t < ℓ + ε := by
    have h1 : runningSup f t / ψ t ≤ ℓ + ε / 2 := (div_le_iff₀ hψt_pos).mpr hsup_le
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Ratio limit between the running supremum and `f` when `ℓ > 0`:
if `f t / ψ t → ℓ` with `ℓ > 0`, then `runningSup f t / f t → 1`. -/
theorem tendsto_runningSup_div_self {f ψ : ℝ → ℝ} {ℓ : ℝ}
    (hf : ∀ T ≥ 0, BddAbove (f '' Set.Icc 0 T))
    (hψ_mono : MonotoneOn ψ (Set.Ici 0)) (hψ_pos : ∀ t > 0, 0 < ψ t)
    (hψ_top : Tendsto ψ atTop atTop)
    (hℓ : 0 < ℓ) (htend : Tendsto (fun t ↦ f t / ψ t) atTop (𝓝 ℓ)) :
    Tendsto (fun t ↦ runningSup f t / f t) atTop (𝓝 1) := by
  have hsup := tendsto_runningSup_div_psi hf hψ_mono hψ_pos hψ_top hℓ.le htend
  have hdiv : Tendsto (fun t ↦ (runningSup f t / ψ t) / (f t / ψ t)) atTop (𝓝 (ℓ / ℓ)) :=
    hsup.div htend hℓ.ne'
  rw [div_self hℓ.ne'] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact div_div_div_cancel_right₀ (hψ_pos t ht).ne' (runningSup f t) (f t)

/-- Exact identity `contRange (runningSup f) t = runningSup f t - f 0` for `t ≥ 0` when `f`
is locally bounded above. -/
theorem contRange_runningSup_eq {f : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hf : ∀ T ≥ 0, BddAbove (f '' Set.Icc 0 T)) :
    contRange (runningSup f) t = runningSup f t - f 0 := by
  have hmono : MonotoneOn (runningSup f) (Set.Ici 0) := monotoneOn_runningSup hf
  have hne : (runningSup f '' Set.Icc 0 t).Nonempty := ⟨runningSup f 0, 0, ⟨le_rfl, ht⟩, rfl⟩
  have hsup : sSup (runningSup f '' Set.Icc 0 t) = runningSup f t := by
    refine le_antisymm (csSup_le hne ?_) (le_csSup ?_ ⟨t, ⟨ht, le_rfl⟩, rfl⟩)
    · rintro _ ⟨s, ⟨hs0, hst⟩, rfl⟩
      exact hmono hs0 ht hst
    · refine ⟨runningSup f t, ?_⟩
      rintro _ ⟨s, ⟨hs0, hst⟩, rfl⟩
      exact hmono hs0 ht hst
  have hinf : sInf (runningSup f '' Set.Icc 0 t) = f 0 := by
    refine le_antisymm ?_ (le_csInf hne ?_)
    · have hbb : BddBelow (runningSup f '' Set.Icc 0 t) := by
        refine ⟨f 0, ?_⟩
        rintro _ ⟨s, ⟨hs0, _⟩, rfl⟩
        simpa [runningSup_zero] using hmono le_rfl hs0 hs0
      calc sInf (runningSup f '' Set.Icc 0 t) ≤ runningSup f 0 :=
            csInf_le hbb ⟨0, ⟨le_rfl, ht⟩, rfl⟩
        _ = f 0 := runningSup_zero f
    · rintro _ ⟨s, ⟨hs0, _⟩, rfl⟩
      simpa [runningSup_zero] using hmono le_rfl hs0 hs0
  rw [contRange, hsup, hinf]

/-- Range of the running supremum: if `ℓ ≥ 0` and `f t / ψ t → ℓ`, then
`contRange (runningSup f) t / ψ t → ℓ`. -/
theorem tendsto_contRange_runningSup_div_psi {f ψ : ℝ → ℝ} {ℓ : ℝ}
    (hf : ∀ T ≥ 0, BddAbove (f '' Set.Icc 0 T))
    (hψ_mono : MonotoneOn ψ (Set.Ici 0)) (hψ_pos : ∀ t > 0, 0 < ψ t)
    (hψ_top : Tendsto ψ atTop atTop)
    (hℓ : 0 ≤ ℓ) (htend : Tendsto (fun t ↦ f t / ψ t) atTop (𝓝 ℓ)) :
    Tendsto (fun t ↦ contRange (runningSup f) t / ψ t) atTop (𝓝 ℓ) := by
  have hsup := tendsto_runningSup_div_psi hf hψ_mono hψ_pos hψ_top hℓ htend
  have h0 : Tendsto (fun t ↦ f 0 / ψ t) atTop (𝓝 0) := tendsto_const_div_zero hψ_top (f 0)
  have hsub : Tendsto (fun t ↦ runningSup f t / ψ t - f 0 / ψ t) atTop (𝓝 (ℓ - 0)) :=
    hsup.sub h0
  rw [sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [contRange_runningSup_eq ht hf, sub_div]

/-- Zero-limit corollary for the running supremum: `f t / ψ t → 0` implies
`runningSup f t / ψ t → 0`. -/
theorem tendsto_runningSup_div_psi_zero {f ψ : ℝ → ℝ}
    (hf : ∀ T ≥ 0, BddAbove (f '' Set.Icc 0 T))
    (hψ_mono : MonotoneOn ψ (Set.Ici 0)) (hψ_pos : ∀ t > 0, 0 < ψ t)
    (hψ_top : Tendsto ψ atTop atTop)
    (htend : Tendsto (fun t ↦ f t / ψ t) atTop (𝓝 0)) :
    Tendsto (fun t ↦ runningSup f t / ψ t) atTop (𝓝 0) :=
  tendsto_runningSup_div_psi hf hψ_mono hψ_pos hψ_top le_rfl htend

/-- Zero-limit corollary for the range of the running supremum: `f t / ψ t → 0` implies
`contRange (runningSup f) t / ψ t → 0`. -/
theorem tendsto_contRange_runningSup_div_psi_zero {f ψ : ℝ → ℝ}
    (hf : ∀ T ≥ 0, BddAbove (f '' Set.Icc 0 T))
    (hψ_mono : MonotoneOn ψ (Set.Ici 0)) (hψ_pos : ∀ t > 0, 0 < ψ t)
    (hψ_top : Tendsto ψ atTop atTop)
    (htend : Tendsto (fun t ↦ f t / ψ t) atTop (𝓝 0)) :
    Tendsto (fun t ↦ contRange (runningSup f) t / ψ t) atTop (𝓝 0) :=
  tendsto_contRange_runningSup_div_psi hf hψ_mono hψ_pos hψ_top le_rfl htend

private theorem nn_bddAbove_to_real {f : ℝ≥0 → ℝ}
    (hf : ∀ T : ℝ≥0, BddAbove (f '' Set.Icc 0 T)) :
    ∀ T ≥ 0, BddAbove ((fun s : ℝ ↦ f s.toNNReal) '' Set.Icc 0 T) := by
  intro T hT
  have hT_eq : T = ((T.toNNReal : ℝ≥0) : ℝ) := (Real.coe_toNNReal T hT).symm
  rw [hT_eq, image_toNNReal_Icc]
  exact hf T.toNNReal

/-- Nonnegative-time scaled running supremum limit for `f, ψ : ℝ≥0 → ℝ` and `ℓ ≥ 0`. -/
theorem tendsto_nnRunningSup_div_psi {f ψ : ℝ≥0 → ℝ} {ℓ : ℝ}
    (hf : ∀ T : ℝ≥0, BddAbove (f '' Set.Icc 0 T))
    (hψ_mono : Monotone ψ) (hψ_pos : ∀ t > 0, 0 < ψ t) (hψ_top : Tendsto ψ atTop atTop)
    (hℓ : 0 ≤ ℓ) (htend : Tendsto (fun t : ℝ≥0 ↦ f t / ψ t) atTop (𝓝 ℓ)) :
    Tendsto (fun t : ℝ≥0 ↦ nnRunningSup f t / ψ t) atTop (𝓝 ℓ) := by
  obtain ⟨hmono', hpos', htop'⟩ := nn_scale_to_real_scale hψ_mono hψ_pos hψ_top
  have htend' : Tendsto (fun s : ℝ ↦ f s.toNNReal / ψ s.toNNReal) atTop (𝓝 ℓ) :=
    htend.comp tendsto_real_toNNReal_atTop
  have hres := tendsto_runningSup_div_psi (nn_bddAbove_to_real hf) hmono' hpos' htop' hℓ htend'
  have hcomp := hres.comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  simpa [Function.comp_def, nnRunningSup_eq_runningSup, Real.toNNReal_coe] using hcomp

/-- Nonnegative-time ratio limit `nnRunningSup f t / f t → 1` for `ℓ > 0`. -/
theorem tendsto_nnRunningSup_div_self {f ψ : ℝ≥0 → ℝ} {ℓ : ℝ}
    (hf : ∀ T : ℝ≥0, BddAbove (f '' Set.Icc 0 T))
    (hψ_mono : Monotone ψ) (hψ_pos : ∀ t > 0, 0 < ψ t) (hψ_top : Tendsto ψ atTop atTop)
    (hℓ : 0 < ℓ) (htend : Tendsto (fun t : ℝ≥0 ↦ f t / ψ t) atTop (𝓝 ℓ)) :
    Tendsto (fun t : ℝ≥0 ↦ nnRunningSup f t / f t) atTop (𝓝 1) := by
  have hsup := tendsto_nnRunningSup_div_psi hf hψ_mono hψ_pos hψ_top hℓ.le htend
  have hdiv : Tendsto (fun t : ℝ≥0 ↦ (nnRunningSup f t / ψ t) / (f t / ψ t)) atTop (𝓝 (ℓ / ℓ)) :=
    hsup.div htend hℓ.ne'
  rw [div_self hℓ.ne'] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with t ht
  exact div_div_div_cancel_right₀ (hψ_pos t ht).ne' (nnRunningSup f t) (f t)

/-- Nonnegative-time asymptotic limit for `nnRange (nnRunningSup f) t / ψ t` when `ℓ ≥ 0`. -/
theorem tendsto_nnRange_nnRunningSup_div_psi {f ψ : ℝ≥0 → ℝ} {ℓ : ℝ}
    (hf : ∀ T : ℝ≥0, BddAbove (f '' Set.Icc 0 T))
    (hψ_mono : Monotone ψ) (hψ_pos : ∀ t > 0, 0 < ψ t) (hψ_top : Tendsto ψ atTop atTop)
    (hℓ : 0 ≤ ℓ) (htend : Tendsto (fun t : ℝ≥0 ↦ f t / ψ t) atTop (𝓝 ℓ)) :
    Tendsto (fun t : ℝ≥0 ↦ nnRange (nnRunningSup f) t / ψ t) atTop (𝓝 ℓ) := by
  have hsup := tendsto_nnRunningSup_div_psi hf hψ_mono hψ_pos hψ_top hℓ htend
  have hbdd : ∀ T : ℝ≥0,
      BddAbove (nnRunningSup f '' Set.Icc 0 T) ∧ BddBelow (nnRunningSup f '' Set.Icc 0 T) := by
    intro T
    have hmono := monotone_nnRunningSup hf
    refine ⟨⟨nnRunningSup f T, ?_⟩, ⟨nnRunningSup f 0, ?_⟩⟩
    · rintro _ ⟨s, ⟨_, hsT⟩, rfl⟩
      exact hmono hsT
    · rintro _ ⟨s, ⟨hs0, _⟩, rfl⟩
      exact hmono hs0
  have hres := tendsto_nnRange_div_of_tendsto hbdd hψ_mono hψ_pos hψ_top hsup
  simpa [abs_of_nonneg hℓ] using hres

/-- Counterexample showing that the `ℓ > 0` condition in `tendsto_runningSup_div_self` cannot
be relaxed to `ℓ = 0` even when `f` is continuous and strictly positive on `[0, ∞)`: with
`ψ t = t + 1` and `f t = (t + 1)⁻¹`, `f t / ψ t → 0` while `runningSup f t / f t → +∞`. -/
theorem exists_counterexample_runningSup_div_self_zero :
    ∃ f ψ : ℝ → ℝ,
      ContinuousOn f (Set.Ici 0) ∧
      (∀ t ≥ 0, 0 < f t) ∧
      MonotoneOn ψ (Set.Ici 0) ∧
      (∀ t > 0, 0 < ψ t) ∧
      Tendsto ψ atTop atTop ∧
      Tendsto (fun t ↦ f t / ψ t) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ runningSup f t / f t) atTop atTop ∧
      ¬ Tendsto (fun t ↦ runningSup f t / f t) atTop (𝓝 1) := by
  refine ⟨fun t ↦ (t + 1)⁻¹, fun t ↦ t + 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (continuousOn_id.add continuousOn_const).inv₀ ?_
    intro t ht
    have ht0 : 0 ≤ t := ht
    dsimp
    linarith
  · intro t ht
    have hpos : 0 < t + 1 := by linarith
    exact inv_pos.mpr hpos
  · intro s _ t _ hst
    linarith
  · intro t ht
    linarith
  · exact tendsto_id.atTop_add tendsto_const_nhds
  · have hψ : Tendsto (fun t : ℝ ↦ t + 1) atTop atTop :=
      tendsto_id.atTop_add tendsto_const_nhds
    have hinv : Tendsto (fun t : ℝ ↦ (t + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hψ |>.congr (fun t ↦ by rw [one_div])
    simpa [div_eq_mul_inv] using hinv.mul hinv
  · have hsup_one : ∀ t ≥ 0, runningSup (fun s : ℝ ↦ (s + 1)⁻¹) t = 1 := by
      intro t ht
      have hne : ((fun s : ℝ ↦ (s + 1)⁻¹) '' Set.Icc 0 t).Nonempty :=
        ⟨(0 + 1)⁻¹, 0, ⟨le_rfl, ht⟩, rfl⟩
      refine le_antisymm (csSup_le hne ?_) ?_
      · rintro _ ⟨s, ⟨hs0, _⟩, rfl⟩
        exact inv_le_one_of_one_le₀ (by linarith)
      · have hba : BddAbove ((fun s : ℝ ↦ (s + 1)⁻¹) '' Set.Icc 0 t) :=
          ⟨1, by rintro _ ⟨s, ⟨hs0, _⟩, rfl⟩; exact inv_le_one_of_one_le₀ (by linarith)⟩
        simpa using le_runningSup (f := fun s : ℝ ↦ (s + 1)⁻¹) ⟨le_rfl, ht⟩ hba
    have hratio : Tendsto (fun t : ℝ ↦ t + 1) atTop atTop :=
      tendsto_id.atTop_add tendsto_const_nhds
    refine hratio.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [hsup_one t ht, one_div, inv_inv]
  · intro hlim
    have hsup_one : ∀ t ≥ 0, runningSup (fun s : ℝ ↦ (s + 1)⁻¹) t = 1 := by
      intro t ht
      have hne : ((fun s : ℝ ↦ (s + 1)⁻¹) '' Set.Icc 0 t).Nonempty :=
        ⟨(0 + 1)⁻¹, 0, ⟨le_rfl, ht⟩, rfl⟩
      refine le_antisymm (csSup_le hne ?_) ?_
      · rintro _ ⟨s, ⟨hs0, _⟩, rfl⟩
        exact inv_le_one_of_one_le₀ (by linarith)
      · have hba : BddAbove ((fun s : ℝ ↦ (s + 1)⁻¹) '' Set.Icc 0 t) :=
          ⟨1, by rintro _ ⟨s, ⟨hs0, _⟩, rfl⟩; exact inv_le_one_of_one_le₀ (by linarith)⟩
        simpa using le_runningSup (f := fun s : ℝ ↦ (s + 1)⁻¹) ⟨le_rfl, ht⟩ hba
    have hlt2 : ∀ᶠ t in atTop, runningSup (fun s : ℝ ↦ (s + 1)⁻¹) t / (t + 1)⁻¹ < 2 :=
      hlim (Iio_mem_nhds (by norm_num))
    obtain ⟨T, hT⟩ := eventually_atTop.mp (hlt2.and (eventually_ge_atTop 2))
    let t : ℝ := max T 2
    have ht0 := hT t (le_max_left _ _)
    have hge : 2 ≤ t := le_max_right _ _
    have hval : runningSup (fun s : ℝ ↦ (s + 1)⁻¹) t / (t + 1)⁻¹ = t + 1 := by
      rw [hsup_one t (by linarith), one_div, inv_inv]
    linarith [ht0.1]

/-! ### Discrete range, piecewise-linear interpolation, and nearest-neighbor walks -/

/-- Discrete range of a sequence `x : ℕ → ℤ` up to time `n`: the number of distinct sites
visited in `{0, …, n}`. -/
def discreteRange (x : ℕ → ℤ) (n : ℕ) : ℕ :=
  (Finset.image x (Finset.range (n + 1))).card

/-- Unfolding identity for `discreteRange`. -/
theorem discreteRange_def (x : ℕ → ℤ) (n : ℕ) :
    discreteRange x n = (Finset.image x (Finset.range (n + 1))).card :=
  rfl

/-- At `n = 0`, `discreteRange x 0 = 1`. -/
@[simp, grind =]
theorem discreteRange_zero (x : ℕ → ℤ) : discreteRange x 0 = 1 := by
  simp [discreteRange]

/-- The discrete range `discreteRange x` is nondecreasing in `n`. -/
theorem monotone_discreteRange (x : ℕ → ℤ) : Monotone (discreteRange x) := by
  intro m n hmn
  exact Finset.card_le_card (Finset.image_subset_image (Finset.range_mono (Nat.succ_le_succ hmn)))

/-- The discrete range `discreteRange x n` is always at least `1`. -/
theorem discreteRange_pos (x : ℕ → ℤ) (n : ℕ) : 0 < discreteRange x n := by
  rw [discreteRange, Finset.card_pos]
  exact ⟨x 0, Finset.mem_image_of_mem x (Finset.mem_range.mpr (Nat.succ_pos n))⟩

/-- Piecewise-linear interpolation of `x : ℕ → ℤ` on `[0, ∞)` obtained by connecting consecutive
values `(n, x n)` and `(n + 1, x (n + 1))`. -/
noncomputable def interpWalk (x : ℕ → ℤ) (t : ℝ) : ℝ :=
  (1 - (t - (⌊t⌋₊ : ℝ))) * (x ⌊t⌋₊ : ℝ) + (t - (⌊t⌋₊ : ℝ)) * (x (⌊t⌋₊ + 1) : ℝ)

/-- Unfolding identity for `interpWalk`. -/
theorem interpWalk_def (x : ℕ → ℤ) (t : ℝ) :
    interpWalk x t =
      (1 - (t - (⌊t⌋₊ : ℝ))) * (x ⌊t⌋₊ : ℝ) + (t - (⌊t⌋₊ : ℝ)) * (x (⌊t⌋₊ + 1) : ℝ) :=
  rfl

/-- At `t = 0`, `interpWalk x 0` equals `(x 0 : ℝ)`. -/
@[simp, grind =]
theorem interpWalk_zero (x : ℕ → ℤ) : interpWalk x 0 = (x 0 : ℝ) := by
  simp [interpWalk]

/-- At any integer time `n : ℕ`, `interpWalk x n` equals `(x n : ℝ)`. -/
@[simp, grind =]
theorem interpWalk_natCast (x : ℕ → ℤ) (n : ℕ) : interpWalk x (n : ℝ) = (x n : ℝ) := by
  simp [interpWalk]

/-- On each unit interval `[k, k + 1]`, `interpWalk x t` equals the affine interpolation between
`(x k : ℝ)` and `(x (k + 1) : ℝ)`. -/
theorem interpWalk_eq_on_Icc (x : ℕ → ℤ) {k : ℕ} {t : ℝ}
    (ht : t ∈ Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) :
    interpWalk x t =
      (1 - (t - (k : ℝ))) * (x k : ℝ) + (t - (k : ℝ)) * (x (k + 1) : ℝ) := by
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · rw [interpWalk_natCast]
    push_cast
    ring
  · have hfl : ⌊t⌋₊ = k := (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg k) ht.1)).mpr
      ⟨ht.1, by simpa using hlt⟩
    rw [interpWalk, hfl]

/-- The piecewise-linear interpolation `interpWalk x` is continuous on `[0, ∞)`. -/
theorem continuousOn_interpWalk (x : ℕ → ℤ) : ContinuousOn (interpWalk x) (Set.Ici 0) := by
  have hIcc : ∀ k : ℕ, ContinuousOn (interpWalk x) (Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := by
    intro k
    refine ContinuousOn.congr ?_ (fun t ht ↦ interpWalk_eq_on_Icc x ht)
    fun_prop
  intro t₀ ht₀
  by_cases h0 : t₀ = 0
  · subst h0
    have hmem : Set.Icc ((0 : ℕ) : ℝ) ((0 + 1 : ℕ) : ℝ) ∈ 𝓝[Set.Ici 0] 0 := by
      refine mem_nhdsWithin.mpr ⟨Set.Iio 1, isOpen_Iio, by norm_num, ?_⟩
      intro t ⟨ht_iio, ht_ici⟩
      exact ⟨by simpa using ht_ici, by simpa using ht_iio.le⟩
    exact (hIcc 0 0 ⟨by simp, by norm_num⟩).mono_of_mem_nhdsWithin hmem
  · have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀ (Ne.symm h0)
    let k := ⌊t₀⌋₊
    by_cases heq : (k : ℝ) = t₀
    · have hk_pos : 0 < k := by
        by_contra hk0
        have hk_eq0 : k = 0 := Nat.eq_zero_of_not_pos hk0
        rw [hk_eq0, Nat.cast_zero] at heq
        exact h0 heq.symm
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
      have heq' : ((m + 1 : ℕ) : ℝ) = t₀ := by simpa [hm] using heq
      have hU : ContinuousOn (interpWalk x)
          (Set.Icc (m : ℝ) ((m + 1 : ℕ) : ℝ) ∪ Set.Icc ((m + 1 : ℕ) : ℝ) ((m + 2 : ℕ) : ℝ)) :=
        (hIcc m).union_of_isClosed (hIcc (m + 1)) isClosed_Icc isClosed_Icc
      have hmem : Set.Icc (m : ℝ) ((m + 1 : ℕ) : ℝ) ∪
          Set.Icc ((m + 1 : ℕ) : ℝ) ((m + 2 : ℕ) : ℝ) ∈ 𝓝 t₀ := by
        rw [← heq']
        refine mem_nhds_iff.mpr ⟨Set.Ioo (m : ℝ) ((m + 2 : ℕ) : ℝ), ?_, isOpen_Ioo, ?_⟩
        · intro t ⟨htm, htm2⟩
          rcases le_total t ((m + 1 : ℕ) : ℝ) with hle | hle
          · exact Or.inl ⟨htm.le, hle⟩
          · exact Or.inr ⟨hle, htm2.le⟩
        · constructor <;> push_cast <;> linarith
      exact (hU.continuousAt hmem).continuousWithinAt
    · have hlt_k : (k : ℝ) < t₀ :=
        lt_of_le_of_ne (Nat.floor_le ht₀_pos.le) heq
      have hlt_k1 : t₀ < ((k + 1 : ℕ) : ℝ) := by
        simpa using Nat.lt_floor_add_one t₀
      have hmem : Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ) ∈ 𝓝 t₀ :=
        Icc_mem_nhds hlt_k hlt_k1
      exact ((hIcc k).continuousAt hmem).continuousWithinAt

private theorem image_range_nonempty (x : ℕ → ℤ) (n : ℕ) :
    (Finset.image x (Finset.range (n + 1))).Nonempty :=
  ⟨x 0, Finset.mem_image_of_mem x (Finset.mem_range.mpr (Nat.succ_pos n))⟩

/-- If `|x (n + 1) - x n| ≤ 1` for all `n`, then the set of explored sites up to time `n`
equals the contiguous integer interval `[m_n, M_n]`. -/
theorem image_range_eq_Icc {x : ℕ → ℤ} (hx : ∀ n, |x (n + 1) - x n| ≤ 1) (n : ℕ) :
    Finset.image x (Finset.range (n + 1)) =
      Finset.Icc
        ((Finset.image x (Finset.range (n + 1))).min'
          (Finset.Nonempty.image ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩ x))
        ((Finset.image x (Finset.range (n + 1))).max'
          (Finset.Nonempty.image ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩ x)) := by
  have hsub : ∀ k : ℕ, ∃ a b : ℤ,
      a ≤ b ∧ Finset.image x (Finset.range (k + 1)) = Finset.Icc a b := by
    intro k
    induction k with
    | zero =>
      refine ⟨x 0, x 0, le_rfl, ?_⟩
      ext z
      simp [Finset.range_one]
    | succ k ih =>
      obtain ⟨a, b, hab, hk⟩ := ih
      have hxk : x k ∈ Finset.Icc a b := by
        rw [← hk]
        exact Finset.mem_image_of_mem x (Finset.mem_range.mpr (Nat.lt_succ_self k))
      rw [Finset.mem_Icc] at hxk
      have hstep : |x (k + 1) - x k| ≤ 1 := hx k
      have hrange : Finset.image x (Finset.range (k + 2)) =
          insert (x (k + 1)) (Finset.image x (Finset.range (k + 1))) := by
        rw [Finset.range_add_one, Finset.image_insert]
      rw [hrange, hk]
      rcases abs_le.mp hstep with ⟨hlo, hhi⟩
      by_cases hge_a : a ≤ x (k + 1)
      · by_cases hle_b : x (k + 1) ≤ b
        · refine ⟨a, b, hab, Finset.insert_eq_of_mem (Finset.mem_Icc.mpr ⟨hge_a, hle_b⟩)⟩
        · push Not at hle_b
          have hxb : x (k + 1) = b + 1 := by omega
          refine ⟨a, b + 1, by omega, ?_⟩
          rw [hxb]
          ext z
          simp only [Finset.mem_insert, Finset.mem_Icc]
          omega
      · push Not at hge_a
        have hxa : x (k + 1) = a - 1 := by omega
        refine ⟨a - 1, b, by omega, ?_⟩
        rw [hxa]
        ext z
        simp only [Finset.mem_insert, Finset.mem_Icc]
        omega
  obtain ⟨a, b, hab, heq⟩ := hsub n
  have hmin : (Finset.image x (Finset.range (n + 1))).min' (image_range_nonempty x n) = a := by
    refine le_antisymm ?_ ?_
    · exact Finset.min'_le _ a (by rw [heq]; exact Finset.mem_Icc.mpr ⟨le_rfl, hab⟩)
    · have hmem : (Finset.image x (Finset.range (n + 1))).min' (image_range_nonempty x n) ∈
          Finset.Icc a b := heq ▸ Finset.min'_mem _ (image_range_nonempty x n)
      exact (Finset.mem_Icc.mp hmem).1
  have hmax : (Finset.image x (Finset.range (n + 1))).max' (image_range_nonempty x n) = b := by
    refine le_antisymm ?_ ?_
    · have hmem : (Finset.image x (Finset.range (n + 1))).max' (image_range_nonempty x n) ∈
          Finset.Icc a b := heq ▸ Finset.max'_mem _ (image_range_nonempty x n)
      exact (Finset.mem_Icc.mp hmem).2
    · exact Finset.le_max' _ b (by rw [heq]; exact Finset.mem_Icc.mpr ⟨hab, le_rfl⟩)
  change Finset.image x (Finset.range (n + 1)) =
    Finset.Icc ((Finset.image x (Finset.range (n + 1))).min' (image_range_nonempty x n))
      ((Finset.image x (Finset.range (n + 1))).max' (image_range_nonempty x n))
  rw [hmin, hmax, heq]

/-- For a sequence with nearest-neighbor steps `|x (n + 1) - x n| ≤ 1`,
`(discreteRange x n : ℤ) = M_n - m_n + 1` where `M_n` and `m_n` are the running maximum and
minimum of `{x 0, …, x n}`. -/
theorem discreteRange_eq_max_sub_min_add_one {x : ℕ → ℤ} (hx : ∀ n, |x (n + 1) - x n| ≤ 1)
    (n : ℕ) :
    (discreteRange x n : ℤ) =
      (Finset.image x (Finset.range (n + 1))).max'
          (Finset.Nonempty.image ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩ x) -
        (Finset.image x (Finset.range (n + 1))).min'
          (Finset.Nonempty.image ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩ x) + 1 := by
  have him := image_range_eq_Icc hx n
  have hle : (Finset.image x (Finset.range (n + 1))).min' (image_range_nonempty x n) ≤
      (Finset.image x (Finset.range (n + 1))).max' (image_range_nonempty x n) :=
    Finset.min'_le _ _ (Finset.max'_mem _ _)
  have hcard : (Finset.image x (Finset.range (n + 1))).card =
      (Finset.Icc
        ((Finset.image x (Finset.range (n + 1))).min'
          (Finset.Nonempty.image ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩ x))
        ((Finset.image x (Finset.range (n + 1))).max'
          (Finset.Nonempty.image ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩ x))).card :=
    congrArg Finset.card him
  rw [discreteRange, hcard, Int.card_Icc, Int.toNat_of_nonneg (by omega)]
  ring

/-- Comparison between the continuous-time range of `interpWalk x` and the discrete range:
`|contRange (interpWalk x) t - (discreteRange x ⌊t⌋₊ : ℝ)| ≤ 1` for all `t ≥ 0` (hence `≤ 2`). -/
theorem abs_contRange_interpWalk_sub_discreteRange_le {x : ℕ → ℤ}
    (hx : ∀ n, |x (n + 1) - x n| ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    |contRange (interpWalk x) t - (discreteRange x ⌊t⌋₊ : ℝ)| ≤ 1 := by
  let n : ℕ := ⌊t⌋₊
  let S := Finset.image x (Finset.range (n + 1))
  let m : ℤ := S.min' (image_range_nonempty x n)
  let M : ℤ := S.max' (image_range_nonempty x n)
  have hba : BddAbove (interpWalk x '' Set.Icc 0 t) :=
    (bddAbove_bddBelow_Icc_of_continuousOn (continuousOn_interpWalk x) t ht).1
  have hbb : BddBelow (interpWalk x '' Set.Icc 0 t) :=
    (bddAbove_bddBelow_Icc_of_continuousOn (continuousOn_interpWalk x) t ht).2
  have hne : (interpWalk x '' Set.Icc 0 t).Nonempty := ⟨interpWalk x 0, 0, ⟨le_rfl, ht⟩, rfl⟩
  have hM_mem : (M : ℝ) ∈ interpWalk x '' Set.Icc 0 t := by
    have hmem := Finset.max'_mem S (image_range_nonempty x n)
    obtain ⟨k, hk_range, hxk⟩ := Finset.mem_image.mp hmem
    have hk_le_n : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_range)
    have hk_le_t : (k : ℝ) ≤ t := le_trans (Nat.cast_le.mpr hk_le_n) (Nat.floor_le ht)
    refine ⟨(k : ℝ), ⟨Nat.cast_nonneg k, hk_le_t⟩, ?_⟩
    rw [interpWalk_natCast, hxk]
  have hm_mem : (m : ℝ) ∈ interpWalk x '' Set.Icc 0 t := by
    have hmem := Finset.min'_mem S (image_range_nonempty x n)
    obtain ⟨k, hk_range, hxk⟩ := Finset.mem_image.mp hmem
    have hk_le_n : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_range)
    have hk_le_t : (k : ℝ) ≤ t := le_trans (Nat.cast_le.mpr hk_le_n) (Nat.floor_le ht)
    refine ⟨(k : ℝ), ⟨Nat.cast_nonneg k, hk_le_t⟩, ?_⟩
    rw [interpWalk_natCast, hxk]
  have hsup_ge : (M : ℝ) ≤ sSup (interpWalk x '' Set.Icc 0 t) := le_csSup hba hM_mem
  have hinf_le : sInf (interpWalk x '' Set.Icc 0 t) ≤ (m : ℝ) := csInf_le hbb hm_mem
  have hs_bounds : ∀ s ∈ Set.Icc 0 t,
      (m : ℝ) - 1 ≤ interpWalk x s ∧ interpWalk x s ≤ (M : ℝ) + 1 := by
    intro s ⟨hs0, hst⟩
    let k := ⌊s⌋₊
    have hk_le_s : (k : ℝ) ≤ s := Nat.floor_le hs0
    have hs_lt_k1 : s < ((k + 1 : ℕ) : ℝ) := by simpa using Nat.lt_floor_add_one s
    have hk_le_n : k ≤ n := Nat.floor_mono hst
    have hθ0 : 0 ≤ s - (k : ℝ) := sub_nonneg.mpr hk_le_s
    have hθ1 : s - (k : ℝ) ≤ 1 := by push_cast at hs_lt_k1; linarith
    have hxk_mem : x k ∈ S :=
      Finset.mem_image_of_mem x (Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le_n))
    have hxk_lo : (m : ℝ) ≤ (x k : ℝ) := Int.cast_le.mpr (Finset.min'_le S (x k) hxk_mem)
    have hxk_hi : (x k : ℝ) ≤ (M : ℝ) := Int.cast_le.mpr (Finset.le_max' S (x k) hxk_mem)
    have hstep_abs : |(x (k + 1) : ℝ) - (x k : ℝ)| ≤ 1 := by
      have hz := hx k
      exact_mod_cast hz
    have hxk1_lo : (m : ℝ) - 1 ≤ (x (k + 1) : ℝ) := by
      linarith [(abs_le.mp hstep_abs).1]
    have hxk1_hi : (x (k + 1) : ℝ) ≤ (M : ℝ) + 1 := by
      linarith [(abs_le.mp hstep_abs).2]
    have hm1 : (m : ℝ) - 1 ≤ (x k : ℝ) := by linarith
    have hM1 : (x k : ℝ) ≤ (M : ℝ) + 1 := by linarith
    have heq : interpWalk x s =
        (1 - (s - (k : ℝ))) * (x k : ℝ) + (s - (k : ℝ)) * (x (k + 1) : ℝ) := by
      rw [interpWalk]
    rw [heq]
    constructor
    · nlinarith
    · nlinarith
  have hsup_le : sSup (interpWalk x '' Set.Icc 0 t) ≤ (M : ℝ) + 1 := by
    refine csSup_le hne ?_
    rintro _ ⟨s, hs, rfl⟩
    exact (hs_bounds s hs).2
  have hinf_ge : (m : ℝ) - 1 ≤ sInf (interpWalk x '' Set.Icc 0 t) := by
    refine le_csInf hne ?_
    rintro _ ⟨s, hs, rfl⟩
    exact (hs_bounds s hs).1
  have hcard : (discreteRange x n : ℝ) = (M : ℝ) - (m : ℝ) + 1 := by
    exact_mod_cast discreteRange_eq_max_sub_min_add_one hx n
  have hlow : (discreteRange x n : ℝ) - 1 ≤ contRange (interpWalk x) t := by
    rw [contRange, hcard]
    linarith
  have hhigh : contRange (interpWalk x) t ≤ (discreteRange x n : ℝ) + 1 := by
    rw [contRange, hcard]
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem tendsto_natFloor_atTop : Tendsto (fun t : ℝ ↦ ⌊t⌋₊) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro N
  refine ⟨(N : ℝ), fun t ht ↦ Nat.le_floor ht⟩

private theorem tendsto_natFloor_div_id :
    Tendsto (fun t : ℝ ↦ (⌊t⌋₊ : ℝ) / t) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_gt_atTop (max 1 (1 / ε))] with t ht
  have ht1 : 1 < t := lt_of_le_of_lt (le_max_left _ _) ht
  have ht_pos : 0 < t := zero_lt_one.trans ht1
  have ht_inv : 1 / ε < t := lt_of_le_of_lt (le_max_right _ _) ht
  have h1 : t - 1 < (⌊t⌋₊ : ℝ) := Nat.sub_one_lt_floor t
  have h2 : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht_pos.le
  have hdiv_le : (⌊t⌋₊ : ℝ) / t ≤ 1 := (div_le_one ht_pos).mpr h2
  have hdiv_gt : 1 - 1 / t < (⌊t⌋₊ : ℝ) / t := by
    have : 1 - 1 / t = (t - 1) / t := by field_simp [ht_pos.ne']
    rw [this]
    exact div_lt_div_of_pos_right h1 ht_pos
  have hinv_lt : 1 / t < ε := (one_div_lt hε ht_pos).mp ht_inv
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hdiv_le)]
  linarith

/-- Equivalence between the discrete scaled range limit and the continuous scaled range limit
of the piecewise-linear interpolation `interpWalk x`. -/
theorem tendsto_discreteRange_div_iff_tendsto_contRange_interpWalk {x : ℕ → ℤ}
    (hx : ∀ n, |x (n + 1) - x n| ≤ 1) {L : ℝ} :
    Tendsto (fun n : ℕ ↦ (discreteRange x n : ℝ) / (n : ℝ)) atTop (𝓝 L) ↔
      Tendsto (fun t : ℝ ↦ contRange (interpWalk x) t / t) atTop (𝓝 L) := by
  constructor
  · intro hdisc
    have hcomp : Tendsto (fun t : ℝ ↦ (discreteRange x ⌊t⌋₊ : ℝ) / (⌊t⌋₊ : ℝ)) atTop (𝓝 L) :=
      hdisc.comp tendsto_natFloor_atTop
    have hmul : Tendsto (fun t : ℝ ↦
        ((discreteRange x ⌊t⌋₊ : ℝ) / (⌊t⌋₊ : ℝ)) * ((⌊t⌋₊ : ℝ) / t)) atTop (𝓝 (L * 1)) :=
      hcomp.mul tendsto_natFloor_div_id
    rw [mul_one] at hmul
    have hdisc_t : Tendsto (fun t : ℝ ↦ (discreteRange x ⌊t⌋₊ : ℝ) / t) atTop (𝓝 L) := by
      refine hmul.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have hfl_pos : (0 : ℝ) < (⌊t⌋₊ : ℝ) := by
        have hfl1 : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by exact_mod_cast ht)
        exact_mod_cast hfl1
      field_simp [hfl_pos.ne']
    have hzero : Tendsto (fun t : ℝ ↦
        (contRange (interpWalk x) t - (discreteRange x ⌊t⌋₊ : ℝ)) / t) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg ht]
      exact div_le_div_of_nonneg_right (abs_contRange_interpWalk_sub_discreteRange_le hx ht) ht
    have hsum := hdisc_t.add hzero
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with _ _
    ring
  · intro hcont
    have hcomp : Tendsto (fun n : ℕ ↦ contRange (interpWalk x) (n : ℝ) / (n : ℝ)) atTop (𝓝 L) :=
      hcont.comp tendsto_natCast_atTop_atTop
    have hzero : Tendsto (fun n : ℕ ↦
        ((discreteRange x n : ℝ) - contRange (interpWalk x) (n : ℝ)) / (n : ℝ)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_
        (((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id).comp
          tendsto_natCast_atTop_atTop)
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hn0, abs_sub_comm]
      have hle := abs_contRange_interpWalk_sub_discreteRange_le hx hn0
      rw [Nat.floor_natCast] at hle
      exact div_le_div_of_nonneg_right hle hn0
    have hsum := hcomp.add hzero
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    ring

/-- Discrete range limit theorem for nearest-neighbor walks on `ℤ`: if `|x (n + 1) - x n| ≤ 1`
for all `n` and `x n / n → ℓ`, then `discreteRange x n / n → |ℓ|`. -/
theorem tendsto_discreteRange_div_of_tendsto {x : ℕ → ℤ} {ℓ : ℝ}
    (hx : ∀ n, |x (n + 1) - x n| ≤ 1)
    (htend : Tendsto (fun n : ℕ ↦ (x n : ℝ) / (n : ℝ)) atTop (𝓝 ℓ)) :
    Tendsto (fun n : ℕ ↦ (discreteRange x n : ℝ) / (n : ℝ)) atTop (𝓝 |ℓ|) := by
  have hinterp_diff : ∀ t ≥ 0, |interpWalk x t - (x ⌊t⌋₊ : ℝ)| ≤ 1 := by
    intro t ht
    let k := ⌊t⌋₊
    have hθ0 : 0 ≤ t - (k : ℝ) := sub_nonneg.mpr (Nat.floor_le ht)
    have hθ1 : t - (k : ℝ) ≤ 1 := by
      have hlt : t < ((k + 1 : ℕ) : ℝ) := by simpa using Nat.lt_floor_add_one t
      push_cast at hlt
      linarith
    have hstep : |(x (k + 1) : ℝ) - (x k : ℝ)| ≤ 1 := by
      have hz := hx k
      exact_mod_cast hz
    have heq : interpWalk x t - (x k : ℝ) = (t - (k : ℝ)) * ((x (k + 1) : ℝ) - (x k : ℝ)) := by
      rw [interpWalk]
      ring
    rw [heq, abs_mul, abs_of_nonneg hθ0]
    exact (mul_le_mul hθ1 hstep (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hcomp : Tendsto (fun t : ℝ ↦ (x ⌊t⌋₊ : ℝ) / (⌊t⌋₊ : ℝ)) atTop (𝓝 ℓ) :=
    htend.comp tendsto_natFloor_atTop
  have hmul : Tendsto (fun t : ℝ ↦
      ((x ⌊t⌋₊ : ℝ) / (⌊t⌋₊ : ℝ)) * ((⌊t⌋₊ : ℝ) / t)) atTop (𝓝 (ℓ * 1)) :=
    hcomp.mul tendsto_natFloor_div_id
  rw [mul_one] at hmul
  have hx_t : Tendsto (fun t : ℝ ↦ (x ⌊t⌋₊ : ℝ) / t) atTop (𝓝 ℓ) := by
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have hfl_pos : (0 : ℝ) < (⌊t⌋₊ : ℝ) := by
      have hfl1 : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by exact_mod_cast ht)
      exact_mod_cast hfl1
    field_simp [hfl_pos.ne']
  have hzero : Tendsto (fun t : ℝ ↦ (interpWalk x t - (x ⌊t⌋₊ : ℝ)) / t) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg ht]
    exact div_le_div_of_nonneg_right (hinterp_diff t ht) ht
  have hinterp_tend : Tendsto (fun t : ℝ ↦ interpWalk x t / t) atTop (𝓝 ℓ) := by
    have hsum := hx_t.add hzero
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with _ _
    ring
  have hcont_range : Tendsto (fun t : ℝ ↦ contRange (interpWalk x) t / t) atTop (𝓝 |ℓ|) :=
    tendsto_contRange_div_id_of_tendsto
      (bddAbove_bddBelow_Icc_of_continuousOn (continuousOn_interpWalk x)) hinterp_tend
  exact (tendsto_discreteRange_div_iff_tendsto_contRange_interpWalk hx).mpr hcont_range

end Papers.arxiv_2308_11109
