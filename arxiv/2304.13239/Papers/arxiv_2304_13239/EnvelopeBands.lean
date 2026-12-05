module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mitchell Rimerman, Nate Strawn, "Numerical
   Approximation of Andrews Plots with Optimal Spatial-Spectral Smoothing", arXiv:2304.13239,
   https://arxiv.org/abs/2304.13239. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.AddCircle.Algebra
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Topology.ContinuousMap.Ordered

/-!
# Convex Hull Preservation and Envelope Bands for Andrews Plots

This module formalizes the convex-hull and envelope-band results of Rimerman and Strawn,
*Numerical Approximation of Andrews Plots with Optimal Spatial-Spectral Smoothing*
(`arXiv:2304.13239`, `numericalAndrews.tex`), using standard Lean axioms:

1. **Convex hull preservation (`linearIsometry_image_convexHull`,
   `linearMap_image_convexHull_range`)**: real linear maps and linear isometries preserve convex
   hulls of sets and finite indexed families.
2. **Envelope functions and `L²` a.e. band containment (`lowerEnvelopeFun`, `upperEnvelopeFun`,
   `lowerEnvelopeLp`, `upperEnvelopeLp`, `mem_convexHull_range_lp_ae_envelope`)**: pointwise lower
   and upper envelopes of a finite family `f : Fin n → Lp ℝ 2 μ` (`0 < n`) lie in `Lp ℝ 2 μ` and
   almost everywhere bracket every element of `convexHull ℝ (Set.range f)`.
3. **Continuous `AddCircle.Sobolev 1 1` and `[0, 1]` pointwise bands (`lowerEnvelopeSobolev`,
   `upperEnvelopeSobolev`, `mem_convexHull_range_sobolev_envelope`,
   `andrewsPlot_convexHull_in_envelope_bands`,
   `andrewsPlot_isometry_convexHull_in_envelope_bands`)**: for `AddCircle.Sobolev 1 1`
   representatives and linear or `L²`-isometric Andrews embeddings, the convex hull of data
   points maps into both the `L²` a.e. envelope band and the continuous pointwise envelope band
   on `AddCircle (1 : ℝ)` and `[0, 1]`.
4. **Non-vacuity and sharpness (`envelopeBands_witness`)**: concrete `d = 2, n = 2` `L²`-isometric
   Andrews plot witness exhibiting strict interior band containment and strict violation outside.
-/

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped ENNReal InnerProductSpace Real

namespace Papers.arxiv_2304_13239

local instance instFactZeroLtOneEnvelopeBands : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem convex_Icc_real {l u x₁ x₂ a b : ℝ} (h₁ : l ≤ x₁ ∧ x₁ ≤ u)
    (h₂ : l ≤ x₂ ∧ x₂ ≤ u) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    l ≤ a * x₁ + b * x₂ ∧ a * x₁ + b * x₂ ≤ u := by
  have h1l := mul_le_mul_of_nonneg_left h₁.1 ha
  have h2l := mul_le_mul_of_nonneg_left h₂.1 hb
  have h1u := mul_le_mul_of_nonneg_left h₁.2 ha
  have h2u := mul_le_mul_of_nonneg_left h₂.2 hb
  have hl : a * l + b * l = l := by rw [← add_mul, hab, one_mul]
  have hu : a * u + b * u = u := by rw [← add_mul, hab, one_mul]
  exact ⟨by linarith, by linarith⟩

/-! ### 1. Convex Hull Preservation Under Linear Maps and Isometries -/

section ConvexHullPreservation

/-- Any real linear isometry preserves convex hulls. -/
theorem linearIsometry_image_convexHull {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] [Module ℝ E] [Module ℝ F] (Φ : E →ₗᵢ[ℝ] F) (S : Set E) :
    Φ '' convexHull ℝ S = convexHull ℝ (Φ '' S) :=
  Φ.toLinearMap.image_convexHull S

/-- Any real linear map sends the convex hull of an indexed family `x : Fin n → E` to the
convex hull of the mapped family `Φ ∘ x`. -/
theorem linearMap_image_convexHull_range {E F : Type*} [AddCommMonoid E] [AddCommMonoid F]
    [Module ℝ E] [Module ℝ F] {n : ℕ} (Φ : E →ₗ[ℝ] F) (x : Fin n → E) :
    Φ '' convexHull ℝ (Set.range x) = convexHull ℝ (Set.range (Φ ∘ x)) := by
  rw [Φ.image_convexHull, ← Set.range_comp]

/-- Any real linear isometry sends the convex hull of an indexed family `x : Fin n → E` to the
convex hull of `Φ ∘ x`. -/
theorem linearIsometry_image_convexHull_range {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] [Module ℝ E] [Module ℝ F] {n : ℕ} (Φ : E →ₗᵢ[ℝ] F)
    (x : Fin n → E) :
    Φ '' convexHull ℝ (Set.range x) = convexHull ℝ (Set.range (Φ ∘ x)) :=
  linearMap_image_convexHull_range Φ.toLinearMap x

/-- A real linear map sends any point in `convexHull ℝ (Set.range x)` into
`convexHull ℝ (Set.range (Φ ∘ x))`. -/
theorem linearMap_mem_convexHull_range {E F : Type*} [AddCommMonoid E] [AddCommMonoid F]
    [Module ℝ E] [Module ℝ F] {n : ℕ} (Φ : E →ₗ[ℝ] F) {x : Fin n → E} {y : E}
    (hy : y ∈ convexHull ℝ (Set.range x)) :
    Φ y ∈ convexHull ℝ (Set.range (Φ ∘ x)) := by
  rw [← linearMap_image_convexHull_range Φ x]
  exact ⟨y, hy, rfl⟩

end ConvexHullPreservation

/-! ### 2. Pointwise Lower and Upper Envelope Functions -/

section PointwiseEnvelopes

/-- Pointwise lower envelope `t ↦ min {f i t}` of a nonempty finite family of real-valued
functions. -/
def lowerEnvelopeFun {α : Type*} {n : ℕ} (hn : 0 < n) (f : Fin n → α → ℝ) (t : α) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)) fun i ↦ f i t

/-- Pointwise upper envelope `t ↦ max {f i t}` of a nonempty finite family of real-valued
functions. -/
def upperEnvelopeFun {α : Type*} {n : ℕ} (hn : 0 < n) (f : Fin n → α → ℝ) (t : α) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)) fun i ↦ f i t

/-- Definitional unfolding of `lowerEnvelopeFun`. -/
theorem lowerEnvelopeFun_def {α : Type*} {n : ℕ} (hn : 0 < n) (f : Fin n → α → ℝ) :
    lowerEnvelopeFun hn f = fun t ↦
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
        fun i ↦ f i t := by
  unfold lowerEnvelopeFun; rfl

/-- Definitional unfolding of `upperEnvelopeFun`. -/
theorem upperEnvelopeFun_def {α : Type*} {n : ℕ} (hn : 0 < n) (f : Fin n → α → ℝ) :
    upperEnvelopeFun hn f = fun t ↦
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
        fun i ↦ f i t := by
  unfold upperEnvelopeFun; rfl

/-- Pointwise evaluation of `lowerEnvelopeFun`. -/
@[simp]
theorem lowerEnvelopeFun_apply {α : Type*} {n : ℕ} (hn : 0 < n) (f : Fin n → α → ℝ) (t : α) :
    lowerEnvelopeFun hn f t =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
        fun i ↦ f i t := by
  unfold lowerEnvelopeFun; rfl

/-- Pointwise evaluation of `upperEnvelopeFun`. -/
@[simp]
theorem upperEnvelopeFun_apply {α : Type*} {n : ℕ} (hn : 0 < n) (f : Fin n → α → ℝ) (t : α) :
    upperEnvelopeFun hn f t =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
        fun i ↦ f i t := by
  unfold upperEnvelopeFun; rfl

/-- Every family member `f i` dominates `lowerEnvelopeFun hn f` pointwise. -/
theorem lowerEnvelopeFun_le {α : Type*} {n : ℕ} (hn : 0 < n) (f : Fin n → α → ℝ) (i : Fin n)
    (t : α) :
    lowerEnvelopeFun hn f t ≤ f i t := by
  rw [lowerEnvelopeFun_apply]
  exact Finset.inf'_le (fun j ↦ f j t) (Finset.mem_univ i)

/-- `upperEnvelopeFun hn f` dominates every family member `f i` pointwise. -/
theorem le_upperEnvelopeFun {α : Type*} {n : ℕ} (hn : 0 < n) (f : Fin n → α → ℝ) (i : Fin n)
    (t : α) :
    f i t ≤ upperEnvelopeFun hn f t := by
  rw [upperEnvelopeFun_apply]
  exact Finset.le_sup' (fun j ↦ f j t) (Finset.mem_univ i)

/-- Characterization of lower bounds on `lowerEnvelopeFun hn f t`. -/
theorem le_lowerEnvelopeFun_iff {α : Type*} {n : ℕ} (hn : 0 < n) (f : Fin n → α → ℝ) (t : α)
    (c : ℝ) :
    c ≤ lowerEnvelopeFun hn f t ↔ ∀ i : Fin n, c ≤ f i t := by
  simp [Finset.le_inf'_iff]

/-- Characterization of upper bounds on `upperEnvelopeFun hn f t`. -/
theorem upperEnvelopeFun_le_iff {α : Type*} {n : ℕ} (hn : 0 < n) (f : Fin n → α → ℝ) (t : α)
    (c : ℝ) :
    upperEnvelopeFun hn f t ≤ c ↔ ∀ i : Fin n, f i t ≤ c := by
  simp [Finset.sup'_le_iff]

/-- The lower envelope is pointwise at most the upper envelope. -/
theorem lowerEnvelopeFun_le_upperEnvelopeFun {α : Type*} {n : ℕ} (hn : 0 < n)
    (f : Fin n → α → ℝ) (t : α) :
    lowerEnvelopeFun hn f t ≤ upperEnvelopeFun hn f t := by
  obtain ⟨i⟩ := Fin.pos_iff_nonempty.mp hn
  exact (lowerEnvelopeFun_le hn f i t).trans (le_upperEnvelopeFun hn f i t)

/-- Pointwise absolute-value bound for `lowerEnvelopeFun` by the sum of `|f i t|`. -/
theorem abs_lowerEnvelopeFun_le_sum {α : Type*} {n : ℕ} (hn : 0 < n) (f : Fin n → α → ℝ)
    (t : α) :
    |lowerEnvelopeFun hn f t| ≤ ∑ i : Fin n, |f i t| := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf'
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)) (fun j ↦ f j t)
  rw [lowerEnvelopeFun_apply, hi]
  exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (f j t)) (Finset.mem_univ i)

/-- Pointwise absolute-value bound for `upperEnvelopeFun` by the sum of `|f i t|`. -/
theorem abs_upperEnvelopeFun_le_sum {α : Type*} {n : ℕ} (hn : 0 < n) (f : Fin n → α → ℝ)
    (t : α) :
    |upperEnvelopeFun hn f t| ≤ ∑ i : Fin n, |f i t| := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup'
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)) (fun j ↦ f j t)
  rw [upperEnvelopeFun_apply, hi]
  exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (f j t)) (Finset.mem_univ i)

/-- Every function in `convexHull ℝ (Set.range f)` lies pointwise between `lowerEnvelopeFun`
and `upperEnvelopeFun`. -/
theorem mem_lower_upper_of_mem_convexHull {α : Type*} {n : ℕ} (hn : 0 < n)
    {f : Fin n → α → ℝ} {g : α → ℝ} (hg : g ∈ convexHull ℝ (Set.range f)) (t : α) :
    lowerEnvelopeFun hn f t ≤ g t ∧ g t ≤ upperEnvelopeFun hn f t := by
  let S : Set (α → ℝ) :=
    {h | ∀ s, lowerEnvelopeFun hn f s ≤ h s ∧ h s ≤ upperEnvelopeFun hn f s}
  have hrange : Set.range f ⊆ S := by
    rintro _ ⟨i, rfl⟩ s
    exact ⟨lowerEnvelopeFun_le hn f i s, le_upperEnvelopeFun hn f i s⟩
  have hconv : Convex ℝ S := by
    intro h₁ hh₁ h₂ hh₂ a b ha hb hab s
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact convex_Icc_real (hh₁ s) (hh₂ s) ha hb hab
  exact convexHull_min hrange hconv hg t

end PointwiseEnvelopes

/-! ### 3. `L²` Envelope Functions and Almost-Everywhere Containment -/

section LpEnvelopes

private theorem aestronglyMeasurable_finset_inf' {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {n : ℕ} (s : Finset (Fin n)) (hs : s.Nonempty) (f : Fin n → α → ℝ)
    (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) μ) :
    AEStronglyMeasurable (fun t ↦ s.inf' hs fun i ↦ f i t) μ := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i =>
    simpa using hf i (Finset.mem_singleton_self i)
  | cons i s hi hs ih =>
    have h1 : AEStronglyMeasurable (f i) μ := hf i (Finset.mem_cons_self i s)
    have h2 : AEStronglyMeasurable (fun t ↦ s.inf' hs fun j ↦ f j t) μ :=
      ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj)
    have heq : (fun t ↦ (Finset.cons i s hi).inf' (Finset.cons_nonempty hi) fun j ↦ f j t) =
        f i ⊓ fun t ↦ s.inf' hs fun j ↦ f j t := by
      ext t; exact Finset.inf'_cons hs _
    rw [heq]
    exact h1.inf h2

private theorem aestronglyMeasurable_finset_sup' {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {n : ℕ} (s : Finset (Fin n)) (hs : s.Nonempty) (f : Fin n → α → ℝ)
    (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) μ) :
    AEStronglyMeasurable (fun t ↦ s.sup' hs fun i ↦ f i t) μ := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i =>
    simpa using hf i (Finset.mem_singleton_self i)
  | cons i s hi hs ih =>
    have h1 : AEStronglyMeasurable (f i) μ := hf i (Finset.mem_cons_self i s)
    have h2 : AEStronglyMeasurable (fun t ↦ s.sup' hs fun j ↦ f j t) μ :=
      ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj)
    have heq : (fun t ↦ (Finset.cons i s hi).sup' (Finset.cons_nonempty hi) fun j ↦ f j t) =
        f i ⊔ fun t ↦ s.sup' hs fun j ↦ f j t := by
      ext t; exact Finset.sup'_cons hs _
    rw [heq]
    exact h1.sup h2

private theorem memLp_finset_sum_abs {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {n : ℕ} (s : Finset (Fin n)) (f : Fin n → Lp ℝ 2 μ) :
    MemLp (fun t ↦ ∑ i ∈ s, |f i t|) 2 μ := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp
  | @insert i s hi ih =>
    have heq : (fun t ↦ ∑ j ∈ insert i s, |f j t|) =
        (fun t ↦ |f i t|) + fun t ↦ ∑ j ∈ s, |f j t| := by
      ext t; simp [Finset.sum_insert hi]
    rw [heq]
    exact (Lp.memLp (f i)).norm.add ih

/-- The pointwise lower envelope of `f : Fin n → Lp ℝ 2 μ` (`0 < n`) belongs to `Lp ℝ 2 μ`. -/
theorem memLp_lowerEnvelopeFun {α : Type*} [MeasurableSpace α] {μ : Measure α} {n : ℕ}
    (hn : 0 < n) (f : Fin n → Lp ℝ 2 μ) :
    MemLp (lowerEnvelopeFun hn fun i ↦ ⇑(f i)) 2 μ := by
  have hae : AEStronglyMeasurable (lowerEnvelopeFun hn fun i ↦ ⇑(f i)) μ := by
    rw [lowerEnvelopeFun_def]
    exact aestronglyMeasurable_finset_inf' Finset.univ _ _ fun i _ ↦ Lp.aestronglyMeasurable (f i)
  refine MemLp.mono' (memLp_finset_sum_abs Finset.univ f) hae (Eventually.of_forall fun t ↦ ?_)
  simpa [Real.norm_eq_abs] using abs_lowerEnvelopeFun_le_sum hn (fun i ↦ ⇑(f i)) t

/-- The pointwise upper envelope of `f : Fin n → Lp ℝ 2 μ` (`0 < n`) belongs to `Lp ℝ 2 μ`. -/
theorem memLp_upperEnvelopeFun {α : Type*} [MeasurableSpace α] {μ : Measure α} {n : ℕ}
    (hn : 0 < n) (f : Fin n → Lp ℝ 2 μ) :
    MemLp (upperEnvelopeFun hn fun i ↦ ⇑(f i)) 2 μ := by
  have hae : AEStronglyMeasurable (upperEnvelopeFun hn fun i ↦ ⇑(f i)) μ := by
    rw [upperEnvelopeFun_def]
    exact aestronglyMeasurable_finset_sup' Finset.univ _ _ fun i _ ↦ Lp.aestronglyMeasurable (f i)
  refine MemLp.mono' (memLp_finset_sum_abs Finset.univ f) hae (Eventually.of_forall fun t ↦ ?_)
  simpa [Real.norm_eq_abs] using abs_upperEnvelopeFun_le_sum hn (fun i ↦ ⇑(f i)) t

/-- Lower envelope element in `Lp ℝ 2 μ` of a nonempty finite family `f : Fin n → Lp ℝ 2 μ`. -/
def lowerEnvelopeLp {α : Type*} [MeasurableSpace α] {μ : Measure α} {n : ℕ} (hn : 0 < n)
    (f : Fin n → Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  (memLp_lowerEnvelopeFun hn f).toLp (lowerEnvelopeFun hn fun i ↦ ⇑(f i))

/-- Upper envelope element in `Lp ℝ 2 μ` of a nonempty finite family `f : Fin n → Lp ℝ 2 μ`. -/
def upperEnvelopeLp {α : Type*} [MeasurableSpace α] {μ : Measure α} {n : ℕ} (hn : 0 < n)
    (f : Fin n → Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  (memLp_upperEnvelopeFun hn f).toLp (upperEnvelopeFun hn fun i ↦ ⇑(f i))

/-- Definitional unfolding of `lowerEnvelopeLp`. -/
theorem lowerEnvelopeLp_def {α : Type*} [MeasurableSpace α] {μ : Measure α} {n : ℕ}
    (hn : 0 < n) (f : Fin n → Lp ℝ 2 μ) :
    lowerEnvelopeLp hn f =
      (memLp_lowerEnvelopeFun hn f).toLp (lowerEnvelopeFun hn fun i ↦ ⇑(f i)) := by
  unfold lowerEnvelopeLp; rfl

/-- Definitional unfolding of `upperEnvelopeLp`. -/
theorem upperEnvelopeLp_def {α : Type*} [MeasurableSpace α] {μ : Measure α} {n : ℕ}
    (hn : 0 < n) (f : Fin n → Lp ℝ 2 μ) :
    upperEnvelopeLp hn f =
      (memLp_upperEnvelopeFun hn f).toLp (upperEnvelopeFun hn fun i ↦ ⇑(f i)) := by
  unfold upperEnvelopeLp; rfl

/-- Almost-everywhere representative identity for `lowerEnvelopeLp`. -/
theorem lowerEnvelopeLp_coeFn_ae {α : Type*} [MeasurableSpace α] {μ : Measure α} {n : ℕ}
    (hn : 0 < n) (f : Fin n → Lp ℝ 2 μ) :
    (lowerEnvelopeLp hn f : α → ℝ) =ᵐ[μ] lowerEnvelopeFun hn fun i ↦ ⇑(f i) := by
  rw [lowerEnvelopeLp_def]
  exact (memLp_lowerEnvelopeFun hn f).coeFn_toLp

/-- Almost-everywhere representative identity for `upperEnvelopeLp`. -/
theorem upperEnvelopeLp_coeFn_ae {α : Type*} [MeasurableSpace α] {μ : Measure α} {n : ℕ}
    (hn : 0 < n) (f : Fin n → Lp ℝ 2 μ) :
    (upperEnvelopeLp hn f : α → ℝ) =ᵐ[μ] upperEnvelopeFun hn fun i ↦ ⇑(f i) := by
  rw [upperEnvelopeLp_def]
  exact (memLp_upperEnvelopeFun hn f).coeFn_toLp

/-- Every element of `convexHull ℝ (Set.range f)` in `Lp ℝ 2 μ` lies almost everywhere between
`lowerEnvelopeLp hn f` and `upperEnvelopeLp hn f`, as does every generator `f i`. -/
theorem mem_convexHull_range_lp_ae_envelope {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {n : ℕ} (hn : 0 < n) (f : Fin n → Lp ℝ 2 μ) {g : Lp ℝ 2 μ}
    (hg : g ∈ convexHull ℝ (Set.range f)) :
    (∀ᵐ t ∂μ, lowerEnvelopeLp hn f t ≤ g t ∧ g t ≤ upperEnvelopeLp hn f t) ∧
      ∀ i : Fin n, ∀ᵐ t ∂μ, lowerEnvelopeLp hn f t ≤ f i t ∧ f i t ≤ upperEnvelopeLp hn f t := by
  have hgen : ∀ i : Fin n,
      ∀ᵐ t ∂μ, lowerEnvelopeLp hn f t ≤ f i t ∧ f i t ≤ upperEnvelopeLp hn f t := by
    intro i
    filter_upwards [lowerEnvelopeLp_coeFn_ae hn f, upperEnvelopeLp_coeFn_ae hn f] with t hl hu
    rw [hl, hu]
    exact ⟨lowerEnvelopeFun_le hn (fun j ↦ ⇑(f j)) i t,
      le_upperEnvelopeFun hn (fun j ↦ ⇑(f j)) i t⟩
  refine ⟨?_, hgen⟩
  let S : Set (Lp ℝ 2 μ) :=
    {h | ∀ᵐ t ∂μ, lowerEnvelopeLp hn f t ≤ h t ∧ h t ≤ upperEnvelopeLp hn f t}
  have hrange : Set.range f ⊆ S := by
    rintro _ ⟨i, rfl⟩
    exact hgen i
  have hconv : Convex ℝ S := by
    intro h₁ hh₁ h₂ hh₂ a b ha hb hab
    filter_upwards [hh₁, hh₂, Lp.coeFn_add (a • h₁) (b • h₂),
      Lp.coeFn_smul a h₁, Lp.coeFn_smul b h₂] with t ht₁ ht₂ hadd hsm1 hsm2
    rw [hadd, Pi.add_apply, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    exact convex_Icc_real ht₁ ht₂ ha hb hab
  exact convexHull_min hrange hconv hg

/-- For any real linear isometry `Ψ : E →ₗᵢ[ℝ] Lp ℝ 2 μ` and `y ∈ convexHull ℝ (Set.range x)`,
`Ψ y` lies almost everywhere inside the envelope band of `Ψ ∘ x`. -/
theorem linearIsometry_lp_convexHull_ae_envelope {E α : Type*} [SeminormedAddCommGroup E]
    [Module ℝ E] [MeasurableSpace α] {μ : Measure α} {n : ℕ} (hn : 0 < n)
    (Ψ : E →ₗᵢ[ℝ] Lp ℝ 2 μ) {x : Fin n → E} {y : E}
    (hy : y ∈ convexHull ℝ (Set.range x)) :
    Ψ y ∈ convexHull ℝ (Set.range (Ψ ∘ x)) ∧
      ∀ᵐ t ∂μ, lowerEnvelopeLp hn (Ψ ∘ x) t ≤ Ψ y t ∧
        Ψ y t ≤ upperEnvelopeLp hn (Ψ ∘ x) t := by
  have hmem : Ψ y ∈ convexHull ℝ (Set.range (Ψ ∘ x)) := by
    rw [← linearIsometry_image_convexHull_range Ψ x]
    exact ⟨y, hy, rfl⟩
  exact ⟨hmem, (mem_convexHull_range_lp_ae_envelope hn (Ψ ∘ x) hmem).1⟩

end LpEnvelopes

/-! ### 4. Continuous `AddCircle.Sobolev 1 1` and `[0, 1]` Envelope Bands -/

section SobolevEnvelopes

/-- Continuous lower envelope `C(AddCircle (1 : ℝ), ℝ)` of a finite family in
`AddCircle.Sobolev 1 1`. -/
def lowerEnvelopeSobolev {n : ℕ} (hn : 0 < n) (f : Fin n → AddCircle.Sobolev 1 1) :
    C(AddCircle (1 : ℝ), ℝ) :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
    fun i ↦ AddCircle.Sobolev.toContinuousMap 1 le_rfl (f i)

/-- Continuous upper envelope `C(AddCircle (1 : ℝ), ℝ)` of a finite family in
`AddCircle.Sobolev 1 1`. -/
def upperEnvelopeSobolev {n : ℕ} (hn : 0 < n) (f : Fin n → AddCircle.Sobolev 1 1) :
    C(AddCircle (1 : ℝ), ℝ) :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
    fun i ↦ AddCircle.Sobolev.toContinuousMap 1 le_rfl (f i)

/-- Definitional unfolding of `lowerEnvelopeSobolev`. -/
theorem lowerEnvelopeSobolev_def {n : ℕ} (hn : 0 < n) (f : Fin n → AddCircle.Sobolev 1 1) :
    lowerEnvelopeSobolev hn f =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
        fun i ↦ AddCircle.Sobolev.toContinuousMap 1 le_rfl (f i) := by
  unfold lowerEnvelopeSobolev; rfl

/-- Definitional unfolding of `upperEnvelopeSobolev`. -/
theorem upperEnvelopeSobolev_def {n : ℕ} (hn : 0 < n) (f : Fin n → AddCircle.Sobolev 1 1) :
    upperEnvelopeSobolev hn f =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
        fun i ↦ AddCircle.Sobolev.toContinuousMap 1 le_rfl (f i) := by
  unfold upperEnvelopeSobolev; rfl

/-- Pointwise evaluation of `lowerEnvelopeSobolev`. -/
@[simp]
theorem lowerEnvelopeSobolev_apply {n : ℕ} (hn : 0 < n) (f : Fin n → AddCircle.Sobolev 1 1)
    (s : AddCircle (1 : ℝ)) :
    lowerEnvelopeSobolev hn f s =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
        fun i ↦ AddCircle.Sobolev.toContinuousMap 1 le_rfl (f i) s := by
  rw [lowerEnvelopeSobolev_def, ContinuousMap.inf'_apply]

/-- Pointwise evaluation of `upperEnvelopeSobolev`. -/
@[simp]
theorem upperEnvelopeSobolev_apply {n : ℕ} (hn : 0 < n) (f : Fin n → AddCircle.Sobolev 1 1)
    (s : AddCircle (1 : ℝ)) :
    upperEnvelopeSobolev hn f s =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
        fun i ↦ AddCircle.Sobolev.toContinuousMap 1 le_rfl (f i) s := by
  rw [upperEnvelopeSobolev_def, ContinuousMap.sup'_apply]

/-- Coincidence of `lowerEnvelopeSobolev` with `lowerEnvelopeFun` of continuous representatives. -/
theorem lowerEnvelopeSobolev_eq_lowerEnvelopeFun {n : ℕ} (hn : 0 < n)
    (f : Fin n → AddCircle.Sobolev 1 1) (s : AddCircle (1 : ℝ)) :
    lowerEnvelopeSobolev hn f s =
      lowerEnvelopeFun hn (fun i ↦ ⇑(AddCircle.Sobolev.toContinuousMap 1 le_rfl (f i))) s := by
  rw [lowerEnvelopeSobolev_apply, lowerEnvelopeFun_apply]

/-- Coincidence of `upperEnvelopeSobolev` with `upperEnvelopeFun` of continuous representatives. -/
theorem upperEnvelopeSobolev_eq_upperEnvelopeFun {n : ℕ} (hn : 0 < n)
    (f : Fin n → AddCircle.Sobolev 1 1) (s : AddCircle (1 : ℝ)) :
    upperEnvelopeSobolev hn f s =
      upperEnvelopeFun hn (fun i ↦ ⇑(AddCircle.Sobolev.toContinuousMap 1 le_rfl (f i))) s := by
  rw [upperEnvelopeSobolev_apply, upperEnvelopeFun_apply]

/-- Almost-everywhere compatibility between `lowerEnvelopeLp` and `lowerEnvelopeSobolev`. -/
theorem lowerEnvelopeLp_toLp_ae_eq_lowerEnvelopeSobolev {n : ℕ} (hn : 0 < n)
    (f : Fin n → AddCircle.Sobolev 1 1) :
    (lowerEnvelopeLp hn (fun i ↦ AddCircle.Sobolev.toLp 1 1 (f i)) :
        AddCircle (1 : ℝ) → ℝ) =ᵐ[volume] lowerEnvelopeSobolev hn f := by
  have hae : ∀ᵐ s ∂volume, ∀ i : Fin n,
      (AddCircle.Sobolev.toLp 1 1 (f i) : AddCircle (1 : ℝ) → ℝ) s =
        AddCircle.Sobolev.toContinuousMap 1 le_rfl (f i) s :=
    ae_all_iff.mpr fun i ↦ AddCircle.Sobolev.ae_toLp_eq_toContinuousMap 1 le_rfl (f i)
  filter_upwards [lowerEnvelopeLp_coeFn_ae hn (fun i ↦ AddCircle.Sobolev.toLp 1 1 (f i)), hae]
    with s hs hfi
  rw [hs, lowerEnvelopeFun_apply, lowerEnvelopeSobolev_apply]
  refine Finset.inf'_congr _ rfl fun i _ ↦ hfi i

/-- Almost-everywhere compatibility between `upperEnvelopeLp` and `upperEnvelopeSobolev`. -/
theorem upperEnvelopeLp_toLp_ae_eq_upperEnvelopeSobolev {n : ℕ} (hn : 0 < n)
    (f : Fin n → AddCircle.Sobolev 1 1) :
    (upperEnvelopeLp hn (fun i ↦ AddCircle.Sobolev.toLp 1 1 (f i)) :
        AddCircle (1 : ℝ) → ℝ) =ᵐ[volume] upperEnvelopeSobolev hn f := by
  have hae : ∀ᵐ s ∂volume, ∀ i : Fin n,
      (AddCircle.Sobolev.toLp 1 1 (f i) : AddCircle (1 : ℝ) → ℝ) s =
        AddCircle.Sobolev.toContinuousMap 1 le_rfl (f i) s :=
    ae_all_iff.mpr fun i ↦ AddCircle.Sobolev.ae_toLp_eq_toContinuousMap 1 le_rfl (f i)
  filter_upwards [upperEnvelopeLp_coeFn_ae hn (fun i ↦ AddCircle.Sobolev.toLp 1 1 (f i)), hae]
    with s hs hfi
  rw [hs, upperEnvelopeFun_apply, upperEnvelopeSobolev_apply]
  refine Finset.sup'_congr _ rfl fun i _ ↦ hfi i

/-- Every `g ∈ convexHull ℝ (Set.range f)` in `AddCircle.Sobolev 1 1` satisfies the continuous
envelope band bounds everywhere on `AddCircle (1 : ℝ)` and on `[0, 1]`. -/
theorem mem_convexHull_range_sobolev_envelope {n : ℕ} (hn : 0 < n)
    (f : Fin n → AddCircle.Sobolev 1 1) {g : AddCircle.Sobolev 1 1}
    (hg : g ∈ convexHull ℝ (Set.range f)) :
    (∀ s : AddCircle (1 : ℝ),
      lowerEnvelopeSobolev hn f s ≤ AddCircle.Sobolev.toContinuousMap 1 le_rfl g s ∧
        AddCircle.Sobolev.toContinuousMap 1 le_rfl g s ≤ upperEnvelopeSobolev hn f s) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        lowerEnvelopeSobolev hn f (t : AddCircle (1 : ℝ)) ≤
          AddCircle.Sobolev.toContinuousMap 1 le_rfl g (t : AddCircle (1 : ℝ)) ∧
          AddCircle.Sobolev.toContinuousMap 1 le_rfl g (t : AddCircle (1 : ℝ)) ≤
            upperEnvelopeSobolev hn f (t : AddCircle (1 : ℝ)) := by
  let S : Set (AddCircle.Sobolev 1 1) :=
    {h | ∀ s : AddCircle (1 : ℝ),
      lowerEnvelopeSobolev hn f s ≤ AddCircle.Sobolev.toContinuousMap 1 le_rfl h s ∧
        AddCircle.Sobolev.toContinuousMap 1 le_rfl h s ≤ upperEnvelopeSobolev hn f s}
  have hrange : Set.range f ⊆ S := by
    rintro _ ⟨i, rfl⟩ s
    rw [lowerEnvelopeSobolev_apply, upperEnvelopeSobolev_apply]
    exact ⟨Finset.inf'_le (fun j ↦ AddCircle.Sobolev.toContinuousMap 1 le_rfl (f j) s)
        (Finset.mem_univ i),
      Finset.le_sup' (fun j ↦ AddCircle.Sobolev.toContinuousMap 1 le_rfl (f j) s)
        (Finset.mem_univ i)⟩
  have hconv : Convex ℝ S := by
    intro h₁ hh₁ h₂ hh₂ a b ha hb hab s
    simp only [map_add, map_smul, ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
    exact convex_Icc_real (hh₁ s) (hh₂ s) ha hb hab
  have hall : ∀ s : AddCircle (1 : ℝ),
      lowerEnvelopeSobolev hn f s ≤ AddCircle.Sobolev.toContinuousMap 1 le_rfl g s ∧
        AddCircle.Sobolev.toContinuousMap 1 le_rfl g s ≤ upperEnvelopeSobolev hn f s :=
    convexHull_min hrange hconv hg
  exact ⟨hall, fun t _ ↦ hall (t : AddCircle (1 : ℝ))⟩

/-- Construct the real linear isometry `EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] Lp ℝ 2 volume` from
a linear Andrews embedding `Φ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] AddCircle.Sobolev 1 1` satisfying
the `L²`-isometry identity. -/
def andrewsL2Isometry {d : ℕ} (Φ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] AddCircle.Sobolev 1 1)
    (hiso : ∀ z : EuclideanSpace ℝ (Fin d), ‖AddCircle.Sobolev.toLp 1 1 (Φ z)‖ = ‖z‖) :
    EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] Lp ℝ 2 (volume : Measure (AddCircle (1 : ℝ))) where
  toLinearMap := (AddCircle.Sobolev.toLp 1 1).toLinearMap.comp Φ
  norm_map' := hiso

/-- Definitional unfolding of `andrewsL2Isometry`. -/
theorem andrewsL2Isometry_def {d : ℕ}
    (Φ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] AddCircle.Sobolev 1 1)
    (hiso : ∀ z : EuclideanSpace ℝ (Fin d), ‖AddCircle.Sobolev.toLp 1 1 (Φ z)‖ = ‖z‖) :
    (andrewsL2Isometry Φ hiso : EuclideanSpace ℝ (Fin d) →
        Lp ℝ 2 (volume : Measure (AddCircle (1 : ℝ)))) =
      fun z ↦ AddCircle.Sobolev.toLp 1 1 (Φ z) := by
  unfold andrewsL2Isometry; rfl

/-- Pointwise evaluation of `andrewsL2Isometry`. -/
@[simp]
theorem andrewsL2Isometry_apply {d : ℕ}
    (Φ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] AddCircle.Sobolev 1 1)
    (hiso : ∀ z : EuclideanSpace ℝ (Fin d), ‖AddCircle.Sobolev.toLp 1 1 (Φ z)‖ = ‖z‖)
    (z : EuclideanSpace ℝ (Fin d)) :
    andrewsL2Isometry Φ hiso z = AddCircle.Sobolev.toLp 1 1 (Φ z) := by
  unfold andrewsL2Isometry; rfl

/-- Convex-hull containment in `L²` a.e. and `[0, 1]` pointwise envelope bands for any linear
Andrews map `Φ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] AddCircle.Sobolev 1 1`. -/
theorem andrewsPlot_convexHull_in_envelope_bands {d n : ℕ} (hn : 0 < n)
    (Φ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] AddCircle.Sobolev 1 1)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ convexHull ℝ (Set.range x)) :
    (AddCircle.Sobolev.toLp 1 1 (Φ y) ∈
        convexHull ℝ (Set.range fun i ↦ AddCircle.Sobolev.toLp 1 1 (Φ (x i))) ∧
      ∀ᵐ s ∂(volume : Measure (AddCircle (1 : ℝ))),
        lowerEnvelopeLp hn (fun i ↦ AddCircle.Sobolev.toLp 1 1 (Φ (x i))) s ≤
          AddCircle.Sobolev.toLp 1 1 (Φ y) s ∧
          AddCircle.Sobolev.toLp 1 1 (Φ y) s ≤
            upperEnvelopeLp hn (fun i ↦ AddCircle.Sobolev.toLp 1 1 (Φ (x i))) s) ∧
      ((∀ s : AddCircle (1 : ℝ),
        lowerEnvelopeSobolev hn (Φ ∘ x) s ≤
          AddCircle.Sobolev.toContinuousMap 1 le_rfl (Φ y) s ∧
          AddCircle.Sobolev.toContinuousMap 1 le_rfl (Φ y) s ≤
            upperEnvelopeSobolev hn (Φ ∘ x) s) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        lowerEnvelopeSobolev hn (Φ ∘ x) (t : AddCircle (1 : ℝ)) ≤
          AddCircle.Sobolev.toContinuousMap 1 le_rfl (Φ y) (t : AddCircle (1 : ℝ)) ∧
          AddCircle.Sobolev.toContinuousMap 1 le_rfl (Φ y) (t : AddCircle (1 : ℝ)) ≤
            upperEnvelopeSobolev hn (Φ ∘ x) (t : AddCircle (1 : ℝ))) := by
  have hΦy : Φ y ∈ convexHull ℝ (Set.range (Φ ∘ x)) :=
    linearMap_mem_convexHull_range Φ hy
  have hLpy : AddCircle.Sobolev.toLp 1 1 (Φ y) ∈
      convexHull ℝ (Set.range fun i ↦ AddCircle.Sobolev.toLp 1 1 (Φ (x i))) := by
    simpa [Function.comp_def] using
      linearMap_mem_convexHull_range (AddCircle.Sobolev.toLp 1 1).toLinearMap hΦy
  exact ⟨⟨hLpy, (mem_convexHull_range_lp_ae_envelope hn _ hLpy).1⟩,
    mem_convexHull_range_sobolev_envelope hn (Φ ∘ x) hΦy⟩

/-- Convex-hull preservation and envelope-band containment for an `L²`-isometric Andrews
embedding `Φ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] AddCircle.Sobolev 1 1`. -/
theorem andrewsPlot_isometry_convexHull_in_envelope_bands {d n : ℕ} (hn : 0 < n)
    (Φ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] AddCircle.Sobolev 1 1)
    (hiso : ∀ z : EuclideanSpace ℝ (Fin d), ‖AddCircle.Sobolev.toLp 1 1 (Φ z)‖ = ‖z‖)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ convexHull ℝ (Set.range x)) :
    (andrewsL2Isometry Φ hiso '' convexHull ℝ (Set.range x) =
        convexHull ℝ (Set.range fun i ↦ AddCircle.Sobolev.toLp 1 1 (Φ (x i))) ∧
      AddCircle.Sobolev.toLp 1 1 (Φ y) ∈
        convexHull ℝ (Set.range fun i ↦ AddCircle.Sobolev.toLp 1 1 (Φ (x i))) ∧
      ∀ᵐ s ∂(volume : Measure (AddCircle (1 : ℝ))),
        lowerEnvelopeLp hn (fun i ↦ AddCircle.Sobolev.toLp 1 1 (Φ (x i))) s ≤
          AddCircle.Sobolev.toLp 1 1 (Φ y) s ∧
          AddCircle.Sobolev.toLp 1 1 (Φ y) s ≤
            upperEnvelopeLp hn (fun i ↦ AddCircle.Sobolev.toLp 1 1 (Φ (x i))) s) ∧
      ((∀ s : AddCircle (1 : ℝ),
        lowerEnvelopeSobolev hn (Φ ∘ x) s ≤
          AddCircle.Sobolev.toContinuousMap 1 le_rfl (Φ y) s ∧
          AddCircle.Sobolev.toContinuousMap 1 le_rfl (Φ y) s ≤
            upperEnvelopeSobolev hn (Φ ∘ x) s) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        lowerEnvelopeSobolev hn (Φ ∘ x) (t : AddCircle (1 : ℝ)) ≤
          AddCircle.Sobolev.toContinuousMap 1 le_rfl (Φ y) (t : AddCircle (1 : ℝ)) ∧
          AddCircle.Sobolev.toContinuousMap 1 le_rfl (Φ y) (t : AddCircle (1 : ℝ)) ≤
            upperEnvelopeSobolev hn (Φ ∘ x) (t : AddCircle (1 : ℝ))) := by
  have himg : andrewsL2Isometry Φ hiso '' convexHull ℝ (Set.range x) =
      convexHull ℝ (Set.range fun i ↦ AddCircle.Sobolev.toLp 1 1 (Φ (x i))) := by
    simpa [Function.comp_def] using
      linearIsometry_image_convexHull_range (andrewsL2Isometry Φ hiso) x
  have hbands := andrewsPlot_convexHull_in_envelope_bands hn Φ x hy
  exact ⟨⟨himg, hbands.1.1, hbands.1.2⟩, hbands.2⟩

end SobolevEnvelopes

/-! ### 5. Non-Vacuity and Sharpness Witness -/

section Witness

/-- Non-vacuity and sharpness witness on `d = 2, n = 2` for the `L²`-isometric Andrews
embedding `v ↦ v 0 • 1 + v 1 • (√2 cos(2π t))`:
1. `Φ` is an `L²`-isometry;
2. the midpoint `y = (1/2) • e₀ + (1/2) • e₁ ∈ convexHull ℝ (Set.range x)` lies everywhere in
   the continuous and `L²` a.e. envelope bands, with strict interior inequalities at `t = 0`;
3. `z = 2 • e₀` strictly violates the upper envelope at `t = 0` and lies outside both convex
   hulls. -/
theorem envelopeBands_witness :
    let Φ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] AddCircle.Sobolev 1 1 :=
      { toFun v := v 0 • AddCircle.Sobolev.constCLM 1 1 1 +
          v 1 • (Real.sqrt 2 • AddCircle.Sobolev.cosMode 1 1 1)
        map_add' u v := by
          simp only [PiLp.add_apply, add_smul]
          abel
        map_smul' r v := by
          simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul,
            mul_assoc] }
    let x : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]
    let y : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • x 0 + (1 / 2 : ℝ) • x 1
    let z : EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • x 0
    (∀ v : EuclideanSpace ℝ (Fin 2), ‖AddCircle.Sobolev.toLp 1 1 (Φ v)‖ = ‖v‖) ∧
      y ∈ convexHull ℝ (Set.range x) ∧
      (∀ᵐ s ∂(volume : Measure (AddCircle (1 : ℝ))),
        lowerEnvelopeLp (by decide : 0 < 2) (fun i ↦ AddCircle.Sobolev.toLp 1 1 (Φ (x i))) s ≤
          AddCircle.Sobolev.toLp 1 1 (Φ y) s ∧
          AddCircle.Sobolev.toLp 1 1 (Φ y) s ≤
            upperEnvelopeLp (by decide : 0 < 2)
              (fun i ↦ AddCircle.Sobolev.toLp 1 1 (Φ (x i))) s) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        lowerEnvelopeSobolev (by decide : 0 < 2) (Φ ∘ x) (t : AddCircle (1 : ℝ)) ≤
          AddCircle.Sobolev.toContinuousMap 1 le_rfl (Φ y) (t : AddCircle (1 : ℝ)) ∧
          AddCircle.Sobolev.toContinuousMap 1 le_rfl (Φ y) (t : AddCircle (1 : ℝ)) ≤
            upperEnvelopeSobolev (by decide : 0 < 2) (Φ ∘ x) (t : AddCircle (1 : ℝ))) ∧
      (lowerEnvelopeSobolev (by decide : 0 < 2) (Φ ∘ x) ((0 : ℝ) : AddCircle (1 : ℝ)) <
          AddCircle.Sobolev.toContinuousMap 1 le_rfl (Φ y) ((0 : ℝ) : AddCircle (1 : ℝ)) ∧
        AddCircle.Sobolev.toContinuousMap 1 le_rfl (Φ y) ((0 : ℝ) : AddCircle (1 : ℝ)) <
          upperEnvelopeSobolev (by decide : 0 < 2) (Φ ∘ x) ((0 : ℝ) : AddCircle (1 : ℝ))) ∧
      upperEnvelopeSobolev (by decide : 0 < 2) (Φ ∘ x) ((0 : ℝ) : AddCircle (1 : ℝ)) <
        AddCircle.Sobolev.toContinuousMap 1 le_rfl (Φ z) ((0 : ℝ) : AddCircle (1 : ℝ)) ∧
      Φ z ∉ convexHull ℝ (Set.range (Φ ∘ x)) ∧
      z ∉ convexHull ℝ (Set.range x) := by
  intro Φ x y z
  have hiso : ∀ v : EuclideanSpace ℝ (Fin 2), ‖AddCircle.Sobolev.toLp 1 1 (Φ v)‖ = ‖v‖ := by
    intro v
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
    have hnorm : ‖AddCircle.Sobolev.toLp 1 1 (Φ v)‖ =
        ‖v 0 • AddCircle.Sobolev.constCLM 1 0 1 +
          v 1 • (Real.sqrt 2 • AddCircle.Sobolev.cosMode 1 0 1)‖ := by
      rw [AddCircle.Sobolev.toLp_def, ContinuousLinearMap.comp_apply]
      change ‖AddCircle.Sobolev.equivLpZero 1
          (AddCircle.Sobolev.inclusion (Nat.zero_le 1) (Φ v))‖ = _
      rw [(AddCircle.Sobolev.equivLpZero 1).norm_map]
      congr 1
      change AddCircle.Sobolev.inclusion (Nat.zero_le 1)
        (v 0 • AddCircle.Sobolev.constCLM 1 1 1 +
          v 1 • (Real.sqrt 2 • AddCircle.Sobolev.cosMode 1 1 1)) = _
      simp only [map_add, map_smul, AddCircle.Sobolev.inclusion_constCLM,
        AddCircle.Sobolev.inclusion_cosMode]
    rw [hnorm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have hc : ‖AddCircle.Sobolev.constCLM 1 0 1‖ ^ 2 = 1 := by
      rw [AddCircle.Sobolev.norm_constCLM]
      norm_num
    have hcos : ‖AddCircle.Sobolev.cosMode 1 0 1‖ ^ 2 = 1 / 2 := by
      rw [AddCircle.Sobolev.norm_sq_cosMode_of_pos 1 0 le_rfl,
        AddCircle.Sobolev.derivWeightSq_zero_order]
      norm_num
    have horth : ⟪AddCircle.Sobolev.constCLM 1 0 1, AddCircle.Sobolev.cosMode 1 0 1⟫_ℝ = 0 := by
      rw [AddCircle.Sobolev.inner_constCLM_left, AddCircle.Sobolev.meanCLM_cosMode]
      simp
    rw [norm_add_sq_real, norm_smul, norm_smul, norm_smul, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, horth]
    simp only [mul_zero, add_zero, mul_pow, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hc, hcos]
    ring
  have hy : y ∈ convexHull ℝ (Set.range x) :=
    (convex_convexHull ℝ (Set.range x)) (subset_convexHull ℝ _ ⟨0, rfl⟩)
      (subset_convexHull ℝ _ ⟨1, rfl⟩) (by norm_num) (by norm_num) (by norm_num)
  have hfull := andrewsPlot_isometry_convexHull_in_envelope_bands
    (by decide : 0 < 2) Φ hiso x hy
  have hbands_lp := hfull.1.2.2
  have hbands := hfull.2.2
  have hx0 : Φ (x 0) = AddCircle.Sobolev.constCLM 1 1 1 := by
    simp [Φ, x, EuclideanSpace.single]
  have hx1 : Φ (x 1) = Real.sqrt 2 • AddCircle.Sobolev.cosMode 1 1 1 := by
    simp [Φ, x, EuclideanSpace.single]
  have hf0 : AddCircle.Sobolev.toContinuousMap 1 le_rfl (Φ (x 0)) (0 : AddCircle (1 : ℝ)) = 1 := by
    rw [hx0, AddCircle.Sobolev.toContinuousMap_constCLM_apply]
  have hf1 : AddCircle.Sobolev.toContinuousMap 1 le_rfl (Φ (x 1)) (0 : AddCircle (1 : ℝ)) =
      Real.sqrt 2 := by
    have h0 : ((0 : ℝ) : AddCircle (1 : ℝ)) = 0 := rfl
    rw [hx1, map_smul, ContinuousMap.smul_apply, smul_eq_mul, ← h0,
      AddCircle.Sobolev.toContinuousMap_cosMode_apply]
    simp
  have h1lt : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hlt2 : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hlow0 :
      lowerEnvelopeSobolev (by decide : 0 < 2) (Φ ∘ x) (0 : AddCircle (1 : ℝ)) = 1 := by
    rw [lowerEnvelopeSobolev_apply]
    refine le_antisymm ?_ ?_
    · exact (Finset.inf'_le
        (fun i : Fin 2 ↦ AddCircle.Sobolev.toContinuousMap 1 le_rfl (Φ (x i))
          (0 : AddCircle (1 : ℝ))) (Finset.mem_univ 0)).trans_eq hf0
    · rw [Finset.le_inf'_iff]
      intro i _
      fin_cases i
      · exact hf0.ge
      · exact h1lt.le.trans_eq hf1.symm
  have hup0 :
      upperEnvelopeSobolev (by decide : 0 < 2) (Φ ∘ x) (0 : AddCircle (1 : ℝ)) = Real.sqrt 2 := by
    rw [upperEnvelopeSobolev_apply]
    refine le_antisymm ?_ ?_
    · rw [Finset.sup'_le_iff]
      intro i _
      fin_cases i
      · exact hf0.le.trans h1lt.le
      · exact hf1.le
    · exact hf1.symm.trans_le (Finset.le_sup'
        (fun i : Fin 2 ↦ AddCircle.Sobolev.toContinuousMap 1 le_rfl (Φ (x i))
          (0 : AddCircle (1 : ℝ))) (Finset.mem_univ 1))
  have hy0 :
      AddCircle.Sobolev.toContinuousMap 1 le_rfl (Φ y) (0 : AddCircle (1 : ℝ)) =
        (1 + Real.sqrt 2) / 2 := by
    have hΦy : Φ y = (1 / 2 : ℝ) • Φ (x 0) + (1 / 2 : ℝ) • Φ (x 1) := by
      simp only [y, map_add, map_smul]
    rw [hΦy, map_add, map_smul, map_smul, ContinuousMap.add_apply, ContinuousMap.smul_apply,
      ContinuousMap.smul_apply, smul_eq_mul, smul_eq_mul, hf0, hf1]
    ring
  have hz0 : AddCircle.Sobolev.toContinuousMap 1 le_rfl (Φ z) (0 : AddCircle (1 : ℝ)) = 2 := by
    have hΦz : Φ z = (2 : ℝ) • Φ (x 0) := by simp only [z, map_smul]
    rw [hΦz, map_smul, ContinuousMap.smul_apply, smul_eq_mul, hf0]
    norm_num
  have hnot_mem_Φ : Φ z ∉ convexHull ℝ (Set.range (Φ ∘ x)) := by
    intro hz_mem
    have hle := ((mem_convexHull_range_sobolev_envelope (by decide : 0 < 2) (Φ ∘ x) hz_mem).1
      (0 : AddCircle (1 : ℝ))).2
    linarith [hup0, hz0, hlt2]
  have hnot_mem_z : z ∉ convexHull ℝ (Set.range x) := fun hz_mem ↦
    hnot_mem_Φ (linearMap_mem_convexHull_range Φ hz_mem)
  refine ⟨hiso, hy, hbands_lp, hbands, ?_, ?_, hnot_mem_Φ, hnot_mem_z⟩
  · change lowerEnvelopeSobolev (by decide : 0 < 2) (Φ ∘ x) (0 : AddCircle (1 : ℝ)) <
        AddCircle.Sobolev.toContinuousMap 1 le_rfl (Φ y) (0 : AddCircle (1 : ℝ)) ∧
      AddCircle.Sobolev.toContinuousMap 1 le_rfl (Φ y) (0 : AddCircle (1 : ℝ)) <
        upperEnvelopeSobolev (by decide : 0 < 2) (Φ ∘ x) (0 : AddCircle (1 : ℝ))
    rw [hlow0, hup0, hy0]
    exact ⟨by linarith, by linarith⟩
  · change upperEnvelopeSobolev (by decide : 0 < 2) (Φ ∘ x) (0 : AddCircle (1 : ℝ)) <
      AddCircle.Sobolev.toContinuousMap 1 le_rfl (Φ z) (0 : AddCircle (1 : ℝ))
    rw [hup0, hz0]
    exact hlt2

end Witness

end Papers.arxiv_2304_13239
