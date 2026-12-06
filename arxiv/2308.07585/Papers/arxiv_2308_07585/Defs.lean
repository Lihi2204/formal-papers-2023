/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergii Favorov, "Generalized Fourier
   quasicrystals and almost periodic sets", arXiv:2308.07585v1,
   https://arxiv.org/abs/2308.07585. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.AlmostPeriodic.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import PaperLib.Analysis.AlmostPeriodic.BochnerCriterion

/-!
# Definitions for Generalized Fourier Quasicrystals and Almost Periodic Sets

Foundational definitions and basic API for S. Yu. Favorov, *"Generalized Fourier quasicrystals
and almost periodic sets"* (`arXiv:2308.07585v1`):

1. **Strip almost periodicity (`IsStripAlmostPeriodic`, `IsEntireAlmostPeriodic`)**:
   Bohr-type almost periodicity on horizontal strips
   `{z : ℂ | a < (z.im : EReal) ∧ (z.im : EReal) < b}` (`a b : EReal`) and entire almost
   periodic functions on `ℂ`.
2. **Almost periodic discrete multisets on `ℝ` (`IsLocallyFiniteSeq`, `IsAlmostPeriodicMultiset`)**:
   Krein–Levin almost periodic locally finite multisets `A = {a_n}_{n ∈ ℤ} ⊂ ℝ` characterized by
   relative density of `ε`-almost periods realized by index bijections `σ : Equiv.Perm ℤ`.
3. **Almost periodic sequences on `ℤ` (`IsIntBohrAlmostPeriodic`)**:
   Bohr almost periodicity for mappings `φ : ℤ → ℝ`.
4. **Canonical infinite products and pure-point tempered Fourier transforms**:
   the canonical product `canonicalProduct a z = (1 - z/a_0) ∏_{n ≥ 1} (1 - z/a_n)(1 - z/a_{-n})`,
   the small-frequency exponential `smallFreqExponent`, `canonicalEntireAP`, and the distributional
   Fourier transform condition `IsPurePointTemperedFourier` on `𝓢'(ℝ, ℂ)`.

## Main declarations

* `Papers.arxiv_2308_07585.openStrip`,
  `Papers.arxiv_2308_07585.stripAlmostPeriods`,
  `Papers.arxiv_2308_07585.IsStripAlmostPeriodic`,
  `Papers.arxiv_2308_07585.IsEntireAlmostPeriodic`.
* `Papers.arxiv_2308_07585.IsLocallyFiniteSeq`,
  `Papers.arxiv_2308_07585.multisetCount`,
  `Papers.arxiv_2308_07585.multisetAlmostPeriods`,
  `Papers.arxiv_2308_07585.IsAlmostPeriodicMultiset`.
* `Papers.arxiv_2308_07585.IsIntRelativelyDense`,
  `Papers.arxiv_2308_07585.intAlmostPeriods`,
  `Papers.arxiv_2308_07585.IsIntBohrAlmostPeriodic`.
* `Papers.arxiv_2308_07585.canonicalProductTerm`,
  `Papers.arxiv_2308_07585.canonicalProduct`,
  `Papers.arxiv_2308_07585.smallFreqExponent`,
  `Papers.arxiv_2308_07585.canonicalEntireAP`,
  `Papers.arxiv_2308_07585.multisetMeasure`,
  `Papers.arxiv_2308_07585.spectralTotalVariation`,
  `Papers.arxiv_2308_07585.IsPurePointTemperedFourier`.

## Source correspondence

* `main.tex` (`arXiv:2308.07585v1`): strip almost periodicity (Definition 1, `main.tex:132-143`),
  Krein–Levin almost periodic multisets (Definition 2, `main.tex:148-154`), almost periodic
  sequences on `ℤ`, and Equations (1) (`main.tex:92`), (2) (`main.tex:100`), (9)
  (`main.tex:345`), (20) (`main.tex:457`), (19) (`main.tex:453`).

## Formalization Notes

None.
-/

open Filter MeasureTheory Metric Set
open scoped Topology SchwartzMap FourierTransform BoundedContinuousFunction

namespace Papers.arxiv_2308_07585

public section

/-! ### Real-Line and Complex Adapter Lemmas for `IsAlmostPeriodic` -/

/-- Characterization of `IsRelativelyDense` on `ℝ` via open intervals `(a, a + L)`. -/
theorem isRelativelyDense_real_iff_Ioo {S : Set ℝ} :
    IsRelativelyDense S ↔ ∃ L : ℝ, 0 < L ∧ ∀ a : ℝ, ∃ τ ∈ Ioo a (a + L), τ ∈ S := by
  constructor
  · rintro ⟨ℓ, hℓ, hS⟩
    refine ⟨ℓ + 2, by linarith, fun a ↦ ?_⟩
    obtain ⟨τ, hτS, hτI⟩ := hS (a + 1)
    exact ⟨τ, ⟨by linarith [hτI.1], by linarith [hτI.2]⟩, hτS⟩
  · rintro ⟨L, hL, hS⟩
    refine ⟨L, hL, fun α ↦ ?_⟩
    obtain ⟨τ, hτI, hτS⟩ := hS α
    exact ⟨τ, hτS, hτI.1.le, hτI.2.le⟩

/-- Any relatively dense subset `S ⊆ ℝ` contains elements strictly larger than any `M : ℝ`. -/
theorem isRelativelyDense_exists_gt {S : Set ℝ} (hS : IsRelativelyDense S) (M : ℝ) :
    ∃ τ ∈ S, M < τ := by
  obtain ⟨L, _, hL⟩ := isRelativelyDense_real_iff_Ioo.1 hS
  obtain ⟨τ, hτI, hτS⟩ := hL M
  exact ⟨τ, hτS, hτI.1⟩

/-- Any relatively dense subset `S ⊆ ℝ` contains elements strictly smaller than any `M : ℝ`. -/
theorem isRelativelyDense_exists_lt {S : Set ℝ} (hS : IsRelativelyDense S) (M : ℝ) :
    ∃ τ ∈ S, τ < M := by
  obtain ⟨L, _, hL⟩ := isRelativelyDense_real_iff_Ioo.1 hS
  obtain ⟨τ, hτI, hτS⟩ := hL (M - L)
  exact ⟨τ, hτS, by linarith [hτI.2]⟩

/-- Integer multiples of any positive period `c > 0` are relatively dense in `ℝ`. -/
theorem isRelativelyDense_zmultiples {c : ℝ} (hc : 0 < c) :
    IsRelativelyDense {τ : ℝ | ∃ k : ℤ, τ = (k : ℝ) * c} :=
  isRelativelyDense_zsmul hc

/-- Strict normed-space characterization of `IsAlmostPeriodic` on `ℝ`. -/
theorem isAlmostPeriodic_normed_iff {F : Type*} [SeminormedAddCommGroup F] {f : ℝ → F} :
    IsAlmostPeriodic f ↔
      Continuous f ∧ ∀ ε > 0, IsRelativelyDense {τ : ℝ | ∀ x : ℝ, ‖f (x + τ) - f x‖ < ε} := by
  refine ⟨fun hf ↦ ⟨hf.1, fun ε hε ↦ (hf.2 (ε / 2) (half_pos hε)).mono fun τ hτ x ↦ ?_⟩,
    fun hf ↦ ⟨hf.1, fun ε hε ↦ (hf.2 ε hε).mono fun τ hτ x ↦ ?_⟩⟩
  · rw [← dist_eq_norm]
    exact (hτ x).trans_lt (half_lt_self hε)
  · rw [dist_eq_norm]
    exact (hτ x).le

/-- Adding an `ε₁`-almost period and an `ε₂`-almost period gives an `(ε₁ + ε₂)`-almost period. -/
theorem add_mem_almostPeriods {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] {f : E → F} {ε₁ ε₂ : ℝ} {τ₁ τ₂ : E}
    (h₁ : ∀ x : E, ‖f (x + τ₁) - f x‖ < ε₁) (h₂ : ∀ x : E, ‖f (x + τ₂) - f x‖ < ε₂) :
    ∀ x : E, ‖f (x + (τ₁ + τ₂)) - f x‖ < ε₁ + ε₂ := fun x ↦ by
  have hsplit : f (x + (τ₁ + τ₂)) - f x =
      (f (x + τ₁) - f x) + (f ((x + τ₁) + τ₂) - f (x + τ₁)) := by
    rw [add_assoc]; abel
  rw [hsplit]
  exact (norm_add_le _ _).trans_lt (add_lt_add (h₁ x) (h₂ (x + τ₁)))

/-- Negating an almost period preserves the uniform shift bound. -/
theorem neg_mem_almostPeriods_iff {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] {f : E → F} {ε : ℝ} {τ : E} :
    (∀ x : E, ‖f (x + (-τ)) - f x‖ < ε) ↔ (∀ x : E, ‖f (x + τ) - f x‖ < ε) := by
  constructor
  · intro h x
    have hx := h (x + τ)
    rw [add_neg_cancel_right, norm_sub_rev] at hx
    exact hx
  · intro h x
    have hx := h (x + (-τ))
    rw [neg_add_cancel_right, norm_sub_rev] at hx
    exact hx

/-- Pointwise congruence preserves Bohr almost periodicity. -/
theorem isAlmostPeriodic_congr {X : Type*} [PseudoMetricSpace X] {f g : ℝ → X}
    (hf : IsAlmostPeriodic f) (hfg : ∀ x : ℝ, f x = g x) : IsAlmostPeriodic g := by
  rwa [← funext hfg]

/-- Post-composition with a uniformly continuous map preserves Bohr almost periodicity. -/
theorem isAlmostPeriodic_comp_uniformContinuous {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : ℝ → X} {g : X → Y}
    (hf : IsAlmostPeriodic f) (hg : UniformContinuous g) :
    IsAlmostPeriodic (fun x : ℝ ↦ g (f x)) := by
  refine ⟨hg.continuous.comp hf.1, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.1 hg ε hε
  exact (hf.2 (δ / 2) (half_pos hδ)).mono fun τ hτ t ↦
    (huc ((hτ t).trans_lt (half_lt_self hδ))).le

/-- Post-composition with a continuous map preserves Bohr almost periodicity when the codomain
is complete. -/
theorem isAlmostPeriodic_comp_continuous {X Y : Type*}
    [PseudoMetricSpace X] [CompleteSpace X] [PseudoMetricSpace Y]
    {f : ℝ → X} {g : X → Y} (hf : IsAlmostPeriodic f) (hg : Continuous g) :
    IsAlmostPeriodic (fun x : ℝ ↦ g (f x)) := by
  refine ⟨hg.comp hf.1, fun ε hε ↦ ?_⟩
  have hK : IsCompact (closure (Set.range f)) :=
    hf.totallyBounded_range.closure.isCompact_of_isClosed isClosed_closure
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hg.continuousOn) ε hε
  exact (hf.2 (δ / 2) (half_pos hδ)).mono fun τ hτ t ↦
    (huc _ (subset_closure (Set.mem_range_self _)) _
      (subset_closure (Set.mem_range_self _)) ((hτ t).trans_lt (half_lt_self hδ))).le

/-- Pointwise norm of a Bohr almost periodic function is Bohr almost periodic. -/
theorem isAlmostPeriodic_norm {F : Type*} [SeminormedAddCommGroup F] {f : ℝ → F}
    (hf : IsAlmostPeriodic f) : IsAlmostPeriodic (fun x : ℝ ↦ ‖f x‖) := by
  refine ⟨hf.1.norm, fun ε hε ↦ (hf.2 ε hε).mono fun τ hτ x ↦ ?_⟩
  dsimp only
  rw [Real.dist_eq]
  exact (abs_norm_sub_norm_le _ _).trans (by simpa [dist_eq_norm] using hτ x)

/-- Real part of a complex-valued Bohr almost periodic function is Bohr almost periodic. -/
theorem isAlmostPeriodic_re {f : ℝ → ℂ} (hf : IsAlmostPeriodic f) :
    IsAlmostPeriodic (fun x : ℝ ↦ (f x).re) := by
  refine ⟨Complex.continuous_re.comp hf.1, fun ε hε ↦ (hf.2 ε hε).mono fun τ hτ x ↦ ?_⟩
  dsimp only
  rw [Real.dist_eq, ← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans (by simpa [Complex.dist_eq] using hτ x)

/-- Imaginary part of a complex-valued Bohr almost periodic function is Bohr almost periodic. -/
theorem isAlmostPeriodic_im {f : ℝ → ℂ} (hf : IsAlmostPeriodic f) :
    IsAlmostPeriodic (fun x : ℝ ↦ (f x).im) := by
  refine ⟨Complex.continuous_im.comp hf.1, fun ε hε ↦ (hf.2 ε hε).mono fun τ hτ x ↦ ?_⟩
  dsimp only
  rw [Real.dist_eq, ← Complex.sub_im]
  exact (Complex.abs_im_le_norm _).trans (by simpa [Complex.dist_eq] using hτ x)

/-- Scalar multiplication preserves Bohr almost periodicity. -/
theorem isAlmostPeriodic_smul {𝕜 F : Type*} [NormedField 𝕜] [SeminormedAddCommGroup F]
    [NormedSpace 𝕜 F] {f : ℝ → F} (hf : IsAlmostPeriodic f) (c : 𝕜) :
    IsAlmostPeriodic (fun x : ℝ ↦ c • f x) := by
  by_cases hc : c = 0
  · subst hc
    simpa only [zero_smul] using isAlmostPeriodic_const (0 : F)
  · have hcn : 0 < ‖c‖ := norm_pos_iff.2 hc
    refine ⟨continuous_const.smul hf.1, fun ε hε ↦ (hf.2 (ε / ‖c‖) (div_pos hε hcn)).mono
      fun τ hτ x ↦ ?_⟩
    rw [dist_eq_norm, ← smul_sub, norm_smul, ← dist_eq_norm]
    exact (mul_le_mul_of_nonneg_left (hτ x) hcn.le).trans_eq (mul_div_cancel₀ ε hcn.ne')

/-- Cartesian pairing of two Bohr almost periodic functions into complete metric spaces is Bohr
almost periodic. -/
theorem isAlmostPeriodic_pair {X Y : Type*} [MetricSpace X] [CompleteSpace X]
    [MetricSpace Y] [CompleteSpace Y] {u : ℝ → X} {v : ℝ → Y}
    (hu : IsAlmostPeriodic u) (hv : IsAlmostPeriodic v) :
    IsAlmostPeriodic (fun t : ℝ ↦ (u t, v t)) := by
  obtain ⟨Cu, hCu⟩ := hu.bddAbove_range_dist
  obtain ⟨Cv, hCv⟩ := hv.bddAbove_range_dist
  let uv : ℝ →ᵇ (X × Y) :=
    { toFun := fun t ↦ (u t, v t)
      continuous_toFun := hu.1.prodMk hv.1
      map_bounded' := ⟨max Cu Cv, fun t₁ t₂ ↦
        max_le ((hCu t₁ t₂).trans (le_max_left _ _)) ((hCv t₁ t₂).trans (le_max_right _ _))⟩ }
  let ub : ℝ →ᵇ X := hu.toBoundedContinuousFunction
  let vb : ℝ →ᵇ Y := hv.toBoundedContinuousFunction
  let shiftPair : ℝ → (ℝ →ᵇ X) × (ℝ →ᵇ Y) := fun τ ↦
    (BoundedContinuousFunction.shift τ ub, BoundedContinuousFunction.shift τ vb)
  have hKu := (bochner_almostPeriodic_iff ub).1 hu
  have hKv := (bochner_almostPeriodic_iff vb).1 hv
  have hKpair : IsCompact (closure (Set.range shiftPair)) := by
    refine IsCompact.of_isClosed_subset (hKu.prod hKv) isClosed_closure
      (closure_minimal ?_ (isClosed_closure.prod isClosed_closure))
    rintro _ ⟨τ, rfl⟩
    exact ⟨subset_closure ⟨τ, rfl⟩, subset_closure ⟨τ, rfl⟩⟩
  have hdist : ∀ τ₁ τ₂ : ℝ,
      dist (BoundedContinuousFunction.shift τ₁ uv) (BoundedContinuousFunction.shift τ₂ uv) ≤
        1 * dist (shiftPair τ₁) (shiftPair τ₂) := by
    intro τ₁ τ₂
    rw [one_mul]
    refine (BoundedContinuousFunction.dist_le dist_nonneg).2 fun t ↦ max_le ?_ ?_
    · exact (BoundedContinuousFunction.dist_coe_le_dist (f := BoundedContinuousFunction.shift τ₁ ub)
        (g := BoundedContinuousFunction.shift τ₂ ub) t).trans (le_max_left _ _)
    · exact (BoundedContinuousFunction.dist_coe_le_dist (f := BoundedContinuousFunction.shift τ₁ vb)
        (g := BoundedContinuousFunction.shift τ₂ vb) t).trans (le_max_right _ _)
  exact (bochner_almostPeriodic_iff uv).2 (isCompact_closure_range_of_dist_le 1 hdist hKpair)

/-- Pointwise sum of two Bohr almost periodic functions into a complete normed space is Bohr almost
periodic. -/
theorem isAlmostPeriodic_add {F : Type*} [NormedAddCommGroup F] [CompleteSpace F]
    {f g : ℝ → F} (hf : IsAlmostPeriodic f) (hg : IsAlmostPeriodic g) :
    IsAlmostPeriodic (fun x : ℝ ↦ f x + g x) :=
  isAlmostPeriodic_comp_continuous (isAlmostPeriodic_pair hf hg) continuous_add

/-- Pointwise product of two Bohr almost periodic functions into a complete normed ring is Bohr
almost periodic. -/
theorem isAlmostPeriodic_mul {R : Type*} [NormedRing R] [CompleteSpace R]
    {f g : ℝ → R} (hf : IsAlmostPeriodic f) (hg : IsAlmostPeriodic g) :
    IsAlmostPeriodic (fun x : ℝ ↦ f x * g x) :=
  isAlmostPeriodic_comp_continuous (isAlmostPeriodic_pair hf hg) continuous_mul

private lemma isAlmostPeriodic_finset_sum {ι F : Type*} [NormedAddCommGroup F] [CompleteSpace F]
    (s : Finset ι) {f : ι → ℝ → F} (hf : ∀ i : ι, IsAlmostPeriodic (f i)) :
    IsAlmostPeriodic (fun x : ℝ ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simp [isAlmostPeriodic_const (0 : F)]
  | insert i s hi ih =>
    simpa [Finset.sum_insert hi] using isAlmostPeriodic_add (hf i) ih

/-- Infinite series of Bohr almost periodic functions uniformly dominated by a summable nonnegative
sequence is Bohr almost periodic. -/
theorem isAlmostPeriodic_tsum_of_summable_norm {ι F : Type*} [NormedAddCommGroup F]
    [CompleteSpace F] {f : ι → ℝ → F} {M : ι → ℝ}
    (hf : ∀ i : ι, IsAlmostPeriodic (f i)) (hM : Summable M)
    (hbd : ∀ (i : ι) (x : ℝ), ‖f i x‖ ≤ M i) :
    IsAlmostPeriodic (fun x : ℝ ↦ ∑' i : ι, f i x) := by
  refine IsAlmostPeriodic.of_tendstoUniformly
    (l := (Filter.atTop : Filter (Finset ι)))
    (Eventually.of_forall fun s ↦ isAlmostPeriodic_finset_sum s hf) ?_
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have htail : Tendsto (fun s : Finset ι ↦ ∑' i : ↥(s : Set ι)ᶜ, M i.1) atTop (𝓝 0) := by
    have hsum : Tendsto (fun s : Finset ι ↦ ∑ i ∈ s, M i) atTop (𝓝 (∑' i : ι, M i)) := hM.hasSum
    have hsub : Tendsto (fun s : Finset ι ↦ (∑' i : ι, M i) - ∑ i ∈ s, M i) atTop (𝓝 0) := by
      simpa [sub_self] using (tendsto_const_nhds (x := ∑' i : ι, M i)).sub hsum
    refine hsub.congr fun s ↦ ?_
    exact (eq_sub_of_add_eq' (hM.sum_add_tsum_compl (s := s))).symm
  filter_upwards [htail (Iio_mem_nhds hε)] with s hs x
  have hfx : Summable (fun i : ι ↦ f i x) :=
    (hM.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ hbd i x)).of_norm
  have hcomp_M : Summable (fun i : ↥(s : Set ι)ᶜ ↦ M i.1) :=
    hM.subtype _
  rw [dist_eq_norm, ← hfx.sum_add_tsum_compl (s := s), add_sub_cancel_left]
  exact (tsum_of_norm_bounded hcomp_M.hasSum (fun i ↦ hbd i.1 x)).trans_lt hs

/-- Simultaneous strict `ε`-almost periods for a finite family of Bohr almost periodic functions are
relatively dense in `ℝ`. -/
theorem isRelativelyDense_finset_almostPeriods {ι F : Type*} [NormedAddCommGroup F]
    [CompleteSpace F] (s : Finset ι) {f : ι → ℝ → F}
    (hf : ∀ i ∈ s, IsAlmostPeriodic (f i)) {ε : ℝ} (hε : 0 < ε) :
    IsRelativelyDense {τ : ℝ | ∀ i ∈ s, ∀ x : ℝ, ‖f i (x + τ) - f i x‖ < ε} := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact isRelativelyDense_univ.mono fun _ _ _ hi ↦ absurd hi (Finset.notMem_empty _)
  · have : Nonempty ↥s := hs.to_subtype
    let g : ℝ → (↥s → F) := fun x i ↦ f i.1 x
    have hgb_bd : ∃ C : ℝ, ∀ t₁ t₂ : ℝ, dist (g t₁) (g t₂) ≤ C := by
      choose C hC using fun i : ↥s ↦ (hf i.1 i.2).bddAbove_range_dist
      refine ⟨max (Finset.univ.sup' Finset.univ_nonempty C) 0, fun t₁ t₂ ↦ ?_⟩
      refine (dist_pi_le_iff (le_max_right _ _)).2 fun i ↦ ?_
      exact (hC i t₁ t₂).trans ((Finset.le_sup' C (Finset.mem_univ i)).trans (le_max_left _ _))
    let gb : ℝ →ᵇ (↥s → F) :=
      { toFun := g
        continuous_toFun := continuous_pi fun i ↦ (hf i.1 i.2).continuous
        map_bounded' := hgb_bd }
    let fb : ↥s → ℝ →ᵇ F := fun i ↦ (hf i.1 i.2).toBoundedContinuousFunction
    let shiftVec : ℝ → (∀ i : ↥s, ℝ →ᵇ F) :=
      fun τ i ↦ BoundedContinuousFunction.shift τ (fb i)
    have hK_pi : IsCompact
        (Set.univ.pi fun i : ↥s ↦
          closure (Set.range fun τ : ℝ ↦ BoundedContinuousFunction.shift τ (fb i))) :=
      isCompact_univ_pi fun i ↦ (bochner_almostPeriodic_iff (fb i)).1 (hf i.1 i.2)
    have hK_vec : IsCompact (closure (Set.range shiftVec)) := by
      refine IsCompact.of_isClosed_subset hK_pi isClosed_closure (closure_minimal ?_ ?_)
      · rintro _ ⟨τ, rfl⟩ i _
        exact subset_closure ⟨τ, rfl⟩
      · exact isClosed_set_pi fun _ _ ↦ isClosed_closure
    have hdist : ∀ τ₁ τ₂ : ℝ,
        dist (BoundedContinuousFunction.shift τ₁ gb) (BoundedContinuousFunction.shift τ₂ gb) ≤
          1 * dist (shiftVec τ₁) (shiftVec τ₂) := by
      intro τ₁ τ₂
      rw [one_mul]
      refine (BoundedContinuousFunction.dist_le dist_nonneg).2 fun t ↦ ?_
      refine (dist_pi_le_iff dist_nonneg).2 fun i ↦ ?_
      refine (BoundedContinuousFunction.dist_coe_le_dist (f := shiftVec τ₁ i)
        (g := shiftVec τ₂ i) t).trans ?_
      exact dist_le_pi_dist (shiftVec τ₁) (shiftVec τ₂) i
    have hg_ap : IsAlmostPeriodic g :=
      (bochner_almostPeriodic_iff gb).2 (isCompact_closure_range_of_dist_le 1 hdist hK_vec)
    refine (hg_ap.2 (ε / 2) (half_pos hε)).mono fun τ hτ i hi x ↦ ?_
    have hle := (dist_le_pi_dist (g (x + τ)) (g x) ⟨i, hi⟩).trans (hτ x)
    rw [← dist_eq_norm]
    exact hle.trans_lt (half_lt_self hε)

/-- Complex exponential plane wave `x ↦ Complex.exp ((ω : ℂ) * Complex.I * (x : ℂ))` is
Bohr almost periodic on `ℝ`. -/
theorem isBohrAlmostPeriodic_exp_I_mul (ω : ℝ) :
    IsAlmostPeriodic (fun x : ℝ ↦ Complex.exp ((ω : ℂ) * Complex.I * (x : ℂ))) := by
  by_cases hω : ω = 0
  · subst hω
    simp [isAlmostPeriodic_const (1 : ℂ)]
  · have hωpos : 0 < 2 * Real.pi / |ω| := div_pos Real.two_pi_pos (abs_pos.2 hω)
    have hper : Function.Periodic
        (fun x : ℝ ↦ Complex.exp ((ω : ℂ) * Complex.I * (x : ℂ))) (2 * Real.pi / |ω|) := by
      intro x
      dsimp only
      have hshift : (ω : ℂ) * Complex.I * ((x + 2 * Real.pi / |ω| : ℝ) : ℂ) =
          (ω : ℂ) * Complex.I * (x : ℂ) +
            ((if 0 < ω then (1 : ℤ) else -1 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        rcases lt_or_gt_of_ne hω with hlt | hgt
        · rw [abs_of_neg hlt]
          simp only [hlt.not_gt, ↓reduceIte]
          push_cast
          have hne : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hω
          field_simp [hne]
        · rw [abs_of_pos hgt]
          simp only [hgt, ↓reduceIte]
          push_cast
          have hne : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hω
          field_simp [hne]
      rw [hshift, Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow,
        mul_one]
    exact hper.isAlmostPeriodic hωpos (by fun_prop)

/-- Embedding a real-valued Bohr almost periodic function into `ℂ` preserves Bohr almost
periodicity. -/
theorem isBohrAlmostPeriodic_ofReal {f : ℝ → ℝ} (hf : IsAlmostPeriodic f) :
    IsAlmostPeriodic (fun x : ℝ ↦ (f x : ℂ)) :=
  isAlmostPeriodic_comp_uniformContinuous hf Complex.ofRealCLM.uniformContinuous

/-- Complex exponential of a Bohr almost periodic function `f : ℝ → ℂ` is Bohr almost
periodic. -/
theorem isBohrAlmostPeriodic_cexp {f : ℝ → ℂ} (hf : IsAlmostPeriodic f) :
    IsAlmostPeriodic (fun x : ℝ ↦ Complex.exp (f x)) :=
  isAlmostPeriodic_comp_continuous hf Complex.continuous_exp

/-- Pointwise quotient of complex-valued Bohr almost periodic functions is Bohr almost periodic
when the denominator is uniformly bounded away from zero (`c ≤ ‖g x‖`, `c > 0`). -/
theorem isBohrAlmostPeriodic_div {f g : ℝ → ℂ} (hf : IsAlmostPeriodic f)
    (hg : IsAlmostPeriodic g) {c : ℝ} (hc : 0 < c) (hbd : ∀ x : ℝ, c ≤ ‖g x‖) :
    IsAlmostPeriodic (fun x : ℝ ↦ f x / g x) := by
  let invReg : ℂ → ℂ := fun z ↦
    starRingEnd ℂ z / (((max (‖z‖ ^ 2) (c ^ 2) : ℝ) : ℂ))
  have hcont : Continuous invReg := by
    refine Continuous.div Complex.continuous_conj ?_ fun z ↦ ?_
    · exact Complex.ofRealCLM.continuous.comp
        ((continuous_norm.pow 2).max continuous_const)
    · exact Complex.ofReal_ne_zero.2 (lt_of_lt_of_le (sq_pos_of_pos hc) (le_max_right _ _)).ne'
  have hginv : IsAlmostPeriodic (fun x : ℝ ↦ (g x)⁻¹) := by
    refine isAlmostPeriodic_congr (isAlmostPeriodic_comp_continuous hg hcont) fun x ↦ ?_
    dsimp only [invReg]
    have hsq : c ^ 2 ≤ ‖g x‖ ^ 2 := by nlinarith [hbd x]
    have hgx : g x ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le hc (hbd x))
    rw [max_eq_left hsq, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, inv_eq_one_div]
    field_simp [hgx]
  exact isAlmostPeriodic_congr (isAlmostPeriodic_mul hf hginv)
    fun x ↦ (div_eq_mul_inv (f x) (g x)).symm

end

public section

/-! ### Section 1: Almost Periodic Functions on Strips and on `ℂ` -/

/-- The open horizontal strip `{z : ℂ | a < (z.im : EReal) ∧ (z.im : EReal) < b}` for extended
endpoints `a b : EReal`. -/
@[expose] def openStrip (a b : EReal) : Set ℂ :=
  {z : ℂ | a < (z.im : EReal) ∧ (z.im : EReal) < b}

/-- Definitional unfolding of `openStrip`. -/
lemma openStrip_def (a b : EReal) :
    openStrip a b = {z : ℂ | a < (z.im : EReal) ∧ (z.im : EReal) < b} :=
  rfl

/-- Membership characterization for `openStrip`. -/
@[simp, grind =] lemma mem_openStrip_iff {a b : EReal} {z : ℂ} :
    z ∈ openStrip a b ↔ a < (z.im : EReal) ∧ (z.im : EReal) < b :=
  Iff.rfl

/-- For `a = ⊥` and `b = ⊤`, `openStrip ⊥ ⊤` is all of `ℂ`. -/
@[simp] theorem openStrip_bot_top : openStrip ⊥ ⊤ = univ := by
  ext z
  simp [EReal.bot_lt_coe, EReal.coe_lt_top]

/-- The set of `ε`-almost periods of `g : ℂ → ℂ` uniform on the closed horizontal substrip
`{z : ℂ | α ≤ z.im ∧ z.im ≤ β}`. -/
@[expose] def stripAlmostPeriods (g : ℂ → ℂ) (α β ε : ℝ) : Set ℝ :=
  {τ : ℝ | ∃ δ < ε, ∀ x : ℝ, ∀ y ∈ Icc α β,
    ‖g ((x + τ : ℝ) + (y : ℂ) * Complex.I) - g ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ δ}

/-- Definitional unfolding of `stripAlmostPeriods`. -/
lemma stripAlmostPeriods_def (g : ℂ → ℂ) (α β ε : ℝ) :
    stripAlmostPeriods g α β ε =
      {τ : ℝ | ∃ δ < ε, ∀ x : ℝ, ∀ y ∈ Icc α β,
        ‖g ((x + τ : ℝ) + (y : ℂ) * Complex.I) - g ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ δ} :=
  rfl

/-- Membership characterization for `stripAlmostPeriods`. -/
@[simp, grind =] lemma mem_stripAlmostPeriods_iff {g : ℂ → ℂ} {α β ε τ : ℝ} :
    τ ∈ stripAlmostPeriods g α β ε ↔
      ∃ δ < ε, ∀ x : ℝ, ∀ y ∈ Icc α β,
        ‖g ((x + τ : ℝ) + (y : ℂ) * Complex.I) - g ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ δ :=
  Iff.rfl

/-- A function `g : ℂ → ℂ` is **almost periodic on the strip** `openStrip a b` if it is
continuous on `openStrip a b` and for every closed horizontal substrip `[α, β] ⊂ (a, b)` and every
`ε > 0`, `stripAlmostPeriods g α β ε` is relatively dense in `ℝ`. -/
@[expose] def IsStripAlmostPeriodic (a b : EReal) (g : ℂ → ℂ) : Prop :=
  ContinuousOn g (openStrip a b) ∧
    ∀ α β : ℝ, a < (α : EReal) → (β : EReal) < b → α ≤ β →
      ∀ ε > 0, IsRelativelyDense (stripAlmostPeriods g α β ε)

/-- Definitional unfolding of `IsStripAlmostPeriodic`. -/
lemma isStripAlmostPeriodic_def (a b : EReal) (g : ℂ → ℂ) :
    IsStripAlmostPeriodic a b g =
      (ContinuousOn g (openStrip a b) ∧
        ∀ α β : ℝ, a < (α : EReal) → (β : EReal) < b → α ≤ β →
          ∀ ε > 0, IsRelativelyDense (stripAlmostPeriods g α β ε)) :=
  rfl

/-- Characterization of `IsStripAlmostPeriodic`. -/
@[grind =] lemma isStripAlmostPeriodic_iff {a b : EReal} {g : ℂ → ℂ} :
    IsStripAlmostPeriodic a b g ↔
      ContinuousOn g (openStrip a b) ∧
        ∀ α β : ℝ, a < (α : EReal) → (β : EReal) < b → α ≤ β →
          ∀ ε > 0, IsRelativelyDense (stripAlmostPeriods g α β ε) :=
  Iff.rfl

/-- An entire function `g : ℂ → ℂ` is an **almost periodic entire function** if it is
complex-differentiable everywhere on `ℂ` and strip-almost-periodic on `ℂ = openStrip ⊥ ⊤`. -/
@[expose] def IsEntireAlmostPeriodic (g : ℂ → ℂ) : Prop :=
  Differentiable ℂ g ∧ IsStripAlmostPeriodic ⊥ ⊤ g

/-- Definitional unfolding of `IsEntireAlmostPeriodic`. -/
lemma isEntireAlmostPeriodic_def (g : ℂ → ℂ) :
    IsEntireAlmostPeriodic g = (Differentiable ℂ g ∧ IsStripAlmostPeriodic ⊥ ⊤ g) :=
  rfl

/-- Characterization of `IsEntireAlmostPeriodic`. -/
@[grind =] lemma isEntireAlmostPeriodic_iff {g : ℂ → ℂ} :
    IsEntireAlmostPeriodic g ↔ Differentiable ℂ g ∧ IsStripAlmostPeriodic ⊥ ⊤ g :=
  Iff.rfl

/-- Every strip-almost-periodic function on `openStrip a b` restricts on every horizontal line
`y₀ ∈ (a, b)` to a Bohr almost periodic function `x ↦ g (x + y₀ * I)` on `ℝ`. -/
theorem IsStripAlmostPeriodic.isBohrAlmostPeriodic_horizontal {a b : EReal}
    {g : ℂ → ℂ} (hg : IsStripAlmostPeriodic a b g) {y₀ : ℝ}
    (ha : a < (y₀ : EReal)) (hb : (y₀ : EReal) < b) :
    IsAlmostPeriodic (fun x : ℝ ↦ g ((x : ℂ) + (y₀ : ℂ) * Complex.I)) := by
  refine ⟨?_, fun ε hε ↦ ?_⟩
  · have hline : Continuous (fun x : ℝ ↦ (x : ℂ) + (y₀ : ℂ) * Complex.I) := by fun_prop
    refine hg.1.comp_continuous hline fun x ↦ ?_
    simp [ha, hb]
  · refine (hg.2 y₀ y₀ ha hb le_rfl ε hε).mono ?_
    rintro τ ⟨δ, hδ, hle⟩ x
    have hpt := (hle x y₀ (left_mem_Icc.2 le_rfl)).trans hδ.le
    simpa [Complex.dist_eq, Complex.ofReal_add] using hpt

/-- Every almost periodic entire function restricts on every horizontal line `y = y₀` to a
Bohr almost periodic function on `ℝ`. -/
theorem IsEntireAlmostPeriodic.isBohrAlmostPeriodic_horizontal {g : ℂ → ℂ}
    (hg : IsEntireAlmostPeriodic g) (y₀ : ℝ) :
    IsAlmostPeriodic (fun x : ℝ ↦ g ((x : ℂ) + (y₀ : ℂ) * Complex.I)) :=
  hg.2.isBohrAlmostPeriodic_horizontal (EReal.bot_lt_coe y₀) (EReal.coe_lt_top y₀)

/-! ### Section 2: Almost Periodic Multisets on `ℝ` and Almost Periodic Sequences on `ℤ` -/

/-- A sequence `a : ℤ → ℝ` represents a **locally finite multiset** on `ℝ` if every compact
interval `[u, v]` contains only finitely many indices `n : ℤ`. -/
@[expose] def IsLocallyFiniteSeq (a : ℤ → ℝ) : Prop :=
  ∀ u v : ℝ, {n : ℤ | a n ∈ Icc u v}.Finite

/-- Definitional unfolding of `IsLocallyFiniteSeq`. -/
lemma isLocallyFiniteSeq_def (a : ℤ → ℝ) :
    IsLocallyFiniteSeq a = (∀ u v : ℝ, {n : ℤ | a n ∈ Icc u v}.Finite) :=
  rfl

/-- Characterization of `IsLocallyFiniteSeq`. -/
@[grind =] lemma isLocallyFiniteSeq_iff {a : ℤ → ℝ} :
    IsLocallyFiniteSeq a ↔ ∀ u v : ℝ, {n : ℤ | a n ∈ Icc u v}.Finite :=
  Iff.rfl

/-- Finiteness of `{n : ℤ | a n ∈ S}` for any bounded subset `S ⊆ Icc u v` when
`IsLocallyFiniteSeq a`. -/
theorem IsLocallyFiniteSeq.finite_preimage_of_subset_Icc {a : ℤ → ℝ} (ha : IsLocallyFiniteSeq a)
    {S : Set ℝ} {u v : ℝ} (hS : S ⊆ Icc u v) : {n : ℤ | a n ∈ S}.Finite :=
  (ha u v).subset fun _ hn ↦ hS hn

/-- Multiplicity-counted cardinality `#(A ∩ S)` of the multiset `A = {a_n}_{n ∈ ℤ}` in `S ⊆ ℝ`. -/
@[expose] noncomputable def multisetCount (a : ℤ → ℝ) (S : Set ℝ) : ℕ :=
  {n : ℤ | a n ∈ S}.ncard

/-- Definitional unfolding of `multisetCount`. -/
lemma multisetCount_def (a : ℤ → ℝ) (S : Set ℝ) :
    multisetCount a S = {n : ℤ | a n ∈ S}.ncard :=
  rfl

/-- Monotonicity of `multisetCount` on bounded sets. -/
theorem multisetCount_mono_of_subset_Icc {a : ℤ → ℝ} (ha : IsLocallyFiniteSeq a)
    {S T : Set ℝ} {u v : ℝ} (hST : S ⊆ T) (hT : T ⊆ Icc u v) :
    multisetCount a S ≤ multisetCount a T :=
  ncard_le_ncard (fun _ hn ↦ hST hn) (ha.finite_preimage_of_subset_Icc hT)

/-- Additivity of `multisetCount` over disjoint bounded subsets. -/
theorem multisetCount_union_of_subset_Icc {a : ℤ → ℝ} (ha : IsLocallyFiniteSeq a)
    {S T : Set ℝ} {u v : ℝ} (hdisj : Disjoint S T) (hS : S ⊆ Icc u v) (hT : T ⊆ Icc u v) :
    multisetCount a (S ∪ T) = multisetCount a S + multisetCount a T := by
  have hpre : {n : ℤ | a n ∈ S ∪ T} = {n : ℤ | a n ∈ S} ∪ {n : ℤ | a n ∈ T} := rfl
  have hdisj' : Disjoint {n : ℤ | a n ∈ S} {n : ℤ | a n ∈ T} :=
    Set.disjoint_left.2 fun _ hnS hnT ↦ Set.disjoint_left.1 hdisj hnS hnT
  rw [multisetCount_def, hpre, ncard_union_eq hdisj'
    (ha.finite_preimage_of_subset_Icc hS) (ha.finite_preimage_of_subset_Icc hT)]
  rfl

/-- Multiplicity count of a multiset is invariant under re-indexing by a permutation of `ℤ`. -/
theorem multisetCount_comp_perm (a : ℤ → ℝ) (π : Equiv.Perm ℤ) (S : Set ℝ) :
    multisetCount (a ∘ π) S = multisetCount a S := by
  have himg : π '' {n : ℤ | (a ∘ π) n ∈ S} = {m : ℤ | a m ∈ S} := by
    ext m
    exact ⟨by rintro ⟨n, hn, rfl⟩; exact hn, fun hm ↦ ⟨π.symm m, by simpa using hm, by simp⟩⟩
  rw [multisetCount_def, multisetCount_def, ← himg, Set.ncard_image_of_injective _ π.injective]

/-- The set of `ε`-almost periods of the multiset `A = {a_n}_{n ∈ ℤ}`: shifts `τ : ℝ` for which
there exists a bijection `σ : Equiv.Perm ℤ` with `sup_n |a n + τ - a (σ n)| < ε`. -/
@[expose] def multisetAlmostPeriods (a : ℤ → ℝ) (ε : ℝ) : Set ℝ :=
  {τ : ℝ | ∃ σ : Equiv.Perm ℤ, ∃ δ < ε, ∀ n : ℤ, |a n + τ - a (σ n)| ≤ δ}

/-- Definitional unfolding of `multisetAlmostPeriods`. -/
lemma multisetAlmostPeriods_def (a : ℤ → ℝ) (ε : ℝ) :
    multisetAlmostPeriods a ε =
      {τ : ℝ | ∃ σ : Equiv.Perm ℤ, ∃ δ < ε, ∀ n : ℤ, |a n + τ - a (σ n)| ≤ δ} :=
  rfl

/-- Membership characterization for `multisetAlmostPeriods`. -/
@[simp, grind =] lemma mem_multisetAlmostPeriods_iff {a : ℤ → ℝ} {ε τ : ℝ} :
    τ ∈ multisetAlmostPeriods a ε ↔
      ∃ σ : Equiv.Perm ℤ, ∃ δ < ε, ∀ n : ℤ, |a n + τ - a (σ n)| ≤ δ :=
  Iff.rfl

/-- A locally finite multiset `A = {a_n}_{n ∈ ℤ} ⊂ ℝ` is **almost periodic** (Krein–Levin) if
for every `ε > 0`, `multisetAlmostPeriods a ε` is relatively dense in `ℝ`. -/
@[expose] def IsAlmostPeriodicMultiset (a : ℤ → ℝ) : Prop :=
  IsLocallyFiniteSeq a ∧ ∀ ε > 0, IsRelativelyDense (multisetAlmostPeriods a ε)

/-- Definitional unfolding of `IsAlmostPeriodicMultiset`. -/
lemma isAlmostPeriodicMultiset_def (a : ℤ → ℝ) :
    IsAlmostPeriodicMultiset a =
      (IsLocallyFiniteSeq a ∧ ∀ ε > 0, IsRelativelyDense (multisetAlmostPeriods a ε)) :=
  rfl

/-- Characterization of `IsAlmostPeriodicMultiset`. -/
@[grind =] lemma isAlmostPeriodicMultiset_iff {a : ℤ → ℝ} :
    IsAlmostPeriodicMultiset a ↔
      IsLocallyFiniteSeq a ∧ ∀ ε > 0, IsRelativelyDense (multisetAlmostPeriods a ε) :=
  Iff.rfl

/-- Almost periodicity of a multiset is invariant under re-indexing by a permutation of `ℤ`. -/
theorem isAlmostPeriodicMultiset_comp_perm {a : ℤ → ℝ} (π : Equiv.Perm ℤ) :
    IsAlmostPeriodicMultiset (a ∘ π) ↔ IsAlmostPeriodicMultiset a := by
  have hlf : IsLocallyFiniteSeq (a ∘ π) ↔ IsLocallyFiniteSeq a := by
    refine ⟨fun h u v ↦ ?_, fun h u v ↦ ?_⟩
    · have hsub : {n : ℤ | a n ∈ Icc u v} = π '' {m : ℤ | (a ∘ π) m ∈ Icc u v} := by
        ext n
        exact ⟨fun hn ↦ ⟨π.symm n, by simpa using hn, by simp⟩,
          by rintro ⟨m, hm, rfl⟩; exact hm⟩
      rw [hsub]
      exact (h u v).image π
    · have hsub : {m : ℤ | (a ∘ π) m ∈ Icc u v} = π.symm '' {n : ℤ | a n ∈ Icc u v} := by
        ext m
        exact ⟨fun hm ↦ ⟨π m, hm, by simp⟩, by rintro ⟨n, hn, rfl⟩; simpa using hn⟩
      rw [hsub]
      exact (h u v).image π.symm
  have hap : ∀ ε : ℝ, multisetAlmostPeriods (a ∘ π) ε = multisetAlmostPeriods a ε := by
    intro ε
    ext τ
    simp only [mem_multisetAlmostPeriods_iff, Function.comp_apply]
    refine ⟨fun ⟨σ, δ, hδ, hle⟩ ↦ ⟨π.symm.trans (σ.trans π), δ, hδ, fun n ↦ ?_⟩,
      fun ⟨σ, δ, hδ, hle⟩ ↦ ⟨π.trans (σ.trans π.symm), δ, hδ, fun m ↦ ?_⟩⟩
    · simpa using hle (π.symm n)
    · simpa using hle (π m)
  simp [isAlmostPeriodicMultiset_iff, hlf, hap]

/-- Positive rescaling `n ↦ c * a n` (`c > 0`) preserves almost periodicity of multisets. -/
theorem IsAlmostPeriodicMultiset.const_mul {a : ℤ → ℝ} (ha : IsAlmostPeriodicMultiset a)
    {c : ℝ} (hc : 0 < c) : IsAlmostPeriodicMultiset (fun n ↦ c * a n) := by
  refine ⟨fun u v ↦ ?_, fun ε hε ↦ ?_⟩
  · have heq : {n : ℤ | c * a n ∈ Icc u v} = {n : ℤ | a n ∈ Icc (u / c) (v / c)} := by
      ext n
      simp only [mem_ofPred_eq, mem_Icc, div_le_iff₀ hc, le_div_iff₀ hc]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    rw [heq]
    exact ha.1 (u / c) (v / c)
  · obtain ⟨L, hL, hrel⟩ := isRelativelyDense_real_iff_Ioo.1 (ha.2 (ε / c) (div_pos hε hc))
    refine isRelativelyDense_real_iff_Ioo.2 ⟨c * L, mul_pos hc hL, fun x ↦ ?_⟩
    obtain ⟨τ, hτ, σ, δ, hδ, hle⟩ := hrel (x / c)
    have hδ' : c * δ < ε := by
      have h1 := (mul_lt_mul_iff_right₀ hc).2 hδ
      rwa [mul_div_cancel₀ _ hc.ne'] at h1
    refine ⟨c * τ, ⟨?_, ?_⟩, σ, c * δ, hδ', fun n ↦ ?_⟩
    · have h1 : (x / c) * c < τ * c := mul_lt_mul_of_pos_right hτ.1 hc
      rw [div_mul_cancel₀ _ hc.ne', mul_comm] at h1
      exact h1
    · have h2 : τ * c < (x / c + L) * c := mul_lt_mul_of_pos_right hτ.2 hc
      rw [add_mul, div_mul_cancel₀ _ hc.ne'] at h2
      linarith
    · have habs : |c * a n + c * τ - c * a (σ n)| = c * |a n + τ - a (σ n)| := by
        rw [show c * a n + c * τ - c * a (σ n) = c * (a n + τ - a (σ n)) by ring,
          abs_mul, abs_of_pos hc]
      rw [habs]
      exact mul_le_mul_of_nonneg_left (hle n) hc.le

/-- A subset `S ⊆ ℤ` is **relatively dense** in `ℤ` if there exists `L : ℕ` (`0 < L`) such that
every integer interval `(m, m + L)` meets `S`. -/
@[expose] def IsIntRelativelyDense (S : Set ℤ) : Prop :=
  ∃ L : ℕ, 0 < L ∧ ∀ m : ℤ, ∃ h ∈ Ioo m (m + (L : ℤ)), h ∈ S

/-- Definitional unfolding of `IsIntRelativelyDense`. -/
lemma isIntRelativelyDense_def (S : Set ℤ) :
    IsIntRelativelyDense S =
      (∃ L : ℕ, 0 < L ∧ ∀ m : ℤ, ∃ h ∈ Ioo m (m + (L : ℤ)), h ∈ S) :=
  rfl

/-- Characterization of `IsIntRelativelyDense`. -/
@[grind =] lemma isIntRelativelyDense_iff {S : Set ℤ} :
    IsIntRelativelyDense S ↔
      ∃ L : ℕ, 0 < L ∧ ∀ m : ℤ, ∃ h ∈ Ioo m (m + (L : ℤ)), h ∈ S :=
  Iff.rfl

/-- The set of `ε`-almost periods `h : ℤ` of a sequence `φ : ℤ → ℝ`. -/
@[expose] def intAlmostPeriods (φ : ℤ → ℝ) (ε : ℝ) : Set ℤ :=
  {h : ℤ | ∃ δ < ε, ∀ n : ℤ, |φ (n + h) - φ n| ≤ δ}

/-- Definitional unfolding of `intAlmostPeriods`. -/
lemma intAlmostPeriods_def (φ : ℤ → ℝ) (ε : ℝ) :
    intAlmostPeriods φ ε = {h : ℤ | ∃ δ < ε, ∀ n : ℤ, |φ (n + h) - φ n| ≤ δ} :=
  rfl

/-- Membership characterization for `intAlmostPeriods`. -/
@[simp, grind =] lemma mem_intAlmostPeriods_iff {φ : ℤ → ℝ} {ε : ℝ} {h : ℤ} :
    h ∈ intAlmostPeriods φ ε ↔ ∃ δ < ε, ∀ n : ℤ, |φ (n + h) - φ n| ≤ δ :=
  Iff.rfl

/-- A mapping `φ : ℤ → ℝ` is **Bohr almost periodic on `ℤ`** if for every `ε > 0`, the set
`intAlmostPeriods φ ε` is relatively dense in `ℤ`. -/
@[expose] def IsIntBohrAlmostPeriodic (φ : ℤ → ℝ) : Prop :=
  ∀ ε > 0, IsIntRelativelyDense (intAlmostPeriods φ ε)

/-- Definitional unfolding of `IsIntBohrAlmostPeriodic`. -/
lemma isIntBohrAlmostPeriodic_def (φ : ℤ → ℝ) :
    IsIntBohrAlmostPeriodic φ = (∀ ε > 0, IsIntRelativelyDense (intAlmostPeriods φ ε)) :=
  rfl

/-- Characterization of `IsIntBohrAlmostPeriodic`. -/
@[grind =] lemma isIntBohrAlmostPeriodic_iff {φ : ℤ → ℝ} :
    IsIntBohrAlmostPeriodic φ ↔ ∀ ε > 0, IsIntRelativelyDense (intAlmostPeriods φ ε) :=
  Iff.rfl

/-- Every Bohr almost periodic sequence `φ : ℤ → ℝ` is uniformly bounded. -/
theorem IsIntBohrAlmostPeriodic.exists_abs_le {φ : ℤ → ℝ} (hφ : IsIntBohrAlmostPeriodic φ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℤ, |φ n| ≤ M := by
  classical
  obtain ⟨L, _, hrel⟩ := hφ 1 zero_lt_one
  let s : Finset ℤ := Finset.Icc (0 : ℤ) (L : ℤ)
  have hs0 : (0 : ℤ) ∈ s := Finset.mem_Icc.2 ⟨le_rfl, Nat.cast_nonneg L⟩
  let M₀ : ℝ := s.sup' ⟨0, hs0⟩ (fun k ↦ |φ k|)
  refine ⟨M₀ + 1, ?_, fun n ↦ ?_⟩
  · have h0 : 0 ≤ M₀ := (abs_nonneg _).trans (Finset.le_sup' (fun k : ℤ ↦ |φ k|) hs0)
    linarith
  · obtain ⟨h, hh, δ, hδ, hle⟩ := hrel (-n)
    have hmem : n + h ∈ s := Finset.mem_Icc.2 ⟨by linarith [hh.1], by linarith [hh.2]⟩
    have hnh : |φ (n + h)| ≤ M₀ := Finset.le_sup' (fun k : ℤ ↦ |φ k|) hmem
    calc |φ n|
        = |φ (n + h) - (φ (n + h) - φ n)| := by ring_nf
      _ ≤ |φ (n + h)| + |φ (n + h) - φ n| := abs_sub _ _
      _ ≤ M₀ + 1 := add_le_add hnh ((hle n).trans hδ.le)

/-! ### Section 3: Canonical Products and Pure-Point Tempered Fourier Transforms -/

/-- The `n`-th symmetric pair factor `(1 - z / a_{n+1})(1 - z / a_{-(n+1)})` in the canonical
infinite product for `A = {a_k}_{k ∈ ℤ}`. -/
@[expose] noncomputable def canonicalProductTerm (a : ℤ → ℝ) (z : ℂ) (n : ℕ) : ℂ :=
  (1 - z / (a ((n : ℤ) + 1) : ℂ)) * (1 - z / (a (-((n : ℤ) + 1)) : ℂ))

/-- Definitional unfolding of `canonicalProductTerm`. -/
lemma canonicalProductTerm_def (a : ℤ → ℝ) (z : ℂ) (n : ℕ) :
    canonicalProductTerm a z n =
      (1 - z / (a ((n : ℤ) + 1) : ℂ)) * (1 - z / (a (-((n : ℤ) + 1)) : ℂ)) :=
  rfl

/-- The canonical entire product `f(z) = (1 - z/a_0) ∏_{n ≥ 1} (1 - z/a_n)(1 - z/a_{-n})`
associated to `A = {a_k}_{k ∈ ℤ}` (`0 ∉ A`). -/
@[expose] noncomputable def canonicalProduct (a : ℤ → ℝ) (z : ℂ) : ℂ :=
  (1 - z / (a 0 : ℂ)) * ∏' n : ℕ, canonicalProductTerm a z n

/-- Definitional unfolding of `canonicalProduct`. -/
lemma canonicalProduct_def (a : ℤ → ℝ) (z : ℂ) :
    canonicalProduct a z = (1 - z / (a 0 : ℂ)) * ∏' n : ℕ, canonicalProductTerm a z n :=
  rfl

/-- The small-frequency exponential factor
`g(z) = ∑_{γ ∈ Γ ∩ (0, 1)} b_γ (e^{2π i γ z} - 1) / γ`. -/
@[expose] noncomputable def smallFreqExponent (Γ : Set ℝ) (b : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∑' γ : {γ : ℝ // γ ∈ Γ ∩ Ioo 0 1},
    b γ.1 * ((Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) * z) - 1) / (γ.1 : ℂ))

/-- Definitional unfolding of `smallFreqExponent`. -/
lemma smallFreqExponent_def (Γ : Set ℝ) (b : ℝ → ℂ) (z : ℂ) :
    smallFreqExponent Γ b z =
      ∑' γ : {γ : ℝ // γ ∈ Γ ∩ Ioo 0 1},
        b γ.1 * ((Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) * z) - 1) / (γ.1 : ℂ)) :=
  rfl

/-- The explicit almost periodic entire function `F(z) = e^{g(z)} f(z)` constructed from the
spectral data `(Γ, b)` and zero multiset `A = {a_n}_{n ∈ ℤ}`. -/
@[expose] noncomputable def canonicalEntireAP (a : ℤ → ℝ) (Γ : Set ℝ) (b : ℝ → ℂ) (z : ℂ) : ℂ :=
  Complex.exp (smallFreqExponent Γ b z) * canonicalProduct a z

/-- Definitional unfolding of `canonicalEntireAP`. -/
lemma canonicalEntireAP_def (a : ℤ → ℝ) (Γ : Set ℝ) (b : ℝ → ℂ) (z : ℂ) :
    canonicalEntireAP a Γ b z = Complex.exp (smallFreqExponent Γ b z) * canonicalProduct a z :=
  rfl

/-- The atomic counting measure `μ_A = ∑_{n ∈ ℤ} δ_{a_n}` associated to `a : ℤ → ℝ`. -/
@[expose] noncomputable def multisetMeasure (a : ℤ → ℝ) : Measure ℝ :=
  Measure.sum fun n : ℤ ↦ Measure.dirac (a n)

/-- Definitional unfolding of `multisetMeasure`. -/
lemma multisetMeasure_def (a : ℤ → ℝ) :
    multisetMeasure a = Measure.sum fun n : ℤ ↦ Measure.dirac (a n) :=
  rfl

/-- The total-variation measure `|μ̂| = ∑_{γ ∈ Γ} ‖b_γ‖ δ_γ` associated to a pure-point
spectral measure `∑_{γ ∈ Γ} b_γ δ_γ`. -/
@[expose] noncomputable def spectralTotalVariation (Γ : Set ℝ) (b : ℝ → ℂ) : Measure ℝ :=
  Measure.sum fun γ : Γ ↦ ENNReal.ofReal ‖b γ.1‖ • Measure.dirac γ.1

/-- Definitional unfolding of `spectralTotalVariation`. -/
lemma spectralTotalVariation_def (Γ : Set ℝ) (b : ℝ → ℂ) :
    spectralTotalVariation Γ b =
      Measure.sum fun γ : Γ ↦ ENNReal.ofReal ‖b γ.1‖ • Measure.dirac γ.1 :=
  rfl

/-- Distributional Fourier-quasicrystal hypothesis of Section 3: `μ_A = ∑_{n ∈ ℤ} δ_{a_n}` is a
locally finite measure of temperate growth whose distributional Fourier transform on `𝓢'(ℝ, ℂ)` is
a pure-point complex measure `∑_{γ ∈ Γ} b_γ δ_γ` with countable support `Γ` and temperate total
variation `|μ̂| = spectralTotalVariation Γ b`. -/
@[expose] def IsPurePointTemperedFourier (a : ℤ → ℝ) (Γ : Set ℝ) (b : ℝ → ℂ) : Prop :=
  IsLocallyFiniteMeasure (multisetMeasure a) ∧
    ∃ hμ : (multisetMeasure a).HasTemperateGrowth,
      Γ.Countable ∧
      Function.support b ⊆ Γ ∧
      (spectralTotalVariation Γ b).HasTemperateGrowth ∧
      (∀ ψ : 𝓢(ℝ, ℂ),
        (Summable fun γ : Γ ↦ b γ.1 * ψ γ.1) ∧
          (𝓕 ((multisetMeasure a).toTemperedDistribution (hμ := hμ))) ψ =
            ∑' γ : Γ, b γ.1 * ψ γ.1)

/-- Definitional unfolding of `IsPurePointTemperedFourier`. -/
lemma isPurePointTemperedFourier_def (a : ℤ → ℝ) (Γ : Set ℝ) (b : ℝ → ℂ) :
    IsPurePointTemperedFourier a Γ b =
      (IsLocallyFiniteMeasure (multisetMeasure a) ∧
        ∃ hμ : (multisetMeasure a).HasTemperateGrowth,
          Γ.Countable ∧
          Function.support b ⊆ Γ ∧
          (spectralTotalVariation Γ b).HasTemperateGrowth ∧
          (∀ ψ : 𝓢(ℝ, ℂ),
            (Summable fun γ : Γ ↦ b γ.1 * ψ γ.1) ∧
              (𝓕 ((multisetMeasure a).toTemperedDistribution (hμ := hμ))) ψ =
                ∑' γ : Γ, b γ.1 * ψ γ.1)) :=
  rfl

/-- The atomic counting measure `μ_A` is invariant under re-indexing `a` by a permutation of
`ℤ`. -/
theorem multisetMeasure_comp_perm (a : ℤ → ℝ) (π : Equiv.Perm ℤ) :
    multisetMeasure (a ∘ π) = multisetMeasure a := by
  ext s hs
  simp only [multisetMeasure, Measure.sum_apply _ hs, Function.comp_apply]
  exact π.tsum_eq fun n : ℤ ↦ Measure.dirac (a n) s

/-- Pure-point tempered Fourier transform property is invariant under re-indexing `a` by a
permutation of `ℤ`. -/
theorem isPurePointTemperedFourier_comp_perm {a : ℤ → ℝ} {Γ : Set ℝ} {b : ℝ → ℂ}
    (π : Equiv.Perm ℤ) :
    IsPurePointTemperedFourier (a ∘ π) Γ b ↔ IsPurePointTemperedFourier a Γ b := by
  simp only [isPurePointTemperedFourier_def, multisetMeasure_comp_perm]

end
end Papers.arxiv_2308_07585
