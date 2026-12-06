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

public import Papers.arxiv_2308_07585.Density

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Order.KonigLemma

/-!
# Almost Periodicity of Multisets with Pure-Point Tempered Fourier Transform

Formalization of Favorov (2019) Lemma 1 as used in Section 3 of S. Yu. Favorov, *"Generalized
Fourier quasicrystals and almost periodic sets"* (`arXiv:2308.07585v1`):

1. **Shifted Poisson summation (`IsPurePointTemperedFourier.tsum_schwartz_eq_fourier`)**:
   for any multiset `A = {a_n}_{n ∈ ℤ}` whose counting measure `μ_A = ∑_{n ∈ ℤ} δ_{a_n}` has
   pure-point tempered distributional Fourier transform `∑_{γ ∈ Γ} b_γ δ_γ`, any Schwartz test
   function `ψ : 𝓢(ℝ, ℂ)`, and any shift `x : ℝ`, both `n ↦ ψ (a n - x)` and
   `γ ↦ b_γ (𝓕⁻ ψ)(γ) e^{2π i γ x}` are summable with equal `tsum`s.
2. **Bohr almost periodicity of Schwartz convolutions
   (`IsPurePointTemperedFourier.isBohrAlmostPeriodic_conv`)**:
   `x ↦ ∑' n : ℤ, ψ (a n - x)` is Bohr almost periodic on `ℝ` for every `ψ : 𝓢(ℝ, ℂ)`.
3. **Local finiteness and uniform unit-interval counting bound
   (`IsPurePointTemperedFourier.exists_unit_bound`)**:
   `A` is locally finite (`IsLocallyFiniteSeq a`) and admits a uniform bound `K > 0` on
   `multisetCount a (Set.Icc x (x + 1))` over all `x : ℝ`.
4. **Krein–Levin almost periodicity (`favorov2019_lemma1`)**:
   every multiset `A = {a_n}_{n ∈ ℤ}` satisfying `IsPurePointTemperedFourier a Γ b` is an
   almost periodic multiset (`IsAlmostPeriodicMultiset a`), proved via smooth bump functions on
   fine subcells, simultaneous Bohr almost periods, Hall's marriage theorem on finite windows,
   and Kőnig's infinity lemma.

## Main declarations

* `Papers.arxiv_2308_07585.IsPurePointTemperedFourier.tsum_schwartz_eq_fourier`,
  `Papers.arxiv_2308_07585.IsPurePointTemperedFourier.isBohrAlmostPeriodic_conv`,
  `Papers.arxiv_2308_07585.IsPurePointTemperedFourier.exists_unit_bound`,
  `Papers.arxiv_2308_07585.favorov2019_lemma1`.

## Source correspondence

* `main.tex` (`arXiv:2308.07585v1`, `main.tex:343`, Favorov 2019 Lemma 1):
  almost periodicity of the multiset `A = {a_n}_{n ∈ ℤ}` when `μ_A` is a temperate distribution
  with pure-point tempered Fourier transform `∑_{γ ∈ Γ} b_γ δ_γ`.

## Formalization Notes

None.
-/

open Filter MeasureTheory Metric Set
open scoped Topology SchwartzMap FourierTransform RealInnerProductSpace

namespace Papers.arxiv_2308_07585

public section

/-! ### Poisson Summation and Bohr Almost Periodic Convolutions -/

private lemma fourierInv_compSubConstCLM_apply (ψ : 𝓢(ℝ, ℂ)) (x ξ : ℝ) :
    (𝓕⁻ (ψ.compSubConstCLM ℂ x)) ξ =
      (𝓕⁻ ψ) ξ * Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)) := by
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq', SchwartzMap.fourierInv_coe,
    Real.fourierInv_eq']
  have hshift :
      (∫ v : ℝ, Complex.exp (↑(2 * Real.pi * ⟪v, ξ⟫) * Complex.I) •
        (ψ.compSubConstCLM ℂ x) v) =
      ∫ u : ℝ, Complex.exp (↑(2 * Real.pi * ⟪u + x, ξ⟫) * Complex.I) •
        (ψ.compSubConstCLM ℂ x) (u + x) :=
    (integral_add_right_eq_self
      (fun v : ℝ ↦ Complex.exp (↑(2 * Real.pi * ⟪v, ξ⟫) * Complex.I) •
        (ψ.compSubConstCLM ℂ x) v) x).symm
  rw [hshift, ← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  dsimp only
  rw [SchwartzMap.compSubConstCLM_apply, add_sub_cancel_right]
  simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]
  have hexp :
      Complex.exp (↑(2 * Real.pi * (ξ * (u + x))) * Complex.I) =
        Complex.exp (↑(2 * Real.pi * (ξ * u)) * Complex.I) *
          Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hexp]
  ring

/-- Shifted Poisson summation formula for a multiset `A = {a_n}_{n ∈ ℤ}` whose counting measure
`μ_A = ∑_{n ∈ ℤ} δ_{a_n}` has pure-point tempered Fourier transform `∑_{γ ∈ Γ} b_γ δ_γ`: for every
Schwartz function `ψ : 𝓢(ℝ, ℂ)` and `x : ℝ`, both `n ↦ ψ (a n - x)` and
`γ ↦ b_γ (𝓕⁻ ψ)(γ) e^{2π i γ x}` are summable and have equal `tsum`s. -/
theorem IsPurePointTemperedFourier.tsum_schwartz_eq_fourier {a : ℤ → ℝ} {Γ : Set ℝ} {b : ℝ → ℂ}
    (hft : IsPurePointTemperedFourier a Γ b) (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    Summable (fun n : ℤ ↦ ψ (a n - x)) ∧
      Summable (fun γ : Γ ↦
        b γ.1 * (𝓕⁻ ψ) γ.1 * Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) * (x : ℂ))) ∧
      ∑' n : ℤ, ψ (a n - x) =
        ∑' γ : Γ,
          b γ.1 * (𝓕⁻ ψ) γ.1 * Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) * (x : ℂ)) := by
  obtain ⟨_, hμ, _, _, _, hspec⟩ := hft
  let ψx : 𝓢(ℝ, ℂ) := ψ.compSubConstCLM ℂ x
  let φ : 𝓢(ℝ, ℂ) := 𝓕⁻ ψx
  obtain ⟨hsum_φ, heq_φ⟩ := hspec φ
  have hterm : ∀ γ : Γ,
      b γ.1 * φ γ.1 =
        b γ.1 * (𝓕⁻ ψ) γ.1 * Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) * (x : ℂ)) := by
    intro γ
    dsimp only [φ, ψx]
    rw [fourierInv_compSubConstCLM_apply ψ x γ.1]
    ring
  have hsum_γ : Summable (fun γ : Γ ↦
      b γ.1 * (𝓕⁻ ψ) γ.1 * Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) * (x : ℂ))) := by
    simpa only [hterm] using hsum_φ
  have hint_μ : Integrable (fun v : ℝ ↦ ψx v) (multisetMeasure a) := ψx.integrable
  have hint_sum : Integrable (fun v : ℝ ↦ ψx v) (Measure.sum fun n : ℤ ↦ Measure.dirac (a n)) := by
    simpa only [multisetMeasure_def] using hint_μ
  have hsum_n_norm : Summable (fun n : ℤ ↦ ‖ψ (a n - x)‖) := by
    have hs := (integrable_sum_measure_iff.1 hint_sum).2
    simpa only [integral_dirac, ψx, SchwartzMap.compSubConstCLM_apply] using hs
  have hsum_n : Summable (fun n : ℤ ↦ ψ (a n - x)) := hsum_n_norm.of_norm
  have hdist_eval :
      (𝓕 ((multisetMeasure a).toTemperedDistribution (hμ := hμ))) φ = ∑' n : ℤ, ψ (a n - x) := by
    rw [TemperedDistribution.fourier_apply]
    have hinv : 𝓕 φ = ψx := FourierTransform.fourier_fourierInv_eq ψx
    rw [hinv, Measure.toTemperedDistribution_apply (multisetMeasure a)]
    change ∫ v : ℝ, ψx v ∂(multisetMeasure a) = ∑' n : ℤ, ψ (a n - x)
    rw [multisetMeasure_def, integral_sum_measure hint_sum]
    refine tsum_congr fun n ↦ ?_
    rw [integral_dirac]
    rfl
  refine ⟨hsum_n, hsum_γ, ?_⟩
  rw [← hdist_eval, heq_φ]
  exact tsum_congr hterm

/-- For every Schwartz test function `ψ : 𝓢(ℝ, ℂ)`, the convolution `x ↦ ∑' n : ℤ, ψ (a n - x)` of
a pure-point-Fourier counting measure `μ_A` with `ψ` is Bohr almost periodic on `ℝ`. -/
theorem IsPurePointTemperedFourier.isBohrAlmostPeriodic_conv {a : ℤ → ℝ} {Γ : Set ℝ} {b : ℝ → ℂ}
    (hft : IsPurePointTemperedFourier a Γ b) (ψ : 𝓢(ℝ, ℂ)) :
    IsAlmostPeriodic (fun x : ℝ ↦ ∑' n : ℤ, ψ (a n - x)) := by
  have hcongr : ∀ x : ℝ, (fun y : ℝ ↦ ∑' n : ℤ, ψ (a n - y)) x =
      ∑' γ : Γ, b γ.1 * (𝓕⁻ ψ) γ.1 *
        Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) * (x : ℂ)) :=
    fun x ↦ (hft.tsum_schwartz_eq_fourier ψ x).2.2
  refine isAlmostPeriodic_congr ?_ (fun x ↦ (hcongr x).symm)
  obtain ⟨_, _, _, _, _, hspec⟩ := hft
  have hsum0 : Summable (fun γ : Γ ↦ b γ.1 * (𝓕⁻ ψ) γ.1) := (hspec (𝓕⁻ ψ)).1
  have hnorm_eq : ∀ (γ : Γ) (x : ℝ),
      ‖b γ.1 * (𝓕⁻ ψ) γ.1 * Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) * (x : ℂ))‖ =
        ‖b γ.1 * (𝓕⁻ ψ) γ.1‖ := by
    intro γ x
    have hexp_eq :
        2 * Real.pi * Complex.I * (γ.1 : ℂ) * (x : ℂ) =
          ((2 * Real.pi * γ.1 * x : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [norm_mul, hexp_eq, Complex.norm_exp_ofReal_mul_I, mul_one]
  refine isAlmostPeriodic_tsum_of_summable_norm (fun γ ↦ ?_) hsum0.norm
    (fun γ x ↦ (hnorm_eq γ x).le)
  have hexp_ap : IsAlmostPeriodic
      (fun x : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) * (x : ℂ))) := by
    refine isAlmostPeriodic_congr (isBohrAlmostPeriodic_exp_I_mul (2 * Real.pi * γ.1))
      fun x ↦ ?_
    congr 1
    push_cast
    ring
  refine isAlmostPeriodic_congr (isAlmostPeriodic_smul hexp_ap (b γ.1 * (𝓕⁻ ψ) γ.1)) fun x ↦ ?_
  simp only [smul_eq_mul]

/-! ### Smooth Bump Functions and Uniform Local Counting Bound -/

private noncomputable def intervalBumpSchwartz (u v : ℝ) {δ : ℝ} (huv : u ≤ v) (hδ : 0 < δ) :
    𝓢(ℝ, ℂ) := by
  let c : ℝ := (u + v) / 2
  let rIn : ℝ := (v - u) / 2 + δ / 4
  let rOut : ℝ := (v - u) / 2 + δ
  have hrIn : 0 < rIn := by dsimp only [rIn]; linarith
  have hrOut : rIn < rOut := by dsimp only [rIn, rOut]; linarith
  let b : ContDiffBump c := ContDiffBump.mk rIn rOut hrIn hrOut
  let g : ℝ → ℂ := Complex.ofReal ∘ b
  have hg_supp : HasCompactSupport g := b.hasCompactSupport.comp_left rfl
  have hg_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g :=
    Complex.ofRealCLM.contDiff.comp b.contDiff
  exact hg_supp.toSchwartzMap hg_smooth

private lemma intervalBumpSchwartz_re_nonneg (u v : ℝ) {δ : ℝ} (huv : u ≤ v) (hδ : 0 < δ) (t : ℝ) :
    0 ≤ (intervalBumpSchwartz u v huv hδ t).re :=
  ContDiffBump.nonneg _

private lemma intervalBumpSchwartz_re_le_one (u v : ℝ) {δ : ℝ} (huv : u ≤ v) (hδ : 0 < δ) (t : ℝ) :
    (intervalBumpSchwartz u v huv hδ t).re ≤ 1 :=
  ContDiffBump.le_one _

private lemma intervalBumpSchwartz_re_eq_one {u v t : ℝ} {δ : ℝ} (huv : u ≤ v) (hδ : 0 < δ)
    (ht : t ∈ Icc u v) : (intervalBumpSchwartz u v huv hδ t).re = 1 := by
  refine ContDiffBump.one_of_mem_closedBall _ ?_
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
  constructor <;> linarith [ht.1, ht.2]

private lemma intervalBumpSchwartz_re_eq_zero {u v t : ℝ} {δ : ℝ} (huv : u ≤ v) (hδ : 0 < δ)
    (ht : t ∉ Ioo (u - δ) (v + δ)) : (intervalBumpSchwartz u v huv hδ t).re = 0 := by
  refine ContDiffBump.zero_of_le_dist _ ?_
  rw [Real.dist_eq, le_abs]
  simp only [mem_Ioo, not_and_or, not_lt] at ht
  rcases ht with hleft | hright
  · right; linarith
  · left; linarith

private lemma unit_interval_finite_and_le_of_tsum_le {a : ℤ → ℝ} {φ : ℤ → ℝ} {x C : ℝ}
    (hsum : Summable φ) (hnonneg : ∀ n : ℤ, 0 ≤ φ n)
    (hone : ∀ n : ℤ, a n ∈ Icc x (x + 1) → 1 ≤ φ n) (hle : ∑' n : ℤ, φ n ≤ C) :
    {n : ℤ | a n ∈ Icc x (x + 1)}.Finite ∧
      multisetCount a (Icc x (x + 1)) ≤ ⌊C⌋₊ := by
  classical
  let S : Set ℤ := {n : ℤ | a n ∈ Icc x (x + 1)}
  have hfin_bound : ∀ F : Finset ℤ, (F : Set ℤ) ⊆ S → (F.card : ℝ) ≤ C := by
    intro F hFS
    calc (F.card : ℝ)
        = ∑ _n ∈ F, (1 : ℝ) := by simp
      _ ≤ ∑ n ∈ F, φ n := Finset.sum_le_sum fun n hn ↦ hone n (hFS hn)
      _ ≤ ∑' n : ℤ, φ n := hsum.sum_le_tsum F (fun n _ ↦ hnonneg n)
      _ ≤ C := hle
  have hSfin : S.Finite := by
    by_contra hinf
    obtain ⟨F, hFS, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf (⌊C⌋₊ + 1)
    have hbound := hfin_bound F hFS
    rw [hFcard] at hbound
    push_cast at hbound
    linarith [Nat.lt_floor_add_one C]
  have hcard_le : (hSfin.toFinset.card : ℝ) ≤ C :=
    hfin_bound hSfin.toFinset fun n hn ↦ (Set.Finite.mem_toFinset hSfin).1 hn
  have hnat : hSfin.toFinset.card ≤ ⌊C⌋₊ :=
    (Nat.le_floor_iff ((Nat.cast_nonneg _).trans hcard_le)).2 hcard_le
  refine ⟨hSfin, ?_⟩
  rw [multisetCount_def, Set.ncard_eq_toFinset_card S hSfin]
  exact hnat

/-- Every multiset `A = {a_n}_{n ∈ ℤ}` whose counting measure `μ_A` has pure-point tempered
Fourier transform is locally finite and has a uniform upper bound `K > 0` on
`multisetCount a (Set.Icc x (x + 1))` over all `x : ℝ`. -/
theorem IsPurePointTemperedFourier.exists_unit_bound {a : ℤ → ℝ} {Γ : Set ℝ} {b : ℝ → ℂ}
    (hft : IsPurePointTemperedFourier a Γ b) :
    IsLocallyFiniteSeq a ∧ ∃ K : ℕ, 0 < K ∧ ∀ x : ℝ, multisetCount a (Icc x (x + 1)) ≤ K := by
  let ψ₀ : 𝓢(ℝ, ℂ) := intervalBumpSchwartz 0 1 (δ := 1) zero_le_one zero_lt_one
  let C₀ : ℝ := ∑' γ : Γ, ‖b γ.1 * (𝓕⁻ ψ₀) γ.1‖
  have hunit_x : ∀ x : ℝ,
      {n : ℤ | a n ∈ Icc x (x + 1)}.Finite ∧ multisetCount a (Icc x (x + 1)) ≤ ⌊C₀⌋₊ := by
    intro x
    obtain ⟨hsum_n, hsum_γ, heq⟩ := hft.tsum_schwartz_eq_fourier ψ₀ x
    have hsum_re : Summable (fun n : ℤ ↦ (ψ₀ (a n - x)).re) :=
      (Complex.reCLM.hasSum hsum_n.hasSum).summable
    have htsum_re : ∑' n : ℤ, (ψ₀ (a n - x)).re =
        (∑' γ : Γ, b γ.1 * (𝓕⁻ ψ₀) γ.1 *
          Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) * (x : ℂ))).re := by
      rw [← heq]
      simpa only [Complex.reCLM_apply] using (Complex.reCLM.hasSum hsum_n.hasSum).tsum_eq
    have hC_bound : ∑' n : ℤ, (ψ₀ (a n - x)).re ≤ C₀ := by
      rw [htsum_re]
      calc (∑' γ : Γ, b γ.1 * (𝓕⁻ ψ₀) γ.1 *
              Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) * (x : ℂ))).re
          ≤ ‖∑' γ : Γ, b γ.1 * (𝓕⁻ ψ₀) γ.1 *
              Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) * (x : ℂ))‖ :=
            Complex.re_le_norm _
        _ ≤ ∑' γ : Γ, ‖b γ.1 * (𝓕⁻ ψ₀) γ.1 *
              Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) * (x : ℂ))‖ :=
            norm_tsum_le_tsum_norm hsum_γ.norm
        _ = C₀ := by
            refine tsum_congr fun γ ↦ ?_
            have hexp_eq :
                2 * Real.pi * Complex.I * (γ.1 : ℂ) * (x : ℂ) =
                  ((2 * Real.pi * γ.1 * x : ℝ) : ℂ) * Complex.I := by
              push_cast
              ring
            rw [norm_mul, hexp_eq, Complex.norm_exp_ofReal_mul_I, mul_one]
    refine unit_interval_finite_and_le_of_tsum_le hsum_re
      (fun n ↦ intervalBumpSchwartz_re_nonneg 0 1 zero_le_one (by norm_num) (a n - x))
      (fun n hn ↦ ?_) hC_bound
    have hsub : a n - x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hn.1], by linarith [hn.2]⟩
    exact (intervalBumpSchwartz_re_eq_one zero_le_one (by norm_num) hsub).ge
  refine ⟨fun u v ↦ ?_, ⌊C₀⌋₊ + 1, Nat.succ_pos _, fun x ↦ (hunit_x x).2.trans (Nat.le_succ _)⟩
  by_cases huv : u ≤ v
  · let M : ℕ := ⌊v - u⌋₊ + 1
    have hsub : {n : ℤ | a n ∈ Icc u v} ⊆
        ⋃ m ∈ Finset.range M, {n : ℤ | a n ∈ Icc (u + (m : ℝ)) (u + (m : ℝ) + 1)} := by
      intro n hn
      have hyu : 0 ≤ a n - u := by linarith [hn.1]
      have hltM : a n - u < (M : ℝ) := by
        have hfl := Nat.lt_floor_add_one (v - u)
        have hMcast : (M : ℝ) = (⌊v - u⌋₊ : ℝ) + 1 := by simp [M]
        linarith [hn.2]
      refine mem_iUnion₂.2 ⟨⌊a n - u⌋₊, Finset.mem_range.2 ((Nat.floor_lt hyu).2 hltM), ?_⟩
      exact ⟨by linarith [Nat.floor_le hyu], by linarith [Nat.lt_floor_add_one (a n - u)]⟩
    exact ((Finset.range M).finite_toSet.biUnion fun m _ ↦ (hunit_x (u + (m : ℝ))).1).subset hsub
  · simp [Icc_eq_empty huv]

/-! ### Contiguous Grid-Cell Decomposition and Hall Matching -/

private noncomputable def gridCell (h : ℝ) (j : ℤ) : Set ℝ :=
  Ico ((j : ℝ) * h) (((j + 1 : ℤ) : ℝ) * h)

private noncomputable def gridCellIdx (h : ℝ) (y : ℝ) : ℤ :=
  ⌊y / h⌋

private lemma mem_gridCell_idx {h : ℝ} (hh : 0 < h) (y : ℝ) :
    y ∈ gridCell h (gridCellIdx h y) := by
  dsimp only [gridCell, gridCellIdx]
  constructor
  · exact (le_div_iff₀ hh).1 (Int.floor_le (y / h))
  · push_cast
    exact (div_lt_iff₀ hh).1 (Int.lt_floor_add_one (y / h))

private lemma exists_not_mem_run_forward (J : Finset ℤ) (u : ℤ) :
    ∃ k : ℕ, u + (k : ℤ) ∉ J := by
  by_contra hall
  push Not at hall
  have hinj : Function.Injective (fun k : ℕ ↦ u + (k : ℤ)) := fun k₁ k₂ h ↦ by
    have hk : (k₁ : ℤ) = (k₂ : ℤ) := add_left_cancel h
    exact_mod_cast hk
  have himg : (Finset.range (J.card + 1)).image (fun k : ℕ ↦ u + (k : ℤ)) ⊆ J := by
    intro z hz
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hz
    exact hall k
  have hle := Finset.card_le_card himg
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at hle
  omega

private lemma exists_not_mem_run_backward (J : Finset ℤ) (j : ℤ) :
    ∃ m : ℕ, j - (m : ℤ) ∉ J := by
  by_contra hall
  push Not at hall
  have hinj : Function.Injective (fun m : ℕ ↦ j - (m : ℤ)) := fun m₁ m₂ h ↦ by
    dsimp only at h
    omega
  have himg : (Finset.range (J.card + 1)).image (fun m : ℕ ↦ j - (m : ℤ)) ⊆ J := by
    intro z hz
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.1 hz
    exact hall m
  have hle := Finset.card_le_card himg
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at hle
  omega

private noncomputable def runLen (J : Finset ℤ) (u : ℤ) : ℕ := by
  classical
  exact Nat.find (exists_not_mem_run_forward J u)

private lemma runLen_spec_not_mem (J : Finset ℤ) (u : ℤ) :
    u + (runLen J u : ℤ) ∉ J := by
  classical
  exact Nat.find_spec (exists_not_mem_run_forward J u)

private lemma runLen_spec_mem (J : Finset ℤ) (u : ℤ) {k : ℕ} (hk : k < runLen J u) :
    u + (k : ℤ) ∈ J := by
  classical
  by_contra hnot
  exact Nat.find_min (exists_not_mem_run_forward J u) hk hnot

private lemma one_le_runLen {J : Finset ℤ} {u : ℤ} (hu : u ∈ J) : 1 ≤ runLen J u := by
  by_contra h0
  have hlen0 : runLen J u = 0 := Nat.eq_zero_of_not_pos h0
  have hnot := runLen_spec_not_mem J u
  rw [hlen0] at hnot
  simp only [Nat.cast_zero, add_zero] at hnot
  exact hnot hu

private lemma mem_run_of_mem_finset (J : Finset ℤ) {j : ℤ} (hj : j ∈ J) :
    ∃ u ∈ J.filter (fun u : ℤ ↦ u - 1 ∉ J),
      j ∈ Finset.Ico u (u + (runLen J u : ℤ)) := by
  classical
  let m₀ : ℕ := Nat.find (exists_not_mem_run_backward J j)
  have hm₀_not : j - (m₀ : ℤ) ∉ J := Nat.find_spec (exists_not_mem_run_backward J j)
  have hm₀_pos : 1 ≤ m₀ := by
    by_contra h0
    have hm0 : m₀ = 0 := Nat.eq_zero_of_not_pos h0
    rw [hm0] at hm₀_not
    simp only [Nat.cast_zero, sub_zero] at hm₀_not
    exact hm₀_not hj
  let u : ℤ := j - ((m₀ : ℤ) - 1)
  have huJ : u ∈ J := by
    have hlt : m₀ - 1 < m₀ := Nat.sub_lt hm₀_pos zero_lt_one
    have hmem := Classical.not_not.1 fun hnot ↦
      Nat.find_min (exists_not_mem_run_backward J j) hlt hnot
    have heq : j - ((m₀ - 1 : ℕ) : ℤ) = u := by dsimp only [u]; omega
    rwa [heq] at hmem
  have hu_start : u - 1 ∉ J := by
    have heq : u - 1 = j - (m₀ : ℤ) := by dsimp only [u]; omega
    rwa [heq]
  let len : ℕ := runLen J u
  have hle_len : m₀ ≤ len := by
    by_contra hlt
    push Not at hlt
    have hnot : u + (len : ℤ) ∉ J := runLen_spec_not_mem J u
    let d : ℕ := (m₀ - 1) - len
    have hd_lt : d < m₀ := by omega
    have hmem_d : j - (d : ℤ) ∈ J := by
      by_contra hnot_d
      exact Nat.find_min (exists_not_mem_run_backward J j) hd_lt hnot_d
    have heq_d : j - (d : ℤ) = u + (len : ℤ) := by dsimp only [u, d]; omega
    rw [heq_d] at hmem_d
    exact hnot hmem_d
  refine ⟨u, Finset.mem_filter.2 ⟨huJ, hu_start⟩, Finset.mem_Ico.2 ⟨?_, ?_⟩⟩
  · have hu_eq : u = j - ((m₀ : ℤ) - 1) := rfl
    omega
  · have hu_eq : u = j - ((m₀ : ℤ) - 1) := rfl
    omega

private lemma run_gap_of_lt {J : Finset ℤ} {u₁ u₂ : ℤ}
    (hu₂ : u₂ ∈ J.filter (fun u : ℤ ↦ u - 1 ∉ J)) (hlt : u₁ < u₂) :
    u₁ + (runLen J u₁ : ℤ) + 1 ≤ u₂ := by
  have hu₂_prev : u₂ - 1 ∉ J := (Finset.mem_filter.1 hu₂).2
  by_contra hle
  push Not at hle
  have hmem := runLen_spec_mem J u₁ (k := (u₂ - 1 - u₁).toNat) (by omega)
  have heq : u₁ + (((u₂ - 1 - u₁).toNat : ℕ) : ℤ) = u₂ - 1 := by omega
  rw [heq] at hmem
  exact hu₂_prev hmem

private lemma iUnion_range_succ_gridCell {h : ℝ} (u : ℤ) (m : ℕ) :
    (⋃ k ∈ Finset.range (m + 1), gridCell h (u + (k : ℤ))) =
      (⋃ k ∈ Finset.range m, gridCell h (u + (k : ℤ))) ∪ gridCell h (u + (m : ℤ)) := by
  ext y
  simp only [mem_iUnion, Finset.mem_range, mem_union]
  constructor
  · rintro ⟨i, hi, hy⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
    · exact Or.inl ⟨i, hlt, hy⟩
    · exact Or.inr hy
  · rintro (⟨i, hi, hy⟩ | hy)
    · exact ⟨i, Nat.lt_succ_of_lt hi, hy⟩
    · exact ⟨m, Nat.lt_succ_self m, hy⟩

private lemma gridCell_Ico_union {h : ℝ} (hh : 0 < h) (u : ℤ) (r : ℕ) :
    (⋃ k ∈ Finset.range r, gridCell h (u + (k : ℤ))) =
      Ico ((u : ℝ) * h) (((u + (r : ℤ) : ℤ) : ℝ) * h) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [iUnion_range_succ_gridCell, ih]
    dsimp only [gridCell]
    have heq2 : u + (r : ℤ) + 1 = u + ((r + 1 : ℕ) : ℤ) := by omega
    rw [heq2]
    have h1 : (u : ℝ) ≤ (u + (r : ℤ) : ℤ) := by exact_mod_cast (by omega : u ≤ u + (r : ℤ))
    have h2 : ((u + (r : ℤ) : ℤ) : ℝ) ≤ (u + ((r + 1 : ℕ) : ℤ) : ℤ) := by
      exact_mod_cast (by omega : u + (r : ℤ) ≤ u + ((r + 1 : ℕ) : ℤ))
    exact Set.Ico_union_Ico_eq_Ico
      (mul_le_mul_of_nonneg_right h1 hh.le) (mul_le_mul_of_nonneg_right h2 hh.le)

private lemma cell_count_bound_of_bump_almostPeriod {a : ℤ → ℝ} {Γ : Set ℝ} {b : ℝ → ℂ}
    (hft : IsPurePointTemperedFourier a Γ b) {h : ℝ} (hh : 0 < h) {r : ℕ} (hr : 1 ≤ r)
    {τ : ℝ}
    (hτ : ∀ x : ℝ,
      ‖(∑' n : ℤ,
          intervalBumpSchwartz 0 ((r : ℝ) * h) (by positivity) (half_pos hh)
            (a n - (x + τ))).re -
        (∑' n : ℤ,
          intervalBumpSchwartz 0 ((r : ℝ) * h) (by positivity) (half_pos hh)
            (a n - x)).re‖ < 1 / 2)
    (u : ℤ) :
    multisetCount a (Ico ((u : ℝ) * h) (((u + (r : ℤ) : ℤ) : ℝ) * h)) ≤
      multisetCount a
        (Ico ((u : ℝ) * h + τ - h / 2) (((u + (r : ℤ) : ℤ) : ℝ) * h + τ + h / 2)) := by
  have hr_nonneg : 0 ≤ (r : ℝ) * h := by positivity
  let ψ : 𝓢(ℝ, ℂ) := intervalBumpSchwartz 0 ((r : ℝ) * h) hr_nonneg (half_pos hh)
  let f : ℝ → ℝ := fun x : ℝ ↦ (∑' n : ℤ, ψ (a n - x)).re
  obtain ⟨hlf, _, _, _⟩ := hft.exists_unit_bound
  let x₀ : ℝ := (u : ℝ) * h
  have hx_end : (((u + (r : ℤ) : ℤ) : ℝ) * h) = x₀ + (r : ℝ) * h := by
    dsimp only [x₀]; push_cast; ring
  obtain ⟨hsum1, _, _⟩ := hft.tsum_schwartz_eq_fourier ψ x₀
  obtain ⟨hsum2, _, _⟩ := hft.tsum_schwartz_eq_fourier ψ (x₀ + τ)
  have hsum1_re : Summable (fun n : ℤ ↦ (ψ (a n - x₀)).re) :=
    (Complex.reCLM.hasSum hsum1.hasSum).summable
  have hsum2_re : Summable (fun n : ℤ ↦ (ψ (a n - (x₀ + τ))).re) :=
    (Complex.reCLM.hasSum hsum2.hasSum).summable
  have hf1_eq : f x₀ = ∑' n : ℤ, (ψ (a n - x₀)).re :=
    (Complex.reCLM.hasSum hsum1.hasSum).tsum_eq.symm
  have hf2_eq : f (x₀ + τ) = ∑' n : ℤ, (ψ (a n - (x₀ + τ))).re :=
    (Complex.reCLM.hasSum hsum2.hasSum).tsum_eq.symm
  let S₁ : Set ℤ := {n : ℤ | a n ∈ Icc x₀ (x₀ + (r : ℝ) * h)}
  have hS₁_fin : S₁.Finite := hlf x₀ (x₀ + (r : ℝ) * h)
  have hleft_le : (multisetCount a (Icc x₀ (x₀ + (r : ℝ) * h)) : ℝ) ≤ f x₀ := by
    rw [multisetCount_def, Set.ncard_eq_toFinset_card S₁ hS₁_fin, hf1_eq]
    calc (hS₁_fin.toFinset.card : ℝ)
        = ∑ _n ∈ hS₁_fin.toFinset, (1 : ℝ) := by simp
      _ ≤ ∑ n ∈ hS₁_fin.toFinset, (ψ (a n - x₀)).re := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          have hn' : a n ∈ Icc x₀ (x₀ + (r : ℝ) * h) := (Set.Finite.mem_toFinset hS₁_fin).1 hn
          have hsub : a n - x₀ ∈ Icc (0 : ℝ) ((r : ℝ) * h) :=
            ⟨by linarith [hn'.1], by linarith [hn'.2]⟩
          exact (intervalBumpSchwartz_re_eq_one hr_nonneg (half_pos hh) hsub).ge
      _ ≤ ∑' n : ℤ, (ψ (a n - x₀)).re :=
          hsum1_re.sum_le_tsum hS₁_fin.toFinset fun n _ ↦
            intervalBumpSchwartz_re_nonneg 0 ((r : ℝ) * h) hr_nonneg (half_pos hh) (a n - x₀)
  let S₂ : Set ℤ := {n : ℤ | a n ∈ Ico (x₀ + τ - h / 2) (x₀ + (r : ℝ) * h + τ + h / 2)}
  have hS₂_fin : S₂.Finite :=
    hlf.finite_preimage_of_subset_Icc Ico_subset_Icc_self
  have hright_le :
      f (x₀ + τ) ≤
        (multisetCount a (Ico (x₀ + τ - h / 2) (x₀ + (r : ℝ) * h + τ + h / 2)) : ℝ) := by
    rw [multisetCount_def, Set.ncard_eq_toFinset_card S₂ hS₂_fin, hf2_eq]
    let g₂ : ℤ → ℝ := fun n ↦ if n ∈ hS₂_fin.toFinset then 1 else 0
    have hg₂_sum : Summable g₂ :=
      summable_of_ne_finset_zero (f := g₂) (s := hS₂_fin.toFinset) fun n hn ↦ by
        dsimp only [g₂]; exact ite_eq_right hn
    have hpt_le : ∀ n : ℤ, (ψ (a n - (x₀ + τ))).re ≤ g₂ n := by
      intro n
      by_cases hn : n ∈ hS₂_fin.toFinset
      · dsimp only [g₂]; rw [ite_eq_left hn]
        exact intervalBumpSchwartz_re_le_one 0 ((r : ℝ) * h) hr_nonneg (half_pos hh) _
      · have hnotS₂ : a n ∉ Ico (x₀ + τ - h / 2) (x₀ + (r : ℝ) * h + τ + h / 2) := by
          intro hmem
          exact hn ((Set.Finite.mem_toFinset hS₂_fin).2 hmem)
        have hnotIoo : a n - (x₀ + τ) ∉ Ioo (0 - h / 2) ((r : ℝ) * h + h / 2) := fun hmem ↦
          hnotS₂ ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
        calc (ψ (a n - (x₀ + τ))).re
            ≤ 0 := (intervalBumpSchwartz_re_eq_zero hr_nonneg (half_pos hh) hnotIoo).le
          _ = g₂ n := by dsimp only [g₂]; exact (ite_eq_right hn).symm
    calc ∑' n : ℤ, (ψ (a n - (x₀ + τ))).re
        ≤ ∑' n : ℤ, g₂ n := hsum2_re.tsum_le_tsum hpt_le hg₂_sum
      _ = ∑ n ∈ hS₂_fin.toFinset, g₂ n :=
          tsum_eq_sum (s := hS₂_fin.toFinset) fun n hn ↦ by
            dsimp only [g₂]; exact ite_eq_right hn
      _ = ∑ _n ∈ hS₂_fin.toFinset, (1 : ℝ) :=
          Finset.sum_congr rfl fun n hn ↦ by
            dsimp only [g₂]; exact ite_eq_left hn
      _ = (hS₂_fin.toFinset.card : ℝ) := by simp
  have hap_x₀ : f x₀ < f (x₀ + τ) + 1 / 2 := by
    have habs : |f (x₀ + τ) - f x₀| < 1 / 2 := by
      simpa [f, Real.norm_eq_abs] using hτ x₀
    linarith [(abs_lt.1 habs).1]
  have hmono : multisetCount a (Ico ((u : ℝ) * h) (x₀ + (r : ℝ) * h)) ≤
      multisetCount a (Icc x₀ (x₀ + (r : ℝ) * h)) :=
    multisetCount_mono_of_subset_Icc hlf Ico_subset_Icc_self Subset.rfl
  have hlt_real :
      (multisetCount a (Icc x₀ (x₀ + (r : ℝ) * h)) : ℝ) <
        (multisetCount a (Ico (x₀ + τ - h / 2) (x₀ + (r : ℝ) * h + τ + h / 2)) : ℝ) + 1 / 2 := by
    linarith
  have hle_nat :
      multisetCount a (Icc x₀ (x₀ + (r : ℝ) * h)) ≤
        multisetCount a (Ico (x₀ + τ - h / 2) (x₀ + (r : ℝ) * h + τ + h / 2)) := by
    by_contra hgt
    push Not at hgt
    have hge_real :
        (multisetCount a (Ico (x₀ + τ - h / 2) (x₀ + (r : ℝ) * h + τ + h / 2)) : ℝ) + 1 ≤
          (multisetCount a (Icc x₀ (x₀ + (r : ℝ) * h)) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hgt
    linarith
  rw [hx_end]
  exact hmono.trans hle_nat

/-! ### Finite-Window Cantor–Bernstein & Kőnig Extension to `Equiv.Perm ℤ` -/

private noncomputable def winI (a : ℤ → ℝ) (hlf : IsLocallyFiniteSeq a) (M : ℕ) : Finset ℤ :=
  (hlf (-(M : ℝ)) (M : ℝ)).toFinset

private noncomputable def winJ (a : ℤ → ℝ) (hlf : IsLocallyFiniteSeq a) (τ δ : ℝ) (M : ℕ) :
    Finset ℤ :=
  (hlf (-(M : ℝ) - |τ| - δ) ((M : ℝ) + |τ| + δ)).toFinset

private lemma mem_winI_iff {a : ℤ → ℝ} {hlf : IsLocallyFiniteSeq a} {M : ℕ} {n : ℤ} :
    n ∈ winI a hlf M ↔ a n ∈ Icc (-(M : ℝ)) (M : ℝ) := by
  simp [winI]

private lemma mem_winJ_iff {a : ℤ → ℝ} {hlf : IsLocallyFiniteSeq a} {τ δ : ℝ} {M : ℕ} {m : ℤ} :
    m ∈ winJ a hlf τ δ M ↔ a m ∈ Icc (-(M : ℝ) - |τ| - δ) ((M : ℝ) + |τ| + δ) := by
  simp [winJ]

private lemma winI_mono {a : ℤ → ℝ} {hlf : IsLocallyFiniteSeq a} {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) :
    winI a hlf M₁ ⊆ winI a hlf M₂ := by
  intro n hn
  rw [mem_winI_iff] at hn ⊢
  have hM' : (M₁ : ℝ) ≤ (M₂ : ℝ) := by exact_mod_cast hM
  exact ⟨by linarith [hn.1], by linarith [hn.2]⟩

private lemma winI_subset_winJ {a : ℤ → ℝ} {hlf : IsLocallyFiniteSeq a} {τ δ : ℝ}
    (hδ : 0 ≤ δ) (M : ℕ) : winI a hlf M ⊆ winJ a hlf τ δ M := by
  intro n hn
  rw [mem_winI_iff] at hn
  rw [mem_winJ_iff]
  have hτ : 0 ≤ |τ| := abs_nonneg τ
  exact ⟨by linarith [hn.1], by linarith [hn.2]⟩

private lemma mem_winJ_of_dist_le {a : ℤ → ℝ} {hlf : IsLocallyFiniteSeq a} {τ δ : ℝ}
    {M : ℕ} {n m : ℤ} (hn : n ∈ winI a hlf M) (hdist : |a n + τ - a m| ≤ δ) :
    m ∈ winJ a hlf τ δ M := by
  rw [mem_winI_iff] at hn
  rw [mem_winJ_iff]
  have habs := abs_le.1 hdist
  have hτ := abs_le.1 (le_refl |τ|)
  exact ⟨by linarith [hn.1, habs.2, hτ.1], by linarith [hn.2, habs.1, hτ.2]⟩

private lemma mem_winJ_of_dist_le_rev {a : ℤ → ℝ} {hlf : IsLocallyFiniteSeq a} {τ δ : ℝ}
    {M : ℕ} {n m : ℤ} (hm : m ∈ winI a hlf M) (hdist : |a n + τ - a m| ≤ δ) :
    n ∈ winJ a hlf τ δ M := by
  rw [mem_winI_iff] at hm
  rw [mem_winJ_iff]
  have habs := abs_le.1 hdist
  have hτ := abs_le.1 (le_refl |τ|)
  exact ⟨by linarith [hm.1, habs.1, hτ.2], by linarith [hm.2, habs.2, hτ.1]⟩

private noncomputable def cbStep {U W : Type*} (ι : U → W) (f g : U → W) (u : U) : Option U := by
  classical
  exact if hf : ∃ v : U, ι v = f u then
    if hg : ∃ u' : U, ι u' = g (Classical.choose hf) then
      some (Classical.choose hg)
    else none
  else none

private def cbOrbit {U W : Type*} (ι : U → W) (f g : U → W) : Set U :=
  {u : U | ∃ (k : ℕ) (u₀ : U), (∀ v : U, g v ≠ ι u₀) ∧
    (Nat.iterate (fun o : Option U ↦ o.bind (cbStep ι f g)) k (some u₀) = some u)}

private lemma cbStep_mem_orbit {U W : Type*} {ι : U → W} {f g : U → W} {u u' : U}
    (hu : u ∈ cbOrbit ι f g) (hstep : cbStep ι f g u = some u') :
    u' ∈ cbOrbit ι f g := by
  obtain ⟨k, u₀, hu₀, hk⟩ := hu
  refine ⟨k + 1, u₀, hu₀, ?_⟩
  simp [Function.iterate_succ_apply', hk, hstep]

private lemma cbStep_spec {U W : Type*} {ι : U → W}
    {f g : U → W} {u u' : U} (hstep : cbStep ι f g u = some u') :
    ∃ v : U, ι v = f u ∧ ι u' = g v := by
  classical
  dsimp only [cbStep] at hstep
  split_ifs at hstep with hf hg
  · cases hstep
    exact ⟨Classical.choose hf, Classical.choose_spec hf, Classical.choose_spec hg⟩

private lemma cbStep_eq_some_of_eq {U W : Type*} {ι : U → W} (hι : Function.Injective ι)
    {f g : U → W} {u v u' : U} (hfv : ι v = f u) (hgu' : ι u' = g v) :
    cbStep ι f g u = some u' := by
  classical
  dsimp only [cbStep]
  have hf : ∃ w : U, ι w = f u := ⟨v, hfv⟩
  rw [dite_eq_left hf]
  have hv_eq : Classical.choose hf = v := hι ((Classical.choose_spec hf).trans hfv.symm)
  have hg : ∃ w' : U, ι w' = g (Classical.choose hf) := ⟨u', by rw [hv_eq, hgu']⟩
  rw [dite_eq_left hg]
  congr 1
  exact hι ((Classical.choose_spec hg).trans (by rw [hv_eq, hgu']))

private lemma not_mem_cbOrbit_right_of_preimage {U W : Type*} {ι : U → W}
    {f g : U → W} (hg_inj : Function.Injective g)
    {u v : U} (hu : u ∈ cbOrbit ι f g) (hgu : g v = ι u) :
    ∃ u' ∈ cbOrbit ι f g, ι v = f u' := by
  obtain ⟨k, u₀, hu₀, hk⟩ := hu
  cases k with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at hk
    exfalso
    exact hu₀ v (hk ▸ hgu)
  | succ k =>
    rw [Function.iterate_succ_apply'] at hk
    cases hprev : Nat.iterate (fun o : Option U ↦ o.bind (cbStep ι f g)) k (some u₀) with
    | none => simp [hprev] at hk
    | some u_prev =>
      rw [hprev] at hk
      change cbStep ι f g u_prev = some u at hk
      obtain ⟨v_prev, hfv, hgv⟩ := cbStep_spec hk
      have hv_eq : v_prev = v := hg_inj (hgv.symm.trans hgu.symm)
      exact ⟨u_prev, ⟨k, u₀, hu₀, hprev⟩, hv_eq ▸ hfv⟩

private lemma exists_compatible_window_matching {U W : Type*} (ι : U → W)
    (hι : Function.Injective ι) (f g : U → W) (hf_inj : Function.Injective f)
    (hg_inj : Function.Injective g) (R : W → W → Prop)
    (hfR : ∀ u : U, R (ι u) (f u)) (hgR : ∀ v : U, R (g v) (ι v)) :
    ∃ (fwd bwd : U → W),
      Function.Injective fwd ∧ Function.Injective bwd ∧
      (∀ u : U, R (ι u) (fwd u)) ∧ (∀ v : U, R (bwd v) (ι v)) ∧
      (∀ u v : U, fwd u = ι v → bwd v = ι u) ∧
      (∀ v u : U, bwd v = ι u → fwd u = ι v) := by
  classical
  let O_L : Set U := cbOrbit ι f g
  let O_R : Set U := {v : U | ∃ u ∈ O_L, ι v = f u}
  have hnot_O_L : ∀ u : U, u ∉ O_L → ∃ v : U, g v = ι u := by
    intro u hu
    by_contra hno
    push Not at hno
    exact hu ⟨0, u, hno, rfl⟩
  let fwd : U → W := fun u ↦
    if hu : u ∈ O_L then f u else ι (Classical.choose (hnot_O_L u hu))
  let bwd : U → W := fun v ↦
    if hv : v ∈ O_R then ι (Classical.choose hv) else g v
  have hfwd_inj : Function.Injective fwd := by
    intro u₁ u₂ heq
    dsimp only [fwd] at heq
    split_ifs at heq with h₁ h₂ h₂
    · exact hf_inj heq
    · exfalso
      exact h₂ (cbStep_mem_orbit h₁
        (cbStep_eq_some_of_eq hι heq.symm (Classical.choose_spec (hnot_O_L u₂ h₂)).symm))
    · exfalso
      exact h₁ (cbStep_mem_orbit h₂
        (cbStep_eq_some_of_eq hι heq (Classical.choose_spec (hnot_O_L u₁ h₁)).symm))
    · have hv_eq : Classical.choose (hnot_O_L u₁ h₁) = Classical.choose (hnot_O_L u₂ h₂) := hι heq
      have hg1 := Classical.choose_spec (hnot_O_L u₁ h₁)
      have hg2 := Classical.choose_spec (hnot_O_L u₂ h₂)
      rw [hv_eq] at hg1
      exact hι (hg1.symm.trans hg2)
  have hbwd_inj : Function.Injective bwd := by
    intro v₁ v₂ heq
    dsimp only [bwd] at heq
    split_ifs at heq with h₁ h₂ h₂
    · have hu_eq : Classical.choose h₁ = Classical.choose h₂ := hι heq
      have hf1 := (Classical.choose_spec h₁).2
      have hf2 := (Classical.choose_spec h₂).2
      rw [hu_eq] at hf1
      exact hι (hf1.trans hf2.symm)
    · exfalso
      exact h₂ (not_mem_cbOrbit_right_of_preimage hg_inj
        (Classical.choose_spec h₁).1 heq.symm)
    · exfalso
      exact h₁ (not_mem_cbOrbit_right_of_preimage hg_inj
        (Classical.choose_spec h₂).1 heq)
    · exact hg_inj heq
  refine ⟨fwd, bwd, hfwd_inj, hbwd_inj, fun u ↦ ?_, fun v ↦ ?_, fun u v hfv ↦ ?_, fun v u hbu ↦ ?_⟩
  · dsimp only [fwd]
    split_ifs with hu
    · exact hfR u
    · let v := Classical.choose (hnot_O_L u hu)
      have hv : g v = ι u := Classical.choose_spec (hnot_O_L u hu)
      have hrv := hgR v
      rwa [hv] at hrv
  · dsimp only [bwd]
    split_ifs with hv
    · let u := Classical.choose hv
      have hf : ι v = f u := (Classical.choose_spec hv).2
      have hru := hfR u
      rwa [← hf] at hru
    · exact hgR v
  · dsimp only [fwd] at hfv
    split_ifs at hfv with hu
    · have hvR : v ∈ O_R := ⟨u, hu, hfv.symm⟩
      dsimp only [bwd]
      rw [dite_eq_left hvR]
      congr 1
      exact hf_inj ((Classical.choose_spec hvR).2.symm.trans hfv.symm)
    · have hv_eq : Classical.choose (hnot_O_L u hu) = v := hι hfv
      have hgv : g v = ι u := hv_eq ▸ Classical.choose_spec (hnot_O_L u hu)
      have hv_not_R : v ∉ O_R := fun ⟨u', hu', hfu'⟩ ↦
        hu (cbStep_mem_orbit hu' (cbStep_eq_some_of_eq hι hfu' hgv.symm))
      dsimp only [bwd]
      rw [dite_eq_right hv_not_R]
      exact hgv
  · dsimp only [bwd] at hbu
    split_ifs at hbu with hv
    · have hu_eq : Classical.choose hv = u := hι hbu
      have huO : u ∈ O_L := hu_eq ▸ (Classical.choose_spec hv).1
      have hfu : ι v = f u := hu_eq ▸ (Classical.choose_spec hv).2
      dsimp only [fwd]
      rw [dite_eq_left huO]
      exact hfu.symm
    · have hu_not_O : u ∉ O_L := fun huO ↦
        hv (not_mem_cbOrbit_right_of_preimage hg_inj huO hbu)
      dsimp only [fwd]
      rw [dite_eq_right hu_not_O]
      congr 1
      exact hg_inj ((Classical.choose_spec (hnot_O_L u hu_not_O)).trans hbu.symm)

private structure PartialMatching (a : ℤ → ℝ) (hlf : IsLocallyFiniteSeq a) (τ δ : ℝ) (M : ℕ) where
  fwd : ↥(winI a hlf M) → ↥(winJ a hlf τ δ M)
  bwd : ↥(winI a hlf M) → ↥(winJ a hlf τ δ M)
  fwd_inj : Function.Injective fwd
  bwd_inj : Function.Injective bwd
  fwd_dist : ∀ x, |a x.1 + τ - a (fwd x).1| ≤ δ
  bwd_dist : ∀ y, |a (bwd y).1 + τ - a y.1| ≤ δ
  fwd_bwd : ∀ x (hx : (fwd x).1 ∈ winI a hlf M), (bwd ⟨(fwd x).1, hx⟩).1 = x.1
  bwd_fwd : ∀ y (hy : (bwd y).1 ∈ winI a hlf M), (fwd ⟨(bwd y).1, hy⟩).1 = y.1

private instance instFinitePartialMatching (a : ℤ → ℝ) (hlf : IsLocallyFiniteSeq a) (τ δ : ℝ)
    (M : ℕ) : Finite (PartialMatching a hlf τ δ M) := by
  let emb : PartialMatching a hlf τ δ M →
      (↥(winI a hlf M) → ↥(winJ a hlf τ δ M)) × (↥(winI a hlf M) → ↥(winJ a hlf τ δ M)) :=
    fun p ↦ (p.fwd, p.bwd)
  have hemb_inj : Function.Injective emb := by
    intro p q h
    cases p
    cases q
    simp only [emb, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  exact Finite.of_injective emb hemb_inj

private def restrictPartialMatching {a : ℤ → ℝ} {hlf : IsLocallyFiniteSeq a} {τ δ : ℝ}
    {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) (p : PartialMatching a hlf τ δ M₂) :
    PartialMatching a hlf τ δ M₁ where
  fwd x := ⟨(p.fwd ⟨x.1, winI_mono hM x.2⟩).1,
    mem_winJ_of_dist_le x.2 (p.fwd_dist ⟨x.1, winI_mono hM x.2⟩)⟩
  bwd y := ⟨(p.bwd ⟨y.1, winI_mono hM y.2⟩).1,
    mem_winJ_of_dist_le_rev y.2 (p.bwd_dist ⟨y.1, winI_mono hM y.2⟩)⟩
  fwd_inj x₁ x₂ h := by
    simp only [Subtype.mk.injEq] at h
    have h2 : (⟨x₁.1, winI_mono hM x₁.2⟩ : ↥(winI a hlf M₂)) = ⟨x₂.1, winI_mono hM x₂.2⟩ :=
      p.fwd_inj (Subtype.ext h)
    exact Subtype.ext (Subtype.mk.inj h2)
  bwd_inj y₁ y₂ h := by
    simp only [Subtype.mk.injEq] at h
    have h2 : (⟨y₁.1, winI_mono hM y₁.2⟩ : ↥(winI a hlf M₂)) = ⟨y₂.1, winI_mono hM y₂.2⟩ :=
      p.bwd_inj (Subtype.ext h)
    exact Subtype.ext (Subtype.mk.inj h2)
  fwd_dist x := p.fwd_dist ⟨x.1, winI_mono hM x.2⟩
  bwd_dist y := p.bwd_dist ⟨y.1, winI_mono hM y.2⟩
  fwd_bwd x hx := p.fwd_bwd ⟨x.1, winI_mono hM x.2⟩ (winI_mono hM hx)
  bwd_fwd y hy := p.bwd_fwd ⟨y.1, winI_mono hM y.2⟩ (winI_mono hM hy)

private lemma exists_perm_of_forall_partialMatching {a : ℤ → ℝ} (hlf : IsLocallyFiniteSeq a)
    {τ δ : ℝ} (hM : ∀ M : ℕ, Nonempty (PartialMatching a hlf τ δ M)) :
    ∃ σ : Equiv.Perm ℤ, ∀ n : ℤ, |a n + τ - a (σ n)| ≤ δ := by
  classical
  have : ∀ M : ℕ, Nonempty (PartialMatching a hlf τ δ M) := hM
  obtain ⟨s, hs_coh⟩ := exists_seq_forall_proj_of_forall_finite
    (α := fun M : ℕ ↦ PartialMatching a hlf τ δ M)
    (fun hle p ↦ restrictPartialMatching hle p)
    (fun i p ↦ by cases p; rfl)
    (fun i j k hij hjk p ↦ by cases p; rfl)
    (fun i p ↦ Set.toFinite _)
  let lvl : ℤ → ℕ := fun n ↦ ⌈|a n|⌉₊
  have hlvl_mem : ∀ n : ℤ, n ∈ winI a hlf (lvl n) := by
    intro n
    rw [mem_winI_iff]
    exact abs_le.1 (Nat.le_ceil |a n|)
  let fwdFn : ℤ → ℤ := fun n ↦ ((s (lvl n)).fwd ⟨n, hlvl_mem n⟩).1
  let bwdFn : ℤ → ℤ := fun m ↦ ((s (lvl m)).bwd ⟨m, hlvl_mem m⟩).1
  have hfwd_eval : ∀ (n : ℤ) (M : ℕ) (hn : n ∈ winI a hlf M),
      ((s M).fwd ⟨n, hn⟩).1 = fwdFn n := by
    intro n M hn
    let M₀ : ℕ := max (lvl n) M
    have h1 := congrArg (fun p ↦ (p.fwd ⟨n, hlvl_mem n⟩).1) (hs_coh (le_max_left (lvl n) M))
    have h2 := congrArg (fun p ↦ (p.fwd ⟨n, hn⟩).1) (hs_coh (le_max_right (lvl n) M))
    exact h2.symm.trans h1
  have hbwd_eval : ∀ (m : ℤ) (M : ℕ) (hm : m ∈ winI a hlf M),
      ((s M).bwd ⟨m, hm⟩).1 = bwdFn m := by
    intro m M hm
    let M₀ : ℕ := max (lvl m) M
    have h1 := congrArg (fun p ↦ (p.bwd ⟨m, hlvl_mem m⟩).1) (hs_coh (le_max_left (lvl m) M))
    have h2 := congrArg (fun p ↦ (p.bwd ⟨m, hm⟩).1) (hs_coh (le_max_right (lvl m) M))
    exact h2.symm.trans h1
  refine ⟨⟨fwdFn, bwdFn, fun n ↦ ?_, fun m ↦ ?_⟩, fun n ↦ (s (lvl n)).fwd_dist ⟨n, hlvl_mem n⟩⟩
  · let m : ℤ := fwdFn n
    let M₀ : ℕ := max (lvl n) (lvl m)
    have hn₀ : n ∈ winI a hlf M₀ := winI_mono (le_max_left _ _) (hlvl_mem n)
    have hm₀ : m ∈ winI a hlf M₀ := winI_mono (le_max_right _ _) (hlvl_mem m)
    have hfm : ((s M₀).fwd ⟨n, hn₀⟩).1 = m := hfwd_eval n M₀ hn₀
    have hm_in : ((s M₀).fwd ⟨n, hn₀⟩).1 ∈ winI a hlf M₀ := hfm.symm ▸ hm₀
    have hcompat := (s M₀).fwd_bwd ⟨n, hn₀⟩ hm_in
    have hb_eq : (s M₀).bwd ⟨((s M₀).fwd ⟨n, hn₀⟩).1, hm_in⟩ = (s M₀).bwd ⟨m, hm₀⟩ := by
      congr 1; exact Subtype.ext hfm
    rw [hb_eq, hbwd_eval m M₀ hm₀] at hcompat
    exact hcompat
  · let n : ℤ := bwdFn m
    let M₀ : ℕ := max (lvl n) (lvl m)
    have hn₀ : n ∈ winI a hlf M₀ := winI_mono (le_max_left _ _) (hlvl_mem n)
    have hm₀ : m ∈ winI a hlf M₀ := winI_mono (le_max_right _ _) (hlvl_mem m)
    have hbn : ((s M₀).bwd ⟨m, hm₀⟩).1 = n := hbwd_eval m M₀ hm₀
    have hn_in : ((s M₀).bwd ⟨m, hm₀⟩).1 ∈ winI a hlf M₀ := hbn.symm ▸ hn₀
    have hcompat := (s M₀).bwd_fwd ⟨m, hm₀⟩ hn_in
    have hf_eq : (s M₀).fwd ⟨((s M₀).bwd ⟨m, hm₀⟩).1, hn_in⟩ = (s M₀).fwd ⟨n, hn₀⟩ := by
      congr 1; exact Subtype.ext hbn
    rw [hf_eq, hfwd_eval n M₀ hn₀] at hcompat
    exact hcompat

private lemma exists_window_injection_of_bump_almostPeriods {a : ℤ → ℝ} {Γ : Set ℝ} {b : ℝ → ℂ}
    (hft : IsPurePointTemperedFourier a Γ b) {K N : ℕ} (hKN : K < 2 * N)
    (hunit : ∀ x : ℝ, multisetCount a (Icc x (x + 1)) ≤ K)
    {ε τ h : ℝ} (hh : 0 < h) (h2Nh : (2 * N : ℝ) * h = 1) (h3h_le : 3 * h / 2 ≤ ε / 2)
    (hτ : ∀ r ∈ Finset.Icc 1 (2 * N), ∀ x : ℝ,
      ‖(∑' n : ℤ,
          intervalBumpSchwartz 0 ((r : ℝ) * h) (by positivity) (half_pos hh)
            (a n - (x + τ))).re -
        (∑' n : ℤ,
          intervalBumpSchwartz 0 ((r : ℝ) * h) (by positivity) (half_pos hh)
            (a n - x)).re‖ < 1 / 2)
    (M : ℕ) :
    ∃ f : ↥(winI a hft.exists_unit_bound.1 M) →
        ↥(winJ a hft.exists_unit_bound.1 τ (ε / 2) M),
      Function.Injective f ∧ ∀ x, |a x.1 + τ - a (f x).1| ≤ ε / 2 := by
  classical
  let hlf := hft.exists_unit_bound.1
  let t : ↥(winI a hlf M) → Finset ℤ := fun x ↦
    (winJ a hlf τ (ε / 2) M).filter (fun m : ℤ ↦ |a x.1 + τ - a m| ≤ ε / 2)
  have hhall : ∀ s : Finset ↥(winI a hlf M), s.card ≤ (s.biUnion t).card := by
    intro s
    by_cases hs : s.Nonempty
    · let J₀ : Finset ℤ := s.image (fun x ↦ gridCellIdx h (a x.1))
      have hJ₀_nonempty : ∀ j ∈ J₀, 1 ≤ multisetCount a (gridCell h j) := by
        intro j hj
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 hj
        have hmem := mem_gridCell_idx hh (a x.1)
        have hfin : {n : ℤ | a n ∈ gridCell h (gridCellIdx h (a x.1))}.Finite :=
          hlf.finite_preimage_of_subset_Icc Ico_subset_Icc_self
        rw [multisetCount_def]
        exact Nat.succ_le_of_lt ((Set.ncard_pos hfin).2 ⟨x.1, hmem⟩)
      have hJ₀_no_long : ∀ u : ℤ, ¬ (∀ k ∈ Finset.range (2 * N), u + (k : ℤ) ∈ J₀) := by
        intro u hall
        have hsum_ge :
            2 * N ≤ ∑ k ∈ Finset.range (2 * N), multisetCount a (gridCell h (u + (k : ℤ))) := by
          calc 2 * N = ∑ _k ∈ Finset.range (2 * N), 1 := by simp
            _ ≤ ∑ k ∈ Finset.range (2 * N), multisetCount a (gridCell h (u + (k : ℤ))) :=
                Finset.sum_le_sum fun k hk ↦ hJ₀_nonempty _ (hall k hk)
        have hsum_eq : ∑ k ∈ Finset.range (2 * N), multisetCount a (gridCell h (u + (k : ℤ))) =
            multisetCount a (⋃ k ∈ Finset.range (2 * N), gridCell h (u + (k : ℤ))) := by
          clear hall hsum_ge
          induction (2 * N) with
          | zero => simp [multisetCount_def]
          | succ m ih =>
            rw [Finset.sum_range_succ, iUnion_range_succ_gridCell, ih, gridCell_Ico_union hh]
            have h1 : (u : ℝ) ≤ (u + (m : ℤ) : ℤ) :=
              by exact_mod_cast (by omega : u ≤ u + (m : ℤ))
            have h2 : ((u + (m : ℤ) : ℤ) : ℝ) ≤ (u + ((m + 1 : ℕ) : ℤ) : ℤ) :=
              by exact_mod_cast (by omega : u + (m : ℤ) ≤ u + ((m + 1 : ℕ) : ℤ))
            have heq_m : u + (m : ℤ) + 1 = u + ((m + 1 : ℕ) : ℤ) := by omega
            refine (multisetCount_union_of_subset_Icc hlf
              (u := (u : ℝ) * h) (v := ((u + ((m + 1 : ℕ) : ℤ) : ℤ) : ℝ) * h) ?_ ?_ ?_).symm
            · dsimp only [gridCell]
              rw [Set.disjoint_left]
              intro y hy1 hy2
              linarith [hy1.2, hy2.1]
            · exact Ico_subset_Icc_self.trans (Icc_subset_Icc_right
                (mul_le_mul_of_nonneg_right h2 hh.le))
            · dsimp only [gridCell]
              rw [heq_m]
              exact Ico_subset_Icc_self.trans (Icc_subset_Icc_left
                (mul_le_mul_of_nonneg_right h1 hh.le))
        rw [hsum_eq, gridCell_Ico_union hh] at hsum_ge
        have hsub_unit : Ico ((u : ℝ) * h) (((u + ((2 * N : ℕ) : ℤ) : ℤ) : ℝ) * h) ⊆
            Icc ((u : ℝ) * h) ((u : ℝ) * h + 1) := by
          have hend : (((u + ((2 * N : ℕ) : ℤ) : ℤ) : ℝ) * h) = (u : ℝ) * h + 1 := by
            push_cast; linarith [h2Nh]
          rw [hend]
          exact Ico_subset_Icc_self
        have hle_K := (multisetCount_mono_of_subset_Icc hlf hsub_unit Subset.rfl).trans
          (hunit ((u : ℝ) * h))
        omega
      let Starts : Finset ℤ := J₀.filter (fun u : ℤ ↦ u - 1 ∉ J₀)
      have hrun_len_bounds : ∀ u ∈ Starts, 1 ≤ runLen J₀ u ∧ runLen J₀ u ≤ 2 * N := by
        intro u hu
        refine ⟨one_le_runLen (Finset.mem_filter.1 hu).1, ?_⟩
        by_contra hgt
        push Not at hgt
        exact hJ₀_no_long u fun k hk ↦
          runLen_spec_mem J₀ u ((Finset.mem_range.1 hk).trans hgt)
      let W_run : ℤ → Set ℝ := fun u ↦
        Ico ((u : ℝ) * h + τ - h / 2) (((u + (runLen J₀ u : ℤ) : ℤ) : ℝ) * h + τ + h / 2)
      have hW_disj : (Starts : Set ℤ).PairwiseDisjoint W_run := by
        intro u₁ hu₁ u₂ hu₂ hne
        rw [Function.onFun, Set.disjoint_left]
        intro y hy1 hy2
        dsimp only [W_run] at hy1 hy2
        rw [mem_Ico] at hy1 hy2
        have h2 : (2 : ℝ) * (h / 2) = h := mul_div_cancel₀ h two_ne_zero
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle_z : u₁ + (runLen J₀ u₁ : ℤ) + 1 ≤ u₂ := run_gap_of_lt hu₂ hlt
          have hle_r : ((u₁ + (runLen J₀ u₁ : ℤ) : ℤ) : ℝ) + 1 ≤ (u₂ : ℝ) := by
            exact_mod_cast hle_z
          have hmul : (((u₁ + (runLen J₀ u₁ : ℤ) : ℤ) : ℝ) + 1) * h ≤ (u₂ : ℝ) * h :=
            mul_le_mul_of_nonneg_right hle_r hh.le
          rw [add_mul, one_mul] at hmul
          linarith [hy1.2, hy2.1, hmul, h2]
        · have hle_z : u₂ + (runLen J₀ u₂ : ℤ) + 1 ≤ u₁ := run_gap_of_lt hu₁ hgt
          have hle_r : ((u₂ + (runLen J₀ u₂ : ℤ) : ℤ) : ℝ) + 1 ≤ (u₁ : ℝ) := by
            exact_mod_cast hle_z
          have hmul : (((u₂ + (runLen J₀ u₂ : ℤ) : ℤ) : ℝ) + 1) * h ≤ (u₁ : ℝ) * h :=
            mul_le_mul_of_nonneg_right hle_r hh.le
          rw [add_mul, one_mul] at hmul
          linarith [hy2.2, hy1.1, hmul, h2]
      have hs_sub : (s.image Subtype.val : Set ℤ) ⊆
          ⋃ u ∈ Starts,
            {n : ℤ | a n ∈ Ico ((u : ℝ) * h) (((u + (runLen J₀ u : ℤ) : ℤ) : ℝ) * h)} := by
        intro n hn
        obtain ⟨x, hx_s, rfl⟩ := Finset.mem_image.1 hn
        have hj_mem : gridCellIdx h (a x.1) ∈ J₀ :=
          Finset.mem_image_of_mem (fun y : ↥(winI a hlf M) ↦ gridCellIdx h (a y.1)) hx_s
        obtain ⟨u, huS, hmem_run⟩ := mem_run_of_mem_finset J₀ hj_mem
        rw [Finset.mem_Ico] at hmem_run
        have hcell := mem_gridCell_idx hh (a x.1)
        refine mem_iUnion₂.2 ⟨u, huS, ?_⟩
        constructor
        · exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hmem_run.1) hh.le).trans hcell.1
        · have hle_r : ((gridCellIdx h (a x.1) + 1 : ℤ) : ℝ) ≤
              (u + (runLen J₀ u : ℤ) : ℤ) := by
            exact_mod_cast (by omega : gridCellIdx h (a x.1) + 1 ≤ u + (runLen J₀ u : ℤ))
          exact hcell.2.trans_le (mul_le_mul_of_nonneg_right hle_r hh.le)
      have hW_sub : (⋃ u ∈ Starts, {m : ℤ | a m ∈ W_run u}) ⊆ (s.biUnion t : Set ℤ) := by
        intro m hm
        obtain ⟨u, huS, hmW⟩ := mem_iUnion₂.1 hm
        have hlen_bounds := hrun_len_bounds u huS
        have h_est : ∃ k : ℕ, k < runLen J₀ u ∧
            a m ∈ Icc (((u + (k : ℤ) : ℤ) : ℝ) * h + τ - h / 2)
              (((u + (k : ℤ) + 1 : ℤ) : ℝ) * h + τ + h / 2) := by
          let d : ℝ := a m - ((u : ℝ) * h + τ)
          by_cases hd_neg : d < 0
          · refine ⟨0, hlen_bounds.1, ?_⟩
            have hzero : ((u + ((0 : ℕ) : ℤ) : ℤ) : ℝ) * h = (u : ℝ) * h := by simp
            have hone : ((u + ((0 : ℕ) : ℤ) + 1 : ℤ) : ℝ) * h = (u : ℝ) * h + h := by
              push_cast; ring
            dsimp only [d] at hd_neg
            rw [hzero, hone]
            exact ⟨hmW.1, by linarith⟩
          · push Not at hd_neg
            let k₀ : ℕ := min ⌊d / h⌋₊ (runLen J₀ u - 1)
            refine ⟨k₀, by omega, ?_⟩
            by_cases hcase : ⌊d / h⌋₊ ≤ runLen J₀ u - 1
            · have hk₀ : k₀ = ⌊d / h⌋₊ := Nat.min_eq_left hcase
              rw [hk₀]
              have hfl1 : (⌊d / h⌋₊ : ℝ) * h ≤ d :=
                (le_div_iff₀ hh).1 (Nat.floor_le (div_nonneg hd_neg hh.le))
              have hfl2 : d < ((⌊d / h⌋₊ : ℝ) + 1) * h :=
                (div_lt_iff₀ hh).1 (Nat.lt_floor_add_one (d / h))
              dsimp only [d] at hfl1 hfl2
              constructor
              · have : (((u + (⌊d / h⌋₊ : ℤ) : ℤ) : ℝ) * h) = (u : ℝ) * h + (⌊d / h⌋₊ : ℝ) * h := by
                  push_cast; ring
                linarith
              · have : (((u + (⌊d / h⌋₊ : ℤ) + 1 : ℤ) : ℝ) * h) =
                    (u : ℝ) * h + ((⌊d / h⌋₊ : ℝ) + 1) * h := by
                  push_cast; ring
                linarith
            · push Not at hcase
              have hk₀ : k₀ = runLen J₀ u - 1 := Nat.min_eq_right hcase.le
              rw [hk₀]
              have hfl1 : (runLen J₀ u : ℝ) * h ≤ d := by
                have hle_fl : (runLen J₀ u : ℝ) ≤ (⌊d / h⌋₊ : ℝ) :=
                  by exact_mod_cast (by omega : runLen J₀ u ≤ ⌊d / h⌋₊)
                exact (le_div_iff₀ hh).1 (hle_fl.trans (Nat.floor_le (div_nonneg hd_neg hh.le)))
              dsimp only [d] at hfl1
              have htop_le : ((u + ((runLen J₀ u - 1 : ℕ) : ℤ) : ℤ) : ℝ) ≤
                  (u + (runLen J₀ u : ℤ) : ℤ) := by
                exact_mod_cast
                  (by omega : u + ((runLen J₀ u - 1 : ℕ) : ℤ) ≤ u + (runLen J₀ u : ℤ))
              constructor
              · have : (((u + ((runLen J₀ u - 1 : ℕ) : ℤ) : ℤ) : ℝ) * h) ≤
                    ((u + (runLen J₀ u : ℤ) : ℤ) : ℝ) * h :=
                  mul_le_mul_of_nonneg_right htop_le hh.le
                have hexp_top : (((u + (runLen J₀ u : ℤ) : ℤ) : ℝ) * h) =
                    (u : ℝ) * h + (runLen J₀ u : ℝ) * h := by push_cast; ring
                linarith
              · have heq_top :
                    u + ((runLen J₀ u - 1 : ℕ) : ℤ) + 1 = u + (runLen J₀ u : ℤ) := by omega
                rw [heq_top]
                exact hmW.2.le
        obtain ⟨k, hk_lt, hm_cell⟩ := h_est
        have huk_J₀ : u + (k : ℤ) ∈ J₀ := runLen_spec_mem J₀ u hk_lt
        obtain ⟨x, hx_s, hcell_x⟩ := Finset.mem_image.1 huk_J₀
        have hx_int : a x.1 ∈ gridCell h (u + (k : ℤ)) := hcell_x ▸ mem_gridCell_idx hh (a x.1)
        have hdist_xm : |a x.1 + τ - a m| ≤ ε / 2 := by
          have habs : |a x.1 + τ - a m| ≤ 3 * h / 2 := by
            rw [abs_le]
            have hexp_r : (((u + (k : ℤ) + 1 : ℤ) : ℝ) * h) =
                ((u + (k : ℤ) : ℤ) : ℝ) * h + h := by push_cast; ring
            constructor <;> linarith [hx_int.1, hx_int.2, hm_cell.1, hm_cell.2]
          exact habs.trans h3h_le
        rw [Finset.mem_coe, Finset.mem_biUnion]
        refine ⟨x, hx_s, Finset.mem_filter.2 ⟨mem_winJ_of_dist_le x.2 hdist_xm, hdist_xm⟩⟩
      have hcard_s : s.card ≤
          ∑ u ∈ Starts,
            multisetCount a (Ico ((u : ℝ) * h) (((u + (runLen J₀ u : ℤ) : ℤ) : ℝ) * h)) := by
        have hfin_rhs : (⋃ u ∈ Starts,
            {n : ℤ | a n ∈ Ico ((u : ℝ) * h) (((u + (runLen J₀ u : ℤ) : ℤ) : ℝ) * h)}).Finite :=
          Starts.finite_toSet.biUnion fun u _ ↦
            hlf.finite_preimage_of_subset_Icc Ico_subset_Icc_self
        have h1 : s.card ≤ (⋃ u ∈ Starts,
            {n : ℤ | a n ∈ Ico ((u : ℝ) * h) (((u + (runLen J₀ u : ℤ) : ℤ) : ℝ) * h)}).ncard := by
          rw [← Finset.card_image_of_injective s Subtype.val_injective, ← Set.ncard_coe_finset]
          exact Set.ncard_le_ncard hs_sub hfin_rhs
        refine h1.trans ?_
        clear hs_sub h1 hfin_rhs
        induction Starts using Finset.induction_on with
        | empty => simp
        | @insert u S' hu ih =>
          have hunion : (⋃ v ∈ insert u S',
              {n : ℤ | a n ∈ Ico ((v : ℝ) * h) (((v + (runLen J₀ v : ℤ) : ℤ) : ℝ) * h)}) =
              {n : ℤ | a n ∈ Ico ((u : ℝ) * h) (((u + (runLen J₀ u : ℤ) : ℤ) : ℝ) * h)} ∪
              (⋃ v ∈ S',
                {n : ℤ | a n ∈ Ico ((v : ℝ) * h) (((v + (runLen J₀ v : ℤ) : ℤ) : ℝ) * h)}) := by
            ext n; simp
          rw [Finset.sum_insert hu, hunion, multisetCount_def]
          exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)
      have hcard_W : (∑ u ∈ Starts, multisetCount a (W_run u)) ≤ (s.biUnion t).card := by
        have hsum_aux : ∀ S : Finset ℤ, (S : Set ℤ).PairwiseDisjoint W_run →
            (∑ u ∈ S, multisetCount a (W_run u)) = (⋃ u ∈ S, {m : ℤ | a m ∈ W_run u}).ncard := by
          intro S hS_disj
          induction S using Finset.induction_on with
          | empty => simp
          | @insert u S' hu ih =>
            have hunion : (⋃ v ∈ insert u S', {m : ℤ | a m ∈ W_run v}) =
                {m : ℤ | a m ∈ W_run u} ∪ (⋃ v ∈ S', {m : ℤ | a m ∈ W_run v}) := by
              ext m; simp
            have hdisj_u :
                Disjoint {m : ℤ | a m ∈ W_run u} (⋃ v ∈ S', {m : ℤ | a m ∈ W_run v}) := by
              rw [Set.disjoint_left]
              intro m hm1 hm2
              obtain ⟨v, hvS, hm2'⟩ := mem_iUnion₂.1 hm2
              have huv : u ≠ v := fun h_eq ↦ hu (h_eq ▸ hvS)
              exact Set.disjoint_left.1
                (hS_disj (Finset.mem_coe.2 (Finset.mem_insert_self u S'))
                  (Finset.mem_coe.2 (Finset.mem_insert_of_mem hvS)) huv) hm1 hm2'
            have hfin_u : {m : ℤ | a m ∈ W_run u}.Finite :=
              hlf.finite_preimage_of_subset_Icc Ico_subset_Icc_self
            have hfin_S' : (⋃ v ∈ S', {m : ℤ | a m ∈ W_run v}).Finite :=
              S'.finite_toSet.biUnion fun v _ ↦
                hlf.finite_preimage_of_subset_Icc Ico_subset_Icc_self
            have hS'_disj : (S' : Set ℤ).PairwiseDisjoint W_run := fun x hx y hy hxy ↦
              hS_disj (Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_coe.1 hx)))
                (Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_coe.1 hy))) hxy
            rw [Finset.sum_insert hu, hunion, multisetCount_def,
              Set.ncard_union_eq hdisj_u hfin_u hfin_S', ih hS'_disj]
        rw [hsum_aux Starts hW_disj, ← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard hW_sub (s.biUnion t).finite_toSet
      calc s.card
          ≤ ∑ u ∈ Starts,
              multisetCount a (Ico ((u : ℝ) * h) (((u + (runLen J₀ u : ℤ) : ℤ) : ℝ) * h)) :=
            hcard_s
        _ ≤ ∑ u ∈ Starts, multisetCount a (W_run u) := by
            refine Finset.sum_le_sum fun u hu ↦ ?_
            have hb := hrun_len_bounds u hu
            have hτ_u := hτ (runLen J₀ u) (Finset.mem_Icc.2 hb)
            exact cell_count_bound_of_bump_almostPeriod hft hh hb.1 hτ_u u
        _ ≤ (s.biUnion t).card := hcard_W
    · rw [Finset.not_nonempty_iff_eq_empty.1 hs]
      simp
  obtain ⟨f, hfinj, hfmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hhall
  refine ⟨fun x ↦ ⟨f x, (Finset.mem_filter.1 (hfmem x)).1⟩,
    fun x₁ x₂ heq ↦ hfinj (congrArg Subtype.val heq),
    fun x ↦ (Finset.mem_filter.1 (hfmem x)).2⟩

/-! ### Main Theorem: Favorov (2019) Lemma 1 -/

/-- **Favorov (2019) Lemma 1**: if `A = {a_n}_{n ∈ ℤ} ⊂ ℝ` is a multiset whose atomic counting
measure `μ_A = ∑_{n ∈ ℤ} δ_{a_n}` is a temperate distribution whose distributional Fourier
transform on `𝓢'(ℝ, ℂ)` is a pure-point complex measure `∑_{γ ∈ Γ} b_γ δ_γ` with countable
support `Γ` and polynomial growth of `∑_{γ ∈ Γ ∩ (-R, R)} ‖b_γ‖`, then `A` is an almost periodic
multiset in the sense of Krein and Levin. -/
theorem favorov2019_lemma1 {a : ℤ → ℝ} {Γ : Set ℝ} {b : ℝ → ℂ}
    (hft : IsPurePointTemperedFourier a Γ b) : IsAlmostPeriodicMultiset a := by
  obtain ⟨hlf, K, _, hunit⟩ := hft.exists_unit_bound
  refine ⟨hlf, fun ε hε ↦ ?_⟩
  let N : ℕ := max (⌊4 / ε⌋₊ + 1) (K + 1)
  have hN : 0 < N := lt_of_lt_of_le (Nat.succ_pos K) (le_max_right _ _)
  have hKN : K < 2 * N := by
    have : K + 1 ≤ N := le_max_right _ _
    omega
  have hNε : 1 / (N : ℝ) < ε / 4 := by
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
    have hfl : 4 / ε < (N : ℝ) := by
      have h1 : (⌊4 / ε⌋₊ + 1 : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast le_max_left (⌊4 / ε⌋₊ + 1) (K + 1)
      linarith [Nat.lt_floor_add_one (4 / ε)]
    rw [div_lt_iff₀ hNpos, div_mul_eq_mul_div, lt_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
    have hmul := (div_lt_iff₀ hε).1 hfl
    linarith
  let h : ℝ := 1 / (2 * (N : ℝ))
  have hh : 0 < h := by dsimp only [h]; positivity
  have h2Nh : (2 * N : ℝ) * h = 1 := by
    dsimp only [h]
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
    field_simp [hNpos.ne']
  have h3h_le : 3 * h / 2 ≤ ε / 2 := by
    have h2h : 2 * h = 1 / (N : ℝ) := by
      dsimp only [h]
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
      field_simp [hNpos.ne']
    linarith
  let fam : ℕ → ℝ → ℝ := fun r x ↦
    (∑' n : ℤ, intervalBumpSchwartz 0 ((r : ℝ) * h) (by positivity) (half_pos hh) (a n - x)).re
  have hfam_ap : ∀ r ∈ Finset.Icc 1 (2 * N), IsAlmostPeriodic (fam r) := by
    intro r _
    exact isAlmostPeriodic_re (hft.isBohrAlmostPeriodic_conv
      (intervalBumpSchwartz 0 ((r : ℝ) * h) (by positivity) (half_pos hh)))
  refine (isRelativelyDense_finset_almostPeriods
    (Finset.Icc 1 (2 * N)) hfam_ap (ε := 1 / 2) (by norm_num)).mono ?_
  intro τ hτ
  have hneg_τ : ∀ r ∈ Finset.Icc 1 (2 * N), ∀ x : ℝ, ‖fam r (x + (-τ)) - fam r x‖ < 1 / 2 :=
    fun r hr ↦ neg_mem_almostPeriods_iff.2 (hτ r hr)
  have hperm : ∃ σ : Equiv.Perm ℤ, ∀ n : ℤ, |a n + τ - a (σ n)| ≤ ε / 2 := by
    refine exists_perm_of_forall_partialMatching hlf fun M ↦ ?_
    obtain ⟨f, hfinj, hfdist⟩ :=
      exists_window_injection_of_bump_almostPeriods hft hKN hunit hh h2Nh h3h_le hτ M
    obtain ⟨g, hginj, hgdist⟩ :=
      exists_window_injection_of_bump_almostPeriods hft hKN hunit hh h2Nh h3h_le hneg_τ M
    let ι : ↥(winI a hlf M) → ↥(winJ a hlf τ (ε / 2) M) := fun x ↦
      ⟨x.1, winI_subset_winJ (half_pos hε).le M x.2⟩
    let g' : ↥(winI a hlf M) → ↥(winJ a hlf τ (ε / 2) M) := fun y ↦
      ⟨(g y).1, by
        have hdy : |a (g y).1 + τ - a y.1| ≤ ε / 2 := by
          have hd := hgdist y
          rw [abs_sub_comm] at hd
          convert hd using 2
          ring
        exact mem_winJ_of_dist_le_rev y.2 hdy⟩
    have hg'_inj : Function.Injective g' := fun y₁ y₂ heq ↦
      hginj (Subtype.ext (Subtype.mk.inj heq))
    have hg'_dist : ∀ y, |a (g' y).1 + τ - a y.1| ≤ ε / 2 := by
      intro y
      have hd := hgdist y
      rw [abs_sub_comm] at hd
      convert hd using 2
      ring
    obtain ⟨fwd, bwd, hfwd_inj, hbwd_inj, hfwd_R, hbwd_R, hfb, hbf⟩ :=
      exists_compatible_window_matching ι (fun x₁ x₂ h ↦ Subtype.ext (Subtype.mk.inj h))
        f g' hfinj hg'_inj (fun w₁ w₂ ↦ |a w₁.1 + τ - a w₂.1| ≤ ε / 2) hfdist hg'_dist
    exact ⟨{
      fwd := fwd
      bwd := bwd
      fwd_inj := hfwd_inj
      bwd_inj := hbwd_inj
      fwd_dist := hfwd_R
      bwd_dist := hbwd_R
      fwd_bwd := fun x hx ↦ congrArg Subtype.val (hfb x ⟨(fwd x).1, hx⟩ (Subtype.ext rfl))
      bwd_fwd := fun y hy ↦ congrArg Subtype.val (hbf y ⟨(bwd y).1, hy⟩ (Subtype.ext rfl))
    }⟩
  obtain ⟨σ, hσ⟩ := hperm
  exact ⟨σ, ε / 2, half_lt_self hε, hσ⟩

end
end Papers.arxiv_2308_07585
