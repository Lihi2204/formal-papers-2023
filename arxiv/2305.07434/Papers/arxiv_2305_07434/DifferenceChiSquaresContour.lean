module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfred Kume, Tomonari Sei, Andrew T. A.
   Wood, "A branch cut approach to the probability density and distribution functions of a
   linear combination of central and non-central Chi-square random variables", arXiv:2305.07434
   (v1), https://arxiv.org/abs/2305.07434. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_07434.BranchCutHolomorphicity
public import Papers.arxiv_2305_07434.DifferenceChiSquaresBromwich

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Branch-Cut Contour Reduction for `Z = X - Y` (`Theorem:diff`, `§4`)

Formalizes the contour-reduction half of Section 4 (`Theorem:diff`) of `arXiv:2305.07434v1`
(`Univariate_integral_reduced.tex:1348-1370, 1771-1804`) on top of
`DifferenceChiSquaresBromwich` and `BranchCutHolomorphicity`:

* Holomorphicity and Schwarz reflection of `t ↦ naiveIntegrand θ₂ n₂ γ₂ (-t)` (and
  `branchCutIntegrand θ₂ n₂ γ₂ (-t)`) on `{t : ℂ | ∀ j, t.re < θ₂ j}`.
* Branch-cut contour reductions `chiSquaredDiffPDFReal_eq_contour_even` (for all `z ≥ 0`),
  `chiSquaredDiffPDFReal_eq_contour_odd` (`z > 0`), `chiSquaredDiffPDFReal_eq_contour_odd_zero`
  (`z = 0`, `2 < ∑ n₁ + ∑ n₂`), and `chiSquaredDiffPDFReal_eq_contour_odd_of_nonneg` isolating
  singularities strictly from `θ₁`, plus parameter existence `exists_diff_contour_params`.

## Main declarations

* `Papers.«arxiv-2305.07434».naiveIntegrand_neg_differentiableOn`,
  `Papers.«arxiv-2305.07434».branchCutIntegrand_neg_differentiableOn`
* `Papers.«arxiv-2305.07434».naiveIntegrand_neg_conj`,
  `Papers.«arxiv-2305.07434».branchCutIntegrand_diff_sub_conj`
* `Papers.«arxiv-2305.07434».chiSquaredDiffPDFReal_eq_contour_even`,
  `Papers.«arxiv-2305.07434».chiSquaredDiffPDFReal_eq_contour_odd`,
  `Papers.«arxiv-2305.07434».chiSquaredDiffPDFReal_eq_contour_odd_zero`,
  `Papers.«arxiv-2305.07434».chiSquaredDiffPDFReal_eq_contour_odd_of_nonneg`,
  `Papers.«arxiv-2305.07434».exists_diff_contour_params`

## Source correspondence

* `Univariate_integral_reduced.tex:1348-1370` (`Theorem:diff`), `1771-1804`.

## Formalization notes

* `Univariate_integral_reduced.tex:1352` states the contour-integral PDF formula at `z ≥ 0`
  without restricting degrees. While valid at `z = 0` whenever `2 < ∑ n₁ + ∑ n₂` (automatic
  for even `(oddIndices n₁).length`), both the convolution integral and the unbounded branch-cut
  jump diverge at `z = 0` when `p = p' = 1` and `n₁ = n₂ = ![1]` (refuted in
  `DifferenceChiSquares.lean` via `theorem_three_z_zero_deg_two_disproof`,
  `README.md#formalization-notes` #11).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Metric Real Set
open scoped ComplexConjugate ENNReal Interval NNReal Topology Pointwise

namespace Papers.arxiv_2305_07434

/-! ### 1. Holomorphicity and Schwarz Reflection for the Negative-Argument Factor -/

section DiffContourIntegration

private lemma mem_rect_coords {x₁ x₂ y₁ y₂ : ℝ} {z : ℂ} :
    z ∈ Complex.Rectangle ((x₁ : ℂ) + (y₁ : ℂ) * Complex.I)
      ((x₂ : ℂ) + (y₂ : ℂ) * Complex.I) ↔ z.re ∈ [[x₁, x₂]] ∧ z.im ∈ [[y₁, y₂]] := by
  simp [Complex.Rectangle, Complex.mem_reProdIm]

private lemma mem_frontier_rect_coords {x₁ x₂ y₁ y₂ : ℝ} {z : ℂ} :
    z ∈ frontier (Complex.Rectangle ((x₁ : ℂ) + (y₁ : ℂ) * Complex.I)
      ((x₂ : ℂ) + (y₂ : ℂ) * Complex.I)) ↔
      (z.re ∈ [[x₁, x₂]] ∧ (z.im = y₁ ∨ z.im = y₂)) ∨
        ((z.re = x₁ ∨ z.re = x₂) ∧ z.im ∈ [[y₁, y₂]]) := by
  rw [Complex.frontier_rectangle]; simp [Complex.mem_reProdIm]

private lemma pairAdjacent_fst_lt_snd {α : Type*} [Preorder α] :
    ∀ {L : List α}, L.Pairwise (· < ·) → ∀ {q : α × α}, q ∈ pairAdjacent L → q.1 < q.2
  | [], _, _, hq | [_], _, _, hq => by simp at hq
  | _ :: b :: _, hL, _, hq => by
    rcases List.pairwise_cons.mp hL with ⟨h1, hL2⟩
    rcases List.mem_cons.mp (by simpa using hq) with rfl | hq
    · exact h1 b (by simp)
    · exact pairAdjacent_fst_lt_snd (List.pairwise_cons.mp hL2).2 hq

private lemma isIn_list_sum_re_lt : ∀ {L : List TauCeti.Contour.Cycle} {B : ℝ},
    (∀ C ∈ L, ∀ z ∈ TauCeti.Contour.Cycle.trace C, z.re < B) →
    ∀ z ∈ TauCeti.Contour.Cycle.trace L.sum, z.re < B
  | [], _, _, _, hz => by simp [TauCeti.Contour.Cycle.trace_zero] at hz
  | C :: _, _, hL, z, hz => by
    rw [List.sum_cons] at hz
    rcases TauCeti.Contour.Cycle.trace_add_subset _ _ hz with hC | hL'
    · exact hL C (by simp) z hC
    · exact isIn_list_sum_re_lt (fun D hD ↦ hL D (by simp [hD])) z hL'

private lemma isIn_sum_cycles_re_lt {p : ℕ} {θ₁ : Fin p → ℝ} (hθ₁ : StrictMono θ₁)
    (n₁ : Fin p → ℕ) {r δ ν B : ℝ} (hr0 : 0 < r)
    (hr : ∀ i j : Fin p, i ≠ j → r < |θ₁ i - θ₁ j|) (hrθ : ∀ i : Fin p, r < θ₁ i)
    (hδ0 : 0 < δ) (hδ : ∀ i j : Fin p, i ≠ j → δ < |θ₁ i - θ₁ j|)
    (hδθ : ∀ i : Fin p, δ < θ₁ i) (hν : 0 < ν) (hB : 0 < B) :
    TauCeti.Contour.Cycle.IsIn (finiteCutCycleSum θ₁ n₁ δ ν + typeOnePoleCycleSum θ₁ n₁ r)
      ({t : ℂ | t.re < B} \ integrandSingularSet θ₁ n₁) := by
  have hsub : TauCeti.Contour.Cycle.IsIn
      (finiteCutCycleSum θ₁ n₁ δ ν + typeOnePoleCycleSum θ₁ n₁ r) {t : ℂ | t.re < B} := by
    rw [TauCeti.Contour.Cycle.isIn_iff]
    intro w hw
    change w.re < B
    rcases TauCeti.Contour.Cycle.trace_add_subset _ _ hw with hfin | hpol
    · rw [finiteCutCycleSum_def] at hfin
      have hpw : (oddIndices n₁).Pairwise (· < ·) :=
        oddIndices_def n₁ ▸ (List.pairwise_iff_getElem.mpr fun _ _ _ _ h ↦ by
          simpa using h).filter _
      have hw0 := isIn_list_sum_re_lt (L := finiteCutCycles θ₁ n₁ δ ν) (B := 0)
        (fun C hC z hz ↦ by
          rw [finiteCutCycles_def, List.mem_map] at hC
          rcases hC with ⟨ab, hab, rfl⟩
          rw [finiteBranchCutPairs_def, List.mem_map] at hab
          rcases hab with ⟨q, hq, rfl⟩
          rw [trace_rectCycle] at hz
          have hmem := mem_rect_coords.mp ((Complex.isClosed_rectangle _ _).frontier_subset hz)
          rw [uIcc_of_le (by linarith [hθ₁ (pairAdjacent_fst_lt_snd hpw hq), hδθ q.1])] at hmem
          linarith [hmem.1.2, hδθ q.1]) w hfin
      exact hw0.trans hB
    · rw [typeOnePoleCycleSum_def] at hpol
      have hw0 := isIn_list_sum_re_lt (L := typeOnePoleCycles θ₁ n₁ r) (B := 0)
        (fun C hC z hz ↦ by
          rw [typeOnePoleCycles_def, List.mem_map] at hC
          rcases hC with ⟨c, hc, rfl⟩
          rw [TauCeti.Contour.Cycle.trace_circleCycle, abs_of_pos hr0, mem_sphere] at hz
          rw [typeOnePoles_def, evenIndices_def, List.mem_map] at hc
          rcases hc with ⟨j, _, rfl⟩
          have := (Complex.re_le_norm (z - -(θ₁ j : ℂ))).trans (Complex.dist_eq z _ ▸ hz.le)
          simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re] at this
          linarith [hrθ j]) w hpol
      exact hw0.trans hB
  rw [TauCeti.Contour.Cycle.isIn_iff] at hsub ⊢
  intro w hw
  exact ⟨hsub hw,
    (TauCeti.Contour.Cycle.isIn_iff.mp (isIn_sum_cycles hθ₁ n₁ hr0 hr hδ0 hδ hν)) hw⟩

/-- Holomorphicity of `t ↦ naiveIntegrand θ₂ n₂ γ₂ (-t)` on the left half-plane
`{t : ℂ | ∀ j, t.re < θ₂ j}`. -/
theorem naiveIntegrand_neg_differentiableOn {κ : Type*} [Fintype κ]
    (θ₂ : κ → ℝ) (n₂ : κ → ℕ) (γ₂ : κ → ℝ) :
    DifferentiableOn ℂ (fun t ↦ naiveIntegrand θ₂ n₂ γ₂ (-t))
      {t : ℂ | ∀ j : κ, t.re < θ₂ j} :=
  (naiveIntegrand_differentiableOn θ₂ n₂ γ₂).comp differentiable_neg.differentiableOn
    fun _ ht j ↦ by simp only [Complex.neg_re]; linarith [ht j]

/-- Holomorphicity of `t ↦ branchCutIntegrand θ₂ n₂ γ₂ (-t)` on
`{t : ℂ | ∀ j, t.re < θ₂ j}` when `θ₂` is strictly monotone. -/
theorem branchCutIntegrand_neg_differentiableOn {p' : ℕ} {θ₂ : Fin p' → ℝ}
    (hθ₂ : StrictMono θ₂) (n₂ : Fin p' → ℕ) (γ₂ : Fin p' → ℝ) :
    DifferentiableOn ℂ (fun t ↦ branchCutIntegrand θ₂ n₂ γ₂ (-t))
      {t : ℂ | ∀ j : Fin p', t.re < θ₂ j} :=
  (naiveIntegrand_neg_differentiableOn θ₂ n₂ γ₂).congr fun _ ht ↦
    branchCutIntegrand_eq_naiveIntegrand hθ₂ n₂ γ₂ fun j ↦ by
      simp only [Complex.neg_re]; linarith [ht j]

/-- Schwarz reflection for `t ↦ naiveIntegrand θ₂ n₂ γ₂ (-t)` on
`{t : ℂ | ∀ j, t.re < θ₂ j}`. -/
theorem naiveIntegrand_neg_conj {κ : Type*} [Fintype κ]
    (θ₂ : κ → ℝ) (n₂ : κ → ℕ) (γ₂ : κ → ℝ) {t : ℂ} (ht : ∀ j : κ, t.re < θ₂ j) :
    naiveIntegrand θ₂ n₂ γ₂ (-(starRingEnd ℂ t)) =
      starRingEnd ℂ (naiveIntegrand θ₂ n₂ γ₂ (-t)) := by
  rw [naiveIntegrand_def, naiveIntegrand_def, map_div₀]
  congr 1
  · rw [← Complex.exp_conj, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [map_div₀, map_pow, map_mul, map_add, Complex.conj_ofReal, map_neg,
      show (starRingEnd ℂ) (4 : ℂ) = 4 from map_ofNat _ 4]
  · rw [map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hpos : 0 < ((θ₂ j : ℂ) + -(starRingEnd ℂ t)).re := by
      simp only [Complex.add_re, Complex.ofReal_re, Complex.neg_re, Complex.conj_re]
      linarith [ht j]
    have harg : ((θ₂ j : ℂ) + -(starRingEnd ℂ t)).arg ≠ Real.pi :=
      (Complex.arg_lt_pi_iff.mpr (Or.inl hpos.le)).ne
    have hconj_base : starRingEnd ℂ ((θ₂ j : ℂ) + -(starRingEnd ℂ t)) = (θ₂ j : ℂ) + -t := by
      simp [Complex.conj_ofReal]
    have hconj_exp : starRingEnd ℂ ((n₂ j : ℂ) / 2) = (n₂ j : ℂ) / 2 := by
      simp [map_div₀, map_natCast, map_ofNat]
    conv_lhs => rw [← hconj_exp, Complex.cpow_conj _ _ harg, hconj_base]

/-- Schwarz reflection jump identity across the real axis for the `Theorem:diff` integrand. -/
theorem branchCutIntegrand_diff_sub_conj {p : ℕ} {θ₁ : Fin p → ℝ} (hθ₁ : StrictMono θ₁)
    (n₁ : Fin p → ℕ) (γ₁ : Fin p → ℝ) {κ : Type*} [Fintype κ]
    (θ₂ : κ → ℝ) (n₂ : κ → ℕ) (γ₂ : κ → ℝ) (z x ν : ℝ)
    (hx : ∀ j : κ, x < θ₂ j) (hν : ν ≠ 0) :
    let f : ℂ → ℂ := fun t ↦
      branchCutIntegrand θ₁ n₁ γ₁ t * naiveIntegrand θ₂ n₂ γ₂ (-t) * Complex.exp ((z : ℂ) * t)
    f ((x : ℂ) + (ν : ℂ) * Complex.I) - f ((x : ℂ) - (ν : ℂ) * Complex.I) =
      2 * Complex.I * ((f ((x : ℂ) + (ν : ℂ) * Complex.I)).im : ℂ) := by
  intro f
  have him : (((x : ℂ) + (ν : ℂ) * Complex.I)).im ≠ 0 := by simpa using hν
  have hxre : ∀ j : κ, (((x : ℂ) + (ν : ℂ) * Complex.I)).re < θ₂ j := fun j ↦ by
    simpa using hx j
  have hconj : starRingEnd ℂ ((x : ℂ) + (ν : ℂ) * Complex.I) =
      (x : ℂ) - (ν : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  have hfc : f ((x : ℂ) - (ν : ℂ) * Complex.I) =
      starRingEnd ℂ (f ((x : ℂ) + (ν : ℂ) * Complex.I)) := by
    dsimp [f]
    rw [← hconj, map_mul, map_mul, branchCutIntegrand_conj_of_im_ne_zero hθ₁ n₁ γ₁ him,
      naiveIntegrand_neg_conj θ₂ n₂ γ₂ hxre, ← Complex.exp_conj, map_mul, Complex.conj_ofReal]
  rw [hfc, Complex.sub_conj]
  push_cast
  ring

private lemma diff_integrand_differentiableOn {p : ℕ} {θ₁ : Fin p → ℝ} (hθ₁ : StrictMono θ₁)
    (n₁ : Fin p → ℕ) (γ₁ : Fin p → ℝ) {κ : Type*} [Fintype κ]
    (θ₂ : κ → ℝ) (n₂ : κ → ℕ) (γ₂ : κ → ℝ) (z : ℝ) :
    DifferentiableOn ℂ
      (fun t ↦ branchCutIntegrand θ₁ n₁ γ₁ t * naiveIntegrand θ₂ n₂ γ₂ (-t) *
        Complex.exp ((z : ℂ) * t))
      ({t : ℂ | ∀ j : κ, t.re < θ₂ j} \ integrandSingularSet θ₁ n₁) :=
  (((branchCutIntegrand_differentiableOn hθ₁ n₁ γ₁).mono
      (fun _ (h : _ ∈ {t : ℂ | ∀ j : κ, t.re < θ₂ j} \ integrandSingularSet θ₁ n₁) ↦ h.2)).mul
    ((naiveIntegrand_neg_differentiableOn θ₂ n₂ γ₂).mono Set.sdiff_subset)).mul
    ((Complex.differentiable_exp.comp (differentiable_id.const_mul (z : ℂ))).differentiableOn)

private lemma norm_naiveIntegrand_neg_le_of_re_le {κ : Type*} [Fintype κ] [Nonempty κ]
    {θ₂ : κ → ℝ} (n₂ : κ → ℕ) (γ₂ : κ → ℝ) {B₀ : ℝ} (hB₀ : ∀ j : κ, B₀ < θ₂ j) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ t : ℂ, t.re ≤ B₀ → ‖naiveIntegrand θ₂ n₂ γ₂ (-t)‖ ≤ C₂ := by
  let m₂ : ℝ := Finset.univ.inf' Finset.univ_nonempty fun j : κ ↦ θ₂ j - B₀
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun j : κ ↦ θ₂ j - B₀
  have hm₂ : 0 < m₂ := by dsimp [m₂]; rw [hj₀]; linarith [hB₀ j₀]
  refine ⟨Real.exp (∑ j : κ, γ₂ j ^ 2 / (4 * m₂)) * m₂ ^ (-((∑ j : κ, (n₂ j : ℝ)) / 2)),
    by positivity, fun t ht ↦ ?_⟩
  refine norm_naiveIntegrand_le_of_re_ge θ₂ n₂ γ₂ hm₂ fun j ↦ ?_
  have hle : m₂ ≤ θ₂ j - B₀ := Finset.inf'_le _ (Finset.mem_univ j)
  simp only [Complex.neg_re]; linarith

private lemma tendsto_diff_right_edge_bromwich {p : ℕ} (hp : 0 < p) {θ₁ : Fin p → ℝ}
    (hθ₁ : StrictMono θ₁) (hpos₁ : ∀ i, 0 < θ₁ i) {n₁ : Fin p → ℕ} (hn₁ : ∀ i, 0 < n₁ i)
    (γ₁ : Fin p → ℝ) {κ : Type*} [Fintype κ] [Nonempty κ]
    {θ₂ : κ → ℝ} (hpos₂ : ∀ j, 0 < θ₂ j) {n₂ : κ → ℕ} (hn₂ : ∀ j, 0 < n₂ j) (γ₂ : κ → ℝ)
    {z t₀ : ℝ} (hz : 0 < z) (ht₀₁ : ∀ i : Fin p, -(θ₁ i) < t₀)
    (ht₀₂ : ∀ j : κ, t₀ < θ₂ j) :
    Tendsto
      (fun R : ℝ ↦ Complex.I • ∫ y in (-R)..R,
        branchCutIntegrand θ₁ n₁ γ₁ ((t₀ : ℂ) + (y : ℂ) * Complex.I) *
          naiveIntegrand θ₂ n₂ γ₂ (-((t₀ : ℂ) + (y : ℂ) * Complex.I)) *
          Complex.exp ((z : ℂ) * ((t₀ : ℂ) + (y : ℂ) * Complex.I)))
      atTop
      (𝓝 (((2 * Real.pi * Complex.I) / ((kappa θ₁ n₁ γ₁ * kappa θ₂ n₂ γ₂ : ℝ) : ℂ)) *
        (chiSquaredDiffPDFReal θ₁ n₁ γ₁ θ₂ n₂ γ₂ z : ℂ))) := by
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  have hbro := tendsto_bromwich_integral_chiSquaredDiffPDFReal hpos₁ hn₁ γ₁ hpos₂ hn₂ γ₂
    ht₀₁ ht₀₂ hz
  have hbro2 := hbro.const_mul
    ((2 * Real.pi * Complex.I) / ((kappa θ₁ n₁ γ₁ * kappa θ₂ n₂ γ₂ : ℝ) : ℂ))
  have hkap : ((kappa θ₁ n₁ γ₁ * kappa θ₂ n₂ γ₂ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_pos (kappa_pos hpos₁ n₁ γ₁) (kappa_pos hpos₂ n₂ γ₂)).ne'
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  refine hbro2.congr fun R ↦ ?_
  have hcongr : (∫ y in (-R)..R,
      naiveIntegrand θ₁ n₁ γ₁ ((t₀ : ℂ) + Complex.I * (y : ℂ)) *
        naiveIntegrand θ₂ n₂ γ₂ (-((t₀ : ℂ) + Complex.I * (y : ℂ))) *
        Complex.exp ((z : ℂ) * ((t₀ : ℂ) + Complex.I * (y : ℂ))) * Complex.I) =
      Complex.I • ∫ y in (-R)..R,
        branchCutIntegrand θ₁ n₁ γ₁ ((t₀ : ℂ) + (y : ℂ) * Complex.I) *
          naiveIntegrand θ₂ n₂ γ₂ (-((t₀ : ℂ) + (y : ℂ) * Complex.I)) *
          Complex.exp ((z : ℂ) * ((t₀ : ℂ) + (y : ℂ) * Complex.I)) := by
    rw [intervalIntegral.integral_mul_const Complex.I, smul_eq_mul, mul_comm Complex.I]
    refine congrArg (· * Complex.I) (intervalIntegral.integral_congr fun y _ ↦ ?_)
    have hre : ∀ i : Fin p, -(θ₁ i) < ((t₀ : ℂ) + (y : ℂ) * Complex.I).re := fun i ↦ by
      simpa using ht₀₁ i
    rw [mul_comm Complex.I (y : ℂ), ← branchCutIntegrand_eq_naiveIntegrand hθ₁ n₁ γ₁ hre]
  have hcancel :
      (2 * Real.pi * Complex.I / ((kappa θ₁ n₁ γ₁ * kappa θ₂ n₂ γ₂ : ℝ) : ℂ)) *
        (((kappa θ₁ n₁ γ₁ * kappa θ₂ n₂ γ₂ : ℝ) : ℂ) / (2 * Real.pi * Complex.I)) = 1 := by
    field_simp [hkap, hpi]
  rw [hcongr, ← mul_assoc, hcancel, one_mul]

private lemma tendsto_diff_horiz_edge_zero {p : ℕ} (hp : 0 < p) {θ₁ : Fin p → ℝ}
    (hθ₁ : StrictMono θ₁) {n₁ : Fin p → ℕ} (hn₁ : ∀ i, 0 < n₁ i) (γ₁ : Fin p → ℝ)
    {κ : Type*} [Fintype κ] [Nonempty κ] {θ₂ : κ → ℝ} (n₂ : κ → ℕ) (γ₂ : κ → ℝ)
    {z t₀ σ : ℝ} (hz : 0 < z) (ht₀₂ : ∀ j : κ, t₀ < θ₂ j) (hσ : σ = 1 ∨ σ = -1) :
    Tendsto
      (fun R : ℝ ↦ ∫ x in (-R)..t₀,
        branchCutIntegrand θ₁ n₁ γ₁ ((x : ℂ) + ((σ * R : ℝ) : ℂ) * Complex.I) *
          naiveIntegrand θ₂ n₂ γ₂ (-((x : ℂ) + ((σ * R : ℝ) : ℂ) * Complex.I)) *
          Complex.exp ((z : ℂ) * ((x : ℂ) + ((σ * R : ℝ) : ℂ) * Complex.I)))
      atTop (𝓝 0) := by
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := norm_naiveIntegrand_neg_le_of_re_le n₂ γ₂ ht₀₂
  let A : ℝ := Real.exp (∑ i : Fin p, γ₁ i ^ 2 / 4) * C₂
  let C : ℝ := A * Real.exp (z * t₀) / z
  have hC : 0 ≤ C := by positivity
  have hsum : 1 ≤ ∑ i : Fin p, n₁ i := by
    let i₀ : Fin p := ⟨0, hp⟩
    exact le_trans (hn₁ i₀) (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀))
  have hlim : Tendsto (fun R : ℝ ↦ C * R ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul C
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [Ici_mem_atTop (max 1 (-t₀))] with R (hR : max 1 (-t₀) ≤ R)
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
  have hRt₀ : -R ≤ t₀ := by linarith [(le_max_right (1 : ℝ) (-t₀)).trans hR]
  have hσR : σ * R ≠ 0 := by rcases hσ with rfl | rfl <;> linarith
  have hσ_abs : |σ * R| = R := by
    rcases hσ with rfl | rfl <;> simp [abs_of_pos (zero_lt_one.trans_le hR1)]
  have hint_im : ∀ x : ℝ, (((x : ℂ) + ((σ * R : ℝ) : ℂ) * Complex.I)).im = σ * R := fun x ↦ by
    simp
  have hcont_f : ContinuousOn
      (fun x : ℝ ↦ branchCutIntegrand θ₁ n₁ γ₁ ((x : ℂ) + ((σ * R : ℝ) : ℂ) * Complex.I) *
        naiveIntegrand θ₂ n₂ γ₂ (-((x : ℂ) + ((σ * R : ℝ) : ℂ) * Complex.I)) *
        Complex.exp ((z : ℂ) * ((x : ℂ) + ((σ * R : ℝ) : ℂ) * Complex.I)))
      (Icc (-R) t₀) := by
    refine (diff_integrand_differentiableOn hθ₁ n₁ γ₁ θ₂ n₂ γ₂ z).continuousOn.comp
      (by fun_prop) fun x hx ↦ ⟨fun j ↦ ?_, notMem_integrandSingularSet_of_im_ne_zero ?_⟩
    · simpa using hx.2.trans_lt (ht₀₂ j)
    · simpa using hσR
  have hnorm_le :
      ‖∫ x in (-R)..t₀,
        branchCutIntegrand θ₁ n₁ γ₁ ((x : ℂ) + ((σ * R : ℝ) : ℂ) * Complex.I) *
          naiveIntegrand θ₂ n₂ γ₂ (-((x : ℂ) + ((σ * R : ℝ) : ℂ) * Complex.I)) *
          Complex.exp ((z : ℂ) * ((x : ℂ) + ((σ * R : ℝ) : ℂ) * Complex.I))‖ ≤
        ∫ x in (-R)..t₀, (A * R ^ (-(1 / 2 : ℝ))) * Real.exp (z * x) := by
    refine (intervalIntegral.norm_integral_le_integral_norm hRt₀).trans
      (intervalIntegral.integral_mono_on hRt₀ (hcont_f.intervalIntegrable_of_Icc hRt₀).norm
        ((by fun_prop : Continuous fun x : ℝ ↦
          (A * R ^ (-(1 / 2 : ℝ))) * Real.exp (z * x)).intervalIntegrable (-R) t₀)
        fun x hx ↦ ?_)
    rw [norm_mul, norm_mul, Complex.norm_exp,
      show ((z : ℂ) * ((x : ℂ) + ((σ * R : ℝ) : ℂ) * Complex.I)).re = z * x by simp]
    have hx_le : ((x : ℂ) + ((σ * R : ℝ) : ℂ) * Complex.I).re ≤ t₀ := by simpa using hx.2
    have h1 := norm_branchCutIntegrand_le_inv_sqrt θ₁ n₁ γ₁ hsum hR1
      (t := (x : ℂ) + ((σ * R : ℝ) : ℂ) * Complex.I) (by rw [hint_im x, hσ_abs])
    have h2 := hC₂ _ hx_le
    refine (mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (norm_nonneg _) (by positivity))
      (Real.exp_pos _).le).trans_eq (by dsimp [A]; ring)
  have hint_exp : ∫ x in (-R)..t₀, (A * R ^ (-(1 / 2 : ℝ))) * Real.exp (z * x) =
      (A * R ^ (-(1 / 2 : ℝ))) * ((Real.exp (z * t₀) - Real.exp (z * (-R))) / z) := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -R) (b := t₀)
      (f := fun x : ℝ ↦ Real.exp (z * x) / z) (f' := fun x : ℝ ↦ Real.exp (z * x))
      (fun x _ ↦ (((hasDerivAt_id x).const_mul z).exp.div_const z).congr_deriv (by
        simp only [id_eq, mul_one]; field_simp [hz.ne']))
      ((by fun_prop : Continuous fun x : ℝ ↦ Real.exp (z * x)).intervalIntegrable (-R) t₀)
    rw [hftc, sub_div]
  refine hnorm_le.trans ?_
  rw [hint_exp]
  have hfrac : (Real.exp (z * t₀) - Real.exp (z * (-R))) / z ≤ Real.exp (z * t₀) / z :=
    div_le_div_of_nonneg_right (by linarith [Real.exp_pos (z * (-R))]) hz.le
  exact (mul_le_mul_of_nonneg_left hfrac (by positivity)).trans_eq (by simp only [C]; ring)

private lemma tendsto_diff_left_edge_zero {p : ℕ} (hp : 0 < p) (θ₁ : Fin p → ℝ)
    (n₁ : Fin p → ℕ) (γ₁ : Fin p → ℝ) {κ : Type*} [Fintype κ] [Nonempty κ]
    {θ₂ : κ → ℝ} (hpos₂ : ∀ j, 0 < θ₂ j) (n₂ : κ → ℕ) (γ₂ : κ → ℝ)
    {z : ℝ} (hz : 0 < z) {a b : ℝ → ℝ}
    (hab : ∀ᶠ R : ℝ in atTop, a R ≤ b R ∧ -R ≤ a R ∧ b R ≤ R) :
    Tendsto
      (fun R : ℝ ↦ Complex.I • ∫ y in (a R)..(b R),
        branchCutIntegrand θ₁ n₁ γ₁ ((-R : ℂ) + (y : ℂ) * Complex.I) *
          naiveIntegrand θ₂ n₂ γ₂ (-((-R : ℂ) + (y : ℂ) * Complex.I)) *
          Complex.exp ((z : ℂ) * ((-R : ℂ) + (y : ℂ) * Complex.I)))
      atTop (𝓝 0) := by
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := norm_naiveIntegrand_neg_le_of_re_le n₂ γ₂ hpos₂
  let M₀ : ℝ := (Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ θ₁) + 1
  let A : ℝ := Real.exp (∑ i : Fin p, γ₁ i ^ 2 / 4) * C₂
  have hlim : Tendsto (fun R : ℝ ↦ (2 * A / z) * ((z * R) * Real.exp (-(z * R)))) atTop (𝓝 0) := by
    have h0 := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (tendsto_id.const_mul_atTop hz)
    simpa using h0.const_mul (2 * A / z)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hab, Ici_mem_atTop (max M₀ 0)] with R ⟨h1, _, _⟩ (hR : max M₀ 0 ≤ R)
  have hR_nn : 0 ≤ R := (le_max_right M₀ 0).trans hR
  have hRM : ∀ i : Fin p, θ₁ i + 1 ≤ R := fun i ↦ by
    have := Finset.le_sup' θ₁ (Finset.mem_univ i)
    linarith [(le_max_left M₀ 0).trans hR]
  rw [norm_smul, Complex.norm_I, one_mul]
  have hbd : ∀ y : ℝ,
      ‖branchCutIntegrand θ₁ n₁ γ₁ ((-R : ℂ) + (y : ℂ) * Complex.I) *
        naiveIntegrand θ₂ n₂ γ₂ (-((-R : ℂ) + (y : ℂ) * Complex.I)) *
        Complex.exp ((z : ℂ) * ((-R : ℂ) + (y : ℂ) * Complex.I))‖ ≤
        A * Real.exp (-z * R) := fun y ↦ by
    rw [mul_right_comm, norm_mul]
    have h1' := norm_branchCutIntegrand_mul_cexp_le_of_re_le θ₁ n₁ γ₁ hz.le hRM
      (t := (-R : ℂ) + (y : ℂ) * Complex.I) (by simp)
    have h2' := hC₂ ((-R : ℂ) + (y : ℂ) * Complex.I) (by simpa using neg_nonpos.mpr hR_nn)
    exact (mul_le_mul h1' h2' (norm_nonneg _) (by positivity)).trans_eq (by dsimp [A]; ring)
  have hnorm : ‖∫ y in (a R)..(b R),
      branchCutIntegrand θ₁ n₁ γ₁ ((-R : ℂ) + (y : ℂ) * Complex.I) *
        naiveIntegrand θ₂ n₂ γ₂ (-((-R : ℂ) + (y : ℂ) * Complex.I)) *
        Complex.exp ((z : ℂ) * ((-R : ℂ) + (y : ℂ) * Complex.I))‖ ≤
      (A * Real.exp (-z * R)) * |b R - a R| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (fun y _ ↦ hbd y)
  rw [abs_of_nonneg (sub_nonneg.mpr h1)] at hnorm
  have hlen : b R - a R ≤ 2 * R := by linarith
  refine hnorm.trans ?_
  calc A * Real.exp (-z * R) * (b R - a R)
      ≤ A * Real.exp (-z * R) * (2 * R) := mul_le_mul_of_nonneg_left hlen (by positivity)
    _ = (2 * A / z) * ((z * R) * Real.exp (-(z * R))) := by
        rw [show -z * R = -(z * R) by ring]; field_simp [hz.ne']

private lemma integrableOn_diff_horizontal_Iic {p : ℕ} (hp : 0 < p) {θ₁ : Fin p → ℝ}
    (hθ₁ : StrictMono θ₁) (n₁ : Fin p → ℕ) (γ₁ : Fin p → ℝ) {κ : Type*} [Fintype κ] [Nonempty κ]
    {θ₂ : κ → ℝ} (n₂ : κ → ℕ) (γ₂ : κ → ℝ) {z ν σ x_split : ℝ} (hz : 0 < z) (hν : 0 < ν)
    (hx_top : ∀ j : κ, x_split < θ₂ j) (hσ : σ = 1 ∨ σ = -1) :
    IntegrableOn
      (fun x : ℝ ↦ branchCutIntegrand θ₁ n₁ γ₁ ((x : ℂ) + ((σ * ν : ℝ) : ℂ) * Complex.I) *
        naiveIntegrand θ₂ n₂ γ₂ (-((x : ℂ) + ((σ * ν : ℝ) : ℂ) * Complex.I)) *
        Complex.exp ((z : ℂ) * ((x : ℂ) + ((σ * ν : ℝ) : ℂ) * Complex.I)))
      (Iic x_split) := by
  let f : ℂ → ℂ := fun t ↦
    branchCutIntegrand θ₁ n₁ γ₁ t * naiveIntegrand θ₂ n₂ γ₂ (-t) * Complex.exp ((z : ℂ) * t)
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := norm_naiveIntegrand_neg_le_of_re_le n₂ γ₂ hx_top
  let M₀ : ℝ := (Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ θ₁) + 1
  let a : ℝ := min (-M₀) x_split
  have hIic_eq : Iic x_split = Iic a ∪ Ioc a x_split :=
    (Iic_union_Ioc_eq_Iic (min_le_right _ _)).symm
  rw [hIic_eq]
  have hcont : ContinuousOn (fun x : ℝ ↦ f ((x : ℂ) + ((σ * ν : ℝ) : ℂ) * Complex.I))
      (Iic x_split) := by
    have him : σ * ν ≠ 0 := by rcases hσ with rfl | rfl <;> linarith
    exact (diff_integrand_differentiableOn hθ₁ n₁ γ₁ θ₂ n₂ γ₂ z).continuousOn.comp
      (by fun_prop) fun x hx ↦
        ⟨fun j ↦ by simpa using (mem_Iic.mp hx).trans_lt (hx_top j),
          notMem_integrandSingularSet_of_im_ne_zero (by simpa using him)⟩
  have hleft : IntegrableOn (fun x : ℝ ↦ f ((x : ℂ) + ((σ * ν : ℝ) : ℂ) * Complex.I)) (Iic a) := by
    let A : ℝ := Real.exp (∑ i : Fin p, γ₁ i ^ 2 / 4) * C₂
    have hexp_int : IntegrableOn (fun x : ℝ ↦ A * Real.exp (z * x)) (Iic a) := by
      have hi := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz) (-a)).comp_neg
      have him : (-Ioi (-a) : Set ℝ) = Iio a := by ext x; simp
      rw [him] at hi
      refine ((hi.congr_set_ae (Iio_ae_eq_Iic.symm)).const_mul A).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Iic] with x _
      simp [mul_neg]
    refine hexp_int.mono'
      ((hcont.mono (Iic_subset_Iic.mpr (min_le_right _ _)) :
        ContinuousOn _ (Iic a)).aestronglyMeasurable measurableSet_Iic) ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    have hx_le : ∀ i : Fin p, ((x : ℂ) + ((σ * ν : ℝ) : ℂ) * Complex.I).re ≤ -(θ₁ i) - 1 :=
      fun i ↦ by
      have := Finset.le_sup' θ₁ (Finset.mem_univ i)
      have hx' : x ≤ -M₀ := hx.trans (min_le_left _ _)
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      linarith
    have hx_top' : ((x : ℂ) + ((σ * ν : ℝ) : ℂ) * Complex.I).re ≤ x_split := by
      simpa using hx.trans (min_le_right _ _)
    have hnb := norm_branchCutIntegrand_le_of_re_le θ₁ n₁ γ₁ hx_le
    have h2 := hC₂ _ hx_top'
    dsimp only [f]
    rw [norm_mul, norm_mul, Complex.norm_exp,
      show ((z : ℂ) * ((x : ℂ) + ((σ * ν : ℝ) : ℂ) * Complex.I)).re = z * x by simp]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hnb h2 (norm_nonneg _) (by positivity))
      (Real.exp_pos _).le
  have hright : IntegrableOn (fun x : ℝ ↦ f ((x : ℂ) + ((σ * ν : ℝ) : ℂ) * Complex.I))
      (Ioc a x_split) :=
    (hcont.mono Icc_subset_Iic_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  exact hleft.union hright

private lemma oddTail_none_of_even_length {α : Type*} :
    ∀ {L : List α}, Even L.length → oddTail L = none
  | [], _ => oddTail_nil
  | [_], h => by simp at h
  | _ :: _ :: r, h => by
    rw [oddTail_cons_cons]
    exact oddTail_none_of_even_length (by
      simpa [List.length_cons, Nat.even_add_one, not_not] using h)

private lemma even_length_of_oddTail_none {α : Type*} :
    ∀ {L : List α}, oddTail L = none → Even L.length
  | [], _ => Even.zero
  | [_], h => by simp at h
  | _ :: _ :: r, h => by
    rw [oddTail_cons_cons] at h
    simpa [List.length_cons, add_assoc, Nat.even_add] using even_length_of_oddTail_none h

private lemma two_lt_sum_of_even_oddIndices {p : ℕ} (hp : 0 < p) {n₁ : Fin p → ℕ}
    (hn₁ : ∀ i, 0 < n₁ i) {κ : Type*} [Fintype κ] [Nonempty κ] {n₂ : κ → ℕ}
    (hn₂ : ∀ j, 0 < n₂ j) (heven : Even (oddIndices n₁).length) :
    2 < (∑ i : Fin p, n₁ i) + ∑ j : κ, n₂ j := by
  have h1 : 2 ≤ ∑ i : Fin p, n₁ i := by
    by_cases hL : oddIndices n₁ = []
    · let i₀ : Fin p := ⟨0, hp⟩
      have hnot : ¬ Odd (n₁ i₀) := by
        intro hodd
        have hm : i₀ ∈ oddIndices n₁ := (mem_oddIndices_iff n₁ i₀).mpr hodd
        rw [hL] at hm
        simp at hm
      have hev : Even (n₁ i₀) := Nat.not_odd_iff_even.mp hnot
      have h2 : 2 ≤ n₁ i₀ := by
        rcases hev with ⟨k, hk⟩
        have := hn₁ i₀
        omega
      exact h2.trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀))
    · have hlen : 2 ≤ (oddIndices n₁).length := by
        have hpos : 0 < (oddIndices n₁).length := List.length_pos_of_ne_nil hL
        rcases heven with ⟨k, hk⟩
        omega
      have hnodup : (oddIndices n₁).Nodup := by
        rw [oddIndices_def]
        exact (List.nodup_finRange p).filter _
      have hcard : 2 ≤ (oddIndices n₁).toFinset.card := by
        rwa [List.toFinset_card_of_nodup hnodup]
      calc 2 ≤ (oddIndices n₁).toFinset.card • 1 := by simpa using hcard
        _ ≤ ∑ i ∈ (oddIndices n₁).toFinset, n₁ i :=
          Finset.card_nsmul_le_sum _ _ _ fun i _ ↦ hn₁ i
        _ ≤ ∑ i : Fin p, n₁ i :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  let j₀ := Classical.arbitrary κ
  have h2 : 0 < ∑ j : κ, n₂ j :=
    (hn₂ j₀).trans_le (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₀))
  omega

private lemma norm_naiveIntegrand_le_of_norm_add_ge {κ : Type*} [Fintype κ]
    (θ : κ → ℝ) (n : κ → ℕ) (γ : κ → ℝ) {r : ℝ} (hr : 0 < r) {t : ℂ}
    (ht : ∀ j : κ, r ≤ ‖(θ j : ℂ) + t‖) :
    ‖naiveIntegrand θ n γ t‖ ≤
      Real.exp (∑ j : κ, γ j ^ 2 / (4 * r)) * r ^ (-((∑ j : κ, (n j : ℝ)) / 2)) := by
  have hexp : ‖Complex.exp (∑ j : κ, ((γ j : ℂ) ^ 2) / (4 * ((θ j : ℂ) + t)))‖ ≤
      Real.exp (∑ j : κ, γ j ^ 2 / (4 * r)) := by
    rw [Complex.norm_exp, Complex.re_sum]
    refine Real.exp_le_exp.mpr (Finset.sum_le_sum fun j _ ↦
      (le_trans (le_abs_self _) (Complex.abs_re_le_norm _)).trans ?_)
    rw [norm_div, norm_pow, norm_mul, Complex.norm_real, Complex.norm_ofNat, Real.norm_eq_abs,
      sq_abs]
    have := ht j
    gcongr
  rw [naiveIntegrand_def, norm_div, Real.rpow_neg hr.le, ← div_eq_mul_inv]
  refine div_le_div₀ (Real.exp_pos _).le hexp (Real.rpow_pos_of_pos hr _) ?_
  rw [Finset.sum_div, Real.rpow_sum_of_pos hr, norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ (Real.rpow_pos_of_pos hr _).le) fun j _ ↦ ?_
  rw [show ((n j : ℂ) / 2) = (((n j : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_cpow_real]
  exact Real.rpow_le_rpow hr.le (ht j) (by positivity)

private lemma norm_diff_integrand_le_rpow_neg_three_halves {p : ℕ} (θ₁ : Fin p → ℝ)
    (n₁ : Fin p → ℕ) (γ₁ : Fin p → ℝ) {κ : Type*} [Fintype κ] (θ₂ : κ → ℝ) (n₂ : κ → ℕ)
    (γ₂ : κ → ℝ) (hdeg : 2 < (∑ i : Fin p, n₁ i) + ∑ j : κ, n₂ j) {r : ℝ} (hr : 1 ≤ r)
    {t : ℂ} (ht_im : t.im ≠ 0) (ht₁ : ∀ i : Fin p, r ≤ ‖(θ₁ i : ℂ) + t‖)
    (ht₂ : ∀ j : κ, r ≤ ‖(θ₂ j : ℂ) + (-t)‖) :
    ‖branchCutIntegrand θ₁ n₁ γ₁ t * naiveIntegrand θ₂ n₂ γ₂ (-t)‖ ≤
      Real.exp (∑ i : Fin p, γ₁ i ^ 2 / 4 + ∑ j : κ, γ₂ j ^ 2 / 4) * r ^ (-(3 / 2 : ℝ)) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have h1 := norm_branchCutIntegrand_le_of_norm_add_ge θ₁ n₁ γ₁ hr0 ht_im ht₁
  have h2 := norm_naiveIntegrand_le_of_norm_add_ge θ₂ n₂ γ₂ hr0 ht₂
  have he1 : ∑ i : Fin p, γ₁ i ^ 2 / (4 * r) ≤ ∑ i : Fin p, γ₁ i ^ 2 / 4 :=
    Finset.sum_le_sum fun i _ ↦ div_le_div_of_nonneg_left (sq_nonneg _) zero_lt_four (by linarith)
  have he2 : ∑ j : κ, γ₂ j ^ 2 / (4 * r) ≤ ∑ j : κ, γ₂ j ^ 2 / 4 :=
    Finset.sum_le_sum fun j _ ↦ div_le_div_of_nonneg_left (sq_nonneg _) zero_lt_four (by linarith)
  have hexp_pow : -((∑ i : Fin p, (n₁ i : ℝ)) / 2) + -((∑ j : κ, (n₂ j : ℝ)) / 2) ≤
      -(3 / 2 : ℝ) := by
    have : (3 : ℝ) ≤ (∑ i : Fin p, (n₁ i : ℝ)) + ∑ j : κ, (n₂ j : ℝ) := by exact_mod_cast hdeg
    linarith
  calc ‖branchCutIntegrand θ₁ n₁ γ₁ t * naiveIntegrand θ₂ n₂ γ₂ (-t)‖
      = ‖branchCutIntegrand θ₁ n₁ γ₁ t‖ * ‖naiveIntegrand θ₂ n₂ γ₂ (-t)‖ := norm_mul _ _
    _ ≤ (Real.exp (∑ i : Fin p, γ₁ i ^ 2 / (4 * r)) * r ^ (-((∑ i : Fin p, (n₁ i : ℝ)) / 2))) *
          (Real.exp (∑ j : κ, γ₂ j ^ 2 / (4 * r)) * r ^ (-((∑ j : κ, (n₂ j : ℝ)) / 2))) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = Real.exp (∑ i : Fin p, γ₁ i ^ 2 / (4 * r) + ∑ j : κ, γ₂ j ^ 2 / (4 * r)) *
          r ^ (-((∑ i : Fin p, (n₁ i : ℝ)) / 2) + -((∑ j : κ, (n₂ j : ℝ)) / 2)) := by
        rw [Real.exp_add, Real.rpow_add hr0]; ring
    _ ≤ Real.exp (∑ i : Fin p, γ₁ i ^ 2 / 4 + ∑ j : κ, γ₂ j ^ 2 / 4) * r ^ (-(3 / 2 : ℝ)) :=
        mul_le_mul (Real.exp_le_exp.mpr (add_le_add he1 he2))
          (Real.rpow_le_rpow_of_exponent_le hr hexp_pow) (by positivity) (Real.exp_pos _).le

private lemma tendsto_diff_right_edge_bromwich_zero {p : ℕ} (hp : 0 < p) {θ₁ : Fin p → ℝ}
    (hθ₁ : StrictMono θ₁) (hpos₁ : ∀ i, 0 < θ₁ i) {n₁ : Fin p → ℕ} (hn₁ : ∀ i, 0 < n₁ i)
    (γ₁ : Fin p → ℝ) {κ : Type*} [Fintype κ] [Nonempty κ]
    {θ₂ : κ → ℝ} (hpos₂ : ∀ j, 0 < θ₂ j) {n₂ : κ → ℕ} (hn₂ : ∀ j, 0 < n₂ j) (γ₂ : κ → ℝ)
    (hdeg : 2 < (∑ i : Fin p, n₁ i) + ∑ j : κ, n₂ j) {t₀ : ℝ}
    (ht₀₁ : ∀ i : Fin p, -(θ₁ i) < t₀) (ht₀₂ : ∀ j : κ, t₀ < θ₂ j) :
    Tendsto
      (fun R : ℝ ↦ Complex.I • ∫ y in (-R)..R,
        branchCutIntegrand θ₁ n₁ γ₁ ((t₀ : ℂ) + (y : ℂ) * Complex.I) *
          naiveIntegrand θ₂ n₂ γ₂ (-((t₀ : ℂ) + (y : ℂ) * Complex.I)) *
          Complex.exp ((0 : ℂ) * ((t₀ : ℂ) + (y : ℂ) * Complex.I)))
      atTop
      (𝓝 (((2 * Real.pi * Complex.I) / ((kappa θ₁ n₁ γ₁ * kappa θ₂ n₂ γ₂ : ℝ) : ℂ)) *
        (chiSquaredDiffPDFReal θ₁ n₁ γ₁ θ₂ n₂ γ₂ 0 : ℂ))) := by
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  have hbro := (tendsto_bromwich_integral_chiSquaredDiffPDFReal_zero hpos₁ hn₁ γ₁ hpos₂ hn₂ γ₂
    hdeg ht₀₁ ht₀₂).2
  have hbro2 := hbro.const_mul
    ((2 * Real.pi * Complex.I) / ((kappa θ₁ n₁ γ₁ * kappa θ₂ n₂ γ₂ : ℝ) : ℂ))
  have hkap : ((kappa θ₁ n₁ γ₁ * kappa θ₂ n₂ γ₂ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_pos (kappa_pos hpos₁ n₁ γ₁) (kappa_pos hpos₂ n₂ γ₂)).ne'
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  refine hbro2.congr fun R ↦ ?_
  have hcongr : (∫ y in (-R)..R,
      naiveIntegrand θ₁ n₁ γ₁ ((t₀ : ℂ) + Complex.I * (y : ℂ)) *
        naiveIntegrand θ₂ n₂ γ₂ (-((t₀ : ℂ) + Complex.I * (y : ℂ))) * Complex.I) =
      Complex.I • ∫ y in (-R)..R,
        branchCutIntegrand θ₁ n₁ γ₁ ((t₀ : ℂ) + (y : ℂ) * Complex.I) *
          naiveIntegrand θ₂ n₂ γ₂ (-((t₀ : ℂ) + (y : ℂ) * Complex.I)) *
          Complex.exp ((0 : ℂ) * ((t₀ : ℂ) + (y : ℂ) * Complex.I)) := by
    rw [intervalIntegral.integral_mul_const Complex.I, smul_eq_mul, mul_comm Complex.I]
    refine congrArg (· * Complex.I) (intervalIntegral.integral_congr fun y _ ↦ ?_)
    have hre : ∀ i : Fin p, -(θ₁ i) < ((t₀ : ℂ) + (y : ℂ) * Complex.I).re := fun i ↦ by
      simpa using ht₀₁ i
    rw [zero_mul, Complex.exp_zero, mul_one, mul_comm Complex.I (y : ℂ),
      ← branchCutIntegrand_eq_naiveIntegrand hθ₁ n₁ γ₁ hre]
  have hcancel :
      (2 * Real.pi * Complex.I / ((kappa θ₁ n₁ γ₁ * kappa θ₂ n₂ γ₂ : ℝ) : ℂ)) *
        (((kappa θ₁ n₁ γ₁ * kappa θ₂ n₂ γ₂ : ℝ) : ℂ) / (2 * Real.pi * Complex.I)) = 1 := by
    field_simp [hkap, hpi]
  rw [hcongr, ← mul_assoc, hcancel, one_mul]

private lemma tendsto_diff_horiz_edge_zero_at_zero {p : ℕ} {θ₁ : Fin p → ℝ}
    (hθ₁ : StrictMono θ₁) (n₁ : Fin p → ℕ) (γ₁ : Fin p → ℝ) {κ : Type*} [Fintype κ]
    (θ₂ : κ → ℝ) (n₂ : κ → ℕ) (γ₂ : κ → ℝ)
    (hdeg : 2 < (∑ i : Fin p, n₁ i) + ∑ j : κ, n₂ j) {t₀ σ : ℝ}
    (ht₀₂ : ∀ j : κ, t₀ < θ₂ j) (hσ : σ = 1 ∨ σ = -1) :
    Tendsto
      (fun R : ℝ ↦ ∫ x in (-R)..t₀,
        branchCutIntegrand θ₁ n₁ γ₁ ((x : ℂ) + ((σ * R : ℝ) : ℂ) * Complex.I) *
          naiveIntegrand θ₂ n₂ γ₂ (-((x : ℂ) + ((σ * R : ℝ) : ℂ) * Complex.I)) *
          Complex.exp ((0 : ℂ) * ((x : ℂ) + ((σ * R : ℝ) : ℂ) * Complex.I)))
      atTop (𝓝 0) := by
  let C : ℝ := Real.exp (∑ i : Fin p, γ₁ i ^ 2 / 4 + ∑ j : κ, γ₂ j ^ 2 / 4)
  have hlim : Tendsto (fun R : ℝ ↦ (2 * C) * R ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (2 * C)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [Ici_mem_atTop (max 1 |t₀|)] with R (hR : max 1 |t₀| ≤ R)
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
  have hRt₀_abs : |t₀| ≤ R := (le_max_right (1 : ℝ) |t₀|).trans hR
  have hRt₀ : -R ≤ t₀ := by linarith [(abs_le.mp hRt₀_abs).1]
  have hRt₀' : t₀ ≤ R := (le_abs_self t₀).trans hRt₀_abs
  have hσR : σ * R ≠ 0 := by rcases hσ with rfl | rfl <;> linarith
  have hσ_abs : |σ * R| = R := by
    rcases hσ with rfl | rfl <;> simp [abs_of_pos (zero_lt_one.trans_le hR1)]
  have hcont_f : ContinuousOn
      (fun x : ℝ ↦ branchCutIntegrand θ₁ n₁ γ₁ ((x : ℂ) + ((σ * R : ℝ) : ℂ) * Complex.I) *
        naiveIntegrand θ₂ n₂ γ₂ (-((x : ℂ) + ((σ * R : ℝ) : ℂ) * Complex.I)) *
        Complex.exp ((0 : ℂ) * ((x : ℂ) + ((σ * R : ℝ) : ℂ) * Complex.I)))
      (Icc (-R) t₀) := by
    refine (diff_integrand_differentiableOn hθ₁ n₁ γ₁ θ₂ n₂ γ₂ 0).continuousOn.comp
      (by fun_prop) fun x hx ↦ ⟨fun j ↦ ?_, notMem_integrandSingularSet_of_im_ne_zero ?_⟩
    · simpa using hx.2.trans_lt (ht₀₂ j)
    · simpa using hσR
  have hbd : ∀ x ∈ Icc (-R) t₀,
      ‖branchCutIntegrand θ₁ n₁ γ₁ ((x : ℂ) + ((σ * R : ℝ) : ℂ) * Complex.I) *
        naiveIntegrand θ₂ n₂ γ₂ (-((x : ℂ) + ((σ * R : ℝ) : ℂ) * Complex.I)) *
        Complex.exp ((0 : ℂ) * ((x : ℂ) + ((σ * R : ℝ) : ℂ) * Complex.I))‖ ≤
        C * R ^ (-(3 / 2 : ℝ)) := fun x _ ↦ by
    rw [zero_mul, Complex.exp_zero, mul_one]
    refine norm_diff_integrand_le_rpow_neg_three_halves θ₁ n₁ γ₁ θ₂ n₂ γ₂ hdeg hR1
      (by simpa using hσR) (fun i ↦ ?_) (fun j ↦ ?_)
    · have him1 : |((θ₁ i : ℂ) + ((x : ℂ) + ((σ * R : ℝ) : ℂ) * Complex.I)).im| = R := by
        simpa using hσ_abs
      exact le_trans (le_of_eq him1.symm) (Complex.abs_im_le_norm _)
    · have him2 : |((θ₂ j : ℂ) + -((x : ℂ) + ((σ * R : ℝ) : ℂ) * Complex.I)).im| = R := by
        simpa using hσ_abs
      exact le_trans (le_of_eq him2.symm) (Complex.abs_im_le_norm _)
  have hnorm : ‖∫ x in (-R)..t₀,
      branchCutIntegrand θ₁ n₁ γ₁ ((x : ℂ) + ((σ * R : ℝ) : ℂ) * Complex.I) *
        naiveIntegrand θ₂ n₂ γ₂ (-((x : ℂ) + ((σ * R : ℝ) : ℂ) * Complex.I)) *
        Complex.exp ((0 : ℂ) * ((x : ℂ) + ((σ * R : ℝ) : ℂ) * Complex.I))‖ ≤
      (C * R ^ (-(3 / 2 : ℝ))) * |t₀ - -R| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ hbd x (by
      rw [← uIcc_of_le hRt₀]; exact uIoc_subset_uIcc hx)
  rw [abs_of_nonneg (by linarith)] at hnorm
  calc ‖∫ x in (-R)..t₀, _‖
      ≤ (C * R ^ (-(3 / 2 : ℝ))) * (t₀ - -R) := hnorm
    _ ≤ (C * R ^ (-(3 / 2 : ℝ))) * (2 * R) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (2 * C) * R ^ (-(1 / 2 : ℝ)) := by
        rw [show (2 : ℝ) * R = 2 * R ^ (1 : ℝ) by simp, mul_left_comm, mul_assoc,
          ← Real.rpow_add (zero_lt_one.trans_le hR1)]
        norm_num
        ring

private lemma tendsto_diff_left_edge_zero_at_zero {p : ℕ} (hp : 0 < p) {θ₁ : Fin p → ℝ}
    (hθ₁ : StrictMono θ₁) (n₁ : Fin p → ℕ) (γ₁ : Fin p → ℝ) {κ : Type*} [Fintype κ]
    {θ₂ : κ → ℝ} (hpos₂ : ∀ j, 0 < θ₂ j) (n₂ : κ → ℕ) (γ₂ : κ → ℝ)
    (hdeg : 2 < (∑ i : Fin p, n₁ i) + ∑ j : κ, n₂ j) {a b : ℝ → ℝ}
    (hab : ∀ᶠ R : ℝ in atTop, a R ≤ b R ∧ -R ≤ a R ∧ b R ≤ R)
    (hsing : ∀ᶠ R : ℝ in atTop, ∀ y ∈ Icc (a R) (b R),
      ((-R : ℂ) + (y : ℂ) * Complex.I) ∉ integrandSingularSet θ₁ n₁) :
    Tendsto
      (fun R : ℝ ↦ Complex.I • ∫ y in (a R)..(b R),
        branchCutIntegrand θ₁ n₁ γ₁ ((-R : ℂ) + (y : ℂ) * Complex.I) *
          naiveIntegrand θ₂ n₂ γ₂ (-((-R : ℂ) + (y : ℂ) * Complex.I)) *
          Complex.exp ((0 : ℂ) * ((-R : ℂ) + (y : ℂ) * Complex.I)))
      atTop (𝓝 0) := by
  let M₀ : ℝ := max 2 (2 * (Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ θ₁))
  let C : ℝ := Real.exp (∑ i : Fin p, γ₁ i ^ 2 / 4 + ∑ j : κ, γ₂ j ^ 2 / 4)
  let K : ℝ := 2 * C * (2 : ℝ) ^ (3 / 2 : ℝ)
  have hlim : Tendsto (fun R : ℝ ↦ K * R ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul K
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hab, hsing, Ici_mem_atTop M₀] with R ⟨h1, ha, hb⟩ hsingR (hR : M₀ ≤ R)
  have hR2 : 2 ≤ R := (le_max_left _ _).trans hR
  have hR_pos : 0 < R := by linarith
  have hr1 : 1 ≤ R / 2 := by linarith
  have hRM : ∀ i : Fin p, θ₁ i ≤ R / 2 := fun i ↦ by
    have := Finset.le_sup' θ₁ (Finset.mem_univ i)
    have hM := (le_max_right (2 : ℝ) _).trans hR
    linarith
  rw [norm_smul, Complex.norm_I, one_mul]
  let g : ℝ → ℂ := fun y ↦
    branchCutIntegrand θ₁ n₁ γ₁ ((-R : ℂ) + (y : ℂ) * Complex.I) *
      naiveIntegrand θ₂ n₂ γ₂ (-((-R : ℂ) + (y : ℂ) * Complex.I)) *
      Complex.exp ((0 : ℂ) * ((-R : ℂ) + (y : ℂ) * Complex.I))
  have hcont : ContinuousOn g (Icc (a R) (b R)) :=
    (diff_integrand_differentiableOn hθ₁ n₁ γ₁ θ₂ n₂ γ₂ 0).continuousOn.comp
      (by fun_prop) fun y hy ↦ ⟨fun j ↦ by simpa using lt_of_le_of_lt (by linarith) (hpos₂ j),
        hsingR y hy⟩
  have hnorm_le : ‖∫ y in (a R)..(b R), g y‖ ≤ ∫ y in Ioc (a R) (b R), ‖g y‖ :=
    (intervalIntegral.norm_integral_le_integral_norm h1).trans_eq
      (intervalIntegral.integral_of_le h1)
  have hae_ne : ∀ᵐ y : ℝ ∂volume, y ≠ 0 := by simp [ae_iff]
  have hae_bd : ∀ᵐ y ∂(volume.restrict (Ioc (a R) (b R))),
      ‖g y‖ ≤ C * (R / 2) ^ (-(3 / 2 : ℝ)) := by
    filter_upwards [ae_restrict_of_ae hae_ne] with y hy0
    dsimp only [g]
    rw [zero_mul, Complex.exp_zero, mul_one]
    refine norm_diff_integrand_le_rpow_neg_three_halves θ₁ n₁ γ₁ θ₂ n₂ γ₂ hdeg hr1
      (by simpa using hy0) (fun i ↦ ?_) (fun j ↦ ?_)
    · have hre_eq : ((θ₁ i : ℂ) + ((-R : ℂ) + (y : ℂ) * Complex.I)).re = θ₁ i - R := by
        simp [sub_eq_add_neg]
      have hre : R / 2 ≤ |((θ₁ i : ℂ) + ((-R : ℂ) + (y : ℂ) * Complex.I)).re| := by
        rw [hre_eq, abs_of_neg (by linarith [hRM i])]
        linarith [hRM i]
      exact hre.trans (Complex.abs_re_le_norm _)
    · have hre_eq : ((θ₂ j : ℂ) + -((-R : ℂ) + (y : ℂ) * Complex.I)).re = θ₂ j + R := by
        simp
      have hre : R / 2 ≤ |((θ₂ j : ℂ) + -((-R : ℂ) + (y : ℂ) * Complex.I)).re| := by
        rw [hre_eq, abs_of_pos (by linarith [hpos₂ j])]
        linarith [hpos₂ j]
      exact hre.trans (Complex.abs_re_le_norm _)
  have hint_norm : IntegrableOn (fun y ↦ ‖g y‖) (Ioc (a R) (b R)) :=
    (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self).norm
  have hint_const : IntegrableOn (fun _ : ℝ ↦ C * (R / 2) ^ (-(3 / 2 : ℝ))) (Ioc (a R) (b R)) :=
    integrableOn_const (by simp)
  have hmono := (hnorm_le.trans (integral_mono_ae hint_norm hint_const hae_bd)).trans_eq (by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le h1])
  calc ‖∫ y in (a R)..(b R), g y‖
      ≤ (b R - a R) * (C * (R / 2) ^ (-(3 / 2 : ℝ))) := hmono
    _ ≤ (2 * R) * (C * (R / 2) ^ (-(3 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = K * R ^ (-(1 / 2 : ℝ)) := by
        rw [div_eq_mul_inv, Real.mul_rpow hR_pos.le (by norm_num),
          show (2 : ℝ)⁻¹ ^ (-(3 / 2 : ℝ)) = (2 : ℝ) ^ (3 / 2 : ℝ) by
            rw [← Real.rpow_neg_one, ← Real.rpow_mul (by norm_num)]; norm_num]
        have hRpow : R * R ^ (-(3 / 2 : ℝ)) = R ^ (-(1 / 2 : ℝ)) := by
          calc R * R ^ (-(3 / 2 : ℝ))
              = R ^ (1 : ℝ) * R ^ (-(3 / 2 : ℝ)) := by rw [Real.rpow_one]
            _ = R ^ (-(1 / 2 : ℝ)) := by rw [← Real.rpow_add hR_pos]; norm_num
        dsimp only [K]
        linear_combination (2 * C * (2 : ℝ) ^ (3 / 2 : ℝ)) * hRpow

private lemma integrableOn_diff_horizontal_Iic_zero {p : ℕ} (hp : 0 < p) {θ₁ : Fin p → ℝ}
    (hθ₁ : StrictMono θ₁) (n₁ : Fin p → ℕ) (γ₁ : Fin p → ℝ) {κ : Type*} [Fintype κ]
    {θ₂ : κ → ℝ} (n₂ : κ → ℕ) (γ₂ : κ → ℝ)
    (hdeg : 2 < (∑ i : Fin p, n₁ i) + ∑ j : κ, n₂ j) {ν σ x_split : ℝ} (hν : 0 < ν)
    (hx_top : ∀ j : κ, x_split < θ₂ j) (hσ : σ = 1 ∨ σ = -1) :
    IntegrableOn
      (fun x : ℝ ↦ branchCutIntegrand θ₁ n₁ γ₁ ((x : ℂ) + ((σ * ν : ℝ) : ℂ) * Complex.I) *
        naiveIntegrand θ₂ n₂ γ₂ (-((x : ℂ) + ((σ * ν : ℝ) : ℂ) * Complex.I)) *
        Complex.exp ((0 : ℂ) * ((x : ℂ) + ((σ * ν : ℝ) : ℂ) * Complex.I)))
      (Iic x_split) := by
  let f : ℂ → ℂ := fun t ↦
    branchCutIntegrand θ₁ n₁ γ₁ t * naiveIntegrand θ₂ n₂ γ₂ (-t) * Complex.exp ((0 : ℂ) * t)
  let M₁ : ℝ := 2 * (Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ θ₁)
  let a : ℝ := min (-M₁) (min (-2) (min x_split (2 * x_split)))
  have haM : a ≤ -M₁ := min_le_left _ _
  have ha2 : a ≤ -2 := (min_le_right _ _).trans (min_le_left _ _)
  have hax : a ≤ x_split := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha2x : a ≤ 2 * x_split :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  rw [(Iic_union_Ioc_eq_Iic hax).symm]
  have him : σ * ν ≠ 0 := by rcases hσ with rfl | rfl <;> linarith
  have hcont : ContinuousOn (fun x : ℝ ↦ f ((x : ℂ) + ((σ * ν : ℝ) : ℂ) * Complex.I))
      (Iic x_split) :=
    (diff_integrand_differentiableOn hθ₁ n₁ γ₁ θ₂ n₂ γ₂ 0).continuousOn.comp
      (by fun_prop) fun x hx ↦
        ⟨fun j ↦ by simpa using (mem_Iic.mp hx).trans_lt (hx_top j),
          notMem_integrandSingularSet_of_im_ne_zero (by simpa using him)⟩
  let C : ℝ := Real.exp (∑ i : Fin p, γ₁ i ^ 2 / 4 + ∑ j : κ, γ₂ j ^ 2 / 4) *
    (2 : ℝ) ^ (3 / 2 : ℝ)
  have hleft : IntegrableOn (fun x : ℝ ↦ f ((x : ℂ) + ((σ * ν : ℝ) : ℂ) * Complex.I)) (Iic a) := by
    have hrpow_int : IntegrableOn (fun x : ℝ ↦ C * (-x) ^ (-(3 / 2 : ℝ))) (Iic a) := by
      have hi := (integrableOn_Ioi_rpow_of_lt (a := -(3 / 2 : ℝ)) (by norm_num)
        (show 0 < -a by linarith)).comp_neg
      have him_set : (-Ioi (-a) : Set ℝ) = Iio a := by ext x; simp
      rw [him_set] at hi
      exact (hi.congr_set_ae Iio_ae_eq_Iic.symm).const_mul C
    refine hrpow_int.mono'
      ((hcont.mono (Iic_subset_Iic.mpr hax) :
        ContinuousOn _ (Iic a)).aestronglyMeasurable measurableSet_Iic) ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    have hx_le : x ≤ a := mem_Iic.mp hx
    have hr1 : 1 ≤ (-x) / 2 := by linarith
    have hx_neg : 0 < -x := by linarith
    have hbd_i : ∀ i : Fin p, (-x) / 2 ≤
        ‖(θ₁ i : ℂ) + ((x : ℂ) + ((σ * ν : ℝ) : ℂ) * Complex.I)‖ := fun i ↦ by
      have hsup := Finset.le_sup' θ₁ (Finset.mem_univ i)
      have hθle : θ₁ i ≤ (-x) / 2 := by dsimp [M₁] at haM; linarith
      have hre_eq : ((θ₁ i : ℂ) + ((x : ℂ) + ((σ * ν : ℝ) : ℂ) * Complex.I)).re =
          θ₁ i + x := by simp
      have hre : (-x) / 2 ≤ |((θ₁ i : ℂ) + ((x : ℂ) + ((σ * ν : ℝ) : ℂ) * Complex.I)).re| := by
        rw [hre_eq, abs_of_neg (by linarith)]
        linarith
      exact hre.trans (Complex.abs_re_le_norm _)
    have hbd_j : ∀ j : κ, (-x) / 2 ≤
        ‖(θ₂ j : ℂ) + -((x : ℂ) + ((σ * ν : ℝ) : ℂ) * Complex.I)‖ := fun j ↦ by
      have hθj : x < θ₂ j := hx_le.trans_lt (hax.trans_lt (hx_top j))
      have hre_eq : ((θ₂ j : ℂ) + -((x : ℂ) + ((σ * ν : ℝ) : ℂ) * Complex.I)).re =
          θ₂ j - x := by simp [sub_eq_add_neg]
      have hre : (-x) / 2 ≤ |((θ₂ j : ℂ) + -((x : ℂ) + ((σ * ν : ℝ) : ℂ) * Complex.I)).re| := by
        rw [hre_eq, abs_of_pos (by linarith)]
        linarith [hx_le, ha2x, hx_top j]
      exact hre.trans (Complex.abs_re_le_norm _)
    dsimp only [f]
    rw [zero_mul, Complex.exp_zero, mul_one]
    refine (norm_diff_integrand_le_rpow_neg_three_halves θ₁ n₁ γ₁ θ₂ n₂ γ₂ hdeg hr1
      (by simpa using him) hbd_i hbd_j).trans_eq ?_
    rw [div_eq_mul_inv, Real.mul_rpow hx_neg.le (by norm_num),
      show (2 : ℝ)⁻¹ ^ (-(3 / 2 : ℝ)) = (2 : ℝ) ^ (3 / 2 : ℝ) by
        rw [← Real.rpow_neg_one, ← Real.rpow_mul (by norm_num)]; norm_num]
    dsimp only [C]
    ring
  have hright : IntegrableOn (fun x : ℝ ↦ f ((x : ℂ) + ((σ * ν : ℝ) : ℂ) * Complex.I))
      (Ioc a x_split) :=
    (hcont.mono Icc_subset_Iic_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  exact hleft.union hright

/-! ### 2. Branch-Cut Contour Reduction (`Theorem:diff`) -/

/-- **Theorem 3 (`Theorem:diff`, even count of odd multiplicities for `θ₁`)**
(`Univariate_integral_reduced.tex:1354-1360, 1778-1781`): for `z ≥ 0`, the Bromwich integral
reduces onto `finiteCutCycleSum θ₁ n₁ δ ν + typeOnePoleCycleSum θ₁ n₁ r` involving only the
singularities from `θ₁`. -/
theorem chiSquaredDiffPDFReal_eq_contour_even {p : ℕ} (hp : 0 < p) {θ₁ : Fin p → ℝ}
    (hθ₁ : StrictMono θ₁) (hpos₁ : ∀ i, 0 < θ₁ i) {n₁ : Fin p → ℕ} (hn₁ : ∀ i, 0 < n₁ i)
    (γ₁ : Fin p → ℝ) {κ : Type*} [Fintype κ] [Nonempty κ] {θ₂ : κ → ℝ}
    (hθ₂ : ∀ j, 0 < θ₂ j) {n₂ : κ → ℕ} (hn₂ : ∀ j, 0 < n₂ j) (γ₂ : κ → ℝ)
    {z : ℝ} (hz : 0 ≤ z) (heven : Even (oddIndices n₁).length)
    {r δ ν : ℝ} (hr0 : 0 < r) (hr : ∀ i j : Fin p, i ≠ j → r < |θ₁ i - θ₁ j|)
    (hrθ : ∀ i : Fin p, r < θ₁ i) (hδ0 : 0 < δ)
    (hδ : ∀ i j : Fin p, i ≠ j → δ < |θ₁ i - θ₁ j|) (hδθ : ∀ i : Fin p, δ < θ₁ i)
    (hν : 0 < ν) :
    (chiSquaredDiffPDFReal θ₁ n₁ γ₁ θ₂ n₂ γ₂ z : ℂ) =
      (((kappa θ₁ n₁ γ₁ * kappa θ₂ n₂ γ₂ : ℝ) : ℂ) / (2 * Real.pi * Complex.I)) *
        TauCeti.Contour.Cycle.integral
          (fun t ↦ branchCutIntegrand θ₁ n₁ γ₁ t * naiveIntegrand θ₂ n₂ γ₂ (-t) *
            Complex.exp ((z : ℂ) * t))
          (finiteCutCycleSum θ₁ n₁ δ ν + typeOnePoleCycleSum θ₁ n₁ r) := by
  let f : ℂ → ℂ := fun t ↦
    branchCutIntegrand θ₁ n₁ γ₁ t * naiveIntegrand θ₂ n₂ γ₂ (-t) * Complex.exp ((z : ℂ) * t)
  let D : TauCeti.Contour.Cycle := finiteCutCycleSum θ₁ n₁ δ ν + typeOnePoleCycleSum θ₁ n₁ r
  let B : ℝ := (Finset.univ.inf' Finset.univ_nonempty θ₂) / 2
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty θ₂
  have hB_pos : 0 < B := by dsimp [B]; rw [hj₀]; exact half_pos (hθ₂ j₀)
  have hB_lt : ∀ j : κ, B < θ₂ j := fun j ↦ by
    have := Finset.inf'_le θ₂ (Finset.mem_univ j)
    dsimp [B]; linarith [hθ₂ j]
  let U : Set ℂ := {t : ℂ | t.re < B}
  have hU_open : IsOpen U := isOpen_lt Complex.continuous_re continuous_const
  have hunb_none : unboundedBranchCutStart θ₁ n₁ = none := by
    rw [unboundedBranchCutStart_def, oddTail_none_of_even_length heven]; rfl
  have hunb_empty : unboundedBranchCutSet θ₁ n₁ = ∅ :=
    even_oddIndices_unboundedBranchCutSet_empty θ₁ heven
  let R₀ : ℝ := (Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ θ₁) + 1
  have hsing_box : ∀ {R : ℝ}, R₀ ≤ R → ∀ w ∈ integrandSingularSet θ₁ n₁,
      w ∈ Ioo (-R) (0 : ℝ) ×ℂ Ioo (-R) R := by
    intro R hR w hw
    have hlt_R : ∀ i : Fin p, θ₁ i < R := fun i ↦ by
      have := Finset.le_sup' θ₁ (Finset.mem_univ i); linarith
    have hR_pos : 0 < R := (hpos₁ ⟨0, hp⟩).trans (hlt_R ⟨0, hp⟩)
    rw [integrandSingularSet_def, branchCutSegments_def, hunb_none] at hw
    rw [Complex.mem_reProdIm]
    rcases hw with (hfin | hmem_empty) | ⟨i, rfl⟩
    · rcases mem_iUnion₂.mp hfin with ⟨ab, hab, x, hx, rfl⟩
      rw [finiteBranchCutPairs_def, List.mem_map] at hab
      rcases hab with ⟨q, _, rfl⟩
      simp only [Complex.ofReal_re, Complex.ofReal_im, mem_Ioo]
      exact ⟨⟨by linarith [hx.1, hlt_R q.2], by linarith [hx.2, hpos₁ q.1]⟩,
        ⟨by linarith, by linarith⟩⟩
    · simp at hmem_empty
    · simp only [Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im, neg_zero,
        mem_Ioo]
      exact ⟨⟨by linarith [hlt_R i], by linarith [hpos₁ i]⟩, ⟨by linarith, by linarith⟩⟩
  have hC_in_of : ∀ {R : ℝ}, R₀ ≤ R → TauCeti.Contour.Cycle.IsIn
      (rectCycle (((-R : ℝ) : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)
        (((0 : ℝ) : ℂ) + (R : ℂ) * Complex.I))
      (U \ integrandSingularSet θ₁ n₁) := fun {R} hR ↦ by
    rw [isIn_rectCycle_iff]
    intro w hw
    have hR0 : -R ≤ 0 := by
      have := Finset.le_sup' θ₁ (Finset.mem_univ ⟨0, hp⟩)
      have := hpos₁ ⟨0, hp⟩
      linarith
    have hbox_re : w.re ≤ 0 := by
      have hmem := mem_rect_coords.mp ((Complex.isClosed_rectangle _ _).frontier_subset hw)
      rw [uIcc_of_le hR0] at hmem
      exact hmem.1.2
    refine ⟨show w.re < B from hbox_re.trans_lt hB_pos, fun hzs ↦ ?_⟩
    have hbox := hsing_box hR w hzs
    rw [Complex.mem_reProdIm, mem_Ioo, mem_Ioo] at hbox
    rw [mem_frontier_rect_coords, uIcc_of_le hR0, uIcc_of_le (by linarith : -R ≤ R)] at hw
    rcases hw with ⟨_, him | him⟩ | ⟨hre | hre, _⟩ <;>
      linarith [hbox.1.1, hbox.1.2, hbox.2.1, hbox.2.2]
  have hD_in : TauCeti.Contour.Cycle.IsIn D (U \ integrandSingularSet θ₁ n₁) :=
    isIn_sum_cycles_re_lt hθ₁ n₁ hr0 hr hrθ hδ0 hδ hδθ hν hB_pos
  have heq_const : ∀ᶠ R : ℝ in atTop,
      TauCeti.Contour.Cycle.integral f
          (rectCycle (((-R : ℝ) : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)
            (((0 : ℝ) : ℂ) + (R : ℂ) * Complex.I)) =
        TauCeti.Contour.Cycle.integral f D := by
    filter_upwards [Ici_mem_atTop R₀] with R (hR : R₀ ≤ R)
    have hR0 : -R ≤ 0 := by
      have := Finset.le_sup' θ₁ (Finset.mem_univ ⟨0, hp⟩)
      have := hpos₁ ⟨0, hp⟩
      linarith
    refine TauCeti.Contour.Cycle.integral_eq_of_windingNumber_eq hU_open
      (isClosed_integrandSingularSet θ₁ n₁)
      ((diff_integrand_differentiableOn hθ₁ n₁ γ₁ θ₂ n₂ γ₂ z).mono
        fun _ (h : _ ∈ U \ integrandSingularSet θ₁ n₁) ↦
          ⟨fun j ↦ lt_trans h.1 (hB_lt j), h.2⟩)
      (hC_in_of hR) hD_in
      (isNullHomologous_rectCycle fun w hw ↦ by
        rw [mem_rect_coords, uIcc_of_le hR0] at hw
        exact hw.1.2.trans_lt hB_pos)
      (isNullHomologous_sum_cycles_of_re_lt n₁ hr0.le (fun i ↦ by linarith [hrθ i, hB_pos])
        hδ0.le (fun i ↦ by linarith [hδθ i, hB_pos]))
      fun w hw ↦ ?_
    have hbox := hsing_box hR w hw
    rw [windingNumber_rectCycle_eq_one (by simpa using hbox),
      windingNumber_sum_cycles_eq_one hθ₁ n₁ hr0 hr hδ0 hδ hν ⟨hw, by simp [hunb_empty]⟩]
  have hlim_rect : Tendsto (fun R : ℝ ↦ TauCeti.Contour.Cycle.integral f
      (rectCycle (((-R : ℝ) : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)
        (((0 : ℝ) : ℂ) + (R : ℂ) * Complex.I)))
      atTop
      (𝓝 (((2 * Real.pi * Complex.I) / ((kappa θ₁ n₁ γ₁ * kappa θ₂ n₂ γ₂ : ℝ) : ℂ)) *
        (chiSquaredDiffPDFReal θ₁ n₁ γ₁ θ₂ n₂ γ₂ z : ℂ))) := by
    have hcomb : Tendsto (fun R : ℝ ↦
        (∫ x in (-R)..0, f ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)) -
          (∫ x in (-R)..0, f ((x : ℂ) + ((R : ℝ) : ℂ) * Complex.I)) +
          Complex.I • (∫ y in (-R)..R, f ((0 : ℂ) + (y : ℂ) * Complex.I)) -
          Complex.I • (∫ y in (-R)..R, f ((-R : ℂ) + (y : ℂ) * Complex.I)))
        atTop
        (𝓝 (((2 * Real.pi * Complex.I) / ((kappa θ₁ n₁ γ₁ * kappa θ₂ n₂ γ₂ : ℝ) : ℂ)) *
          (chiSquaredDiffPDFReal θ₁ n₁ γ₁ θ₂ n₂ γ₂ z : ℂ))) := by
      rcases hz.eq_or_lt with rfl | hz_pos
      · have hdeg := two_lt_sum_of_even_oddIndices hp hn₁ hn₂ heven
        have hbot := tendsto_diff_horiz_edge_zero_at_zero hθ₁ n₁ γ₁ θ₂ n₂ γ₂ hdeg (t₀ := 0)
          (σ := -1) hθ₂ (Or.inr rfl)
        have htop := tendsto_diff_horiz_edge_zero_at_zero hθ₁ n₁ γ₁ θ₂ n₂ γ₂ hdeg (t₀ := 0)
          (σ := 1) hθ₂ (Or.inl rfl)
        have hright := tendsto_diff_right_edge_bromwich_zero hp hθ₁ hpos₁ hn₁ γ₁ hθ₂ hn₂ γ₂ hdeg
          (t₀ := 0) (fun i ↦ by linarith [hpos₁ i]) hθ₂
        have hleft := tendsto_diff_left_edge_zero_at_zero hp hθ₁ n₁ γ₁ hθ₂ n₂ γ₂ hdeg
          (a := fun R ↦ -R) (b := fun R ↦ R)
          (by filter_upwards [Ici_mem_atTop (1 : ℝ)] with R (hR : 1 ≤ R)
              exact ⟨by linarith, le_rfl, le_rfl⟩)
          (by filter_upwards [Ici_mem_atTop R₀] with R (hR : R₀ ≤ R) y _ hw_sing
              have hbox := hsing_box hR _ hw_sing
              rw [Complex.mem_reProdIm, mem_Ioo] at hbox
              have hbx : ((-R : ℂ) + (y : ℂ) * Complex.I).re = -R := by simp
              rw [hbx] at hbox
              linarith [hbox.1.1])
        have hc := ((hbot.sub htop).add hright).sub hleft
        rw [sub_self, zero_add, sub_zero] at hc
        simpa [f] using hc
      · have hbot := tendsto_diff_horiz_edge_zero hp hθ₁ hn₁ γ₁ n₂ γ₂ (t₀ := 0) (σ := -1) hz_pos
          hθ₂ (Or.inr rfl)
        have htop := tendsto_diff_horiz_edge_zero hp hθ₁ hn₁ γ₁ n₂ γ₂ (t₀ := 0) (σ := 1) hz_pos
          hθ₂ (Or.inl rfl)
        have hright := tendsto_diff_right_edge_bromwich hp hθ₁ hpos₁ hn₁ γ₁ hθ₂ hn₂ γ₂ hz_pos
          (t₀ := 0) (fun i ↦ by linarith [hpos₁ i]) hθ₂
        have hleft := tendsto_diff_left_edge_zero hp θ₁ n₁ γ₁ hθ₂ n₂ γ₂ hz_pos
          (a := fun R ↦ -R) (b := fun R ↦ R)
          (by filter_upwards [Ici_mem_atTop (1 : ℝ)] with R (hR : 1 ≤ R)
              exact ⟨by linarith, le_rfl, le_rfl⟩)
        have hc := ((hbot.sub htop).add hright).sub hleft
        rw [sub_self, zero_add, sub_zero] at hc
        simpa [f] using hc
    refine hcomb.congr' ?_
    filter_upwards [Ici_mem_atTop R₀] with R (hR : R₀ ≤ R)
    have hcont : ContinuousOn f (frontier (Complex.Rectangle
        (((-R : ℝ) : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)
        (((0 : ℝ) : ℂ) + (R : ℂ) * Complex.I))) :=
      (diff_integrand_differentiableOn hθ₁ n₁ γ₁ θ₂ n₂ γ₂ z).continuousOn.mono
        fun w hw ↦
          have h := (TauCeti.Contour.Cycle.isIn_iff.mp (hC_in_of hR))
            (by rw [trace_rectCycle]; exact hw)
          ⟨fun j ↦ lt_trans h.1 (hB_lt j), h.2⟩
    rw [integral_rectCycle hcont]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
      zero_add]
    simp only [f, Complex.ofReal_neg, Complex.ofReal_zero, zero_add]
  have hD_eq : TauCeti.Contour.Cycle.integral f D =
      ((2 * Real.pi * Complex.I) / ((kappa θ₁ n₁ γ₁ * kappa θ₂ n₂ γ₂ : ℝ) : ℂ)) *
        (chiSquaredDiffPDFReal θ₁ n₁ γ₁ θ₂ n₂ γ₂ z : ℂ) :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' (EventuallyEq.symm heq_const)) hlim_rect
  have hkap : ((kappa θ₁ n₁ γ₁ * kappa θ₂ n₂ γ₂ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_pos (kappa_pos hpos₁ n₁ γ₁) (kappa_pos hθ₂ n₂ γ₂)).ne'
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  rw [hD_eq]
  field_simp [hkap, hpi]

/-- **Theorem 3 (`Theorem:diff`, odd count of odd multiplicities for `θ₁`, `z ≥ 0` when
`z = 0 → 2 < ∑ n₁ + ∑ n₂`)** (`Univariate_integral_reduced.tex:1354-1360, 1778-1781`):
contour-integral representation over
`finiteCutCycleSum θ₁ n₁ δ ν + typeOnePoleCycleSum θ₁ n₁ r` together with the unbounded
branch-cut jump and bridge segment at `x_split`. -/
theorem chiSquaredDiffPDFReal_eq_contour_odd_of_nonneg {p : ℕ} (hp : 0 < p) {θ₁ : Fin p → ℝ}
    (hθ₁ : StrictMono θ₁) (hpos₁ : ∀ i, 0 < θ₁ i) {n₁ : Fin p → ℕ} (hn₁ : ∀ i, 0 < n₁ i)
    (γ₁ : Fin p → ℝ) {κ : Type*} [Fintype κ] [Nonempty κ] {θ₂ : κ → ℝ}
    (hθ₂ : ∀ j, 0 < θ₂ j) {n₂ : κ → ℕ} (hn₂ : ∀ j, 0 < n₂ j) (γ₂ : κ → ℝ)
    {z : ℝ} (hz : 0 ≤ z) (hdeg : z = 0 → 2 < (∑ i : Fin p, n₁ i) + ∑ j : κ, n₂ j)
    {c x_split : ℝ} (hc : unboundedBranchCutStart θ₁ n₁ = some c)
    (hx_lo : -c < x_split) (hx_hi : ∀ i : Fin p, θ₁ i < c → x_split < -(θ₁ i))
    (hx_top : ∀ j : κ, x_split < θ₂ j)
    {r δ ν : ℝ} (hr0 : 0 < r) (hr : ∀ i j : Fin p, i ≠ j → r < |θ₁ i - θ₁ j|)
    (hrθ : ∀ i : Fin p, r < θ₁ i) (hδ0 : 0 < δ)
    (hδ : ∀ i j : Fin p, i ≠ j → δ < |θ₁ i - θ₁ j|) (hδθ : ∀ i : Fin p, δ < θ₁ i)
    (hν : 0 < ν) :
    let f : ℂ → ℂ := fun t ↦
      branchCutIntegrand θ₁ n₁ γ₁ t * naiveIntegrand θ₂ n₂ γ₂ (-t) * Complex.exp ((z : ℂ) * t)
    (chiSquaredDiffPDFReal θ₁ n₁ γ₁ θ₂ n₂ γ₂ z : ℂ) =
      (((kappa θ₁ n₁ γ₁ * kappa θ₂ n₂ γ₂ : ℝ) : ℂ) / (2 * Real.pi * Complex.I)) *
        (TauCeti.Contour.Cycle.integral f
            (finiteCutCycleSum θ₁ n₁ δ ν + typeOnePoleCycleSum θ₁ n₁ r) -
          (∫ x in Iic x_split, (f ((x : ℂ) + (ν : ℂ) * Complex.I) -
            f ((x : ℂ) - (ν : ℂ) * Complex.I))) +
          Complex.I • ∫ y in (-ν)..ν, f ((x_split : ℂ) + (y : ℂ) * Complex.I)) := by
  intro f
  let t₀ : ℝ := max 0 x_split
  have ht₀₁ : ∀ i : Fin p, -(θ₁ i) < t₀ := fun i ↦ by
    linarith [hpos₁ i, le_max_left (0 : ℝ) x_split]
  have ht₀₂ : ∀ j : κ, t₀ < θ₂ j := fun j ↦ max_lt (hθ₂ j) (hx_top j)
  have hxt : x_split ≤ t₀ := le_max_right 0 x_split
  let θ₂min : ℝ := Finset.univ.inf' Finset.univ_nonempty θ₂
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty θ₂
  have ht₀_lt_min : t₀ < θ₂min := by dsimp [θ₂min]; rw [hj₀]; exact ht₀₂ j₀
  let B : ℝ := (t₀ + θ₂min) / 2
  have htB : t₀ < B := by dsimp [B]; linarith
  have hB_pos : 0 < B := lt_of_le_of_lt (le_max_left 0 x_split) htB
  have hB_lt : ∀ j : κ, B < θ₂ j := fun j ↦ by
    have := Finset.inf'_le θ₂ (Finset.mem_univ j)
    dsimp [B, θ₂min] at *; linarith
  let U : Set ℂ := {t : ℂ | t.re < B}
  have hU_open : IsOpen U := isOpen_lt Complex.continuous_re continuous_const
  let D : TauCeti.Contour.Cycle := finiteCutCycleSum θ₁ n₁ δ ν + typeOnePoleCycleSum θ₁ n₁ r
  let R₁ : ℝ := max (max ν (-x_split)) (max 1 (-t₀))
  have hD_in : TauCeti.Contour.Cycle.IsIn D (U \ integrandSingularSet θ₁ n₁) :=
    isIn_sum_cycles_re_lt hθ₁ n₁ hr0 hr hrθ hδ0 hδ hδθ hν hB_pos
  have heq_const : ∀ᶠ R : ℝ in atTop,
      TauCeti.Contour.Cycle.integral f (threeRectCycle R x_split t₀ ν R) =
        TauCeti.Contour.Cycle.integral f D := by
    filter_upwards [Ici_mem_atTop R₁] with R (hR : R₁ ≤ R)
    have hνR : ν ≤ R := (le_max_left _ _).trans ((le_max_left _ _).trans hR)
    have hRt : -R ≤ t₀ := by
      have := (le_max_right (1 : ℝ) (-t₀)).trans ((le_max_right _ _).trans hR); linarith
    have hthree_U : TauCeti.Contour.Cycle.IsIn (threeRectCycle R x_split t₀ ν R) U := by
      rw [threeRectCycle_def, TauCeti.Contour.Cycle.isIn_iff]
      intro w hw; change w.re < B
      rcases TauCeti.Contour.Cycle.trace_add_subset _ _ hw with h12 | h3
      · rcases TauCeti.Contour.Cycle.trace_add_subset _ _ h12 with h1 | h2
        · rw [trace_rectCycle] at h1
          have hmem := mem_rect_coords.mp ((Complex.isClosed_rectangle _ _).frontier_subset h1)
          rw [uIcc_of_le hRt] at hmem; exact hmem.1.2.trans_lt htB
        · rw [trace_rectCycle] at h2
          have hmem := mem_rect_coords.mp ((Complex.isClosed_rectangle _ _).frontier_subset h2)
          rw [uIcc_of_le hRt] at hmem; exact hmem.1.2.trans_lt htB
      · rw [trace_rectCycle] at h3
        have hmem := mem_rect_coords.mp ((Complex.isClosed_rectangle _ _).frontier_subset h3)
        rw [uIcc_of_le hxt] at hmem; exact hmem.1.2.trans_lt htB
    refine TauCeti.Contour.Cycle.integral_eq_of_windingNumber_eq hU_open
      (isClosed_integrandSingularSet θ₁ n₁)
      ((diff_integrand_differentiableOn hθ₁ n₁ γ₁ θ₂ n₂ γ₂ z).mono
        fun _ (h : _ ∈ U \ integrandSingularSet θ₁ n₁) ↦
          ⟨fun j ↦ lt_trans h.1 (hB_lt j), h.2⟩)
      (TauCeti.Contour.Cycle.isIn_iff.mpr fun _ hw ↦
        ⟨(TauCeti.Contour.Cycle.isIn_iff.mp hthree_U) hw,
          (TauCeti.Contour.Cycle.isIn_iff.mp
            (isIn_threeRectCycle hθ₁ n₁ hc hx_lo hx_hi ht₀₁ hν hνR)) hw⟩)
      hD_in
      (isNullHomologous_threeRectCycle_of_re_lt hRt hxt htB)
      (isNullHomologous_sum_cycles_of_re_lt n₁ hr0.le (fun i ↦ by linarith [hrθ i, hB_pos])
        hδ0.le (fun i ↦ by linarith [hδθ i, hB_pos]))
      fun w hw ↦ ?_
    by_cases hunb : w ∈ unboundedBranchCutSet θ₁ n₁
    · rw [windingNumber_threeRectCycle_eq_zero hc hx_lo hxt hν hνR hunb,
        windingNumber_sum_cycles_eq_zero hθ₁ n₁ hr0 hr hδ0 hδ hunb]
    · rw [windingNumber_threeRectCycle_eq_one hθ₁ hc hx_hi ht₀₁ hν hνR ⟨hw, hunb⟩,
        windingNumber_sum_cycles_eq_one hθ₁ n₁ hr0 hr hδ0 hδ hν ⟨hw, hunb⟩]
  have hint_pos : IntegrableOn (fun x : ℝ ↦ f ((x : ℂ) + (ν : ℂ) * Complex.I)) (Iic x_split) := by
    have hpos_eq : (fun x : ℝ ↦ f ((x : ℂ) + (ν : ℂ) * Complex.I)) =
        fun x : ℝ ↦ branchCutIntegrand θ₁ n₁ γ₁ ((x : ℂ) + ((1 * ν : ℝ) : ℂ) * Complex.I) *
          naiveIntegrand θ₂ n₂ γ₂ (-((x : ℂ) + ((1 * ν : ℝ) : ℂ) * Complex.I)) *
          Complex.exp ((z : ℂ) * ((x : ℂ) + ((1 * ν : ℝ) : ℂ) * Complex.I)) :=
      funext fun x ↦ by simp [f]
    rw [hpos_eq]
    rcases hz.eq_or_lt with rfl | hz_pos
    · exact integrableOn_diff_horizontal_Iic_zero hp hθ₁ n₁ γ₁ n₂ γ₂ (hdeg rfl) hν hx_top
        (Or.inl rfl)
    · exact integrableOn_diff_horizontal_Iic hp hθ₁ n₁ γ₁ n₂ γ₂ hz_pos hν hx_top (Or.inl rfl)
  have hint_neg : IntegrableOn (fun x : ℝ ↦ f ((x : ℂ) - (ν : ℂ) * Complex.I)) (Iic x_split) := by
    have hneg_eq : (fun x : ℝ ↦ f ((x : ℂ) - (ν : ℂ) * Complex.I)) =
        fun x : ℝ ↦ branchCutIntegrand θ₁ n₁ γ₁ ((x : ℂ) + ((-1 * ν : ℝ) : ℂ) * Complex.I) *
          naiveIntegrand θ₂ n₂ γ₂ (-((x : ℂ) + ((-1 * ν : ℝ) : ℂ) * Complex.I)) *
          Complex.exp ((z : ℂ) * ((x : ℂ) + ((-1 * ν : ℝ) : ℂ) * Complex.I)) :=
      funext fun x ↦ by simp [f, sub_eq_add_neg]
    rw [hneg_eq]
    rcases hz.eq_or_lt with rfl | hz_pos
    · exact integrableOn_diff_horizontal_Iic_zero hp hθ₁ n₁ γ₁ n₂ γ₂ (hdeg rfl) hν hx_top
        (Or.inr rfl)
    · exact integrableOn_diff_horizontal_Iic hp hθ₁ n₁ γ₁ n₂ γ₂ hz_pos hν hx_top (Or.inr rfl)
  have hint_diff : IntegrableOn
      (fun x : ℝ ↦ f ((x : ℂ) + (ν : ℂ) * Complex.I) - f ((x : ℂ) - (ν : ℂ) * Complex.I))
      (Iic x_split) :=
    hint_pos.sub hint_neg
  have hlim_jump : Tendsto
      (fun R : ℝ ↦ (∫ x in (-R)..x_split, f ((x : ℂ) + (ν : ℂ) * Complex.I)) -
        ∫ x in (-R)..x_split, f ((x : ℂ) - (ν : ℂ) * Complex.I))
      atTop
      (𝓝 (∫ x in Iic x_split,
        (f ((x : ℂ) + (ν : ℂ) * Complex.I) - f ((x : ℂ) - (ν : ℂ) * Complex.I)))) := by
    have htend := intervalIntegral_tendsto_integral_Iic x_split hint_diff tendsto_neg_atTop_atBot
    refine htend.congr' ?_
    filter_upwards [Ici_mem_atTop (-x_split)] with R (hR : -x_split ≤ R)
    have hRx : -R ≤ x_split := by linarith
    have hi1 := hint_pos.mono_set (Ioc_subset_Iic_self (b := x_split) (a := -R))
    have hi2 := hint_neg.mono_set (Ioc_subset_Iic_self (b := x_split) (a := -R))
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hRx] at hi1 hi2
    exact intervalIntegral.integral_sub hi1 hi2
  have houter : Tendsto (fun R : ℝ ↦
      Complex.I • (∫ y in (-R)..R, f ((t₀ : ℂ) + (y : ℂ) * Complex.I)) +
        (∫ x in (-R)..t₀, f ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)) -
        (∫ x in (-R)..t₀, f ((x : ℂ) + ((R : ℝ) : ℂ) * Complex.I)) -
        Complex.I • (∫ y in ν..R, f ((-R : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I • (∫ y in (-R)..(-ν), f ((-R : ℂ) + (y : ℂ) * Complex.I)))
      atTop
      (𝓝 (((2 * Real.pi * Complex.I) / ((kappa θ₁ n₁ γ₁ * kappa θ₂ n₂ γ₂ : ℝ) : ℂ)) *
        (chiSquaredDiffPDFReal θ₁ n₁ γ₁ θ₂ n₂ γ₂ z : ℂ))) := by
    rcases hz.eq_or_lt with rfl | hz_pos
    · have hdeg0 := hdeg rfl
      have hright := tendsto_diff_right_edge_bromwich_zero hp hθ₁ hpos₁ hn₁ γ₁ hθ₂ hn₂ γ₂ hdeg0
        ht₀₁ ht₀₂
      have hbot := tendsto_diff_horiz_edge_zero_at_zero hθ₁ n₁ γ₁ θ₂ n₂ γ₂ hdeg0 (t₀ := t₀)
        (σ := -1) ht₀₂ (Or.inr rfl)
      have htop := tendsto_diff_horiz_edge_zero_at_zero hθ₁ n₁ γ₁ θ₂ n₂ γ₂ hdeg0 (t₀ := t₀)
        (σ := 1) ht₀₂ (Or.inl rfl)
      have hleft1 := tendsto_diff_left_edge_zero_at_zero hp hθ₁ n₁ γ₁ hθ₂ n₂ γ₂ hdeg0
        (a := fun _ ↦ ν) (b := fun R ↦ R)
        (by filter_upwards [Ici_mem_atTop (max ν 0)] with R hR
            exact ⟨(le_max_left _ _).trans hR, by linarith [(le_max_right _ _).trans hR], le_rfl⟩)
        (by filter_upwards [Ici_mem_atTop ν] with R _ y hy
            exact notMem_integrandSingularSet_of_im_ne_zero (by
              simp only [Complex.add_im, Complex.ofReal_im, Complex.neg_im, Complex.mul_im,
                Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero]
              linarith [hy.1]))
      have hleft2 := tendsto_diff_left_edge_zero_at_zero hp hθ₁ n₁ γ₁ hθ₂ n₂ γ₂ hdeg0
        (a := fun R ↦ -R) (b := fun _ ↦ -ν)
        (by filter_upwards [Ici_mem_atTop (max ν 0)] with R hR
            exact ⟨by linarith [(le_max_left _ _).trans hR], le_rfl,
              by linarith [(le_max_right _ _).trans hR]⟩)
        (by filter_upwards [Ici_mem_atTop ν] with R _ y hy
            exact notMem_integrandSingularSet_of_im_ne_zero (by
              simp only [Complex.add_im, Complex.ofReal_im, Complex.neg_im, Complex.mul_im,
                Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero]
              linarith [hy.2]))
      have hc := ((((hright.add hbot).sub htop).sub hleft1).sub hleft2)
      rw [add_zero, sub_zero, sub_zero, sub_zero] at hc
      simpa [f] using hc
    · have hright := tendsto_diff_right_edge_bromwich hp hθ₁ hpos₁ hn₁ γ₁ hθ₂ hn₂ γ₂ hz_pos
        ht₀₁ ht₀₂
      have hbot := tendsto_diff_horiz_edge_zero hp hθ₁ hn₁ γ₁ n₂ γ₂ (t₀ := t₀) (σ := -1) hz_pos
        ht₀₂ (Or.inr rfl)
      have htop := tendsto_diff_horiz_edge_zero hp hθ₁ hn₁ γ₁ n₂ γ₂ (t₀ := t₀) (σ := 1) hz_pos
        ht₀₂ (Or.inl rfl)
      have hleft1 := tendsto_diff_left_edge_zero hp θ₁ n₁ γ₁ hθ₂ n₂ γ₂ hz_pos (a := fun _ ↦ ν)
        (b := fun R ↦ R)
        (by filter_upwards [Ici_mem_atTop (max ν 0)] with R hR
            exact ⟨(le_max_left _ _).trans hR, by linarith [(le_max_right _ _).trans hR], le_rfl⟩)
      have hleft2 := tendsto_diff_left_edge_zero hp θ₁ n₁ γ₁ hθ₂ n₂ γ₂ hz_pos (a := fun R ↦ -R)
        (b := fun _ ↦ -ν)
        (by filter_upwards [Ici_mem_atTop (max ν 0)] with R hR
            exact ⟨by linarith [(le_max_left _ _).trans hR], le_rfl,
              by linarith [(le_max_right _ _).trans hR]⟩)
      have hc := ((((hright.add hbot).sub htop).sub hleft1).sub hleft2)
      rw [add_zero, sub_zero, sub_zero, sub_zero] at hc
      simpa [f] using hc
  have hmid : Tendsto
      (fun _ : ℝ ↦ Complex.I • ∫ y in (-ν)..ν, f ((x_split : ℂ) + (y : ℂ) * Complex.I))
      atTop
      (𝓝 (Complex.I • ∫ y in (-ν)..ν, f ((x_split : ℂ) + (y : ℂ) * Complex.I))) :=
    tendsto_const_nhds
  have hcomb := (houter.add hlim_jump).sub hmid
  have hlim_three : Tendsto
      (fun R : ℝ ↦ TauCeti.Contour.Cycle.integral f (threeRectCycle R x_split t₀ ν R))
      atTop
      (𝓝 (((2 * Real.pi * Complex.I) / ((kappa θ₁ n₁ γ₁ * kappa θ₂ n₂ γ₂ : ℝ) : ℂ)) *
          (chiSquaredDiffPDFReal θ₁ n₁ γ₁ θ₂ n₂ γ₂ z : ℂ) +
        (∫ x in Iic x_split,
          (f ((x : ℂ) + (ν : ℂ) * Complex.I) - f ((x : ℂ) - (ν : ℂ) * Complex.I))) -
        Complex.I • ∫ y in (-ν)..ν, f ((x_split : ℂ) + (y : ℂ) * Complex.I))) := by
    refine hcomb.congr' ?_
    filter_upwards [Ici_mem_atTop R₁] with R (hR : R₁ ≤ R)
    have hνR : ν ≤ R := (le_max_left _ _).trans ((le_max_left _ _).trans hR)
    have hRx : -R ≤ x_split := by
      have := (le_max_right ν (-x_split)).trans ((le_max_left _ _).trans hR); linarith
    have hRt : -R ≤ t₀ := hRx.trans hxt
    have hmid_in : TauCeti.Contour.Cycle.IsIn
        (rectCycle ((x_split : ℂ) + ((-ν : ℝ) : ℂ) * Complex.I) ((t₀ : ℂ) + (ν : ℂ) * Complex.I))
        ((integrandSingularSet θ₁ n₁)ᶜ) := by
      rw [isIn_rectCycle_iff]
      intro w hw hws
      have him0 : w.im = 0 := by_contra fun h ↦ notMem_integrandSingularSet_of_im_ne_zero h hws
      rw [mem_frontier_rect_coords] at hw
      rcases hw with ⟨_, h2 | h2⟩ | ⟨hre | hre, _⟩
      · linarith
      · linarith
      · by_cases hunb : w ∈ unboundedBranchCutSet θ₁ n₁
        · rw [unboundedBranchCutSet_def, hc, Option.elim_some] at hunb
          rcases hunb with ⟨x, hx, rfl⟩
          simp only [Complex.ofReal_re] at hre
          linarith [mem_Iic.mp hx, hx_lo]
        · have hb := integrandSingularSet_bounded_coords hθ₁ hc hx_hi ht₀₁ ⟨hws, hunb⟩
          linarith [hb.1]
      · by_cases hunb : w ∈ unboundedBranchCutSet θ₁ n₁
        · rw [unboundedBranchCutSet_def, hc, Option.elim_some] at hunb
          rcases hunb with ⟨x, hx, rfl⟩
          simp only [Complex.ofReal_re] at hre
          linarith [mem_Iic.mp hx, hx_lo, hxt]
        · have hb := integrandSingularSet_bounded_coords hθ₁ hc hx_hi ht₀₁ ⟨hws, hunb⟩
          linarith [hb.2.1]
    have hcont : ContinuousOn f
        (frontier (Complex.Rectangle (((-R : ℝ) : ℂ) + (ν : ℂ) * Complex.I)
            ((t₀ : ℂ) + (R : ℂ) * Complex.I)) ∪
          frontier (Complex.Rectangle (((-R : ℝ) : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)
            ((t₀ : ℂ) + ((-ν : ℝ) : ℂ) * Complex.I)) ∪
          frontier (Complex.Rectangle ((x_split : ℂ) + ((-ν : ℝ) : ℂ) * Complex.I)
            ((t₀ : ℂ) + (ν : ℂ) * Complex.I))) := by
      refine (diff_integrand_differentiableOn hθ₁ n₁ γ₁ θ₂ n₂ γ₂ z).continuousOn.mono ?_
      rintro w ((hw | hw) | hw)
      · have hmem := mem_rect_coords.mp ((Complex.isClosed_rectangle _ _).frontier_subset hw)
        rw [uIcc_of_le hRt, uIcc_of_le hνR] at hmem
        exact ⟨fun j ↦ hmem.1.2.trans_lt (ht₀₂ j),
          notMem_integrandSingularSet_of_im_ne_zero (by linarith [hmem.2.1])⟩
      · have hmem := mem_rect_coords.mp ((Complex.isClosed_rectangle _ _).frontier_subset hw)
        rw [uIcc_of_le hRt, uIcc_of_le (by linarith : -R ≤ -ν)] at hmem
        exact ⟨fun j ↦ hmem.1.2.trans_lt (ht₀₂ j),
          notMem_integrandSingularSet_of_im_ne_zero (by linarith [hmem.2.2])⟩
      · have hmem := mem_rect_coords.mp ((Complex.isClosed_rectangle _ _).frontier_subset hw)
        rw [uIcc_of_le hxt] at hmem
        exact ⟨fun j ↦ hmem.1.2.trans_lt (ht₀₂ j), isIn_rectCycle_iff.mp hmid_in hw⟩
    rw [integral_threeRectCycle hcont hRx hxt hν.le hνR]
    simp only [f]
    have heq_bot : (∫ x in (-R)..t₀,
        branchCutIntegrand θ₁ n₁ γ₁ ((x : ℂ) - (R : ℂ) * Complex.I) *
          naiveIntegrand θ₂ n₂ γ₂ (-((x : ℂ) - (R : ℂ) * Complex.I)) *
          Complex.exp ((z : ℂ) * ((x : ℂ) - (R : ℂ) * Complex.I))) =
        ∫ x in (-R)..t₀,
          branchCutIntegrand θ₁ n₁ γ₁ ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I) *
            naiveIntegrand θ₂ n₂ γ₂ (-((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)) *
            Complex.exp ((z : ℂ) * ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)) :=
      intervalIntegral.integral_congr fun x _ ↦ by
        rw [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg]
    have heq_top : (∫ x in (-R)..t₀,
        branchCutIntegrand θ₁ n₁ γ₁ ((x : ℂ) + (R : ℂ) * Complex.I) *
          naiveIntegrand θ₂ n₂ γ₂ (-((x : ℂ) + (R : ℂ) * Complex.I)) *
          Complex.exp ((z : ℂ) * ((x : ℂ) + (R : ℂ) * Complex.I))) =
        ∫ x in (-R)..t₀,
          branchCutIntegrand θ₁ n₁ γ₁ ((x : ℂ) + ((R : ℝ) : ℂ) * Complex.I) *
            naiveIntegrand θ₂ n₂ γ₂ (-((x : ℂ) + ((R : ℝ) : ℂ) * Complex.I)) *
            Complex.exp ((z : ℂ) * ((x : ℂ) + ((R : ℝ) : ℂ) * Complex.I)) := rfl
    rw [heq_bot, heq_top]
    simp only [smul_eq_mul]
    ring
  have hD_eq := tendsto_nhds_unique (tendsto_const_nhds.congr' (EventuallyEq.symm heq_const))
    hlim_three
  have hkap : ((kappa θ₁ n₁ γ₁ * kappa θ₂ n₂ γ₂ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_pos (kappa_pos hpos₁ n₁ γ₁) (kappa_pos hθ₂ n₂ γ₂)).ne'
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hsub : ((2 * Real.pi * Complex.I) / ((kappa θ₁ n₁ γ₁ * kappa θ₂ n₂ γ₂ : ℝ) : ℂ)) *
      (chiSquaredDiffPDFReal θ₁ n₁ γ₁ θ₂ n₂ γ₂ z : ℂ) =
      TauCeti.Contour.Cycle.integral f D -
        (∫ x in Iic x_split,
          (f ((x : ℂ) + (ν : ℂ) * Complex.I) - f ((x : ℂ) - (ν : ℂ) * Complex.I))) +
        Complex.I • ∫ y in (-ν)..ν, f ((x_split : ℂ) + (y : ℂ) * Complex.I) := by
    linear_combination -hD_eq
  dsimp only [D] at hsub
  have hfin := congrArg
    ((((kappa θ₁ n₁ γ₁ * kappa θ₂ n₂ γ₂ : ℝ) : ℂ) / (2 * Real.pi * Complex.I)) * ·) hsub
  rw [← hfin, ← mul_assoc, show
      (((kappa θ₁ n₁ γ₁ * kappa θ₂ n₂ γ₂ : ℝ) : ℂ) / (2 * Real.pi * Complex.I)) *
        ((2 * Real.pi * Complex.I) / ((kappa θ₁ n₁ γ₁ * kappa θ₂ n₂ γ₂ : ℝ) : ℂ)) = 1 by
      field_simp [hkap, hpi], one_mul]

/-- **Theorem 3 (`Theorem:diff`, odd count of odd multiplicities for `θ₁`, `z > 0`)**
(`Univariate_integral_reduced.tex:1354-1360, 1778-1781`): contour-integral representation over
`finiteCutCycleSum θ₁ n₁ δ ν + typeOnePoleCycleSum θ₁ n₁ r` together with the unbounded
branch-cut jump and bridge segment at `x_split`, whenever
`unboundedBranchCutStart θ₁ n₁ = some c` and `x_split < θ₂ j` for all `j`. -/
theorem chiSquaredDiffPDFReal_eq_contour_odd {p : ℕ} (hp : 0 < p) {θ₁ : Fin p → ℝ}
    (hθ₁ : StrictMono θ₁) (hpos₁ : ∀ i, 0 < θ₁ i) {n₁ : Fin p → ℕ} (hn₁ : ∀ i, 0 < n₁ i)
    (γ₁ : Fin p → ℝ) {κ : Type*} [Fintype κ] [Nonempty κ] {θ₂ : κ → ℝ}
    (hθ₂ : ∀ j, 0 < θ₂ j) {n₂ : κ → ℕ} (hn₂ : ∀ j, 0 < n₂ j) (γ₂ : κ → ℝ)
    {z : ℝ} (hz : 0 < z) {c x_split : ℝ} (hc : unboundedBranchCutStart θ₁ n₁ = some c)
    (hx_lo : -c < x_split) (hx_hi : ∀ i : Fin p, θ₁ i < c → x_split < -(θ₁ i))
    (hx_top : ∀ j : κ, x_split < θ₂ j)
    {r δ ν : ℝ} (hr0 : 0 < r) (hr : ∀ i j : Fin p, i ≠ j → r < |θ₁ i - θ₁ j|)
    (hrθ : ∀ i : Fin p, r < θ₁ i) (hδ0 : 0 < δ)
    (hδ : ∀ i j : Fin p, i ≠ j → δ < |θ₁ i - θ₁ j|) (hδθ : ∀ i : Fin p, δ < θ₁ i)
    (hν : 0 < ν) :
    let f : ℂ → ℂ := fun t ↦
      branchCutIntegrand θ₁ n₁ γ₁ t * naiveIntegrand θ₂ n₂ γ₂ (-t) * Complex.exp ((z : ℂ) * t)
    (chiSquaredDiffPDFReal θ₁ n₁ γ₁ θ₂ n₂ γ₂ z : ℂ) =
      (((kappa θ₁ n₁ γ₁ * kappa θ₂ n₂ γ₂ : ℝ) : ℂ) / (2 * Real.pi * Complex.I)) *
        (TauCeti.Contour.Cycle.integral f
            (finiteCutCycleSum θ₁ n₁ δ ν + typeOnePoleCycleSum θ₁ n₁ r) -
          (∫ x in Iic x_split, (f ((x : ℂ) + (ν : ℂ) * Complex.I) -
            f ((x : ℂ) - (ν : ℂ) * Complex.I))) +
          Complex.I • ∫ y in (-ν)..ν, f ((x_split : ℂ) + (y : ℂ) * Complex.I)) :=
  chiSquaredDiffPDFReal_eq_contour_odd_of_nonneg hp hθ₁ hpos₁ hn₁ γ₁ hθ₂ hn₂ γ₂ hz.le
    (fun h ↦ absurd h hz.ne') hc hx_lo hx_hi hx_top hr0 hr hrθ hδ0 hδ hδθ hν

/-- **Theorem 3 (`Theorem:diff`, odd count of odd multiplicities for `θ₁`, `z = 0` with
`2 < ∑ n₁ + ∑ n₂`)** (`Univariate_integral_reduced.tex:1354-1360, 1778-1781`). -/
theorem chiSquaredDiffPDFReal_eq_contour_odd_zero {p : ℕ} (hp : 0 < p) {θ₁ : Fin p → ℝ}
    (hθ₁ : StrictMono θ₁) (hpos₁ : ∀ i, 0 < θ₁ i) {n₁ : Fin p → ℕ} (hn₁ : ∀ i, 0 < n₁ i)
    (γ₁ : Fin p → ℝ) {κ : Type*} [Fintype κ] [Nonempty κ] {θ₂ : κ → ℝ}
    (hθ₂ : ∀ j, 0 < θ₂ j) {n₂ : κ → ℕ} (hn₂ : ∀ j, 0 < n₂ j) (γ₂ : κ → ℝ)
    (hdeg : 2 < (∑ i : Fin p, n₁ i) + ∑ j : κ, n₂ j)
    {c x_split : ℝ} (hc : unboundedBranchCutStart θ₁ n₁ = some c)
    (hx_lo : -c < x_split) (hx_hi : ∀ i : Fin p, θ₁ i < c → x_split < -(θ₁ i))
    (hx_top : ∀ j : κ, x_split < θ₂ j)
    {r δ ν : ℝ} (hr0 : 0 < r) (hr : ∀ i j : Fin p, i ≠ j → r < |θ₁ i - θ₁ j|)
    (hrθ : ∀ i : Fin p, r < θ₁ i) (hδ0 : 0 < δ)
    (hδ : ∀ i j : Fin p, i ≠ j → δ < |θ₁ i - θ₁ j|) (hδθ : ∀ i : Fin p, δ < θ₁ i)
    (hν : 0 < ν) :
    let f₀ : ℂ → ℂ := fun t ↦ branchCutIntegrand θ₁ n₁ γ₁ t * naiveIntegrand θ₂ n₂ γ₂ (-t)
    (chiSquaredDiffPDFReal θ₁ n₁ γ₁ θ₂ n₂ γ₂ 0 : ℂ) =
      (((kappa θ₁ n₁ γ₁ * kappa θ₂ n₂ γ₂ : ℝ) : ℂ) / (2 * Real.pi * Complex.I)) *
        (TauCeti.Contour.Cycle.integral f₀
            (finiteCutCycleSum θ₁ n₁ δ ν + typeOnePoleCycleSum θ₁ n₁ r) -
          (∫ x in Iic x_split, (f₀ ((x : ℂ) + (ν : ℂ) * Complex.I) -
            f₀ ((x : ℂ) - (ν : ℂ) * Complex.I))) +
          Complex.I • ∫ y in (-ν)..ν, f₀ ((x_split : ℂ) + (y : ℂ) * Complex.I)) := by
  simpa [Complex.exp_zero] using chiSquaredDiffPDFReal_eq_contour_odd_of_nonneg hp hθ₁ hpos₁ hn₁
    γ₁ hθ₂ hn₂ γ₂ le_rfl (fun _ ↦ hdeg) hc hx_lo hx_hi hx_top hr0 hr hrθ hδ0 hδ hδθ hν

/-- Existence of valid contour radii `r, δ` (and, when `(oddIndices n₁).length` is odd, a valid
bridge abscissa `x_split < 0 < θ₂ j`) for `chiSquaredDiffPDFReal_eq_contour_even` and
`chiSquaredDiffPDFReal_eq_contour_odd`. -/
theorem exists_diff_contour_params {p : ℕ} {θ₁ : Fin p → ℝ} (hθ₁ : StrictMono θ₁)
    (hpos₁ : ∀ i : Fin p, 0 < θ₁ i) (n₁ : Fin p → ℕ)
    {κ : Type*} (θ₂ : κ → ℝ) (hθ₂ : ∀ j : κ, 0 < θ₂ j) :
    (∃ r δ : ℝ, 0 < r ∧ 0 < δ ∧ (∀ i j : Fin p, i ≠ j → r < |θ₁ i - θ₁ j|) ∧
      (∀ i j : Fin p, i ≠ j → 2 * δ < |θ₁ i - θ₁ j|) ∧
      (∀ i : Fin p, r < θ₁ i) ∧ (∀ i : Fin p, δ < θ₁ i)) ∧
    (Odd (oddIndices n₁).length →
      ∃ c x_split : ℝ, unboundedBranchCutStart θ₁ n₁ = some c ∧ -c < x_split ∧
        (∀ i : Fin p, θ₁ i < c → x_split < -(θ₁ i)) ∧ x_split < 0 ∧
        (∀ j : κ, x_split < θ₂ j)) := by
  refine ⟨exists_pole_cut_radii hθ₁ hpos₁, fun hodd ↦ ?_⟩
  have hne : oddTail (oddIndices n₁) ≠ none := fun h ↦
    Nat.not_odd_iff_even.mpr (even_length_of_oddTail_none h) hodd
  cases hk : oddTail (oddIndices n₁) with
  | none => exact absurd hk hne
  | some k =>
    let c : ℝ := θ₁ k
    have hc_pos : 0 < c := hpos₁ k
    let S : Finset ℝ :=
      insert 0 ((Finset.univ.filter fun i : Fin p ↦ θ₁ i < c).image fun i ↦ -(θ₁ i))
    let upper : ℝ := S.inf' (Finset.insert_nonempty _ _) (fun x ↦ x)
    have hupper_lt : -c < upper := (Finset.lt_inf'_iff _).mpr fun y hy ↦ by
      simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and] at hy
      rcases hy with rfl | ⟨i, hi, rfl⟩ <;> [linarith; linarith]
    have hupper_le0 : upper ≤ 0 := Finset.inf'_le (fun x : ℝ ↦ x) (by simp [S])
    have hupper_le : ∀ i : Fin p, θ₁ i < c → upper ≤ -(θ₁ i) := fun i hi ↦
      Finset.inf'_le (fun x : ℝ ↦ x) (by
        simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact Or.inr ⟨i, hi, rfl⟩)
    let x_split : ℝ := (-c + upper) / 2
    refine ⟨c, x_split, by rw [unboundedBranchCutStart_def, hk]; rfl, by dsimp [x_split]; linarith,
      fun i hi ↦ by dsimp [x_split]; linarith [hupper_le i hi],
      by dsimp [x_split]; linarith, fun j ↦ by
        have : x_split < 0 := by dsimp [x_split]; linarith
        exact this.trans (hθ₂ j)⟩

end DiffContourIntegration

end Papers.arxiv_2305_07434
