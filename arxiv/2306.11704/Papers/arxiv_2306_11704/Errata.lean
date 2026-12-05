module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos García-Meixide, Marcos Matabuena,
   "Causal survival embeddings: non-parametric counterfactual inference under censoring",
   arXiv:2306.11704, https://arxiv.org/abs/2306.11704, DOI:
   https://doi.org/10.1177/09622802241311455. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_11704.Embeddings
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Support

/-!
# Counterexamples for Source Discrepancies 1--5 in `arXiv:2306.11704v1`

This module formalizes constructive counterexamples on canonical Mathlib, TauCeti,
and `Papers.arxiv_2306_11704` carriers for the first five mathematical discrepancies
identified in `Chapter1.tex` of *Causal survival embeddings: non-parametric counterfactual
inference under censoring* (`arXiv:2306.11704v1`) under standard Lean axioms (see
`Papers/arxiv_2306_11704/AsymptoticsErrata.lean` for Errata 6--7):

1. **Erratum 1 (`Chapter1.tex` line 262, Lemma 1 Part 2):** Equality of covariate topological
   supports `Measure.support` and survival-function open supports `{x | 0 < S(x) < 1}` plus
   conditional exogeneity `T̃⁰ ⟂ᵢ[X; P] Z` does not imply cross-arm counterfactual identification
   `S_{T⟨0|1⟩} = S_{T̃⁰|Z=1}` without absolute continuity `P_{X¹} ≪ P_{X⁰}`.
2. **Erratum 2 (`Chapter1.tex` lines 361--368, Theorem 2):** Schoenberg's radial kernel
   equivalence fails without infinite-dimensionality (witnessed on `ℝ` by the nonnegative tent
   kernel `κ(r) = max (1 - r) 0`) and fails without right-continuity at `0` (witnessed on `ℓ²(ℕ)`
   by the Kronecker delta kernel `κ(0) = 1`, `κ(r) = 0` for `r > 0`).
3. **Erratum 3 (`Chapter1.tex` lines 388--392, `H`-kernel definition):** Vectorwise positivity
   `∀ h, 0 ≤ ∑_{i, j} c_i c_j ⟪Γ(x_j, x_i) h, h⟫` on `Fin 2` and `EuclideanSpace ℝ (Fin 2)` does
   not imply joint operator-valued positive semidefiniteness `Matrix.PosSemidef Γ` or existence of
   an `H`-valued RKHS with reproducing kernel `Γ` (Choi transpose block counterexample).
4. **Erratum 4 (`Chapter1.tex` lines 426 and 542):** Under `Δ = 1(T ≤ C)` and `C ⟂ T | Z = 0`,
   `P(Δ = true | T = t, Z = 0) = P(C ≥ t | Z = 0)` disagrees with `P(C > t | Z = 0)` at atoms
   (`T = C = 1`), and `P(C > t | Z = 0)` disagrees with the marginal `P(C > t)` when censoring
   depends on treatment assignment `Z`.
5. **Erratum 5 (`Chapter1.tex` line 523):** The RKHS sup-norm bound omits the square root on
   `sup_{x} |k(x, x)|`, violated by the constant kernel `k(x, y) = 1/4` on `ℝ` with `‖f‖ = 1`
   and `|f 0| = 1/2 > 1/4`.

## Main declarations

- `Papers.arxiv_2306_11704.erratum1_support_eq_without_ac_counterexample`
- `Papers.arxiv_2306_11704.erratum2a_finite_dim_tent_counterexample`
- `Papers.arxiv_2306_11704.erratum2b_discontinuous_kronecker_counterexample`
- `Papers.arxiv_2306_11704.erratum3_choi_vectorwise_pos_not_posSemidef`
- `Papers.arxiv_2306_11704.erratum4_censoring_strict_tail_and_marginal_counterexamples`
- `Papers.arxiv_2306_11704.erratum5_rkhs_sup_norm_missing_sqrt`

## Source correspondence

- `Chapter1.tex` line 262: `erratum1_support_eq_without_ac_counterexample`
- `Chapter1.tex` lines 361--368: `erratum2a_finite_dim_tent_counterexample`,
  `erratum2b_discontinuous_kronecker_counterexample`
- `Chapter1.tex` lines 388--392: `erratum3_choi_vectorwise_pos_not_posSemidef`
- `Chapter1.tex` lines 426 and 542: `erratum4_censoring_strict_tail_and_marginal_counterexamples`
- `Chapter1.tex` line 523: `erratum5_rkhs_sup_norm_missing_sqrt`

## Formalization Notes

All five discrepancies above are witnessed in this module, with Errata 6--7 in
`Papers/arxiv_2306_11704/AsymptoticsErrata.lean`; see `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2306_11704

public section

open MeasureTheory ProbabilityTheory Filter Matrix ContinuousLinearMap
open scoped ENNReal NNReal Topology InnerProductSpace ProbabilityTheory ComplexOrder

/-! ### Erratum 1: Support Equality Without Absolute Continuity (`Chapter1.tex` L262) -/

section Erratum1

private noncomputable def err1Map (r : ℝ) : ℝ :=
  if r = 1 / 2 then 0 else r

private lemma measurable_err1Map : Measurable err1Map :=
  Measurable.ite (measurable_id (measurableSet_singleton (1 / 2))) measurable_const measurable_id

private noncomputable def err1LebIcc : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

private lemma isProbabilityMeasure_err1LebIcc : IsProbabilityMeasure err1LebIcc := by
  refine ⟨?_⟩
  rw [err1LebIcc, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
  norm_num

private noncomputable def err1MuFalse : Measure ℝ :=
  err1LebIcc.map err1Map

private noncomputable def err1MuTrue : Measure ℝ :=
  (2 : ℝ≥0∞)⁻¹ • err1LebIcc + (2 : ℝ≥0∞)⁻¹ • Measure.dirac (1 / 2)

private lemma err1MuFalse_eq_err1LebIcc : err1MuFalse = err1LebIcc := by
  have hae : err1Map =ᵐ[err1LebIcc] id := by
    rw [Filter.EventuallyEq, ae_iff]
    have hsub : {r : ℝ | ¬err1Map r = r} ⊆ {1 / 2} := by
      intro r hr
      dsimp [err1Map] at hr
      split_ifs at hr with h
      · exact h
      · exact (hr rfl).elim
    refine measure_mono_null hsub ?_
    rw [err1LebIcc, Measure.restrict_apply (measurableSet_singleton _)]
    exact measure_mono_null Set.inter_subset_left Real.volume_singleton
  exact Measure.map_congr hae |>.trans Measure.map_id

private lemma support_err1LebIcc : err1LebIcc.support = Set.Icc (0 : ℝ) 1 := by
  refine Set.Subset.antisymm ?_ ?_
  · rw [err1LebIcc]
    exact Measure.support_restrict_subset.trans
      (Set.inter_subset_left.trans isClosed_Icc.closure_eq.subset)
  · intro x hx
    rw [Measure.mem_support_iff_forall]
    intro U hU
    rcases Metric.mem_nhds_iff.mp hU with ⟨δ, hδ, hsub⟩
    have hpos : 0 < err1LebIcc (Metric.ball x δ) := by
      rw [err1LebIcc, Measure.restrict_apply measurableSet_ball]
      have hx0 : 0 ≤ x := hx.1
      have hx1 : x ≤ 1 := hx.2
      let a := max 0 (x - δ / 2)
      let b := min 1 (x + δ / 2)
      have hab : a < b := by
        dsimp [a, b]
        rw [lt_min_iff, max_lt_iff, max_lt_iff]
        exact ⟨⟨zero_lt_one, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      have hinc : Set.Ioo a b ⊆ Metric.ball x δ ∩ Set.Icc (0 : ℝ) 1 := by
        intro y hy
        refine ⟨?_, ?_, ?_⟩
        · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          have h1 : x - δ / 2 < y := lt_of_le_of_lt (le_max_right _ _) hy.1
          have h2 : y < x + δ / 2 := lt_of_lt_of_le hy.2 (min_le_right _ _)
          constructor <;> linarith
        · exact (le_max_left 0 (x - δ / 2)).trans hy.1.le
        · exact hy.2.le.trans (min_le_left 1 (x + δ / 2))
      have hvol : 0 < volume (Set.Ioo a b) := by
        rw [Real.volume_Ioo]
        exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
      exact lt_of_lt_of_le hvol (measure_mono hinc)
    exact lt_of_lt_of_le hpos (measure_mono hsub)

private lemma support_err1MuTrue : err1MuTrue.support = Set.Icc (0 : ℝ) 1 := by
  rw [err1MuTrue, Measure.support_add]
  have h1 : ((2 : ℝ≥0∞)⁻¹ • err1LebIcc).support = Set.Icc (0 : ℝ) 1 := by
    ext x
    simp only [Measure.mem_support_iff_forall, smul_apply, smul_eq_mul]
    have hinv : (0 : ℝ≥0∞) < (2 : ℝ≥0∞)⁻¹ := ENNReal.inv_pos.mpr (by norm_num)
    simp_rw [ENNReal.mul_pos_iff]
    constructor
    · intro h
      have h' : ∀ U ∈ 𝓝 x, 0 < err1LebIcc U := fun U hU ↦ (h U hU).2
      rw [← Measure.mem_support_iff_forall, support_err1LebIcc] at h'
      exact h'
    · intro hx U hU
      refine ⟨hinv, ?_⟩
      rw [← support_err1LebIcc, Measure.mem_support_iff_forall] at hx
      exact hx U hU
  have h2 : ((2 : ℝ≥0∞)⁻¹ • Measure.dirac (1 / 2 : ℝ)).support ⊆ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    rw [Measure.mem_support_iff_forall] at hx
    by_contra hnot
    have hopen : IsOpen (Set.Icc (0 : ℝ) 1)ᶜ := isClosed_Icc.isOpen_compl
    have hmem : (Set.Icc (0 : ℝ) 1)ᶜ ∈ 𝓝 x := hopen.mem_nhds hnot
    have hpos := hx _ hmem
    have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hopen.measurableSet,
      Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hhalf), mul_zero] at hpos
    exact lt_irrefl 0 hpos
  rw [h1, Set.union_eq_left.mpr h2]

private lemma err1LebIcc_real_Iic (t : ℝ) :
    err1LebIcc.real (Set.Iic t) = max 0 (min 1 t) := by
  rw [Measure.real, err1LebIcc, Measure.restrict_apply measurableSet_Iic]
  have hinter : Set.Iic t ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 (min 1 t) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, le_min_iff]
    tauto
  rw [hinter, Real.volume_Icc, sub_zero]
  by_cases h : 0 ≤ min 1 t
  · rw [ENNReal.toReal_ofReal h, max_eq_right h]
  · push Not at h
    rw [ENNReal.ofReal_of_nonpos h.le, ENNReal.toReal_zero, max_eq_left h.le]

private lemma survivalFun_err1LebIcc_lt_one_pos_iff (t : ℝ) :
    (0 < ProbabilityTheory.survivalFun err1LebIcc t ∧
      ProbabilityTheory.survivalFun err1LebIcc t < 1) ↔ t ∈ Set.Ioo (0 : ℝ) 1 := by
  have := isProbabilityMeasure_err1LebIcc
  rw [ProbabilityTheory.survivalFun_def, ProbabilityTheory.cdf_eq_real, err1LebIcc_real_Iic]
  constructor
  · rintro ⟨h0, h1⟩
    by_cases ht0 : t ≤ 0
    · have : min 1 t ≤ 0 := min_le_of_right_le ht0
      rw [max_eq_left this] at h1
      linarith
    · push Not at ht0
      by_cases ht1 : 1 ≤ t
      · have : min 1 t = 1 := min_eq_left ht1
        rw [this, max_eq_right zero_le_one] at h0
        linarith
      · push Not at ht1
        exact ⟨ht0, ht1⟩
  · rintro ⟨ht0, ht1⟩
    rw [min_eq_right ht1.le, max_eq_right ht0.le]
    constructor <;> linarith

private lemma err1MuTrue_real_Iic (t : ℝ) :
    err1MuTrue.real (Set.Iic t) =
      (1 / 2 : ℝ) * max 0 (min 1 t) + (1 / 2 : ℝ) * (if 1 / 2 ≤ t then 1 else 0) := by
  have := isProbabilityMeasure_err1LebIcc
  have h1 : (2 : ℝ≥0∞)⁻¹ * err1LebIcc (Set.Iic t) ≠ ∞ :=
    ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _)
  have h2 : (2 : ℝ≥0∞)⁻¹ * Measure.dirac (1 / 2 : ℝ) (Set.Iic t) ≠ ∞ :=
    ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _)
  rw [Measure.real, err1MuTrue, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_add h1 h2, ENNReal.toReal_mul, ENNReal.toReal_mul,
    show ((2 : ℝ≥0∞)⁻¹).toReal = 1 / 2 by norm_num,
    show (err1LebIcc (Set.Iic t)).toReal = err1LebIcc.real (Set.Iic t) from rfl,
    err1LebIcc_real_Iic, Measure.dirac_apply' _ measurableSet_Iic]
  by_cases ht : (1 / 2 : ℝ) ≤ t
  · have hmem : (1 / 2 : ℝ) ∈ Set.Iic t := ht
    rw [Set.indicator_of_mem hmem, ite_eq_left ht, Pi.one_apply, ENNReal.toReal_one]
  · have hnot : (1 / 2 : ℝ) ∉ Set.Iic t := ht
    rw [Set.indicator_of_notMem hnot, ite_eq_right ht, ENNReal.toReal_zero]

private lemma survivalFun_err1MuTrue_lt_one_pos_iff (t : ℝ) :
    (0 < ProbabilityTheory.survivalFun err1MuTrue t ∧
      ProbabilityTheory.survivalFun err1MuTrue t < 1) ↔ t ∈ Set.Ioo (0 : ℝ) 1 := by
  have := isProbabilityMeasure_err1LebIcc
  have htot : IsProbabilityMeasure err1MuTrue := by
    refine ⟨?_⟩
    simp [err1MuTrue, isProbabilityMeasure_err1LebIcc.measure_univ, ENNReal.inv_two_add_inv_two]
  rw [ProbabilityTheory.survivalFun_def, ProbabilityTheory.cdf_eq_real, err1MuTrue_real_Iic]
  by_cases ht0 : t ≤ 0
  · have hmin : min 1 t ≤ 0 := min_le_of_right_le ht0
    have hhalf : ¬(1 / 2 : ℝ) ≤ t := by linarith
    rw [max_eq_left hmin, ite_eq_right hhalf]
    simp [ht0]
  · push Not at ht0
    by_cases ht1 : 1 ≤ t
    · have hmin : min 1 t = 1 := min_eq_left ht1
      have hhalf : (1 / 2 : ℝ) ≤ t := by linarith
      rw [hmin, max_eq_right zero_le_one, ite_eq_left hhalf]
      constructor
      · intro h; linarith
      · intro h; linarith [h.2]
    · push Not at ht1
      rw [min_eq_right ht1.le, max_eq_right ht0.le]
      constructor
      · intro _; exact ⟨ht0, ht1⟩
      · intro _
        split_ifs <;> constructor <;> linarith

/-- **Erratum 1 (`Chapter1.tex` line 262, Lemma 1 Part 2):**
Equal topological supports `Measure.support` and open survival-function supports
`{x | 0 < S(x) < 1}` of covariate marginals, together with conditional exogeneity
`T̃⁰ ⟂ᵢ[X; P] Z`, do NOT imply cross-arm counterfactual identification `S_{T⟨0|1⟩} = S_{T̃⁰|Z=1}`
without absolute continuity `P_{X¹} ≪ P_{X⁰}`. -/
theorem erratum1_support_eq_without_ac_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (Z : Ω → Bool) (X : Ω → ℝ) (Tpot : Bool → Ω → ℝ)
      (_hZ : Measurable Z) (hX : Measurable X),
      (∀ b, Measurable (Tpot b)) ∧ (∀ b ω, 0 < Tpot b ω) ∧
      P {ω | Z ω = false} ≠ 0 ∧ P {ω | Z ω = true} ≠ 0 ∧
      (Tpot false ⟂ᵢ[X, hX; P] Z) ∧
      ((armMeasure P Z false).map X).support = ((armMeasure P Z true).map X).support ∧
      {x : ℝ | 0 < ProbabilityTheory.survivalFun ((armMeasure P Z false).map X) x ∧
        ProbabilityTheory.survivalFun ((armMeasure P Z false).map X) x < 1} =
        {x : ℝ | 0 < ProbabilityTheory.survivalFun ((armMeasure P Z true).map X) x ∧
          ProbabilityTheory.survivalFun ((armMeasure P Z true).map X) x < 1} ∧
      ¬ ((armMeasure P Z true).map X ≪ (armMeasure P Z false).map X) ∧
      ProbabilityTheory.survivalFun
          (counterfactualMeasure P Z (realizedTime Z Tpot) X false true) 1 ≠
        ProbabilityTheory.survivalFun ((armMeasure P Z true).map (Tpot false)) 1 := by
  let P0 : Measure ℝ := err1LebIcc
  let P1 : Measure ℝ := err1MuTrue
  have hP0 : IsProbabilityMeasure P0 := isProbabilityMeasure_err1LebIcc
  have hP1 : IsProbabilityMeasure P1 := ⟨by
    simp [P1, err1MuTrue, isProbabilityMeasure_err1LebIcc.measure_univ,
      ENNReal.inv_two_add_inv_two]⟩
  let P : Measure (Bool × ℝ) :=
    (2 : ℝ≥0∞)⁻¹ • ((Measure.dirac false).prod P0) +
      (2 : ℝ≥0∞)⁻¹ • ((Measure.dirac true).prod P1)
  have hP : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    have h0 : ((Measure.dirac false).prod P0) Set.univ = 1 := by
      rw [← Set.univ_prod_univ, Measure.prod_prod]; simp
    have h1 : ((Measure.dirac true).prod P1) Set.univ = 1 := by
      rw [← Set.univ_prod_univ, Measure.prod_prod]; simp
    simp [P, h0, h1, ENNReal.inv_two_add_inv_two]
  let Z : Bool × ℝ → Bool := Prod.fst
  let X : Bool × ℝ → ℝ := fun p ↦ if p.1 then p.2 else err1Map p.2
  have hZ : Measurable Z := measurable_fst
  have hX : Measurable X :=
    Measurable.ite (measurable_fst (measurableSet_singleton true)) measurable_snd
      (measurable_err1Map.comp measurable_snd)
  have hZ_mass : ∀ b : Bool, P {ω | Z ω = b} = (2 : ℝ≥0∞)⁻¹ := fun b ↦ by
    have hset : {ω : Bool × ℝ | Z ω = b} = {b} ×ˢ Set.univ := by ext ⟨a, r⟩; simp [Z]
    rw [hset]
    cases b
    · have h1 : ((Measure.dirac true).prod P1) ({false} ×ˢ Set.univ) = 0 := by
        rw [Measure.prod_prod]; simp
      have h0 : ((Measure.dirac false).prod P0) ({false} ×ˢ Set.univ) = 1 := by
        rw [Measure.prod_prod]; simp
      simp [P, h0, h1]
    · have h0 : ((Measure.dirac false).prod P0) ({true} ×ˢ Set.univ) = 0 := by
        rw [Measure.prod_prod]; simp
      have h1 : ((Measure.dirac true).prod P1) ({true} ×ˢ Set.univ) = 1 := by
        rw [Measure.prod_prod]; simp
      simp [P, h0, h1]
  have hZ_ne0 : ∀ b : Bool, P {ω | Z ω = b} ≠ 0 := fun b ↦ by
    rw [hZ_mass b]; norm_num
  have harm_false : armMeasure P Z false = (Measure.dirac false).prod P0 := by
    ext s hs
    have hz_meas : MeasurableSet {ω : Bool × ℝ | Z ω = false} :=
      hZ (measurableSet_singleton false)
    have hz : {ω : Bool × ℝ | Z ω = false} = {false} ×ˢ Set.univ := by
      ext ⟨a, r⟩; simp [Z]
    rw [armMeasure_def, cond_apply hz_meas, hZ_mass false, hz]
    have hP1 : ((Measure.dirac true).prod P1) (({false} ×ˢ Set.univ) ∩ s) = 0 := by
      refine measure_mono_null Set.inter_subset_left ?_
      rw [Measure.prod_prod]; simp
    have hP0 : ((Measure.dirac false).prod P0) (({false} ×ˢ Set.univ) ∩ s) =
        ((Measure.dirac false).prod P0) s := by
      have hsub : s \ ({false} ×ˢ Set.univ) ⊆ ({true} : Set Bool) ×ˢ Set.univ := by
        rintro ⟨a, r⟩ ⟨_, ha⟩
        cases a
        · exact (ha (by simp)).elim
        · simp
      have hnull : ((Measure.dirac false).prod P0) (s \ ({false} ×ˢ Set.univ)) = 0 := by
        refine measure_mono_null hsub ?_
        rw [Measure.prod_prod]; simp
      have hsum := measure_inter_add_sdiff s (μ := (Measure.dirac false).prod P0)
        ((MeasurableSet.singleton false).prod MeasurableSet.univ)
      rw [hnull, add_zero, Set.inter_comm] at hsum
      exact hsum
    simp only [P, add_apply, smul_apply, smul_eq_mul, hP1, mul_zero, add_zero, hP0]
    rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  have harm_true : armMeasure P Z true = (Measure.dirac true).prod P1 := by
    ext s hs
    have hz_meas : MeasurableSet {ω : Bool × ℝ | Z ω = true} :=
      hZ (measurableSet_singleton true)
    have hz : {ω : Bool × ℝ | Z ω = true} = {true} ×ˢ Set.univ := by
      ext ⟨a, r⟩; simp [Z]
    rw [armMeasure_def, cond_apply hz_meas, hZ_mass true, hz]
    have hP0 : ((Measure.dirac false).prod P0) (({true} ×ˢ Set.univ) ∩ s) = 0 := by
      refine measure_mono_null Set.inter_subset_left ?_
      rw [Measure.prod_prod]; simp
    have hP1 : ((Measure.dirac true).prod P1) (({true} ×ˢ Set.univ) ∩ s) =
        ((Measure.dirac true).prod P1) s := by
      have hsub : s \ ({true} ×ˢ Set.univ) ⊆ ({false} : Set Bool) ×ˢ Set.univ := by
        rintro ⟨a, r⟩ ⟨_, ha⟩
        cases a
        · simp
        · exact (ha (by simp)).elim
      have hnull : ((Measure.dirac true).prod P1) (s \ ({true} ×ˢ Set.univ)) = 0 := by
        refine measure_mono_null hsub ?_
        rw [Measure.prod_prod]; simp
      have hsum := measure_inter_add_sdiff s (μ := (Measure.dirac true).prod P1)
        ((MeasurableSet.singleton true).prod MeasurableSet.univ)
      rw [hnull, add_zero, Set.inter_comm] at hsum
      exact hsum
    simp only [P, add_apply, smul_apply, smul_eq_mul, hP0, mul_zero, zero_add, hP1]
    rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  have hmap_false : (armMeasure P Z false).map X = err1LebIcc := by
    rw [harm_false]
    have hcomp : X =ᵐ[(Measure.dirac false).prod P0] (err1Map ∘ Prod.snd) := by
      rw [Filter.EventuallyEq, ae_iff]
      have hsub : {p : Bool × ℝ | ¬X p = err1Map p.2} ⊆ ({true} : Set Bool) ×ˢ Set.univ := by
        rintro ⟨a, r⟩ ha
        cases a
        · exact (ha rfl).elim
        · simp
      refine measure_mono_null hsub ?_
      rw [Measure.prod_prod]; simp
    rw [Measure.map_congr hcomp, ← Measure.map_map measurable_err1Map measurable_snd,
      Measure.map_snd_prod]
    simp only [measure_univ, one_smul]
    exact err1MuFalse_eq_err1LebIcc
  have hmap_true : (armMeasure P Z true).map X = err1MuTrue := by
    rw [harm_true]
    have hcomp : X =ᵐ[(Measure.dirac true).prod P1] Prod.snd := by
      rw [Filter.EventuallyEq, ae_iff]
      have hsub : {p : Bool × ℝ | ¬X p = p.2} ⊆ ({false} : Set Bool) ×ˢ Set.univ := by
        rintro ⟨a, r⟩ ha
        cases a
        · simp
        · exact (ha rfl).elim
      refine measure_mono_null hsub ?_
      rw [Measure.prod_prod]; simp
    rw [Measure.map_congr hcomp, Measure.map_snd_prod]
    simp only [measure_univ, one_smul]
    rfl
  have hsupp_eq :
      ((armMeasure P Z false).map X).support = ((armMeasure P Z true).map X).support := by
    rw [hmap_false, hmap_true, support_err1LebIcc, support_err1MuTrue]
  have hsurv_supp :
      {x : ℝ | 0 < ProbabilityTheory.survivalFun ((armMeasure P Z false).map X) x ∧
        ProbabilityTheory.survivalFun ((armMeasure P Z false).map X) x < 1} =
        {x : ℝ | 0 < ProbabilityTheory.survivalFun ((armMeasure P Z true).map X) x ∧
          ProbabilityTheory.survivalFun ((armMeasure P Z true).map X) x < 1} := by
    ext t
    rw [hmap_false, hmap_true]
    exact (survivalFun_err1LebIcc_lt_one_pos_iff t).trans
      (survivalFun_err1MuTrue_lt_one_pos_iff t).symm
  have hnot_ac : ¬ ((armMeasure P Z true).map X ≪ (armMeasure P Z false).map X) := by
    intro hac
    have hzero : (armMeasure P Z false).map X {1 / 2} = 0 := by
      rw [hmap_false, err1LebIcc, Measure.restrict_apply (measurableSet_singleton _)]
      exact measure_mono_null Set.inter_subset_left Real.volume_singleton
    have htrue_zero := hac hzero
    rw [hmap_true, err1MuTrue] at htrue_zero
    have hpos : 0 < ((2 : ℝ≥0∞)⁻¹ • err1LebIcc +
        (2 : ℝ≥0∞)⁻¹ • Measure.dirac (1 / 2 : ℝ) : Measure ℝ) {1 / 2} := by
      simp only [add_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ (measurableSet_singleton _), Set.mem_singleton_iff,
        Set.indicator_of_mem, Pi.one_apply, mul_one]
      exact lt_of_lt_of_le (ENNReal.inv_pos.mpr (by norm_num)) le_add_self
    exact hpos.ne' htrue_zero
  have hprob_t : IsProbabilityMeasure (armMeasure P Z true) :=
    isProbabilityMeasure_armMeasure (hZ_ne0 true)
  have hX_ne_half_false : ∀ r : ℝ, X (false, r) ≠ 1 / 2 := fun r ↦ by
    dsimp [X, err1Map]
    split_ifs with h
    · norm_num
    · exact h
  let Tpot0 : Bool → Bool × ℝ → ℝ :=
    fun b p ↦ if b then 2 else if X p = 1 / 2 then 1 / 2 else 2
  let Tpot2 : Bool → Bool × ℝ → ℝ :=
    fun b p ↦ if b then 2 else if X p = 1 / 2 then 5 else 2
  have hTpot0_pos : ∀ b p, 0 < Tpot0 b p := fun b p ↦ by
    cases b
    · dsimp [Tpot0]; split_ifs <;> norm_num
    · dsimp [Tpot0]; norm_num
  have hTpot2_pos : ∀ b p, 0 < Tpot2 b p := fun b p ↦ by
    cases b
    · dsimp [Tpot2]; split_ifs <;> norm_num
    · dsimp [Tpot2]; norm_num
  have hTpot0 : ∀ b, Measurable (Tpot0 b) := fun b ↦ by
    cases b
    · simp only [Tpot0, Bool.false_eq_true, ↓reduceIte]
      exact Measurable.ite
        (hX (measurableSet_singleton (1 / 2))) measurable_const measurable_const
    · simp only [Tpot0, ↓reduceIte]; exact measurable_const
  have hTpot2 : ∀ b, Measurable (Tpot2 b) := fun b ↦ by
    cases b
    · simp only [Tpot2, Bool.false_eq_true, ↓reduceIte]
      exact Measurable.ite
        (hX (measurableSet_singleton (1 / 2))) measurable_const measurable_const
    · simp only [Tpot2, ↓reduceIte]; exact measurable_const
  have hind0 : Tpot0 false ⟂ᵢ[X, hX; P] Z := by
    have hmeas_X : Measurable[MeasurableSpace.comap X inferInstance] (Tpot0 false) := by
      change Measurable[MeasurableSpace.comap X inferInstance]
        ((fun x : ℝ ↦ if x = 1 / 2 then (1 / 2 : ℝ) else 2) ∘ X)
      exact (Measurable.ite (measurableSet_singleton _) measurable_const measurable_const).comp
        (Measurable.of_comap_le le_rfl)
    exact ProbabilityTheory.condIndepFun_of_measurable_left hmeas_X hZ
  have hind2 : Tpot2 false ⟂ᵢ[X, hX; P] Z := by
    have hmeas_X : Measurable[MeasurableSpace.comap X inferInstance] (Tpot2 false) := by
      change Measurable[MeasurableSpace.comap X inferInstance]
        ((fun x : ℝ ↦ if x = 1 / 2 then (5 : ℝ) else 2) ∘ X)
      exact (Measurable.ite (measurableSet_singleton _) measurable_const measurable_const).comp
        (Measurable.of_comap_le le_rfl)
    exact ProbabilityTheory.condIndepFun_of_measurable_left hmeas_X hZ
  have hreal0 : realizedTime Z Tpot0 = fun _ ↦ (2 : ℝ) := by
    ext ⟨a, r⟩
    rw [realizedTime_apply]
    cases a
    · have hne : X (false, r) ≠ 2⁻¹ := by simpa using hX_ne_half_false r
      simp [Z, Tpot0, hne]
    · simp [Z, Tpot0]
  have hreal2 : realizedTime Z Tpot2 = fun _ ↦ (2 : ℝ) := by
    ext ⟨a, r⟩
    rw [realizedTime_apply]
    cases a
    · have hne : X (false, r) ≠ 2⁻¹ := by simpa using hX_ne_half_false r
      simp [Z, Tpot2, hne]
    · simp [Z, Tpot2]
  have hS_t0 :
      ProbabilityTheory.survivalFun ((armMeasure P Z true).map (Tpot0 false)) 1 = 1 / 2 := by
    have hprob_map : IsProbabilityMeasure ((armMeasure P Z true).map (Tpot0 false)) :=
      (Measure.isProbabilityMeasure_map_iff (hTpot0 false).aemeasurable).mpr hprob_t
    rw [ProbabilityTheory.survivalFun_def, ProbabilityTheory.cdf_eq_real, Measure.real,
      Measure.map_apply (hTpot0 false) measurableSet_Iic, harm_true]
    have hpre : Tpot0 false ⁻¹' Set.Iic (1 : ℝ) = {true} ×ˢ {1 / 2} := by
      ext ⟨a, r⟩
      cases a
      · have hne : X (false, r) ≠ 2⁻¹ := by simpa using hX_ne_half_false r
        simp [Tpot0, hne]
      · simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_prod, Set.mem_singleton_iff,
          true_and, Tpot0, X, Bool.false_eq_true, ↓reduceIte]
        split_ifs with h
        · constructor
          · intro _; simpa using h
          · intro _; norm_num
        · constructor
          · intro hle; linarith
          · intro heq; exact (h (by simpa using heq)).elim
    rw [hpre, Measure.prod_prod]
    simp only [Measure.dirac_apply' _ (measurableSet_singleton _), Set.mem_singleton_iff,
      Set.indicator_of_mem, Pi.one_apply, one_mul, P1, err1MuTrue, add_apply, smul_apply,
      smul_eq_mul, mul_one]
    have hleb0 : err1LebIcc {1 / 2} = 0 := by
      rw [err1LebIcc, Measure.restrict_apply (measurableSet_singleton _)]
      exact measure_mono_null Set.inter_subset_left Real.volume_singleton
    rw [hleb0, mul_zero, zero_add, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    norm_num
  have hS_t2 : ProbabilityTheory.survivalFun ((armMeasure P Z true).map (Tpot2 false)) 1 = 1 := by
    have hprob_map : IsProbabilityMeasure ((armMeasure P Z true).map (Tpot2 false)) :=
      (Measure.isProbabilityMeasure_map_iff (hTpot2 false).aemeasurable).mpr hprob_t
    rw [ProbabilityTheory.survivalFun_def, ProbabilityTheory.cdf_eq_real, Measure.real,
      Measure.map_apply (hTpot2 false) measurableSet_Iic]
    have hempty : Tpot2 false ⁻¹' Set.Iic (1 : ℝ) = ∅ := by
      ext ⟨a, r⟩
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le,
        Tpot2, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> norm_num
    rw [hempty, measure_empty, ENNReal.toReal_zero, sub_zero]
  by_cases hcf :
      ProbabilityTheory.survivalFun
        (counterfactualMeasure P Z (fun _ ↦ (2 : ℝ)) X false true) 1 = 1
  · refine ⟨Bool × ℝ, inferInstance, inferInstance, P, hP, Z, X, Tpot0, hZ, hX, hTpot0,
      hTpot0_pos, hZ_ne0 false, hZ_ne0 true, hind0, hsupp_eq, hsurv_supp, hnot_ac, ?_⟩
    rw [hreal0, hcf, hS_t0]
    norm_num
  · refine ⟨Bool × ℝ, inferInstance, inferInstance, P, hP, Z, X, Tpot2, hZ, hX, hTpot2,
      hTpot2_pos, hZ_ne0 false, hZ_ne0 true, hind2, hsupp_eq, hsurv_supp, hnot_ac, ?_⟩
    rw [hreal2, hS_t2]
    exact hcf

end Erratum1

/-! ### Erratum 2: Schoenberg Radial Theorem Hypotheses (`Chapter1.tex` L361--368) -/

section Erratum2

private noncomputable def tentProfile (r : ℝ) : ℝ :=
  max (1 - r) 0

private lemma tentProfile_eq_integral (x y : ℝ) :
    tentProfile ‖x - y‖ =
      ∫ u : ℝ, (Set.Icc x (x + 1)).indicator (fun _ : ℝ ↦ (1 : ℝ)) u *
        (Set.Icc y (y + 1)).indicator (fun _ : ℝ ↦ (1 : ℝ)) u := by
  have hprod :
      (fun u : ℝ ↦ (Set.Icc x (x + 1)).indicator (fun _ : ℝ ↦ (1 : ℝ)) u *
        (Set.Icc y (y + 1)).indicator (fun _ : ℝ ↦ (1 : ℝ)) u) =
      (Set.Icc (max x y) (min (x + 1) (y + 1))).indicator (fun _ : ℝ ↦ (1 : ℝ)) := by
    ext u
    by_cases hux : u ∈ Set.Icc x (x + 1) <;> by_cases huy : u ∈ Set.Icc y (y + 1)
    · have hinter : u ∈ Set.Icc (max x y) (min (x + 1) (y + 1)) :=
        ⟨max_le hux.1 huy.1, le_min hux.2 huy.2⟩
      simp [hux, huy, hinter]
    · have hinter : u ∉ Set.Icc (max x y) (min (x + 1) (y + 1)) := fun h ↦
        huy ⟨(le_max_right x y).trans h.1, h.2.trans (min_le_right _ _)⟩
      simp [hux, huy, hinter]
    · have hinter : u ∉ Set.Icc (max x y) (min (x + 1) (y + 1)) := fun h ↦
        hux ⟨(le_max_left x y).trans h.1, h.2.trans (min_le_left _ _)⟩
      simp [hux, huy, hinter]
    · have hinter : u ∉ Set.Icc (max x y) (min (x + 1) (y + 1)) := fun h ↦
        hux ⟨(le_max_left x y).trans h.1, h.2.trans (min_le_left _ _)⟩
      simp [hux, huy, hinter]
  rw [hprod, integral_indicator measurableSet_Icc, setIntegral_const, Measure.real,
    Real.volume_Icc, smul_eq_mul, mul_one]
  have hdiff : min (x + 1) (y + 1) - max x y = 1 - ‖x - y‖ := by
    rw [Real.norm_eq_abs]
    rcases le_total x y with hxy | hyx
    · rw [min_eq_left (by linarith), max_eq_right hxy, abs_of_nonpos (by linarith)]
      ring
    · rw [min_eq_right (by linarith), max_eq_left hyx, abs_of_nonneg (by linarith)]
      ring
  rw [hdiff, tentProfile]
  by_cases h1 : 0 ≤ 1 - ‖x - y‖
  · rw [ENNReal.toReal_ofReal h1, max_eq_left h1]
  · push Not at h1
    rw [ENNReal.ofReal_of_nonpos h1.le, ENNReal.toReal_zero, max_eq_right h1.le]

private lemma posSemidef_tentProfile :
    Matrix.PosSemidef (fun x y : ℝ ↦ tentProfile ‖x - y‖) := by
  rw [TauCeti.posSemidef_iff_finite_sum]
  refine ⟨fun x y ↦ by rw [star_trivial, norm_sub_rev], fun {ι : Type} _ v c ↦ ?_⟩
  let f : ι → ℝ → ℝ := fun i u ↦ (Set.Icc (v i) (v i + 1)).indicator (fun _ : ℝ ↦ (1 : ℝ)) u
  have hint : ∀ i j : ι, Integrable (fun u : ℝ ↦ star (c i) * (f i u * f j u) * c j) volume := by
    intro i j
    have hsupp : (fun u : ℝ ↦ star (c i) * (f i u * f j u) * c j) =
        (Set.Icc (v i) (v i + 1)).indicator
          (fun u : ℝ ↦ star (c i) * (f i u * f j u) * c j) := by
      ext u
      by_cases hu : u ∈ Set.Icc (v i) (v i + 1)
      · simp [hu]
      · simp [f, hu]
    rw [hsupp]
    refine IntegrableOn.integrable_indicator ?_ measurableSet_Icc
    refine IntegrableOn.of_bound (measure_Icc_lt_top) ?_ (|c i| * |c j|) ?_
    · have hm : Measurable (fun u : ℝ ↦ star (c i) * (f i u * f j u) * c j) := by
        have hfi : Measurable (f i) := measurable_const.indicator measurableSet_Icc
        have hfj : Measurable (f j) := measurable_const.indicator measurableSet_Icc
        exact (measurable_const.mul (hfi.mul hfj)).mul measurable_const
      exact hm.aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun u ↦ ?_
      have hfi : |f i u| ≤ 1 := by
        dsimp [f]; by_cases hu : u ∈ Set.Icc (v i) (v i + 1) <;> simp [hu]
      have hfj : |f j u| ≤ 1 := by
        dsimp [f]; by_cases hu : u ∈ Set.Icc (v j) (v j + 1) <;> simp [hu]
      rw [star_trivial, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
      calc |c i| * (|f i u| * |f j u|) * |c j|
          ≤ |c i| * (1 * 1) * |c j| := by gcongr
        _ = |c i| * |c j| := by ring
  have hterm : ∀ i j : ι, star (c i) * tentProfile ‖v i - v j‖ * c j =
      ∫ u : ℝ, star (c i) * (f i u * f j u) * c j := fun i j ↦ by
    rw [tentProfile_eq_integral (v i) (v j), ← integral_const_mul, ← integral_mul_const]
  simp_rw [hterm]
  simp_rw [← integral_finsetSum Finset.univ fun j _ ↦ hint _ j]
  rw [← integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint i j]
  refine integral_nonneg fun u ↦ ?_
  have hsq : (∑ i : ι, ∑ j : ι, star (c i) * (f i u * f j u) * c j) =
      (∑ i : ι, c i * f i u) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [star_trivial]; ring
  rw [hsq]
  exact sq_nonneg _

private lemma not_exists_laplace_tentProfile :
    ¬ ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ (Set.Iio 0) = 0 ∧
      ∀ x y : ℝ, tentProfile ‖x - y‖ = ∫ t in Set.Ici 0, Real.exp (-t ^ 2 * ‖x - y‖ ^ 2) ∂μ := by
  rintro ⟨μ, hμ_fin, _, hrep⟩
  let μ₀ := μ.restrict (Set.Ici 0)
  have hμ₀_fin : IsFiniteMeasure μ₀ := inferInstance
  have h00 := hrep 0 0
  have h10 := hrep 1 0
  have htent0 : tentProfile ‖(0 : ℝ) - 0‖ = 1 := by simp [tentProfile]
  have htent1 : tentProfile ‖(1 : ℝ) - 0‖ = 0 := by simp [tentProfile]
  rw [htent0] at h00
  rw [htent1] at h10
  have hmass : μ₀ Set.univ = 1 := by
    have h1 : (1 : ℝ) = μ₀.real Set.univ := by
      simpa [μ₀] using h00
    exact (ENNReal.toReal_eq_one_iff (μ₀ Set.univ)).mp h1.symm
  have hint_exp : Integrable (fun t : ℝ ↦ Real.exp (-t ^ 2)) μ₀ := by
    refine Integrable.of_bound
      (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-t ^ 2)).aestronglyMeasurable
      1 (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
  have hzero_int : ∫ t : ℝ, Real.exp (-t ^ 2) ∂μ₀ = 0 := by
    have h10' : (0 : ℝ) = ∫ t : ℝ, Real.exp (-t ^ 2) ∂μ₀ := by
      simpa [μ₀] using h10
    exact h10'.symm
  have hae_zero : (fun t : ℝ ↦ Real.exp (-t ^ 2)) =ᵐ[μ₀] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun t ↦ Real.exp_nonneg _) hint_exp).mp hzero_int
  have hμ₀_zero : μ₀ Set.univ = 0 := by
    rw [Filter.EventuallyEq, ae_iff] at hae_zero
    have huniv : {a : ℝ | ¬Real.exp (-a ^ 2) = (0 : ℝ → ℝ) a} = Set.univ := by
      ext t; simp [(Real.exp_pos _).ne']
    rwa [huniv] at hae_zero
  rw [hmass] at hμ₀_zero
  exact one_ne_zero hμ₀_zero

/-- **Erratum 2a (`Chapter1.tex` lines 361--368, Theorem 2 — finite-dimensional counterexample):**
Without infinite-dimensionality (`¬ FiniteDimensional ℝ 𝒴`), Schoenberg's radial kernel
equivalence fails: on `ℝ` (`FiniteDimensional ℝ ℝ`), the continuous nonnegative tent kernel
`κ(r) = max (1 - r) 0` is positive semidefinite, yet `κ(√·)` is neither completely monotone on
`(0, ∞)` nor a Gaussian scale mixture `∫_{[0, ∞)} exp(-t² ‖x - y‖²) dμ(t)`. -/
theorem erratum2a_finite_dim_tent_counterexample :
    FiniteDimensional ℝ ℝ ∧
      let κ : ℝ → ℝ := fun r ↦ max (1 - r) 0
      (∀ r ≥ 0, 0 ≤ κ r) ∧
      ContinuousWithinAt κ (Set.Ici 0) 0 ∧
      Matrix.PosSemidef (fun x y : ℝ ↦ κ ‖x - y‖) ∧
      ¬ (∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ (Set.Iio 0) = 0 ∧
        ∀ x y : ℝ, κ ‖x - y‖ = ∫ t in Set.Ici 0, Real.exp (-t ^ 2 * ‖x - y‖ ^ 2) ∂μ) ∧
      ¬ TauCeti.CompletelyMonotoneOn (fun u ↦ κ (Real.sqrt u)) (Set.Ioi 0) := by
  refine ⟨inferInstance, fun r _ ↦ le_max_right _ _, ?_, posSemidef_tentProfile,
    not_exists_laplace_tentProfile, ?_⟩
  · exact ((continuous_const.sub continuous_id).max continuous_const).continuousWithinAt
  · intro hcm
    have hcm_ioi : TauCeti.IsCompletelyMonotoneOnIoi (fun u ↦ tentProfile (Real.sqrt u)) :=
      TauCeti.isCompletelyMonotoneOnIoi_iff_completelyMonotoneOn.mpr hcm
    have hcont : ContinuousOn (fun u ↦ tentProfile (Real.sqrt u)) (Set.Ici 0) :=
      ((continuous_const.sub Real.continuous_sqrt).max continuous_const).continuousOn
    have hccm : TauCeti.IsContinuousCompletelyMonotoneOnIoi (fun u ↦ tentProfile (Real.sqrt u)) :=
      TauCeti.isContinuousCompletelyMonotoneOnIoi_iff.mpr ⟨hcont, hcm_ioi⟩
    obtain ⟨ν, hν⟩ := (TauCeti.hausdorff_bernstein_widder _).mp hccm
    have : IsFiniteMeasure ν := hν.isFiniteMeasure
    let φ : ℝ≥0 → ℝ := fun p ↦ Real.sqrt (p : ℝ)
    have hφ_meas : Measurable φ := (Real.continuous_sqrt.comp continuous_subtype_val).measurable
    let μ : Measure ℝ := ν.map φ
    have hμ_fin : IsFiniteMeasure μ := Measure.isFiniteMeasure_map ν φ
    have hμ_neg : μ (Set.Iio 0) = 0 := by
      rw [Measure.map_apply hφ_meas measurableSet_Iio]
      have hempty : φ ⁻¹' Set.Iio 0 = ∅ := by
        ext p; simp [φ, Real.sqrt_nonneg]
      rw [hempty, measure_empty]
    refine not_exists_laplace_tentProfile ⟨μ, hμ_fin, hμ_neg, fun x y ↦ ?_⟩
    have hrestr : μ.restrict (Set.Ici 0) = μ := by
      refine Measure.restrict_eq_self_of_ae_mem ?_
      rw [ae_iff]
      have hcompl : {t : ℝ | t ∉ Set.Ici (0 : ℝ)} = Set.Iio 0 := by ext t; simp
      rw [hcompl, hμ_neg]
    have hsq : tentProfile ‖x - y‖ = tentProfile (Real.sqrt (‖x - y‖ ^ 2)) := by
      rw [Real.sqrt_sq (norm_nonneg _)]
    rw [hrestr, hsq, hν.eq_laplaceTransform (sq_nonneg ‖x - y‖), TauCeti.laplaceTransform_apply]
    have hcont_exp : Continuous (fun t : ℝ ↦ Real.exp (-t ^ 2 * ‖x - y‖ ^ 2)) := by fun_prop
    rw [integral_map hφ_meas.aemeasurable hcont_exp.aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp [φ]
    rw [Real.sq_sqrt p.coe_nonneg]
    ring_nf

private noncomputable def kroneckerRadial (r : ℝ) : ℝ :=
  if r = 0 then 1 else 0

private lemma not_finiteDimensional_l2 : ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  intro hfin
  let d := Module.finrank ℝ (lp (fun _ : ℕ ↦ ℝ) 2)
  let v : Fin (d + 1) → lp (fun _ : ℕ ↦ ℝ) 2 := fun i ↦ lp.single 2 (i : ℕ) (1 : ℝ)
  have horth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, v, lp.inner_single_left, lp.single_apply, RCLike.inner_apply,
        conj_trivial, mul_one, Pi.single_eq_same]
    · have hne : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hij
      simp only [hij, ↓reduceIte, v, lp.inner_single_left, lp.single_apply,
        Pi.single_eq_of_ne hne, RCLike.inner_apply, conj_trivial]
      ring
  have hli : LinearIndependent ℝ v := horth.linearIndependent
  have hle := hli.fintype_card_le_finrank
  simp only [Fintype.card_fin] at hle
  omega

private lemma posSemidef_kroneckerRadial {𝒴 : Type*} [NormedAddCommGroup 𝒴] :
    Matrix.PosSemidef (fun x y : 𝒴 ↦ kroneckerRadial ‖x - y‖) := by
  classical
  rw [TauCeti.posSemidef_iff_finite_sum]
  refine ⟨fun x y ↦ by rw [star_trivial, norm_sub_rev], fun {ι : Type} _ v c ↦ ?_⟩
  have hterm : ∀ i j : ι,
      star (c i) * kroneckerRadial ‖v i - v j‖ * c j =
        if v i = v j then c i * c j else 0 := fun i j ↦ by
    dsimp [kroneckerRadial]
    rw [RCLike.conj_to_real]
    by_cases h : v i = v j
    · simp [h]
    · have hne : ‖v i - v j‖ ≠ 0 := fun hz ↦ h (sub_eq_zero.mp (norm_eq_zero.mp hz))
      simp [h, hne]
  simp_rw [hterm]
  have hsum : (∑ i : ι, ∑ j : ι, if v i = v j then c i * c j else 0) =
      ∑ y ∈ Finset.univ.image v, (∑ i ∈ Finset.univ.filter (fun i ↦ v i = y), c i) ^ 2 := by
    simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
    have himg : ∀ y : 𝒴, ∑ i ∈ Finset.univ.filter (fun i ↦ v i = y),
          ∑ j ∈ Finset.univ.filter (fun j ↦ v j = y), c i * c j =
        ∑ i ∈ Finset.univ.filter (fun i ↦ v i = y),
          ∑ j : ι, if v i = v j then c i * c j else 0 := fun y ↦ by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hvi : v i = y := (Finset.mem_filter.mp hi).2
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hvi, @eq_comm _ y (v j)]
    calc ∑ i : ι, ∑ j : ι, (if v i = v j then c i * c j else 0)
        = ∑ y ∈ Finset.univ.image v,
            ∑ i ∈ Finset.univ.filter (fun i ↦ v i = y),
              ∑ j : ι, (if v i = v j then c i * c j else 0) := by
          symm
          exact Finset.sum_fiberwise_of_maps_to
            (fun i _ ↦ Finset.mem_image_of_mem v (Finset.mem_univ i))
            (fun i ↦ ∑ j : ι, if v i = v j then c i * c j else 0)
      _ = ∑ y ∈ Finset.univ.image v,
            ∑ i ∈ Finset.univ.filter (fun i ↦ v i = y),
              ∑ j ∈ Finset.univ.filter (fun j ↦ v j = y), c i * c j := by
          refine Finset.sum_congr rfl fun y _ ↦ (himg y).symm
  rw [hsum]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- **Erratum 2b (`Chapter1.tex` lines 361--368, Theorem 2 — discontinuity at `0`):**
Without right-continuity of `κ` at `0` (`ContinuousWithinAt κ (Set.Ici 0) 0`), Schoenberg's radial
kernel equivalence fails even on the infinite-dimensional separable Hilbert space `ℓ²(ℕ)`: the
Kronecker delta kernel `κ(0) = 1`, `κ(r) = 0` (`r > 0`) is positive semidefinite and `κ(√·)` is
completely monotone on `(0, ∞)`, yet `κ(‖x - y‖)` admits no finite Borel Gaussian scale mixture
representation on `[0, ∞)`. -/
theorem erratum2b_discontinuous_kronecker_counterexample :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      let κ : ℝ → ℝ := fun r ↦ if r = 0 then 1 else 0
      (∀ r ≥ 0, 0 ≤ κ r) ∧
      Matrix.PosSemidef (fun x y : lp (fun _ : ℕ ↦ ℝ) 2 ↦ κ ‖x - y‖) ∧
      TauCeti.CompletelyMonotoneOn (fun u ↦ κ (Real.sqrt u)) (Set.Ioi 0) ∧
      ¬ (∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ (Set.Iio 0) = 0 ∧
        ∀ x y : lp (fun _ : ℕ ↦ ℝ) 2,
          κ ‖x - y‖ = ∫ t in Set.Ici 0, Real.exp (-t ^ 2 * ‖x - y‖ ^ 2) ∂μ) := by
  refine ⟨not_finiteDimensional_l2, fun r _ ↦ by dsimp; split_ifs <;> norm_num,
    posSemidef_kroneckerRadial, ?_, ?_⟩
  · have hcm_const : TauCeti.IsCompletelyMonotone (fun _ : ℝ ↦ (0 : ℝ)) :=
      TauCeti.isCompletelyMonotone_const (c := (0 : ℝ)) le_rfl
    have hcm_ioi : TauCeti.IsCompletelyMonotoneOnIoi (fun _ : ℝ ↦ (0 : ℝ)) :=
      hcm_const.isCompletelyMonotoneOnIoi
    have hcm_eq : TauCeti.IsCompletelyMonotoneOnIoi
        (fun u ↦ (if Real.sqrt u = 0 then (1 : ℝ) else 0)) := by
      refine hcm_ioi.congr (fun u hu ↦ ?_)
      have hsq_ne : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
      simp [hsq_ne]
    exact TauCeti.isCompletelyMonotoneOnIoi_iff_completelyMonotoneOn.mp hcm_eq
  · rintro ⟨μ, hμ_fin, _, hrep⟩
    let μ₀ := μ.restrict (Set.Ici 0)
    have hμ₀_fin : IsFiniteMeasure μ₀ := inferInstance
    let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
    have he₀ : ‖e₀‖ = 1 := by simp [e₀, lp.norm_single]
    have h00 := hrep 0 0
    simp only [sub_self, norm_zero, ↓reduceIte, sq, mul_zero, Real.exp_zero,
      integral_const, smul_eq_mul, mul_one] at h00
    have hmass : μ₀.real Set.univ = 1 := h00.symm
    let x : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ↦ ((n + 1 : ℝ)⁻¹) • e₀
    have hx_norm : ∀ n : ℕ, ‖x n - 0‖ = (n + 1 : ℝ)⁻¹ := fun n ↦ by
      rw [sub_zero, norm_smul, he₀, mul_one, Real.norm_of_nonneg (by positivity)]
    have hx_int : ∀ n : ℕ, ∫ t : ℝ, Real.exp (-t ^ 2 * ((n + 1 : ℝ)⁻¹) ^ 2) ∂μ₀ = 0 := fun n ↦ by
      have hxn := hrep (x n) 0
      have hne : ‖x n - 0‖ ≠ 0 := by rw [hx_norm n]; positivity
      change (if ‖x n - 0‖ = 0 then (1 : ℝ) else 0) =
          ∫ t : ℝ, Real.exp (-t ^ 2 * ‖x n - 0‖ ^ 2) ∂μ₀ at hxn
      rw [ite_eq_right hne, hx_norm n] at hxn
      exact hxn.symm
    have ht_lim : Tendsto (fun n : ℕ ↦ ∫ t : ℝ, Real.exp (-t ^ 2 * ((n + 1 : ℝ)⁻¹) ^ 2) ∂μ₀)
        atTop (𝓝 (∫ _ : ℝ, (1 : ℝ) ∂μ₀)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun n ↦ (by fun_prop : Continuous fun t : ℝ ↦
          Real.exp (-t ^ 2 * ((n + 1 : ℝ)⁻¹) ^ 2)).aestronglyMeasurable)
        (integrable_const (1 : ℝ))
        (fun n ↦ Filter.Eventually.of_forall fun t ↦ by
          rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
          exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t, sq_nonneg ((n + 1 : ℝ)⁻¹)]))
        (Filter.Eventually.of_forall fun t ↦ ?_)
      have hinv : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹)) atTop (𝓝 0) := by
        simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have hexp_lim : Tendsto (fun n : ℕ ↦ -t ^ 2 * ((n + 1 : ℝ)⁻¹) ^ 2) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := -t ^ 2)).mul (hinv.pow 2)
      have hcomp := Real.continuous_exp.continuousAt.tendsto.comp hexp_lim
      exact hcomp.trans (by simp)
    have hconst_lim : Tendsto (fun n : ℕ ↦ ∫ t : ℝ, Real.exp (-t ^ 2 * ((n + 1 : ℝ)⁻¹) ^ 2) ∂μ₀)
        atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr (fun n ↦ ?_)
      exact (hx_int n).symm
    have h10 := tendsto_nhds_unique ht_lim hconst_lim
    simp only [integral_const, smul_eq_mul, mul_one, hmass] at h10
    exact one_ne_zero h10

end Erratum2

/-! ### Erratum 3: Vectorwise Positivity vs Operator-Valued Kernels (`Chapter1.tex` L388--392) -/

section Erratum3

/-- Partial-transpose Choi block kernel `Γ(i, j) v = ⟪e_i, v⟫ e_j` on `Fin 2` and `ℝ²`. -/
noncomputable def choiBlockKernel :
    Matrix (Fin 2) (Fin 2) (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
  Matrix.of fun i j ↦
    (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).smulRight (EuclideanSpace.single j (1 : ℝ))

private lemma choiBlockKernel_apply (i j : Fin 2) (v : EuclideanSpace ℝ (Fin 2)) :
    choiBlockKernel i j v =
      ⟪EuclideanSpace.single i (1 : ℝ), v⟫_ℝ • EuclideanSpace.single j (1 : ℝ) := rfl

private lemma isHermitian_choiBlockKernel : choiBlockKernel.IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply, ContinuousLinearMap.star_eq_adjoint]
  have heq : (choiBlockKernel j i).adjoint = choiBlockKernel i j := by
    apply ContinuousLinearMap.ext fun u ↦ ext_inner_left ℝ fun w ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    simp only [choiBlockKernel_apply, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    rw [real_inner_comm w (EuclideanSpace.single j (1 : ℝ))]
    ring
  rw [heq]

/-- **Erratum 3 (`Chapter1.tex` lines 388--392, Definition 6 — `H`-kernels of positive type):**
Testing `∑_{i, j} c_i c_j ⟪Γ(x_j, x_i) h, h⟫_H ≥ 0` on a single fixed vector `h ∈ H` is strictly
weaker than operator-valued positive semidefiniteness `Matrix.PosSemidef Γ`: the partial-transpose
Choi block kernel `Γ(i, j) v = ⟪e_i, v⟫ e_j` on `Fin 2` and `EuclideanSpace ℝ (Fin 2)` satisfies
Hermitian symmetry and vectorwise positivity for every `h ∈ ℝ²`, yet fails `Matrix.PosSemidef Γ`
and cannot be the reproducing kernel of any `ℝ²`-valued RKHS. -/
theorem erratum3_choi_vectorwise_pos_not_posSemidef :
    choiBlockKernel.IsHermitian ∧
      (∀ (N : ℕ) (x : Fin N → Fin 2) (c : Fin N → ℝ) (h : EuclideanSpace ℝ (Fin 2)),
        0 ≤ ∑ a : Fin N, ∑ b : Fin N, c a * c b * ⟪choiBlockKernel (x b) (x a) h, h⟫_ℝ) ∧
      ¬ choiBlockKernel.PosSemidef ∧
      ¬ ∃ (ℱ : Type) (_ : NormedAddCommGroup ℱ) (_ : InnerProductSpace ℝ ℱ) (_ : CompleteSpace ℱ)
        (_ : RKHS ℝ ℱ (Fin 2) (EuclideanSpace ℝ (Fin 2))),
        RKHS.kernel ℱ = choiBlockKernel := by
  have hnot_psd : ¬ choiBlockKernel.PosSemidef := by
    intro hpsd
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
    let vv : Fin 2 →₀ EuclideanSpace ℝ (Fin 2) :=
      Finsupp.single 0 e1 + Finsupp.single 1 (-e0)
    have hquad := hpsd.re_sum_kernel' vv
    simp only [RCLike.re_to_real] at hquad
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have he00 : ⟪e0, e0⟫_ℝ = 1 := by simp [e0]
    have he11 : ⟪e1, e1⟫_ℝ = 1 := by simp [e1]
    have he01 : ⟪e0, e1⟫_ℝ = 0 := by
      rw [real_inner_comm]
      simpa [e0, e1, h10] using
        (EuclideanSpace.inner_single_left (1 : Fin 2) (1 : ℝ) e0)
    have he10 : ⟪e1, e0⟫_ℝ = 0 := by
      rw [real_inner_comm]
      simpa [e0, e1, h01] using
        (EuclideanSpace.inner_single_left (0 : Fin 2) (1 : ℝ) e1)
    have hvv0 : vv 0 = e1 := by simp [vv]
    have hvv1 : vv 1 = -e0 := by simp [vv]
    have hsum_eq : (vv.sum fun x w ↦ vv.sum fun x' w' ↦ ⟪choiBlockKernel x' x w, w'⟫_ℝ) =
        ∑ x : Fin 2, ∑ x' : Fin 2, ⟪choiBlockKernel x' x (vv x), vv x'⟫_ℝ := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    rw [hsum_eq, Fin.sum_univ_two] at hquad
    simp only [Fin.sum_univ_two, hvv0, hvv1, choiBlockKernel_apply, inner_smul_left,
      inner_neg_right, RCLike.conj_to_real] at hquad
    change 0 ≤ ⟪e0, e1⟫_ℝ * ⟪e0, e1⟫_ℝ + ⟪e1, e1⟫_ℝ * -⟪e0, e0⟫_ℝ +
      (-⟪e0, e0⟫_ℝ * ⟪e1, e1⟫_ℝ + -⟪e1, e0⟫_ℝ * -⟪e1, e0⟫_ℝ) at hquad
    rw [he00, he11, he01, he10] at hquad
    linarith
  refine ⟨isHermitian_choiBlockKernel, fun N x c h ↦ ?_, hnot_psd, ?_⟩
  · have hterm : ∀ a b : Fin N,
        c a * c b * ⟪choiBlockKernel (x b) (x a) h, h⟫_ℝ =
          (c a * ⟪EuclideanSpace.single (x a) (1 : ℝ), h⟫_ℝ) *
            (c b * ⟪EuclideanSpace.single (x b) (1 : ℝ), h⟫_ℝ) := fun a b ↦ by
      rw [choiBlockKernel_apply, inner_smul_left, RCLike.conj_to_real, real_inner_comm]
      ring
    simp_rw [hterm]
    have hsq : (∑ a : Fin N, ∑ b : Fin N,
        (c a * ⟪EuclideanSpace.single (x a) (1 : ℝ), h⟫_ℝ) *
          (c b * ⟪EuclideanSpace.single (x b) (1 : ℝ), h⟫_ℝ)) =
        (∑ a : Fin N, c a * ⟪EuclideanSpace.single (x a) (1 : ℝ), h⟫_ℝ) ^ 2 := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
    rw [hsq]
    exact sq_nonneg _
  · rintro ⟨ℱ, _, _, _, _, hker⟩
    exact hnot_psd (hker ▸ RKHS.posSemidef_kernel ℱ)

end Erratum3

/-! ### Erratum 4: Censoring Propensity `C ≥ t` vs `C > t` (`Chapter1.tex` L426, L542) -/

section Erratum4

/-- **Erratum 4 (`Chapter1.tex` lines 426 and 542, IPCW censoring propensity):**
Under `Δ = 1(T ≤ C)` (`observedEvent`), conditional independence `C ⟂ T | Z = 0`, and
`Δ ⟂ X | (T, Z)`:
1. At an atom `T = C = 1` on arm `Z = 0`, `P(Δ = true | T = 1, Z = 0) = P(C ≥ 1 | Z = 0) = 1`
   strictly disagrees with `P(C > 1 | Z = 0) = 0` (`Chapter1.tex` line 426).
2. When censoring depends on treatment assignment `Z`, `P(C > t | Z = 0)` disagrees with the
   marginal survival probability `P(C > t)` (`Chapter1.tex` line 542). -/
theorem erratum4_censoring_strict_tail_and_marginal_counterexamples :
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Z : Ω → Bool) (Tpot Cpot : Bool → Ω → ℝ) (X : Ω → ℝ),
      Measurable Z ∧ (∀ b, Measurable (Tpot b)) ∧ (∀ b, Measurable (Cpot b)) ∧ Measurable X ∧
      (∀ b ω, 0 < Tpot b ω) ∧ (∀ b ω, 0 < Cpot b ω) ∧
      P {ω | Z ω = false} ≠ 0 ∧ P {ω | Z ω = true} ≠ 0 ∧
      IndepFun (realizedCensoring Z Cpot) (realizedTime Z Tpot) (armMeasure P Z false) ∧
      ((armMeasure P Z false)[|{ω | realizedTime Z Tpot ω = 1}]
        {ω | observedEvent Z Tpot Cpot ω = true} ≠
        (armMeasure P Z false) {ω | 1 < realizedCensoring Z Cpot ω}) ∧
      ((armMeasure P Z false)[|{ω | realizedTime Z Tpot ω = 1}]
        {ω | observedEvent Z Tpot Cpot ω = true} =
        (armMeasure P Z false) {ω | 1 ≤ realizedCensoring Z Cpot ω})) ∧
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Z : Ω → Bool) (Cpot : Bool → Ω → ℝ) (t : ℝ),
      Measurable Z ∧ (∀ b, Measurable (Cpot b)) ∧ (∀ b ω, 0 < Cpot b ω) ∧
      P {ω | Z ω = false} ≠ 0 ∧ P {ω | Z ω = true} ≠ 0 ∧
      (armMeasure P Z false) {ω | t < realizedCensoring Z Cpot ω} ≠
        P {ω | t < realizedCensoring Z Cpot ω}) := by
  let P : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.dirac false + (2 : ℝ≥0∞)⁻¹ • Measure.dirac true
  have hP : IsProbabilityMeasure P := ⟨by simp [P, ENNReal.inv_two_add_inv_two]⟩
  let Z : Bool → Bool := id
  have hZ_ne0 : P {ω | Z ω = false} ≠ 0 := by
    have hz : {ω : Bool | Z ω = false} = {false} := rfl
    rw [hz]; simp [P]
  have hZ_ne1 : P {ω | Z ω = true} ≠ 0 := by
    have hz : {ω : Bool | Z ω = true} = {true} := rfl
    rw [hz]; simp [P]
  have harm : armMeasure P Z false = Measure.dirac false := by
    ext s hs
    have hz_meas : MeasurableSet {ω : Bool | Z ω = false} :=
      measurable_id (measurableSet_singleton false)
    have hz : {ω : Bool | Z ω = false} = {false} := rfl
    rw [armMeasure_def, cond_apply hz_meas, hz]
    have hZ_mass : P {false} = (2 : ℝ≥0∞)⁻¹ := by simp [P]
    rw [hZ_mass]
    by_cases hf : false ∈ s
    · have hinter : ({false} : Set Bool) ∩ s = {false} := Set.inter_eq_left.mpr (by simpa)
      rw [hinter, hZ_mass, Measure.dirac_apply_of_mem hf]
      exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
    · have hinter : ({false} : Set Bool) ∩ s = ∅ := by
        ext b; cases b <;> simp [hf]
      rw [hinter, measure_empty, mul_zero, Measure.dirac_apply' _ hs,
        Set.indicator_of_notMem hf]
  refine ⟨?_, ?_⟩
  · have : IsProbabilityMeasure (armMeasure P Z false) := isProbabilityMeasure_armMeasure hZ_ne0
    let Tpot : Bool → Bool → ℝ := fun _ _ ↦ 1
    let Cpot : Bool → Bool → ℝ := fun _ _ ↦ 1
    let X : Bool → ℝ := fun b ↦ if b then 1 else 0
    have hind : IndepFun (realizedCensoring Z Cpot) (realizedTime Z Tpot)
        (armMeasure P Z false) := by
      have hc : realizedCensoring Z Cpot = fun _ ↦ (1 : ℝ) := by
        ext b; simp [realizedCensoring_apply, Cpot]
      rw [hc]
      exact ProbabilityTheory.indepFun_const_left _ _
    have hT_eq : {ω : Bool | realizedTime Z Tpot ω = 1} = Set.univ := by
      ext b; simp [realizedTime_apply, Tpot]
    have hE_eq : {ω : Bool | observedEvent Z Tpot Cpot ω = true} = Set.univ := by
      ext b; simp [observedEvent_apply, Tpot, Cpot]
    have hlt_eq : {ω : Bool | 1 < realizedCensoring Z Cpot ω} = ∅ := by
      ext b; simp [realizedCensoring_apply, Cpot]
    have hle_eq : {ω : Bool | 1 ≤ realizedCensoring Z Cpot ω} = Set.univ := by
      ext b; simp [realizedCensoring_apply, Cpot]
    refine ⟨Bool, inferInstance, P, hP, Z, Tpot, Cpot, X, measurable_id,
      fun _ ↦ measurable_const, fun _ ↦ measurable_const, Measurable.of_discrete,
      fun _ _ ↦ zero_lt_one, fun _ _ ↦ zero_lt_one, hZ_ne0, hZ_ne1, hind, ?_, ?_⟩
    · rw [harm, hT_eq, cond_univ, hE_eq, hlt_eq, measure_univ, measure_empty]
      exact one_ne_zero
    · rw [harm, hT_eq, cond_univ, hE_eq, hle_eq]
  · let Cpot : Bool → Bool → ℝ := fun b _ ↦ if b then 2 else 1 / 2
    have hCpot_pos : ∀ b ω, 0 < Cpot b ω := fun b _ ↦ by
      cases b
      · dsimp [Cpot]; norm_num
      · dsimp [Cpot]; norm_num
    have hS_arm : (armMeasure P Z false) {ω | (1 : ℝ) < realizedCensoring Z Cpot ω} = 0 := by
      rw [harm]
      have hemp : {ω : Bool | (1 : ℝ) < realizedCensoring Z Cpot ω} = {true} := by
        ext b
        cases b
        · simp [realizedCensoring_apply, Z, Cpot]; norm_num
        · simp [realizedCensoring_apply, Z, Cpot]
      rw [hemp, Measure.dirac_apply' _ (measurableSet_singleton _),
        Set.indicator_of_notMem (by simp)]
    have hS_marg : P {ω | (1 : ℝ) < realizedCensoring Z Cpot ω} = (2 : ℝ≥0∞)⁻¹ := by
      have hemp : {ω : Bool | (1 : ℝ) < realizedCensoring Z Cpot ω} = {true} := by
        ext b
        cases b
        · simp [realizedCensoring_apply, Z, Cpot]; norm_num
        · simp [realizedCensoring_apply, Z, Cpot]
      rw [hemp]
      simp [P]
    refine ⟨Bool, inferInstance, P, hP, Z, Cpot, 1, measurable_id,
      fun _ ↦ measurable_const, hCpot_pos, hZ_ne0, hZ_ne1, ?_⟩
    rw [hS_arm, hS_marg]
    exact ne_of_lt (ENNReal.inv_pos.mpr (by norm_num))

end Erratum4

/-! ### Erratum 5: Missing Square Root in RKHS Sup-Norm Bound (`Chapter1.tex` L523) -/

section Erratum5

private structure ScaledOneDimRKHS where
  val : ℝ

private noncomputable def scaledOneDimEquiv : ScaledOneDimRKHS ≃ ℝ where
  toFun x := x.val
  invFun r := ⟨r⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable instance : AddCommGroup ScaledOneDimRKHS :=
  scaledOneDimEquiv.addCommGroup

private noncomputable instance : Module ℝ ScaledOneDimRKHS :=
  let _ := scaledOneDimEquiv.addCommGroup
  let e : ScaledOneDimRKHS ≃+ ℝ := scaledOneDimEquiv.addEquiv
  e.module ℝ

private lemma scaledOneDim_add (x y : ScaledOneDimRKHS) :
    (x + y).val = x.val + y.val := rfl

private lemma scaledOneDim_sub (x y : ScaledOneDimRKHS) :
    (x - y).val = x.val - y.val := rfl

private lemma scaledOneDim_smul (c : ℝ) (x : ScaledOneDimRKHS) :
    (c • x).val = c * x.val := rfl

@[instance_reducible]
private noncomputable def scaledOneDimPreCore :
    PreInnerProductSpace.Core ℝ ScaledOneDimRKHS where
  inner x y := 4 * x.val * y.val
  conj_inner_symm x y := by simp only [starRingEnd_apply, star_trivial]; ring
  re_inner_nonneg x := by
    simp only [RCLike.re_to_real]
    have h4 : 4 * x.val * x.val = (2 * x.val) ^ 2 := by ring
    rw [h4]
    exact sq_nonneg _
  add_left x y z := by simp only [scaledOneDim_add]; ring
  smul_left x y r := by
    simp only [scaledOneDim_smul, RCLike.conj_to_real]
    ring

@[instance_reducible]
private noncomputable def scaledOneDimCore : InnerProductSpace.Core ℝ ScaledOneDimRKHS where
  toCore := scaledOneDimPreCore
  definite x hx := by
    have h4 : 4 * x.val * x.val = 0 := hx
    have hx0 : x.val = 0 := by nlinarith
    cases x; congr

private noncomputable instance : InnerProductSpace.Core ℝ ScaledOneDimRKHS :=
  scaledOneDimCore

private noncomputable instance : NormedAddCommGroup ScaledOneDimRKHS :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)

private noncomputable instance : InnerProductSpace ℝ ScaledOneDimRKHS :=
  InnerProductSpace.ofCore scaledOneDimCore.toCore

private lemma scaledOneDim_inner (x y : ScaledOneDimRKHS) :
    ⟪x, y⟫_ℝ = 4 * x.val * y.val := rfl

private lemma scaledOneDim_norm (x : ScaledOneDimRKHS) :
    ‖x‖ = 2 * |x.val| := by
  have hsq : ‖x‖ ^ 2 = (2 * |x.val|) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, scaledOneDim_inner, mul_pow, sq_abs]
    ring
  have hn : 0 ≤ ‖x‖ := norm_nonneg x
  have h2 : 0 ≤ 2 * |x.val| := by positivity
  nlinarith

private noncomputable instance : CompleteSpace ScaledOneDimRKHS := by
  let e : ScaledOneDimRKHS ≃ᵢ ℝ :=
    { toFun := fun x ↦ 2 * x.val
      invFun := fun r ↦ ⟨r / 2⟩
      left_inv := fun ⟨r⟩ ↦ by simp
      right_inv := fun r ↦ by ring
      isometry_toFun := by
        rw [isometry_iff_dist_eq]
        intro x y
        change dist (2 * x.val) (2 * y.val) = dist x y
        rw [Real.dist_eq, dist_eq_norm, scaledOneDim_norm, scaledOneDim_sub]
        rw [show 2 * x.val - 2 * y.val = 2 * (x.val - y.val) by ring, abs_mul]
        norm_num }
  exact e.completeSpace

private noncomputable def scaledOneDimCoeLM : ScaledOneDimRKHS →ₗ[ℝ] ℝ → ℝ where
  toFun f _ := f.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable instance : RKHS ℝ ScaledOneDimRKHS ℝ ℝ where
  coeCLM :=
    { toLinearMap := scaledOneDimCoeLM
      cont := by
        refine continuous_pi fun _ ↦ ?_
        have hlip : LipschitzWith 1 (fun f : ScaledOneDimRKHS ↦ f.val) :=
          LipschitzWith.of_dist_le_mul fun f g ↦ by
            simp only [NNReal.coe_one, one_mul, dist_eq_norm, Real.norm_eq_abs,
              scaledOneDim_norm, scaledOneDim_sub]
            linarith [abs_nonneg (f.val - g.val)]
        exact hlip.continuous }
  coeCLM_injective f g h := by
    have h0 : f.val = g.val := congr_fun h 0
    cases f; cases g
    congr

/-- **Erratum 5 (`Chapter1.tex` line 523, RKHS sup-norm bound missing square root):**
For the constant scalar RKHS on `ℝ` with reproducing kernel `k(x, y) = 1/4` (`0 < k < 1`), the
function `f(x) = 1/2` has `‖f‖_H = 1` and `|f(0)| = 1/2 > (1/4) * ‖f‖_H = |k(0, 0)| * ‖f‖_H`,
refuting the claimed `‖f‖_∞ ≤ sup_x |k(x, x)| · ‖f‖_H` and confirming the sharp square-root
bound `‖f‖_∞ ≤ √(sup_x k(x, x)) · ‖f‖_H`. -/
theorem erratum5_rkhs_sup_norm_missing_sqrt :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : RKHS ℝ H ℝ ℝ) (f : H),
      (∀ x y : ℝ, RKHS.kernel H x y 1 = (1 / 4 : ℝ)) ∧
      ‖f‖ = 1 ∧
      |f 0| = (1 / 2 : ℝ) ∧
      |RKHS.kernel H 0 0 1| * ‖f‖ < |f 0| ∧
      |f 0| ≤ Real.sqrt (RKHS.kernel H 0 0 1) * ‖f‖ := by
  let f : ScaledOneDimRKHS := ⟨1 / 2⟩
  have hcoe : ∀ (g : ScaledOneDimRKHS) (x : ℝ), g x = g.val := fun g x ↦ by
    change (RKHS.coeCLM ℝ g) x = g.val
    rfl
  have hker_eval : ∀ x : ℝ, RKHS.kerFun ScaledOneDimRKHS x 1 = ⟨1 / 4⟩ := fun x ↦ by
    apply ext_inner_right ℝ fun g ↦ ?_
    rw [RKHS.kerFun_inner, hcoe g x, scaledOneDim_inner]
    simp only [RCLike.inner_apply, conj_trivial, mul_one]
    ring
  have hker : ∀ x y : ℝ, RKHS.kernel ScaledOneDimRKHS x y 1 = (1 / 4 : ℝ) := fun x y ↦ by
    have h1 := RKHS.kerFun_apply ScaledOneDimRKHS y 1 x
    have h2 : (RKHS.kerFun ScaledOneDimRKHS y 1) x = (1 / 4 : ℝ) := by
      rw [hker_eval y, hcoe]
    exact h1.symm.trans h2
  have hfnorm : ‖f‖ = 1 := by
    rw [scaledOneDim_norm]
    norm_num [f]
  have hfval : f 0 = 1 / 2 := hcoe f 0
  refine ⟨ScaledOneDimRKHS, inferInstance, inferInstance, inferInstance, inferInstance, f,
    hker, hfnorm, by rw [hfval]; norm_num, ?_, ?_⟩
  · rw [hker 0 0, hfnorm, hfval]
    norm_num
  · rw [hker 0 0, hfnorm, hfval, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num

end Erratum5

end

end Papers.arxiv_2306_11704
