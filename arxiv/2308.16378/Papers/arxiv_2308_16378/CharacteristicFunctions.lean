/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro Baptista, Gabriel Coutinho, Vitor
   Marques, "Unexpected Averages of Mixing Matrices", arXiv:2308.16378 (v1),
   https://arxiv.org/abs/2308.16378. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.AverageMixing
public import PaperLib.Combinatorics.SpectralGraph.JoinSpectrum
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Bernoulli.Basic
public import «Papers».arxiv_2308_16378.GeneralDensities

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# Generalized Average Mixing Matrices via Characteristic Functions

This module formalizes Section 4 (`\label{char}`) of Pedro Baptista, Gabriel Coutinho, and Vitor
Marques, *"Unexpected Averages of Mixing Matrices"* (`arXiv:2308.16378v1`).

## Main declarations

- **Characteristic function properties (`\label{propCharacFunc}`)**:
  `Papers.arxiv_2308_16378.propCharacFunc`,
  `Papers.arxiv_2308_16378.propCharacFunc_affine_repaired`,
  `Papers.arxiv_2308_16378.propCharacFunc_affine_rv`,
  `Papers.arxiv_2308_16378.propCharacFunc_literal_counterexample`.
- **Average mixing matrix via characteristic functions (`\label{PropDefhatM_R_CharacFunc}`)**:
  `Papers.arxiv_2308_16378.avgMixingMatrix_eq_charFun`,
  `Papers.arxiv_2308_16378.avgMixingMatrix_eq_charFun_apply`,
  `Papers.arxiv_2308_16378.avgMixingMatrix_eq_charFun_grid`,
  `Papers.arxiv_2308_16378.re_charFun_gaussianReal`.
- **Uniform average mixing on $P_3$ and $K_3$ under continuous and Bernoulli laws**:
  `Papers.arxiv_2308_16378.pathGraph_three_gaussian_hasUniformAvgMixingWith`,
  `Papers.arxiv_2308_16378.completeGraph_three_gaussian_hasUniformAvgMixingWith`,
  `Papers.arxiv_2308_16378.completeGraph_three_bernoulli_param_mem_unitInterval`,
  `Papers.arxiv_2308_16378.completeGraph_three_bernoulli_hasUniformAvgMixingWith`.
- **Uniform average mixing on $P_4$ via 4-fold symmetric discrete convolution**:
  `Papers.arxiv_2308_16378.p4Alpha`, `Papers.arxiv_2308_16378.p4Alpha_def`,
  `Papers.arxiv_2308_16378.p4Beta`, `Papers.arxiv_2308_16378.p4Beta_def`,
  `Papers.arxiv_2308_16378.spectralProj_pathGraph_four_alpha`,
  `Papers.arxiv_2308_16378.spectralProj_pathGraph_four_neg_alpha`,
  `Papers.arxiv_2308_16378.spectralProj_pathGraph_four_beta`,
  `Papers.arxiv_2308_16378.spectralProj_pathGraph_four_neg_beta`,
  `Papers.arxiv_2308_16378.rademacherMeasure`, `Papers.arxiv_2308_16378.rademacherMeasure_def`,
  `Papers.arxiv_2308_16378.charFun_rademacherMeasure`,
  `Papers.arxiv_2308_16378.p4Mu1`, `Papers.arxiv_2308_16378.p4Mu1_def`,
  `Papers.arxiv_2308_16378.p4Mu2`, `Papers.arxiv_2308_16378.p4Mu2_def`,
  `Papers.arxiv_2308_16378.p4Mu3`, `Papers.arxiv_2308_16378.p4Mu3_def`,
  `Papers.arxiv_2308_16378.p4ArccosArg`, `Papers.arxiv_2308_16378.p4ArccosArg_def`,
  `Papers.arxiv_2308_16378.p4ArccosArg_mem_Icc`,
  `Papers.arxiv_2308_16378.p4Mu4`, `Papers.arxiv_2308_16378.p4Mu4_def`,
  `Papers.arxiv_2308_16378.p4Measure`, `Papers.arxiv_2308_16378.p4Measure_def`,
  `Papers.arxiv_2308_16378.pathGraph_four_hasUniformAvgMixingWith`,
  `Papers.arxiv_2308_16378.pathGraph_four_indep_sum_hasUniformAvgMixingWith`.

## Source correspondence

Corresponds to `Fourier.tex` (`\label{char}`):
- `\label{propCharacFunc}`: `propCharacFunc`, `propCharacFunc_affine_repaired`,
  `propCharacFunc_affine_rv`, `propCharacFunc_literal_counterexample`.
- `\label{PropDefhatM_R_CharacFunc}`: `avgMixingMatrix_eq_charFun`,
  `avgMixingMatrix_eq_charFun_apply`, `avgMixingMatrix_eq_charFun_grid`, `re_charFun_gaussianReal`.
- `\label{subsecP3gauss}`: `pathGraph_three_gaussian_hasUniformAvgMixingWith`.
- Continuous and Bernoulli uniform-mixing examples on $K_3$:
  `completeGraph_three_gaussian_hasUniformAvgMixingWith`,
  `completeGraph_three_bernoulli_param_mem_unitInterval`,
  `completeGraph_three_bernoulli_hasUniformAvgMixingWith`.
- Uniform average mixing on $P_4$ via 4-fold symmetric discrete convolution:
  `spectralProj_pathGraph_four_alpha`, `spectralProj_pathGraph_four_neg_alpha`,
  `spectralProj_pathGraph_four_beta`, `spectralProj_pathGraph_four_neg_beta`,
  `rademacherMeasure`, `rademacherMeasure_def`, `charFun_rademacherMeasure`,
  `p4Mu1_def`, `p4Mu2_def`, `p4Mu3_def`, `p4ArccosArg_def`, `p4ArccosArg_mem_Icc`, `p4Mu4_def`,
  `p4Measure`, `p4Measure_def`, `pathGraph_four_hasUniformAvgMixingWith`,
  `pathGraph_four_indep_sum_hasUniformAvgMixingWith`.

## Formalization notes

- In `Fourier.tex` (`arXiv:2308.16378v1`), line 24 (Proposition 12, item (iii)), the affine
  transformation formula for characteristic functions is written as
  $\phi_{aR + b}(w) = \mathrm{e}^{\mathrm{i} b}\phi_R(aw)$, omitting the frequency factor $w$ in
  the phase $\mathrm{e}^{\mathrm{i} w b}$. For the continuous standard Gaussian measure
  $\mu = \mathcal{N}(0, 1)$ with $(a, b, w) = (1, \pi / 2, 2)$, the true value
  $\phi_{R + \pi/2}(2) = \mathrm{e}^{\mathrm{i}\pi}\mathrm{e}^{-2} = -\mathrm{e}^{-2}$ has
  imaginary part $0$, whereas $\mathrm{e}^{\mathrm{i}\pi/2}\phi_R(2) = \mathrm{i}\mathrm{e}^{-2}$
  has imaginary part $\mathrm{e}^{-2} > 0$. Formalized by `propCharacFunc_literal_counterexample`
  and repaired in `propCharacFunc_affine_repaired`.
-/

@[expose] public section

open scoped BigOperators ENNReal Matrix NNReal Real unitInterval
open MeasureTheory ProbabilityTheory SimpleGraph

namespace Papers.arxiv_2308_16378

/-! ### 1. Characteristic Function Identities and Affine Erratum Witness -/

section CharacteristicFunctionProperties

/-- Repaired affine scaling law for characteristic functions:
`charFun (μ.map (fun x ↦ a * x + b)) w = Complex.exp (Complex.I * w * b) * charFun μ (a * w)`. -/
theorem propCharacFunc_affine_repaired (μ : Measure ℝ) (a b w : ℝ) :
    charFun (μ.map (fun x ↦ a * x + b)) w =
      Complex.exp (Complex.I * w * b) * charFun μ (a * w) := by
  have hcomp : (fun x : ℝ ↦ a * x + b) = (fun x : ℝ ↦ x + b) ∘ (fun x : ℝ ↦ a * x) := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    charFun_map_add_const b w, charFun_map_mul a w, mul_comm]
  congr 1
  simp only [RCLike.inner_apply, conj_trivial]
  congr 1
  push_cast
  ring

/-- Random-variable form of the affine characteristic-function identity:
`charFun (P.map (fun ω ↦ a * R ω + b)) w` equals
`Complex.exp (Complex.I * w * b) * charFun (P.map R) (a * w)`. -/
theorem propCharacFunc_affine_rv {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {R : Ω → ℝ} (hR : AEMeasurable R P) (a b w : ℝ) :
    charFun (P.map (fun ω ↦ a * R ω + b)) w =
      Complex.exp (Complex.I * w * b) * charFun (P.map R) (a * w) := by
  have hint1 : Continuous fun x : ℝ ↦ Complex.exp ((w : ℂ) * (x : ℂ) * Complex.I) := by
    fun_prop
  have hint2 : Continuous fun x : ℝ ↦
      Complex.exp (((a * w : ℝ) : ℂ) * (x : ℂ) * Complex.I) := by
    fun_prop
  rw [charFun_apply_real, integral_map ((hR.const_mul a).add_const b) hint1.aestronglyMeasurable,
    charFun_apply_real, integral_map hR hint2.aestronglyMeasurable, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
  dsimp only
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Counterexample witnessing the missing factor `w` in the un-repaired affine characteristic
function formula: on the continuous standard Gaussian measure `μ = gaussianReal 0 1` with
`(a, b, w) = (1, Real.pi / 2, 2)`, the left-hand side has imaginary part `0` whereas the
right-hand side has imaginary part `Real.exp (-2) > 0`. -/
theorem propCharacFunc_literal_counterexample :
    let μ : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
    let a : ℝ := 1
    let b : ℝ := Real.pi / 2
    let w : ℝ := 2
    charFun (μ.map (fun x ↦ a * x + b)) w ≠
      Complex.exp (Complex.I * b) * charFun μ (a * w) := by
  intro μ a b w h
  have him := congrArg Complex.im h
  rw [propCharacFunc_affine_repaired μ a b w] at him
  have hexp1 : Complex.I * (w : ℂ) * (b : ℂ) = (Real.pi : ℂ) * Complex.I := by
    dsimp [b, w]; push_cast; ring
  have hexp2 : Complex.I * (b : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    dsimp [b]; push_cast; ring
  rw [hexp1, Complex.exp_pi_mul_I, hexp2, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two] at him
  simp only [neg_mul, one_mul, Complex.neg_im, Complex.mul_im, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    zero_mul, add_zero, mul_one, zero_add] at him
  have h01 : (((0 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I).re = 0 := by simp
  rw [h01, zero_mul, zero_add] at him
  have hval : charFun μ (a * w) = (Real.exp (-2) : ℂ) := by
    dsimp [μ, a, w]
    rw [ProbabilityTheory.charFun_gaussianReal]
    have harg : ((1 * 2 : ℝ) : ℂ) * ((0 : ℝ) : ℂ) * Complex.I -
        ((1 : ℝ≥0) : ℂ) * ((1 * 2 : ℝ) : ℂ) ^ 2 / 2 = ((-2 : ℝ) : ℂ) := by
      push_cast; norm_num
    rw [harg, ← Complex.ofReal_exp]
  rw [hval, Complex.ofReal_im, Complex.ofReal_re, neg_zero] at him
  exact (Real.exp_pos (-2)).ne him

/-- Combined characteristic-function properties: normalization at `0`, unit modulus bound,
conjugation under negation, repaired affine scaling, and multiplicativity for sums of independent
real random variables. -/
theorem propCharacFunc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {R V : Ω → ℝ}
    (hR : AEMeasurable R P) (hV : AEMeasurable V P) (hRV : IndepFun R V P)
    (a b w : ℝ) :
    charFun (P.map R) 0 = 1 ∧ ‖charFun (P.map R) w‖ ≤ 1 ∧
      charFun (P.map R) (-w) = starRingEnd ℂ (charFun (P.map R) w) ∧
      charFun (P.map (fun ω ↦ a * R ω + b)) w =
        Complex.exp (Complex.I * w * b) * charFun (P.map R) (a * w) ∧
      charFun (P.map (fun ω ↦ R ω + V ω)) w =
        charFun (P.map R) w * charFun (P.map V) w := by
  have hPR : IsProbabilityMeasure (P.map R) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hR MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  exact ⟨by simp, norm_charFun_le_one w, charFun_neg w,
    propCharacFunc_affine_rv P hR a b w, congrFun (hRV.charFun_map_fun_add_eq_mul hR hV) w⟩

end CharacteristicFunctionProperties

/-! ### 2. Average Mixing Matrix in Terms of Characteristic Functions -/

section AvgMixingCharacteristicFunction

private lemma isProbabilityMeasure_map_of_aemeasurable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {R : Ω → ℝ} (hR : AEMeasurable R P) :
    IsProbabilityMeasure (P.map R) where
  measure_univ := by
    rw [Measure.map_apply_of_aemeasurable hR MeasurableSet.univ, Set.preimage_univ, measure_univ]

private lemma re_charFun_eq_integral_cos (μ : Measure ℝ) [IsFiniteMeasure μ] (w : ℝ) :
    (charFun μ w).re = ∫ t : ℝ, Real.cos (w * t) ∂μ := by
  rw [charFun_apply_real, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm]
  · congr 1 with t
    rw [← Complex.ofReal_mul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [map_add, Complex.reCLM_apply, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im]
    ring
  · refine Integrable.of_bound (by fun_prop) 1 (ae_of_all μ fun t ↦ ?_)
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]

private lemma sum_ordered_pairs_eq_grid_real {S : Finset ℝ} (f : ℝ → ℝ → ℝ)
    (hsym : ∀ x y, f x y = f y x) :
    ∑ x ∈ S, ∑ y ∈ S, f x y =
      (∑ x ∈ S, f x x) +
        2 * ∑ p ∈ (S ×ˢ S).filter (fun p ↦ p.2 < p.1), f p.1 p.2 := by
  rw [← Finset.sum_product']
  have hsplit : S ×ˢ S =
      ((S ×ˢ S).filter (fun p ↦ p.1 = p.2)) ∪
        ((S ×ˢ S).filter (fun p ↦ p.2 < p.1)) ∪
        ((S ×ˢ S).filter (fun p ↦ p.1 < p.2)) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    rcases lt_trichotomy x y with h | rfl | h <;> tauto
  have hd1 : Disjoint ((S ×ˢ S).filter (fun p ↦ p.1 = p.2))
      ((S ×ˢ S).filter (fun p ↦ p.2 < p.1)) := by
    rw [Finset.disjoint_filter]
    intro p _ h1 h2; linarith
  have hd2 : Disjoint
      (((S ×ˢ S).filter (fun p ↦ p.1 = p.2)) ∪ ((S ×ˢ S).filter (fun p ↦ p.2 < p.1)))
      ((S ×ˢ S).filter (fun p ↦ p.1 < p.2)) := by
    rw [Finset.disjoint_left]
    intro ⟨x, y⟩ h1 h2
    simp only [Finset.mem_union, Finset.mem_filter] at h1 h2
    rcases h1 with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith [h2.2]
  have hdiag : ∑ p ∈ (S ×ˢ S).filter (fun p ↦ p.1 = p.2), f p.1 p.2 = ∑ x ∈ S, f x x := by
    refine Finset.sum_bij (fun p _ ↦ p.1)
      (fun p hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
      (fun p₁ hp₁ p₂ hp₂ h ↦ by
        ext
        · exact h
        · exact (Finset.mem_filter.mp hp₁).2.symm.trans (h.trans (Finset.mem_filter.mp hp₂).2))
      (fun x hx ↦ ⟨(x, x), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hx⟩, rfl⟩, rfl⟩)
      (fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2])
  have hswap : ∑ p ∈ (S ×ˢ S).filter (fun p ↦ p.1 < p.2), f p.1 p.2 =
      ∑ p ∈ (S ×ˢ S).filter (fun p ↦ p.2 < p.1), f p.1 p.2 := by
    refine Finset.sum_bij (fun p _ ↦ (p.2, p.1))
      (fun p hp ↦ by
        obtain ⟨hp', hlt⟩ := Finset.mem_filter.mp hp
        obtain ⟨hx, hy⟩ := Finset.mem_product.mp hp'
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy, hx⟩, hlt⟩)
      (fun p₁ _ p₂ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun p hp ↦ by
        obtain ⟨hp', hlt⟩ := Finset.mem_filter.mp hp
        obtain ⟨hx, hy⟩ := Finset.mem_product.mp hp'
        exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy, hx⟩, hlt⟩, rfl⟩)
      (fun p _ ↦ hsym p.1 p.2)
  conv_lhs => rw [hsplit, Finset.sum_union hd2, Finset.sum_union hd1, hdiag, hswap]
  ring

private lemma avgMixingMatrix_eq_sum_re_charFun_measure {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (μ : Measure ℝ) [IsProbabilityMeasure μ] (u v : V) :
    G.avgMixingMatrix μ u v =
      G.stdAvgMixingMatrix u v +
        2 * ∑ p ∈ (G.spectrumMultiset.toFinset ×ˢ G.spectrumMultiset.toFinset).filter
            (fun p ↦ p.2 < p.1),
          (G.spectralProj p.1 u v * G.spectralProj p.2 u v) * (charFun μ (p.1 - p.2)).re := by
  rw [propDefinAvgMixMat G μ u v]
  simp_rw [re_charFun_eq_integral_cos μ]

private lemma avgMixingMatrix_eq_sum_charFun_grid_measure {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (μ : Measure ℝ) [IsProbabilityMeasure μ] (u v : V) :
    G.avgMixingMatrix μ u v =
      ∑ θ₁ ∈ G.spectrumMultiset.toFinset, ∑ θ₂ ∈ G.spectrumMultiset.toFinset,
        (charFun μ (θ₁ - θ₂)).re * (G.spectralProj θ₁ u v * G.spectralProj θ₂ u v) := by
  rw [avgMixingMatrix_eq_sum_re_charFun_measure G μ u v,
    sum_ordered_pairs_eq_grid_real (S := G.spectrumMultiset.toFinset)
      (fun x y ↦ (charFun μ (x - y)).re * (G.spectralProj x u v * G.spectralProj y u v))
      (fun x y ↦ by
        rw [show x - y = -(y - x) by ring, charFun_neg, Complex.conj_re,
          mul_comm (G.spectralProj x u v)])]
  simp only [sub_self, charFun_zero, probReal_univ, stdAvgMixingMatrix_apply]
  congr 2
  · ext θ; simp
  · refine Finset.sum_congr rfl fun p _ ↦ mul_comm _ _

/-- Expresses `G.avgMixingMatrix (P.map R)` in terms of the real parts of `charFun (P.map R)` at
eigenvalue differences `p.1 - p.2` via Hadamard products of spectral projections. -/
theorem avgMixingMatrix_eq_charFun {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (R : Ω → ℝ) (hR : AEMeasurable R P) :
    G.avgMixingMatrix (P.map R) =
      G.stdAvgMixingMatrix +
        (2 : ℝ) • ∑ p ∈ (G.spectrumMultiset.toFinset ×ˢ G.spectrumMultiset.toFinset).filter
            (fun p ↦ p.2 < p.1),
          (charFun (P.map R) (p.1 - p.2)).re •
            (G.spectralProj p.1).hadamard (G.spectralProj p.2) := by
  have hprob : IsProbabilityMeasure (P.map R) := isProbabilityMeasure_map_of_aemeasurable hR
  ext u v
  rw [avgMixingMatrix_eq_sum_re_charFun_measure G (P.map R) u v]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.hadamard_apply,
    smul_eq_mul]
  congr 2
  refine Finset.sum_congr rfl fun p _ ↦ mul_comm _ _

/-- Entrywise expansion of `G.avgMixingMatrix (P.map R)` in terms of `charFun (P.map R)` at
ordered eigenvalue differences. -/
theorem avgMixingMatrix_eq_charFun_apply {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (R : Ω → ℝ) (hR : AEMeasurable R P) (u v : V) :
    G.avgMixingMatrix (P.map R) u v =
      G.stdAvgMixingMatrix u v +
        2 * ∑ p ∈ (G.spectrumMultiset.toFinset ×ˢ G.spectrumMultiset.toFinset).filter
            (fun p ↦ p.2 < p.1),
          (G.spectralProj p.1 u v * G.spectralProj p.2 u v) *
            (charFun (P.map R) (p.1 - p.2)).re := by
  have hprob : IsProbabilityMeasure (P.map R) := isProbabilityMeasure_map_of_aemeasurable hR
  exact avgMixingMatrix_eq_sum_re_charFun_measure G (P.map R) u v

/-- Full spectral-grid expansion of `G.avgMixingMatrix (P.map R)` in terms of
`charFun (P.map R) (θ₁ - θ₂)`. -/
theorem avgMixingMatrix_eq_charFun_grid {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (R : Ω → ℝ) (hR : AEMeasurable R P) (u v : V) :
    G.avgMixingMatrix (P.map R) u v =
      ∑ θ₁ ∈ G.spectrumMultiset.toFinset, ∑ θ₂ ∈ G.spectrumMultiset.toFinset,
        (charFun (P.map R) (θ₁ - θ₂)).re *
          (G.spectralProj θ₁ u v * G.spectralProj θ₂ u v) := by
  have hprob : IsProbabilityMeasure (P.map R) := isProbabilityMeasure_map_of_aemeasurable hR
  exact avgMixingMatrix_eq_sum_charFun_grid_measure G (P.map R) u v

/-- Real part of the characteristic function of a real Gaussian distribution `gaussianReal m v`
at frequency `w`. -/
theorem re_charFun_gaussianReal (m : ℝ) (v : ℝ≥0) (w : ℝ) :
    (charFun (ProbabilityTheory.gaussianReal m v) w).re =
      Real.cos (w * m) * Real.exp (-((v : ℝ) * w ^ 2 / 2)) := by
  rw [ProbabilityTheory.charFun_gaussianReal]
  have hexp :
      (w : ℂ) * (m : ℂ) * Complex.I - ((v : ℝ) : ℂ) * (w : ℂ) ^ 2 / 2 =
        ((-((v : ℝ) * w ^ 2 / 2) : ℝ) : ℂ) + ((w * m : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hexp, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

end AvgMixingCharacteristicFunction

/-! ### 3. Uniform Average Mixing on `P_3` under Gaussian Distributions -/

section PathThreeGaussian

private lemma charpoly_pathGraph_three :
    ((pathGraph 3).adjMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C (Real.sqrt 2)) *
        (Polynomial.X - Polynomial.C (0 : ℝ)) *
        (Polynomial.X - Polynomial.C (-Real.sqrt 2)) := by
  have hdet : ((pathGraph 3).adjMatrix ℝ).charpoly =
      Polynomial.X * (Polynomial.X ^ 2 - Polynomial.C 2) := by
    rw [Matrix.charpoly, Matrix.det_fin_three]
    simp only [Matrix.charmatrix_apply_eq,
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 3) ≠ 1),
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 3) ≠ 2),
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 3) ≠ 0),
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 3) ≠ 2),
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 3) ≠ 0),
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 3) ≠ 1),
      adjMatrix_apply, pathGraph_adj, Fin.val_zero, Fin.val_one, Fin.val_two, map_ofNat]
    norm_num
    ring
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hfac : Polynomial.X ^ 2 - Polynomial.C (2 : ℝ) =
      (Polynomial.X - Polynomial.C (Real.sqrt 2)) *
        (Polynomial.X - Polynomial.C (-Real.sqrt 2)) := by
    simp only [map_neg]
    ring_nf
    rw [← map_pow, hs2]
  rw [hdet, hfac]
  simp only [map_zero, sub_zero]
  ring

private lemma roots_charpoly_pathGraph_three :
    ((pathGraph 3).adjMatrix ℝ).charpoly.roots =
      {(Real.sqrt 2 : ℝ), (0 : ℝ), (-Real.sqrt 2 : ℝ)} := by
  have hne1 : Polynomial.X - Polynomial.C (Real.sqrt 2) ≠ 0 := Polynomial.X_sub_C_ne_zero _
  have hne2 : Polynomial.X - Polynomial.C (0 : ℝ) ≠ 0 := Polynomial.X_sub_C_ne_zero _
  have hne3 : Polynomial.X - Polynomial.C (-Real.sqrt 2) ≠ 0 := Polynomial.X_sub_C_ne_zero _
  rw [charpoly_pathGraph_three, Polynomial.roots_mul (mul_ne_zero (mul_ne_zero hne1 hne2) hne3),
    Polynomial.roots_mul (mul_ne_zero hne1 hne2), Polynomial.roots_X_sub_C,
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  rfl

private lemma spectrumMultiset_toFinset_pathGraph_three :
    (pathGraph 3).spectrumMultiset.toFinset = {(Real.sqrt 2 : ℝ), (0 : ℝ), (-Real.sqrt 2 : ℝ)} := by
  simp [spectrumMultiset_def, roots_charpoly_pathGraph_three]

private lemma spectralProj_pathGraph_three_sqrt_two (u w : Fin 3) :
    (pathGraph 3).spectralProj (Real.sqrt 2) u w =
      (![(1 : ℝ), Real.sqrt 2, 1] u * ![1, Real.sqrt 2, 1] w) / 4 := by
  have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hs2_neg : Real.sqrt 2 ≠ -Real.sqrt 2 := by
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  have hmult : ((pathGraph 3).adjMatrix ℝ).charpoly.roots.count (Real.sqrt 2) = 1 := by
    rw [roots_charpoly_pathGraph_three]
    simp [hs2, hs2_neg]
  let v : Fin 3 → ℝ := ![1, Real.sqrt 2, 1]
  have hv : v ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  have heig : (pathGraph 3).adjMatrix ℝ *ᵥ v = (Real.sqrt 2 : ℝ) • v := by
    funext i
    fin_cases i <;>
      · simp only [v, Matrix.mulVec, dotProduct, Fin.sum_univ_three, adjMatrix_apply,
          pathGraph_adj, Pi.smul_apply, smul_eq_mul, Fin.val_zero, Fin.val_one, Fin.val_two]
        norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hdot : v ⬝ᵥ v = 4 := by
    simp only [v, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    linarith
  have hproj := (pathGraph 3).spectralProj_apply_of_count_roots_eq_one hmult hv heig u w
  simpa [v, hdot] using hproj

private lemma spectralProj_pathGraph_three_neg_sqrt_two (u w : Fin 3) :
    (pathGraph 3).spectralProj (-Real.sqrt 2) u w =
      (![(1 : ℝ), -Real.sqrt 2, 1] u * ![1, -Real.sqrt 2, 1] w) / 4 := by
  have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hns2 : -Real.sqrt 2 ≠ Real.sqrt 2 := by
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  have hmult : ((pathGraph 3).adjMatrix ℝ).charpoly.roots.count (-Real.sqrt 2) = 1 := by
    rw [roots_charpoly_pathGraph_three]
    simp [hs2, hns2]
  let v : Fin 3 → ℝ := ![1, -Real.sqrt 2, 1]
  have hv : v ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  have heig : (pathGraph 3).adjMatrix ℝ *ᵥ v = (-Real.sqrt 2 : ℝ) • v := by
    funext i
    fin_cases i <;>
      · simp only [v, Matrix.mulVec, dotProduct, Fin.sum_univ_three, adjMatrix_apply,
          pathGraph_adj, Pi.smul_apply, smul_eq_mul, Fin.val_zero, Fin.val_one, Fin.val_two]
        norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hdot : v ⬝ᵥ v = 4 := by
    simp only [v, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    linarith
  have hproj := (pathGraph 3).spectralProj_apply_of_count_roots_eq_one hmult hv heig u w
  simpa [v, hdot] using hproj

private lemma spectralProj_pathGraph_three_zero_apply (u w : Fin 3) :
    (pathGraph 3).spectralProj 0 u w =
      (![(1 : ℝ), 0, -1] u * ![1, 0, -1] w) / 2 := by
  have hmult : ((pathGraph 3).adjMatrix ℝ).charpoly.roots.count (0 : ℝ) = 1 := by
    have hs2 : (0 : ℝ) ≠ Real.sqrt 2 := by
      linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
    have hns2 : (0 : ℝ) ≠ -Real.sqrt 2 := by
      linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
    rw [roots_charpoly_pathGraph_three]
    simp [hs2, hns2]
  let v : Fin 3 → ℝ := ![1, 0, -1]
  have hv : v ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  have heig : (pathGraph 3).adjMatrix ℝ *ᵥ v = (0 : ℝ) • v := by
    funext i
    fin_cases i <;>
      · simp only [v, Matrix.mulVec, dotProduct, Fin.sum_univ_three, adjMatrix_apply,
          pathGraph_adj, Pi.smul_apply, smul_eq_mul, Fin.val_zero, Fin.val_one, Fin.val_two]
        norm_num
  have hdot : v ⬝ᵥ v = 2 := by
    simp [v, dotProduct, Fin.sum_univ_three]
    norm_num
  have hproj := (pathGraph 3).spectralProj_apply_of_count_roots_eq_one hmult hv heig u w
  simpa [v, hdot] using hproj

/-- Positivity of the Gaussian variance parameter `(1 / 4) * log 3` for uniform average mixing
on `P_3`. -/
theorem quarter_log_three_pos : 0 < (1 / 4 : ℝ) * Real.log 3 := by
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  positivity

/-- For every integer `k : ℤ`, sampling the continuous-time quantum walk on `P_3` from the
Gaussian distribution with mean `π / (2 √2) + k π / √2` and variance `(1 / 4) log 3 > 0` yields
uniform average mixing. -/
theorem pathGraph_three_gaussian_hasUniformAvgMixingWith (k : ℤ) :
    let m : ℝ := Real.pi / (2 * Real.sqrt 2) + (k : ℝ) * Real.pi / Real.sqrt 2
    let v : ℝ≥0 := ((1 / 4 : ℝ) * Real.log 3).toNNReal
    (pathGraph 3).HasUniformAvgMixingWith (ProbabilityTheory.gaussianReal m v) := by
  intro m v
  rw [hasUniformAvgMixingWith_def]
  have hs2_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hv_coe : (v : ℝ) = (1 / 4 : ℝ) * Real.log 3 :=
    Real.coe_toNNReal _ quarter_log_three_pos.le
  have hchar_s2 :
      (charFun (ProbabilityTheory.gaussianReal m v) (Real.sqrt 2)).re = 0 := by
    rw [re_charFun_gaussianReal]
    have harg : Real.sqrt 2 * m = Real.pi / 2 + (k : ℝ) * Real.pi := by
      dsimp [m]
      field_simp [hs2_ne]
    rw [harg, Real.cos_add, Real.cos_pi_div_two, Real.sin_int_mul_pi]
    ring
  have hchar_ns2 :
      (charFun (ProbabilityTheory.gaussianReal m v) (-Real.sqrt 2)).re = 0 := by
    rw [charFun_neg, Complex.conj_re, hchar_s2]
  have hchar_2s2 :
      (charFun (ProbabilityTheory.gaussianReal m v) (2 * Real.sqrt 2)).re = -1 / 3 := by
    rw [re_charFun_gaussianReal]
    have harg : 2 * Real.sqrt 2 * m = Real.pi + ((2 * k : ℤ) : ℝ) * Real.pi := by
      dsimp [m]
      push_cast
      field_simp [hs2_ne]
    have hcos : Real.cos (2 * Real.sqrt 2 * m) = -1 := by
      rw [harg, Real.cos_add, Real.cos_pi, Real.sin_pi,
        show ((2 * k : ℤ) : ℝ) * Real.pi = (k : ℝ) * (2 * Real.pi) by push_cast; ring,
        Real.cos_int_mul_two_pi]
      ring
    have hexp_arg : -((v : ℝ) * (2 * Real.sqrt 2) ^ 2 / 2) = -Real.log 3 := by
      rw [hv_coe, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, hs2_sq]
      ring
    rw [hcos, hexp_arg, Real.exp_neg, Real.exp_log (by norm_num)]
    ring
  have hchar_n2s2 :
      (charFun (ProbabilityTheory.gaussianReal m v) (-2 * Real.sqrt 2)).re = -1 / 3 := by
    rw [show (-2 : ℝ) * Real.sqrt 2 = -(2 * Real.sqrt 2) by ring, charFun_neg, Complex.conj_re,
      hchar_2s2]
  have hdiff1 : Real.sqrt 2 - -Real.sqrt 2 = 2 * Real.sqrt 2 := by ring
  have hdiff2 : -Real.sqrt 2 - Real.sqrt 2 = -2 * Real.sqrt 2 := by ring
  have hne1 : (Real.sqrt 2 : ℝ) ∉ ({(0 : ℝ), -Real.sqrt 2} : Finset ℝ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hs2_ne, by linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]⟩
  have hne2 : (0 : ℝ) ∉ ({-Real.sqrt 2} : Finset ℝ) := by
    simp only [Finset.mem_singleton]
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  have hs2_pow4 : Real.sqrt 2 ^ 4 = 4 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hs2_sq]
    norm_num
  intro u w
  rw [avgMixingMatrix_eq_sum_charFun_grid_measure (pathGraph 3)
        (ProbabilityTheory.gaussianReal m v) u w,
    spectrumMultiset_toFinset_pathGraph_three]
  simp only [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_singleton,
    sub_self, charFun_zero, probReal_univ, Complex.ofReal_re, sub_zero, zero_sub, neg_neg]
  rw [hdiff1, hdiff2, hchar_s2, hchar_ns2, hchar_2s2, hchar_n2s2]
  simp only [spectralProj_pathGraph_three_sqrt_two, spectralProj_pathGraph_three_zero_apply,
    spectralProj_pathGraph_three_neg_sqrt_two]
  fin_cases u, w
  all_goals (dsimp; simp only [Fintype.card_fin]; ring_nf)
  all_goals try rw [hs2_sq]
  all_goals try rw [hs2_pow4]
  all_goals norm_num

end PathThreeGaussian

/-! ### 4. Uniform Average Mixing on `K_3` under Gaussian and Bernoulli Distributions -/

section CompleteThreeExamples

private lemma charpoly_top_fin_three :
    ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C (2 : ℝ)) *
        ((Polynomial.X - Polynomial.C (-1 : ℝ)) * (Polynomial.X - Polynomial.C (-1 : ℝ))) := by
  rw [charpoly_adjMatrix_top (V := Fin 3) ℝ]
  simp only [Fintype.card_fin, Nat.add_one_sub_one, Nat.cast_ofNat, map_ofNat, map_neg, map_one,
    sub_neg_eq_add, sq]

private lemma roots_charpoly_top_fin_three :
    ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ).charpoly.roots =
      {(2 : ℝ), (-1 : ℝ), (-1 : ℝ)} := by
  have hne2 : Polynomial.X - Polynomial.C (2 : ℝ) ≠ 0 := Polynomial.X_sub_C_ne_zero _
  have hne1 : Polynomial.X - Polynomial.C (-1 : ℝ) ≠ 0 := Polynomial.X_sub_C_ne_zero _
  rw [charpoly_top_fin_three, Polynomial.roots_mul (mul_ne_zero hne2 (mul_ne_zero hne1 hne1)),
    Polynomial.roots_mul (mul_ne_zero hne1 hne1), Polynomial.roots_X_sub_C,
    Polynomial.roots_X_sub_C]
  rfl

private lemma spectrumMultiset_toFinset_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).spectrumMultiset.toFinset = {(2 : ℝ), (-1 : ℝ)} := by
  rw [spectrumMultiset_def, roots_charpoly_top_fin_three]
  ext x
  simp

private lemma spectralProj_top_fin_three_two (u w : Fin 3) :
    (⊤ : SimpleGraph (Fin 3)).spectralProj 2 u w = 1 / 3 := by
  have hmult : ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ).charpoly.roots.count (2 : ℝ) = 1 := by
    rw [roots_charpoly_top_fin_three]
    have hne : (2 : ℝ) ≠ -1 := by linarith
    simp [hne]
  let v : Fin 3 → ℝ := fun _ ↦ 1
  have hv : v ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  have heig : (⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ *ᵥ v = (2 : ℝ) • v := by
    funext i
    fin_cases i <;>
      · simp only [v, Matrix.mulVec, dotProduct, Fin.sum_univ_three, adjMatrix_apply,
          top_adj, Pi.smul_apply, smul_eq_mul]
        norm_num
  have hdot : v ⬝ᵥ v = 3 := by
    simp [v, dotProduct]
  have hproj := (⊤ : SimpleGraph (Fin 3)).spectralProj_apply_of_count_roots_eq_one hmult hv heig u w
  simpa [v, hdot] using hproj

private lemma spectralProj_top_fin_three_neg_one (u w : Fin 3) :
    (⊤ : SimpleGraph (Fin 3)).spectralProj (-1) u w = (if u = w then 1 else 0) - 1 / 3 := by
  have hsum := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M u w)
    (⊤ : SimpleGraph (Fin 3)).sum_spectralProj_eq_one
  have hroots : ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ).charpoly.roots.toFinset =
      {(2 : ℝ), (-1 : ℝ)} := by
    rw [← spectrumMultiset_def, spectrumMultiset_toFinset_top_fin_three]
  have hne : (2 : ℝ) ∉ ({(-1 : ℝ)} : Finset ℝ) := by simp; linarith
  rw [hroots, Finset.sum_insert hne,
    Finset.sum_singleton, Matrix.add_apply, spectralProj_top_fin_three_two] at hsum
  by_cases huw : u = w
  · subst huw
    simp only [Matrix.one_apply_eq, ↓reduceIte] at hsum ⊢
    linarith
  · simp only [Matrix.one_apply_ne huw, huw, ↓reduceIte] at hsum ⊢
    linarith

private lemma completeGraph_three_hasUniformAvgMixingWith_iff
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (⊤ : SimpleGraph (Fin 3)).HasUniformAvgMixingWith μ ↔ (charFun μ 3).re = -1 / 2 := by
  rw [hasUniformAvgMixingWith_def]
  have hchar_neg : (charFun μ (-3)).re = (charFun μ 3).re := by
    rw [charFun_neg, Complex.conj_re]
  have hgrid : ∀ u w : Fin 3,
      (⊤ : SimpleGraph (Fin 3)).avgMixingMatrix μ u w =
        ((1 / 3 : ℝ) * (1 / 3 : ℝ) +
          ((if u = w then (1 : ℝ) else 0) - 1 / 3) * ((if u = w then (1 : ℝ) else 0) - 1 / 3)) +
          2 * ((1 / 3 : ℝ) * ((if u = w then (1 : ℝ) else 0) - 1 / 3)) * (charFun μ 3).re := by
    intro u w
    rw [avgMixingMatrix_eq_sum_charFun_grid_measure (⊤ : SimpleGraph (Fin 3)) μ u w,
      spectrumMultiset_toFinset_top_fin_three]
    have hne : (2 : ℝ) ∉ ({(-1 : ℝ)} : Finset ℝ) := by simp; linarith
    rw [Finset.sum_insert hne, Finset.sum_singleton,
      Finset.sum_insert hne, Finset.sum_singleton,
      Finset.sum_insert hne, Finset.sum_singleton]
    simp only [sub_self, charFun_zero, probReal_univ, Complex.ofReal_re,
      show (2 : ℝ) - -1 = 3 by norm_num, show (-1 : ℝ) - 2 = -3 by norm_num, hchar_neg,
      spectralProj_top_fin_three_two, spectralProj_top_fin_three_neg_one]
    ring
  constructor
  · intro h
    have h00 := h 0 0
    rw [hgrid 0 0] at h00
    simp only [↓reduceIte, Fintype.card_fin, Nat.cast_ofNat] at h00
    linarith
  · intro hc u w
    rw [hgrid u w, hc]
    by_cases huw : u = w
    · subst huw
      simp only [↓reduceIte, Fintype.card_fin, Nat.cast_ofNat]
      norm_num
    · simp only [huw, ↓reduceIte, Fintype.card_fin, Nat.cast_ofNat]
      norm_num

/-- Positivity of the Gaussian variance parameter `(2 / 9) * log 2` for uniform average mixing
on `K_3`. -/
theorem two_ninths_log_two_pos : 0 < (2 / 9 : ℝ) * Real.log 2 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  positivity

/-- For every integer `k : ℤ`, sampling the continuous-time quantum walk on `K_3` from the
Gaussian distribution with mean `π / 3 + 2 k π / 3` and variance `(2 / 9) log 2 > 0` yields
uniform average mixing. -/
theorem completeGraph_three_gaussian_hasUniformAvgMixingWith (k : ℤ) :
    let m : ℝ := Real.pi / 3 + 2 * (k : ℝ) * Real.pi / 3
    let v : ℝ≥0 := ((2 / 9 : ℝ) * Real.log 2).toNNReal
    (⊤ : SimpleGraph (Fin 3)).HasUniformAvgMixingWith (ProbabilityTheory.gaussianReal m v) := by
  intro m v
  rw [completeGraph_three_hasUniformAvgMixingWith_iff, re_charFun_gaussianReal]
  have hv_coe : (v : ℝ) = (2 / 9 : ℝ) * Real.log 2 :=
    Real.coe_toNNReal _ two_ninths_log_two_pos.le
  have harg : 3 * m = Real.pi + (k : ℝ) * (2 * Real.pi) := by
    dsimp [m]
    ring
  have hcos : Real.cos (3 * m) = -1 := by
    rw [harg, Real.cos_add, Real.cos_pi, Real.sin_pi, Real.cos_int_mul_two_pi]
    ring
  have hexp_arg : -((v : ℝ) * 3 ^ 2 / 2) = -Real.log 2 := by
    rw [hv_coe]
    ring
  rw [hcos, hexp_arg, Real.exp_neg, Real.exp_log (by norm_num)]
  ring

private lemma cos_three_le_neg_half : Real.cos 3 ≤ -1 / 2 := by
  have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hcos : Real.cos 3 ≤ Real.cos (2 * Real.pi / 3) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hpi3.le (by linarith)
  have hval : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
    ring
  linarith

/-- The Bernoulli success probability `p₀ = 3 / (2 * (1 - cos 3))` for uniform average mixing on
`K_3` lies in `[0, 1]`. -/
theorem completeGraph_three_bernoulli_param_mem_unitInterval :
    let p0 : ℝ := 3 / (2 * (1 - Real.cos 3))
    0 ≤ p0 ∧ p0 ≤ 1 := by
  intro p0
  have hcos : Real.cos 3 ≤ -1 / 2 := cos_three_le_neg_half
  have hden : 3 ≤ 2 * (1 - Real.cos 3) := by linarith
  have hpos : 0 < 2 * (1 - Real.cos 3) := by linarith
  refine ⟨div_nonneg (by norm_num) hpos.le, ?_⟩
  rw [div_le_one hpos]
  exact hden

/-- Sampling the continuous-time quantum walk on `K_3` from `Ber(1, 0, p)` with
`p = 3 / (2 * (1 - cos 3))` yields uniform average mixing. -/
theorem completeGraph_three_bernoulli_hasUniformAvgMixingWith :
    let p0 : ℝ := 3 / (2 * (1 - Real.cos 3))
    let p : unitInterval :=
      ⟨p0, completeGraph_three_bernoulli_param_mem_unitInterval.1,
        completeGraph_three_bernoulli_param_mem_unitInterval.2⟩
    (⊤ : SimpleGraph (Fin 3)).HasUniformAvgMixingWith
      (ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p) := by
  intro p0 p
  rw [completeGraph_three_hasUniformAvgMixingWith_iff,
    TauCeti.Probability.charFun_bernoulliMeasure]
  have hre :
      (1 - (p : ℂ) + (p : ℂ) * Complex.exp (Complex.I * ((3 : ℝ) : ℂ))).re =
        1 - (p : ℝ) + (p : ℝ) * Real.cos 3 := by
    rw [show Complex.I * ((3 : ℝ) : ℂ) = ((3 : ℝ) : ℂ) * Complex.I by ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
      Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hre]
  have hne : 1 - Real.cos 3 ≠ 0 := by linarith [cos_three_le_neg_half]
  change 1 - p0 + p0 * Real.cos 3 = -1 / 2
  dsimp [p0]
  field_simp [hne]
  ring

end CompleteThreeExamples

/-! ### 5. Uniform Average Mixing on `P_4` via 4-Fold Symmetric Discrete Convolution -/

section PathFourConvolution

/-- Positive golden-ratio eigenvalue `α = (1 + √5) / 2` of `P_4`. -/
noncomputable def p4Alpha : ℝ := (1 + Real.sqrt 5) / 2

/-- Negative golden-ratio conjugate eigenvalue `β = (1 - √5) / 2` of `P_4`. -/
noncomputable def p4Beta : ℝ := (1 - Real.sqrt 5) / 2

/-- Definitional unfolding of `p4Alpha`. -/
theorem p4Alpha_def : p4Alpha = (1 + Real.sqrt 5) / 2 := rfl

/-- Definitional unfolding of `p4Beta`. -/
theorem p4Beta_def : p4Beta = (1 - Real.sqrt 5) / 2 := rfl

private lemma p4Alpha_sq : p4Alpha ^ 2 = p4Alpha + 1 := by
  rw [p4Alpha_def]
  ring_nf
  rw [Real.sq_sqrt (by norm_num)]
  ring

private lemma p4Beta_sq : p4Beta ^ 2 = p4Beta + 1 := by
  rw [p4Beta_def]
  ring_nf
  rw [Real.sq_sqrt (by norm_num)]
  ring

private lemma p4Alpha_add_p4Beta : p4Alpha + p4Beta = 1 := by
  rw [p4Alpha_def, p4Beta_def]
  ring

private lemma p4Alpha_sub_p4Beta : p4Alpha - p4Beta = Real.sqrt 5 := by
  rw [p4Alpha_def, p4Beta_def]
  ring

private lemma p4Alpha_mul_p4Beta : p4Alpha * p4Beta = -1 := by
  rw [p4Alpha_def, p4Beta_def]
  ring_nf
  rw [Real.sq_sqrt (by norm_num)]
  ring

private lemma sqrt_five_gt_two : 2 < Real.sqrt 5 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma sqrt_five_lt_nine_fourths : Real.sqrt 5 < 9 / 4 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 4)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma p4Alpha_ne_zero : p4Alpha ≠ 0 := by
  rw [p4Alpha_def]
  linarith [sqrt_five_gt_two]

private lemma p4Beta_ne_zero : p4Beta ≠ 0 := by
  rw [p4Beta_def]
  linarith [sqrt_five_gt_two]

private lemma charpoly_pathGraph_four :
    ((pathGraph 4).adjMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C p4Alpha) *
        (Polynomial.X - Polynomial.C (-p4Alpha)) *
        (Polynomial.X - Polynomial.C p4Beta) *
        (Polynomial.X - Polynomial.C (-p4Beta)) := by
  have hdet : ((pathGraph 4).adjMatrix ℝ).charpoly =
      Polynomial.X ^ 4 - 3 * Polynomial.X ^ 2 + 1 := by
    rw [Matrix.charpoly, Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.charmatrix_apply,
      Matrix.diagonal_apply, adjMatrix_apply, pathGraph_adj, Fin.succAbove]
    norm_num
    ring
  rw [hdet]
  have hsum_sq : p4Alpha ^ 2 + p4Beta ^ 2 = 3 := by
    rw [p4Alpha_sq, p4Beta_sq]
    linarith [p4Alpha_add_p4Beta]
  have hprod_sq : p4Alpha ^ 2 * p4Beta ^ 2 = 1 := by
    rw [← mul_pow, p4Alpha_mul_p4Beta]
    norm_num
  have hpoly :
      (Polynomial.X - Polynomial.C p4Alpha) * (Polynomial.X - Polynomial.C (-p4Alpha)) *
        (Polynomial.X - Polynomial.C p4Beta) * (Polynomial.X - Polynomial.C (-p4Beta)) =
      Polynomial.X ^ 4 - Polynomial.C (p4Alpha ^ 2 + p4Beta ^ 2) * Polynomial.X ^ 2 +
        Polynomial.C (p4Alpha ^ 2 * p4Beta ^ 2) := by
    simp only [map_neg, map_add, map_mul, map_pow]
    ring
  rw [hpoly, hsum_sq, hprod_sq]
  simp only [map_ofNat, map_one]

private lemma roots_charpoly_pathGraph_four :
    ((pathGraph 4).adjMatrix ℝ).charpoly.roots =
      {p4Alpha, -p4Alpha, p4Beta, -p4Beta} := by
  have h1 : Polynomial.X - Polynomial.C p4Alpha ≠ 0 := Polynomial.X_sub_C_ne_zero _
  have h2 : Polynomial.X - Polynomial.C (-p4Alpha) ≠ 0 := Polynomial.X_sub_C_ne_zero _
  have h3 : Polynomial.X - Polynomial.C p4Beta ≠ 0 := Polynomial.X_sub_C_ne_zero _
  have h4 : Polynomial.X - Polynomial.C (-p4Beta) ≠ 0 := Polynomial.X_sub_C_ne_zero _
  rw [charpoly_pathGraph_four,
    Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4),
    Polynomial.roots_mul (mul_ne_zero (mul_ne_zero h1 h2) h3),
    Polynomial.roots_mul (mul_ne_zero h1 h2),
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  rfl

private lemma spectrumMultiset_toFinset_pathGraph_four :
    (pathGraph 4).spectrumMultiset.toFinset = {p4Alpha, -p4Alpha, p4Beta, -p4Beta} := by
  simp [spectrumMultiset_def, roots_charpoly_pathGraph_four]

private lemma spectralProj_pathGraph_four_of_sq_eq {θ : ℝ} (hsq : θ ^ 2 = θ + 1)
    (hmult : ((pathGraph 4).adjMatrix ℝ).charpoly.roots.count θ = 1) :
    (pathGraph 4).spectralProj θ =
      Matrix.of fun i j : Fin 4 ↦
        (![1, θ, θ, 1] i * ![1, θ, θ, 1] j) * ((3 - θ) / 10) := by
  let v : Fin 4 → ℝ := ![1, θ, θ, 1]
  have hv : v ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  have heig : (pathGraph 4).adjMatrix ℝ *ᵥ v = θ • v := by
    funext i
    fin_cases i
    all_goals
      simp only [v, Matrix.mulVec, dotProduct, Fin.sum_univ_four, adjMatrix_apply,
        pathGraph_adj, Pi.smul_apply, smul_eq_mul, Fin.val_zero, Fin.val_one]
      dsimp
      norm_num
    all_goals
      ring_nf
      linarith
  have hdot : v ⬝ᵥ v = 2 * θ + 4 := by
    simp only [v, dotProduct, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    linarith
  have hinv : (2 * θ + 4)⁻¹ = (3 - θ) / 10 := by
    have hprod : (2 * θ + 4) * ((3 - θ) / 10) = 1 := by
      have h1 : (2 * θ + 4) * (3 - θ) = 10 := by linarith
      linarith
    exact inv_eq_of_mul_eq_one_right hprod
  ext u w
  rw [(pathGraph 4).spectralProj_apply_of_count_roots_eq_one hmult hv heig u w,
    hdot, div_eq_mul_inv, hinv, Matrix.of_apply]

private lemma spectralProj_pathGraph_four_neg_of_sq_eq {θ : ℝ} (hsq : θ ^ 2 = θ + 1)
    (hmult : ((pathGraph 4).adjMatrix ℝ).charpoly.roots.count (-θ) = 1) :
    (pathGraph 4).spectralProj (-θ) =
      Matrix.of fun i j : Fin 4 ↦
        (![1, -θ, θ, -1] i * ![1, -θ, θ, -1] j) * ((3 - θ) / 10) := by
  let v : Fin 4 → ℝ := ![1, -θ, θ, -1]
  have hv : v ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  have heig : (pathGraph 4).adjMatrix ℝ *ᵥ v = (-θ) • v := by
    funext i
    fin_cases i
    all_goals
      simp only [v, Matrix.mulVec, dotProduct, Fin.sum_univ_four, adjMatrix_apply,
        pathGraph_adj, Pi.smul_apply, smul_eq_mul, Fin.val_zero, Fin.val_one]
      dsimp
      norm_num
    all_goals
      ring_nf
      linarith
  have hdot : v ⬝ᵥ v = 2 * θ + 4 := by
    simp only [v, dotProduct, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    linarith
  have hinv : (2 * θ + 4)⁻¹ = (3 - θ) / 10 := by
    have hprod : (2 * θ + 4) * ((3 - θ) / 10) = 1 := by
      have h1 : (2 * θ + 4) * (3 - θ) = 10 := by linarith
      linarith
    exact inv_eq_of_mul_eq_one_right hprod
  ext u w
  rw [(pathGraph 4).spectralProj_apply_of_count_roots_eq_one hmult hv heig u w,
    hdot, div_eq_mul_inv, hinv, Matrix.of_apply]

private lemma count_roots_pathGraph_four_alpha :
    ((pathGraph 4).adjMatrix ℝ).charpoly.roots.count p4Alpha = 1 := by
  rw [roots_charpoly_pathGraph_four]
  have h1 : p4Alpha ≠ -p4Alpha := by linarith [p4Alpha_def, sqrt_five_gt_two]
  have h2 : p4Alpha ≠ p4Beta := by linarith [p4Alpha_sub_p4Beta, sqrt_five_gt_two]
  have h3 : p4Alpha ≠ -p4Beta := by
    rw [p4Alpha_def, p4Beta_def]
    linarith [sqrt_five_gt_two]
  simp [h1, h2, h3]

private lemma count_roots_pathGraph_four_neg_alpha :
    ((pathGraph 4).adjMatrix ℝ).charpoly.roots.count (-p4Alpha) = 1 := by
  rw [roots_charpoly_pathGraph_four]
  have h1 : -p4Alpha ≠ p4Alpha := by linarith [p4Alpha_def, sqrt_five_gt_two]
  have h2 : -p4Alpha ≠ p4Beta := by
    rw [p4Alpha_def, p4Beta_def]
    linarith [sqrt_five_gt_two]
  have h3 : -p4Alpha ≠ -p4Beta := by linarith [p4Alpha_sub_p4Beta, sqrt_five_gt_two]
  simp [h1, h2, h3]

private lemma count_roots_pathGraph_four_beta :
    ((pathGraph 4).adjMatrix ℝ).charpoly.roots.count p4Beta = 1 := by
  rw [roots_charpoly_pathGraph_four]
  have h1 : p4Beta ≠ p4Alpha := by linarith [p4Alpha_sub_p4Beta, sqrt_five_gt_two]
  have h2 : p4Beta ≠ -p4Alpha := by
    rw [p4Alpha_def, p4Beta_def]
    linarith [sqrt_five_gt_two]
  have h3 : p4Beta ≠ -p4Beta := by linarith [p4Beta_def, sqrt_five_gt_two]
  simp [h1, h2, h3]

private lemma count_roots_pathGraph_four_neg_beta :
    ((pathGraph 4).adjMatrix ℝ).charpoly.roots.count (-p4Beta) = 1 := by
  rw [roots_charpoly_pathGraph_four]
  have h1 : -p4Beta ≠ p4Alpha := by
    rw [p4Alpha_def, p4Beta_def]
    linarith [sqrt_five_gt_two]
  have h2 : -p4Beta ≠ -p4Alpha := by linarith [p4Alpha_sub_p4Beta, sqrt_five_gt_two]
  have h3 : -p4Beta ≠ p4Beta := by linarith [p4Beta_def, sqrt_five_gt_two]
  simp [h1, h2, h3]

/-- Exact orthogonal spectral projector `E_α` of `P_4` for `α = (1 + √5) / 2`. -/
theorem spectralProj_pathGraph_four_alpha :
    (pathGraph 4).spectralProj p4Alpha =
      Matrix.of fun i j : Fin 4 ↦
        (![1, p4Alpha, p4Alpha, 1] i * ![1, p4Alpha, p4Alpha, 1] j) * ((3 - p4Alpha) / 10) :=
  spectralProj_pathGraph_four_of_sq_eq p4Alpha_sq count_roots_pathGraph_four_alpha

/-- Exact orthogonal spectral projector `E_{-α}` of `P_4` for `-α = -(1 + √5) / 2`. -/
theorem spectralProj_pathGraph_four_neg_alpha :
    (pathGraph 4).spectralProj (-p4Alpha) =
      Matrix.of fun i j : Fin 4 ↦
        (![1, -p4Alpha, p4Alpha, -1] i * ![1, -p4Alpha, p4Alpha, -1] j) *
          ((3 - p4Alpha) / 10) :=
  spectralProj_pathGraph_four_neg_of_sq_eq p4Alpha_sq count_roots_pathGraph_four_neg_alpha

/-- Exact orthogonal spectral projector `E_β` of `P_4` for `β = (1 - √5) / 2`. -/
theorem spectralProj_pathGraph_four_beta :
    (pathGraph 4).spectralProj p4Beta =
      Matrix.of fun i j : Fin 4 ↦
        (![1, p4Beta, p4Beta, 1] i * ![1, p4Beta, p4Beta, 1] j) * ((3 - p4Beta) / 10) :=
  spectralProj_pathGraph_four_of_sq_eq p4Beta_sq count_roots_pathGraph_four_beta

/-- Exact orthogonal spectral projector `E_{-β}` of `P_4` for `-β = -(1 - √5) / 2`. -/
theorem spectralProj_pathGraph_four_neg_beta :
    (pathGraph 4).spectralProj (-p4Beta) =
      Matrix.of fun i j : Fin 4 ↦
        (![1, -p4Beta, p4Beta, -1] i * ![1, -p4Beta, p4Beta, -1] j) * ((3 - p4Beta) / 10) :=
  spectralProj_pathGraph_four_neg_of_sq_eq p4Beta_sq count_roots_pathGraph_four_neg_beta

/-- Symmetric discrete two-point measure `(1 / 2) • δ_{-a} + (1 / 2) • δ_a` on `ℝ`, constructed
via `ProbabilityTheory.bernoulliMeasure (-a) a (1 / 2 : unitInterval)`. -/
noncomputable def rademacherMeasure (a : ℝ) : Measure ℝ :=
  ProbabilityTheory.bernoulliMeasure (-a) a ⟨1 / 2, by norm_num, by norm_num⟩

/-- Definitional unfolding of `rademacherMeasure`. -/
theorem rademacherMeasure_def (a : ℝ) :
    rademacherMeasure a =
      ProbabilityTheory.bernoulliMeasure (-a) a ⟨1 / 2, by norm_num, by norm_num⟩ := rfl

instance instIsProbabilityMeasureRademacherMeasure (a : ℝ) :
    IsProbabilityMeasure (rademacherMeasure a) := by
  rw [rademacherMeasure_def]
  infer_instance

/-- The characteristic function of `rademacherMeasure a` at `s` is `Real.cos (a * s)`. -/
@[simp, grind =]
theorem charFun_rademacherMeasure (a s : ℝ) :
    charFun (rademacherMeasure a) s = (Real.cos (a * s) : ℂ) := by
  rw [rademacherMeasure_def, charFun_apply_real, integral_bernoulliMeasure]
  have h1 : Complex.exp ((s : ℂ) * (a : ℂ) * Complex.I) =
      (Real.cos (a * s) : ℂ) + (Real.sin (a * s) : ℂ) * Complex.I := by
    rw [show (s : ℂ) * (a : ℂ) * Complex.I = ((a * s : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have h2 : Complex.exp ((s : ℂ) * -(a : ℂ) * Complex.I) =
      (Real.cos (a * s) : ℂ) - (Real.sin (a * s) : ℂ) * Complex.I := by
    rw [show (s : ℂ) * -(a : ℂ) * Complex.I = ((-(a * s) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  simp only [Complex.ofReal_neg]
  rw [h1, h2]
  simp
  ring

/-- First step-time parameter `μ₁ = π / (4 α)` for uniform average mixing on `P_4`. -/
noncomputable def p4Mu1 : ℝ := Real.pi / (4 * p4Alpha)

/-- Definitional expansion of `p4Mu1`. -/
theorem p4Mu1_def : p4Mu1 = Real.pi / (4 * p4Alpha) := rfl

/-- Second step-time parameter `μ₂ = π / (4 β)` for uniform average mixing on `P_4`. -/
noncomputable def p4Mu2 : ℝ := Real.pi / (4 * p4Beta)

/-- Definitional expansion of `p4Mu2`. -/
theorem p4Mu2_def : p4Mu2 = Real.pi / (4 * p4Beta) := rfl

/-- Third step-time parameter `μ₃ = π / (2 (α + β))` for uniform average mixing on `P_4`. -/
noncomputable def p4Mu3 : ℝ := Real.pi / (2 * (p4Alpha + p4Beta))

/-- Definitional expansion of `p4Mu3`. -/
theorem p4Mu3_def : p4Mu3 = Real.pi / (2 * (p4Alpha + p4Beta)) := rfl

/-- Argument of `Real.arccos` defining the fourth step-time parameter `μ₄` on `P_4`. -/
noncomputable def p4ArccosArg : ℝ :=
  -1 / 4 /
    (Real.cos ((p4Alpha - p4Beta) * Real.pi / (4 * p4Alpha)) *
      Real.cos ((p4Alpha - p4Beta) * Real.pi / (4 * p4Beta)) *
      Real.cos ((p4Alpha - p4Beta) * Real.pi / (2 * (p4Alpha + p4Beta))))

/-- Definitional expansion of `p4ArccosArg`. -/
theorem p4ArccosArg_def :
    p4ArccosArg =
      -1 / 4 /
        (Real.cos ((p4Alpha - p4Beta) * Real.pi / (4 * p4Alpha)) *
          Real.cos ((p4Alpha - p4Beta) * Real.pi / (4 * p4Beta)) *
          Real.cos ((p4Alpha - p4Beta) * Real.pi / (2 * (p4Alpha + p4Beta)))) := rfl

/-- Fourth step-time parameter `μ₄` for uniform average mixing on `P_4`. -/
noncomputable def p4Mu4 : ℝ := (1 / (p4Alpha - p4Beta)) * Real.arccos p4ArccosArg

/-- Definitional expansion of `p4Mu4`. -/
theorem p4Mu4_def : p4Mu4 = (1 / (p4Alpha - p4Beta)) * Real.arccos p4ArccosArg := rfl

/-- Four-fold symmetric discrete convolution measure yielding uniform average mixing on `P_4`. -/
noncomputable def p4Measure : Measure ℝ :=
  ((rademacherMeasure p4Mu1).conv (rademacherMeasure p4Mu2)).conv
    ((rademacherMeasure p4Mu3).conv (rademacherMeasure p4Mu4))

/-- Definitional expansion of `p4Measure`. -/
theorem p4Measure_def :
    p4Measure =
      ((rademacherMeasure p4Mu1).conv (rademacherMeasure p4Mu2)).conv
        ((rademacherMeasure p4Mu3).conv (rademacherMeasure p4Mu4)) := rfl

instance instIsProbabilityMeasureP4Measure : IsProbabilityMeasure p4Measure := by
  rw [p4Measure_def]
  infer_instance

private lemma p4_cos_prod_ge_quarter :
    1 / 4 ≤
      Real.cos ((p4Alpha - p4Beta) * Real.pi / (4 * p4Alpha)) *
        Real.cos ((p4Alpha - p4Beta) * Real.pi / (4 * p4Beta)) *
        Real.cos ((p4Alpha - p4Beta) * Real.pi / (2 * (p4Alpha + p4Beta))) := by
  have hs5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h1_eq : (p4Alpha - p4Beta) * Real.pi / (4 * p4Alpha) =
      (5 - Real.sqrt 5) * Real.pi / 8 := by
    rw [p4Alpha_def, p4Beta_def]
    have hne : 1 + Real.sqrt 5 ≠ 0 := by linarith [sqrt_five_gt_two]
    field_simp [hne]
    ring_nf
    rw [hs5_sq]
    ring
  have h2_eq : (p4Alpha - p4Beta) * Real.pi / (4 * p4Beta) =
      (3 - Real.sqrt 5) * Real.pi / 8 - Real.pi := by
    rw [p4Alpha_def, p4Beta_def]
    have hne : 1 - Real.sqrt 5 ≠ 0 := by linarith [sqrt_five_gt_two]
    field_simp [hne]
    ring_nf
    rw [hs5_sq]
    ring
  have h3_eq : (p4Alpha - p4Beta) * Real.pi / (2 * (p4Alpha + p4Beta)) =
      (Real.sqrt 5 - 2) * Real.pi / 2 + Real.pi := by
    rw [p4Alpha_sub_p4Beta, p4Alpha_add_p4Beta]
    ring
  have hcos2 : Real.cos ((p4Alpha - p4Beta) * Real.pi / (4 * p4Beta)) =
      -Real.cos ((3 - Real.sqrt 5) * Real.pi / 8) := by
    rw [h2_eq, Real.cos_sub_pi]
  have hcos3 : Real.cos ((p4Alpha - p4Beta) * Real.pi / (2 * (p4Alpha + p4Beta))) =
      -Real.cos ((Real.sqrt 5 - 2) * Real.pi / 2) := by
    rw [h3_eq, Real.cos_add_pi]
  rw [h1_eq, hcos2, hcos3]
  have hprod_eq :
      Real.cos ((5 - Real.sqrt 5) * Real.pi / 8) *
          -Real.cos ((3 - Real.sqrt 5) * Real.pi / 8) *
          -Real.cos ((Real.sqrt 5 - 2) * Real.pi / 2) =
        Real.cos ((5 - Real.sqrt 5) * Real.pi / 8) *
          Real.cos ((3 - Real.sqrt 5) * Real.pi / 8) *
          Real.cos ((Real.sqrt 5 - 2) * Real.pi / 2) := by
    ring
  rw [hprod_eq]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hs5_gt : 2 < Real.sqrt 5 := sqrt_five_gt_two
  have hs5_lt : Real.sqrt 5 < 9 / 4 := sqrt_five_lt_nine_fourths
  have hc1 : Real.cos (3 * Real.pi / 8) ≤ Real.cos ((5 - Real.sqrt 5) * Real.pi / 8) := by
    refine Real.cos_le_cos_of_nonneg_of_le_pi ?_ ?_ ?_
    · exact div_nonneg (mul_nonneg (by linarith) hpi.le) (by norm_num)
    · linarith [hpi]
    · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hpi.le)
        (by norm_num)
  have hc2 : Real.cos (Real.pi / 8) ≤ Real.cos ((3 - Real.sqrt 5) * Real.pi / 8) := by
    refine Real.cos_le_cos_of_nonneg_of_le_pi ?_ ?_ ?_
    · exact div_nonneg (mul_nonneg (by linarith) hpi.le) (by norm_num)
    · linarith [hpi]
    · have hle : (3 - Real.sqrt 5) * Real.pi ≤ 1 * Real.pi :=
        mul_le_mul_of_nonneg_right (by linarith) hpi.le
      linarith
  have hc3 : Real.cos (Real.pi / 4) ≤ Real.cos ((Real.sqrt 5 - 2) * Real.pi / 2) := by
    refine Real.cos_le_cos_of_nonneg_of_le_pi ?_ ?_ ?_
    · exact div_nonneg (mul_nonneg (by linarith) hpi.le) (by norm_num)
    · linarith [hpi]
    · have hle : (Real.sqrt 5 - 2) * Real.pi ≤ (1 / 2) * Real.pi :=
        mul_le_mul_of_nonneg_right (by linarith) hpi.le
      linarith
  have hn1 : 0 ≤ Real.cos (3 * Real.pi / 8) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hn2 : 0 ≤ Real.cos (Real.pi / 8) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hn3 : 0 ≤ Real.cos (Real.pi / 4) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hmul12 :
      Real.cos (3 * Real.pi / 8) * Real.cos (Real.pi / 8) ≤
        Real.cos ((5 - Real.sqrt 5) * Real.pi / 8) *
          Real.cos ((3 - Real.sqrt 5) * Real.pi / 8) :=
    mul_le_mul hc1 hc2 hn2 (hn1.trans hc1)
  have hmul123 :
      Real.cos (3 * Real.pi / 8) * Real.cos (Real.pi / 8) * Real.cos (Real.pi / 4) ≤
        Real.cos ((5 - Real.sqrt 5) * Real.pi / 8) *
          Real.cos ((3 - Real.sqrt 5) * Real.pi / 8) *
          Real.cos ((Real.sqrt 5 - 2) * Real.pi / 2) :=
    mul_le_mul hmul12 hc3 hn3 (mul_nonneg (hn1.trans hc1) (hn2.trans hc2))
  have htrig :
      Real.cos (3 * Real.pi / 8) * Real.cos (Real.pi / 8) * Real.cos (Real.pi / 4) = 1 / 4 := by
    rw [show 3 * Real.pi / 8 = Real.pi / 2 - Real.pi / 8 by ring, Real.cos_pi_div_two_sub]
    have hs1 : Real.sin (Real.pi / 8) * Real.cos (Real.pi / 8) = Real.sin (Real.pi / 4) / 2 := by
      have h := Real.sin_two_mul (Real.pi / 8)
      rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring] at h
      linarith
    have hs2 : Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4) = Real.sin (Real.pi / 2) / 2 := by
      have h := Real.sin_two_mul (Real.pi / 4)
      rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring] at h
      linarith
    rw [hs1, div_mul_eq_mul_div, hs2, Real.sin_pi_div_two]
    norm_num
  linarith

/-- The `arccos` argument `p4ArccosArg` defining `μ₄` lies in `[-1, 1]`. -/
theorem p4ArccosArg_mem_Icc : p4ArccosArg ∈ Set.Icc (-1 : ℝ) 1 := by
  have hge := p4_cos_prod_ge_quarter
  have hpos :
      0 < Real.cos ((p4Alpha - p4Beta) * Real.pi / (4 * p4Alpha)) *
        Real.cos ((p4Alpha - p4Beta) * Real.pi / (4 * p4Beta)) *
        Real.cos ((p4Alpha - p4Beta) * Real.pi / (2 * (p4Alpha + p4Beta))) := by
    linarith
  rw [p4ArccosArg_def]
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hpos]
    linarith
  · exact (div_nonpos_of_nonpos_of_nonneg (by norm_num) hpos.le).trans zero_le_one

private lemma charFun_p4Measure (s : ℝ) :
    charFun p4Measure s =
      ((Real.cos (p4Mu1 * s) * Real.cos (p4Mu2 * s) *
        Real.cos (p4Mu3 * s) * Real.cos (p4Mu4 * s) : ℝ) : ℂ) := by
  rw [p4Measure_def, charFun_conv, charFun_conv, charFun_conv,
    charFun_rademacherMeasure, charFun_rademacherMeasure,
    charFun_rademacherMeasure, charFun_rademacherMeasure]
  push_cast
  ring

private lemma re_charFun_p4Measure (s : ℝ) :
    (charFun p4Measure s).re =
      Real.cos (p4Mu1 * s) * Real.cos (p4Mu2 * s) *
        Real.cos (p4Mu3 * s) * Real.cos (p4Mu4 * s) := by
  rw [charFun_p4Measure, Complex.ofReal_re]

/-- Sampling the continuous-time quantum walk on `P_4` from the 4-fold symmetric discrete
convolution measure `p4Measure` yields uniform average mixing. -/
theorem pathGraph_four_hasUniformAvgMixingWith :
    (pathGraph 4).HasUniformAvgMixingWith p4Measure := by
  rw [hasUniformAvgMixingWith_def]
  have h2a : (charFun p4Measure (2 * p4Alpha)).re = 0 := by
    rw [re_charFun_p4Measure, p4Mu1_def]
    have harg : Real.pi / (4 * p4Alpha) * (2 * p4Alpha) = Real.pi / 2 := by
      field_simp [p4Alpha_ne_zero]
      ring
    rw [harg, Real.cos_pi_div_two]
    ring
  have hn2a : (charFun p4Measure (-2 * p4Alpha)).re = 0 := by
    rw [show (-2 : ℝ) * p4Alpha = -(2 * p4Alpha) by ring, charFun_neg, Complex.conj_re, h2a]
  have h2b : (charFun p4Measure (2 * p4Beta)).re = 0 := by
    rw [re_charFun_p4Measure, p4Mu2_def]
    have harg : Real.pi / (4 * p4Beta) * (2 * p4Beta) = Real.pi / 2 := by
      field_simp [p4Beta_ne_zero]
      ring
    rw [harg, Real.cos_pi_div_two]
    ring
  have hn2b : (charFun p4Measure (-2 * p4Beta)).re = 0 := by
    rw [show (-2 : ℝ) * p4Beta = -(2 * p4Beta) by ring, charFun_neg, Complex.conj_re, h2b]
  have hapb : (charFun p4Measure (p4Alpha + p4Beta)).re = 0 := by
    rw [re_charFun_p4Measure, p4Mu3_def]
    have hne : p4Alpha + p4Beta ≠ 0 := by rw [p4Alpha_add_p4Beta]; norm_num
    have harg : Real.pi / (2 * (p4Alpha + p4Beta)) * (p4Alpha + p4Beta) = Real.pi / 2 := by
      field_simp [hne]
    rw [harg, Real.cos_pi_div_two]
    ring
  have hnapb : (charFun p4Measure (-(p4Alpha + p4Beta))).re = 0 := by
    rw [charFun_neg, Complex.conj_re, hapb]
  have hamb : (charFun p4Measure (p4Alpha - p4Beta)).re = -1 / 4 := by
    rw [re_charFun_p4Measure, p4Mu4_def]
    have hne_ab : p4Alpha - p4Beta ≠ 0 := by
      rw [p4Alpha_sub_p4Beta]
      exact Real.sqrt_ne_zero'.mpr (by norm_num)
    have harg4 : 1 / (p4Alpha - p4Beta) * Real.arccos p4ArccosArg * (p4Alpha - p4Beta) =
        Real.arccos p4ArccosArg := by
      field_simp [hne_ab]
    rw [harg4, Real.cos_arccos p4ArccosArg_mem_Icc.1 p4ArccosArg_mem_Icc.2, p4ArccosArg_def]
    have h1 : p4Mu1 * (p4Alpha - p4Beta) = (p4Alpha - p4Beta) * Real.pi / (4 * p4Alpha) := by
      rw [p4Mu1_def]; ring
    have h2 : p4Mu2 * (p4Alpha - p4Beta) = (p4Alpha - p4Beta) * Real.pi / (4 * p4Beta) := by
      rw [p4Mu2_def]; ring
    have h3 : p4Mu3 * (p4Alpha - p4Beta) =
        (p4Alpha - p4Beta) * Real.pi / (2 * (p4Alpha + p4Beta)) := by
      rw [p4Mu3_def]; ring
    rw [h1, h2, h3]
    have hden :
        Real.cos ((p4Alpha - p4Beta) * Real.pi / (4 * p4Alpha)) *
          Real.cos ((p4Alpha - p4Beta) * Real.pi / (4 * p4Beta)) *
          Real.cos ((p4Alpha - p4Beta) * Real.pi / (2 * (p4Alpha + p4Beta))) ≠ 0 := by
      linarith [p4_cos_prod_ge_quarter]
    exact mul_div_cancel₀ (-1 / 4) hden
  have hnamb : (charFun p4Measure (p4Beta - p4Alpha)).re = -1 / 4 := by
    rw [show p4Beta - p4Alpha = -(p4Alpha - p4Beta) by ring, charFun_neg, Complex.conj_re, hamb]
  have hne_a : (p4Alpha : ℝ) ∉ ({-p4Alpha, p4Beta, -p4Beta} : Finset ℝ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨by linarith [p4Alpha_def, sqrt_five_gt_two],
      by linarith [p4Alpha_sub_p4Beta, sqrt_five_gt_two], ?_⟩
    rw [p4Alpha_def, p4Beta_def]
    linarith [sqrt_five_gt_two]
  have hne_na : (-p4Alpha : ℝ) ∉ ({p4Beta, -p4Beta} : Finset ℝ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, by linarith [p4Alpha_sub_p4Beta, sqrt_five_gt_two]⟩
    rw [p4Alpha_def, p4Beta_def]
    linarith [sqrt_five_gt_two]
  have hne_b : (p4Beta : ℝ) ∉ ({-p4Beta} : Finset ℝ) := by
    simp only [Finset.mem_singleton]
    linarith [p4Beta_def, sqrt_five_gt_two]
  have hd1 : p4Alpha - -p4Alpha = 2 * p4Alpha := by ring
  have hd2 : p4Alpha - -p4Beta = p4Alpha + p4Beta := by ring
  have hd3 : -p4Alpha - p4Alpha = -2 * p4Alpha := by ring
  have hd4 : -p4Alpha - p4Beta = -(p4Alpha + p4Beta) := by ring
  have hd5 : -p4Alpha - -p4Beta = p4Beta - p4Alpha := by ring
  have hd6 : p4Beta - -p4Alpha = p4Alpha + p4Beta := by ring
  have hd7 : p4Beta - -p4Beta = 2 * p4Beta := by ring
  have hd8 : -p4Beta - p4Alpha = -(p4Alpha + p4Beta) := by ring
  have hd9 : -p4Beta - -p4Alpha = p4Alpha - p4Beta := by ring
  have hd10 : -p4Beta - p4Beta = -2 * p4Beta := by ring
  have hs5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_pow4 : Real.sqrt 5 ^ 4 = 25 := by
    calc Real.sqrt 5 ^ 4 = (Real.sqrt 5 ^ 2) ^ 2 := by ring
      _ = 25 := by rw [hs5_sq]; norm_num
  have hs5_pow6 : Real.sqrt 5 ^ 6 = 125 := by
    calc Real.sqrt 5 ^ 6 = (Real.sqrt 5 ^ 2) ^ 3 := by ring
      _ = 125 := by rw [hs5_sq]; norm_num
  intro u w
  rw [avgMixingMatrix_eq_sum_charFun_grid_measure (pathGraph 4) p4Measure u w,
    spectrumMultiset_toFinset_pathGraph_four]
  simp only [Finset.sum_insert hne_a, Finset.sum_insert hne_na, Finset.sum_insert hne_b,
    Finset.sum_singleton, sub_self, charFun_zero, probReal_univ]
  rw [hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8, hd9, hd10,
    h2a, hn2a, h2b, hn2b, hapb, hnapb, hamb, hnamb,
    spectralProj_pathGraph_four_alpha, spectralProj_pathGraph_four_neg_alpha,
    spectralProj_pathGraph_four_beta, spectralProj_pathGraph_four_neg_beta]
  fin_cases u <;> fin_cases w <;>
    · simp [Fintype.card_fin, p4Alpha_def, p4Beta_def]
      ring_nf
      try rw [hs5_pow6]
      try rw [hs5_pow4]
      norm_num

/-- For any four random variables `R₁, R₂, R₃, R₄` on a probability space `(Ω, P)` distributed as
`rademacherMeasure p4Mu1`, ..., `rademacherMeasure p4Mu4` such that `(R₁, R₂)`, `(R₃, R₄)`, and
`(R₁ + R₂, R₃ + R₄)` are independent, `P_4` admits uniform average mixing under their sum
`(R₁ + R₂) + (R₃ + R₄)`. -/
theorem pathGraph_four_indep_sum_hasUniformAvgMixingWith
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {R₁ R₂ R₃ R₄ : Ω → ℝ}
    (hR₁ : AEMeasurable R₁ P) (hR₂ : AEMeasurable R₂ P)
    (hR₃ : AEMeasurable R₃ P) (hR₄ : AEMeasurable R₄ P)
    (h12 : IndepFun R₁ R₂ P) (h34 : IndepFun R₃ R₄ P)
    (h1234 : IndepFun (fun ω ↦ R₁ ω + R₂ ω) (fun ω ↦ R₃ ω + R₄ ω) P)
    (hL₁ : P.map R₁ = rademacherMeasure p4Mu1)
    (hL₂ : P.map R₂ = rademacherMeasure p4Mu2)
    (hL₃ : P.map R₃ = rademacherMeasure p4Mu3)
    (hL₄ : P.map R₄ = rademacherMeasure p4Mu4) :
    (pathGraph 4).HasUniformAvgMixingWith
      (P.map (fun ω ↦ (R₁ ω + R₂ ω) + (R₃ ω + R₄ ω))) := by
  have hT_meas : AEMeasurable (fun ω ↦ (R₁ ω + R₂ ω) + (R₃ ω + R₄ ω)) P :=
    (hR₁.add hR₂).add (hR₃.add hR₄)
  have hprob : IsProbabilityMeasure (P.map (fun ω ↦ (R₁ ω + R₂ ω) + (R₃ ω + R₄ ω))) :=
    isProbabilityMeasure_map_of_aemeasurable hT_meas
  have hchar : ∀ s : ℝ,
      charFun (P.map (fun ω ↦ (R₁ ω + R₂ ω) + (R₃ ω + R₄ ω))) s = charFun p4Measure s := by
    intro s
    have h1 : charFun (P.map (fun ω ↦ (R₁ ω + R₂ ω) + (R₃ ω + R₄ ω))) s =
        charFun (P.map (fun ω ↦ R₁ ω + R₂ ω)) s * charFun (P.map (fun ω ↦ R₃ ω + R₄ ω)) s :=
      congrFun (h1234.charFun_map_fun_add_eq_mul (hR₁.add hR₂) (hR₃.add hR₄)) s
    have h2 : charFun (P.map (fun ω ↦ R₁ ω + R₂ ω)) s =
        charFun (P.map R₁) s * charFun (P.map R₂) s :=
      congrFun (h12.charFun_map_fun_add_eq_mul hR₁ hR₂) s
    have h3 : charFun (P.map (fun ω ↦ R₃ ω + R₄ ω)) s =
        charFun (P.map R₃) s * charFun (P.map R₄) s :=
      congrFun (h34.charFun_map_fun_add_eq_mul hR₃ hR₄) s
    rw [h1, h2, h3, hL₁, hL₂, hL₃, hL₄, charFun_rademacherMeasure, charFun_rademacherMeasure,
      charFun_rademacherMeasure, charFun_rademacherMeasure, charFun_p4Measure]
    push_cast
    ring
  rw [hasUniformAvgMixingWith_def]
  intro u w
  rw [avgMixingMatrix_eq_sum_charFun_grid_measure (pathGraph 4) _ u w]
  simp_rw [hchar]
  rw [← avgMixingMatrix_eq_sum_charFun_grid_measure (pathGraph 4) p4Measure u w]
  exact pathGraph_four_hasUniformAvgMixingWith u w

end PathFourConvolution

end Papers.arxiv_2308_16378
