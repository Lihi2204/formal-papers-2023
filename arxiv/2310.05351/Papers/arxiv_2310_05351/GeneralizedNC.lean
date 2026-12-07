module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiachen Jiang, Jinxin Zhou, Peng Wang, Qing
   Qu, Dustin Mixon, Chong You, Zhihui Zhu, "Generalized Neural Collapse for a Large Number of
   Classes", arXiv:2310.05351 (v3), https://arxiv.org/abs/2310.05351v3. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Sphere.SphereCodeEquidistribution
public import Papers.arxiv_2310_05351.OptimalFeatures
public import Papers.arxiv_2310_05351.Setup
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Generalized Neural Collapse: Softmax Codes, Variability Collapse, and Self-Duality

Main theoretical results characterizing global minimizers of the spherical HardMax objective
(`arXiv:2310.05351v3`, Section 3.2 and Appendices C.3–C.6):

1. **Optimality of Softmax Codes ($\mathcal{GNC}_2$)**:
   - Construction of injective spherical configurations in `OB d K` when `2 ≤ d`
     (`exists_injective_ob_of_two_le`).
   - Exact optimal objective value `hardMaxLoss WStar HStar = -rhoOneVsRest WStar` and strict
     positivity `0 < rhoOneVsRest WStar` when `2 ≤ d`
     (`hardMaxLoss_eq_neg_rhoOneVsRest_of_isHardMaxMinimizer`).
   - Necessity (`nc2_optimal_classifier_is_softmaxCode`), sufficiency (`nc2_stronger_converse`),
     and equivalence (`nc2_stronger_equiv`) between Softmax Codes and global HardMax minimizers,
     together with existence (`exists_isHardMaxMinimizer`).
2. **Within-Class Variability Collapse ($\mathcal{GNC}_1$)**:
   - For any global HardMax minimizer `(WStar, HStar)` with `0 < rhoOneVsRest WStar` (in
     particular, whenever `2 ≤ d`) and any non-rattler class `k`, every feature `HStar k i`
     collapses to the unique unit-norm optimal feature `optimalFeatureFor` and hence to
     `classMean HStar k` (`nc1_variability_collapse`, `nc1_variability_collapse_of_two_le`),
     yielding `gnc1Metric HStar = 0` when no class is a rattler (`nc1_gnc1Metric_eq_zero`,
     `nc1_gnc1Metric_eq_zero_of_two_le`).
   - Explicit counterexample (`nc1_d_eq_one_counterexample`) showing that when `d = 1`, `K = 3`,
     and `n = 2`, a global HardMax minimizer with no Softmax rattlers can have
     `rhoOneVsRest WStar = 0` and fail within-class collapse (`HStar 0 0 ≠ HStar 0 1`).
3. **Self-Duality ($\mathcal{GNC}_3$)**:
   - Exact identity `hardMaxLoss W (fun k (_ : Fin n) ↦ W k) = -(rhoOneVsOne W ^ 2) / 2`
     linking self-dual HardMax loss to the Tammes one-vs-one margin
     (`hardMaxLoss_selfDual_eq_neg_rhoOneVsOne_sq_div_two`).
   - Equivalence between universal self-duality `HStar k i = WStar k` of HardMax minimizers and
     equivalence of Softmax Codes and Tammes Codes in rattler-free regimes
     (`nc3_self_duality_iff_softmax_equiv_tammes`), together with the vanishing `gnc3Metric`
     corollaries (`gnc3Metric_eq_zero_of_selfDual_ob`, `nc3_gnc3Metric_eq_zero`).
4. **Asymptotic `K → ∞` equidistribution on `S^{d-1}`**:
   - Equivalence `isMaxOneVsRestSphereCode_iff_isSoftmaxCode` with
     `InnerProductGeometry.IsMaxOneVsRestSphereCode`, conditional weak-star equidistribution for
     `2 ≤ d` under `InnerProductGeometry.OneVsRestSphereCodeEquidistributionConjecture`
     (`softmaxCode_weakStar_tendsto_uniformSphereMeasure_of_conjecture`), and counterexample
     `softmaxCode_d_eq_one_non_equidistribution_counterexample` showing failure at `d = 1`.

## Main declarations

* `Papers.arxiv_2310_05351.exists_injective_ob_of_two_le`,
  `Papers.arxiv_2310_05351.hardMaxLoss_eq_neg_rhoOneVsRest_of_isHardMaxMinimizer`,
  `Papers.arxiv_2310_05351.nc2_optimal_classifier_is_softmaxCode`,
  `Papers.arxiv_2310_05351.nc2_stronger_converse`,
  `Papers.arxiv_2310_05351.nc2_stronger_equiv`,
  `Papers.arxiv_2310_05351.exists_isHardMaxMinimizer`.
* `Papers.arxiv_2310_05351.nc1_variability_collapse`,
  `Papers.arxiv_2310_05351.nc1_variability_collapse_of_two_le`,
  `Papers.arxiv_2310_05351.nc1_gnc1Metric_eq_zero`,
  `Papers.arxiv_2310_05351.nc1_gnc1Metric_eq_zero_of_two_le`,
  `Papers.arxiv_2310_05351.nc1_d_eq_one_counterexample`.
* `Papers.arxiv_2310_05351.hardMaxLoss_selfDual_eq_neg_rhoOneVsOne_sq_div_two`,
  `Papers.arxiv_2310_05351.nc3_self_duality_iff_softmax_equiv_tammes`,
  `Papers.arxiv_2310_05351.gnc3Metric_eq_zero_of_selfDual_ob`,
  `Papers.arxiv_2310_05351.nc3_gnc3Metric_eq_zero`.
* `Papers.arxiv_2310_05351.isMaxOneVsRestSphereCode_iff_isSoftmaxCode`,
  `Papers.arxiv_2310_05351.softmaxCode_weakStar_tendsto_uniformSphereMeasure_of_conjecture`,
  `Papers.arxiv_2310_05351.softmaxCode_d_eq_one_non_equidistribution_counterexample`.

## Source correspondence

* Section 3.2 and Appendix C.3:
  `exists_injective_ob_of_two_le`, `hardMaxLoss_eq_neg_rhoOneVsRest_of_isHardMaxMinimizer`,
  `nc2_optimal_classifier_is_softmaxCode`, `nc2_stronger_converse`, `nc2_stronger_equiv`,
  `exists_isHardMaxMinimizer`.
* Appendix C.4 (, bullet 4):
  `isMaxOneVsRestSphereCode_iff_isSoftmaxCode`,
  `softmaxCode_weakStar_tendsto_uniformSphereMeasure_of_conjecture`,
  `softmaxCode_d_eq_one_non_equidistribution_counterexample`.
* Section 3.2 and Appendix C.5: `nc1_variability_collapse`,
  `nc1_variability_collapse_of_two_le`, `nc1_gnc1Metric_eq_zero`,
  `nc1_gnc1Metric_eq_zero_of_two_le`, `nc1_d_eq_one_counterexample`.
* Section 3.2 and Appendix C.6:
  `hardMaxLoss_selfDual_eq_neg_rhoOneVsOne_sq_div_two`,
  `nc3_self_duality_iff_softmax_equiv_tammes`, `gnc3Metric_eq_zero_of_selfDual_ob`,
  `nc3_gnc3Metric_eq_zero`.

## Formalization Notes

* In Section 3.2 (, Eq. (200)) and Appendix C.5 (`proof_GNC1.tex`), the proof
  applies the fixed-classifier optimal-feature characterization, which requires
  `(WStar k : EuclideanSpace ℝ (Fin d)) ∉ otherWeightsHull WStar k` (equivalently,
  `0 < oneVsRestDist WStar k`). This hypothesis holds automatically for all non-rattler classes
  whenever `0 < rhoOneVsRest WStar` (in particular, whenever `2 ≤ d` or `K = 2`), but can fail
  when `d = 1` and `3 ≤ K`, where `rhoOneVsRest WStar = 0` and `WStar k - proj = 0` so the
  normalized projection formula is undefined and variability collapse need not hold
  (`nc1_d_eq_one_counterexample`).
* In Appendix C.4 (`proof_GNC1.tex`, restatement of , bullet 4),
  the `K → ∞` weak-star equidistribution on `S^{d-1}` requires `2 ≤ d` (it fails at `d = 1`,
  where `S⁰ = {±1}` and constant configurations `w_k = e₀` are Softmax Codes for all `K ≥ 3`;
  see `softmaxCode_d_eq_one_non_equidistribution_counterexample`) and is stated without proof in
  general dimension `3 ≤ d`, where it remains an open conjecture
  (`InnerProductGeometry.OneVsRestSphereCodeEquidistributionConjecture`).
-/

@[expose] public section

open Filter Finset Metric Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2310_05351

/-! ### 1. Optimality of Softmax Codes ($\mathcal{GNC}_2$) -/

/-- When `2 ≤ d`, there exists an injective classifier configuration `W : OB d K` obtained by
placing `K` points at uniform angles `2π k / K` on the unit circle in the first two coordinates. -/
theorem exists_injective_ob_of_two_le {d K : ℕ} (hd : 2 ≤ d) :
    ∃ W : OB d K, Function.Injective W := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ 1
  let e₁ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨1, hd⟩ 1
  have he₀₀ : ⟪e₀, e₀⟫ = 1 := by simp [e₀]
  have he₁₁ : ⟪e₁, e₁⟫ = 1 := by simp [e₁]
  have he₀₁ : ⟪e₀, e₁⟫ = 0 := by simp [e₀, e₁, PiLp.inner_apply]
  have he₁₀ : ⟪e₁, e₀⟫ = 0 := by simp [e₀, e₁, PiLp.inner_apply]
  have hinner_comb : ∀ a b c e : ℝ, ⟪a • e₀ + b • e₁, c • e₀ + e • e₁⟫ = a * c + b * e := by
    intro a b c e
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      he₀₀, he₁₁, he₀₁, he₁₀]
    ring
  let θ : Fin K → ℝ := fun k ↦ 2 * Real.pi * (k : ℝ) / (K : ℝ)
  let W : OB d K := fun k ↦
    ⟨Real.cos (θ k) • e₀ + Real.sin (θ k) • e₁, by
      rw [mem_sphere_zero_iff_norm, ← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq,
        hinner_comb]
      have hcs : Real.cos (θ k) * Real.cos (θ k) + Real.sin (θ k) * Real.sin (θ k) = 1 := by
        simpa [sq] using Real.cos_sq_add_sin_sq (θ k)
      rw [hcs, Real.sqrt_one]⟩
  refine ⟨W, fun k₁ k₂ hk ↦ ?_⟩
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k₁.pos.ne'
  have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hvec : (W k₁ : EuclideanSpace ℝ (Fin d)) = (W k₂ : EuclideanSpace ℝ (Fin d)) :=
    congrArg Subtype.val hk
  have hW_e₀ : ∀ k : Fin K, ⟪(W k : EuclideanSpace ℝ (Fin d)), e₀⟫ = Real.cos (θ k) := by
    intro k
    change ⟪Real.cos (θ k) • e₀ + Real.sin (θ k) • e₁, e₀⟫ = Real.cos (θ k)
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, he₀₀, he₁₀]
    ring
  have hW_e₁ : ∀ k : Fin K, ⟪(W k : EuclideanSpace ℝ (Fin d)), e₁⟫ = Real.sin (θ k) := by
    intro k
    change ⟪Real.cos (θ k) • e₀ + Real.sin (θ k) • e₁, e₁⟫ = Real.sin (θ k)
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, he₀₁, he₁₁]
    ring
  have hcos : Real.cos (θ k₁) = Real.cos (θ k₂) := by
    rw [← hW_e₀ k₁, hvec, hW_e₀ k₂]
  have hsin : Real.sin (θ k₁) = Real.sin (θ k₂) := by
    rw [← hW_e₁ k₁, hvec, hW_e₁ k₂]
  have hcos_sub : Real.cos (θ k₂ - θ k₁) = 1 := by
    rw [Real.cos_sub, ← hcos, ← hsin, ← sq, ← sq, Real.cos_sq_add_sin_sq]
  obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff (θ k₂ - θ k₁)).1 hcos_sub
  have hreal : ((m * (K : ℤ) : ℤ) : ℝ) = (((k₂ : ℤ) - (k₁ : ℤ) : ℤ) : ℝ) := by
    push_cast
    have hθ : θ k₂ - θ k₁ = (((k₂ : ℝ) - (k₁ : ℝ)) / (K : ℝ)) * (2 * Real.pi) := by
      simp only [θ]
      ring
    rw [hθ] at hm
    exact (eq_div_iff hK_ne).1 (mul_right_cancel₀ hpi_ne hm)
  have hint : m * (K : ℤ) = (k₂ : ℤ) - (k₁ : ℤ) := Int.cast_injective hreal
  have hk1_lt : (k₁ : ℤ) < K := Int.ofNat_lt.mpr k₁.2
  have hk2_lt : (k₂ : ℤ) < K := Int.ofNat_lt.mpr k₂.2
  have hk1_nn : (0 : ℤ) ≤ k₁ := Int.natCast_nonneg _
  have hk2_nn : (0 : ℤ) ≤ k₂ := Int.natCast_nonneg _
  rcases lt_trichotomy m 0 with hm_neg | rfl | hm_pos
  · have : m * (K : ℤ) ≤ -1 * (K : ℤ) := mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega
  · exact Fin.ext (by omega)
  · have : 1 * (K : ℤ) ≤ m * (K : ℤ) := mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega

private lemma rhoOneVsRest_eq_zero_of_not_injective {d K : ℕ}
    (W : OB d K) (hinj : ¬ Function.Injective W) :
    rhoOneVsRest W = 0 := by
  simp only [Function.Injective, not_forall] at hinj
  obtain ⟨k₁, k₂, hweq, hne⟩ := hinj
  have hmem : (W k₁ : EuclideanSpace ℝ (Fin d)) ∈ otherWeightsHull W k₁ := by
    rw [hweq]
    exact subset_convexHull ℝ _ ⟨k₂, Finset.mem_erase.2 ⟨Ne.symm hne, Finset.mem_univ k₂⟩, rfl⟩
  have hdist0 : oneVsRestDist W k₁ = 0 :=
    le_antisymm (by simpa using oneVsRestDist_le_norm_sub hmem) (oneVsRestDist_nonneg W k₁)
  exact le_antisymm ((rhoOneVsRest_le W k₁).trans_eq hdist0) (rhoOneVsRest_nonneg W)

private lemma hardMaxLoss_selfDual_nonpos {d K n : ℕ}
    (hn : 1 ≤ n) (hK : 2 ≤ K) (W : OB d K) :
    hardMaxLoss W (fun k (_ : Fin n) ↦ W k) ≤ 0 := by
  rw [hardMaxLoss_le_iff hn hK]
  intro k _ k' _
  rw [inner_sub_left, ob_inner_self_eq_one]
  have hcs : ⟪(W k' : EuclideanSpace ℝ (Fin d)), (W k : EuclideanSpace ℝ (Fin d))⟫ ≤ 1 := by
    calc ⟪(W k' : EuclideanSpace ℝ (Fin d)), (W k : EuclideanSpace ℝ (Fin d))⟫
        ≤ ‖(W k' : EuclideanSpace ℝ (Fin d))‖ * ‖(W k : EuclideanSpace ℝ (Fin d))‖ :=
          real_inner_le_norm _ _
      _ = 1 := by rw [ob_norm_eq_one, ob_norm_eq_one, mul_one]
  linarith

private lemma exists_featureOB_hardMaxLoss_eq_neg_rhoOneVsRest {d K n : ℕ}
    (hn : 1 ≤ n) (hK : 2 ≤ K) (W : OB d K) :
    ∃ H : FeatureOB d K n, hardMaxLoss W H = -rhoOneVsRest W := by
  by_cases hinj : Function.Injective W
  · have hk_notMem : ∀ k : Fin K, (W k : EuclideanSpace ℝ (Fin d)) ∉ otherWeightsHull W k :=
      fun k ↦ notMem_otherWeightsHull_of_injective W hinj k
    let H : FeatureOB d K n := fun k _ ↦ optimalFeatureFor hK W k (hk_notMem k)
    refine ⟨H, le_antisymm ?_ (neg_rhoOneVsRest_le_hardMaxLoss hn hK W H)⟩
    rw [hardMaxLoss_le_iff hn hK]
    intro k i k' hk'
    have h1 : ⟪(W k' : EuclideanSpace ℝ (Fin d)) - (W k : EuclideanSpace ℝ (Fin d)),
        (H k i : EuclideanSpace ℝ (Fin d))⟫ ≤ sampleHardMax W (H k i) k :=
      inner_sub_le_sampleHardMax hK W (H k i) hk'
    have h2 : sampleHardMax W (H k i) k = -oneVsRestDist W k :=
      sampleHardMax_optimalFeatureFor hK W k (hk_notMem k)
    have h3 : -oneVsRestDist W k ≤ -rhoOneVsRest W := neg_le_neg (rhoOneVsRest_le W k)
    linarith
  · refine ⟨fun k (_ : Fin n) ↦ W k, ?_⟩
    rw [rhoOneVsRest_eq_zero_of_not_injective W hinj, neg_zero]
    exact le_antisymm (hardMaxLoss_selfDual_nonpos hn hK W)
      (zero_le_hardMaxLoss_of_not_injective hn hK W _ hinj)

/-- Every global minimizer `(WStar, HStar)` of `hardMaxLoss` attains objective value
`-rhoOneVsRest WStar`, and when `2 ≤ d` its classifier `WStar` is injective with strictly
positive `rhoOneVsRest WStar`. -/
theorem hardMaxLoss_eq_neg_rhoOneVsRest_of_isHardMaxMinimizer {d K n : ℕ}
    (hn : 1 ≤ n) (hK : 2 ≤ K) (WStar : OB d K) (HStar : FeatureOB d K n)
    (hmin : IsHardMaxMinimizer WStar HStar) :
    hardMaxLoss WStar HStar = -rhoOneVsRest WStar ∧
      (2 ≤ d → Function.Injective WStar ∧ 0 < rhoOneVsRest WStar) := by
  obtain ⟨H₀, hH₀⟩ := exists_featureOB_hardMaxLoss_eq_neg_rhoOneVsRest hn hK WStar
  have hloss : hardMaxLoss WStar HStar = -rhoOneVsRest WStar :=
    le_antisymm ((hmin WStar H₀).trans_eq hH₀) (neg_rhoOneVsRest_le_hardMaxLoss hn hK WStar HStar)
  refine ⟨hloss, fun hd ↦ ?_⟩
  obtain ⟨W₁, hinj₁⟩ := exists_injective_ob_of_two_le (K := K) hd
  have hpos₁ : 0 < rhoOneVsRest W₁ := rhoOneVsRest_pos_of_injective hK W₁ hinj₁
  obtain ⟨H₁, hH₁⟩ := exists_featureOB_hardMaxLoss_eq_neg_rhoOneVsRest hn hK W₁
  have hle : -rhoOneVsRest WStar ≤ -rhoOneVsRest W₁ := by
    rw [← hloss, ← hH₁]
    exact hmin W₁ H₁
  have hpos : 0 < rhoOneVsRest WStar := by linarith
  have hinj : Function.Injective WStar := by
    by_contra hnot
    have h0 := rhoOneVsRest_eq_zero_of_not_injective WStar hnot
    linarith
  exact ⟨hinj, hpos⟩

/-- For any global minimizer `(WStar, HStar)` of `hardMaxLoss` (`1 ≤ n`, `2 ≤ K`), the classifier
`WStar` is a Softmax Code. -/
theorem nc2_optimal_classifier_is_softmaxCode {d K n : ℕ}
    (hn : 1 ≤ n) (hK : 2 ≤ K) (WStar : OB d K) (HStar : FeatureOB d K n)
    (hmin : IsHardMaxMinimizer WStar HStar) :
    IsSoftmaxCode WStar := by
  rw [isSoftmaxCode_iff]
  intro W'
  have hloss := (hardMaxLoss_eq_neg_rhoOneVsRest_of_isHardMaxMinimizer hn hK WStar HStar hmin).1
  obtain ⟨H', hH'⟩ := exists_featureOB_hardMaxLoss_eq_neg_rhoOneVsRest hn hK W'
  have hle : -rhoOneVsRest WStar ≤ -rhoOneVsRest W' := by
    rw [← hloss, ← hH']
    exact hmin W' H'
  linarith

/-- Conversely, for every Softmax Code `W : OB d K` (`1 ≤ n`, `2 ≤ K`), there exists a feature
configuration `H : FeatureOB d K n` such that `(W, H)` globally minimizes `hardMaxLoss`. -/
theorem nc2_stronger_converse {d K n : ℕ}
    (hn : 1 ≤ n) (hK : 2 ≤ K) (W : OB d K) (hSC : IsSoftmaxCode W) :
    ∃ H : FeatureOB d K n, IsHardMaxMinimizer W H := by
  obtain ⟨H, hH⟩ := exists_featureOB_hardMaxLoss_eq_neg_rhoOneVsRest hn hK W
  refine ⟨H, fun W' H' ↦ ?_⟩
  have h1 : hardMaxLoss W H = -rhoOneVsRest W := hH
  have h2 : -rhoOneVsRest W ≤ -rhoOneVsRest W' := neg_le_neg (hSC W')
  have h3 : -rhoOneVsRest W' ≤ hardMaxLoss W' H' := neg_rhoOneVsRest_le_hardMaxLoss hn hK W' H'
  linarith

/-- Characterization of Softmax Codes: `W : OB d K` is a Softmax Code if and only if there exists
`H : FeatureOB d K n` such that `(W, H)` globally minimizes `hardMaxLoss` (`1 ≤ n`, `2 ≤ K`). -/
theorem nc2_stronger_equiv {d K n : ℕ}
    (hn : 1 ≤ n) (hK : 2 ≤ K) (W : OB d K) :
    IsSoftmaxCode W ↔ ∃ H : FeatureOB d K n, IsHardMaxMinimizer W H :=
  ⟨nc2_stronger_converse hn hK W,
    fun ⟨H, hmin⟩ ↦ nc2_optimal_classifier_is_softmaxCode hn hK W H hmin⟩

/-- Existence of a global minimizer `(W, H)` of `hardMaxLoss` on `OB d K × FeatureOB d K n` for
all `1 ≤ d`, `1 ≤ n`, and `2 ≤ K`. -/
theorem exists_isHardMaxMinimizer {d K n : ℕ}
    (hd : 1 ≤ d) (hn : 1 ≤ n) (hK : 2 ≤ K) :
    ∃ (W : OB d K) (H : FeatureOB d K n), IsHardMaxMinimizer W H := by
  obtain ⟨W, hSC⟩ := exists_isSoftmaxCode hd hK
  obtain ⟨H, hmin⟩ := nc2_stronger_converse hn hK W hSC
  exact ⟨W, H, hmin⟩

/-! ### 2. Within-Class Variability Collapse ($\mathcal{GNC}_1$) -/

/-- Within-class variability collapse for non-rattler classes: if `(WStar, HStar)` globally
minimizes `hardMaxLoss` with `0 < rhoOneVsRest WStar` (`1 ≤ n`, `2 ≤ K`), then for every
non-rattler class `k`, all features `HStar k i` coincide with the unique optimal unit feature
`optimalFeatureFor` and with the class mean `classMean HStar k`. -/
theorem nc1_variability_collapse {d K n : ℕ}
    (hn : 1 ≤ n) (hK : 2 ≤ K) (WStar : OB d K) (HStar : FeatureOB d K n)
    (hmin : IsHardMaxMinimizer WStar HStar) (hpos : 0 < rhoOneVsRest WStar)
    (k : Fin K) (hk_not_rattler : ¬ IsSoftmaxRattler WStar k) :
    let hk_notMem : (WStar k : EuclideanSpace ℝ (Fin d)) ∉ otherWeightsHull WStar k :=
      (oneVsRestDist_pos_iff_notMem hK WStar k).1
        (hpos.trans_le (rhoOneVsRest_le WStar k))
    (∀ i : Fin n, HStar k i = optimalFeatureFor hK WStar k hk_notMem) ∧
    (∀ i j : Fin n, HStar k i = HStar k j) ∧
    classMean HStar k = (optimalFeatureFor hK WStar k hk_notMem : EuclideanSpace ℝ (Fin d)) := by
  intro hk_notMem
  have hloss : hardMaxLoss WStar HStar = -rhoOneVsRest WStar :=
    (hardMaxLoss_eq_neg_rhoOneVsRest_of_isHardMaxMinimizer hn hK WStar HStar hmin).1
  have hdist : oneVsRestDist WStar k = rhoOneVsRest WStar :=
    oneVsRestDist_eq_of_not_isSoftmaxRattler hk_not_rattler
  have h1 : ∀ i : Fin n, HStar k i = optimalFeatureFor hK WStar k hk_notMem := by
    intro i
    have hle : sampleHardMax WStar (HStar k i) k ≤ -oneVsRestDist WStar k := by
      calc sampleHardMax WStar (HStar k i) k
          ≤ hardMaxLoss WStar HStar := sampleHardMax_le_hardMaxLoss hn hK WStar HStar k i
        _ = -rhoOneVsRest WStar := hloss
        _ = -oneVsRestDist WStar k := by rw [hdist]
    exact eq_optimalFeatureFor_of_sampleHardMax_le hK WStar k hk_notMem hle
  refine ⟨h1, fun i j ↦ (h1 i).trans (h1 j).symm, ?_⟩
  exact classMean_eq_of_const hn HStar k
    (optimalFeatureFor hK WStar k hk_notMem : EuclideanSpace ℝ (Fin d))
    fun i ↦ congrArg Subtype.val (h1 i)

/-- Specialization of within-class variability collapse to `2 ≤ d`, where `0 < rhoOneVsRest WStar`
holds automatically for any global HardMax minimizer. -/
theorem nc1_variability_collapse_of_two_le {d K n : ℕ}
    (hd : 2 ≤ d) (hn : 1 ≤ n) (hK : 2 ≤ K) (WStar : OB d K) (HStar : FeatureOB d K n)
    (hmin : IsHardMaxMinimizer WStar HStar)
    (k : Fin K) (hk_not_rattler : ¬ IsSoftmaxRattler WStar k) :
    let hk_notMem : (WStar k : EuclideanSpace ℝ (Fin d)) ∉ otherWeightsHull WStar k :=
      (oneVsRestDist_pos_iff_notMem hK WStar k).1
        (((hardMaxLoss_eq_neg_rhoOneVsRest_of_isHardMaxMinimizer
          hn hK WStar HStar hmin).2 hd).2.trans_le (rhoOneVsRest_le WStar k))
    (∀ i : Fin n, HStar k i = optimalFeatureFor hK WStar k hk_notMem) ∧
    (∀ i j : Fin n, HStar k i = HStar k j) ∧
    classMean HStar k = (optimalFeatureFor hK WStar k hk_notMem : EuclideanSpace ℝ (Fin d)) :=
  nc1_variability_collapse hn hK WStar HStar hmin
    ((hardMaxLoss_eq_neg_rhoOneVsRest_of_isHardMaxMinimizer hn hK WStar HStar hmin).2 hd).2
    k hk_not_rattler

/-- Vanishing of the empirical collapse metric `gnc1Metric HStar = 0` for any HardMax minimizer
with `0 < rhoOneVsRest WStar` and no Softmax rattlers. -/
theorem nc1_gnc1Metric_eq_zero {d K n : ℕ}
    (hn : 1 ≤ n) (hK : 2 ≤ K) (WStar : OB d K) (HStar : FeatureOB d K n)
    (hmin : IsHardMaxMinimizer WStar HStar) (hpos : 0 < rhoOneVsRest WStar)
    (h_no_rattler : ∀ k : Fin K, ¬ IsSoftmaxRattler WStar k) :
    gnc1Metric HStar = 0 := by
  refine gnc1Metric_eq_zero_of_collapse HStar fun k i ↦ ?_
  obtain ⟨h1, _, h3⟩ := nc1_variability_collapse hn hK WStar HStar hmin hpos k (h_no_rattler k)
  exact (congrArg Subtype.val (h1 i)).trans h3.symm

/-- Vanishing of `gnc1Metric HStar = 0` for any HardMax minimizer in dimension `2 ≤ d` when no
class is a Softmax rattler. -/
theorem nc1_gnc1Metric_eq_zero_of_two_le {d K n : ℕ}
    (hd : 2 ≤ d) (hn : 1 ≤ n) (hK : 2 ≤ K) (WStar : OB d K) (HStar : FeatureOB d K n)
    (hmin : IsHardMaxMinimizer WStar HStar)
    (h_no_rattler : ∀ k : Fin K, ¬ IsSoftmaxRattler WStar k) :
    gnc1Metric HStar = 0 :=
  nc1_gnc1Metric_eq_zero hn hK WStar HStar hmin
    ((hardMaxLoss_eq_neg_rhoOneVsRest_of_isHardMaxMinimizer hn hK WStar HStar hmin).2 hd).2
    h_no_rattler

private lemma not_injective_ob_fin_one {K : ℕ} (hK3 : 3 ≤ K) (W : OB 1 K) :
    ¬ Function.Injective W := by
  intro hinj
  let k₀ : Fin K := ⟨0, by omega⟩
  let k₁ : Fin K := ⟨1, by omega⟩
  let k₂ : Fin K := ⟨2, by omega⟩
  have h01 : W k₀ ≠ W k₁ := fun h ↦ Fin.ne_of_val_ne (by simp [k₀, k₁]) (hinj h)
  have h02 : W k₀ ≠ W k₂ := fun h ↦ Fin.ne_of_val_ne (by simp [k₀, k₂]) (hinj h)
  have h12 : W k₁ ≠ W k₂ := fun h ↦ Fin.ne_of_val_ne (by simp [k₁, k₂]) (hinj h)
  have ext1 : ∀ u v : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
      (u : EuclideanSpace ℝ (Fin 1)) 0 = (v : EuclideanSpace ℝ (Fin 1)) 0 → u = v :=
    fun _ _ huv ↦ Subtype.ext (PiLp.ext fun i ↦ by fin_cases i; exact huv)
  rcases fin_one_sphere_coord (W k₀) with c₀ | c₀ <;>
    rcases fin_one_sphere_coord (W k₁) with c₁ | c₁ <;>
    rcases fin_one_sphere_coord (W k₂) with c₂ | c₂
  · exact h01 (ext1 _ _ (c₀.trans c₁.symm))
  · exact h01 (ext1 _ _ (c₀.trans c₁.symm))
  · exact h02 (ext1 _ _ (c₀.trans c₂.symm))
  · exact h12 (ext1 _ _ (c₁.trans c₂.symm))
  · exact h12 (ext1 _ _ (c₁.trans c₂.symm))
  · exact h02 (ext1 _ _ (c₀.trans c₂.symm))
  · exact h01 (ext1 _ _ (c₀.trans c₁.symm))
  · exact h01 (ext1 _ _ (c₀.trans c₁.symm))

/-- Boundary counterexample in dimension `d = 1` with `K = 3` classes and `n = 2` samples per
class: there exist `WStar : OB 1 3` and `HStar : FeatureOB 1 3 2` such that `(WStar, HStar)`
globally minimizes `hardMaxLoss` and no class is a Softmax rattler, yet `HStar 0 0 ≠ HStar 0 1`. -/
theorem nc1_d_eq_one_counterexample :
    ∃ (WStar : OB 1 3) (HStar : FeatureOB 1 3 2),
      IsHardMaxMinimizer WStar HStar ∧
      (∀ k : Fin 3, ¬ IsSoftmaxRattler WStar k) ∧
      HStar 0 0 ≠ HStar 0 1 := by
  let e₀ : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 := stdUnitVec (le_refl 1)
  let neg_e₀ : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
    ⟨-(e₀ : EuclideanSpace ℝ (Fin 1)), by simp [mem_sphere_zero_iff_norm.1 e₀.2]⟩
  let WStar : OB 1 3 := fun _ ↦ e₀
  let HStar : FeatureOB 1 3 2 := fun _ i ↦ if i = 0 then e₀ else neg_e₀
  refine ⟨WStar, HStar, ?_, ?_, ?_⟩
  · intro W' H'
    have hloss : hardMaxLoss WStar HStar = 0 := by
      refine le_antisymm ?_ ?_
      · rw [hardMaxLoss_le_iff (by omega) (by omega)]
        intro k i k' _
        simp [WStar]
      · exact zero_le_hardMaxLoss_of_not_injective (by omega) (by omega) WStar HStar
          (not_injective_ob_fin_one (le_refl 3) WStar)
    have hW' : rhoOneVsRest W' = 0 :=
      rhoOneVsRest_eq_zero_of_not_injective W' (not_injective_ob_fin_one (le_refl 3) W')
    have hneg : -rhoOneVsRest W' ≤ hardMaxLoss W' H' :=
      neg_rhoOneVsRest_le_hardMaxLoss (by omega) (by omega) W' H'
    linarith
  · intro k
    rw [isSoftmaxRattler_iff, not_ne_iff]
    have hrho : rhoOneVsRest WStar = 0 :=
      rhoOneVsRest_eq_zero_of_not_injective WStar (not_injective_ob_fin_one (le_refl 3) WStar)
    have hdist : oneVsRestDist WStar k = 0 := by
      refine le_antisymm ?_ (oneVsRestDist_nonneg WStar k)
      obtain ⟨j, hj⟩ := erase_fin_nonempty (K := 3) (by omega) k
      have hmem : (WStar k : EuclideanSpace ℝ (Fin 1)) ∈ otherWeightsHull WStar k :=
        subset_convexHull ℝ _ ⟨j, hj, rfl⟩
      simpa using oneVsRestDist_le_norm_sub hmem
    rw [hrho, hdist]
  · intro h
    have h10 : (1 : Fin 2) ≠ (0 : Fin 2) := by decide
    have heq : (e₀ : EuclideanSpace ℝ (Fin 1)) = -(e₀ : EuclideanSpace ℝ (Fin 1)) := by
      have hv : (HStar 0 0 : EuclideanSpace ℝ (Fin 1)) =
          (HStar 0 1 : EuclideanSpace ℝ (Fin 1)) :=
        congrArg Subtype.val h
      simpa [HStar, h10, neg_e₀] using hv
    have h1 : ⟪(e₀ : EuclideanSpace ℝ (Fin 1)), (e₀ : EuclideanSpace ℝ (Fin 1))⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 e₀.2, one_pow]
    have h2 : ⟪(e₀ : EuclideanSpace ℝ (Fin 1)), (e₀ : EuclideanSpace ℝ (Fin 1))⟫ = -1 := by
      conv_rhs => rw [← h1]
      conv_lhs => rhs; rw [heq]
      rw [inner_neg_right]
    linarith

/-! ### 3. Self-Duality ($\mathcal{GNC}_3$) and Equivalence with the Tammes Problem -/

private lemma inner_sub_self_eq_neg_norm_sq_div_two {d K : ℕ} (W : OB d K) (k k' : Fin K) :
    ⟪(W k' : EuclideanSpace ℝ (Fin d)) - (W k : EuclideanSpace ℝ (Fin d)),
      (W k : EuclideanSpace ℝ (Fin d))⟫ =
      -(‖(W k : EuclideanSpace ℝ (Fin d)) - (W k' : EuclideanSpace ℝ (Fin d))‖ ^ 2) / 2 := by
  rw [inner_sub_left, ob_inner_self_eq_one, norm_sub_sq_real, ob_norm_eq_one, ob_norm_eq_one,
    real_inner_comm (W k : EuclideanSpace ℝ (Fin d)) (W k' : EuclideanSpace ℝ (Fin d))]
  ring

/-- Identity relating the self-dual HardMax objective `hardMaxLoss W (fun k _ ↦ W k)` and the
one-vs-one Tammes margin `rhoOneVsOne W` (`1 ≤ n`, `2 ≤ K`). -/
theorem hardMaxLoss_selfDual_eq_neg_rhoOneVsOne_sq_div_two {d K n : ℕ}
    (hn : 1 ≤ n) (hK : 2 ≤ K) (W : OB d K) :
    hardMaxLoss W (fun k (_ : Fin n) ↦ W k) = -(rhoOneVsOne W ^ 2) / 2 := by
  refine le_antisymm ?_ ?_
  · rw [hardMaxLoss_le_iff hn hK]
    intro k _ k' hk'
    rw [inner_sub_self_eq_neg_norm_sq_div_two]
    have hle : rhoOneVsOne W ≤
        ‖(W k : EuclideanSpace ℝ (Fin d)) - (W k' : EuclideanSpace ℝ (Fin d))‖ :=
      rhoOneVsOne_le hK W hk'.symm
    have hsq : rhoOneVsOne W ^ 2 ≤
        ‖(W k : EuclideanSpace ℝ (Fin d)) - (W k' : EuclideanSpace ℝ (Fin d))‖ ^ 2 :=
      (sq_le_sq₀ (rhoOneVsOne_nonneg hK W) (norm_nonneg _)).2 hle
    linarith
  · obtain ⟨k, j, hkj, hrho⟩ := exists_eq_rhoOneVsOne hK W
    have h1 : -(rhoOneVsOne W ^ 2) / 2 =
        ⟪(W j : EuclideanSpace ℝ (Fin d)) - (W k : EuclideanSpace ℝ (Fin d)),
          (W k : EuclideanSpace ℝ (Fin d))⟫ := by
      rw [hrho, inner_sub_self_eq_neg_norm_sq_div_two]
    have h2 : ⟪(W j : EuclideanSpace ℝ (Fin d)) - (W k : EuclideanSpace ℝ (Fin d)),
          (W k : EuclideanSpace ℝ (Fin d))⟫ ≤ sampleHardMax W (W k) k :=
      inner_sub_le_sampleHardMax hK W (W k) hkj.symm
    have h3 : sampleHardMax W (W k) k ≤ hardMaxLoss W (fun k (_ : Fin n) ↦ W k) :=
      sampleHardMax_le_hardMaxLoss hn hK W (fun k (_ : Fin n) ↦ W k) k ⟨0, hn⟩
    linarith

private lemma isTammesCode_iff_hardMaxLoss_selfDual {d K n : ℕ}
    (hn : 1 ≤ n) (hK : 2 ≤ K) (W : OB d K) :
    IsTammesCode W ↔
      ∀ W' : OB d K,
        hardMaxLoss W (fun k (_ : Fin n) ↦ W k) ≤ hardMaxLoss W' (fun k (_ : Fin n) ↦ W' k) := by
  rw [isTammesCode_iff]
  refine forall_congr' fun W' ↦ ?_
  rw [hardMaxLoss_selfDual_eq_neg_rhoOneVsOne_sq_div_two hn hK W,
    hardMaxLoss_selfDual_eq_neg_rhoOneVsOne_sq_div_two hn hK W']
  have hnnW := rhoOneVsOne_nonneg hK W
  have hnnW' := rhoOneVsOne_nonneg hK W'
  constructor
  · intro h
    have hsq : rhoOneVsOne W' ^ 2 ≤ rhoOneVsOne W ^ 2 := (sq_le_sq₀ hnnW' hnnW).2 h
    linarith
  · intro h
    have hsq : rhoOneVsOne W' ^ 2 ≤ rhoOneVsOne W ^ 2 := by linarith
    exact (sq_le_sq₀ hnnW' hnnW).1 hsq

private lemma rhoOneVsRest_le_rhoOneVsOne {d K : ℕ} (hK : 2 ≤ K) (W : OB d K) :
    rhoOneVsRest W ≤ rhoOneVsOne W := by
  rw [le_rhoOneVsOne_iff hK]
  intro k j hkj
  have hj_mem : (W j : EuclideanSpace ℝ (Fin d)) ∈ otherWeightsHull W k :=
    subset_convexHull ℝ _ ⟨j, Finset.mem_erase.2 ⟨hkj.symm, Finset.mem_univ j⟩, rfl⟩
  exact (rhoOneVsRest_le W k).trans (oneVsRestDist_le_norm_sub hj_mem)

private lemma rhoOneVsOne_pos_of_isTammesCode {d K : ℕ}
    (hd : 1 ≤ d) (hK : 2 ≤ K)
    (hNoTammesRattler : ∀ W : OB d K, IsTammesCode W → ∀ k : Fin K, ¬ IsTammesRattler W k)
    (WStar : OB d K) (hTC : IsTammesCode WStar) :
    0 < rhoOneVsOne WStar := by
  by_cases hd2 : 2 ≤ d
  · obtain ⟨W₁, hinj₁⟩ := exists_injective_ob_of_two_le (K := K) hd2
    have hpos_rest : 0 < rhoOneVsRest W₁ := rhoOneVsRest_pos_of_injective hK W₁ hinj₁
    have hle : rhoOneVsRest W₁ ≤ rhoOneVsOne W₁ := rhoOneVsRest_le_rhoOneVsOne hK W₁
    exact lt_of_lt_of_le (lt_of_lt_of_le hpos_rest hle) (hTC W₁)
  · have hd1 : d = 1 := by omega
    subst hd1
    let e₀ : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 := stdUnitVec (le_refl 1)
    let neg_e₀ : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
      ⟨-(e₀ : EuclideanSpace ℝ (Fin 1)), by simp [mem_sphere_zero_iff_norm.1 e₀.2]⟩
    have hnorm_diff :
        ‖(e₀ : EuclideanSpace ℝ (Fin 1)) - (neg_e₀ : EuclideanSpace ℝ (Fin 1))‖ = 2 := by
      have heq : (e₀ : EuclideanSpace ℝ (Fin 1)) - (neg_e₀ : EuclideanSpace ℝ (Fin 1)) =
          (2 : ℝ) • (e₀ : EuclideanSpace ℝ (Fin 1)) := by
        simp only [neg_e₀]
        module
      rw [heq, norm_smul, mem_sphere_zero_iff_norm.1 e₀.2]
      norm_num
    by_cases hK2 : K = 2
    · subst hK2
      let W_ant : OB 1 2 := fun k ↦ if k = 0 then e₀ else neg_e₀
      have h2_le : 2 ≤ rhoOneVsOne W_ant := by
        rw [le_rhoOneVsOne_iff (le_refl 2)]
        intro k j hkj
        fin_cases k <;> fin_cases j
        · exact absurd rfl hkj
        · simpa [W_ant] using hnorm_diff.ge
        · rw [norm_sub_rev]
          simpa [W_ant] using hnorm_diff.ge
        · exact absurd rfl hkj
      exact lt_of_lt_of_le (by norm_num) (h2_le.trans (hTC W_ant))
    · have hK3 : 3 ≤ K := by omega
      have hrho_zero : ∀ W : OB 1 K, rhoOneVsOne W = 0 := by
        intro W
        have hinj := not_injective_ob_fin_one hK3 W
        simp only [Function.Injective, not_forall] at hinj
        obtain ⟨k₁, k₂, hweq, hne⟩ := hinj
        have hle : rhoOneVsOne W ≤ 0 := by
          simpa [hweq] using rhoOneVsOne_le hK W hne
        exact le_antisymm hle (rhoOneVsOne_nonneg hK W)
      let W_bad : OB 1 K := fun k ↦ if k.1 = 0 then neg_e₀ else e₀
      have hTC_bad : IsTammesCode W_bad := fun W' ↦ by
        rw [hrho_zero W', hrho_zero W_bad]
      let k₀ : Fin K := ⟨0, by omega⟩
      have hdist_bad : oneVsOneDist W_bad k₀ = 2 := by
        rw [oneVsOneDist_eq_inf' hK]
        refine le_antisymm ?_ ?_
        · obtain ⟨j, hj⟩ := erase_fin_nonempty hK k₀
          have hj0 : j.1 ≠ 0 := fun h ↦ (Finset.mem_erase.1 hj).1 (Fin.ext h)
          have hle := Finset.inf'_le
            (fun m ↦ ‖(W_bad k₀ : EuclideanSpace ℝ (Fin 1)) -
              (W_bad m : EuclideanSpace ℝ (Fin 1))‖) hj
          have hval : ‖(W_bad k₀ : EuclideanSpace ℝ (Fin 1)) -
              (W_bad j : EuclideanSpace ℝ (Fin 1))‖ = 2 := by
            simp only [W_bad, k₀, ↓reduceIte, hj0]
            rw [norm_sub_rev]
            exact hnorm_diff
          linarith
        · refine Finset.le_inf' (erase_fin_nonempty hK k₀) _ fun j hj ↦ ?_
          have hj0 : j.1 ≠ 0 := fun h ↦ (Finset.mem_erase.1 hj).1 (Fin.ext h)
          simp only [W_bad, k₀, ↓reduceIte, hj0]
          rw [norm_sub_rev]
          exact hnorm_diff.ge
      have hrattler : IsTammesRattler W_bad k₀ := by
        rw [isTammesRattler_iff, hrho_zero W_bad, hdist_bad]
        norm_num
      exact absurd hrattler (hNoTammesRattler W_bad hTC_bad k₀)

private lemma norm_sub_sphere_sq {d : ℕ}
    (u v : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ‖(u : EuclideanSpace ℝ (Fin d)) - (v : EuclideanSpace ℝ (Fin d))‖ ^ 2 =
      2 - 2 * ⟪(u : EuclideanSpace ℝ (Fin d)), (v : EuclideanSpace ℝ (Fin d))⟫ := by
  rw [norm_sub_sq_real, mem_sphere_zero_iff_norm.1 u.2, mem_sphere_zero_iff_norm.1 v.2]
  ring

private lemma norm_sub_sphere_lt_iff {d : ℕ}
    (u₁ v₁ u₂ v₂ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ‖(u₁ : EuclideanSpace ℝ (Fin d)) - (v₁ : EuclideanSpace ℝ (Fin d))‖ <
      ‖(u₂ : EuclideanSpace ℝ (Fin d)) - (v₂ : EuclideanSpace ℝ (Fin d))‖ ↔
      ⟪(u₂ : EuclideanSpace ℝ (Fin d)), (v₂ : EuclideanSpace ℝ (Fin d))⟫ <
        ⟪(u₁ : EuclideanSpace ℝ (Fin d)), (v₁ : EuclideanSpace ℝ (Fin d))⟫ := by
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sphere_sq, norm_sub_sphere_sq]
  constructor <;> intro h <;> linarith

private lemma sup'_sub_const {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℝ) (c : ℝ) :
    s.sup' hs (fun i ↦ f i - c) = s.sup' hs f - c := by
  refine le_antisymm ?_ ?_
  · exact Finset.sup'_le hs _ fun i hi ↦ sub_le_sub_right (Finset.le_sup' f hi) c
  · rw [sub_le_iff_le_add]
    exact Finset.sup'_le hs _ fun i hi ↦
      sub_le_iff_le_add.1 (Finset.le_sup' (fun j ↦ f j - c) hi)

/-- Characterization of self-duality ($\mathcal{GNC}_3$): in any dimension `1 ≤ d` and class
count `2 ≤ K` such that neither Softmax Codes nor Tammes Codes have rattlers, every global
HardMax minimizer `(WStar, HStar)` satisfies self-duality `HStar k i = WStar k` for all `k, i`
if and only if Softmax Codes and Tammes Codes coincide on `OB d K`. -/
theorem nc3_self_duality_iff_softmax_equiv_tammes {d K n : ℕ}
    (hd : 1 ≤ d) (hn : 1 ≤ n) (hK : 2 ≤ K)
    (hNoSoftmaxRattler : ∀ W : OB d K, IsSoftmaxCode W → ∀ k : Fin K, ¬ IsSoftmaxRattler W k)
    (hNoTammesRattler : ∀ W : OB d K, IsTammesCode W → ∀ k : Fin K, ¬ IsTammesRattler W k) :
    (∀ (WStar : OB d K) (HStar : FeatureOB d K n),
      IsHardMaxMinimizer WStar HStar → ∀ (k : Fin K) (i : Fin n), HStar k i = WStar k) ↔
    (∀ W : OB d K, IsSoftmaxCode W ↔ IsTammesCode W) := by
  constructor
  · intro hSelfDual W
    obtain ⟨W₀, hSC₀⟩ := exists_isSoftmaxCode hd hK
    obtain ⟨H₀, hmin₀⟩ := nc2_stronger_converse hn hK W₀ hSC₀
    have hdual₀ : H₀ = fun k (_ : Fin n) ↦ W₀ k :=
      funext fun k ↦ funext fun i ↦ hSelfDual W₀ H₀ hmin₀ k i
    have hmin₀_self : IsHardMaxMinimizer W₀ (fun k (_ : Fin n) ↦ W₀ k) := hdual₀ ▸ hmin₀
    constructor
    · intro hSC
      obtain ⟨H, hmin⟩ := nc2_stronger_converse hn hK W hSC
      have hdual : H = fun k (_ : Fin n) ↦ W k :=
        funext fun k ↦ funext fun i ↦ hSelfDual W H hmin k i
      have hmin_self : IsHardMaxMinimizer W (fun k (_ : Fin n) ↦ W k) := hdual ▸ hmin
      exact (isTammesCode_iff_hardMaxLoss_selfDual hn hK W).2 fun W' ↦
        hmin_self W' (fun k (_ : Fin n) ↦ W' k)
    · intro hTC
      have hle₀ : hardMaxLoss W (fun k (_ : Fin n) ↦ W k) ≤
          hardMaxLoss W₀ (fun k (_ : Fin n) ↦ W₀ k) :=
        (isTammesCode_iff_hardMaxLoss_selfDual hn hK W).1 hTC W₀
      have hmin_self : IsHardMaxMinimizer W (fun k (_ : Fin n) ↦ W k) :=
        fun W' H' ↦ hle₀.trans (hmin₀_self W' H')
      exact nc2_optimal_classifier_is_softmaxCode hn hK W (fun k (_ : Fin n) ↦ W k) hmin_self
  · intro hEquiv WStar HStar hmin kbar ibar
    have hSC : IsSoftmaxCode WStar :=
      nc2_optimal_classifier_is_softmaxCode hn hK WStar HStar hmin
    have hTC : IsTammesCode WStar := (hEquiv WStar).1 hSC
    have hpos_one : 0 < rhoOneVsOne WStar :=
      rhoOneVsOne_pos_of_isTammesCode hd hK hNoTammesRattler WStar hTC
    have hinj : Function.Injective WStar := by
      intro k₁ k₂ hk
      by_contra hne
      have hle : rhoOneVsOne WStar ≤ 0 := by
        simpa [hk] using rhoOneVsOne_le hK WStar hne
      linarith
    have hpos_rest : 0 < rhoOneVsRest WStar := rhoOneVsRest_pos_of_injective hK WStar hinj
    let s : Finset (Fin K) := Finset.univ.erase kbar
    have hs : s.Nonempty := erase_fin_nonempty hK kbar
    have hkbar_notMem :
        (WStar kbar : EuclideanSpace ℝ (Fin d)) ∉ otherWeightsHull WStar kbar :=
      (oneVsRestDist_pos_iff_notMem hK WStar kbar).1
        (hpos_rest.trans_le (rhoOneVsRest_le WStar kbar))
    have hcol : HStar kbar ibar = optimalFeatureFor hK WStar kbar hkbar_notMem :=
      (nc1_variability_collapse hn hK WStar HStar hmin hpos_rest kbar
        (hNoSoftmaxRattler WStar hSC kbar)).1 ibar
    have hshm_le : sampleHardMax WStar (HStar kbar ibar) kbar ≤
        sampleHardMax WStar (WStar kbar) kbar := by
      rw [hcol, sampleHardMax_optimalFeatureFor hK WStar kbar hkbar_notMem]
      exact neg_oneVsRestDist_le_sampleHardMax hK WStar kbar (WStar kbar)
    have hsup_le :
        s.sup' hs (fun k' ↦
          ⟪(WStar k' : EuclideanSpace ℝ (Fin d)),
            (HStar kbar ibar : EuclideanSpace ℝ (Fin d))⟫) ≤
        s.sup' hs (fun k' ↦
          ⟪(WStar k' : EuclideanSpace ℝ (Fin d)),
            (WStar kbar : EuclideanSpace ℝ (Fin d))⟫) +
          ⟪(WStar kbar : EuclideanSpace ℝ (Fin d)),
            (HStar kbar ibar : EuclideanSpace ℝ (Fin d))⟫ - 1 := by
      rw [sampleHardMax_eq_sup' hK, sampleHardMax_eq_sup' hK] at hshm_le
      have hL : s.sup' hs (fun k' ↦
          ⟪(WStar k' : EuclideanSpace ℝ (Fin d)) - (WStar kbar : EuclideanSpace ℝ (Fin d)),
            (HStar kbar ibar : EuclideanSpace ℝ (Fin d))⟫) =
          s.sup' hs (fun k' ↦
            ⟪(WStar k' : EuclideanSpace ℝ (Fin d)),
              (HStar kbar ibar : EuclideanSpace ℝ (Fin d))⟫) -
            ⟪(WStar kbar : EuclideanSpace ℝ (Fin d)),
              (HStar kbar ibar : EuclideanSpace ℝ (Fin d))⟫ := by
        simp_rw [inner_sub_left]
        exact sup'_sub_const s hs _ _
      have hR : s.sup' hs (fun k' ↦
          ⟪(WStar k' : EuclideanSpace ℝ (Fin d)) - (WStar kbar : EuclideanSpace ℝ (Fin d)),
            (WStar kbar : EuclideanSpace ℝ (Fin d))⟫) =
          s.sup' hs (fun k' ↦
            ⟪(WStar k' : EuclideanSpace ℝ (Fin d)),
              (WStar kbar : EuclideanSpace ℝ (Fin d))⟫) - 1 := by
        simp_rw [inner_sub_left, ob_inner_self_eq_one]
        exact sup'_sub_const s hs _ 1
      linarith
    have hsup_ge :
        s.sup' hs (fun k' ↦
          ⟪(WStar k' : EuclideanSpace ℝ (Fin d)),
            (WStar kbar : EuclideanSpace ℝ (Fin d))⟫) ≤
        s.sup' hs (fun k' ↦
          ⟪(WStar k' : EuclideanSpace ℝ (Fin d)),
            (HStar kbar ibar : EuclideanSpace ℝ (Fin d))⟫) := by
      by_contra hlt
      push Not at hlt
      obtain ⟨k₃, hk₃_mem, hk₃_eq⟩ := Finset.exists_mem_eq_sup' hs
        (fun k' ↦ ⟪(WStar k' : EuclideanSpace ℝ (Fin d)),
          (WStar kbar : EuclideanSpace ℝ (Fin d))⟫)
      have hk₃_ne : k₃ ≠ kbar := (Finset.mem_erase.1 hk₃_mem).1
      let W0 : OB d K := Function.update WStar kbar (HStar kbar ibar)
      have hkbar_strict : ∀ j ∈ s,
          rhoOneVsOne WStar <
            ‖(W0 kbar : EuclideanSpace ℝ (Fin d)) - (W0 j : EuclideanSpace ℝ (Fin d))‖ := by
        intro j hj
        have hj_ne : j ≠ kbar := (Finset.mem_erase.1 hj).1
        have hj_le : ⟪(WStar j : EuclideanSpace ℝ (Fin d)),
            (HStar kbar ibar : EuclideanSpace ℝ (Fin d))⟫ ≤
            s.sup' hs (fun k' ↦ ⟪(WStar k' : EuclideanSpace ℝ (Fin d)),
              (HStar kbar ibar : EuclideanSpace ℝ (Fin d))⟫) :=
          Finset.le_sup' (f := fun k' ↦ ⟪(WStar k' : EuclideanSpace ℝ (Fin d)),
            (HStar kbar ibar : EuclideanSpace ℝ (Fin d))⟫) hj
        have hinner_lt : ⟪(WStar j : EuclideanSpace ℝ (Fin d)),
            (HStar kbar ibar : EuclideanSpace ℝ (Fin d))⟫ <
            ⟪(WStar k₃ : EuclideanSpace ℝ (Fin d)),
              (WStar kbar : EuclideanSpace ℝ (Fin d))⟫ := by
          linarith
        have hnorm_lt : ‖(WStar k₃ : EuclideanSpace ℝ (Fin d)) -
            (WStar kbar : EuclideanSpace ℝ (Fin d))‖ <
            ‖(WStar j : EuclideanSpace ℝ (Fin d)) -
              (HStar kbar ibar : EuclideanSpace ℝ (Fin d))‖ :=
          (norm_sub_sphere_lt_iff (WStar k₃) (WStar kbar) (WStar j) (HStar kbar ibar)).2 hinner_lt
        have hW0_kbar : W0 kbar = HStar kbar ibar := Function.update_self kbar _ WStar
        have hW0_j : W0 j = WStar j := Function.update_of_ne hj_ne _ WStar
        have hrho_le : rhoOneVsOne WStar ≤
            ‖(WStar k₃ : EuclideanSpace ℝ (Fin d)) -
              (WStar kbar : EuclideanSpace ℝ (Fin d))‖ :=
          rhoOneVsOne_le hK WStar hk₃_ne
        rw [hW0_kbar, hW0_j, norm_sub_rev]
        exact lt_of_le_of_lt hrho_le hnorm_lt
      have hrho_le_W0 : rhoOneVsOne WStar ≤ rhoOneVsOne W0 := by
        rw [le_rhoOneVsOne_iff hK]
        intro k₁ k₂ hk₁₂
        by_cases hk₁ : k₁ = kbar
        · subst hk₁
          exact (hkbar_strict k₂ (Finset.mem_erase.2 ⟨hk₁₂.symm, Finset.mem_univ k₂⟩)).le
        · by_cases hk₂ : k₂ = kbar
          · subst hk₂
            rw [norm_sub_rev]
            exact (hkbar_strict k₁ (Finset.mem_erase.2 ⟨hk₁₂, Finset.mem_univ k₁⟩)).le
          · have h1 : W0 k₁ = WStar k₁ := Function.update_of_ne hk₁ _ WStar
            have h2 : W0 k₂ = WStar k₂ := Function.update_of_ne hk₂ _ WStar
            rw [h1, h2]
            exact rhoOneVsOne_le hK WStar hk₁₂
      have hTC0 : IsTammesCode W0 := fun W' ↦ (hTC W').trans hrho_le_W0
      have hrho_eq : rhoOneVsOne W0 = rhoOneVsOne WStar :=
        le_antisymm (hTC W0) hrho_le_W0
      have hdist_gt : rhoOneVsOne W0 < oneVsOneDist W0 kbar := by
        rw [oneVsOneDist_eq_inf' hK]
        obtain ⟨j₀, hj₀_mem, hj₀_eq⟩ := Finset.exists_mem_eq_inf' hs
          (fun j ↦ ‖(W0 kbar : EuclideanSpace ℝ (Fin d)) - (W0 j : EuclideanSpace ℝ (Fin d))‖)
        rw [hj₀_eq, hrho_eq]
        exact hkbar_strict j₀ hj₀_mem
      exact absurd (ne_of_lt hdist_gt) (hNoTammesRattler W0 hTC0 kbar)
    have hinner_ge : (1 : ℝ) ≤ ⟪(WStar kbar : EuclideanSpace ℝ (Fin d)),
        (HStar kbar ibar : EuclideanSpace ℝ (Fin d))⟫ := by
      linarith
    have hdiff_sq : ‖(WStar kbar : EuclideanSpace ℝ (Fin d)) -
        (HStar kbar ibar : EuclideanSpace ℝ (Fin d))‖ ^ 2 = 0 := by
      have h1 : ‖(WStar kbar : EuclideanSpace ℝ (Fin d)) -
          (HStar kbar ibar : EuclideanSpace ℝ (Fin d))‖ ^ 2 ≤ 0 := by
        rw [norm_sub_sphere_sq]
        linarith
      exact le_antisymm h1 (sq_nonneg _)
    have hvec_eq : (HStar kbar ibar : EuclideanSpace ℝ (Fin d)) =
        (WStar kbar : EuclideanSpace ℝ (Fin d)) :=
      (sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hdiff_sq))).symm
    exact Subtype.ext hvec_eq

/-- Vanishing of `gnc3Metric WStar HStar = 0` whenever `HStar k i = WStar k` for all `k, i`
(`1 ≤ n`). -/
theorem gnc3Metric_eq_zero_of_selfDual_ob {d K n : ℕ} (hn : 1 ≤ n)
    (WStar : OB d K) (HStar : FeatureOB d K n)
    (hdual : ∀ (k : Fin K) (i : Fin n), HStar k i = WStar k) :
    gnc3Metric WStar HStar = 0 :=
  gnc3Metric_eq_zero_of_selfDual hn WStar HStar fun k i ↦ congrArg Subtype.val (hdual k i)

/-- Vanishing of `gnc3Metric WStar HStar = 0` for any global HardMax minimizer `(WStar, HStar)`
in rattler-free regimes where Softmax Codes and Tammes Codes coincide. -/
theorem nc3_gnc3Metric_eq_zero {d K n : ℕ}
    (hd : 1 ≤ d) (hn : 1 ≤ n) (hK : 2 ≤ K)
    (hNoSoftmaxRattler : ∀ W : OB d K, IsSoftmaxCode W → ∀ k : Fin K, ¬ IsSoftmaxRattler W k)
    (hNoTammesRattler : ∀ W : OB d K, IsTammesCode W → ∀ k : Fin K, ¬ IsTammesRattler W k)
    (hEquiv : ∀ W : OB d K, IsSoftmaxCode W ↔ IsTammesCode W)
    (WStar : OB d K) (HStar : FeatureOB d K n)
    (hmin : IsHardMaxMinimizer WStar HStar) :
    gnc3Metric WStar HStar = 0 :=
  gnc3Metric_eq_zero_of_selfDual_ob hn WStar HStar
    ((nc3_self_duality_iff_softmax_equiv_tammes hd hn hK
      hNoSoftmaxRattler hNoTammesRattler).2 hEquiv WStar HStar hmin)

/-! ### 4. Asymptotic `K → ∞` Equidistribution of Softmax Codes on `S^{d-1}` -/

/-- Equivalence between `InnerProductGeometry.IsMaxOneVsRestSphereCode W` and `IsSoftmaxCode W`
for any configuration `W : OB d K`. -/
theorem isMaxOneVsRestSphereCode_iff_isSoftmaxCode {d K : ℕ} (W : OB d K) :
    InnerProductGeometry.IsMaxOneVsRestSphereCode W ↔ IsSoftmaxCode W :=
  Iff.rfl

/-- Conditional asymptotic weak-star equidistribution of Softmax Codes in dimension `2 ≤ d`:
assuming `InnerProductGeometry.OneVsRestSphereCodeEquidistributionConjecture`, for any `2 ≤ d` and
any sequence `W_K : OB d K` (`K ≥ 2`) of Softmax Codes, the empirical measures
`(1 / K) ∑_{k=0}^{K-1} δ_{W_K(k)}` converge weak-star as `K → ∞` to the normalized uniform
surface measure on `Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1`. -/
theorem softmaxCode_weakStar_tendsto_uniformSphereMeasure_of_conjecture
    (hConj : InnerProductGeometry.OneVsRestSphereCodeEquidistributionConjecture.{0})
    {d : ℕ} (hd : 2 ≤ d)
    (W : ∀ K : ℕ, OB d K) (hSC : ∀ K : ℕ, 2 ≤ K → IsSoftmaxCode (W K))
    (f : C(sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ)) :
    Tendsto (fun K : ℕ ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, f (W K k)) atTop
      (𝓝 (∫ x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, f x
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))) := by
  have hfin : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [finrank_euclideanSpace_fin]
    exact hd
  exact hConj (EuclideanSpace ℝ (Fin d)) hfin W
    (fun K hK ↦ (isMaxOneVsRestSphereCode_iff_isSoftmaxCode (W K)).2 (hSC K hK)) f

/-- Counterexample at `d = 1`: there exist a sequence `W_K : OB 1 K` (`K ≥ 3` Softmax Codes)
and a continuous test function `f₀ : C(S⁰, ℝ)` whose empirical averages converge to `1` whereas
the uniform sphere integral on `S⁰` equals `0`. -/
theorem softmaxCode_d_eq_one_non_equidistribution_counterexample :
    ∃ (W : ∀ K : ℕ, OB 1 K) (f₀ : C(sphere (0 : EuclideanSpace ℝ (Fin 1)) 1, ℝ)),
      (∀ K : ℕ, 3 ≤ K → IsSoftmaxCode (W K)) ∧
      ¬ Tendsto (fun K : ℕ ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, f₀ (W K k)) atTop
        (𝓝 (∫ x : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1, f₀ x
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 1)))) := by
  let W : ∀ K : ℕ, OB 1 K := fun _ _ ↦ stdUnitVec (le_refl 1)
  let f₀ : C(sphere (0 : EuclideanSpace ℝ (Fin 1)) 1, ℝ) :=
    ⟨fun x ↦ (x : EuclideanSpace ℝ (Fin 1)) 0,
      (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_subtype_val⟩
  refine ⟨W, f₀, fun K hK ↦ isSoftmaxCode_iff.2 fun W' ↦ ?_, fun hLim ↦ ?_⟩
  · have hW : rhoOneVsRest (W K) = 0 :=
      rhoOneVsRest_eq_zero_of_not_injective (W K) (not_injective_ob_fin_one hK (W K))
    have hW' : rhoOneVsRest W' = 0 :=
      rhoOneVsRest_eq_zero_of_not_injective W' (not_injective_ob_fin_one hK W')
    rw [hW, hW']
  · have hconst :
        Tendsto (fun K : ℕ ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, f₀ (W K k)) atTop (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with K hK
      have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hval : ∀ k : Fin K, f₀ (W K k) = 1 := fun _ ↦ rfl
      simp [hval, Finset.sum_const, nsmul_eq_mul, inv_mul_cancel₀ hK_ne]
    let μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 1))
    let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) (φ := fun _ ↦ ℝ) 0).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).toContinuousLinearMap
    have hint : MeasureTheory.Integrable
        (fun x : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 ↦ (x : EuclideanSpace ℝ (Fin 1))) μ :=
      continuous_subtype_val.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hzero :
        (∫ x : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1, f₀ x ∂μ) = 0 := by
      change (∫ x : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
        L (x : EuclideanSpace ℝ (Fin 1)) ∂μ) = 0
      rw [L.integral_comp_comm hint, TauCeti.Probability.integral_coe_uniformSphereMeasure,
        map_zero]
    rw [hzero] at hLim
    exact one_ne_zero (tendsto_nhds_unique hconst hLim)

end Papers.arxiv_2310_05351
