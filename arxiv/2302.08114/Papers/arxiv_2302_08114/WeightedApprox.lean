/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryo Ikehata, Xiaoyan Li, "Energy decay for
   wave equations with a potential and a localized damping", arXiv:2302.08114,
   https://arxiv.org/abs/2302.08114, DOI: https://doi.org/10.1007/s00030-023-00906-3. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_08114.WeightedL2
public import TauCeti.Analysis.Distribution.TestFunction.Lp
public import TauCeti.Analysis.Sobolev.W1p.Zero

import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Weighted `L²(ℝ, w)` Embeddings and Convergence Lemmas

Connects test functions `𝓓((⊤ : Opens ℝ), ℝ)` with `H¹(ℝ)`, `H²(ℝ)`, and `L²(ℝ, w)` and proves
convergence of `invSqrtPotNorm`, `totalEnergy`, `energyNorm`, and `initialDataNorm` along
`H¹ × L²(w)` approximations.

## Main declarations

* `ambientToLp_testFunction_eq_h1ValueL`, `testFunctionToH2`, `h2ToH1L_testFunctionToH2`,
  `h2ValueL_testFunctionToH2`, `h2DerivL_testFunctionToH2_ae`, `h2SecondDerivL_testFunctionToH2_ae`.
* `continuous_weightedWeight`, `exists_weightedWeight_bound_on_closedBall`,
  `memWeightedL2_and_norm_sq_le_of_bound`, `memWeightedL2_of_testFunction`,
  `memWeightedL2_h1ValueL_of_testFunction`.
* `norm_le_weightedL2Norm`, `tendsto_of_tendsto_weightedL2Norm`,
  `tendsto_invSqrtPotNorm_sub_of_weightedL2`, `tendsto_invSqrtPotNorm_of_weightedL2`,
  `tendsto_initialDataNorm_of_weightedL2`, `tendsto_totalEnergy_of_weightedL2`.

## Source correspondence

From `main.tex` (`arXiv:2302.08114`, compiled lines 481–496):

* Section 2 (Proof of Theorem 1.1, norm convergence under approximation):
  `tendsto_initialDataNorm_of_weightedL2`, `tendsto_totalEnergy_of_weightedL2`.

## Formalization Notes

None.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal NNReal Topology

namespace Papers.arxiv_2302_08114

/-! ### Test-function embeddings into `L²(ℝ)`, `H¹(ℝ)`, `H²(ℝ)`, and `L²(ℝ, w)` -/

/-- For any test function `φ : 𝓓((⊤ : Opens ℝ), ℝ)`, `TestFunction.ambientToLp 2 volume φ`
agrees with `TauCeti.h1ValueL (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ)` in `L²(ℝ)`. -/
theorem ambientToLp_testFunction_eq_h1ValueL (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    TestFunction.ambientToLp 2 (volume : Measure ℝ) φ =
      TauCeti.h1ValueL (TauCeti.W1p.ofTestFunctionₗ (volume : Measure ℝ) ⊤ 2 φ) := by
  apply Lp.ext
  filter_upwards [TestFunction.coeFn_ambientToLp (ν := (volume : Measure ℝ)) (p := 2) φ,
    TauCeti.W1p.value_ofTestFunctionₗ_top_ae (mu := (volume : Measure ℝ)) (p := 2) φ] with x h1 h2
  rw [TauCeti.coeFn_h1ValueL, h1, h2]

private lemma contDiff_two_testFunction (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    ContDiff ℝ 2 (φ : ℝ → ℝ) :=
  φ.contDiff.of_le (by norm_num)

private lemma memLp_testFunction (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    MemLp (φ : ℝ → ℝ) 2 (volume : Measure ℝ) :=
  (contDiff_two_testFunction φ).continuous.memLp_of_hasCompactSupport φ.hasCompactSupport

private lemma memLp_deriv_testFunction (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    MemLp (deriv (φ : ℝ → ℝ)) 2 (volume : Measure ℝ) :=
  ((contDiff_two_testFunction φ).continuous_deriv (by norm_num)).memLp_of_hasCompactSupport
    φ.hasCompactSupport.deriv

private lemma memLp_deriv2_testFunction (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    MemLp (deriv (deriv (φ : ℝ → ℝ))) 2 (volume : Measure ℝ) :=
  have hd : ContDiff ℝ 2 (deriv (φ : ℝ → ℝ)) :=
    ((contDiff_infty_iff_deriv.mp φ.contDiff).2).of_le (by norm_num)
  (hd.continuous_deriv (by norm_num)).memLp_of_hasCompactSupport φ.hasCompactSupport.deriv.deriv

/-- Embed a test function `φ : 𝓓((⊤ : Opens ℝ), ℝ)` into `H²(ℝ) = TauCeti.Wkp volume ⊤ 2 2`. -/
def testFunctionToH2 (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    TauCeti.Wkp (volume : Measure ℝ) ⊤ 2 2 :=
  TauCeti.h2OfContDiff (contDiff_two_testFunction φ) (memLp_testFunction φ)
    (memLp_deriv_testFunction φ) (memLp_deriv2_testFunction φ)

/-- Characterization of `testFunctionToH2` for any supplied regularity and `L²` proofs. -/
theorem testFunctionToH2_eq_h2OfContDiff (φ : 𝓓((⊤ : Opens ℝ), ℝ))
    (hc : ContDiff ℝ 2 (φ : ℝ → ℝ)) (h0 : MemLp (φ : ℝ → ℝ) 2 (volume : Measure ℝ))
    (h1 : MemLp (deriv (φ : ℝ → ℝ)) 2 (volume : Measure ℝ))
    (h2 : MemLp (deriv (deriv (φ : ℝ → ℝ))) 2 (volume : Measure ℝ)) :
    testFunctionToH2 φ = TauCeti.h2OfContDiff hc h0 h1 h2 := (rfl)

/-- The `H¹(ℝ)` image of `testFunctionToH2 φ` coincides with `W1p.ofTestFunctionₗ volume ⊤ 2 φ`. -/
theorem h2ToH1L_testFunctionToH2 (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    TauCeti.h2ToH1L (testFunctionToH2 φ) =
      TauCeti.W1p.ofTestFunctionₗ (volume : Measure ℝ) ⊤ 2 φ := by
  apply TauCeti.h1ValueL_injective
  apply Lp.ext
  have h1 := TauCeti.h2ValueL_h2OfContDiff_ae (contDiff_two_testFunction φ) (memLp_testFunction φ)
    (memLp_deriv_testFunction φ) (memLp_deriv2_testFunction φ)
  have h2 := TauCeti.W1p.value_ofTestFunctionₗ_top_ae (mu := (volume : Measure ℝ)) (p := 2) φ
  filter_upwards [h1, h2] with x hx1 hx2
  have hx1' : TauCeti.h2ValueL (testFunctionToH2 φ) x = (φ : ℝ → ℝ) x := hx1
  rw [← TauCeti.h2ValueL_apply, hx1', TauCeti.coeFn_h1ValueL, hx2]

/-- The `L²(ℝ)` value of `testFunctionToH2 φ` equals `TestFunction.ambientToLp 2 volume φ`. -/
theorem h2ValueL_testFunctionToH2 (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    TauCeti.h2ValueL (testFunctionToH2 φ) = TestFunction.ambientToLp 2 (volume : Measure ℝ) φ := by
  rw [TauCeti.h2ValueL_apply, h2ToH1L_testFunctionToH2, ambientToLp_testFunction_eq_h1ValueL]

/-- Almost-everywhere first weak-derivative formula for `testFunctionToH2 φ`. -/
theorem h2DerivL_testFunctionToH2_ae (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    (TauCeti.h2DerivL (testFunctionToH2 φ) : ℝ → ℝ) =ᵐ[volume] deriv (φ : ℝ → ℝ) := by
  rw [testFunctionToH2_eq_h2OfContDiff φ (contDiff_two_testFunction φ) (memLp_testFunction φ)
    (memLp_deriv_testFunction φ) (memLp_deriv2_testFunction φ)]
  exact TauCeti.h2DerivL_h2OfContDiff_ae _ _ _ _

/-- Almost-everywhere second weak-derivative formula for `testFunctionToH2 φ`. -/
theorem h2SecondDerivL_testFunctionToH2_ae (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    (TauCeti.h2SecondDerivL (testFunctionToH2 φ) : ℝ → ℝ) =ᵐ[volume] deriv (deriv (φ : ℝ → ℝ)) := by
  rw [testFunctionToH2_eq_h2OfContDiff φ (contDiff_two_testFunction φ) (memLp_testFunction φ)
    (memLp_deriv_testFunction φ) (memLp_deriv2_testFunction φ)]
  exact TauCeti.h2SecondDerivL_h2OfContDiff_ae _ _ _ _

/-- Continuity of the weight function `w(x) = 1 + V(x)⁻¹` for continuous positive `V`. -/
theorem continuous_weightedWeight {V : ℝ → ℝ} (hVc : Continuous V)
    (hVp : ∀ x : ℝ, 0 < V x) : Continuous (weightedWeight V) := by
  rw [show weightedWeight V = fun x ↦ 1 + (V x)⁻¹ from funext (weightedWeight_def V)]
  exact continuous_const.add (hVc.inv₀ fun x ↦ (hVp x).ne')

/-- Uniform upper bound on `weightedWeight V` over any closed ball `[-R, R]`. -/
theorem exists_weightedWeight_bound_on_closedBall {V : ℝ → ℝ} (hVc : Continuous V)
    (hVp : ∀ x : ℝ, 0 < V x) {R : ℝ} (hR : 0 ≤ R) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ closedBall (0 : ℝ) R, weightedWeight V x ≤ M := by
  have hw_cont : Continuous (weightedWeight V) := continuous_weightedWeight hVc hVp
  obtain ⟨x₀, _, hx₀⟩ := (isCompact_closedBall 0 R).exists_isMaxOn
    ⟨0, mem_closedBall_self hR⟩ hw_cont.continuousOn
  exact ⟨weightedWeight V x₀, weightedWeight_nonneg (fun y ↦ (hVp y).le) x₀, fun x hx ↦ hx₀ hx⟩

/-- Compactly supported `L²` functions belong to `L²(ℝ, w)` with weighted norm bound. -/
theorem memWeightedL2_and_norm_sq_le_of_bound {V : ℝ → ℝ} (hVc : Continuous V)
    (hVp : ∀ x : ℝ, 0 < V x) {R M : ℝ}
    (hbd : ∀ x ∈ closedBall (0 : ℝ) R, weightedWeight V x ≤ M)
    {f : Lp ℝ 2 (volume : Measure ℝ)}
    (hf : ∀ᵐ x : ℝ, x ∉ closedBall (0 : ℝ) R → f x = 0) :
    MemWeightedL2 V f ∧ weightedL2Norm V f ^ 2 ≤ M * ‖f‖ ^ 2 := by
  have hw_cont : Continuous (weightedWeight V) := continuous_weightedWeight hVc hVp
  have hf2 : Integrable (fun x : ℝ ↦ (f x) ^ 2) volume := (Lp.memLp f).integrable_sq
  have hm : AEStronglyMeasurable (fun x : ℝ ↦ weightedWeight V x * (f x) ^ 2) volume :=
    hw_cont.measurable.aestronglyMeasurable.mul hf2.aestronglyMeasurable
  have hmem : MemWeightedL2 V f := by
    rw [memWeightedL2_iff]
    refine (hf2.const_mul M).mono' hm ?_
    filter_upwards [hf] with x hfx
    rw [Real.norm_eq_abs, abs_mul, abs_sq,
      abs_of_nonneg (weightedWeight_nonneg (fun y ↦ (hVp y).le) x)]
    by_cases hx : x ∈ closedBall (0 : ℝ) R
    · exact mul_le_mul_of_nonneg_right (hbd x hx) (sq_nonneg _)
    · simp only [hfx hx, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      positivity
  have hL2 : ∫ x : ℝ, (f x) ^ 2 = ‖f‖ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using Lp.integral_norm_sq_eq_norm_sq f
  have hsq : weightedL2Norm V f ^ 2 ≤ M * ‖f‖ ^ 2 := by
    rw [weightedL2Norm_sq hVp f, ← hL2, ← MeasureTheory.integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun x ↦
        mul_nonneg (weightedWeight_nonneg (fun y ↦ (hVp y).le) x) (sq_nonneg _))
      (hf2.const_mul M) ?_
    filter_upwards [hf] with x hfx
    by_cases hx : x ∈ closedBall (0 : ℝ) R
    · exact mul_le_mul_of_nonneg_right (hbd x hx) (sq_nonneg _)
    · simp only [hfx hx, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      positivity
  exact ⟨hmem, hsq⟩

/-- Any compactly supported test function lies in `L²(ℝ, w)` when `V` is continuous and strictly
positive. -/
theorem memWeightedL2_of_testFunction {V : ℝ → ℝ} (hVc : Continuous V) (hVp : ∀ x : ℝ, 0 < V x)
    (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    MemWeightedL2 V (TestFunction.ambientToLp 2 (volume : Measure ℝ) φ) := by
  obtain ⟨R, hR⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
  let R' : ℝ := max R 0
  have hR0 : 0 ≤ R' := le_max_right R 0
  have hRR' : tsupport (φ : ℝ → ℝ) ⊆ closedBall (0 : ℝ) R' := fun x hx ↦
    mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp (hR hx)).trans (le_max_left R 0))
  obtain ⟨M, _, hbd⟩ := exists_weightedWeight_bound_on_closedBall hVc hVp hR0
  have hae : ∀ᵐ x : ℝ, x ∉ closedBall (0 : ℝ) R' →
      TestFunction.ambientToLp 2 (volume : Measure ℝ) φ x = 0 := by
    filter_upwards [TestFunction.coeFn_ambientToLp (ν := (volume : Measure ℝ)) (p := 2) φ]
      with x hx hxnot
    rw [hx]
    exact image_eq_zero_of_notMem_tsupport fun hmem ↦ hxnot (hRR' hmem)
  exact (memWeightedL2_and_norm_sq_le_of_bound hVc hVp hbd hae).1

/-- The `H¹(ℝ)` value of any test function lies in `L²(ℝ, w)` when `V` is continuous and strictly
positive. -/
theorem memWeightedL2_h1ValueL_of_testFunction {V : ℝ → ℝ} (hVc : Continuous V)
    (hVp : ∀ x : ℝ, 0 < V x) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    MemWeightedL2 V
      (TauCeti.h1ValueL (TauCeti.W1p.ofTestFunctionₗ (volume : Measure ℝ) ⊤ 2 φ)) := by
  rw [← ambientToLp_testFunction_eq_h1ValueL]
  exact memWeightedL2_of_testFunction hVc hVp φ

/-! ### Weighted `L²(ℝ, w)` comparison and convergence lemmas -/

/-- Standard `L²(ℝ)` norm is bounded above by the weighted `L²(ℝ, w)` norm for `f ∈ L²(ℝ, w)`
when `V ≥ 0`. -/
theorem norm_le_weightedL2Norm {V : ℝ → ℝ} (hV_nonneg : ∀ x : ℝ, 0 ≤ V x)
    {f : Lp ℝ 2 (volume : Measure ℝ)} (hf : MemWeightedL2 V f) :
    ‖f‖ ≤ weightedL2Norm V f := by
  have hL2 : ‖f‖ ^ 2 = ∫ x : ℝ, (f x) ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using (Lp.integral_norm_sq_eq_norm_sq f).symm
  have hw_nn : 0 ≤ ∫ x : ℝ, weightedWeight V x * (f x) ^ 2 :=
    integral_nonneg fun x ↦ mul_nonneg (weightedWeight_nonneg hV_nonneg x) (sq_nonneg _)
  have hle : ∫ x : ℝ, (f x) ^ 2 ≤ ∫ x : ℝ, weightedWeight V x * (f x) ^ 2 := by
    refine integral_mono ((Lp.memLp f).integrable_sq) (memWeightedL2_iff V f |>.mp hf) fun x ↦ ?_
    calc (f x) ^ 2 = 1 * (f x) ^ 2 := (one_mul _).symm
      _ ≤ weightedWeight V x * (f x) ^ 2 :=
          mul_le_mul_of_nonneg_right (one_le_weightedWeight hV_nonneg x) (sq_nonneg _)
  have hsq : ‖f‖ ^ 2 ≤ weightedL2Norm V f ^ 2 := by
    rw [hL2, weightedL2Norm_def, Real.sq_sqrt hw_nn]; exact hle
  exact (sq_le_sq₀ (norm_nonneg f) (weightedL2Norm_nonneg V f)).mp hsq

/-- Convergence in `weightedL2Norm` implies convergence in `L²(ℝ)`. -/
theorem tendsto_of_tendsto_weightedL2Norm {V : ℝ → ℝ} (hV_nonneg : ∀ x : ℝ, 0 ≤ V x)
    {f : ℕ → Lp ℝ 2 (volume : Measure ℝ)} {g : Lp ℝ 2 (volume : Measure ℝ)}
    (hmem : ∀ n : ℕ, MemWeightedL2 V (f n - g))
    (htend : Tendsto (fun n : ℕ ↦ weightedL2Norm V (f n - g)) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 g) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend
    (fun n ↦ norm_nonneg (f n - g)) (fun n ↦ norm_le_weightedL2Norm hV_nonneg (hmem n))

/-- Convergence in `weightedL2Norm` of both components implies convergence of
`invSqrtPotNorm a V (u₀ₙ - u₀) (u₁ₙ - u₁) → 0`. -/
theorem tendsto_invSqrtPotNorm_sub_of_weightedL2 {a V : ℝ → ℝ} (ha : IsDampingA1 a)
    (hV : IsPotentialV1 V) {u₀ₙ : ℕ → TauCeti.W1p (volume : Measure ℝ) ⊤ 2}
    {u₁ₙ : ℕ → Lp ℝ 2 (volume : Measure ℝ)} {u₀ : TauCeti.W1p (volume : Measure ℝ) ⊤ 2}
    {u₁ : Lp ℝ 2 (volume : Measure ℝ)}
    (hmem0 : ∀ n : ℕ, MemWeightedL2 V (TauCeti.h1ValueL (u₀ₙ n) - TauCeti.h1ValueL u₀))
    (hmem1 : ∀ n : ℕ, MemWeightedL2 V (u₁ₙ n - u₁))
    (htend0 : Tendsto (fun n : ℕ ↦
      weightedL2Norm V (TauCeti.h1ValueL (u₀ₙ n) - TauCeti.h1ValueL u₀)) atTop (𝓝 0))
    (htend1 : Tendsto (fun n : ℕ ↦ weightedL2Norm V (u₁ₙ n - u₁)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ invSqrtPotNorm a V (u₀ₙ n - u₀) (u₁ₙ n - u₁)) atTop (𝓝 0) := by
  have hrhs : Tendsto (fun n : ℕ ↦ weightedL2Norm V (u₁ₙ n - u₁) +
      ha.isBC.linftyNorm * weightedL2Norm V (TauCeti.h1ValueL (u₀ₙ n - u₀))) atTop (𝓝 0) := by
    have ht0 : Tendsto (fun n : ℕ ↦
        weightedL2Norm V (TauCeti.h1ValueL (u₀ₙ n - u₀))) atTop (𝓝 0) := by
      simpa only [map_sub] using htend0
    simpa only [mul_zero, add_zero] using htend1.add (ht0.const_mul ha.isBC.linftyNorm)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
    (fun n ↦ invSqrtPotNorm_nonneg a V _ _) fun n ↦ ?_
  have hmem0' : MemWeightedL2 V (TauCeti.h1ValueL (u₀ₙ n - u₀)) := by
    rw [map_sub]; exact hmem0 n
  exact invSqrtPotNorm_le ha hV hmem0' (hmem1 n)

/-- Convergence of the weighted initial-data norm `invSqrtPotNorm a V (u₀ₙ n) (u₁ₙ n)`. -/
theorem tendsto_invSqrtPotNorm_of_weightedL2 {a V : ℝ → ℝ} (ha : IsDampingA1 a)
    (hV : IsPotentialV1 V) {u₀ₙ : ℕ → TauCeti.W1p (volume : Measure ℝ) ⊤ 2}
    {u₁ₙ : ℕ → Lp ℝ 2 (volume : Measure ℝ)} {u₀ : TauCeti.W1p (volume : Measure ℝ) ⊤ 2}
    {u₁ : Lp ℝ 2 (volume : Measure ℝ)}
    (hu₀ : MemWeightedL2 V (TauCeti.h1ValueL u₀)) (hu₁ : MemWeightedL2 V u₁)
    (hmem0 : ∀ n : ℕ, MemWeightedL2 V (TauCeti.h1ValueL (u₀ₙ n) - TauCeti.h1ValueL u₀))
    (hmem1 : ∀ n : ℕ, MemWeightedL2 V (u₁ₙ n - u₁))
    (htend0 : Tendsto (fun n : ℕ ↦
      weightedL2Norm V (TauCeti.h1ValueL (u₀ₙ n) - TauCeti.h1ValueL u₀)) atTop (𝓝 0))
    (htend1 : Tendsto (fun n : ℕ ↦ weightedL2Norm V (u₁ₙ n - u₁)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ invSqrtPotNorm a V (u₀ₙ n) (u₁ₙ n)) atTop
      (𝓝 (invSqrtPotNorm a V u₀ u₁)) := by
  have hsub := tendsto_invSqrtPotNorm_sub_of_weightedL2 ha hV hmem0 hmem1 htend0 htend1
  have hnorm : Tendsto (fun n : ℕ ↦
      |invSqrtPotNorm a V (u₀ₙ n) (u₁ₙ n) - invSqrtPotNorm a V u₀ u₁|) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsub
      (fun _ ↦ abs_nonneg _) fun n ↦ ?_
    have hmem0n : MemWeightedL2 V (TauCeti.h1ValueL (u₀ₙ n)) := by
      simpa only [sub_add_cancel] using (hmem0 n).add hu₀
    have hmem1n : MemWeightedL2 V (u₁ₙ n) := by
      simpa only [sub_add_cancel] using (hmem1 n).add hu₁
    have h1 : invSqrtPotNorm a V (u₀ₙ n) (u₁ₙ n) ≤
        invSqrtPotNorm a V u₀ u₁ + invSqrtPotNorm a V (u₀ₙ n - u₀) (u₁ₙ n - u₁) := by
      have hle := invSqrtPotNorm_add_le ha hV hu₀ hu₁ (by rw [map_sub]; exact hmem0 n) (hmem1 n)
      simpa only [add_sub_cancel] using hle
    have h2 : invSqrtPotNorm a V u₀ u₁ ≤
        invSqrtPotNorm a V (u₀ₙ n) (u₁ₙ n) + invSqrtPotNorm a V (u₀ₙ n - u₀) (u₁ₙ n - u₁) := by
      have hle := invSqrtPotNorm_sub_le ha hV hmem0n hmem1n (by rw [map_sub]; exact hmem0 n)
        (hmem1 n)
      simpa only [sub_sub_cancel] using hle
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact tendsto_sub_nhds_zero_iff.mp
    (tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using hnorm))

/-- Convergence of `initialDataNorm μ a V (u₀ₙ n) (u₁ₙ n)` for any `μ ≥ 1` under `H¹ × L²(w)`
convergence. -/
theorem tendsto_initialDataNorm_of_weightedL2 {μ : ℕ} (hμ : 1 ≤ μ) {a V : ℝ → ℝ}
    (ha : IsDampingA1 a) (hV : IsPotentialV1 V)
    {u₀ₙ : ℕ → TauCeti.W1p (volume : Measure ℝ) ⊤ 2} {u₁ₙ : ℕ → Lp ℝ 2 (volume : Measure ℝ)}
    {u₀ : TauCeti.W1p (volume : Measure ℝ) ⊤ 2} {u₁ : Lp ℝ 2 (volume : Measure ℝ)}
    (hu₀ : MemWeightedL2 V (TauCeti.h1ValueL u₀)) (hu₁ : MemWeightedL2 V u₁)
    (htend_h1 : Tendsto u₀ₙ atTop (𝓝 u₀))
    (hmem0 : ∀ n : ℕ, MemWeightedL2 V (TauCeti.h1ValueL (u₀ₙ n) - TauCeti.h1ValueL u₀))
    (hmem1 : ∀ n : ℕ, MemWeightedL2 V (u₁ₙ n - u₁))
    (htend0 : Tendsto (fun n : ℕ ↦
      weightedL2Norm V (TauCeti.h1ValueL (u₀ₙ n) - TauCeti.h1ValueL u₀)) atTop (𝓝 0))
    (htend1 : Tendsto (fun n : ℕ ↦ weightedL2Norm V (u₁ₙ n - u₁)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ initialDataNorm μ a V (u₀ₙ n) (u₁ₙ n)) atTop
      (𝓝 (initialDataNorm μ a V u₀ u₁)) := by
  have htend_u1 : Tendsto u₁ₙ atTop (𝓝 u₁) :=
    tendsto_of_tendsto_weightedL2Norm hV.nonneg hmem1 htend1
  have htend_inv := tendsto_invSqrtPotNorm_of_weightedL2 ha hV hu₀ hu₁ hmem0 hmem1 htend0 htend1
  have hbase : Tendsto (fun n : ℕ ↦
      ‖u₀ₙ n‖ ^ μ + ‖u₁ₙ n‖ ^ μ + invSqrtPotNorm a V (u₀ₙ n) (u₁ₙ n) ^ μ) atTop
      (𝓝 (‖u₀‖ ^ μ + ‖u₁‖ ^ μ + invSqrtPotNorm a V u₀ u₁ ^ μ)) :=
    ((htend_h1.norm.pow μ).add (htend_u1.norm.pow μ)).add (htend_inv.pow μ)
  have hμ_inv : (0 : ℝ) < (μ : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (by omega))
  simpa only [initialDataNorm_def, Function.comp_def] using
    (Real.continuous_rpow_const hμ_inv.le).continuousAt.tendsto.comp hbase

/-- Convergence of `totalEnergy` and `energyNorm` under `H¹ × L²` convergence. -/
theorem tendsto_totalEnergy_of_weightedL2 {V : ℝ → ℝ} (hV : IsPotentialV1 V)
    {u₀ₙ : ℕ → TauCeti.W1p (volume : Measure ℝ) ⊤ 2} {u₁ₙ : ℕ → Lp ℝ 2 (volume : Measure ℝ)}
    {u₀ : TauCeti.W1p (volume : Measure ℝ) ⊤ 2} {u₁ : Lp ℝ 2 (volume : Measure ℝ)}
    (htend_h1 : Tendsto u₀ₙ atTop (𝓝 u₀)) (htend_l2 : Tendsto u₁ₙ atTop (𝓝 u₁)) :
    Tendsto (fun n : ℕ ↦ totalEnergy V hV.isBC (u₀ₙ n) (u₁ₙ n)) atTop
      (𝓝 (totalEnergy V hV.isBC u₀ u₁)) ∧
      Tendsto (fun n : ℕ ↦ energyNorm V hV.isBC (u₀ₙ n) (u₁ₙ n)) atTop
        (𝓝 (energyNorm V hV.isBC u₀ u₁)) := by
  have hd : Tendsto (fun n : ℕ ↦ TauCeti.h1DerivL (u₀ₙ n)) atTop (𝓝 (TauCeti.h1DerivL u₀)) :=
    (TauCeti.h1DerivL.continuous.tendsto u₀).comp htend_h1
  have hs : Tendsto (fun n : ℕ ↦ sqrtPotentialMul V hV.isBC (u₀ₙ n)) atTop
      (𝓝 (sqrtPotentialMul V hV.isBC u₀)) :=
    ((sqrtPotentialMul V hV.isBC).continuous.tendsto u₀).comp htend_h1
  refine ⟨?_, ?_⟩
  · simpa only [totalEnergy_def, Function.comp_def] using
      (((htend_l2.norm.pow 2).add (hd.norm.pow 2)).add (hs.norm.pow 2)).const_mul (2⁻¹ : ℝ)
  · simpa only [energyNorm_def, Function.comp_def] using (htend_l2.norm.add hd.norm).add hs.norm


end Papers.arxiv_2302_08114
