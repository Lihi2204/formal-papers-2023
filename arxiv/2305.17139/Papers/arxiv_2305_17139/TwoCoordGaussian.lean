module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junhyung Park, Simon Buchholz, Bernhard
   Schölkopf, Krikamol Muandet, "A Measure-Theoretic Axiomatisation of Causality",
   arXiv:2305.17139 (v1), https://arxiv.org/abs/2305.17139. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_17139.CausalEffect
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Independence.Basic

/-!
# Two-Coordinate Causal Space Constructor and Bivariate Gaussian Helpers

This module provides reusable two-coordinate causal space constructors and bivariate Gaussian
pushforward helpers on top of `ProbabilityTheory.CausalSpace`
(`PaperLib.Statistics.Causal.CausalSpace`) for the examples in Section 2, Section 4.1,
Section 4.2, Remark 3.2(iii), and Appendix D of Park, Buchholz, Schölkopf, and Muandet,
*A Measure-Theoretic Axiomatisation of Causality* (`arXiv:2305.17139v3`), under standard Lean
axioms:

1. **Two-coordinate causal spaces (`twoCoordCausalSpace`)**: constructs a `CausalSpace` on
   `Fin 2 → E₀` from an observational probability measure `P` and single-coordinate Markov kernels
   `k₀` (law of coordinate `1` under intervention on `{0}`) and `k₁` (law of coordinate `0` under
   intervention on `{1}`), together with evaluation formulas and sufficient criteria for trivial
   causal kernels (`IsTrivialCausalKernel`).
2. **Bivariate Gaussian helpers (`gaussianKernel`, `bivariateGaussianPi`)**: real-valued Gaussian
   Markov kernels with measurable mean functions, bivariate Gaussian distributions on `Fin 2 → ℝ`
   pushed forward from `ProbabilityTheory.multivariateGaussian`, coordinate marginals, expectations,
   covariances, variances, and `MemLp _ 2` integrability.

## Main declarations

- `Papers.arxiv_2305_17139.twoCoordCausalSpace`
- `Papers.arxiv_2305_17139.twoCoordCausalSpace_isTrivialCausalKernel_zero`
- `Papers.arxiv_2305_17139.twoCoordCausalSpace_isTrivialCausalKernel_one`
- `Papers.arxiv_2305_17139.gaussianKernel`
- `Papers.arxiv_2305_17139.bivariateGaussianPi`
- `Papers.arxiv_2305_17139.bivariateGaussianPi_map_eval`
- `Papers.arxiv_2305_17139.integral_eval_bivariateGaussianPi`
- `Papers.arxiv_2305_17139.covariance_eval_bivariateGaussianPi`
- `Papers.arxiv_2305_17139.variance_eval_bivariateGaussianPi`
- `Papers.arxiv_2305_17139.memLp_two_eval_bivariateGaussianPi`
-/

public section

namespace Papers.arxiv_2305_17139

open MeasureTheory ProbabilityTheory Set Matrix
open scoped ENNReal NNReal ProbabilityTheory

/-! ### 1. Two-Coordinate Causal Space Constructor -/

section TwoCoordConstructor

variable {E₀ : Type*} [MeasurableSpace E₀]

/-- Forming a two-coordinate vector `![p.1, p.2] : Fin 2 → E₀` from a pair `p : E₀ × E₀` is
measurable. -/
theorem measurable_vecTwo : Measurable (fun p : E₀ × E₀ ↦ (![p.1, p.2] : Fin 2 → E₀)) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  fin_cases i
  · exact measurable_fst
  · exact measurable_snd

private noncomputable def twoCoordKernel (P : Measure (Fin 2 → E₀))
    (k₀ k₁ : Kernel E₀ E₀) [IsMarkovKernel k₀] [IsMarkovKernel k₁] (S : Set (Fin 2)) :
    Kernel[cylinderEvents (X := fun _ : Fin 2 ↦ E₀) S, MeasurableSpace.pi]
      (Fin 2 → E₀) (Fin 2 → E₀) := by
  classical
  exact if h0 : (0 : Fin 2) ∈ S then
    if h1 : (1 : Fin 2) ∈ S then
      Kernel.deterministic
        (mα := cylinderEvents (X := fun _ : Fin 2 ↦ E₀) S) (mβ := MeasurableSpace.pi) id
        (by
          let _ : MeasurableSpace (Fin 2 → E₀) := cylinderEvents (X := fun _ : Fin 2 ↦ E₀) S
          refine measurable_pi_iff.mpr fun i ↦ ?_
          fin_cases i
          · exact measurable_cylinderEvent_apply h0
          · exact measurable_cylinderEvent_apply h1)
    else
      have he₀ :
          @Measurable (Fin 2 → E₀) E₀ (cylinderEvents (X := fun _ : Fin 2 ↦ E₀) S) _
            (Function.eval 0) := measurable_cylinderEvent_apply h0
      let kL :
          Kernel[cylinderEvents (X := fun _ : Fin 2 ↦ E₀) S, ‹MeasurableSpace E₀›]
            (Fin 2 → E₀) E₀ :=
        Kernel.deterministic
          (mα := cylinderEvents (X := fun _ : Fin 2 ↦ E₀) S) (Function.eval 0) he₀
      let kR :
          Kernel[cylinderEvents (X := fun _ : Fin 2 ↦ E₀) S, ‹MeasurableSpace E₀›]
            (Fin 2 → E₀) E₀ :=
        Kernel.comap (mγ := cylinderEvents (X := fun _ : Fin 2 ↦ E₀) S) k₀ (Function.eval 0) he₀
      have _ : IsMarkovKernel kL := Kernel.isMarkovKernel_deterministic _
      have _ : IsMarkovKernel kR := Kernel.IsMarkovKernel.comap _ _
      Kernel.comp
        (mα := cylinderEvents (X := fun _ : Fin 2 ↦ E₀) S) (mγ := MeasurableSpace.pi)
        (Kernel.deterministic (mβ := MeasurableSpace.pi) (fun p : E₀ × E₀ ↦ ![p.1, p.2])
          measurable_vecTwo)
        (Kernel.prod (mα := cylinderEvents (X := fun _ : Fin 2 ↦ E₀) S) kL kR)
  else
    if h1 : (1 : Fin 2) ∈ S then
      have he₁ :
          @Measurable (Fin 2 → E₀) E₀ (cylinderEvents (X := fun _ : Fin 2 ↦ E₀) S) _
            (Function.eval 1) := measurable_cylinderEvent_apply h1
      let kL :
          Kernel[cylinderEvents (X := fun _ : Fin 2 ↦ E₀) S, ‹MeasurableSpace E₀›]
            (Fin 2 → E₀) E₀ :=
        Kernel.comap (mγ := cylinderEvents (X := fun _ : Fin 2 ↦ E₀) S) k₁ (Function.eval 1) he₁
      let kR :
          Kernel[cylinderEvents (X := fun _ : Fin 2 ↦ E₀) S, ‹MeasurableSpace E₀›]
            (Fin 2 → E₀) E₀ :=
        Kernel.deterministic
          (mα := cylinderEvents (X := fun _ : Fin 2 ↦ E₀) S) (Function.eval 1) he₁
      have _ : IsMarkovKernel kL := Kernel.IsMarkovKernel.comap _ _
      have _ : IsMarkovKernel kR := Kernel.isMarkovKernel_deterministic _
      Kernel.comp
        (mα := cylinderEvents (X := fun _ : Fin 2 ↦ E₀) S) (mγ := MeasurableSpace.pi)
        (Kernel.deterministic (mβ := MeasurableSpace.pi) (fun p : E₀ × E₀ ↦ ![p.1, p.2])
          measurable_vecTwo)
        (Kernel.prod (mα := cylinderEvents (X := fun _ : Fin 2 ↦ E₀) S) kL kR)
    else
      @Kernel.const _ _ (cylinderEvents (X := fun _ : Fin 2 ↦ E₀) S) MeasurableSpace.pi P

private instance instIsMarkovKernelTwoCoordKernel (P : Measure (Fin 2 → E₀))
    [IsProbabilityMeasure P] (k₀ k₁ : Kernel E₀ E₀) [IsMarkovKernel k₀] [IsMarkovKernel k₁]
    (S : Set (Fin 2)) : IsMarkovKernel (twoCoordKernel P k₀ k₁ S) := by
  classical
  by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S <;>
    simp only [twoCoordKernel, h0, h1, ↓reduceDIte]
  · exact Kernel.isMarkovKernel_deterministic _
  · have he₀ :
        @Measurable (Fin 2 → E₀) E₀ (cylinderEvents (X := fun _ : Fin 2 ↦ E₀) S) _
          (Function.eval 0) := measurable_cylinderEvent_apply h0
    have _ : IsMarkovKernel
        (Kernel.deterministic
          (mα := cylinderEvents (X := fun _ : Fin 2 ↦ E₀) S) (Function.eval 0) he₀) :=
      Kernel.isMarkovKernel_deterministic _
    have _ : IsMarkovKernel
        (Kernel.comap (mγ := cylinderEvents (X :=
          fun _ : Fin 2 ↦ E₀) S) k₀ (Function.eval 0) he₀) :=
      Kernel.IsMarkovKernel.comap _ _
    infer_instance
  · have he₁ :
        @Measurable (Fin 2 → E₀) E₀ (cylinderEvents (X := fun _ : Fin 2 ↦ E₀) S) _
          (Function.eval 1) := measurable_cylinderEvent_apply h1
    have _ : IsMarkovKernel
        (Kernel.comap (mγ := cylinderEvents (X :=
          fun _ : Fin 2 ↦ E₀) S) k₁ (Function.eval 1) he₁) :=
      Kernel.IsMarkovKernel.comap _ _
    have _ : IsMarkovKernel
        (Kernel.deterministic
          (mα := cylinderEvents (X := fun _ : Fin 2 ↦ E₀) S) (Function.eval 1) he₁) :=
      Kernel.isMarkovKernel_deterministic _
    infer_instance
  · let _ : MeasurableSpace (Fin 2 → E₀) := cylinderEvents (X := fun _ : Fin 2 ↦ E₀) S
    infer_instance

private lemma twoCoordKernel_of_mem_of_mem (P : Measure (Fin 2 → E₀))
    (k₀ k₁ : Kernel E₀ E₀) [IsMarkovKernel k₀] [IsMarkovKernel k₁] {S : Set (Fin 2)}
    (h0 : (0 : Fin 2) ∈ S) (h1 : (1 : Fin 2) ∈ S) (ω : Fin 2 → E₀) :
    twoCoordKernel P k₀ k₁ S ω = Measure.dirac ω := by
  simp only [twoCoordKernel, h0, h1, ↓reduceDIte]
  exact Kernel.deterministic_apply _ ω

private lemma twoCoordKernel_of_mem_of_notMem (P : Measure (Fin 2 → E₀))
    (k₀ k₁ : Kernel E₀ E₀) [IsMarkovKernel k₀] [IsMarkovKernel k₁] {S : Set (Fin 2)}
    (h0 : (0 : Fin 2) ∈ S) (h1 : (1 : Fin 2) ∉ S) (ω : Fin 2 → E₀) :
    twoCoordKernel P k₀ k₁ S ω = (k₀ (ω 0)).map (fun y ↦ ![ω 0, y]) := by
  ext B hB
  have he₀ :
      @Measurable (Fin 2 → E₀) E₀ (cylinderEvents (X := fun _ : Fin 2 ↦ E₀) S) _
        (Function.eval 0) := measurable_cylinderEvent_apply h0
  let kL :
      Kernel[cylinderEvents (X := fun _ : Fin 2 ↦ E₀) S, ‹MeasurableSpace E₀›]
        (Fin 2 → E₀) E₀ :=
    Kernel.deterministic
      (mα := cylinderEvents (X := fun _ : Fin 2 ↦ E₀) S) (Function.eval 0) he₀
  let kR :
      Kernel[cylinderEvents (X := fun _ : Fin 2 ↦ E₀) S, ‹MeasurableSpace E₀›]
        (Fin 2 → E₀) E₀ :=
    Kernel.comap (mγ := cylinderEvents (X := fun _ : Fin 2 ↦ E₀) S) k₀ (Function.eval 0) he₀
  have _ : IsMarkovKernel kL := Kernel.isMarkovKernel_deterministic _
  have _ : IsMarkovKernel kR := Kernel.IsMarkovKernel.comap _ _
  let kDet : Kernel[_, MeasurableSpace.pi] (E₀ × E₀) (Fin 2 → E₀) :=
    Kernel.deterministic (mβ := MeasurableSpace.pi) (fun p : E₀ × E₀ ↦ ![p.1, p.2])
      measurable_vecTwo
  have hkDet : Measurable (fun p : E₀ × E₀ ↦ kDet p B) := kDet.measurable_coe hB
  have hdef : twoCoordKernel P k₀ k₁ S =
      Kernel.comp (mα := cylinderEvents (X := fun _ : Fin 2 ↦ E₀) S) (mγ := MeasurableSpace.pi) kDet
        (Kernel.prod (mα := cylinderEvents (X := fun _ : Fin 2 ↦ E₀) S) kL kR) := by
    simp only [twoCoordKernel, h0, h1, ↓reduceDIte]
    rfl
  have hkR : kR ω = k₀ (ω 0) :=
    Kernel.comap_apply (mγ := cylinderEvents (X := fun _ : Fin 2 ↦ E₀) S) k₀ he₀ ω
  rw [hdef,
    Kernel.comp_apply'
      (mα := cylinderEvents (X := fun _ : Fin 2 ↦ E₀) S) (mγ := MeasurableSpace.pi) _ _ ω hB,
    Kernel.lintegral_deterministic_prod
      (mα := cylinderEvents (X := fun _ : Fin 2 ↦ E₀) S) he₀ kR ω hkDet,
    hkR]
  dsimp only [Function.eval]
  have hmeas_inj : Measurable (fun y : E₀ ↦ (![ω 0, y] : Fin 2 → E₀)) :=
    measurable_vecTwo.comp (measurable_const.prodMk measurable_id)
  have heval : ∀ y : E₀, kDet (ω 0, y) B =
      ((fun y' : E₀ ↦ (![ω 0, y'] : Fin 2 → E₀)) ⁻¹' B).indicator 1 y := by
    intro y
    rw [Kernel.deterministic_apply (mβ := MeasurableSpace.pi),
      Measure.dirac_apply' (![ω 0, y]) hB]
    rfl
  simp_rw [heval]
  rw [lintegral_indicator_one (hmeas_inj hB), Measure.map_apply hmeas_inj hB]

private lemma twoCoordKernel_of_notMem_of_mem (P : Measure (Fin 2 → E₀))
    (k₀ k₁ : Kernel E₀ E₀) [IsMarkovKernel k₀] [IsMarkovKernel k₁] {S : Set (Fin 2)}
    (h0 : (0 : Fin 2) ∉ S) (h1 : (1 : Fin 2) ∈ S) (ω : Fin 2 → E₀) :
    twoCoordKernel P k₀ k₁ S ω = (k₁ (ω 1)).map (fun x ↦ ![x, ω 1]) := by
  ext B hB
  have he₁ :
      @Measurable (Fin 2 → E₀) E₀ (cylinderEvents (X := fun _ : Fin 2 ↦ E₀) S) _
        (Function.eval 1) := measurable_cylinderEvent_apply h1
  let kL :
      Kernel[cylinderEvents (X := fun _ : Fin 2 ↦ E₀) S, ‹MeasurableSpace E₀›]
        (Fin 2 → E₀) E₀ :=
    Kernel.comap (mγ := cylinderEvents (X := fun _ : Fin 2 ↦ E₀) S) k₁ (Function.eval 1) he₁
  let kR :
      Kernel[cylinderEvents (X := fun _ : Fin 2 ↦ E₀) S, ‹MeasurableSpace E₀›]
        (Fin 2 → E₀) E₀ :=
    Kernel.deterministic
      (mα := cylinderEvents (X := fun _ : Fin 2 ↦ E₀) S) (Function.eval 1) he₁
  have _ : IsMarkovKernel kL := Kernel.IsMarkovKernel.comap _ _
  have _ : IsMarkovKernel kR := Kernel.isMarkovKernel_deterministic _
  let kDet : Kernel[_, MeasurableSpace.pi] (E₀ × E₀) (Fin 2 → E₀) :=
    Kernel.deterministic (mβ := MeasurableSpace.pi) (fun p : E₀ × E₀ ↦ ![p.1, p.2])
      measurable_vecTwo
  have hkDet : Measurable (fun p : E₀ × E₀ ↦ kDet p B) := kDet.measurable_coe hB
  have hdef : twoCoordKernel P k₀ k₁ S =
      Kernel.comp (mα := cylinderEvents (X := fun _ : Fin 2 ↦ E₀) S) (mγ := MeasurableSpace.pi) kDet
        (Kernel.prod (mα := cylinderEvents (X := fun _ : Fin 2 ↦ E₀) S) kL kR) := by
    simp only [twoCoordKernel, h0, h1, ↓reduceDIte]
    rfl
  have hkL : kL ω = k₁ (ω 1) :=
    Kernel.comap_apply (mγ := cylinderEvents (X := fun _ : Fin 2 ↦ E₀) S) k₁ he₁ ω
  rw [hdef,
    Kernel.comp_apply'
      (mα := cylinderEvents (X := fun _ : Fin 2 ↦ E₀) S) (mγ := MeasurableSpace.pi) _ _ ω hB,
    Kernel.lintegral_prod_deterministic
      (mα := cylinderEvents (X := fun _ : Fin 2 ↦ E₀) S) he₁ kL ω hkDet,
    hkL]
  dsimp only [Function.eval]
  have hmeas_inj : Measurable (fun x : E₀ ↦ (![x, ω 1] : Fin 2 → E₀)) :=
    measurable_vecTwo.comp (measurable_id.prodMk measurable_const)
  have heval : ∀ x : E₀, kDet (x, ω 1) B =
      ((fun x' : E₀ ↦ (![x', ω 1] : Fin 2 → E₀)) ⁻¹' B).indicator 1 x := by
    intro x
    rw [Kernel.deterministic_apply (mβ := MeasurableSpace.pi),
      Measure.dirac_apply' (![x, ω 1]) hB]
    rfl
  simp_rw [heval]
  rw [lintegral_indicator_one (hmeas_inj hB), Measure.map_apply hmeas_inj hB]

private lemma twoCoordKernel_of_notMem_of_notMem (P : Measure (Fin 2 → E₀))
    (k₀ k₁ : Kernel E₀ E₀) [IsMarkovKernel k₀] [IsMarkovKernel k₁] {S : Set (Fin 2)}
    (h0 : (0 : Fin 2) ∉ S) (h1 : (1 : Fin 2) ∉ S) (ω : Fin 2 → E₀) :
    twoCoordKernel P k₀ k₁ S ω = P := by
  simp only [twoCoordKernel, h0, h1, ↓reduceDIte]
  rfl

/-- Construct a two-coordinate causal space on `Fin 2 → E₀` from an observational probability
measure `P` and single-coordinate Markov kernels `k₀` (law of coordinate `1` under an intervention
fixing coordinate `0`) and `k₁` (law of coordinate `0` under an intervention fixing coordinate
`1`). -/
noncomputable def twoCoordCausalSpace (P : Measure (Fin 2 → E₀)) [IsProbabilityMeasure P]
    (k₀ k₁ : Kernel E₀ E₀) [IsMarkovKernel k₀] [IsMarkovKernel k₁] :
    CausalSpace (fun _ : Fin 2 ↦ E₀) where
  obs := P
  kernel := twoCoordKernel P k₀ k₁
  isMarkovKernel_kernel := instIsMarkovKernelTwoCoordKernel P k₀ k₁
  kernel_empty := fun ω ↦
    twoCoordKernel_of_notMem_of_notMem P k₀ k₁ (notMem_empty 0) (notMem_empty 1) ω
  kernel_inter_eq_indicator_mul := fun S ω A B hA hB ↦ by
    classical
    by_cases h0 : (0 : Fin 2) ∈ S
    · by_cases h1 : (1 : Fin 2) ∈ S
      · rw [twoCoordKernel_of_mem_of_mem P k₀ k₁ h0 h1 ω,
          Measure.dirac_apply' ω ((cylinderEvents_le_pi A hA).inter hB),
          Measure.dirac_apply' ω hB]
        by_cases hω : ω ∈ A
        · by_cases hωB : ω ∈ B <;> simp [hω, hωB]
        · have hnot : ω ∉ A ∩ B := fun h ↦ hω h.1
          rw [indicator_of_notMem hnot, indicator_of_notMem hω, zero_mul]
      · rw [twoCoordKernel_of_mem_of_notMem P k₀ k₁ h0 h1 ω]
        have hmeas_inj : Measurable (fun y : E₀ ↦ (![ω 0, y] : Fin 2 → E₀)) :=
          measurable_vecTwo.comp (measurable_const.prodMk measurable_id)
        rw [Measure.map_apply hmeas_inj ((cylinderEvents_le_pi A hA).inter hB),
          Measure.map_apply hmeas_inj hB, preimage_inter]
        have hiff : ∀ y : E₀, (![ω 0, y] : Fin 2 → E₀) ∈ A ↔ ω ∈ A := by
          intro y
          refine mem_of_measurableSet_cylinderEvents hA fun i hi ↦ ?_
          fin_cases i
          · rfl
          · exact (h1 hi).elim
        by_cases hω : ω ∈ A
        · have huniv : (fun y : E₀ ↦ (![ω 0, y] : Fin 2 → E₀)) ⁻¹' A = univ :=
            eq_univ_iff_forall.mpr fun y ↦ (hiff y).mpr hω
          rw [huniv, univ_inter, indicator_of_mem hω, Pi.one_apply, one_mul]
        · have hemp : (fun y : E₀ ↦ (![ω 0, y] : Fin 2 → E₀)) ⁻¹' A = ∅ :=
            eq_empty_iff_forall_notMem.mpr fun y hy ↦ hω ((hiff y).mp hy)
          rw [hemp, empty_inter, measure_empty, indicator_of_notMem hω, zero_mul]
    · by_cases h1 : (1 : Fin 2) ∈ S
      · rw [twoCoordKernel_of_notMem_of_mem P k₀ k₁ h0 h1 ω]
        have hmeas_inj : Measurable (fun x : E₀ ↦ (![x, ω 1] : Fin 2 → E₀)) :=
          measurable_vecTwo.comp (measurable_id.prodMk measurable_const)
        rw [Measure.map_apply hmeas_inj ((cylinderEvents_le_pi A hA).inter hB),
          Measure.map_apply hmeas_inj hB, preimage_inter]
        have hiff : ∀ x : E₀, (![x, ω 1] : Fin 2 → E₀) ∈ A ↔ ω ∈ A := by
          intro x
          refine mem_of_measurableSet_cylinderEvents hA fun i hi ↦ ?_
          fin_cases i
          · exact (h0 hi).elim
          · rfl
        by_cases hω : ω ∈ A
        · have huniv : (fun x : E₀ ↦ (![x, ω 1] : Fin 2 → E₀)) ⁻¹' A = univ :=
            eq_univ_iff_forall.mpr fun x ↦ (hiff x).mpr hω
          rw [huniv, univ_inter, indicator_of_mem hω, Pi.one_apply, one_mul]
        · have hemp : (fun x : E₀ ↦ (![x, ω 1] : Fin 2 → E₀)) ⁻¹' A = ∅ :=
            eq_empty_iff_forall_notMem.mpr fun x hx ↦ hω ((hiff x).mp hx)
          rw [hemp, empty_inter, measure_empty, indicator_of_notMem hω, zero_mul]
      · rw [twoCoordKernel_of_notMem_of_notMem P k₀ k₁ h0 h1 ω]
        have hSempty : S = ∅ := by
          ext i; fin_cases i <;> simp [h0, h1]
        rw [hSempty, cylinderEvents_empty] at hA
        rcases MeasurableSpace.measurableSet_bot_iff.mp hA with rfl | rfl <;> simp

/-- The observational measure of `twoCoordCausalSpace P k₀ k₁` is `P`. -/
@[simp]
theorem twoCoordCausalSpace_obs (P : Measure (Fin 2 → E₀)) [IsProbabilityMeasure P]
    (k₀ k₁ : Kernel E₀ E₀) [IsMarkovKernel k₀] [IsMarkovKernel k₁] :
    (twoCoordCausalSpace P k₀ k₁).obs = P := by rfl

/-- When both `0 ∈ S` and `1 ∈ S`, `(twoCoordCausalSpace P k₀ k₁).kernel S ω = Measure.dirac ω`. -/
theorem twoCoordCausalSpace_kernel_of_mem_of_mem (P : Measure (Fin 2 → E₀))
    [IsProbabilityMeasure P] (k₀ k₁ : Kernel E₀ E₀) [IsMarkovKernel k₀] [IsMarkovKernel k₁]
    {S : Set (Fin 2)} (h0 : (0 : Fin 2) ∈ S) (h1 : (1 : Fin 2) ∈ S) (ω : Fin 2 → E₀) :
    (twoCoordCausalSpace P k₀ k₁).kernel S ω = Measure.dirac ω :=
  twoCoordKernel_of_mem_of_mem P k₀ k₁ h0 h1 ω

/-- When `0 ∈ S` and `1 ∉ S`, `(twoCoordCausalSpace P k₀ k₁).kernel S ω` pushes `k₀ (ω 0)` forward
along `y ↦ ![ω 0, y]`. -/
theorem twoCoordCausalSpace_kernel_of_mem_of_notMem (P : Measure (Fin 2 → E₀))
    [IsProbabilityMeasure P] (k₀ k₁ : Kernel E₀ E₀) [IsMarkovKernel k₀] [IsMarkovKernel k₁]
    {S : Set (Fin 2)} (h0 : (0 : Fin 2) ∈ S) (h1 : (1 : Fin 2) ∉ S) (ω : Fin 2 → E₀) :
    (twoCoordCausalSpace P k₀ k₁).kernel S ω = (k₀ (ω 0)).map (fun y ↦ ![ω 0, y]) :=
  twoCoordKernel_of_mem_of_notMem P k₀ k₁ h0 h1 ω

/-- When `0 ∉ S` and `1 ∈ S`, `(twoCoordCausalSpace P k₀ k₁).kernel S ω` pushes `k₁ (ω 1)` forward
along `x ↦ ![x, ω 1]`. -/
theorem twoCoordCausalSpace_kernel_of_notMem_of_mem (P : Measure (Fin 2 → E₀))
    [IsProbabilityMeasure P] (k₀ k₁ : Kernel E₀ E₀) [IsMarkovKernel k₀] [IsMarkovKernel k₁]
    {S : Set (Fin 2)} (h0 : (0 : Fin 2) ∉ S) (h1 : (1 : Fin 2) ∈ S) (ω : Fin 2 → E₀) :
    (twoCoordCausalSpace P k₀ k₁).kernel S ω = (k₁ (ω 1)).map (fun x ↦ ![x, ω 1]) :=
  twoCoordKernel_of_notMem_of_mem P k₀ k₁ h0 h1 ω

/-- When `0 ∉ S` and `1 ∉ S`, `(twoCoordCausalSpace P k₀ k₁).kernel S ω = P`. -/
theorem twoCoordCausalSpace_kernel_of_notMem_of_notMem (P : Measure (Fin 2 → E₀))
    [IsProbabilityMeasure P] (k₀ k₁ : Kernel E₀ E₀) [IsMarkovKernel k₀] [IsMarkovKernel k₁]
    {S : Set (Fin 2)} (h0 : (0 : Fin 2) ∉ S) (h1 : (1 : Fin 2) ∉ S) (ω : Fin 2 → E₀) :
    (twoCoordCausalSpace P k₀ k₁).kernel S ω = P :=
  twoCoordKernel_of_notMem_of_notMem P k₀ k₁ h0 h1 ω

/-- On `{0}`, `twoCoordCausalSpace` pushes `k₀ (ω 0)` forward along `y ↦ ![ω 0, y]`. -/
theorem twoCoordCausalSpace_kernel_singleton_zero (P : Measure (Fin 2 → E₀))
    [IsProbabilityMeasure P] (k₀ k₁ : Kernel E₀ E₀) [IsMarkovKernel k₀] [IsMarkovKernel k₁]
    (ω : Fin 2 → E₀) :
    (twoCoordCausalSpace P k₀ k₁).kernel {0} ω = (k₀ (ω 0)).map (fun y ↦ ![ω 0, y]) :=
  twoCoordKernel_of_mem_of_notMem P k₀ k₁ (mem_singleton 0) (by decide) ω

/-- On `{1}`, `twoCoordCausalSpace` pushes `k₁ (ω 1)` forward along `x ↦ ![x, ω 1]`. -/
theorem twoCoordCausalSpace_kernel_singleton_one (P : Measure (Fin 2 → E₀))
    [IsProbabilityMeasure P] (k₀ k₁ : Kernel E₀ E₀) [IsMarkovKernel k₀] [IsMarkovKernel k₁]
    (ω : Fin 2 → E₀) :
    (twoCoordCausalSpace P k₀ k₁).kernel {1} ω = (k₁ (ω 1)).map (fun x ↦ ![x, ω 1]) :=
  twoCoordKernel_of_notMem_of_mem P k₀ k₁ (by decide) (mem_singleton 1) ω

/-- On `univ`, `twoCoordCausalSpace` returns `Measure.dirac ω`. -/
@[simp]
theorem twoCoordCausalSpace_kernel_univ (P : Measure (Fin 2 → E₀)) [IsProbabilityMeasure P]
    (k₀ k₁ : Kernel E₀ E₀) [IsMarkovKernel k₀] [IsMarkovKernel k₁] (ω : Fin 2 → E₀) :
    (twoCoordCausalSpace P k₀ k₁).kernel univ ω = Measure.dirac ω :=
  twoCoordKernel_of_mem_of_mem P k₀ k₁ (mem_univ 0) (mem_univ 1) ω

/-- Coordinate-`1` marginal of `(twoCoordCausalSpace P k₀ k₁).kernel {0} ω` equals `k₀ (ω 0)`. -/
@[simp]
theorem twoCoordCausalSpace_kernel_zero_map_snd (P : Measure (Fin 2 → E₀))
    [IsProbabilityMeasure P] (k₀ k₁ : Kernel E₀ E₀) [IsMarkovKernel k₀] [IsMarkovKernel k₁]
    (ω : Fin 2 → E₀) :
    ((twoCoordCausalSpace P k₀ k₁).kernel {0} ω).map (fun v ↦ v 1) = k₀ (ω 0) := by
  have hmeas_inj : Measurable (fun y : E₀ ↦ (![ω 0, y] : Fin 2 → E₀)) :=
    measurable_vecTwo.comp (measurable_const.prodMk measurable_id)
  rw [twoCoordCausalSpace_kernel_singleton_zero,
    Measure.map_map (measurable_pi_apply 1) hmeas_inj]
  have hcomp : ((fun v : Fin 2 → E₀ ↦ v 1) ∘ fun y : E₀ ↦ (![ω 0, y] : Fin 2 → E₀)) = id := rfl
  rw [hcomp, Measure.map_id]

/-- Coordinate-`0` marginal of `(twoCoordCausalSpace P k₀ k₁).kernel {1} ω` equals `k₁ (ω 1)`. -/
@[simp]
theorem twoCoordCausalSpace_kernel_one_map_fst (P : Measure (Fin 2 → E₀))
    [IsProbabilityMeasure P] (k₀ k₁ : Kernel E₀ E₀) [IsMarkovKernel k₀] [IsMarkovKernel k₁]
    (ω : Fin 2 → E₀) :
    ((twoCoordCausalSpace P k₀ k₁).kernel {1} ω).map (fun v ↦ v 0) = k₁ (ω 1) := by
  have hmeas_inj : Measurable (fun x : E₀ ↦ (![x, ω 1] : Fin 2 → E₀)) :=
    measurable_vecTwo.comp (measurable_id.prodMk measurable_const)
  rw [twoCoordCausalSpace_kernel_singleton_one,
    Measure.map_map (measurable_pi_apply 0) hmeas_inj]
  have hcomp : ((fun v : Fin 2 → E₀ ↦ v 0) ∘ fun x : E₀ ↦ (![x, ω 1] : Fin 2 → E₀)) = id := rfl
  rw [hcomp, Measure.map_id]

/-- Whenever `k₀` constantly equals the coordinate-`1` marginal of `P`, coordinate `{0}` has a
trivial causal kernel in `twoCoordCausalSpace P k₀ k₁`. -/
theorem twoCoordCausalSpace_isTrivialCausalKernel_zero (P : Measure (Fin 2 → E₀))
    [IsProbabilityMeasure P] (k₀ k₁ : Kernel E₀ E₀) [IsMarkovKernel k₀] [IsMarkovKernel k₁]
    (hk₀ : ∀ x : E₀, k₀ x = P.map (fun v ↦ v 1)) :
    IsTrivialCausalKernel (twoCoordCausalSpace P k₀ k₁) {0} := by
  let C := twoCoordCausalSpace P k₀ k₁
  rw [isTrivialCausalKernel_iff, CausalSpace.hasNoCausalEffectSigma_iff]
  have hcompl : (univ : Set (Fin 2)) \ {0} = {1} := by
    ext i; fin_cases i <;> simp
  rw [hcompl]
  intro A hA
  rw [CausalSpace.hasNoCausalEffect_iff]
  intro S ω
  by_cases h0 : (0 : Fin 2) ∈ S
  · by_cases h1 : (1 : Fin 2) ∈ S
    · have hSuniv : S = univ := by ext i; fin_cases i <;> simp [h0, h1]
      have hSdiff : S \ {0} = {1} := by ext i; fin_cases i <;> simp [h0, h1]
      rw [hSdiff, hSuniv, twoCoordCausalSpace_kernel_univ, C.kernel_apply_self {1} ω hA,
        Measure.dirac_apply' ω (cylinderEvents_le_pi A hA)]
    · have hS0 : S = {0} := by ext i; fin_cases i <;> simp [h0, h1]
      have hSdiff : S \ {0} = ∅ := by ext i; fin_cases i <;> simp [h0, h1]
      have hA1 : ∃ B : Set E₀, MeasurableSet B ∧ A = (fun v : Fin 2 → E₀ ↦ v 1) ⁻¹' B := by
        rw [cylinderEvents_eq_comap_domRestrict] at hA
        rcases hA with ⟨B₀, hB₀, rfl⟩
        let e : E₀ → (∀ s : ({1} : Set (Fin 2)), E₀) := fun y _ ↦ y
        have he : Measurable e := measurable_pi_iff.mpr fun _ ↦ measurable_id
        refine ⟨e ⁻¹' B₀, he hB₀, ?_⟩
        ext v
        have hdom : ({1} : Set (Fin 2)).domRestrict v = e (v 1) := by
          ext ⟨j, hj⟩; rcases mem_singleton_iff.mp hj with rfl; rfl
        simp [hdom]
      rcases hA1 with ⟨B, hB, rfl⟩
      rw [hSdiff, hS0, C.kernel_empty_apply ω, twoCoordCausalSpace_obs,
        ← Measure.map_apply (measurable_pi_apply 1) hB,
        ← Measure.map_apply (measurable_pi_apply 1) hB,
        twoCoordCausalSpace_kernel_zero_map_snd, hk₀ (ω 0)]
  · have hSdiff : S \ {0} = S := by ext i; simp; grind
    rw [hSdiff]

/-- Whenever `k₁` constantly equals the coordinate-`0` marginal of `P`, coordinate `{1}` has a
trivial causal kernel in `twoCoordCausalSpace P k₀ k₁`. -/
theorem twoCoordCausalSpace_isTrivialCausalKernel_one (P : Measure (Fin 2 → E₀))
    [IsProbabilityMeasure P] (k₀ k₁ : Kernel E₀ E₀) [IsMarkovKernel k₀] [IsMarkovKernel k₁]
    (hk₁ : ∀ y : E₀, k₁ y = P.map (fun v ↦ v 0)) :
    IsTrivialCausalKernel (twoCoordCausalSpace P k₀ k₁) {1} := by
  let C := twoCoordCausalSpace P k₀ k₁
  rw [isTrivialCausalKernel_iff, CausalSpace.hasNoCausalEffectSigma_iff]
  have hcompl : (univ : Set (Fin 2)) \ {1} = {0} := by
    ext i; fin_cases i <;> simp
  rw [hcompl]
  intro A hA
  rw [CausalSpace.hasNoCausalEffect_iff]
  intro S ω
  by_cases h1 : (1 : Fin 2) ∈ S
  · by_cases h0 : (0 : Fin 2) ∈ S
    · have hSuniv : S = univ := by ext i; fin_cases i <;> simp [h0, h1]
      have hSdiff : S \ {1} = {0} := by ext i; fin_cases i <;> simp [h0, h1]
      rw [hSdiff, hSuniv, twoCoordCausalSpace_kernel_univ, C.kernel_apply_self {0} ω hA,
        Measure.dirac_apply' ω (cylinderEvents_le_pi A hA)]
    · have hS1 : S = {1} := by ext i; fin_cases i <;> simp [h0, h1]
      have hSdiff : S \ {1} = ∅ := by ext i; fin_cases i <;> simp [h0, h1]
      have hA0 : ∃ B : Set E₀, MeasurableSet B ∧ A = (fun v : Fin 2 → E₀ ↦ v 0) ⁻¹' B := by
        rw [cylinderEvents_eq_comap_domRestrict] at hA
        rcases hA with ⟨B₀, hB₀, rfl⟩
        let e : E₀ → (∀ s : ({0} : Set (Fin 2)), E₀) := fun x _ ↦ x
        have he : Measurable e := measurable_pi_iff.mpr fun _ ↦ measurable_id
        refine ⟨e ⁻¹' B₀, he hB₀, ?_⟩
        ext v
        have hdom : ({0} : Set (Fin 2)).domRestrict v = e (v 0) := by
          ext ⟨j, hj⟩; rcases mem_singleton_iff.mp hj with rfl; rfl
        simp [hdom]
      rcases hA0 with ⟨B, hB, rfl⟩
      rw [hSdiff, hS1, C.kernel_empty_apply ω, twoCoordCausalSpace_obs,
        ← Measure.map_apply (measurable_pi_apply 0) hB,
        ← Measure.map_apply (measurable_pi_apply 0) hB,
        twoCoordCausalSpace_kernel_one_map_fst, hk₁ (ω 1)]
  · have hSdiff : S \ {1} = S := by ext i; simp; grind
    rw [hSdiff]

end TwoCoordConstructor

/-! ### 2. Gaussian Markov Kernels and Bivariate Gaussian Helpers -/

section GaussianHelpers

/-- Real-valued Gaussian Markov kernel `x ↦ gaussianReal (m x) v` with measurable mean `m` and
variance `v`. -/
noncomputable def gaussianKernel (m : ℝ → ℝ) (hm : Measurable m) (v : ℝ≥0) : Kernel ℝ ℝ where
  toFun x := gaussianReal (m x) v
  measurable' := measurable_gaussianReal.comp (hm.prodMk measurable_const)

/-- Pointwise evaluation of `gaussianKernel`. -/
@[simp]
theorem gaussianKernel_apply (m : ℝ → ℝ) (hm : Measurable m) (v : ℝ≥0) (x : ℝ) :
    gaussianKernel m hm v x = gaussianReal (m x) v := by rfl

instance instIsMarkovKernelGaussianKernel (m : ℝ → ℝ) (hm : Measurable m) (v : ℝ≥0) :
    IsMarkovKernel (gaussianKernel m hm v) :=
  ⟨fun x ↦ by rw [gaussianKernel_apply]; infer_instance⟩

/-- Bivariate Gaussian distribution on `Fin 2 → ℝ` with mean vector `μ` and covariance matrix `S`,
obtained by pushing `ProbabilityTheory.multivariateGaussian (WithLp.toLp 2 μ) S` forward along
`WithLp.ofLp`. -/
noncomputable def bivariateGaussianPi (μ : Fin 2 → ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ) :
    Measure (Fin 2 → ℝ) :=
  (multivariateGaussian (WithLp.toLp 2 μ) S).map WithLp.ofLp

/-- Definitional equation for `bivariateGaussianPi`. -/
theorem bivariateGaussianPi_def (μ : Fin 2 → ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ) :
    bivariateGaussianPi μ S = (multivariateGaussian (WithLp.toLp 2 μ) S).map WithLp.ofLp := by
  rfl

instance instIsProbabilityMeasureBivariateGaussianPi (μ : Fin 2 → ℝ)
    (S : Matrix (Fin 2) (Fin 2) ℝ) : IsProbabilityMeasure (bivariateGaussianPi μ S) := by
  have hmeas : Measurable (WithLp.ofLp : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) :=
    (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable
  have hprob_mv : IsProbabilityMeasure (multivariateGaussian (WithLp.toLp 2 μ) S) := by
    unfold multivariateGaussian
    exact ⟨by rw [Measure.map_apply (by fun_prop) .univ, preimage_univ, measure_univ]⟩
  exact ⟨by
    unfold bivariateGaussianPi
    rw [Measure.map_apply hmeas .univ, preimage_univ, measure_univ]⟩

/-- One-dimensional coordinate marginal of `bivariateGaussianPi μ S` for positive semidefinite
`S`. -/
theorem bivariateGaussianPi_map_eval {μ : Fin 2 → ℝ} {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.PosSemidef) (i : Fin 2) :
    (bivariateGaussianPi μ S).map (fun ω ↦ ω i) = gaussianReal (μ i) (S i i).toNNReal := by
  have hmeas_ofLp : Measurable (WithLp.ofLp : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) :=
    (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable
  unfold bivariateGaussianPi
  rw [Measure.map_map (measurable_pi_apply i) hmeas_ofLp]
  exact (measurePreserving_eval_multivariateGaussian (μ := WithLp.toLp 2 μ) hS (i := i)).map_eq

/-- Coordinate expectation under `bivariateGaussianPi μ S` for positive semidefinite `S`. -/
theorem integral_eval_bivariateGaussianPi {μ : Fin 2 → ℝ} {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.PosSemidef) (i : Fin 2) :
    ∫ ω, ω i ∂bivariateGaussianPi μ S = μ i := by
  rw [← integral_id_gaussianReal (μ := μ i) (v := (S i i).toNNReal),
    ← bivariateGaussianPi_map_eval hS i]
  exact (integral_map (f := id) (φ := fun ω : Fin 2 → ℝ ↦ ω i)
    (measurable_pi_apply i).aemeasurable measurable_id'.aestronglyMeasurable).symm

/-- Entrywise covariance formula for `bivariateGaussianPi μ S` for positive semidefinite `S`. -/
theorem covariance_eval_bivariateGaussianPi {μ : Fin 2 → ℝ} {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.PosSemidef) (i j : Fin 2) :
    cov[fun ω ↦ ω i, fun ω ↦ ω j; bivariateGaussianPi μ S] = S i j := by
  have hmeas_ofLp : Measurable (WithLp.ofLp : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) :=
    (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable
  unfold bivariateGaussianPi
  rw [covariance_map (measurable_pi_apply i).aestronglyMeasurable
    (measurable_pi_apply j).aestronglyMeasurable hmeas_ofLp.aemeasurable]
  exact covariance_eval_multivariateGaussian (μ := WithLp.toLp 2 μ) hS i j

/-- Coordinate variance formula for `bivariateGaussianPi μ S` for positive semidefinite `S`. -/
theorem variance_eval_bivariateGaussianPi {μ : Fin 2 → ℝ} {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.PosSemidef) (i : Fin 2) :
    Var[fun ω ↦ ω i; bivariateGaussianPi μ S] = S i i := by
  rw [← covariance_self (measurable_pi_apply i).aemeasurable,
    covariance_eval_bivariateGaussianPi hS i i]

/-- Each coordinate is square-integrable (`MemLp _ 2`) under `bivariateGaussianPi μ S`. -/
theorem memLp_two_eval_bivariateGaussianPi {μ : Fin 2 → ℝ} {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.PosSemidef) (i : Fin 2) :
    MemLp (fun ω : Fin 2 → ℝ ↦ ω i) 2 (bivariateGaussianPi μ S) :=
  (memLp_id_gaussianReal 2).comp_measurePreserving
    ⟨measurable_pi_apply i, bivariateGaussianPi_map_eval hS i⟩

end GaussianHelpers

end Papers.arxiv_2305_17139
