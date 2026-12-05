/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jobst Ziebell, "$\theta$-splitting
   Densities and Reflection Positivity", arXiv:2308.01051, https://arxiv.org/abs/2308.01051v1,
   DOI: https://doi.org/10.1007/s11005-024-01799-8. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_01051.Preliminaries

import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity

/-!
# Reflection Positivity and Gaussian Characterization

Formalization of Section 3 (Definition 3.1, Theorem 3.2 `thm:ReflectionPositiveL2`, and the
centered-Gaussian characterization Theorem 3.3) of Ziebell (*$\theta$-splitting Densities and
Reflection Positivity*, `arXiv:2308.01051v1`), together with an explicit uncentered
counterexample on `DistSpace d` demonstrating why centering is required in Theorem 3.3.

## Main declarations

* `Papers.arxiv_2308_01051.IsReflectionPositive`,
  `Papers.arxiv_2308_01051.isReflectionPositive_def`,
  `Papers.arxiv_2308_01051.isReflectionPositive_iff_fin`: reflection positivity of a Borel
  measure on `DistSpace d`.
* `Papers.arxiv_2308_01051.IsThetaInvariant`,
  `Papers.arxiv_2308_01051.isThetaInvariant_def`: $\theta$-invariance $\theta_* \mu = \mu$.
* `Papers.arxiv_2308_01051.memLp_eval_two_of_isReflectionPositive_analytic`,
  `Papers.arxiv_2308_01051.inner_thetaTest_nonneg_of_isReflectionPositive`: Theorem 3.2
  (`thm:ReflectionPositiveL2`).
* `Papers.arxiv_2308_01051.isReflectionPositive_iff_of_isCenteredGaussian_of_isThetaInvariant`:
  Theorem 3.3 repaired with `ProbabilityTheory.IsCenteredGaussian`.
* `Papers.arxiv_2308_01051.diracDist`,
  `Papers.arxiv_2308_01051.uncenteredCounterexampleMeasure`,
  `Papers.arxiv_2308_01051.isGaussian_uncenteredCounterexampleMeasure`,
  `Papers.arxiv_2308_01051.isThetaInvariant_uncenteredCounterexampleMeasure`,
  `Papers.arxiv_2308_01051.inner_thetaTest_nonneg_uncenteredCounterexampleMeasure`,
  `Papers.arxiv_2308_01051.not_isReflectionPositive_uncenteredCounterexampleMeasure`: explicit
  $\theta$-invariant uncentered Gaussian counterexample on `DistSpace d` satisfying the
  reflection $L^2$-inequality yet failing reflection positivity.

## Source correspondence

* `document.tex`, Section 3 (`Reflection Positivity`):
  * Definition (`lines 209–218`): `IsReflectionPositive`, `IsThetaInvariant`.
  * `\label{thm:ReflectionPositiveL2}` (`lines 222–260`):
    `memLp_eval_two_of_isReflectionPositive_analytic`,
    `inner_thetaTest_nonneg_of_isReflectionPositive`.
  * Theorem 3.3 (`lines 262–281`, repaired with `IsCenteredGaussian`):
    `isReflectionPositive_iff_of_isCenteredGaussian_of_isThetaInvariant`.

## Formalization Notes

* Theorem 3.3 (`document.tex`, lines 262–281) omits the hypothesis that the Gaussian measure $\mu$
  is centered, although its proof uses the centered characteristic-function identity
  $\hat{\mu}(\phi) = \exp(-\tfrac{1}{2}\|\phi\|_{L^2(\mu)}^2)$ and real-valuedness of $\hat{\mu}$.
  `uncenteredCounterexampleMeasure` gives a $\theta$-invariant uncentered Gaussian probability
  measure on `DistSpace d` satisfying $(\phi, \theta\phi)_{L^2(\mu)} \ge 0$ for all
  $\phi \in \mathcal{D}_+$ that is not reflection positive.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_01051

open Complex Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ComplexConjugate ComplexOrder Distributions ENNReal Matrix Papers.arxiv_2308_01051
  TestFunction Topology

section ReflectionPositivityAndInvariance

/-- **Reflection positivity** of a measure $\mu$ on $\mathcal{D}^*_\beta$: for every sequence
$(\phi_n)_{n \in \mathbb{N}}$ in $\mathcal{D}_+$, every complex sequence $(c_n)_{n \in \mathbb{N}}$,
and every $N \in \mathbb{N}$,
$\sum_{m, n = 0}^{N - 1} c_m^* \hat{\mu}(\phi_m - \theta\phi_n) c_n \ge 0$. -/
@[expose] def IsReflectionPositive {d : ℕ} (μ : Measure (DistSpace d)) : Prop :=
  ∀ (N : ℕ) (φ : ℕ → PosTestSpace d) (c : ℕ → ℂ),
    (0 : ℂ) ≤ ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
      star (c m) *
        charFunStrongDual μ
          (StrongDual.evalCLM ℝ (TestSpace d) (inclPos d (φ m) - thetaTest d (inclPos d (φ n)))) *
        c n

/-- Definitional unfolding of `Papers.arxiv_2308_01051.IsReflectionPositive`. -/
theorem isReflectionPositive_def {d : ℕ} (μ : Measure (DistSpace d)) :
    IsReflectionPositive μ =
      (∀ (N : ℕ) (φ : ℕ → PosTestSpace d) (c : ℕ → ℂ),
        (0 : ℂ) ≤ ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
          star (c m) *
            charFunStrongDual μ (StrongDual.evalCLM ℝ (TestSpace d)
              (inclPos d (φ m) - thetaTest d (inclPos d (φ n)))) * c n) :=
  rfl

/-- Finite-index (`Fin N`) characterization of
`Papers.arxiv_2308_01051.IsReflectionPositive`. -/
theorem isReflectionPositive_iff_fin {d : ℕ} (μ : Measure (DistSpace d)) :
    IsReflectionPositive μ ↔
      ∀ (N : ℕ) (φ : Fin N → PosTestSpace d) (c : Fin N → ℂ),
        (0 : ℂ) ≤ ∑ m : Fin N, ∑ n : Fin N,
          star (c m) *
            charFunStrongDual μ (StrongDual.evalCLM ℝ (TestSpace d)
              (inclPos d (φ m) - thetaTest d (inclPos d (φ n)))) * c n := by
  constructor
  · intro h N φ c
    let φ' : ℕ → PosTestSpace d := fun k ↦ if hk : k < N then φ ⟨k, hk⟩ else 0
    let c' : ℕ → ℂ := fun k ↦ if hk : k < N then c ⟨k, hk⟩ else 0
    have h0 := h N φ' c'
    refine le_of_le_of_eq h0 ?_
    rw [← Fin.sum_univ_eq_sum_range (n := N) fun m ↦ ∑ n ∈ Finset.range N,
      star (c' m) * charFunStrongDual μ (StrongDual.evalCLM ℝ (TestSpace d)
        (inclPos d (φ' m) - thetaTest d (inclPos d (φ' n)))) * c' n]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Fin.sum_univ_eq_sum_range (n := N) fun n ↦
      star (c' m.1) * charFunStrongDual μ (StrongDual.evalCLM ℝ (TestSpace d)
        (inclPos d (φ' m.1) - thetaTest d (inclPos d (φ' n)))) * c' n]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp [φ', c', m.isLt, n.isLt]
  · intro h N φ c
    have h0 := h N (fun m ↦ φ m) (fun m ↦ c m)
    refine le_of_le_of_eq h0 ?_
    have h1 :
        (∑ m : Fin N, ∑ n : Fin N,
          star (c m.1) * charFunStrongDual μ (StrongDual.evalCLM ℝ (TestSpace d)
            (inclPos d (φ m.1) - thetaTest d (inclPos d (φ n.1)))) * c n.1) =
          ∑ m ∈ Finset.range N, ∑ n : Fin N,
            star (c m) * charFunStrongDual μ (StrongDual.evalCLM ℝ (TestSpace d)
              (inclPos d (φ m) - thetaTest d (inclPos d (φ n.1)))) * c n.1 :=
      Fin.sum_univ_eq_sum_range (n := N) fun m ↦ ∑ n : Fin N,
        star (c m) * charFunStrongDual μ (StrongDual.evalCLM ℝ (TestSpace d)
          (inclPos d (φ m) - thetaTest d (inclPos d (φ n.1)))) * c n.1
    rw [h1]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    exact Fin.sum_univ_eq_sum_range (n := N) fun n ↦
      star (c m) * charFunStrongDual μ (StrongDual.evalCLM ℝ (TestSpace d)
        (inclPos d (φ m) - thetaTest d (inclPos d (φ n)))) * c n

/-- **Time-reflection invariance** ($\theta$-invariance) of a measure $\mu$ on
$\mathcal{D}^*_\beta$: $\theta_* \mu = \mu$. -/
@[expose] def IsThetaInvariant {d : ℕ} (μ : Measure (DistSpace d)) : Prop :=
  μ.map (thetaDual d) = μ

/-- Definitional unfolding of `Papers.arxiv_2308_01051.IsThetaInvariant`. -/
theorem isThetaInvariant_def {d : ℕ} (μ : Measure (DistSpace d)) :
    IsThetaInvariant μ = (μ.map (thetaDual d) = μ) :=
  rfl

/-- Characterization of `Papers.arxiv_2308_01051.IsThetaInvariant`. -/
@[simp, grind =]
theorem isThetaInvariant_iff {d : ℕ} (μ : Measure (DistSpace d)) :
    IsThetaInvariant μ ↔ μ.map (thetaDual d) = μ :=
  Iff.rfl

/-- Under a $\theta$-invariant measure, `charFunStrongDual` is invariant under $\theta$ on test
functions. -/
theorem IsThetaInvariant.charFunStrongDual_thetaTest {d : ℕ} {μ : Measure (DistSpace d)}
    (hTheta : IsThetaInvariant μ) (φ : TestSpace d) :
    charFunStrongDual μ (StrongDual.evalCLM ℝ (TestSpace d) (thetaTest d φ)) =
      charFunStrongDual μ (StrongDual.evalCLM ℝ (TestSpace d) φ) := by
  let td : DistSpace d →L[ℝ] DistSpace d := (thetaDual d).toContinuousLinearMap
  have hcomp :
      charFunStrongDual μ (StrongDual.evalCLM ℝ (TestSpace d) (thetaTest d φ)) =
        charFunStrongDual (μ.map td) (StrongDual.evalCLM ℝ (TestSpace d) φ) := by
    rw [charFunStrongDual_map μ td (StrongDual.evalCLM ℝ (TestSpace d) φ)]
    rfl
  have hmap : μ.map td = μ := hTheta
  rw [hcomp, hmap]

/-- Under a $\theta$-invariant measure, $\int T(\theta\phi)^2 \, d\mu = \int T(\phi)^2 \, d\mu$.
-/
theorem IsThetaInvariant.integral_sq_thetaTest {d : ℕ} {μ : Measure (DistSpace d)}
    (hTheta : IsThetaInvariant μ) (φ : TestSpace d) :
    ∫ T : DistSpace d, (T (thetaTest d φ)) ^ 2 ∂μ = ∫ T : DistSpace d, (T φ) ^ 2 ∂μ := by
  have hcont : Continuous fun T : DistSpace d ↦ (T φ) ^ 2 :=
    (continuous_eval_const φ).pow 2
  have hmap : ∫ T : DistSpace d, (T φ) ^ 2 ∂(μ.map (thetaDual d)) =
      ∫ T : DistSpace d, (thetaDual d T φ) ^ 2 ∂μ :=
    integral_map (thetaDual d : DistSpace d →L[ℝ] DistSpace d).continuous.measurable.aemeasurable
      hcont.aestronglyMeasurable
  rw [hTheta] at hmap
  simpa only [thetaDual_apply] using hmap.symm

/-- Symmetry $(\phi, \theta\psi)_{L^2(\mu)} = (\psi, \theta\phi)_{L^2(\mu)}$ under a
$\theta$-invariant measure. -/
theorem IsThetaInvariant.integral_mul_thetaTest_symm {d : ℕ} {μ : Measure (DistSpace d)}
    (hTheta : IsThetaInvariant μ) (φ ψ : TestSpace d) :
    ∫ T : DistSpace d, T φ * T (thetaTest d ψ) ∂μ =
      ∫ T : DistSpace d, T ψ * T (thetaTest d φ) ∂μ := by
  have hcont : Continuous fun T : DistSpace d ↦ T ψ * T (thetaTest d φ) :=
    (continuous_eval_const ψ).mul (continuous_eval_const (thetaTest d φ))
  have hmap : ∫ T : DistSpace d, T ψ * T (thetaTest d φ) ∂(μ.map (thetaDual d)) =
      ∫ T : DistSpace d, thetaDual d T ψ * thetaDual d T (thetaTest d φ) ∂μ :=
    integral_map (thetaDual d : DistSpace d →L[ℝ] DistSpace d).continuous.measurable.aemeasurable
      hcont.aestronglyMeasurable
  rw [hTheta] at hmap
  refine (hmap.trans ?_).symm
  refine integral_congr_ae (ae_of_all _ fun T ↦ ?_)
  simp only [thetaDual_apply, thetaTest_thetaTest, mul_comm]

end ReflectionPositivityAndInvariance

section Theorem32

private lemma charFun_map_eval_eq {d : ℕ} (μ : Measure (DistSpace d)) (φ : TestSpace d) (t : ℝ) :
    charFun (μ.map (fun T : DistSpace d ↦ T φ)) t =
      charFunStrongDual μ (StrongDual.evalCLM ℝ (TestSpace d) (t • φ)) := by
  have heq :
      (fun T : DistSpace d ↦ T φ) = (StrongDual.evalCLM ℝ (TestSpace d) φ : DistSpace d → ℝ) :=
    rfl
  rw [heq, charFun_map_eq_charFunStrongDual_smul, map_smul]

private lemma charFun_thetaTest_eq_of_isReflectionPositive {d : ℕ} {μ : Measure (DistSpace d)}
    (hRP : IsReflectionPositive μ) (φ : PosTestSpace d) (t : ℝ) :
    charFunStrongDual μ (StrongDual.evalCLM ℝ (TestSpace d) ((-t) • thetaTest d (inclPos d φ))) =
      star (charFunStrongDual μ (StrongDual.evalCLM ℝ (TestSpace d) (t • inclPos d φ))) := by
  have hRP_fin := (isReflectionPositive_iff_fin μ).mp hRP
  let ψ : Fin 2 → PosTestSpace d := ![t • φ, 0]
  let d11 : ℂ := charFunStrongDual μ (StrongDual.evalCLM ℝ (TestSpace d)
    (inclPos d (t • φ) - thetaTest d (inclPos d (t • φ))))
  let z12 : ℂ := charFunStrongDual μ (StrongDual.evalCLM ℝ (TestSpace d) (inclPos d (t • φ)))
  let z21 : ℂ :=
    charFunStrongDual μ (StrongDual.evalCLM ℝ (TestSpace d) (-thetaTest d (inclPos d (t • φ))))
  let d22 : ℂ := charFunStrongDual μ 0
  have hq (c₀ c₁ : ℂ) :
      (0 : ℂ) ≤ star c₀ * d11 * c₀ + star c₀ * z12 * c₁ + star c₁ * z21 * c₀ +
        star c₁ * d22 * c₁ := by
    have h2 := hRP_fin 2 ψ ![c₀, c₁]
    refine le_of_le_of_eq h2 ?_
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ψ,
      map_zero, sub_zero, zero_sub]
    dsimp only [d11, z12, z21, d22]
    ring
  have hd11_im : d11.im = 0 := by
    have hd11 : (0 : ℂ) ≤ d11 := by simpa using hq 1 0
    exact (Complex.nonneg_iff.mp hd11).2.symm
  have hd22_im : d22.im = 0 := by
    have hd22 : (0 : ℂ) ≤ d22 := by simpa using hq 0 1
    exact (Complex.nonneg_iff.mp hd22).2.symm
  have him_add : z12.im + z21.im = 0 := by
    have h11 := (Complex.nonneg_iff.mp (hq 1 1)).2
    simp only [star_one, one_mul, mul_one, Complex.add_im] at h11
    linarith
  have hre_eq : z12.re = z21.re := by
    have h1i' := hq 1 Complex.I
    have h_calc :
        star (1 : ℂ) * d11 * 1 + star (1 : ℂ) * z12 * Complex.I +
            star Complex.I * z21 * 1 + star Complex.I * d22 * Complex.I =
          d11 + z12 * Complex.I - Complex.I * z21 + d22 := by
      simp only [star_one, one_mul, mul_one, Complex.star_def, Complex.conj_I]
      have hid : -Complex.I * d22 * Complex.I = d22 := by
        calc
          -Complex.I * d22 * Complex.I = -(Complex.I * Complex.I) * d22 := by ring
          _ = -(-1) * d22 := by rw [← sq, Complex.I_sq]
          _ = d22 := by ring
      rw [hid]
      ring
    rw [h_calc] at h1i'
    have h_im := (Complex.nonneg_iff.mp h1i').2
    simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, add_zero] at h_im
    linarith
  have hz : z21 = star z12 := by
    apply Complex.ext
    · exact hre_eq.symm
    · rw [Complex.star_def, Complex.conj_im]
      linarith
  have hz21_eq : (-t) • thetaTest d (inclPos d φ) = -thetaTest d (inclPos d (t • φ)) := by
    rw [neg_smul, map_smul, map_smul]
  have hz12_eq : inclPos d (t • φ) = t • inclPos d φ := map_smul (inclPos d) t φ
  simpa [z21, z12, hz21_eq, hz12_eq] using hz

/-- Under reflection positivity and local complex-analyticity of $t \mapsto \hat{\mu}(t\phi)$
near $0$, both $T \mapsto T(\phi)$ and $T \mapsto T(\theta \phi)$ belong to $L^2(\mu)$ for
every $\phi \in \mathcal{D}_+$. -/
theorem memLp_eval_two_of_isReflectionPositive_analytic {d : ℕ} {μ : Measure (DistSpace d)}
    [IsFiniteMeasure μ] (hRP : IsReflectionPositive μ)
    (han : ∀ φ : PosTestSpace d, ∃ (r : ℝ), 0 < r ∧ ∃ f : ℂ → ℂ,
      DifferentiableOn ℂ f (Metric.ball 0 r) ∧
      ∀ t : ℝ, t ∈ Set.Ioo (-r) r →
        charFunStrongDual μ (StrongDual.evalCLM ℝ (TestSpace d) (t • inclPos d φ)) = f t)
    (φ : PosTestSpace d) :
    MemLp (fun T : DistSpace d ↦ T (inclPos d φ)) 2 μ ∧
      MemLp (fun T : DistSpace d ↦ T (thetaTest d (inclPos d φ))) 2 μ := by
  obtain ⟨r, hr, f, hf, hchar⟩ := han φ
  let ν₁ : Measure ℝ := μ.map (fun T : DistSpace d ↦ T (inclPos d φ))
  let ν₂ : Measure ℝ := μ.map (fun T : DistSpace d ↦ T (thetaTest d (inclPos d φ)))
  have hchar1 : ∀ t : ℝ, t ∈ Set.Ioo (-r) r → charFun ν₁ t = f t := fun t ht ↦ by
    rw [charFun_map_eval_eq]
    exact hchar t ht
  have hchar2 : ∀ t : ℝ, t ∈ Set.Ioo (-r) r → charFun ν₂ t = f t := fun t ht ↦ by
    rw [charFun_map_eval_eq]
    have hstar := charFun_thetaTest_eq_of_isReflectionPositive hRP φ (-t)
    have hconj :
        star (charFunStrongDual μ (StrongDual.evalCLM ℝ (TestSpace d) ((-t) • inclPos d φ))) =
          charFunStrongDual μ (StrongDual.evalCLM ℝ (TestSpace d) (t • inclPos d φ)) := by
      have hneg : (-t) • inclPos d φ = -(t • inclPos d φ) := neg_smul t (inclPos d φ)
      rw [hneg, map_neg, charFunStrongDual_neg, Complex.star_def, Complex.conj_conj]
    have hneg2 : -(-t) = t := neg_neg t
    rw [hneg2] at hstar
    rw [hstar, hconj]
    exact hchar t ht
  have hmem1 : MemLp (id : ℝ → ℝ) 2 ν₁ :=
    PaperLib.ProbabilityTheory.memLp_two_of_charFun_analytic hr hf hchar1
  have hmem2 : MemLp (id : ℝ → ℝ) 2 ν₂ :=
    PaperLib.ProbabilityTheory.memLp_two_of_charFun_analytic hr hf hchar2
  have hmeas1 : Measurable fun T : DistSpace d ↦ T (inclPos d φ) :=
    (continuous_eval_const (inclPos d φ)).measurable
  have hmeas2 : Measurable fun T : DistSpace d ↦ T (thetaTest d (inclPos d φ)) :=
    (continuous_eval_const (thetaTest d (inclPos d φ))).measurable
  refine ⟨?_, ?_⟩
  · exact (memLp_map_measure_iff aestronglyMeasurable_id hmeas1.aemeasurable).mp hmem1
  · exact (memLp_map_measure_iff aestronglyMeasurable_id hmeas2.aemeasurable).mp hmem2

/-- **Reflection $L^2$-positivity**: if $\mu$ is a finite, reflection positive Borel measure on
$\mathcal{D}^*_\beta$ such that $t \mapsto \hat{\mu}(t \phi)$ admits a complex-differentiable
continuation to an open disk around $0 \in \mathbb{C}$ for every $\phi \in \mathcal{D}_+$, then
$(\phi, \theta\phi)_{L^2(\mu)} \ge 0$ for all $\phi \in \mathcal{D}_+$. -/
theorem inner_thetaTest_nonneg_of_isReflectionPositive {d : ℕ} {μ : Measure (DistSpace d)}
    [IsFiniteMeasure μ] (hRP : IsReflectionPositive μ)
    (han : ∀ φ : PosTestSpace d, ∃ (r : ℝ), 0 < r ∧ ∃ f : ℂ → ℂ,
      DifferentiableOn ℂ f (Metric.ball 0 r) ∧
      ∀ t : ℝ, t ∈ Set.Ioo (-r) r →
        charFunStrongDual μ (StrongDual.evalCLM ℝ (TestSpace d) (t • inclPos d φ)) = f t)
    (φ : PosTestSpace d) :
    0 ≤ ∫ T : DistSpace d, T (inclPos d φ) * T (thetaTest d (inclPos d φ)) ∂μ := by
  obtain ⟨hmem1, hmem2⟩ := memLp_eval_two_of_isReflectionPositive_analytic hRP han φ
  have hRP_fin := (isReflectionPositive_iff_fin μ).mp hRP
  let X : DistSpace d → ℝ := fun T ↦ T (inclPos d φ)
  let Y : DistSpace d → ℝ := fun T ↦ T (thetaTest d (inclPos d φ))
  have hint_sq1 : Integrable (fun T ↦ (X T) ^ 2) μ := by
    simpa [X, Real.norm_eq_abs, sq_abs] using hmem1.integrable_norm_pow (by norm_num)
  have hint_sq2 : Integrable (fun T ↦ (Y T) ^ 2) μ := by
    simpa [Y, Real.norm_eq_abs, sq_abs] using hmem2.integrable_norm_pow (by norm_num)
  let bound : DistSpace d → ℝ := fun T ↦ ((X T) ^ 2 + (Y T) ^ 2) / 2
  have hbound_int : Integrable bound μ := (hint_sq1.add hint_sq2).div_const 2
  let seq : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hseq_pos : ∀ n : ℕ, 0 < seq n := fun n ↦ inv_pos.mpr (by positivity)
  have hseq_tend : Tendsto seq atTop (𝓝 0) := by
    simpa [seq] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  let F : ℕ → DistSpace d → ℂ := fun n T ↦
    ((Complex.exp (Complex.I * ((seq n * X T : ℝ) : ℂ)) - 1) / (seq n : ℂ)) *
      ((Complex.exp (Complex.I * ((-(seq n * Y T) : ℝ) : ℂ)) - 1) / (seq n : ℂ))
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) μ := fun n ↦ by
    have hcont : Continuous (F n) := by
      dsimp only [F, X, Y]
      fun_prop
    exact hcont.aestronglyMeasurable
  have hF_bound : ∀ n : ℕ, ∀ᵐ T ∂μ, ‖F n T‖ ≤ bound T := fun n ↦ ae_of_all _ fun T ↦ by
    have h1 : ‖(Complex.exp (Complex.I * ((seq n * X T : ℝ) : ℂ)) - 1) / (seq n : ℂ)‖ ≤ |X T| := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hseq_pos n),
        div_le_iff₀ (hseq_pos n)]
      have hle := Real.norm_exp_I_mul_ofReal_sub_one_le (x := seq n * X T)
      simpa only [Real.norm_eq_abs, abs_mul, abs_of_pos (hseq_pos n), mul_comm |X T|] using hle
    have h2 :
        ‖(Complex.exp (Complex.I * ((-(seq n * Y T) : ℝ) : ℂ)) - 1) / (seq n : ℂ)‖ ≤ |Y T| := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hseq_pos n),
        div_le_iff₀ (hseq_pos n)]
      have hle := Real.norm_exp_I_mul_ofReal_sub_one_le (x := -(seq n * Y T))
      simpa only [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos (hseq_pos n),
        mul_comm |Y T|] using hle
    calc
      ‖F n T‖ = ‖(Complex.exp (Complex.I * ((seq n * X T : ℝ) : ℂ)) - 1) / (seq n : ℂ)‖ *
          ‖(Complex.exp (Complex.I * ((-(seq n * Y T) : ℝ) : ℂ)) - 1) / (seq n : ℂ)‖ :=
        norm_mul _ _
      _ ≤ |X T| * |Y T| := mul_le_mul h1 h2 (norm_nonneg _) (abs_nonneg _)
      _ ≤ bound T := by
        dsimp only [bound]
        nlinarith [sq_nonneg (|X T| - |Y T|), sq_abs (X T), sq_abs (Y T)]
  have hF_lim : ∀ᵐ T ∂μ, Tendsto (fun n ↦ F n T) atTop (𝓝 ((X T * Y T : ℝ) : ℂ)) :=
    ae_of_all _ fun T ↦ by
      have hslope (a : ℝ) :
          Tendsto (fun n : ℕ ↦ (Complex.exp (Complex.I * ((seq n * a : ℝ) : ℂ)) - 1) /
            (seq n : ℂ)) atTop (𝓝 (Complex.I * (a : ℂ))) := by
        have hderiv : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * ((t * a : ℝ) : ℂ)))
            (Complex.I * (a : ℂ)) 0 := by
          have hlin : HasDerivAt (fun t : ℝ ↦ Complex.I * ((t : ℂ) * (a : ℂ)))
              (Complex.I * (a : ℂ)) 0 := by
            have h1 := ((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const (a : ℂ)
            simpa using h1.const_mul Complex.I
          have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * ((t : ℂ) * (a : ℂ))))
              (Complex.exp (Complex.I * (((0 : ℝ) : ℂ) * (a : ℂ))) * (Complex.I * (a : ℂ))) 0 :=
            hlin.cexp
          refine (hexp.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
          · push_cast; rfl
          · simp
        have hs := (hasDerivAt_iff_tendsto_slope.mp hderiv).comp
          (tendsto_nhdsWithin_iff.mpr ⟨hseq_tend, Eventually.of_forall fun n ↦ (hseq_pos n).ne'⟩)
        refine hs.congr fun n ↦ ?_
        simp only [Function.comp_apply, slope_def_module, sub_zero, Complex.real_smul,
          Complex.ofReal_inv, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
        ring
      have hprod := (hslope (X T)).mul (hslope (-Y T))
      have hprod_eq : (Complex.I * (X T : ℂ)) * (Complex.I * (-Y T : ℂ)) =
          ((X T * Y T : ℝ) : ℂ) := by
        calc
          Complex.I * (X T : ℂ) * (Complex.I * (-Y T : ℂ)) =
              -(Complex.I ^ 2) * ((X T : ℂ) * (Y T : ℂ)) := by ring
          _ = (X T : ℂ) * (Y T : ℂ) := by rw [Complex.I_sq]; ring
          _ = ((X T * Y T : ℝ) : ℂ) := by push_cast; rfl
      have hprod_eq' : (Complex.I * (X T : ℂ)) * (Complex.I * ((-Y T : ℝ) : ℂ)) =
          ((X T * Y T : ℝ) : ℂ) := by
        simpa only [Complex.ofReal_neg] using hprod_eq
      rw [hprod_eq'] at hprod
      refine hprod.congr' (Eventually.of_forall fun n ↦ ?_)
      simp [F, mul_neg]
  have hdom :
      Tendsto (fun n : ℕ ↦ ∫ T : DistSpace d, F n T ∂μ)
        atTop (𝓝 (∫ T : DistSpace d, ((X T * Y T : ℝ) : ℂ) ∂μ)) :=
    tendsto_integral_of_dominated_convergence bound hF_meas hbound_int hF_bound hF_lim
  have hnonneg : ∀ n : ℕ, (0 : ℝ) ≤ (∫ T : DistSpace d, F n T ∂μ).re := fun n ↦ by
    let lam : ℝ := seq n
    let c : Fin 2 → ℂ := ![((lam⁻¹ : ℝ) : ℂ), -((lam⁻¹ : ℝ) : ℂ)]
    let ψ : Fin 2 → PosTestSpace d := ![lam • φ, 0]
    have h2 := hRP_fin 2 ψ c
    have hquad_eq :
        (∑ m : Fin 2, ∑ k : Fin 2,
          star (c m) * charFunStrongDual μ (StrongDual.evalCLM ℝ (TestSpace d)
            (inclPos d (ψ m) - thetaTest d (inclPos d (ψ k)))) * c k) =
          ∫ T : DistSpace d, F n T ∂μ := by
      have hint_pair (φ' : TestSpace d) :
          Integrable (fun T : DistSpace d ↦ Complex.exp ((T φ' : ℂ) * Complex.I)) μ :=
        Integrable.of_bound
          ((by fun_prop : Continuous fun T : DistSpace d ↦ Complex.exp ((T φ' : ℂ) * Complex.I)
            ).aestronglyMeasurable)
          1 (ae_of_all _ fun T ↦ by rw [Complex.norm_exp_ofReal_mul_I])
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, c, ψ,
        map_zero, sub_zero, zero_sub, star_neg, charFunStrongDual_def, StrongDual.evalCLM_apply]
      simp only [Complex.star_def, Complex.conj_ofReal]
      have h00 := (hint_pair (inclPos d (lam • φ) - thetaTest d (inclPos d (lam • φ)))).const_mul
        ((lam⁻¹ : ℝ) : ℂ) |>.mul_const ((lam⁻¹ : ℝ) : ℂ)
      have h01 := (hint_pair (inclPos d (lam • φ))).const_mul ((lam⁻¹ : ℝ) : ℂ)
        |>.mul_const (-((lam⁻¹ : ℝ) : ℂ))
      have h10 := (hint_pair (-thetaTest d (inclPos d (lam • φ)))).const_mul
        (-((lam⁻¹ : ℝ) : ℂ)) |>.mul_const ((lam⁻¹ : ℝ) : ℂ)
      have h11 : Integrable (fun _ : DistSpace d ↦
          -((lam⁻¹ : ℝ) : ℂ) * Complex.exp (((0 : ℝ) : ℂ) * Complex.I) * -((lam⁻¹ : ℝ) : ℂ)) μ :=
        integrable_const _
      have h01' : Integrable (fun a : DistSpace d ↦
          ((lam⁻¹ : ℝ) : ℂ) * Complex.exp ((a (inclPos d (lam • φ) -
            thetaTest d (inclPos d (lam • φ))) : ℂ) * Complex.I) * ((lam⁻¹ : ℝ) : ℂ) +
          ((lam⁻¹ : ℝ) : ℂ) * Complex.exp ((a (inclPos d (lam • φ)) : ℂ) * Complex.I) *
            (-((lam⁻¹ : ℝ) : ℂ))) μ := h00.add h01
      have h11' : Integrable (fun a : DistSpace d ↦
          -((lam⁻¹ : ℝ) : ℂ) * Complex.exp ((a (-thetaTest d (inclPos d (lam • φ))) : ℂ) *
            Complex.I) * ((lam⁻¹ : ℝ) : ℂ) +
          -((lam⁻¹ : ℝ) : ℂ) * Complex.exp (((0 : ℝ) : ℂ) * Complex.I) *
            (-((lam⁻¹ : ℝ) : ℂ))) μ := h10.add h11
      simp only [← integral_const_mul, ← integral_mul_const]
      rw [← integral_add h00 h01, ← integral_add h10 h11, ← integral_add h01' h11']
      refine integral_congr_ae (ae_of_all _ fun T ↦ ?_)
      have hlam_ne : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hseq_pos n).ne'
      have hX : T (inclPos d (lam • φ)) = lam * X T := by
        rw [map_smul, map_smul, smul_eq_mul]
      have hY : T (thetaTest d (inclPos d (lam • φ))) = lam * Y T := by
        rw [map_smul, map_smul, map_smul, smul_eq_mul]
      simp only [map_sub, map_neg, hX, hY, Complex.ofReal_inv, Complex.ofReal_sub,
        Complex.ofReal_neg, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
      dsimp only [F, lam]
      have harg1 : (Complex.I * ((seq n * X T : ℝ) : ℂ)) = ((seq n * X T : ℝ) : ℂ) * Complex.I :=
        mul_comm _ _
      have harg2 :
          (Complex.I * ((-(seq n * Y T) : ℝ) : ℂ)) = (-((seq n * Y T : ℝ) : ℂ)) * Complex.I := by
        push_cast; ring
      have hexp_sub :
          Complex.exp ((((seq n * X T : ℝ) : ℂ) - ((seq n * Y T : ℝ) : ℂ)) * Complex.I) =
            Complex.exp (((seq n * X T : ℝ) : ℂ) * Complex.I) *
              Complex.exp ((-((seq n * Y T : ℝ) : ℂ)) * Complex.I) := by
        rw [← Complex.exp_add]
        congr 1
        ring
      rw [harg1, harg2, hexp_sub]
      field_simp [hlam_ne]
      ring
    rw [hquad_eq] at h2
    exact (Complex.nonneg_iff.mp h2).1
  have hre_tend :
      Tendsto (fun n : ℕ ↦ (∫ T : DistSpace d, F n T ∂μ).re)
        atTop (𝓝 ((∫ T : DistSpace d, ((X T * Y T : ℝ) : ℂ) ∂μ).re)) :=
    (Complex.continuous_re.tendsto _).comp hdom
  have hlim_nonneg : 0 ≤ (∫ T : DistSpace d, ((X T * Y T : ℝ) : ℂ) ∂μ).re :=
    ge_of_tendsto hre_tend (Eventually.of_forall hnonneg)
  simpa only [integral_complex_ofReal, Complex.ofReal_re] using hlim_nonneg

end Theorem32

section Theorem33

/-- **Centered Gaussian characterization of reflection positivity**: let $\mu$ be a
$\theta$-invariant centered Gaussian measure on $\mathcal{D}^*_\beta$. Then $\mu$ is
reflection positive if and only if $(\phi, \theta\phi)_{L^2(\mu)} \ge 0$ for all
$\phi \in \mathcal{D}_+$. -/
theorem isReflectionPositive_iff_of_isCenteredGaussian_of_isThetaInvariant {d : ℕ}
    {μ : Measure (DistSpace d)} [IsCenteredGaussian μ] (hTheta : IsThetaInvariant μ) :
    IsReflectionPositive μ ↔
      ∀ φ : PosTestSpace d,
        0 ≤ ∫ T : DistSpace d, T (inclPos d φ) * T (thetaTest d (inclPos d φ)) ∂μ := by
  constructor
  · intro hRP
    refine inner_thetaTest_nonneg_of_isReflectionPositive hRP fun φ ↦ ?_
    let v : ℝ := ∫ T : DistSpace d, (T (inclPos d φ)) ^ 2 ∂μ
    refine ⟨1, one_pos, fun z : ℂ ↦ Complex.exp (-(v : ℂ) * z ^ 2 / 2), ?_, fun t _ ↦ ?_⟩
    · intro z _
      exact (((differentiable_id.pow 2).const_mul (-(v : ℂ))).div_const 2).cexp.differentiableAt
        |>.differentiableWithinAt
    · rw [centeredGaussian_charFunStrongDual]
      have hsq : ∫ T : DistSpace d, (T (t • inclPos d φ)) ^ 2 ∂μ = v * t ^ 2 := by
        simp only [map_smul, smul_eq_mul, mul_pow, integral_const_mul, v]
        ring
      rw [hsq]
      congr 1
      push_cast
      ring
  · intro hpos
    rw [isReflectionPositive_iff_fin]
    intro N φ c
    let A : Matrix (Fin N) (Fin N) ℂ :=
      Matrix.of fun m n ↦
        ((∫ T : DistSpace d,
          T (inclPos d (φ m)) * T (thetaTest d (inclPos d (φ n))) ∂μ : ℝ) : ℂ)
    have hA_symm : ∀ m n : Fin N,
        ∫ T : DistSpace d, T (inclPos d (φ m)) * T (thetaTest d (inclPos d (φ n))) ∂μ =
          ∫ T : DistSpace d, T (inclPos d (φ n)) * T (thetaTest d (inclPos d (φ m))) ∂μ :=
      fun m n ↦ hTheta.integral_mul_thetaTest_symm (inclPos d (φ m)) (inclPos d (φ n))
    have hA_herm : A.IsHermitian := by
      ext m n
      dsimp only [A]
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply, RCLike.star_def, Complex.conj_ofReal]
      congr 1
      exact hA_symm n m
    have hA_psd : A.PosSemidef := by
      refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hA_herm, fun w ↦ ?_⟩
      let ψRe : PosTestSpace d := ∑ m : Fin N, (w m).re • φ m
      let ψIm : PosTestSpace d := ∑ m : Fin N, (w m).im • φ m
      have hmem (ψ : TestSpace d) : MemLp (fun T : DistSpace d ↦ T ψ) 2 μ :=
        IsGaussian.memLp_dual_of_opensMeasurableSpace μ (StrongDual.evalCLM ℝ (TestSpace d) ψ) 2
          (by simp)
      have hint_prod (ψ₁ ψ₂ : TestSpace d) :
          Integrable (fun T : DistSpace d ↦ T ψ₁ * T ψ₂) μ :=
        memLp_one_iff_integrable.mp (show MemLp (fun T : DistSpace d ↦ T ψ₁ * T ψ₂) 1 μ from
          (hmem ψ₁).mul (hmem ψ₂))
      have hquad_real (a : Fin N → ℝ) :
          (∑ m : Fin N, ∑ n : Fin N,
            a m * a n *
              ∫ T : DistSpace d, T (inclPos d (φ m)) * T (thetaTest d (inclPos d (φ n))) ∂μ) =
            ∫ T : DistSpace d,
              T (inclPos d (∑ m, a m • φ m)) *
                T (thetaTest d (inclPos d (∑ n, a n • φ n))) ∂μ := by
        have hfun :
            (fun T : DistSpace d ↦
              T (inclPos d (∑ m, a m • φ m)) * T (thetaTest d (inclPos d (∑ n, a n • φ n)))) =
              fun T ↦ ∑ m : Fin N, ∑ n : Fin N,
                (a m * a n) * (T (inclPos d (φ m)) * T (thetaTest d (inclPos d (φ n)))) := by
          ext T
          simp only [map_sum, map_smul, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring
        rw [hfun]
        rw [integral_finsetSum Finset.univ (f := fun (m : Fin N) (T : DistSpace d) ↦
            ∑ n : Fin N, (a m * a n) * (T (inclPos d (φ m)) * T (thetaTest d (inclPos d (φ n)))))]
        · refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [integral_finsetSum Finset.univ (f := fun (n : Fin N) (T : DistSpace d) ↦
              (a m * a n) * (T (inclPos d (φ m)) * T (thetaTest d (inclPos d (φ n)))))]
          · refine Finset.sum_congr rfl fun n _ ↦ ?_
            rw [integral_const_mul]
          · exact fun n _ ↦
              (hint_prod (inclPos d (φ m)) (thetaTest d (inclPos d (φ n)))).const_mul _
        · exact fun m _ ↦ integrable_finsetSum Finset.univ fun n _ ↦
            (hint_prod (inclPos d (φ m)) (thetaTest d (inclPos d (φ n)))).const_mul _
      have hsum_eq :
          star w ⬝ᵥ A *ᵥ w =
            (((∫ T : DistSpace d, T (inclPos d ψRe) * T (thetaTest d (inclPos d ψRe)) ∂μ +
              ∫ T : DistSpace d, T (inclPos d ψIm) * T (thetaTest d (inclPos d ψIm)) ∂μ : ℝ)) :
              ℂ) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def, A, Matrix.of_apply,
          Finset.mul_sum]
        have hcross :
            (∑ m : Fin N, ∑ n : Fin N,
              ((w m).re * (w n).im - (w m).im * (w n).re) *
                ∫ T : DistSpace d, T (inclPos d (φ m)) * T (thetaTest d (inclPos d (φ n))) ∂μ) =
              0 := by
          have h1 :
              (∑ m : Fin N, ∑ n : Fin N,
                (w m).re * (w n).im *
                  ∫ T : DistSpace d, T (inclPos d (φ m)) * T (thetaTest d (inclPos d (φ n))) ∂μ) =
                (∑ m : Fin N, ∑ n : Fin N,
                  (w m).im * (w n).re *
                    ∫ T : DistSpace d, T (inclPos d (φ m)) *
                      T (thetaTest d (inclPos d (φ n))) ∂μ) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
            rw [hA_symm m n]
            ring
          simp_rw [sub_mul, Finset.sum_sub_distrib, h1, sub_self]
        have hterm_re (m n : Fin N) :
            ((starRingEnd ℂ) (w m) *
                (((∫ T : DistSpace d, T (inclPos d (φ m)) * T (thetaTest d (inclPos d (φ n))) ∂μ :
                  ℝ) : ℂ) * w n)).re =
              (w m).re * (w n).re *
                ∫ T : DistSpace d, T (inclPos d (φ m)) * T (thetaTest d (inclPos d (φ n))) ∂μ +
              (w m).im * (w n).im *
                ∫ T : DistSpace d, T (inclPos d (φ m)) * T (thetaTest d (inclPos d (φ n))) ∂μ := by
          simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
            Complex.ofReal_re, Complex.ofReal_im]
          ring
        have hterm_im (m n : Fin N) :
            ((starRingEnd ℂ) (w m) *
                (((∫ T : DistSpace d, T (inclPos d (φ m)) * T (thetaTest d (inclPos d (φ n))) ∂μ :
                  ℝ) : ℂ) * w n)).im =
              ((w m).re * (w n).im - (w m).im * (w n).re) *
                ∫ T : DistSpace d, T (inclPos d (φ m)) * T (thetaTest d (inclPos d (φ n))) ∂μ := by
          simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
            Complex.ofReal_re, Complex.ofReal_im]
          ring
        apply Complex.ext
        · simp_rw [Complex.re_sum, hterm_re, Finset.sum_add_distrib, Complex.ofReal_re]
          rw [← hquad_real (fun m ↦ (w m).re), ← hquad_real (fun m ↦ (w m).im)]
        · simp_rw [Complex.im_sum, hterm_im, Complex.ofReal_im]
          exact hcross
      rw [hsum_eq, Complex.nonneg_iff]
      exact ⟨add_nonneg (hpos ψRe) (hpos ψIm), rfl⟩
    let d_coeff : Fin N → ℂ := fun m ↦
      Complex.exp (-((∫ T : DistSpace d, (T (inclPos d (φ m))) ^ 2 ∂μ : ℝ) : ℂ) / 2) * c m
    have hquad_exp :
        (∑ m : Fin N, ∑ n : Fin N,
          star (c m) * charFunStrongDual μ (StrongDual.evalCLM ℝ (TestSpace d)
            (inclPos d (φ m) - thetaTest d (inclPos d (φ n)))) * c n) =
          ∑ m : Fin N, ∑ n : Fin N, star (d_coeff m) * Complex.exp (A m n) * d_coeff n := by
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
      rw [centeredGaussian_charFunStrongDual]
      have hmem1 : MemLp (fun T : DistSpace d ↦ T (inclPos d (φ m))) 2 μ :=
        IsGaussian.memLp_dual_of_opensMeasurableSpace μ
          (StrongDual.evalCLM ℝ (TestSpace d) (inclPos d (φ m))) 2 (by simp)
      have hmem2 : MemLp (fun T : DistSpace d ↦ T (thetaTest d (inclPos d (φ n)))) 2 μ :=
        IsGaussian.memLp_dual_of_opensMeasurableSpace μ
          (StrongDual.evalCLM ℝ (TestSpace d) (thetaTest d (inclPos d (φ n)))) 2 (by simp)
      have hint1 : Integrable (fun T : DistSpace d ↦ (T (inclPos d (φ m))) ^ 2) μ := by
        simpa [Real.norm_eq_abs, sq_abs] using hmem1.integrable_norm_pow (by norm_num)
      have hint2 :
          Integrable (fun T : DistSpace d ↦ (T (thetaTest d (inclPos d (φ n)))) ^ 2) μ := by
        simpa [Real.norm_eq_abs, sq_abs] using hmem2.integrable_norm_pow (by norm_num)
      have hint12 : Integrable (fun T : DistSpace d ↦
          T (inclPos d (φ m)) * T (thetaTest d (inclPos d (φ n)))) μ :=
        memLp_one_iff_integrable.mp (show MemLp (fun T : DistSpace d ↦
          T (inclPos d (φ m)) * T (thetaTest d (inclPos d (φ n)))) 1 μ from hmem1.mul hmem2)
      have hsq_exp :
          ∫ T : DistSpace d, (T (inclPos d (φ m) - thetaTest d (inclPos d (φ n)))) ^ 2 ∂μ =
            ∫ T : DistSpace d, (T (inclPos d (φ m))) ^ 2 ∂μ -
              2 * ∫ T : DistSpace d, T (inclPos d (φ m)) * T (thetaTest d (inclPos d (φ n))) ∂μ +
              ∫ T : DistSpace d, (T (thetaTest d (inclPos d (φ n)))) ^ 2 ∂μ := by
        have hfun :
            (fun T : DistSpace d ↦ (T (inclPos d (φ m) - thetaTest d (inclPos d (φ n)))) ^ 2) =
              fun T : DistSpace d ↦
                ((T (inclPos d (φ m))) ^ 2 -
                  2 * (T (inclPos d (φ m)) * T (thetaTest d (inclPos d (φ n))))) +
                  (T (thetaTest d (inclPos d (φ n)))) ^ 2 := funext fun T ↦ by
          rw [map_sub]
          ring
        rw [hfun]
        have hsum1 :
            ∫ T : DistSpace d,
                ((T (inclPos d (φ m))) ^ 2 -
                  2 * (T (inclPos d (φ m)) * T (thetaTest d (inclPos d (φ n))))) +
                  (T (thetaTest d (inclPos d (φ n)))) ^ 2 ∂μ =
              (∫ T : DistSpace d,
                (T (inclPos d (φ m))) ^ 2 -
                  2 * (T (inclPos d (φ m)) * T (thetaTest d (inclPos d (φ n)))) ∂μ) +
                ∫ T : DistSpace d, (T (thetaTest d (inclPos d (φ n)))) ^ 2 ∂μ :=
          integral_add (hint1.sub (hint12.const_mul 2)) hint2
        have hsub1 :
            ∫ T : DistSpace d,
                (T (inclPos d (φ m))) ^ 2 -
                  2 * (T (inclPos d (φ m)) * T (thetaTest d (inclPos d (φ n)))) ∂μ =
              ∫ T : DistSpace d, (T (inclPos d (φ m))) ^ 2 ∂μ -
                ∫ T : DistSpace d,
                  2 * (T (inclPos d (φ m)) * T (thetaTest d (inclPos d (φ n)))) ∂μ :=
          integral_sub hint1 (hint12.const_mul 2)
        rw [hsum1, hsub1, integral_const_mul]
      rw [hsq_exp, hTheta.integral_sq_thetaTest (inclPos d (φ n))]
      have hstar_d :
          star (d_coeff m) =
            Complex.exp (-((∫ T : DistSpace d, (T (inclPos d (φ m))) ^ 2 ∂μ : ℝ) : ℂ) / 2) *
              star (c m) := by
        dsimp only [d_coeff]
        rw [star_mul', Complex.star_def, ← Complex.exp_conj]
        congr 1
        simp only [map_div₀, map_neg, Complex.conj_ofReal, Complex.conj_ofNat]
      have hexp_split :
          Complex.exp (-((∫ T : DistSpace d, (T (inclPos d (φ m))) ^ 2 ∂μ -
              2 * ∫ T : DistSpace d, T (inclPos d (φ m)) * T (thetaTest d (inclPos d (φ n))) ∂μ +
              ∫ T : DistSpace d, (T (inclPos d (φ n))) ^ 2 ∂μ : ℝ) : ℂ) / 2) =
            Complex.exp (-((∫ T : DistSpace d, (T (inclPos d (φ m))) ^ 2 ∂μ : ℝ) : ℂ) / 2) *
              Complex.exp (A m n) *
              Complex.exp (-((∫ T : DistSpace d, (T (inclPos d (φ n))) ^ 2 ∂μ : ℝ) : ℂ) / 2) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        dsimp only [A, Matrix.of_apply]
        push_cast
        ring
      rw [hexp_split, hstar_d]
      dsimp only [d_coeff]
      ring
    rw [hquad_exp]
    let partialSum : ℕ → ℂ := fun K ↦
      ∑ k ∈ Finset.range K, (((Nat.factorial k : ℝ)⁻¹ : ℝ) : ℂ) *
        ∑ m : Fin N, ∑ n : Fin N, star (d_coeff m) * (A m n) ^ k * d_coeff n
    have hpartial_nonneg : ∀ K : ℕ, (0 : ℂ) ≤ partialSum K := fun K ↦ by
      refine Finset.sum_nonneg fun k _ ↦ ?_
      have hpow_psd : (Matrix.of fun m n : Fin N ↦ (A m n) ^ k).PosSemidef :=
        hA_psd.hadamard_pow k
      have hq_nonneg :
          (0 : ℂ) ≤ ∑ m : Fin N, ∑ n : Fin N, star (d_coeff m) * (A m n) ^ k * d_coeff n := by
        have hdot := hpow_psd.dotProduct_mulVec_nonneg d_coeff
        refine le_of_le_of_eq hdot ?_
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.of_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
        ring
      have hcoeff_nonneg : (0 : ℂ) ≤ (((Nat.factorial k : ℝ)⁻¹ : ℝ) : ℂ) := by
        rw [Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]
        exact ⟨by positivity, rfl⟩
      exact mul_nonneg hcoeff_nonneg hq_nonneg
    have htend :
        Tendsto partialSum atTop
          (𝓝 (∑ m : Fin N, ∑ n : Fin N, star (d_coeff m) * Complex.exp (A m n) * d_coeff n)) := by
      have hexp_hasSum (m n : Fin N) :
          HasSum (fun k : ℕ ↦ (((Nat.factorial k : ℝ)⁻¹ : ℝ) : ℂ) * (A m n) ^ k)
            (Complex.exp (A m n)) := by
        have hs :
            HasSum (fun k : ℕ ↦ (A m n) ^ k / (Nat.factorial k : ℂ)) (Complex.exp (A m n)) := by
          rw [Complex.exp_eq_exp_ℂ]
          exact NormedSpace.expSeries_div_hasSum_exp (A m n)
        refine hs.congr_fun fun k ↦ ?_
        rw [div_eq_inv_mul, Complex.ofReal_inv, Complex.ofReal_natCast]
      have hterm_hasSum (m n : Fin N) :
          HasSum (fun k : ℕ ↦
              (((Nat.factorial k : ℝ)⁻¹ : ℝ) : ℂ) * (star (d_coeff m) * (A m n) ^ k * d_coeff n))
            (star (d_coeff m) * Complex.exp (A m n) * d_coeff n) := by
        have hs :
            HasSum (fun k : ℕ ↦
                star (d_coeff m) * ((((Nat.factorial k : ℝ)⁻¹ : ℝ) : ℂ) * (A m n) ^ k) * d_coeff n)
              (star (d_coeff m) * Complex.exp (A m n) * d_coeff n) :=
          ((hexp_hasSum m n).mul_left (star (d_coeff m))).mul_right (d_coeff n)
        refine hs.congr_fun fun k ↦ ?_
        ring
      have hsum_all := hasSum_sum (s := (Finset.univ : Finset (Fin N))) fun m _ ↦
        hasSum_sum (s := (Finset.univ : Finset (Fin N))) fun n _ ↦ hterm_hasSum m n
      have hpart := hsum_all.tendsto_sum_nat
      refine hpart.congr fun K ↦ ?_
      dsimp only [partialSum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Finset.mul_sum]
    have hre_nonneg :
        0 ≤ (∑ m : Fin N, ∑ n : Fin N, star (d_coeff m) * Complex.exp (A m n) * d_coeff n).re :=
      ge_of_tendsto ((Complex.continuous_re.tendsto _).comp htend)
        (Eventually.of_forall fun K ↦ (Complex.nonneg_iff.mp (hpartial_nonneg K)).1)
    have him_zero :
        (∑ m : Fin N, ∑ n : Fin N, star (d_coeff m) * Complex.exp (A m n) * d_coeff n).im = 0 :=
      tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp htend)
        (tendsto_const_nhds.congr fun K ↦ (Complex.nonneg_iff.mp (hpartial_nonneg K)).2)
    exact Complex.nonneg_iff.mpr ⟨hre_nonneg, him_zero.symm⟩

end Theorem33

section UncenteredErratumCounterexample

/-- Point evaluation (Dirac) distribution $T_x(\phi) = \phi(x)$ in `DistSpace d`. -/
@[expose] def diracDist {d : ℕ} (x : SpaceTime d) : DistSpace d where
  toFun φ := φ x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_eval_const x

@[simp, grind =]
theorem diracDist_apply {d : ℕ} (x : SpaceTime d) (φ : TestSpace d) :
    diracDist x φ = φ x :=
  rfl

@[simp]
theorem thetaDual_diracDist {d : ℕ} (x : SpaceTime d) :
    thetaDual d (diracDist x) = diracDist (timeReflectionCLE d x) := by
  ext φ
  simp

private def counterexamplePoint (d : ℕ) : SpaceTime d :=
  EuclideanSpace.single 0 (1 : ℝ)

private lemma counterexamplePoint_mem_posHalfSpace (d : ℕ) :
    counterexamplePoint d ∈ posHalfSpace d := by
  simp [counterexamplePoint]

private lemma timeReflection_counterexamplePoint_zero (d : ℕ) :
    timeReflectionCLE d (counterexamplePoint d) 0 ≤ 0 := by
  simp [counterexamplePoint]

private def counterexampleMean (d : ℕ) : DistSpace d :=
  (2 : ℝ) • (diracDist (counterexamplePoint d) +
    diracDist (timeReflectionCLE d (counterexamplePoint d)))

private def counterexampleDir (d : ℕ) : DistSpace d :=
  diracDist (counterexamplePoint d) - diracDist (timeReflectionCLE d (counterexamplePoint d))

private lemma thetaDual_counterexampleMean (d : ℕ) :
    thetaDual d (counterexampleMean d) = counterexampleMean d := by
  simp [counterexampleMean, map_smul, map_add, add_comm]

private lemma thetaDual_counterexampleDir (d : ℕ) :
    thetaDual d (counterexampleDir d) = -counterexampleDir d := by
  simp [counterexampleDir, map_sub]

private def counterexampleEmbed (d : ℕ) (z : ℝ) : DistSpace d :=
  counterexampleMean d + z • counterexampleDir d

private lemma continuous_counterexampleEmbed (d : ℕ) :
    Continuous (counterexampleEmbed d) :=
  continuous_const.add (continuous_id.smul continuous_const)

/-- Explicit $\theta$-invariant uncentered Gaussian probability measure on `DistSpace d` obtained as
the pushforward of the standard real Gaussian along `z ↦ m + z • u` with $m = 2(\delta_{e_0} +
\delta_{-e_0})$ and $u = \delta_{e_0} - \delta_{-e_0}$. -/
def uncenteredCounterexampleMeasure (d : ℕ) : Measure (DistSpace d) :=
  (gaussianReal 0 1).map (counterexampleEmbed d)

/-- `uncenteredCounterexampleMeasure d` is a Gaussian Borel probability measure on `DistSpace d`. -/
theorem isGaussian_uncenteredCounterexampleMeasure (d : ℕ) :
    IsGaussian (uncenteredCounterexampleMeasure d) := by
  have _ : IsProbabilityMeasure (uncenteredCounterexampleMeasure d) := by
    dsimp only [uncenteredCounterexampleMeasure]
    infer_instance
  refine isGaussian_of_map_eq_gaussianReal fun L ↦ ?_
  let a : ℝ := L (counterexampleMean d)
  let b : ℝ := L (counterexampleDir d)
  let v : NNReal := ⟨b ^ 2, sq_nonneg b⟩
  have _ : IsProbabilityMeasure (gaussianReal a v) := inferInstance
  refine ⟨a, v, Measure.ext_of_charFun (funext fun t ↦ ?_)⟩
  have hcomp :
      L ∘ counterexampleEmbed d = fun z : ℝ ↦ a + b * z := funext fun z ↦ by
    simp [counterexampleEmbed, a, b, map_add, map_smul, smul_eq_mul, mul_comm]
  rw [uncenteredCounterexampleMeasure,
    Measure.map_map L.continuous.measurable (continuous_counterexampleEmbed d).measurable, hcomp,
    charFun_apply_real, integral_map (by fun_prop) (by fun_prop), charFun_gaussianReal]
  have hgauss := charFun_gaussianReal (μ := (0 : ℝ)) (v := 1) (t * b)
  rw [charFun_apply_real] at hgauss
  have hint :
      ∫ x : ℝ, Complex.exp ((t : ℂ) * ((a + b * x : ℝ) : ℂ) * Complex.I) ∂gaussianReal 0 1 =
        Complex.exp ((t : ℂ) * (a : ℂ) * Complex.I) *
          ∫ x : ℝ, Complex.exp (((t * b : ℝ) : ℂ) * (x : ℂ) * Complex.I) ∂gaussianReal 0 1 := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hint, hgauss]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_one, Complex.ofReal_one, one_mul,
    zero_sub]
  rw [← Complex.exp_add]
  congr 1
  have hv : (v : ℝ) = b ^ 2 := rfl
  rw [hv]
  push_cast
  ring

/-- `uncenteredCounterexampleMeasure d` is $\theta$-invariant. -/
theorem isThetaInvariant_uncenteredCounterexampleMeasure (d : ℕ) :
    IsThetaInvariant (uncenteredCounterexampleMeasure d) := by
  let td : DistSpace d → DistSpace d := thetaDual d
  have htd : Measurable td := (thetaDual d : DistSpace d →L[ℝ] DistSpace d).continuous.measurable
  change (uncenteredCounterexampleMeasure d).map td = uncenteredCounterexampleMeasure d
  rw [uncenteredCounterexampleMeasure,
    Measure.map_map htd (continuous_counterexampleEmbed d).measurable]
  have hcomp : td ∘ counterexampleEmbed d = counterexampleEmbed d ∘ Neg.neg := by
    funext z
    simp [td, counterexampleEmbed, map_add, map_smul, thetaDual_counterexampleMean,
      thetaDual_counterexampleDir]
  rw [hcomp, ← Measure.map_map (continuous_counterexampleEmbed d).measurable measurable_neg]
  have hsymm : (gaussianReal (0 : ℝ) 1).map Neg.neg = gaussianReal (0 : ℝ) 1 := by
    refine Measure.ext_of_charFun (funext fun t ↦ ?_)
    rw [charFun_apply_real, integral_map measurable_neg.aemeasurable (by fun_prop)]
    have hg1 := charFun_gaussianReal (μ := (0 : ℝ)) (v := 1) (-t)
    have hg2 := charFun_gaussianReal (μ := (0 : ℝ)) (v := 1) t
    rw [charFun_apply_real] at hg1
    have heq :
        ∫ x : ℝ, Complex.exp ((t : ℂ) * ((-x : ℝ) : ℂ) * Complex.I) ∂gaussianReal 0 1 =
          ∫ x : ℝ, Complex.exp (((-t : ℝ) : ℂ) * (x : ℂ) * Complex.I) ∂gaussianReal 0 1 :=
      integral_congr_ae (ae_of_all _ fun x ↦ by push_cast; ring_nf)
    rw [heq, hg1, hg2]
    simp
  rw [hsymm]

/-- `uncenteredCounterexampleMeasure d` satisfies the $L^2$ positivity condition
$(\phi, \theta\phi)_{L^2(\mu)} \ge 0$ for every $\phi \in \mathcal{D}_+$. -/
theorem inner_thetaTest_nonneg_uncenteredCounterexampleMeasure (d : ℕ) (φ : PosTestSpace d) :
    0 ≤ ∫ T : DistSpace d, T (inclPos d φ) * T (thetaTest d (inclPos d φ))
      ∂(uncenteredCounterexampleMeasure d) := by
  have hae : AEStronglyMeasurable
      (fun T : DistSpace d ↦ T (inclPos d φ) * T (thetaTest d (inclPos d φ)))
      (uncenteredCounterexampleMeasure d) :=
    ((continuous_eval_const (inclPos d φ)).mul
      (continuous_eval_const (thetaTest d (inclPos d φ)))).aestronglyMeasurable
  rw [uncenteredCounterexampleMeasure]
  rw [integral_map (continuous_counterexampleEmbed d).measurable.aemeasurable hae]
  let a : ℝ := φ (counterexamplePoint d)
  have hvanish : inclPos d φ (timeReflectionCLE d (counterexamplePoint d)) = 0 :=
    inclPos_eq_zero_of_le d φ (timeReflection_counterexamplePoint_zero d)
  have hval1 (z : ℝ) : counterexampleEmbed d z (inclPos d φ) = (2 + z) * a := by
    simp [counterexampleEmbed, counterexampleMean, counterexampleDir, hvanish, a]
    ring
  have hval2 (z : ℝ) : counterexampleEmbed d z (thetaTest d (inclPos d φ)) = (2 - z) * a := by
    simp [counterexampleEmbed, counterexampleMean, counterexampleDir, hvanish, a]
    ring
  have hprod :
      (fun z : ℝ ↦ counterexampleEmbed d z (inclPos d φ) *
        counterexampleEmbed d z (thetaTest d (inclPos d φ))) =
        fun z : ℝ ↦ 4 * a ^ 2 - a ^ 2 * z ^ 2 := funext fun z ↦ by
    rw [hval1 z, hval2 z]
    ring
  rw [hprod]
  have hint_const : Integrable (fun _ : ℝ ↦ 4 * a ^ 2) (gaussianReal 0 1) := integrable_const _
  have hint_sq : Integrable (fun z : ℝ ↦ a ^ 2 * z ^ 2) (gaussianReal 0 1) := by
    have h2 : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := memLp_id_gaussianReal' 2 (by simp)
    have hsq : Integrable (fun z : ℝ ↦ z ^ 2) (gaussianReal 0 1) := by
      simpa [Real.norm_eq_abs, sq_abs] using h2.integrable_norm_pow (by norm_num)
    exact hsq.const_mul (a ^ 2)
  rw [integral_sub hint_const hint_sq, integral_const, integral_const_mul]
  have hvar := variance_fun_id_gaussianReal (μ := (0 : ℝ)) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hvar
  have hsq_int : ∫ z : ℝ, z ^ 2 ∂gaussianReal 0 1 = 1 := by simpa using hvar
  rw [hsq_int]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul, mul_one]
  nlinarith [sq_nonneg a]

/-- `uncenteredCounterexampleMeasure d` fails reflection positivity, giving a $\theta$-invariant
uncentered Gaussian probability measure satisfying $(\phi, \theta\phi)_{L^2(\mu)} \ge 0$ for all
$\phi \in \mathcal{D}_+$ that is not reflection positive. -/
theorem not_isReflectionPositive_uncenteredCounterexampleMeasure (d : ℕ) :
    ¬ IsReflectionPositive (uncenteredCounterexampleMeasure d) := by
  intro hRP
  have hRP_fin := (isReflectionPositive_iff_fin _).mp hRP
  obtain ⟨φ₀, -, hφ₀⟩ := TestFunction.exists_tsupport_subset_apply_eq
    (E := SpaceTime d) (Ω := posHalfSpace d) (n := ⊤) (x := counterexamplePoint d)
    ((posHalfSpace d).isOpen.mem_nhds (counterexamplePoint_mem_posHalfSpace d))
    (subset_refl _) (1 : ℝ)
  let c : Fin 2 → ℂ := ![1, -Complex.exp (-4 * Complex.I)]
  let ψ : Fin 2 → PosTestSpace d := ![φ₀, -φ₀]
  have hnonneg := hRP_fin 2 ψ c
  have hvanish : inclPos d φ₀ (timeReflectionCLE d (counterexamplePoint d)) = 0 :=
    inclPos_eq_zero_of_le d φ₀ (timeReflection_counterexamplePoint_zero d)
  have hφ₀_eval : inclPos d φ₀ (counterexamplePoint d) = 1 := by
    rw [inclPos_apply, hφ₀]
  have hchar_calc (φ : TestSpace d) :
      charFunStrongDual (uncenteredCounterexampleMeasure d) (StrongDual.evalCLM ℝ (TestSpace d) φ) =
        Complex.exp (((counterexampleMean d φ : ℝ) : ℂ) * Complex.I -
          ((counterexampleDir d φ ^ 2 : ℝ) : ℂ) / 2) := by
    rw [uncenteredCounterexampleMeasure, charFunStrongDual_def,
      integral_map (continuous_counterexampleEmbed d).measurable.aemeasurable (by fun_prop)]
    simp only [StrongDual.evalCLM_apply]
    have hconst_exp :
        (fun z : ℝ ↦ Complex.exp (((counterexampleEmbed d z φ : ℝ) : ℂ) * Complex.I)) =
          fun z : ℝ ↦
            Complex.exp (((counterexampleMean d φ : ℝ) : ℂ) * Complex.I) *
              Complex.exp (((counterexampleDir d φ * z : ℝ) : ℂ) * Complex.I) := funext fun z ↦ by
      rw [← Complex.exp_add]
      congr 1
      simp only [counterexampleEmbed, add_apply, smul_apply, smul_eq_mul]
      push_cast
      ring
    rw [hconst_exp, integral_const_mul]
    have hg := charFun_gaussianReal (μ := (0 : ℝ)) (v := 1) (counterexampleDir d φ)
    rw [charFun_apply_real] at hg
    have heq :
        ∫ z : ℝ, Complex.exp (((counterexampleDir d φ * z : ℝ) : ℂ) * Complex.I) ∂gaussianReal 0 1 =
          Complex.exp (-((counterexampleDir d φ ^ 2 : ℝ) : ℂ) / 2) := by
      simpa [Complex.ofReal_zero, NNReal.coe_one, Complex.ofReal_one, Complex.ofReal_mul,
        Complex.ofReal_pow, neg_div] using hg
    rw [heq, ← Complex.exp_add]
    congr 1
    ring
  have hm00 : counterexampleMean d (inclPos d φ₀ - thetaTest d (inclPos d φ₀)) = 0 := by
    simp [counterexampleMean, hvanish, hφ₀_eval]
  have hd00 : counterexampleDir d (inclPos d φ₀ - thetaTest d (inclPos d φ₀)) = 2 := by
    simp [counterexampleDir, hvanish, hφ₀_eval]
    ring
  have hm01 : counterexampleMean d (inclPos d φ₀ - thetaTest d (inclPos d (-φ₀))) = 4 := by
    simp [counterexampleMean, hvanish, hφ₀_eval]
    ring
  have hd01 : counterexampleDir d (inclPos d φ₀ - thetaTest d (inclPos d (-φ₀))) = 0 := by
    simp [counterexampleDir, hvanish, hφ₀_eval]
  have hm10 : counterexampleMean d (inclPos d (-φ₀) - thetaTest d (inclPos d φ₀)) = -4 := by
    simp [counterexampleMean, hvanish, hφ₀_eval]
    ring
  have hd10 : counterexampleDir d (inclPos d (-φ₀) - thetaTest d (inclPos d φ₀)) = 0 := by
    simp [counterexampleDir, hvanish, hφ₀_eval]
  have hm11 : counterexampleMean d (inclPos d (-φ₀) - thetaTest d (inclPos d (-φ₀))) = 0 := by
    simp [counterexampleMean, hvanish, hφ₀_eval]
  have hd11 : counterexampleDir d (inclPos d (-φ₀) - thetaTest d (inclPos d (-φ₀))) = -2 := by
    simp [counterexampleDir, hvanish, hφ₀_eval]
    ring
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ψ, c,
    hchar_calc, hm00, hd00, hm01, hd01, hm10, hd10, hm11, hd11] at hnonneg
  have hsum_val :
      star (1 : ℂ) * Complex.exp (((0 : ℝ) : ℂ) * Complex.I - (((2 : ℝ) ^ 2 : ℝ) : ℂ) / 2) * 1 +
        star (1 : ℂ) * Complex.exp (((4 : ℝ) : ℂ) * Complex.I - (((0 : ℝ) ^ 2 : ℝ) : ℂ) / 2) *
          (-Complex.exp (-4 * Complex.I)) +
        (star (-Complex.exp (-4 * Complex.I)) *
          Complex.exp (((-4 : ℝ) : ℂ) * Complex.I - (((0 : ℝ) ^ 2 : ℝ) : ℂ) / 2) * 1 +
        star (-Complex.exp (-4 * Complex.I)) *
          Complex.exp (((0 : ℝ) : ℂ) * Complex.I - (((-2 : ℝ) ^ 2 : ℝ) : ℂ) / 2) *
          (-Complex.exp (-4 * Complex.I))) =
        ((2 * Real.exp (-2) - 2 : ℝ) : ℂ) := by
    have hst : star (-Complex.exp (-4 * Complex.I)) = -Complex.exp (4 * Complex.I) := by
      rw [star_neg, Complex.star_def, ← Complex.exp_conj]
      simp [map_ofNat]
    have h1 : Complex.exp (4 * Complex.I) * Complex.exp (-4 * Complex.I) = 1 := by
      rw [← Complex.exp_add]
      simp
    have h2 : Complex.exp (-4 * Complex.I) * Complex.exp (4 * Complex.I) = 1 := by
      rw [← Complex.exp_add]
      simp
    have hexp2 : Complex.exp (-2 : ℂ) = ((Real.exp (-2) : ℝ) : ℂ) := by
      push_cast; rfl
    have hpow2 : -((2 : ℂ) ^ 2 / 2) = -2 := by norm_num
    rw [hst]
    simp only [star_one, one_mul, mul_one, Complex.ofReal_zero, zero_mul, zero_sub, zero_div,
      Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_neg, neg_sq,
      zero_pow (by norm_num : 2 ≠ 0), sub_zero]
    rw [hpow2]
    calc
      Complex.exp (-2) + Complex.exp (4 * Complex.I) * -Complex.exp (-4 * Complex.I) +
          (-Complex.exp (4 * Complex.I) * Complex.exp (-4 * Complex.I) +
            -Complex.exp (4 * Complex.I) * Complex.exp (-2) * -Complex.exp (-4 * Complex.I))
        = Complex.exp (-2) - Complex.exp (4 * Complex.I) * Complex.exp (-4 * Complex.I) -
            Complex.exp (4 * Complex.I) * Complex.exp (-4 * Complex.I) +
            Complex.exp (-2) * (Complex.exp (4 * Complex.I) * Complex.exp (-4 * Complex.I)) := by
          ring
      _ = 2 * Complex.exp (-2) - 2 := by rw [h1]; ring
      _ = ((2 * Real.exp (-2) - 2 : ℝ) : ℂ) := by rw [hexp2]; push_cast; ring
  rw [hsum_val, Complex.nonneg_iff] at hnonneg
  simp only [Complex.ofReal_re] at hnonneg
  have hexp_lt : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith [hnonneg.1]

end UncenteredErratumCounterexample

end Papers.arxiv_2308_01051
