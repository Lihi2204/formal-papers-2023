module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tigran Hakobyan, "Dunkl symplectic algebra
   in generalized Calogero models", arXiv:2306.17677 (v1), https://arxiv.org/abs/2306.17677,
   DOI: https://doi.org/10.1088/1751-8121/adaf85. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2306_17677.ConfigSpace

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Formal $L^2(U_N, dx)$ Adjoints on Compactly Supported Test Functions

This module defines the canonical embedding `testToSmooth` of smooth compactly supported test
functions `𝓓(configOpens N, ℂ)` into `SmoothConfigFun N ℂ`, pointwise complex conjugation
`conjConfigFun`, the support-preservation predicate `PreservesTestSupport`, and the formal
`L²(U_N, dx)` adjoint relation `IsFormalAdjoint` on `ConfigOp N ℂ`. It establishes closure
properties of both predicates and proves the formal adjoint formulas for multiplication
operators, partial derivatives, and particle permutations.

## Main declarations

- `Papers.arxiv_2306_17677.testToSmooth`: embedding `𝓓(configOpens N, ℂ) → SmoothConfigFun N ℂ`.
- `Papers.arxiv_2306_17677.conjConfigFun`: pointwise conjugation on `SmoothConfigFun N ℂ`.
- `Papers.arxiv_2306_17677.PreservesTestSupport`: test-support invariance of an operator.
- `Papers.arxiv_2306_17677.IsFormalAdjoint`: formal `L²(U_N, dx)` adjoint on test functions.
- `Papers.arxiv_2306_17677.isFormalAdjoint_mulOp`: formal adjoint of multiplication by `φ₀`.
- `Papers.arxiv_2306_17677.isFormalAdjoint_partialDerivOp`: skew-adjointness of `∂_i`.
- `Papers.arxiv_2306_17677.isFormalAdjoint_permOp`: unitarity `s_σ† = s_{σ⁻¹}` of permutations.

## Source correspondence

- `main.tex`, Sections II.A–II.B, III.B, III.D
  (`\pi_i = -\imath\nabla_i`, `E_{ij}^+ = E_{ji}`, Hermitian `L_{ij}`, `I_{ij}`,
  `K_3`, `K_1`, `K_2`, L251–304, 513–545).

## Formalization notes

None.
-/

noncomputable section

public section

namespace Papers.arxiv_2306_17677

open MeasureTheory
open scoped ContDiff Distributions Topology

section TestEmbeddingAndConjugation

/-- Canonical embedding of a smooth compactly supported test function on `configOpens N` into
`SmoothConfigFun N ℂ`. -/
def testToSmooth {N : ℕ} (φ : 𝓓(configOpens N, ℂ)) : SmoothConfigFun N ℂ :=
  SmoothMap.ofContDiff φ φ.contDiff

@[simp]
theorem testToSmooth_apply {N : ℕ} (φ : 𝓓(configOpens N, ℂ)) (x : configOpens N) :
    testToSmooth φ x = φ x.1 :=
  SmoothMap.ofContDiff_apply _ _ x

@[simp]
theorem extend_testToSmooth {N : ℕ} (φ : 𝓓(configOpens N, ℂ)) :
    (testToSmooth φ).extend = φ := by
  ext x
  by_cases hx : x ∈ configOpens N
  · simp [hx]
  · rw [SmoothMap.extend_apply_of_notMem _ hx]
    exact (φ.zero_on_compl hx).symm

/-- Injectivity of the embedding `testToSmooth` from test functions into smooth functions. -/
theorem testToSmooth_injective {N : ℕ} :
    Function.Injective (testToSmooth (N := N)) := by
  intro φ ψ h
  ext x
  have heq := congrArg (fun f : SmoothConfigFun N ℂ ↦ f.extend x) h
  simpa [extend_testToSmooth] using heq

@[simp]
theorem testToSmooth_zero {N : ℕ} : testToSmooth (0 : 𝓓(configOpens N, ℂ)) = 0 := by ext x; simp

@[simp]
theorem testToSmooth_add {N : ℕ} (φ ψ : 𝓓(configOpens N, ℂ)) :
    testToSmooth (φ + ψ) = testToSmooth φ + testToSmooth ψ := by ext x; simp

@[simp]
theorem testToSmooth_neg {N : ℕ} (φ : 𝓓(configOpens N, ℂ)) :
    testToSmooth (-φ) = -testToSmooth φ := by ext x; simp

@[simp]
theorem testToSmooth_sub {N : ℕ} (φ ψ : 𝓓(configOpens N, ℂ)) :
    testToSmooth (φ - ψ) = testToSmooth φ - testToSmooth ψ := by ext x; simp

@[simp]
theorem testToSmooth_smul {N : ℕ} (c : ℂ) (φ : 𝓓(configOpens N, ℂ)) :
    testToSmooth (c • φ) = c • testToSmooth φ := by ext x; simp [smul_eq_mul]

/-- Pointwise complex conjugation on `SmoothConfigFun N ℂ`. -/
def conjConfigFun {N : ℕ} (φ : SmoothConfigFun N ℂ) : SmoothConfigFun N ℂ :=
  SmoothMap.ofContDiffOn (fun x : Fin N → ℝ ↦ star (φ.extend x)) <| by
    have hconj : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : ℂ ↦ star z) := by
      have heq : (fun z : ℂ ↦ star z) = Complex.conjCLE := by ext z; rfl
      rw [heq]; exact Complex.conjCLE.contDiff
    exact hconj.comp_contDiffOn φ.contDiffOn_extend

@[simp]
theorem conjConfigFun_apply {N : ℕ} (φ : SmoothConfigFun N ℂ) (x : configOpens N) :
    conjConfigFun φ x = star (φ x) := by
  dsimp [conjConfigFun]
  rw [φ.extend_coe]

@[simp]
theorem conjConfigFun_conj {N : ℕ} (φ : SmoothConfigFun N ℂ) :
    conjConfigFun (conjConfigFun φ) = φ := by ext x; simp

@[simp]
theorem conjConfigFun_zero {N : ℕ} : conjConfigFun (0 : SmoothConfigFun N ℂ) = 0 := by ext x; simp

@[simp]
theorem conjConfigFun_one {N : ℕ} : conjConfigFun (1 : SmoothConfigFun N ℂ) = 1 := by ext x; simp

@[simp]
theorem conjConfigFun_add {N : ℕ} (φ ψ : SmoothConfigFun N ℂ) :
    conjConfigFun (φ + ψ) = conjConfigFun φ + conjConfigFun ψ := by ext x; simp

@[simp]
theorem conjConfigFun_neg {N : ℕ} (φ : SmoothConfigFun N ℂ) :
    conjConfigFun (-φ) = -conjConfigFun φ := by ext x; simp

@[simp]
theorem conjConfigFun_sub {N : ℕ} (φ ψ : SmoothConfigFun N ℂ) :
    conjConfigFun (φ - ψ) = conjConfigFun φ - conjConfigFun ψ := by ext x; simp

@[simp]
theorem conjConfigFun_mul {N : ℕ} (φ ψ : SmoothConfigFun N ℂ) :
    conjConfigFun (φ * ψ) = conjConfigFun φ * conjConfigFun ψ := by ext x; simp

@[simp]
theorem conjConfigFun_smul {N : ℕ} (c : ℂ) (φ : SmoothConfigFun N ℂ) :
    conjConfigFun (c • φ) = star c • conjConfigFun φ := by ext x; simp

@[simp]
theorem conjConfigFun_coordFun {N : ℕ} (i : Fin N) :
    conjConfigFun (coordFun ℂ i) = coordFun ℂ i := by ext x; simp

@[simp]
theorem conjConfigFun_invDiffFun {N : ℕ} (i j : Fin N) :
    conjConfigFun (invDiffFun ℂ i j) = invDiffFun ℂ i j := by
  by_cases hij : i = j
  · subst hij; simp
  · ext x; simp [invDiffFun_apply_of_ne ℂ hij]

end TestEmbeddingAndConjugation

section FormalAdjointDefsAndClosure

/-- An operator on `SmoothConfigFun N ℂ` preserves compactly supported smooth test functions
on `configOpens N`. -/
def PreservesTestSupport {N : ℕ} (T : ConfigOp N ℂ) : Prop :=
  ∀ φ : 𝓓(configOpens N, ℂ),
    ∃ ψ : 𝓓(configOpens N, ℂ), T (testToSmooth φ) = testToSmooth ψ

theorem preservesTestSupport_iff {N : ℕ} {T : ConfigOp N ℂ} :
    PreservesTestSupport T ↔
      ∀ φ : 𝓓(configOpens N, ℂ),
        ∃ ψ : 𝓓(configOpens N, ℂ), T (testToSmooth φ) = testToSmooth ψ :=
  Iff.rfl

theorem PreservesTestSupport.exists_testFunction {N : ℕ} {T : ConfigOp N ℂ}
    (hT : PreservesTestSupport T) (φ : 𝓓(configOpens N, ℂ)) :
    ∃ ψ : 𝓓(configOpens N, ℂ), T (testToSmooth φ) = testToSmooth ψ :=
  hT φ

/-- Formal `L²(U_N, dx)` adjoint relation `⟨T φ, ψ⟩ = ⟨φ, T' ψ⟩` for all compactly supported
smooth test functions `φ, ψ ∈ 𝓓(configOpens N, ℂ)`. -/
def IsFormalAdjoint {N : ℕ} (T T' : ConfigOp N ℂ) : Prop :=
  ∀ φ ψ : 𝓓(configOpens N, ℂ),
    ∫ x : Fin N → ℝ, star ((T (testToSmooth φ)).extend x) * ψ x =
      ∫ x : Fin N → ℝ, star (φ x) * (T' (testToSmooth ψ)).extend x

theorem isFormalAdjoint_iff {N : ℕ} {T T' : ConfigOp N ℂ} :
    IsFormalAdjoint T T' ↔
      ∀ φ ψ : 𝓓(configOpens N, ℂ),
        ∫ x : Fin N → ℝ, star ((T (testToSmooth φ)).extend x) * ψ x =
          ∫ x : Fin N → ℝ, star (φ x) * (T' (testToSmooth ψ)).extend x :=
  Iff.rfl

theorem IsFormalAdjoint.integral_eq {N : ℕ} {T T' : ConfigOp N ℂ} (h : IsFormalAdjoint T T')
    (φ ψ : 𝓓(configOpens N, ℂ)) :
    ∫ x : Fin N → ℝ, star ((T (testToSmooth φ)).extend x) * ψ x =
      ∫ x : Fin N → ℝ, star (φ x) * (T' (testToSmooth ψ)).extend x :=
  h φ ψ

private lemma continuous_star_extend_mul {N : ℕ} (f : SmoothConfigFun N ℂ)
    (ψ : 𝓓(configOpens N, ℂ)) :
    Continuous (fun x : Fin N → ℝ ↦ star (f.extend x) * ψ x) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ configOpens N
  · have hf : ContinuousAt f.extend x :=
      f.contDiffOn_extend.continuousOn.continuousAt ((configOpens N).isOpen.mem_nhds hx)
    exact (continuousAt_star.comp hf).mul ψ.continuous.continuousAt
  · have hx_supp : x ∉ tsupport (ψ : (Fin N → ℝ) → ℂ) :=
      fun h ↦ hx (ψ.tsupport_subset h)
    have h0 : (fun y : Fin N → ℝ ↦ star (f.extend y) * ψ y) =ᶠ[𝓝 x] 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx_supp] with y hy
      simp [hy]
    exact continuousAt_const.congr_of_eventuallyEq h0

private lemma integrable_star_extend_mul {N : ℕ} (f : SmoothConfigFun N ℂ)
    (ψ : 𝓓(configOpens N, ℂ)) :
    Integrable (fun x : Fin N → ℝ ↦ star (f.extend x) * ψ x) :=
  (continuous_star_extend_mul f ψ).integrable_of_hasCompactSupport
    ψ.hasCompactSupport.mul_left

private lemma continuous_star_mul_extend {N : ℕ} (φ : 𝓓(configOpens N, ℂ))
    (g : SmoothConfigFun N ℂ) :
    Continuous (fun x : Fin N → ℝ ↦ star (φ x) * g.extend x) := by
  have heq : (fun x : Fin N → ℝ ↦ star (φ x) * g.extend x) =
      fun x ↦ star (star (g.extend x) * φ x) := by
    ext x; simp [mul_comm]
  rw [heq]
  exact continuous_star.comp (continuous_star_extend_mul g φ)

private lemma integrable_star_mul_extend {N : ℕ} (φ : 𝓓(configOpens N, ℂ))
    (g : SmoothConfigFun N ℂ) :
    Integrable (fun x : Fin N → ℝ ↦ star (φ x) * g.extend x) :=
  (continuous_star_mul_extend φ g).integrable_of_hasCompactSupport
    (φ.hasCompactSupport.comp_left (star_zero ℂ)).mul_right

theorem preservesTestSupport_zero {N : ℕ} : PreservesTestSupport (0 : ConfigOp N ℂ) :=
  fun _ ↦ ⟨0, by simp⟩

theorem preservesTestSupport_one {N : ℕ} : PreservesTestSupport (1 : ConfigOp N ℂ) :=
  fun φ ↦ ⟨φ, rfl⟩

/-- Sum closure of test-support preservation. -/
theorem preservesTestSupport_add {N : ℕ} {T₁ T₂ : ConfigOp N ℂ}
    (h₁ : PreservesTestSupport T₁) (h₂ : PreservesTestSupport T₂) :
    PreservesTestSupport (T₁ + T₂) := by
  intro φ
  obtain ⟨ψ₁, hψ₁⟩ := h₁ φ
  obtain ⟨ψ₂, hψ₂⟩ := h₂ φ
  exact ⟨ψ₁ + ψ₂, by simp [LinearMap.add_apply, hψ₁, hψ₂]⟩

/-- Negation closure of test-support preservation. -/
theorem preservesTestSupport_neg {N : ℕ} {T : ConfigOp N ℂ}
    (h : PreservesTestSupport T) : PreservesTestSupport (-T) := by
  intro φ; obtain ⟨ψ, hψ⟩ := h φ; exact ⟨-ψ, by simp [LinearMap.neg_apply, hψ]⟩

/-- Difference closure of test-support preservation. -/
theorem preservesTestSupport_sub {N : ℕ} {T₁ T₂ : ConfigOp N ℂ}
    (h₁ : PreservesTestSupport T₁) (h₂ : PreservesTestSupport T₂) :
    PreservesTestSupport (T₁ - T₂) := by
  intro φ
  obtain ⟨ψ₁, hψ₁⟩ := h₁ φ
  obtain ⟨ψ₂, hψ₂⟩ := h₂ φ
  exact ⟨ψ₁ - ψ₂, by simp [LinearMap.sub_apply, hψ₁, hψ₂]⟩

/-- Scalar-multiple closure of test-support preservation. -/
theorem preservesTestSupport_smul {N : ℕ} (c : ℂ) {T : ConfigOp N ℂ}
    (h : PreservesTestSupport T) : PreservesTestSupport (c • T) := by
  intro φ; obtain ⟨ψ, hψ⟩ := h φ; exact ⟨c • ψ, by simp [LinearMap.smul_apply, hψ]⟩

/-- Product closure of test-support preservation. -/
theorem preservesTestSupport_mul {N : ℕ} {T₁ T₂ : ConfigOp N ℂ}
    (h₁ : PreservesTestSupport T₁) (h₂ : PreservesTestSupport T₂) :
    PreservesTestSupport (T₁ * T₂) := by
  intro φ
  obtain ⟨ψ₂, hψ₂⟩ := h₂ φ
  obtain ⟨ψ₁, hψ₁⟩ := h₁ ψ₂
  exact ⟨ψ₁, by rw [mul_apply_eq_comp, hψ₂, hψ₁]⟩

/-- Finite-sum closure of test-support preservation. -/
theorem preservesTestSupport_sum {N : ℕ} {ι : Type*} (s : Finset ι)
    (T : ι → ConfigOp N ℂ) (h : ∀ i ∈ s, PreservesTestSupport (T i)) :
    PreservesTestSupport (∑ i ∈ s, T i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using preservesTestSupport_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact preservesTestSupport_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Power closure of test-support preservation. -/
theorem preservesTestSupport_pow {N : ℕ} {T : ConfigOp N ℂ}
    (h : PreservesTestSupport T) (n : ℕ) : PreservesTestSupport (T ^ n) := by
  induction n with
  | zero => simpa using preservesTestSupport_one
  | succ n ih => rw [pow_succ]; exact preservesTestSupport_mul ih h

theorem isFormalAdjoint_zero {N : ℕ} : IsFormalAdjoint (0 : ConfigOp N ℂ) 0 :=
  fun _ _ ↦ by simp [SmoothMap.extend_zero]

theorem isFormalAdjoint_one {N : ℕ} : IsFormalAdjoint (1 : ConfigOp N ℂ) 1 :=
  fun _ _ ↦ by simp [one_apply_eq_self]

/-- Additivity of the formal adjoint relation. -/
theorem isFormalAdjoint_add {N : ℕ} {T₁ T₁' T₂ T₂' : ConfigOp N ℂ}
    (h₁ : IsFormalAdjoint T₁ T₁') (h₂ : IsFormalAdjoint T₂ T₂') :
    IsFormalAdjoint (T₁ + T₂) (T₁' + T₂') := by
  intro φ ψ
  simp only [LinearMap.add_apply]
  rw [SmoothMap.extend_add, SmoothMap.extend_add]
  have hlhs : (fun x : Fin N → ℝ ↦
        star (((T₁ (testToSmooth φ)).extend + (T₂ (testToSmooth φ)).extend) x) * ψ x) =
      fun x ↦ star ((T₁ (testToSmooth φ)).extend x) * ψ x +
        star ((T₂ (testToSmooth φ)).extend x) * ψ x := by
    ext x; simp [add_mul]
  have hrhs : (fun x : Fin N → ℝ ↦
        star (φ x) *
          ((T₁' (testToSmooth ψ)).extend + (T₂' (testToSmooth ψ)).extend) x) =
      fun x ↦ star (φ x) * (T₁' (testToSmooth ψ)).extend x +
        star (φ x) * (T₂' (testToSmooth ψ)).extend x := by
    ext x; simp [mul_add]
  rw [hlhs, hrhs,
    integral_add (integrable_star_extend_mul _ _) (integrable_star_extend_mul _ _),
    integral_add (integrable_star_mul_extend _ _) (integrable_star_mul_extend _ _),
    h₁ φ ψ, h₂ φ ψ]

/-- Negation compatibility of the formal adjoint relation. -/
theorem isFormalAdjoint_neg {N : ℕ} {T T' : ConfigOp N ℂ}
    (h : IsFormalAdjoint T T') : IsFormalAdjoint (-T) (-T') := by
  intro φ ψ
  simp only [LinearMap.neg_apply]
  rw [SmoothMap.extend_neg, SmoothMap.extend_neg]
  have hlhs : (fun x : Fin N → ℝ ↦ star ((-(T (testToSmooth φ)).extend) x) * ψ x) =
      fun x ↦ -(star ((T (testToSmooth φ)).extend x) * ψ x) := by ext x; simp
  have hrhs : (fun x : Fin N → ℝ ↦ star (φ x) * (-(T' (testToSmooth ψ)).extend) x) =
      fun x ↦ -(star (φ x) * (T' (testToSmooth ψ)).extend x) := by ext x; simp
  rw [hlhs, hrhs, integral_neg, integral_neg, h φ ψ]

/-- Subtraction compatibility of the formal adjoint relation. -/
theorem isFormalAdjoint_sub {N : ℕ} {T₁ T₁' T₂ T₂' : ConfigOp N ℂ}
    (h₁ : IsFormalAdjoint T₁ T₁') (h₂ : IsFormalAdjoint T₂ T₂') :
    IsFormalAdjoint (T₁ - T₂) (T₁' - T₂') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact isFormalAdjoint_add h₁ (isFormalAdjoint_neg h₂)

/-- Conjugate-linearity of the formal adjoint under scalar multiplication. -/
theorem isFormalAdjoint_smul {N : ℕ} (c : ℂ) {T T' : ConfigOp N ℂ}
    (h : IsFormalAdjoint T T') : IsFormalAdjoint (c • T) (star c • T') := by
  intro φ ψ
  simp only [LinearMap.smul_apply]
  rw [SmoothMap.extend_smul, SmoothMap.extend_smul]
  have hlhs : (fun x : Fin N → ℝ ↦
        star ((c • (T (testToSmooth φ)).extend) x) * ψ x) =
      fun x ↦ star c * (star ((T (testToSmooth φ)).extend x) * ψ x) := by
    ext x; simp [smul_eq_mul, star_mul]; ring
  have hrhs : (fun x : Fin N → ℝ ↦
        star (φ x) * (star c • (T' (testToSmooth ψ)).extend) x) =
      fun x ↦ star c * (star (φ x) * (T' (testToSmooth ψ)).extend x) := by
    ext x; simp [smul_eq_mul]; ring
  rw [hlhs, hrhs, integral_const_mul, integral_const_mul, h φ ψ]

/-- Product reversal `(T₁ T₂)† = T₂† T₁†` on test-support-preserving operators. -/
theorem isFormalAdjoint_mul {N : ℕ} {T₁ T₁' T₂ T₂' : ConfigOp N ℂ}
    (h₁ : IsFormalAdjoint T₁ T₁') (h₂ : IsFormalAdjoint T₂ T₂')
    (hs₂ : PreservesTestSupport T₂) (hs₁' : PreservesTestSupport T₁') :
    IsFormalAdjoint (T₁ * T₂) (T₂' * T₁') := by
  intro φ ψ
  obtain ⟨φ₂, hφ₂⟩ := hs₂ φ
  obtain ⟨ψ₁, hψ₁⟩ := hs₁' ψ
  calc
    ∫ x : Fin N → ℝ, star (((T₁ * T₂) (testToSmooth φ)).extend x) * ψ x
        = ∫ x : Fin N → ℝ, star ((T₁ (testToSmooth φ₂)).extend x) * ψ x := by
          rw [mul_apply_eq_comp, hφ₂]
    _ = ∫ x : Fin N → ℝ, star (φ₂ x) * (T₁' (testToSmooth ψ)).extend x := h₁ φ₂ ψ
    _ = ∫ x : Fin N → ℝ, star ((T₂ (testToSmooth φ)).extend x) * ψ₁ x := by
          rw [hφ₂, hψ₁, extend_testToSmooth, extend_testToSmooth]
    _ = ∫ x : Fin N → ℝ, star (φ x) * (T₂' (testToSmooth ψ₁)).extend x := h₂ φ ψ₁
    _ = ∫ x : Fin N → ℝ, star (φ x) * ((T₂' * T₁') (testToSmooth ψ)).extend x := by
          rw [mul_apply_eq_comp, hψ₁]

/-- Finite-sum closure of the formal adjoint relation. -/
theorem isFormalAdjoint_sum {N : ℕ} {ι : Type*} (s : Finset ι)
    (T T' : ι → ConfigOp N ℂ) (h : ∀ i ∈ s, IsFormalAdjoint (T i) (T' i)) :
    IsFormalAdjoint (∑ i ∈ s, T i) (∑ i ∈ s, T' i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isFormalAdjoint_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact isFormalAdjoint_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Power closure `(T^n)† = (T†)^n` on test-support-preserving operators. -/
theorem isFormalAdjoint_pow {N : ℕ} {T T' : ConfigOp N ℂ}
    (h : IsFormalAdjoint T T') (hs : PreservesTestSupport T)
    (hs' : PreservesTestSupport T') (n : ℕ) :
    IsFormalAdjoint (T ^ n) (T' ^ n) := by
  induction n with
  | zero => simpa using isFormalAdjoint_one
  | succ n ih =>
    rw [pow_succ, pow_succ']
    exact isFormalAdjoint_mul ih h hs (preservesTestSupport_pow hs' n)

/-- Symmetry `T† = T' → T'† = T` of the formal adjoint relation. -/
theorem isFormalAdjoint_symm {N : ℕ} {T T' : ConfigOp N ℂ}
    (h : IsFormalAdjoint T T') : IsFormalAdjoint T' T := by
  intro φ ψ
  apply star_injective
  have hL : star (∫ x : Fin N → ℝ, star ((T' (testToSmooth φ)).extend x) * ψ x) =
      ∫ x : Fin N → ℝ, star (ψ x) * (T' (testToSmooth φ)).extend x := by
    rw [Complex.star_def, ← integral_conj]; congr 1; ext x; simp [mul_comm]
  have hR : star (∫ x : Fin N → ℝ, star (φ x) * (T (testToSmooth ψ)).extend x) =
      ∫ x : Fin N → ℝ, star ((T (testToSmooth ψ)).extend x) * φ x := by
    rw [Complex.star_def, ← integral_conj]; congr 1; ext x; simp [mul_comm]
  rw [hL, hR, h ψ φ]

/-- Formal self-adjointness of `T' * T` when `T' = T†`. -/
theorem isFormalAdjoint_mul_adjoint_left {N : ℕ} {T T' : ConfigOp N ℂ}
    (h : IsFormalAdjoint T T') (hs : PreservesTestSupport T) :
    IsFormalAdjoint (T' * T) (T' * T) :=
  isFormalAdjoint_mul (isFormalAdjoint_symm h) h hs hs

/-- Formal self-adjointness of `T * T'` when `T' = T†`. -/
theorem isFormalAdjoint_mul_adjoint_right {N : ℕ} {T T' : ConfigOp N ℂ}
    (h : IsFormalAdjoint T T') (hs' : PreservesTestSupport T') :
    IsFormalAdjoint (T * T') (T * T') :=
  isFormalAdjoint_mul h (isFormalAdjoint_symm h) hs' hs'

/-- Formal self-adjointness of the anticommutator `{T₁, T₂}` of two self-adjoint operators. -/
theorem isFormalAdjoint_antiComm_self_adjoint {N : ℕ} {T₁ T₂ : ConfigOp N ℂ}
    (h₁ : IsFormalAdjoint T₁ T₁) (h₂ : IsFormalAdjoint T₂ T₂)
    (hs₁ : PreservesTestSupport T₁) (hs₂ : PreservesTestSupport T₂) :
    IsFormalAdjoint (T₁ * T₂ + T₂ * T₁) (T₁ * T₂ + T₂ * T₁) := by
  have hsum := isFormalAdjoint_add
    (isFormalAdjoint_mul h₁ h₂ hs₂ hs₁)
    (isFormalAdjoint_mul h₂ h₁ hs₁ hs₂)
  exact (congrArg (IsFormalAdjoint _) (add_comm (T₂ * T₁) (T₁ * T₂))).mp hsum

private lemma neg_mul_op {N : ℕ} (A B : ConfigOp N ℂ) : (-A) * B = -(A * B) := by
  ext f x; simp [mul_apply_eq_comp]

private lemma mul_neg_op {N : ℕ} (A B : ConfigOp N ℂ) : A * (-B) = -(A * B) := by
  ext f x; simp [mul_apply_eq_comp]

/-- Formal self-adjointness of the anticommutator `{T₁, T₂}` of two skew-adjoint operators. -/
theorem isFormalAdjoint_antiComm_skew_adjoint {N : ℕ} {T₁ T₂ : ConfigOp N ℂ}
    (h₁ : IsFormalAdjoint T₁ (-T₁)) (h₂ : IsFormalAdjoint T₂ (-T₂))
    (hs₁ : PreservesTestSupport T₁) (hs₂ : PreservesTestSupport T₂) :
    IsFormalAdjoint (T₁ * T₂ + T₂ * T₁) (T₁ * T₂ + T₂ * T₁) := by
  have hm₁ := isFormalAdjoint_mul h₁ h₂ hs₂ (preservesTestSupport_neg hs₁)
  have hm₂ := isFormalAdjoint_mul h₂ h₁ hs₁ (preservesTestSupport_neg hs₂)
  rw [neg_mul_op, mul_neg_op, neg_neg] at hm₁ hm₂
  exact (congrArg (IsFormalAdjoint _) (add_comm (T₂ * T₁) (T₁ * T₂))).mp
    (isFormalAdjoint_add hm₁ hm₂)

/-- Formal self-adjointness of `T + T†`. -/
theorem isFormalAdjoint_add_adjoint {N : ℕ} {T₁ T₂ : ConfigOp N ℂ}
    (h : IsFormalAdjoint T₁ T₂) : IsFormalAdjoint (T₁ + T₂) (T₁ + T₂) :=
  (congrArg (IsFormalAdjoint _) (add_comm T₂ T₁)).mp
    (isFormalAdjoint_add h (isFormalAdjoint_symm h))

/-- Formal self-adjointness of `i (T - T†)`. -/
theorem isFormalAdjoint_I_smul_sub {N : ℕ} {T₁ T₂ : ConfigOp N ℂ}
    (h : IsFormalAdjoint T₁ T₂) :
    IsFormalAdjoint (Complex.I • (T₁ - T₂)) (Complex.I • (T₁ - T₂)) := by
  have hsm := isFormalAdjoint_smul Complex.I (isFormalAdjoint_sub h (isFormalAdjoint_symm h))
  have heq : star Complex.I • (T₂ - T₁) = Complex.I • (T₁ - T₂) := by
    simp [sub_eq_add_neg, add_comm]
  rwa [heq] at hsm

/-- Formal self-adjointness of `i [T₁, T₂]` for self-adjoint operators `T₁, T₂`. -/
theorem isFormalAdjoint_I_smul_comm {N : ℕ} {T₁ T₂ : ConfigOp N ℂ}
    (h₁ : IsFormalAdjoint T₁ T₁) (h₂ : IsFormalAdjoint T₂ T₂)
    (hs₁ : PreservesTestSupport T₁) (hs₂ : PreservesTestSupport T₂) :
    IsFormalAdjoint (Complex.I • (T₁ * T₂ - T₂ * T₁))
      (Complex.I • (T₁ * T₂ - T₂ * T₁)) := by
  have hsub := isFormalAdjoint_sub
    (isFormalAdjoint_mul h₁ h₂ hs₂ hs₁)
    (isFormalAdjoint_mul h₂ h₁ hs₁ hs₂)
  have hsm := isFormalAdjoint_smul Complex.I hsub
  have heq : star Complex.I • (T₂ * T₁ - T₁ * T₂) = Complex.I • (T₁ * T₂ - T₂ * T₁) := by
    simp [sub_eq_add_neg, add_comm]
  rwa [heq] at hsm

/-- Formal self-adjointness of `i {T₁, T₂}` for self-adjoint `T₁` and skew-adjoint `T₂`. -/
theorem isFormalAdjoint_I_smul_antiComm {N : ℕ} {T₁ T₂ : ConfigOp N ℂ}
    (h₁ : IsFormalAdjoint T₁ T₁) (h₂ : IsFormalAdjoint T₂ (-T₂))
    (hs₁ : PreservesTestSupport T₁) (hs₂ : PreservesTestSupport T₂) :
    IsFormalAdjoint (Complex.I • (T₁ * T₂ + T₂ * T₁))
      (Complex.I • (T₁ * T₂ + T₂ * T₁)) := by
  have hm₁ := isFormalAdjoint_mul h₁ h₂ hs₂ hs₁
  have hm₂ := isFormalAdjoint_mul h₂ h₁ hs₁ (preservesTestSupport_neg hs₂)
  rw [neg_mul_op] at hm₁
  rw [mul_neg_op] at hm₂
  have hsm := isFormalAdjoint_smul Complex.I (isFormalAdjoint_add hm₁ hm₂)
  have heq : star Complex.I • (-(T₂ * T₁) + -(T₁ * T₂)) = Complex.I • (T₁ * T₂ + T₂ * T₁) := by
    simp [add_comm]
  rwa [heq] at hsm

end FormalAdjointDefsAndClosure

section GeneratorAdjoints

private lemma coordMulOp_eq_mulOp {N : ℕ} (i : Fin N) :
    coordMulOp ℂ i = mulOp (coordFun ℂ i) := by ext f x; simp

private lemma invDiffMulOp_eq_mulOp {N : ℕ} (i j : Fin N) :
    invDiffMulOp ℂ i j = mulOp (invDiffFun ℂ i j) := by ext f x; simp

private lemma swapOp_eq_permOp {N : ℕ} (i j : Fin N) :
    swapOp ℂ i j = permOp ℂ (Equiv.swap i j) := by ext f x; simp

/-- Multiplication by any smooth function preserves compactly supported test functions. -/
theorem preservesTestSupport_mulOp {N : ℕ} (φ₀ : SmoothConfigFun N ℂ) :
    PreservesTestSupport (mulOp φ₀) := by
  intro φ
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin N → ℝ ↦ φ₀.extend x * φ x) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ configOpens N
    · exact (φ₀.contDiffAt_extend hx).mul φ.contDiff.contDiffAt
    · have hx_supp : x ∉ tsupport (φ : (Fin N → ℝ) → ℂ) :=
        fun h ↦ hx (φ.tsupport_subset h)
      have h0 : (fun y : Fin N → ℝ ↦ φ₀.extend y * φ y) =ᶠ[𝓝 x] 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx_supp] with y hy
        simp [hy]
      exact contDiffAt_const.congr_of_eventuallyEq h0
  refine ⟨⟨fun x ↦ φ₀.extend x * φ x, hcd, φ.hasCompactSupport.mul_left,
    (tsupport_mul_subset_right (f := φ₀.extend) (g := φ)).trans φ.tsupport_subset⟩, ?_⟩
  ext x; simp [mulOp_apply]

/-- Formal `L²(U_N, dx)` adjoint of multiplication by `φ₀` is multiplication by `conj φ₀`. -/
theorem isFormalAdjoint_mulOp {N : ℕ} (φ₀ : SmoothConfigFun N ℂ) :
    IsFormalAdjoint (mulOp φ₀) (mulOp (conjConfigFun φ₀)) := by
  intro φ ψ; congr 1; ext x
  by_cases hx : x ∈ configOpens N
  · have hconj_ext : (conjConfigFun φ₀).extend x = star (φ₀.extend x) := by
      rw [SmoothMap.extend_apply_of_mem _ hx, conjConfigFun_apply,
        SmoothMap.extend_apply_of_mem _ hx]
    have hmul_ext : (mulOp φ₀ (testToSmooth φ)).extend x = φ₀.extend x * φ x := by
      rw [SmoothMap.extend_apply_of_mem _ hx, mulOp_apply, mul_apply, testToSmooth_apply,
        SmoothMap.extend_apply_of_mem _ hx]
    have hmul_ext' : (mulOp (conjConfigFun φ₀) (testToSmooth ψ)).extend x =
        (conjConfigFun φ₀).extend x * ψ x := by
      rw [SmoothMap.extend_apply_of_mem _ hx, mulOp_apply, mul_apply, testToSmooth_apply,
        SmoothMap.extend_apply_of_mem _ hx]
    rw [hmul_ext, hmul_ext', hconj_ext]
    simp [mul_comm, mul_left_comm]
  · have hmul_ext : (mulOp φ₀ (testToSmooth φ)).extend x = 0 :=
      SmoothMap.extend_apply_of_notMem _ hx
    have hmul_ext' : (mulOp (conjConfigFun φ₀) (testToSmooth ψ)).extend x = 0 :=
      SmoothMap.extend_apply_of_notMem _ hx
    rw [hmul_ext, hmul_ext']
    simp

theorem preservesTestSupport_coordMulOp {N : ℕ} (i : Fin N) :
    PreservesTestSupport (coordMulOp ℂ i) := by
  rw [coordMulOp_eq_mulOp]; exact preservesTestSupport_mulOp (coordFun ℂ i)

/-- Coordinate multiplication `x_i` is formally self-adjoint. -/
theorem isFormalAdjoint_coordMulOp {N : ℕ} (i : Fin N) :
    IsFormalAdjoint (coordMulOp ℂ i) (coordMulOp ℂ i) := by
  rw [coordMulOp_eq_mulOp]; simpa using isFormalAdjoint_mulOp (coordFun ℂ i)

theorem preservesTestSupport_invDiffMulOp {N : ℕ} (i j : Fin N) :
    PreservesTestSupport (invDiffMulOp ℂ i j) := by
  rw [invDiffMulOp_eq_mulOp]; exact preservesTestSupport_mulOp (invDiffFun ℂ i j)

/-- Inverse-difference multiplication `(x_i - x_j)⁻¹` is formally self-adjoint. -/
theorem isFormalAdjoint_invDiffMulOp {N : ℕ} (i j : Fin N) :
    IsFormalAdjoint (invDiffMulOp ℂ i j) (invDiffMulOp ℂ i j) := by
  rw [invDiffMulOp_eq_mulOp]; simpa using isFormalAdjoint_mulOp (invDiffFun ℂ i j)

/-- Partial differentiation `∂_i` preserves compactly supported test functions. -/
theorem preservesTestSupport_partialDerivOp {N : ℕ} (i : Fin N) :
    PreservesTestSupport (partialDerivOp i) := by
  intro φ
  refine ⟨TestFunction.lineDerivCLM ℂ (Pi.single i (1 : ℝ)) φ, ?_⟩
  ext x
  rw [partialDerivOp_apply, extend_testToSmooth, testToSmooth_apply,
    TestFunction.lineDerivCLM_apply_of_le (le_top)]
  exact ((φ.contDiff.differentiable (by simp) x.1).lineDeriv_eq_fderiv).symm

private lemma fderiv_star_testFun {N : ℕ} (φ : 𝓓(configOpens N, ℂ)) (x v : Fin N → ℝ) :
    fderiv ℝ (fun y ↦ star (φ y)) x v = star (fderiv ℝ φ x v) := by
  have hdiff : DifferentiableAt ℝ (φ : (Fin N → ℝ) → ℂ) x :=
    (φ.contDiff.differentiable (by simp)).differentiableAt
  have heq : (fun y ↦ star (φ y)) = Complex.conjCLE ∘ φ := by ext y; rfl
  rw [heq, (Complex.conjCLE.hasFDerivAt.comp x hdiff.hasFDerivAt).fderiv]
  rfl

private lemma extend_partialDerivOp {N : ℕ} (i : Fin N) (φ : 𝓓(configOpens N, ℂ))
    (x : Fin N → ℝ) :
    (partialDerivOp i (testToSmooth φ)).extend x = fderiv ℝ φ x (Pi.single i 1) := by
  by_cases hxU : x ∈ configOpens N
  · rw [SmoothMap.extend_apply_of_mem _ hxU, partialDerivOp_apply, extend_testToSmooth]
  · have hnot : x ∉ tsupport (φ : (Fin N → ℝ) → ℂ) :=
      fun h ↦ hxU (φ.tsupport_subset h)
    have h0 : (φ : (Fin N → ℝ) → ℂ) =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    rw [SmoothMap.extend_apply_of_notMem _ hxU, h0.fderiv_eq]
    simp

/-- Integration-by-parts skew-adjointness `∂_i† = -∂_i` on `𝓓(configOpens N, ℂ)`. -/
theorem isFormalAdjoint_partialDerivOp {N : ℕ} (i : Fin N) :
    IsFormalAdjoint (partialDerivOp (N := N) i) (-partialDerivOp i) := by
  intro φ ψ
  let v : Fin N → ℝ := Pi.single i 1
  have hstar_cd : ContDiff ℝ (⊤ : ℕ∞) (fun y : Fin N → ℝ ↦ star (φ y)) := by
    have heq : (fun y : Fin N → ℝ ↦ star (φ y)) = Complex.conjCLE ∘ φ := by ext y; rfl
    rw [heq]; exact Complex.conjCLE.contDiff.comp φ.contDiff
  have hf'g : Integrable (fun x : Fin N → ℝ ↦ fderiv ℝ (fun y ↦ star (φ y)) x v * ψ x) :=
    ((((hstar_cd.continuous_fderiv (by simp)).clm_apply continuous_const).mul
      ψ.continuous).integrable_of_hasCompactSupport ψ.hasCompactSupport.mul_left)
  have hfg' : Integrable (fun x : Fin N → ℝ ↦ star (φ x) * fderiv ℝ ψ x v) :=
    (((continuous_star.comp φ.continuous).mul
      ((ψ.contDiff.continuous_fderiv (by simp)).clm_apply
        continuous_const)).integrable_of_hasCompactSupport
      ((φ.hasCompactSupport.comp_left (star_zero ℂ)).mul_right))
  have hfg : Integrable (fun x : Fin N → ℝ ↦ star (φ x) * ψ x) :=
    ((continuous_star.comp φ.continuous).mul ψ.continuous).integrable_of_hasCompactSupport
      ψ.hasCompactSupport.mul_left
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) hf'g hfg' hfg
    (fun x _ ↦ hstar_cd.differentiable (by simp) x)
    (fun x _ ↦ ψ.contDiff.differentiable (by simp) x)
  have hlhs : (fun x : Fin N → ℝ ↦
        star ((partialDerivOp i (testToSmooth φ)).extend x) * ψ x) =
      fun x ↦ fderiv ℝ (fun y ↦ star (φ y)) x v * ψ x := by
    ext x; rw [extend_partialDerivOp, fderiv_star_testFun]
  have hrhs : (fun x : Fin N → ℝ ↦
        star (φ x) * ((-partialDerivOp i) (testToSmooth ψ)).extend x) =
      fun x ↦ -(star (φ x) * fderiv ℝ ψ x v) := by
    ext x
    rw [LinearMap.neg_apply, SmoothMap.extend_neg, Pi.neg_apply, extend_partialDerivOp, mul_neg]
  rw [hlhs, hrhs, integral_neg, hibp, neg_neg]

private def permCLM {N : ℕ} (σ : Equiv.Perm (Fin N)) : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (R := ℝ) (σ i)

private def permHomeo {N : ℕ} (σ : Equiv.Perm (Fin N)) : (Fin N → ℝ) ≃ₜ (Fin N → ℝ) where
  toFun x := x ∘ σ
  invFun x := x ∘ ⇑σ⁻¹
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp
  continuous_toFun := continuous_pi fun i ↦ continuous_apply (σ i)
  continuous_invFun := continuous_pi fun i ↦ continuous_apply (σ⁻¹ i)

/-- Particle permutation operators preserve compactly supported test functions. -/
theorem preservesTestSupport_permOp {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    PreservesTestSupport (permOp ℂ σ) := by
  intro φ
  have hts : tsupport (fun x : Fin N → ℝ ↦ φ (x ∘ σ)) ⊆ configOpens N := by
    intro y hy
    have hy' : y ∘ σ ∈ tsupport (φ : (Fin N → ℝ) → ℂ) :=
      tsupport_comp_subset_preimage φ (permHomeo σ).continuous hy
    have hmem : y ∘ σ ∈ configSpace N := by
      simpa [coe_configOpens] using φ.tsupport_subset hy'
    simpa [coe_configOpens, Function.comp_assoc] using configSpace_perm_mem hmem σ⁻¹
  refine ⟨⟨fun x ↦ φ (x ∘ σ), φ.contDiff.comp (permCLM σ).contDiff,
    φ.hasCompactSupport.comp_homeomorph (permHomeo σ), hts⟩, ?_⟩
  ext x; simp [permOp_apply]; rfl

/-- Formal `L²(U_N, dx)` unitarity `s_σ† = s_{σ⁻¹}` of coordinate permutations. -/
theorem isFormalAdjoint_permOp {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    IsFormalAdjoint (permOp ℂ σ) (permOp ℂ σ⁻¹) := by
  intro φ ψ
  have hext (τ : Equiv.Perm (Fin N)) (f : 𝓓(configOpens N, ℂ)) (x : Fin N → ℝ) :
      (permOp ℂ τ (testToSmooth f)).extend x = f (x ∘ τ) := by
    by_cases hx : x ∈ configOpens N
    · rw [SmoothMap.extend_apply_of_mem _ hx, permOp_apply, testToSmooth_apply]
    · have hnot : x ∘ τ ∉ configOpens N := fun hmem ↦
        hx (show x ∈ configSpace N by
          simpa [Function.comp_assoc] using configSpace_perm_mem hmem τ⁻¹)
      rw [SmoothMap.extend_apply_of_notMem _ hx]
      exact (f.zero_on_compl hnot).symm
  have hlhs : (fun x : Fin N → ℝ ↦
        star ((permOp ℂ σ (testToSmooth φ)).extend x) * ψ x) =
      fun x ↦ star (φ (x ∘ σ)) * ψ x := by ext x; rw [hext σ φ x]
  have hrhs : (fun y : Fin N → ℝ ↦
        star (φ y) * (permOp ℂ σ⁻¹ (testToSmooth ψ)).extend y) =
      fun y ↦ star (φ y) * ψ (y ∘ ⇑σ⁻¹) := by ext y; rw [hext σ⁻¹ ψ y]
  rw [hlhs, hrhs]
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin N ↦ ℝ) σ
  have hmp : MeasurePreserving e volume volume :=
    MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : Fin N ↦ ℝ) σ
  have hcomp_s (y : Fin N → ℝ) : (e y) ∘ σ = y := by
    ext i; exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin N ↦ ℝ) σ y i
  have he_eq (y : Fin N → ℝ) : e y = y ∘ ⇑σ⁻¹ := by
    ext i; simpa [e] using
      MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin N ↦ ℝ) σ y (σ⁻¹ i)
  rw [← hmp.integral_comp' (fun x : Fin N → ℝ ↦ star (φ (x ∘ σ)) * ψ x)]
  congr 1; ext y; rw [hcomp_s y, he_eq y]

theorem preservesTestSupport_swapOp {N : ℕ} (i j : Fin N) :
    PreservesTestSupport (swapOp ℂ i j) := by
  rw [swapOp_eq_permOp]; exact preservesTestSupport_permOp (Equiv.swap i j)

/-- Particle transpositions `s_{ij}` are formally self-adjoint. -/
theorem isFormalAdjoint_swapOp {N : ℕ} (i j : Fin N) :
    IsFormalAdjoint (swapOp ℂ i j) (swapOp ℂ i j) := by
  rw [swapOp_eq_permOp]
  simpa [Equiv.swap_inv] using isFormalAdjoint_permOp (N := N) (Equiv.swap i j)

end GeneratorAdjoints

end Papers.arxiv_2306_17677
