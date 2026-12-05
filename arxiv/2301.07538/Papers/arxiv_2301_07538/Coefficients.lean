module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rockford Sison,
   "Computing the Coefficients for Non-Periodic Highly Oscillatory Orthonormal Functions",
   arXiv:2301.07538 (v1), https://arxiv.org/abs/2301.07538. Original paper copyright (c) 2023
   Rockford Sison, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode,
   Section 5). Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import Papers.arxiv_2301_07538.Basis
public import Papers.arxiv_2301_07538.MomentMatrices

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Oscillatory Bilinear Inner Product Formula, Coefficient Extraction, and Stability

Formalizes, in `namespace Papers.«arxiv-2301.07538»`, the second half of Section 3 of Rockford
Sison's method (`osc_int.tex`, lines 239--260):

* Finite Legendre-trigonometric series and rectangular bilinear inner product formula Eq. (3.19):
  `oscLegendreSeries`, `oscLegendreSeries_def`, `oscLegendreSeries_apply`,
  `continuous_oscLegendreSeries`, `oscInner_oscLegendreSeries`, `oscMatrixM2_eq_skewDiagM5M6`,
  `oscMatrixM3_eq_skewDiagM5M6`, `oscMatrixM4_eq_skewDiagM5M6`,
  `oscInner_oscLegendreSeries_eq_skewDiag`.
* Coordinate extraction in `legendreTrigBasis` and `(oscBasisP, oscBasisQ)` recurrence inner
  products (Eqs. (3.17)--(3.18)): `oscLegendreSeries_mem_oscTrigSpan`, `oscLegendreCosCoeffs`,
  `oscLegendreSinCoeffs`, `oscLegendreCosCoeffs_def`, `oscLegendreSinCoeffs_def`,
  `oscLegendreCosCoeffs_apply`, `oscLegendreSinCoeffs_apply`, `oscLegendreSeries_oscLegendreCoeffs`,
  `oscLegendreSeries_eq_iff`, `existsUnique_oscLegendreSeries`, `mul_id_oscBasisP_mem_oscTrigSpan`,
  `mul_id_oscBasisQ_mem_oscTrigSpan`, `oscInner_mem_oscTrigSpan_eq`,
  `oscBasisP_recurrence_inner_eq`, `oscBasisQ_recurrence_inner_eq`.
* Row-sum, perturbation stability (`2 * |ω| > N * (N + 1)`), decay bounds, and concrete witnesses
  (line 239): `skewDiag_weight_sum_eq`, `skewDiag_perturbation_bound`,
  `skewDiag_perturbation_bound_of_lt`, `max_abs_oscM5_oscM6_le`,
  `skewDiag_perturbation_bound_witness`, `skewDiag_perturbation_bound_witness_general`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_07538

open MeasureTheory Set Filter Polynomial
open scoped Real BigOperators Matrix Polynomial

section BilinearFormulaAndStability

/-- Finite Legendre-trigonometric expansion
$f(x) = \sum_{k=0}^N \bigl(a_k P_k(x)\cos(\omega x) + b_k P_k(x)\sin(\omega x)\bigr)$. -/
def oscLegendreSeries (ω : ℝ) {N : ℕ} (a b : Fin (N + 1) → ℝ) (x : ℝ) : ℝ :=
  ∑ k : Fin (N + 1),
    (a k * (legendre k.val).eval x * Real.cos (ω * x) +
      b k * (legendre k.val).eval x * Real.sin (ω * x))

lemma oscLegendreSeries_def (ω : ℝ) {N : ℕ} (a b : Fin (N + 1) → ℝ) :
    oscLegendreSeries ω a b = fun x ↦
      ∑ k : Fin (N + 1),
        (a k * (legendre k.val).eval x * Real.cos (ω * x) +
          b k * (legendre k.val).eval x * Real.sin (ω * x)) := by rfl

@[simp, grind =]
lemma oscLegendreSeries_apply (ω : ℝ) {N : ℕ} (a b : Fin (N + 1) → ℝ) (x : ℝ) :
    oscLegendreSeries ω a b x =
      ∑ k : Fin (N + 1),
        (a k * (legendre k.val).eval x * Real.cos (ω * x) +
          b k * (legendre k.val).eval x * Real.sin (ω * x)) := by rfl

/-- Continuity of `oscLegendreSeries ω a b` on `ℝ`. -/
@[fun_prop]
theorem continuous_oscLegendreSeries (ω : ℝ) {N : ℕ} (a b : Fin (N + 1) → ℝ) :
    Continuous (oscLegendreSeries ω a b) := by rw [oscLegendreSeries_def]; fun_prop

private lemma integral_add_four {f₁ f₂ f₃ f₄ : ℝ → ℝ}
    (h₁ : Continuous f₁) (h₂ : Continuous f₂) (h₃ : Continuous f₃) (h₄ : Continuous f₄) :
    ∫ x in (-1 : ℝ)..1, (f₁ x + f₂ x + f₃ x + f₄ x) =
      (∫ x in (-1 : ℝ)..1, f₁ x) + (∫ x in (-1 : ℝ)..1, f₂ x) +
        (∫ x in (-1 : ℝ)..1, f₃ x) + ∫ x in (-1 : ℝ)..1, f₄ x := by
  rw [intervalIntegral.integral_add (f := fun x ↦ f₁ x + f₂ x + f₃ x) (g := f₄)
      (((h₁.add h₂).add h₃).intervalIntegrable (-1) 1) (h₄.intervalIntegrable (-1) 1),
    intervalIntegral.integral_add (f := fun x ↦ f₁ x + f₂ x) (g := f₃)
      ((h₁.add h₂).intervalIntegrable (-1) 1) (h₃.intervalIntegrable (-1) 1),
    intervalIntegral.integral_add (h₁.intervalIntegrable (-1) 1) (h₂.intervalIntegrable (-1) 1)]

/-- Bilinear inner product formula on rectangular $(N + 1) \times (M + 1)$ moment matrices:
$\langle f, g \rangle = a^T M2\, d + a^T M3\, c + b^T M2\, c + b^T M4\, d$. -/
theorem oscInner_oscLegendreSeries (ω : ℝ) {N M : ℕ}
    (a b : Fin (N + 1) → ℝ) (c d : Fin (M + 1) → ℝ) :
    oscInner (oscLegendreSeries ω a b) (oscLegendreSeries ω c d) =
      dotProduct a (oscMatrixM2 ω (N + 1) (M + 1) *ᵥ d) +
        dotProduct a (oscMatrixM3 ω (N + 1) (M + 1) *ᵥ c) +
        dotProduct b (oscMatrixM2 ω (N + 1) (M + 1) *ᵥ c) +
        dotProduct b (oscMatrixM4 ω (N + 1) (M + 1) *ᵥ d) := by
  rw [oscInner_def]
  have hprod : (fun x : ℝ ↦ oscLegendreSeries ω a b x * oscLegendreSeries ω c d x) =
      fun x ↦ ∑ j : Fin (N + 1), ∑ k : Fin (M + 1),
        (a j * d k * (((legendre j.val).eval x * Real.cos (ω * x)) *
            ((legendre k.val).eval x * Real.sin (ω * x))) +
          a j * c k * (((legendre j.val).eval x * Real.cos (ω * x)) *
            ((legendre k.val).eval x * Real.cos (ω * x))) +
          b j * c k * (((legendre j.val).eval x * Real.cos (ω * x)) *
            ((legendre k.val).eval x * Real.sin (ω * x))) +
          b j * d k * (((legendre j.val).eval x * Real.sin (ω * x)) *
            ((legendre k.val).eval x * Real.sin (ω * x)))) := by
    ext x; simp only [oscLegendreSeries_apply]; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hprod, intervalIntegral.integral_finsetSum fun j _ ↦
    (by fun_prop : Continuous _).intervalIntegrable (-1) 1]
  have hinner : ∀ (j : Fin (N + 1)),
      (∫ x in (-1 : ℝ)..1, ∑ k : Fin (M + 1),
        (a j * d k * (((legendre j.val).eval x * Real.cos (ω * x)) *
            ((legendre k.val).eval x * Real.sin (ω * x))) +
          a j * c k * (((legendre j.val).eval x * Real.cos (ω * x)) *
            ((legendre k.val).eval x * Real.cos (ω * x))) +
          b j * c k * (((legendre j.val).eval x * Real.cos (ω * x)) *
            ((legendre k.val).eval x * Real.sin (ω * x))) +
          b j * d k * (((legendre j.val).eval x * Real.sin (ω * x)) *
            ((legendre k.val).eval x * Real.sin (ω * x))))) =
      ∑ k : Fin (M + 1),
        (a j * oscM2 ω j.val k.val * d k + a j * oscM3 ω j.val k.val * c k +
          b j * oscM2 ω j.val k.val * c k + b j * oscM4 ω j.val k.val * d k) := by
    intro j
    rw [intervalIntegral.integral_finsetSum fun k _ ↦
      (by fun_prop : Continuous _).intervalIntegrable (-1) 1]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_add_four (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      ← oscInner_def, ← oscInner_def, ← oscInner_def, ← oscM2_def, ← oscM3_def, ← oscM4_def]
    ring
  simp_rw [hinner]
  simp only [dotProduct, Matrix.mulVec, oscMatrixM2_apply, oscMatrixM3_apply, oscMatrixM4_apply,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- Expresses `oscMatrixM2` directly via the constructive skew-diagonal evaluator `skewDiagM5M6`. -/
theorem oscMatrixM2_eq_skewDiagM5M6 {ω : ℝ} (hω : ω ≠ 0) (R C : ℕ) :
    oscMatrixM2 ω R C = Matrix.of fun i l ↦ (skewDiagM5M6 ω i.val l.val).2 / 2 := by
  ext i l; simp [oscM2_eq, skewDiagM5M6_eq hω]

/-- Expresses `oscMatrixM3` directly via `oscM1` and `skewDiagM5M6`. -/
theorem oscMatrixM3_eq_skewDiagM5M6 {ω : ℝ} (hω : ω ≠ 0) (R C : ℕ) :
    oscMatrixM3 ω R C =
      Matrix.of fun i l ↦ oscM1 i.val l.val / 2 + (skewDiagM5M6 ω i.val l.val).1 / 2 := by
  ext i l; simp [oscM3_eq, skewDiagM5M6_eq hω]

/-- Expresses `oscMatrixM4` directly via `oscM1` and `skewDiagM5M6`. -/
theorem oscMatrixM4_eq_skewDiagM5M6 {ω : ℝ} (hω : ω ≠ 0) (R C : ℕ) :
    oscMatrixM4 ω R C =
      Matrix.of fun i l ↦ oscM1 i.val l.val / 2 - (skewDiagM5M6 ω i.val l.val).1 / 2 := by
  ext i l; simp [oscM4_eq, skewDiagM5M6_eq hω]

/-- Every `oscLegendreSeries ω a b` belongs to `oscTrigSpan ω N`. -/
theorem oscLegendreSeries_mem_oscTrigSpan (ω : ℝ) {N : ℕ} (a b : Fin (N + 1) → ℝ) :
    oscLegendreSeries ω a b ∈ oscTrigSpan ω N := by
  have heq : oscLegendreSeries ω a b =
      ∑ k : Fin (N + 1), (a k • legendreTrigFun ω (2 * k.val) +
        b k • legendreTrigFun ω (2 * k.val + 1)) := by
    ext x
    simp only [oscLegendreSeries_apply, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      legendreTrigFun_two_mul, legendreTrigFun_two_mul_add_one]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [heq]
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.add_mem _
    (Submodule.smul_mem _ _ (legendreTrigFun_mem_oscTrigSpan ω (by omega)))
    (Submodule.smul_mem _ _ (legendreTrigFun_mem_oscTrigSpan ω (by omega)))

/-- Cosine Legendre coefficient vector of $f \in \mathrm{oscTrigSpan}\,\omega\,N$ extracted from
`legendreTrigBasis`. -/
def oscLegendreCosCoeffs {ω : ℝ} (hω : ω ≠ 0) {N : ℕ} (f : ℝ → ℝ) (hf : f ∈ oscTrigSpan ω N)
    (k : Fin (N + 1)) : ℝ :=
  (legendreTrigBasis hω N).repr ⟨f, hf⟩ ⟨2 * k.val, by omega⟩

/-- Sine Legendre coefficient vector of $f \in \mathrm{oscTrigSpan}\,\omega\,N$ extracted from
`legendreTrigBasis`. -/
def oscLegendreSinCoeffs {ω : ℝ} (hω : ω ≠ 0) {N : ℕ} (f : ℝ → ℝ) (hf : f ∈ oscTrigSpan ω N)
    (k : Fin (N + 1)) : ℝ :=
  (legendreTrigBasis hω N).repr ⟨f, hf⟩ ⟨2 * k.val + 1, by omega⟩

lemma oscLegendreCosCoeffs_def {ω : ℝ} (hω : ω ≠ 0) {N : ℕ} (f : ℝ → ℝ)
    (hf : f ∈ oscTrigSpan ω N) :
    oscLegendreCosCoeffs hω f hf =
      fun k ↦ (legendreTrigBasis hω N).repr ⟨f, hf⟩ ⟨2 * k.val, by omega⟩ := by rfl

lemma oscLegendreSinCoeffs_def {ω : ℝ} (hω : ω ≠ 0) {N : ℕ} (f : ℝ → ℝ)
    (hf : f ∈ oscTrigSpan ω N) :
    oscLegendreSinCoeffs hω f hf =
      fun k ↦ (legendreTrigBasis hω N).repr ⟨f, hf⟩ ⟨2 * k.val + 1, by omega⟩ := by rfl

@[simp, grind =]
lemma oscLegendreCosCoeffs_apply {ω : ℝ} (hω : ω ≠ 0) {N : ℕ} (f : ℝ → ℝ)
    (hf : f ∈ oscTrigSpan ω N) (k : Fin (N + 1)) :
    oscLegendreCosCoeffs hω f hf k =
      (legendreTrigBasis hω N).repr ⟨f, hf⟩ ⟨2 * k.val, by omega⟩ := by rfl

@[simp, grind =]
lemma oscLegendreSinCoeffs_apply {ω : ℝ} (hω : ω ≠ 0) {N : ℕ} (f : ℝ → ℝ)
    (hf : f ∈ oscTrigSpan ω N) (k : Fin (N + 1)) :
    oscLegendreSinCoeffs hω f hf k =
      (legendreTrigBasis hω N).repr ⟨f, hf⟩ ⟨2 * k.val + 1, by omega⟩ := by rfl

/-- Reconstruction of any $f \in \mathrm{oscTrigSpan}\,\omega\,N$ as `oscLegendreSeries` from its
`legendreTrigBasis` coordinates. -/
theorem oscLegendreSeries_oscLegendreCoeffs {ω : ℝ} (hω : ω ≠ 0) {N : ℕ} (f : ℝ → ℝ)
    (hf : f ∈ oscTrigSpan ω N) :
    oscLegendreSeries ω (oscLegendreCosCoeffs hω f hf) (oscLegendreSinCoeffs hω f hf) = f := by
  have hcoe := congr_arg (oscTrigSpan ω N).subtype ((legendreTrigBasis hω N).sum_repr ⟨f, hf⟩)
  simp only [Submodule.coe_subtype, Submodule.coe_sum, SetLike.val_smul,
    coe_legendreTrigBasis] at hcoe
  ext x; have hx := congr_fun hcoe x; rw [Finset.sum_apply, sum_fin_two_mul] at hx
  refine Eq.trans ?_ hx; rw [oscLegendreSeries_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, oscLegendreCosCoeffs_apply, oscLegendreSinCoeffs_apply,
    legendreTrigFun_two_mul, legendreTrigFun_two_mul_add_one]
  ring

/-- Injectivity of `oscLegendreSeries ω` for $\omega \ne 0$. -/
theorem oscLegendreSeries_eq_iff {ω : ℝ} (hω : ω ≠ 0) {N : ℕ} (a b a' b' : Fin (N + 1) → ℝ) :
    oscLegendreSeries ω a b = oscLegendreSeries ω a' b' ↔ a = a' ∧ b = b' := by
  constructor
  · intro heq
    let g : Fin (2 * (N + 1)) → ℝ := fun i ↦
      if i.val % 2 = 0 then a ⟨i.val / 2, by omega⟩ - a' ⟨i.val / 2, by omega⟩
      else b ⟨i.val / 2, by omega⟩ - b' ⟨i.val / 2, by omega⟩
    have hzero : ∑ i : Fin (2 * (N + 1)), g i • legendreTrigBasis hω N i = 0 := by
      apply Subtype.ext; ext x
      simp only [Submodule.coe_sum, SetLike.val_smul, coe_legendreTrigBasis, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Submodule.coe_zero, Pi.zero_apply]
      rw [sum_fin_two_mul]
      have hx : oscLegendreSeries ω a b x - oscLegendreSeries ω a' b' x = 0 := by rw [heq, sub_self]
      refine Eq.trans ?_ hx
      rw [oscLegendreSeries_apply, oscLegendreSeries_apply, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hmod : (2 * k.val + 1) % 2 ≠ 0 := by omega
      have hdiv : (2 * k.val + 1) / 2 = k.val := by omega
      simp only [g, Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right _ (by norm_num : 0 < 2),
        hmod, hdiv, legendreTrigFun_two_mul, legendreTrigFun_two_mul_add_one]; ring
    have hg := Fintype.linearIndependent_iff.mp (legendreTrigBasis hω N).linearIndependent g hzero
    constructor
    · ext k; refine sub_eq_zero.mp ?_
      simpa [g, Nat.mul_mod_right, Nat.mul_div_right _ (by norm_num : 0 < 2)] using
        hg ⟨2 * k.val, by omega⟩
    · ext k; refine sub_eq_zero.mp ?_
      have hmod : (2 * k.val + 1) % 2 ≠ 0 := by omega
      have hdiv : (2 * k.val + 1) / 2 = k.val := by omega
      simpa [g, hmod, hdiv] using hg ⟨2 * k.val + 1, by omega⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- Unique Legendre-trigonometric coordinate representation for every
$f \in \mathrm{oscTrigSpan}\,\omega\,N$ whenever $\omega \ne 0$. -/
theorem existsUnique_oscLegendreSeries {ω : ℝ} (hω : ω ≠ 0) {N : ℕ} {f : ℝ → ℝ}
    (hf : f ∈ oscTrigSpan ω N) :
    ∃! ab : (Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ), oscLegendreSeries ω ab.1 ab.2 = f := by
  refine ⟨(oscLegendreCosCoeffs hω f hf, oscLegendreSinCoeffs hω f hf),
    oscLegendreSeries_oscLegendreCoeffs hω f hf, ?_⟩
  rintro ⟨a, b⟩ hab; rw [← oscLegendreSeries_oscLegendreCoeffs hω f hf] at hab
  obtain ⟨ha, hb⟩ := (oscLegendreSeries_eq_iff hω a b _ _).mp hab
  exact Prod.ext ha hb

private lemma degree_X_mul_lt_succ {P : ℝ[X]} {k N : ℕ} (hdeg : P.degree < (k : WithBot ℕ))
    (hk : k + 1 ≤ N) : (X * P).degree < ((N + 1 : ℕ) : WithBot ℕ) := by
  by_cases hP : P = 0
  · simp [hP]
  · refine (degree_mul_le X P).trans_lt ?_
    rw [degree_eq_natDegree hP] at hdeg
    have hlt : P.natDegree < k := Nat.cast_lt.mp hdeg
    rw [degree_X, degree_eq_natDegree hP, show (1 : WithBot ℕ) + P.natDegree =
      (((P.natDegree + 1 : ℕ) : WithBot ℕ)) by push_cast; ring, Nat.cast_lt]
    omega

/-- Multiplication by `x` maps `oscBasisP ω k` into `oscTrigSpan ω N` for `k + 1 ≤ N`. -/
theorem mul_id_oscBasisP_mem_oscTrigSpan (ω : ℝ) {k N : ℕ} (hk : k + 1 ≤ N) :
    (fun x ↦ x * oscBasisP ω k x) ∈ oscTrigSpan ω N := by
  rw [show (fun x ↦ x * oscBasisP ω k x) =
      oscPolyTrig ω (X * oscPolyPA ω k) (X * oscPolyPB ω k) by
    rw [oscBasisP_eq_oscPolyTrig]; ext x; exact (oscPolyTrig_X_mul ω _ _ x).symm]
  refine (mem_oscTrigSpan_iff ω N _).mpr ⟨X * oscPolyPA ω k, X * oscPolyPB ω k, ?_,
    degree_X_mul_lt_succ (degree_oscPolyPB_lt ω k) hk, rfl⟩
  have hmon := monic_X.mul (oscPolyPA_monic ω k)
  rw [degree_eq_natDegree hmon.ne_zero, monic_X.natDegree_mul' (oscPolyPA_monic ω k).ne_zero,
    natDegree_X, natDegree_oscPolyPA, Nat.cast_lt]; omega

/-- Multiplication by `x` maps `oscBasisQ ω k` into `oscTrigSpan ω N` for `k + 1 ≤ N`. -/
theorem mul_id_oscBasisQ_mem_oscTrigSpan (ω : ℝ) {k N : ℕ} (hk : k + 1 ≤ N) :
    (fun x ↦ x * oscBasisQ ω k x) ∈ oscTrigSpan ω N := by
  rw [show (fun x ↦ x * oscBasisQ ω k x) =
      oscPolyTrig ω (X * oscPolyQD ω k) (X * oscPolyQC ω k) by
    rw [oscBasisQ_eq_oscPolyTrig]; ext x; exact (oscPolyTrig_X_mul ω _ _ x).symm]
  refine (mem_oscTrigSpan_iff ω N _).mpr ⟨X * oscPolyQD ω k, X * oscPolyQC ω k,
    degree_X_mul_lt_succ (degree_oscPolyQD_lt ω k) hk, ?_, rfl⟩
  have hmon := monic_X.mul (oscPolyQC_monic ω k)
  rw [degree_eq_natDegree hmon.ne_zero, monic_X.natDegree_mul' (oscPolyQC_monic ω k).ne_zero,
    natDegree_X, natDegree_oscPolyQC, Nat.cast_lt]; omega

/-- Bilinear evaluation of `oscInner f g` for arbitrary $f \in \mathrm{oscTrigSpan}\,\omega\,N$ and
$g \in \mathrm{oscTrigSpan}\,\omega\,M$ via their `legendreTrigBasis` coordinates and the moment
matrices `oscMatrixM2`--`oscMatrixM4`. -/
theorem oscInner_mem_oscTrigSpan_eq {ω : ℝ} (hω : ω ≠ 0) {N M : ℕ}
    {f g : ℝ → ℝ} (hf : f ∈ oscTrigSpan ω N) (hg : g ∈ oscTrigSpan ω M) :
    oscInner f g =
      dotProduct (oscLegendreCosCoeffs hω f hf)
          (oscMatrixM2 ω (N + 1) (M + 1) *ᵥ oscLegendreSinCoeffs hω g hg) +
        dotProduct (oscLegendreCosCoeffs hω f hf)
          (oscMatrixM3 ω (N + 1) (M + 1) *ᵥ oscLegendreCosCoeffs hω g hg) +
        dotProduct (oscLegendreSinCoeffs hω f hf)
          (oscMatrixM2 ω (N + 1) (M + 1) *ᵥ oscLegendreCosCoeffs hω g hg) +
        dotProduct (oscLegendreSinCoeffs hω f hf)
          (oscMatrixM4 ω (N + 1) (M + 1) *ᵥ oscLegendreSinCoeffs hω g hg) := by
  conv_lhs =>
    rw [← oscLegendreSeries_oscLegendreCoeffs hω f hf,
      ← oscLegendreSeries_oscLegendreCoeffs hω g hg]
  exact oscInner_oscLegendreSeries ω _ _ _ _

/-- Computation of the four inner products $\langle x p_{m+1}, q_{m+1} \rangle$,
$\langle q_{m+1}, q_{m+1} \rangle$, $\langle x p_{m+1}, p_m \rangle$, and
$\langle p_m, p_m \rangle$ in the paired three-term recurrence for `oscBasisP` from
`legendreTrigBasis` coordinates and `skewDiagM5M6` moment matrices. -/
theorem oscBasisP_recurrence_inner_eq {ω : ℝ} (hω : ω ≠ 0) (m : ℕ) :
    let hxp := mul_id_oscBasisP_mem_oscTrigSpan ω (k := m + 1) (N := m + 2) le_rfl
    let hqm1 := oscBasisQ_mem_oscTrigSpan ω (k := m + 1) (N := m + 1) le_rfl
    let hpm := oscBasisP_mem_oscTrigSpan ω (k := m) (N := m) le_rfl
    oscInner (fun x ↦ x * oscBasisP ω (m + 1) x) (oscBasisQ ω (m + 1)) =
      dotProduct (oscLegendreCosCoeffs hω _ hxp)
          (oscMatrixM2 ω (m + 3) (m + 2) *ᵥ oscLegendreSinCoeffs hω _ hqm1) +
        dotProduct (oscLegendreCosCoeffs hω _ hxp)
          (oscMatrixM3 ω (m + 3) (m + 2) *ᵥ oscLegendreCosCoeffs hω _ hqm1) +
        dotProduct (oscLegendreSinCoeffs hω _ hxp)
          (oscMatrixM2 ω (m + 3) (m + 2) *ᵥ oscLegendreCosCoeffs hω _ hqm1) +
        dotProduct (oscLegendreSinCoeffs hω _ hxp)
          (oscMatrixM4 ω (m + 3) (m + 2) *ᵥ oscLegendreSinCoeffs hω _ hqm1) ∧
    oscInner (oscBasisQ ω (m + 1)) (oscBasisQ ω (m + 1)) =
      dotProduct (oscLegendreCosCoeffs hω _ hqm1)
          (oscMatrixM2 ω (m + 2) (m + 2) *ᵥ oscLegendreSinCoeffs hω _ hqm1) +
        dotProduct (oscLegendreCosCoeffs hω _ hqm1)
          (oscMatrixM3 ω (m + 2) (m + 2) *ᵥ oscLegendreCosCoeffs hω _ hqm1) +
        dotProduct (oscLegendreSinCoeffs hω _ hqm1)
          (oscMatrixM2 ω (m + 2) (m + 2) *ᵥ oscLegendreCosCoeffs hω _ hqm1) +
        dotProduct (oscLegendreSinCoeffs hω _ hqm1)
          (oscMatrixM4 ω (m + 2) (m + 2) *ᵥ oscLegendreSinCoeffs hω _ hqm1) ∧
    oscInner (fun x ↦ x * oscBasisP ω (m + 1) x) (oscBasisP ω m) =
      dotProduct (oscLegendreCosCoeffs hω _ hxp)
          (oscMatrixM2 ω (m + 3) (m + 1) *ᵥ oscLegendreSinCoeffs hω _ hpm) +
        dotProduct (oscLegendreCosCoeffs hω _ hxp)
          (oscMatrixM3 ω (m + 3) (m + 1) *ᵥ oscLegendreCosCoeffs hω _ hpm) +
        dotProduct (oscLegendreSinCoeffs hω _ hxp)
          (oscMatrixM2 ω (m + 3) (m + 1) *ᵥ oscLegendreCosCoeffs hω _ hpm) +
        dotProduct (oscLegendreSinCoeffs hω _ hxp)
          (oscMatrixM4 ω (m + 3) (m + 1) *ᵥ oscLegendreSinCoeffs hω _ hpm) ∧
    oscInner (oscBasisP ω m) (oscBasisP ω m) =
      dotProduct (oscLegendreCosCoeffs hω _ hpm)
          (oscMatrixM2 ω (m + 1) (m + 1) *ᵥ oscLegendreSinCoeffs hω _ hpm) +
        dotProduct (oscLegendreCosCoeffs hω _ hpm)
          (oscMatrixM3 ω (m + 1) (m + 1) *ᵥ oscLegendreCosCoeffs hω _ hpm) +
        dotProduct (oscLegendreSinCoeffs hω _ hpm)
          (oscMatrixM2 ω (m + 1) (m + 1) *ᵥ oscLegendreCosCoeffs hω _ hpm) +
        dotProduct (oscLegendreSinCoeffs hω _ hpm)
          (oscMatrixM4 ω (m + 1) (m + 1) *ᵥ oscLegendreSinCoeffs hω _ hpm) := by
  intro hxp hqm1 hpm
  exact ⟨oscInner_mem_oscTrigSpan_eq hω hxp hqm1, oscInner_mem_oscTrigSpan_eq hω hqm1 hqm1,
    oscInner_mem_oscTrigSpan_eq hω hxp hpm, oscInner_mem_oscTrigSpan_eq hω hpm hpm⟩

/-- Computation of the four inner products $\langle x q_{m+1}, p_{m+1} \rangle$,
$\langle p_{m+1}, p_{m+1} \rangle$, $\langle x q_{m+1}, q_m \rangle$, and
$\langle q_m, q_m \rangle$ in the paired three-term recurrence for `oscBasisQ` from
`legendreTrigBasis` coordinates and `skewDiagM5M6` moment matrices. -/
theorem oscBasisQ_recurrence_inner_eq {ω : ℝ} (hω : ω ≠ 0) (m : ℕ) :
    let hxq := mul_id_oscBasisQ_mem_oscTrigSpan ω (k := m + 1) (N := m + 2) le_rfl
    let hpm1 := oscBasisP_mem_oscTrigSpan ω (k := m + 1) (N := m + 1) le_rfl
    let hqm := oscBasisQ_mem_oscTrigSpan ω (k := m) (N := m) le_rfl
    oscInner (fun x ↦ x * oscBasisQ ω (m + 1) x) (oscBasisP ω (m + 1)) =
      dotProduct (oscLegendreCosCoeffs hω _ hxq)
          (oscMatrixM2 ω (m + 3) (m + 2) *ᵥ oscLegendreSinCoeffs hω _ hpm1) +
        dotProduct (oscLegendreCosCoeffs hω _ hxq)
          (oscMatrixM3 ω (m + 3) (m + 2) *ᵥ oscLegendreCosCoeffs hω _ hpm1) +
        dotProduct (oscLegendreSinCoeffs hω _ hxq)
          (oscMatrixM2 ω (m + 3) (m + 2) *ᵥ oscLegendreCosCoeffs hω _ hpm1) +
        dotProduct (oscLegendreSinCoeffs hω _ hxq)
          (oscMatrixM4 ω (m + 3) (m + 2) *ᵥ oscLegendreSinCoeffs hω _ hpm1) ∧
    oscInner (oscBasisP ω (m + 1)) (oscBasisP ω (m + 1)) =
      dotProduct (oscLegendreCosCoeffs hω _ hpm1)
          (oscMatrixM2 ω (m + 2) (m + 2) *ᵥ oscLegendreSinCoeffs hω _ hpm1) +
        dotProduct (oscLegendreCosCoeffs hω _ hpm1)
          (oscMatrixM3 ω (m + 2) (m + 2) *ᵥ oscLegendreCosCoeffs hω _ hpm1) +
        dotProduct (oscLegendreSinCoeffs hω _ hpm1)
          (oscMatrixM2 ω (m + 2) (m + 2) *ᵥ oscLegendreCosCoeffs hω _ hpm1) +
        dotProduct (oscLegendreSinCoeffs hω _ hpm1)
          (oscMatrixM4 ω (m + 2) (m + 2) *ᵥ oscLegendreSinCoeffs hω _ hpm1) ∧
    oscInner (fun x ↦ x * oscBasisQ ω (m + 1) x) (oscBasisQ ω m) =
      dotProduct (oscLegendreCosCoeffs hω _ hxq)
          (oscMatrixM2 ω (m + 3) (m + 1) *ᵥ oscLegendreSinCoeffs hω _ hqm) +
        dotProduct (oscLegendreCosCoeffs hω _ hxq)
          (oscMatrixM3 ω (m + 3) (m + 1) *ᵥ oscLegendreCosCoeffs hω _ hqm) +
        dotProduct (oscLegendreSinCoeffs hω _ hxq)
          (oscMatrixM2 ω (m + 3) (m + 1) *ᵥ oscLegendreCosCoeffs hω _ hqm) +
        dotProduct (oscLegendreSinCoeffs hω _ hxq)
          (oscMatrixM4 ω (m + 3) (m + 1) *ᵥ oscLegendreSinCoeffs hω _ hqm) ∧
    oscInner (oscBasisQ ω m) (oscBasisQ ω m) =
      dotProduct (oscLegendreCosCoeffs hω _ hqm)
          (oscMatrixM2 ω (m + 1) (m + 1) *ᵥ oscLegendreSinCoeffs hω _ hqm) +
        dotProduct (oscLegendreCosCoeffs hω _ hqm)
          (oscMatrixM3 ω (m + 1) (m + 1) *ᵥ oscLegendreCosCoeffs hω _ hqm) +
        dotProduct (oscLegendreSinCoeffs hω _ hqm)
          (oscMatrixM2 ω (m + 1) (m + 1) *ᵥ oscLegendreCosCoeffs hω _ hqm) +
        dotProduct (oscLegendreSinCoeffs hω _ hqm)
          (oscMatrixM4 ω (m + 1) (m + 1) *ᵥ oscLegendreSinCoeffs hω _ hqm) := by
  intro hxq hpm1 hqm
  exact ⟨oscInner_mem_oscTrigSpan_eq hω hxq hpm1, oscInner_mem_oscTrigSpan_eq hω hpm1 hpm1,
    oscInner_mem_oscTrigSpan_eq hω hxq hqm, oscInner_mem_oscTrigSpan_eq hω hqm hqm⟩

/-- Exact row-sum identity for the homogeneous skew-diagonal step at `(j, k)` when $\omega \ne 0$:
the sum of absolute coupling weights equals $\frac{j(j + 1) + k(k + 1)}{4|\omega|}$. -/
theorem skewDiag_weight_sum_eq {ω : ℝ} (hω : ω ≠ 0) (j k : ℕ) :
    (1 / (2 * |ω|)) *
        (∑ l ∈ Finset.range ((j + 1) / 2), (2 * ((j - 1 - 2 * l : ℕ) : ℝ) + 1) +
          ∑ l ∈ Finset.range ((k + 1) / 2), (2 * ((k - 1 - 2 * l : ℕ) : ℝ) + 1)) =
      ((j : ℝ) * (j + 1) + (k : ℝ) * (k + 1)) / (4 * |ω|) := by
  rw [sum_legendre_deriv_weights j, sum_legendre_deriv_weights k]
  have habs : |ω| ≠ 0 := abs_ne_zero.mpr hω
  field_simp [habs]; ring

private def skewDiagHom (ω : ℝ) (M : ℕ → ℕ → ℝ) (j k : ℕ) : ℝ :=
  (1 / (2 * ω)) * ∑ l ∈ Finset.range ((j + 1) / 2),
      (2 * ((j - 1 - 2 * l : ℕ) : ℝ) + 1) * M (j - 1 - 2 * l) k +
    (1 / (2 * ω)) * ∑ l ∈ Finset.range ((k + 1) / 2),
      (2 * ((k - 1 - 2 * l : ℕ) : ℝ) + 1) * M j (k - 1 - 2 * l)

private lemma abs_sum_legendre_deriv_sub_le (n : ℕ) (f : ℕ → ℝ) (B : ℝ)
    (hf : ∀ l < (n + 1) / 2, |f (n - 1 - 2 * l)| ≤ B) :
    |∑ l ∈ Finset.range ((n + 1) / 2),
        (2 * ((n - 1 - 2 * l : ℕ) : ℝ) + 1) * f (n - 1 - 2 * l)| ≤
      (∑ l ∈ Finset.range ((n + 1) / 2), (2 * ((n - 1 - 2 * l : ℕ) : ℝ) + 1)) * B := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun l hl ↦ ?_
  have hw : 0 ≤ 2 * ((n - 1 - 2 * l : ℕ) : ℝ) + 1 := by positivity
  rw [abs_mul, abs_of_nonneg hw]
  exact mul_le_mul_of_nonneg_left (hf l (Finset.mem_range.mp hl)) hw

private lemma abs_skewDiagHom_sub_le {ω B : ℝ} (hω : ω ≠ 0)
    (M' M : ℕ → ℕ → ℝ) (j k : ℕ)
    (hsub : ∀ r s : ℕ, r + s < j + k → r ≤ j → s ≤ k → |M' r s - M r s| ≤ B) :
    |skewDiagHom ω M' j k - skewDiagHom ω M j k| ≤
      (((j : ℝ) * (j + 1) + (k : ℝ) * (k + 1)) / (4 * |ω|)) * B := by
  have hrew : skewDiagHom ω M' j k - skewDiagHom ω M j k =
      (1 / (2 * ω)) * (∑ l ∈ Finset.range ((j + 1) / 2),
          (2 * ((j - 1 - 2 * l : ℕ) : ℝ) + 1) * (M' (j - 1 - 2 * l) k - M (j - 1 - 2 * l) k) +
        ∑ l ∈ Finset.range ((k + 1) / 2),
          (2 * ((k - 1 - 2 * l : ℕ) : ℝ) + 1) * (M' j (k - 1 - 2 * l) - M j (k - 1 - 2 * l))) := by
    dsimp only [skewDiagHom]; simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
  rw [hrew, abs_mul, abs_div, abs_one, abs_mul, Nat.abs_ofNat]
  have hsumJ := abs_sum_legendre_deriv_sub_le j (fun r ↦ M' r k - M r k) B fun l hl ↦
    hsub (j - 1 - 2 * l) k (by omega) (by omega) le_rfl
  have hsumK := abs_sum_legendre_deriv_sub_le k (fun s ↦ M' j s - M j s) B fun l hl ↦
    hsub j (k - 1 - 2 * l) (by omega) le_rfl (by omega)
  refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hsumJ hsumK))
    (by positivity)).trans_eq ?_
  rw [← add_mul, ← mul_assoc, skewDiag_weight_sum_eq hω j k]

/-- Non-amplifying perturbation stability of the skew-diagonal recurrence: if
$N(N + 1) \le 2|\omega|\rho$ with $\rho < 1$ and $\omega \ne 0$, any perturbed pair of tables
`(M5', M6')` satisfying the recurrence on $j, k \le N$ up to pointwise defect $\le \varepsilon$
satisfies $\max(|M5'_{j,k} - M5_{j,k}|, |M6'_{j,k} - M6_{j,k}|) \le \varepsilon / (1 - \rho)$ for
all $j, k \le N$. -/
theorem skewDiag_perturbation_bound {ω ρ ε : ℝ} {N : ℕ} (hω : ω ≠ 0) (hρ1 : ρ < 1)
    (hN : (N : ℝ) * (N + 1) ≤ 2 * |ω| * ρ) (M5' M6' : ℕ → ℕ → ℝ)
    (hdef5 : ∀ j ≤ N, ∀ k ≤ N,
      |M5' j k -
        (((1 + (-1 : ℝ) ^ (j + k)) * Real.sin (2 * ω)) / (2 * ω) -
          (1 / (2 * ω)) * ∑ l ∈ Finset.range ((j + 1) / 2),
            (2 * ((j - 1 - 2 * l : ℕ) : ℝ) + 1) * M6' (j - 1 - 2 * l) k -
          (1 / (2 * ω)) * ∑ l ∈ Finset.range ((k + 1) / 2),
            (2 * ((k - 1 - 2 * l : ℕ) : ℝ) + 1) * M6' j (k - 1 - 2 * l))| ≤ ε)
    (hdef6 : ∀ j ≤ N, ∀ k ≤ N,
      |M6' j k -
        (((-1 + (-1 : ℝ) ^ (j + k)) * Real.cos (2 * ω)) / (2 * ω) +
          (1 / (2 * ω)) * ∑ l ∈ Finset.range ((j + 1) / 2),
            (2 * ((j - 1 - 2 * l : ℕ) : ℝ) + 1) * M5' (j - 1 - 2 * l) k +
          (1 / (2 * ω)) * ∑ l ∈ Finset.range ((k + 1) / 2),
            (2 * ((k - 1 - 2 * l : ℕ) : ℝ) + 1) * M5' j (k - 1 - 2 * l))| ≤ ε) :
    ∀ j ≤ N, ∀ k ≤ N,
      max |M5' j k - oscM5 ω j k| |M6' j k - oscM6 ω j k| ≤ ε / (1 - ρ) := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hdef5 0 (Nat.zero_le N) 0 (Nat.zero_le N))
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hB : 0 ≤ ε / (1 - ρ) := div_nonneg hε h1ρ.le
  have hω_pos : 0 < |ω| := abs_pos.mpr hω
  have hind : ∀ s : ℕ, ∀ j ≤ N, ∀ k ≤ N, j + k = s →
      max |M5' j k - oscM5 ω j k| |M6' j k - oscM6 ω j k| ≤ ε / (1 - ρ) := by
    intro s; induction s using Nat.strong_induction_on with
    | ind s ih =>
      intro j hj k hk hjk
      have hjk_le : ((j : ℝ) * (j + 1) + (k : ℝ) * (k + 1)) / (4 * |ω|) ≤ ρ := by
        have hjN : (j : ℝ) ≤ N := Nat.cast_le.mpr hj
        have hkN : (k : ℝ) ≤ N := Nat.cast_le.mpr hk
        have hj_prod : (j : ℝ) * (j + 1) ≤ (N : ℝ) * (N + 1) :=
          mul_le_mul hjN (by linarith) (by positivity) (by positivity)
        have hk_prod : (k : ℝ) * (k + 1) ≤ (N : ℝ) * (N + 1) :=
          mul_le_mul hkN (by linarith) (by positivity) (by positivity)
        rw [div_le_iff₀ (by positivity)]; linarith
      have hstep : ε + (((j : ℝ) * (j + 1) + (k : ℝ) * (k + 1)) / (4 * |ω|)) * (ε / (1 - ρ)) ≤
          ε / (1 - ρ) := by
        have hmul := mul_le_mul_of_nonneg_right hjk_le hB
        have heq : ε + ρ * (ε / (1 - ρ)) = ε / (1 - ρ) := by field_simp [h1ρ.ne']; ring
        linarith
      refine max_le ?_ ?_
      · have hsplit : M5' j k - oscM5 ω j k =
            (M5' j k - (((1 + (-1 : ℝ) ^ (j + k)) * Real.sin (2 * ω)) / (2 * ω) -
              (1 / (2 * ω)) * ∑ l ∈ Finset.range ((j + 1) / 2),
                (2 * ((j - 1 - 2 * l : ℕ) : ℝ) + 1) * M6' (j - 1 - 2 * l) k -
              (1 / (2 * ω)) * ∑ l ∈ Finset.range ((k + 1) / 2),
                (2 * ((k - 1 - 2 * l : ℕ) : ℝ) + 1) * M6' j (k - 1 - 2 * l))) -
            (skewDiagHom ω M6' j k - skewDiagHom ω (oscM6 ω) j k) := by
          rw [oscM5_eq hω j k, skewDiagHom, skewDiagHom]; ring
        rw [hsplit]
        exact (abs_sub _ _).trans ((add_le_add (hdef5 j hj k hk)
          (abs_skewDiagHom_sub_le hω M6' (oscM6 ω) j k fun r t _ hrj htk ↦
            (le_max_right _ _).trans
              (ih (r + t) (by omega) r (hrj.trans hj) t (htk.trans hk) rfl))).trans hstep)
      · have hsplit : M6' j k - oscM6 ω j k =
            (M6' j k - (((-1 + (-1 : ℝ) ^ (j + k)) * Real.cos (2 * ω)) / (2 * ω) +
              (1 / (2 * ω)) * ∑ l ∈ Finset.range ((j + 1) / 2),
                (2 * ((j - 1 - 2 * l : ℕ) : ℝ) + 1) * M5' (j - 1 - 2 * l) k +
              (1 / (2 * ω)) * ∑ l ∈ Finset.range ((k + 1) / 2),
                (2 * ((k - 1 - 2 * l : ℕ) : ℝ) + 1) * M5' j (k - 1 - 2 * l))) +
            (skewDiagHom ω M5' j k - skewDiagHom ω (oscM5 ω) j k) := by
          rw [oscM6_eq hω j k, skewDiagHom, skewDiagHom]; ring
        rw [hsplit]
        exact (abs_add_le _ _).trans ((add_le_add (hdef6 j hj k hk)
          (abs_skewDiagHom_sub_le hω M5' (oscM5 ω) j k fun r t _ hrj htk ↦
            (le_max_left _ _).trans
              (ih (r + t) (by omega) r (hrj.trans hj) t (htk.trans hk) rfl))).trans hstep)
  exact fun j hj k hk ↦ hind (j + k) j hj k hk rfl

/-- Direct specialization of `skewDiag_perturbation_bound` whenever $N(N + 1) < 2|\omega|$. -/
theorem skewDiag_perturbation_bound_of_lt {ω ε : ℝ} {N : ℕ}
    (hN : (N : ℝ) * (N + 1) < 2 * |ω|) (M5' M6' : ℕ → ℕ → ℝ)
    (hdef5 : ∀ j ≤ N, ∀ k ≤ N,
      |M5' j k -
        (((1 + (-1 : ℝ) ^ (j + k)) * Real.sin (2 * ω)) / (2 * ω) -
          (1 / (2 * ω)) * ∑ l ∈ Finset.range ((j + 1) / 2),
            (2 * ((j - 1 - 2 * l : ℕ) : ℝ) + 1) * M6' (j - 1 - 2 * l) k -
          (1 / (2 * ω)) * ∑ l ∈ Finset.range ((k + 1) / 2),
            (2 * ((k - 1 - 2 * l : ℕ) : ℝ) + 1) * M6' j (k - 1 - 2 * l))| ≤ ε)
    (hdef6 : ∀ j ≤ N, ∀ k ≤ N,
      |M6' j k -
        (((-1 + (-1 : ℝ) ^ (j + k)) * Real.cos (2 * ω)) / (2 * ω) +
          (1 / (2 * ω)) * ∑ l ∈ Finset.range ((j + 1) / 2),
            (2 * ((j - 1 - 2 * l : ℕ) : ℝ) + 1) * M5' (j - 1 - 2 * l) k +
          (1 / (2 * ω)) * ∑ l ∈ Finset.range ((k + 1) / 2),
            (2 * ((k - 1 - 2 * l : ℕ) : ℝ) + 1) * M5' j (k - 1 - 2 * l))| ≤ ε) :
    ∀ j ≤ N, ∀ k ≤ N,
      max |M5' j k - oscM5 ω j k| |M6' j k - oscM6 ω j k| ≤
        (2 * |ω| * ε) / (2 * |ω| - (N : ℝ) * (N + 1)) := by
  have h2ω : 0 < 2 * |ω| := lt_of_le_of_lt (by positivity) hN
  have hω : ω ≠ 0 := abs_pos.mp (by linarith)
  have hN_eq : (N : ℝ) * (N + 1) ≤ 2 * |ω| * (((N : ℝ) * (N + 1)) / (2 * |ω|)) := by
    rw [mul_div_cancel₀ _ h2ω.ne']
  intro j hj k hk
  refine (skewDiag_perturbation_bound hω ((div_lt_one h2ω).mpr hN) hN_eq M5' M6' hdef5 hdef6
    j hj k hk).trans_eq ?_
  have hsub_ne : 2 * |ω| - (N : ℝ) * (N + 1) ≠ 0 := (sub_pos.mpr hN).ne'
  field_simp [h2ω.ne', hsub_ne]

private lemma abs_oscM5_oscM6_le_two (ω : ℝ) (j k : ℕ) :
    |oscM5 ω j k| ≤ 2 ∧ |oscM6 ω j k| ≤ 2 := by
  have hbnd : ∀ (trig : ℝ → ℝ), Continuous trig → (∀ x, |trig x| ≤ 1) →
      |oscInner (fun x ↦ (legendre j).eval x) (fun x ↦ (legendre k).eval x * trig x)| ≤ 2 := by
    intro trig htrig htrig1; rw [oscInner_def]
    refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans ?_
    refine (intervalIntegral.integral_mono_on (by norm_num)
      ((by fun_prop : Continuous fun x : ℝ ↦
        |(legendre j).eval x * ((legendre k).eval x * trig x)|).intervalIntegrable (-1) 1)
      intervalIntegrable_const (g := fun _ ↦ (1 : ℝ)) fun x hx ↦ ?_).trans_eq (by norm_num)
    rw [abs_mul, abs_mul]
    have h1 := abs_legendre_eval_le_one j hx
    have h2 := abs_legendre_eval_le_one k hx
    have h3 := htrig1 x
    have h23 : |(legendre k).eval x| * |trig x| ≤ 1 := by
      nlinarith [abs_nonneg ((legendre k).eval x), abs_nonneg (trig x)]
    nlinarith [abs_nonneg ((legendre j).eval x), abs_nonneg ((legendre k).eval x),
      abs_nonneg (trig x)]
  rw [oscM5_def, oscM6_def]
  exact ⟨hbnd _ (by fun_prop) fun _ ↦ Real.abs_cos_le_one _,
    hbnd _ (by fun_prop) fun _ ↦ Real.abs_sin_le_one _⟩

/-- Quantitative $O((j^2 + k^2) / |\omega|)$ decay bound on `oscM5 ω j k` and `oscM6 ω j k` for all
$\omega \ne 0$ and $j, k \in \mathbb{N}$. -/
theorem max_abs_oscM5_oscM6_le {ω : ℝ} (hω : ω ≠ 0) (j k : ℕ) :
    max |oscM5 ω j k| |oscM6 ω j k| ≤
      (2 + (j : ℝ) * (j + 1) + (k : ℝ) * (k + 1)) / (2 * |ω|) := by
  have hpos : 0 < 2 * |ω| := by positivity
  have hhom6 : |skewDiagHom ω (oscM6 ω) j k| ≤
      (((j : ℝ) * (j + 1) + (k : ℝ) * (k + 1)) / (4 * |ω|)) * 2 := by
    simpa [skewDiagHom] using abs_skewDiagHom_sub_le (B := 2) hω (oscM6 ω)
      (fun _ _ ↦ 0) j k fun r s _ _ _ ↦ by simpa using (abs_oscM5_oscM6_le_two ω r s).2
  have hhom5 : |skewDiagHom ω (oscM5 ω) j k| ≤
      (((j : ℝ) * (j + 1) + (k : ℝ) * (k + 1)) / (4 * |ω|)) * 2 := by
    simpa [skewDiagHom] using abs_skewDiagHom_sub_le (B := 2) hω (oscM5 ω)
      (fun _ _ ↦ 0) j k fun r s _ _ _ ↦ by simpa using (abs_oscM5_oscM6_le_two ω r s).1
  have hbnd : ∀ (s : ℝ) (trig : ℝ), |s| = 1 → |trig| ≤ 1 →
      |((s + (-1 : ℝ) ^ (j + k)) * trig) / (2 * ω)| ≤ 2 / (2 * |ω|) := by
    intro s trig hs htrig
    rw [abs_div, abs_mul, abs_mul, Nat.abs_ofNat]
    refine div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left htrig (abs_nonneg _)).trans ?_)
      hpos.le
    rw [mul_one]
    exact (abs_add_le _ _).trans_eq (by rw [hs, abs_pow, abs_neg, abs_one, one_pow]; norm_num)
  have hcomb : 2 / (2 * |ω|) + (((j : ℝ) * (j + 1) + (k : ℝ) * (k + 1)) / (4 * |ω|)) * 2 =
      (2 + (j : ℝ) * (j + 1) + (k : ℝ) * (k + 1)) / (2 * |ω|) := by
    have habs : |ω| ≠ 0 := abs_ne_zero.mpr hω; field_simp [habs]; ring
  refine max_le ?_ ?_
  · rw [show oscM5 ω j k =
        ((1 + (-1 : ℝ) ^ (j + k)) * Real.sin (2 * ω)) / (2 * ω) - skewDiagHom ω (oscM6 ω) j k by
      rw [oscM5_eq hω j k, skewDiagHom]; ring]
    exact (abs_sub _ _).trans
      ((add_le_add (hbnd 1 _ abs_one (Real.abs_sin_le_one _)) hhom6).trans_eq hcomb)
  · rw [show oscM6 ω j k =
        ((-1 + (-1 : ℝ) ^ (j + k)) * Real.cos (2 * ω)) / (2 * ω) + skewDiagHom ω (oscM5 ω) j k by
      rw [oscM6_eq hω j k, skewDiagHom]; ring]
    exact (abs_add_le _ _).trans
      ((add_le_add (hbnd (-1) _ (by norm_num) (Real.abs_cos_le_one _)) hhom5).trans_eq hcomb)

/-- Concrete non-degenerate witness for `skewDiag_perturbation_bound_of_lt` at $\omega = 6\pi$,
$N = 3$, and $\varepsilon = 1$, perturbing both moment tables by $+1/4$. -/
theorem skewDiag_perturbation_bound_witness :
    let ω : ℝ := 6 * π
    let M5' : ℕ → ℕ → ℝ := fun j k ↦ oscM5 ω j k + 1 / 4
    let M6' : ℕ → ℕ → ℝ := fun j k ↦ oscM6 ω j k + 1 / 4
    ((3 : ℕ) : ℝ) * (3 + 1) < 2 * |ω| ∧
      M5' 0 0 ≠ oscM5 ω 0 0 ∧
      (∀ j : ℕ, j ≤ 3 → ∀ k : ℕ, k ≤ 3 →
        max |M5' j k - oscM5 ω j k| |M6' j k - oscM6 ω j k| ≤
          (2 * |ω| * 1) / (2 * |ω| - ((3 : ℕ) : ℝ) * (3 + 1))) := by
  intro ω M5' M6'
  have hω_pos : 0 < ω := by positivity
  have hω : ω ≠ 0 := hω_pos.ne'
  have hN : ((3 : ℕ) : ℝ) * (3 + 1) < 2 * |ω| := by
    rw [abs_of_pos hω_pos]; norm_num; linarith [Real.two_le_pi]
  have hhom_le : ∀ (M' M : ℕ → ℕ → ℝ), (∀ r s, M' r s = M r s + 1 / 4) →
      ∀ j : ℕ, j ≤ 3 → ∀ k : ℕ, k ≤ 3 →
        |skewDiagHom ω M' j k - skewDiagHom ω M j k| ≤ 1 / 4 := by
    intro M' M hM j hj k hk
    refine (abs_skewDiagHom_sub_le (B := 1 / 4) hω M' M j k fun r s _ _ _ ↦ by
      rw [hM]; norm_num).trans ?_
    have hj' : (j : ℝ) ≤ 3 := Nat.cast_le.mpr hj
    have hk' : (k : ℝ) ≤ 3 := Nat.cast_le.mpr hk
    have hjk : ((j : ℝ) * (j + 1) + (k : ℝ) * (k + 1)) / (4 * |ω|) ≤ 1 := by
      rw [div_le_one (by positivity), abs_of_pos hω_pos]; nlinarith [Real.two_le_pi]
    exact (mul_le_mul_of_nonneg_right hjk (by norm_num)).trans_eq (one_mul _)
  refine ⟨hN, by simp [M5'], skewDiag_perturbation_bound_of_lt hN M5' M6' ?_ ?_⟩ <;>
    intro j hj k hk
  · rw [show M5' j k - _ = (1 / 4 : ℝ) + (skewDiagHom ω M6' j k - skewDiagHom ω (oscM6 ω) j k)
      by dsimp only [M5']; rw [oscM5_eq hω j k, skewDiagHom, skewDiagHom]; ring]
    have hhom := hhom_le M6' (oscM6 ω) (fun _ _ ↦ rfl) j hj k hk
    exact (abs_add_le _ _).trans (by linarith [show |(1 / 4 : ℝ)| = 1 / 4 by norm_num])
  · rw [show M6' j k - _ = (1 / 4 : ℝ) - (skewDiagHom ω M5' j k - skewDiagHom ω (oscM5 ω) j k)
      by dsimp only [M6']; rw [oscM6_eq hω j k, skewDiagHom, skewDiagHom]; ring]
    have hhom := hhom_le M5' (oscM5 ω) (fun _ _ ↦ rfl) j hj k hk
    exact (abs_sub _ _).trans (by linarith [show |(1 / 4 : ℝ)| = 1 / 4 by norm_num])

/-- End-to-end bilinear inner product formula expressing `oscInner` on finite Legendre-trigonometric
series directly via `oscM1` and the constructive skew-diagonal evaluator `skewDiagM5M6`. -/
theorem oscInner_oscLegendreSeries_eq_skewDiag {ω : ℝ} (hω : ω ≠ 0) {N M : ℕ}
    (a b : Fin (N + 1) → ℝ) (c d : Fin (M + 1) → ℝ) :
    oscInner (oscLegendreSeries ω a b) (oscLegendreSeries ω c d) =
      dotProduct a ((Matrix.of fun i l ↦ (skewDiagM5M6 ω i.val l.val).2 / 2) *ᵥ d) +
        dotProduct a ((Matrix.of fun i l ↦
          oscM1 i.val l.val / 2 + (skewDiagM5M6 ω i.val l.val).1 / 2) *ᵥ c) +
        dotProduct b ((Matrix.of fun i l ↦ (skewDiagM5M6 ω i.val l.val).2 / 2) *ᵥ c) +
        dotProduct b ((Matrix.of fun i l ↦
          oscM1 i.val l.val / 2 - (skewDiagM5M6 ω i.val l.val).1 / 2) *ᵥ d) := by
  rw [oscInner_oscLegendreSeries, oscMatrixM2_eq_skewDiagM5M6 hω,
    oscMatrixM3_eq_skewDiagM5M6 hω, oscMatrixM4_eq_skewDiagM5M6 hω]

/-- Direct existential joint-hypothesis non-vacuity witness for `skewDiag_perturbation_bound` at
$\omega = 6\pi$, $\rho = 1/2$, $\varepsilon = 1$, $N = 3$, and $+1/4$ table perturbations. -/
theorem skewDiag_perturbation_bound_witness_general :
    ∃ (ω ρ ε : ℝ) (N : ℕ) (M5' M6' : ℕ → ℕ → ℝ),
      ω ≠ 0 ∧ ρ < 1 ∧ (N : ℝ) * (N + 1) ≤ 2 * |ω| * ρ ∧ N = 3 ∧
      M5' 0 0 ≠ oscM5 ω 0 0 ∧
      (∀ j ≤ N, ∀ k ≤ N,
        |M5' j k - (((1 + (-1 : ℝ) ^ (j + k)) * Real.sin (2 * ω)) / (2 * ω) -
          (1 / (2 * ω)) * ∑ l ∈ Finset.range ((j + 1) / 2),
            (2 * ((j - 1 - 2 * l : ℕ) : ℝ) + 1) * M6' (j - 1 - 2 * l) k -
          (1 / (2 * ω)) * ∑ l ∈ Finset.range ((k + 1) / 2),
            (2 * ((k - 1 - 2 * l : ℕ) : ℝ) + 1) * M6' j (k - 1 - 2 * l))| ≤ ε) ∧
      (∀ j ≤ N, ∀ k ≤ N,
        |M6' j k - (((-1 + (-1 : ℝ) ^ (j + k)) * Real.cos (2 * ω)) / (2 * ω) +
          (1 / (2 * ω)) * ∑ l ∈ Finset.range ((j + 1) / 2),
            (2 * ((j - 1 - 2 * l : ℕ) : ℝ) + 1) * M5' (j - 1 - 2 * l) k +
          (1 / (2 * ω)) * ∑ l ∈ Finset.range ((k + 1) / 2),
            (2 * ((k - 1 - 2 * l : ℕ) : ℝ) + 1) * M5' j (k - 1 - 2 * l))| ≤ ε) ∧
      (∀ j ≤ N, ∀ k ≤ N,
        max |M5' j k - oscM5 ω j k| |M6' j k - oscM6 ω j k| ≤ ε / (1 - ρ)) := by
  let ω : ℝ := 6 * π
  let M5' : ℕ → ℕ → ℝ := fun j k ↦ oscM5 ω j k + 1 / 4
  let M6' : ℕ → ℕ → ℝ := fun j k ↦ oscM6 ω j k + 1 / 4
  have hω_pos : 0 < ω := by positivity
  have hω : ω ≠ 0 := hω_pos.ne'
  have hρ1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hN : ((3 : ℕ) : ℝ) * (3 + 1) ≤ 2 * |ω| * (1 / 2) := by
    rw [abs_of_pos hω_pos]; norm_num; linarith [Real.two_le_pi]
  have hhom_le : ∀ (M' M : ℕ → ℕ → ℝ), (∀ r s, M' r s = M r s + 1 / 4) →
      ∀ j ≤ 3, ∀ k ≤ 3, |skewDiagHom ω M' j k - skewDiagHom ω M j k| ≤ 1 / 4 := by
    intro M' M hM j hj k hk
    refine (abs_skewDiagHom_sub_le (B := 1 / 4) hω M' M j k fun r s _ _ _ ↦ by
      rw [hM]; norm_num).trans ?_
    have hj' : (j : ℝ) ≤ 3 := Nat.cast_le.mpr hj
    have hk' : (k : ℝ) ≤ 3 := Nat.cast_le.mpr hk
    have hjk : ((j : ℝ) * (j + 1) + (k : ℝ) * (k + 1)) / (4 * |ω|) ≤ 1 := by
      rw [div_le_one (by positivity), abs_of_pos hω_pos]; nlinarith [Real.two_le_pi]
    exact (mul_le_mul_of_nonneg_right hjk (by norm_num)).trans_eq (one_mul _)
  have hdef5 : ∀ j ≤ 3, ∀ k ≤ 3,
      |M5' j k - (((1 + (-1 : ℝ) ^ (j + k)) * Real.sin (2 * ω)) / (2 * ω) -
        (1 / (2 * ω)) * ∑ l ∈ Finset.range ((j + 1) / 2),
          (2 * ((j - 1 - 2 * l : ℕ) : ℝ) + 1) * M6' (j - 1 - 2 * l) k -
        (1 / (2 * ω)) * ∑ l ∈ Finset.range ((k + 1) / 2),
          (2 * ((k - 1 - 2 * l : ℕ) : ℝ) + 1) * M6' j (k - 1 - 2 * l))| ≤ 1 := by
    intro j hj k hk
    rw [show M5' j k - _ = (1 / 4 : ℝ) + (skewDiagHom ω M6' j k - skewDiagHom ω (oscM6 ω) j k)
      by dsimp only [M5']; rw [oscM5_eq hω j k, skewDiagHom, skewDiagHom]; ring]
    have hhom := hhom_le M6' (oscM6 ω) (fun _ _ ↦ rfl) j hj k hk
    exact (abs_add_le _ _).trans (by linarith [show |(1 / 4 : ℝ)| = 1 / 4 by norm_num])
  have hdef6 : ∀ j ≤ 3, ∀ k ≤ 3,
      |M6' j k - (((-1 + (-1 : ℝ) ^ (j + k)) * Real.cos (2 * ω)) / (2 * ω) +
        (1 / (2 * ω)) * ∑ l ∈ Finset.range ((j + 1) / 2),
          (2 * ((j - 1 - 2 * l : ℕ) : ℝ) + 1) * M5' (j - 1 - 2 * l) k +
        (1 / (2 * ω)) * ∑ l ∈ Finset.range ((k + 1) / 2),
          (2 * ((k - 1 - 2 * l : ℕ) : ℝ) + 1) * M5' j (k - 1 - 2 * l))| ≤ 1 := by
    intro j hj k hk
    rw [show M6' j k - _ = (1 / 4 : ℝ) - (skewDiagHom ω M5' j k - skewDiagHom ω (oscM5 ω) j k)
      by dsimp only [M6']; rw [oscM6_eq hω j k, skewDiagHom, skewDiagHom]; ring]
    have hhom := hhom_le M5' (oscM5 ω) (fun _ _ ↦ rfl) j hj k hk
    exact (abs_sub _ _).trans (by linarith [show |(1 / 4 : ℝ)| = 1 / 4 by norm_num])
  exact ⟨ω, 1 / 2, 1, 3, M5', M6', hω, hρ1, hN, rfl, by simp [M5'], hdef5, hdef6,
    skewDiag_perturbation_bound hω hρ1 hN M5' M6' hdef5 hdef6⟩

end BilinearFormulaAndStability

end Papers.arxiv_2301_07538
