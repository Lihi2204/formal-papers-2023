module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Z. S. Boxonov, "On dynamical systems of quadratic stochastic operators constructed for bisexual
populations", arXiv:2303.03884, https://arxiv.org/abs/2303.03884. Original paper copyright (c)
2023 the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2303_03884.PlanarStability

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Schur–Cohn Quadratic Root Stability (Lemma 3)

This module formalizes Lemma 3 (`\label{F(l)}`) of Z. S. Boxonov, *On dynamical systems of
quadratic stochastic operators constructed for bisexual populations* (`arXiv:2303.03884`,
lines 645–660), characterizing the moduli and locations of the roots of the real quadratic
polynomial `F(λ) = λ ^ 2 + B * λ + C` via the values `F(1) = 1 + B + C`, `F(-1) = 1 - B + C`,
and `C`, together with direct trace-determinant stability bridges for planar fixed points.

## Main declarations

- `Papers.«arxiv-2303.03884».schurQuadPoly`,
  `Papers.«arxiv-2303.03884».schurQuadPoly_def`,
  `Papers.«arxiv-2303.03884».schurQuadPoly_eval`
- `Papers.«arxiv-2303.03884».schurQuadPolyC`,
  `Papers.«arxiv-2303.03884».schurQuadPolyC_def`,
  `Papers.«arxiv-2303.03884».schurQuadPolyC_eval`,
  `Papers.«arxiv-2303.03884».schurQuadPolyC_eq_mul_iff`,
  `Papers.«arxiv-2303.03884».schurQuadPolyC_isRoot_iff`,
  `Papers.«arxiv-2303.03884».exists_roots_schurQuadPolyC`
- `Papers.«arxiv-2303.03884».schurQuad_unitDisk_iff`
- `Papers.«arxiv-2303.03884».schurQuad_neg_one_simple_iff`
- `Papers.«arxiv-2303.03884».schurQuad_saddle_iff`
- `Papers.«arxiv-2303.03884».schurQuad_repelling_iff`
- `Papers.«arxiv-2303.03884».schurQuad_complex_unitCircle_iff`
- `Papers.«arxiv-2303.03884».schurQuad_double_neg_one_iff`
- `Papers.«arxiv-2303.03884».schurQuad_unit_root_iff`
- `Papers.«arxiv-2303.03884».schurQuad_gt_one_root_and_other`
- `Papers.«arxiv-2303.03884».charpoly_map_fin_two_eq_schurQuadPolyC`,
  `Papers.«arxiv-2303.03884».charpoly_jacobiMatrix2D_eq`
- `Papers.«arxiv-2303.03884».isAttractingFixedPt2D_of_trace_det`
- `Papers.«arxiv-2303.03884».isSaddleFixedPt2D_of_trace_det`
- `Papers.«arxiv-2303.03884».not_isHyperbolicFixedPt2D_of_trace_det`

## Source correspondence

- `main.tex` (`arXiv:2303.03884`, lines 645–660):
  - Lemma 3 (`\label{F(l)}`):
    - `(i.1)`: `schurQuad_unitDisk_iff`.
    - `(i.2)`: `schurQuad_neg_one_simple_iff`.
    - `(i.3)`: `schurQuad_saddle_iff`.
    - `(i.4)`: `schurQuad_repelling_iff`.
    - `(i.5)`: `schurQuad_complex_unitCircle_iff`.
    - `(i.6)`: `schurQuad_double_neg_one_iff`.
    - `(ii)`: `schurQuad_unit_root_iff`.
    - `(iii)`: `schurQuad_gt_one_root_and_other`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_03884

open Function Matrix Polynomial Complex

/-- The real monic quadratic polynomial `F(λ) = λ ^ 2 + B * λ + C`. -/
noncomputable def schurQuadPoly (B C : ℝ) : ℝ[X] :=
  X ^ 2 + Polynomial.C B * X + Polynomial.C C

/-- Definitional unfolding of `schurQuadPoly`. -/
theorem schurQuadPoly_def (B C : ℝ) :
    schurQuadPoly B C = X ^ 2 + Polynomial.C B * X + Polynomial.C C :=
  rfl

/-- Evaluation of `schurQuadPoly B C` at `x : ℝ`. -/
@[simp, grind =]
theorem schurQuadPoly_eval (B C x : ℝ) :
    (schurQuadPoly B C).eval x = x ^ 2 + B * x + C := by
  simp [schurQuadPoly_def]

/-- The complexification of `schurQuadPoly B C` via `algebraMap ℝ ℂ`. -/
noncomputable def schurQuadPolyC (B C : ℝ) : ℂ[X] :=
  (schurQuadPoly B C).map (algebraMap ℝ ℂ)

/-- Definitional unfolding of `schurQuadPolyC`. -/
theorem schurQuadPolyC_def (B C : ℝ) :
    schurQuadPolyC B C = (schurQuadPoly B C).map (algebraMap ℝ ℂ) :=
  rfl

/-- Evaluation of `schurQuadPolyC B C` at `z : ℂ`. -/
@[simp, grind =]
theorem schurQuadPolyC_eval (B C : ℝ) (z : ℂ) :
    (schurQuadPolyC B C).eval z = z ^ 2 + (B : ℂ) * z + (C : ℂ) := by
  simp [schurQuadPolyC_def, schurQuadPoly_def]

private lemma schurQuadPolyC_eq_quadratic (B C : ℝ) :
    schurQuadPolyC B C = X ^ 2 + Polynomial.C (B : ℂ) * X + Polynomial.C (C : ℂ) := by
  simp [schurQuadPolyC_def, schurQuadPoly_def]

/-- Vieta's formulas characterizing linear factorization of `schurQuadPolyC B C` over `ℂ`. -/
theorem schurQuadPolyC_eq_mul_iff (B C : ℝ) (μ₁ μ₂ : ℂ) :
    schurQuadPolyC B C = (X - Polynomial.C μ₁) * (X - Polynomial.C μ₂) ↔
      μ₁ + μ₂ = -(B : ℂ) ∧ μ₁ * μ₂ = (C : ℂ) := by
  have hlin :
      (X - Polynomial.C μ₁) * (X - Polynomial.C μ₂) =
        X ^ 2 + Polynomial.C (-(μ₁ + μ₂)) * X + Polynomial.C (μ₁ * μ₂) := by
    simp only [map_neg, map_add, map_mul]
    ring
  rw [schurQuadPolyC_eq_quadratic, hlin]
  constructor
  · intro h
    have h1 := congr_arg (fun p : ℂ[X] ↦ p.coeff 1) h
    have h0 := congr_arg (fun p : ℂ[X] ↦ p.coeff 0) h
    simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_C] at h1 h0
    norm_num at h1 h0
    exact ⟨by linear_combination h1, h0.symm⟩
  · rintro ⟨hsum, hprod⟩
    rw [hsum, neg_neg, hprod]

/-- Characterization of roots of `schurQuadPolyC B C` from a linear factorization. -/
theorem schurQuadPolyC_isRoot_iff {B C : ℝ} {μ₁ μ₂ : ℂ}
    (hfac : schurQuadPolyC B C = (X - Polynomial.C μ₁) * (X - Polynomial.C μ₂)) (μ : ℂ) :
    (schurQuadPolyC B C).IsRoot μ ↔ μ = μ₁ ∨ μ = μ₂ := by
  rw [Polynomial.IsRoot, hfac, eval_mul, eval_sub, eval_X, eval_C, eval_sub, eval_X, eval_C,
    mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Existence of complex roots factoring `schurQuadPolyC B C`. -/
theorem exists_roots_schurQuadPolyC (B C : ℝ) :
    ∃ μ₁ μ₂ : ℂ, schurQuadPolyC B C = (X - Polynomial.C μ₁) * (X - Polynomial.C μ₂) := by
  obtain ⟨δ, hδ⟩ := IsAlgClosed.isSquare ((B : ℂ) ^ 2 - 4 * (C : ℂ))
  refine ⟨(-(B : ℂ) + δ) / 2, (-(B : ℂ) - δ) / 2, ?_⟩
  rw [schurQuadPolyC_eq_mul_iff]
  refine ⟨by ring, ?_⟩
  linear_combination hδ / 4

private lemma root_dichotomy {B C : ℝ} {μ₁ μ₂ : ℂ}
    (hfac : schurQuadPolyC B C = (X - Polynomial.C μ₁) * (X - Polynomial.C μ₂)) :
    (∃ r₁ r₂ : ℝ, μ₁ = (r₁ : ℂ) ∧ μ₂ = (r₂ : ℂ) ∧
      r₁ + r₂ = -B ∧ r₁ * r₂ = C ∧
      (1 - r₁) * (1 - r₂) = 1 + B + C ∧
      (1 + r₁) * (1 + r₂) = 1 - B + C) ∨
    (μ₂ = starRingEnd ℂ μ₁ ∧ μ₁.im ≠ 0 ∧ ‖μ₂‖ = ‖μ₁‖ ∧
      C = ‖μ₁‖ ^ 2 ∧ B = -2 * μ₁.re ∧
      1 + B + C = Complex.normSq (1 - μ₁) ∧
      1 - B + C = Complex.normSq (1 + μ₁)) := by
  obtain ⟨hsum, hprod⟩ := (schurQuadPolyC_eq_mul_iff B C μ₁ μ₂).mp hfac
  by_cases him : μ₁.im = 0
  · left
    have hμ₁ : μ₁ = (μ₁.re : ℂ) := Complex.ext rfl (by simp [him])
    have him2 : μ₂.im = 0 := by
      have := congr_arg Complex.im hsum
      simp [him] at this
      linarith
    have hμ₂ : μ₂ = (μ₂.re : ℂ) := Complex.ext rfl (by simp [him2])
    have hrsum : μ₁.re + μ₂.re = -B := by
      have := congr_arg Complex.re hsum
      simpa using this
    have hrprod : μ₁.re * μ₂.re = C := by
      have := congr_arg Complex.re hprod
      simpa [him, him2] using this
    refine ⟨μ₁.re, μ₂.re, hμ₁, hμ₂, hrsum, hrprod, ?_, ?_⟩
    · linear_combination -hrsum + hrprod
    · linear_combination hrsum + hrprod
  · right
    have hconj_fac :
        schurQuadPolyC B C =
          (X - Polynomial.C (starRingEnd ℂ μ₁)) * (X - Polynomial.C (starRingEnd ℂ μ₂)) := by
      rw [schurQuadPolyC_eq_mul_iff]
      refine ⟨?_, ?_⟩
      · calc
          starRingEnd ℂ μ₁ + starRingEnd ℂ μ₂ = starRingEnd ℂ (μ₁ + μ₂) := (map_add _ _ _).symm
          _ = starRingEnd ℂ (-(B : ℂ)) := by rw [hsum]
          _ = -(B : ℂ) := by simp
      · calc
          starRingEnd ℂ μ₁ * starRingEnd ℂ μ₂ = starRingEnd ℂ (μ₁ * μ₂) := (map_mul _ _ _).symm
          _ = starRingEnd ℂ (C : ℂ) := by rw [hprod]
          _ = (C : ℂ) := by simp
    have heval := congr_arg (fun p : ℂ[X] ↦ p.eval (starRingEnd ℂ μ₁)) (hfac.symm.trans hconj_fac)
    simp only [eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, mul_eq_zero,
      sub_eq_zero] at heval
    have hconj_eq : μ₂ = starRingEnd ℂ μ₁ := by
      rcases heval with h1 | h2
      · exfalso
        have him_eq : -μ₁.im = μ₁.im := by
          simpa using congr_arg Complex.im h1
        exact him (by linarith)
      · exact h2.symm
    have hC : C = ‖μ₁‖ ^ 2 := by
      have h1 : μ₁ * starRingEnd ℂ μ₁ = (C : ℂ) := by simpa [hconj_eq] using hprod
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at h1
      exact_mod_cast h1.symm
    have hB : B = -2 * μ₁.re := by
      have h1 : μ₁ + starRingEnd ℂ μ₁ = -(B : ℂ) := by simpa [hconj_eq] using hsum
      have h2 := congr_arg Complex.re h1
      simp at h2
      linarith
    have hnsq : μ₁.re * μ₁.re + μ₁.im * μ₁.im = ‖μ₁‖ ^ 2 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
    refine ⟨hconj_eq, him, by simp [hconj_eq], hC, hB, ?_, ?_⟩
    · rw [Complex.normSq_apply]
      simp only [sub_re, one_re, sub_im, one_im, zero_sub, mul_neg, neg_mul, neg_neg]
      linarith
    · rw [Complex.normSq_apply]
      simp only [add_re, one_re, add_im, one_im, zero_add]
      linarith

/-- Lemma 3 `(i.1)`: when `F(1) = 1 + B + C > 0`, both roots lie in the open unit disk if and
only if `F(-1) = 1 - B + C > 0` and `C < 1`. -/
theorem schurQuad_unitDisk_iff {B C : ℝ} {μ₁ μ₂ : ℂ}
    (hfac : schurQuadPolyC B C = (X - Polynomial.C μ₁) * (X - Polynomial.C μ₂))
    (hF1 : 0 < 1 + B + C) :
    ‖μ₁‖ < 1 ∧ ‖μ₂‖ < 1 ↔ 0 < 1 - B + C ∧ C < 1 := by
  rcases root_dichotomy hfac with
    ⟨r₁, r₂, rfl, rfl, _, hrprod, h1r, h2r⟩ |
    ⟨_, him, hnorm, hC, _, _, h2r⟩
  · simp only [Complex.norm_real, Real.norm_eq_abs]
    constructor
    · rintro ⟨h1, h2⟩
      rw [abs_lt] at h1 h2
      refine ⟨?_, ?_⟩
      · rw [← h2r]
        nlinarith
      · rw [← hrprod]
        nlinarith
    · rintro ⟨hFm1, hC⟩
      rw [← h2r] at hFm1
      rw [← hrprod] at hC
      have h1r_pos : 0 < (1 - r₁) * (1 - r₂) := by linarith
      have hr_lt_one : r₁ < 1 ∧ r₂ < 1 := by
        rcases mul_pos_iff.mp h1r_pos with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact ⟨by linarith, by linarith⟩
        · exfalso
          nlinarith
      have hr_gt_neg_one : -1 < r₁ ∧ -1 < r₂ := by
        rcases mul_pos_iff.mp hFm1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact ⟨by linarith, by linarith⟩
        · exfalso
          nlinarith
      exact ⟨abs_lt.mpr ⟨hr_gt_neg_one.1, hr_lt_one.1⟩,
        abs_lt.mpr ⟨hr_gt_neg_one.2, hr_lt_one.2⟩⟩
  · have hpos : 0 < 1 - B + C := by
      rw [h2r, Complex.normSq_pos]
      intro h0
      have := congr_arg Complex.im h0
      simp only [add_im, one_im, zero_add] at this
      exact him this
    rw [hnorm]
    constructor
    · rintro ⟨h1, _⟩
      exact ⟨hpos, by rw [hC]; nlinarith [norm_nonneg μ₁]⟩
    · rintro ⟨_, hsq⟩
      rw [hC] at hsq
      have hlt : ‖μ₁‖ < 1 := by nlinarith [norm_nonneg μ₁]
      exact ⟨hlt, hlt⟩

/-- Lemma 3 `(i.2)`: when `F(1) = 1 + B + C > 0`, `-1` is a simple root if and only if
`F(-1) = 1 - B + C = 0` and `B ≠ 2`. -/
theorem schurQuad_neg_one_simple_iff {B C : ℝ} {μ₁ μ₂ : ℂ}
    (hfac : schurQuadPolyC B C = (X - Polynomial.C μ₁) * (X - Polynomial.C μ₂))
    (_hF1 : 0 < 1 + B + C) :
    ((μ₁ = -1 ∧ μ₂ ≠ -1) ∨ (μ₂ = -1 ∧ μ₁ ≠ -1)) ↔ 1 - B + C = 0 ∧ B ≠ 2 := by
  obtain ⟨hsum, hprod⟩ := (schurQuadPolyC_eq_mul_iff B C μ₁ μ₂).mp hfac
  have hprod1 : (1 + μ₁) * (1 + μ₂) = ((1 - B + C : ℝ) : ℂ) := by
    push_cast
    linear_combination hsum + hprod
  constructor
  · rintro (⟨rfl, hne⟩ | ⟨rfl, hne⟩)
    · have h0 : ((1 - B + C : ℝ) : ℂ) = 0 := by
        rw [← hprod1]
        ring
      refine ⟨by exact_mod_cast h0, fun hB ↦ hne ?_⟩
      rw [hB] at hsum
      push_cast at hsum
      linear_combination hsum
    · have h0 : ((1 - B + C : ℝ) : ℂ) = 0 := by
        rw [← hprod1]
        ring
      refine ⟨by exact_mod_cast h0, fun hB ↦ hne ?_⟩
      rw [hB] at hsum
      push_cast at hsum
      linear_combination hsum
  · rintro ⟨hFm1, hB⟩
    have h0 : (1 + μ₁) * (1 + μ₂) = 0 := by
      rw [hprod1, hFm1, Complex.ofReal_zero]
    rcases mul_eq_zero.mp h0 with h1 | h2
    · have hμ₁ : μ₁ = -1 := by linear_combination h1
      left
      refine ⟨hμ₁, fun hμ₂ ↦ hB ?_⟩
      rw [hμ₁, hμ₂] at hsum
      have hre := congr_arg Complex.re hsum
      simp at hre
      linarith
    · have hμ₂ : μ₂ = -1 := by linear_combination h2
      right
      refine ⟨hμ₂, fun hμ₁ ↦ hB ?_⟩
      rw [hμ₁, hμ₂] at hsum
      have hre := congr_arg Complex.re hsum
      simp at hre
      linarith

/-- Lemma 3 `(i.3)`: when `F(1) = 1 + B + C > 0`, one root has modulus strictly less than `1` and
the other has modulus strictly greater than `1` if and only if `F(-1) = 1 - B + C < 0`. -/
theorem schurQuad_saddle_iff {B C : ℝ} {μ₁ μ₂ : ℂ}
    (hfac : schurQuadPolyC B C = (X - Polynomial.C μ₁) * (X - Polynomial.C μ₂))
    (hF1 : 0 < 1 + B + C) :
    ((‖μ₁‖ < 1 ∧ 1 < ‖μ₂‖) ∨ (‖μ₂‖ < 1 ∧ 1 < ‖μ₁‖)) ↔ 1 - B + C < 0 := by
  rcases root_dichotomy hfac with
    ⟨r₁, r₂, rfl, rfl, _, _, h1r, h2r⟩ |
    ⟨_, _, hnorm, _, _, _, h2r⟩
  · simp only [Complex.norm_real, Real.norm_eq_abs]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h2, h1⟩)
      · rw [abs_lt] at h1
        have h1m1 : 0 < 1 - r₁ := by linarith
        have h1m2 : 0 < 1 - r₂ := by nlinarith
        have hr2_lt : r₂ < -1 := by
          rcases lt_abs.mp h2 with h | h
          · linarith
          · linarith
        rw [← h2r]
        nlinarith
      · rw [abs_lt] at h2
        have h1m2 : 0 < 1 - r₂ := by linarith
        have h1m1 : 0 < 1 - r₁ := by nlinarith
        have hr1_lt : r₁ < -1 := by
          rcases lt_abs.mp h1 with h | h
          · linarith
          · linarith
        rw [← h2r]
        nlinarith
    · intro hFm1
      rw [← h2r] at hFm1
      rcases mul_neg_iff.mp hFm1 with ⟨h1p, h2n⟩ | ⟨h1n, h2p⟩
      · left
        have h1m2 : 0 < 1 - r₂ := by linarith
        have h1m1 : 0 < 1 - r₁ := by nlinarith
        exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩,
          lt_abs.mpr (Or.inr (by linarith))⟩
      · right
        have h1m1 : 0 < 1 - r₁ := by linarith
        have h1m2 : 0 < 1 - r₂ := by nlinarith
        exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩,
          lt_abs.mpr (Or.inr (by linarith))⟩
  · rw [hnorm, h2r]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> linarith
    · intro hneg
      linarith [Complex.normSq_nonneg (1 + μ₁)]

/-- Lemma 3 `(i.4)`: when `F(1) = 1 + B + C > 0`, both roots have modulus strictly greater than `1`
if and only if `F(-1) = 1 - B + C > 0` and `1 < C`. -/
theorem schurQuad_repelling_iff {B C : ℝ} {μ₁ μ₂ : ℂ}
    (hfac : schurQuadPolyC B C = (X - Polynomial.C μ₁) * (X - Polynomial.C μ₂))
    (hF1 : 0 < 1 + B + C) :
    1 < ‖μ₁‖ ∧ 1 < ‖μ₂‖ ↔ 0 < 1 - B + C ∧ 1 < C := by
  rcases root_dichotomy hfac with
    ⟨r₁, r₂, rfl, rfl, _, hrprod, h1r, h2r⟩ |
    ⟨_, him, hnorm, hC, _, _, h2r⟩
  · simp only [Complex.norm_real, Real.norm_eq_abs]
    constructor
    · rintro ⟨h1, h2⟩
      rw [← h2r, ← hrprod]
      rcases lt_abs.mp h1 with hr1 | hr1
      · have h1m1 : 1 - r₁ < 0 := by linarith
        have h1m2 : 1 - r₂ < 0 := by nlinarith
        exact ⟨by nlinarith, by nlinarith⟩
      · have h1m1 : 0 < 1 - r₁ := by linarith
        have h1m2 : 0 < 1 - r₂ := by nlinarith
        have hr2 : r₂ < -1 := by
          rcases lt_abs.mp h2 with h | h <;> linarith
        exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨hFm1, hC⟩
      rw [← h2r] at hFm1
      rw [← hrprod] at hC
      have h1r_pos : 0 < (1 - r₁) * (1 - r₂) := by linarith
      rcases mul_pos_iff.mp h1r_pos with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rcases mul_pos_iff.mp hFm1 with ⟨hc, hd⟩ | ⟨hc, hd⟩
        · exfalso
          nlinarith
        · exact ⟨lt_abs.mpr (Or.inr (by linarith)), lt_abs.mpr (Or.inr (by linarith))⟩
      · exact ⟨lt_abs.mpr (Or.inl (by linarith)), lt_abs.mpr (Or.inl (by linarith))⟩
  · have hpos : 0 < 1 - B + C := by
      rw [h2r, Complex.normSq_pos]
      intro h0
      have := congr_arg Complex.im h0
      simp only [add_im, one_im, zero_add] at this
      exact him this
    rw [hnorm]
    constructor
    · rintro ⟨h1, _⟩
      exact ⟨hpos, by rw [hC]; nlinarith [norm_nonneg μ₁]⟩
    · rintro ⟨_, hgt⟩
      rw [hC] at hgt
      have h1 : 1 < ‖μ₁‖ := by nlinarith [norm_nonneg μ₁]
      exact ⟨h1, h1⟩

/-- Lemma 3 `(i.5)`: when `F(1) = 1 + B + C > 0`, the roots form a non-real complex conjugate pair
on the unit circle if and only if `-2 < B`, `B < 2`, and `C = 1`. -/
theorem schurQuad_complex_unitCircle_iff {B C : ℝ} {μ₁ μ₂ : ℂ}
    (hfac : schurQuadPolyC B C = (X - Polynomial.C μ₁) * (X - Polynomial.C μ₂))
    (_hF1 : 0 < 1 + B + C) :
    (μ₂ = starRingEnd ℂ μ₁ ∧ μ₁.im ≠ 0 ∧ ‖μ₁‖ = 1 ∧ ‖μ₂‖ = 1) ↔
      -2 < B ∧ B < 2 ∧ C = 1 := by
  rcases root_dichotomy hfac with
    ⟨r₁, r₂, rfl, rfl, hrsum, hrprod, _, _⟩ |
    ⟨hconj, him, hnorm, hC, hB, _, _⟩
  · simp only [ofReal_im, ne_eq, not_true_eq_false, false_and, and_false, false_iff, not_and]
    intro hB1 hB2 hC
    nlinarith [sq_nonneg (r₁ - r₂)]
  · constructor
    · rintro ⟨_, _, h1, _⟩
      have hsq : μ₁.re ^ 2 + μ₁.im ^ 2 = 1 := by
        have hnsq : Complex.normSq μ₁ = 1 := by
          rw [Complex.normSq_eq_norm_sq, h1]
          norm_num
        rw [Complex.normSq_apply] at hnsq
        linarith [show μ₁.re * μ₁.re = μ₁.re ^ 2 by ring,
          show μ₁.im * μ₁.im = μ₁.im ^ 2 by ring]
      have him2 : 0 < μ₁.im ^ 2 := sq_pos_of_ne_zero him
      have hre2 : μ₁.re ^ 2 < 1 := by linarith
      have hre1 : -1 < μ₁.re ∧ μ₁.re < 1 :=
        ⟨by nlinarith [mul_self_nonneg (μ₁.re + 1)], by nlinarith [mul_self_nonneg (μ₁.re - 1)]⟩
      exact ⟨by linarith, by linarith, by rw [hC, h1]; norm_num⟩
    · rintro ⟨_, _, hC1⟩
      have h1 : ‖μ₁‖ = 1 := by nlinarith [norm_nonneg μ₁]
      exact ⟨hconj, him, h1, by rw [hnorm, h1]⟩

/-- Lemma 3 `(i.6)`: when `F(1) = 1 + B + C > 0`, `-1` is a double root if and only if
`F(-1) = 1 - B + C = 0` and `B = 2`. -/
theorem schurQuad_double_neg_one_iff {B C : ℝ} {μ₁ μ₂ : ℂ}
    (hfac : schurQuadPolyC B C = (X - Polynomial.C μ₁) * (X - Polynomial.C μ₂))
    (_hF1 : 0 < 1 + B + C) :
    (μ₁ = -1 ∧ μ₂ = -1) ↔ 1 - B + C = 0 ∧ B = 2 := by
  obtain ⟨hsum, hprod⟩ := (schurQuadPolyC_eq_mul_iff B C μ₁ μ₂).mp hfac
  constructor
  · rintro ⟨rfl, rfl⟩
    have hB : B = 2 := by
      have := congr_arg Complex.re hsum
      simp at this
      linarith
    have hC : C = 1 := by
      have := congr_arg Complex.re hprod
      simp at this
      exact this.symm
    exact ⟨by linarith, hB⟩
  · rintro ⟨hFm1, hB⟩
    have hC : C = 1 := by linarith
    rw [hB] at hsum
    rw [hC] at hprod
    push_cast at hsum hprod
    have hsq : (μ₁ + 1) ^ 2 = 0 := by
      calc
        (μ₁ + 1) ^ 2 = μ₁ * (μ₁ + μ₂) + 2 * μ₁ + 1 - μ₁ * μ₂ := by ring
        _ = 0 := by rw [hsum, hprod]; ring
    have hμ₁ : μ₁ = -1 := by
      have := sq_eq_zero_iff.mp hsq
      linear_combination this
    exact ⟨hμ₁, by linear_combination hsum - hμ₁⟩

/-- Lemma 3 `(ii)`: when `F(1) = 1 + B + C = 0` and `μ₁ = 1`, the other root `μ₂` has modulus
`= 1`, `< 1`, or `> 1` if and only if `|C| = 1`, `|C| < 1`, or `1 < |C|`, respectively. -/
theorem schurQuad_unit_root_iff {B C : ℝ} {μ₁ μ₂ : ℂ}
    (hfac : schurQuadPolyC B C = (X - Polynomial.C μ₁) * (X - Polynomial.C μ₂))
    (_hF1 : 1 + B + C = 0) (hμ₁ : μ₁ = 1) :
    (‖μ₂‖ = 1 ↔ |C| = 1) ∧ (‖μ₂‖ < 1 ↔ |C| < 1) ∧ (1 < ‖μ₂‖ ↔ 1 < |C|) := by
  obtain ⟨_, hprod⟩ := (schurQuadPolyC_eq_mul_iff B C μ₁ μ₂).mp hfac
  rw [hμ₁, one_mul] at hprod
  have hnorm : ‖μ₂‖ = |C| := by
    rw [hprod, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm]
  exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

/-- Lemma 3 `(iii)`: when `F(1) = 1 + B + C < 0`, `F` factors over `ℝ` with one real root
`r₁ > 1` and another real root `r₂` satisfying `(iii.1)` `r₂ < -1 ↔ 1 - B + C < 0` and
`r₂ = -1 ↔ 1 - B + C = 0`, and `(iii.2)` `-1 < r₂ ∧ r₂ < 1 ↔ 0 < 1 - B + C`. -/
theorem schurQuad_gt_one_root_and_other {B C : ℝ} (hF1 : 1 + B + C < 0) :
    ∃ r₁ r₂ : ℝ,
      schurQuadPoly B C = (X - Polynomial.C r₁) * (X - Polynomial.C r₂) ∧
      1 < r₁ ∧
      (r₂ < -1 ↔ 1 - B + C < 0) ∧
      (r₂ = -1 ↔ 1 - B + C = 0) ∧
      (-1 < r₂ ∧ r₂ < 1 ↔ 0 < 1 - B + C) := by
  have hdisc : 0 < B ^ 2 - 4 * C := by
    nlinarith [sq_nonneg (B + 2)]
  set d := Real.sqrt (B ^ 2 - 4 * C)
  have hd_pos : 0 < d := Real.sqrt_pos.mpr hdisc
  have hd_sq : d ^ 2 = B ^ 2 - 4 * C := Real.sq_sqrt hdisc.le
  refine ⟨(-B + d) / 2, (-B - d) / 2, ?_, ?_, ?_, ?_, ?_⟩
  · have hlin :
        (X - Polynomial.C ((-B + d) / 2)) * (X - Polynomial.C ((-B - d) / 2)) =
          X ^ 2 + Polynomial.C (-((-B + d) / 2 + (-B - d) / 2)) * X +
            Polynomial.C (((-B + d) / 2) * ((-B - d) / 2)) := by
      simp only [map_neg, map_add, map_mul]
      ring
    have hsum : -((-B + d) / 2 + (-B - d) / 2) = B := by ring
    have hprod : ((-B + d) / 2) * ((-B - d) / 2) = C := by linear_combination -hd_sq / 4
    rw [schurQuadPoly_def, hlin, hsum, hprod]
  · have hsq_lt : (B + 2) ^ 2 < d ^ 2 := by linarith
    have hlt_d : B + 2 < d := by nlinarith
    linarith
  · have hpos : 0 < 1 + (-B + d) / 2 := by
      have hsq_lt : (B + 2) ^ 2 < d ^ 2 := by linarith
      nlinarith
    have hprod : (1 + (-B + d) / 2) * (1 + (-B - d) / 2) = 1 - B + C := by
      linear_combination -hd_sq / 4
    rw [← hprod]
    constructor
    · intro hr2
      nlinarith
    · intro hneg
      nlinarith
  · have hpos : 0 < 1 + (-B + d) / 2 := by
      have hsq_lt : (B + 2) ^ 2 < d ^ 2 := by linarith
      nlinarith
    have hprod : (1 + (-B + d) / 2) * (1 + (-B - d) / 2) = 1 - B + C := by
      linear_combination -hd_sq / 4
    rw [← hprod]
    constructor
    · intro hr2
      rw [hr2]
      ring
    · intro hzero
      rcases mul_eq_zero.mp hzero with h1 | h2
      · linarith
      · linarith
  · have hpos : 0 < 1 + (-B + d) / 2 := by
      have hsq_lt : (B + 2) ^ 2 < d ^ 2 := by linarith
      nlinarith
    have hprod_pos : (1 + (-B + d) / 2) * (1 + (-B - d) / 2) = 1 - B + C := by
      linear_combination -hd_sq / 4
    have hprod_neg : (1 - (-B + d) / 2) * (1 - (-B - d) / 2) = 1 + B + C := by
      linear_combination -hd_sq / 4
    have hr2_lt_one : (-B - d) / 2 < 1 := by
      have hsq_lt : (B + 2) ^ 2 < d ^ 2 := by linarith
      have hr1_gt : 1 < (-B + d) / 2 := by nlinarith
      nlinarith
    rw [← hprod_pos]
    constructor
    · rintro ⟨hr2_gt, _⟩
      nlinarith
    · intro hFm1
      exact ⟨by nlinarith, hr2_lt_one⟩

/-- The complexified characteristic polynomial of a `2 × 2` real matrix equals
`schurQuadPolyC (-M.trace) M.det`. -/
theorem charpoly_map_fin_two_eq_schurQuadPolyC (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (M.map (algebraMap ℝ ℂ)).charpoly = schurQuadPolyC (-M.trace) M.det := by
  let A := M.map (algebraMap ℝ ℂ)
  have htr : A.trace = (M.trace : ℂ) := by
    simp [A, Matrix.trace]
  have hdet : A.det = (M.det : ℂ) := by
    simpa [A] using (RingHom.map_det (algebraMap ℝ ℂ) M).symm
  rw [Matrix.charpoly_fin_two A, htr, hdet, schurQuadPolyC_eq_quadratic]
  simp only [ofReal_neg, map_neg]
  ring

/-- The complexified characteristic polynomial of `jacobiMatrix2D f s` equals
`schurQuadPolyC (-(jacobiMatrix2D f s).trace) (jacobiMatrix2D f s).det`. -/
theorem charpoly_jacobiMatrix2D_eq (f : ℝ × ℝ → ℝ × ℝ) (s : ℝ × ℝ) :
    ((jacobiMatrix2D f s).map (algebraMap ℝ ℂ)).charpoly =
      schurQuadPolyC (-(jacobiMatrix2D f s).trace) (jacobiMatrix2D f s).det :=
  charpoly_map_fin_two_eq_schurQuadPolyC (jacobiMatrix2D f s)

/-- Trace-determinant criterion for an attracting planar fixed point (`Lemma 3 (i.1)`). -/
theorem isAttractingFixedPt2D_of_trace_det {f : ℝ × ℝ → ℝ × ℝ} {s : ℝ × ℝ}
    (hf : IsFixedPt f s) (hd : DifferentiableAt ℝ f s)
    (h1 : 0 < 1 - (jacobiMatrix2D f s).trace + (jacobiMatrix2D f s).det)
    (h2 : 0 < 1 + (jacobiMatrix2D f s).trace + (jacobiMatrix2D f s).det)
    (h3 : (jacobiMatrix2D f s).det < 1) :
    IsAttractingFixedPt2D f s := by
  rw [isAttractingFixedPt2D_iff_norm_lt_one]
  refine ⟨hf, hd, fun μ hμ ↦ ?_⟩
  obtain ⟨μ₁, μ₂, hfac⟩ :=
    exists_roots_schurQuadPolyC (-(jacobiMatrix2D f s).trace) (jacobiMatrix2D f s).det
  have hlt := (schurQuad_unitDisk_iff hfac (by linarith)).mpr ⟨by linarith, h3⟩
  rw [charpoly_jacobiMatrix2D_eq, schurQuadPolyC_isRoot_iff hfac] at hμ
  rcases hμ with rfl | rfl
  · exact hlt.1
  · exact hlt.2

/-- Trace-determinant criterion for a saddle planar fixed point (`Lemma 3 (iii.2)`). -/
theorem isSaddleFixedPt2D_of_trace_det {f : ℝ × ℝ → ℝ × ℝ} {s : ℝ × ℝ}
    (hf : IsFixedPt f s) (hd : DifferentiableAt ℝ f s)
    (h1 : 1 - (jacobiMatrix2D f s).trace + (jacobiMatrix2D f s).det < 0)
    (h2 : 0 < 1 + (jacobiMatrix2D f s).trace + (jacobiMatrix2D f s).det) :
    IsSaddleFixedPt2D f s := by
  rw [isSaddleFixedPt2D_iff_exists_roots]
  obtain ⟨r₁, r₂, hfacR, hr1, _, _, hr2⟩ :=
    schurQuad_gt_one_root_and_other (B := -(jacobiMatrix2D f s).trace)
      (C := (jacobiMatrix2D f s).det) (by linarith)
  obtain ⟨hr2_gt, hr2_lt⟩ := hr2.mpr (by linarith)
  have hfacC :
      schurQuadPolyC (-(jacobiMatrix2D f s).trace) (jacobiMatrix2D f s).det =
        (X - Polynomial.C (r₁ : ℂ)) * (X - Polynomial.C (r₂ : ℂ)) := by
    rw [schurQuadPolyC_def, hfacR]
    simp [Polynomial.map_sub, Polynomial.map_mul]
  refine ⟨hf, hd, ⟨(r₂ : ℂ), ?_, ?_⟩, ⟨(r₁ : ℂ), ?_, ?_⟩⟩
  · rw [charpoly_jacobiMatrix2D_eq, schurQuadPolyC_isRoot_iff hfacC]
    exact Or.inr rfl
  · simp [Real.norm_eq_abs, abs_lt, hr2_gt, hr2_lt]
  · rw [charpoly_jacobiMatrix2D_eq, schurQuadPolyC_isRoot_iff hfacC]
    exact Or.inl rfl
  · simp [Real.norm_eq_abs, lt_abs, hr1]

/-- Trace-determinant criterion showing a planar fixed point is non-hyperbolic when
`1 - tr + det = 0` (`Lemma 3 (ii)`). -/
theorem not_isHyperbolicFixedPt2D_of_trace_det {f : ℝ × ℝ → ℝ × ℝ} {s : ℝ × ℝ}
    (h : 1 - (jacobiMatrix2D f s).trace + (jacobiMatrix2D f s).det = 0) :
    ¬ IsHyperbolicFixedPt2D f s := by
  rintro ⟨_, _, hhyp⟩
  have hroot : ((jacobiMatrix2D f s).map (algebraMap ℝ ℂ)).charpoly.IsRoot 1 := by
    rw [Polynomial.IsRoot, charpoly_jacobiMatrix2D_eq, schurQuadPolyC_eval]
    have hc : ((1 - (jacobiMatrix2D f s).trace + (jacobiMatrix2D f s).det : ℝ) : ℂ) = 0 := by
      rw [h, Complex.ofReal_zero]
    push_cast at hc ⊢
    linear_combination hc
  exact hhyp 1 hroot norm_one

end Papers.arxiv_2303_03884
