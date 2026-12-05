module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Santoshi Subhalaxmi Ray and Manideepa Saha, "Newton-GSOR method for solving large-scale
unconstrained optimization problems", arXiv:2311.05311 (staged source, 2023-11-09; no vN suffix),
https://arxiv.org/abs/2311.05311. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2311_05311.NewtonGSOR

import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.Calculus.Gradient

/-!
# Numerical Experiments: LIARWHD and DIAG-AUP1 Benchmark Objectives

Formalization of Section 3 (`SubS23.tex`, Examples 3.1 and 3.2, lines 277–446) of:

* Santoshi Subhalaxmi Ray and Manideepa Saha,
  *"Newton-GSOR method for solving large-scale unconstrained optimization problems"*,
  `arXiv:2311.05311` (staged source dated 2023-11-09; no `vN` version suffix).

## Main declarations

* All-ones vector and coordinate projections: `Papers.arxiv_2311_05311.onesVec`,
  `Papers.arxiv_2311_05311.coordSL`.
* Example 3.1 (`LIARWHD` benchmark):
  `Papers.arxiv_2311_05311.liarwhd`, `Papers.arxiv_2311_05311.contDiff_liarwhd`,
  `Papers.arxiv_2311_05311.liarwhd_nonneg`,
  `Papers.arxiv_2311_05311.liarwhd_eq_zero_iff`, `Papers.arxiv_2311_05311.isMinOn_liarwhd_iff`,
  `Papers.arxiv_2311_05311.isMinOn_liarwhd_onesVec`, `Papers.arxiv_2311_05311.gradient_liarwhd`,
  `Papers.arxiv_2311_05311.hessianMatrix_liarwhd`,
  `Papers.arxiv_2311_05311.hessianMatrix_liarwhd_onesVec`,
  `Papers.arxiv_2311_05311.hessianMatrix_liarwhd_onesVec_posDef`,
  `Papers.arxiv_2311_05311.bandedPart_hessianMatrix_liarwhd_onesVec_posDef`,
  `Papers.arxiv_2311_05311.liarwhd_onesVec_not_diagDom`,
  `Papers.arxiv_2311_05311.liarwhd_newtonGSOR_converges_at_onesVec`,
  `Papers.arxiv_2311_05311.not_convexOn_liarwhd`.
* Example 3.2 (`DIAG-AUP1` benchmark):
  `Papers.arxiv_2311_05311.diagAup1`, `Papers.arxiv_2311_05311.contDiff_diagAup1`,
  `Papers.arxiv_2311_05311.diagAup1_nonneg`,
  `Papers.arxiv_2311_05311.diagAup1_eq_zero_iff`,
  `Papers.arxiv_2311_05311.isMinOn_diagAup1_iff`,
  `Papers.arxiv_2311_05311.isMinOn_diagAup1_onesVec`,
  `Papers.arxiv_2311_05311.diagAup1_alt_minimizers_Fin_ge_two`,
  `Papers.arxiv_2311_05311.gradient_diagAup1`, `Papers.arxiv_2311_05311.hessianMatrix_diagAup1`,
  `Papers.arxiv_2311_05311.hessianMatrix_diagAup1_onesVec`,
  `Papers.arxiv_2311_05311.hessianMatrix_diagAup1_onesVec_posDef`,
  `Papers.arxiv_2311_05311.bandedPart_hessianMatrix_diagAup1_onesVec_posDef`,
  `Papers.arxiv_2311_05311.diagAup1_newtonGSOR_converges_at_onesVec`,
  `Papers.arxiv_2311_05311.not_convexOn_diagAup1`.

## Source correspondence

From `SubS23.tex`:

* Example 3.1 (`LIARWHD`, lines 279–284): `Papers.arxiv_2311_05311.liarwhd`,
  `Papers.arxiv_2311_05311.isMinOn_liarwhd_iff`, `Papers.arxiv_2311_05311.gradient_liarwhd`,
  `Papers.arxiv_2311_05311.hessianMatrix_liarwhd`,
  `Papers.arxiv_2311_05311.hessianMatrix_liarwhd_onesVec`,
  `Papers.arxiv_2311_05311.liarwhd_newtonGSOR_converges_at_onesVec`,
  `Papers.arxiv_2311_05311.not_convexOn_liarwhd`.
* Example 3.2 (`DIAG-AUP1`, lines 365–370): `Papers.arxiv_2311_05311.diagAup1`,
  `Papers.arxiv_2311_05311.isMinOn_diagAup1_iff`,
  `Papers.arxiv_2311_05311.diagAup1_alt_minimizers_Fin_ge_two`,
  `Papers.arxiv_2311_05311.gradient_diagAup1`, `Papers.arxiv_2311_05311.hessianMatrix_diagAup1`,
  `Papers.arxiv_2311_05311.hessianMatrix_diagAup1_onesVec`,
  `Papers.arxiv_2311_05311.diagAup1_newtonGSOR_converges_at_onesVec`,
  `Papers.arxiv_2311_05311.not_convexOn_diagAup1`.

## Formalization Notes

* Non-convexity of `LIARWHD` and `DIAG-AUP1` (`Papers.arxiv_2311_05311.not_convexOn_liarwhd`,
  `Papers.arxiv_2311_05311.not_convexOn_diagAup1`), despite the Section 1 convexity assumption on
  `f`.
* Non-uniqueness of global minimizers for `DIAG-AUP1` (`n ≥ 2`): `2^{n - 1}` minimizers satisfy
  `x 0 = 1` and `x i = ±1` (`Papers.arxiv_2311_05311.isMinOn_diagAup1_iff`,
  `Papers.arxiv_2311_05311.diagAup1_alt_minimizers_Fin_ge_two`).
-/

@[expose] public section

open Filter Set Topology
open scoped Gradient Matrix RealInnerProductSpace

namespace Papers.arxiv_2311_05311

/-! ### 1. Benchmark helpers (`onesVec`, `coordSL`, and banded arrowhead SPD criterion) -/

section Helpers

/-- The all-ones vector `(1, …, 1) ∈ EuclideanSpace ℝ (Fin n)`. -/
noncomputable def onesVec (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))

/-- Definitional formula for `Papers.arxiv_2311_05311.onesVec`. -/
theorem onesVec_def (n : ℕ) : onesVec n = WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ)) := rfl

@[simp, grind =] theorem onesVec_apply (n : ℕ) (i : Fin n) : onesVec n i = 1 := rfl

/-- Coordinate projection `x ↦ x i` as a continuous linear functional on
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def coordSL (n : ℕ) (i : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  innerSL ℝ (EuclideanSpace.basisFun (Fin n) ℝ i)

/-- Definitional formula for `Papers.arxiv_2311_05311.coordSL`. -/
theorem coordSL_def (n : ℕ) (i : Fin n) :
    coordSL n i = innerSL ℝ (EuclideanSpace.basisFun (Fin n) ℝ i) := rfl

@[simp, grind =] theorem coordSL_apply (n : ℕ) (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    coordSL n i x = x i := by
  simp [coordSL_def, EuclideanSpace.basisFun_apply, PiLp.inner_apply]

private lemma hasGradientAt_arrowhead_quartic {n : ℕ} [NeZero n] (c₁ : ℝ)
    {φ : ℝ → ℝ} {φ' : ℝ → ℝ} (hφ : ∀ t : ℝ, HasDerivAt φ (φ' t) t)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦
        ∑ i : Fin n, c₁ * (y i ^ 2 - y 0) ^ 2 + ∑ i : Fin n, φ (y i))
      (WithLp.toLp 2 fun j : Fin n ↦
        (if j = 0 then -(2 * c₁) * ∑ i : Fin n, (x i ^ 2 - x 0) else 0) +
          (4 * c₁) * x j * (x j ^ 2 - x 0) + φ' (x j)) x := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    ∑ i : Fin n, ((2 * c₁ * (x i ^ 2 - x 0)) * (2 * x i)) • coordSL n i +
      (-(2 * c₁) * ∑ i : Fin n, (x i ^ 2 - x 0)) • coordSL n 0 +
      ∑ i : Fin n, (φ' (x i)) • coordSL n i
  have hhasF : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦
        ∑ i : Fin n, c₁ * (y i ^ 2 - y 0) ^ 2 + ∑ i : Fin n, φ (y i)) L x := by
    have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦
          ∑ i : Fin n, c₁ * (y i ^ 2 - y 0) ^ 2 + ∑ i : Fin n, φ (y i)) =
        fun y ↦ ∑ i : Fin n, c₁ * ((coordSL n i y) ^ 2 - coordSL n 0 y) ^ 2 +
          ∑ i : Fin n, φ (coordSL n i y) := by
      ext y; simp
    rw [heq]
    have hsum1 : HasFDerivAt
        (fun y ↦ ∑ i : Fin n, c₁ * ((coordSL n i y) ^ 2 - coordSL n 0 y) ^ 2)
        (∑ i : Fin n, (2 * c₁ * (x i ^ 2 - x 0)) •
          ((2 * x i) • coordSL n i - coordSL n 0)) x := by
      refine HasFDerivAt.fun_sum fun i _ ↦ ?_
      have hi : HasFDerivAt (coordSL n i) (coordSL n i) x := (coordSL n i).hasFDerivAt
      have h0 : HasFDerivAt (coordSL n 0) (coordSL n 0) x := (coordSL n 0).hasFDerivAt
      have hinner : HasFDerivAt (fun y ↦ (coordSL n i y) ^ 2 - coordSL n 0 y)
          ((2 * x i) • coordSL n i - coordSL n 0) x := by
        have hp := hi.pow 2
        refine (hp.sub h0).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
        simp only [sub_apply, smul_apply, coordSL_apply, smul_eq_mul, nsmul_eq_mul]
        ring
      have hmul := (hinner.pow 2).const_mul c₁
      refine hmul.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
      simp [coordSL_apply, smul_eq_mul]
      ring
    have hsum2 : HasFDerivAt (fun y ↦ ∑ i : Fin n, φ (coordSL n i y))
        (∑ i : Fin n, (φ' (x i)) • coordSL n i) x := by
      refine HasFDerivAt.fun_sum fun i _ ↦ ?_
      have hcomp := (hφ (coordSL n i x)).hasFDerivAt.comp x (coordSL n i).hasFDerivAt
      refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
      simp [coordSL_apply, smul_eq_mul, mul_comm]
    refine (hsum1.add hsum2).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
    simp only [L, add_apply, sum_apply,
      smul_apply, sub_apply, smul_eq_mul, coordSL_apply]
    have hdistrib :
        (∑ i : Fin n, 2 * c₁ * (x i ^ 2 - x 0) * (2 * x i * w i - w 0)) =
          (∑ i : Fin n, 2 * c₁ * (x i ^ 2 - x 0) * (2 * x i) * w i) +
            (-(2 * c₁) * ∑ i : Fin n, (x i ^ 2 - x 0)) * w 0 := by
      have h1 : ∀ i : Fin n, 2 * c₁ * (x i ^ 2 - x 0) * (2 * x i * w i - w 0) =
          2 * c₁ * (x i ^ 2 - x 0) * (2 * x i) * w i -
            (2 * c₁ * (x i ^ 2 - x 0)) * w 0 := fun i ↦ by ring
      simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [← Finset.sum_sub_distrib]
      have h2 : (∑ i : Fin n, 2 * c₁ * (x i ^ 2 - x 0)) =
          (2 * c₁) * ∑ i : Fin n, (x i ^ 2 - x 0) := by
        rw [Finset.mul_sum]
      rw [h2, Finset.sum_sub_distrib]
      ring
    linarith
  have hdual_apply : ∀ j : Fin n,
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm L) j =
        (if j = 0 then -(2 * c₁) * ∑ i : Fin n, (x i ^ 2 - x 0) else 0) +
          (4 * c₁) * x j * (x j ^ 2 - x 0) + φ' (x j) := by
    intro j
    have hj : ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm L) j =
        L (EuclideanSpace.basisFun (Fin n) ℝ j) := by
      have hinner : ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm L) j =
          ⟪(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm L,
            EuclideanSpace.basisFun (Fin n) ℝ j⟫ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [EuclideanSpace.basisFun_apply, PiLp.ofLp_single, dotProduct, star_trivial]
        symm
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj
          have hk0 : (Pi.single j (1 : ℝ) : Fin n → ℝ) k = 0 :=
            Pi.single_eq_of_ne (M := fun _ ↦ ℝ) hkj (1 : ℝ)
          simp [hk0]
        · intro hnj; exact False.elim (hnj (Finset.mem_univ j))
      rw [hinner, ← InnerProductSpace.toDual_apply_apply,
        LinearIsometryEquiv.apply_symm_apply]
    rw [hj]
    simp only [L, add_apply, sum_apply,
      smul_apply, smul_eq_mul, coordSL_apply, EuclideanSpace.basisFun_apply,
      PiLp.ofLp_single]
    have hk1 : (∑ i : Fin n, 2 * c₁ * (x i ^ 2 - x 0) * (2 * x i) *
        ((Pi.single j (1 : ℝ) : Fin n → ℝ) i)) = 4 * c₁ * x j * (x j ^ 2 - x 0) := by
      rw [Finset.sum_eq_single j]
      · simp; ring
      · intro i _ hij; simp [Pi.single_eq_of_ne hij]
      · intro hnj; exact False.elim (hnj (Finset.mem_univ j))
    have hk2 : (∑ i : Fin n, φ' (x i) * ((Pi.single j (1 : ℝ) : Fin n → ℝ) i)) =
        φ' (x j) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [Pi.single_eq_of_ne hij]
      · intro hnj; exact False.elim (hnj (Finset.mem_univ j))
    rw [hk1, hk2]
    by_cases hj0 : j = 0
    · subst hj0; simp; ring
    · have hsingle0 : (Pi.single j (1 : ℝ) : Fin n → ℝ) 0 = 0 :=
        Pi.single_eq_of_ne (M := fun _ ↦ ℝ) (Ne.symm hj0) (1 : ℝ)
      simp only [hj0, ↓reduceIte, hsingle0]
      ring
  have hdual_eq : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm L =
      (WithLp.toLp 2 fun j : Fin n ↦
        (if j = 0 then -(2 * c₁) * ∑ i : Fin n, (x i ^ 2 - x 0) else 0) +
          (4 * c₁) * x j * (x j ^ 2 - x 0) + φ' (x j)) :=
    WithLp.ofLp_injective 2 (funext hdual_apply)
  exact hdual_eq ▸ hhasF.hasGradientAt

private lemma arrowhead_posDef_of_filter {n : ℕ} [NeZero n] (S : Fin n → Prop)
    [DecidablePred S] {a₀ b c₁ d : ℝ} (ha₀ : 0 < a₀) (hd : 0 < d) (hbc : b ^ 2 ≤ d * c₁)
    {M : Matrix (Fin n) (Fin n) ℝ} (hSym : M.IsSymm)
    (hM00 : M 0 0 = a₀ + ∑ i ∈ Finset.univ.erase (0 : Fin n), if S i then c₁ else 0)
    (hM0j : ∀ j : Fin n, j ≠ 0 → M 0 j = if S j then -b else 0)
    (hMi0 : ∀ i : Fin n, i ≠ 0 → M i 0 = if S i then -b else 0)
    (hMii : ∀ i : Fin n, i ≠ 0 → M i i = d)
    (hMij : ∀ i j : Fin n, i ≠ 0 → j ≠ 0 → i ≠ j → M i j = 0) :
    M.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hSym)
    fun x hx ↦ ?_
  have hsum_rows : ∀ i : Fin n,
      (M *ᵥ x) i = if i = 0 then
        (a₀ + ∑ j ∈ Finset.univ.erase (0 : Fin n), if S j then c₁ else 0) * x 0 +
          ∑ j ∈ Finset.univ.erase (0 : Fin n), (if S j then -b else 0) * x j
      else (if S i then -b else 0) * x 0 + d * x i := by
    intro i
    rw [Matrix.mulVec, dotProduct,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin n))]
    by_cases hi : i = 0
    · subst hi
      simp only [↓reduceIte, hM00]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [hM0j j (Finset.mem_erase.mp hj).1]
    · simp only [hi, ↓reduceIte, hMi0 i hi]
      congr 1
      rw [Finset.sum_eq_single i]
      · rw [hMii i hi]
      · intro j hj hji
        exact mul_eq_zero_of_left (hMij i j hi (Finset.mem_erase.mp hj).1 hji.symm) _
      · intro hni
        exact False.elim (hni (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩))
  have hquad : star x ⬝ᵥ (M *ᵥ x) =
      a₀ * (x 0) ^ 2 + ∑ i ∈ Finset.univ.erase (0 : Fin n),
        if S i then c₁ * (x 0) ^ 2 - 2 * b * (x 0) * (x i) + d * (x i) ^ 2
        else d * (x i) ^ 2 := by
    rw [dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin n))]
    simp only [Pi.star_apply, star_trivial, hsum_rows 0, ↓reduceIte]
    have htail : ∑ i ∈ Finset.univ.erase (0 : Fin n), x i * (M *ᵥ x) i =
        ∑ i ∈ Finset.univ.erase (0 : Fin n),
          ((if S i then -b else 0) * x 0 * x i + d * (x i) ^ 2) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
      simp only [hsum_rows i, hi0, ↓reduceIte]
      ring
    rw [htail, Finset.sum_add_distrib]
    have hsplit0 : x 0 * ((a₀ + ∑ j ∈ Finset.univ.erase (0 : Fin n), if S j then c₁ else 0) * x 0 +
          ∑ j ∈ Finset.univ.erase (0 : Fin n), (if S j then -b else 0) * x j) =
        a₀ * (x 0) ^ 2 + ∑ j ∈ Finset.univ.erase (0 : Fin n),
          ((if S j then c₁ else 0) * (x 0) ^ 2 + (if S j then -b else 0) * x 0 * x j) := by
      rw [mul_add, add_mul, Finset.sum_mul, mul_add, Finset.mul_sum, Finset.mul_sum,
        add_assoc]
      refine congrArg₂ (· + ·) (by ring) ?_
      rw [Finset.sum_add_distrib]
      refine congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun j _ ↦ by ring)
        (Finset.sum_congr rfl fun j _ ↦ by ring)
    rw [hsplit0]
    have hmerge : (∑ j ∈ Finset.univ.erase (0 : Fin n),
          ((if S j then c₁ else 0) * (x 0) ^ 2 + (if S j then -b else 0) * x 0 * x j)) +
        (∑ i ∈ Finset.univ.erase (0 : Fin n),
          (if S i then -b else 0) * x 0 * x i + ∑ i ∈ Finset.univ.erase (0 : Fin n), d * x i ^ 2) =
        ∑ i ∈ Finset.univ.erase (0 : Fin n),
          if S i then c₁ * (x 0) ^ 2 - 2 * b * (x 0) * (x i) + d * (x i) ^ 2
          else d * (x i) ^ 2 := by
      rw [← add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> ring
    linarith
  have hterm_nn : ∀ i ∈ Finset.univ.erase (0 : Fin n),
      0 ≤ (if S i then c₁ * (x 0) ^ 2 - 2 * b * (x 0) * (x i) + d * (x i) ^ 2
        else d * (x i) ^ 2) := by
    intro i _
    split_ifs with hSi
    · have hdisc : d * (c₁ * (x 0) ^ 2 - 2 * b * (x 0) * (x i) + d * (x i) ^ 2) =
          (d * x i - b * x 0) ^ 2 + (d * c₁ - b ^ 2) * (x 0) ^ 2 := by ring
      have hrhs : 0 ≤ (d * x i - b * x 0) ^ 2 + (d * c₁ - b ^ 2) * (x 0) ^ 2 :=
        add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hbc) (sq_nonneg _))
      exact nonneg_of_mul_nonneg_right (hdisc ▸ hrhs) hd
    · exact mul_nonneg hd.le (sq_nonneg _)
  have hsum_nn : 0 ≤ ∑ i ∈ Finset.univ.erase (0 : Fin n),
      if S i then c₁ * (x 0) ^ 2 - 2 * b * (x 0) * (x i) + d * (x i) ^ 2
      else d * (x i) ^ 2 := Finset.sum_nonneg hterm_nn
  rw [hquad]
  by_cases hx0 : x 0 = 0
  · obtain ⟨i, hi⟩ : ∃ i : Fin n, x i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hx (funext hall)
    have hi0 : i ≠ 0 := fun h ↦ hi (h ▸ hx0)
    have hi_mem : i ∈ Finset.univ.erase (0 : Fin n) :=
      Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩
    have hti_pos : 0 <
        (if S i then c₁ * (x 0) ^ 2 - 2 * b * (x 0) * (x i) + d * (x i) ^ 2
          else d * (x i) ^ 2) := by
      rw [hx0]
      split_ifs with hSi
      · have heq : c₁ * (0 : ℝ) ^ 2 - 2 * b * 0 * x i + d * x i ^ 2 = d * x i ^ 2 := by ring
        rw [heq]
        exact mul_pos hd (sq_pos_of_ne_zero hi)
      · exact mul_pos hd (sq_pos_of_ne_zero hi)
    have hsum_pos : 0 < ∑ j ∈ Finset.univ.erase (0 : Fin n),
        if S j then c₁ * (x 0) ^ 2 - 2 * b * (x 0) * (x j) + d * (x j) ^ 2
        else d * (x j) ^ 2 :=
      lt_of_lt_of_le hti_pos (Finset.single_le_sum hterm_nn hi_mem)
    linarith [mul_nonneg ha₀.le (sq_nonneg (x 0))]
  · have ha₀_pos : 0 < a₀ * (x 0) ^ 2 := mul_pos ha₀ (sq_pos_of_ne_zero hx0)
    linarith

/-- Arrowhead SPD characterization for any symmetric bandwidth `m : ℕ` on arrowhead matrices
`H` with `H 0 0 = a₀ + (n - 1) * c₁`, `H 0 j = H j 0 = -b`, `H i i = d`, `0` elsewhere. -/
private lemma bandedPart_arrowhead_posDef {n : ℕ} [NeZero n] (m : ℕ) {a₀ b c₁ d : ℝ}
    (ha₀ : 0 < a₀) (hd : 0 < d) (hbc : b ^ 2 ≤ d * c₁)
    {H : Matrix (Fin n) (Fin n) ℝ} (hSym : H.IsSymm)
    (hH00 : H 0 0 = a₀ + ((n : ℝ) - 1) * c₁)
    (hH0j : ∀ j : Fin n, j ≠ 0 → H 0 j = -b)
    (hHi0 : ∀ i : Fin n, i ≠ 0 → H i 0 = -b)
    (hHii : ∀ i : Fin n, i ≠ 0 → H i i = d)
    (hHij : ∀ i j : Fin n, i ≠ 0 → j ≠ 0 → i ≠ j → H i j = 0) :
    (Matrix.bandedPart m H).PosDef := by
  let S : Fin n → Prop := fun i ↦ i.val ≤ m
  have ha₀' : 0 < a₀ + ((n : ℝ) - 1 - ↑(Finset.filter (fun i : Fin n ↦ S i)
      (Finset.univ.erase 0)).card) * c₁ := by
    have hcard : (Finset.filter (fun i : Fin n ↦ S i) (Finset.univ.erase 0)).card ≤
        (Finset.univ.erase (0 : Fin n)).card := Finset.card_filter_le _ _
    have hcard_univ : (Finset.univ.erase (0 : Fin n)).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have hle : ((Finset.filter (fun i : Fin n ↦ S i) (Finset.univ.erase 0)).card : ℝ) ≤
        (n : ℝ) - 1 := by
      have hn1 : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
      have hnat : (Finset.filter (fun i : Fin n ↦ S i) (Finset.univ.erase 0)).card ≤ n - 1 :=
        hcard.trans_eq hcard_univ
      have hnat' : (Finset.filter (fun i : Fin n ↦ S i) (Finset.univ.erase 0)).card + 1 ≤ n := by
        omega
      have hr : ((Finset.filter (fun i : Fin n ↦ S i) (Finset.univ.erase 0)).card : ℝ) + 1 ≤
          (n : ℝ) := by exact_mod_cast hnat'
      linarith
    have hc1_nn : 0 ≤ c₁ := by
      have hsq : 0 ≤ b ^ 2 := sq_nonneg b
      exact nonneg_of_mul_nonneg_right (hsq.trans hbc) hd
    nlinarith
  have hsum_c1 : (∑ i ∈ Finset.univ.erase (0 : Fin n), if S i then c₁ else 0) =
      ↑(Finset.filter (fun i : Fin n ↦ S i) (Finset.univ.erase 0)).card * c₁ := by
    simp [Finset.sum_ite]
  refine arrowhead_posDef_of_filter S ha₀' hd hbc (Matrix.isSymm_bandedPart hSym) ?_ ?_ ?_ ?_ ?_
  · simp [Matrix.bandedPart_apply, Nat.dist_self, hH00, hsum_c1]
    ring
  · intro j hj
    have hd0j : Nat.dist (0 : Fin n).val j.val = j.val := Nat.dist_zero_left j.val
    rw [Matrix.bandedPart_apply, hd0j]
    by_cases hjS : S j
    · have hjS' : j.val ≤ m := hjS
      simp [S, hjS', hH0j j hj]
    · have hjS' : ¬ j.val ≤ m := hjS
      simp [S, hjS']
  · intro i hi
    have hdi0 : Nat.dist i.val (0 : Fin n).val = i.val := Nat.dist_zero_right i.val
    rw [Matrix.bandedPart_apply, hdi0]
    by_cases hiS : S i
    · have hiS' : i.val ≤ m := hiS
      simp [S, hiS', hHi0 i hi]
    · have hiS' : ¬ i.val ≤ m := hiS
      simp [S, hiS']
  · intro i hi
    simp [Matrix.bandedPart_apply, Nat.dist_self, hHii i hi]
  · intro i j hi hj hij
    rw [Matrix.bandedPart_apply, hHij i j hi hj hij, ite_self]

/-- Unbanded arrowhead SPD criterion (applying `bandedPart_arrowhead_posDef` with `m = n`). -/
private lemma arrowhead_posDef {n : ℕ} [NeZero n] {a₀ b c₁ d : ℝ}
    (ha₀ : 0 < a₀) (hd : 0 < d) (hbc : b ^ 2 ≤ d * c₁)
    {H : Matrix (Fin n) (Fin n) ℝ} (hSym : H.IsSymm)
    (hH00 : H 0 0 = a₀ + ((n : ℝ) - 1) * c₁)
    (hH0j : ∀ j : Fin n, j ≠ 0 → H 0 j = -b)
    (hHi0 : ∀ i : Fin n, i ≠ 0 → H i 0 = -b)
    (hHii : ∀ i : Fin n, i ≠ 0 → H i i = d)
    (hHij : ∀ i j : Fin n, i ≠ 0 → j ≠ 0 → i ≠ j → H i j = 0) :
    H.PosDef := by
  have hbp := bandedPart_arrowhead_posDef n ha₀ hd hbc hSym hH00 hH0j hHi0 hHii hHij
  have hfull : Matrix.bandedPart n H = H := by
    ext i j
    have hdij : Nat.dist i.val j.val ≤ n := by rw [Nat.dist_eq_max_sub_min]; omega
    simp [Matrix.bandedPart_apply, hdij]
  rwa [hfull] at hbp

/-- Shared closed-form Hessian computation for `x ↦ ∑ i, c₁ * (x i ^ 2 - x 0) ^ 2 + ∑ i, φ(x i)`
evaluated through `hessianMatrix_apply` and `TauCeti.fderiv_gradient`. -/
private lemma hessianMatrix_arrowhead_quartic {n : ℕ} [NeZero n] (c₁ : ℝ)
    {φ φ' φ'' : ℝ → ℝ} (hφ : ∀ t : ℝ, HasDerivAt φ (φ' t) t)
    (hφ' : ∀ t : ℝ, HasDerivAt φ' (φ'' t) t)
    (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    hessianMatrix (fun y : EuclideanSpace ℝ (Fin n) ↦
        ∑ r : Fin n, c₁ * (y r ^ 2 - y 0) ^ 2 + ∑ r : Fin n, φ (y r)) x i j =
      if i = 0 ∧ j = 0 then
        2 * c₁ * (n : ℝ) + 12 * c₁ * x 0 ^ 2 - 12 * c₁ * x 0 + φ'' (x 0)
      else if i = 0 ∧ j ≠ 0 then -4 * c₁ * x j
      else if i ≠ 0 ∧ j = 0 then -4 * c₁ * x i
      else if i = j then 12 * c₁ * x i ^ 2 - 4 * c₁ * x 0 + φ'' (x i)
      else 0 := by
  let F : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
    ∑ r : Fin n, c₁ * (y r ^ 2 - y 0) ^ 2 + ∑ r : Fin n, φ (y r)
  have hgrad_fun : ∇ F = fun y : EuclideanSpace ℝ (Fin n) ↦
      WithLp.toLp 2 fun r : Fin n ↦
        (if r = 0 then -(2 * c₁) * ∑ s : Fin n, (y s ^ 2 - y 0) else 0) +
          (4 * c₁) * y r * (y r ^ 2 - y 0) + φ' (y r) := by
    ext y r
    exact congrArg (fun u : EuclideanSpace ℝ (Fin n) ↦ u r)
      (hasGradientAt_arrowhead_quartic c₁ hφ y).gradient
  let rowCLM (r : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    (if r = 0 then
        (2 * c₁ * (n : ℝ) - 12 * c₁ * x 0 + 12 * c₁ * x 0 ^ 2 + φ'' (x 0)) • coordSL n 0 +
          ∑ s ∈ Finset.univ.erase (0 : Fin n), (-4 * c₁ * x s) • coordSL n s
      else (-4 * c₁ * x r) • coordSL n 0 +
        (12 * c₁ * x r ^ 2 - 4 * c₁ * x 0 + φ'' (x r)) • coordSL n r)
  have hrow_deriv : ∀ r : Fin n, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦
      (if r = 0 then -(2 * c₁) * ∑ s : Fin n, (y s ^ 2 - y 0) else 0) +
        (4 * c₁) * y r * (y r ^ 2 - y 0) + φ' (y r)) (rowCLM r) x := by
    intro r
    have h0 : HasFDerivAt (coordSL n 0) (coordSL n 0) x := (coordSL n 0).hasFDerivAt
    have hr_f : HasFDerivAt (coordSL n r) (coordSL n r) x := (coordSL n r).hasFDerivAt
    have hterm1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦
        if r = 0 then -(2 * c₁) * ∑ s : Fin n, ((coordSL n s y) ^ 2 - coordSL n 0 y) else 0)
        (if r = 0 then ∑ s : Fin n, (-(2 * c₁)) • ((2 * x s) • coordSL n s - coordSL n 0)
          else 0) x := by
      by_cases hr : r = 0
      · simp only [hr, ↓reduceIte]
        have hsum : HasFDerivAt (fun y ↦ ∑ s : Fin n, ((coordSL n s y) ^ 2 - coordSL n 0 y))
            (∑ s : Fin n, ((2 * x s) • coordSL n s - coordSL n 0)) x := by
          refine HasFDerivAt.fun_sum fun s _ ↦ ?_
          have hs : HasFDerivAt (coordSL n s) (coordSL n s) x := (coordSL n s).hasFDerivAt
          have hp := hs.pow 2
          have hsub := hp.sub h0
          refine hsub.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
          simp only [sub_apply, smul_apply, coordSL_apply, smul_eq_mul, nsmul_eq_mul]
          ring
        refine (hsum.const_mul (-(2 * c₁))).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
        simp only [smul_apply, sum_apply, sub_apply,
          smul_eq_mul, Finset.mul_sum]
      · simp only [hr, ↓reduceIte]
        exact hasFDerivAt_const 0 x
    have hterm2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦
        (4 * c₁) * coordSL n r y * ((coordSL n r y) ^ 2 - coordSL n 0 y))
        ((12 * c₁ * x r ^ 2 - 4 * c₁ * x 0) • coordSL n r +
          (-4 * c₁ * x r) • coordSL n 0) x := by
      have hr_pow : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (coordSL n r y) ^ 3)
          ((3 * x r ^ 2) • coordSL n r) x := by
        have h := hr_f.pow 3
        simpa [coordSL_apply] using h
      have hr0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ coordSL n r y * coordSL n 0 y)
          (x r • coordSL n 0 + x 0 • coordSL n r) x := by
        convert hr_f.mul h0 using 1
        ext w
        simp [coordSL_apply, smul_eq_mul]
      have heq_f : (fun y : EuclideanSpace ℝ (Fin n) ↦
            (4 * c₁) * coordSL n r y * ((coordSL n r y) ^ 2 - coordSL n 0 y)) =
          fun y ↦ (4 * c₁) * (coordSL n r y) ^ 3 -
            (4 * c₁) * (coordSL n r y * coordSL n 0 y) := by
        ext y; ring
      rw [heq_f]
      refine ((hr_pow.const_mul (4 * c₁)).sub (hr0.const_mul (4 * c₁))).congr_fderiv
        (ContinuousLinearMap.ext fun w ↦ ?_)
      simp [coordSL_apply, smul_eq_mul]
      ring
    have hterm3 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ φ' (coordSL n r y))
        ((φ'' (x r)) • coordSL n r) x := by
      have hcomp := (hφ' (coordSL n r x)).hasFDerivAt.comp x hr_f
      refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
      simp [coordSL_apply, smul_eq_mul, mul_comm]
    have heq_row : (fun y : EuclideanSpace ℝ (Fin n) ↦
          (if r = 0 then -(2 * c₁) * ∑ s : Fin n, (y s ^ 2 - y 0) else 0) +
            (4 * c₁) * y r * (y r ^ 2 - y 0) + φ' (y r)) =
        fun y ↦ (if r = 0 then -(2 * c₁) * ∑ s : Fin n, ((coordSL n s y) ^ 2 - coordSL n 0 y)
            else 0) + (4 * c₁) * coordSL n r y * ((coordSL n r y) ^ 2 - coordSL n 0 y) +
          φ' (coordSL n r y) := by
      ext y; simp [coordSL_apply]
    rw [heq_row]
    refine ((hterm1.add hterm2).add hterm3).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
    by_cases hr : r = 0
    · subst hr
      simp only [rowCLM, ↓reduceIte, add_apply, sum_apply, smul_apply,
        sub_apply, smul_eq_mul, coordSL_apply]
      have hsum_all : (∑ s : Fin n, -(2 * c₁) * (2 * x s * w s - w 0)) =
          (∑ s : Fin n, (-4 * c₁ * x s) * w s) + 2 * c₁ * (n : ℝ) * w 0 := by
        have hpt : ∀ s : Fin n, -(2 * c₁) * (2 * x s * w s - w 0) =
            (-4 * c₁ * x s) * w s + 2 * c₁ * w 0 := fun s ↦ by ring
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        ring
      have hsplit_all := Finset.add_sum_erase Finset.univ
        (fun s : Fin n ↦ (-4 * c₁ * x s) * w s) (Finset.mem_univ (0 : Fin n))
      rw [hsum_all, ← hsplit_all]
      ring
    · simp only [rowCLM, hr, ↓reduceIte, add_apply, zero_apply,
        smul_apply, smul_eq_mul, coordSL_apply]
      ring
  let Hlin : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ∑ r : Fin n, (rowCLM r).smulRight (EuclideanSpace.basisFun (Fin n) ℝ r)
  have hfgrad : HasFDerivAt (∇ F) Hlin x := by
    rw [hgrad_fun]
    have heq_vec : (fun y : EuclideanSpace ℝ (Fin n) ↦
          WithLp.toLp 2 fun r : Fin n ↦
            (if r = 0 then -(2 * c₁) * ∑ s : Fin n, (y s ^ 2 - y 0) else 0) +
              (4 * c₁) * y r * (y r ^ 2 - y 0) + φ' (y r)) =
        fun y ↦ ∑ r : Fin n,
          ((if r = 0 then -(2 * c₁) * ∑ s : Fin n, (y s ^ 2 - y 0) else 0) +
            (4 * c₁) * y r * (y r ^ 2 - y 0) + φ' (y r)) •
            EuclideanSpace.basisFun (Fin n) ℝ r := by
      ext y r
      simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
        smul_eq_mul, EuclideanSpace.basisFun_apply, PiLp.ofLp_single]
      symm
      rw [Finset.sum_eq_single r]
      · simp
      · intro s _ hsr
        simp [Pi.single_eq_of_ne (Ne.symm hsr)]
      · intro hnr; exact False.elim (hnr (Finset.mem_univ r))
    rw [heq_vec]
    exact HasFDerivAt.fun_sum fun r _ ↦ (hrow_deriv r).smul_const _
  have hop : TauCeti.hessianOperator F x = Hlin := by
    rw [← TauCeti.fderiv_gradient, hfgrad.fderiv]
  change hessianMatrix F x i j = _
  rw [hessianMatrix_apply, ← TauCeti.inner_hessianOperator_left, hop]
  simp only [Hlin, sum_apply, ContinuousLinearMap.smulRight_apply,
    sum_inner, real_inner_smul_left]
  have hon : ∀ r : Fin n, ⟪EuclideanSpace.basisFun (Fin n) ℝ r,
      EuclideanSpace.basisFun (Fin n) ℝ i⟫ = if r = i then 1 else 0 := by
    intro r
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [EuclideanSpace.basisFun_apply, PiLp.ofLp_single, dotProduct, star_trivial]
    rw [Finset.sum_eq_single i]
    · by_cases hri : r = i <;> simp [hri]
    · intro k _ hki; simp [Pi.single_eq_of_ne hki]
    · intro hni; exact False.elim (hni (Finset.mem_univ i))
  simp only [hon, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp only [rowCLM]
  by_cases hi0 : i = 0
  · subst hi0
    simp only [↓reduceIte, add_apply, sum_apply, smul_apply, smul_eq_mul, coordSL_apply,
      EuclideanSpace.basisFun_apply, PiLp.ofLp_single]
    by_cases hj0 : j = 0
    · subst hj0
      have hsum0 : (∑ s ∈ Finset.univ.erase (0 : Fin n),
          -4 * c₁ * x s * ((Pi.single 0 (1 : ℝ) : Fin n → ℝ) s)) = 0 := by
        refine Finset.sum_eq_zero fun s hs ↦ ?_
        simp [Pi.single_eq_of_ne (Finset.mem_erase.mp hs).1]
      simp only [and_self, ↓reduceIte, hsum0]
      simp; ring
    · have hsum_j : (∑ s ∈ Finset.univ.erase (0 : Fin n),
          -4 * c₁ * x s * ((Pi.single j (1 : ℝ) : Fin n → ℝ) s)) = -4 * c₁ * x j := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro s _ hsj; simp [Pi.single_eq_of_ne hsj]
        · intro hnj; exact False.elim (hnj (Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ j⟩))
      have h10 : (Pi.single j (1 : ℝ) : Fin n → ℝ) 0 = 0 :=
        Pi.single_eq_of_ne (M := fun _ ↦ ℝ) (Ne.symm hj0) (1 : ℝ)
      simp only [hj0, and_false, ↓reduceIte, ne_eq, not_false_eq_true, and_self, h10, hsum_j]
      ring
  · simp only [hi0, ↓reduceIte, add_apply, smul_apply, smul_eq_mul, coordSL_apply,
      EuclideanSpace.basisFun_apply, PiLp.ofLp_single]
    by_cases hj0 : j = 0
    · subst hj0
      simp [hi0]
    · by_cases hij : i = j
      · subst hij
        simp [hi0]
      · simp [hi0, hj0, hij]

/-- Generic smooth arrowhead non-convexity helper along constant vectors `u = c₁ • onesVec n`
and `v = c₂ • onesVec n` whose midpoint strictly exceeds the midpoint average. -/
private lemma not_convexOn_of_midpoint {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (u v : EuclideanSpace ℝ (Fin n))
    (hfail : ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) |> fun w ↦
      (1 / 2 : ℝ) * f u + (1 / 2 : ℝ) * f v < f w) :
    ¬ ConvexOn ℝ univ f := by
  intro hconv
  have hineq := hconv.2 (mem_univ u) (mem_univ v)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hineq
  linarith

end Helpers

/-! ### 2. Example 3.1: The LIARWHD objective -/

section Liarwhd

/-- **LIARWHD objective `(3.1)`**:
`f(x) = ∑ i : Fin n, 4 * (x i ^ 2 - x 0) ^ 2 + ∑ i : Fin n, (x i - 1) ^ 2`. -/
def liarwhd {n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, 4 * (x i ^ 2 - x 0) ^ 2 + ∑ i : Fin n, (x i - 1) ^ 2

/-- Definitional formula for `Papers.arxiv_2311_05311.liarwhd`. -/
theorem liarwhd_def {n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin n)) :
    liarwhd x = ∑ i : Fin n, 4 * (x i ^ 2 - x 0) ^ 2 + ∑ i : Fin n, (x i - 1) ^ 2 := rfl

/-- `Papers.arxiv_2311_05311.liarwhd` is smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_liarwhd (n : ℕ) [NeZero n] :
    ContDiff ℝ ⊤ (liarwhd (n := n)) := by
  have heq : liarwhd (n := n) = fun x ↦
      ∑ i : Fin n, (4 : ℝ) * ((coordSL n i x) ^ 2 - coordSL n 0 x) ^ 2 +
        ∑ i : Fin n, (coordSL n i x - 1) ^ 2 := by
    ext x
    simp [liarwhd_def]
  rw [heq]
  refine (ContDiff.sum fun i _ ↦ ?_).add (ContDiff.sum fun i _ ↦ ?_)
  · exact contDiff_const.mul
      ((((coordSL n i).contDiff.pow 2).sub (coordSL n 0).contDiff).pow 2)
  · exact ((coordSL n i).contDiff.sub contDiff_const).pow 2

/-- Nonnegativity of `liarwhd`: `0 ≤ liarwhd x` for all `x`. -/
theorem liarwhd_nonneg {n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ liarwhd x := by
  rw [liarwhd_def]
  exact add_nonneg
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (by norm_num) (sq_nonneg _))
    (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)

/-- `liarwhd` vanishes at `(1, …, 1)`. -/
@[simp, grind =] theorem liarwhd_onesVec (n : ℕ) [NeZero n] : liarwhd (onesVec n) = 0 := by
  simp [liarwhd_def]

/-- `liarwhd x = 0` iff `x = onesVec n`. -/
theorem liarwhd_eq_zero_iff {n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin n)) :
    liarwhd x = 0 ↔ x = onesVec n := by
  refine ⟨fun hx ↦ ?_, fun h ↦ h ▸ liarwhd_onesVec n⟩
  have hs1 : 0 ≤ ∑ i : Fin n, 4 * (x i ^ 2 - x 0) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (by norm_num) (sq_nonneg _)
  have hs2 : 0 ≤ ∑ i : Fin n, (x i - 1) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  rw [liarwhd_def] at hx
  have hs2_0 : ∑ i : Fin n, (x i - 1) ^ 2 = 0 := by linarith
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _)] at hs2_0
  ext i
  have hxi := hs2_0 i (Finset.mem_univ i)
  rw [sq_eq_zero_iff, sub_eq_zero] at hxi
  simp [hxi]

/-- Global minimizer equivalence: `x` globally minimizes `liarwhd` iff `x = onesVec n`. -/
theorem isMinOn_liarwhd_iff {n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin n)) :
    IsMinOn liarwhd univ x ↔ x = onesVec n := by
  refine ⟨fun hmin ↦ ?_, fun h ↦ ?_⟩
  · have hle : liarwhd x ≤ liarwhd (onesVec n) := hmin (mem_univ _)
    rw [liarwhd_onesVec] at hle
    exact (liarwhd_eq_zero_iff x).mp (le_antisymm hle (liarwhd_nonneg x))
  · subst h
    intro y _
    rw [liarwhd_onesVec]
    exact liarwhd_nonneg y

/-- `(1, …, 1)` is the unique global minimizer of `liarwhd`. -/
theorem isMinOn_liarwhd_onesVec (n : ℕ) [NeZero n] : IsMinOn liarwhd univ (onesVec n) :=
  (isMinOn_liarwhd_iff (onesVec n)).mpr rfl

/-- Closed-form gradient of `liarwhd`. -/
theorem gradient_liarwhd {n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    ∇ liarwhd x j =
      (if j = 0 then -8 * ∑ i : Fin n, (x i ^ 2 - x 0) else 0) +
        16 * x j * (x j ^ 2 - x 0) + 2 * (x j - 1) := by
  have hφ : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (s - 1) ^ 2) (2 * (t - 1)) t := fun t ↦ by
    have ht : HasDerivAt (fun s : ℝ ↦ s - 1) 1 t := (hasDerivAt_id t).sub_const 1
    have hmul := ht.mul ht
    have hsq : (fun s : ℝ ↦ (s - 1) ^ 2) = fun s ↦ (s - 1) * (s - 1) := funext fun s ↦ sq (s - 1)
    rw [hsq]
    exact hmul.congr_deriv (by ring)
  have hg := hasGradientAt_arrowhead_quartic (n := n) 4 hφ x
  have hfeq : (fun y : EuclideanSpace ℝ (Fin n) ↦
      ∑ i : Fin n, (4 : ℝ) * (y i ^ 2 - y 0) ^ 2 + ∑ i : Fin n, (y i - 1) ^ 2) = liarwhd := by
    ext y; rfl
  rw [hfeq] at hg
  have hgrad := congrArg (fun u : EuclideanSpace ℝ (Fin n) ↦ u j) hg.gradient
  rw [hgrad]
  norm_num

/-- Closed-form Hessian matrix entries of `liarwhd` at arbitrary `x : EuclideanSpace ℝ (Fin n)`. -/
theorem hessianMatrix_liarwhd {n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    hessianMatrix liarwhd x i j =
      if i = 0 ∧ j = 0 then 8 * (n : ℝ) + 48 * x 0 ^ 2 - 48 * x 0 + 2
      else if i = 0 ∧ j ≠ 0 then -16 * x j
      else if i ≠ 0 ∧ j = 0 then -16 * x i
      else if i = j then 48 * x i ^ 2 - 16 * x 0 + 2
      else 0 := by
  have hφ : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (s - 1) ^ 2) (2 * (t - 1)) t := fun t ↦ by
    have ht : HasDerivAt (fun s : ℝ ↦ s - 1) 1 t := (hasDerivAt_id t).sub_const 1
    have hmul := ht.mul ht
    have hsq : (fun s : ℝ ↦ (s - 1) ^ 2) = fun s ↦ (s - 1) * (s - 1) := funext fun s ↦ sq (s - 1)
    rw [hsq]
    exact hmul.congr_deriv (by ring)
  have hφ' : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ 2 * (s - 1)) 2 t := fun t ↦ by
    simpa using (((hasDerivAt_id t).sub_const 1).const_mul 2)
  have hH := hessianMatrix_arrowhead_quartic (n := n) 4 hφ hφ' x i j
  have hfeq : (fun y : EuclideanSpace ℝ (Fin n) ↦
      ∑ r : Fin n, (4 : ℝ) * (y r ^ 2 - y 0) ^ 2 + ∑ r : Fin n, (y r - 1) ^ 2) = liarwhd := by
    ext y; rfl
  rw [hfeq] at hH
  rw [hH]
  split_ifs <;> ring

/-- Specialization of the Hessian of `liarwhd` at the minimizer `onesVec n`:
`H_{00} = 8n + 2`, `H_{ii} = 34` (`i ≠ 0`), `H_{0j} = H_{j0} = -16` (`j ≠ 0`), and `0` elsewhere. -/
theorem hessianMatrix_liarwhd_onesVec (n : ℕ) [NeZero n] (i j : Fin n) :
    hessianMatrix liarwhd (onesVec n) i j =
      if i = 0 ∧ j = 0 then 8 * (n : ℝ) + 2
      else if i = 0 ∧ j ≠ 0 then -16
      else if i ≠ 0 ∧ j = 0 then -16
      else if i = j then 34
      else 0 := by
  rw [hessianMatrix_liarwhd]
  simp only [onesVec_apply, one_pow, mul_one]
  split_ifs <;> ring

/-- Every `m`-banded truncation `bandedPart m (hessianMatrix liarwhd (onesVec n))` is symmetric
positive definite uniformly for all `n ≥ 1` and all `m : ℕ`. -/
theorem bandedPart_hessianMatrix_liarwhd_onesVec_posDef (n : ℕ) [NeZero n] (m : ℕ) :
    (Matrix.bandedPart m (hessianMatrix liarwhd (onesVec n))).PosDef :=
  bandedPart_arrowhead_posDef m (a₀ := 10) (b := 16) (c₁ := 8) (d := 34)
    (by norm_num) (by norm_num) (by norm_num)
    (isSymm_hessianMatrix_of_contDiffAt
      ((contDiff_liarwhd n).contDiffAt.of_le le_top))
    (by rw [hessianMatrix_liarwhd_onesVec]; simp; ring)
    (fun j hj ↦ by rw [hessianMatrix_liarwhd_onesVec]; simp [hj])
    (fun i hi ↦ by rw [hessianMatrix_liarwhd_onesVec]; simp [hi])
    (fun i hi ↦ by rw [hessianMatrix_liarwhd_onesVec]; simp [hi])
    (fun i j hi hj hij ↦ by rw [hessianMatrix_liarwhd_onesVec]; simp [hi, hj, hij])

/-- The full Hessian `hessianMatrix liarwhd (onesVec n)` is symmetric positive definite for all
`n ≥ 1`. -/
theorem hessianMatrix_liarwhd_onesVec_posDef (n : ℕ) [NeZero n] :
    (hessianMatrix liarwhd (onesVec n)).PosDef :=
  arrowhead_posDef (a₀ := 10) (b := 16) (c₁ := 8) (d := 34)
    (by norm_num) (by norm_num) (by norm_num)
    (isSymm_hessianMatrix_of_contDiffAt
      ((contDiff_liarwhd n).contDiffAt.of_le le_top))
    (by rw [hessianMatrix_liarwhd_onesVec]; simp; ring)
    (fun j hj ↦ by rw [hessianMatrix_liarwhd_onesVec]; simp [hj])
    (fun i hi ↦ by rw [hessianMatrix_liarwhd_onesVec]; simp [hi])
    (fun i hi ↦ by rw [hessianMatrix_liarwhd_onesVec]; simp [hi])
    (fun i j hi hj hij ↦ by rw [hessianMatrix_liarwhd_onesVec]; simp [hi, hj, hij])

/-- For `n ≥ 3`, the `LIARWHD` Hessian at `onesVec n` fails strict row diagonal dominance
(`8n + 2 < 16(n - 1)` in row `0`, and indeed in row `1` when `n = 2`), so classical diagonal
dominance theorems do not apply, whereas Generalized Ostrowski–Reich proves convergence. -/
theorem liarwhd_onesVec_not_diagDom {n : ℕ} (hn : 3 ≤ n) :
    let _ : NeZero n := ⟨by omega⟩
    ¬ (hessianMatrix (liarwhd (n := n)) (onesVec n)).IsStrictlyRowDiagDominant := by
  have hnz : NeZero n := ⟨by omega⟩
  intro _ hdom
  rw [Matrix.isStrictlyRowDiagDominant_iff] at hdom
  have hrow0 := hdom 0
  rw [Matrix.offDiagRowSum_def] at hrow0
  have hoff0 : ∑ j ∈ Finset.univ.erase (0 : Fin n), ‖hessianMatrix liarwhd (onesVec n) 0 j‖ =
      ((n : ℝ) - 1) * 16 := by
    have hconst : ∀ j ∈ Finset.univ.erase (0 : Fin n),
        ‖hessianMatrix liarwhd (onesVec n) 0 j‖ = 16 := by
      intro j hj
      have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
      rw [hessianMatrix_liarwhd_onesVec]
      simp [hj0]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn1 : 1 ≤ n := by omega
    rw [Nat.cast_sub hn1, Nat.cast_one]
  have hdiag0 : ‖hessianMatrix liarwhd (onesVec n) 0 0‖ = 8 * (n : ℝ) + 2 := by
    rw [hessianMatrix_liarwhd_onesVec]
    simp only [and_self, ↓reduceIte,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 8 * (n : ℝ) + 2)]
  rw [hoff0, hdiag0] at hrow0
  have hn_real : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

/-- **Generalized Ostrowski–Reich convergence for `LIARWHD`**: for every `n ≥ 1`, every
bandwidth `m : ℕ`, every `ω ∈ Set.Ioo 0 2`, and every initial guess `d₀`, the inner GSOR
sequence at `onesVec n` converges to `0` (`newtonDir liarwhd (onesVec n)`), and step increments
vanish (`exists_gsorInnerIter_succ_sub_lt_of_posDef` guarantees finite termination). -/
theorem liarwhd_newtonGSOR_converges_at_onesVec (n : ℕ) [NeZero n] (m : ℕ) {ω : ℝ}
    (hω : ω ∈ Set.Ioo (0 : ℝ) 2) (d₀ : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun k : ℕ ↦ gsorInnerIter m ω liarwhd (onesVec n) d₀ k) atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ ↦
        gsorInnerIter m ω liarwhd (onesVec n) d₀ (k + 1) -
          gsorInnerIter m ω liarwhd (onesVec n) d₀ k) atTop (𝓝 0) := by
  have hgrad0 : ∇ liarwhd (onesVec n) = 0 := by
    ext j
    rw [gradient_liarwhd]
    simp
  have hdir0 : newtonDir liarwhd (onesVec n) = 0 := by
    ext i
    simp [newtonDir_apply, hgrad0]
  have hconv := gsorInnerIter_tendsto_newtonDir_of_posDef
    (hessianMatrix_liarwhd_onesVec_posDef n)
    (bandedPart_hessianMatrix_liarwhd_onesVec_posDef n m) hω d₀
  simpa [hdir0] using hconv

/-- **Non-convexity witness for `LIARWHD` (every dimension `n ≥ 1`)**: `liarwhd` is not convex on
`univ` (`½ f(¼,…) + ½ f(¾,…) < f(½,…)`), since evaluating along `c • onesVec n` reduces to
`n * (4 * (c² - c)² + (c - 1)²)`. -/
theorem not_convexOn_liarwhd (n : ℕ) [NeZero n] :
    ¬ ConvexOn ℝ univ (liarwhd (n := n)) := by
  let u : EuclideanSpace ℝ (Fin n) := (1 / 4 : ℝ) • onesVec n
  let v : EuclideanSpace ℝ (Fin n) := (3 / 4 : ℝ) • onesVec n
  refine not_convexOn_of_midpoint u v ?_
  have hval : ∀ c : ℝ, liarwhd (c • onesVec n) =
      (n : ℝ) * (4 * (c ^ 2 - c) ^ 2 + (c - 1) ^ 2) := by
    intro c
    simp only [liarwhd_def, PiLp.smul_apply, onesVec_apply, smul_eq_mul, mul_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hmid : ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) = (1 / 2 : ℝ) • onesVec n := by
    dsimp [u, v]
    rw [smul_smul, smul_smul, ← add_smul]
    norm_num
  have hmid_val : liarwhd ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) =
      (n : ℝ) * (1 / 2 : ℝ) := by
    rw [hmid, hval]
    ring
  have hu_val : liarwhd u = (n : ℝ) * (45 / 64 : ℝ) := by
    dsimp [u]; rw [hval]; ring
  have hv_val : liarwhd v = (n : ℝ) * (13 / 64 : ℝ) := by
    dsimp [v]; rw [hval]; ring
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  change (1 / 2 : ℝ) * liarwhd u + (1 / 2 : ℝ) * liarwhd v <
    liarwhd ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v)
  rw [hu_val, hv_val, hmid_val]
  nlinarith

end Liarwhd

/-! ### 3. Example 3.2: The DIAG-AUP1 objective -/

section DiagAup1

/-- **DIAG-AUP1 objective `(3.2)`**:
`f(x) = ∑ i : Fin n, 4 * (x i ^ 2 - x 0) ^ 2 + ∑ i : Fin n, (x i ^ 2 - 1) ^ 2`. -/
def diagAup1 {n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, 4 * (x i ^ 2 - x 0) ^ 2 + ∑ i : Fin n, (x i ^ 2 - 1) ^ 2

/-- Definitional formula for `Papers.arxiv_2311_05311.diagAup1`. -/
theorem diagAup1_def {n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin n)) :
    diagAup1 x = ∑ i : Fin n, 4 * (x i ^ 2 - x 0) ^ 2 + ∑ i : Fin n, (x i ^ 2 - 1) ^ 2 := rfl

/-- `Papers.arxiv_2311_05311.diagAup1` is smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_diagAup1 (n : ℕ) [NeZero n] :
    ContDiff ℝ ⊤ (diagAup1 (n := n)) := by
  have heq : diagAup1 (n := n) = fun x ↦
      ∑ i : Fin n, (4 : ℝ) * ((coordSL n i x) ^ 2 - coordSL n 0 x) ^ 2 +
        ∑ i : Fin n, ((coordSL n i x) ^ 2 - 1) ^ 2 := by
    ext x; simp [diagAup1_def]
  rw [heq]
  refine (ContDiff.sum fun i _ ↦ ?_).add (ContDiff.sum fun i _ ↦ ?_)
  · exact contDiff_const.mul
      ((((coordSL n i).contDiff.pow 2).sub (coordSL n 0).contDiff).pow 2)
  · exact (((coordSL n i).contDiff.pow 2).sub contDiff_const).pow 2

/-- Nonnegativity of `diagAup1`: `0 ≤ diagAup1 x` for all `x`. -/
theorem diagAup1_nonneg {n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ diagAup1 x := by
  rw [diagAup1_def]
  exact add_nonneg
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (by norm_num) (sq_nonneg _))
    (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)

/-- `diagAup1` vanishes at `(1, …, 1)`. -/
@[simp, grind =] theorem diagAup1_onesVec (n : ℕ) [NeZero n] : diagAup1 (onesVec n) = 0 := by
  simp [diagAup1_def]

/-- Exact zero-level characterization: `diagAup1 x = 0` iff `x 0 = 1` and
`∀ i, x i = 1 ∨ x i = -1`. -/
theorem diagAup1_eq_zero_iff {n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin n)) :
    diagAup1 x = 0 ↔ x 0 = 1 ∧ ∀ i : Fin n, x i = 1 ∨ x i = -1 := by
  refine ⟨fun hx ↦ ?_, fun ⟨hx0, hxi⟩ ↦ ?_⟩
  · have hs1 : 0 ≤ ∑ i : Fin n, 4 * (x i ^ 2 - x 0) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (by norm_num) (sq_nonneg _)
    have hs2 : 0 ≤ ∑ i : Fin n, (x i ^ 2 - 1) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    rw [diagAup1_def] at hx
    have hs1_0 : ∑ i : Fin n, 4 * (x i ^ 2 - x 0) ^ 2 = 0 := by linarith
    have hs2_0 : ∑ i : Fin n, (x i ^ 2 - 1) ^ 2 = 0 := by linarith
    rw [Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ ↦ mul_nonneg (by norm_num) (sq_nonneg _))] at hs1_0
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _)] at hs2_0
    have hsq_eq : ∀ i : Fin n, x i ^ 2 = 1 := fun i ↦ by
      have hi := hs2_0 i (Finset.mem_univ i)
      rw [sq_eq_zero_iff, sub_eq_zero] at hi
      exact hi
    have hx0_one : x 0 = 1 := by
      have h0 := hs1_0 0 (Finset.mem_univ 0)
      rw [mul_eq_zero] at h0
      have hsq : x 0 ^ 2 - x 0 = 0 := by
        rcases h0 with h4 | h0'
        · norm_num at h4
        · exact sq_eq_zero_iff.mp h0'
      linarith [hsq_eq 0]
    refine ⟨hx0_one, fun i ↦ sq_eq_one_iff.mp (hsq_eq i)⟩
  · rw [diagAup1_def]
    have hsq : ∀ i : Fin n, x i ^ 2 = 1 := fun i ↦ by
      rcases hxi i with hi | hi <;> simp [hi]
    simp [hsq, hx0]

/-- Complete global minimizer characterization for `diagAup1`: `IsMinOn diagAup1 univ x` iff
`x 0 = 1` and `∀ i, x i = 1 ∨ x i = -1` (i.e. `2^{n - 1}` distinct global minimizers). -/
theorem isMinOn_diagAup1_iff {n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin n)) :
    IsMinOn diagAup1 univ x ↔ x 0 = 1 ∧ ∀ i : Fin n, x i = 1 ∨ x i = -1 := by
  refine ⟨fun hmin ↦ ?_, fun h ↦ ?_⟩
  · have hle : diagAup1 x ≤ diagAup1 (onesVec n) := hmin (mem_univ _)
    rw [diagAup1_onesVec] at hle
    exact (diagAup1_eq_zero_iff x).mp (le_antisymm hle (diagAup1_nonneg x))
  · intro y _
    rw [(diagAup1_eq_zero_iff x).mpr h]
    exact diagAup1_nonneg y

/-- `(1, …, 1)` is a global minimizer of `diagAup1`. -/
theorem isMinOn_diagAup1_onesVec (n : ℕ) [NeZero n] : IsMinOn diagAup1 univ (onesVec n) :=
  (isMinOn_diagAup1_iff (onesVec n)).mpr ⟨rfl, fun _ ↦ Or.inl rfl⟩

/-- **Non-uniqueness of global minimizers for `DIAG-AUP1` (`n ≥ 2`)**: the vector `(1, -1, …, -1)`
is also a global minimizer with `diagAup1 x = 0`, distinct from `onesVec n`. -/
theorem diagAup1_alt_minimizers_Fin_ge_two {n : ℕ} (hn : 2 ≤ n) :
    let _ : NeZero n := ⟨by omega⟩
    let xAlt : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i : Fin n ↦ if i = 0 then 1 else -1
    xAlt ≠ onesVec n ∧ diagAup1 xAlt = 0 ∧ IsMinOn diagAup1 univ xAlt := by
  have hnz : NeZero n := ⟨by omega⟩
  intro _ xAlt
  let i₁ : Fin n := ⟨1, by omega⟩
  have hne0 : i₁ ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    simp [i₁] at hv
  have hxne : xAlt ≠ onesVec n := fun h ↦ by
    have hc := congrArg (fun u : EuclideanSpace ℝ (Fin n) ↦ u i₁) h
    simp [xAlt, hne0] at hc
    norm_num at hc
  have hcond : xAlt 0 = 1 ∧ ∀ i : Fin n, xAlt i = 1 ∨ xAlt i = -1 := by
    refine ⟨by simp [xAlt], fun i ↦ ?_⟩
    by_cases hi : i = 0 <;> simp [xAlt, hi]
  exact ⟨hxne, (diagAup1_eq_zero_iff xAlt).mpr hcond,
    (isMinOn_diagAup1_iff xAlt).mpr hcond⟩

/-- Closed-form gradient of `diagAup1`. -/
theorem gradient_diagAup1 {n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    ∇ diagAup1 x j =
      (if j = 0 then -8 * ∑ i : Fin n, (x i ^ 2 - x 0) else 0) +
        16 * x j * (x j ^ 2 - x 0) + 4 * x j * (x j ^ 2 - 1) := by
  have hφ : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (s ^ 2 - 1) ^ 2) (4 * t * (t ^ 2 - 1)) t := by
    intro t
    have ht : HasDerivAt (fun s : ℝ ↦ s ^ 2 - 1) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t).sub_const 1
    have h := (hasDerivAt_pow 2 (t ^ 2 - 1)).comp t ht
    refine h.congr_deriv ?_
    ring
  have hg := hasGradientAt_arrowhead_quartic (n := n) 4 hφ x
  have hfeq : (fun y : EuclideanSpace ℝ (Fin n) ↦
      ∑ i : Fin n, (4 : ℝ) * (y i ^ 2 - y 0) ^ 2 + ∑ i : Fin n, (y i ^ 2 - 1) ^ 2) =
      diagAup1 := by
    ext y; rfl
  rw [hfeq] at hg
  have hgrad := congrArg (fun u : EuclideanSpace ℝ (Fin n) ↦ u j) hg.gradient
  rw [hgrad]
  norm_num

/-- Closed-form Hessian matrix entries of `diagAup1` at arbitrary `x : EuclideanSpace ℝ (Fin n)`. -/
theorem hessianMatrix_diagAup1 {n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    hessianMatrix diagAup1 x i j =
      if i = 0 ∧ j = 0 then 8 * (n : ℝ) + 60 * x 0 ^ 2 - 48 * x 0 - 4
      else if i = 0 ∧ j ≠ 0 then -16 * x j
      else if i ≠ 0 ∧ j = 0 then -16 * x i
      else if i = j then 60 * x i ^ 2 - 16 * x 0 - 4
      else 0 := by
  have hφ : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (s ^ 2 - 1) ^ 2) (4 * t * (t ^ 2 - 1)) t := by
    intro t
    have ht : HasDerivAt (fun s : ℝ ↦ s ^ 2 - 1) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t).sub_const 1
    have h := (hasDerivAt_pow 2 (t ^ 2 - 1)).comp t ht
    refine h.congr_deriv ?_
    ring
  have hφ' : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ 4 * s * (s ^ 2 - 1)) (12 * t ^ 2 - 4) t := by
    intro t
    have heq : (fun s : ℝ ↦ 4 * s * (s ^ 2 - 1)) = fun s ↦ 4 * s ^ 3 - 4 * s := by
      ext s; ring
    rw [heq]
    have h := ((hasDerivAt_pow 3 t).const_mul 4).sub ((hasDerivAt_id t).const_mul 4)
    refine h.congr_deriv ?_
    ring
  have hH := hessianMatrix_arrowhead_quartic (n := n) 4 hφ hφ' x i j
  have hfeq : (fun y : EuclideanSpace ℝ (Fin n) ↦
      ∑ r : Fin n, (4 : ℝ) * (y r ^ 2 - y 0) ^ 2 + ∑ r : Fin n, (y r ^ 2 - 1) ^ 2) =
      diagAup1 := by
    ext y; rfl
  rw [hfeq] at hH
  rw [hH]
  split_ifs <;> ring

/-- Specialization of the Hessian of `diagAup1` at `onesVec n`:
`H_{00} = 8n + 8`, `H_{ii} = 40` (`i ≠ 0`), `H_{0j} = H_{j0} = -16` (`j ≠ 0`), and `0` elsewhere. -/
theorem hessianMatrix_diagAup1_onesVec (n : ℕ) [NeZero n] (i j : Fin n) :
    hessianMatrix diagAup1 (onesVec n) i j =
      if i = 0 ∧ j = 0 then 8 * (n : ℝ) + 8
      else if i = 0 ∧ j ≠ 0 then -16
      else if i ≠ 0 ∧ j = 0 then -16
      else if i = j then 40
      else 0 := by
  rw [hessianMatrix_diagAup1]
  simp only [onesVec_apply, one_pow, mul_one]
  split_ifs <;> ring

/-- Every `m`-banded truncation `bandedPart m (hessianMatrix diagAup1 (onesVec n))` is symmetric
positive definite uniformly for all `n ≥ 1` and all `m : ℕ`. -/
theorem bandedPart_hessianMatrix_diagAup1_onesVec_posDef (n : ℕ) [NeZero n] (m : ℕ) :
    (Matrix.bandedPart m (hessianMatrix diagAup1 (onesVec n))).PosDef :=
  bandedPart_arrowhead_posDef m (a₀ := 16) (b := 16) (c₁ := 8) (d := 40)
    (by norm_num) (by norm_num) (by norm_num)
    (isSymm_hessianMatrix_of_contDiffAt
      ((contDiff_diagAup1 n).contDiffAt.of_le le_top))
    (by rw [hessianMatrix_diagAup1_onesVec]; simp; ring)
    (fun j hj ↦ by rw [hessianMatrix_diagAup1_onesVec]; simp [hj])
    (fun i hi ↦ by rw [hessianMatrix_diagAup1_onesVec]; simp [hi])
    (fun i hi ↦ by rw [hessianMatrix_diagAup1_onesVec]; simp [hi])
    (fun i j hi hj hij ↦ by rw [hessianMatrix_diagAup1_onesVec]; simp [hi, hj, hij])

/-- The full Hessian `hessianMatrix diagAup1 (onesVec n)` is symmetric positive definite for all
`n ≥ 1`. -/
theorem hessianMatrix_diagAup1_onesVec_posDef (n : ℕ) [NeZero n] :
    (hessianMatrix diagAup1 (onesVec n)).PosDef :=
  arrowhead_posDef (a₀ := 16) (b := 16) (c₁ := 8) (d := 40)
    (by norm_num) (by norm_num) (by norm_num)
    (isSymm_hessianMatrix_of_contDiffAt
      ((contDiff_diagAup1 n).contDiffAt.of_le le_top))
    (by rw [hessianMatrix_diagAup1_onesVec]; simp; ring)
    (fun j hj ↦ by rw [hessianMatrix_diagAup1_onesVec]; simp [hj])
    (fun i hi ↦ by rw [hessianMatrix_diagAup1_onesVec]; simp [hi])
    (fun i hi ↦ by rw [hessianMatrix_diagAup1_onesVec]; simp [hi])
    (fun i j hi hj hij ↦ by rw [hessianMatrix_diagAup1_onesVec]; simp [hi, hj, hij])

/-- **Generalized Ostrowski–Reich convergence for `DIAG-AUP1`**: for every `n ≥ 1`, every
bandwidth `m : ℕ`, every `ω ∈ Set.Ioo 0 2`, and every initial guess `d₀`, the inner GSOR
sequence at `onesVec n` converges to `0`, with step increments vanishing in finite time. -/
theorem diagAup1_newtonGSOR_converges_at_onesVec (n : ℕ) [NeZero n] (m : ℕ) {ω : ℝ}
    (hω : ω ∈ Set.Ioo (0 : ℝ) 2) (d₀ : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun k : ℕ ↦ gsorInnerIter m ω diagAup1 (onesVec n) d₀ k) atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ ↦
        gsorInnerIter m ω diagAup1 (onesVec n) d₀ (k + 1) -
          gsorInnerIter m ω diagAup1 (onesVec n) d₀ k) atTop (𝓝 0) := by
  have hgrad0 : ∇ diagAup1 (onesVec n) = 0 := by
    ext j
    rw [gradient_diagAup1]
    simp
  have hdir0 : newtonDir diagAup1 (onesVec n) = 0 := by
    ext i
    simp [newtonDir_apply, hgrad0]
  have hconv := gsorInnerIter_tendsto_newtonDir_of_posDef
    (hessianMatrix_diagAup1_onesVec_posDef n)
    (bandedPart_hessianMatrix_diagAup1_onesVec_posDef n m) hω d₀
  simpa [hdir0] using hconv

/-- **Non-convexity witness for `DIAG-AUP1` (every dimension `n ≥ 1`)**: `diagAup1` is not convex on
`univ` (`½ f(0,…) + ½ f(1,…) = ½ n < (13/16) n = f(½,…)`), since evaluating along `c • onesVec n`
reduces to `n * (4 * (c² - c)² + (c² - 1)²)`. -/
theorem not_convexOn_diagAup1 (n : ℕ) [NeZero n] :
    ¬ ConvexOn ℝ univ (diagAup1 (n := n)) := by
  let u : EuclideanSpace ℝ (Fin n) := 0
  let v : EuclideanSpace ℝ (Fin n) := onesVec n
  refine not_convexOn_of_midpoint u v ?_
  have hval : ∀ c : ℝ, diagAup1 (c • onesVec n) =
      (n : ℝ) * (4 * (c ^ 2 - c) ^ 2 + (c ^ 2 - 1) ^ 2) := by
    intro c
    simp only [diagAup1_def, PiLp.smul_apply, onesVec_apply, smul_eq_mul, mul_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hmid : ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) = (1 / 2 : ℝ) • onesVec n := by
    dsimp [u, v]
    simp
  have hmid_val : diagAup1 ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) =
      (n : ℝ) * (13 / 16 : ℝ) := by
    rw [hmid, hval]
    ring
  have hu_val : diagAup1 u = (n : ℝ) := by
    have hu : u = (0 : ℝ) • onesVec n := by simp [u]
    rw [hu, hval]
    ring
  have hv_val : diagAup1 v = 0 := diagAup1_onesVec n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  change (1 / 2 : ℝ) * diagAup1 u + (1 / 2 : ℝ) * diagAup1 v <
    diagAup1 ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v)
  rw [hu_val, hv_val, hmid_val]
  nlinarith

end DiagAup1

end Papers.arxiv_2311_05311
