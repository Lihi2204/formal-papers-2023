module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyu Zhang, "On the convergence of
   certain indefinite theta series", arXiv:2302.14761, https://arxiv.org/abs/2302.14761v1, DOI:
   https://doi.org/10.4064/aa230418-10-3. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.Signature

import PaperLib.LinearAlgebra.QuadraticForm.CompactComparison
import TauCeti.LinearAlgebra.QuadraticForm.Real

/-!
# Foundational Definitions and Regular Locus for Indefinite Theta Series

Foundational objects, incidence conditions, indefinite theta kernels and series, hyperplane-crossing
identities, and regular-locus local constancy for *On the convergence of certain indefinite theta
series* by Xiaoyu Zhang (`arXiv:2302.14761v1`, `main.tex`).

## Main declarations

- Cones & regular locus: `negCone`, `isOpen_negCone`, `regSet`, `isOpen_regSet`.
- Incidence & non-degeneracy: `IncidenceOne`, `IncidenceTwo`, `IncidenceThree`,
  `NoThreeConsecutiveNull`, `PairwiseNonParallel`, `bilin_mul_self_next_nonneg`,
  `sub_sq_nonneg_of_incidenceTwo`, `bilin_next_eq_zero_of_self_eq_zero`,
  `bilin_prev_eq_zero_of_self_eq_zero`, `sub_sq_pos_of_neg_of_neg`, `sub_sq_prev_pos_of_neg_of_neg`.
- Theta kernels & series: `windingSum`, `indefThetaKernel`, `indefThetaTerm`, `norm_indefThetaTerm`,
  `indefThetaSeries`, `zwegersKernel`, `zwegersThetaTerm`, `norm_zwegersThetaTerm`,
  `zwegersThetaSeries`.
- Crossings, segments & local constancy: `polygonSegment`,
  `exists_mem_Icc_bilin_polygonSegment_eq_zero_iff`,
  `forall_mem_Icc_bilin_polygonSegment_ne_zero_iff`, `crossingCount`,
  `windingSum_eq_sub_two_mul_crossingCount`, `even_crossingCount_of_mem_regSet`,
  `bilin_polygonSegment_self_nonpos`, `isLocallyConstant_windingSum_restrict_regSet`.
- Signature normal form: `exists_linearEquiv_realSignatureForm`.

## Source correspondence

- `main.tex` §1: Zwegers `(n, 1)` series (lines 126–135:
  `zwegersKernel`, `zwegersThetaTerm`, `zwegersThetaSeries`), `\tag{I.1}`–`\tag{I.3}` (lines
  142–169: `IncidenceOne`, `IncidenceTwo`, `IncidenceThree`), `(n, 2)` winding sum & series (lines
  172–194: `windingSum`, `indefThetaKernel`, `indefThetaTerm`, `indefThetaSeries`), cones &
  non-degeneracy (lines 199, 204, 254, 594: `negCone`, `regSet`, `NoThreeConsecutiveNull`,
  `PairwiseNonParallel`), crossings (lines 209–219: `polygonSegment`,
  `exists_mem_Icc_bilin_polygonSegment_eq_zero_iff`,
  `forall_mem_Icc_bilin_polygonSegment_ne_zero_iff`, `crossingCount`,
  `windingSum_eq_sub_two_mul_crossingCount`, `even_crossingCount_of_mem_regSet`).
- `main.tex` §2: `\label{w is locally constant}` (lines 271–277:
  `isLocallyConstant_windingSum_restrict_regSet`), signature coordinates (line 310:
  `exists_linearEquiv_realSignatureForm`), segment non-positivity (line 381:
  `bilin_polygonSegment_self_nonpos`).

## Formalization Notes

- **Modular nome sign convention (line 120)**: Line 120 writes `q = e^{-2 i \pi \tau}` (`|q| > 1` on
  the upper half-plane), whereas lines 569–575 use `|q^{(x,x)/2}| = e^{-\pi \mathrm{Im}(\tau)(x,x)}`
  corresponding to the standard modular nome `q = e^{2 i \pi \tau}` (disproof of summability under
  `q = e^{-2 i \pi \tau}` in `Papers/arxiv_2302_14761/Convergence.lean`).
- **Hyperplane-crossing formulas (lines 212–219)**: Lines 212 and 217 swap `\ge 0` and `< 0`
  (`\gamma_j([0, 1])` meets `v^\perp` iff `(v, C_j)(v, C_{j+1}) \le 0`), and `r` crossings on
  `\mathrm{Reg}(\mathcal{C})` give `\mathbf{w}(v; \mathcal{C}) = N - 2r` rather than `N - 4r`
  (counterexample in `Papers/arxiv_2302_14761/Convergence.lean`).
-/

public section

namespace Papers.arxiv_2302_14761

open LinearMap (BilinForm)

private theorem real_sign_mul (a b : ℝ) : Real.sign (a * b) = Real.sign a * Real.sign b := by
  obtain ha | rfl | ha := lt_trichotomy a 0 <;> obtain hb | rfl | hb := lt_trichotomy b 0
  · rw [Real.sign_of_neg ha, Real.sign_of_neg hb, Real.sign_of_pos (mul_pos_of_neg_of_neg ha hb)]
    ring
  · simp
  · rw [Real.sign_of_neg ha, Real.sign_of_pos hb, Real.sign_of_neg (mul_neg_of_neg_of_pos ha hb)]
    ring
  · simp
  · simp
  · simp
  · rw [Real.sign_of_pos ha, Real.sign_of_neg hb, Real.sign_of_neg (mul_neg_of_pos_of_neg ha hb)]
    ring
  · simp
  · rw [Real.sign_of_pos ha, Real.sign_of_pos hb, Real.sign_of_pos (mul_pos ha hb)]; ring

private theorem real_sign_sq_of_ne_zero {a : ℝ} (ha : a ≠ 0) : Real.sign a ^ 2 = 1 := by
  rcases Real.sign_apply_eq_of_ne_zero a ha with h | h <;> simp [h]

private theorem abs_real_sign_le_one (a : ℝ) : |Real.sign a| ≤ 1 := by
  rcases Real.sign_apply_eq a with h | h | h <;> norm_num [h]

private theorem re_pi_mul_I_mul_ofReal_mul_coe (r : ℝ) (τ : UpperHalfPlane) :
    ((Real.pi : ℂ) * Complex.I * (r : ℂ) * (τ : ℂ)).re = -Real.pi * τ.im * r := by
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, UpperHalfPlane.coe_im]; ring

/-! ### 1. Cones, regularity locus, incidence predicates, and theta series (algebraic) -/

section Algebraic

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The negative cone `{x : V | B x x < 0}` of a real bilinear form `B`. -/
def negCone (B : BilinForm ℝ V) : Set V := {x : V | B x x < 0}
theorem negCone_def (B : BilinForm ℝ V) : negCone B = {x : V | B x x < 0} := by rfl
@[simp, grind =]
theorem mem_negCone_iff {B : BilinForm ℝ V} {x : V} : x ∈ negCone B ↔ B x x < 0 := by rfl

/-- Every vector in the negative cone `negCone B` is nonzero. -/
theorem ne_zero_of_mem_negCone {B : BilinForm ℝ V} {x : V} (hx : x ∈ negCone B) : x ≠ 0 := by
  rintro rfl; simp at hx

/-- The negative cone `negCone B` is invariant under nonzero real scalar multiplication. -/
theorem smul_mem_negCone {B : BilinForm ℝ V} {c : ℝ} {x : V} (hc : c ≠ 0) (hx : x ∈ negCone B) :
    c • x ∈ negCone B := by
  have h : B (c • x) (c • x) = c ^ 2 * B x x := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
  exact mem_negCone_iff.mpr
    (h ▸ mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hc) (mem_negCone_iff.mp hx))

/-- Regular locus `{x : V | ∀ j, B x (C j) ≠ 0}` of vectors pairing non-trivially with `C`. -/
def regSet (B : BilinForm ℝ V) {N : ℕ} (C : ZMod N → V) : Set V :=
  {x : V | ∀ j : ZMod N, B x (C j) ≠ 0}
theorem regSet_def (B : BilinForm ℝ V) {N : ℕ} (C : ZMod N → V) :
    regSet B C = {x : V | ∀ j : ZMod N, B x (C j) ≠ 0} := by rfl
@[simp, grind =]
theorem mem_regSet_iff {B : BilinForm ℝ V} {N : ℕ} {C : ZMod N → V} {x : V} :
    x ∈ regSet B C ↔ ∀ j : ZMod N, B x (C j) ≠ 0 := by rfl

/-- The regular locus `regSet B C` is invariant under nonzero real scalar multiplication. -/
theorem smul_mem_regSet {B : BilinForm ℝ V} {N : ℕ} {C : ZMod N → V} {c : ℝ} {x : V}
    (hc : c ≠ 0) (hx : x ∈ regSet B C) : c • x ∈ regSet B C :=
  mem_regSet_iff.mpr fun j ↦ by
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact mul_ne_zero hc (mem_regSet_iff.mp hx j)

/-- First cyclic incidence condition: every vector `C j` is non-positive (`B (C j) (C j) ≤ 0`). -/
def IncidenceOne (B : BilinForm ℝ V) {N : ℕ} (C : ZMod N → V) : Prop :=
  ∀ j : ZMod N, B (C j) (C j) ≤ 0
theorem incidenceOne_def (B : BilinForm ℝ V) {N : ℕ} (C : ZMod N → V) :
    IncidenceOne B C = ∀ j : ZMod N, B (C j) (C j) ≤ 0 := by rfl
@[simp, grind =]
theorem incidenceOne_iff {B : BilinForm ℝ V} {N : ℕ} {C : ZMod N → V} :
    IncidenceOne B C ↔ ∀ j : ZMod N, B (C j) (C j) ≤ 0 := by rfl

/-- Under `IncidenceOne B C`, consecutive self-pairings have nonnegative product. -/
theorem bilin_mul_self_next_nonneg {B : BilinForm ℝ V} {N : ℕ} {C : ZMod N → V}
    (hI1 : IncidenceOne B C) (j : ZMod N) : 0 ≤ B (C j) (C j) * B (C (j + 1)) (C (j + 1)) :=
  mul_nonneg_of_nonpos_of_nonpos (hI1 j) (hI1 (j + 1))

/-- Second cyclic incidence condition on the Gram determinant of `C j` and `C (j + 1)`. -/
def IncidenceTwo (B : BilinForm ℝ V) {N : ℕ} (C : ZMod N → V) : Prop :=
  ∀ j : ZMod N,
    (0 < B (C j) (C j) * B (C (j + 1)) (C (j + 1)) →
      0 < B (C j) (C j) * B (C (j + 1)) (C (j + 1)) - B (C j) (C (j + 1)) ^ 2) ∧
    (B (C j) (C j) * B (C (j + 1)) (C (j + 1)) = 0 →
      B (C j) (C j) * B (C (j + 1)) (C (j + 1)) - B (C j) (C (j + 1)) ^ 2 = 0)
theorem incidenceTwo_def (B : BilinForm ℝ V) {N : ℕ} (C : ZMod N → V) :
    IncidenceTwo B C ↔ ∀ j : ZMod N,
      (0 < B (C j) (C j) * B (C (j + 1)) (C (j + 1)) →
        0 < B (C j) (C j) * B (C (j + 1)) (C (j + 1)) - B (C j) (C (j + 1)) ^ 2) ∧
      (B (C j) (C j) * B (C (j + 1)) (C (j + 1)) = 0 →
        B (C j) (C j) * B (C (j + 1)) (C (j + 1)) - B (C j) (C (j + 1)) ^ 2 = 0) := by rfl

/-- Under `IncidenceOne B C` and `IncidenceTwo B C`, the Gram determinant of `C j` and `C (j + 1)`
is nonnegative for every `j`. -/
theorem sub_sq_nonneg_of_incidenceTwo {B : BilinForm ℝ V} {N : ℕ} {C : ZMod N → V}
    (hI1 : IncidenceOne B C) (hI2 : IncidenceTwo B C) (j : ZMod N) :
    0 ≤ B (C j) (C j) * B (C (j + 1)) (C (j + 1)) - B (C j) (C (j + 1)) ^ 2 := by
  rcases (bilin_mul_self_next_nonneg hI1 j).eq_or_lt with h0 | hpos
  exacts [((hI2 j).2 h0.symm).ge, ((hI2 j).1 hpos).le]

/-- Symmetric `j - 1` counterpart of `sub_sq_nonneg_of_incidenceTwo`. -/
theorem sub_sq_prev_nonneg_of_incidenceTwo {B : BilinForm ℝ V} {N : ℕ} {C : ZMod N → V}
    (hBs : B.IsSymm) (hI1 : IncidenceOne B C) (hI2 : IncidenceTwo B C) (j : ZMod N) :
    0 ≤ B (C j) (C j) * B (C (j - 1)) (C (j - 1)) - B (C j) (C (j - 1)) ^ 2 := by
  have h := sub_sq_nonneg_of_incidenceTwo hI1 hI2 (j - 1)
  rwa [sub_add_cancel, mul_comm, hBs.eq (C (j - 1)) (C j)] at h

/-- Under `IncidenceTwo B C`, if `B (C j) (C j) = 0`, then `B (C j) (C (j + 1)) = 0`. -/
theorem bilin_next_eq_zero_of_self_eq_zero {B : BilinForm ℝ V} {N : ℕ} {C : ZMod N → V}
    (hI2 : IncidenceTwo B C) {j : ZMod N} (hj : B (C j) (C j) = 0) : B (C j) (C (j + 1)) = 0 := by
  have h0 : B (C j) (C j) * B (C (j + 1)) (C (j + 1)) = 0 := by rw [hj, zero_mul]
  have hsub := (hI2 j).2 h0; rwa [h0, zero_sub, neg_eq_zero, sq_eq_zero_iff] at hsub

/-- Under `B.IsSymm` and `IncidenceTwo B C`, if `B (C j) (C j) = 0`, then both
`B (C (j - 1)) (C j) = 0` and `B (C j) (C (j - 1)) = 0`. -/
theorem bilin_prev_eq_zero_of_self_eq_zero {B : BilinForm ℝ V} {N : ℕ} {C : ZMod N → V}
    (hBs : B.IsSymm) (hI2 : IncidenceTwo B C) {j : ZMod N} (hj : B (C j) (C j) = 0) :
    B (C (j - 1)) (C j) = 0 ∧ B (C j) (C (j - 1)) = 0 := by
  have hmul : B (C (j - 1)) (C (j - 1)) * B (C ((j - 1) + 1)) (C ((j - 1) + 1)) = 0 := by
    rw [sub_add_cancel, hj, mul_zero]
  have hsub := (hI2 (j - 1)).2 hmul
  rw [hmul, sub_add_cancel, zero_sub, neg_eq_zero, sq_eq_zero_iff] at hsub
  exact ⟨hsub, (hBs.eq (C j) (C (j - 1))).trans hsub⟩

/-- Under `IncidenceTwo B C`, consecutive strictly negative vectors have positive Gram determinant.
-/
theorem sub_sq_pos_of_neg_of_neg {B : BilinForm ℝ V} {N : ℕ} {C : ZMod N → V}
    (hI2 : IncidenceTwo B C) {j : ZMod N} (hj : B (C j) (C j) < 0)
    (hj1 : B (C (j + 1)) (C (j + 1)) < 0) :
    0 < B (C j) (C j) * B (C (j + 1)) (C (j + 1)) - B (C j) (C (j + 1)) ^ 2 :=
  (hI2 j).1 (mul_pos_of_neg_of_neg hj hj1)

/-- Symmetric `j - 1` counterpart of `sub_sq_pos_of_neg_of_neg`. -/
theorem sub_sq_prev_pos_of_neg_of_neg {B : BilinForm ℝ V} {N : ℕ} {C : ZMod N → V}
    (hBs : B.IsSymm) (hI2 : IncidenceTwo B C) {j : ZMod N} (hj : B (C j) (C j) < 0)
    (hj' : B (C (j - 1)) (C (j - 1)) < 0) :
    0 < B (C j) (C j) * B (C (j - 1)) (C (j - 1)) - B (C j) (C (j - 1)) ^ 2 := by
  have hj1 : B (C ((j - 1) + 1)) (C ((j - 1) + 1)) < 0 := by rwa [sub_add_cancel]
  have h := sub_sq_pos_of_neg_of_neg hI2 hj' hj1
  rwa [sub_add_cancel, mul_comm, hBs.eq (C (j - 1)) (C j)] at h

/-- Third cyclic incidence condition separating `C (j - 1)` and `C (j + 1)` across `C j`. -/
def IncidenceThree (B : BilinForm ℝ V) {N : ℕ} (C : ZMod N → V) : Prop :=
  ∀ j : ZMod N,
    (B (C j) (C j) < 0 →
      B (C j) (C j) * B (C (j - 1)) (C (j + 1)) - B (C j) (C (j - 1)) * B (C j) (C (j + 1)) < 0) ∧
    (B (C j) (C j) = 0 → 0 < B (C (j - 1)) (C (j + 1)))
theorem incidenceThree_def (B : BilinForm ℝ V) {N : ℕ} (C : ZMod N → V) :
    IncidenceThree B C ↔ ∀ j : ZMod N,
      (B (C j) (C j) < 0 → B (C j) (C j) * B (C (j - 1)) (C (j + 1)) -
        B (C j) (C (j - 1)) * B (C j) (C (j + 1)) < 0) ∧
      (B (C j) (C j) = 0 → 0 < B (C (j - 1)) (C (j + 1))) := by rfl

/-- Strict negative-vector branch of `IncidenceThree B C` at index `j`. -/
theorem incidenceThree_of_neg {B : BilinForm ℝ V} {N : ℕ} {C : ZMod N → V}
    (hI3 : IncidenceThree B C) {j : ZMod N} (hj : B (C j) (C j) < 0) :
    B (C j) (C j) * B (C (j - 1)) (C (j + 1)) - B (C j) (C (j - 1)) * B (C j) (C (j + 1)) < 0 := by
  exact (hI3 j).1 hj

/-- Null-vector branch of `IncidenceThree B C` at index `j`. -/
theorem incidenceThree_of_zero {B : BilinForm ℝ V} {N : ℕ} {C : ZMod N → V}
    (hI3 : IncidenceThree B C) {j : ZMod N} (hj : B (C j) (C j) = 0) :
    0 < B (C (j - 1)) (C (j + 1)) := by exact (hI3 j).2 hj

/-- Non-degeneracy condition ruling out three consecutive null vectors in `C : ZMod N → V`. -/
def NoThreeConsecutiveNull (B : BilinForm ℝ V) {N : ℕ} (C : ZMod N → V) : Prop :=
  ∀ j : ZMod N,
    ¬ (B (C (j - 1)) (C (j - 1)) = 0 ∧ B (C j) (C j) = 0 ∧ B (C (j + 1)) (C (j + 1)) = 0)
theorem noThreeConsecutiveNull_def (B : BilinForm ℝ V) {N : ℕ} (C : ZMod N → V) :
    NoThreeConsecutiveNull B C ↔ ∀ j : ZMod N,
      ¬ (B (C (j - 1)) (C (j - 1)) = 0 ∧ B (C j) (C j) = 0 ∧ B (C (j + 1)) (C (j + 1)) = 0) := by
  rfl

/-- Pairwise non-parallelism of a cyclic tuple `C : ZMod N → V` over `ℝ`. -/
def PairwiseNonParallel {N : ℕ} (C : ZMod N → V) : Prop :=
  ∀ i j : ZMod N, i ≠ j → ¬ ∃ c : ℝ, C i = c • C j
theorem pairwiseNonParallel_def {N : ℕ} (C : ZMod N → V) :
    PairwiseNonParallel C ↔ ∀ i j : ZMod N, i ≠ j → ¬ ∃ c : ℝ, C i = c • C j := by rfl

/-! ### 2. Winding sum, indefinite theta kernels, and theta series -/

/-- Cyclic winding sum `\sum_j \mathrm{sgn}(B(x, C_j)) \mathrm{sgn}(B(x, C_{j+1}))`. -/
noncomputable def windingSum (B : BilinForm ℝ V) {N : ℕ} [NeZero N] (C : ZMod N → V) (x : V) : ℝ :=
  ∑ j : ZMod N, Real.sign (B x (C j)) * Real.sign (B x (C (j + 1)))
theorem windingSum_def (B : BilinForm ℝ V) {N : ℕ} [NeZero N] (C : ZMod N → V) (x : V) :
    windingSum B C x = ∑ j : ZMod N, Real.sign (B x (C j)) * Real.sign (B x (C (j + 1))) := by rfl
@[simp]
theorem windingSum_zero (B : BilinForm ℝ V) {N : ℕ} [NeZero N] (C : ZMod N → V) :
    windingSum B C 0 = 0 := by simp [windingSum_def]
@[simp]
theorem windingSum_neg (B : BilinForm ℝ V) {N : ℕ} [NeZero N] (C : ZMod N → V) (x : V) :
    windingSum B C (-x) = windingSum B C x := by
  simp only [windingSum_def, map_neg, LinearMap.neg_apply, Real.sign_neg, neg_mul_neg]

/-- The winding sum `windingSum B C` is homogeneous of degree `0` under nonzero real scaling. -/
theorem windingSum_smul_of_ne_zero (B : BilinForm ℝ V) {N : ℕ} [NeZero N] (C : ZMod N → V) (x : V)
    {c : ℝ} (hc : c ≠ 0) : windingSum B C (c • x) = windingSum B C x := by
  rw [windingSum_def, windingSum_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, real_sign_mul]
  have h1 : (Real.sign c * Real.sign (B x (C j))) * (Real.sign c * Real.sign (B x (C (j + 1)))) =
      Real.sign c ^ 2 * (Real.sign (B x (C j)) * Real.sign (B x (C (j + 1)))) := by ring
  rw [h1, real_sign_sq_of_ne_zero hc, one_mul]

/-- Uniform bound `|windingSum B C x| ≤ N` on the winding sum. -/
theorem abs_windingSum_le (B : BilinForm ℝ V) {N : ℕ} [NeZero N] (C : ZMod N → V) (x : V) :
    |windingSum B C x| ≤ N := by
  rw [windingSum_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun j _ ↦ ?_).trans (by simp [ZMod.card]))
  rw [← real_sign_mul]; exact abs_real_sign_le_one _

/-- Indefinite theta kernel `windingSum B C x - windingSum B C v` relative to `v : V`. -/
noncomputable def indefThetaKernel (B : BilinForm ℝ V) {N : ℕ} [NeZero N] (C : ZMod N → V)
    (v x : V) : ℝ := windingSum B C x - windingSum B C v
theorem indefThetaKernel_def (B : BilinForm ℝ V) {N : ℕ} [NeZero N] (C : ZMod N → V) (v x : V) :
    indefThetaKernel B C v x = windingSum B C x - windingSum B C v := by rfl
@[simp]
theorem indefThetaKernel_self (B : BilinForm ℝ V) {N : ℕ} [NeZero N] (C : ZMod N → V) (v : V) :
    indefThetaKernel B C v v = 0 := by rw [indefThetaKernel_def, sub_self]

/-- Nonzero scalar invariance of `indefThetaKernel B C v` in its variable argument `x`. -/
theorem indefThetaKernel_smul_of_ne_zero (B : BilinForm ℝ V) {N : ℕ} [NeZero N] (C : ZMod N → V)
    (v x : V) {c : ℝ} (hc : c ≠ 0) :
    indefThetaKernel B C v (c • x) = indefThetaKernel B C v x := by
  rw [indefThetaKernel_def, indefThetaKernel_def, windingSum_smul_of_ne_zero B C x hc]

/-- Uniform bound `|indefThetaKernel B C v x| ≤ 2 * N` on the `(n, 2)` indefinite theta kernel. -/
theorem abs_indefThetaKernel_le (B : BilinForm ℝ V) {N : ℕ} [NeZero N] (C : ZMod N → V)
    (v x : V) : |indefThetaKernel B C v x| ≤ 2 * N := by
  rw [indefThetaKernel_def]
  linarith [abs_windingSum_le B C x, abs_windingSum_le B C v,
    abs_sub (windingSum B C x) (windingSum B C v)]

/-- Single summand `(indefThetaKernel B C v x) e^{\pi i B(x, x) \tau}` of the `(n, 2)` indefinite
theta series for `\tau` in the upper half-plane (with `q = e^{2 \pi i \tau}`). -/
noncomputable def indefThetaTerm (B : BilinForm ℝ V) {N : ℕ} [NeZero N] (C : ZMod N → V)
    (v x : V) (τ : UpperHalfPlane) : ℂ :=
  (indefThetaKernel B C v x : ℂ) * Complex.exp (Real.pi * Complex.I * (B x x : ℂ) * (τ : ℂ))
theorem indefThetaTerm_def (B : BilinForm ℝ V) {N : ℕ} [NeZero N] (C : ZMod N → V) (v x : V)
    (τ : UpperHalfPlane) : indefThetaTerm B C v x τ = (indefThetaKernel B C v x : ℂ) *
      Complex.exp (Real.pi * Complex.I * (B x x : ℂ) * (τ : ℂ)) := by rfl
@[simp]
theorem indefThetaTerm_eq_zero_of_kernel_eq_zero {B : BilinForm ℝ V} {N : ℕ} [NeZero N]
    {C : ZMod N → V} {v x : V} (h : indefThetaKernel B C v x = 0) (τ : UpperHalfPlane) :
    indefThetaTerm B C v x τ = 0 := by simp [indefThetaTerm_def, h]

/-- Exact modulus `‖indefThetaTerm B C v x τ‖ = |indefThetaKernel B C v x| *
e^{-\pi \mathrm{Im}(\tau) B(x, x)}` of a single `(n, 2)` theta summand. -/
theorem norm_indefThetaTerm (B : BilinForm ℝ V) {N : ℕ} [NeZero N] (C : ZMod N → V) (v x : V)
    (τ : UpperHalfPlane) : ‖indefThetaTerm B C v x τ‖ =
      |indefThetaKernel B C v x| * Real.exp (-Real.pi * τ.im * B x x) := by
  rw [indefThetaTerm_def, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
    re_pi_mul_I_mul_ofReal_mul_coe]

/-- The `(n, 2)` indefinite theta series summed over the lattice coset `\mu + L`. -/
noncomputable def indefThetaSeries (B : BilinForm ℝ V) {N : ℕ} [NeZero N] (C : ZMod N → V)
    (v : V) (L : Submodule ℤ V) (μ : V) (τ : UpperHalfPlane) : ℂ :=
  ∑' l : L, indefThetaTerm B C v (μ + (l : V)) τ
theorem indefThetaSeries_def (B : BilinForm ℝ V) {N : ℕ} [NeZero N] (C : ZMod N → V) (v : V)
    (L : Submodule ℤ V) (μ : V) (τ : UpperHalfPlane) :
    indefThetaSeries B C v L μ τ = ∑' l : L, indefThetaTerm B C v (μ + (l : V)) τ := by rfl

/-- Zwegers' `(n, 1)` kernel `\mathrm{sgn}(B(x, c_1)) - \mathrm{sgn}(B(x, c_2))`. -/
noncomputable def zwegersKernel (B : BilinForm ℝ V) (c₁ c₂ x : V) : ℝ :=
  Real.sign (B x c₁) - Real.sign (B x c₂)
theorem zwegersKernel_def (B : BilinForm ℝ V) (c₁ c₂ x : V) :
    zwegersKernel B c₁ c₂ x = Real.sign (B x c₁) - Real.sign (B x c₂) := by rfl

/-- Uniform bound `|zwegersKernel B c₁ c₂ x| ≤ 2` on Zwegers' `(n, 1)` kernel. -/
theorem abs_zwegersKernel_le (B : BilinForm ℝ V) (c₁ c₂ x : V) :
    |zwegersKernel B c₁ c₂ x| ≤ 2 := by
  rw [zwegersKernel_def]
  linarith [abs_real_sign_le_one (B x c₁), abs_real_sign_le_one (B x c₂),
    abs_sub (Real.sign (B x c₁)) (Real.sign (B x c₂))]

/-- Summand `(zwegersKernel B c₁ c₂ x) e^{\pi i B(x, x) \tau}` of Zwegers' `(n, 1)` series. -/
noncomputable def zwegersThetaTerm (B : BilinForm ℝ V) (c₁ c₂ x : V) (τ : UpperHalfPlane) : ℂ :=
  (zwegersKernel B c₁ c₂ x : ℂ) * Complex.exp (Real.pi * Complex.I * (B x x : ℂ) * (τ : ℂ))
theorem zwegersThetaTerm_def (B : BilinForm ℝ V) (c₁ c₂ x : V) (τ : UpperHalfPlane) :
    zwegersThetaTerm B c₁ c₂ x τ = (zwegersKernel B c₁ c₂ x : ℂ) *
      Complex.exp (Real.pi * Complex.I * (B x x : ℂ) * (τ : ℂ)) := by rfl

/-- Exact modulus of a single Zwegers `(n, 1)` theta summand. -/
theorem norm_zwegersThetaTerm (B : BilinForm ℝ V) (c₁ c₂ x : V) (τ : UpperHalfPlane) :
    ‖zwegersThetaTerm B c₁ c₂ x τ‖ =
      |zwegersKernel B c₁ c₂ x| * Real.exp (-Real.pi * τ.im * B x x) := by
  rw [zwegersThetaTerm_def, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
    re_pi_mul_I_mul_ofReal_mul_coe]

/-- Zwegers' `(n, 1)` indefinite theta series summed over the lattice coset `\mu + L`. -/
noncomputable def zwegersThetaSeries (B : BilinForm ℝ V) (c₁ c₂ : V) (L : Submodule ℤ V)
    (μ : V) (τ : UpperHalfPlane) : ℂ := ∑' l : L, zwegersThetaTerm B c₁ c₂ (μ + (l : V)) τ
theorem zwegersThetaSeries_def (B : BilinForm ℝ V) (c₁ c₂ : V) (L : Submodule ℤ V) (μ : V)
    (τ : UpperHalfPlane) :
    zwegersThetaSeries B c₁ c₂ L μ τ = ∑' l : L, zwegersThetaTerm B c₁ c₂ (μ + (l : V)) τ := by rfl

/-! ### 3. Polygon segments, hyperplane crossings, and segment non-positivity -/

/-- Straight segment `(1 - s) • C j + s • C (j + 1)` connecting `C j` to `C (j + 1)`. -/
def polygonSegment {N : ℕ} (C : ZMod N → V) (j : ZMod N) (s : ℝ) : V :=
  (1 - s) • C j + s • C (j + 1)
theorem polygonSegment_def {N : ℕ} (C : ZMod N → V) (j : ZMod N) (s : ℝ) :
    polygonSegment C j s = (1 - s) • C j + s • C (j + 1) := by rfl
@[simp]
theorem polygonSegment_zero {N : ℕ} (C : ZMod N → V) (j : ZMod N) :
    polygonSegment C j 0 = C j := by simp [polygonSegment_def]
@[simp]
theorem polygonSegment_one {N : ℕ} (C : ZMod N → V) (j : ZMod N) :
    polygonSegment C j 1 = C (j + 1) := by simp [polygonSegment_def]

/-- The straight segment `polygonSegment C j` on `[0, 1]` meets the hyperplane `{w | B v w = 0}` if
and only if `B v (C j) * B v (C (j + 1)) ≤ 0`. -/
theorem exists_mem_Icc_bilin_polygonSegment_eq_zero_iff (B : BilinForm ℝ V) {N : ℕ}
    (C : ZMod N → V) (v : V) (j : ZMod N) : B v (C j) * B v (C (j + 1)) ≤ 0 ↔
      ∃ s ∈ Set.Icc (0 : ℝ) 1, B v (polygonSegment C j s) = 0 := by
  have hexp (s : ℝ) : B v (polygonSegment C j s) = (1 - s) * B v (C j) + s * B v (C (j + 1)) := by
    simp [polygonSegment_def, map_add, map_smul, smul_eq_mul]
  refine ⟨fun hle ↦ ?_, ?_⟩
  · by_cases ha : B v (C j) = 0
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [ha]⟩
    by_cases hb : B v (C (j + 1)) = 0
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [hb]⟩
    have hlt : B v (C j) * B v (C (j + 1)) < 0 := lt_of_le_of_ne hle (mul_ne_zero ha hb)
    have hsub : B v (C j) - B v (C (j + 1)) ≠ 0 := sub_ne_zero.mpr (by
      rcases mul_neg_iff.mp hlt with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith)
    refine ⟨B v (C j) / (B v (C j) - B v (C (j + 1))), ?_, by rw [hexp]; field_simp [hsub]; ring⟩
    rcases mul_neg_iff.mp hlt with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨(div_pos h1 (by linarith)).le, (div_le_one (by linarith)).mpr (by linarith)⟩
    · exact ⟨(div_pos_of_neg_of_neg h1 (by linarith)).le,
        (div_le_one_of_neg (by linarith)).mpr (by linarith)⟩
  · rintro ⟨s, ⟨hs0, hs1⟩, hzero⟩
    rw [hexp] at hzero
    rcases hs0.eq_or_lt with rfl | hs_pos
    · have ha0 : B v (C j) = 0 := by simpa using hzero
      simp [ha0]
    · have hid : s * (B v (C j) * B v (C (j + 1))) = -(1 - s) * B v (C j) ^ 2 :=
        (by ring : s * (B v (C j) * B v (C (j + 1))) = B v (C j) * ((1 - s) * B v (C j) +
          s * B v (C (j + 1))) - (1 - s) * B v (C j) ^ 2).trans (by rw [hzero]; ring)
      exact nonpos_of_mul_nonpos_right
        (hid ▸ mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)) hs_pos

/-- The straight segment `polygonSegment C j` on `[0, 1]` lies strictly outside the hyperplane
`{w | B v w = 0}` if and only if `0 < B v (C j) * B v (C (j + 1))`. -/
theorem forall_mem_Icc_bilin_polygonSegment_ne_zero_iff (B : BilinForm ℝ V) {N : ℕ}
    (C : ZMod N → V) (v : V) (j : ZMod N) : 0 < B v (C j) * B v (C (j + 1)) ↔
      ∀ s ∈ Set.Icc (0 : ℝ) 1, B v (polygonSegment C j s) ≠ 0 := by
  rw [← not_le, exists_mem_Icc_bilin_polygonSegment_eq_zero_iff B C v j]; push Not; rfl

/-- Number of indices `j : ZMod N` at which `B v (C j)` and `B v (C (j + 1))` have strictly
opposite signs (`B v (C j) * B v (C (j + 1)) < 0`). -/
noncomputable def crossingCount (B : BilinForm ℝ V) {N : ℕ} [NeZero N] (C : ZMod N → V)
    (v : V) : ℕ := by
  classical exact (Finset.univ.filter fun j : ZMod N ↦ B v (C j) * B v (C (j + 1)) < 0).card
theorem crossingCount_def (B : BilinForm ℝ V) {N : ℕ} [NeZero N] (C : ZMod N → V) (v : V)
    [DecidablePred fun j : ZMod N ↦ B v (C j) * B v (C (j + 1)) < 0] : crossingCount B C v =
      (Finset.univ.filter fun j : ZMod N ↦ B v (C j) * B v (C (j + 1)) < 0).card := by
  rw [crossingCount]; congr 1; ext j; simp only [Finset.mem_filter]

private theorem sign_mul_next_eq_ite_of_mem_regSet {B : BilinForm ℝ V} {N : ℕ} [NeZero N]
    {C : ZMod N → V} {v : V} (hv : v ∈ regSet B C)
    [DecidablePred fun j : ZMod N ↦ B v (C j) * B v (C (j + 1)) < 0] (j : ZMod N) :
    Real.sign (B v (C j)) * Real.sign (B v (C (j + 1))) =
      if j ∈ Finset.univ.filter (fun k : ZMod N ↦ B v (C k) * B v (C (k + 1)) < 0) then (-1 : ℝ)
      else 1 := by
  rw [← real_sign_mul]
  by_cases hj : j ∈ Finset.univ.filter (fun k : ZMod N ↦ B v (C k) * B v (C (k + 1)) < 0)
  · exact (Real.sign_of_neg (Finset.mem_filter.mp hj).2).trans (ite_eq_left hj).symm
  · have hnot : ¬ B v (C j) * B v (C (j + 1)) < 0 := fun h ↦
      hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
    have hpos : 0 < B v (C j) * B v (C (j + 1)) :=
      lt_of_le_of_ne (not_lt.mp hnot)
        (mul_ne_zero (mem_regSet_iff.mp hv j) (mem_regSet_iff.mp hv (j + 1))).symm
    exact (Real.sign_of_pos hpos).trans (ite_eq_right hj).symm

/-- For `v ∈ regSet B C`, `windingSum B C v = N - 2 * crossingCount B C v`. -/
theorem windingSum_eq_sub_two_mul_crossingCount {B : BilinForm ℝ V} {N : ℕ} [NeZero N]
    {C : ZMod N → V} {v : V} (hv : v ∈ regSet B C) :
    windingSum B C v = (N : ℝ) - 2 * (crossingCount B C v : ℝ) := by
  classical
  let S : Finset (ZMod N) := Finset.univ.filter fun j : ZMod N ↦ B v (C j) * B v (C (j + 1)) < 0
  rw [windingSum_def, crossingCount_def B C v]
  calc ∑ j : ZMod N, Real.sign (B v (C j)) * Real.sign (B v (C (j + 1)))
      = ∑ j : ZMod N, (1 - if j ∈ S then (2 : ℝ) else 0) := Finset.sum_congr rfl fun j _ ↦ by
        rw [sign_mul_next_eq_ite_of_mem_regSet hv j]; split_ifs <;> norm_num
    _ = (∑ _ : ZMod N, (1 : ℝ)) - ∑ j ∈ Finset.univ, (if j ∈ S then (2 : ℝ) else 0) :=
        Finset.sum_sub_distrib _ _
    _ = (N : ℝ) - 2 * (S.card : ℝ) := by
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, Finset.sum_const,
          Finset.card_univ, ZMod.card, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_comm]

/-- For `v ∈ regSet B C`, the crossing count `crossingCount B C v` around `C` is even. -/
theorem even_crossingCount_of_mem_regSet {B : BilinForm ℝ V} {N : ℕ} [NeZero N] {C : ZMod N → V}
    {v : V} (hv : v ∈ regSet B C) : Even (crossingCount B C v) := by
  classical
  have hshift : (∏ j : ZMod N, Real.sign (B v (C (j + 1)))) = ∏ j : ZMod N, Real.sign (B v (C j)) :=
    Equiv.prod_comp (Equiv.addRight (1 : ZMod N)) fun j ↦ Real.sign (B v (C j))
  have hprod_one : (∏ j : ZMod N, (Real.sign (B v (C j)) * Real.sign (B v (C (j + 1))))) = 1 := by
    rw [Finset.prod_mul_distrib, hshift, ← sq, ← Finset.prod_pow]
    exact Finset.prod_eq_one fun j _ ↦ real_sign_sq_of_ne_zero (mem_regSet_iff.mp hv j)
  have hprod_pow : (∏ j : ZMod N, (Real.sign (B v (C j)) * Real.sign (B v (C (j + 1))))) =
      (-1 : ℝ) ^ crossingCount B C v := by
    rw [crossingCount_def B C v]
    exact (Finset.prod_congr rfl fun j _ ↦ sign_mul_next_eq_ite_of_mem_regSet hv j).trans
      (by simp [Finset.prod_ite])
  have hpow : (-1 : ℝ) ^ crossingCount B C v = 1 := hprod_pow.symm.trans hprod_one
  rcases Nat.even_or_odd (crossingCount B C v) with he | ho
  · exact he
  · rw [ho.neg_one_pow] at hpow; norm_num at hpow

/-- Under `B.IsSymm`, `IncidenceOne B C`, and `IncidenceTwo B C`, every point on the straight
segment `polygonSegment C j s` for `s ∈ [0, 1]` is non-positive (`B x x ≤ 0`). -/
theorem bilin_polygonSegment_self_nonpos {B : BilinForm ℝ V} {N : ℕ} {C : ZMod N → V}
    (hBs : B.IsSymm) (hI1 : IncidenceOne B C) (hI2 : IncidenceTwo B C) (j : ZMod N) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) : B (polygonSegment C j s) (polygonSegment C j s) ≤ 0 := by
  have hexp : B (polygonSegment C j s) (polygonSegment C j s) =
      (1 - s) ^ 2 * B (C j) (C j) + 2 * (1 - s) * s * B (C j) (C (j + 1)) +
        s ^ 2 * B (C (j + 1)) (C (j + 1)) := by
    simp only [polygonSegment_def, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, hBs.eq (C (j + 1)) (C j)]; ring
  rw [hexp]
  have ha : B (C j) (C j) ≤ 0 := hI1 j
  have hb : B (C (j + 1)) (C (j + 1)) ≤ 0 := hI1 (j + 1)
  rcases le_or_gt (B (C j) (C (j + 1))) 0 with hc | hc
  · have hs0 : 0 ≤ s := hs.1
    have hs1 : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
    linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (1 - s)) ha,
      mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2 * (1 - s) * s) hc,
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg s) hb]
  · have hdisc := sub_sq_nonneg_of_incidenceTwo hI1 hI2 j
    have ha_neg : B (C j) (C j) < 0 := lt_of_le_of_ne ha fun ha0 ↦ by
      rw [ha0, zero_mul, zero_sub] at hdisc; nlinarith [sq_pos_of_pos hc]
    have hid : (-B (C j) (C j)) * ((1 - s) ^ 2 * B (C j) (C j) +
          2 * (1 - s) * s * B (C j) (C (j + 1)) + s ^ 2 * B (C (j + 1)) (C (j + 1))) =
        -(((1 - s) * B (C j) (C j) + s * B (C j) (C (j + 1))) ^ 2 +
          s ^ 2 * (B (C j) (C j) * B (C (j + 1)) (C (j + 1)) - B (C j) (C (j + 1)) ^ 2)) := by
      ring
    nlinarith [sq_nonneg ((1 - s) * B (C j) (C j) + s * B (C j) (C (j + 1))),
      mul_nonneg (sq_nonneg s) hdisc]

end Algebraic

/-! ### 4. Openness and local constancy on finite-dimensional real normed spaces -/

section Topological

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- On a finite-dimensional real normed space, the negative cone `negCone B` is open. -/
theorem isOpen_negCone (B : BilinForm ℝ V) : IsOpen (negCone B) := by
  rw [negCone_def]
  exact isOpen_Iio.preimage (QuadraticForm.continuous B.toQuadraticMap)

/-- On a finite-dimensional real normed space, the regular locus `regSet B C` is open. -/
theorem isOpen_regSet (B : BilinForm ℝ V) {N : ℕ} [NeZero N] (C : ZMod N → V) :
    IsOpen (regSet B C) := by
  have hset : regSet B C = ⋂ j : ZMod N, {x : V | (B.flip (C j)) x ≠ 0} := by
    ext x; simp [regSet_def]
  rw [hset]
  exact isOpen_iInter_of_finite fun j ↦
    isOpen_compl_singleton.preimage (B.flip (C j)).continuous_of_finiteDimensional

/-- On a finite-dimensional real normed space, the domain restriction of `windingSum B C` to the
regular locus `regSet B C` is locally constant (requiring no symmetry, non-degeneracy, or incidence
hypotheses on `B` or `C`). -/
theorem isLocallyConstant_windingSum_restrict_regSet (B : BilinForm ℝ V) {N : ℕ} [NeZero N]
    (C : ZMod N → V) : IsLocallyConstant (Set.domRestrict (regSet B C) (windingSum B C)) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  let U : ZMod N → Set (regSet B C) := fun j ↦
    if 0 < B x.1 (C j) then {y | 0 < B y.1 (C j)} else {y | B y.1 (C j) < 0}
  have hU_open (j : ZMod N) : IsOpen (U j) := by
    have hcont : Continuous fun y : regSet B C ↦ (B.flip (C j)) y.1 :=
      (B.flip (C j)).continuous_of_finiteDimensional.comp continuous_subtype_val
    dsimp only [U]; split_ifs
    exacts [isOpen_Ioi.preimage hcont, isOpen_Iio.preimage hcont]
  have hxU (j : ZMod N) : x ∈ U j := by
    dsimp only [U]; split_ifs with hpos
    exacts [hpos, lt_of_le_of_ne (not_lt.mp hpos) (mem_regSet_iff.mp x.2 j)]
  have hsign (j : ZMod N) {y : regSet B C} (hy : y ∈ U j) :
      Real.sign (B y.1 (C j)) = Real.sign (B x.1 (C j)) := by
    dsimp only [U] at hy; split_ifs at hy with hpos
    · rw [Real.sign_of_pos hy, Real.sign_of_pos hpos]
    · rw [Real.sign_of_neg hy,
        Real.sign_of_neg (lt_of_le_of_ne (not_lt.mp hpos) (mem_regSet_iff.mp x.2 j))]
  refine Filter.eventually_of_mem
    ((isOpen_iInter_of_finite hU_open).mem_nhds (Set.mem_iInter.mpr hxU)) fun y hy ↦ ?_
  have hy_mem : ∀ j : ZMod N, y ∈ U j := Set.mem_iInter.mp hy
  simp only [Set.domRestrict_apply, windingSum_def]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [hsign j (hy_mem j), hsign (j + 1) (hy_mem (j + 1))]

end Topological

/-! ### 5. Signature `(n, q)` orthonormal coordinate equivalence -/

section SignatureNormalForm

private theorem sum_add_sq_sub_eq_two_mul_sum {ι : Type*} [Fintype ι] (f g : ι → ℝ) :
    (∑ i, (f i + g i) ^ 2) - (∑ i, f i ^ 2) - (∑ i, g i ^ 2) = 2 * ∑ i, f i * g i := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- Any symmetric non-degenerate real bilinear form `B` on a finite-dimensional real vector space
whose associated quadratic form has signature `(n, q)` admits a linear equivalence
`e : V ≃ₗ[ℝ] (Fin n ⊕ Fin q → ℝ)` diagonalizing `B` into `n` positive minus `q` negative squares. -/
theorem exists_linearEquiv_realSignatureForm {B : BilinForm ℝ V} (hBs : B.IsSymm)
    (hB : B.Nondegenerate) {n q : ℕ} (hsigPos : sigPos B.toQuadraticMap = n)
    (hsigNeg : sigNeg B.toQuadraticMap = q) :
    ∃ e : V ≃ₗ[ℝ] (Fin n ⊕ Fin q → ℝ), ∀ x y : V,
      B x y = (∑ i : Fin n, e x (Sum.inl i) * e y (Sum.inl i)) -
        ∑ j : Fin q, e x (Sum.inr j) * e y (Sum.inr j) := by
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  have hQnd : B.toQuadraticMap.Nondegenerate :=
    hB.toQuadraticMap (LinearMap.ext₂ fun x y ↦ hBs.eq y x)
  obtain ⟨f⟩ := (QuadraticForm.equivalent_realSignatureForm_iff_sigPos_eq_and_sigNeg_eq hQnd n
    q).mpr ⟨hsigPos, hsigNeg⟩
  let e : V ≃ₗ[ℝ] (Fin n ⊕ Fin q → ℝ) := f.toLinearEquiv
  refine ⟨e, fun x y ↦ ?_⟩
  have hdiag (v : V) : B v v =
      (∑ i : Fin n, e v (Sum.inl i) ^ 2) - ∑ j : Fin q, e v (Sum.inr j) ^ 2 := by
    have hv := (f.map_app v).symm
    rwa [LinearMap.BilinMap.toQuadraticMap_apply, QuadraticForm.realSignatureForm_apply] at hv
  have hpol : B (x + y) (x + y) - B x x - B y y = 2 * B x y := by
    simp only [map_add, LinearMap.add_apply, hBs.eq y x]; ring
  have hp := sum_add_sq_sub_eq_two_mul_sum (e x ∘ Sum.inl) (e y ∘ Sum.inl)
  have hn := sum_add_sq_sub_eq_two_mul_sum (e x ∘ Sum.inr) (e y ∘ Sum.inr)
  simp only [Function.comp_apply, ← Pi.add_apply, ← map_add] at hp hn
  linarith [hdiag (x + y), hdiag x, hdiag y]

end SignatureNormalForm

end Papers.arxiv_2302_14761
