module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Keyi Chen, Francesco Orabona,
"Generalized Implicit Follow-The-Regularized-Leader", arXiv:2306.00201 (v1),
https://arxiv.org/abs/2306.00201. Original paper copyright (c) 2023 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_00201.ProximalEquivalence

import Papers.arxiv_2306_00201.AProxUpdates

/-!
# Closed-Form Proximal Operators for Common Losses

Formalization of Appendix A (`appendix.tex:1-10`) of Keyi Chen and
Francesco Orabona, *Generalized Implicit Follow-The-Regularized-Leader* (`arXiv:2306.00201v1`),
establishing closed-form `euclideanProxSet` memberships and canonical `TauCeti.proximalMap`
equalities for hinge loss, absolute loss, and squared loss, together with a counterexample refuting
the unsigned absolute-loss proximal formula in `appendix.tex:8`.

## Main declarations

- **Hinge loss** (`appendix.tex:7`): `Papers.«arxiv-2306.00201».mem_euclideanProxSet_hingeLoss`,
  `mem_euclideanProxSet_hingeLoss_of_sq_eq_one`, `proximalMap_hingeLoss`, and
  `proximalMap_hingeLoss_of_sq_eq_one`.
- **Absolute loss & unsigned-formula counterexample** (`appendix.tex:8`):
  `Papers.«arxiv-2306.00201».mem_euclideanProxSet_absLoss`,
  `mem_euclideanProxSet_absLoss_of_nonneg`, `proximalMap_absLoss`,
  `proximalMap_absLoss_of_nonneg`, and `counterexample_absLoss_unsigned_formula`.
- **Squared loss** (`appendix.tex:9`): `Papers.«arxiv-2306.00201».mem_euclideanProxSet_sqLoss` and
  `proximalMap_sqLoss`.

## Source correspondence

Read against `appendix.tex` (Appendix A, lines 1–10):
- Hinge loss (`appendix.tex:7`): `mem_euclideanProxSet_hingeLoss`,
  `mem_euclideanProxSet_hingeLoss_of_sq_eq_one`, `proximalMap_hingeLoss`,
  `proximalMap_hingeLoss_of_sq_eq_one`.
- Absolute loss (`appendix.tex:8`): `mem_euclideanProxSet_absLoss`,
  `mem_euclideanProxSet_absLoss_of_nonneg`, `proximalMap_absLoss`,
  `proximalMap_absLoss_of_nonneg`, and `counterexample_absLoss_unsigned_formula`.
- Squared loss (`appendix.tex:9`): `mem_euclideanProxSet_sqLoss` and `proximalMap_sqLoss`.

## Source correspondence notes

In `arXiv:2306.00201v1` (`appendix.tex`, Appendix A, lines 7–8):
- For `\ell_t(\bx) = \max(1 - y_t \langle \bs_t, \bx \rangle, 0)` (`appendix.tex:7`), the printed
  denominator `\|\bs_t\|^2` assumes binary labels `y_t \in \{-1, +1\}` (`y_t^2 = 1`), formalized
  by `mem_euclideanProxSet_hingeLoss_of_sq_eq_one` and `proximalMap_hingeLoss_of_sq_eq_one`;
  the general nonzero-label formulas with `y_t^2 \|\bs_t\|^2` are proved in
  `mem_euclideanProxSet_hingeLoss` and `proximalMap_hingeLoss`.
- For `\ell_t(\bx) = |\langle \bs_t, \bx \rangle - y_t|`, `appendix.tex:8` writes
  `\Prox_{\ell_t / \lambda}(\bx) = \bx - \min(1/\lambda, |\langle \bs_t, \bx \rangle - y_t| /
  \|\bs_t\|^2)\bs_t`, omitting the sign of `\langle \bs_t, \bx \rangle - y_t` when
  `\langle \bs_t, \bx \rangle - y_t < 0`. `mem_euclideanProxSet_absLoss` and `proximalMap_absLoss`
  give the general clamped formula `\bx - \max(-1/\lambda, \min(1/\lambda,
  (\langle \bs_t, \bx \rangle - y_t) / \|\bs_t\|^2))\bs_t`,
  `mem_euclideanProxSet_absLoss_of_nonneg` and `proximalMap_absLoss_of_nonneg` specialize to
  `0 \le \langle \bs_t, \bx \rangle - y_t`, and `counterexample_absLoss_unsigned_formula` refutes
  the unsigned formula on `E = \mathbb{R}`.
-/

public section
noncomputable section

open Filter Set Topology
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2306_00201

section AppendixA

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma convexOn_inner_sub (s : E) (y : ℝ) :
    ConvexOn ℝ Set.univ (fun w : E ↦ ⟪s, w⟫_ℝ - y) := by
  refine ⟨convex_univ, fun u _ v _ a b _ _ hab ↦ ?_⟩
  simp only [inner_add_right, real_inner_smul_right, smul_eq_mul]
  linarith [show (a + b) * y = y by rw [hab, one_mul]]

private lemma convexOn_neg_inner_sub (s : E) (y : ℝ) :
    ConvexOn ℝ Set.univ (fun w : E ↦ -(⟪s, w⟫_ℝ - y)) := by
  refine ⟨convex_univ, fun u _ v _ a b _ _ hab ↦ ?_⟩
  simp only [inner_add_right, real_inner_smul_right, smul_eq_mul]
  linarith [show (a + b) * y = y by rw [hab, one_mul]]

private lemma convexOn_hingeLoss (y : ℝ) (s : E) :
    ConvexOn ℝ Set.univ (fun w : E ↦ max (1 - y * ⟪s, w⟫_ℝ) 0) := by
  have haff : ConvexOn ℝ Set.univ (fun w : E ↦ 1 - y * ⟪s, w⟫_ℝ) := by
    convert (convexOn_inner_sub ((-y) • s) (-1)) using 2 with w
    rw [real_inner_smul_left]
    ring
  exact haff.sup (convexOn_const 0 convex_univ)

private lemma convexOn_absLoss (y : ℝ) (s : E) :
    ConvexOn ℝ Set.univ (fun w : E ↦ |⟪s, w⟫_ℝ - y|) := by
  have hmax : ConvexOn ℝ Set.univ (fun w : E ↦ max (⟪s, w⟫_ℝ - y) (-(⟪s, w⟫_ℝ - y))) :=
    (convexOn_inner_sub s y).sup (convexOn_neg_inner_sub s y)
  simpa only [← abs_eq_max_neg] using hmax

private lemma convexOn_sqLoss (y : ℝ) (s : E) :
    ConvexOn ℝ Set.univ (fun w : E ↦ (1 / 2 : ℝ) * (⟪s, w⟫_ℝ - y) ^ 2) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  have hlin : ⟪s, a • u + b • v⟫_ℝ - y = a * (⟪s, u⟫_ℝ - y) + b * (⟪s, v⟫_ℝ - y) := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    calc
      a * ⟪s, u⟫_ℝ + b * ⟪s, v⟫_ℝ - y =
          a * ⟪s, u⟫_ℝ + b * ⟪s, v⟫_ℝ - (a + b) * y := by rw [hab, one_mul]
      _ = a * (⟪s, u⟫_ℝ - y) + b * (⟪s, v⟫_ℝ - y) := by ring
  simp only [smul_eq_mul, hlin]
  have hnn : 0 ≤ (1 / 2 : ℝ) * a * b * ((⟪s, u⟫_ℝ - y) - (⟪s, v⟫_ℝ - y)) ^ 2 := by positivity
  have h1a : (1 : ℝ) - a = b := by linarith
  have h1b : (1 : ℝ) - b = a := by linarith
  nlinarith [sq_nonneg (⟪s, u⟫_ℝ - y), sq_nonneg (⟪s, v⟫_ℝ - y)]

/-- **Appendix A (`appendix.tex:7`, general binary margin)**: closed-form Euclidean proximal
update of the hinge loss `w ↦ max (1 - y * ⟪s, w⟫_ℝ) 0` for `0 < lam`, `y ≠ 0`, and `s ≠ 0`. -/
theorem mem_euclideanProxSet_hingeLoss {lam y : ℝ} {s x : E}
    (hlam : 0 < lam) (hy : y ≠ 0) (hs : s ≠ 0) :
    x + min (1 / lam) (max (1 - y * ⟪s, x⟫_ℝ) 0 / (y ^ 2 * ‖s‖ ^ 2)) • (y • s) ∈
      euclideanProxSet (1 / lam) (fun w ↦ max (1 - y * ⟪s, w⟫_ℝ) 0) x := by
  have hg_ne : (-y) • s ≠ 0 := smul_ne_zero (neg_ne_zero.2 hy) hs
  have hgnorm : ‖(-y) • s‖ ^ 2 = y ^ 2 * ‖s‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, mul_pow, sq_abs]
  have hfun :
      (fun w : E ↦ max ((1 - y * ⟪s, x⟫_ℝ) + ⟪(-y) • s, w - x⟫_ℝ) 0) =
        fun w : E ↦ max (1 - y * ⟪s, w⟫_ℝ) 0 := by
    ext w
    rw [real_inner_smul_left, inner_sub_right]
    congr 1
    ring
  have hmem := mem_euclideanProxSet_max_affine (one_div_pos.2 hlam) hg_ne
    (a := 1 - y * ⟪s, x⟫_ℝ) (x₀ := x) (y := x)
  rw [sub_self, inner_zero_right, add_zero, hgnorm, hfun, neg_smul, smul_neg,
    sub_neg_eq_add] at hmem
  exact hmem

/-- **Appendix A (`appendix.tex:7`, unit labels `y^2 = 1`)**: closed-form Euclidean proximal
update of the hinge loss `w ↦ max (1 - y * ⟪s, w⟫_ℝ) 0` when `y ^ 2 = 1` and `s ≠ 0`. -/
theorem mem_euclideanProxSet_hingeLoss_of_sq_eq_one {lam y : ℝ} {s x : E}
    (hlam : 0 < lam) (hy : y ^ 2 = 1) (hs : s ≠ 0) :
    x + min (1 / lam) (max (1 - y * ⟪s, x⟫_ℝ) 0 / ‖s‖ ^ 2) • (y • s) ∈
      euclideanProxSet (1 / lam) (fun w ↦ max (1 - y * ⟪s, w⟫_ℝ) 0) x := by
  have hy_ne : y ≠ 0 := by
    intro h0
    rw [h0] at hy
    norm_num at hy
  have hmem := mem_euclideanProxSet_hingeLoss (x := x) hlam hy_ne hs
  rwa [hy, one_mul] at hmem

/-- Direct `TauCeti.proximalMap` equality for the hinge loss (`appendix.tex:7`, general `y ≠ 0`)
on a Hilbert space. -/
theorem proximalMap_hingeLoss [CompleteSpace E] {lam y : ℝ} {s x : E}
    (hlam : 0 < lam) (hy : y ≠ 0) (hs : s ≠ 0) :
    TauCeti.proximalMap (fun w ↦ (max (1 - y * ⟪s, w⟫_ℝ) 0 : EReal))
        ⟨1 / lam, by positivity⟩ x =
      x + min (1 / lam) (max (1 - y * ⟪s, x⟫_ℝ) 0 / (y ^ 2 * ‖s‖ ^ 2)) • (y • s) :=
  ((mem_euclideanProxSet_iff_eq_proximalMap (η := ⟨1 / lam, by positivity⟩)
      (one_div_pos.2 hlam) (convexOn_hingeLoss y s)
      (by fun_prop : Continuous fun w : E ↦ max (1 - y * ⟪s, w⟫_ℝ) 0).lowerSemicontinuous).1
    (mem_euclideanProxSet_hingeLoss hlam hy hs)).symm

/-- Direct `TauCeti.proximalMap` equality for the hinge loss (`appendix.tex:7`, `y ^ 2 = 1`) on a
Hilbert space. -/
theorem proximalMap_hingeLoss_of_sq_eq_one [CompleteSpace E] {lam y : ℝ} {s x : E}
    (hlam : 0 < lam) (hy : y ^ 2 = 1) (hs : s ≠ 0) :
    TauCeti.proximalMap (fun w ↦ (max (1 - y * ⟪s, w⟫_ℝ) 0 : EReal))
        ⟨1 / lam, by positivity⟩ x =
      x + min (1 / lam) (max (1 - y * ⟪s, x⟫_ℝ) 0 / ‖s‖ ^ 2) • (y • s) :=
  ((mem_euclideanProxSet_iff_eq_proximalMap (η := ⟨1 / lam, by positivity⟩)
      (one_div_pos.2 hlam) (convexOn_hingeLoss y s)
      (by fun_prop : Continuous fun w : E ↦ max (1 - y * ⟪s, w⟫_ℝ) 0).lowerSemicontinuous).1
    (mem_euclideanProxSet_hingeLoss_of_sq_eq_one hlam hy hs)).symm

/-- **Appendix A (`appendix.tex:8`, general signed residual)**: closed-form clamped Euclidean
proximal update of the absolute loss `w ↦ |⟪s, w⟫_ℝ - y|` for `0 < lam` and `s ≠ 0`. -/
theorem mem_euclideanProxSet_absLoss {lam y : ℝ} {s x : E}
    (hlam : 0 < lam) (hs : s ≠ 0) :
    x - max (-1 / lam) (min (1 / lam) ((⟪s, x⟫_ℝ - y) / ‖s‖ ^ 2)) • s ∈
      euclideanProxSet (1 / lam) (fun w ↦ |⟪s, w⟫_ℝ - y|) x := by
  rw [mem_euclideanProxSet_iff_mem_subdifferential (convexOn_absLoss y s) (one_div_pos.2 hlam),
    TauCeti.mem_subdifferential_coe_iff]
  set r : ℝ := ⟪s, x⟫_ℝ - y
  set α : ℝ := max (-1 / lam) (min (1 / lam) (r / ‖s‖ ^ 2))
  set p : E := x - α • s
  have hsnorm : 0 < ‖s‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hs)
  have hvec : (1 / lam)⁻¹ • (x - p) = (lam * α) • s := by
    simp only [p, one_div, inv_inv, sub_sub_cancel, smul_smul]
  have hp_res : ⟪s, p⟫_ℝ - y = r - α * ‖s‖ ^ 2 := by
    simp only [p, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, r]
    ring
  intro w
  rw [innerₗ_apply_apply, hvec, real_inner_smul_right, real_inner_comm (y := w - p)]
  have hw_res : ⟪s, w⟫_ℝ - y = (⟪s, p⟫_ℝ - y) + ⟪s, w - p⟫_ℝ := by
    linarith [show ⟪s, w - p⟫_ℝ = ⟪s, w⟫_ℝ - ⟪s, p⟫_ℝ from inner_sub_right s w p]
  rcases lt_or_ge (r / ‖s‖ ^ 2) (-1 / lam) with hr_lo | hr_ge_lo
  · have hmin_lt : min (1 / lam) (r / ‖s‖ ^ 2) < -1 / lam :=
      (min_le_right _ _).trans_lt hr_lo
    have hα_eq : α = -1 / lam := max_eq_left hmin_lt.le
    have hp_neg : ⟪s, p⟫_ℝ - y < 0 := by
      rw [hp_res, hα_eq]
      have hr_mul : r < (-1 / lam) * ‖s‖ ^ 2 := (div_lt_iff₀ hsnorm).1 hr_lo
      linarith
    have hc_eq : lam * α = -1 := by
      rw [hα_eq]
      field_simp [hlam.ne']
    rw [abs_of_neg hp_neg, hc_eq, neg_one_mul, ← neg_add, ← hw_res]
    exact neg_le_abs _
  · rcases le_or_gt (r / ‖s‖ ^ 2) (1 / lam) with hr_mid | hr_hi
    · have hmin_eq : min (1 / lam) (r / ‖s‖ ^ 2) = r / ‖s‖ ^ 2 := min_eq_right hr_mid
      have hα_eq : α = r / ‖s‖ ^ 2 := by
        dsimp only [α]
        rw [hmin_eq, max_eq_right hr_ge_lo]
      have hp_zero : ⟪s, p⟫_ℝ - y = 0 := by
        rw [hp_res, hα_eq, div_mul_cancel₀ _ hsnorm.ne', sub_self]
      have habs_c : |lam * α| ≤ 1 := by
        rw [abs_le]
        have hlo : -1 ≤ lam * α := by
          have := mul_le_mul_of_nonneg_left (le_max_left (-1 / lam) (min (1 / lam) (r / ‖s‖ ^ 2)))
            hlam.le
          have heq1 : lam * (-1 / lam) = -1 := by field_simp [hlam.ne']
          rwa [heq1] at this
        have hhi : lam * α ≤ 1 := by
          have hα_le : α ≤ 1 / lam := by
            dsimp only [α]
            rw [hmin_eq, max_eq_right hr_ge_lo]
            exact hr_mid
          have := mul_le_mul_of_nonneg_left hα_le hlam.le
          have heq2 : lam * (1 / lam) = 1 := by field_simp [hlam.ne']
          rwa [heq2] at this
        exact ⟨hlo, hhi⟩
      rw [hp_zero, abs_zero, zero_add]
      have hwp : ⟪s, w - p⟫_ℝ = ⟪s, w⟫_ℝ - y := by linarith [hw_res, hp_zero]
      rw [hwp]
      calc
        lam * α * (⟪s, w⟫_ℝ - y) ≤ |lam * α * (⟪s, w⟫_ℝ - y)| := le_abs_self _
        _ = |lam * α| * |⟪s, w⟫_ℝ - y| := abs_mul _ _
        _ ≤ 1 * |⟪s, w⟫_ℝ - y| := mul_le_mul_of_nonneg_right habs_c (abs_nonneg _)
        _ = |⟪s, w⟫_ℝ - y| := one_mul _
    · have hmin_eq : min (1 / lam) (r / ‖s‖ ^ 2) = 1 / lam := min_eq_left hr_hi.le
      have hneg_le : -1 / lam ≤ 1 / lam := by
        rw [neg_div]
        exact (neg_nonpos.2 (one_div_nonneg.2 hlam.le)).trans (one_div_nonneg.2 hlam.le)
      have hα_eq : α = 1 / lam := by
        dsimp only [α]
        rw [hmin_eq, max_eq_right hneg_le]
      have hp_pos : 0 < ⟪s, p⟫_ℝ - y := by
        rw [hp_res, hα_eq]
        have hr_mul : (1 / lam) * ‖s‖ ^ 2 < r := (lt_div_iff₀ hsnorm).1 hr_hi
        linarith
      have hc_eq : lam * α = 1 := by
        rw [hα_eq]
        field_simp [hlam.ne']
      rw [abs_of_pos hp_pos, hc_eq, one_mul, ← hw_res]
      exact le_abs_self _

/-- **Appendix A (`appendix.tex:8`, nonnegative residual `0 \le \langle s, x \rangle - y`)**:
specialization of `mem_euclideanProxSet_absLoss` matching `appendix.tex:8`. -/
theorem mem_euclideanProxSet_absLoss_of_nonneg {lam y : ℝ} {s x : E}
    (hlam : 0 < lam) (hs : s ≠ 0) (hnonneg : 0 ≤ ⟪s, x⟫_ℝ - y) :
    x - min (1 / lam) (|⟪s, x⟫_ℝ - y| / ‖s‖ ^ 2) • s ∈
      euclideanProxSet (1 / lam) (fun w ↦ |⟪s, w⟫_ℝ - y|) x := by
  have hmem := mem_euclideanProxSet_absLoss (y := y) (x := x) hlam hs
  have hmin_nn : 0 ≤ min (1 / lam) ((⟪s, x⟫_ℝ - y) / ‖s‖ ^ 2) :=
    le_min (one_div_nonneg.2 hlam.le) (div_nonneg hnonneg (sq_nonneg _))
  have hneg_nonpos : -1 / lam ≤ 0 := by
    rw [neg_div]
    exact neg_nonpos.2 (one_div_nonneg.2 hlam.le)
  have hlo_le : -1 / lam ≤ min (1 / lam) ((⟪s, x⟫_ℝ - y) / ‖s‖ ^ 2) := hneg_nonpos.trans hmin_nn
  rw [max_eq_right hlo_le, ← abs_of_nonneg hnonneg] at hmem
  exact hmem

/-- Direct `TauCeti.proximalMap` equality for the absolute loss (`appendix.tex:8`, general
signed residual) on a Hilbert space. -/
theorem proximalMap_absLoss [CompleteSpace E] {lam y : ℝ} {s x : E}
    (hlam : 0 < lam) (hs : s ≠ 0) :
    TauCeti.proximalMap (fun w ↦ ((|⟪s, w⟫_ℝ - y| : ℝ) : EReal)) ⟨1 / lam, by positivity⟩ x =
      x - max (-1 / lam) (min (1 / lam) ((⟪s, x⟫_ℝ - y) / ‖s‖ ^ 2)) • s :=
  ((mem_euclideanProxSet_iff_eq_proximalMap (η := ⟨1 / lam, by positivity⟩)
      (one_div_pos.2 hlam) (convexOn_absLoss y s)
      (by fun_prop : Continuous fun w : E ↦ |⟪s, w⟫_ℝ - y|).lowerSemicontinuous).1
    (mem_euclideanProxSet_absLoss hlam hs)).symm

/-- Direct `TauCeti.proximalMap` equality for the absolute loss (`appendix.tex:8`, nonnegative
residual `0 \le \langle s, x \rangle - y`) on a Hilbert space. -/
theorem proximalMap_absLoss_of_nonneg [CompleteSpace E] {lam y : ℝ} {s x : E}
    (hlam : 0 < lam) (hs : s ≠ 0) (hnonneg : 0 ≤ ⟪s, x⟫_ℝ - y) :
    TauCeti.proximalMap (fun w ↦ ((|⟪s, w⟫_ℝ - y| : ℝ) : EReal)) ⟨1 / lam, by positivity⟩ x =
      x - min (1 / lam) (|⟪s, x⟫_ℝ - y| / ‖s‖ ^ 2) • s :=
  ((mem_euclideanProxSet_iff_eq_proximalMap (η := ⟨1 / lam, by positivity⟩)
      (one_div_pos.2 hlam) (convexOn_absLoss y s)
      (by fun_prop : Continuous fun w : E ↦ |⟪s, w⟫_ℝ - y|).lowerSemicontinuous).1
    (mem_euclideanProxSet_absLoss_of_nonneg hlam hs hnonneg)).symm

/-- Counterexample showing that the unsigned formula in `appendix.tex:8` is not in the proximal
set when `\langle s, x \rangle - y < 0`: on `E = \mathbb{R}` with `x = 0`, `s = 1`, `y = 1`, and
`\lambda = 1`, the unsigned formula yields `-1`, which has proximal objective `5/2 > 1/2`. -/
theorem counterexample_absLoss_unsigned_formula :
    let lam : ℝ := 1
    let s : ℝ := 1
    let y : ℝ := 1
    let x : ℝ := 0
    x - min (1 / lam) (|⟪s, x⟫_ℝ - y| / ‖s‖ ^ 2) • s ∉
      euclideanProxSet (1 / lam) (fun w : ℝ ↦ |⟪s, w⟫_ℝ - y|) x := by
  intro lam s y x hmem
  have hle := hmem (Set.mem_univ (1 : ℝ))
  rw [Set.mem_ofPred_eq, euclideanProxObj_def, euclideanProxObj_def] at hle
  dsimp only [lam, s, y, x] at hle
  simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs] at hle
  norm_num at hle

/-- **Appendix A (`appendix.tex:9`)**: closed-form Euclidean proximal update of the squared loss
`w ↦ (1 / 2) * (⟪s, w⟫_ℝ - y) ^ 2` for `0 < lam` and arbitrary `s : E`. -/
theorem mem_euclideanProxSet_sqLoss {lam y : ℝ} {s x : E} (hlam : 0 < lam) :
    x - ((⟪s, x⟫_ℝ - y) / (lam + ‖s‖ ^ 2)) • s ∈
      euclideanProxSet (1 / lam) (fun w ↦ (1 / 2 : ℝ) * (⟪s, w⟫_ℝ - y) ^ 2) x := by
  have hden : 0 < lam + ‖s‖ ^ 2 := by positivity
  rw [mem_euclideanProxSet_iff_mem_subdifferential (convexOn_sqLoss y s) (one_div_pos.2 hlam),
    TauCeti.mem_subdifferential_coe_iff]
  set α : ℝ := (⟪s, x⟫_ℝ - y) / (lam + ‖s‖ ^ 2)
  set p : E := x - α • s
  have hp_res : ⟪s, p⟫_ℝ - y = lam * α := by
    simp only [p, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, α]
    field_simp [hden.ne']
    ring
  have hvec : (1 / lam)⁻¹ • (x - p) = (⟪s, p⟫_ℝ - y) • s := by
    simp only [p, one_div, inv_inv, sub_sub_cancel, smul_smul, hp_res]
  intro w
  rw [innerₗ_apply_apply, hvec, real_inner_smul_right, real_inner_comm (y := w - p)]
  have hw_split : ⟪s, w - p⟫_ℝ = (⟪s, w⟫_ℝ - y) - (⟪s, p⟫_ℝ - y) := by
    rw [inner_sub_right]
    ring
  rw [hw_split]
  nlinarith [sq_nonneg ((⟪s, w⟫_ℝ - y) - (⟪s, p⟫_ℝ - y))]

/-- Direct `TauCeti.proximalMap` equality for the squared loss (`appendix.tex:9`) on a Hilbert
space. -/
theorem proximalMap_sqLoss [CompleteSpace E] {lam y : ℝ} {s x : E} (hlam : 0 < lam) :
    TauCeti.proximalMap (fun w ↦ ((1 / 2 : ℝ) * (⟪s, w⟫_ℝ - y) ^ 2 : EReal))
        ⟨1 / lam, by positivity⟩ x =
      x - ((⟪s, x⟫_ℝ - y) / (lam + ‖s‖ ^ 2)) • s :=
  ((mem_euclideanProxSet_iff_eq_proximalMap (η := ⟨1 / lam, by positivity⟩)
      (one_div_pos.2 hlam) (convexOn_sqLoss y s)
      (by fun_prop :
        Continuous fun w : E ↦ (1 / 2 : ℝ) * (⟪s, w⟫_ℝ - y) ^ 2).lowerSemicontinuous).1
    (mem_euclideanProxSet_sqLoss hlam)).symm

end AppendixA

end Papers.arxiv_2306_00201
end
