module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santiago Laplagne, "Sum of squares
   decomposition of positive polynomials with rational coefficients", arXiv:2312.16801,
   https://arxiv.org/abs/2312.16801v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Santiago Laplagne, "Sum of squares decomposition of positive polynomials with rational
coefficients", arXiv:2312.16801 (arXiv:2312.16801v1; Journal of Pure and Applied Algebra,
2024, https://doi.org/10.1016/j.jpaa.2024.107631), https://arxiv.org/abs/2312.16801v1.
Copyright © 2023–2024 Santiago Laplagne. Licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/, legal code:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranty (see
Section 5 of CC BY 4.0). This Lean 4 formalization is an AI-generated adaptation of the
source preprint; no endorsement by the author is implied.
-/

public import Mathlib.Algebra.Ring.SumsOfSquares
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# First Building Block: A Rational Quartic That Is an $\mathbb{R}$-SOS but Not a $\mathbb{Q}$-SOS

Formalization of the first building block of Santiago Laplagne's construction
(`arXiv:2312.16801v1`): a homogeneous quartic $f \in \mathbb{Q}[x_0, x_1, x_2, x_3]$ that
decomposes as a sum of three squares over $\mathbb{Q}(\sqrt[3]{2}) \subset \mathbb{R}$, has no
nontrivial real zero with $x_2 = 0$, and admits no sum-of-squares decomposition over $\mathbb{Q}$.

## Main declarations

- **Algebraic scalars**: `LaplagneSOS.alpha`, `LaplagneSOS.alpha_cube`, `LaplagneSOS.alpha_gt`,
  `LaplagneSOS.alpha_lt`, `LaplagneSOS.beta`, `LaplagneSOS.beta_sq`, `LaplagneSOS.beta_gt`,
  `LaplagneSOS.beta_lt`, `LaplagneSOS.one_alpha_alphaSq_linIndep`, `LaplagneSOS.beta_notMem_qAlpha`.
- **Quartic form**: `LaplagneSOS.p1Poly`, `LaplagneSOS.p2Poly`, `LaplagneSOS.p3Poly`,
  `LaplagneSOS.fPoly`, `LaplagneSOS.fPoly_isHomogeneous`, `LaplagneSOS.fPoly_map_real_eq_sum_sq`,
  `LaplagneSOS.fPoly_isSumSq_real`, `LaplagneSOS.fPoly_eval_r2_eq_zero`,
  `LaplagneSOS.fPoly_no_real_root_with_x2_zero`.
- **Monomial basis & kernel**: `LaplagneSOS.exp4`, `LaplagneSOS.monomialExpX`,
  `LaplagneSOS.monomialBasisX`, `LaplagneSOS.coordVecX`, `LaplagneSOS.polyOfCoordX`,
  `LaplagneSOS.polyOfCoordX_isHomogeneous`, `LaplagneSOS.polyOfCoordX_coordVecX`,
  `LaplagneSOS.uPrinted`, `LaplagneSOS.uVec`, `LaplagneSOS.uVec_x2_sq_eq_zero`,
  `LaplagneSOS.span_uPrinted_inter_rat_eq_zero`, `LaplagneSOS.span_uVec_inter_rat_eq_zero`,
  `LaplagneSOS.p1Vec_notMem_span_uPrinted`, `LaplagneSOS.p1Vec_mem_span_uVec`,
  `LaplagneSOS.p2Vec_mem_span_uVec`, `LaplagneSOS.p3Vec_mem_span_uVec`.
- **Dual functional & obstruction**: `LaplagneSOS.ellXCoeffTuple`, `LaplagneSOS.ellXCoeff`,
  `LaplagneSOS.ellX`, `LaplagneSOS.matQX`, `LaplagneSOS.matAX`,
  `LaplagneSOS.ellX_uPoly_mul_eq_zero`, `LaplagneSOS.ellX_fPoly_eq_zero`,
  `LaplagneSOS.ellX_x2_pow4`, `LaplagneSOS.ellX_sq_nonneg`, `LaplagneSOS.ellX_sq_eq_zero_iff`,
  `LaplagneSOS.matQX_posSemidef`, `LaplagneSOS.matAX_posDef`,
  `LaplagneSOS.isHomogeneous_of_sum_sq_eq_homogeneous`, `LaplagneSOS.fPoly_not_isSumSq_rat`.

## Source correspondence

- `\label{section:block1}`: `p1Poly`, `p2Poly`, `p3Poly`, `fPoly`, `fPoly_map_real_eq_sum_sq`,
  `fPoly_eval_r2_eq_zero`, `fPoly_no_real_root_with_x2_zero`, `monomialBasisX`, `uPrinted`,
  `uVec`, `span_uPrinted_inter_rat_eq_zero`, `span_uVec_inter_rat_eq_zero`, `ellX`, `matQX`,
  `matAX`, `matQX_posSemidef`, `matAX_posDef`.
- `\label{prop:block1}`: `fPoly_not_isSumSq_rat`.

## Formalization Notes

In `arXiv:2312.16801v1` (`\label{section:block1}`, display of the second set of kernel generators),
the printed first coordinates of $u_5$ and $u_6$ contain an extra $+ 2$ term
($\alpha^2 + 2\alpha + 2\beta + 2$ and $-\alpha + 2$ instead of $\alpha^2 + 2\alpha + 2\beta$
and $-\alpha$). While the printed span still intersects $\mathbb{Q}^{10}$ trivially
(`span_uPrinted_inter_rat_eq_zero`), the quadric $p_1$ does not lie in the span of the printed
vectors (`p1Vec_notMem_span_uPrinted`), so no positive semidefinite dual form vanishing on $f$ can
have the printed span as its kernel. Removing the $+ 2$ offset yields the exact kernel generators
`uVec` of `matQX`, containing `p1Poly`, `p2Poly`, and `p3Poly`.
-/

@[expose] public section

namespace LaplagneSOS

open MvPolynomial Matrix

/-! ### Real algebraic numbers `alpha` and `beta` -/

/-- The real cube root $\alpha = 2^{1/3}$ of $2$. -/
noncomputable def alpha : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3)

/-- $\alpha$ satisfies $\alpha^3 = 2$. -/
theorem alpha_cube : alpha ^ 3 = 2 := by
  unfold alpha
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

private lemma alpha_pos : 0 < alpha := Real.rpow_pos_of_pos (by norm_num) _

private lemma alpha_gt_five : (125992 : ℝ) / 100000 < alpha :=
  lt_of_pow_lt_pow_left₀ 3 alpha_pos.le (by rw [alpha_cube]; norm_num)

private lemma alpha_lt_five : alpha < (125993 : ℝ) / 100000 :=
  lt_of_pow_lt_pow_left₀ 3 (by norm_num) (by rw [alpha_cube]; norm_num)

/-- Lower bound $1.2599 < \alpha$. -/
theorem alpha_gt : (12599 : ℝ) / 10000 < alpha := by linarith [alpha_gt_five]

/-- Upper bound $\alpha < 1.2600$. -/
theorem alpha_lt : alpha < (12600 : ℝ) / 10000 := by linarith [alpha_lt_five]

/-- The positive real root $\beta$ of $X^2 + \alpha^2 X + (1 - \alpha^2) = 0$. -/
noncomputable def beta : ℝ :=
  (-alpha ^ 2 + Real.sqrt (alpha ^ 4 + 4 * alpha ^ 2 - 4)) / 2

private lemma beta_disc_pos : 0 < alpha ^ 4 + 4 * alpha ^ 2 - 4 := by
  have : 1 < alpha ^ 2 := by nlinarith [alpha_gt]
  have : 0 ≤ alpha ^ 4 := by positivity
  linarith

/-- $\beta$ satisfies $\beta^2 + \alpha^2 \beta + (1 - \alpha^2) = 0$. -/
theorem beta_sq : beta ^ 2 + alpha ^ 2 * beta + (1 - alpha ^ 2) = 0 := by
  have hsq := Real.sq_sqrt beta_disc_pos.le
  unfold beta; linear_combination (1 / 4 : ℝ) * hsq

private lemma beta_pos : 0 < beta := by
  unfold beta
  have h1 : alpha ^ 4 < alpha ^ 4 + 4 * alpha ^ 2 - 4 := by nlinarith [alpha_gt]
  have h2 : alpha ^ 2 < Real.sqrt (alpha ^ 4 + 4 * alpha ^ 2 - 4) := calc
    alpha ^ 2 = Real.sqrt ((alpha ^ 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
    _ = Real.sqrt (alpha ^ 4) := by ring_nf
    _ < Real.sqrt (alpha ^ 4 + 4 * alpha ^ 2 - 4) := Real.sqrt_lt_sqrt (by positivity) h1
  linarith

private lemma beta_quad_factor (y : ℝ) :
    (y - beta) * (y + beta + alpha ^ 2) = y ^ 2 + alpha ^ 2 * y + (1 - alpha ^ 2) := by
  linear_combination -beta_sq

/-- Lower bound $0.3096 < \beta$. -/
theorem beta_gt : (3096 : ℝ) / 10000 < beta := by
  have hα2 : ((125992 : ℝ) / 100000) ^ 2 < alpha ^ 2 := by nlinarith [alpha_gt_five]
  have hval : ((3096 : ℝ) / 10000) ^ 2 + alpha ^ 2 * (3096 / 10000) + (1 - alpha ^ 2) < 0 := by
    nlinarith
  have hpos : 0 < 3096 / 10000 + beta + alpha ^ 2 := by
    have : 0 ≤ alpha ^ 2 := by positivity
    linarith [beta_pos]
  nlinarith [beta_quad_factor (3096 / 10000)]

/-- Upper bound $\beta < 0.3097$. -/
theorem beta_lt : beta < (3097 : ℝ) / 10000 := by
  have hα2 : alpha ^ 2 < ((125993 : ℝ) / 100000) ^ 2 := by nlinarith [alpha_lt_five, alpha_pos]
  have hval : 0 < ((3097 : ℝ) / 10000) ^ 2 + alpha ^ 2 * (3097 / 10000) + (1 - alpha ^ 2) := by
    nlinarith
  have hpos : 0 < 3097 / 10000 + beta + alpha ^ 2 := by
    have : 0 ≤ alpha ^ 2 := by positivity
    linarith [beta_pos]
  nlinarith [beta_quad_factor (3097 / 10000)]

private lemma clear_rat_triple (a b c : ℚ) :
    ∃ (D : ℕ) (u v w : ℤ), 0 < D ∧ (u : ℚ) = D * a ∧ (v : ℚ) = D * b ∧ (w : ℚ) = D * c := by
  refine ⟨a.den * b.den * c.den,
    a.num * (b.den * c.den : ℕ), b.num * (a.den * c.den : ℕ), c.num * (a.den * b.den : ℕ),
    by positivity, ?_, ?_, ?_⟩ <;> push_cast
  · linear_combination (b.den : ℚ) * (c.den : ℚ) * a.mul_den_eq_num.symm
  · linear_combination (a.den : ℚ) * (c.den : ℚ) * b.mul_den_eq_num.symm
  · linear_combination (a.den : ℚ) * (b.den : ℚ) * c.mul_den_eq_num.symm

private lemma two_dvd_of_cube_even (x : ℤ) (h : (2 : ℤ) ∣ x ^ 3) : (2 : ℤ) ∣ x := by
  rcases h with ⟨k, hk⟩
  rcases Int.emod_two_eq_zero_or_one x with h0 | h1
  · exact Int.dvd_of_emod_eq_zero h0
  · exfalso
    have hx : x = 2 * (x / 2) + 1 := by omega
    rw [hx] at hk
    have : (2 * (x / 2) + 1) ^ 3 =
        2 * (4 * (x / 2) ^ 3 + 6 * (x / 2) ^ 2 + 3 * (x / 2)) + 1 := by ring
    omega

private lemma int_norm_cube_two_zero (u v w : ℤ)
    (h : u ^ 3 + 2 * v ^ 3 + 4 * w ^ 3 - 6 * u * v * w = 0) :
    u = 0 ∧ v = 0 ∧ w = 0 := by
  suffices ∀ n : ℕ, ∀ u v w : ℤ, u.natAbs + v.natAbs + w.natAbs ≤ n →
      u ^ 3 + 2 * v ^ 3 + 4 * w ^ 3 - 6 * u * v * w = 0 → u = 0 ∧ v = 0 ∧ w = 0 from
    this _ u v w le_rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u v w hle heq
    rcases two_dvd_of_cube_even u ⟨-v ^ 3 - 2 * w ^ 3 + 3 * u * v * w, by linarith⟩ with
      ⟨u', rfl⟩
    rcases two_dvd_of_cube_even v ⟨-w ^ 3 - 2 * u' ^ 3 + 3 * v * w * u', by linarith⟩ with
      ⟨v', rfl⟩
    rcases two_dvd_of_cube_even w ⟨-u' ^ 3 - 2 * v' ^ 3 + 3 * w * u' * v', by linarith⟩ with
      ⟨w', rfl⟩
    by_cases hz : u' = 0 ∧ v' = 0 ∧ w' = 0
    · rcases hz with ⟨rfl, rfl, rfl⟩; simp
    · have hsum : u'.natAbs + v'.natAbs + w'.natAbs <
          (2 * u').natAbs + (2 * v').natAbs + (2 * w').natAbs := by
        simp only [Int.natAbs_mul]; change _ < 2 * u'.natAbs + 2 * v'.natAbs + 2 * w'.natAbs; omega
      have ⟨hu, hv, hw⟩ := ih _ (lt_of_lt_of_le hsum hle) u' v' w' le_rfl (by linarith)
      exact ⟨by simp [hu], by simp [hv], by simp [hw]⟩

/-- The real numbers $1, \alpha, \alpha^2$ are linearly independent over $\mathbb{Q}$. -/
theorem one_alpha_alphaSq_linIndep (a b c : ℚ)
    (h : (a : ℝ) + (b : ℝ) * alpha + (c : ℝ) * alpha ^ 2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  obtain ⟨D, u, v, w, hDpos, hu, hv, hw⟩ := clear_rat_triple a b c
  have hDne : (D : ℚ) ≠ 0 := by positivity
  have hrel : (u : ℝ) + (v : ℝ) * alpha + (w : ℝ) * alpha ^ 2 = 0 := by
    rw [show (u : ℝ) = (D : ℝ) * a by exact_mod_cast hu,
      show (v : ℝ) = (D : ℝ) * b by exact_mod_cast hv,
      show (w : ℝ) = (D : ℝ) * c by exact_mod_cast hw]
    linear_combination (D : ℝ) * h
  have hnormR : ((u ^ 3 + 2 * v ^ 3 + 4 * w ^ 3 - 6 * u * v * w : ℤ) : ℝ) = 0 := by
    push_cast
    linear_combination
      ((u : ℝ) ^ 2 - 2 * v * w + (2 * w ^ 2 - u * v) * alpha + (v ^ 2 - u * w) * alpha ^ 2) *
        hrel -
      ((v : ℝ) ^ 3 + 2 * w ^ 3 - 2 * u * v * w + (v ^ 2 * w - u * w ^ 2) * alpha) * alpha_cube
  obtain ⟨hu0, hv0, hw0⟩ := int_norm_cube_two_zero u v w (by exact_mod_cast hnormR)
  exact ⟨(mul_eq_zero.mp (by rw [← hu, hu0, Int.cast_zero])).resolve_left hDne,
    (mul_eq_zero.mp (by rw [← hv, hv0, Int.cast_zero])).resolve_left hDne,
    (mul_eq_zero.mp (by rw [← hw, hw0, Int.cast_zero])).resolve_left hDne⟩

private lemma zmod5_sq_eq_three_sq :
    ∀ x y : ZMod 5, x ^ 2 = 3 * y ^ 2 → x = 0 ∧ y = 0 := by decide

private lemma zmod5_quad_sys_zero :
    ∀ v w : ZMod 5,
      (2 * v + w) ^ 2 + 4 * v * w = 0 →
      2 * (2 * v + w) * v + 2 * w ^ 2 = 0 →
      2 * (2 * v + w) * w + v ^ 2 = 0 → v = 0 ∧ w = 0 := by decide

private lemma int_beta_sys_zero (u v w d : ℤ)
    (h1 : u ^ 2 + 4 * v * w = -4 * d ^ 2) (h2 : 2 * u * v + 2 * w ^ 2 = 2 * d ^ 2)
    (h3 : 2 * u * w + v ^ 2 = 4 * d ^ 2) : u = 0 ∧ v = 0 ∧ w = 0 ∧ d = 0 := by
  suffices ∀ n : ℕ, ∀ u v w d : ℤ, u.natAbs + v.natAbs + w.natAbs + d.natAbs ≤ n →
      u ^ 2 + 4 * v * w = -4 * d ^ 2 → 2 * u * v + 2 * w ^ 2 = 2 * d ^ 2 →
      2 * u * w + v ^ 2 = 4 * d ^ 2 → u = 0 ∧ v = 0 ∧ w = 0 ∧ d = 0 from
    this _ u v w d le_rfl h1 h2 h3
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u v w d hle h1 h2 h3
    have hz1 : (u : ZMod 5) ^ 2 + 4 * v * w = -4 * d ^ 2 := by
      simpa using congrArg (Int.cast (R := ZMod 5)) h1
    have hz2 : 2 * (u : ZMod 5) * v + 2 * w ^ 2 = 2 * d ^ 2 := by
      simpa using congrArg (Int.cast (R := ZMod 5)) h2
    have hz3 : 2 * (u : ZMod 5) * w + v ^ 2 = 4 * d ^ 2 := by
      simpa using congrArg (Int.cast (R := ZMod 5)) h3
    have h5 : (5 : ZMod 5) = 0 := rfl
    have hcomb : ((u : ZMod 5) + 3 * v + 4 * w) ^ 2 = 3 * (d : ZMod 5) ^ 2 := by
      linear_combination hz1 + 4 * hz3 + 3 * hz2 +
        ((v : ZMod 5) ^ 2 + 2 * w ^ 2 + 4 * v * w + 3 * d ^ 2) * h5
    obtain ⟨hlin, hd5⟩ := zmod5_sq_eq_three_sq _ _ hcomb
    have hu_eq : (u : ZMod 5) = 2 * v + w := by
      linear_combination hlin - ((v : ZMod 5) + w) * h5
    have ⟨hv5, hw5⟩ := zmod5_quad_sys_zero v w
      (by rw [← hu_eq, hz1, hd5]; ring) (by rw [← hu_eq, hz2, hd5]; ring)
      (by rw [← hu_eq, hz3, hd5]; ring)
    have hu5 : (u : ZMod 5) = 0 := by rw [hu_eq, hv5, hw5]; ring
    rcases (ZMod.intCast_zmod_eq_zero_iff_dvd u 5).mp hu5 with ⟨u', rfl⟩
    rcases (ZMod.intCast_zmod_eq_zero_iff_dvd v 5).mp hv5 with ⟨v', rfl⟩
    rcases (ZMod.intCast_zmod_eq_zero_iff_dvd w 5).mp hw5 with ⟨w', rfl⟩
    rcases (ZMod.intCast_zmod_eq_zero_iff_dvd d 5).mp hd5 with ⟨d', rfl⟩
    simp only [Nat.cast_ofNat] at h1 h2 h3 hle
    by_cases hz : u' = 0 ∧ v' = 0 ∧ w' = 0 ∧ d' = 0
    · rcases hz with ⟨rfl, rfl, rfl, rfl⟩; simp
    · have hsum : u'.natAbs + v'.natAbs + w'.natAbs + d'.natAbs <
          (5 * u').natAbs + (5 * v').natAbs + (5 * w').natAbs + (5 * d').natAbs := by
        simp only [Int.natAbs_mul]
        change _ < 5 * u'.natAbs + 5 * v'.natAbs + 5 * w'.natAbs + 5 * d'.natAbs; omega
      have h1' : u' ^ 2 + 4 * v' * w' = -4 * d' ^ 2 := by
        have : 25 * (u' ^ 2 + 4 * v' * w') = 25 * (-4 * d' ^ 2) := by linear_combination h1
        linarith
      have h2' : 2 * u' * v' + 2 * w' ^ 2 = 2 * d' ^ 2 := by
        have : 25 * (2 * u' * v' + 2 * w' ^ 2) = 25 * (2 * d' ^ 2) := by linear_combination h2
        linarith
      have h3' : 2 * u' * w' + v' ^ 2 = 4 * d' ^ 2 := by
        have : 25 * (2 * u' * w' + v' ^ 2) = 25 * (4 * d' ^ 2) := by linear_combination h3
        linarith
      have ⟨hu0, hv0, hw0, hd0⟩ := ih _ (lt_of_lt_of_le hsum hle) u' v' w' d' le_rfl h1' h2' h3'
      exact ⟨by simp [hu0], by simp [hv0], by simp [hw0], by simp [hd0]⟩

/-- The real number $\beta$ does not lie in $\mathbb{Q}(\alpha)$. -/
theorem beta_notMem_qAlpha (a b c : ℚ) :
    beta ≠ (a : ℝ) + (b : ℝ) * alpha + (c : ℝ) * alpha ^ 2 := by
  intro hβ
  have hsq : (2 * beta + alpha ^ 2) ^ 2 = -4 + 2 * alpha + 4 * alpha ^ 2 := by
    linear_combination 4 * beta_sq + alpha * alpha_cube
  let a' : ℚ := 2 * a; let b' : ℚ := 2 * b; let c' : ℚ := 2 * c + 1
  have hval : 2 * beta + alpha ^ 2 = (a' : ℝ) + (b' : ℝ) * alpha + (c' : ℝ) * alpha ^ 2 := by
    dsimp [a', b', c']; push_cast; linear_combination 2 * hβ
  have hrel :
      ((a' ^ 2 + 4 * b' * c' + 4 : ℚ) : ℝ) + ((2 * a' * b' + 2 * c' ^ 2 - 2 : ℚ) : ℝ) * alpha +
      ((2 * a' * c' + b' ^ 2 - 4 : ℚ) : ℝ) * alpha ^ 2 = 0 := by
    push_cast
    linear_combination
      -(2 * beta + alpha ^ 2 + ((a' : ℝ) + b' * alpha + c' * alpha ^ 2)) * hval +
      hsq - (2 * (b' : ℝ) * c' + (c' : ℝ) ^ 2 * alpha) * alpha_cube
  obtain ⟨e1, e2, e3⟩ := one_alpha_alphaSq_linIndep _ _ _ hrel
  obtain ⟨D, u, v, w, hDpos, hu, hv, hw⟩ := clear_rat_triple a' b' c'
  have h1 : u ^ 2 + 4 * v * w = -4 * (D : ℤ) ^ 2 := by
    exact_mod_cast (show (u : ℚ) ^ 2 + 4 * v * w = -4 * (D : ℚ) ^ 2 by
      rw [hu, hv, hw]; linear_combination (D : ℚ) ^ 2 * e1)
  have h2 : 2 * u * v + 2 * w ^ 2 = 2 * (D : ℤ) ^ 2 := by
    exact_mod_cast (show 2 * (u : ℚ) * v + 2 * w ^ 2 = 2 * (D : ℚ) ^ 2 by
      rw [hu, hv, hw]; linear_combination (D : ℚ) ^ 2 * e2)
  have h3 : 2 * u * w + v ^ 2 = 4 * (D : ℤ) ^ 2 := by
    exact_mod_cast (show 2 * (u : ℚ) * w + v ^ 2 = 4 * (D : ℚ) ^ 2 by
      rw [hu, hv, hw]; linear_combination (D : ℚ) ^ 2 * e3)
  obtain ⟨_, _, _, hD0⟩ := int_beta_sys_zero u v w (D : ℤ) h1 h2 h3
  omega

/-! ### Polynomials `p1Poly`, `p2Poly`, `p3Poly`, and `fPoly` -/

/-- First homogeneous quadratic polynomial $p_1 \in \mathbb{R}[x_0, x_1, x_2, x_3]$. -/
noncomputable def p1Poly : MvPolynomial (Fin 4) ℝ :=
  C (-4 * alpha ^ 2 + 4 * alpha - 2) * X 0 ^ 2 + X 1 ^ 2 -
    2 * X 1 * X 2 + 2 * X 2 * X 3 - 2 * X 3 ^ 2

/-- Second homogeneous quadratic polynomial $p_2 \in \mathbb{R}[x_0, x_1, x_2, x_3]$. -/
noncomputable def p2Poly : MvPolynomial (Fin 4) ℝ :=
  C (-4 * alpha ^ 2 - 4 * alpha + 6) * X 0 ^ 2 + X 1 ^ 2 +
    2 * X 1 * X 2 + 2 * X 2 * X 3 + 2 * X 3 ^ 2

/-- Third homogeneous quadratic polynomial $p_3 \in \mathbb{R}[x_0, x_1, x_2, x_3]$. -/
noncomputable def p3Poly : MvPolynomial (Fin 4) ℝ :=
  C (4 * alpha) * X 0 * X 1 + 4 * X 0 * X 2 + C (4 * alpha ^ 2) * X 0 * X 3

/-- The rational quartic polynomial $f \in \mathbb{Q}[x_0, x_1, x_2, x_3]$ obtained as
$p_1^2 + p_2^2 + p_3^2$. -/
noncomputable def fPoly : MvPolynomial (Fin 4) ℚ :=
  40 * X 0 ^ 4 + 8 * X 0 ^ 2 * X 1 ^ 2 + 32 * X 0 ^ 2 * X 1 * X 2 +
    64 * X 0 ^ 2 * X 1 * X 3 + 16 * X 0 ^ 2 * X 2 ^ 2 + 16 * X 0 ^ 2 * X 2 * X 3 +
    32 * X 0 ^ 2 * X 3 ^ 2 + 2 * X 1 ^ 4 + 8 * X 1 ^ 2 * X 2 ^ 2 +
    8 * X 1 ^ 2 * X 2 * X 3 + 16 * X 1 * X 2 * X 3 ^ 2 + 8 * X 2 ^ 2 * X 3 ^ 2 +
    8 * X 3 ^ 4

/-- `fPoly` is homogeneous of degree $4$. -/
theorem fPoly_isHomogeneous : fPoly.IsHomogeneous 4 := by
  have hX (i : Fin 4) : (X i : MvPolynomial (Fin 4) ℚ).IsHomogeneous 1 := isHomogeneous_X ℚ i
  have h2 (i : Fin 4) : (X i ^ 2 : MvPolynomial (Fin 4) ℚ).IsHomogeneous 2 :=
    isHomogeneous_X_pow i 2
  have h4 (i : Fin 4) : (X i ^ 4 : MvPolynomial (Fin 4) ℚ).IsHomogeneous 4 :=
    isHomogeneous_X_pow i 4
  have hN (n : ℕ) {p : MvPolynomial (Fin 4) ℚ} (hp : p.IsHomogeneous 4) :
      ((n : MvPolynomial (Fin 4) ℚ) * p).IsHomogeneous 4 := by
    simpa [map_natCast] using hp.C_mul (n : ℚ)
  unfold fPoly
  repeat' apply IsHomogeneous.add
  · exact hN 40 (h4 0)
  · simpa [mul_assoc] using hN 8 ((h2 0).mul (h2 1))
  · simpa [mul_assoc] using hN 32 ((h2 0).mul ((hX 1).mul (hX 2)))
  · simpa [mul_assoc] using hN 64 ((h2 0).mul ((hX 1).mul (hX 3)))
  · simpa [mul_assoc] using hN 16 ((h2 0).mul (h2 2))
  · simpa [mul_assoc] using hN 16 ((h2 0).mul ((hX 2).mul (hX 3)))
  · simpa [mul_assoc] using hN 32 ((h2 0).mul (h2 3))
  · exact hN 2 (h4 1)
  · simpa [mul_assoc] using hN 8 ((h2 1).mul (h2 2))
  · simpa [mul_assoc] using hN 8 ((h2 1).mul ((hX 2).mul (hX 3)))
  · simpa [mul_assoc] using hN 16 ((hX 1).mul ((hX 2).mul (h2 3)))
  · simpa [mul_assoc] using hN 8 ((h2 2).mul (h2 3))
  · exact hN 8 (h4 3)

/-- Over $\mathbb{R}$, `fPoly` decomposes as $p_1^2 + p_2^2 + p_3^2$. -/
theorem fPoly_map_real_eq_sum_sq :
    fPoly.map (algebraMap ℚ ℝ) = p1Poly ^ 2 + p2Poly ^ 2 + p3Poly ^ 2 := by
  have hα : (C alpha : MvPolynomial (Fin 4) ℝ) ^ 3 = 2 := by
    rw [← map_pow, alpha_cube, map_ofNat]
  unfold fPoly p1Poly p2Poly p3Poly
  simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat, map_X]
  linear_combination
    -(32 * C alpha * X 0 ^ 4 + 32 * X 0 ^ 2 * X 1 * X 3 + 16 * C alpha * X 0 ^ 2 * X 3 ^ 2) * hα

/-- Over $\mathbb{R}$, `fPoly` is a sum of squares. -/
theorem fPoly_isSumSq_real : IsSumSq (fPoly.map (algebraMap ℚ ℝ)) := by
  rw [fPoly_map_real_eq_sum_sq]
  simpa [sq] using
    ((IsSumSq.mul_self p1Poly).add (IsSumSq.mul_self p2Poly)).add (IsSumSq.mul_self p3Poly)

/-- The point $r_2 = (0, 0, 1, 0)$ is a real root of `fPoly`. -/
theorem fPoly_eval_r2_eq_zero :
    eval (![0, 0, 1, 0] : Fin 4 → ℝ) (fPoly.map (algebraMap ℚ ℝ)) = 0 := by
  rw [fPoly_map_real_eq_sum_sq]; simp [p1Poly, p2Poly, p3Poly]

/-- `fPoly` has no nontrivial real root with $x_2 = 0$. -/
theorem fPoly_no_real_root_with_x2_zero (x : Fin 4 → ℝ) (hx2 : x 2 = 0)
    (hf : eval x (fPoly.map (algebraMap ℚ ℝ)) = 0) : x = 0 := by
  rw [fPoly_map_real_eq_sum_sq, map_add, map_add, map_pow, map_pow, map_pow] at hf
  have h1 : eval x p1Poly = 0 := by nlinarith [sq_nonneg (eval x p2Poly), sq_nonneg (eval x p3Poly)]
  have h2 : eval x p2Poly = 0 := by nlinarith [sq_nonneg (eval x p1Poly), sq_nonneg (eval x p3Poly)]
  have h3 : eval x p3Poly = 0 := by nlinarith [sq_nonneg (eval x p1Poly), sq_nonneg (eval x p2Poly)]
  simp only [p1Poly, p2Poly, p3Poly, map_sub, map_add, map_mul, map_pow, map_ofNat, eval_C, eval_X,
    hx2, mul_zero, zero_mul, add_zero, sub_zero] at h1 h2 h3
  by_cases hx0 : x 0 = 0
  · rw [hx0] at h1 h2
    have hx1 : x 1 = 0 := by nlinarith
    have hx3 : x 3 = 0 := by nlinarith
    ext i; fin_cases i <;> assumption
  · exfalso
    have hfac : 4 * alpha * x 0 * (x 1 + alpha * x 3) = 0 := by linear_combination h3
    have hne : 4 * alpha * x 0 ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) alpha_pos.ne') hx0
    have hx1 : x 1 = -alpha * x 3 := by
      have : x 1 + alpha * x 3 = 0 := (mul_eq_zero.mp hfac).resolve_left hne
      linarith
    rw [hx1] at h1 h2
    have hrel : (24 - 24 * alpha ^ 2) * x 0 ^ 2 = 0 := by
      linear_combination 2 * (h1 + h2) - alpha ^ 2 * (h2 - h1) - 8 * x 0 ^ 2 * alpha_cube
    have : 24 - 24 * alpha ^ 2 = 0 := (mul_eq_zero.mp hrel).resolve_right (pow_ne_zero 2 hx0)
    nlinarith [alpha_gt]

/-! ### Monomial basis, coordinate maps, and kernel generators -/

/-- Exponent vector $(a, b, c, d)$ as a finitely supported function `Fin 4 →₀ ℕ`. -/
noncomputable def exp4 (a b c d : ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c + Finsupp.single 3 d

@[simp]
lemma exp4_apply (a b c d : ℕ) (i : Fin 4) : exp4 a b c d i = ![a, b, c, d] i := by
  fin_cases i <;> simp [exp4]

private lemma exp4_add (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℕ) :
    exp4 a₁ b₁ c₁ d₁ + exp4 a₂ b₂ c₂ d₂ = exp4 (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) (d₁ + d₂) := by
  ext i; fin_cases i <;> simp [exp4]

/-- Ordered list of the $10$ degree-$2$ exponent vectors in $4$ variables. -/
noncomputable def monomialExpX : Fin 10 → (Fin 4 →₀ ℕ) :=
  ![exp4 2 0 0 0, exp4 1 1 0 0, exp4 1 0 1 0, exp4 1 0 0 1,
    exp4 0 2 0 0, exp4 0 1 1 0, exp4 0 1 0 1, exp4 0 0 2 0, exp4 0 0 1 1, exp4 0 0 0 2]

/-- The ordered monomial basis $\mathcal{M}_{\mathbf{x}}$ of homogeneous degree-$2$ polynomials
in $4$ variables:
$(x_0^2, x_0 x_1, x_0 x_2, x_0 x_3, x_1^2, x_1 x_2, x_1 x_3, x_2^2, x_2 x_3, x_3^2)$. -/
noncomputable def monomialBasisX : Fin 10 → MvPolynomial (Fin 4) ℝ :=
  ![X 0 ^ 2, X 0 * X 1, X 0 * X 2, X 0 * X 3,
    X 1 ^ 2, X 1 * X 2, X 1 * X 3, X 2 ^ 2, X 2 * X 3, X 3 ^ 2]

private lemma monomialBasisX_eq_monomial (i : Fin 10) :
    monomialBasisX i = monomial (monomialExpX i) 1 := by
  have hs0 : Finsupp.single (0 : Fin 4) 1 = exp4 1 0 0 0 := by simp [exp4]
  have hs1 : Finsupp.single (1 : Fin 4) 1 = exp4 0 1 0 0 := by simp [exp4]
  have hs2 : Finsupp.single (2 : Fin 4) 1 = exp4 0 0 1 0 := by simp [exp4]
  have hs3 : Finsupp.single (3 : Fin 4) 1 = exp4 0 0 0 1 := by simp [exp4]
  fin_cases i <;>
    simp [monomialBasisX, monomialExpX, sq, MvPolynomial.X, hs0, hs1, hs2, hs3,
      monomial_mul_monomial, exp4_add]

private lemma monomialExpX_injective : Function.Injective monomialExpX := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | (exfalso; have := DFunLike.congr_fun h;
       have h0 := this 0; have h1 := this 1; have h2 := this 2; have h3 := this 3;
       simp [monomialExpX] at h0 h1 h2 h3)

private lemma monomialExpX_degree (i : Fin 10) : (monomialExpX i).degree = 2 := by
  fin_cases i <;> simp [monomialExpX, exp4, map_add]

/-- Linear map extracting the $10$ quadratic monomial coordinates of a polynomial in
$\mathbb{R}[x_0, x_1, x_2, x_3]$ with respect to `monomialBasisX`. -/
noncomputable def coordVecX : MvPolynomial (Fin 4) ℝ →ₗ[ℝ] (Fin 10 → ℝ) :=
  LinearMap.pi fun i ↦ MvPolynomial.lcoeff ℝ (monomialExpX i)

@[simp]
lemma coordVecX_apply (p : MvPolynomial (Fin 4) ℝ) (i : Fin 10) :
    coordVecX p i = p.coeff (monomialExpX i) := rfl

/-- Linear map reconstructing a homogeneous degree-$2$ polynomial from its coordinate vector
in the basis `monomialBasisX`. -/
noncomputable def polyOfCoordX : (Fin 10 → ℝ) →ₗ[ℝ] MvPolynomial (Fin 4) ℝ :=
  Fintype.linearCombination ℝ monomialBasisX

/-- Explicit sum expansion of `polyOfCoordX` in the basis `monomialBasisX`. -/
theorem polyOfCoordX_apply (v : Fin 10 → ℝ) :
    polyOfCoordX v = ∑ i : Fin 10, C (v i) * monomialBasisX i := by
  simp [polyOfCoordX, Fintype.linearCombination_apply, smul_eq_C_mul]

/-- Every polynomial reconstructed by `polyOfCoordX` is homogeneous of degree $2$. -/
theorem polyOfCoordX_isHomogeneous (v : Fin 10 → ℝ) : (polyOfCoordX v).IsHomogeneous 2 := by
  rw [polyOfCoordX_apply]
  exact IsHomogeneous.sum _ _ _ fun i _ ↦ by
    rw [monomialBasisX_eq_monomial, C_mul_monomial, mul_one]
    exact isHomogeneous_monomial _ (monomialExpX_degree i)

@[simp]
lemma coordVecX_polyOfCoordX (v : Fin 10 → ℝ) : coordVecX (polyOfCoordX v) = v := by
  ext j
  simp only [coordVecX_apply, polyOfCoordX_apply, coeff_sum, monomialBasisX_eq_monomial,
    C_mul_monomial, mul_one, coeff_monomial]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    have hne : monomialExpX i ≠ monomialExpX j := fun h ↦ hij (monomialExpX_injective h)
    simp [hne]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

private lemma exists_monomialExpX_of_degree_two {e : Fin 4 →₀ ℕ} (he : e.degree = 2) :
    ∃ i : Fin 10, monomialExpX i = e := by
  have hsum : e 0 + e 1 + e 2 + e 3 = 2 := by
    rw [Finsupp.degree_apply, Finset.sum_subset (Finset.subset_univ _), Fin.sum_univ_four] at he
    · omega
    · intro x _ hx; exact Finsupp.notMem_support_iff.mp hx
  rw [show e = exp4 (e 0) (e 1) (e 2) (e 3) by ext k; fin_cases k <;> simp [exp4]]
  have h0 : e 0 ≤ 2 := by omega
  have h1 : e 1 ≤ 2 := by omega
  have h2 : e 2 ≤ 2 := by omega
  have h3 : e 3 ≤ 2 := by omega
  interval_cases h0' : e 0 <;> interval_cases h1' : e 1 <;>
    interval_cases h2' : e 2 <;> interval_cases h3' : e 3 <;> try omega
  · exact ⟨9, rfl⟩
  · exact ⟨8, rfl⟩
  · exact ⟨7, rfl⟩
  · exact ⟨6, rfl⟩
  · exact ⟨5, rfl⟩
  · exact ⟨4, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨0, rfl⟩

/-- Every homogeneous degree-$2$ polynomial in $\mathbb{R}[x_0, x_1, x_2, x_3]$ is recovered
from its coordinate vector `coordVecX p`. -/
theorem polyOfCoordX_coordVecX {p : MvPolynomial (Fin 4) ℝ} (hp : p.IsHomogeneous 2) :
    polyOfCoordX (coordVecX p) = p := by
  ext e
  by_cases he : e.degree = 2
  · obtain ⟨j, rfl⟩ := exists_monomialExpX_of_degree_two he
    simpa [coordVecX_apply] using congr_fun (coordVecX_polyOfCoordX (coordVecX p)) j
  · rw [hp.coeff_eq_zero he]
    simp only [polyOfCoordX_apply, coeff_sum, monomialBasisX_eq_monomial, C_mul_monomial, mul_one,
      coeff_monomial]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne : monomialExpX i ≠ e := fun h ↦ he (h ▸ monomialExpX_degree i)
    simp [hne]

/-- The six kernel generators $u_1, \dots, u_6$ exactly as printed in `arXiv:2312.16801v1`
(including the $+2$ typographical offset in the first coordinates of $u_5$ and $u_6$). -/
noncomputable def uPrinted : Fin 6 → Fin 10 → ℝ :=
  ![![0, 0, 1, -alpha * beta, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, alpha + beta, 0, 0, 0, 0, 0, 0],
    ![-alpha + 2, 0, 0, 0, (alpha - 4) / (4 * alpha ^ 2 - 2), 0, 0, 0, 0, 1],
    ![-2 * alpha ^ 2 + 1, 0, 0, 0, 1 / 2, 0, 0, 0, 1, 0],
    ![alpha ^ 2 + 2 * alpha + 2 * beta + 2, 0, 0, 0,
      (alpha ^ 2 - 4 * alpha) / (4 * alpha ^ 2 - 2), 0, 1, 0, 0, 0],
    ![-alpha + 2, 0, 0, 0, (-alpha + 4) / (4 * alpha ^ 2 - 2), 1, 0, 0, 0, 0]]

/-- The six exact kernel generators $u_1, \dots, u_6$ of the quadratic form `matQX`
(correcting the $+2$ typographical offset in the first coordinates of $u_5$ and $u_6$). -/
noncomputable def uVec : Fin 6 → Fin 10 → ℝ :=
  ![![0, 0, 1, -alpha * beta, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, alpha + beta, 0, 0, 0, 0, 0, 0],
    ![-alpha + 2, 0, 0, 0, (alpha - 4) / (4 * alpha ^ 2 - 2), 0, 0, 0, 0, 1],
    ![-2 * alpha ^ 2 + 1, 0, 0, 0, 1 / 2, 0, 0, 0, 1, 0],
    ![alpha ^ 2 + 2 * alpha + 2 * beta, 0, 0, 0,
      (alpha ^ 2 - 4 * alpha) / (4 * alpha ^ 2 - 2), 0, 1, 0, 0, 0],
    ![-alpha, 0, 0, 0, (-alpha + 4) / (4 * alpha ^ 2 - 2), 1, 0, 0, 0, 0]]

private lemma four_alphaSq_sub_two_ne_zero : 4 * alpha ^ 2 - 2 ≠ 0 := by nlinarith [alpha_gt]

private lemma rat_inv_linear (p q : ℚ) (h : (p : ℝ) + (q : ℝ) * alpha ≠ 0) :
    ∃ a b c : ℚ,
      ((p : ℝ) + (q : ℝ) * alpha)⁻¹ = (a : ℝ) + (b : ℝ) * alpha + (c : ℝ) * alpha ^ 2 := by
  let N : ℚ := p ^ 3 + 2 * q ^ 3
  have hNne : (N : ℝ) ≠ 0 := by
    intro hN0
    have hNq : p ^ 3 + 2 * q ^ 3 = 0 := by exact_mod_cast hN0
    obtain ⟨D, u, v, _, hDpos, hu, hv, _⟩ := clear_rat_triple p q 0
    have hDne : (D : ℚ) ≠ 0 := by positivity
    have h0 : u ^ 3 + 2 * v ^ 3 = 0 := by
      exact_mod_cast (show (u : ℚ) ^ 3 + 2 * v ^ 3 = 0 by
        rw [hu, hv]; linear_combination (D : ℚ) ^ 3 * hNq)
    obtain ⟨hu0, hv0, _⟩ := int_norm_cube_two_zero u v 0 (by linarith)
    have hp0 : p = 0 := (mul_eq_zero.mp (by rw [← hu, hu0, Int.cast_zero])).resolve_left hDne
    have hq0 : q = 0 := (mul_eq_zero.mp (by rw [← hv, hv0, Int.cast_zero])).resolve_left hDne
    exact h (by simp [hp0, hq0])
  refine ⟨p ^ 2 / N, -(p * q) / N, q ^ 2 / N, ?_⟩
  have hprod : ((p : ℝ) + q * alpha) *
      (((p ^ 2 / N : ℚ) : ℝ) + ((-(p * q) / N : ℚ) : ℝ) * alpha +
        ((q ^ 2 / N : ℚ) : ℝ) * alpha ^ 2) = 1 := by
    push_cast; field_simp [hNne]; dsimp [N]; push_cast
    linear_combination (q : ℝ) ^ 3 * alpha_cube
  exact (eq_inv_of_mul_eq_one_right hprod).symm

private noncomputable def uFamily (k5 k6 : ℚ) : Fin 6 → Fin 10 → ℝ :=
  ![![0, 0, 1, -alpha * beta, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, alpha + beta, 0, 0, 0, 0, 0, 0],
    ![-alpha + 2, 0, 0, 0, (alpha - 4) / (4 * alpha ^ 2 - 2), 0, 0, 0, 0, 1],
    ![-2 * alpha ^ 2 + 1, 0, 0, 0, 1 / 2, 0, 0, 0, 1, 0],
    ![alpha ^ 2 + 2 * alpha + 2 * beta + (k5 : ℝ), 0, 0, 0,
      (alpha ^ 2 - 4 * alpha) / (4 * alpha ^ 2 - 2), 0, 1, 0, 0, 0],
    ![-alpha + (k6 : ℝ), 0, 0, 0, (-alpha + 4) / (4 * alpha ^ 2 - 2), 1, 0, 0, 0, 0]]

private lemma span_uFamily_inter_rat_eq_zero (k5 k6 : ℚ) (v : Fin 10 → ℚ)
    (hv : (fun i ↦ (v i : ℝ)) ∈ Submodule.span ℝ (Set.range (uFamily k5 k6))) : v = 0 := by
  rw [Submodule.mem_span_range_iff_exists_fun] at hv
  rcases hv with ⟨c, hc⟩
  have hcoord (j : Fin 10) : (∑ k : Fin 6, c k • uFamily k5 k6 k) j = (v j : ℝ) := congr_fun hc j
  have hc0 : c 0 = (v 2 : ℝ) := by simpa [uFamily, Fin.sum_univ_six] using hcoord 2
  have hc1 : c 1 = (v 1 : ℝ) := by simpa [uFamily, Fin.sum_univ_six] using hcoord 1
  have hc2 : c 2 = (v 9 : ℝ) := by simpa [uFamily, Fin.sum_univ_six] using hcoord 9
  have hc3 : c 3 = (v 8 : ℝ) := by simpa [uFamily, Fin.sum_univ_six] using hcoord 8
  have hc4 : c 4 = (v 6 : ℝ) := by simpa [uFamily, Fin.sum_univ_six] using hcoord 6
  have hc5 : c 5 = (v 5 : ℝ) := by simpa [uFamily, Fin.sum_univ_six] using hcoord 5
  have hv7 : v 7 = 0 := by
    have := hcoord 7; simp [uFamily, Fin.sum_univ_six] at this; exact_mod_cast this.symm
  have hv12 : v 1 = 0 ∧ v 2 = 0 := by
    have h3 : (v 2 : ℝ) * -(alpha * beta) + (v 1 : ℝ) * (alpha + beta) = (v 3 : ℝ) := by
      simpa [uFamily, Fin.sum_univ_six, hc0, hc1] using hcoord 3
    by_cases h12 : v 1 = 0 ∧ v 2 = 0
    · exact h12
    · exfalso
      have hden : ((v 1 : ℚ) : ℝ) + ((-v 2 : ℚ) : ℝ) * alpha ≠ 0 := by
        intro h0
        have := one_alpha_alphaSq_linIndep (v 1) (-v 2) 0 (by simpa using h0)
        exact h12 ⟨this.1, neg_eq_zero.mp this.2.1⟩
      obtain ⟨p, q, r, hinv⟩ := rat_inv_linear (v 1) (-v 2) hden
      have hden' : (v 1 : ℝ) - v 2 * alpha ≠ 0 := by simpa [sub_eq_add_neg] using hden
      have hβ1 : beta = ((v 3 : ℝ) - v 1 * alpha) * ((v 1 : ℝ) - v 2 * alpha)⁻¹ := by
        rw [eq_mul_inv_iff_mul_eq₀ hden']; linear_combination h3
      have hinv' : ((v 1 : ℝ) - v 2 * alpha)⁻¹ =
          (p : ℝ) + (q : ℝ) * alpha + (r : ℝ) * alpha ^ 2 := by simpa [sub_eq_add_neg] using hinv
      rw [hinv'] at hβ1
      refine beta_notMem_qAlpha (v 3 * p - 2 * v 1 * r) (v 3 * q - v 1 * p) (v 3 * r - v 1 * q) ?_
      rw [hβ1]; push_cast; linear_combination -(v 1 : ℝ) * r * alpha_cube
  have hv3 : v 3 = 0 := by
    have h3 : (0 : ℝ) = (v 3 : ℝ) := by
      simpa [uFamily, Fin.sum_univ_six, hc0, hc1, hv12.1, hv12.2] using hcoord 3
    exact_mod_cast h3.symm
  have h0 : (v 9 : ℝ) * (-alpha + 2) + (v 8 : ℝ) * (-2 * alpha ^ 2 + 1) +
      (v 6 : ℝ) * (alpha ^ 2 + 2 * alpha + 2 * beta + (k5 : ℝ)) +
      (v 5 : ℝ) * (-alpha + (k6 : ℝ)) = (v 0 : ℝ) := by
    simpa [uFamily, Fin.sum_univ_six, hc2, hc3, hc4, hc5] using hcoord 0
  have hv6 : v 6 = 0 := by
    by_contra hv6ne
    have h2v6R : (2 * (v 6 : ℝ)) ≠ 0 := by exact_mod_cast mul_ne_zero (by norm_num) hv6ne
    refine beta_notMem_qAlpha
      ((v 0 - 2 * v 9 - v 8 - k5 * v 6 - k6 * v 5) / (2 * v 6))
      ((v 9 - 2 * v 6 + v 5) / (2 * v 6)) ((2 * v 8 - v 6) / (2 * v 6)) ?_
    push_cast; field_simp [h2v6R]; linear_combination h0
  have h0' :
      ((2 * v 9 + v 8 + k6 * v 5 - v 0 : ℚ) : ℝ) + ((-v 9 - v 5 : ℚ) : ℝ) * alpha +
      ((-2 * v 8 : ℚ) : ℝ) * alpha ^ 2 = 0 := by
    rw [hv6] at h0; push_cast; linear_combination h0
  obtain ⟨_, hα1, hα2⟩ := one_alpha_alphaSq_linIndep _ _ _ h0'
  have hv8 : v 8 = 0 := by linarith
  have hv5 : v 5 = -v 9 := by linarith
  have h4 : (v 9 : ℝ) * ((alpha - 4) / (4 * alpha ^ 2 - 2)) +
      (-(v 9 : ℝ)) * ((-alpha + 4) / (4 * alpha ^ 2 - 2)) = (v 4 : ℝ) := by
    simpa [uFamily, Fin.sum_univ_six, hc2, hc3, hc4, hc5, hv6, hv8, hv5] using hcoord 4
  have hv9 : v 9 = 0 := by
    have hclear : (v 9 : ℝ) * (2 * alpha - 8) = (v 4 : ℝ) * (4 * alpha ^ 2 - 2) := by
      have hden : 4 * alpha ^ 2 - 2 ≠ 0 := four_alphaSq_sub_two_ne_zero
      have h4' : (v 9 : ℝ) * (2 * alpha - 8) / (4 * alpha ^ 2 - 2) = (v 4 : ℝ) := by
        linear_combination h4
      rw [div_eq_iff hden] at h4'
      exact h4'
    have h4' : ((2 * v 4 - 8 * v 9 : ℚ) : ℝ) + ((2 * v 9 : ℚ) : ℝ) * alpha +
        ((-4 * v 4 : ℚ) : ℝ) * alpha ^ 2 = 0 := by push_cast; linear_combination hclear
    obtain ⟨_, h9, _⟩ := one_alpha_alphaSq_linIndep _ _ _ h4'; linarith
  have hv5' : v 5 = 0 := by rw [hv5, hv9, neg_zero]
  have hv0 : v 0 = 0 := by
    have h0z : (0 : ℝ) = (v 0 : ℝ) := by simpa [hv6, hv8, hv9, hv5'] using h0
    exact_mod_cast h0z.symm
  have hv4 : v 4 = 0 := by
    have h4z : (0 : ℝ) = (v 4 : ℝ) := by simpa [hv9] using h4
    exact_mod_cast h4z.symm
  ext i; fin_cases i <;> simp [hv0, hv12.1, hv12.2, hv3, hv4, hv5', hv6, hv7, hv8, hv9]

/-- The real span of the printed generators `uPrinted` intersects $\mathbb{Q}^{10}$ trivially. -/
theorem span_uPrinted_inter_rat_eq_zero (v : Fin 10 → ℚ)
    (hv : (fun i ↦ (v i : ℝ)) ∈ Submodule.span ℝ (Set.range uPrinted)) : v = 0 :=
  span_uFamily_inter_rat_eq_zero 2 2 v (by simpa [uPrinted, uFamily] using hv)

/-- The real span of the exact kernel generators `uVec` intersects $\mathbb{Q}^{10}$ trivially. -/
theorem span_uVec_inter_rat_eq_zero (v : Fin 10 → ℚ)
    (hv : (fun i ↦ (v i : ℝ)) ∈ Submodule.span ℝ (Set.range uVec)) : v = 0 :=
  span_uFamily_inter_rat_eq_zero 0 0 v (by simpa [uVec, uFamily] using hv)

private lemma p1Poly_eq_polyOfCoordX :
    p1Poly = polyOfCoordX ![-4 * alpha ^ 2 + 4 * alpha - 2, 0, 0, 0, 1, -2, 0, 0, 2, -2] := by
  simp only [polyOfCoordX_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, monomialBasisX,
    Matrix.cons_val_zero, Matrix.cons_val_succ, p1Poly, map_zero, map_one, map_neg, map_ofNat]
  ring

private lemma p2Poly_eq_polyOfCoordX :
    p2Poly = polyOfCoordX ![-4 * alpha ^ 2 - 4 * alpha + 6, 0, 0, 0, 1, 2, 0, 0, 2, 2] := by
  simp only [polyOfCoordX_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, monomialBasisX,
    Matrix.cons_val_zero, Matrix.cons_val_succ, p2Poly, map_zero, map_one, map_ofNat]
  ring

private lemma p3Poly_eq_polyOfCoordX :
    p3Poly = polyOfCoordX ![0, 4 * alpha, 4, 4 * alpha ^ 2, 0, 0, 0, 0, 0, 0] := by
  simp only [polyOfCoordX_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, monomialBasisX,
    Matrix.cons_val_zero, Matrix.cons_val_succ, p3Poly, map_zero, map_ofNat]
  ring

/-- Witness to the typographical offset in `uPrinted`: the coordinate vector of `p1Poly` does not
lie in the span of `uPrinted`. -/
theorem p1Vec_notMem_span_uPrinted :
    coordVecX p1Poly ∉ Submodule.span ℝ (Set.range uPrinted) := by
  rw [p1Poly_eq_polyOfCoordX, coordVecX_polyOfCoordX, Submodule.mem_span_range_iff_exists_fun]
  rintro ⟨c, hc⟩
  have h5 : c 5 = -2 := by simpa [uPrinted, Fin.sum_univ_six] using congr_fun hc 5
  have h6 : c 4 = 0 := by simpa [uPrinted, Fin.sum_univ_six] using congr_fun hc 6
  have h8 : c 3 = 2 := by simpa [uPrinted, Fin.sum_univ_six] using congr_fun hc 8
  have h9 : c 2 = -2 := by simpa [uPrinted, Fin.sum_univ_six] using congr_fun hc 9
  have h0 := congr_fun hc 0
  simp [uPrinted, Fin.sum_univ_six, h5, h6, h8, h9] at h0
  linarith

/-- The coordinate vector of `p1Poly` lies in the span of the exact kernel generators `uVec`. -/
theorem p1Vec_mem_span_uVec : coordVecX p1Poly ∈ Submodule.span ℝ (Set.range uVec) := by
  rw [p1Poly_eq_polyOfCoordX, coordVecX_polyOfCoordX, Submodule.mem_span_range_iff_exists_fun]
  refine ⟨![0, 0, -2, 2, 0, -2], ?_⟩
  ext i; fin_cases i <;> simp [uVec, Fin.sum_univ_six] <;> ring

/-- The coordinate vector of `p2Poly` lies in the span of the exact kernel generators `uVec`. -/
theorem p2Vec_mem_span_uVec : coordVecX p2Poly ∈ Submodule.span ℝ (Set.range uVec) := by
  rw [p2Poly_eq_polyOfCoordX, coordVecX_polyOfCoordX, Submodule.mem_span_range_iff_exists_fun]
  refine ⟨![0, 0, 2, 2, 0, 2], ?_⟩
  ext i; fin_cases i <;> simp [uVec, Fin.sum_univ_six] <;> ring

/-- The coordinate vector of `p3Poly` lies in the span of the exact kernel generators `uVec`. -/
theorem p3Vec_mem_span_uVec : coordVecX p3Poly ∈ Submodule.span ℝ (Set.range uVec) := by
  rw [p3Poly_eq_polyOfCoordX, coordVecX_polyOfCoordX, Submodule.mem_span_range_iff_exists_fun]
  refine ⟨![4, 4 * alpha, 0, 0, 0, 0], ?_⟩
  ext i
  fin_cases i <;> first
    | (simp [uVec, Fin.sum_univ_six]; done)
    | (simp [uVec, Fin.sum_univ_six]; ring)

/-- Every kernel generator in `uVec` has zero coefficient on the $x_2^2$ basis monomial. -/
theorem uVec_x2_sq_eq_zero (k : Fin 6) : uVec k 7 = 0 := by
  fin_cases k <;> simp [uVec]

/-! ### Exact dual linear functional `ellX`, matrices `matQX` and `matAX` -/

/-- Exact integer coordinates of the dual functional `ellX` in the basis
$(1, \alpha, \alpha^2, \beta, \alpha \beta, \alpha^2 \beta)$ for each monomial exponent
$(a, b, c, d)$. -/
def ellXCoeffTuple : ℕ → ℕ → ℕ → ℕ → ℤ × ℤ × ℤ × ℤ × ℤ × ℤ
  | 0, 0, 0, 4 => (-8, -16, 30, 16, 0, -16)
  | 0, 0, 1, 3 => (32, -30, 0, 0, 24, -8)
  | 0, 0, 2, 2 => (30, 16, -24, -32, 8, 0)
  | 0, 0, 3, 1 => (-32, 32, -15, -8, 0, 32)
  | 0, 0, 4, 0 => (120, 0, 0, 0, 0, 0)
  | 0, 1, 0, 3 => (28, -24, 0, -24, 0, 0)
  | 0, 1, 1, 2 => (16, -8, -14, 0, 0, 8)
  | 0, 1, 2, 1 => (16, 14, -16, 0, -16, 0)
  | 0, 1, 3, 0 => (-14, 0, 0, 0, 24, 0)
  | 0, 2, 0, 2 => (8, 44, -16, 0, -16, 8)
  | 0, 2, 1, 1 => (-44, 32, 0, 32, -8, 0)
  | 0, 2, 2, 0 => (0, -16, 22, -16, 0, 0)
  | 0, 3, 0, 1 => (-64, -8, 36, 8, 0, -32)
  | 0, 3, 1, 0 => (16, -36, 0, 0, 0, 8)
  | 0, 4, 0, 0 => (80, 0, 0, 0, 0, 0)
  | 2, 0, 0, 2 => (-4, 8, 0, 0, 0, 4)
  | 2, 0, 1, 1 => (-8, 0, 8, 0, -4, 0)
  | 2, 0, 2, 0 => (0, -8, 4, 16, 0, 0)
  | 2, 1, 0, 1 => (0, -4, -4, -4, 0, 0)
  | 2, 1, 1, 0 => (-8, 4, 0, 0, 0, -4)
  | 2, 2, 0, 0 => (4, 0, 8, 0, 8, 0)
  | 4, 0, 0, 0 => (6, 0, 0, 0, 0, 0)
  | _, _, _, _ => (0, 0, 0, 0, 0, 0)

/-- Monomial value of the dual functional `ellX` on the monomial with exponent vector `e`. -/
noncomputable def ellXCoeff (e : Fin 4 →₀ ℕ) : ℝ :=
  let t := ellXCoeffTuple (e 0) (e 1) (e 2) (e 3)
  (t.1 : ℝ) + t.2.1 * alpha + t.2.2.1 * alpha ^ 2 +
    t.2.2.2.1 * beta + t.2.2.2.2.1 * alpha * beta + t.2.2.2.2.2 * alpha ^ 2 * beta

/-- Exact dual linear functional $\ell_{\mathbf{x}} : \mathbb{R}[x_0, x_1, x_2, x_3] \to \mathbb{R}$
vanishing on `fPoly` and nonnegative on squares of homogeneous quadrics. -/
noncomputable def ellX : MvPolynomial (Fin 4) ℝ →ₗ[ℝ] ℝ :=
  (MvPolynomial.basisMonomials (Fin 4) ℝ).constr ℝ ellXCoeff

@[simp]
lemma ellX_monomial (e : Fin 4 →₀ ℕ) (r : ℝ) :
    ellX (monomial e r) = r * ellXCoeff e := by
  have h1 : monomial e r = r • MvPolynomial.basisMonomials (Fin 4) ℝ e := by
    simp [MvPolynomial.coe_basisMonomials, smul_monomial]
  rw [h1, map_smul, ellX, Module.Basis.constr_basis, smul_eq_mul]

/-- The $10 \times 10$ symmetric Gram matrix $\mathsf{Q}_{\mathbf{x}}$ of the quadratic form
$p \mapsto \ell_{\mathbf{x}}(p^2)$ in the monomial basis `monomialBasisX`. -/
noncomputable def matQX : Matrix (Fin 10) (Fin 10) ℝ :=
  Matrix.of fun i j ↦ ellX (monomialBasisX i * monomialBasisX j)

@[simp]
lemma matQX_apply (i j : Fin 10) :
    matQX i j = ellX (monomialBasisX i * monomialBasisX j) := rfl

/-- The $4 \times 4$ symmetric block matrix $A_{\mathbf{x}}$ with entries
$(A_{\mathbf{x}})_{i,k} = \ell_{\mathbf{x}}(x_i x_k x_2^2)$. -/
noncomputable def matAX : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i k ↦ ellX (X i * X k * X 2 ^ 2)

@[simp]
lemma matAX_apply (i k : Fin 4) : matAX i k = ellX (X i * X k * X 2 ^ 2) := rfl

/-- Evaluation of `ellX` on the product of two quadratic polynomials via `matQX`. -/
theorem ellX_polyOfCoordX_mul (v w : Fin 10 → ℝ) :
    ellX (polyOfCoordX v * polyOfCoordX w) = v ⬝ᵥ (matQX *ᵥ w) := by
  simp only [polyOfCoordX_apply, dotProduct, mulVec, matQX_apply]
  rw [Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hmul : (C (v i) * monomialBasisX i) * (C (w j) * monomialBasisX j) =
      (v i * w j) • (monomialBasisX i * monomialBasisX j) := by simp [smul_eq_C_mul]; ring
  rw [hmul, map_smul, smul_eq_mul]; ring

/-- On any homogeneous degree-$2$ polynomial `p`, `ellX (p ^ 2)` equals the quadratic form
of `matQX` evaluated at `coordVecX p`. -/
theorem ellX_sq_eq_dotProduct_matQX {p : MvPolynomial (Fin 4) ℝ} (hp : p.IsHomogeneous 2) :
    ellX (p ^ 2) = coordVecX p ⬝ᵥ (matQX *ᵥ coordVecX p) := by
  rw [sq, ← ellX_polyOfCoordX_mul, polyOfCoordX_coordVecX hp]

/-! ### Private exact arithmetic in $\mathbb{Z}[\alpha, \beta]$ -/

private structure ZAB where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ
  c4 : ℤ
  c5 : ℤ
  deriving DecidableEq

private def ZAB.zero : ZAB := ⟨0, 0, 0, 0, 0, 0⟩
private def ZAB.add (x y : ZAB) : ZAB :=
  ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3, x.c4 + y.c4, x.c5 + y.c5⟩
private def ZAB.sub (x y : ZAB) : ZAB :=
  ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2, x.c3 - y.c3, x.c4 - y.c4, x.c5 - y.c5⟩

private def ZAB.mul (x y : ZAB) : ZAB :=
  let r00_0 := x.c0 * y.c0 + 2 * (x.c1 * y.c2 + x.c2 * y.c1)
  let r00_1 := x.c0 * y.c1 + x.c1 * y.c0 + 2 * (x.c2 * y.c2)
  let r00_2 := x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0
  let r01_0 := x.c0 * y.c3 + 2 * (x.c1 * y.c5 + x.c2 * y.c4)
  let r01_1 := x.c0 * y.c4 + x.c1 * y.c3 + 2 * (x.c2 * y.c5)
  let r01_2 := x.c0 * y.c5 + x.c1 * y.c4 + x.c2 * y.c3
  let r10_0 := x.c3 * y.c0 + 2 * (x.c4 * y.c2 + x.c5 * y.c1)
  let r10_1 := x.c3 * y.c1 + x.c4 * y.c0 + 2 * (x.c5 * y.c2)
  let r10_2 := x.c3 * y.c2 + x.c4 * y.c1 + x.c5 * y.c0
  let r11_0 := x.c3 * y.c3 + 2 * (x.c4 * y.c5 + x.c5 * y.c4)
  let r11_1 := x.c3 * y.c4 + x.c4 * y.c3 + 2 * (x.c5 * y.c5)
  let r11_2 := x.c3 * y.c5 + x.c4 * y.c4 + x.c5 * y.c3
  ⟨r00_0 + 2 * r11_1 - r11_0, r00_1 + 2 * r11_2 - r11_1, r00_2 + r11_0 - r11_2,
   r01_0 + r10_0 - 2 * r11_1, r01_1 + r10_1 - 2 * r11_2, r01_2 + r10_2 - r11_0⟩

private def ZAB.det3 (a b d c e f : ZAB) : ZAB :=
  ((a.mul ((c.mul f).sub (e.mul e))).sub (b.mul ((b.mul f).sub (d.mul e)))).add
    (d.mul ((b.mul e).sub (c.mul d)))

private noncomputable def ZAB.eval (x : ZAB) : ℝ :=
  (x.c0 : ℝ) + x.c1 * alpha + x.c2 * alpha ^ 2 +
    x.c3 * beta + x.c4 * alpha * beta + x.c5 * alpha ^ 2 * beta

private lemma ZAB.eval_zero : ZAB.zero.eval = 0 := by simp [ZAB.zero, ZAB.eval]
private lemma ZAB.eval_add (x y : ZAB) : (x.add y).eval = x.eval + y.eval := by
  simp only [ZAB.add, ZAB.eval, Int.cast_add]; ring
private lemma ZAB.eval_sub (x y : ZAB) : (x.sub y).eval = x.eval - y.eval := by
  simp only [ZAB.sub, ZAB.eval, Int.cast_sub]; ring

private lemma ZAB.eval_mul (x y : ZAB) : (x.mul y).eval = x.eval * y.eval := by
  have hqa (p0 p1 p2 q0 q1 q2 : ℝ) :
      (p0 + p1 * alpha + p2 * alpha ^ 2) * (q0 + q1 * alpha + q2 * alpha ^ 2) =
        (p0 * q0 + 2 * (p1 * q2 + p2 * q1)) + (p0 * q1 + p1 * q0 + 2 * (p2 * q2)) * alpha +
        (p0 * q2 + p1 * q1 + p2 * q0) * alpha ^ 2 := by
    linear_combination (p1 * q2 + p2 * q1 + p2 * q2 * alpha) * alpha_cube
  have ha2 (r0 r1 r2 : ℝ) :
      (r0 + r1 * alpha + r2 * alpha ^ 2) * alpha ^ 2 =
        2 * r1 + 2 * r2 * alpha + r0 * alpha ^ 2 := by
    linear_combination (r1 + r2 * alpha) * alpha_cube
  have hβ : beta ^ 2 = (alpha ^ 2 - 1) - alpha ^ 2 * beta := by linear_combination beta_sq
  have hx : x.eval = (x.c0 + x.c1 * alpha + x.c2 * alpha ^ 2) +
      (x.c3 + x.c4 * alpha + x.c5 * alpha ^ 2) * beta := by unfold ZAB.eval; ring
  have hy : y.eval = (y.c0 + y.c1 * alpha + y.c2 * alpha ^ 2) +
      (y.c3 + y.c4 * alpha + y.c5 * alpha ^ 2) * beta := by unfold ZAB.eval; ring
  rw [hx, hy]
  have h00 := hqa x.c0 x.c1 x.c2 y.c0 y.c1 y.c2
  have h01 := hqa x.c0 x.c1 x.c2 y.c3 y.c4 y.c5
  have h10 := hqa x.c3 x.c4 x.c5 y.c0 y.c1 y.c2
  have h11 := hqa x.c3 x.c4 x.c5 y.c3 y.c4 y.c5
  have h11a2 := ha2 (x.c3 * y.c3 + 2 * (x.c4 * y.c5 + x.c5 * y.c4))
    (x.c3 * y.c4 + x.c4 * y.c3 + 2 * (x.c5 * y.c5))
    (x.c3 * y.c5 + x.c4 * y.c4 + x.c5 * y.c3)
  simp only [ZAB.mul, ZAB.eval, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
  linear_combination
    -h00 - (h01 + h10) * beta - h11 * ((alpha ^ 2 - 1) - alpha ^ 2 * beta) -
    h11a2 * (1 - beta) -
    ((x.c3 + x.c4 * alpha + x.c5 * alpha ^ 2) * (y.c3 + y.c4 * alpha + y.c5 * alpha ^ 2)) * hβ

private lemma ZAB.eval_det3 (a b d c e f : ZAB) :
    (ZAB.det3 a b d c e f).eval =
      a.eval * (c.eval * f.eval - e.eval ^ 2) - b.eval * (b.eval * f.eval - d.eval * e.eval) +
      d.eval * (b.eval * e.eval - c.eval * d.eval) := by
  simp only [ZAB.det3, ZAB.eval_add, ZAB.eval_sub, ZAB.eval_mul, sq]

private def ellXWeightZ (a b c d : ℕ) : ZAB :=
  let t := ellXCoeffTuple a b c d
  ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2⟩

private lemma ellXCoeff_eq_zab (e : Fin 4 →₀ ℕ) :
    ellXCoeff e = (ellXWeightZ (e 0) (e 1) (e 2) (e 3)).eval := rfl

private def monExpTuple : Fin 10 → ℕ × ℕ × ℕ × ℕ :=
  ![(2, 0, 0, 0), (1, 1, 0, 0), (1, 0, 1, 0), (1, 0, 0, 1),
    (0, 2, 0, 0), (0, 1, 1, 0), (0, 1, 0, 1), (0, 0, 2, 0), (0, 0, 1, 1), (0, 0, 0, 2)]

private def matQXZ (i j : Fin 10) : ZAB :=
  let ti := monExpTuple i; let tj := monExpTuple j
  ellXWeightZ (ti.1 + tj.1) (ti.2.1 + tj.2.1) (ti.2.2.1 + tj.2.2.1) (ti.2.2.2 + tj.2.2.2)

private lemma matQX_eq_zab (i j : Fin 10) : matQX i j = (matQXZ i j).eval := by
  have htu (m : Fin 10) : monomialExpX m =
      exp4 (monExpTuple m).1 (monExpTuple m).2.1 (monExpTuple m).2.2.1 (monExpTuple m).2.2.2 := by
    fin_cases m <;> rfl
  rw [matQX_apply, monomialBasisX_eq_monomial, monomialBasisX_eq_monomial,
    monomial_mul_monomial, mul_one, ellX_monomial, one_mul, htu i, htu j, exp4_add,
    ellXCoeff_eq_zab]
  simp [matQXZ]

private def axTuple : Fin 4 → ℕ × ℕ × ℕ × ℕ :=
  ![(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)]

private def matAXZ (i k : Fin 4) : ZAB :=
  let ti := axTuple i; let tk := axTuple k
  ellXWeightZ (ti.1 + tk.1) (ti.2.1 + tk.2.1) (ti.2.2.1 + tk.2.2.1 + 2) (ti.2.2.2 + tk.2.2.2)

private lemma matAX_eq_zab (i k : Fin 4) : matAX i k = (matAXZ i k).eval := by
  have hx (m : Fin 4) : (X m : MvPolynomial (Fin 4) ℝ) =
      monomial (exp4 (axTuple m).1 (axTuple m).2.1 (axTuple m).2.2.1 (axTuple m).2.2.2) 1 := by
    fin_cases m <;> simp [MvPolynomial.X, axTuple, exp4]
  have hx2 : (X (2 : Fin 4) ^ 2 : MvPolynomial (Fin 4) ℝ) = monomial (exp4 0 0 2 0) 1 := by
    simpa [monomialBasisX, monomialExpX] using monomialBasisX_eq_monomial 7
  rw [matAX_apply, hx i, hx k, hx2, monomial_mul_monomial, monomial_mul_monomial, mul_one, mul_one,
    ellX_monomial, one_mul, exp4_add, exp4_add, ellXCoeff_eq_zab]
  simp [matAXZ]

private noncomputable def uScale : Fin 6 → ℝ :=
  ![1, 1, 4 * alpha ^ 2 - 2, 2, 4 * alpha ^ 2 - 2, 4 * alpha ^ 2 - 2]

private lemma uScale_ne_zero (k : Fin 6) : uScale k ≠ 0 := by
  fin_cases k <;> simp [uScale, four_alphaSq_sub_two_ne_zero]

private def uVecScaledZ : Fin 6 → Fin 10 → ZAB :=
  ![![ZAB.zero, ZAB.zero, ⟨1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, -1, 0⟩,
      ZAB.zero, ZAB.zero, ZAB.zero, ZAB.zero, ZAB.zero, ZAB.zero],
    ![ZAB.zero, ⟨1, 0, 0, 0, 0, 0⟩, ZAB.zero, ⟨0, 1, 0, 1, 0, 0⟩,
      ZAB.zero, ZAB.zero, ZAB.zero, ZAB.zero, ZAB.zero, ZAB.zero],
    ![⟨-12, 2, 8, 0, 0, 0⟩, ZAB.zero, ZAB.zero, ZAB.zero, ⟨-4, 1, 0, 0, 0, 0⟩,
      ZAB.zero, ZAB.zero, ZAB.zero, ZAB.zero, ⟨-2, 0, 4, 0, 0, 0⟩],
    ![⟨2, 0, -4, 0, 0, 0⟩, ZAB.zero, ZAB.zero, ZAB.zero, ⟨1, 0, 0, 0, 0, 0⟩,
      ZAB.zero, ZAB.zero, ZAB.zero, ⟨2, 0, 0, 0, 0, 0⟩, ZAB.zero],
    ![⟨16, 4, -2, -4, 0, 8⟩, ZAB.zero, ZAB.zero, ZAB.zero, ⟨0, -4, 1, 0, 0, 0⟩,
      ZAB.zero, ⟨-2, 0, 4, 0, 0, 0⟩, ZAB.zero, ZAB.zero, ZAB.zero],
    ![⟨-8, 2, 0, 0, 0, 0⟩, ZAB.zero, ZAB.zero, ZAB.zero, ⟨4, -1, 0, 0, 0, 0⟩,
      ⟨-2, 0, 4, 0, 0, 0⟩, ZAB.zero, ZAB.zero, ZAB.zero, ZAB.zero]]

private lemma uScale_mul_uVec (k : Fin 6) (j : Fin 10) :
    uScale k * uVec k j = (uVecScaledZ k j).eval := by
  have hd := four_alphaSq_sub_two_ne_zero
  have hdiv : ∀ x : ℝ, (4 * alpha ^ 2 - 2) * (x / (4 * alpha ^ 2 - 2)) = x :=
    fun x ↦ mul_div_cancel₀ x hd
  fin_cases k <;> fin_cases j <;>
    first
    | (simp [uScale, uVec, uVecScaledZ, ZAB.eval, ZAB.zero, hdiv]; done)
    | (simp [uScale, uVec, uVecScaledZ, ZAB.eval, ZAB.zero, hdiv]; ring1)
    | (simp [uScale, uVec, uVecScaledZ, ZAB.eval, ZAB.zero];
       linear_combination -4 * alpha_cube)
    | (simp [uScale, uVec, uVecScaledZ, ZAB.eval, ZAB.zero];
       linear_combination (4 * alpha + 8) * alpha_cube)

private def zSum10 (f : Fin 10 → ZAB) : ZAB :=
  (f 0).add ((f 1).add ((f 2).add ((f 3).add ((f 4).add
    ((f 5).add ((f 6).add ((f 7).add ((f 8).add (f 9)))))))))

private lemma sum_fin10 (f : Fin 10 → ℝ) :
    ∑ i : Fin 10, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + f 9)))))))) = _
  ring

private lemma zSum10_eval (f : Fin 10 → ZAB) : (zSum10 f).eval = ∑ i : Fin 10, (f i).eval := by
  rw [sum_fin10]; simp only [zSum10, ZAB.eval_add]; ring

private lemma matQXZ_mulVec_uVecScaledZ_eq_zero :
    ∀ k : Fin 6, ∀ j : Fin 10,
      zSum10 (fun i ↦ (matQXZ j i).mul (uVecScaledZ k i)) = ZAB.zero := by decide

private lemma matQX_mulVec_uVec (k : Fin 6) : matQX *ᵥ uVec k = 0 := by
  ext j
  have h0 : (zSum10 (fun i ↦ (matQXZ j i).mul (uVecScaledZ k i))).eval = 0 := by
    rw [matQXZ_mulVec_uVecScaledZ_eq_zero k j, ZAB.eval_zero]
  rw [zSum10_eval] at h0
  have hmul : uScale k * (matQX *ᵥ uVec k) j = 0 := by
    rw [mulVec, dotProduct, Finset.mul_sum]
    convert h0 using 2 with i
    rw [ZAB.eval_mul, ← matQX_eq_zab, ← uScale_mul_uVec]; ring
  exact (mul_eq_zero.mp hmul).resolve_left (uScale_ne_zero k)

private lemma matQX_mulVec_eq_zero_of_mem_span {v : Fin 10 → ℝ}
    (hv : v ∈ Submodule.span ℝ (Set.range uVec)) : matQX *ᵥ v = 0 := by
  rw [Submodule.mem_span_range_iff_exists_fun] at hv
  obtain ⟨c, rfl⟩ := hv
  rw [mulVec_sum]; simp [mulVec_smul, matQX_mulVec_uVec]

/-- Each kernel generator polynomial $u_k$ is orthogonal to every quadratic monomial under
$\ell_{\mathbf{x}}$. -/
theorem ellX_uPoly_mul_eq_zero (k : Fin 6) (j : Fin 10) :
    ellX (polyOfCoordX (uVec k) * monomialBasisX j) = 0 := by
  have hbas : monomialBasisX j = polyOfCoordX (Pi.single j 1) := by
    simp [polyOfCoordX_apply, Pi.single_apply]
  rw [hbas, mul_comm, ellX_polyOfCoordX_mul, matQX_mulVec_uVec, dotProduct_zero]

/-- The dual functional $\ell_{\mathbf{x}}$ vanishes on `fPoly`. -/
theorem ellX_fPoly_eq_zero : ellX (fPoly.map (algebraMap ℚ ℝ)) = 0 := by
  have hsq {p : MvPolynomial (Fin 4) ℝ} (hp : p.IsHomogeneous 2)
      (hm : coordVecX p ∈ Submodule.span ℝ (Set.range uVec)) : ellX (p ^ 2) = 0 := by
    rw [ellX_sq_eq_dotProduct_matQX hp, matQX_mulVec_eq_zero_of_mem_span hm, dotProduct_zero]
  rw [fPoly_map_real_eq_sum_sq, map_add, map_add,
    hsq (p1Poly_eq_polyOfCoordX ▸ polyOfCoordX_isHomogeneous _) p1Vec_mem_span_uVec,
    hsq (p2Poly_eq_polyOfCoordX ▸ polyOfCoordX_isHomogeneous _) p2Vec_mem_span_uVec,
    hsq (p3Poly_eq_polyOfCoordX ▸ polyOfCoordX_isHomogeneous _) p3Vec_mem_span_uVec]
  ring

/-- The dual functional $\ell_{\mathbf{x}}$ evaluates to $120$ on $x_2^4$. -/
theorem ellX_x2_pow4 : ellX ((X (2 : Fin 4) : MvPolynomial (Fin 4) ℝ) ^ 4) = 120 := by
  have hx : (X (2 : Fin 4) : MvPolynomial (Fin 4) ℝ) ^ 4 = monomial (exp4 0 0 4 0) 1 := by
    rw [X_pow_eq_monomial]; congr 1; simp [exp4]
  rw [hx, ellX_monomial, one_mul]; simp [ellXCoeff, ellXCoeffTuple]

/-! ### Positive semidefiniteness of `matQX` and positive definiteness of `matAX` -/

private lemma quadForm3_pos_and_zero_iff (a b d c e f : ℝ)
    (ha : 0 < a) (hd2 : 0 < a * c - b ^ 2)
    (hd3 : 0 < a * (c * f - e ^ 2) - b * (b * f - d * e) + d * (b * e - c * d))
    (x y z : ℝ) :
    0 ≤ a * x ^ 2 + 2 * b * x * y + 2 * d * x * z + c * y ^ 2 + 2 * e * y * z + f * z ^ 2 ∧
    (a * x ^ 2 + 2 * b * x * y + 2 * d * x * z + c * y ^ 2 + 2 * e * y * z + f * z ^ 2 = 0 ↔
      x = 0 ∧ y = 0 ∧ z = 0) := by
  set D2 := a * c - b ^ 2
  set D3 := a * (c * f - e ^ 2) - b * (b * f - d * e) + d * (b * e - c * d)
  set Q := a * x ^ 2 + 2 * b * x * y + 2 * d * x * z + c * y ^ 2 + 2 * e * y * z + f * z ^ 2
  have hid : a * D2 * Q =
      D2 * (a * x + b * y + d * z) ^ 2 + (D2 * y + (a * e - b * d) * z) ^ 2 + a * D3 * z ^ 2 := by
    dsimp [D2, D3, Q]; ring
  have h1 : 0 ≤ D2 * (a * x + b * y + d * z) ^ 2 := by positivity
  have h2 : 0 ≤ (D2 * y + (a * e - b * d) * z) ^ 2 := by positivity
  have h3 : 0 ≤ a * D3 * z ^ 2 := by positivity
  refine ⟨by nlinarith [mul_pos ha hd2],
    ⟨fun hQ ↦ ?_, fun ⟨hx, hy, hz⟩ ↦ by subst hx hy hz; dsimp [Q]; ring⟩⟩
  have hsum : D2 * (a * x + b * y + d * z) ^ 2 +
      (D2 * y + (a * e - b * d) * z) ^ 2 + a * D3 * z ^ 2 = 0 := by rw [← hid, hQ, mul_zero]
  have ht1 : D2 * (a * x + b * y + d * z) ^ 2 = 0 := by linarith
  have ht2 : (D2 * y + (a * e - b * d) * z) ^ 2 = 0 := by linarith
  have ht3 : a * D3 * z ^ 2 = 0 := by linarith
  have hz : z = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp ht3).resolve_left (mul_pos ha hd3).ne')
  have hy : y = 0 := by
    have : D2 * y + (a * e - b * d) * z = 0 := sq_eq_zero_iff.mp ht2
    rw [hz, mul_zero, add_zero] at this
    exact (mul_eq_zero.mp this).resolve_left hd2.ne'
  have hx : x = 0 := by
    have hlin : a * x + b * y + d * z = 0 :=
      sq_eq_zero_iff.mp ((mul_eq_zero.mp ht1).resolve_left hd2.ne')
    rw [hy, hz, mul_zero, mul_zero, add_zero, add_zero] at hlin
    exact (mul_eq_zero.mp hlin).resolve_left ha.ne'
  exact ⟨hx, hy, hz⟩

private lemma int_mul_le_of_bounds (c : ℤ) {x lo hi : ℝ} (hlo : lo < x) (hhi : x < hi) :
    (if 0 ≤ c then (c : ℝ) * lo else (c : ℝ) * hi) ≤ (c : ℝ) * x := by
  split_ifs with h
  · exact mul_le_mul_of_nonneg_left hlo.le (by exact_mod_cast h)
  · exact mul_le_mul_of_nonpos_left hhi.le (by exact_mod_cast le_of_not_ge h)

private lemma zab_interval_pos (z : ZAB)
    (h : 0 < (z.c0 : ℝ) +
      (if 0 ≤ z.c1 then (z.c1 : ℝ) * (12599 / 10000) else (z.c1 : ℝ) * (12600 / 10000)) +
      (if 0 ≤ z.c2 then (z.c2 : ℝ) * (12599 / 10000) ^ 2
        else (z.c2 : ℝ) * (12600 / 10000) ^ 2) +
      (if 0 ≤ z.c3 then (z.c3 : ℝ) * (3096 / 10000) else (z.c3 : ℝ) * (3097 / 10000)) +
      (if 0 ≤ z.c4 then (z.c4 : ℝ) * ((12599 / 10000) * (3096 / 10000))
        else (z.c4 : ℝ) * ((12600 / 10000) * (3097 / 10000))) +
      (if 0 ≤ z.c5 then (z.c5 : ℝ) * ((12599 / 10000) ^ 2 * (3096 / 10000))
        else (z.c5 : ℝ) * ((12600 / 10000) ^ 2 * (3097 / 10000)))) : 0 < z.eval := by
  have haL := alpha_gt; have haU := alpha_lt; have hbL := beta_gt; have hbU := beta_lt
  have b1 := int_mul_le_of_bounds z.c1 haL haU
  have b2 := int_mul_le_of_bounds z.c2 (by nlinarith : ((12599 : ℝ) / 10000) ^ 2 < alpha ^ 2)
    (by nlinarith : alpha ^ 2 < ((12600 : ℝ) / 10000) ^ 2)
  have b3 := int_mul_le_of_bounds z.c3 hbL hbU
  have b4 := int_mul_le_of_bounds z.c4
    (by nlinarith : (12599 / 10000 : ℝ) * (3096 / 10000) < alpha * beta)
    (by nlinarith : alpha * beta < (12600 / 10000 : ℝ) * (3097 / 10000))
  have b5 := int_mul_le_of_bounds z.c5
    (by nlinarith : (12599 / 10000 : ℝ) ^ 2 * (3096 / 10000) < alpha ^ 2 * beta)
    (by nlinarith : alpha ^ 2 * beta < (12600 / 10000 : ℝ) ^ 2 * (3097 / 10000))
  unfold ZAB.eval; linarith

private lemma matQX_33_pos : 0 < matQX 3 3 := by
  rw [matQX_eq_zab]
  exact zab_interval_pos (matQXZ 3 3)
    (by norm_num [matQXZ, monExpTuple, ellXWeightZ, ellXCoeffTuple])

private lemma matQX_00_pos : 0 < matQX 0 0 := by
  rw [matQX_eq_zab]
  exact zab_interval_pos (matQXZ 0 0)
    (by norm_num [matQXZ, monExpTuple, ellXWeightZ, ellXCoeffTuple])

private lemma matQX_sub3_d2_pos : 0 < matQX 0 0 * matQX 4 4 - matQX 0 4 ^ 2 := by
  let dz : ZAB := ((matQXZ 0 0).mul (matQXZ 4 4)).sub ((matQXZ 0 4).mul (matQXZ 0 4))
  have heq : matQX 0 0 * matQX 4 4 - matQX 0 4 ^ 2 = dz.eval := by
    simp only [dz, ZAB.eval_sub, ZAB.eval_mul, ← matQX_eq_zab, sq]
  have hval : dz = ⟨464, -256, 0, -256, 64, 0⟩ := by decide
  rw [heq, hval]
  exact zab_interval_pos _ (by norm_num)

private lemma matQX_sub3_d3_pos :
    0 < matQX 0 0 * (matQX 4 4 * matQX 7 7 - matQX 4 7 ^ 2) -
      matQX 0 4 * (matQX 0 4 * matQX 7 7 - matQX 0 7 * matQX 4 7) +
      matQX 0 7 * (matQX 0 4 * matQX 4 7 - matQX 4 4 * matQX 0 7) := by
  let dz : ZAB := ZAB.det3 (matQXZ 0 0) (matQXZ 0 4) (matQXZ 0 7)
    (matQXZ 4 4) (matQXZ 4 7) (matQXZ 7 7)
  have heq : matQX 0 0 * (matQX 4 4 * matQX 7 7 - matQX 4 7 ^ 2) -
      matQX 0 4 * (matQX 0 4 * matQX 7 7 - matQX 0 7 * matQX 4 7) +
      matQX 0 7 * (matQX 0 4 * matQX 4 7 - matQX 4 4 * matQX 0 7) = dz.eval := by
    simp only [dz, ZAB.eval_det3, ← matQX_eq_zab]
  have hval : dz = ⟨82816, -45872, -13824, -38912, 41984, 5760⟩ := by decide
  rw [heq, hval]
  exact zab_interval_pos _ (by norm_num)

private lemma matQX_isHermitian : matQX.IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]; ext i j; simp [matQX_apply, mul_comm]

private lemma matQX_quad_nonneg_and_zero_iff (v : Fin 10 → ℝ) :
    0 ≤ v ⬝ᵥ (matQX *ᵥ v) ∧
    (v ⬝ᵥ (matQX *ᵥ v) = 0 ↔ v ∈ Submodule.span ℝ (Set.range uVec)) := by
  let uComb : Fin 10 → ℝ :=
    v 2 • uVec 0 + v 1 • uVec 1 + v 9 • uVec 2 +
    v 8 • uVec 3 + v 6 • uVec 4 + v 5 • uVec 5
  have huMem : uComb ∈ Submodule.span ℝ (Set.range uVec) := by
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_) ?_) ?_ <;>
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  have huKer : matQX *ᵥ uComb = 0 := matQX_mulVec_eq_zero_of_mem_span huMem
  let w : Fin 10 → ℝ := v - uComb
  have hw_eq : v ⬝ᵥ (matQX *ᵥ v) = w ⬝ᵥ (matQX *ᵥ w) := by
    have hsym : matQXᵀ = matQX := Matrix.isHermitian_iff_isSymm.mp matQX_isHermitian
    have huw : uComb ⬝ᵥ (matQX *ᵥ w) = 0 := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hsym, huKer, zero_dotProduct]
    rw [show v = w + uComb by simp [w], add_dotProduct, mulVec_add, huKer, add_zero, huw, add_zero]
  have hwe (j : Fin 10) : w j = v j - (v 2 * uVec 0 j + v 1 * uVec 1 j + v 9 * uVec 2 j +
      v 8 * uVec 3 j + v 6 * uVec 4 j + v 5 * uVec 5 j) := rfl
  have hw1 : w 1 = 0 := by rw [hwe]; norm_num [uVec]
  have hw2 : w 2 = 0 := by rw [hwe]; norm_num [uVec]
  have hw5 : w 5 = 0 := by rw [hwe]; norm_num [uVec]
  have hw6 : w 6 = 0 := by rw [hwe]; norm_num [uVec]
  have hw8 : w 8 = 0 := by rw [hwe]; norm_num [uVec]
  have hw9 : w 9 = 0 := by rw [hwe]; norm_num [uVec]
  have hz30 : matQX 3 0 = 0 := by rw [matQX_eq_zab]; exact ZAB.eval_zero
  have hz03 : matQX 0 3 = 0 := by rw [matQX_eq_zab]; exact ZAB.eval_zero
  have hz34 : matQX 3 4 = 0 := by rw [matQX_eq_zab]; exact ZAB.eval_zero
  have hz43 : matQX 4 3 = 0 := by rw [matQX_eq_zab]; exact ZAB.eval_zero
  have hz37 : matQX 3 7 = 0 := by rw [matQX_eq_zab]; exact ZAB.eval_zero
  have hz73 : matQX 7 3 = 0 := by rw [matQX_eq_zab]; exact ZAB.eval_zero
  have hs40 : matQX 4 0 = matQX 0 4 := by simp [matQX_apply, mul_comm]
  have hs70 : matQX 7 0 = matQX 0 7 := by simp [matQX_apply, mul_comm]
  have hs74 : matQX 7 4 = matQX 4 7 := by simp [matQX_apply, mul_comm]
  have hexpand : w ⬝ᵥ (matQX *ᵥ w) =
      matQX 3 3 * w 3 ^ 2 +
      (matQX 0 0 * w 0 ^ 2 + 2 * matQX 0 4 * w 0 * w 4 + 2 * matQX 0 7 * w 0 * w 7 +
        matQX 4 4 * w 4 ^ 2 + 2 * matQX 4 7 * w 4 * w 7 + matQX 7 7 * w 7 ^ 2) := by
    simp only [dotProduct, mulVec, sum_fin10, hw1, hw2, hw5, hw6, hw8, hw9,
      hz30, hz03, hz34, hz43, hz37, hz73, hs40, hs70, hs74]; ring
  have ⟨hq3_nn, hq3_z⟩ := quadForm3_pos_and_zero_iff (matQX 0 0) (matQX 0 4) (matQX 0 7)
    (matQX 4 4) (matQX 4 7) (matQX 7 7) matQX_00_pos matQX_sub3_d2_pos matQX_sub3_d3_pos
    (w 0) (w 4) (w 7)
  have h33 := matQX_33_pos
  have ht33 : 0 ≤ matQX 3 3 * w 3 ^ 2 := by positivity
  rw [hw_eq, hexpand]
  refine ⟨add_nonneg ht33 hq3_nn, ⟨fun h0 ↦ ?_, fun hvMem ↦ ?_⟩⟩
  · have hw3 : w 3 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith)).resolve_left h33.ne')
    obtain ⟨hw0, hw4, hw7⟩ := hq3_z.mp (by linarith)
    have hw0_vec : w = 0 := by
      ext i; fin_cases i <;> simp [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9]
    exact (sub_eq_zero.mp hw0_vec) ▸ huMem
  · rw [← hexpand, ← hw_eq, matQX_mulVec_eq_zero_of_mem_span hvMem, dotProduct_zero]

/-- The quadratic form matrix `matQX` is positive semidefinite. -/
theorem matQX_posSemidef : matQX.PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg matQX_isHermitian fun v ↦ by
    simpa using (matQX_quad_nonneg_and_zero_iff v).1

/-- For every homogeneous degree-$2$ polynomial $p \in \mathbb{R}[x_0, x_1, x_2, x_3]$,
$\ell_{\mathbf{x}}(p^2) \ge 0$. -/
theorem ellX_sq_nonneg (p : MvPolynomial (Fin 4) ℝ) (hp : p.IsHomogeneous 2) :
    0 ≤ ellX (p ^ 2) := by
  rw [ellX_sq_eq_dotProduct_matQX hp]; exact (matQX_quad_nonneg_and_zero_iff (coordVecX p)).1

/-- For a homogeneous degree-$2$ polynomial $p \in \mathbb{R}[x_0, x_1, x_2, x_3]$,
$\ell_{\mathbf{x}}(p^2) = 0$ if and only if its coordinate vector lies in the span of `uVec`. -/
theorem ellX_sq_eq_zero_iff (p : MvPolynomial (Fin 4) ℝ) (hp : p.IsHomogeneous 2) :
    ellX (p ^ 2) = 0 ↔ coordVecX p ∈ Submodule.span ℝ (Set.range uVec) := by
  rw [ellX_sq_eq_dotProduct_matQX hp]; exact (matQX_quad_nonneg_and_zero_iff (coordVecX p)).2

private lemma matAX_00_pos : 0 < matAX 0 0 := by
  rw [matAX_eq_zab]
  exact zab_interval_pos (matAXZ 0 0)
    (by norm_num [matAXZ, axTuple, ellXWeightZ, ellXCoeffTuple])

private lemma matAX_22_pos : 0 < matAX 2 2 := by
  rw [matAX_eq_zab]
  exact zab_interval_pos (matAXZ 2 2)
    (by norm_num [matAXZ, axTuple, ellXWeightZ, ellXCoeffTuple])

private lemma matAX_sub3_d2_pos : 0 < matAX 2 2 * matAX 1 1 - matAX 2 1 ^ 2 := by
  let dz : ZAB := ((matAXZ 2 2).mul (matAXZ 1 1)).sub ((matAXZ 2 1).mul (matAXZ 2 1))
  have heq : matAX 2 2 * matAX 1 1 - matAX 2 1 ^ 2 = dz.eval := by
    simp only [dz, ZAB.eval_sub, ZAB.eval_mul, ← matAX_eq_zab, sq]
  have hval : dz = ⟨-196, -3072, 3216, -1920, 1824, 0⟩ := by decide
  rw [heq, hval]
  exact zab_interval_pos _ (by norm_num)

private lemma matAX_sub3_d3_pos :
    0 < matAX 2 2 * (matAX 1 1 * matAX 3 3 - matAX 1 3 ^ 2) -
      matAX 2 1 * (matAX 2 1 * matAX 3 3 - matAX 2 3 * matAX 1 3) +
      matAX 2 3 * (matAX 2 1 * matAX 1 3 - matAX 1 1 * matAX 2 3) := by
  let dz : ZAB := ZAB.det3 (matAXZ 2 2) (matAXZ 2 1) (matAXZ 2 3)
    (matAXZ 1 1) (matAXZ 1 3) (matAXZ 3 3)
  have heq : matAX 2 2 * (matAX 1 1 * matAX 3 3 - matAX 1 3 ^ 2) -
      matAX 2 1 * (matAX 2 1 * matAX 3 3 - matAX 2 3 * matAX 1 3) +
      matAX 2 3 * (matAX 2 1 * matAX 1 3 - matAX 1 1 * matAX 2 3) = dz.eval := by
    simp only [dz, ZAB.eval_det3, ← matAX_eq_zab]
  have hval : dz = ⟨350112, -542400, 211008, -117760, 335104, -183808⟩ := by decide
  rw [heq, hval]
  exact zab_interval_pos _ (by norm_num)

/-- The $4 \times 4$ block matrix `matAX` is positive definite. -/
theorem matAX_posDef : matAX.PosDef := by
  have hherm : matAX.IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]; ext i k; simp [matAX_apply, mul_comm]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm fun v hv ↦ ?_
  have hz01 : matAX 0 1 = 0 := by rw [matAX_eq_zab]; exact ZAB.eval_zero
  have hz02 : matAX 0 2 = 0 := by rw [matAX_eq_zab]; exact ZAB.eval_zero
  have hz03 : matAX 0 3 = 0 := by rw [matAX_eq_zab]; exact ZAB.eval_zero
  have hz10 : matAX 1 0 = 0 := by rw [matAX_eq_zab]; exact ZAB.eval_zero
  have hz20 : matAX 2 0 = 0 := by rw [matAX_eq_zab]; exact ZAB.eval_zero
  have hz30 : matAX 3 0 = 0 := by rw [matAX_eq_zab]; exact ZAB.eval_zero
  have hs12 : matAX 1 2 = matAX 2 1 := by simp [matAX_apply, mul_comm]
  have hs31 : matAX 3 1 = matAX 1 3 := by simp [matAX_apply, mul_comm]
  have hs32 : matAX 3 2 = matAX 2 3 := by simp [matAX_apply, mul_comm]
  have hexpand : star v ⬝ᵥ (matAX *ᵥ v) =
      matAX 0 0 * v 0 ^ 2 +
      (matAX 2 2 * v 2 ^ 2 + 2 * matAX 2 1 * v 2 * v 1 + 2 * matAX 2 3 * v 2 * v 3 +
        matAX 1 1 * v 1 ^ 2 + 2 * matAX 1 3 * v 1 * v 3 + matAX 3 3 * v 3 ^ 2) := by
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_four,
      hz01, hz02, hz03, hz10, hz20, hz30, hs12, hs31, hs32]; ring
  rw [hexpand]
  have ⟨hq3_nn, hq3_z⟩ := quadForm3_pos_and_zero_iff (matAX 2 2) (matAX 2 1) (matAX 2 3)
    (matAX 1 1) (matAX 1 3) (matAX 3 3) matAX_22_pos matAX_sub3_d2_pos matAX_sub3_d3_pos
    (v 2) (v 1) (v 3)
  have h00 := matAX_00_pos
  have ht00 : 0 ≤ matAX 0 0 * v 0 ^ 2 := by positivity
  refine lt_of_le_of_ne (add_nonneg ht00 hq3_nn) fun h0 ↦ hv ?_
  have hv0 : v 0 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith)).resolve_left h00.ne')
  obtain ⟨hv2, hv1, hv3⟩ := hq3_z.mp (by linarith)
  ext i; fin_cases i <;> simp [hv0, hv1, hv2, hv3]

/-! ### Homogeneity of sum-of-squares summands and irrationality of `fPoly` -/

private lemma sum_sq_homogeneous_eq_zero {σ ι R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {m : ℕ} {s : Finset ι} {r : ι → MvPolynomial σ R}
    (hr : ∀ k ∈ s, (r k).IsHomogeneous m) (hsum : ∑ k ∈ s, r k ^ 2 = 0) :
    ∀ k ∈ s, r k = 0 := by
  intro k hk
  refine (hr k hk).eq_zero_of_forall_eval_eq_zero fun x ↦ ?_
  have hev : ∑ j ∈ s, eval x (r j) ^ 2 = 0 := by
    simpa [map_sum, map_pow] using congrArg (eval x) hsum
  exact sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)).mp hev k hk)

private lemma homogeneousComponent_sq_of_supported {σ R : Type*} [CommSemiring R]
    {m : ℕ} {I : Finset ℕ} {g : MvPolynomial σ R}
    (hm : m ∈ I) (hdecomp : g = ∑ i ∈ I, homogeneousComponent i g)
    (huniq : ∀ i ∈ I, ∀ j ∈ I, i + j = 2 * m → i = m ∧ j = m) :
    homogeneousComponent (2 * m) (g ^ 2) = homogeneousComponent m g ^ 2 := by
  conv_lhs => rw [sq, hdecomp, Finset.sum_mul]
  rw [map_sum, Finset.sum_eq_single m]
  · rw [Finset.mul_sum, map_sum, Finset.sum_eq_single m]
    · rw [← sq, show 2 * m = m * 2 by ring]
      exact homogeneousComponent_eq_self ((homogeneousComponent_isHomogeneous m g).pow 2)
    · intro j hj hne
      have hmul := (homogeneousComponent_isHomogeneous m g).mul
        (homogeneousComponent_isHomogeneous j g)
      rw [homogeneousComponent_of_mem hmul]
      simp [show 2 * m ≠ m + j from fun h ↦ hne (huniq m hm j hj h.symm).2]
    · intro h; exact (h hm).elim
  · intro i hi hne
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hmul := (homogeneousComponent_isHomogeneous i g).mul
      (homogeneousComponent_isHomogeneous j g)
    rw [homogeneousComponent_of_mem hmul]
    simp [show 2 * m ≠ i + j from fun h ↦ hne (huniq i hi j hj h.symm).1]
  · intro h; exact (h hm).elim

/-- If a homogeneous polynomial of degree $2d$ over a linearly ordered field decomposes as a finite
sum of squares, then every summand is homogeneous of degree $d$. -/
theorem isHomogeneous_of_sum_sq_eq_homogeneous {σ ι R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {d : ℕ} {p : MvPolynomial σ R} {s : Finset ι} {q : ι → MvPolynomial σ R}
    (hp : p.IsHomogeneous (2 * d)) (heq : p = ∑ k ∈ s, q k ^ 2) :
    ∀ k ∈ s, (q k).IsHomogeneous d := by
  have hle : ∀ k ∈ s, (q k).totalDegree ≤ d := by
    let M := s.sup fun k ↦ (q k).totalDegree
    suffices hM : M ≤ d from fun k hk ↦ (Finset.le_sup (f := fun k ↦ (q k).totalDegree) hk).trans hM
    by_contra hlt; push Not at hlt
    have h2M : homogeneousComponent (2 * M) p = 0 := by
      rw [homogeneousComponent_of_mem hp]; simp [show 2 * M ≠ 2 * d by omega]
    have hsum : ∑ k ∈ s, homogeneousComponent M (q k) ^ 2 = 0 := by
      have h1 := congrArg (homogeneousComponent (2 * M)) heq
      rw [h2M, map_sum] at h1
      rw [h1]
      refine Finset.sum_congr rfl fun k hk ↦ (homogeneousComponent_sq_of_supported
        (I := Finset.range (M + 1)) (Finset.mem_range.mpr (Nat.lt_succ_self M)) ?_ ?_).symm
      · conv_lhs => rw [← sum_homogeneousComponent (q k)]
        refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ
          (Finset.le_sup (f := fun k ↦ (q k).totalDegree) hk))) fun i hi hni ↦ ?_
        rw [Finset.mem_range] at hi hni; exact homogeneousComponent_eq_zero i (q k) (by omega)
      · intro i hi j hj hij; rw [Finset.mem_range] at hi hj; omega
    have hzero := sum_sq_homogeneous_eq_zero (fun k _ ↦ homogeneousComponent_isHomogeneous M (q k))
      hsum
    have hsne : s.Nonempty := by
      by_contra hne; rw [Finset.not_nonempty_iff_eq_empty] at hne
      have : M = 0 := by simp [M, hne]
      omega
    obtain ⟨k, hk, hkM⟩ := Finset.exists_mem_eq_sup s hsne (fun k ↦ (q k).totalDegree)
    have hqne : q k ≠ 0 := fun h0 ↦ by rw [h0, totalDegree_zero] at hkM; omega
    obtain ⟨e, he, heM⟩ := Finset.exists_mem_eq_sup (q k).support (support_nonempty.mpr hqne)
      (fun s ↦ s.sum fun _ c ↦ c)
    have hdeg : e.degree = M := by
      rw [show M = (q k).totalDegree from hkM]
      change e.degree = (q k).support.sup fun s ↦ s.sum fun _ c ↦ c
      rw [heM]; rfl
    have hcoeff : (homogeneousComponent M (q k)).coeff e ≠ 0 := by
      simp only [coeff_homogeneousComponent, hdeg, ↓reduceIte]; exact mem_support_iff.mp he
    exact hcoeff (by simp [hzero k hk])
  have hlo : ∀ m < d, ∀ k ∈ s, homogeneousComponent m (q k) = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hmd
      have h2m : homogeneousComponent (2 * m) p = 0 := by
        rw [homogeneousComponent_of_mem hp]; simp [show 2 * m ≠ 2 * d by omega]
      have hsum : ∑ k ∈ s, homogeneousComponent m (q k) ^ 2 = 0 := by
        have h1 := congrArg (homogeneousComponent (2 * m)) heq
        rw [h2m, map_sum] at h1
        rw [h1]
        refine Finset.sum_congr rfl fun k hk ↦ (homogeneousComponent_sq_of_supported
          (I := Finset.Icc m d) (Finset.mem_Icc.mpr ⟨le_rfl, hmd.le⟩) ?_ ?_).symm
        · conv_lhs => rw [← sum_homogeneousComponent (q k)]
          have hsub1 : ∑ i ∈ Finset.range ((q k).totalDegree + 1), homogeneousComponent i (q k) =
              ∑ i ∈ Finset.range (d + 1), homogeneousComponent i (q k) :=
            Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (hle k hk))) fun i hi hni ↦ by
              rw [Finset.mem_range] at hi hni; exact homogeneousComponent_eq_zero i (q k) (by omega)
          rw [hsub1]; symm
          refine Finset.sum_subset (fun i hi ↦ ?_) (fun i hi hni ↦ ?_)
          · rw [Finset.mem_Icc] at hi; exact Finset.mem_range.mpr (by omega)
          · rw [Finset.mem_range] at hi; rw [Finset.mem_Icc] at hni
            exact ih i (by omega) (by omega) k hk
        · intro i hi j hj hij; rw [Finset.mem_Icc] at hi hj; omega
      exact sum_sq_homogeneous_eq_zero (fun k _ ↦ homogeneousComponent_isHomogeneous m (q k)) hsum
  intro k hk
  have hqeq : q k = homogeneousComponent d (q k) := by
    conv_lhs => rw [← sum_homogeneousComponent (q k)]
    by_cases hlt : (q k).totalDegree < d
    · rw [homogeneousComponent_eq_zero d (q k) hlt]
      exact Finset.sum_eq_zero fun i hi ↦ hlo i (by rw [Finset.mem_range] at hi; omega) k hk
    · rw [le_antisymm (hle k hk) (le_of_not_gt hlt)]
      exact Finset.sum_eq_single d
        (fun i hi hne ↦ hlo i (by rw [Finset.mem_range] at hi; omega) k hk)
        (fun hd ↦ (hd (Finset.mem_range.mpr (Nat.lt_succ_self d))).elim)
  exact hqeq ▸ homogeneousComponent_isHomogeneous d (q k)

private lemma exists_fin_sum_sq_of_isSumSq {R : Type*} [CommSemiring R] {x : R}
    (hx : IsSumSq x) : ∃ (n : ℕ) (q : Fin n → R), x = ∑ i : Fin n, q i ^ 2 := by
  induction hx with
  | zero => exact ⟨0, Fin.elim0, by simp⟩
  | sq_add a _ ih =>
    rcases ih with ⟨n, q, hq⟩
    refine ⟨n + 1, Fin.cons a q, ?_⟩
    rw [Fin.sum_univ_succ, Fin.cons_zero]; simp [Fin.cons_succ, sq, hq]

/-- The rational quartic `fPoly` cannot be decomposed as a sum of squares in
$\mathbb{Q}[x_0, x_1, x_2, x_3]$. -/
theorem fPoly_not_isSumSq_rat : ¬ IsSumSq fPoly := by
  intro h
  obtain ⟨n, q, hq⟩ := exists_fin_sum_sq_of_isSumSq h
  have hhom : ∀ i : Fin n, (q i).IsHomogeneous 2 := fun i ↦
    isHomogeneous_of_sum_sq_eq_homogeneous fPoly_isHomogeneous hq i (Finset.mem_univ i)
  have hmap : fPoly.map (algebraMap ℚ ℝ) = ∑ i : Fin n, (q i).map (algebraMap ℚ ℝ) ^ 2 := by
    rw [hq, map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_pow]
  have hell : ∑ i : Fin n, ellX ((q i).map (algebraMap ℚ ℝ) ^ 2) = 0 := by
    rw [← map_sum, ← hmap, ellX_fPoly_eq_zero]
  have hqzero : ∀ i : Fin n, (q i).map (algebraMap ℚ ℝ) = 0 := by
    intro i
    have hhi : ((q i).map (algebraMap ℚ ℝ)).IsHomogeneous 2 := (hhom i).map _
    have hi0 : ellX ((q i).map (algebraMap ℚ ℝ) ^ 2) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ ellX_sq_nonneg _ ((hhom j).map _))).mp
        hell i (Finset.mem_univ i)
    have hmem := (ellX_sq_eq_zero_iff _ hhi).mp hi0
    let v : Fin 10 → ℚ := fun j ↦ (q i).coeff (monomialExpX j)
    have hv_eq : (fun j ↦ (v j : ℝ)) = coordVecX ((q i).map (algebraMap ℚ ℝ)) := by
      ext j; simp [v, coordVecX_apply, coeff_map]
    have hv0 : v = 0 := span_uVec_inter_rat_eq_zero v (hv_eq.symm ▸ hmem)
    have hc0 : coordVecX ((q i).map (algebraMap ℚ ℝ)) = 0 := by rw [← hv_eq, hv0]; ext j; simp
    rw [← polyOfCoordX_coordVecX hhi, hc0, map_zero]
  have hf0 : fPoly.map (algebraMap ℚ ℝ) = 0 := by
    rw [hmap]; exact Finset.sum_eq_zero fun i _ ↦ by rw [hqzero i]; ring
  have hev : eval (![1, 0, 0, 0] : Fin 4 → ℝ) (fPoly.map (algebraMap ℚ ℝ)) = 40 := by
    unfold fPoly; simp [map_add, map_mul, map_pow, map_ofNat, map_X]
  rw [hf0, map_zero] at hev; norm_num at hev

end LaplagneSOS
