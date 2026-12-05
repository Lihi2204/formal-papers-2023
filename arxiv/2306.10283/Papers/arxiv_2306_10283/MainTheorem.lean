module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bibekananda Maji, Tithi Sarkar,
   "Zeros of Ramanujan-type Polynomials", arXiv:2306.10283 (v1),
   https://arxiv.org/abs/2306.10283. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_10283.AuxiliaryLemmas

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Zeros of Ramanujan-Type Polynomials: Main Theorem, Corollaries, and Witnesses

This module formalizes the main root-location and multiplicity theorem, the Section 3 rescaling and
endpoint-nonvanishing steps, the Schinzel-route unit-circle simplicity proofs in their valid
regimes, the resolution of the Chourasiya–Jamal–Maji prime conjecture, the Lalin–Rogers $n = 2$
specialization, and concrete intended-domain witnesses from Bibekananda Maji and Tithi Sarkar,
*"Zeros of Ramanujan-type Polynomials"*, `arXiv:2306.10283v1`.

## Main declarations

- `Papers.«arxiv-2306.10283».reducedRamanujanTypePoly_eval_one_ne_zero`,
  `Papers.«arxiv-2306.10283».reducedRamanujanTypePoly_eval_neg_one_ne_zero`: nonvanishing of the
  reduced polynomial $H(z)$ at $z = \pm 1$ via uniform sign alternation of $A_j$.
- `Papers.«arxiv-2306.10283».halfRamanujanTypePoly_two_roots_via_schinzel`,
  `Papers.«arxiv-2306.10283».halfRamanujanTypePoly_roots_via_schinzel_of_k_le_four`: unit-circle
  root location and simplicity for $\widetilde{H}(w)$ proved directly via Schinzel's
  self-inversive dominance criterion in the Lalin–Rogers regime ($n = 2$, $k \ge 1$) and the
  low-degree regime ($1 \le k \le 4$, $n \ge 2$).
- `Papers.«arxiv-2306.10283».aeval_ramanujanTypePoly_eq_zero_iff`: exact complex root
  correspondence $R_{2k+1, n}(z) = 0 \iff z = 0 \lor H(n z) = 0$ for $n \ne 0$.
- `Papers.«arxiv-2306.10283».ramanujanTypePoly_real_root_iff`,
  `Papers.«arxiv-2306.10283».ramanujanTypePoly_aeval_im_eq_zero_iff`,
  `Papers.«arxiv-2306.10283».ramanujanTypePoly_rootMultiplicity_zero`,
  `Papers.«arxiv-2306.10283».ramanujanTypePoly_map_complex_rootMultiplicity_zero`,
  `Papers.«arxiv-2306.10283».ramanujanTypePoly_nonreal_root_simple_and_norm`,
  `Papers.«arxiv-2306.10283».ramanujanTypePoly_zeros`: for all $k \ge 1$ and $n \ge 2$, $z = 0$
  is the unique real root of $R_{2k+1, n}(z)$, has multiplicity $2$, and every non-real root is
  simple and lies on the circle $\|z\| = 1 / n$.
- `Papers.«arxiv-2306.10283».card_nonreal_roots_ramanujanTypePoly`,
  `Papers.«arxiv-2306.10283».exists_nonreal_root_ramanujanTypePoly`: $R_{2k+1, n}(z)$ has
  exactly $2k - 2$ distinct non-real roots, and at least one non-real root whenever $k \ge 2$.
- `Papers.«arxiv-2306.10283».ramanujanTypePoly_zeros_prime`,
  `Papers.«arxiv-2306.10283».lalinRogersPoly_eq_X_sq_mul_reducedRamanujanTypePoly`,
  `Papers.«arxiv-2306.10283».lalinRogersPoly_zeros`: resolution of the Chourasiya–Jamal–Maji
  conjecture for prime $p$ and unit-circle root characterization of the Lalin–Rogers polynomial
  $R_{2k+1, 2}(z)$.
- `Papers.«arxiv-2306.10283».ramanujanTypePoly_two_three_eq`,
  `Papers.«arxiv-2306.10283».ramanujanTypePoly_two_three_roots_witness`,
  `Papers.«arxiv-2306.10283».ramanujanTypePoly_five_seven_witness`,
  `Papers.«arxiv-2306.10283».ramanujanTypePoly_standing_hypotheses_witness`: explicit evaluation
  and root verification for $R_{5, 3}(z) = -6 z^4 - \frac{2}{3} z^2$ (with non-real simple
  roots $\pm \mathrm{i} / 3$), intended-domain prime witness at $(k, n) = (5, 7)$, and joint
  standing-hypothesis non-vacuity witness.

## Source correspondence

- `main.tex`, Section 1, eq.
  `\label{Ramanujan-type polynomial_Lalin_Rogers}`:
  `Papers.«arxiv-2306.10283».lalinRogersPoly_eq_X_sq_mul_reducedRamanujanTypePoly`,
  `Papers.«arxiv-2306.10283».lalinRogersPoly_zeros`.
- `main.tex`, Section 1, Conjecture 1.1 (following
  eq. `\label{Ramanujan-type polynomial}`):
  `Papers.«arxiv-2306.10283».ramanujanTypePoly_zeros_prime`,
  `Papers.«arxiv-2306.10283».ramanujanTypePoly_five_seven_witness`,
  `Papers.«arxiv-2306.10283».ramanujanTypePoly_standing_hypotheses_witness`.
- `main.tex`, Section 1, Theorem 1.2 (`\label{main theorem}`,
  eq. `\label{our polynomial}`, and Section 4, eq. `\label{Rama-type-polynomial}`):
  `Papers.«arxiv-2306.10283».ramanujanTypePoly_real_root_iff`,
  `Papers.«arxiv-2306.10283».ramanujanTypePoly_aeval_im_eq_zero_iff`,
  `Papers.«arxiv-2306.10283».ramanujanTypePoly_rootMultiplicity_zero`,
  `Papers.«arxiv-2306.10283».ramanujanTypePoly_map_complex_rootMultiplicity_zero`,
  `Papers.«arxiv-2306.10283».ramanujanTypePoly_nonreal_root_simple_and_norm`,
  `Papers.«arxiv-2306.10283».ramanujanTypePoly_zeros`,
  `Papers.«arxiv-2306.10283».card_nonreal_roots_ramanujanTypePoly`,
  `Papers.«arxiv-2306.10283».exists_nonreal_root_ramanujanTypePoly`,
  `Papers.«arxiv-2306.10283».ramanujanTypePoly_two_three_eq`,
  `Papers.«arxiv-2306.10283».ramanujanTypePoly_two_three_roots_witness`,
  `Papers.«arxiv-2306.10283».ramanujanTypePoly_standing_hypotheses_witness`.
- `main.tex`, Section 3, proof of Theorem 1.2
  (eqs. `\label{5.18}` and `\label{H(1)}`, and Proposition 3.3
  `\label{Schinzel's criteria for Rama_type}`):
  `Papers.«arxiv-2306.10283».reducedRamanujanTypePoly_eval_one_ne_zero`,
  `Papers.«arxiv-2306.10283».reducedRamanujanTypePoly_eval_neg_one_ne_zero`,
  `Papers.«arxiv-2306.10283».halfRamanujanTypePoly_two_roots_via_schinzel`,
  `Papers.«arxiv-2306.10283».halfRamanujanTypePoly_roots_via_schinzel_of_k_le_four`,
  `Papers.«arxiv-2306.10283».aeval_ramanujanTypePoly_eq_zero_iff`.

## Formalization notes

1. **Section 3, invocation of Proposition 3.3 (`\label{Schinzel's criteria for Rama_type}`) in the
   proof of Theorem 1.2 (`\label{main theorem}`)**: As documented in
   `Papers/arxiv-2306.10283/AuxiliaryLemmas.lean`, the Schinzel dominance inequality of
   Proposition 3.3 holds strictly for $n = 2$ and all $k \ge 1$, and for $1 \le k \le 4$ and all
   $n \ge 2$ (`Papers.«arxiv-2306.10283».halfRamanujanTypePoly_two_roots_via_schinzel`,
   `Papers.«arxiv-2306.10283».halfRamanujanTypePoly_roots_via_schinzel_of_k_le_four`), whereas it
   reverses for $(k, n) = (5, 7)$. Theorem 1.2 (`\label{main theorem}`) and Conjecture 1.1 hold in
   full generality for all $k \ge 1$ and $n \ge 2$
   (`Papers.«arxiv-2306.10283».ramanujanTypePoly_zeros`,
   `Papers.«arxiv-2306.10283».ramanujanTypePoly_zeros_prime`) via U-shaped monotonicity of $|A_j|$
   and the trigonometric variation criterion
   (`Papers.«arxiv-2306.10283».reducedRamanujanTypePoly_roots_nonreal_unit_circle_simple`), as
   illustrated concretely at $(k, n) = (5, 7)$ in
   `Papers.«arxiv-2306.10283».ramanujanTypePoly_five_seven_witness`.
2. **Section 3, reciprocity remark in the proof of Theorem 1.2 (line 464)**: From $A_j = A_{k-1-j}$,
   the reduced polynomial $H(z)$ of degree $2k - 2$ is self-reciprocal
   (`Papers.«arxiv-2306.10283».isSelfReciprocal_reducedRamanujanTypePoly`), whereas
   $R_{2k+1, n}(z / n) = z^2 H(z)$ has degree $2k$ and vanishing constant term (so reversing its
   coefficients at degree $2k$ yields $H(z)$ rather than $z^2 H(z)$), and $R_{2k+1, n}(z)$ satisfies
   scaled inversion about $|z| = 1 / n$. The Section 3 proof applies unit-circle root criteria
   solely to $H(z)$, so this remark does not affect the main theorem.
-/

public section

open Polynomial

namespace Papers.arxiv_2306_10283

section ReducedPolyAndScalingBridge

/-- For $1 \le k$ and $2 \le n$, `Papers.«arxiv-2306.10283».reducedRamanujanTypePoly k n` does not
vanish at $1$: the uniform sign $(-1)^{k+1} A_j > 0$ forces $(-1)^{k+1} H(1) > 0$. -/
theorem reducedRamanujanTypePoly_eval_one_ne_zero {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n) :
    (reducedRamanujanTypePoly k n).eval 1 ≠ 0 := by
  intro h0
  have heval :
      (reducedRamanujanTypePoly k n).eval 1 =
        ∑ j ∈ Finset.range k, ramanujanTypeCoeff k n j := by
    rw [reducedRamanujanTypePoly_def, eval_finsetSum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one]
  have hpos :
      0 < ∑ j ∈ Finset.range k, (-1 : ℝ) ^ (k + 1) * ramanujanTypeCoeff k n j :=
    Finset.sum_pos (fun j hj ↦ mul_ramanujanTypeCoeff_pos hn (Finset.mem_range.mp hj))
      (Finset.nonempty_range_iff.mpr (by omega))
  rw [← Finset.mul_sum, ← heval, h0, mul_zero] at hpos
  exact lt_irrefl 0 hpos

/-- For $1 \le k$ and $2 \le n$, `Papers.«arxiv-2306.10283».reducedRamanujanTypePoly k n` does not
vanish at $-1$, since $H(X) = \widetilde{H}(X^2)$ is an even polynomial and $H(1) \ne 0$. -/
theorem reducedRamanujanTypePoly_eval_neg_one_ne_zero {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n) :
    (reducedRamanujanTypePoly k n).eval (-1) ≠ 0 := by
  have heven :
      (reducedRamanujanTypePoly k n).eval (-1) = (reducedRamanujanTypePoly k n).eval 1 := by
    rw [reducedRamanujanTypePoly_eq_comp_sq, eval_comp, eval_pow, eval_X, eval_comp, eval_pow,
      eval_X]
    norm_num
  rw [heven]
  exact reducedRamanujanTypePoly_eval_one_ne_zero hk hn

private lemma halfRamanujanTypePoly_roots_via_schinzel_of_lt {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n)
    (hdom : prop33SchinzelInf k n < |ramanujanTypeCoeff k n (k - 1)|) {w : ℂ}
    (hw : (halfRamanujanTypePoly k n).aeval w = 0) :
    ‖w‖ = 1 ∧ ((halfRamanujanTypePoly k n).map (algebraMap ℝ ℂ)).rootMultiplicity w = 1 := by
  set p : ℂ[X] := (halfRamanujanTypePoly k n).map (algebraMap ℝ ℂ)
  have hp : p.IsSelfInversive :=
    (isSelfReciprocal_halfRamanujanTypePoly k n).isSelfInversive_map_real
  have hp0 : p ≠ 0 := Polynomial.map_ne_zero (halfRamanujanTypePoly_ne_zero hk hn)
  have hdeg : p.natDegree = k - 1 :=
    (natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective _).trans
      (natDegree_halfRamanujanTypePoly hk hn)
  have hlc : (halfRamanujanTypePoly k n).coeff (k - 1) = ramanujanTypeCoeff k n (k - 1) := by
    have hc := coeff_halfRamanujanTypePoly (k := k) (n := n) (j := 0) hk
    rw [Nat.sub_zero] at hc
    exact hc.trans (ramanujanTypeCoeff_zero_eq_last hk)
  have hnorm_lc : ‖p.coeff (k - 1)‖ = |ramanujanTypeCoeff k n (k - 1)| := by
    dsimp only [p]
    rw [coeff_map, hlc]
    change ‖(ramanujanTypeCoeff k n (k - 1) : ℂ)‖ = |ramanujanTypeCoeff k n (k - 1)|
    rw [Complex.norm_real, Real.norm_eq_abs]
  have hschinzel :
      sInf {r : ℝ | ∃ c d : ℂ, ‖d‖ = 1 ∧
        r = ∑ j ∈ Finset.range (k - 1 + 1), ‖c * p.coeff j - d ^ (k - 1 - j) * p.coeff (k - 1)‖} <
        ‖p.coeff (k - 1)‖ := by
    rw [prop33SchinzelInf_def] at hdom
    change p.schinzelInf < _ at hdom
    rw [schinzelInf_def] at hdom
    simp_rw [schinzelSum_def, leadingCoeff, hdeg] at hdom
    rwa [hnorm_lc]
  have hz : p.IsRoot w := by
    dsimp only [p]
    rwa [IsRoot.def, eval_map_algebraMap]
  exact schinzel_selfInversive_unit_circle_simple_roots hp hp0 hdeg hschinzel hz

/-- Unit-circle root location and simplicity for
`Papers.«arxiv-2306.10283».halfRamanujanTypePoly k 2` ($1 \le k$) obtained directly from Schinzel's
self-inversive dominance theorem and `Papers.«arxiv-2306.10283».prop33_strict_of_n_eq_two`. -/
theorem halfRamanujanTypePoly_two_roots_via_schinzel {k : ℕ} (hk : 1 ≤ k) {w : ℂ}
    (hw : (halfRamanujanTypePoly k 2).aeval w = 0) :
    ‖w‖ = 1 ∧ ((halfRamanujanTypePoly k 2).map (algebraMap ℝ ℂ)).rootMultiplicity w = 1 :=
  halfRamanujanTypePoly_roots_via_schinzel_of_lt hk le_rfl (prop33_strict_of_n_eq_two hk).2 hw

/-- Unit-circle root location and simplicity for
`Papers.«arxiv-2306.10283».halfRamanujanTypePoly k n` in the low-degree regime $1 \le k \le 4$,
$2 \le n$, obtained directly from Schinzel's self-inversive dominance theorem and
`Papers.«arxiv-2306.10283».prop33_strict_of_k_le_four`. -/
theorem halfRamanujanTypePoly_roots_via_schinzel_of_k_le_four {k n : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
    (hn : 2 ≤ n) {w : ℂ} (hw : (halfRamanujanTypePoly k n).aeval w = 0) :
    ‖w‖ = 1 ∧ ((halfRamanujanTypePoly k n).map (algebraMap ℝ ℂ)).rootMultiplicity w = 1 :=
  halfRamanujanTypePoly_roots_via_schinzel_of_lt hk1 hn (prop33_strict_of_k_le_four hk1 hk4 hn).2 hw

/-- Exact complex root correspondence under rescaling by $n \ne 0$: a complex number $z$ is a root
of `Papers.«arxiv-2306.10283».ramanujanTypePoly k n` if and only if $z = 0$ or $n z$ is a root of
`Papers.«arxiv-2306.10283».reducedRamanujanTypePoly k n`. -/
theorem aeval_ramanujanTypePoly_eq_zero_iff {k n : ℕ} (hn : n ≠ 0) {z : ℂ} :
    (ramanujanTypePoly k n).aeval z = 0 ↔
      z = 0 ∨ (reducedRamanujanTypePoly k n).aeval ((n : ℂ) * z) = 0 := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hfac := ramanujanTypePoly_aeval_div_natCast (k := k) hn ((n : ℂ) * z)
  rw [mul_div_cancel_left₀ z hnC] at hfac
  rw [hfac, mul_eq_zero, pow_eq_zero_iff (by decide : 2 ≠ 0), mul_eq_zero, or_iff_right hnC]

private lemma rootMultiplicity_ramanujanTypePoly_eq {k n : ℕ} (hn : n ≠ 0) (x : ℝ) :
    (ramanujanTypePoly k n).rootMultiplicity x =
      (X ^ 2 * reducedRamanujanTypePoly k n).rootMultiplicity ((n : ℝ) * x) := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have ha : IsUnit (1 / (n : ℝ)) := isUnit_iff_ne_zero.mpr (one_div_ne_zero hnR)
  have hcomp :=
    rootMultiplicity_comp_C_mul_X_add_C (ramanujanTypePoly k n) (1 / (n : ℝ)) 0 ((n : ℝ) * x) ha
  have hmul : (1 / (n : ℝ)) * ((n : ℝ) * x) + 0 = x := by field_simp [hnR]; ring
  rw [C_0, add_zero, ramanujanTypePoly_comp_div_natCast hn, hmul] at hcomp
  exact hcomp.symm

private lemma rootMultiplicity_map_ramanujanTypePoly_eq {k n : ℕ} (hn : n ≠ 0) (z : ℂ) :
    ((ramanujanTypePoly k n).map (algebraMap ℝ ℂ)).rootMultiplicity z =
      (X ^ 2 * (reducedRamanujanTypePoly k n).map (algebraMap ℝ ℂ)).rootMultiplicity
        ((n : ℂ) * z) := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have ha : IsUnit (1 / (n : ℂ)) := isUnit_iff_ne_zero.mpr (one_div_ne_zero hnC)
  have hmap_comp :
      ((ramanujanTypePoly k n).map (algebraMap ℝ ℂ)).comp (C (1 / (n : ℂ)) * X) =
        X ^ 2 * (reducedRamanujanTypePoly k n).map (algebraMap ℝ ℂ) := by
    have hc := congrArg (Polynomial.map (algebraMap ℝ ℂ))
      (ramanujanTypePoly_comp_div_natCast (k := k) hn)
    rw [Polynomial.map_comp, Polynomial.map_mul, map_C, Polynomial.map_X, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_X] at hc
    have hcast : (algebraMap ℝ ℂ) (1 / (n : ℝ)) = 1 / (n : ℂ) := by
      change ((1 / (n : ℝ) : ℝ) : ℂ) = 1 / (n : ℂ)
      push_cast
      rfl
    rwa [hcast] at hc
  have hcomp :=
    rootMultiplicity_comp_C_mul_X_add_C ((ramanujanTypePoly k n).map (algebraMap ℝ ℂ))
      (1 / (n : ℂ)) 0 ((n : ℂ) * z) ha
  have hmul : (1 / (n : ℂ)) * ((n : ℂ) * z) + 0 = z := by field_simp [hnC]; ring
  rw [C_0, add_zero, hmap_comp, hmul] at hcomp
  exact hcomp.symm

end ReducedPolyAndScalingBridge

section MainTheorem

/-- For $1 \le k$ and $2 \le n$, $0$ is the unique real root of
`Papers.«arxiv-2306.10283».ramanujanTypePoly k n`. -/
theorem ramanujanTypePoly_real_root_iff {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n) (x : ℝ) :
    (ramanujanTypePoly k n).IsRoot x ↔ x = 0 := by
  have hn0 : n ≠ 0 := by omega
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  have hfac := ramanujanTypePoly_eval_div_natCast (k := k) hn0 ((n : ℝ) * x)
  rw [mul_div_cancel_left₀ x hnR] at hfac
  have hno_real : (reducedRamanujanTypePoly k n).eval ((n : ℝ) * x) ≠ 0 :=
    (reducedRamanujanTypePoly_roots_nonreal_unit_circle_simple hk hn).2.1 ((n : ℝ) * x)
  rw [IsRoot.def, hfac, mul_eq_zero, or_iff_left hno_real, pow_eq_zero_iff (by decide : 2 ≠ 0),
    mul_eq_zero, or_iff_right hnR]

/-- For $1 \le k$ and $2 \le n$, a complex root $z$ of
`Papers.«arxiv-2306.10283».ramanujanTypePoly k n` has zero imaginary part if and only if
$z = 0$. -/
theorem ramanujanTypePoly_aeval_im_eq_zero_iff {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n) {z : ℂ}
    (hz : (ramanujanTypePoly k n).aeval z = 0) : z.im = 0 ↔ z = 0 := by
  refine ⟨fun him ↦ ?_, fun h0 ↦ by rw [h0, Complex.zero_im]⟩
  have hz_re : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl him.symm
  rw [← hz_re] at hz
  have heval_zero : (ramanujanTypePoly k n).eval z.re = 0 := by
    have hcast : ((z.re : ℝ) : ℂ) = algebraMap ℝ ℂ z.re := rfl
    rw [hcast, aeval_algebraMap_apply] at hz
    exact (algebraMap ℝ ℂ).injective (hz.trans (map_zero _).symm)
  have hre : z.re = 0 := (ramanujanTypePoly_real_root_iff hk hn z.re).mp heval_zero
  rw [← hz_re, hre, Complex.ofReal_zero]

/-- For $1 \le k$ and $2 \le n$, the root $0$ of `Papers.«arxiv-2306.10283».ramanujanTypePoly k n`
over $\mathbb{R}$ has multiplicity $2$. -/
theorem ramanujanTypePoly_rootMultiplicity_zero {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n) :
    (ramanujanTypePoly k n).rootMultiplicity 0 = 2 := by
  rw [rootMultiplicity_ramanujanTypePoly_eq (by omega), mul_zero]
  have hX2 :
      X ^ 2 * reducedRamanujanTypePoly k n = reducedRamanujanTypePoly k n * (X - C 0) ^ 2 := by
    rw [C_0, sub_zero, mul_comm]
  rw [hX2, rootMultiplicity_mul_X_sub_C_pow (reducedRamanujanTypePoly_ne_zero hk hn),
    rootMultiplicity_eq_zero
      ((reducedRamanujanTypePoly_roots_nonreal_unit_circle_simple hk hn).2.1 0),
    zero_add]

/-- For $1 \le k$ and $2 \le n$, the root $0$ of the complexified polynomial
`(Papers.«arxiv-2306.10283».ramanujanTypePoly k n).map (algebraMap ℝ ℂ)` has multiplicity $2$. -/
theorem ramanujanTypePoly_map_complex_rootMultiplicity_zero {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n) :
    ((ramanujanTypePoly k n).map (algebraMap ℝ ℂ)).rootMultiplicity 0 = 2 := by
  rw [rootMultiplicity_map_ramanujanTypePoly_eq (by omega), mul_zero]
  set Hℂ : ℂ[X] := (reducedRamanujanTypePoly k n).map (algebraMap ℝ ℂ)
  have hH0 : Hℂ ≠ 0 := Polynomial.map_ne_zero (reducedRamanujanTypePoly_ne_zero hk hn)
  have hnotRoot : ¬ Hℂ.IsRoot 0 := fun hr ↦
    ((reducedRamanujanTypePoly_roots_nonreal_unit_circle_simple hk hn).2.2 0
      (by rwa [IsRoot.def, eval_map_algebraMap] at hr)).1 Complex.zero_im
  have hX2 : X ^ 2 * Hℂ = Hℂ * (X - C 0) ^ 2 := by rw [C_0, sub_zero, mul_comm]
  rw [hX2, rootMultiplicity_mul_X_sub_C_pow hH0, rootMultiplicity_eq_zero hnotRoot, zero_add]

/-- For $1 \le k$ and $2 \le n$, every non-real complex root $z$ of
`Papers.«arxiv-2306.10283».ramanujanTypePoly k n` is simple and satisfies $\|z\| = 1 / n$. -/
theorem ramanujanTypePoly_nonreal_root_simple_and_norm {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n)
    {z : ℂ} (hz : (ramanujanTypePoly k n).aeval z = 0) (him : z.im ≠ 0) :
    ((ramanujanTypePoly k n).map (algebraMap ℝ ℂ)).rootMultiplicity z = 1 ∧
      ‖z‖ = 1 / (n : ℝ) := by
  have hn0 : n ≠ 0 := by omega
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  have hz0 : z ≠ 0 := fun h0 ↦ him (by rw [h0, Complex.zero_im])
  have hw : (reducedRamanujanTypePoly k n).aeval ((n : ℂ) * z) = 0 :=
    ((aeval_ramanujanTypePoly_eq_zero_iff hn0).mp hz).resolve_left hz0
  obtain ⟨_, hnorm_w, hrm_w⟩ :=
    (reducedRamanujanTypePoly_roots_nonreal_unit_circle_simple hk hn).2.2 ((n : ℂ) * z) hw
  refine ⟨?_, ?_⟩
  · rw [rootMultiplicity_map_ramanujanTypePoly_eq hn0 z]
    set Hℂ : ℂ[X] := (reducedRamanujanTypePoly k n).map (algebraMap ℝ ℂ)
    have hH0 : Hℂ ≠ 0 := Polynomial.map_ne_zero (reducedRamanujanTypePoly_ne_zero hk hn)
    have hX2_ne : (X ^ 2 : ℂ[X]) ≠ 0 := pow_ne_zero 2 X_ne_zero
    have hnotX2 : ¬ (X ^ 2 : ℂ[X]).IsRoot ((n : ℂ) * z) := by
      rw [IsRoot.def, eval_pow, eval_X, pow_eq_zero_iff (by decide : 2 ≠ 0)]
      exact mul_ne_zero hnC hz0
    rw [rootMultiplicity_mul (mul_ne_zero hX2_ne hH0), rootMultiplicity_eq_zero hnotX2, zero_add,
      hrm_w]
  · rw [norm_mul, Complex.norm_natCast] at hnorm_w
    field_simp [hnR]
    linarith

/-- Complete characterization of the real and non-real zeros of
`Papers.«arxiv-2306.10283».ramanujanTypePoly k n` for $1 \le k$ and $2 \le n$: $0$ is the unique
real root, has multiplicity $2$ over both $\mathbb{R}$ and $\mathbb{C}$, and every non-real complex
root is simple and lies on the circle $\|z\| = 1 / n$. -/
theorem ramanujanTypePoly_zeros {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n) :
    (∀ x : ℝ, (ramanujanTypePoly k n).IsRoot x ↔ x = 0) ∧
      (ramanujanTypePoly k n).rootMultiplicity 0 = 2 ∧
      ((ramanujanTypePoly k n).map (algebraMap ℝ ℂ)).rootMultiplicity 0 = 2 ∧
      ∀ z : ℂ, (ramanujanTypePoly k n).aeval z = 0 → z.im ≠ 0 →
        ((ramanujanTypePoly k n).map (algebraMap ℝ ℂ)).rootMultiplicity z = 1 ∧
          ‖z‖ = 1 / (n : ℝ) :=
  ⟨ramanujanTypePoly_real_root_iff hk hn,
    ramanujanTypePoly_rootMultiplicity_zero hk hn,
    ramanujanTypePoly_map_complex_rootMultiplicity_zero hk hn,
    fun _ hz him ↦ ramanujanTypePoly_nonreal_root_simple_and_norm hk hn hz him⟩

/-- For $1 \le k$ and $2 \le n$, `Papers.«arxiv-2306.10283».ramanujanTypePoly k n` has exactly
$2k - 2$ distinct non-real complex roots. -/
theorem card_nonreal_roots_ramanujanTypePoly {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n) :
    (((ramanujanTypePoly k n).map (algebraMap ℝ ℂ)).roots.toFinset.filter
      (fun z : ℂ ↦ z.im ≠ 0)).card = 2 * k - 2 := by
  classical
  have hn0 : n ≠ 0 := by omega
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  set P : ℂ[X] := (ramanujanTypePoly k n).map (algebraMap ℝ ℂ)
  set Hℂ : ℂ[X] := (reducedRamanujanTypePoly k n).map (algebraMap ℝ ℂ)
  have hP0 : P ≠ 0 := Polynomial.map_ne_zero (ramanujanTypePoly_ne_zero hk hn)
  have hH0 : Hℂ ≠ 0 := Polynomial.map_ne_zero (reducedRamanujanTypePoly_ne_zero hk hn)
  obtain ⟨hH_sep, _, hH_roots⟩ := reducedRamanujanTypePoly_roots_nonreal_unit_circle_simple hk hn
  have hbij :
      (P.roots.toFinset.filter (fun z : ℂ ↦ z.im ≠ 0)).card = Hℂ.roots.toFinset.card := by
    refine Finset.card_nbij' (fun z : ℂ ↦ (n : ℂ) * z) (fun w : ℂ ↦ w / (n : ℂ)) ?_ ?_ ?_ ?_
    · intro z hz
      rw [Finset.mem_coe, Finset.mem_filter, Multiset.mem_toFinset, mem_roots hP0, IsRoot.def,
        eval_map_algebraMap] at hz
      have hz0 : z ≠ 0 := fun h0 ↦ hz.2 (by rw [h0, Complex.zero_im])
      have hw := ((aeval_ramanujanTypePoly_eq_zero_iff hn0).mp hz.1).resolve_left hz0
      rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hH0, IsRoot.def, eval_map_algebraMap]
      exact hw
    · intro w hw
      rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hH0, IsRoot.def,
        eval_map_algebraMap] at hw
      have hw_im : w.im ≠ 0 := (hH_roots w hw).1
      rw [Finset.mem_coe, Finset.mem_filter, Multiset.mem_toFinset, mem_roots hP0, IsRoot.def,
        eval_map_algebraMap]
      refine ⟨(aeval_ramanujanTypePoly_eq_zero_iff hn0).mpr
        (Or.inr (by rwa [mul_div_cancel₀ w hnC])), ?_⟩
      have him_div : (w / (n : ℂ)).im = w.im / (n : ℝ) := by
        change (w / ((n : ℝ) : ℂ)).im = w.im / (n : ℝ)
        exact Complex.div_ofReal_im w (n : ℝ)
      rw [him_div]
      exact div_ne_zero hw_im hnR
    · intro z _
      exact mul_div_cancel_left₀ z hnC
    · intro w _
      exact mul_div_cancel₀ w hnC
  have hnodup : Hℂ.roots.Nodup :=
    (nodup_roots_iff_of_splits hH0 (IsAlgClosed.splits Hℂ)).mpr hH_sep
  have hcard_H : Hℂ.roots.card = 2 * k - 2 := by
    rw [splits_iff_card_roots.mp (IsAlgClosed.splits Hℂ),
      natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective,
      natDegree_reducedRamanujanTypePoly hk hn]
  rw [hbij, Multiset.toFinset_card_of_nodup hnodup, hcard_H]

/-- For $2 \le k$ and $2 \le n$, `Papers.«arxiv-2306.10283».ramanujanTypePoly k n` possesses at
least one non-real root, which is simple and has modulus $1 / n$. -/
theorem exists_nonreal_root_ramanujanTypePoly {k n : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n) :
    ∃ z : ℂ, (ramanujanTypePoly k n).aeval z = 0 ∧ z.im ≠ 0 ∧
      ((ramanujanTypePoly k n).map (algebraMap ℝ ℂ)).rootMultiplicity z = 1 ∧
      ‖z‖ = 1 / (n : ℝ) := by
  have hk1 : 1 ≤ k := by omega
  have hP0 : (ramanujanTypePoly k n).map (algebraMap ℝ ℂ) ≠ 0 :=
    Polynomial.map_ne_zero (ramanujanTypePoly_ne_zero hk1 hn)
  have hpos :
      0 < (((ramanujanTypePoly k n).map (algebraMap ℝ ℂ)).roots.toFinset.filter
        (fun z : ℂ ↦ z.im ≠ 0)).card := by
    rw [card_nonreal_roots_ramanujanTypePoly hk1 hn]
    omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_filter, Multiset.mem_toFinset, mem_roots hP0, IsRoot.def,
    eval_map_algebraMap] at hz
  obtain ⟨hrm, hnorm⟩ := ramanujanTypePoly_nonreal_root_simple_and_norm hk1 hn hz.1 hz.2
  exact ⟨z, hz.1, hz.2, hrm, hnorm⟩

end MainTheorem

section PrimeConjectureAndLalinRogers

/-- Resolution of the Chourasiya–Jamal–Maji conjecture: for every $1 \le k$ and prime $p$, $0$ is
the unique real root of `Papers.«arxiv-2306.10283».ramanujanTypePoly k p`, has multiplicity $2$,
and all non-real complex roots are simple and lie on the circle $\|z\| = 1 / p$. -/
theorem ramanujanTypePoly_zeros_prime {k p : ℕ} (hk : 1 ≤ k) (hp : p.Prime) :
    (∀ x : ℝ, (ramanujanTypePoly k p).IsRoot x ↔ x = 0) ∧
      (ramanujanTypePoly k p).rootMultiplicity 0 = 2 ∧
      ((ramanujanTypePoly k p).map (algebraMap ℝ ℂ)).rootMultiplicity 0 = 2 ∧
      ∀ z : ℂ, (ramanujanTypePoly k p).aeval z = 0 → z.im ≠ 0 →
        ((ramanujanTypePoly k p).map (algebraMap ℝ ℂ)).rootMultiplicity z = 1 ∧
          ‖z‖ = 1 / (p : ℝ) :=
  ramanujanTypePoly_zeros hk hp.two_le

/-- Factorization of the Lalin–Rogers polynomial `Papers.«arxiv-2306.10283».lalinRogersPoly k` as
$X^2 H_{k, 2}(X)$. -/
theorem lalinRogersPoly_eq_X_sq_mul_reducedRamanujanTypePoly (k : ℕ) :
    lalinRogersPoly k = X ^ 2 * reducedRamanujanTypePoly k 2 := by
  have hc := ramanujanTypePoly_comp_div_natCast (k := k) (n := 2) two_ne_zero
  rw [Nat.cast_ofNat] at hc
  exact (ramanujanTypePoly_two_comp_div_two k).symm.trans hc

/-- Zero characterization for the Lalin–Rogers polynomial
`Papers.«arxiv-2306.10283».lalinRogersPoly k` ($1 \le k$): $0$ is the unique real root, has
multiplicity $2$ over both $\mathbb{R}$ and $\mathbb{C}$, and every non-real complex root is
simple and lies on the unit circle $\|z\| = 1$. -/
theorem lalinRogersPoly_zeros {k : ℕ} (hk : 1 ≤ k) :
    (∀ x : ℝ, (lalinRogersPoly k).IsRoot x ↔ x = 0) ∧
      (lalinRogersPoly k).rootMultiplicity 0 = 2 ∧
      ((lalinRogersPoly k).map (algebraMap ℝ ℂ)).rootMultiplicity 0 = 2 ∧
      ∀ z : ℂ, (lalinRogersPoly k).aeval z = 0 → z.im ≠ 0 →
        ((lalinRogersPoly k).map (algebraMap ℝ ℂ)).rootMultiplicity z = 1 ∧
          ‖z‖ = 1 := by
  obtain ⟨_, hno_real, hH_roots⟩ :=
    reducedRamanujanTypePoly_roots_nonreal_unit_circle_simple hk (by decide : 2 ≤ 2)
  have hH_ne : reducedRamanujanTypePoly k 2 ≠ 0 :=
    reducedRamanujanTypePoly_ne_zero hk (by decide : 2 ≤ 2)
  set Hℂ : ℂ[X] := (reducedRamanujanTypePoly k 2).map (algebraMap ℝ ℂ)
  have hHℂ_ne : Hℂ ≠ 0 := Polynomial.map_ne_zero hH_ne
  refine ⟨fun x ↦ ?_, ?_, ?_, fun z hz him ↦ ?_⟩
  · rw [IsRoot.def, lalinRogersPoly_eq_X_sq_mul_reducedRamanujanTypePoly, eval_mul, eval_pow,
      eval_X, mul_eq_zero, or_iff_left (show (reducedRamanujanTypePoly k 2).eval x ≠ 0 from
        hno_real x), pow_eq_zero_iff (by decide : 2 ≠ 0)]
  · have hX2 :
        lalinRogersPoly k = reducedRamanujanTypePoly k 2 * (X - C 0) ^ 2 := by
      rw [lalinRogersPoly_eq_X_sq_mul_reducedRamanujanTypePoly, C_0, sub_zero, mul_comm]
    rw [hX2, rootMultiplicity_mul_X_sub_C_pow hH_ne, rootMultiplicity_eq_zero (hno_real 0),
      zero_add]
  · have hnot0 : ¬ Hℂ.IsRoot 0 := fun hr ↦
      (hH_roots 0 (by rwa [IsRoot.def, eval_map_algebraMap] at hr)).1 Complex.zero_im
    have hX2 :
        (lalinRogersPoly k).map (algebraMap ℝ ℂ) = Hℂ * (X - C 0) ^ 2 := by
      rw [lalinRogersPoly_eq_X_sq_mul_reducedRamanujanTypePoly, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_X, C_0, sub_zero, mul_comm]
    rw [hX2, rootMultiplicity_mul_X_sub_C_pow hHℂ_ne, rootMultiplicity_eq_zero hnot0, zero_add]
  · have hz0 : z ≠ 0 := fun h0 ↦ him (by rw [h0, Complex.zero_im])
    rw [lalinRogersPoly_eq_X_sq_mul_reducedRamanujanTypePoly, map_mul, map_pow, aeval_X,
      mul_eq_zero, pow_eq_zero_iff (by decide : 2 ≠ 0)] at hz
    have hHz : (reducedRamanujanTypePoly k 2).aeval z = 0 := hz.resolve_left hz0
    obtain ⟨_, hnorm, hrm⟩ := hH_roots z hHz
    have hmap : (lalinRogersPoly k).map (algebraMap ℝ ℂ) = X ^ 2 * Hℂ := by
      rw [lalinRogersPoly_eq_X_sq_mul_reducedRamanujanTypePoly, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_X]
    have hnotX2 : ¬ (X ^ 2 : ℂ[X]).IsRoot z := by
      rw [IsRoot.def, eval_pow, eval_X, pow_eq_zero_iff (by decide : 2 ≠ 0)]
      exact hz0
    rw [hmap, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 X_ne_zero) hHℂ_ne),
      rootMultiplicity_eq_zero hnotX2, zero_add, hrm]
    exact ⟨rfl, hnorm⟩

end PrimeConjectureAndLalinRogers

section ConcreteWitnesses

/-- Explicit closed form of `Papers.«arxiv-2306.10283».ramanujanTypePoly 2 3`:
$R_{5, 3}(X) = -6 X^4 - \frac{2}{3} X^2$. -/
theorem ramanujanTypePoly_two_three_eq :
    ramanujanTypePoly 2 3 = C (-6 : ℝ) * X ^ 4 - C (2 / 3 : ℝ) * X ^ 2 := by
  have hb4 : _root_.bernoulli 4 = -1 / 30 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_four]
  have hIcc : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
  rw [ramanujanTypePoly_def, hIcc, Finset.sum_pair (by decide)]
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, Nat.factorial, Nat.cast_ofNat]
  rw [bernoulli_two, hb4]
  simp only [mul_pow, ← C_pow, ← mul_assoc, ← C_mul]
  rw [show C (-6 : ℝ) * X ^ 4 - C (2 / 3 : ℝ) * X ^ 2 =
      C (-6 : ℝ) * X ^ 4 + C (-2 / 3 : ℝ) * X ^ 2 by
    rw [sub_eq_add_neg, ← neg_mul, ← C_neg, neg_div]]
  congr 2 <;> norm_num

/-- Explicit root witness for `Papers.«arxiv-2306.10283».ramanujanTypePoly 2 3`: $0$ is the unique
real root and has multiplicity $2$ over $\mathbb{R}$ and $\mathbb{C}$, while $\mathrm{i} / 3$
and $-\mathrm{i} / 3$ are simple non-real roots of norm $1 / 3$. -/
theorem ramanujanTypePoly_two_three_roots_witness :
    (∀ x : ℝ, (ramanujanTypePoly 2 3).IsRoot x ↔ x = 0) ∧
      (ramanujanTypePoly 2 3).rootMultiplicity 0 = 2 ∧
      ((ramanujanTypePoly 2 3).map (algebraMap ℝ ℂ)).rootMultiplicity 0 = 2 ∧
      (ramanujanTypePoly 2 3).aeval (Complex.I / 3) = 0 ∧
      (Complex.I / 3).im ≠ 0 ∧
      ((ramanujanTypePoly 2 3).map (algebraMap ℝ ℂ)).rootMultiplicity (Complex.I / 3) = 1 ∧
      ‖(Complex.I / 3 : ℂ)‖ = 1 / 3 ∧
      (ramanujanTypePoly 2 3).aeval (-Complex.I / 3) = 0 ∧
      (-Complex.I / 3).im ≠ 0 ∧
      ((ramanujanTypePoly 2 3).map (algebraMap ℝ ℂ)).rootMultiplicity (-Complex.I / 3) = 1 ∧
      ‖(-Complex.I / 3 : ℂ)‖ = 1 / 3 := by
  obtain ⟨hreal, hrm0_R, hrm0_C, hnonreal⟩ :=
    ramanujanTypePoly_zeros (k := 2) (n := 3) (by decide) (by decide)
  have haeval_pos : (ramanujanTypePoly 2 3).aeval (Complex.I / 3) = 0 := by
    rw [ramanujanTypePoly_two_three_eq, map_sub, map_mul, aeval_C, map_pow, aeval_X, map_mul,
      aeval_C, map_pow, aeval_X]
    change ((-6 : ℝ) : ℂ) * (Complex.I / 3) ^ 4 - ((2 / 3 : ℝ) : ℂ) * (Complex.I / 3) ^ 2 = 0
    push_cast
    rw [div_pow, div_pow, show Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 by ring, Complex.I_sq]
    norm_num
  have haeval_neg : (ramanujanTypePoly 2 3).aeval (-Complex.I / 3) = 0 := by
    rw [ramanujanTypePoly_two_three_eq, map_sub, map_mul, aeval_C, map_pow, aeval_X, map_mul,
      aeval_C, map_pow, aeval_X]
    change ((-6 : ℝ) : ℂ) * (-Complex.I / 3) ^ 4 - ((2 / 3 : ℝ) : ℂ) * (-Complex.I / 3) ^ 2 = 0
    push_cast
    rw [show (-Complex.I / 3 : ℂ) ^ 2 = (Complex.I / 3) ^ 2 by ring,
      show (-Complex.I / 3 : ℂ) ^ 4 = ((Complex.I / 3) ^ 2) ^ 2 by ring,
      div_pow, Complex.I_sq]
    norm_num
  have him_pos : (Complex.I / 3).im ≠ 0 := by
    have h : (Complex.I / (3 : ℂ)).im = 1 / 3 := by simp
    rw [h]
    norm_num
  have him_neg : (-Complex.I / 3).im ≠ 0 := by
    have h : (-Complex.I / (3 : ℂ)).im = -1 / 3 := by simp [neg_div]
    rw [h]
    norm_num
  obtain ⟨hrm_pos, hnorm_pos⟩ := hnonreal (Complex.I / 3) haeval_pos him_pos
  obtain ⟨hrm_neg, hnorm_neg⟩ := hnonreal (-Complex.I / 3) haeval_neg him_neg
  rw [Nat.cast_ofNat] at hnorm_pos hnorm_neg
  exact ⟨hreal, hrm0_R, hrm0_C, haeval_pos, him_pos, hrm_pos, hnorm_pos,
    haeval_neg, him_neg, hrm_neg, hnorm_neg⟩

/-- Intended-domain prime witness at $(k, n) = (5, 7)$: $7$ is prime, $R_{11, 7}$ has degree $10$,
both `prop33ConstInf 5 7` and `prop33SchinzelInf 5 7` strictly exceed $|A_4|$, and $R_{11, 7}$ has
unique real root $0$ of multiplicity $2$ together with $8$ distinct simple non-real roots on the
circle $\|z\| = 1 / 7$. -/
theorem ramanujanTypePoly_five_seven_witness :
    Nat.Prime 7 ∧
      (ramanujanTypePoly 5 7).natDegree = 10 ∧
      |ramanujanTypeCoeff 5 7 4| < prop33ConstInf 5 7 ∧
      |ramanujanTypeCoeff 5 7 4| < prop33SchinzelInf 5 7 ∧
      (∀ x : ℝ, (ramanujanTypePoly 5 7).IsRoot x ↔ x = 0) ∧
      (ramanujanTypePoly 5 7).rootMultiplicity 0 = 2 ∧
      ((ramanujanTypePoly 5 7).map (algebraMap ℝ ℂ)).rootMultiplicity 0 = 2 ∧
      (((ramanujanTypePoly 5 7).map (algebraMap ℝ ℂ)).roots.toFinset.filter
        (fun z : ℂ ↦ z.im ≠ 0)).card = 8 ∧
      ∀ z : ℂ, (ramanujanTypePoly 5 7).aeval z = 0 → z.im ≠ 0 →
        ((ramanujanTypePoly 5 7).map (algebraMap ℝ ℂ)).rootMultiplicity z = 1 ∧
          ‖z‖ = 1 / 7 := by
  obtain ⟨hp7, hconst, hschinzel⟩ := erratum_prop3_3_counterexample_prime
  obtain ⟨hreal, hrm0_R, hrm0_C, hnonreal⟩ := ramanujanTypePoly_zeros_prime (by decide : 1 ≤ 5) hp7
  have hdeg : (ramanujanTypePoly 5 7).natDegree = 10 :=
    natDegree_ramanujanTypePoly (k := 5) (n := 7) (by decide) (by decide)
  have hcard :
      (((ramanujanTypePoly 5 7).map (algebraMap ℝ ℂ)).roots.toFinset.filter
        (fun z : ℂ ↦ z.im ≠ 0)).card = 8 :=
    card_nonreal_roots_ramanujanTypePoly (k := 5) (n := 7) (by decide) (by decide)
  refine ⟨hp7, hdeg, hconst, hschinzel, hreal, hrm0_R, hrm0_C, hcard, fun z hz him ↦ ?_⟩
  obtain ⟨hrm, hnorm⟩ := hnonreal z hz him
  rw [Nat.cast_ofNat] at hnorm
  exact ⟨hrm, hnorm⟩

/-- Joint standing-hypothesis non-vacuity witness for
`Papers.«arxiv-2306.10283».ramanujanTypePoly_zeros` ($1 \le k$, $2 \le n$) and
`Papers.«arxiv-2306.10283».ramanujanTypePoly_zeros_prime` ($1 \le k$, $p$ prime), realized at
$(k, n) = (2, 3)$ and $(k, p) = (5, 7)$ with nonvanishing `ramanujanTypePoly` and positive degree
$2k > 0$. -/
theorem ramanujanTypePoly_standing_hypotheses_witness :
    (∃ k n : ℕ,
      1 ≤ k ∧ 2 ≤ n ∧ ramanujanTypePoly k n ≠ 0 ∧
        (ramanujanTypePoly k n).natDegree = 2 * k ∧ 0 < 2 * k) ∧
      (∃ k p : ℕ,
        1 ≤ k ∧ Nat.Prime p ∧ ramanujanTypePoly k p ≠ 0 ∧
          (ramanujanTypePoly k p).natDegree = 2 * k ∧ 0 < 2 * k) := by
  refine ⟨⟨2, 3, by decide, by decide, ?_, ?_, by decide⟩,
    ⟨5, 7, by decide, by decide, ?_, ?_, by decide⟩⟩
  · exact ramanujanTypePoly_ne_zero (by decide) (by decide)
  · exact natDegree_ramanujanTypePoly (by decide) (by decide)
  · exact ramanujanTypePoly_ne_zero (by decide) (by decide)
  · exact natDegree_ramanujanTypePoly (by decide) (by decide)

end ConcreteWitnesses

end Papers.arxiv_2306_10283
