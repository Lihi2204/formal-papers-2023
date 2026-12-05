module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: M. M. Chernyavskij, A. V. Lebedev, and
Yu. V. Trubnikov, "Hadamard and Vandermonde determinants and
Bernoulli-Euler-Lagrange-Aitken-Nikiporets type numerical method for roots of polynomials",
arXiv:2303.13142 (v1), https://arxiv.org/abs/2303.13142v1. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2303_13142/README.md.
-/

public import Papers.arxiv_2303_13142.TiedModuliCriteria

import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Explicit Degree-9 Tied-Moduli Counterexamples for Hadamard Determinant Ratios

This module constructs explicit degree-`9` simple-root complex polynomials whose sixth-order
consecutive Taylor and Laurent Hadamard determinant ratios converge to nonzero limits despite a
modulus tie across the boundary index (`‖z 5‖ = ‖z 6‖` in the Taylor setting, and `‖z 2‖ = ‖z 3‖`
in the reciprocal Laurent setting).

The construction places four simple roots `z₁, z₂, z₃, z₄` inside the open unit disk (as the
roots of an explicit real quartic factored via Ferrari's resolvent and the intermediate value
theorem) and five simple roots at the fifth roots of unity `ζ₅^j` (`j = 0, ..., 4`). For `r = 6`,
the ten minimum-modulus 6-element root subsets split into five cyclotomic rays `W₀ · ζ₅^d`; the
auxiliary quartic evaluates at `ζ₅^j` so that the Vandermonde-squared weights cancel identically on
every non-trivial ray `d ≠ 0` while remaining nonzero (`-25 · K`) at `d = 0`. All results are
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2303_13142.exists_counterexample_theorem3_tied_moduli`: explicit degree-`9`
  simple-root polynomial with `‖z 5‖ = ‖z 6‖` whose order-`6` Taylor Hadamard determinant ratio
  converges to a nonzero limit.
* `Papers.arxiv_2303_13142.not_theorem3_tied_moduli`: universal refutation of the tied-modulus
  non-convergence statement `\ref{t-3}` (`main.tex:522-525`) under all standing hypotheses.
* `Papers.arxiv_2303_13142.exists_counterexample_theorem6_tied_moduli`: reciprocal-dual
  degree-`9` simple-root polynomial with `‖z 2‖ = ‖z 3‖` whose order-`6` Laurent Hadamard
  determinant ratio converges to a nonzero limit.
* `Papers.arxiv_2303_13142.not_theorem6_tied_moduli`: universal refutation of the tied-modulus
  non-convergence statement `\ref{t-3'}` (`main.tex:855-858`) under all standing hypotheses.

## Source correspondence (`arXiv:2303.13142v1`, `main.tex`)

* `\ref{t-3}` (`main.tex:522-600`, `main.tex:522-525`):
  `Papers.arxiv_2303_13142.exists_counterexample_theorem3_tied_moduli`,
  `Papers.arxiv_2303_13142.not_theorem3_tied_moduli`.
* `\ref{t-3'}` (`main.tex:855-860`, `main.tex:855-858`):
  `Papers.arxiv_2303_13142.exists_counterexample_theorem6_tied_moduli`,
  `Papers.arxiv_2303_13142.not_theorem6_tied_moduli`.

## Formalization notes

In `arXiv:2303.13142v1`, `\ref{t-3}` (`main.tex:522-600`) and `\ref{t-3'}` (`main.tex:855-860`)
state that tied boundary root moduli preclude convergence of the consecutive order-`r` Taylor and
Laurent Hadamard determinant ratios. While that conclusion holds in all two-root and pure-circle
tied-modulus regimes (formalized in `Papers/arxiv_2303_13142/TiedModuli.lean`), the two degree-`9`
constructions here show that when four interior roots interact with five equal-modulus roots on a
circle, Vandermonde-squared weights on the competing equal-modulus product rays can cancel
algebraically and leave a unique surviving extremal product, yielding genuine ratio convergence.
-/

public section

namespace Papers.arxiv_2303_13142

open Filter Polynomial
open scoped Topology

private noncomputable def ζ5 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 5)

private theorem isPrim_ζ5 : IsPrimitiveRoot ζ5 5 := Complex.isPrimitiveRoot_exp 5 (by norm_num)

private theorem ζ5_geom_sum : 1 + ζ5 + ζ5 ^ 2 + ζ5 ^ 3 + ζ5 ^ 4 = 0 := by
  have h := isPrim_ζ5.geom_sum_eq_zero (by norm_num : 1 < 5)
  norm_num [Finset.sum_range_succ] at h; exact h

private theorem ζ5_pow_mod (n : ℕ) : ζ5 ^ n = ζ5 ^ (n % 5) := by
  conv_lhs => rw [← Nat.div_add_mod n 5]
  rw [pow_add, pow_mul, isPrim_ζ5.pow_eq_one, one_pow, one_mul]

private theorem norm_ζ5_pow (n : ℕ) : ‖ζ5 ^ n‖ = 1 := by
  have h1 : ζ5 = Complex.exp (((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I) := by
    dsimp [ζ5]; push_cast; ring_nf
  rw [norm_pow, h1, Complex.norm_exp_ofReal_mul_I, one_pow]

private noncomputable def rFive : ℝ := 1 + 4 * ζ5.re
private noncomputable def alphaConst : ℝ := 2 * (ζ5.im + (ζ5 ^ 2).im)
private noncomputable def betaConst : ℝ := 2 * (ζ5.im - (ζ5 ^ 2).im)

private theorem cyclotomic_constants_props :
    (alphaConst : ℂ) = -Complex.I * ((ζ5 - ζ5 ^ 4) + (ζ5 ^ 2 - ζ5 ^ 3)) ∧
      (betaConst : ℂ) = -Complex.I * ((ζ5 - ζ5 ^ 4) - (ζ5 ^ 2 - ζ5 ^ 3)) ∧
      (3077 / 1000 : ℝ) < alphaConst ∧ alphaConst < 3078 / 1000 ∧
      (726 / 1000 : ℝ) < betaConst ∧ betaConst < 727 / 1000 := by
  have hpi := Real.pi_pos
  have hζ1 : ζ5 = Complex.exp (((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I) := by
    dsimp [ζ5]; push_cast; ring_nf
  have hζ2 : ζ5 ^ 2 = Complex.exp (((4 * Real.pi / 5 : ℝ) : ℂ) * Complex.I) := by
    rw [hζ1, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hz1_re : ζ5.re = Real.cos (2 * Real.pi / 5) := by
    rw [hζ1, Complex.exp_ofReal_mul_I_re]
  have hz1_im : ζ5.im = Real.sin (2 * Real.pi / 5) := by
    rw [hζ1, Complex.exp_ofReal_mul_I_im]
  have hz2_im : (ζ5 ^ 2).im = Real.sin (4 * Real.pi / 5) := by
    rw [hζ2, Complex.exp_ofReal_mul_I_im]
  have hr_pos : 0 < rFive := by
    have := Real.cos_pos_of_mem_Ioo (x := 2 * Real.pi / 5) ⟨by linarith, by linarith⟩
    dsimp [rFive]; rw [hz1_re]; linarith
  have ha_pos : 0 < alphaConst := by
    have := Real.sin_pos_of_pos_of_lt_pi (x := 2 * Real.pi / 5) (by linarith) (by linarith)
    have := Real.sin_pos_of_pos_of_lt_pi (x := 4 * Real.pi / 5) (by linarith) (by linarith)
    dsimp [alphaConst]; rw [hz1_im, hz2_im]; linarith
  have hb_pos : 0 < betaConst := by
    have := Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith : -(Real.pi / 2) ≤ Real.pi / 5)
      (by linarith : 2 * Real.pi / 5 ≤ Real.pi / 2)
      (by linarith : Real.pi / 5 < 2 * Real.pi / 5)
    rw [← Real.sin_pi_sub, show Real.pi - Real.pi / 5 = 4 * Real.pi / 5 by ring] at this
    dsimp [betaConst]; rw [hz1_im, hz2_im]; linarith
  have hconj1 : starRingEnd ℂ ζ5 = ζ5 ^ 4 :=
    mul_left_cancel₀ (isPrim_ζ5.ne_zero (by norm_num))
      (by rw [Complex.mul_conj', show ‖ζ5‖ = 1 from by simpa using norm_ζ5_pow 1]; norm_num
          rw [← pow_succ', isPrim_ζ5.pow_eq_one])
  have hconj2 : starRingEnd ℂ (ζ5 ^ 2) = ζ5 ^ 3 := by
    rw [map_pow, hconj1, ← pow_mul, show (4 * 2 : ℕ) = 5 + 3 by rfl, pow_add,
      isPrim_ζ5.pow_eq_one, one_mul]
  have hr_c : (rFive : ℂ) = 1 + 2 * (ζ5 + ζ5 ^ 4) := by
    rw [show ζ5 + ζ5 ^ 4 = (2 * ζ5.re : ℂ) by rw [← hconj1, Complex.add_conj]; push_cast; ring]
    dsimp [rFive]; push_cast; ring
  have hsub1 : ζ5 - ζ5 ^ 4 = (2 * ζ5.im : ℂ) * Complex.I := by
    rw [← hconj1, Complex.sub_conj]; push_cast; ring
  have hsub2 : ζ5 ^ 2 - ζ5 ^ 3 = (2 * (ζ5 ^ 2).im : ℂ) * Complex.I := by
    rw [← hconj2, Complex.sub_conj]; push_cast; ring
  have ha_c : (alphaConst : ℂ) = -Complex.I * ((ζ5 - ζ5 ^ 4) + (ζ5 ^ 2 - ζ5 ^ 3)) := by
    rw [hsub1, hsub2]; dsimp [alphaConst]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  have hb_c : (betaConst : ℂ) = -Complex.I * ((ζ5 - ζ5 ^ 4) - (ζ5 ^ 2 - ζ5 ^ 3)) := by
    rw [hsub1, hsub2]; dsimp [betaConst]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  have hsum := ζ5_geom_sum
  have hIsq : ∀ w : ℂ, (-Complex.I * w) ^ 2 = -(w ^ 2) := fun w ↦ by
    ring_nf; rw [Complex.I_sq]; ring
  have hr_sq : rFive ^ 2 = 5 := by
    exact_mod_cast (show ((rFive : ℂ)) ^ 2 = 5 by
      rw [hr_c]; linear_combination (-4 + 8 * ζ5 - 4 * ζ5 ^ 3 + 4 * ζ5 ^ 4) * hsum)
  have ha_sq : alphaConst ^ 2 = 5 + 2 * rFive := by
    exact_mod_cast (show ((alphaConst : ℂ)) ^ 2 = 5 + 2 * (rFive : ℂ) by
      rw [ha_c, hr_c, hIsq]
      linear_combination (-7 + 3 * ζ5 + 3 * ζ5 ^ 2 - ζ5 ^ 3 - ζ5 ^ 4) * hsum)
  have hb_sq : betaConst ^ 2 = 5 - 2 * rFive := by
    exact_mod_cast (show ((betaConst : ℂ)) ^ 2 = 5 - 2 * (rFive : ℂ) by
      rw [hb_c, hr_c, hIsq]
      linear_combination (-3 + 7 * ζ5 - 5 * ζ5 ^ 2 + 3 * ζ5 ^ 3 - ζ5 ^ 4) * hsum)
  have hr_lo : (22360 / 10000 : ℝ) < rFive := by nlinarith only [hr_pos, hr_sq]
  have hr_hi : rFive < 22364 / 10000 := by nlinarith only [hr_pos, hr_sq]
  refine ⟨ha_c, hb_c, ?_, ?_, ?_, ?_⟩ <;>
    nlinarith only [ha_pos, hb_pos, ha_sq, hb_sq, hr_lo, hr_hi]

private noncomputable def vTarget : Fin 5 → ℂ :=
  ![1, -Complex.I * (1 + ζ5), Complex.I * (1 + ζ5 ^ 2),
    -Complex.I * (1 + ζ5 ^ 3), Complex.I * (1 + ζ5 ^ 4)]

private noncomputable def auxQuartic : ℂ[X] :=
  C (((1 + betaConst) / 5 : ℝ) : ℂ) + C (((1 - betaConst) / 5 : ℝ) : ℂ) * X +
    C (((1 - alphaConst - betaConst) / 5 : ℝ) : ℂ) * X ^ 2 + C ((1 / 5 : ℝ) : ℂ) * X ^ 3 +
    C (((1 + alphaConst + betaConst) / 5 : ℝ) : ℂ) * X ^ 4

private theorem auxQuartic_eval_ζ5 (j : Fin 5) :
    auxQuartic.eval (ζ5 ^ (j : ℕ)) = vTarget j := by
  obtain ⟨ha_c, hb_c, _, _, _, _⟩ := cyclotomic_constants_props; have hsum := ζ5_geom_sum
  simp only [auxQuartic, eval_add, eval_mul, eval_pow, eval_X, eval_C, ← pow_mul]
  rw [ζ5_pow_mod (j * 2), ζ5_pow_mod (j * 3), ζ5_pow_mod (j * 4)]; push_cast; rw [ha_c, hb_c]
  fin_cases j <;> simp only [vTarget] <;> norm_num
  · ring
  · linear_combination ((1 / 5 : ℂ) + Complex.I - (1 / 5) * Complex.I * ζ5 -
      (2 / 5) * Complex.I * ζ5 ^ 2 - (2 / 5) * Complex.I * ζ5 ^ 3 +
      (2 / 5) * Complex.I * ζ5 ^ 4) * hsum
  · linear_combination ((1 / 5 : ℂ) - Complex.I + (4 / 5) * Complex.I * ζ5 -
      (3 / 5) * Complex.I * ζ5 ^ 2 + (4 / 5) * Complex.I * ζ5 ^ 3 -
      (2 / 5) * Complex.I * ζ5 ^ 4) * hsum
  · linear_combination ((1 / 5 : ℂ) + Complex.I - (6 / 5) * Complex.I * ζ5 +
      (4 / 5) * Complex.I * ζ5 ^ 2 - (1 / 5) * Complex.I * ζ5 ^ 3) * hsum
  · linear_combination ((1 / 5 : ℂ) - Complex.I + (4 / 5) * Complex.I * ζ5 -
      (1 / 5) * Complex.I * ζ5 ^ 4) * hsum

private theorem fifthRoot_pair_weight_sum (d : Fin 5) :
    (∑ p ∈ (Finset.univ : Finset (Fin 5 × Fin 5)).filter
        (fun p ↦ p.1 < p.2 ∧ ((p.1 : ℕ) + (p.2 : ℕ)) % 5 = (d : ℕ)),
      vTarget p.1 ^ 2 * vTarget p.2 ^ 2 * (ζ5 ^ (p.2 : ℕ) - ζ5 ^ (p.1 : ℕ)) ^ 2) =
      if (d : ℕ) = 0 then -25 else 0 := by
  let vsq : Fin 5 → ℂ :=
    ![1, -(1 + ζ5) ^ 2, -(1 + ζ5 ^ 2) ^ 2, -(1 + ζ5 ^ 3) ^ 2, -(1 + ζ5 ^ 4) ^ 2]
  have hvsq : ∀ a : Fin 5, vTarget a ^ 2 = vsq a := fun a ↦ by
    fin_cases a <;> dsimp [vTarget, vsq] <;> [ring; skip; skip; skip; skip] <;>
      ring_nf <;> rw [Complex.I_sq] <;> ring
  simp_rw [hvsq, Finset.sum_filter, Fintype.sum_prod_type]
  have hsum := ζ5_geom_sum
  fin_cases d <;>
    simp only [Fin.sum_univ_five, Fin.isValue, Fin.lt_def, Fin.val_zero, Fin.val_one,
      Fin.val_two, vsq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four] <;> norm_num
  · linear_combination (25 - 25 * ζ5 + ζ5 ^ 2 + ζ5 ^ 3 + 19 * ζ5 ^ 5 - 20 * ζ5 ^ 6 +
      3 * ζ5 ^ 8 + 5 * ζ5 ^ 10 - 6 * ζ5 ^ 11 + ζ5 ^ 13 + ζ5 ^ 14) * hsum
  · linear_combination (-1 + ζ5 + 2 * ζ5 ^ 2 - 2 * ζ5 ^ 3 - ζ5 ^ 5 + ζ5 ^ 6 + 2 * ζ5 ^ 7 -
      2 * ζ5 ^ 8 - ζ5 ^ 10 + ζ5 ^ 11 - ζ5 ^ 15 + ζ5 ^ 16) * hsum
  · linear_combination (-1 + ζ5 + 2 * ζ5 ^ 4 - 3 * ζ5 ^ 5 + 2 * ζ5 ^ 6 - 3 * ζ5 ^ 7 +
      2 * ζ5 ^ 8 + 4 * ζ5 ^ 9 - 7 * ζ5 ^ 10 + 2 * ζ5 ^ 11 + 2 * ζ5 ^ 12 + ζ5 ^ 13 -
      4 * ζ5 ^ 14 + ζ5 ^ 15 + 3 * ζ5 ^ 16 - 3 * ζ5 ^ 17 + ζ5 ^ 18) * hsum
  · linear_combination (-1 + ζ5 + ζ5 ^ 2 - ζ5 ^ 3 - ζ5 ^ 5 + ζ5 ^ 6 + ζ5 ^ 7 - ζ5 ^ 8) * hsum
  · linear_combination (-1 + ζ5 + ζ5 ^ 2 + ζ5 ^ 3 - 3 * ζ5 ^ 4 - 2 * ζ5 ^ 5 + 6 * ζ5 ^ 6 -
      2 * ζ5 ^ 7 - 3 * ζ5 ^ 8 + ζ5 ^ 9 + ζ5 ^ 10 + ζ5 ^ 11 - ζ5 ^ 12) * hsum

private theorem complex_quad_pair {u v : ℝ} (hdisc : u ^ 2 < 4 * v) :
    ∃ z₁ z₂ : ℂ, z₁ ≠ z₂ ∧ ‖z₁‖ ^ 2 = v ∧ ‖z₂‖ ^ 2 = v ∧
      ∀ w : ℂ, (w - z₁) * (w - z₂) = w ^ 2 + (u : ℂ) * w + (v : ℂ) := by
  let s := Real.sqrt (4 * v - u ^ 2); have hpos : 0 < 4 * v - u ^ 2 := sub_pos.mpr hdisc
  have hsq : s ^ 2 = 4 * v - u ^ 2 := Real.sq_sqrt hpos.le
  let z₁ : ℂ := ((-u / 2 : ℝ) : ℂ) + ((-s / 2 : ℝ) : ℂ) * Complex.I
  let z₂ : ℂ := ((-u / 2 : ℝ) : ℂ) + ((s / 2 : ℝ) : ℂ) * Complex.I
  have hnorm : ∀ t : ℝ, ‖((-u / 2 : ℝ) : ℂ) + ((t : ℝ) : ℂ) * Complex.I‖ ^ 2 =
      (-u / 2) ^ 2 + t ^ 2 := fun t ↦ by
    have h := Complex.mul_conj' (((-u / 2 : ℝ) : ℂ) + ((t : ℝ) : ℂ) * Complex.I)
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I] at h
    have h2 : ((((-u / 2 : ℝ) : ℂ) + ((t : ℝ) : ℂ) * Complex.I) *
        (((-u / 2 : ℝ) : ℂ) + ((t : ℝ) : ℂ) * -Complex.I)) =
        (((-u / 2) ^ 2 + t ^ 2 : ℝ) : ℂ) := by push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [h2] at h; exact_mod_cast h.symm
  refine ⟨z₁, z₂, fun heq ↦ ?_, ?_, ?_, fun w ↦ ?_⟩
  · have him := congrArg Complex.im heq
    simp only [z₁, z₂, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im] at him; linarith only [him, Real.sqrt_pos.mpr hpos]
  · rw [hnorm (-s / 2)]; nlinarith only [hsq]
  · rw [hnorm (s / 2)]; nlinarith only [hsq]
  · have hsc : (s : ℂ) ^ 2 = 4 * (v : ℂ) - (u : ℂ) ^ 2 := by exact_mod_cast hsq
    dsimp only [z₁, z₂]; push_cast; ring_nf; rw [Complex.I_sq]
    linear_combination (1 / 4 : ℂ) * hsc

private theorem auxQuartic_ferrari_roots :
    ∃ z₁ z₂ z₃ z₄ : ℂ,
      z₁ ≠ z₂ ∧ z₃ ≠ z₄ ∧ 0 < ‖z₁‖ ∧ ‖z₁‖ = ‖z₂‖ ∧ ‖z₂‖ < ‖z₃‖ ∧ ‖z₃‖ = ‖z₄‖ ∧ ‖z₄‖ < 1 ∧
        ∀ w : ℂ, (w - z₁) * (w - z₂) * (w - z₃) * (w - z₄) =
          auxQuartic.eval w / (((1 + alphaConst + betaConst) / 5 : ℝ) : ℂ) := by
  obtain ⟨_, _, ha_lo, ha_hi, hb_lo, hb_hi⟩ := cyclotomic_constants_props
  let c₀ := 1 + betaConst; let c₁ := 1 - betaConst
  let c₂ := 1 - alphaConst - betaConst; let c₄ := 1 + alphaConst + betaConst
  have hc₄ : 4803 / 1000 < c₄ ∧ c₄ < 4805 / 1000 :=
    ⟨by dsimp [c₄]; linarith only [ha_lo, hb_lo], by dsimp [c₄]; linarith only [ha_hi, hb_hi]⟩
  have hc₀ : 1726 / 1000 < c₀ ∧ c₀ < 1727 / 1000 :=
    ⟨by dsimp [c₀]; linarith only [hb_lo], by dsimp [c₀]; linarith only [hb_hi]⟩
  have hc₁ : 273 / 1000 < c₁ ∧ c₁ < 274 / 1000 :=
    ⟨by dsimp [c₁]; linarith only [hb_hi], by dsimp [c₁]; linarith only [hb_lo]⟩
  have hc₂ : -2805 / 1000 < c₂ ∧ c₂ < -2803 / 1000 :=
    ⟨by dsimp [c₂]; linarith only [ha_hi, hb_hi], by dsimp [c₂]; linarith only [ha_lo, hb_lo]⟩
  let G : ℝ → ℝ := fun v ↦
    let D := c₀ - c₄ * v ^ 2
    D ^ 2 * (c₄ * v ^ 2 + c₀ - c₂ * v) + v ^ 2 * (c₁ - v) * (D - c₄ * v * (c₁ - v))
  have hG_lo : 0 ≤ G (14 / 25) := by
    dsimp only [G]
    have hD : 219 / 1000 < c₀ - c₄ * (14 / 25) ^ 2 ∧ c₀ - c₄ * (14 / 25) ^ 2 < 221 / 1000 :=
      ⟨by nlinarith only [hc₀.1, hc₄.2], by nlinarith only [hc₀.2, hc₄.1]⟩
    have hL1 : 48 / 10 < c₄ * (14 / 25) ^ 2 + c₀ - c₂ * (14 / 25) := by
      nlinarith only [hc₀.1, hc₂.2, hc₄.1]
    have hL3 : 285 / 1000 < 14 / 25 - c₁ ∧ 14 / 25 - c₁ < 288 / 1000 :=
      ⟨by linarith only [hc₁.2], by linarith only [hc₁.1]⟩
    have hL2 : 0 < c₀ - c₄ * (14 / 25) ^ 2 - c₄ * (14 / 25) * (c₁ - 14 / 25) ∧
        c₀ - c₄ * (14 / 25) ^ 2 - c₄ * (14 / 25) * (c₁ - 14 / 25) < 1 :=
      ⟨by nlinarith only [hD.1, hc₄.1, hL3.1],
       by nlinarith only [hD.2, hc₄.1, hc₄.2, hL3.1, hL3.2]⟩
    have hDsq : (219 / 1000) ^ 2 < (c₀ - c₄ * (14 / 25) ^ 2) ^ 2 := by nlinarith only [hD.1]
    nlinarith only [hDsq, hL1, hL3.1, hL3.2, hL2.1, hL2.2]
  have hG_hi : G (72 / 125) ≤ 0 := by
    dsimp only [G]
    have hD : 131 / 1000 < c₀ - c₄ * (72 / 125) ^ 2 ∧ c₀ - c₄ * (72 / 125) ^ 2 < 134 / 1000 :=
      ⟨by nlinarith only [hc₀.1, hc₄.2], by nlinarith only [hc₀.2, hc₄.1]⟩
    have hL1 : 0 < c₄ * (72 / 125) ^ 2 + c₀ - c₂ * (72 / 125) ∧
        c₄ * (72 / 125) ^ 2 + c₀ - c₂ * (72 / 125) < 5 :=
      ⟨by nlinarith only [hc₀.1, hc₂.2, hc₄.1], by nlinarith only [hc₀.2, hc₂.1, hc₄.2]⟩
    have hL3 : 302 / 1000 < 72 / 125 - c₁ := by linarith only [hc₁.2]
    have hL2 : 965 / 1000 < c₀ - c₄ * (72 / 125) ^ 2 - c₄ * (72 / 125) * (c₁ - 72 / 125) := by
      nlinarith only [hD.1, hc₄.1, hL3]
    have hDsq : (c₀ - c₄ * (72 / 125) ^ 2) ^ 2 < (134 / 1000) ^ 2 := by
      nlinarith only [hD.1, hD.2]
    nlinarith only [hDsq, hL1.1, hL1.2, hL3, hL2]
  obtain ⟨v₁, ⟨hv₁_lo, hv₁_hi⟩, hv₁_zero⟩ :=
    intermediate_value_Icc' (by norm_num : (14 / 25 : ℝ) ≤ 72 / 125)
      (by dsimp only [G]; fun_prop) ⟨hG_hi, hG_lo⟩
  have hv₁_pos : 0 < v₁ := by linarith only [hv₁_lo]
  have hv₁_sq_hi : v₁ ^ 2 ≤ (72 / 125) ^ 2 := by nlinarith only [hv₁_lo, hv₁_hi]
  let D := c₀ - c₄ * v₁ ^ 2
  have hD_lo : 131 / 1000 < D := by dsimp [D]; nlinarith only [hc₀.1, hc₄.2, hv₁_sq_hi]
  let v₂ := c₀ / (c₄ * v₁); let u₁ := v₁ * (c₁ - v₁) / D; let u₂ := 1 / c₄ - u₁
  have hv₂ : 62 / 100 < v₂ ∧ v₂ < 65 / 100 :=
    ⟨by dsimp [v₂]; rw [lt_div_iff₀ (by positivity)]
        nlinarith only [hc₀.1, hc₄.1, hc₄.2, hv₁_lo, hv₁_hi],
     by dsimp [v₂]; rw [div_lt_iff₀ (by positivity)]; nlinarith only [hc₀.2, hc₄.1, hv₁_lo]⟩
  have hu₁ : u₁ < 0 ∧ -134 / 100 < u₁ :=
    ⟨div_neg_of_neg_of_pos (by nlinarith only [hv₁_lo, hv₁_pos, hc₁.2]) (by linarith only [hD_lo]),
     by dsimp [u₁]; rw [lt_div_iff₀ (by linarith only [hD_lo])]
        nlinarith only [hv₁_hi, hv₁_lo, hc₁.1, hD_lo]⟩
  have hc₄_inv : 0 < 1 / c₄ ∧ 1 / c₄ < 21 / 100 :=
    ⟨by positivity, by rw [div_lt_iff₀ (by linarith only [hc₄.1])]; linarith only [hc₄.1]⟩
  obtain ⟨z₁, z₂, hz12, hnz₁, hnz₂, hq₁⟩ :=
    complex_quad_pair (by nlinarith only [hv₁_lo, hu₁.1, hu₁.2] : u₁ ^ 2 < 4 * v₁)
  obtain ⟨z₃, z₄, hz34, hnz₃, hnz₄, hq₂⟩ :=
    complex_quad_pair (by dsimp [u₂]; nlinarith only [hv₂.1, hu₁.1, hu₁.2, hc₄_inv.1,
      hc₄_inv.2] : u₂ ^ 2 < 4 * v₂)
  refine ⟨z₁, z₂, z₃, z₄, hz12, hz34, by
      by_contra hle; have h0 := le_antisymm (not_lt.mp hle) (norm_nonneg z₁)
      nlinarith only [hnz₁, h0, hv₁_pos],
    by nlinarith only [hnz₁, hnz₂, norm_nonneg z₁, norm_nonneg z₂],
    by nlinarith only [hnz₂, hnz₃, hv₁_hi, hv₂.1, norm_nonneg z₂, norm_nonneg z₃],
    by nlinarith only [hnz₃, hnz₄, norm_nonneg z₃, norm_nonneg z₄],
    by nlinarith only [hnz₄, hv₂.2, norm_nonneg z₄], fun w ↦ ?_⟩
  · have hc₄_ne : c₄ ≠ 0 := by linarith only [hc₄.1]
    have hD_ne : D ≠ 0 := by linarith only [hD_lo]
    have hc0_eq : c₄ * v₁ * v₂ = c₀ := by dsimp [v₂]; field_simp [hc₄_ne, hv₁_pos.ne']
    have hc3_eq : c₄ * (u₁ + u₂) = 1 := by dsimp [u₂]; field_simp [hc₄_ne]; ring
    have hc1_eq : c₄ * (u₁ * v₂ + u₂ * v₁) = c₁ := by
      dsimp [u₂, u₁, v₂]; field_simp [hc₄_ne, hv₁_pos.ne', hD_ne]
      linear_combination -c₁ * (rfl : D = c₀ - c₄ * v₁ ^ 2)
    have hc2_eq : c₄ * (v₁ + v₂ + u₁ * u₂) = c₂ := by
      have hrel : v₁ * D ^ 2 * (c₄ * (v₁ + v₂ + u₁ * u₂) - c₂) = G v₁ := by
        dsimp [G, u₂, u₁, v₂]; field_simp [hc₄_ne, hv₁_pos.ne', hD_ne]
        linear_combination (v₁ ^ 2 * c₄ + v₁ * c₂ - c₀) * D * (rfl : D = c₀ - c₄ * v₁ ^ 2)
      rw [hv₁_zero] at hrel; linarith only [(mul_eq_zero.mp hrel).resolve_left
        (mul_ne_zero hv₁_pos.ne' (pow_ne_zero 2 hD_ne))]
    rw [show (w - z₁) * (w - z₂) * (w - z₃) * (w - z₄) =
      ((w - z₁) * (w - z₂)) * ((w - z₃) * (w - z₄)) by ring, hq₁ w, hq₂ w]
    simp only [auxQuartic, eval_add, eval_mul, eval_pow, eval_X, eval_C]
    rw [eq_div_iff (Complex.ofReal_ne_zero.mpr (div_ne_zero hc₄_ne (by norm_num)))]; push_cast
    rw [show 1 + (betaConst : ℂ) = (c₄ : ℂ) * (v₁ : ℂ) * (v₂ : ℂ) from
        by exact_mod_cast hc0_eq.symm,
      show 1 - (betaConst : ℂ) = (c₄ : ℂ) * ((u₁ : ℂ) * (v₂ : ℂ) + (u₂ : ℂ) * (v₁ : ℂ)) from by
        exact_mod_cast hc1_eq.symm,
      show 1 - (alphaConst : ℂ) - (betaConst : ℂ) = (c₄ : ℂ) * ((v₁ : ℂ) + (v₂ : ℂ) +
        (u₁ : ℂ) * (u₂ : ℂ)) from by exact_mod_cast hc2_eq.symm,
      show 1 + (alphaConst : ℂ) + (betaConst : ℂ) = (c₄ : ℂ) from by
        dsimp [c₄]; push_cast; ring,
      show (1 : ℂ) = (c₄ : ℂ) * ((u₁ : ℂ) + (u₂ : ℂ)) from by exact_mod_cast hc3_eq.symm]; ring

private theorem vandermondeDet_six_split (z₁ z₂ z₃ z₄ w₁ w₂ : ℂ) :
    vandermondeDet (![z₁, z₂, z₃, z₄, w₁, w₂]) = vandermondeDet (![z₁, z₂, z₃, z₄]) *
      ((w₁ - z₁) * (w₁ - z₂) * (w₁ - z₃) * (w₁ - z₄)) *
      ((w₂ - z₁) * (w₂ - z₂) * (w₂ - z₃) * (w₂ - z₄)) * (w₂ - w₁) := by
  let a : Fin 6 → ℂ := ![z₁, z₂, z₃, z₄, w₁, w₂]; let b : Fin 4 → ℂ := ![z₁, z₂, z₃, z₄]
  have ha : a 0 = z₁ ∧ a 1 = z₂ ∧ a 2 = z₃ ∧ a 3 = z₄ ∧ a 4 = w₁ ∧ a 5 = w₂ :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hb : b 0 = z₁ ∧ b 1 = z₂ ∧ b 2 = z₃ ∧ b 3 = z₄ := ⟨rfl, rfl, rfl, rfl⟩
  change vandermondeDet a = vandermondeDet b * _ * _ * _
  rw [vandermondeDet_eq_prod, vandermondeDet_eq_prod, Fin.prod_univ_six,
    Fin.prod_univ_four, show Finset.Ioi (0 : Fin 6) = {1, 2, 3, 4, 5} by decide,
    show Finset.Ioi (1 : Fin 6) = {2, 3, 4, 5} by decide,
    show Finset.Ioi (2 : Fin 6) = {3, 4, 5} by decide,
    show Finset.Ioi (3 : Fin 6) = {4, 5} by decide,
    show Finset.Ioi (4 : Fin 6) = {5} by decide, show Finset.Ioi (5 : Fin 6) = ∅ by decide,
    show Finset.Ioi (0 : Fin 4) = {1, 2, 3} by decide,
    show Finset.Ioi (1 : Fin 4) = {2, 3} by decide,
    show Finset.Ioi (2 : Fin 4) = {3} by decide, show Finset.Ioi (3 : Fin 4) = ∅ by decide]
  repeat rw [Finset.prod_insert (by decide)]
  simp only [Finset.prod_singleton, Finset.prod_empty]; rw [ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1,
    ha.2.2.2.2.1, ha.2.2.2.2.2, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]; ring

private def pairToSixEmb (a b : Fin 5) (hab : a < b) : Fin 6 ↪o Fin 9 :=
  OrderEmbedding.ofStrictMono (fun i : Fin 6 ↦ match i with
      | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3
      | 4 => ⟨4 + (a : ℕ), by omega⟩ | 5 => ⟨4 + (b : ℕ), by omega⟩)
    fun i j hij ↦ by
      have hab_val := Fin.lt_def.mp hab
      fin_cases i <;> fin_cases j <;> simp only [Fin.lt_def] at hij ⊢ <;> omega

private theorem fin4_cases (j : Fin 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
  rcases j with ⟨k, hk⟩; rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with
    rfl | rfl | rfl | rfl <;> simp

private theorem exists_counterexample_roots_data :
    ∃ (z : Fin 9 → ℂ) (W₀ : ℂ), Function.Injective z ∧ (∀ j, z j ≠ 0) ∧
        Monotone (fun j ↦ ‖z j‖) ∧ ‖z 5‖ = ‖z 6‖ ∧ W₀ ≠ 0 ∧
        W₀ ∈ survivingRootProducts z (fun _ ↦ 1) 6 ∧
        ∀ W ∈ survivingRootProducts z (fun _ ↦ 1) 6, W ≠ W₀ → ‖W₀‖ < ‖W‖ := by
  classical
  obtain ⟨_, _, ha_lo, _, hb_lo, _⟩ := cyclotomic_constants_props
  obtain ⟨z₁, z₂, z₃, z₄, hz12, hz34, hz1_pos, hz12_norm, hz23_norm, hz34_norm, hz4_lt1, hfac⟩ :=
    auxQuartic_ferrari_roots
  let z4tup : Fin 4 → ℂ := ![z₁, z₂, z₃, z₄]
  let z : Fin 9 → ℂ := fun j ↦ if h : (j : ℕ) < 4 then z4tup ⟨j, h⟩ else ζ5 ^ ((j : ℕ) - 4)
  have hz0 : z 0 = z₁ := rfl; have hz1 : z 1 = z₂ := rfl
  have hz2 : z 2 = z₃ := rfl; have hz3 : z 3 = z₄ := rfl
  have hz_lt4 : ∀ j : Fin 9, (j : ℕ) < 4 → 0 < ‖z j‖ ∧ ‖z j‖ < 1 := fun ⟨k, hk⟩ hj ↦ by
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by dsimp at hj; omega) with
      rfl | rfl | rfl | rfl
    · rw [show (⟨0, hk⟩ : Fin 9) = 0 from rfl, hz0]; exact ⟨hz1_pos, by linarith⟩
    · rw [show (⟨1, hk⟩ : Fin 9) = 1 from rfl, hz1]; exact ⟨by linarith, by linarith⟩
    · rw [show (⟨2, hk⟩ : Fin 9) = 2 from rfl, hz2]; exact ⟨by linarith, by linarith⟩
    · rw [show (⟨3, hk⟩ : Fin 9) = 3 from rfl, hz3]; exact ⟨by linarith, hz4_lt1⟩
  have hz_ge4 : ∀ j : Fin 9, 4 ≤ (j : ℕ) → ‖z j‖ = 1 := fun j hj ↦ by
    simp only [z, show ¬ (j : ℕ) < 4 by omega, ↓reduceDIte, norm_ζ5_pow]
  have hz_pos : ∀ j : Fin 9, 0 < ‖z j‖ := fun j ↦ if hj : (j : ℕ) < 4 then (hz_lt4 j hj).1
    else by rw [hz_ge4 j (by omega)]; exact zero_lt_one
  have hz_ne : ∀ j : Fin 9, z j ≠ 0 := fun j ↦ norm_pos_iff.mp (hz_pos j)
  have hz4_inj : Function.Injective z4tup := fun i j hij ↦ by
    have hn := congrArg norm hij
    have h4eq : z4tup 0 = z₁ ∧ z4tup 1 = z₂ ∧ z4tup 2 = z₃ ∧ z4tup 3 = z₄ :=
      ⟨rfl, rfl, rfl, rfl⟩
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
      simp only [h4eq.1, h4eq.2.1, h4eq.2.2.1, h4eq.2.2.2] at hij hn <;>
      first | rfl | exact absurd hij hz12 | exact absurd hij.symm hz12 |
        exact absurd hij hz34 | exact absurd hij.symm hz34 |
        (exfalso; linarith only [hn, hz12_norm, hz23_norm, hz34_norm])
  have hz_inj : Function.Injective z := fun i j hij ↦ by
    by_cases hi : (i : ℕ) < 4 <;> by_cases hj : (j : ℕ) < 4
    · simp only [z, hi, hj, ↓reduceDIte] at hij
      exact Fin.ext (Fin.mk.inj_iff.mp (hz4_inj hij))
    · exfalso; have h1 := (hz_lt4 i hi).2; rw [hij, hz_ge4 j (by omega)] at h1
      linarith only [h1]
    · exfalso; have h1 := (hz_lt4 j hj).2; rw [← hij, hz_ge4 i (by omega)] at h1
      linarith only [h1]
    · simp only [z, hi, hj, ↓reduceDIte] at hij; exact Fin.ext <| by
        have := isPrim_ζ5.injOn_pow (Finset.mem_range.mpr (by omega))
          (Finset.mem_range.mpr (by omega)) hij; omega
  have hz_mono : Monotone fun j : Fin 9 ↦ ‖z j‖ := by
    rw [Fin.monotone_iff_le_succ]; intro ⟨k, hk⟩
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k by omega) with
      rfl | rfl | rfl | rfl | h4
    · change ‖z 0‖ ≤ ‖z 1‖; rw [hz0, hz1, hz12_norm]
    · change ‖z 1‖ ≤ ‖z 2‖; rw [hz1, hz2]; exact hz23_norm.le
    · change ‖z 2‖ ≤ ‖z 3‖; rw [hz2, hz3, hz34_norm]
    · change ‖z 3‖ ≤ ‖z 4‖; rw [hz3, hz_ge4 4 (by decide)]; exact hz4_lt1.le
    · rw [hz_ge4 _ (by simpa using h4), hz_ge4 _ (by simp; omega)]
  let W₀ : ℂ := z₁ * z₂ * z₃ * z₄
  have hW₀_norm : ‖W₀‖ = ‖z 0‖ * ‖z 1‖ * ‖z 2‖ * ‖z 3‖ := by
    rw [hz0, hz1, hz2, hz3]; simp only [W₀, norm_mul]
  have hW₀_ne : W₀ ≠ 0 := norm_pos_iff.mp (by
    rw [hW₀_norm]
    exact mul_pos (mul_pos (mul_pos (hz_pos 0) (hz_pos 1)) (hz_pos 2)) (hz_pos 3))
  have hgt_of_J3_ne : ∀ J : Fin 6 ↪o Fin 9, (J 3 : ℕ) ≠ 3 → ‖W₀‖ < ‖∏ i : Fin 6, z (J i)‖ := by
    intro J hJ3; have hJ3_ge3 := orderEmb_val_ge J 3
    have hJ34 := Fin.lt_def.mp (J.strictMono (by decide : (3 : Fin 6) < 4))
    have hJ45 := Fin.lt_def.mp (J.strictMono (by decide : (4 : Fin 6) < 5))
    have hle0 : ‖z 0‖ ≤ ‖z (J 0)‖ := hz_mono (Fin.le_iff_val_le_val.mpr (orderEmb_val_ge J 0))
    have hle1 : ‖z 1‖ ≤ ‖z (J 1)‖ := hz_mono (Fin.le_iff_val_le_val.mpr (orderEmb_val_ge J 1))
    have hle2 : ‖z 2‖ ≤ ‖z (J 2)‖ := hz_mono (Fin.le_iff_val_le_val.mpr (orderEmb_val_ge J 2))
    rw [hW₀_norm, norm_prod, Fin.prod_univ_six, hz_ge4 (J 3) (by dsimp at hJ3_ge3; omega),
      hz_ge4 (J 4) (by omega), hz_ge4 (J 5) (by omega), mul_one, mul_one, mul_one]
    have h0 := hz_pos 0; have h1 := hz_pos 1; have h2 := hz_pos 2
    have h012 : ‖z 0‖ * ‖z 1‖ * ‖z 2‖ ≤ ‖z (J 0)‖ * ‖z (J 1)‖ * ‖z (J 2)‖ := mul_le_mul
      (mul_le_mul hle0 hle1 h1.le (h0.le.trans hle0)) hle2 h2.le
      (mul_nonneg (h0.le.trans hle0) (h1.le.trans hle1))
    exact (mul_lt_mul_of_pos_left (hz_lt4 3 (by decide)).2
      (mul_pos (mul_pos h0 h1) h2)).trans_le (by simpa only [mul_one] using h012)
  have hJ3_eq : ∀ J : Fin 6 ↪o Fin 9, (J 3 : ℕ) = 3 →
      ∃ (a b : Fin 5) (hab : a < b), J = pairToSixEmb a b hab := fun J hJ3 ↦ by
    have h01 := Fin.lt_def.mp (J.strictMono (by decide : (0 : Fin 6) < 1))
    have h12 := Fin.lt_def.mp (J.strictMono (by decide : (1 : Fin 6) < 2))
    have h23 := Fin.lt_def.mp (J.strictMono (by decide : (2 : Fin 6) < 3))
    have h34 := Fin.lt_def.mp (J.strictMono (by decide : (3 : Fin 6) < 4))
    have h45 := Fin.lt_def.mp (J.strictMono (by decide : (4 : Fin 6) < 5))
    have h5lt := (J 5).isLt
    let a : Fin 5 := ⟨(J 4 : ℕ) - 4, by omega⟩; let b : Fin 5 := ⟨(J 5 : ℕ) - 4, by omega⟩
    refine ⟨a, b, Fin.lt_def.mpr (by dsimp [a, b]; omega), ?_⟩
    ext i; fin_cases i <;>
      [(change (J 0 : ℕ) = 0; omega); (change (J 1 : ℕ) = 1; omega);
       (change (J 2 : ℕ) = 2; omega); (change (J 3 : ℕ) = 3; omega);
       (change (J 4 : ℕ) = 4 + ((J 4 : ℕ) - 4); omega);
       (change (J 5 : ℕ) = 4 + ((J 5 : ℕ) - 4); omega)]
  have hpair_comp : ∀ (a b : Fin 5) (hab : a < b),
      (z ∘ pairToSixEmb a b hab) = ![z₁, z₂, z₃, z₄, ζ5 ^ (a : ℕ), ζ5 ^ (b : ℕ)] := by
    intro a b hab; ext i; fin_cases i <;> first | rfl |
      (change z ⟨4 + _, _⟩ = ζ5 ^ _; simp [z, show ¬ (4 + (_ : ℕ) < 4) by omega])
  have hpair_prod : ∀ (a b : Fin 5) (hab : a < b),
      (∏ i : Fin 6, z (pairToSixEmb a b hab i)) = W₀ * ζ5 ^ (((a : ℕ) + (b : ℕ)) % 5) :=
    fun a b hab ↦ by
      change (∏ i : Fin 6, (z ∘ pairToSixEmb a b hab) i) = _
      rw [hpair_comp a b hab, Fin.prod_univ_six]
      dsimp [W₀]; change z₁ * z₂ * z₃ * z₄ * ζ5 ^ (a : ℕ) * ζ5 ^ (b : ℕ) = _
      rw [mul_assoc (z₁ * z₂ * z₃ * z₄), ← pow_add, ζ5_pow_mod]
  let c₄_5 : ℂ := (((1 + alphaConst + betaConst) / 5 : ℝ) : ℂ)
  have hc₄_5_ne : c₄_5 ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith only [ha_lo, hb_lo])
  let K : ℂ := vandermondeDet z4tup ^ 2 / c₄_5 ^ 4
  have hK_ne : K ≠ 0 := div_ne_zero
    (pow_ne_zero 2 (vandermondeDet_ne_zero_iff.mpr hz4_inj)) (pow_ne_zero 4 hc₄_5_ne)
  have hpair_vand : ∀ (a b : Fin 5) (hab : a < b),
      vandermondeDet (z ∘ pairToSixEmb a b hab) ^ 2 =
        K * (vTarget a ^ 2 * vTarget b ^ 2 * (ζ5 ^ (b : ℕ) - ζ5 ^ (a : ℕ)) ^ 2) :=
    fun a b hab ↦ by
      rw [hpair_comp a b hab, vandermondeDet_six_split, hfac (ζ5 ^ (a : ℕ)), hfac (ζ5 ^ (b : ℕ)),
        auxQuartic_eval_ζ5 a, auxQuartic_eval_ζ5 b]; dsimp [K, z4tup, c₄_5]
      field_simp [hc₄_5_ne]
  have hcircle_wt : ∀ d : Fin 5, rootProductWeight z (fun _ ↦ 1) 6 (W₀ * ζ5 ^ (d : ℕ)) =
        K * (if (d : ℕ) = 0 then -25 else 0) := fun d ↦ by
    rw [rootProductWeight_def, ← fifthRoot_pair_weight_sum d, Finset.mul_sum]
    refine (Finset.sum_bij (s := Finset.univ.filter fun p : Fin 5 × Fin 5 ↦
        p.1 < p.2 ∧ ((p.1 : ℕ) + (p.2 : ℕ)) % 5 = (d : ℕ))
      (t := Finset.univ.filter fun J : Fin 6 ↪o Fin 9 ↦
        (∏ i : Fin 6, z (J i)) = W₀ * ζ5 ^ (d : ℕ))
      (i := fun p hp ↦ pairToSixEmb p.1 p.2 (Finset.mem_filter.mp hp).2.1)
      (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by obtain ⟨_, hab, hmod⟩ := Finset.mem_filter.mp hp; rw [hpair_prod p.1 p.2 hab, hmod]⟩)
      (fun p₁ _ p₂ _ hq ↦ by
        have h4 : 4 + (p₁.1 : ℕ) = 4 + (p₂.1 : ℕ) :=
          congrArg (fun J : Fin 6 ↪o Fin 9 ↦ (J 4 : ℕ)) hq
        have h5 : 4 + (p₁.2 : ℕ) = 4 + (p₂.2 : ℕ) :=
          congrArg (fun J : Fin 6 ↪o Fin 9 ↦ (J 5 : ℕ)) hq
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
      (fun J hJ ↦ by
        have hJW := (Finset.mem_filter.mp hJ).2
        have hJ3 : (J 3 : ℕ) = 3 := by_contra fun hn ↦ (ne_of_lt (hgt_of_J3_ne J hn))
          (by rw [hJW, norm_mul W₀, norm_ζ5_pow, mul_one])
        obtain ⟨a, b, hab, rfl⟩ := hJ3_eq J hJ3; rw [hpair_prod a b hab] at hJW
        exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab,
          isPrim_ζ5.injOn_pow (Finset.mem_range.mpr (Nat.mod_lt _ (by omega)))
            (Finset.mem_range.mpr d.isLt) (mul_left_cancel₀ hW₀_ne hJW)⟩, rfl⟩)
      (fun p hp ↦ by simp only [Nat.cast_one, Finset.prod_const_one, one_mul,
        hpair_vand p.1 p.2 (Finset.mem_filter.mp hp).2.1])).symm
  have hW₀_surv : W₀ ∈ survivingRootProducts z (fun _ ↦ 1) 6 := by
    rw [mem_survivingRootProducts_iff]; have h0 := hcircle_wt 0
    simp only [Fin.val_zero, pow_zero, mul_one, ↓reduceIte] at h0; rw [h0]
    exact mul_ne_zero hK_ne (by norm_num)
  refine ⟨z, W₀, hz_inj, hz_ne, hz_mono,
    by rw [hz_ge4 5 (by decide), hz_ge4 6 (by decide)], hW₀_ne, hW₀_surv, fun W hW hne ↦ ?_⟩
  obtain ⟨J, rfl⟩ := exists_emb_of_mem_survivingRootProducts hW
  by_cases hJ3 : (J 3 : ℕ) = 3
  · exfalso; obtain ⟨a, b, hab, rfl⟩ := hJ3_eq J hJ3
    let d : Fin 5 := ⟨((a : ℕ) + (b : ℕ)) % 5, Nat.mod_lt _ (by omega)⟩
    have hd_ne : (d : ℕ) ≠ 0 := fun hd0 ↦ hne <| by
      rw [hpair_prod a b hab]; change W₀ * ζ5 ^ (d : ℕ) = W₀; rw [hd0, pow_zero, mul_one]
    exact (mem_survivingRootProducts_iff.mp hW) <| by
      rw [hpair_prod a b hab]
      change rootProductWeight z (fun _ ↦ 1) 6 (W₀ * ζ5 ^ (d : ℕ)) = 0
      rw [hcircle_wt d, ite_eq_right_iff.mpr (fun h ↦ absurd h hd_ne), mul_zero]
  · exact hgt_of_J3_ne J hJ3

/-- Explicit degree-`9` simple-root polynomial (`p = 9`, `r = 6`) with tied root moduli
`0 < ‖z 0‖ ≤ ⋯ ≤ ‖z 5‖ = ‖z 6‖ ≤ ⋯ ≤ ‖z 8‖` whose Taylor ratio `H_{k,6} / H_{k+1,6}` converges
to a nonzero limit via algebraic cancellation of the four non-real fifth-root rays. -/
theorem exists_counterexample_theorem3_tied_moduli :
    ∃ (P : ℂ[X]) (z : Fin 9 → ℂ) (m : Fin 9 → ℕ) (L : ℂ), HasDistinctRootFactorization P z m ∧
      (∀ j : Fin 9, m j = 1) ∧ Monotone (fun j : Fin 9 ↦ ‖z j‖) ∧ ‖z 5‖ = ‖z 6‖ ∧ L ≠ 0 ∧
      HasRatioTendsto (fun k ↦ taylorHadamardDet P k 6)
        (fun k ↦ taylorHadamardDet P (k + 1) 6) L := by
  obtain ⟨z, W₀, hz_inj, hz_ne, hz_mono, htie, hW₀_ne, hW₀_mem, hW₀_min⟩ :=
    exists_counterexample_roots_data
  let P : ℂ[X] := ∏ j : Fin 9, (X - C (z j)); let m : Fin 9 → ℕ := fun _ ↦ 1
  have hmonic : P.Monic := monic_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C (z j)
  have hfac : HasDistinctRootFactorization P z m := by
    rw [hasDistinctRootFactorization_iff]
    refine ⟨by rw [hmonic.leadingCoeff]; exact one_ne_zero, hz_inj, hz_ne, fun _ ↦ zero_lt_one,
      by rw [hmonic.leadingCoeff, map_one, one_mul]; simp [P, m]⟩
  exact ⟨P, z, m, W₀, hfac, fun _ ↦ rfl, hz_mono, htie, hW₀_ne,
    hasRatioTendsto_taylorHadamardDet_of_unique_min hfac hW₀_mem hW₀_min⟩

/-- Degree-`9` simple-root polynomial (`p = 9`, `r = 6`) with `‖z 2‖ = ‖z 3‖` whose Laurent ratio
`𝐇_{k+1,6} / 𝐇_{k,6}` converges to a nonzero limit via fifth-root cancellation. -/
theorem exists_counterexample_theorem6_tied_moduli :
    ∃ (P : ℂ[X]) (z : Fin 9 → ℂ) (m : Fin 9 → ℕ) (L : ℂ), HasDistinctRootFactorization P z m ∧
      (∀ j : Fin 9, m j = 1) ∧ Monotone (fun j : Fin 9 ↦ ‖z j‖) ∧ ‖z 2‖ = ‖z 3‖ ∧ L ≠ 0 ∧
      HasRatioTendsto (fun k ↦ laurentHadamardDet P (k + 1) 6)
        (fun k ↦ laurentHadamardDet P k 6) L := by
  obtain ⟨z, W₀, hz_inj, hz_ne, hz_mono, htie, hW₀_ne, hW₀_mem, hW₀_min⟩ :=
    exists_counterexample_roots_data
  let z' : Fin 9 → ℂ := fun j ↦ (z (Fin.revPerm j))⁻¹
  let m : Fin 9 → ℕ := fun _ ↦ 1; let P' : ℂ[X] := ∏ j : Fin 9, (X - C (z' j))
  have hmonic : P'.Monic := monic_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C (z' j)
  have hz'_inj := inv_injective.comp (hz_inj.comp Fin.revPerm.injective)
  have hz'_ne : ∀ j, z' j ≠ 0 := fun _ ↦ inv_ne_zero (hz_ne _)
  have hfac' : HasDistinctRootFactorization P' z' m := by
    rw [hasDistinctRootFactorization_iff]
    refine ⟨by rw [hmonic.leadingCoeff]; exact one_ne_zero, hz'_inj, hz'_ne, fun _ ↦ zero_lt_one,
      by rw [hmonic.leadingCoeff, map_one, one_mul]; simp [P', m]⟩
  have htie' : ‖z' 2‖ = ‖z' 3‖ := by
    dsimp [z']; rw [show Fin.revPerm (2 : Fin 9) = 6 by decide,
      show Fin.revPerm (3 : Fin 9) = 5 by decide, norm_inv, norm_inv, htie]
  have hdual : ∀ U : ℂ, U ∈ survivingRootProducts z' m 6 ↔ U⁻¹ ∈ survivingRootProducts z m 6 :=
    fun U ↦ by
      rw [mem_survivingRootProducts_iff, mem_survivingRootProducts_iff]
      have hrel := rootProductWeight_inv_comp_revPerm hz_ne m 6 U⁻¹
      rw [inv_inv] at hrel; dsimp [z', m, Function.comp_def] at hrel ⊢
      exact ⟨fun hne h0 ↦ hne (by rw [hrel, h0, mul_zero]), fun hne ↦ by
        rw [hrel]; exact mul_ne_zero (inv_ne_zero (pow_ne_zero _
          (ne_zero_of_mem_survivingRootProducts hz_ne
            (mem_survivingRootProducts_iff.mpr hne)))) hne⟩
  exact ⟨P', z', m, W₀⁻¹, hfac', fun _ ↦ rfl, dual_norm_monotone hz_ne hz_mono, htie',
    inv_ne_zero hW₀_ne, hasRatioTendsto_laurentHadamardDet_of_unique_max hfac'
      ((hdual W₀⁻¹).mpr (by rwa [inv_inv])) fun U hU hne ↦ by
        have hlt := hW₀_min U⁻¹ ((hdual U).mp hU)
          (fun heq ↦ hne (inv_inj.mp (by rwa [inv_inv])))
        rw [norm_inv] at hlt ⊢; exact (lt_inv_comm₀ (norm_pos_iff.mpr hW₀_ne)
          (norm_pos_iff.mpr (ne_zero_of_mem_survivingRootProducts hz'_ne hU))).mp hlt⟩

/-- Universal refutation of the tied-modulus non-convergence claim for consecutive order-`r`
Taylor Hadamard determinant ratios: there exist degree-`9` simple-root polynomials (`p = 9`,
`r = 6`) with `‖z 5‖ = ‖z 6‖` whose consecutive Taylor Hadamard determinant ratio converges. -/
theorem not_theorem3_tied_moduli :
    ¬ ∀ (P : ℂ[X]) (p r : ℕ) (z : Fin p → ℂ) (m : Fin p → ℕ),
      HasDistinctRootFactorization P z m → 0 < r → (hr : r < p) →
      Monotone (fun j : Fin p ↦ ‖z j‖) →
      ‖z ⟨r - 1, by omega⟩‖ = ‖z ⟨r, hr⟩‖ →
      ¬ ∃ L : ℂ, Tendsto (fun k ↦ taylorHadamardDet P k r / taylorHadamardDet P (k + 1) r)
        atTop (𝓝 L) := by
  intro h
  obtain ⟨P, z, m, L, hfac, _, hmono, htie, _, hlim⟩ :=
    exists_counterexample_theorem3_tied_moduli
  exact h P 9 6 z m hfac (by decide) (by decide) hmono htie ⟨L, hlim.tendsto⟩

/-- Universal refutation of the tied-modulus non-convergence claim for consecutive order-`r`
Laurent Hadamard determinant ratios: there exist degree-`9` simple-root polynomials (`p = 9`,
`r = 6`) with `‖z 2‖ = ‖z 3‖` whose consecutive Laurent Hadamard determinant ratio converges. -/
theorem not_theorem6_tied_moduli :
    ¬ ∀ (P : ℂ[X]) (p r : ℕ) (z : Fin p → ℂ) (m : Fin p → ℕ),
      HasDistinctRootFactorization P z m → (hr0 : 0 < r) → (hr : r < p) →
      Monotone (fun j : Fin p ↦ ‖z j‖) →
      ‖z ⟨p - r - 1, by omega⟩‖ = ‖z ⟨p - r, by omega⟩‖ →
      ¬ ∃ L : ℂ, Tendsto (fun k ↦ laurentHadamardDet P (k + 1) r / laurentHadamardDet P k r)
        atTop (𝓝 L) := by
  intro h
  obtain ⟨P, z, m, L, hfac, _, hmono, htie, _, hlim⟩ :=
    exists_counterexample_theorem6_tied_moduli
  exact h P 9 6 z m hfac (by decide) (by decide) hmono htie ⟨L, hlim.tendsto⟩

end Papers.arxiv_2303_13142
