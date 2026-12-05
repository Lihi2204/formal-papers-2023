module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Li, Wenchang Chu, "Integrals of
   Hyperbolic Tangent Function", arXiv:2310.19847 (v1), https://arxiv.org/abs/2310.19847.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19847.Contour
public import Papers.arxiv_2310_19847.Defs
public import Papers.arxiv_2310_19847.Residue

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Main Theorems and Initial Evaluations for Hyperbolic Tangent Integrals

This module combines the semicircular contour limit (`Contour.lean`) and the explicit Maclaurin
residue formula (`Residue.lean`) to establish Lemma 1, the Riemann zeta
series identity, Theorem 1 (`tanhPowDivPowIntegral_eq_zetaLinearCombination`), its real-valued
form (`tanhPowDivPowIntegral_eq_real_zeta`), and all ten explicit initial evaluations `J(2, 2)`
through `J(7, 7)` (including Holland's Monthly Problem 12332) from Li and Chu
(`arXiv:2310.19847v1`).

## Main declarations

- `residue_tanhIntegrand`: explicit residue formula in terms of `resQuadruplicateSum`.
- `tanhPowDivPowIntegral_eq_pi_mul_I_mul_tsum_residue`: Lemma 1, expressing
  `J(m, n)` as `π * i * ∑' k, Res_{z = z_{k+1}} T_{m,n}(z)`.
- `tsum_inv_imaginaryPole_pow`: evaluation of `∑' k, 1 / z_{k+1}^p` via `riemannZeta p`.
- `tanhPowDivPowIntegral_eq_zetaLinearCombination`: Theorem 1 (`main.tex` lines 731–744).
- `tanhPowDivPowIntegral_eq_real_zeta`: real-valued closed form in terms of
  `(riemannZeta (n + j - 1)).re / π^{n + j - 2}`.
- `tanhPowDivPowIntegral_two_two` through `tanhPowDivPowIntegral_seven_seven`: the ten explicit
  special values recorded in `main.tex` lines 752–762.

## Source correspondence

In `main.tex` (`arXiv:2310.19847v1`):

- Lemma 1 (`\label{int=res}`, lines 540–545): `tanhPowDivPowIntegral_eq_pi_mul_I_mul_tsum_residue`.
- Residue formula (lines 709–718): `residue_tanhIntegrand`.
- Zeta series identity (lines 724–728): `tsum_inv_imaginaryPole_pow`.
- Theorem 1 (lines 731–744): `tanhPowDivPowIntegral_eq_zetaLinearCombination`,
  `tanhPowDivPowIntegral_eq_real_zeta`.
- Initial values (lines 752–762): `tanhPowDivPowIntegral_two_two`,
  `tanhPowDivPowIntegral_three_three`, `tanhPowDivPowIntegral_four_two`,
  `tanhPowDivPowIntegral_four_four`, `tanhPowDivPowIntegral_five_three`,
  `tanhPowDivPowIntegral_five_five`, `tanhPowDivPowIntegral_six_two`,
  `tanhPowDivPowIntegral_six_four`, `tanhPowDivPowIntegral_six_six`,
  `tanhPowDivPowIntegral_seven_seven`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Real Topology

namespace Papers.arxiv_2310_19847

/-- Explicit residue formula for `T_{m,n}(z) = tanh(z)^m / z^n` at `z_k = (k - 1 / 2) * π * i`
written in terms of `resQuadruplicateSum` (`main.tex` lines 709–718). -/
theorem residue_tanhIntegrand (m n : ℕ) (hmn : n ≤ m) (hn : 2 ≤ n) (k : ℤ) :
    TauCeti.Contour.residue (tanhIntegrand m n) (imaginaryPole k) =
      (Nat.choose (m + m / 2) m : ℂ) *
        ∑ j ∈ (Finset.Icc 1 m).filter (fun j ↦ j % 2 = m % 2),
          (Ring.choose (-(n : ℤ)) (j - 1) : ℂ) * (1 / imaginaryPole k ^ (n + j - 1)) *
            resQuadruplicateSum m j := by
  rw [residue_tanhIntegrand_explicit m n hmn hn k]
  simp only [resQuadruplicateSum_def]

/-- **Lemma 1** (`\label{int=res}`, `main.tex` lines 540–545): For natural numbers `m ≥ n ≥ 2` of
the same parity, `J(m, n) = π * i * ∑' k : ℕ, Res_{z = z_{k+1}} T_{m,n}(z)`. -/
theorem tanhPowDivPowIntegral_eq_pi_mul_I_mul_tsum_residue {m n : ℕ}
    (hmn : n ≤ m) (hn : 2 ≤ n) (hpar : m % 2 = n % 2) :
    (tanhPowDivPowIntegral m n : ℂ) =
      (Real.pi : ℂ) * Complex.I *
        ∑' k : ℕ, TauCeti.Contour.residue (tanhIntegrand m n) (imaginaryPole ((k : ℤ) + 1)) := by
  have hsum : Summable (fun k : ℕ ↦
      TauCeti.Contour.residue (tanhIntegrand m n) (imaginaryPole ((k : ℤ) + 1))) :=
    summable_residue_tanhIntegrand hmn hn
  have hlim : Tendsto (fun M : ℕ ↦
      (Real.pi : ℂ) * Complex.I *
        ∑ k ∈ Finset.range M,
          TauCeti.Contour.residue (tanhIntegrand m n) (imaginaryPole ((k : ℤ) + 1)))
      atTop (nhds ((Real.pi : ℂ) * Complex.I *
        ∑' k : ℕ, TauCeti.Contour.residue (tanhIntegrand m n) (imaginaryPole ((k : ℤ) + 1)))) :=
    hsum.hasSum.tendsto_sum_nat.const_mul ((Real.pi : ℂ) * Complex.I)
  exact tendsto_nhds_unique (tendsto_sum_range_residue_tanhIntegrand hmn hn hpar) hlim

/-- Evaluation of the reciprocal pole sum `∑' k : ℕ, 1 / z_{k+1}^p` for integers `p ≥ 2` in
terms of the Riemann zeta function (`main.tex` lines 724–728). -/
theorem tsum_inv_imaginaryPole_pow {p : ℕ} (hp : 2 ≤ p) :
    (∑' k : ℕ, 1 / imaginaryPole ((k : ℤ) + 1) ^ p) =
      (((2 : ℂ) ^ p - 1) / (((Real.pi : ℂ) * Complex.I) ^ p)) * riemannZeta (p : ℂ) := by
  let f : ℕ → ℂ := fun n ↦ 1 / (n : ℂ) ^ p
  have hf_sum : Summable f := by
    refine Summable.of_norm ?_
    have hreal : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ p) :=
      Real.summable_one_div_nat_pow.mpr (by omega)
    refine hreal.congr fun n ↦ ?_
    simp [f]
  have hsplit := tsum_even_add_odd
    (hf_sum.comp_injective (mul_right_injective₀ two_ne_zero))
    (hf_sum.comp_injective (fun a b h ↦ by omega))
  have hzeta : ∑' n : ℕ, f n = riemannZeta (p : ℂ) :=
    (zeta_nat_eq_tsum_of_gt_one (by omega : 1 < p)).symm
  have heven : (∑' k : ℕ, f (2 * k)) = (1 / (2 : ℂ) ^ p) * riemannZeta (p : ℂ) := by
    have hterm : ∀ k : ℕ, f (2 * k) = (1 / (2 : ℂ) ^ p) * f k := by
      intro k
      simp only [f, Nat.cast_mul, Nat.cast_ofNat, mul_pow, one_div, mul_inv, mul_comm]
    simp_rw [hterm, tsum_mul_left, hzeta]
  have hodd : (∑' k : ℕ, f (2 * k + 1)) = (1 - 1 / (2 : ℂ) ^ p) * riemannZeta (p : ℂ) := by
    rw [heven, hzeta] at hsplit
    linear_combination hsplit
  have hpole_term : ∀ k : ℕ,
      1 / imaginaryPole ((k : ℤ) + 1) ^ p =
        ((2 : ℂ) / ((Real.pi : ℂ) * Complex.I)) ^ p * f (2 * k + 1) := by
    intro k
    have hpole : imaginaryPole ((k : ℤ) + 1) =
        (((Real.pi : ℂ) * Complex.I) / 2) * ((2 * k + 1 : ℕ) : ℂ) := by
      rw [imaginaryPole_def]
      push_cast
      ring
    simp only [f, hpole, mul_pow, div_pow, one_div, mul_inv, inv_div]
  simp_rw [hpole_term, tsum_mul_left, hodd]
  have h2p : (2 : ℂ) ^ p ≠ 0 := pow_ne_zero p two_ne_zero
  have hpiI : ((Real.pi : ℂ) * Complex.I) ^ p ≠ 0 :=
    pow_ne_zero p (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero)
  rw [← mul_assoc]
  congr 1
  rw [div_pow]
  field_simp [h2p, hpiI]

/-- **Theorem 1** (`main.tex` lines 731–744): For natural numbers `m ≥ n ≥ 2` of the same parity,
`J(m, n) = ∫_{0}^{∞} tanh(z)^m / z^n dz` equals the explicit finite linear combination
`zetaLinearCombination m n`. -/
theorem tanhPowDivPowIntegral_eq_zetaLinearCombination {m n : ℕ}
    (hmn : n ≤ m) (hn : 2 ≤ n) (hpar : m % 2 = n % 2) :
    (tanhPowDivPowIntegral m n : ℂ) = zetaLinearCombination m n := by
  let S := (Finset.Icc 1 m).filter (fun j ↦ j % 2 = m % 2)
  rw [tanhPowDivPowIntegral_eq_pi_mul_I_mul_tsum_residue hmn hn hpar]
  simp_rw [residue_tanhIntegrand m n hmn hn, tsum_mul_left]
  have hsum_j : ∀ j ∈ S, Summable (fun k : ℕ ↦
      (Ring.choose (-(n : ℤ)) (j - 1) : ℂ) *
        (1 / imaginaryPole ((k : ℤ) + 1) ^ (n + j - 1)) * resQuadruplicateSum m j) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
    have hp : 2 ≤ n + j - 1 := by omega
    have hbase : Summable (fun k : ℕ ↦ 1 / imaginaryPole ((k : ℤ) + 1) ^ (n + j - 1)) := by
      have h1 : Summable (fun k : ℕ ↦ 1 / ((2 * k + 1 : ℕ) : ℝ) ^ (n + j - 1)) :=
        (Real.summable_one_div_nat_pow.mpr (by omega)).comp_injective (fun a b h ↦ by omega)
      refine Summable.of_norm ?_
      refine (h1.mul_left ((2 / Real.pi) ^ (n + j - 1))).congr fun k ↦ ?_
      have hpole : imaginaryPole ((k : ℤ) + 1) =
          (((Real.pi : ℂ) * Complex.I) / 2) * ((2 * k + 1 : ℕ) : ℂ) := by
        rw [imaginaryPole_def]; push_cast; ring
      simp only [hpole, one_div, norm_inv, norm_pow, norm_mul, norm_div, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, Complex.norm_natCast, mul_pow, div_pow,
        mul_inv, inv_div]
      norm_num
    exact (hbase.mul_left _).mul_right _
  rw [Summable.tsum_finsetSum hsum_j, zetaLinearCombination_def]
  rw [← mul_assoc, mul_comm ((Real.pi : ℂ) * Complex.I), mul_assoc, Finset.mul_sum]
  dsimp only [S]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
  simp_rw [mul_assoc, tsum_mul_left]
  rw [tsum_mul_right, tsum_inv_imaginaryPole_pow (by omega : 2 ≤ n + j - 1)]
  have hpiI : (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero
  have hpow : (((Real.pi : ℂ) * Complex.I) ^ (n + j - 1)) =
      ((Real.pi : ℂ) * Complex.I) * (((Real.pi : ℂ) * Complex.I) ^ (n + j - 2)) := by
    rw [← pow_succ', show n + j - 2 + 1 = n + j - 1 by omega]
  rw [hpow]
  field_simp [hpiI, pow_ne_zero (n + j - 2) hpiI]

/-- Real-valued closed-form evaluation of `J(m, n)` (`main.tex` lines 745–750): since `n + j - 2`
is even whenever `m ≡ n (mod 2)` and `j ≡ m (mod 2)`, `(π * i)^{n + j - 2}` reduces to
`(-1)^{(n + j - 2) / 2} * π^{n + j - 2}`. -/
theorem tanhPowDivPowIntegral_eq_real_zeta {m n : ℕ}
    (hmn : n ≤ m) (hn : 2 ≤ n) (hpar : m % 2 = n % 2) :
    tanhPowDivPowIntegral m n =
      (Nat.choose (m + m / 2) m : ℝ) *
        ∑ j ∈ (Finset.Icc 1 m).filter (fun j ↦ j % 2 = m % 2),
          (Ring.choose (-(n : ℤ)) (j - 1) : ℝ) *
            (((2 : ℝ) ^ (n + j - 1) - 1) /
              ((-1 : ℝ) ^ ((n + j - 2) / 2) * Real.pi ^ (n + j - 2))) *
            (riemannZeta ((n + j - 1 : ℕ) : ℂ)).re *
            (resQuadruplicateSum m j).re := by
  have hcomplex := congrArg Complex.re (tanhPowDivPowIntegral_eq_zetaLinearCombination hmn hn hpar)
  rw [Complex.ofReal_re, zetaLinearCombination_def, ← Complex.ofReal_natCast,
    Complex.re_ofReal_mul, Complex.re_sum] at hcomplex
  rw [hcomplex]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
  have hj_par : j % 2 = m % 2 := (Finset.mem_filter.mp hj).2
  have heven : 2 ∣ (n + j - 2) := by omega
  have hpiI_pow : (((Real.pi : ℂ) * Complex.I) ^ (n + j - 2)) =
      (((-1 : ℝ) ^ ((n + j - 2) / 2) * Real.pi ^ (n + j - 2) : ℝ) : ℂ) := by
    rcases heven with ⟨q, hq⟩
    have hq2 : (n + j - 2) / 2 = q := by omega
    rw [hq2, hq, mul_pow, pow_mul Complex.I 2 q, Complex.I_sq]
    push_cast
    ring
  have hpref_real :
      (Ring.choose (-(n : ℤ)) (j - 1) : ℂ) *
        (((2 : ℂ) ^ (n + j - 1) - 1) / (((Real.pi : ℂ) * Complex.I) ^ (n + j - 2))) =
      (((Ring.choose (-(n : ℤ)) (j - 1) : ℝ) *
        (((2 : ℝ) ^ (n + j - 1) - 1) /
          ((-1 : ℝ) ^ ((n + j - 2) / 2) * Real.pi ^ (n + j - 2))) : ℝ) : ℂ) := by
    rw [hpiI_pow]
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_pow,
      Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_neg]
    congr 1
    simpa using (Ring.map_choose Complex.ofRealHom (-((n : ℤ) : ℝ)) (j - 1)).symm
  rw [hpref_real, mul_assoc, Complex.re_ofReal_mul, Complex.mul_re]
  have hzeta_im : (riemannZeta ((n + j - 1 : ℕ) : ℂ)).im = 0 := by
    rw [zeta_nat_eq_tsum_of_gt_one (by omega : 1 < n + j - 1),
      show (fun k : ℕ ↦ 1 / (k : ℂ) ^ (n + j - 1)) =
        fun k : ℕ ↦ ((1 / (k : ℝ) ^ (n + j - 1) : ℝ) : ℂ) by ext k; push_cast; rfl,
      ← Complex.ofReal_tsum, Complex.ofReal_im]
  rw [hzeta_im, zero_mul, sub_zero]
  ring

/-! ### Initial Special Values (`main.tex` lines 752–762) -/

/-- Exact rational prefactor of `ζ(n + j - 1) / π^{n + j - 2}` in the `j`-th term of
`J(m, n)`. -/
private def evalZetaCoeff (m n j : ℕ) : ℚ :=
  (Nat.choose (m + m / 2) m : ℚ) *
    (if j = 1 then (1 : ℚ) else (-1 : ℚ) ^ (j - 1) * (Nat.choose (n + j - 2) (j - 1) : ℚ)) *
    (((2 : ℚ) ^ (n + j - 1) - 1) / ((-1 : ℚ) ^ ((n + j - 2) / 2))) *
    ∑ lam ∈ Finset.range (m + 1),
      ∑ mu ∈ Finset.range (m / 2 + 1),
        ∑ nu ∈ Finset.range (mu + 1),
          (-1 : ℚ) ^ (mu + nu) * ((m : ℚ) / ((m : ℚ) + (mu : ℚ))) *
            (Nat.choose m lam : ℚ) * (Nat.choose (m / 2) mu : ℚ) * (Nat.choose mu nu : ℚ) *
            (((m : ℤ) - 2 * (lam : ℤ) + (mu : ℤ) - 2 * (nu : ℤ) : ℤ) : ℚ) ^ (m + mu - j) /
              ((2 : ℚ) ^ (m + mu) * (((m + mu - j).factorial : ℕ) : ℚ))

private lemma ratCast_neg_choose_eq (n j : ℕ) (hj : 1 ≤ j) :
    ((if j = 1 then (1 : ℚ)
        else (-1 : ℚ) ^ (j - 1) * (Nat.choose (n + j - 2) (j - 1) : ℚ) : ℚ) : ℝ) =
      (Ring.choose (-((n : ℤ) : ℝ)) (j - 1)) := by
  by_cases hj1 : j = 1
  · subst hj1
    simp
  · have hj2 : 2 ≤ j := by omega
    rw [ite_eq_right (fun h ↦ absurd h hj1), Ring.choose_neg, Units.smul_def, zsmul_eq_mul,
      Int.cast_negOnePow]
    have harg : ((n : ℤ) : ℝ) + ((j - 1 : ℕ) : ℝ) - 1 = ((n + j - 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_sub (by omega : 2 ≤ n + j)]
      push_cast
      ring
    rw [harg, Ring.choose_natCast]
    push_cast
    rfl

private lemma tanhPowDivPowIntegral_eq_sum_evalZetaCoeff {m n : ℕ}
    (hmn : n ≤ m) (hn : 2 ≤ n) (hpar : m % 2 = n % 2) :
    tanhPowDivPowIntegral m n =
      ∑ j ∈ (Finset.Icc 1 m).filter (fun j ↦ j % 2 = m % 2),
        (evalZetaCoeff m n j : ℝ) *
          ((riemannZeta ((n + j - 1 : ℕ) : ℂ)).re / Real.pi ^ (n + j - 2)) := by
  rw [tanhPowDivPowIntegral_eq_real_zeta hmn hn hpar, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
  have hres : (resQuadruplicateSum m j).re =
      ∑ lam ∈ Finset.range (m + 1),
        ∑ mu ∈ Finset.range (m / 2 + 1),
          ∑ nu ∈ Finset.range (mu + 1),
            (-1 : ℝ) ^ (mu + nu) * ((m : ℝ) / ((m : ℝ) + (mu : ℝ))) *
              (Nat.choose m lam : ℝ) * (Nat.choose (m / 2) mu : ℝ) * (Nat.choose mu nu : ℝ) *
              (((m : ℤ) - 2 * (lam : ℤ) + (mu : ℤ) - 2 * (nu : ℤ) : ℤ) : ℝ) ^ (m + mu - j) /
                ((2 : ℝ) ^ (m + mu) * (((m + mu - j).factorial : ℕ) : ℝ)) := by
    rw [resQuadruplicateSum_def, Complex.re_sum]
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun mu _ ↦ ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun nu _ ↦ ?_
    have hcast :
        (-1 : ℂ) ^ (mu + nu) * ((m : ℂ) / ((m : ℂ) + (mu : ℂ))) *
          (Nat.choose m lam : ℂ) * (Nat.choose (m / 2) mu : ℂ) * (Nat.choose mu nu : ℂ) *
          (((m : ℤ) - 2 * (lam : ℤ) + (mu : ℤ) - 2 * (nu : ℤ) : ℤ) : ℂ) ^ (m + mu - j) /
            ((2 : ℂ) ^ (m + mu) * (((m + mu - j).factorial : ℕ) : ℂ)) =
        (((-1 : ℝ) ^ (mu + nu) * ((m : ℝ) / ((m : ℝ) + (mu : ℝ))) *
          (Nat.choose m lam : ℝ) * (Nat.choose (m / 2) mu : ℝ) * (Nat.choose mu nu : ℝ) *
          (((m : ℤ) - 2 * (lam : ℤ) + (mu : ℤ) - 2 * (nu : ℤ) : ℤ) : ℝ) ^ (m + mu - j) /
            ((2 : ℝ) ^ (m + mu) * (((m + mu - j).factorial : ℕ) : ℝ)) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hcast, Complex.ofReal_re]
  rw [hres, evalZetaCoeff]
  push_cast
  rw [ratCast_neg_choose_eq n j hj1, Int.cast_natCast]
  ring

private lemma evalZetaCoeff_2_2_2 : evalZetaCoeff 2 2 2 = 14 := by
  norm_num [evalZetaCoeff, Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose]

private lemma evalZetaCoeff_3_3_1 : evalZetaCoeff 3 3 1 = -7 := by
  norm_num [evalZetaCoeff, Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose]

private lemma evalZetaCoeff_3_3_3 : evalZetaCoeff 3 3 3 = 186 := by
  norm_num [evalZetaCoeff, Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose]

private lemma evalZetaCoeff_4_2_2 : evalZetaCoeff 4 2 2 = 56 / 3 := by
  norm_num [evalZetaCoeff, Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose]

private lemma evalZetaCoeff_4_2_4 : evalZetaCoeff 4 2 4 = -124 := by
  norm_num [evalZetaCoeff, Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose]

private lemma evalZetaCoeff_4_4_2 : evalZetaCoeff 4 4 2 = -496 / 3 := by
  norm_num [evalZetaCoeff, Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose]

private lemma evalZetaCoeff_4_4_4 : evalZetaCoeff 4 4 4 = 2540 := by
  norm_num [evalZetaCoeff, Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose]

private lemma evalZetaCoeff_5_3_1 : evalZetaCoeff 5 3 1 = -7 := by
  norm_num [evalZetaCoeff, Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose]

private lemma evalZetaCoeff_5_3_3 : evalZetaCoeff 5 3 3 = 310 := by
  norm_num [evalZetaCoeff, Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose]

private lemma evalZetaCoeff_5_3_5 : evalZetaCoeff 5 3 5 = -1905 := by
  norm_num [evalZetaCoeff, Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose]

private lemma evalZetaCoeff_5_5_1 : evalZetaCoeff 5 5 1 = 31 := by
  norm_num [evalZetaCoeff, Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose]

private lemma evalZetaCoeff_5_5_3 : evalZetaCoeff 5 5 3 = -3175 := by
  norm_num [evalZetaCoeff, Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose]

private lemma evalZetaCoeff_5_5_5 : evalZetaCoeff 5 5 5 = 35770 := by
  norm_num [evalZetaCoeff, Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose]

private lemma evalZetaCoeff_6_2_2 : evalZetaCoeff 6 2 2 = 322 / 15 := by
  norm_num [evalZetaCoeff, Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose]

private lemma evalZetaCoeff_6_2_4 : evalZetaCoeff 6 2 4 = -248 := by
  norm_num [evalZetaCoeff, Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose]

private lemma evalZetaCoeff_6_2_6 : evalZetaCoeff 6 2 6 = 762 := by
  norm_num [evalZetaCoeff, Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose]

private lemma evalZetaCoeff_6_4_2 : evalZetaCoeff 6 4 2 = -2852 / 15 := by
  norm_num [evalZetaCoeff, Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose]

private lemma evalZetaCoeff_6_4_4 : evalZetaCoeff 6 4 4 = 5080 := by
  norm_num [evalZetaCoeff, Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose]

private lemma evalZetaCoeff_6_4_6 : evalZetaCoeff 6 4 6 = -28616 := by
  norm_num [evalZetaCoeff, Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose]

private lemma evalZetaCoeff_6_6_2 : evalZetaCoeff 6 6 2 = 5842 / 5 := by
  norm_num [evalZetaCoeff, Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose]

private lemma evalZetaCoeff_6_6_4 : evalZetaCoeff 6 6 4 = -57232 := by
  norm_num [evalZetaCoeff, Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose]

private lemma evalZetaCoeff_6_6_6 : evalZetaCoeff 6 6 6 = 515844 := by
  norm_num [evalZetaCoeff, Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose]

private lemma evalZetaCoeff_7_7_1 : evalZetaCoeff 7 7 1 = -127 := by
  norm_num [evalZetaCoeff, Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose]

private lemma evalZetaCoeff_7_7_3 : evalZetaCoeff 7 7 3 = 1402184 / 45 := by
  norm_num [evalZetaCoeff, Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose]

private lemma evalZetaCoeff_7_7_5 : evalZetaCoeff 7 7 5 = -1003030 := by
  norm_num [evalZetaCoeff, Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose]

private lemma evalZetaCoeff_7_7_7 : evalZetaCoeff 7 7 7 = 7568484 := by
  norm_num [evalZetaCoeff, Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose]

/-- Holland's Monthly Problem 12332 (`main.tex` line 752): `J(2, 2) = 14 * ζ(3) / π^2`. -/
theorem tanhPowDivPowIntegral_two_two :
    tanhPowDivPowIntegral 2 2 = 14 * (riemannZeta 3).re / Real.pi ^ 2 := by
  rw [tanhPowDivPowIntegral_eq_sum_evalZetaCoeff le_rfl le_rfl rfl,
    show ((Finset.Icc 1 2).filter (fun j ↦ j % 2 = 2 % 2)) = {2} by decide,
    Finset.sum_singleton, evalZetaCoeff_2_2_2]
  push_cast
  ring

/-- `J(3, 3) = -7 * ζ(3) / π^2 + 186 * ζ(5) / π^4` (`main.tex` line 753). -/
theorem tanhPowDivPowIntegral_three_three :
    tanhPowDivPowIntegral 3 3 =
      -7 * (riemannZeta 3).re / Real.pi ^ 2 + 186 * (riemannZeta 5).re / Real.pi ^ 4 := by
  rw [tanhPowDivPowIntegral_eq_sum_evalZetaCoeff le_rfl (by omega) rfl,
    show ((Finset.Icc 1 3).filter (fun j ↦ j % 2 = 3 % 2)) = {1, 3} by decide,
    Finset.sum_pair (by decide), evalZetaCoeff_3_3_1, evalZetaCoeff_3_3_3]
  push_cast
  ring

/-- `J(4, 2) = 56 * ζ(3) / (3 * π^2) - 124 * ζ(5) / π^4` (`main.tex` line 754). -/
theorem tanhPowDivPowIntegral_four_two :
    tanhPowDivPowIntegral 4 2 =
      56 * (riemannZeta 3).re / (3 * Real.pi ^ 2) - 124 * (riemannZeta 5).re / Real.pi ^ 4 := by
  rw [tanhPowDivPowIntegral_eq_sum_evalZetaCoeff (m := 4) (n := 2) (by omega) (by omega) rfl,
    show ((Finset.Icc 1 4).filter (fun j ↦ j % 2 = 4 % 2)) = {2, 4} by decide,
    Finset.sum_pair (by decide), evalZetaCoeff_4_2_2, evalZetaCoeff_4_2_4]
  push_cast
  ring

/-- `J(4, 4) = -496 * ζ(5) / (3 * π^4) + 2540 * ζ(7) / π^6` (`main.tex` line 755). -/
theorem tanhPowDivPowIntegral_four_four :
    tanhPowDivPowIntegral 4 4 =
      -496 * (riemannZeta 5).re / (3 * Real.pi ^ 4) +
        2540 * (riemannZeta 7).re / Real.pi ^ 6 := by
  rw [tanhPowDivPowIntegral_eq_sum_evalZetaCoeff le_rfl (by omega) rfl,
    show ((Finset.Icc 1 4).filter (fun j ↦ j % 2 = 4 % 2)) = {2, 4} by decide,
    Finset.sum_pair (by decide), evalZetaCoeff_4_4_2, evalZetaCoeff_4_4_4]
  push_cast
  ring

/-- `J(5, 3) = -7 * ζ(3) / π^2 + 310 * ζ(5) / π^4 - 1905 * ζ(7) / π^6`
(`main.tex` line 756). -/
theorem tanhPowDivPowIntegral_five_three :
    tanhPowDivPowIntegral 5 3 =
      -7 * (riemannZeta 3).re / Real.pi ^ 2 + 310 * (riemannZeta 5).re / Real.pi ^ 4 -
        1905 * (riemannZeta 7).re / Real.pi ^ 6 := by
  rw [tanhPowDivPowIntegral_eq_sum_evalZetaCoeff (m := 5) (n := 3) (by omega) (by omega) rfl,
    show ((Finset.Icc 1 5).filter (fun j ↦ j % 2 = 5 % 2)) = {1, 3, 5} by decide,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    evalZetaCoeff_5_3_1, evalZetaCoeff_5_3_3, evalZetaCoeff_5_3_5]
  push_cast
  ring

/-- `J(5, 5) = 31 * ζ(5) / π^4 - 3175 * ζ(7) / π^6 + 35770 * ζ(9) / π^8`
(`main.tex` line 757). -/
theorem tanhPowDivPowIntegral_five_five :
    tanhPowDivPowIntegral 5 5 =
      31 * (riemannZeta 5).re / Real.pi ^ 4 - 3175 * (riemannZeta 7).re / Real.pi ^ 6 +
        35770 * (riemannZeta 9).re / Real.pi ^ 8 := by
  rw [tanhPowDivPowIntegral_eq_sum_evalZetaCoeff le_rfl (by omega) rfl,
    show ((Finset.Icc 1 5).filter (fun j ↦ j % 2 = 5 % 2)) = {1, 3, 5} by decide,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    evalZetaCoeff_5_5_1, evalZetaCoeff_5_5_3, evalZetaCoeff_5_5_5]
  push_cast
  ring

/-- `J(6, 2) = 322 * ζ(3) / (15 * π^2) - 248 * ζ(5) / π^4 + 762 * ζ(7) / π^6`
(`main.tex` line 758). -/
theorem tanhPowDivPowIntegral_six_two :
    tanhPowDivPowIntegral 6 2 =
      322 * (riemannZeta 3).re / (15 * Real.pi ^ 2) - 248 * (riemannZeta 5).re / Real.pi ^ 4 +
        762 * (riemannZeta 7).re / Real.pi ^ 6 := by
  rw [tanhPowDivPowIntegral_eq_sum_evalZetaCoeff (m := 6) (n := 2) (by omega) (by omega) rfl,
    show ((Finset.Icc 1 6).filter (fun j ↦ j % 2 = 6 % 2)) = {2, 4, 6} by decide,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    evalZetaCoeff_6_2_2, evalZetaCoeff_6_2_4, evalZetaCoeff_6_2_6]
  push_cast
  ring

/-- `J(6, 4) = -2852 * ζ(5) / (15 * π^4) + 5080 * ζ(7) / π^6 - 28616 * ζ(9) / π^8`
(`main.tex` line 759). -/
theorem tanhPowDivPowIntegral_six_four :
    tanhPowDivPowIntegral 6 4 =
      -2852 * (riemannZeta 5).re / (15 * Real.pi ^ 4) +
        5080 * (riemannZeta 7).re / Real.pi ^ 6 - 28616 * (riemannZeta 9).re / Real.pi ^ 8 := by
  rw [tanhPowDivPowIntegral_eq_sum_evalZetaCoeff (m := 6) (n := 4) (by omega) (by omega) rfl,
    show ((Finset.Icc 1 6).filter (fun j ↦ j % 2 = 6 % 2)) = {2, 4, 6} by decide,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    evalZetaCoeff_6_4_2, evalZetaCoeff_6_4_4, evalZetaCoeff_6_4_6]
  push_cast
  ring

/-- `J(6, 6) = 5842 * ζ(7) / (5 * π^6) - 57232 * ζ(9) / π^8 + 515844 * ζ(11) / π^{10}`
(`main.tex` line 760). -/
theorem tanhPowDivPowIntegral_six_six :
    tanhPowDivPowIntegral 6 6 =
      5842 * (riemannZeta 7).re / (5 * Real.pi ^ 6) -
        57232 * (riemannZeta 9).re / Real.pi ^ 8 +
        515844 * (riemannZeta 11).re / Real.pi ^ 10 := by
  rw [tanhPowDivPowIntegral_eq_sum_evalZetaCoeff le_rfl (by omega) rfl,
    show ((Finset.Icc 1 6).filter (fun j ↦ j % 2 = 6 % 2)) = {2, 4, 6} by decide,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    evalZetaCoeff_6_6_2, evalZetaCoeff_6_6_4, evalZetaCoeff_6_6_6]
  push_cast
  ring

/-- `J(7, 7) = -127 * ζ(7) / π^6 + 1402184 * ζ(9) / (45 * π^8) - 1003030 * ζ(11) / π^{10}
+ 7568484 * ζ(13) / π^{12}` (`main.tex` lines 761–762). -/
theorem tanhPowDivPowIntegral_seven_seven :
    tanhPowDivPowIntegral 7 7 =
      -127 * (riemannZeta 7).re / Real.pi ^ 6 +
        1402184 * (riemannZeta 9).re / (45 * Real.pi ^ 8) -
        1003030 * (riemannZeta 11).re / Real.pi ^ 10 +
        7568484 * (riemannZeta 13).re / Real.pi ^ 12 := by
  rw [tanhPowDivPowIntegral_eq_sum_evalZetaCoeff le_rfl (by omega) rfl,
    show ((Finset.Icc 1 7).filter (fun j ↦ j % 2 = 7 % 2)) = {1, 3, 5, 7} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    evalZetaCoeff_7_7_1, evalZetaCoeff_7_7_3, evalZetaCoeff_7_7_5, evalZetaCoeff_7_7_7]
  push_cast
  ring

end Papers.arxiv_2310_19847
