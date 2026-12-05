module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ankit Pal, Kiran Kumari, "Euler-type
   integrals for the generalized hypergeometric matrix function", arXiv:2302.14322,
   https://arxiv.org/abs/2302.14322. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_14322.EulerTransforms

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.SpecialFunctions.Beta.Basic


/-!
# Generalized Argument Transformations: Theorem 6 and Corollary 3 Right-Hand Evaluation

Formalizes Theorem 6 (`\label{thm6}`, `main.tex:234-255`) and the unconditional Beta-integral
evaluation of the Corollary 3 right-hand side (`main.tex:261-266`) of Pal and Kumari,
*"Euler-type integrals for the generalized hypergeometric matrix function"* (`arXiv:2302.14322`);
the Corollary 3 counterexample, conditional/unconditional repairs, and the Remark following
Theorem 6 live in `AlternatingTransforms.lean`:

* `thm6_counterexample`: `Fin 1` counterexample (`w = 1/2`, `P = !![1]`, `Q = !![1]`,
  `R = !![2]`) refuting both the `tsum` equality and ordered partial-sum convergence of literal
  Theorem 6 when `|w| ≤ 1` or `|w + 1| ≤ 1`.
* `thm6_repaired_summable`, `thm6_repaired`: unconditional repair of Theorem 6 when `1 < w` or
  `w < -2` (so both `|(w + 1)⁻¹| < 1` and `|w⁻¹| < 1`, and `(w + 1) / w > 0`).
* `cor3_rhs_summable`, `cor3_rhs_eq_integral`: unconditional summability and Beta-integral
  evaluation of the Corollary 3 right-hand side (`w = -2`).

## Main declarations

* `thm6_counterexample`, `thm6_repaired_summable`, `thm6_repaired`.
* `cor3_rhs_summable`, `cor3_rhs_eq_integral`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2302.14322`), Section 2
(`thm6`, lines 234-255; right-hand evaluation of `cor3`, lines 261-266).

## Formalization Notes

In `main.tex:234-255`, Theorem 6 assumes only `w ∈ ℝ \ {0, -1}`, which allows `|w| ≤ 1` or
`|w + 1| ≤ 1` where the binomial expansion fails to converge (`thm6_counterexample` at `w = 1/2`).
Restricting Theorem 6 to `1 < w ∨ w < -2` yields unconditional summability and equality
(`thm6_repaired`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Polynomial Set Topology
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2302_14322

section HypergeomTransformHelpers

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma norm_matrixPochhammer_le (P : Matrix n n ℂ) (m : ℕ) :
    ‖matrixPochhammer P m‖ ≤ (ascPochhammer ℝ m).eval ‖P‖ := by
  rcases isEmpty_or_nonempty n with _ | _
  · rw [Subsingleton.elim (matrixPochhammer P m) 0, norm_zero]
    exact Nat.rec (by simp) (fun _ ih ↦ by rw [ascPochhammer_succ_eval]; positivity) m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [matrixPochhammer_succ, ascPochhammer_succ_eval]
    refine (norm_mul_le _ _).trans (mul_le_mul ih
      ((norm_add_le _ _).trans_eq (by rw [norm_smul, Complex.norm_natCast, norm_one, mul_one]))
      (norm_nonneg _) (le_trans (norm_nonneg _) ih))

private lemma summable_norm_matrixPochhammer_div_factorial (P : Matrix n n ℂ) {z : ℂ}
    (hz : ‖z‖ < 1) :
    Summable fun m : ℕ ↦ ‖((m.factorial : ℂ)⁻¹ * z ^ m) • matrixPochhammer P m‖ := by
  have hz' : |‖z‖| < 1 := by simpa [abs_of_nonneg (norm_nonneg z)] using hz
  refine (TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one hz'
    (r := ‖P‖)).summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
  have hm := Ring.factorial_nsmul_multichoose_eq_ascPochhammer ‖P‖ m
  rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at hm
  rw [norm_smul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow]
  refine (mul_le_mul_of_nonneg_left (norm_matrixPochhammer_le P m)
    (by positivity : 0 ≤ (m.factorial : ℝ)⁻¹ * ‖z‖ ^ m)).trans_eq ?_
  rw [← hm]; have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  field_simp [hfac]

private lemma commute_gammaPrefactor_three {P Q R : Matrix n n ℂ}
    (hPQ : Commute P Q) (hPR : Commute P R)
    (hQ : IsPositiveStable Q) (hR : IsPositiveStable R) (hRQ : IsPositiveStable (R - Q)) :
    Commute P (matrixGamma R * (matrixGamma Q)⁻¹ * (matrixGamma (R - Q))⁻¹) :=
  ((matrixGamma_comm hPR (isUnit_add_nat_smul_one_of_isPositiveStable hR)).mul_right
    (inv_matrixGamma_comm hPQ (isUnit_add_nat_smul_one_of_isPositiveStable hQ))).mul_right
    (inv_matrixGamma_comm (hPR.sub_right hPQ) (isUnit_add_nat_smul_one_of_isPositiveStable hRQ))

private lemma continuousOn_matrixPow_Ioo_beta (A B : Matrix n n ℂ) :
    ContinuousOn
      (fun u : ℝ ↦ matrixPow (u : ℂ) (A - 1) * matrixPow ((1 - u : ℝ) : ℂ) (B - 1))
      (Set.Ioo (0 : ℝ) 1) :=
  ((continuousOn_matrixPow_Ioi (A - 1)).mono Set.Ioo_subset_Ioi_self).mul
    ((continuousOn_matrixPow_Ioi (B - 1)).comp
      (continuous_const.sub continuous_id).continuousOn fun _ hu ↦ sub_pos.mpr hu.2)

private lemma fin_one_eq_smul_one (c : ℂ) :
    (Matrix.of ![![c]] : Matrix (Fin 1) (Fin 1) ℂ) = c • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  ext i j; fin_cases i; fin_cases j; simp

private def finOneReCLM : Matrix (Fin 1) (Fin 1) ℂ →L[ℝ] ℝ where
  toFun A := (A 0 0).re
  map_add' A B := Complex.add_re (A 0 0) (B 0 0)
  map_smul' r A := by simp
  cont := Complex.continuous_re.comp (Continuous.matrix_elem continuous_id 0 0)

private lemma integral_one_sub_sq_pow_ge (m : ℕ) :
    1 / (2 * Real.sqrt (2 * (m + 1 : ℝ))) ≤ ∫ u in Set.Ioo (0 : ℝ) 1, (1 - u ^ 2) ^ m := by
  let c : ℝ := (Real.sqrt (2 * (m + 1 : ℝ)))⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hc_lt : c < 1 := by
    have hs : 1 < Real.sqrt (2 * (m + 1 : ℝ)) :=
      Real.lt_sqrt_of_sq_lt (by linarith [Nat.cast_nonneg (α := ℝ) m])
    exact inv_lt_one_of_one_lt₀ hs
  have hint_full : IntegrableOn (fun u : ℝ ↦ (1 - u ^ 2) ^ m) (Set.Ioo (0 : ℝ) 1) :=
    ((continuous_const.sub (continuous_pow 2)).pow m).continuousOn.integrableOn_Icc.mono_set
      Set.Ioo_subset_Icc_self
  have hmono1 : (∫ u in Set.Ioo (0 : ℝ) c, (1 - u ^ 2) ^ m) ≤
      ∫ u in Set.Ioo (0 : ℝ) 1, (1 - u ^ 2) ^ m :=
    MeasureTheory.setIntegral_mono_set hint_full
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun u hu ↦
        pow_nonneg (by nlinarith [hu.1, hu.2]) m))
      (ae_of_all volume fun _ hu ↦ Set.Ioo_subset_Ioo_right hc_lt.le hu)
  have hpt : ∀ᵐ u ∂(volume.restrict (Set.Ioo (0 : ℝ) c)), (1 / 2 : ℝ) ≤ (1 - u ^ 2) ^ m := by
    rw [ae_restrict_iff' measurableSet_Ioo]; filter_upwards with u hu
    have huc : u ^ 2 ≤ c ^ 2 := by nlinarith [hu.1, hu.2]
    have hc2 : c ^ 2 = (2 * (m + 1 : ℝ))⁻¹ := by
      dsimp [c]; rw [inv_pow, Real.sq_sqrt (by positivity)]
    have hm_le : (m : ℝ) * u ^ 2 ≤ 1 / 2 := by
      rw [hc2] at huc
      calc (m : ℝ) * u ^ 2 ≤ (m : ℝ) * (2 * (m + 1 : ℝ))⁻¹ :=
            mul_le_mul_of_nonneg_left huc (Nat.cast_nonneg m)
        _ ≤ (m + 1 : ℝ) * (2 * (m + 1 : ℝ))⁻¹ :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 1 / 2 := by field_simp [show (m : ℝ) + 1 ≠ 0 by positivity]
    have hbern := one_add_mul_le_pow (a := -u ^ 2) (by
      have : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2, hc_lt]
      linarith) m
    rw [← sub_eq_add_neg] at hbern
    linarith
  have hhalf_int : (1 / 2 : ℝ) * c ≤ ∫ u in Set.Ioo (0 : ℝ) c, (1 - u ^ 2) ^ m := by
    have hc_const : (∫ _ in Set.Ioo (0 : ℝ) c, (1 / 2 : ℝ)) = (1 / 2 : ℝ) * c := by
      rw [MeasureTheory.setIntegral_const, Real.volume_real_Ioo_of_le hc_pos.le, sub_zero,
        smul_eq_mul, mul_comm]
    rw [← hc_const]
    exact MeasureTheory.integral_mono_ae (integrableOn_const (by simp))
      (hint_full.mono_set (Set.Ioo_subset_Ioo_right hc_lt.le)) hpt
  refine le_trans ?_ (hhalf_int.trans hmono1)
  dsimp [c]; ring_nf; rfl

private lemma integrableOn_betaKer_mul_one_sub_sq_pow {Q R : Matrix n n ℂ}
    (hQ : IsPositiveStable Q) (hRQ : IsPositiveStable (R - Q)) (m : ℕ) :
    IntegrableOn (fun u : ℝ ↦
      (matrixPow (u : ℂ) (Q - 1) * matrixPow ((1 - u : ℝ) : ℂ) (R - Q - 1)) *
        ((1 - (u : ℂ) ^ 2) ^ m • (1 : Matrix n n ℂ))) (Set.Ioo (0 : ℝ) 1) :=
  (integrableOn_matrixBeta hQ hRQ).norm.mono' (ContinuousOn.aestronglyMeasurable
    ((continuousOn_matrixPow_Ioo_beta Q (R - Q)).mul
      (((continuous_const.sub (Complex.continuous_ofReal.pow 2)).pow m).smul
        continuous_const).continuousOn) measurableSet_Ioo)
    ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun u hu ↦ by
      have hc : (1 - (u : ℂ) ^ 2) ^ m = (((1 - u ^ 2) ^ m : ℝ) : ℂ) := by push_cast; rfl
      rw [mul_smul_comm, Matrix.mul_one, norm_smul, hc, Complex.norm_real,
        Real.norm_of_nonneg (pow_nonneg (by nlinarith [hu.1, hu.2]) _)]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (pow_le_one₀ (by nlinarith [hu.1, hu.2]) (by nlinarith [hu.1]))))

private lemma norm_three_two_one_le {Q R : Matrix n n ℂ}
    (hQR : Commute Q R) (hQ : IsPositiveStable Q) (hR : IsPositiveStable R)
    (hRQ : IsPositiveStable (R - Q)) (m : ℕ) :
    ‖hypergeomMatrix3F2 (-(m : ℂ) • (1 : Matrix n n ℂ)) ((2⁻¹ : ℂ) • Q) ((2⁻¹ : ℂ) • (Q + 1))
        ((2⁻¹ : ℂ) • R) ((2⁻¹ : ℂ) • (R + 1)) 1‖ ≤
      ‖matrixGamma R * (matrixGamma Q)⁻¹ * (matrixGamma (R - Q))⁻¹‖ *
        ∫ u in Set.Ioo (0 : ℝ) 1,
          ‖matrixPow (u : ℂ) (Q - 1) * matrixPow ((1 - u : ℝ) : ℂ) (R - Q - 1)‖ := by
  let betaKer : ℝ → Matrix n n ℂ := fun u ↦
    matrixPow (u : ℂ) (Q - 1) * matrixPow ((1 - u : ℝ) : ℂ) (R - Q - 1)
  have hbeta_int : IntegrableOn betaKer (Set.Ioo (0 : ℝ) 1) := integrableOn_matrixBeta hQ hRQ
  have hint_prod : IntegrableOn (fun u : ℝ ↦
      betaKer u * ((1 - (u : ℂ) ^ 2) ^ m • (1 : Matrix n n ℂ))) (Set.Ioo (0 : ℝ) 1) :=
    integrableOn_betaKer_mul_one_sub_sq_pow hQ hRQ m
  rw [cor1 hQR hR hRQ m, ← integral_beta_one_sub_sq_pow_eq hQR hQ hR hRQ m]
  refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
    ((MeasureTheory.norm_integral_le_integral_norm _).trans
      (MeasureTheory.integral_mono_ae hint_prod.norm hbeta_int.norm ?_)) (norm_nonneg _))
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  have hc : (1 - (u : ℂ) ^ 2) ^ m = (((1 - u ^ 2) ^ m : ℝ) : ℂ) := by push_cast; rfl
  rw [mul_smul_comm, Matrix.mul_one, norm_smul, hc, Complex.norm_real,
    Real.norm_of_nonneg (pow_nonneg (by nlinarith [hu.1, hu.2]) _)]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (pow_le_one₀ (by nlinarith [hu.1, hu.2]) (by nlinarith [hu.1]))

private lemma summable_binom_mul_three_two_one {P Q R : Matrix n n ℂ}
    (hQR : Commute Q R) (hQ : IsPositiveStable Q) (hR : IsPositiveStable R)
    (hRQ : IsPositiveStable (R - Q)) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun m : ℕ ↦
      (z ^ m) • (matrixChoose (-P) m *
        hypergeomMatrix3F2 (-(m : ℂ) • (1 : Matrix n n ℂ)) ((2⁻¹ : ℂ) • Q) ((2⁻¹ : ℂ) • (Q + 1))
          ((2⁻¹ : ℂ) • R) ((2⁻¹ : ℂ) • (R + 1)) 1) := by
  let M : ℝ := ‖matrixGamma R * (matrixGamma Q)⁻¹ * (matrixGamma (R - Q))⁻¹‖ *
    ∫ u in Set.Ioo (0 : ℝ) 1,
      ‖matrixPow (u : ℂ) (Q - 1) * matrixPow ((1 - u : ℝ) : ℂ) (R - Q - 1)‖
  have hM : 0 ≤ M := mul_nonneg (norm_nonneg _) (integral_nonneg fun _ ↦ norm_nonneg _)
  have hz' : ‖-z‖ < 1 := by simpa using hz
  refine ((summable_norm_matrixPochhammer_div_factorial P hz').mul_left M).of_norm_bounded
    fun m ↦ ?_
  have hscalar : ‖(z ^ m) • matrixChoose (-P) m‖ =
      ‖((m.factorial : ℂ)⁻¹ * (-z) ^ m) • matrixPochhammer P m‖ := by
    rw [matrixChoose_neg, smul_smul, div_eq_inv_mul,
      show z ^ m * ((m.factorial : ℂ)⁻¹ * (-1 : ℂ) ^ m) =
        (m.factorial : ℂ)⁻¹ * (-z) ^ m by rw [neg_eq_neg_one_mul z, mul_pow]; ring]
  rw [← smul_mul_assoc, mul_comm M]
  refine (norm_mul_le _ _).trans ?_
  rw [hscalar]
  exact mul_le_mul_of_nonneg_left (norm_three_two_one_le hQR hQ hR hRQ m) (norm_nonneg _)

end HypergeomTransformHelpers

section TheoremSix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Concrete `Fin 1` counterexample (`w = 1/2`, `P = !![1]`, `Q = !![1]`, `R = !![2]`) satisfying
all §1/§2 and Theorem 6 hypotheses while refuting both the `tsum` equality and ordered partial-sum
convergence of Theorem 6 (`main.tex:234-255`). -/
theorem thm6_counterexample :
    let w : ℝ := 1 / 2
    let P : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of ![![(1 : ℂ)]]
    let Q : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of ![![(1 : ℂ)]]
    let R : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of ![![(2 : ℂ)]]
    w ≠ 0 ∧ w ≠ -1 ∧
      P.IsHermitian ∧ Q.IsHermitian ∧ R.IsHermitian ∧
      Commute P Q ∧ Commute P R ∧ Commute Q R ∧
      IsPositiveStable P ∧ IsPositiveStable Q ∧ IsPositiveStable R ∧
      IsPositiveStable (R - Q) ∧
      hypergeomMatrix3F2 P ((2⁻¹ : ℂ) • Q) ((2⁻¹ : ℂ) • (Q + 1))
        ((2⁻¹ : ℂ) • R) ((2⁻¹ : ℂ) • (R + 1)) (((w : ℂ) + 1)⁻¹) ≠
        matrixPow (((w + 1) / w : ℝ) : ℂ) P * ∑' m : ℕ,
          ((w : ℂ)⁻¹ ^ m) •
            (matrixChoose (-P) m *
              hypergeomMatrix3F2 (-(m : ℂ) • 1) ((2⁻¹ : ℂ) • Q) ((2⁻¹ : ℂ) • (Q + 1))
                ((2⁻¹ : ℂ) • R) ((2⁻¹ : ℂ) • (R + 1)) 1) ∧
      ¬ ∃ S : Matrix (Fin 1) (Fin 1) ℂ,
        Filter.Tendsto
          (fun N : ℕ ↦
            matrixPow (((w + 1) / w : ℝ) : ℂ) P * ∑ m ∈ Finset.range N,
              ((w : ℂ)⁻¹ ^ m) •
                (matrixChoose (-P) m *
                  hypergeomMatrix3F2 (-(m : ℂ) • 1) ((2⁻¹ : ℂ) • Q) ((2⁻¹ : ℂ) • (Q + 1))
                    ((2⁻¹ : ℂ) • R) ((2⁻¹ : ℂ) • (R + 1)) 1))
          Filter.atTop (𝓝 S) := by
  intro w P Q R
  have hw0 : w ≠ 0 := by norm_num
  have hw1 : w ≠ -1 := by norm_num
  have hP_s : P = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by simpa using fin_one_eq_smul_one 1
  have hQ_s : Q = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by simpa using fin_one_eq_smul_one 1
  have hR_s : R = (2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := fin_one_eq_smul_one 2
  have hRQ_s : R - Q = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    rw [hR_s, hQ_s]; ext i j; fin_cases i; fin_cases j; simp; norm_num
  have hHermP : P.IsHermitian := by rw [hP_s]; exact Matrix.isHermitian_one
  have hHermQ : Q.IsHermitian := by rw [hQ_s]; exact Matrix.isHermitian_one
  have hHermR : R.IsHermitian := by rw [hR_s]; ext i j; fin_cases i; fin_cases j; simp
  have hPQ : Commute P Q := by rw [hP_s, hQ_s]
  have hPR : Commute P R := by rw [hP_s]; exact Commute.one_left R
  have hQR : Commute Q R := by rw [hQ_s]; exact Commute.one_left R
  have hP := isPositiveStable_fin_one (c := (1 : ℂ)) (by norm_num)
  have hQ := isPositiveStable_fin_one (c := (1 : ℂ)) (by norm_num)
  have hR := isPositiveStable_fin_one (c := (2 : ℂ)) (by norm_num)
  have hRQ : IsPositiveStable (R - Q) := by rw [hRQ_s]; exact isPositiveStable_one
  have hG2 : matrixGamma R = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    have hc : ∀ k : ℕ, (2 : ℂ) ≠ -(k : ℂ) := fun k h ↦ by
      have hre := congrArg Complex.re h; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [hR_s, matrixGamma_smul_one hc, show (2 : ℂ) = ((1 : ℕ) : ℂ) + 1 by norm_num,
      Complex.Gamma_nat_eq_factorial, Nat.factorial_one, Nat.cast_one, one_smul]
  have hC_eq : matrixGamma R * (matrixGamma Q)⁻¹ * (matrixGamma (R - Q))⁻¹ = 1 := by
    rw [hG2, hRQ_s, hQ_s, matrixGamma_one]; simp
  have hpref : matrixPow (((w + 1) / w : ℝ) : ℂ) P = (3 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    rw [show (w + 1) / w = (3 : ℝ) by norm_num, Complex.ofReal_ofNat, hP_s]
    simpa using matrixPow_smul_one (n := Fin 1) (by norm_num : (3 : ℂ) ≠ 0) 1
  let rhsTerm : ℕ → Matrix (Fin 1) (Fin 1) ℂ := fun m ↦
    ((w : ℂ)⁻¹ ^ m) • (matrixChoose (-P) m *
      hypergeomMatrix3F2 (-(m : ℂ) • 1) ((2⁻¹ : ℂ) • Q) ((2⁻¹ : ℂ) • (Q + 1))
        ((2⁻¹ : ℂ) • R) ((2⁻¹ : ℂ) • (R + 1)) 1)
  have hrhs_eq : ∀ m : ℕ, matrixPow (((w + 1) / w : ℝ) : ℂ) P * rhsTerm m =
      (3 * (-2 : ℂ) ^ m * ((∫ u in Set.Ioo (0 : ℝ) 1, (1 - u ^ 2) ^ m : ℝ) : ℂ)) •
        (1 : Matrix (Fin 1) (Fin 1) ℂ) := fun m ↦ by
    have hch : matrixChoose (-P) m = ((-1 : ℂ) ^ m) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      have heval : (ascPochhammer ℂ m).eval 1 = (m.factorial : ℂ) := by
        induction m with
        | zero => simp
        | succ k ih => rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ, Nat.cast_mul]
                       push_cast; ring
      have hp : matrixPochhammer (1 : Matrix (Fin 1) (Fin 1) ℂ) m =
          (m.factorial : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
        simpa [heval] using matrixPochhammer_smul_one (n := Fin 1) 1 m
      have hf : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      rw [matrixChoose_neg, hP_s, hp, smul_smul, div_mul_cancel₀ _ hf]
    have hint_eq : hypergeomMatrix3F2 (-(m : ℂ) • 1) ((2⁻¹ : ℂ) • Q) ((2⁻¹ : ℂ) • (Q + 1))
        ((2⁻¹ : ℂ) • R) ((2⁻¹ : ℂ) • (R + 1)) 1 =
        ((∫ u in Set.Ioo (0 : ℝ) 1, (1 - u ^ 2) ^ m : ℝ) : ℂ) •
          (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      rw [cor1 hQR hR hRQ m, ← integral_beta_one_sub_sq_pow_eq hQR hQ hR hRQ m,
        hC_eq, Matrix.one_mul]
      have hcongr : Set.EqOn
          (fun u : ℝ ↦ matrixPow (u : ℂ) (Q - 1) * matrixPow ((1 - u : ℝ) : ℂ) (R - Q - 1) *
            ((1 - (u : ℂ) ^ 2) ^ m • (1 : Matrix (Fin 1) (Fin 1) ℂ)))
          (fun u : ℝ ↦ ((1 - u ^ 2) ^ m : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))
          (Set.Ioo (0 : ℝ) 1) := fun u _ ↦ by
        dsimp only
        rw [hRQ_s, hQ_s, sub_self]
        simp only [matrixPow_zero_exp, Matrix.one_mul]
        rw [← Complex.coe_smul]
        congr 1; push_cast; rfl
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hcongr]
      have hint_s : IntegrableOn (fun u : ℝ ↦ (1 - u ^ 2) ^ m) (Set.Ioo (0 : ℝ) 1) :=
        ((continuous_const.sub (continuous_pow 2)).pow m).continuousOn.integrableOn_Icc.mono_set
          Set.Ioo_subset_Icc_self
      let L1 : ℝ →L[ℝ] Matrix (Fin 1) (Fin 1) ℂ :=
        (ContinuousLinearMap.id ℝ ℝ).smulRight (1 : Matrix (Fin 1) (Fin 1) ℂ)
      have hL := L1.integral_comp_comm hint_s
      dsimp only [L1, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply] at hL
      rw [hL, Complex.coe_smul]
    dsimp only [rhsTerm]
    rw [hpref, hch, hint_eq, show (w : ℂ)⁻¹ = (2 : ℂ) by dsimp [w]; norm_num]
    simp only [smul_mul_assoc, mul_smul_comm, Matrix.mul_one, smul_smul]
    congr 1
    rw [show (-2 : ℂ) = 2 * (-1) by norm_num, mul_pow]; ring
  have hrhs_ge : ∀ m : ℕ, 3 / 4 ≤ ‖matrixPow (((w + 1) / w : ℝ) : ℂ) P * rhsTerm m‖ := fun m ↦ by
    have hm_pow : (m + 1 : ℝ) ≤ (4 : ℝ) ^ m := by
      induction m with
      | zero => norm_num
      | succ k ih =>
        have hk : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        rw [pow_succ']
        push_cast; linarith
    have hsqrt_le : Real.sqrt (2 * (m + 1 : ℝ)) ≤ 2 * (2 : ℝ) ^ m := by
      rw [Real.sqrt_le_left (by positivity)]
      have h4 : (4 : ℝ) ^ m = ((2 : ℝ) ^ m) ^ 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2 m, pow_mul]
      nlinarith [sq_nonneg ((2 : ℝ) ^ m)]
    have hnorm_eq : ‖matrixPow (((w + 1) / w : ℝ) : ℂ) P * rhsTerm m‖ =
        3 * (2 : ℝ) ^ m * ∫ u in Set.Ioo (0 : ℝ) 1, (1 - u ^ 2) ^ m := by
      rw [hrhs_eq m, norm_smul, norm_one, mul_one, norm_mul, norm_mul, Complex.norm_ofNat,
        norm_pow, norm_neg, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg
          (MeasureTheory.setIntegral_nonneg measurableSet_Ioo fun u hu ↦
            pow_nonneg (by nlinarith [hu.1, hu.2]) m)]
    rw [hnorm_eq]
    have hlow : 3 * (2 : ℝ) ^ m * (1 / (2 * Real.sqrt (2 * (m + 1 : ℝ)))) ≤
        3 * (2 : ℝ) ^ m * ∫ u in Set.Ioo (0 : ℝ) 1, (1 - u ^ 2) ^ m :=
      mul_le_mul_of_nonneg_left (integral_one_sub_sq_pow_ge m) (by positivity)
    have hden_le : 1 / (4 * (2 : ℝ) ^ m) ≤ 1 / (2 * Real.sqrt (2 * (m + 1 : ℝ))) :=
      div_le_div_of_nonneg_left zero_le_one
        (mul_pos two_pos (Real.sqrt_pos.mpr (by positivity))) (by linarith)
    have hlow2 : (3 / 4 : ℝ) ≤ 3 * (2 : ℝ) ^ m * (1 / (4 * (2 : ℝ) ^ m)) := by
      have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
      field_simp [h2m]; norm_num
    exact hlow2.trans ((mul_le_mul_of_nonneg_left hden_le (by positivity)).trans hlow)
  have hnot_tend : ¬ ∃ S : Matrix (Fin 1) (Fin 1) ℂ, Filter.Tendsto
      (fun N : ℕ ↦ matrixPow (((w + 1) / w : ℝ) : ℂ) P * ∑ m ∈ Finset.range N, rhsTerm m)
      Filter.atTop (𝓝 S) := by
    rintro ⟨S, hS⟩
    have hpref_inv : (matrixPow (((w + 1) / w : ℝ) : ℂ) P)⁻¹ *
        matrixPow (((w + 1) / w : ℝ) : ℂ) P = 1 := by
      rw [hpref]
      exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
        (isUnit_of_isPositiveStable (isPositiveStable_ofReal_smul_one (r := 3) (by norm_num))))
    have hS' : Filter.Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, rhsTerm m) Filter.atTop
        (𝓝 ((matrixPow (((w + 1) / w : ℝ) : ℂ) P)⁻¹ * S)) := by
      refine ((continuous_const_mul _).continuousAt.tendsto.comp hS).congr fun N ↦ ?_
      dsimp only [Function.comp_def]
      rw [← Matrix.mul_assoc, hpref_inv, Matrix.one_mul]
    have hdiff := (hS'.comp (Filter.tendsto_add_atTop_nat 1)).sub hS'
    rw [sub_self] at hdiff
    have hterm_zero : Filter.Tendsto
        (fun N : ℕ ↦ matrixPow (((w + 1) / w : ℝ) : ℂ) P * rhsTerm N) Filter.atTop (𝓝 0) := by
      have h0 : Filter.Tendsto rhsTerm Filter.atTop (𝓝 0) :=
        hdiff.congr fun N ↦ by dsimp [Function.comp_def]; rw [Finset.sum_range_succ]; abel
      simpa [mul_zero] using h0.const_mul _
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hterm_zero.norm (1 / 2) (by norm_num)
    have h1 := hN N le_rfl
    rw [Real.dist_eq, norm_zero, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
    linarith [hrhs_ge N]
  have hrhs_zero : ∑' m : ℕ, rhsTerm m = 0 := by
    refine tsum_eq_zero_of_not_summable fun hs ↦
      hnot_tend ⟨matrixPow (((w + 1) / w : ℝ) : ℂ) P * ∑' m, rhsTerm m, ?_⟩
    exact hs.hasSum.tendsto_sum_nat.const_mul _
  have hlhs_pos : 0 < (hypergeomMatrix3F2 P ((2⁻¹ : ℂ) • Q) ((2⁻¹ : ℂ) • (Q + 1))
      ((2⁻¹ : ℂ) • R) ((2⁻¹ : ℂ) • (R + 1)) (((w : ℂ) + 1)⁻¹) 0 0).re := by
    have hz_lt : ‖(((w : ℂ) + 1)⁻¹)‖ < 1 := by dsimp [w]; norm_num
    rw [thm1 hPQ hPR hQR hQ hR hRQ hz_lt, hC_eq, Matrix.one_mul]
    have hcongr : Set.EqOn
        (fun u : ℝ ↦ matrixPow (u : ℂ) (Q - 1) * matrixPow ((1 - u : ℝ) : ℂ) (R - Q - 1) *
          matrixPow (1 - ((w : ℂ) + 1)⁻¹ * (u : ℂ) ^ 2) (-P))
        (fun u : ℝ ↦ ((1 - 2 / 3 * u ^ 2) ^ (-1 : ℝ) : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))
        (Set.Ioo (0 : ℝ) 1) := fun u hu ↦ by
      dsimp only
      rw [hRQ_s, hQ_s, sub_self]
      simp only [matrixPow_zero_exp, Matrix.one_mul]
      have harg : 1 - ((w : ℂ) + 1)⁻¹ * (u : ℂ) ^ 2 = ((1 - 2 / 3 * u ^ 2 : ℝ) : ℂ) := by
        dsimp [w]; push_cast; ring
      have hpos_arg : 0 < 1 - 2 / 3 * u ^ 2 := by nlinarith [hu.1, hu.2]
      rw [harg, hP_s, show -(1 : Matrix (Fin 1) (Fin 1) ℂ) = ((-1 : ℝ) : ℂ) • 1 by simp,
        matrixPow_smul_one (Complex.ofReal_ne_zero.mpr hpos_arg.ne') ((-1 : ℝ) : ℂ),
        ← Complex.ofReal_cpow hpos_arg.le, Complex.coe_smul]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hcongr]
    have hint : IntegrableOn (fun u : ℝ ↦ (1 - 2 / 3 * u ^ 2) ^ (-1 : ℝ))
        (Set.Ioo (0 : ℝ) 1) :=
      ((ContinuousOn.rpow
          (continuous_const.sub (continuous_const.mul (continuous_pow 2))).continuousOn
        continuousOn_const fun u (hu : u ∈ Set.Icc (0 : ℝ) 1) ↦ Or.inl (by
          change 1 - 2 / 3 * u ^ 2 ≠ 0
          have hu2 : u ^ 2 ≤ 1 := pow_le_one₀ hu.1 hu.2
          linarith))).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hmap := finOneReCLM.integral_comp_comm (hint.smul_const (1 : Matrix (Fin 1) (Fin 1) ℂ))
    change finOneReCLM (∫ u in Set.Ioo (0 : ℝ) 1,
      ((1 - 2 / 3 * u ^ 2) ^ (-1 : ℝ) : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) > 0
    rw [← hmap]
    have hpt : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
        (1 : ℝ) ≤ finOneReCLM (((1 - 2 / 3 * u ^ 2) ^ (-1 : ℝ) : ℝ) •
          (1 : Matrix (Fin 1) (Fin 1) ℂ)) := fun u hu ↦ by
      change (1 : ℝ) ≤
        ((((1 - 2 / 3 * u ^ 2) ^ (-1 : ℝ) : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) 0 0).re
      rw [Matrix.smul_apply, Matrix.one_apply_eq, Complex.real_smul, mul_one,
        Complex.ofReal_re, Real.rpow_neg_one]
      exact one_le_inv₀ (by nlinarith [hu.1, hu.2]) |>.mpr (by nlinarith [hu.1, hu.2])
    have h_ge : (1 : ℝ) ≤ ∫ u in Set.Ioo (0 : ℝ) 1,
        finOneReCLM (((1 - 2 / 3 * u ^ 2) ^ (-1 : ℝ) : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
      have h1 : (∫ _ in Set.Ioo (0 : ℝ) 1, (1 : ℝ)) = 1 := by
        rw [MeasureTheory.setIntegral_const, Real.volume_real_Ioo_of_le zero_le_one, sub_zero,
          smul_eq_mul, mul_one]
      nth_rw 1 [← h1]
      exact MeasureTheory.integral_mono_ae (integrableOn_const (by simp))
        (finOneReCLM.integrable_comp (hint.smul_const 1))
        ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall hpt))
    linarith
  refine ⟨hw0, hw1, hHermP, hHermQ, hHermR, hPQ, hPR, hQR, hP, hQ, hR, hRQ, fun heq ↦ ?_, hnot_tend⟩
  have heq' : (hypergeomMatrix3F2 P ((2⁻¹ : ℂ) • Q) ((2⁻¹ : ℂ) • (Q + 1))
      ((2⁻¹ : ℂ) • R) ((2⁻¹ : ℂ) • (R + 1)) (((w : ℂ) + 1)⁻¹) 0 0).re = 0 := by
    rw [heq, hrhs_zero, Matrix.mul_zero]; simp
  linarith

/-- Unconditional summability of the repaired Theorem 6 right-hand series when `1 < w` or
`w < -2` (so `|w⁻¹| < 1`). -/
theorem thm6_repaired_summable {P Q R : Matrix n n ℂ}
    (hQR : Commute Q R) (hQ : IsPositiveStable Q) (hR : IsPositiveStable R)
    (hRQ : IsPositiveStable (R - Q)) {w : ℝ} (hw : 1 < w ∨ w < -2) :
    Summable fun m : ℕ ↦
      ((w : ℂ)⁻¹ ^ m) •
        (matrixChoose (-P) m *
          hypergeomMatrix3F2 (-(m : ℂ) • (1 : Matrix n n ℂ)) ((2⁻¹ : ℂ) • Q) ((2⁻¹ : ℂ) • (Q + 1))
            ((2⁻¹ : ℂ) • R) ((2⁻¹ : ℂ) • (R + 1)) 1) := by
  have hwnorm : ‖(w : ℂ)⁻¹‖ < 1 := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_lt_one_iff₀]
    rcases hw with hw | hw
    · exact Or.inr (by rw [abs_of_pos (by linarith)]; exact hw)
    · exact Or.inr (by rw [abs_of_neg (by linarith)]; linarith)
  exact summable_binom_mul_three_two_one hQR hQ hR hRQ hwnorm

/-- Repaired Theorem 6 (`main.tex:234-255`): restricting `w : ℝ` to `1 < w ∨ w < -2` guarantees both
`‖(w + 1 : ℂ)⁻¹‖ < 1` and `‖(w : ℂ)⁻¹‖ < 1` (and `(w + 1) / w > 0`), yielding the generalized
transformation unconditionally. -/
theorem thm6_repaired {P Q R : Matrix n n ℂ}
    (hPQ : Commute P Q) (hPR : Commute P R) (hQR : Commute Q R)
    (hQ : IsPositiveStable Q) (hR : IsPositiveStable R) (hRQ : IsPositiveStable (R - Q))
    {w : ℝ} (hw : 1 < w ∨ w < -2) :
    hypergeomMatrix3F2 P ((2⁻¹ : ℂ) • Q) ((2⁻¹ : ℂ) • (Q + 1))
        ((2⁻¹ : ℂ) • R) ((2⁻¹ : ℂ) • (R + 1)) (((w : ℂ) + 1)⁻¹) =
      matrixPow (((w + 1) / w : ℝ) : ℂ) P * ∑' m : ℕ,
        ((w : ℂ)⁻¹ ^ m) •
          (matrixChoose (-P) m *
            hypergeomMatrix3F2 (-(m : ℂ) • (1 : Matrix n n ℂ)) ((2⁻¹ : ℂ) • Q)
              ((2⁻¹ : ℂ) • (Q + 1)) ((2⁻¹ : ℂ) • R) ((2⁻¹ : ℂ) • (R + 1)) 1) := by
  rcases isEmpty_or_nonempty n with _ | _
  · exact Subsingleton.elim _ _
  have hw_ne : w ≠ 0 := by rcases hw with hw | hw <;> linarith
  have hw1_ne : w + 1 ≠ 0 := by rcases hw with hw | hw <;> linarith
  have hw_gt1 : 1 < |w| := by
    rcases hw with hw | hw
    · rw [abs_of_pos (by linarith)]; exact hw
    · rw [abs_of_neg (by linarith)]; linarith
  have hw1_gt1 : 1 < |w + 1| := by
    rcases hw with hw | hw
    · rw [abs_of_pos (by linarith)]; linarith
    · rw [abs_of_neg (by linarith)]; linarith
  have hz1 : ‖((w : ℂ) + 1)⁻¹‖ < 1 := by
    rw [norm_inv, show (w : ℂ) + 1 = ((w + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, inv_lt_one_iff₀]
    exact Or.inr hw1_gt1
  have hwinv_lt : ‖(w : ℂ)⁻¹‖ < 1 := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_lt_one_iff₀]
    exact Or.inr hw_gt1
  have hw_ratio_pos : 0 < w / (w + 1) := by
    rcases hw with hw | hw
    · exact div_pos (by linarith) (by linarith)
    · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
  have hw_inv_ratio_pos : 0 < (w + 1) / w := by
    rcases hw with hw | hw
    · exact div_pos (by linarith) (by linarith)
    · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
  let C_g := matrixGamma R * (matrixGamma Q)⁻¹ * (matrixGamma (R - Q))⁻¹
  let betaKer : ℝ → Matrix n n ℂ := fun u ↦
    matrixPow (u : ℂ) (Q - 1) * matrixPow ((1 - u : ℝ) : ℂ) (R - Q - 1)
  have hbeta_int : IntegrableOn betaKer (Set.Ioo (0 : ℝ) 1) := integrableOn_matrixBeta hQ hRQ
  have hcomm_Cg : Commute P C_g := commute_gammaPrefactor_three hPQ hPR hQ hR hRQ
  let pref := matrixPow (((w + 1) / w : ℝ) : ℂ) P
  let G : ℕ → ℝ → Matrix n n ℂ := fun m u ↦
    betaKer u * (((w : ℂ)⁻¹ * (1 - (u : ℂ) ^ 2)) ^ m • matrixChoose (-P) m)
  have hG_norm : ∀ m : ℕ, ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      ‖G m u‖ ≤ ‖((m.factorial : ℂ)⁻¹ * (-(w : ℂ)⁻¹) ^ m) • matrixPochhammer P m‖ *
        ‖betaKer u‖ := fun m u hu ↦ by
    have h1u : ‖(1 - (u : ℂ) ^ 2) ^ m‖ ≤ 1 := by
      have hc : (1 - (u : ℂ) ^ 2) ^ m = (((1 - u ^ 2) ^ m : ℝ) : ℂ) := by push_cast; rfl
      rw [hc, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (by nlinarith [hu.1, hu.2]) _)]
      exact pow_le_one₀ (by nlinarith [hu.1, hu.2]) (by nlinarith [hu.1])
    dsimp only [G]
    rw [mul_pow]
    have hnorm_fac : ‖((w : ℂ)⁻¹ ^ m * (1 - (u : ℂ) ^ 2) ^ m) • matrixChoose (-P) m‖ ≤
        ‖((m.factorial : ℂ)⁻¹ * (-(w : ℂ)⁻¹) ^ m) • matrixPochhammer P m‖ := by
      rw [matrixChoose_neg, smul_smul, div_eq_inv_mul,
        show ((w : ℂ)⁻¹ ^ m * (1 - (u : ℂ) ^ 2) ^ m) * ((m.factorial : ℂ)⁻¹ * (-1 : ℂ) ^ m) =
          (1 - (u : ℂ) ^ 2) ^ m * ((m.factorial : ℂ)⁻¹ * (-(w : ℂ)⁻¹) ^ m) by
          rw [neg_eq_neg_one_mul (w : ℂ)⁻¹, mul_pow]; ring,
        ← smul_smul, norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) h1u
    rw [mul_comm _ ‖betaKer u‖]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hnorm_fac (norm_nonneg _))
  have hG_int : ∀ m : ℕ, Integrable (G m) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := fun m ↦
    (hbeta_int.norm.const_mul _).mono' (ContinuousOn.aestronglyMeasurable
      ((continuousOn_matrixPow_Ioo_beta Q (R - Q)).mul
        ((((continuous_const.mul (continuous_const.sub
          (Complex.continuous_ofReal.pow 2))).pow m).smul continuous_const).continuousOn))
      measurableSet_Ioo)
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall (hG_norm m)))
  have hG_sum : Summable fun m : ℕ ↦ ∫ u in Set.Ioo (0 : ℝ) 1, ‖G m u‖ :=
    ((summable_norm_matrixPochhammer_div_factorial P (z := -(w : ℂ)⁻¹)
      (by simpa using hwinv_lt)).mul_left
      (∫ u in Set.Ioo (0 : ℝ) 1, ‖betaKer u‖)).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun m ↦
      (MeasureTheory.integral_mono_ae (hG_int m).norm (hbeta_int.norm.const_mul _)
        ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall (hG_norm m)))).trans_eq
        (by rw [MeasureTheory.integral_const_mul, mul_comm])
  have hswap := MeasureTheory.hasSum_integral_of_summable_integral_norm hG_int hG_sum
  have hcongr_sum : (∫ u in Set.Ioo (0 : ℝ) 1, ∑' m : ℕ, G m u) =
      ∫ u in Set.Ioo (0 : ℝ) 1, betaKer u * matrixPow (1 + (w : ℂ)⁻¹ * (1 - (u : ℂ) ^ 2)) (-P) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hzu : ‖(w : ℂ)⁻¹ * (1 - (u : ℂ) ^ 2)‖ < 1 := by
      rw [norm_mul]
      have h1u : ‖(1 - (u : ℂ) ^ 2)‖ ≤ 1 := by
        have hc : 1 - (u : ℂ) ^ 2 = ((1 - u ^ 2 : ℝ) : ℂ) := by push_cast; rfl
        rw [hc, Complex.norm_real, Real.norm_of_nonneg (by nlinarith [hu.1, hu.2])]
        nlinarith [hu.1, hu.2]
      exact (mul_le_of_le_one_right (norm_nonneg _) h1u).trans_lt hwinv_lt
    let Lu := ContinuousLinearMap.mul ℝ (Matrix n n ℂ) (betaKer u)
    simpa [G, Lu] using ((hasSum_matrixChoose_mul_pow (-P) hzu).map Lu Lu.continuous).tsum_eq
  rw [hcongr_sum] at hswap
  let LP := ContinuousLinearMap.mul ℝ (Matrix n n ℂ) (pref * C_g)
  have hterm_eq : ∀ m : ℕ, LP (∫ u in Set.Ioo (0 : ℝ) 1, G m u) =
      pref * (((w : ℂ)⁻¹ ^ m) • (matrixChoose (-P) m *
        hypergeomMatrix3F2 (-(m : ℂ) • (1 : Matrix n n ℂ)) ((2⁻¹ : ℂ) • Q) ((2⁻¹ : ℂ) • (Q + 1))
          ((2⁻¹ : ℂ) • R) ((2⁻¹ : ℂ) • (R + 1)) 1)) := fun m ↦ by
    dsimp only [LP, ContinuousLinearMap.mul_apply', G]
    have hcomm_ker : ∀ u : ℝ, Commute (matrixChoose (-P) m) (betaKer u) := fun u ↦
      (matrixPow_comm ((matrixChoose_comm hPQ.symm.neg_right m).symm.sub_right
        (Commute.one_right _))).mul_right
        (matrixPow_comm ((matrixChoose_comm
          (hPR.symm.sub_left hPQ.symm).neg_right m).symm.sub_right (Commute.one_right _)))
    have hterm_m := integral_beta_one_sub_sq_pow_eq hQR hQ hR hRQ m
    rw [← cor1 hQR hR hRQ m] at hterm_m
    have hint_beta : IntegrableOn (fun u : ℝ ↦
        betaKer u * ((1 - (u : ℂ) ^ 2) ^ m • (1 : Matrix n n ℂ))) (Set.Ioo (0 : ℝ) 1) :=
      integrableOn_betaKer_mul_one_sub_sq_pow hQ hRQ m
    let Lm := ContinuousLinearMap.mul ℝ (Matrix n n ℂ) ((w : ℂ)⁻¹ ^ m • matrixChoose (-P) m)
    have hLm := (Lm.integral_comp_comm hint_beta).symm
    dsimp only [Lm, ContinuousLinearMap.mul_apply'] at hLm
    have hcomm_ch_Cg : Commute (matrixChoose (-P) m) C_g :=
      (matrixChoose_comm hcomm_Cg.symm.neg_right m).symm
    rw [Matrix.mul_assoc pref C_g, ← hterm_m,
      ← Matrix.mul_assoc (matrixChoose (-P) m) C_g, hcomm_ch_Cg.eq, Matrix.mul_assoc C_g,
      ← mul_smul_comm ((w : ℂ)⁻¹ ^ m) C_g, ← smul_mul_assoc ((w : ℂ)⁻¹ ^ m) (matrixChoose (-P) m),
      hLm]
    congr 2
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ Eq.symm (by
      rw [smul_mul_assoc, ← Matrix.mul_assoc, (hcomm_ker u).eq, Matrix.mul_assoc, mul_smul_comm,
        Matrix.mul_one, mul_smul_comm, smul_smul, mul_pow, ← mul_smul_comm])
  have hhas := (hswap.map LP LP.continuous).congr_fun fun m ↦ (hterm_eq m).symm
  have hRHS_eq : (pref * C_g) * ∫ u in Set.Ioo (0 : ℝ) 1,
      betaKer u * matrixPow (1 + (w : ℂ)⁻¹ * (1 - (u : ℂ) ^ 2)) (-P) =
      pref * ∑' m : ℕ, ((w : ℂ)⁻¹ ^ m) • (matrixChoose (-P) m *
        hypergeomMatrix3F2 (-(m : ℂ) • (1 : Matrix n n ℂ)) ((2⁻¹ : ℂ) • Q) ((2⁻¹ : ℂ) • (Q + 1))
          ((2⁻¹ : ℂ) • R) ((2⁻¹ : ℂ) • (R + 1)) 1) := by
    have hLP_eq : LP (∫ u in Set.Ioo (0 : ℝ) 1,
        betaKer u * matrixPow (1 + (w : ℂ)⁻¹ * (1 - (u : ℂ) ^ 2)) (-P)) =
        (pref * C_g) * ∫ u in Set.Ioo (0 : ℝ) 1,
          betaKer u * matrixPow (1 + (w : ℂ)⁻¹ * (1 - (u : ℂ) ^ 2)) (-P) := rfl
    rw [← hLP_eq, ← hhas.tsum_eq]
    exact ((thm6_repaired_summable hQR hQ hR hRQ hw).hasSum.map (AddMonoidHom.mulLeft pref)
      (continuous_const.mul continuous_id)).tsum_eq
  rw [← hRHS_eq, thm1 hPQ hPR hQR hQ hR hRQ hz1]
  have hint_split : IntegrableOn
      (fun u : ℝ ↦ betaKer u * matrixPow (1 + (w : ℂ)⁻¹ * (1 - (u : ℂ) ^ 2)) (-P))
      (Set.Ioo (0 : ℝ) 1) := by
    obtain ⟨M₀, hM₀⟩ :=
      (isCompact_Icc (a := 1 - |w|⁻¹) (b := 1 + |w|⁻¹)).exists_bound_of_continuousOn
      ((continuousOn_matrixPow_Ioi (-P)).mono fun x hx ↦ Set.mem_Ioi.mpr (by
        have hinv1 : |w|⁻¹ < 1 := inv_lt_one_of_one_lt₀ hw_gt1
        linarith [(Set.mem_Icc.mp hx).1]))
    let M : ℝ := max M₀ 0
    have hcongr_w : ∀ u : ℝ, matrixPow (1 + (w : ℂ)⁻¹ * (1 - (u : ℂ) ^ 2)) (-P) =
        matrixPow ((1 + w⁻¹ * (1 - u ^ 2) : ℝ) : ℂ) (-P) := fun u ↦ by
      congr 1; push_cast; rfl
    refine (hbeta_int.norm.const_mul M).mono' (ContinuousOn.aestronglyMeasurable
      ((continuousOn_matrixPow_Ioo_beta Q (R - Q)).mul (ContinuousOn.congr
        ((continuousOn_matrixPow_Ioi (-P)).comp
          (continuous_const.add (continuous_const.mul
            (continuous_const.sub (continuous_pow 2)))).continuousOn
          fun u hu ↦ Set.mem_Ioi.mpr (by
            have h1u_nn : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
            have h1u_le : 1 - u ^ 2 ≤ 1 := by nlinarith [hu.1]
            have hinv1 : |w|⁻¹ < 1 := inv_lt_one_of_one_lt₀ hw_gt1
            have habs : |w⁻¹ * (1 - u ^ 2)| ≤ |w|⁻¹ := by
              rw [abs_mul, abs_inv, abs_of_nonneg h1u_nn]
              exact mul_le_of_le_one_right (inv_nonneg.mpr (abs_nonneg w)) h1u_le
            change 0 < 1 + w⁻¹ * (1 - u ^ 2)
            linarith [(abs_le.mp habs).1]))
        fun u _ ↦ hcongr_w u)) measurableSet_Ioo)
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun u hu ↦ by
        have h1u_nn : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
        have h1u_le : 1 - u ^ 2 ≤ 1 := by nlinarith [hu.1]
        have habs : |w⁻¹ * (1 - u ^ 2)| ≤ |w|⁻¹ := by
          rw [abs_mul, abs_inv, abs_of_nonneg h1u_nn]
          exact mul_le_of_le_one_right (inv_nonneg.mpr (abs_nonneg w)) h1u_le
        have hmem : 1 + w⁻¹ * (1 - u ^ 2) ∈ Set.Icc (1 - |w|⁻¹) (1 + |w|⁻¹) :=
          ⟨by linarith [(abs_le.mp habs).1], by linarith [(abs_le.mp habs).2]⟩
        rw [hcongr_w]
        exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left
          ((hM₀ _ hmem).trans (le_max_left _ _)) (norm_nonneg _)).trans_eq (mul_comm _ M))))
  have hcomm_pref_Cg : Commute pref C_g := (matrixPow_comm hcomm_Cg.symm).symm
  let Lpref := ContinuousLinearMap.mul ℝ (Matrix n n ℂ) pref
  have hLpref := (Lpref.integral_comp_comm hint_split).symm
  dsimp only [Lpref, ContinuousLinearMap.mul_apply'] at hLpref
  rw [hcomm_pref_Cg.eq, Matrix.mul_assoc C_g, hLpref]
  congr 1
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  have hcomm_pref_ker : Commute pref (betaKer u) :=
    (matrixPow_comm_matrixPow (hPQ.sub_right (Commute.one_right P))).mul_right
      (matrixPow_comm_matrixPow ((hPR.sub_right hPQ).sub_right (Commute.one_right P)))
  have h1wu_pos : 0 < 1 + w⁻¹ * (1 - u ^ 2) := by
    have h1u_nn : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    have h1u_le : 1 - u ^ 2 ≤ 1 := by nlinarith [hu.1]
    have hinv1 : |w|⁻¹ < 1 := inv_lt_one_of_one_lt₀ hw_gt1
    have habs : |w⁻¹ * (1 - u ^ 2)| ≤ |w|⁻¹ := by
      rw [abs_mul, abs_inv, abs_of_nonneg h1u_nn]
      exact mul_le_of_le_one_right (inv_nonneg.mpr (abs_nonneg w)) h1u_le
    linarith [(abs_le.mp habs).1]
  have harg_eq : 1 - ((w : ℂ) + 1)⁻¹ * (u : ℂ) ^ 2 =
      ((w / (w + 1) * (1 + w⁻¹ * (1 - u ^ 2)) : ℝ) : ℂ) := by
    have hw_c : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw_ne
    have hw1_c : (w : ℂ) + 1 ≠ 0 := by exact_mod_cast hw1_ne
    push_cast; field_simp [hw_c, hw1_c]; ring
  have hpow_pref : pref = matrixPow ((w / (w + 1) : ℝ) : ℂ) (-P) := by
    dsimp only [pref]
    rw [show (w + 1) / w = (w / (w + 1))⁻¹ by field_simp [hw_ne, hw1_ne],
      matrixPow_inv_ofReal hw_ratio_pos P]
  have harg_rhs : 1 + (w : ℂ)⁻¹ * (1 - (u : ℂ) ^ 2) =
      ((1 + w⁻¹ * (1 - u ^ 2) : ℝ) : ℂ) := by push_cast; rfl
  rw [← Matrix.mul_assoc pref (betaKer u), hcomm_pref_ker.eq, Matrix.mul_assoc (betaKer u) pref,
    hpow_pref, harg_rhs, ← matrixPow_ofReal_mul hw_ratio_pos h1wu_pos (-P), harg_eq]

end TheoremSix

section CorollaryThree

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Unconditional summability of the Corollary 3 right-hand series (`w = -2`). -/
theorem cor3_rhs_summable {P Q R : Matrix n n ℂ}
    (hQR : Commute Q R) (hQ : IsPositiveStable Q) (hR : IsPositiveStable R)
    (hRQ : IsPositiveStable (R - Q)) :
    Summable fun m : ℕ ↦
      ((-2 : ℂ)⁻¹ ^ m) •
        (matrixChoose (-P) m *
          hypergeomMatrix3F2 (-(m : ℂ) • (1 : Matrix n n ℂ)) ((2⁻¹ : ℂ) • Q) ((2⁻¹ : ℂ) • (Q + 1))
            ((2⁻¹ : ℂ) • R) ((2⁻¹ : ℂ) • (R + 1)) 1) :=
  summable_binom_mul_three_two_one hQR hQ hR hRQ (by norm_num : ‖(-2 : ℂ)⁻¹‖ < 1)

/-- Unconditional Beta-integral representation of the Corollary 3 right-hand side (`w = -2`):
`(1/2)^P * ∑' m, (-2)⁻ᵐ binom(-P, m) {}_3F_2(-mI, Q/2, (Q+I)/2; R/2, (R+I)/2; 1)` equals
`Γ(R) Γ(Q)⁻¹ Γ(R-Q)⁻¹ * ∫_0^1 u^{Q-1} (1-u)^{R-Q-1} (1 + u^2)^{-P} du`. -/
theorem cor3_rhs_eq_integral {P Q R : Matrix n n ℂ}
    (hPQ : Commute P Q) (hPR : Commute P R) (hQR : Commute Q R)
    (hQ : IsPositiveStable Q) (hR : IsPositiveStable R) (hRQ : IsPositiveStable (R - Q)) :
    matrixPow (1 / 2 : ℂ) P * ∑' m : ℕ,
        ((-2 : ℂ)⁻¹ ^ m) •
          (matrixChoose (-P) m *
            hypergeomMatrix3F2 (-(m : ℂ) • (1 : Matrix n n ℂ)) ((2⁻¹ : ℂ) • Q)
              ((2⁻¹ : ℂ) • (Q + 1)) ((2⁻¹ : ℂ) • R) ((2⁻¹ : ℂ) • (R + 1)) 1) =
      (matrixGamma R * (matrixGamma Q)⁻¹ * (matrixGamma (R - Q))⁻¹) *
        ∫ u in Set.Ioo (0 : ℝ) 1,
          matrixPow (u : ℂ) (Q - 1) * matrixPow ((1 - u : ℝ) : ℂ) (R - Q - 1) *
            matrixPow (1 + (u : ℂ) ^ 2) (-P) := by
  rcases isEmpty_or_nonempty n with _ | _
  · exact Subsingleton.elim _ _
  let C_g := matrixGamma R * (matrixGamma Q)⁻¹ * (matrixGamma (R - Q))⁻¹
  let betaKer : ℝ → Matrix n n ℂ := fun u ↦
    matrixPow (u : ℂ) (Q - 1) * matrixPow ((1 - u : ℝ) : ℂ) (R - Q - 1)
  have hbeta_int : IntegrableOn betaKer (Set.Ioo (0 : ℝ) 1) := integrableOn_matrixBeta hQ hRQ
  have hcomm_Cg : Commute P C_g := commute_gammaPrefactor_three hPQ hPR hQ hR hRQ
  let pref := matrixPow (1 / 2 : ℂ) P
  let G : ℕ → ℝ → Matrix n n ℂ := fun m u ↦
    betaKer u * (((-2 : ℂ)⁻¹ * (1 - (u : ℂ) ^ 2)) ^ m • matrixChoose (-P) m)
  have hG_norm : ∀ m : ℕ, ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      ‖G m u‖ ≤ ‖((m.factorial : ℂ)⁻¹ * (2 : ℂ)⁻¹ ^ m) • matrixPochhammer P m‖ *
        ‖betaKer u‖ := fun m u hu ↦ by
    have h1u : ‖(1 - (u : ℂ) ^ 2) ^ m‖ ≤ 1 := by
      have hc : (1 - (u : ℂ) ^ 2) ^ m = (((1 - u ^ 2) ^ m : ℝ) : ℂ) := by push_cast; rfl
      rw [hc, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (by nlinarith [hu.1, hu.2]) _)]
      exact pow_le_one₀ (by nlinarith [hu.1, hu.2]) (by nlinarith [hu.1])
    dsimp only [G]
    rw [mul_pow]
    have hnorm_fac : ‖((-2 : ℂ)⁻¹ ^ m * (1 - (u : ℂ) ^ 2) ^ m) • matrixChoose (-P) m‖ ≤
        ‖((m.factorial : ℂ)⁻¹ * (2 : ℂ)⁻¹ ^ m) • matrixPochhammer P m‖ := by
      rw [matrixChoose_neg, smul_smul, div_eq_inv_mul,
        show ((-2 : ℂ)⁻¹ ^ m * (1 - (u : ℂ) ^ 2) ^ m) * ((m.factorial : ℂ)⁻¹ * (-1 : ℂ) ^ m) =
          (1 - (u : ℂ) ^ 2) ^ m * ((m.factorial : ℂ)⁻¹ * (2 : ℂ)⁻¹ ^ m) by
          rw [inv_neg, neg_eq_neg_one_mul (2 : ℂ)⁻¹, mul_pow]
          have h1sq : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by rw [← mul_pow]; norm_num
          calc (((-1 : ℂ) ^ m * (2 : ℂ)⁻¹ ^ m) * (1 - (u : ℂ) ^ 2) ^ m) *
                ((m.factorial : ℂ)⁻¹ * (-1 : ℂ) ^ m)
              = (1 - (u : ℂ) ^ 2) ^ m *
                  ((m.factorial : ℂ)⁻¹ * (((-1 : ℂ) ^ m * (-1 : ℂ) ^ m) * (2 : ℂ)⁻¹ ^ m)) := by
                ring
            _ = (1 - (u : ℂ) ^ 2) ^ m * ((m.factorial : ℂ)⁻¹ * (2 : ℂ)⁻¹ ^ m) := by
                rw [h1sq, one_mul],
        ← smul_smul, norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) h1u
    rw [mul_comm _ ‖betaKer u‖]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hnorm_fac (norm_nonneg _))
  have hG_int : ∀ m : ℕ, Integrable (G m) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := fun m ↦
    (hbeta_int.norm.const_mul _).mono' (ContinuousOn.aestronglyMeasurable
      ((continuousOn_matrixPow_Ioo_beta Q (R - Q)).mul
        ((((continuous_const.mul (continuous_const.sub
          (Complex.continuous_ofReal.pow 2))).pow m).smul continuous_const).continuousOn))
      measurableSet_Ioo)
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall (hG_norm m)))
  have hG_sum : Summable fun m : ℕ ↦ ∫ u in Set.Ioo (0 : ℝ) 1, ‖G m u‖ :=
    ((summable_norm_matrixPochhammer_div_factorial P (by norm_num : ‖(2 : ℂ)⁻¹‖ < 1)).mul_left
      (∫ u in Set.Ioo (0 : ℝ) 1, ‖betaKer u‖)).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun m ↦
      (MeasureTheory.integral_mono_ae (hG_int m).norm (hbeta_int.norm.const_mul _)
        ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall (hG_norm m)))).trans_eq
        (by rw [MeasureTheory.integral_const_mul, mul_comm])
  have hswap := MeasureTheory.hasSum_integral_of_summable_integral_norm hG_int hG_sum
  have hcongr_sum : (∫ u in Set.Ioo (0 : ℝ) 1, ∑' m : ℕ, G m u) =
      ∫ u in Set.Ioo (0 : ℝ) 1,
        betaKer u * matrixPow (1 + (-2 : ℂ)⁻¹ * (1 - (u : ℂ) ^ 2)) (-P) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hzu : ‖(-2 : ℂ)⁻¹ * (1 - (u : ℂ) ^ 2)‖ < 1 := by
      rw [norm_mul, norm_inv, norm_neg, Complex.norm_ofNat]
      have h1u : ‖1 - (u : ℂ) ^ 2‖ ≤ 1 := by
        have hc : 1 - (u : ℂ) ^ 2 = ((1 - u ^ 2 : ℝ) : ℂ) := by push_cast; rfl
        rw [hc, Complex.norm_real, Real.norm_of_nonneg (by nlinarith [hu.1, hu.2])]
        nlinarith [hu.1, hu.2]
      linarith
    let Lu := ContinuousLinearMap.mul ℝ (Matrix n n ℂ) (betaKer u)
    simpa [G, Lu] using ((hasSum_matrixChoose_mul_pow (-P) hzu).map Lu Lu.continuous).tsum_eq
  rw [hcongr_sum] at hswap
  let LP := ContinuousLinearMap.mul ℝ (Matrix n n ℂ) (pref * C_g)
  have hterm_eq : ∀ m : ℕ, LP (∫ u in Set.Ioo (0 : ℝ) 1, G m u) =
      pref * (((-2 : ℂ)⁻¹ ^ m) • (matrixChoose (-P) m *
        hypergeomMatrix3F2 (-(m : ℂ) • (1 : Matrix n n ℂ)) ((2⁻¹ : ℂ) • Q) ((2⁻¹ : ℂ) • (Q + 1))
          ((2⁻¹ : ℂ) • R) ((2⁻¹ : ℂ) • (R + 1)) 1)) := fun m ↦ by
    dsimp only [LP, ContinuousLinearMap.mul_apply', G]
    have hcomm_ker : ∀ u : ℝ, Commute (matrixChoose (-P) m) (betaKer u) := fun u ↦
      (matrixPow_comm ((matrixChoose_comm hPQ.symm.neg_right m).symm.sub_right
        (Commute.one_right _))).mul_right
        (matrixPow_comm ((matrixChoose_comm
          (hPR.symm.sub_left hPQ.symm).neg_right m).symm.sub_right (Commute.one_right _)))
    have hterm_m := integral_beta_one_sub_sq_pow_eq hQR hQ hR hRQ m
    rw [← cor1 hQR hR hRQ m] at hterm_m
    have hint_beta : IntegrableOn (fun u : ℝ ↦
        betaKer u * ((1 - (u : ℂ) ^ 2) ^ m • (1 : Matrix n n ℂ))) (Set.Ioo (0 : ℝ) 1) :=
      integrableOn_betaKer_mul_one_sub_sq_pow hQ hRQ m
    let Lm := ContinuousLinearMap.mul ℝ (Matrix n n ℂ) ((-2 : ℂ)⁻¹ ^ m • matrixChoose (-P) m)
    have hLm := (Lm.integral_comp_comm hint_beta).symm
    dsimp only [Lm, ContinuousLinearMap.mul_apply'] at hLm
    have hcomm_ch_Cg : Commute (matrixChoose (-P) m) C_g :=
      (matrixChoose_comm hcomm_Cg.symm.neg_right m).symm
    rw [Matrix.mul_assoc pref C_g, ← hterm_m,
      ← Matrix.mul_assoc (matrixChoose (-P) m) C_g, hcomm_ch_Cg.eq, Matrix.mul_assoc C_g,
      ← mul_smul_comm ((-2 : ℂ)⁻¹ ^ m) C_g,
      ← smul_mul_assoc ((-2 : ℂ)⁻¹ ^ m) (matrixChoose (-P) m), hLm]
    congr 2
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ Eq.symm (by
      rw [smul_mul_assoc, ← Matrix.mul_assoc, (hcomm_ker u).eq, Matrix.mul_assoc, mul_smul_comm,
        Matrix.mul_one, mul_smul_comm, smul_smul, mul_pow, ← mul_smul_comm])
  have hhas := (hswap.map LP LP.continuous).congr_fun fun m ↦ (hterm_eq m).symm
  have hLHS_eq : pref * ∑' m : ℕ, ((-2 : ℂ)⁻¹ ^ m) • (matrixChoose (-P) m *
      hypergeomMatrix3F2 (-(m : ℂ) • (1 : Matrix n n ℂ)) ((2⁻¹ : ℂ) • Q) ((2⁻¹ : ℂ) • (Q + 1))
        ((2⁻¹ : ℂ) • R) ((2⁻¹ : ℂ) • (R + 1)) 1) =
      (pref * C_g) * ∫ u in Set.Ioo (0 : ℝ) 1,
        betaKer u * matrixPow (1 + (-2 : ℂ)⁻¹ * (1 - (u : ℂ) ^ 2)) (-P) := by
    have hLP_eq : LP (∫ u in Set.Ioo (0 : ℝ) 1,
        betaKer u * matrixPow (1 + (-2 : ℂ)⁻¹ * (1 - (u : ℂ) ^ 2)) (-P)) =
        (pref * C_g) * ∫ u in Set.Ioo (0 : ℝ) 1,
          betaKer u * matrixPow (1 + (-2 : ℂ)⁻¹ * (1 - (u : ℂ) ^ 2)) (-P) := rfl
    rw [← hLP_eq, ← hhas.tsum_eq]
    exact ((cor3_rhs_summable hQR hQ hR hRQ).hasSum.map (AddMonoidHom.mulLeft pref)
      (continuous_const.mul continuous_id)).tsum_eq.symm
  rw [hLHS_eq]
  have hint_ker_neg : IntegrableOn (fun u : ℝ ↦
      betaKer u * matrixPow (1 + (-2 : ℂ)⁻¹ * (1 - (u : ℂ) ^ 2)) (-P)) (Set.Ioo (0 : ℝ) 1) := by
    obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      ((continuousOn_matrixPow_Ioi (-P)).mono fun x hx ↦
        Set.mem_Ioi.mpr (by linarith [(Set.mem_Icc.mp hx).1]))
    let M : ℝ := max M₀ 0
    have hcongr_u : ∀ u : ℝ, matrixPow (1 + (-2 : ℂ)⁻¹ * (1 - (u : ℂ) ^ 2)) (-P) =
        matrixPow ((1 + (-2 : ℝ)⁻¹ * (1 - u ^ 2) : ℝ) : ℂ) (-P) := fun u ↦ by
      congr 1; push_cast; rfl
    refine (hbeta_int.norm.const_mul M).mono' (ContinuousOn.aestronglyMeasurable
      ((continuousOn_matrixPow_Ioo_beta Q (R - Q)).mul (ContinuousOn.congr
        ((continuousOn_matrixPow_Ioi (-P)).comp
          (continuous_const.add (continuous_const.mul
            (continuous_const.sub (continuous_pow 2)))).continuousOn
          fun u hu ↦ Set.mem_Ioi.mpr (by
            change 0 < 1 + (-2 : ℝ)⁻¹ * (1 - u ^ 2); nlinarith [hu.1, hu.2]))
        fun u _ ↦ hcongr_u u)) measurableSet_Ioo)
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun u hu ↦ by
        rw [hcongr_u]
        have hmem : 1 + (-2 : ℝ)⁻¹ * (1 - u ^ 2) ∈ Set.Icc (1 / 2 : ℝ) 1 :=
          ⟨by nlinarith [hu.1, hu.2], by nlinarith [hu.1, hu.2]⟩
        exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left
          ((hM₀ _ hmem).trans (le_max_left _ _)) (norm_nonneg _)).trans_eq (mul_comm _ M))))
  have hcomm_pref_Cg : Commute pref C_g := (matrixPow_comm hcomm_Cg.symm).symm
  let Lpref := ContinuousLinearMap.mul ℝ (Matrix n n ℂ) pref
  have hLpref := (Lpref.integral_comp_comm hint_ker_neg).symm
  dsimp only [Lpref, ContinuousLinearMap.mul_apply'] at hLpref
  rw [hcomm_pref_Cg.eq, Matrix.mul_assoc C_g, hLpref]
  congr 1
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  have hcomm_pref_ker : Commute pref (betaKer u) :=
    (matrixPow_comm_matrixPow (hPQ.sub_right (Commute.one_right P))).mul_right
      (matrixPow_comm_matrixPow ((hPR.sub_right hPQ).sub_right (Commute.one_right P)))
  have h1u2_pos : (0 : ℝ) < 1 + u ^ 2 := by positivity
  have harg_eq : 1 + (-2 : ℂ)⁻¹ * (1 - (u : ℂ) ^ 2) =
      (((1 / 2 : ℝ) * (1 + u ^ 2) : ℝ) : ℂ) := by push_cast; ring
  have hcancel : matrixPow (1 / 2 : ℂ) P * matrixPow ((1 / 2 : ℝ) : ℂ) (-P) = 1 := by
    rw [show ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by push_cast; rfl,
      ← matrixPow_add_of_commute (1 / 2 : ℂ) (Commute.refl P).neg_right, add_neg_cancel,
      matrixPow_zero_exp]
  rw [← Matrix.mul_assoc, hcomm_pref_ker.eq, Matrix.mul_assoc, harg_eq,
    matrixPow_ofReal_mul (by norm_num) h1u2_pos (-P), ← Matrix.mul_assoc pref, hcancel,
    Matrix.one_mul]
  congr 2; push_cast; rfl

end CorollaryThree

end Papers.arxiv_2302_14322
