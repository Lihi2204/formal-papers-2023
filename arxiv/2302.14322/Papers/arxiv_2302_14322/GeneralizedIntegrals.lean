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

public import Papers.arxiv_2302_14322.MatrixGammaBeta

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Generalized Euler-Type Integrals for Hypergeometric Matrix Functions

This module formalizes Theorems 4, 5, and 7 from Section 2 of Pal and Kumari's paper
*"Euler-type integrals for the generalized hypergeometric matrix function"* (`arXiv:2302.14322`):

* Theorem 4 (`thm4`): general `q`-parameter Euler integral representation for
  `{}_{q+1}F_q(P, Q/q, ..., (Q+(q-1)I)/q; R/q, ..., (R+(q-1)I)/q; z)` when `1 ≤ q` and `‖z‖ < 1`.
* Theorem 5 (`thm5_disproof`, `thm5_standing_nonvacuity`): disproof on `Fin 1` showing the claimed
  `q = 3, z = 1` transformation diverges exponentially on the right-hand side while the left-hand
  side converges to a strictly positive matrix, paired with a non-Hermitian `Fin 2` witness
  inhabiting all standing commuting and positive-stability assumptions.
* Theorem 7 (`thm7_counterexample`, `thm7_repaired`): concrete `Fin 1` counterexample to the
  literal `((Q + mI) / 2)` formula in `main.tex:308` at `q = 3`, together with the unconditionally
  proved repair replacing `(2⁻¹ : ℂ) • (Q + m • 1)` by `((q : ℂ)⁻¹) • (Q + m • 1)`.

## Main declarations

* `thm4`
* `thm5_disproof`, `thm5_standing_nonvacuity`
* `thm7_counterexample`, `thm7_repaired`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2302.14322`), Section 2:
* `\label{thm4}` (lines 270–282): `thm4`.
* `\label{thm5}` (lines 284–302): `thm5_disproof`, `thm5_standing_nonvacuity`.
* `\label{thm7}` (lines 305–324): `thm7_counterexample`, `thm7_repaired`.

## Formalization Notes

* In `\label{thm5}` (`main.tex:284–302`), expanding `(1 + u(1 + u))^{-P}` in powers of
  `u(1 + u)` fails to converge on `((√5 - 1)/2, 1)` where `u(1 + u) > 1`, so termwise
  integration produces exponentially divergent summands; disproved in `thm5_disproof`.
* In `\label{thm7}` (`main.tex:305–324`), the `${}_2F_1` parameter `((Q + mI)/2)` is a
  typographical carry-over from `q = 2` and should be `((Q + mI)/q)`; refuted in
  `thm7_counterexample` and proved after repair in `thm7_repaired`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Polynomial Set Topology
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2302_14322

section AnalyticHelpers

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma norm_matrixPochhammer_le_eval (P : Matrix n n ℂ) (m : ℕ) :
    ‖matrixPochhammer P m‖ ≤ (ascPochhammer ℝ m).eval ‖P‖ := by
  rcases isEmpty_or_nonempty n with _ | _
  · rw [Subsingleton.elim (matrixPochhammer P m) 0, norm_zero]
    induction m with
    | zero => simp
    | succ m ih => rw [ascPochhammer_succ_eval]; positivity
  induction m with
  | zero => simp
  | succ m ih =>
    rw [matrixPochhammer_succ, ascPochhammer_succ_eval]
    refine (norm_mul_le _ _).trans ?_
    have hfac : ‖P + (m : ℂ) • (1 : Matrix n n ℂ)‖ ≤ ‖P‖ + (m : ℝ) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Complex.norm_natCast, norm_one, mul_one]
    exact mul_le_mul ih hfac (norm_nonneg _) (le_trans (norm_nonneg _) ih)

private lemma summable_norm_pochhammer_div_factorial (P : Matrix n n ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun m : ℕ ↦ ((m.factorial : ℝ)⁻¹ * ‖z‖ ^ m) * (ascPochhammer ℝ m).eval ‖P‖ := by
  have hz' : |‖z‖| < 1 := by simpa [abs_of_nonneg (norm_nonneg z)] using hz
  have hu := (TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one hz' (r := ‖P‖)).summable
  refine hu.congr fun m ↦ ?_
  have hm := Ring.factorial_nsmul_multichoose_eq_ascPochhammer ‖P‖ m
  rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at hm
  have hfac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  rw [← hm]
  field_simp [hfac_ne]

private lemma continuousOn_matrixPow_one_sub_mul_pow (P : Matrix n n ℂ) {z : ℂ} (hz : ‖z‖ < 1)
    (q : ℕ) :
    ContinuousOn (fun u : ℝ ↦ matrixPow (1 - z * (u : ℂ) ^ q) (-P)) (Set.Icc (0 : ℝ) 1) := by
  have hcont_arg : Continuous fun u : ℝ ↦ (1 : ℂ) - z * (u : ℂ) ^ q :=
    continuous_const.sub (continuous_const.mul (Complex.continuous_ofReal.pow q))
  have hslit : ∀ u ∈ Set.Icc (0 : ℝ) 1, (1 : ℂ) - z * (u : ℂ) ^ q ∈ Complex.slitPlane := by
    intro u hu
    have hnorm : ‖-(z * (u : ℂ) ^ q)‖ < 1 := by
      rw [norm_neg, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hu.1]
      have hpow : u ^ q ≤ 1 := pow_le_one₀ hu.1 hu.2
      nlinarith [norm_nonneg z]
    simpa [sub_eq_add_neg] using Complex.mem_slitPlane_of_norm_lt_one hnorm
  have hlog : ContinuousOn (fun u : ℝ ↦ Complex.log (1 - z * (u : ℂ) ^ q)) (Set.Icc (0 : ℝ) 1) :=
    hcont_arg.continuousOn.clog hslit
  have hexp : Continuous fun c : ℂ ↦ NormedSpace.exp (c • (-P)) :=
    (differentiable_exp_smul_const ℂ (-P)).continuous
  simpa only [matrixPow_def, Function.comp_def] using hexp.comp_continuousOn hlog

private lemma norm_matrixPow_one_sub_mul_pow_le (P : Matrix n n ℂ) {z : ℂ} (hz : ‖z‖ < 1)
    (q : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ‖matrixPow (1 - z * (u : ℂ) ^ q) (-P)‖ ≤ M := by
  have hcont := (continuousOn_matrixPow_one_sub_mul_pow P hz q).norm
  obtain ⟨u₀, _, hu₀⟩ := isCompact_Icc.exists_isMaxOn ⟨0, by simp⟩ hcont
  refine ⟨max 0 ‖matrixPow (1 - z * ((u₀ : ℝ) : ℂ) ^ q) (-P)‖, le_max_left _ _, fun u hu ↦ ?_⟩
  exact (hu₀ hu).trans (le_max_right _ _)

private lemma matrixPow_add_nat_smul_one_sub_one (Q : Matrix n n ℂ) {u : ℝ} (hu : 0 < u)
    (k : ℕ) :
    matrixPow (u : ℂ) (Q + (k : ℂ) • (1 : Matrix n n ℂ) - 1) =
      ((u : ℂ) ^ k) • matrixPow (u : ℂ) (Q - 1) := by
  have hcomm : Commute (Q - 1) ((k : ℂ) • (1 : Matrix n n ℂ)) :=
    ((Commute.one_right _).smul_right _)
  have heq : Q + (k : ℂ) • (1 : Matrix n n ℂ) - 1 = (Q - 1) + (k : ℂ) • (1 : Matrix n n ℂ) := by
    abel
  rw [heq, matrixPow_add_of_commute (u : ℂ) hcomm,
    matrixPow_nat_smul_one (Complex.ofReal_ne_zero.mpr hu.ne') k, mul_smul_comm, Matrix.mul_one]

private lemma exists_norm_matrixPow_sub_one_bound [Nonempty n] {Q : Matrix n n ℂ}
    (hQ : IsPositiveStable Q) :
    ∃ C_Q : ℝ, 0 < C_Q ∧ ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      ‖matrixPow (u : ℂ) (Q - 1)‖ ≤ C_Q * u ^ (spectralMinRe Q / 2 - 1) := by
  have ha : 0 < spectralMinRe Q / 2 :=
    half_pos ((isPositiveStable_iff_spectralMinRe_pos Q).mp hQ)
  have hlt : spectralMinRe Q / 2 - 1 < spectralMinRe (Q - 1) := by
    rw [show Q - 1 = Q + ((-1 : ℝ) : ℂ) • (1 : Matrix n n ℂ) by simp [sub_eq_add_neg],
      spectralMinRe_add_ofReal_smul_one]
    linarith
  obtain ⟨C_Q, hCQ_pos, hCQ⟩ := norm_matrixPow_le_Ioc (Q - 1) hlt
  exact ⟨C_Q, hCQ_pos, fun u hu ↦ hCQ u ⟨hu.1, hu.2.le⟩⟩

private lemma integrableOn_rpow_sub_one {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun u : ℝ ↦ u ^ (r - 1)) (Set.Ioo (0 : ℝ) 1) := by
  have h := TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨hr, zero_lt_one⟩
  refine h.congr_fun (fun u _ ↦ ?_) measurableSet_Ioo
  simp

private lemma integral_rpow_sub_one {r : ℝ} (hr : 0 < r) :
    ∫ u in Set.Ioo (0 : ℝ) 1, u ^ (r - 1) = r⁻¹ := by
  have h := TauCeti.integral_rpow_mul_one_sub_rpow hr zero_lt_one
  rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ProbabilityTheory.beta_one_right hr, one_div] at h
  refine (MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_).trans h
  simp

private lemma smul_inv_eq_inv_smul_inv {c : ℂ} (hc : c ≠ 0) {A : Matrix n n ℂ}
    (hA : IsUnit A) : (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hmul : (c • A) * (c⁻¹ • A⁻¹) = 1 := by
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hc, one_smul, Matrix.mul_nonsing_inv A hdet]
  exact Matrix.inv_eq_right_inv hmul

private lemma genHypergeomTerm_thm4_eq {P Q R : Matrix n n ℂ} (hPQ : Commute P Q)
    (hPR : Commute P R) (hQR : Commute Q R) (hQ : IsPositiveStable Q)
    (hR : IsPositiveStable R) (hRQ : IsPositiveStable (R - Q)) {q : ℕ} (hq : 1 ≤ q) (z : ℂ)
    (m : ℕ) :
    genHypergeomTerm (P :: paramDivList Q q) (paramDivList R q) z m =
      (matrixGamma R * (matrixGamma Q)⁻¹ * (matrixGamma (R - Q))⁻¹) *
        ∫ u in Set.Ioo (0 : ℝ) 1,
          (matrixPow (u : ℂ) (Q - 1) * matrixPow ((1 - u : ℝ) : ℂ) (R - Q - 1)) *
            (((m.factorial : ℂ)⁻¹ * (z * (u : ℂ) ^ q) ^ m) • matrixPochhammer P m) := by
  have hq_ne : (q : ℂ) ^ (q * m) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
  have hQmul := matrixPochhammer_mul_eq Q hq m
  have hQprod : ((paramDivList Q q).map (matrixPochhammer · m)).prod =
      ((q : ℂ) ^ (q * m))⁻¹ • matrixPochhammer Q (q * m) := by
    rw [hQmul, smul_smul, inv_mul_cancel₀ hq_ne, one_smul]
  have hRprod := inv_paramDivList_prod_eq hR hq m
  have hterm :
      genHypergeomTerm (P :: paramDivList Q q) (paramDivList R q) z m =
        ((m.factorial : ℂ)⁻¹ * z ^ m) •
          (matrixPochhammer P m *
            (matrixGamma R * (matrixGamma Q)⁻¹ * (matrixGamma (R - Q))⁻¹ *
              matrixBeta (Q + ((q * m : ℕ) : ℂ) • 1) (R - Q))) := by
    rw [genHypergeomTerm_def, List.map_cons, List.prod_cons, hQprod, hRprod, Matrix.mul_assoc,
      smul_mul_smul_comm, inv_mul_cancel₀ hq_ne, one_smul,
      matrixPochhammer_div_eq_beta hQR hQ hRQ (q * m)]
  let C_G : Matrix n n ℂ := matrixGamma R * (matrixGamma Q)⁻¹ * (matrixGamma (R - Q))⁻¹
  have hQu := isUnit_add_nat_smul_one_of_isPositiveStable hQ
  have hRu := isUnit_add_nat_smul_one_of_isPositiveStable hR
  have hRQu := isUnit_add_nat_smul_one_of_isPositiveStable hRQ
  have hP_comm_CG : Commute (matrixPochhammer P m) C_G :=
    (matrixPochhammer_comm
      (((matrixGamma_comm hPR hRu).mul_right (inv_matrixGamma_comm hPQ hQu)).mul_right
        (inv_matrixGamma_comm (hPR.sub_right hPQ) hRQu)).symm m).symm
  have hQm : IsPositiveStable (Q + ((q * m : ℕ) : ℂ) • (1 : Matrix n n ℂ)) :=
    isPositiveStable_add_smul_one hQ (by rw [Complex.natCast_re]; positivity)
  have hint_beta : IntegrableOn
      (fun u : ℝ ↦ matrixPow (u : ℂ) (Q + ((q * m : ℕ) : ℂ) • 1 - 1) *
        matrixPow ((1 - u : ℝ) : ℂ) (R - Q - 1)) (Set.Ioo (0 : ℝ) 1) :=
    integrableOn_matrixBeta hQm hRQ
  have hpull_P : matrixPochhammer P m * matrixBeta (Q + ((q * m : ℕ) : ℂ) • 1) (R - Q) =
      ∫ u in Set.Ioo (0 : ℝ) 1,
        (matrixPow (u : ℂ) (Q + ((q * m : ℕ) : ℂ) • 1 - 1) *
          matrixPow ((1 - u : ℝ) : ℂ) (R - Q - 1)) * matrixPochhammer P m := by
    rw [matrixBeta_def]
    let L : Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
      ContinuousLinearMap.mul ℝ (Matrix n n ℂ) (matrixPochhammer P m)
    have hL := (L.integral_comp_comm hint_beta).symm
    dsimp only [L, ContinuousLinearMap.mul_apply'] at hL
    rw [hL]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
    have hc1 : Commute (matrixPochhammer P m)
        (matrixPow (u : ℂ) (Q + ((q * m : ℕ) : ℂ) • 1 - 1)) :=
      matrixPow_comm (matrixPochhammer_comm
        ((hPQ.add_right ((Commute.one_right P).smul_right _)).sub_right
          (Commute.one_right P)).symm m).symm
    have hc2 : Commute (matrixPochhammer P m) (matrixPow ((1 - u : ℝ) : ℂ) (R - Q - 1)) :=
      matrixPow_comm (matrixPochhammer_comm
        ((hPR.sub_right hPQ).sub_right (Commute.one_right P)).symm m).symm
    exact (hc1.mul_right hc2).eq
  rw [hterm]
  change ((m.factorial : ℂ)⁻¹ * z ^ m) • (matrixPochhammer P m *
      (C_G * matrixBeta (Q + ((q * m : ℕ) : ℂ) • 1) (R - Q))) = _
  rw [← Matrix.mul_assoc, hP_comm_CG.eq, Matrix.mul_assoc, hpull_P, ← mul_smul_comm]
  congr 1
  rw [← MeasureTheory.integral_smul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  rw [matrixPow_add_nat_smul_one_sub_one Q hu.1 (q * m), smul_mul_assoc, smul_mul_assoc,
    smul_smul, pow_mul, mul_assoc, ← mul_pow, mul_smul_comm]

end AnalyticHelpers

section Theorem4

/-- **Theorem 4** (`main.tex:270-282`): general `q`-parameter Euler-type integral representation
for `{}_{q+1}F_q(P, Q/q, ..., (Q+(q-1)I)/q; R/q, ..., (R+(q-1)I)/q; z)` when `1 ≤ q`, `‖z‖ < 1`,
`P, Q, R` pairwise commute, and `Q, R, R - Q` are positive stable. -/
theorem thm4 {n : Type*} [Fintype n] [DecidableEq n] {P Q R : Matrix n n ℂ} {q : ℕ} {z : ℂ}
    (hPQ : Commute P Q) (hPR : Commute P R) (hQR : Commute Q R) (hQ : IsPositiveStable Q)
    (hR : IsPositiveStable R) (hRQ : IsPositiveStable (R - Q)) (hq : 1 ≤ q) (hz : ‖z‖ < 1) :
    genHypergeomMatrix (P :: paramDivList Q q) (paramDivList R q) z =
      matrixGamma R * (matrixGamma Q)⁻¹ * (matrixGamma (R - Q))⁻¹ *
        ∫ u in Set.Ioo (0 : ℝ) 1,
          matrixPow (u : ℂ) (Q - 1) * matrixPow ((1 - u : ℝ) : ℂ) (R - Q - 1) *
            matrixPow (1 - z * (u : ℂ) ^ q) (-P) := by
  rcases isEmpty_or_nonempty n with _ | _
  · exact Subsingleton.elim _ _
  let B : ℝ → Matrix n n ℂ := fun u ↦
    matrixPow (u : ℂ) (Q - 1) * matrixPow ((1 - u : ℝ) : ℂ) (R - Q - 1)
  let F : ℕ → ℝ → Matrix n n ℂ := fun m u ↦
    B u * (((m.factorial : ℂ)⁻¹ * (z * (u : ℂ) ^ q) ^ m) • matrixPochhammer P m)
  have hB_int : IntegrableOn B (Set.Ioo (0 : ℝ) 1) := integrableOn_matrixBeta hQ hRQ
  have hnorm_fac : ∀ m : ℕ, ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      ‖F m u‖ ≤ (((m.factorial : ℝ)⁻¹ * ‖z‖ ^ m) * ‖matrixPochhammer P m‖) * ‖B u‖ := by
    intro m u hu
    have hzu_le : ‖z * (u : ℂ) ^ q‖ ≤ ‖z‖ := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hu.1.le]
      exact mul_le_of_le_one_right (norm_nonneg z) (pow_le_one₀ hu.1.le hu.2.le)
    have hfac_le : ‖((m.factorial : ℂ)⁻¹ * (z * (u : ℂ) ^ q) ^ m) • matrixPochhammer P m‖ ≤
        ((m.factorial : ℝ)⁻¹ * ‖z‖ ^ m) * ‖matrixPochhammer P m‖ := by
      rw [norm_smul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hzu_le m) (by positivity)) (norm_nonneg _)
    calc ‖F m u‖ ≤ ‖B u‖ *
          ‖((m.factorial : ℂ)⁻¹ * (z * (u : ℂ) ^ q) ^ m) • matrixPochhammer P m‖ :=
          norm_mul_le _ _
      _ ≤ ‖B u‖ * (((m.factorial : ℝ)⁻¹ * ‖z‖ ^ m) * ‖matrixPochhammer P m‖) :=
          mul_le_mul_of_nonneg_left hfac_le (norm_nonneg _)
      _ = (((m.factorial : ℝ)⁻¹ * ‖z‖ ^ m) * ‖matrixPochhammer P m‖) * ‖B u‖ := mul_comm _ _
  have hF_int : ∀ m : ℕ, Integrable (F m) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    intro m
    let c_m : ℝ := ((m.factorial : ℝ)⁻¹ * ‖z‖ ^ m) * ‖matrixPochhammer P m‖
    refine (hB_int.norm.const_mul c_m).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
      have hB_cont : ContinuousOn B (Set.Ioo (0 : ℝ) 1) := by
        refine ((continuousOn_matrixPow_Ioi (Q - 1)).mono
          fun (_ : ℝ) (hu : _ ∈ Set.Ioo (0 : ℝ) 1) ↦ hu.1).mul ?_
        exact (continuousOn_matrixPow_Ioi (R - Q - 1)).comp
          (continuous_const.sub continuous_id).continuousOn fun _ hu ↦ sub_pos.mpr hu.2
      have hS_cont : Continuous fun u : ℝ ↦
          (((m.factorial : ℂ)⁻¹ * (z * (u : ℂ) ^ q) ^ m) • matrixPochhammer P m) :=
        (continuous_const.mul ((continuous_const.mul (Complex.continuous_ofReal.pow q)).pow m)).smul
          continuous_const
      exact hB_cont.mul hS_cont.continuousOn
    · rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards with u hu
      exact hnorm_fac m u hu
  have hF_sum : Summable fun m : ℕ ↦ ∫ u in Set.Ioo (0 : ℝ) 1, ‖F m u‖ := by
    let I_B : ℝ := ∫ u in Set.Ioo (0 : ℝ) 1, ‖B u‖
    have hIB_nn : 0 ≤ I_B := MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _
    refine ((summable_norm_pochhammer_div_factorial P hz).mul_right I_B).of_nonneg_of_le
      (fun m ↦ MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
    let c_m : ℝ := ((m.factorial : ℝ)⁻¹ * ‖z‖ ^ m) * (ascPochhammer ℝ m).eval ‖P‖
    have hpt : ∀ᵐ u ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), ‖F m u‖ ≤ c_m * ‖B u‖ := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards with u hu
      refine (hnorm_fac m u hu).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      exact mul_le_mul_of_nonneg_left (norm_matrixPochhammer_le_eval P m) (by positivity)
    have hint_le := MeasureTheory.integral_mono_ae (hF_int m).norm (hB_int.norm.const_mul c_m) hpt
    simpa only [MeasureTheory.integral_const_mul, mul_comm c_m I_B] using hint_le
  have hhas := MeasureTheory.hasSum_integral_of_summable_integral_norm hF_int hF_sum
  have hcongr : ∫ u in Set.Ioo (0 : ℝ) 1, (∑' m : ℕ, F m u) =
      ∫ u in Set.Ioo (0 : ℝ) 1, B u * matrixPow (1 - z * (u : ℂ) ^ q) (-P) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hzu_lt : ‖z * (u : ℂ) ^ q‖ < 1 := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hu.1.le]
      exact (mul_le_of_le_one_right (norm_nonneg z) (pow_le_one₀ hu.1.le hu.2.le)).trans_lt hz
    have hpow_sum := hasSum_matrixPochhammer_div_factorial P hzu_lt
    exact (hpow_sum.map (AddMonoidHom.mulLeft (B u)) (continuous_const.mul continuous_id)).tsum_eq
  rw [hcongr] at hhas
  let C_G : Matrix n n ℂ := matrixGamma R * (matrixGamma Q)⁻¹ * (matrixGamma (R - Q))⁻¹
  have hLHS_has := hhas.map (AddMonoidHom.mulLeft C_G) (continuous_const.mul continuous_id)
  have hLHS_has' : HasSum (genHypergeomTerm (P :: paramDivList Q q) (paramDivList R q) z)
      (C_G * ∫ u in Set.Ioo (0 : ℝ) 1, B u * matrixPow (1 - z * (u : ℂ) ^ q) (-P)) :=
    hLHS_has.congr_fun fun m ↦ genHypergeomTerm_thm4_eq hPQ hPR hQR hQ hR hRQ hq z m
  rw [genHypergeomMatrix_def]
  exact hLHS_has'.tsum_eq

end Theorem4

section FinHelpers

private lemma isPositiveStable_upper_fin_two {a b d : ℂ} (ha : 0 < a.re) (hd : 0 < d.re) :
    IsPositiveStable (Matrix.of ![![a, b], ![0, d]]) := by
  rw [isPositiveStable_def]
  intro z hz
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det] at hz
  have hdet : (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Matrix.of ![![a, b], ![0, d]]).det =
      (z - a) * (z - d) := by
    rw [Matrix.det_fin_two]
    simp
  rw [hdet, isUnit_iff_ne_zero, not_not, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hz
  rcases hz with rfl | rfl <;> assumption

private lemma fin_one_eq_smul_one (c : ℂ) :
    (Matrix.of ![![c]] : Matrix (Fin 1) (Fin 1) ℂ) = c • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  ext i j; fin_cases i; fin_cases j; simp

private lemma ascPochhammer_eval_one (m : ℕ) : (ascPochhammer ℂ m).eval 1 = (m.factorial : ℂ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ, Nat.cast_mul]
    push_cast; ring

private lemma ascPochhammer_eval_two (m : ℕ) :
    (ascPochhammer ℂ m).eval 2 = ((m + 1).factorial : ℂ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval, ih, show m + 1 + 1 = (m + 1) + 1 from rfl,
      Nat.factorial_succ (m + 1), Nat.cast_mul]
    push_cast; ring

private lemma ascPochhammer_eval_three (m : ℕ) :
    2 * (ascPochhammer ℂ m).eval 3 = ((m + 2).factorial : ℂ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval, ← mul_assoc, ih, show m + 1 + 2 = (m + 2) + 1 from rfl,
      Nat.factorial_succ (m + 2), Nat.cast_mul]
    push_cast; ring

private lemma matrixPochhammer_fin_one_one (m : ℕ) :
    matrixPochhammer (1 : Matrix (Fin 1) (Fin 1) ℂ) m =
      (m.factorial : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  simpa only [one_smul, ascPochhammer_eval_one] using matrixPochhammer_smul_one (n := Fin 1) 1 m

private lemma paramDivList_one_three_prod (k : ℕ) :
    ((paramDivList (1 : Matrix (Fin 1) (Fin 1) ℂ) 3).map (matrixPochhammer · k)).prod =
      ((3 : ℂ) ^ (3 * k))⁻¹ •
        (((3 * k).factorial : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
  have h3_ne : (3 : ℂ) ^ (3 * k) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hmul := matrixPochhammer_mul_eq (1 : Matrix (Fin 1) (Fin 1) ℂ) (by omega : 1 ≤ 3) k
  have hprod : ((paramDivList (1 : Matrix (Fin 1) (Fin 1) ℂ) 3).map (matrixPochhammer · k)).prod =
      ((3 : ℂ) ^ (3 * k))⁻¹ • matrixPochhammer (1 : Matrix (Fin 1) (Fin 1) ℂ) (3 * k) := by
    rw [show ((3 : ℕ) : ℂ) = (3 : ℂ) from rfl] at hmul
    rw [hmul, smul_smul, inv_mul_cancel₀ h3_ne, one_smul]
  rw [hprod, matrixPochhammer_fin_one_one]

private lemma matrixGamma_nat_succ_smul_one {n : Type*} [Fintype n] [DecidableEq n] (k : ℕ) :
    matrixGamma (((k + 1 : ℕ) : ℂ) • (1 : Matrix n n ℂ)) =
      (k.factorial : ℂ) • (1 : Matrix n n ℂ) := by
  have hc : ∀ m : ℕ, ((k + 1 : ℕ) : ℂ) ≠ -(m : ℂ) := fun m h ↦ by
    have hre := congrArg Complex.re h
    simp at hre
    linarith
  rw [matrixGamma_smul_one hc, Nat.cast_add, Nat.cast_one, Complex.Gamma_nat_eq_factorial]

private lemma ascPochhammer_eval_nat_add_one_div_add_two (m k : ℕ) :
    (ascPochhammer ℂ k).eval (m + 1 : ℂ) / (ascPochhammer ℂ k).eval (m + 2 : ℂ) =
      (m + 1 : ℂ) / (m + k + 1 : ℂ) := by
  induction k with
  | zero =>
    have hm1 : (m : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero m
    simp [div_self hm1]
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    have hden1 : (m + 2 : ℂ) + k ≠ 0 := by
      have : (m + k + 2 : ℕ) ≠ 0 := by omega
      exact_mod_cast (show ((m + k + 2 : ℕ) : ℂ) = (m + 2 : ℂ) + k by push_cast; ring) ▸
        Nat.cast_ne_zero.mpr this
    have hmk1 : (m + k + 1 : ℂ) ≠ 0 := by
      have : (m + k + 1 : ℕ) ≠ 0 := by omega
      exact_mod_cast (show ((m + k + 1 : ℕ) : ℂ) = (m + k + 1 : ℂ) by push_cast; ring) ▸
        Nat.cast_ne_zero.mpr this
    have hmk2 : (m + (k + 1 : ℕ) + 1 : ℂ) ≠ 0 := by
      have : (m + k + 2 : ℕ) ≠ 0 := by omega
      exact_mod_cast (show ((m + k + 2 : ℕ) : ℂ) = (m + (k + 1 : ℕ) + 1 : ℂ) by
        push_cast; ring) ▸ Nat.cast_ne_zero.mpr this
    rw [mul_div_mul_comm, ih]
    field_simp [hden1, hmk1, hmk2]
    push_cast; ring

private lemma two_mul_add_one_le_two_pow {m : ℕ} (hm : 3 ≤ m) : 2 * m + 1 ≤ 2 ^ m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction d with
  | zero => norm_num
  | succ d ih =>
    have hpow : 2 ^ (3 + (d + 1)) = 2 * 2 ^ (3 + d) := by rw [← add_assoc, pow_succ']
    omega

private def finOneReHom : Matrix (Fin 1) (Fin 1) ℂ →+ ℝ where
  toFun A := (A 0 0).re
  map_zero' := by simp
  map_add' A B := by simp

private lemma continuous_finOneReHom : Continuous finOneReHom :=
  Complex.continuous_re.comp ((continuous_apply_apply (0 : Fin 1) 0).comp continuous_id)

end FinHelpers

section Theorem5

/-- **Non-vacuity witness for Theorems 1–7:** a genuinely non-Hermitian pairwise-commuting triple
`P, Q, R : Matrix (Fin 2) (Fin 2) ℂ` satisfying all positive-stability hypotheses (`P`, `Q`, `R`,
`R - P`, `R - Q`, `R - Q - P`). -/
theorem thm5_standing_nonvacuity :
    let P : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 1], ![0, 1]]
    let Q : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 2], ![0, 1]]
    let R : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![4, 5], ![0, 4]]
    ¬ P.IsHermitian ∧ ¬ Q.IsHermitian ∧ ¬ R.IsHermitian ∧
      Commute P Q ∧ Commute P R ∧ Commute Q R ∧
      IsPositiveStable P ∧ IsPositiveStable Q ∧ IsPositiveStable R ∧
      IsPositiveStable (R - P) ∧ IsPositiveStable (R - Q) ∧
      IsPositiveStable (R - Q - P) := by
  intro P Q R
  have hnP : ¬ P.IsHermitian := fun h ↦ by
    have h10 := congrFun (congrFun h.eq 1) 0
    simp [P] at h10
  have hnQ : ¬ Q.IsHermitian := fun h ↦ by
    have h10 := congrFun (congrFun h.eq 1) 0
    simp [Q] at h10
  have hnR : ¬ R.IsHermitian := fun h ↦ by
    have h10 := congrFun (congrFun h.eq 1) 0
    simp [R] at h10
  have hPQ : Commute P Q := by
    rw [commute_iff_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P, Q, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hPR : Commute P R := by
    rw [commute_iff_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P, R, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hQR : Commute Q R := by
    rw [commute_iff_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q, R, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hRP_eq : R - P = Matrix.of ![![3, 4], ![0, 3]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, R] <;> norm_num
  have hRQ_eq : R - Q = Matrix.of ![![3, 3], ![0, 3]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q, R] <;> norm_num
  have hRQP_eq : R - Q - P = Matrix.of ![![2, 2], ![0, 2]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, Q, R] <;> norm_num
  refine ⟨hnP, hnQ, hnR, hPQ, hPR, hQR, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isPositiveStable_upper_fin_two (by norm_num) (by norm_num)
  · exact isPositiveStable_upper_fin_two (by norm_num) (by norm_num)
  · exact isPositiveStable_upper_fin_two (by norm_num) (by norm_num)
  · rw [hRP_eq]; exact isPositiveStable_upper_fin_two (by norm_num) (by norm_num)
  · rw [hRQ_eq]; exact isPositiveStable_upper_fin_two (by norm_num) (by norm_num)
  · rw [hRQP_eq]; exact isPositiveStable_upper_fin_two (by norm_num) (by norm_num)

/-- **Disproof of Theorem 5** (`main.tex:284–302`): on `Fin 1` with `P = !![1]`, `Q = !![1]`,
`R = !![3]`, all §1/§2 hypotheses (including `IsHermitian`, `Commute`, and positive stability of
`P`, `Q`, `R`, `R - P`, `R - Q`, `R - Q - P`) hold, the left-hand side `{}_4F_3` series converges
to a matrix with strictly positive `(0, 0)` real part, while the `m`-th summand of the right-hand
side has norm `≥ 2 ^ m / (2 * m + 1)`, refuting both the literal `tsum` equality and ordered
partial-sum convergence. -/
theorem thm5_disproof :
    let P : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of ![![1]]
    let Q : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of ![![1]]
    let R : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of ![![3]]
    P.IsHermitian ∧ Q.IsHermitian ∧ R.IsHermitian ∧
      Commute P Q ∧ Commute P R ∧ Commute Q R ∧
      IsPositiveStable P ∧ IsPositiveStable Q ∧ IsPositiveStable R ∧
      IsPositiveStable (R - P) ∧ IsPositiveStable (R - Q) ∧
      IsPositiveStable (R - Q - P) ∧
      Summable (genHypergeomTerm (P :: paramDivList Q 3) (paramDivList R 3) 1) ∧
      0 < ((genHypergeomMatrix (P :: paramDivList Q 3) (paramDivList R 3) 1) 0 0).re ∧
      (∀ m : ℕ, (2 : ℝ) ^ m / (2 * (m : ℝ) + 1) ≤
        ‖((-1 : ℂ) ^ m / (m.factorial : ℂ)) •
          (matrixPochhammer P m * matrixPochhammer Q m * (matrixPochhammer (R - P) m)⁻¹) *
          hypergeomMatrix2F1 ((-(m : ℂ)) • 1) (Q + (m : ℂ) • 1) (R - P + (m : ℂ) • 1) (-1)‖) ∧
      genHypergeomMatrix (P :: paramDivList Q 3) (paramDivList R 3) 1 ≠
        matrixGamma R * matrixGamma (R - Q - P) *
          (matrixGamma (R - P))⁻¹ * (matrixGamma (R - Q))⁻¹ *
          ∑' m : ℕ, ((-1 : ℂ) ^ m / (m.factorial : ℂ)) •
            (matrixPochhammer P m * matrixPochhammer Q m * (matrixPochhammer (R - P) m)⁻¹) *
            hypergeomMatrix2F1 ((-(m : ℂ)) • 1) (Q + (m : ℂ) • 1) (R - P + (m : ℂ) • 1) (-1) ∧
      ¬ ∃ S : Matrix (Fin 1) (Fin 1) ℂ, Tendsto
        (fun N : ℕ ↦
          matrixGamma R * matrixGamma (R - Q - P) *
            (matrixGamma (R - P))⁻¹ * (matrixGamma (R - Q))⁻¹ *
            ∑ m ∈ Finset.range N, ((-1 : ℂ) ^ m / (m.factorial : ℂ)) •
              (matrixPochhammer P m * matrixPochhammer Q m * (matrixPochhammer (R - P) m)⁻¹) *
              hypergeomMatrix2F1 ((-(m : ℂ)) • 1) (Q + (m : ℂ) • 1) (R - P + (m : ℂ) • 1) (-1))
        atTop (𝓝 S) := by
  intro P Q R
  have hP1 : P = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by simpa using fin_one_eq_smul_one 1
  have hQ1 : Q = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by simpa using fin_one_eq_smul_one 1
  have hR3 : R = (3 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := fin_one_eq_smul_one 3
  have hRP2 : R - P = (2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    rw [hR3, hP1]; ext i j; fin_cases i; fin_cases j; simp; norm_num
  have hRQ2 : R - Q = (2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    rw [hR3, hQ1]; ext i j; fin_cases i; fin_cases j; simp; norm_num
  have hRQP1 : R - Q - P = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    rw [hRQ2, hP1]; ext i j; fin_cases i; fin_cases j; simp; norm_num
  have hHermP : P.IsHermitian := by rw [hP1]; exact Matrix.isHermitian_one
  have hHermQ : Q.IsHermitian := by rw [hQ1]; exact Matrix.isHermitian_one
  have hHermR : R.IsHermitian := by rw [hR3]; ext i j; fin_cases i; fin_cases j; simp
  have hPQ : Commute P Q := by rw [hP1, hQ1]
  have hPR : Commute P R := by rw [hP1]; exact Commute.one_left R
  have hQR : Commute Q R := by rw [hQ1]; exact Commute.one_left R
  have hsP : IsPositiveStable P := isPositiveStable_fin_one (by norm_num)
  have hsQ : IsPositiveStable Q := isPositiveStable_fin_one (by norm_num)
  have hsR : IsPositiveStable R := isPositiveStable_fin_one (by norm_num)
  have hsRP : IsPositiveStable (R - P) := by
    rw [hRP2]; exact isPositiveStable_ofReal_smul_one (by norm_num)
  have hsRQ : IsPositiveStable (R - Q) := by
    rw [hRQ2]; exact isPositiveStable_ofReal_smul_one (by norm_num)
  have hsRQP : IsPositiveStable (R - Q - P) := by rw [hRQP1]; exact isPositiveStable_one
  have hlhs_eq : ∀ k : ℕ, genHypergeomTerm (P :: paramDivList Q 3) (paramDivList R 3) 1 k =
      ((2 : ℂ) / ((3 * k + 1 : ℂ) * (3 * k + 2 : ℂ))) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    intro k
    have h3_ne : (3 : ℂ) ^ (3 * k) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hRprod : ((paramDivList R 3).map (fun A ↦ (matrixPochhammer A k)⁻¹)).prod =
        ((3 : ℂ) ^ (3 * k)) • (matrixPochhammer R (3 * k))⁻¹ := by
      simpa using inv_paramDivList_prod_eq hsR (by omega : 1 ≤ 3) k
    have hR_inv : (matrixPochhammer R (3 * k))⁻¹ =
        ((2 : ℂ) / ((3 * k + 2).factorial : ℂ)) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      rw [hR3, matrixPochhammer_smul_one]
      have hfac : (ascPochhammer ℂ (3 * k)).eval 3 = ((3 * k + 2).factorial : ℂ) / 2 := by
        rw [← ascPochhammer_eval_three (3 * k)]; ring
      rw [hfac]
      refine Matrix.inv_eq_right_inv ?_
      rw [smul_mul_smul_comm, Matrix.mul_one]
      have hne : ((3 * k + 2).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [show ((3 * k + 2).factorial : ℂ) / 2 * (2 / ((3 * k + 2).factorial : ℂ)) = 1 by
        field_simp [hne], one_smul]
    rw [genHypergeomTerm_def, List.map_cons, List.prod_cons, hP1, hQ1,
      paramDivList_one_three_prod k, hRprod, Matrix.mul_assoc, smul_mul_smul_comm,
      inv_mul_cancel₀ h3_ne, one_smul, one_pow, mul_one, matrixPochhammer_fin_one_one, hR_inv,
      smul_mul_smul_comm, smul_mul_smul_comm, Matrix.mul_one, Matrix.mul_one, smul_smul]
    congr 1
    have hfac_k : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hfac_3k : ((3 * k).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h3k2 : ((3 * k + 2).factorial : ℂ) =
        ((3 * k + 2 : ℂ) * (3 * k + 1 : ℂ)) * ((3 * k).factorial : ℂ) := by
      rw [show 3 * k + 2 = (3 * k + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ,
        Nat.cast_mul, Nat.cast_mul]
      push_cast; ring
    have hk1 : (3 * (k : ℂ) + 1) ≠ 0 := by exact_mod_cast (show (3 * k + 1 : ℕ) ≠ 0 by omega)
    have hk2 : (3 * (k : ℂ) + 2) ≠ 0 := by exact_mod_cast (show (3 * k + 2 : ℕ) ≠ 0 by omega)
    rw [h3k2]
    field_simp [hfac_k, hfac_3k, hk1, hk2]
  have hlhs_sum : Summable (genHypergeomTerm (P :: paramDivList Q 3) (paramDivList R 3) 1) := by
    have hp0 := (Real.summable_nat_pow_inv (p := 2)).mpr (by norm_num)
    have hp : Summable (fun k : ℕ ↦ 2 * ((k + 1 : ℝ) ^ 2)⁻¹) := by
      simpa using ((summable_nat_add_iff 1).mpr hp0).mul_left 2
    refine hp.of_norm_bounded fun k ↦ ?_
    rw [hlhs_eq k, norm_smul, norm_one, mul_one, norm_div, Complex.norm_ofNat]
    have hden : ((k + 1 : ℝ) ^ 2) ≤ (3 * (k : ℝ) + 1) * (3 * (k : ℝ) + 2) := by
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith
    have hnorm_den : ‖(3 * (k : ℂ) + 1) * (3 * (k : ℂ) + 2)‖ =
        (3 * (k : ℝ) + 1) * (3 * (k : ℝ) + 2) := by
      have hc : (3 * (k : ℂ) + 1) * (3 * (k : ℂ) + 2) =
          (((3 * (k : ℝ) + 1) * (3 * (k : ℝ) + 2) : ℝ) : ℂ) := by push_cast; ring
      rw [hc, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hnorm_den]
    calc (2 : ℝ) / ((3 * (k : ℝ) + 1) * (3 * (k : ℝ) + 2))
        ≤ 2 / ((k + 1 : ℝ) ^ 2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
      _ = 2 * ((k + 1 : ℝ) ^ 2)⁻¹ := by rw [div_eq_mul_inv]
  have hlhs_pos :
      0 < ((genHypergeomMatrix (P :: paramDivList Q 3) (paramDivList R 3) 1) 0 0).re := by
    have hhas := hlhs_sum.hasSum.map finOneReHom continuous_finOneReHom
    have h0 :
        finOneReHom (genHypergeomTerm (P :: paramDivList Q 3) (paramDivList R 3) 1 0) = 1 := by
      change ((genHypergeomTerm (P :: paramDivList Q 3) (paramDivList R 3) 1 0) 0 0).re = 1
      rw [hlhs_eq 0]
      norm_num
    have hnn : ∀ k : ℕ,
        0 ≤ finOneReHom (genHypergeomTerm (P :: paramDivList Q 3) (paramDivList R 3) 1 k) :=
      fun k ↦ by
        change 0 ≤ ((genHypergeomTerm (P :: paramDivList Q 3) (paramDivList R 3) 1 k) 0 0).re
        rw [hlhs_eq k]
        have hc : (2 : ℂ) / ((3 * (k : ℂ) + 1) * (3 * (k : ℂ) + 2)) =
            (((2 : ℝ) / ((3 * (k : ℝ) + 1) * (3 * (k : ℝ) + 2)) : ℝ) : ℂ) := by
          push_cast; rfl
        rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, hc, Complex.ofReal_re]
        positivity
    rw [genHypergeomMatrix_def]
    change 0 < finOneReHom
      (∑' k : ℕ, genHypergeomTerm (P :: paramDivList Q 3) (paramDivList R 3) 1 k)
    rw [← hhas.tsum_eq]
    exact lt_of_lt_of_le zero_lt_one (h0 ▸ hhas.summable.le_tsum 0 fun k _ ↦ hnn k)
  let rhsTerm : ℕ → Matrix (Fin 1) (Fin 1) ℂ := fun m ↦
    ((-1 : ℂ) ^ m / (m.factorial : ℂ)) •
      (matrixPochhammer P m * matrixPochhammer Q m * (matrixPochhammer (R - P) m)⁻¹) *
      hypergeomMatrix2F1 ((-(m : ℂ)) • 1) (Q + (m : ℂ) • 1) (R - P + (m : ℂ) • 1) (-1)
  have hrhs_eq : ∀ m : ℕ, rhsTerm m =
      ((-1 : ℂ) ^ m * ∑ k ∈ Finset.range (m + 1), (m.choose k : ℂ) / (m + k + 1 : ℂ)) •
        (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    intro m
    dsimp only [rhsTerm]
    have hRP_inv : (matrixPochhammer (R - P) m)⁻¹ =
        (((m + 1).factorial : ℂ)⁻¹) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      rw [hRP2, matrixPochhammer_smul_one, ascPochhammer_eval_two]
      refine Matrix.inv_eq_right_inv ?_
      have hne : ((m + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [smul_mul_smul_comm, mul_inv_cancel₀ hne, one_smul, Matrix.mul_one]
    have hpre : ((-1 : ℂ) ^ m / (m.factorial : ℂ)) •
        (matrixPochhammer P m * matrixPochhammer Q m * (matrixPochhammer (R - P) m)⁻¹) =
        ((-1 : ℂ) ^ m / (m + 1 : ℂ)) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      rw [hRP_inv, hP1, hQ1, matrixPochhammer_fin_one_one, smul_mul_smul_comm, smul_mul_smul_comm,
        Matrix.mul_one, Matrix.mul_one, smul_smul]
      congr 1
      have hfac_m : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      have hm1 : (m + 1 : ℂ) ≠ 0 := Nat.cast_add_one_ne_zero m
      rw [Nat.factorial_succ, Nat.cast_mul]
      field_simp [hfac_m, hm1]
      push_cast; ring
    have h2F1 : hypergeomMatrix2F1 ((-(m : ℂ)) • 1) (Q + (m : ℂ) • 1) (R - P + (m : ℂ) • 1) (-1) =
        ((m + 1 : ℂ) * ∑ k ∈ Finset.range (m + 1), (m.choose k : ℂ) / (m + k + 1 : ℂ)) •
          (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      rw [hypergeomMatrix2F1_def, genHypergeomMatrix_def]
      have hfin : ∀ k : ℕ, k ∉ Finset.range (m + 1) →
          genHypergeomTerm [(-(m : ℂ)) • 1, Q + (m : ℂ) • 1] [R - P + (m : ℂ) • 1] (-1) k = 0 := by
        intro k hk
        rw [Finset.mem_range, not_lt] at hk
        rw [genHypergeomTerm_def, List.map_cons, List.prod_cons,
          matrixPochhammer_neg_nat_eq_zero hk, Matrix.zero_mul, Matrix.zero_mul, smul_zero]
      rw [tsum_eq_sum hfin]
      have hterm_eq : ∀ k ∈ Finset.range (m + 1),
          genHypergeomTerm [(-(m : ℂ)) • 1, Q + (m : ℂ) • 1] [R - P + (m : ℂ) • 1] (-1) k =
            ((m + 1 : ℂ) * ((m.choose k : ℂ) / (m + k + 1 : ℂ))) •
              (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
        intro k _
        have hQ_m : Q + (m : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) =
            (m + 1 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
          rw [hQ1]; ext i j; simp; ring
        have hRP_m : R - P + (m : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) =
            (m + 2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
          rw [hRP2]; ext i j; simp; ring
        rw [genHypergeomTerm_def, hQ_m, hRP_m]
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Matrix.mul_one,
          matrixPochhammer_smul_one]
        have hden_ne : (ascPochhammer ℂ k).eval (m + 2 : ℂ) ≠ 0 := by
          rw [ne_eq, ascPochhammer_eval_eq_zero_iff]
          rintro ⟨j, _, hj⟩
          have hre := congrArg Complex.re hj
          simp at hre
          linarith
        have hinv_poch : ((ascPochhammer ℂ k).eval (m + 2 : ℂ) •
            (1 : Matrix (Fin 1) (Fin 1) ℂ))⁻¹ =
            ((ascPochhammer ℂ k).eval (m + 2 : ℂ))⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
          refine Matrix.inv_eq_right_inv ?_
          rw [smul_mul_smul_comm, mul_inv_cancel₀ hden_ne, one_smul, Matrix.mul_one]
        rw [hinv_poch, smul_mul_smul_comm, smul_mul_smul_comm, Matrix.mul_one, Matrix.mul_one,
          smul_smul]
        congr 1
        have hneg_k := ascPochhammer_eval_neg_eq_descPochhammer ℂ (m : ℂ) k
        have hch := Nat.cast_choose_eq_descPochhammer_div ℂ m k
        have hfac_k : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
        have hneg_eval : (ascPochhammer ℂ k).eval (-(m : ℂ)) =
            (-1 : ℂ) ^ k * (k.factorial : ℂ) * (m.choose k : ℂ) := by
          rw [hneg_k, hch]
          field_simp [hfac_k]
        rw [hneg_eval]
        have h1sq : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by rw [← mul_pow]; norm_num
        calc ((k.factorial : ℂ)⁻¹ * (-1 : ℂ) ^ k) *
              ((-1 : ℂ) ^ k * (k.factorial : ℂ) * (m.choose k : ℂ) *
                (ascPochhammer ℂ k).eval (m + 1 : ℂ) *
                ((ascPochhammer ℂ k).eval (m + 2 : ℂ))⁻¹)
            = (((k.factorial : ℂ)⁻¹ * (k.factorial : ℂ)) * ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k)) *
                ((m.choose k : ℂ) * ((ascPochhammer ℂ k).eval (m + 1 : ℂ) /
                  (ascPochhammer ℂ k).eval (m + 2 : ℂ))) := by
              ring
          _ = (m.choose k : ℂ) * ((m + 1 : ℂ) / (m + k + 1 : ℂ)) := by
              rw [inv_mul_cancel₀ hfac_k, h1sq, one_mul, one_mul,
                ascPochhammer_eval_nat_add_one_div_add_two]
          _ = (m + 1 : ℂ) * ((m.choose k : ℂ) / (m + k + 1 : ℂ)) := by ring
      rw [Finset.sum_congr rfl hterm_eq, ← Finset.sum_smul, ← Finset.mul_sum]
    rw [hpre, h2F1, smul_mul_smul_comm, Matrix.mul_one]
    congr 1
    have hm1 : (m + 1 : ℂ) ≠ 0 := Nat.cast_add_one_ne_zero m
    field_simp [hm1]
  have hrhs_bound : ∀ m : ℕ, (2 : ℝ) ^ m / (2 * (m : ℝ) + 1) ≤ ‖rhsTerm m‖ := by
    intro m
    rw [hrhs_eq m, norm_smul, norm_one, mul_one, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
      one_mul]
    have hsum_cast : (∑ k ∈ Finset.range (m + 1), (m.choose k : ℂ) / (m + k + 1 : ℂ)) =
        ((∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) / (m + k + 1 : ℝ) : ℝ) : ℂ) := by
      push_cast; rfl
    have hnn_sum : 0 ≤ ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) / (m + k + 1 : ℝ) :=
      Finset.sum_nonneg fun k _ ↦ by positivity
    rw [hsum_cast, Complex.norm_real, Real.norm_of_nonneg hnn_sum]
    have hlow : ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) / (2 * (m : ℝ) + 1) ≤
        ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) / ((m : ℝ) + k + 1) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      rw [Finset.mem_range, Nat.lt_succ_iff] at hk
      have hkr : (k : ℝ) ≤ m := Nat.cast_le.mpr hk
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by linarith)
    have hsum_choose :
        ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) / (2 * (m : ℝ) + 1) =
          (2 : ℝ) ^ m / (2 * (m : ℝ) + 1) := by
      rw [← Finset.sum_div]
      have hc : (∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ)) = (2 : ℝ) ^ m := by
        exact_mod_cast Nat.sum_range_choose m
      rw [hc]
    exact hsum_choose ▸ hlow
  have hrhs_ge_one : ∀ m : ℕ, 3 ≤ m → 1 ≤ ‖rhsTerm m‖ := fun m hm ↦ by
    have hle : (2 * (m : ℝ) + 1) ≤ (2 : ℝ) ^ m := by exact_mod_cast two_mul_add_one_le_two_pow hm
    exact ((one_le_div (by positivity : (0 : ℝ) < 2 * m + 1)).mpr hle).trans (hrhs_bound m)
  have hnot_summable : ¬ Summable rhsTerm := fun hs ↦ by
    have ht := hs.tendsto_atTop_zero.norm
    rw [norm_zero] at ht
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht 1 zero_lt_one
    have hge := hrhs_ge_one (max N 3) (le_max_right _ _)
    have hlt := hN (max N 3) (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt
    linarith
  have hpref : matrixGamma R * matrixGamma (R - Q - P) *
      (matrixGamma (R - P))⁻¹ * (matrixGamma (R - Q))⁻¹ =
      (2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    have hG3 : matrixGamma R = (2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      rw [hR3]
      simpa using matrixGamma_nat_succ_smul_one (n := Fin 1) 2
    have hG2 : matrixGamma ((2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) = 1 := by
      simpa using matrixGamma_nat_succ_smul_one (n := Fin 1) 1
    rw [hRQP1, hRP2, hG3, hG2, matrixGamma_one]
    simp
  have htsum_ne :
      genHypergeomMatrix (P :: paramDivList Q 3) (paramDivList R 3) 1 ≠
        matrixGamma R * matrixGamma (R - Q - P) *
          (matrixGamma (R - P))⁻¹ * (matrixGamma (R - Q))⁻¹ * ∑' m : ℕ, rhsTerm m := by
    rw [tsum_eq_zero_of_not_summable hnot_summable, Matrix.mul_zero]
    intro h0
    rw [h0] at hlhs_pos
    simp at hlhs_pos
  have hnot_tendsto : ¬ ∃ S : Matrix (Fin 1) (Fin 1) ℂ, Tendsto
      (fun N : ℕ ↦
        matrixGamma R * matrixGamma (R - Q - P) *
          (matrixGamma (R - P))⁻¹ * (matrixGamma (R - Q))⁻¹ *
          ∑ m ∈ Finset.range N, rhsTerm m)
      atTop (𝓝 S) := by
    rintro ⟨S, hS⟩
    rw [hpref] at hS
    have hmul : Tendsto (fun N : ℕ ↦ (2⁻¹ : ℂ) • ((2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) *
        ∑ m ∈ Finset.range N, rhsTerm m)) atTop (𝓝 ((2⁻¹ : ℂ) • S)) :=
      (continuous_const_smul (2⁻¹ : ℂ)).continuousAt.tendsto.comp hS
    have hS' : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, rhsTerm m) atTop
        (𝓝 ((2⁻¹ : ℂ) • S)) := by
      refine hmul.congr fun N ↦ ?_
      rw [← smul_mul_assoc, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul, Matrix.one_mul]
    have hdiff := (hS'.comp (tendsto_add_atTop_nat 1)).sub hS'
    rw [sub_self] at hdiff
    have hterm_tend : Tendsto rhsTerm atTop (𝓝 0) :=
      hdiff.congr fun N ↦ by dsimp only [Function.comp_def]; rw [Finset.sum_range_succ]; abel
    have ht := hterm_tend.norm
    rw [norm_zero] at ht
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht 1 zero_lt_one
    have hge := hrhs_ge_one (max N 3) (le_max_right _ _)
    have hlt := hN (max N 3) (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt
    linarith
  exact ⟨hHermP, hHermQ, hHermR, hPQ, hPR, hQR, hsP, hsQ, hsR, hsRP, hsRQ, hsRQP,
    hlhs_sum, hlhs_pos, hrhs_bound, htsum_ne, hnot_tendsto⟩

end Theorem5

section Theorem7

private lemma norm_matrixChoose_sub_one_le {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {B : Matrix n n ℂ} (hB : IsPositiveStable B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ,
      ‖matrixChoose (B - 1) m‖ ≤ C * (m + 1 : ℝ) ^ (-spectralMinRe B / 2) := by
  obtain ⟨S, E, d, hd, hS_mem, _, hS_sum, hE_idem, _, hE_nil, hE_comm⟩ :=
    exists_spectral_idempotents B
  have hb_pos : 0 < spectralMinRe B := (isPositiveStable_iff_spectralMinRe_pos B).mp hB
  suffices hsub : ∀ T : Finset ℂ, (∀ β ∈ T, β ∈ S) →
      ∃ C_T : ℝ, 0 ≤ C_T ∧ ∀ m : ℕ,
        ‖∑ β ∈ T, matrixChoose (B - 1) m * E β‖ ≤ C_T * (m + 1 : ℝ) ^ (-spectralMinRe B / 2) by
    obtain ⟨C, hC_nn, hC⟩ := hsub S fun _ h ↦ h
    refine ⟨C, hC_nn, fun m ↦ ?_⟩
    have hsum_eq : ∑ β ∈ S, matrixChoose (B - 1) m * E β = matrixChoose (B - 1) m := by
      rw [← Finset.mul_sum, hS_sum, Matrix.mul_one]
    exact hsum_eq ▸ hC m
  intro T hTS
  classical
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨0, le_rfl, fun _ ↦ by simp⟩
  | @insert β T hβT ih =>
    have hβS : β ∈ S := hTS β (Finset.mem_insert_self β T)
    obtain ⟨C_T, hCT_nn, hCT⟩ := ih fun γ hγ ↦ hTS γ (Finset.mem_insert_of_mem hγ)
    have hβ_spec : β ∈ spectrum ℂ B := hS_mem β hβS
    have hβ_pos : 0 < β.re := (isPositiveStable_def B).mp hB β hβ_spec
    have hb_le : spectralMinRe B ≤ β.re := spectralMinRe_le_re hβ_spec
    have hcomm1 : Commute (B - 1) (E β) :=
      (hE_comm B (Commute.refl B) β hβS).sub_left (Commute.one_left _)
    have hnil1 : ((B - 1) - (β - 1) • (1 : Matrix n n ℂ)) ^ d * E β = 0 := by
      have heq : (B - 1) - (β - 1) • (1 : Matrix n n ℂ) = B - β • (1 : Matrix n n ℂ) := by
        rw [sub_smul, one_smul]; abel
      rw [heq]
      exact hE_nil β hβS
    let B' := spectralBlockShift (B - 1) (E β) (β - 1)
    have hspec' : spectrum ℂ B' ⊆ {β - 1} :=
      spectrum_spectralBlockShift_subset (hE_idem β hβS) hcomm1 hd hnil1
    obtain ⟨C_β, hCβ_pos, hCβ⟩ :=
      norm_matrixChoose_le_of_spectrum_singleton hspec' (half_pos hβ_pos)
    refine ⟨C_β * ‖E β‖ + C_T, by positivity, fun m ↦ ?_⟩
    rw [Finset.sum_insert hβT]
    have hproj : matrixChoose (B - 1) m * E β = matrixChoose B' m * E β :=
      (matrixChoose_spectralBlockShift_mul (hE_idem β hβS) hcomm1 m).symm
    have hexp_eq : -(β - 1).re - 1 + β.re / 2 = -β.re / 2 := by
      rw [Complex.sub_re, Complex.one_re]; ring
    have hrpow_le : (m + 1 : ℝ) ^ (-β.re / 2) ≤ (m + 1 : ℝ) ^ (-spectralMinRe B / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hterm_le : ‖matrixChoose (B - 1) m * E β‖ ≤
        (C_β * ‖E β‖) * (m + 1 : ℝ) ^ (-spectralMinRe B / 2) := by
      rw [hproj]
      calc ‖matrixChoose B' m * E β‖
          ≤ ‖matrixChoose B' m‖ * ‖E β‖ := norm_mul_le _ _
        _ ≤ (C_β * (m + 1 : ℝ) ^ (-(β - 1).re - 1 + β.re / 2)) * ‖E β‖ :=
            mul_le_mul_of_nonneg_right (hCβ m) (norm_nonneg _)
        _ = (C_β * ‖E β‖) * (m + 1 : ℝ) ^ (-β.re / 2) := by rw [hexp_eq]; ring
        _ ≤ (C_β * ‖E β‖) * (m + 1 : ℝ) ^ (-spectralMinRe B / 2) :=
            mul_le_mul_of_nonneg_left hrpow_le (by positivity)
    calc ‖matrixChoose (B - 1) m * E β + ∑ γ ∈ T, matrixChoose (B - 1) m * E γ‖
        ≤ ‖matrixChoose (B - 1) m * E β‖ + ‖∑ γ ∈ T, matrixChoose (B - 1) m * E γ‖ :=
          norm_add_le _ _
      _ ≤ (C_β * ‖E β‖) * (m + 1 : ℝ) ^ (-spectralMinRe B / 2) +
            C_T * (m + 1 : ℝ) ^ (-spectralMinRe B / 2) := add_le_add hterm_le (hCT m)
      _ = (C_β * ‖E β‖ + C_T) * (m + 1 : ℝ) ^ (-spectralMinRe B / 2) := by ring

private lemma norm_matrixPow_add_nat_smul_sub_one_le {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℂ} {C_Q a : ℝ} (hCQ : ∀ u ∈ Set.Ioo (0 : ℝ) 1, ‖matrixPow (u : ℂ) (Q - 1)‖ ≤
      C_Q * u ^ (a - 1)) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    ‖matrixPow (u : ℂ) (Q + (k : ℂ) • (1 : Matrix n n ℂ) - 1)‖ ≤ C_Q * u ^ (a - 1) := by
  rw [matrixPow_add_nat_smul_one_sub_one Q hu.1 k, norm_smul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hu.1.le]
  calc u ^ k * ‖matrixPow (u : ℂ) (Q - 1)‖
      ≤ 1 * (C_Q * u ^ (a - 1)) :=
        mul_le_mul (pow_le_one₀ hu.1.le hu.2.le) (hCQ u hu) (norm_nonneg _) zero_le_one
    _ = C_Q * u ^ (a - 1) := one_mul _

private lemma integral_matrixPow_add_sub_one_mul_one_sub_mul_pow {n : Type*} [Fintype n]
    [DecidableEq n] [Nonempty n] {P Q : Matrix n n ℂ} (hPQ : Commute P Q)
    (hQ : IsPositiveStable Q) {q : ℕ} (hq : 1 ≤ q) {z : ℂ} (hz : ‖z‖ < 1) (m : ℕ) :
    (∫ u in Set.Ioo (0 : ℝ) 1,
      matrixPow (u : ℂ) (Q + (m : ℂ) • (1 : Matrix n n ℂ) - 1) *
        matrixPow (1 - z * (u : ℂ) ^ q) (-P)) =
      (Q + (m : ℂ) • (1 : Matrix n n ℂ))⁻¹ *
        hypergeomMatrix2F1 P (((q : ℂ)⁻¹) • (Q + (m : ℂ) • (1 : Matrix n n ℂ)))
          (((q : ℂ)⁻¹) • (Q + (m : ℂ) • (1 : Matrix n n ℂ)) + 1) z := by
  let Qm : Matrix n n ℂ := Q + (m : ℂ) • (1 : Matrix n n ℂ)
  let Am : Matrix n n ℂ := ((q : ℂ)⁻¹) • Qm
  have hQm_pos : IsPositiveStable Qm := isPositiveStable_add_smul_one hQ (by simp)
  have hQm_u : IsUnit Qm := isUnit_of_isPositiveStable hQm_pos
  have hQm_det : IsUnit Qm.det := (Matrix.isUnit_iff_isUnit_det Qm).mp hQm_u
  have hAm_pos : IsPositiveStable Am := isPositiveStable_paramDivList_mem hQ hq m
  have hAm_u : ∀ j : ℕ, IsUnit (Am + (j : ℂ) • (1 : Matrix n n ℂ)) :=
    isUnit_add_nat_smul_one_of_isPositiveStable hAm_pos
  have ha : 0 < spectralMinRe Q / 2 :=
    half_pos ((isPositiveStable_iff_spectralMinRe_pos Q).mp hQ)
  obtain ⟨C_Q, hCQ_pos, hCQ⟩ := exists_norm_matrixPow_sub_one_bound hQ
  let G : ℕ → ℝ → Matrix n n ℂ := fun k u ↦
    ((k.factorial : ℂ)⁻¹ * z ^ k) •
      (matrixPow (u : ℂ) (Q + ((m + q * k : ℕ) : ℂ) • (1 : Matrix n n ℂ) - 1) *
        matrixPochhammer P k)
  have hG_int : ∀ k : ℕ, Integrable (G k) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    intro k
    let c_k : ℝ := ((k.factorial : ℝ)⁻¹ * ‖z‖ ^ k) * ‖matrixPochhammer P k‖ * C_Q
    refine ((integrableOn_rpow_sub_one ha).const_mul c_k).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
      have hc : ContinuousOn (fun _ : ℝ ↦ (k.factorial : ℂ)⁻¹ * z ^ k) (Set.Ioo (0 : ℝ) 1) :=
        continuousOn_const
      refine hc.smul ?_
      exact ((continuousOn_matrixPow_Ioi _).mono
        fun (_ : ℝ) (hu : _ ∈ Set.Ioo (0 : ℝ) 1) ↦ hu.1).mul continuousOn_const
    · rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards with u hu
      have hpow_le := norm_matrixPow_add_nat_smul_sub_one_le hCQ hu (m + q * k)
      dsimp only [G]
      rw [norm_smul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow]
      have h1 : ‖matrixPow (u : ℂ) (Q + ((m + q * k : ℕ) : ℂ) • 1 - 1) *
            matrixPochhammer P k‖ ≤
          (C_Q * u ^ (spectralMinRe Q / 2 - 1)) * ‖matrixPochhammer P k‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _))
      calc ((k.factorial : ℝ)⁻¹ * ‖z‖ ^ k) *
            ‖matrixPow (u : ℂ) (Q + ((m + q * k : ℕ) : ℂ) • 1 - 1) * matrixPochhammer P k‖
          ≤ ((k.factorial : ℝ)⁻¹ * ‖z‖ ^ k) *
              ((C_Q * u ^ (spectralMinRe Q / 2 - 1)) * ‖matrixPochhammer P k‖) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = c_k * u ^ (spectralMinRe Q / 2 - 1) := by dsimp only [c_k]; ring
  have hG_sum : Summable fun k : ℕ ↦ ∫ u in Set.Ioo (0 : ℝ) 1, ‖G k u‖ := by
    let I_a : ℝ := C_Q * (spectralMinRe Q / 2)⁻¹
    refine ((summable_norm_pochhammer_div_factorial P hz).mul_right I_a).of_nonneg_of_le
      (fun k ↦ MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    let c_k : ℝ := ((k.factorial : ℝ)⁻¹ * ‖z‖ ^ k) * (ascPochhammer ℝ k).eval ‖P‖ * C_Q
    have hpt : ∀ᵐ u ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
        ‖G k u‖ ≤ c_k * u ^ (spectralMinRe Q / 2 - 1) := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards with u hu
      have hpow_le := norm_matrixPow_add_nat_smul_sub_one_le hCQ hu (m + q * k)
      have hpow_nn : 0 ≤ C_Q * u ^ (spectralMinRe Q / 2 - 1) :=
        mul_nonneg hCQ_pos.le (Real.rpow_nonneg hu.1.le _)
      dsimp only [G]
      rw [norm_smul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow]
      calc ((k.factorial : ℝ)⁻¹ * ‖z‖ ^ k) *
            ‖matrixPow (u : ℂ) (Q + ((m + q * k : ℕ) : ℂ) • 1 - 1) * matrixPochhammer P k‖
          ≤ ((k.factorial : ℝ)⁻¹ * ‖z‖ ^ k) *
              ((C_Q * u ^ (spectralMinRe Q / 2 - 1)) * (ascPochhammer ℝ k).eval ‖P‖) :=
            mul_le_mul_of_nonneg_left
              ((norm_mul_le _ _).trans (mul_le_mul hpow_le (norm_matrixPochhammer_le_eval P k)
                (norm_nonneg _) hpow_nn))
              (by positivity)
        _ = c_k * u ^ (spectralMinRe Q / 2 - 1) := by dsimp only [c_k]; ring
    have hint_le := MeasureTheory.integral_mono_ae (hG_int k).norm
      ((integrableOn_rpow_sub_one ha).const_mul c_k) hpt
    rw [MeasureTheory.integral_const_mul, integral_rpow_sub_one ha] at hint_le
    exact hint_le.trans_eq (by dsimp only [c_k, I_a]; ring)
  have hhas := MeasureTheory.hasSum_integral_of_summable_integral_norm hG_int hG_sum
  have hcongr : ∫ u in Set.Ioo (0 : ℝ) 1, (∑' k : ℕ, G k u) =
      ∫ u in Set.Ioo (0 : ℝ) 1,
        matrixPow (u : ℂ) (Qm - 1) * matrixPow (1 - z * (u : ℂ) ^ q) (-P) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hzu_lt : ‖z * (u : ℂ) ^ q‖ < 1 := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hu.1.le]
      exact (mul_le_of_le_one_right (norm_nonneg z) (pow_le_one₀ hu.1.le hu.2.le)).trans_lt hz
    have hpow_sum := hasSum_matrixPochhammer_div_factorial P hzu_lt
    have hmul_sum : HasSum (fun k ↦ G k u)
        (matrixPow (u : ℂ) (Qm - 1) * matrixPow (1 - z * (u : ℂ) ^ q) (-P)) := by
      refine (hpow_sum.map (AddMonoidHom.mulLeft (matrixPow (u : ℂ) (Qm - 1)))
        (continuous_const.mul continuous_id)).congr_fun fun k ↦ ?_
      dsimp only [Function.comp_def, AddMonoidHom.coe_mulLeft, G, Qm]
      rw [matrixPow_add_nat_smul_one_sub_one Q hu.1 m,
        matrixPow_add_nat_smul_one_sub_one Q hu.1 (m + q * k), pow_add, pow_mul, mul_pow]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
      congr 1; ring
    exact hmul_sum.tsum_eq
  rw [hcongr] at hhas
  have hterm_eq : ∀ k : ℕ, ∫ u in Set.Ioo (0 : ℝ) 1, G k u =
      Qm⁻¹ * genHypergeomTerm [P, Am] [Am + 1] z k := by
    intro k
    have hQmk_pos : IsPositiveStable (Q + ((m + q * k : ℕ) : ℂ) • (1 : Matrix n n ℂ)) :=
      isPositiveStable_add_smul_one hQ (by rw [Complex.natCast_re]; positivity)
    have hint_pow : IntegrableOn
        (fun u : ℝ ↦
          (matrixPow (u : ℂ) (Q + ((m + q * k : ℕ) : ℂ) • (1 : Matrix n n ℂ) - 1) :
            Matrix n n ℂ))
        (Set.Ioo (0 : ℝ) 1) := by
      have h := integrableOn_matrixBeta hQmk_pos (isPositiveStable_one (n := n))
      refine h.congr_fun (fun u _ ↦ ?_) measurableSet_Ioo
      simp
    let L : Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
      (ContinuousLinearMap.mul ℝ (Matrix n n ℂ)).flip (matrixPochhammer P k)
    have hL := (L.integral_comp_comm hint_pow).symm
    dsimp only [L, ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply'] at hL
    dsimp only [G]
    rw [MeasureTheory.integral_smul, ← hL, integral_matrixPow_Ioo_one hQmk_pos]
    have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hQmk_eq : Q + ((m + q * k : ℕ) : ℂ) • (1 : Matrix n n ℂ) =
        (q : ℂ) • (Am + (k : ℂ) • (1 : Matrix n n ℂ)) := by
      dsimp only [Am, Qm]
      rw [smul_add, smul_smul, mul_inv_cancel₀ hq_ne, one_smul, smul_smul, Nat.cast_add,
        Nat.cast_mul, add_smul, add_assoc]
    have hQmk_inv : (Q + ((m + q * k : ℕ) : ℂ) • (1 : Matrix n n ℂ))⁻¹ =
        ((q : ℂ)⁻¹) • (Am + (k : ℂ) • (1 : Matrix n n ℂ))⁻¹ := by
      rw [hQmk_eq, smul_inv_eq_inv_smul_inv hq_ne (hAm_u k)]
    have hAm_inv : ((q : ℂ)⁻¹) • Am⁻¹ = Qm⁻¹ := by
      have hQm_eq : Qm = (q : ℂ) • Am := by
        dsimp only [Am]; rw [smul_smul, mul_inv_cancel₀ hq_ne, one_smul]
      rw [hQm_eq, smul_inv_eq_inv_smul_inv hq_ne (by simpa using hAm_u 0)]
    have hcancel := matrixPochhammer_mul_inv_add_one_eq hAm_u k
    have hAm_det : IsUnit Am.det := (Matrix.isUnit_iff_isUnit_det Am).mp (by simpa using hAm_u 0)
    have hAm_inv_eq : (Am + (k : ℂ) • (1 : Matrix n n ℂ))⁻¹ =
        Am⁻¹ * (matrixPochhammer Am k * (matrixPochhammer (Am + 1) k)⁻¹) := by
      rw [hcancel, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul Am hAm_det, Matrix.one_mul]
    have hcomm_P : Commute P Am := by
      dsimp only [Am, Qm]
      exact (hPQ.add_right ((Commute.one_right P).smul_right _)).smul_right _
    have hcomm_P_Am : Commute (matrixPochhammer P k) (matrixPochhammer Am k) :=
      (matrixPochhammer_comm (matrixPochhammer_comm hcomm_P k).symm k).symm
    have hAm1_u : IsUnit (matrixPochhammer (Am + 1) k) := by
      refine isUnit_matrixPochhammer (fun j ↦ ?_) k
      have heq : (Am + 1) + (j : ℂ) • (1 : Matrix n n ℂ) =
          Am + ((1 + j : ℕ) : ℂ) • (1 : Matrix n n ℂ) := by
        rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul, add_assoc]
      exact heq ▸ hAm_u (1 + j)
    have hcomm_P_Am1 : Commute (matrixPochhammer P k) (matrixPochhammer (Am + 1) k)⁻¹ :=
      inv_matrixPochhammer_comm (matrixPochhammer_comm
        (hcomm_P.add_right (Commute.one_right P)).symm k).symm k hAm1_u
    rw [hQmk_inv, hAm_inv_eq, smul_mul_assoc, Matrix.mul_assoc Am⁻¹ _, ← smul_mul_assoc, hAm_inv,
      (hcomm_P_Am.mul_right hcomm_P_Am1).symm.eq, ← mul_smul_comm]
    congr 1
    rw [genHypergeomTerm_def]
    simp [Matrix.mul_assoc]
  have hhas' : HasSum (fun k ↦ Qm⁻¹ * genHypergeomTerm [P, Am] [Am + 1] z k)
      (∫ u in Set.Ioo (0 : ℝ) 1,
        matrixPow (u : ℂ) (Qm - 1) * matrixPow (1 - z * (u : ℂ) ^ q) (-P)) :=
    hhas.congr_fun fun k ↦ (hterm_eq k).symm
  have hhas_2F1 : HasSum (fun k ↦ genHypergeomTerm [P, Am] [Am + 1] z k)
      (Qm * ∫ u in Set.Ioo (0 : ℝ) 1,
        matrixPow (u : ℂ) (Qm - 1) * matrixPow (1 - z * (u : ℂ) ^ q) (-P)) := by
    refine (hhas'.map (AddMonoidHom.mulLeft Qm) (continuous_const.mul continuous_id)).congr_fun
      fun k ↦ ?_
    dsimp only [Function.comp_def, AddMonoidHom.coe_mulLeft]
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv Qm hQm_det, Matrix.one_mul]
  have htsum_2F1 : hypergeomMatrix2F1 P Am (Am + 1) z =
      Qm * ∫ u in Set.Ioo (0 : ℝ) 1,
        matrixPow (u : ℂ) (Qm - 1) * matrixPow (1 - z * (u : ℂ) ^ q) (-P) := by
    rw [hypergeomMatrix2F1_def, genHypergeomMatrix_def]
    exact hhas_2F1.tsum_eq
  rw [htsum_2F1, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul Qm hQm_det, Matrix.one_mul]

/-- **Repaired Theorem 7** (`main.tex:305–324`): replacing the typographical `(Q + mI) / 2` in
`main.tex:308` with `(Q + mI) / q`, the hypergeometric expansion holds unconditionally for all
`1 ≤ q`, `‖z‖ < 1`, pairwise commuting `P, Q, R`, and positive stable `Q, R, R - Q`. -/
theorem thm7_repaired {n : Type*} [Fintype n] [DecidableEq n] {P Q R : Matrix n n ℂ} {q : ℕ}
    {z : ℂ} (hPQ : Commute P Q) (hPR : Commute P R) (hQR : Commute Q R)
    (hQ : IsPositiveStable Q) (hR : IsPositiveStable R) (hRQ : IsPositiveStable (R - Q))
    (hq : 1 ≤ q) (hz : ‖z‖ < 1) :
    genHypergeomMatrix (P :: paramDivList Q q) (paramDivList R q) z =
      matrixGamma R * (matrixGamma Q)⁻¹ * (matrixGamma (R - Q))⁻¹ *
        ∑' m : ℕ, ((-1 : ℂ) ^ m) •
          (matrixChoose (R - Q - 1) m * (Q + (m : ℂ) • (1 : Matrix n n ℂ))⁻¹ *
            hypergeomMatrix2F1 P (((q : ℂ)⁻¹) • (Q + (m : ℂ) • (1 : Matrix n n ℂ)))
              (((q : ℂ)⁻¹) • (Q + (m : ℂ) • (1 : Matrix n n ℂ)) + 1) z) := by
  rcases isEmpty_or_nonempty n with _ | _
  · exact Subsingleton.elim _ _
  rw [thm4 hPQ hPR hQR hQ hR hRQ hq hz]
  congr 1
  have ha : 0 < spectralMinRe Q / 2 :=
    half_pos ((isPositiveStable_iff_spectralMinRe_pos Q).mp hQ)
  obtain ⟨C_Q, hCQ_pos, hCQ⟩ := exists_norm_matrixPow_sub_one_bound hQ
  obtain ⟨M_P, hMP_nn, hMP⟩ := norm_matrixPow_one_sub_mul_pow_le P hz q
  obtain ⟨C_B, hCB_nn, hCB⟩ := norm_matrixChoose_sub_one_le hRQ
  have hb : 0 < spectralMinRe (R - Q) :=
    (isPositiveStable_iff_spectralMinRe_pos (R - Q)).mp hRQ
  let F : ℕ → ℝ → Matrix n n ℂ := fun m u ↦
    ((-1 : ℂ) ^ m * (u : ℂ) ^ m) •
      (matrixPow (u : ℂ) (Q - 1) * matrixChoose (R - Q - 1) m *
        matrixPow (1 - z * (u : ℂ) ^ q) (-P))
  have hF_norm_le : ∀ m : ℕ, ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      ‖F m u‖ ≤ ‖(-1 : ℂ) ^ m * (u : ℂ) ^ m‖ *
        ((C_Q * u ^ (spectralMinRe Q / 2 - 1)) * ‖matrixChoose (R - Q - 1) m‖ * M_P) := by
    intro m u hu
    have hpow_nn : 0 ≤ C_Q * u ^ (spectralMinRe Q / 2 - 1) :=
      mul_nonneg hCQ_pos.le (Real.rpow_nonneg hu.1.le _)
    dsimp only [F]
    rw [norm_smul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact (norm_mul_le _ _).trans (mul_le_mul
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hCQ u hu) (norm_nonneg _)))
      (hMP u ⟨hu.1.le, hu.2.le⟩) (norm_nonneg _) (mul_nonneg hpow_nn (norm_nonneg _)))
  have hF_int : ∀ m : ℕ, Integrable (F m) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    intro m
    let c_m : ℝ := C_Q * ‖matrixChoose (R - Q - 1) m‖ * M_P
    refine ((integrableOn_rpow_sub_one ha).const_mul c_m).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
      have h1 : ContinuousOn (fun u : ℝ ↦ ((-1 : ℂ) ^ m * (u : ℂ) ^ m)) (Set.Ioo (0 : ℝ) 1) :=
        (continuous_const.mul (Complex.continuous_ofReal.pow m)).continuousOn
      have h2 : ContinuousOn
          (fun u : ℝ ↦ matrixPow (u : ℂ) (Q - 1) * matrixChoose (R - Q - 1) m)
          (Set.Ioo (0 : ℝ) 1) :=
        ((continuousOn_matrixPow_Ioi (Q - 1)).mono
          fun (_ : ℝ) (hu : _ ∈ Set.Ioo (0 : ℝ) 1) ↦ hu.1).mul continuousOn_const
      have h3 : ContinuousOn (fun u : ℝ ↦ matrixPow (1 - z * (u : ℂ) ^ q) (-P))
          (Set.Ioo (0 : ℝ) 1) :=
        (continuousOn_matrixPow_one_sub_mul_pow P hz q).mono fun u hu ↦ ⟨hu.1.le, hu.2.le⟩
      exact h1.smul (h2.mul h3)
    · rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards with u hu
      have hpow_u : ‖(-1 : ℂ) ^ m * (u : ℂ) ^ m‖ ≤ 1 := by
        rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg hu.1.le]
        exact pow_le_one₀ hu.1.le hu.2.le
      have hpow_nn : 0 ≤ C_Q * u ^ (spectralMinRe Q / 2 - 1) :=
        mul_nonneg hCQ_pos.le (Real.rpow_nonneg hu.1.le _)
      refine (hF_norm_le m u hu).trans ?_
      calc ‖(-1 : ℂ) ^ m * (u : ℂ) ^ m‖ *
            ((C_Q * u ^ (spectralMinRe Q / 2 - 1)) * ‖matrixChoose (R - Q - 1) m‖ * M_P)
          ≤ 1 * ((C_Q * u ^ (spectralMinRe Q / 2 - 1)) * ‖matrixChoose (R - Q - 1) m‖ * M_P) :=
            mul_le_mul_of_nonneg_right hpow_u (by positivity)
        _ = c_m * u ^ (spectralMinRe Q / 2 - 1) := by dsimp only [c_m]; ring
  have hF_sum : Summable fun m : ℕ ↦ ∫ u in Set.Ioo (0 : ℝ) 1, ‖F m u‖ := by
    let c_a : ℝ := min (spectralMinRe Q / 2) 1
    have hca_pos : 0 < c_a := lt_min ha zero_lt_one
    let K : ℝ := C_Q * M_P * C_B * c_a⁻¹
    have hp0 := Real.summable_nat_rpow.mpr (by linarith : -1 - spectralMinRe (R - Q) / 2 < -1)
    have hp_sum : Summable fun m : ℕ ↦ K * (m + 1 : ℝ) ^ (-1 - spectralMinRe (R - Q) / 2) := by
      simpa using ((summable_nat_add_iff 1).mpr hp0).mul_left K
    refine hp_sum.of_nonneg_of_le
      (fun m ↦ MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
    let c_m : ℝ := C_Q * M_P * ‖matrixChoose (R - Q - 1) m‖
    have hma_pos : 0 < (m : ℝ) + spectralMinRe Q / 2 := by positivity
    have hpt : ∀ᵐ u ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
        ‖F m u‖ ≤ c_m * u ^ ((m : ℝ) + spectralMinRe Q / 2 - 1) := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards with u hu
      have hum_eq : ‖(-1 : ℂ) ^ m * (u : ℂ) ^ m‖ * u ^ (spectralMinRe Q / 2 - 1) =
          u ^ ((m : ℝ) + spectralMinRe Q / 2 - 1) := by
        rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg hu.1.le, ← Real.rpow_natCast u m, ← Real.rpow_add hu.1]
        congr 1; ring
      refine (hF_norm_le m u hu).trans (le_of_eq ?_)
      calc ‖(-1 : ℂ) ^ m * (u : ℂ) ^ m‖ *
            ((C_Q * u ^ (spectralMinRe Q / 2 - 1)) * ‖matrixChoose (R - Q - 1) m‖ * M_P)
          = c_m * (‖(-1 : ℂ) ^ m * (u : ℂ) ^ m‖ * u ^ (spectralMinRe Q / 2 - 1)) := by
            dsimp only [c_m]; ring
        _ = c_m * u ^ ((m : ℝ) + spectralMinRe Q / 2 - 1) := by rw [hum_eq]
    have hint_le := MeasureTheory.integral_mono_ae (hF_int m).norm
      ((integrableOn_rpow_sub_one hma_pos).const_mul c_m) hpt
    rw [MeasureTheory.integral_const_mul, integral_rpow_sub_one hma_pos] at hint_le
    have hca_le : c_a * (m + 1 : ℝ) ≤ (m : ℝ) + spectralMinRe Q / 2 := by
      have h1 : c_a ≤ spectralMinRe Q / 2 := min_le_left _ _
      have h2 : c_a ≤ 1 := min_le_right _ _
      nlinarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]
    have hinv_le : ((m : ℝ) + spectralMinRe Q / 2)⁻¹ ≤ c_a⁻¹ * (m + 1 : ℝ)⁻¹ := by
      rw [← mul_inv]
      exact inv_anti₀ (mul_pos hca_pos (by positivity)) hca_le
    have hrpow_eq : (m + 1 : ℝ)⁻¹ * (m + 1 : ℝ) ^ (-spectralMinRe (R - Q) / 2) =
        (m + 1 : ℝ) ^ (-1 - spectralMinRe (R - Q) / 2) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add (by positivity)]
      congr 1; ring
    calc ∫ u in Set.Ioo (0 : ℝ) 1, ‖F m u‖
        ≤ c_m * ((m : ℝ) + spectralMinRe Q / 2)⁻¹ := hint_le
      _ ≤ (C_Q * M_P * (C_B * (m + 1 : ℝ) ^ (-spectralMinRe (R - Q) / 2))) *
            (c_a⁻¹ * (m + 1 : ℝ)⁻¹) := by
          refine mul_le_mul ?_ hinv_le (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left (hCB m) (by positivity)
      _ = K * ((m + 1 : ℝ)⁻¹ * (m + 1 : ℝ) ^ (-spectralMinRe (R - Q) / 2)) := by
          dsimp only [K]; ring
      _ = K * (m + 1 : ℝ) ^ (-1 - spectralMinRe (R - Q) / 2) := by rw [hrpow_eq]
  have hhas := MeasureTheory.hasSum_integral_of_summable_integral_norm hF_int hF_sum
  have hcongr : ∫ u in Set.Ioo (0 : ℝ) 1, (∑' m : ℕ, F m u) =
      ∫ u in Set.Ioo (0 : ℝ) 1,
        matrixPow (u : ℂ) (Q - 1) * matrixPow ((1 - u : ℝ) : ℂ) (R - Q - 1) *
          matrixPow (1 - z * (u : ℂ) ^ q) (-P) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hu_lt : ‖(-u : ℂ)‖ < 1 := by
      simpa [Complex.norm_real, abs_of_pos hu.1] using hu.2
    have hpow_sum := hasSum_matrixChoose_mul_pow (R - Q - 1) hu_lt
    have hL := hpow_sum.map (AddMonoidHom.mulLeft (matrixPow (u : ℂ) (Q - 1)))
      (continuous_const.mul continuous_id)
    have hR : HasSum (fun m ↦ F m u)
        (matrixPow (u : ℂ) (Q - 1) * matrixPow ((1 - u : ℝ) : ℂ) (R - Q - 1) *
          matrixPow (1 - z * (u : ℂ) ^ q) (-P)) := by
      have h1u : (1 : ℂ) + (-u : ℂ) = ((1 - u : ℝ) : ℂ) := by push_cast; ring
      rw [← h1u]
      refine (hL.map (AddMonoidHom.mulRight (matrixPow (1 - z * (u : ℂ) ^ q) (-P)))
        (continuous_id.mul continuous_const)).congr_fun fun m ↦ ?_
      dsimp only [Function.comp_def, AddMonoidHom.coe_mulRight, AddMonoidHom.coe_mulLeft, F]
      rw [neg_eq_neg_one_mul (u : ℂ), mul_pow, mul_smul_comm, smul_mul_assoc]
    exact hR.tsum_eq
  rw [hcongr] at hhas
  have hterm_eq : ∀ m : ℕ, ∫ u in Set.Ioo (0 : ℝ) 1, F m u =
      ((-1 : ℂ) ^ m) •
        (matrixChoose (R - Q - 1) m * (Q + (m : ℂ) • (1 : Matrix n n ℂ))⁻¹ *
          hypergeomMatrix2F1 P (((q : ℂ)⁻¹) • (Q + (m : ℂ) • (1 : Matrix n n ℂ)))
            (((q : ℂ)⁻¹) • (Q + (m : ℂ) • (1 : Matrix n n ℂ)) + 1) z) := by
    intro m
    let I_m : ℝ → Matrix n n ℂ := fun u ↦
      matrixPow (u : ℂ) (Q + (m : ℂ) • (1 : Matrix n n ℂ) - 1) *
        matrixPow (1 - z * (u : ℂ) ^ q) (-P)
    have hIm_int : Integrable I_m (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
      refine ((integrableOn_rpow_sub_one ha).const_mul (C_Q * M_P)).mono' ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
        exact ((continuousOn_matrixPow_Ioi _).mono
          fun (_ : ℝ) (hu : _ ∈ Set.Ioo (0 : ℝ) 1) ↦ hu.1).mul
          ((continuousOn_matrixPow_one_sub_mul_pow P hz q).mono fun u hu ↦ ⟨hu.1.le, hu.2.le⟩)
      · rw [ae_restrict_iff' measurableSet_Ioo]
        filter_upwards with u hu
        have hpow_le := norm_matrixPow_add_nat_smul_sub_one_le hCQ hu m
        have hpow_nn : 0 ≤ C_Q * u ^ (spectralMinRe Q / 2 - 1) :=
          mul_nonneg hCQ_pos.le (Real.rpow_nonneg hu.1.le _)
        dsimp only [I_m]
        calc ‖matrixPow (u : ℂ) (Q + (m : ℂ) • 1 - 1) * matrixPow (1 - z * (u : ℂ) ^ q) (-P)‖
            ≤ ‖matrixPow (u : ℂ) (Q + (m : ℂ) • 1 - 1)‖ *
                ‖matrixPow (1 - z * (u : ℂ) ^ q) (-P)‖ := norm_mul_le _ _
          _ ≤ (C_Q * u ^ (spectralMinRe Q / 2 - 1)) * M_P :=
              mul_le_mul hpow_le (hMP u ⟨hu.1.le, hu.2.le⟩) (norm_nonneg _) hpow_nn
          _ = (C_Q * M_P) * u ^ (spectralMinRe Q / 2 - 1) := by ring
    let L : Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
      ContinuousLinearMap.mul ℝ (Matrix n n ℂ) (matrixChoose (R - Q - 1) m)
    have hL := (L.integral_comp_comm hIm_int).symm
    dsimp only [L, ContinuousLinearMap.mul_apply'] at hL
    have hF_eq : Set.EqOn (F m) (fun u ↦ ((-1 : ℂ) ^ m) • (matrixChoose (R - Q - 1) m * I_m u))
        (Set.Ioo (0 : ℝ) 1) := by
      intro u hu
      dsimp only [F, I_m]
      have hcomm_ch : Commute (matrixPow (u : ℂ) (Q - 1)) (matrixChoose (R - Q - 1) m) :=
        matrixChoose_comm
          (matrixPow_comm
            (((hQR.symm.sub_left (Commute.refl Q)).sub_left (Commute.one_left Q)).sub_right
              (Commute.one_right _))).symm m
      rw [matrixPow_add_nat_smul_one_sub_one Q hu.1 m, smul_mul_assoc, mul_smul_comm, smul_smul,
        ← Matrix.mul_assoc, hcomm_ch.eq]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hF_eq, MeasureTheory.integral_smul,
      ← hL, integral_matrixPow_add_sub_one_mul_one_sub_mul_pow hPQ hQ hq hz m, Matrix.mul_assoc]
  have hhas' : HasSum
      (fun m : ℕ ↦ ((-1 : ℂ) ^ m) •
        (matrixChoose (R - Q - 1) m * (Q + (m : ℂ) • (1 : Matrix n n ℂ))⁻¹ *
          hypergeomMatrix2F1 P (((q : ℂ)⁻¹) • (Q + (m : ℂ) • (1 : Matrix n n ℂ)))
            (((q : ℂ)⁻¹) • (Q + (m : ℂ) • (1 : Matrix n n ℂ)) + 1) z))
      (∫ u in Set.Ioo (0 : ℝ) 1,
        matrixPow (u : ℂ) (Q - 1) * matrixPow ((1 - u : ℝ) : ℂ) (R - Q - 1) *
          matrixPow (1 - z * (u : ℂ) ^ q) (-P)) :=
    hhas.congr_fun fun m ↦ (hterm_eq m).symm
  exact hhas'.tsum_eq.symm

/-- **Counterexample to literal Theorem 7** (`main.tex:305–324`): on `Fin 1` with `q = 3`,
`P = !![1]`, `Q = !![1]`, `R = !![2]`, and `z = 1/2`, all §1/§2 hypotheses (including `IsHermitian`,
`Commute`, and positive stability of `P`, `Q`, `R`, `R - Q`) hold, while the literal RHS using
`(2⁻¹ : ℂ) • (Q + m • 1)` strictly exceeds the LHS at entry `(0, 0)`. -/
theorem thm7_counterexample :
    let q : ℕ := 3
    let z : ℂ := 1 / 2
    let P : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of ![![1]]
    let Q : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of ![![1]]
    let R : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of ![![2]]
    1 ≤ q ∧ ‖z‖ < 1 ∧
      P.IsHermitian ∧ Q.IsHermitian ∧ R.IsHermitian ∧
      Commute P Q ∧ Commute P R ∧ Commute Q R ∧
      IsPositiveStable P ∧ IsPositiveStable Q ∧ IsPositiveStable R ∧
      IsPositiveStable (R - Q) ∧
      genHypergeomMatrix (P :: paramDivList Q q) (paramDivList R q) z ≠
        matrixGamma R * (matrixGamma Q)⁻¹ * (matrixGamma (R - Q))⁻¹ *
          ∑' m : ℕ, ((-1 : ℂ) ^ m) •
            (matrixChoose (R - Q - 1) m * (Q + (m : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))⁻¹ *
              hypergeomMatrix2F1 P ((2⁻¹ : ℂ) • (Q + (m : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)))
                ((2⁻¹ : ℂ) • (Q + (m : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) + 1) z) := by
  intro q z P Q R
  have hP1 : P = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by simpa using fin_one_eq_smul_one 1
  have hQ1 : Q = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by simpa using fin_one_eq_smul_one 1
  have hR2 : R = (2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := fin_one_eq_smul_one 2
  have hRQ1 : R - Q = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    rw [hR2, hQ1]; ext i j; fin_cases i; fin_cases j; simp; norm_num
  have hq : 1 ≤ q := by decide
  have hz : ‖z‖ < 1 := by dsimp [z]; norm_num
  have hHermP : P.IsHermitian := by rw [hP1]; exact Matrix.isHermitian_one
  have hHermQ : Q.IsHermitian := by rw [hQ1]; exact Matrix.isHermitian_one
  have hHermR : R.IsHermitian := by rw [hR2]; ext i j; fin_cases i; fin_cases j; simp
  have hPQ : Commute P Q := by rw [hP1, hQ1]
  have hPR : Commute P R := by rw [hP1]; exact Commute.one_left R
  have hQR : Commute Q R := by rw [hQ1]; exact Commute.one_left R
  have hsP : IsPositiveStable P := isPositiveStable_fin_one (by norm_num)
  have hsQ : IsPositiveStable Q := isPositiveStable_fin_one (by norm_num)
  have hsR : IsPositiveStable R := isPositiveStable_fin_one (by norm_num)
  have hsRQ : IsPositiveStable (R - Q) := by rw [hRQ1]; exact isPositiveStable_one
  have hne : genHypergeomMatrix (P :: paramDivList Q q) (paramDivList R q) z ≠
      matrixGamma R * (matrixGamma Q)⁻¹ * (matrixGamma (R - Q))⁻¹ *
        ∑' m : ℕ, ((-1 : ℂ) ^ m) •
          (matrixChoose (R - Q - 1) m * (Q + (m : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))⁻¹ *
            hypergeomMatrix2F1 P ((2⁻¹ : ℂ) • (Q + (m : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)))
              ((2⁻¹ : ℂ) • (Q + (m : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) + 1) z) := by
    let A : Matrix (Fin 1) (Fin 1) ℂ := (2⁻¹ : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
    have hA_pos : IsPositiveStable A := by
      dsimp only [A]
      rw [show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by norm_num]
      exact isPositiveStable_ofReal_smul_one (by norm_num)
    have hA_u : ∀ k : ℕ, IsUnit (A + (k : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) :=
      isUnit_add_nat_smul_one_of_isPositiveStable hA_pos
    have hpref : matrixGamma R * (matrixGamma Q)⁻¹ * (matrixGamma (R - Q))⁻¹ = 1 := by
      have hG2 : matrixGamma R = 1 := by
        rw [hR2]
        simpa using matrixGamma_nat_succ_smul_one (n := Fin 1) 1
      rw [hG2, hRQ1, hQ1, matrixGamma_one]; simp
    have hrhs_single : ∀ m : ℕ, m ≠ 0 →
        ((-1 : ℂ) ^ m) •
          (matrixChoose (R - Q - 1) m * (Q + (m : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))⁻¹ *
            hypergeomMatrix2F1 P ((2⁻¹ : ℂ) • (Q + (m : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)))
              ((2⁻¹ : ℂ) • (Q + (m : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) + 1) z) = 0 := by
      intro m hm
      have hzero : R - Q - 1 = ((0 : ℕ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
        rw [hRQ1]; simp
      rw [hzero, matrixChoose_nat_smul_one, Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hm)]
      simp
    rw [hpref, Matrix.one_mul, tsum_eq_single 0 hrhs_single]
    simp only [pow_zero, one_smul, matrixChoose_zero, Nat.cast_zero, zero_smul, add_zero,
      Matrix.one_mul]
    have hQinv1 : Q⁻¹ = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by rw [hQ1, inv_one]
    have hRHS_arg : ((2⁻¹ : ℂ) • Q) = A := by rw [hQ1]
    rw [hQinv1, Matrix.one_mul, hRHS_arg]
    have hL_term : ∀ k : ℕ,
        genHypergeomTerm (P :: paramDivList Q q) (paramDivList R q) z k =
          ((1 : ℂ) / ((3 * k + 1 : ℂ) * (2 : ℂ) ^ k)) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      intro k
      have h3_ne : (3 : ℂ) ^ (3 * k) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hRprod : ((paramDivList R 3).map (fun A ↦ (matrixPochhammer A k)⁻¹)).prod =
          ((3 : ℂ) ^ (3 * k)) • (matrixPochhammer R (3 * k))⁻¹ := by
        simpa using inv_paramDivList_prod_eq hsR (by omega : 1 ≤ 3) k
      have hR_inv : (matrixPochhammer R (3 * k))⁻¹ =
          (((3 * k + 1).factorial : ℂ)⁻¹) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
        rw [hR2, matrixPochhammer_smul_one, ascPochhammer_eval_two]
        refine Matrix.inv_eq_right_inv ?_
        have hne : ((3 * k + 1).factorial : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        rw [smul_mul_smul_comm, mul_inv_cancel₀ hne, one_smul, Matrix.mul_one]
      dsimp only [q, z]
      rw [genHypergeomTerm_def, List.map_cons, List.prod_cons, hP1, hQ1,
        paramDivList_one_three_prod k, hRprod, Matrix.mul_assoc, smul_mul_smul_comm,
        inv_mul_cancel₀ h3_ne, one_smul, matrixPochhammer_fin_one_one, hR_inv,
        smul_mul_smul_comm, smul_mul_smul_comm, Matrix.mul_one, Matrix.mul_one, smul_smul]
      congr 1
      have hfac_k : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      have hfac_3k : ((3 * k).factorial : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hk1 : (3 * (k : ℂ) + 1) ≠ 0 := by exact_mod_cast (show (3 * k + 1 : ℕ) ≠ 0 by omega)
      have hhalf : (1 / 2 : ℂ) ^ k * (2 : ℂ) ^ k = 1 := by rw [← mul_pow]; norm_num
      rw [Nat.factorial_succ, Nat.cast_mul]
      push_cast
      field_simp [hfac_k, hfac_3k, hk1]
      exact hhalf
    have hR_term : ∀ k : ℕ,
        genHypergeomTerm [P, A] [A + 1] z k =
          ((1 : ℂ) / ((2 * k + 1 : ℂ) * (2 : ℂ) ^ k)) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      intro k
      have hcancel := matrixPochhammer_mul_inv_add_one_eq hA_u k
      have hAk_inv : (A + (k : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))⁻¹ =
          ((2 : ℂ) / (2 * k + 1 : ℂ)) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
        refine Matrix.inv_eq_right_inv ?_
        have hsum : A + (k : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) =
            ((2 * k + 1 : ℂ) / 2) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
          dsimp only [A]; ext i j; simp; ring
        have hk2 : (2 * (k : ℂ) + 1) ≠ 0 := by exact_mod_cast (show (2 * k + 1 : ℕ) ≠ 0 by omega)
        rw [hsum, smul_mul_smul_comm, Matrix.mul_one]
        rw [show ((2 * (k : ℂ) + 1) / 2) * (2 / (2 * (k : ℂ) + 1)) = 1 by field_simp [hk2],
          one_smul]
      rw [genHypergeomTerm_def]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Matrix.mul_one,
        Matrix.mul_assoc, hcancel, hP1, matrixPochhammer_fin_one_one, hAk_inv]
      dsimp only [A, z]
      rw [smul_mul_smul_comm, smul_mul_smul_comm, Matrix.mul_one, Matrix.mul_one, smul_smul]
      congr 1
      have hfac_k : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      have hk2 : (2 * (k : ℂ) + 1) ≠ 0 := by exact_mod_cast (show (2 * k + 1 : ℕ) ≠ 0 by omega)
      have hhalf : (1 / 2 : ℂ) ^ k * (2 : ℂ) ^ k = 1 := by rw [← mul_pow]; norm_num
      field_simp [hfac_k, hk2]
      exact hhalf
    let f : ℕ → ℝ := fun k ↦ 1 / ((3 * (k : ℝ) + 1) * (2 : ℝ) ^ k)
    let g : ℕ → ℝ := fun k ↦ 1 / ((2 * (k : ℝ) + 1) * (2 : ℝ) ^ k)
    have hg_sum : Summable g := by
      have hgeom : Summable fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ k :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      refine hgeom.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
      dsimp only [g]
      have hden : (2 : ℝ) ^ k ≤ (2 * (k : ℝ) + 1) * (2 : ℝ) ^ k := by
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        nlinarith [show (0 : ℝ) < (2 : ℝ) ^ k by positivity]
      calc 1 / ((2 * (k : ℝ) + 1) * (2 : ℝ) ^ k)
          ≤ 1 / (2 : ℝ) ^ k := div_le_div_of_nonneg_left zero_le_one (by positivity) hden
        _ = ((2 : ℝ)⁻¹) ^ k := by rw [one_div, inv_pow]
    have hf_le : ∀ k : ℕ, f k ≤ g k := fun k ↦ by
      dsimp only [f, g]
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      exact div_le_div_of_nonneg_left zero_le_one (by positivity)
        (mul_le_mul_of_nonneg_right (by linarith) h2k.le)
    have hf_sum : Summable f := hg_sum.of_nonneg_of_le (fun _ ↦ by positivity) hf_le
    have hlt_tsum : ∑' k : ℕ, f k < ∑' k : ℕ, g k :=
      hg_sum.tsum_lt_tsum_of_nonneg (i := 1) (fun _ ↦ by positivity) hf_le
        (by dsimp [f, g]; norm_num)
    have hL_sum : Summable (genHypergeomTerm (P :: paramDivList Q q) (paramDivList R q) z) := by
      refine hf_sum.of_norm_bounded fun k ↦ ?_
      rw [hL_term k, norm_smul, norm_one, mul_one]
      have hcast : (1 : ℂ) / ((3 * (k : ℂ) + 1) * (2 : ℂ) ^ k) = ((f k : ℝ) : ℂ) := by
        dsimp only [f]; push_cast; rfl
      rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by dsimp [f]; positivity)]
    have hR_sum : Summable (genHypergeomTerm [P, A] [A + 1] z) := by
      refine hg_sum.of_norm_bounded fun k ↦ ?_
      rw [hR_term k, norm_smul, norm_one, mul_one]
      have hcast : (1 : ℂ) / ((2 * (k : ℂ) + 1) * (2 : ℂ) ^ k) = ((g k : ℝ) : ℂ) := by
        dsimp only [g]; push_cast; rfl
      rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by dsimp [g]; positivity)]
    have hL_re :
        finOneReHom (genHypergeomMatrix (P :: paramDivList Q q) (paramDivList R q) z) =
          ∑' k : ℕ, f k := by
      rw [genHypergeomMatrix_def]
      have hmap := (hL_sum.hasSum.map finOneReHom continuous_finOneReHom).tsum_eq.symm
      refine hmap.trans (tsum_congr fun k ↦ ?_)
      change ((genHypergeomTerm (P :: paramDivList Q q) (paramDivList R q) z k) 0 0).re = f k
      rw [hL_term k]
      have hcast : (1 : ℂ) / ((3 * (k : ℂ) + 1) * (2 : ℂ) ^ k) = ((f k : ℝ) : ℂ) := by
        dsimp only [f]; push_cast; rfl
      rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, hcast, Complex.ofReal_re]
    have hR_re : finOneReHom (hypergeomMatrix2F1 P A (A + 1) z) = ∑' k : ℕ, g k := by
      rw [hypergeomMatrix2F1_def, genHypergeomMatrix_def]
      have hmap := (hR_sum.hasSum.map finOneReHom continuous_finOneReHom).tsum_eq.symm
      refine hmap.trans (tsum_congr fun k ↦ ?_)
      change ((genHypergeomTerm [P, A] [A + 1] z k) 0 0).re = g k
      rw [hR_term k]
      have hcast : (1 : ℂ) / ((2 * (k : ℂ) + 1) * (2 : ℂ) ^ k) = ((g k : ℝ) : ℂ) := by
        dsimp only [g]; push_cast; rfl
      rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, hcast, Complex.ofReal_re]
    intro heq
    have hφ_eq := congrArg finOneReHom heq
    change finOneReHom (genHypergeomMatrix (P :: paramDivList Q q) (paramDivList R q) z) =
      finOneReHom (hypergeomMatrix2F1 P A (A + 1) z) at hφ_eq
    rw [hL_re, hR_re] at hφ_eq
    linarith
  exact ⟨hq, hz, hHermP, hHermQ, hHermR, hPQ, hPR, hQR, hsP, hsQ, hsR, hsRQ, hne⟩

end Theorem7

end Papers.arxiv_2302_14322
