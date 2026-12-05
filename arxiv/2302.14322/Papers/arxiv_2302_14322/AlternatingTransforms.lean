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


public import Papers.arxiv_2302_14322.HypergeomTransforms

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Alternating Hypergeometric Transformations: Corollary 3 and Remark After Theorem 6

Formalizes Corollary 3 (`\label{cor3}`, `main.tex:261-266`) and the Remark following Theorem 6
(`main.tex:257-259`) of Pal and Kumari, *"Euler-type integrals for the generalized hypergeometric
matrix function"* (`arXiv:2302.14322`), building on `cor3_rhs_summable` and `cor3_rhs_eq_integral`
from `HypergeomTransforms.lean`:

* `cor3_counterexample`: `Fin 1` counterexample (`P = !![2]`, `Q = !![1]`, `R = !![2]`) refuting
  both the `tsum` equality and ordered partial-sum convergence of literal Corollary 3 (`z = -1`).
* `cor3_repaired_tendsto`, `cor3_repaired_summable`, `cor3_repaired`: sharp conditionally
  convergent (`IsPositiveStable (R - Q - P + 1)`) and unconditional `tsum`
  (`IsPositiveStable (R - Q - P)`) repairs of Corollary 3 via joint spectral block decomposition,
  double-step Beta bounds, summation by parts, Abel's limit theorem, and dominated convergence.
* `remarkAfterThm6`: specialization of the Theorem 6 algebraic form at `w = 1` (Theorem 3 /
  Corollary 2) and `w = -2` (Corollary 3), together with the convergent identities under their
  respective sharp spectral conditions.

## Main declarations

* `cor3_counterexample`, `cor3_repaired_tendsto`, `cor3_repaired_summable`, `cor3_repaired`.
* `remarkAfterThm6`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2302.14322`), Section 2
(Remark and `cor3`, lines 257-266).

## Formalization Notes

In `main.tex:261-266`, Corollary 3 evaluates Theorem 6 at `z = -1` (`w = -2`) without the
convergence condition on `R - Q - P` needed for the left-hand `{}_3F_2` series
(`cor3_counterexample`). Adding `IsPositiveStable (R - Q - P + 1)` yields ordered partial-sum
convergence (`cor3_repaired_tendsto`), while adding `IsPositiveStable (R - Q - P)` gives
unconditional `tsum` convergence (`cor3_repaired`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Polynomial Set Topology
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2302_14322

section AlternatingTransformHelpers

variable {n : Type*} [Fintype n] [DecidableEq n]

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

private lemma genHypergeomTerm_smul_pow (ps qs : List (Matrix n n ℂ)) (z : ℂ) (m : ℕ) :
    genHypergeomTerm ps qs z m = z ^ m • genHypergeomTerm ps qs 1 m := by
  simp only [genHypergeomTerm_def, one_pow, mul_one, smul_smul, mul_comm]

private lemma genHypergeomTerm_three_two_half_eq {P Q R : Matrix n n ℂ}
    (hR : IsPositiveStable R) (z : ℂ) (m : ℕ) :
    genHypergeomTerm [P, (2⁻¹ : ℂ) • Q, (2⁻¹ : ℂ) • (Q + 1)]
      [(2⁻¹ : ℂ) • R, (2⁻¹ : ℂ) • (R + 1)] z m =
      ((m.factorial : ℂ)⁻¹ * z ^ m) •
        (matrixPochhammer P m * (matrixPochhammer Q (2 * m) * (matrixPochhammer R (2 * m))⁻¹)) := by
  have h2m : (2 : ℂ) ^ (2 * m) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hQ_eq : matrixPochhammer ((2⁻¹ : ℂ) • Q) m * matrixPochhammer ((2⁻¹ : ℂ) • (Q + 1)) m =
      ((2 : ℂ) ^ (2 * m))⁻¹ • matrixPochhammer Q (2 * m) := by
    rw [matrixPochhammer_two_mul, smul_smul, inv_mul_cancel₀ h2m, one_smul]
  have hR_eq : (matrixPochhammer ((2⁻¹ : ℂ) • R) m)⁻¹ *
        (matrixPochhammer ((2⁻¹ : ℂ) • (R + 1)) m)⁻¹ =
      ((2 : ℂ) ^ (2 * m)) • (matrixPochhammer R (2 * m))⁻¹ := by
    have hinv := inv_paramDivList_prod_eq hR (by omega : 1 ≤ 2) m
    rw [paramDivList_two] at hinv
    simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      Nat.cast_ofNat] using hinv
  rw [genHypergeomTerm_def]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [hQ_eq, hR_eq, Matrix.mul_assoc, smul_mul_smul_comm, inv_mul_cancel₀ h2m, one_smul]

omit [DecidableEq n] in
private lemma mul_idem_split {A B E : Matrix n n ℂ} (hE : E * E = E) (hBE : Commute B E) :
    (A * B) * E = (A * E) * (B * E) := by
  rw [Matrix.mul_assoc A E (B * E), ← Matrix.mul_assoc E B E, hBE.symm.eq,
    Matrix.mul_assoc B E E, hE, ← Matrix.mul_assoc A B E]

omit [Fintype n] [DecidableEq n] in
private lemma min3_div4_bounds {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∃ ε : ℝ, 0 < ε ∧ ε < a ∧ ε < b ∧ 2 * ε < c :=
  ⟨min (min a b) c / 4, div_pos (lt_min (lt_min ha hb) hc) (by norm_num),
    by linarith [min_le_left (min a b) c, min_le_left a b],
    by linarith [min_le_left (min a b) c, min_le_right a b],
    by linarith [min_le_right (min a b) c]⟩

omit [Fintype n] [DecidableEq n] in
private lemma summable_nat_add_one_rpow {p : ℝ} (hp : p < -1) :
    Summable fun m : ℕ ↦ (m + 1 : ℝ) ^ p := by
  simpa [Nat.cast_add, Nat.cast_one] using
    (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr hp)

private lemma spec_re_pos {P Q R L : Matrix n n ℂ} {t : ℂ × ℂ × ℂ}
    (h : ∀ a b c k : ℂ, a * t.1 + b * t.2.1 + c * t.2.2 + k ∈
      spectrum ℂ (a • P + b • Q + c • R + k • (1 : Matrix n n ℂ)))
    (hL_pos : IsPositiveStable L) (w a b c k : ℂ)
    (hL : L = a • P + b • Q + c • R + k • (1 : Matrix n n ℂ))
    (hw : w = a * t.1 + b * t.2.1 + c * t.2.2 + k) : 0 < w.re :=
  (isPositiveStable_def L).mp hL_pos w (by rw [hL, hw]; exact h a b c k)

private lemma nil_lin {P Q R E : Matrix n n ℂ} {t : ℂ × ℂ × ℂ} {D : ℕ}
    (h : ∀ a b c k : ℂ, ((a • P + b • Q + c • R + k • (1 : Matrix n n ℂ)) -
      (a * t.1 + b * t.2.1 + c * t.2.2 + k) • (1 : Matrix n n ℂ)) ^ D * E = 0)
    (w a b c k : ℂ) {L : Matrix n n ℂ}
    (hL : L = a • P + b • Q + c • R + k • (1 : Matrix n n ℂ))
    (hw : w = a * t.1 + b * t.2.1 + c * t.2.2 + k) :
    (L - w • (1 : Matrix n n ℂ)) ^ D * E = 0 := by
  rw [hL, hw]; exact h a b c k

private lemma inv_add_nat_smul_spectralBlockShift_mul {A E : Matrix n n ℂ} {w : ℂ} {d : ℕ}
    (hE : E * E = E) (hAE : Commute A E) (hA : IsPositiveStable A)
    (hw : 0 < w.re) (hd : 1 ≤ d) (hNil : (A - w • (1 : Matrix n n ℂ)) ^ d * E = 0) (m : ℕ) :
    (spectralBlockShift A E w + (m : ℂ) • (1 : Matrix n n ℂ))⁻¹ * E =
      (A + (m : ℂ) • (1 : Matrix n n ℂ))⁻¹ * E := by
  have hS : spectralBlockShift (A + (m : ℂ) • 1) E (w + m) =
      spectralBlockShift A E w + (m : ℂ) • 1 := by
    simp only [spectralBlockShift_def, Matrix.mul_add, mul_smul_comm, Matrix.mul_one,
      add_smul, smul_sub]; abel
  have hS_pos := isPositiveStable_spectralBlockShift hE hAE hd hNil hw
  have h := inv_matrixPochhammer_spectralBlockShift_mul (m := 1) (w := w + m) hE
    (hAE.add_left ((Commute.one_left E).smul_left (m : ℂ)))
    (by simpa using isUnit_add_nat_smul_one_of_isPositiveStable hA m)
    (by simpa [hS] using isUnit_add_nat_smul_one_of_isPositiveStable hS_pos m)
  simpa [hS] using h

private lemma matrixBeta_comm {A B E : Matrix n n ℂ}
    (hAE : Commute A E) (hBE : Commute B E) (hA : IsPositiveStable A) (hB : IsPositiveStable B) :
    Commute (matrixBeta A B) E := by
  have hint := integrableOn_matrixBeta hA hB
  let Ll := ContinuousLinearMap.mul ℝ (Matrix n n ℂ) E
  let Lr := (ContinuousLinearMap.mul ℝ (Matrix n n ℂ)).flip E
  have hL := (Ll.integral_comp_comm hint).symm; have hR := (Lr.integral_comp_comm hint).symm
  dsimp only [Ll, Lr, ContinuousLinearMap.mul_apply', ContinuousLinearMap.flip_apply] at hL hR
  rw [commute_iff_eq, matrixBeta_def, hL, hR]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
  rw [← Matrix.mul_assoc E, (matrixPow_comm (hAE.symm.sub_right (Commute.one_right E))).eq,
    Matrix.mul_assoc _ E, (matrixPow_comm (hBE.symm.sub_right (Commute.one_right E))).eq,
    ← Matrix.mul_assoc]

private lemma inv_mul_of_commute {A B : Matrix n n ℂ} (hA : IsUnit A) (hB : IsUnit B)
    (hAB : Commute A B) : (A * B)⁻¹ = A⁻¹ * B⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [hAB.eq, Matrix.mul_assoc, ← Matrix.mul_assoc A, Matrix.mul_nonsing_inv A
    ((Matrix.isUnit_iff_isUnit_det A).mp hA), Matrix.one_mul,
    Matrix.mul_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det B).mp hB)]

private lemma matrixPow_add_nat_smul_one_sub_one (Q : Matrix n n ℂ) {u : ℂ} (hu : u ≠ 0) (k : ℕ) :
    matrixPow u (Q + (k : ℂ) • (1 : Matrix n n ℂ) - 1) = u ^ k • matrixPow u (Q - 1) := by
  rw [show Q + (k : ℂ) • (1 : Matrix n n ℂ) - 1 = (Q - 1) + (k : ℂ) • 1 by abel,
    matrixPow_add_of_commute _ ((Commute.one_right _).smul_right _),
    matrixPow_nat_smul_one hu, mul_smul_comm, Matrix.mul_one]

private lemma fin_one_eq_smul_one (c : ℂ) :
    (Matrix.of ![![c]] : Matrix (Fin 1) (Fin 1) ℂ) = c • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  ext i j; fin_cases i; fin_cases j; simp

private def finOneReCLM : Matrix (Fin 1) (Fin 1) ℂ →L[ℝ] ℝ where
  toFun A := (A 0 0).re
  map_add' A B := Complex.add_re (A 0 0) (B 0 0)
  map_smul' r A := by simp
  cont := Complex.continuous_re.comp (Continuous.matrix_elem continuous_id 0 0)


end AlternatingTransformHelpers

section CorollaryThree

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Concrete `Fin 1` counterexample (`P = !![2]`, `Q = !![1]`, `R = !![2]`) refuting both the
`tsum` equality and ordered partial-sum convergence of Corollary 3 (`main.tex:261-266`). -/
theorem cor3_counterexample :
    let P : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of ![![(2 : ℂ)]]
    let Q : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of ![![(1 : ℂ)]]
    let R : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of ![![(2 : ℂ)]]
    P.IsHermitian ∧ Q.IsHermitian ∧ R.IsHermitian ∧
      Commute P Q ∧ Commute P R ∧ Commute Q R ∧
      IsPositiveStable P ∧ IsPositiveStable Q ∧ IsPositiveStable R ∧
      IsPositiveStable (R - Q) ∧
      hypergeomMatrix3F2 P ((2⁻¹ : ℂ) • Q) ((2⁻¹ : ℂ) • (Q + 1))
        ((2⁻¹ : ℂ) • R) ((2⁻¹ : ℂ) • (R + 1)) (-1) ≠
        matrixPow (1 / 2 : ℂ) P * ∑' m : ℕ,
          ((-2 : ℂ)⁻¹ ^ m) •
            (matrixChoose (-P) m *
              hypergeomMatrix3F2 (-(m : ℂ) • 1) ((2⁻¹ : ℂ) • Q) ((2⁻¹ : ℂ) • (Q + 1))
                ((2⁻¹ : ℂ) • R) ((2⁻¹ : ℂ) • (R + 1)) 1) ∧
      ¬ ∃ S : Matrix (Fin 1) (Fin 1) ℂ,
        Filter.Tendsto
          (fun N : ℕ ↦
            ∑ m ∈ Finset.range N,
              genHypergeomTerm [P, (2⁻¹ : ℂ) • Q, (2⁻¹ : ℂ) • (Q + 1)]
                [(2⁻¹ : ℂ) • R, (2⁻¹ : ℂ) • (R + 1)] (-1) m)
          Filter.atTop (𝓝 S) := by
  intro P Q R
  have hP_s : P = (2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := fin_one_eq_smul_one 2
  have hQ_s : Q = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by simpa using fin_one_eq_smul_one 1
  have hR_s : R = (2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := fin_one_eq_smul_one 2
  have hRQ_s : R - Q = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    rw [hR_s, hQ_s]; ext i j; fin_cases i; fin_cases j; simp; norm_num
  have hHermP : P.IsHermitian := by rw [hP_s]; ext i j; fin_cases i; fin_cases j; simp
  have hHermQ : Q.IsHermitian := by rw [hQ_s]; exact Matrix.isHermitian_one
  have hHermR : R.IsHermitian := by rw [hR_s]; ext i j; fin_cases i; fin_cases j; simp
  have hPQ : Commute P Q := by rw [hQ_s]; exact Commute.one_right P
  have hPR : Commute P R := by rw [hP_s, hR_s]
  have hQR : Commute Q R := by rw [hQ_s]; exact Commute.one_left R
  have hP := isPositiveStable_fin_one (c := (2 : ℂ)) (by norm_num)
  have hQ := isPositiveStable_fin_one (c := (1 : ℂ)) (by norm_num)
  have hR := isPositiveStable_fin_one (c := (2 : ℂ)) (by norm_num)
  have hRQ : IsPositiveStable (R - Q) := by rw [hRQ_s]; exact isPositiveStable_one
  have hlhs_term : ∀ m : ℕ,
      genHypergeomTerm [P, (2⁻¹ : ℂ) • Q, (2⁻¹ : ℂ) • (Q + 1)]
        [(2⁻¹ : ℂ) • R, (2⁻¹ : ℂ) • (R + 1)] (-1) m =
        ((-1 : ℂ) ^ m * (m + 1 : ℂ) / (2 * m + 1 : ℂ)) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    intro m
    have hpoch1 : ∀ k : ℕ, matrixPochhammer (1 : Matrix (Fin 1) (Fin 1) ℂ) k =
        (k.factorial : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := fun k ↦ by
      have heval : (ascPochhammer ℂ k).eval 1 = (k.factorial : ℂ) := by
        induction k with
        | zero => simp
        | succ j ih => rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ, Nat.cast_mul]
                       push_cast; ring
      simpa [heval] using matrixPochhammer_smul_one (n := Fin 1) 1 k
    have hpoch2 : ∀ k : ℕ, matrixPochhammer ((2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) k =
        ((k + 1).factorial : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := fun k ↦ by
      rw [matrixPochhammer_smul_one]
      have heval : (ascPochhammer ℂ k).eval 2 = ((k + 1).factorial : ℂ) := by
        induction k with
        | zero => simp
        | succ j ih =>
          rw [ascPochhammer_succ_eval, ih, show j + 1 + 1 = (j + 1) + 1 from rfl,
            Nat.factorial_succ (j + 1), Nat.cast_mul]
          push_cast; ring
      rw [heval]
    have hRinv : (matrixPochhammer R (2 * m))⁻¹ =
        (((2 * m + 1).factorial : ℂ)⁻¹) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      rw [hR_s, hpoch2]
      refine Matrix.inv_eq_right_inv ?_
      have hne : ((2 * m + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [smul_mul_smul_comm, mul_inv_cancel₀ hne, one_smul, Matrix.mul_one]
    rw [genHypergeomTerm_three_two_half_eq hR (-1) m, hP_s, hQ_s, hpoch1, hpoch2, hRinv,
      smul_mul_smul_comm, smul_mul_smul_comm, Matrix.mul_one, Matrix.mul_one, smul_smul]
    congr 1
    have hfm : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hf2m : ((2 * m).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hm2 : (2 * (m : ℂ) + 1) ≠ 0 := by
      exact_mod_cast (show (2 * m + 1 : ℕ) ≠ 0 by omega)
    rw [Nat.factorial_succ m, Nat.factorial_succ (2 * m), Nat.cast_mul, Nat.cast_mul]
    push_cast
    field_simp [hfm, hf2m, hm2]
  have hlhs_ge : ∀ m : ℕ,
      1 / 2 ≤ ‖genHypergeomTerm [P, (2⁻¹ : ℂ) • Q, (2⁻¹ : ℂ) • (Q + 1)]
        [(2⁻¹ : ℂ) • R, (2⁻¹ : ℂ) • (R + 1)] (-1) m‖ := fun m ↦ by
    rw [hlhs_term m, norm_smul, norm_one, mul_one, norm_div, norm_mul, norm_pow, norm_neg,
      norm_one, one_pow, one_mul,
      show (m + 1 : ℂ) = ((m + 1 : ℝ) : ℂ) by push_cast; rfl,
      show (2 * m + 1 : ℂ) = ((2 * m + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * m + 1)]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hnot_tend : ¬ ∃ S : Matrix (Fin 1) (Fin 1) ℂ, Filter.Tendsto
      (fun N : ℕ ↦ ∑ m ∈ Finset.range N,
        genHypergeomTerm [P, (2⁻¹ : ℂ) • Q, (2⁻¹ : ℂ) • (Q + 1)]
          [(2⁻¹ : ℂ) • R, (2⁻¹ : ℂ) • (R + 1)] (-1) m)
      Filter.atTop (𝓝 S) := by
    rintro ⟨S, hS⟩
    have hdiff := (hS.comp (Filter.tendsto_add_atTop_nat 1)).sub hS
    rw [sub_self] at hdiff
    have hterm_zero : Filter.Tendsto
        (genHypergeomTerm [P, (2⁻¹ : ℂ) • Q, (2⁻¹ : ℂ) • (Q + 1)]
          [(2⁻¹ : ℂ) • R, (2⁻¹ : ℂ) • (R + 1)] (-1))
        Filter.atTop (𝓝 0) :=
      hdiff.congr fun N ↦ by dsimp [Function.comp_def]; rw [Finset.sum_range_succ]; abel
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hterm_zero.norm (1 / 4) (by norm_num)
    have h1 := hN N le_rfl
    rw [Real.dist_eq, norm_zero, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
    linarith [hlhs_ge N]
  have hlhs_zero : hypergeomMatrix3F2 P ((2⁻¹ : ℂ) • Q) ((2⁻¹ : ℂ) • (Q + 1))
      ((2⁻¹ : ℂ) • R) ((2⁻¹ : ℂ) • (R + 1)) (-1) = 0 := by
    rw [hypergeomMatrix3F2_def, genHypergeomMatrix_def]
    exact tsum_eq_zero_of_not_summable fun hs ↦ hnot_tend ⟨_, hs.hasSum.tendsto_sum_nat⟩
  have hrhs_pos : 0 < ((matrixPow (1 / 2 : ℂ) P * ∑' m : ℕ, ((-2 : ℂ)⁻¹ ^ m) •
      (matrixChoose (-P) m * hypergeomMatrix3F2 (-(m : ℂ) • 1) ((2⁻¹ : ℂ) • Q)
        ((2⁻¹ : ℂ) • (Q + 1)) ((2⁻¹ : ℂ) • R) ((2⁻¹ : ℂ) • (R + 1)) 1)) 0 0).re := by
    rw [cor3_rhs_eq_integral hPQ hPR hQR hQ hR hRQ]
    have hG2 : matrixGamma R = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      have hc : ∀ k : ℕ, (2 : ℂ) ≠ -(k : ℂ) := fun k h ↦ by
        have hre := congrArg Complex.re h; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) k]
      rw [hR_s, matrixGamma_smul_one hc, show (2 : ℂ) = ((1 : ℕ) : ℂ) + 1 by norm_num,
        Complex.Gamma_nat_eq_factorial, Nat.factorial_one, Nat.cast_one, one_smul]
    have hC_eq : matrixGamma R * (matrixGamma Q)⁻¹ * (matrixGamma (R - Q))⁻¹ = 1 := by
      rw [hG2, hRQ_s, hQ_s, matrixGamma_one]; simp
    rw [hC_eq, Matrix.one_mul]
    have hcongr : Set.EqOn
        (fun u : ℝ ↦ matrixPow (u : ℂ) (Q - 1) * matrixPow ((1 - u : ℝ) : ℂ) (R - Q - 1) *
          matrixPow (1 + (u : ℂ) ^ 2) (-P))
        (fun u : ℝ ↦ ((1 + u ^ 2) ^ (-2 : ℝ) : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))
        (Set.Ioo (0 : ℝ) 1) := fun u hu ↦ by
      dsimp only
      rw [hRQ_s, hQ_s, sub_self]
      simp only [matrixPow_zero_exp, Matrix.one_mul]
      rw [hP_s, ← neg_smul, show 1 + (u : ℂ) ^ 2 = ((1 + u ^ 2 : ℝ) : ℂ) by push_cast; rfl,
        matrixPow_smul_one (Complex.ofReal_ne_zero.mpr (by positivity)) (-2),
        show (-2 : ℂ) = ((-2 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_cpow (by positivity), Complex.coe_smul]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hcongr]
    have hint : IntegrableOn (fun u : ℝ ↦ (1 + u ^ 2) ^ (-2 : ℝ)) (Set.Ioo (0 : ℝ) 1) :=
      ((ContinuousOn.rpow
          (continuous_const.add (continuous_pow 2)).continuousOn
        continuousOn_const fun u (_ : u ∈ Set.Icc (0 : ℝ) 1) ↦
          Or.inl (by change 1 + u ^ 2 ≠ 0; positivity))).integrableOn_Icc.mono_set
        Set.Ioo_subset_Icc_self
    have hmap := finOneReCLM.integral_comp_comm (hint.smul_const (1 : Matrix (Fin 1) (Fin 1) ℂ))
    change finOneReCLM (∫ u in Set.Ioo (0 : ℝ) 1,
      ((1 + u ^ 2) ^ (-2 : ℝ) : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) > 0
    rw [← hmap]
    have hpt : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
        (1 / 4 : ℝ) ≤ finOneReCLM (((1 + u ^ 2) ^ (-2 : ℝ) : ℝ) •
          (1 : Matrix (Fin 1) (Fin 1) ℂ)) := fun u hu ↦ by
      change (1 / 4 : ℝ) ≤
        ((((1 + u ^ 2) ^ (-2 : ℝ) : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) 0 0).re
      rw [Matrix.smul_apply, Matrix.one_apply_eq, Complex.real_smul, mul_one, Complex.ofReal_re,
        show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
        Real.rpow_natCast]
      have hu2 : 1 + u ^ 2 ≤ 2 := by nlinarith [hu.1, hu.2]
      have hle4 : (1 + u ^ 2) ^ 2 ≤ 4 := by nlinarith [hu2]
      calc (1 / 4 : ℝ) = (4 : ℝ)⁻¹ := by norm_num
        _ ≤ ((1 + u ^ 2) ^ 2)⁻¹ := inv_anti₀ (by positivity) hle4
    have h_ge : (1 / 4 : ℝ) ≤ ∫ u in Set.Ioo (0 : ℝ) 1,
        finOneReCLM (((1 + u ^ 2) ^ (-2 : ℝ) : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
      have h1 : (∫ _ in Set.Ioo (0 : ℝ) 1, (1 / 4 : ℝ)) = 1 / 4 := by
        rw [MeasureTheory.setIntegral_const, Real.volume_real_Ioo_of_le zero_le_one, sub_zero,
          smul_eq_mul, one_mul]
      nth_rw 1 [← h1]
      exact MeasureTheory.integral_mono_ae (integrableOn_const (by simp))
        (finOneReCLM.integrable_comp (hint.smul_const 1))
        ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall hpt))
    linarith
  refine ⟨hHermP, hHermQ, hHermR, hPQ, hPR, hQR, hP, hQ, hR, hRQ, fun heq ↦ ?_, hnot_tend⟩
  rw [hlhs_zero] at heq
  rw [← heq] at hrhs_pos
  simp at hrhs_pos

private lemma norm_matrixBeta_add_double_le
    {Q B E : Matrix n n ℂ} {μ β : ℂ} {d : ℕ}
    (hE : E * E = E) (hQE : Commute Q E) (hBE : Commute B E) (hd : 1 ≤ d)
    (hNilQ : ((Q - 1) - (μ - 1) • (1 : Matrix n n ℂ)) ^ d * E = 0)
    (hNilB : ((B - 1) - (β - 1) • (1 : Matrix n n ℂ)) ^ d * E = 0)
    (hQ : IsPositiveStable Q) (hB : IsPositiveStable B)
    {ε : ℝ} (hε : 0 < ε) (hεμ : ε < μ.re) (hεβ : ε < β.re) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ,
      ‖matrixBeta (Q + ((2 * m : ℕ) : ℂ) • (1 : Matrix n n ℂ)) B * E‖ ≤
        C * (m + 1 : ℝ) ^ (-(β.re - ε)) := by
  have hQ1E := hQE.sub_left (Commute.one_left E)
  have hB1E := hBE.sub_left (Commute.one_left E)
  obtain ⟨C₁, _, hB₁⟩ :=
    norm_matrixPow_Ioo_le (spectrum_spectralBlockShift_subset hE hQ1E hd hNilQ) hε
  obtain ⟨C₂, _, hB₂⟩ :=
    norm_matrixPow_Ioo_le (spectrum_spectralBlockShift_subset hE hB1E hd hNilB) hε
  obtain ⟨C₃, _, hB₃⟩ := beta_shift_le (a := μ.re - ε) (b := β.re - ε)
    (sub_pos.mpr hεμ) (sub_pos.mpr hεβ) (by omega : 1 ≤ 2)
  refine ⟨C₁ * C₂ * ‖E‖ ^ 2 * C₃ + 1, by positivity, fun m ↦ ?_⟩
  have hQm : IsPositiveStable (Q + ((2 * m : ℕ) : ℂ) • (1 : Matrix n n ℂ)) :=
    isPositiveStable_add_smul_one hQ (by rw [Complex.natCast_re]; exact Nat.cast_nonneg _)
  let LE : Matrix n n ℂ →L[ℝ] Matrix n n ℂ := (ContinuousLinearMap.mul ℝ (Matrix n n ℂ)).flip E
  have hmul_int := (LE.integral_comp_comm (integrableOn_matrixBeta hQm hB)).symm
  dsimp only [LE, ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply'] at hmul_int
  rw [← matrixBeta_def] at hmul_int; rw [hmul_int]
  have hint_rhs : Integrable (fun u : ℝ ↦ (C₁ * C₂ * ‖E‖ ^ 2) *
        (u ^ ((μ.re - ε) + (2 * m : ℕ) - 1) * (1 - u) ^ ((β.re - ε) - 1)))
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr
      ⟨by have : 0 < μ.re - ε := sub_pos.mpr hεμ; positivity, sub_pos.mpr hεβ⟩).const_mul _
  have hnorm_le : ‖∫ u in Set.Ioo (0 : ℝ) 1,
        (matrixPow (u : ℂ) (Q + ((2 * m : ℕ) : ℂ) • 1 - 1) *
          matrixPow ((1 - u : ℝ) : ℂ) (B - 1)) * E‖ ≤
      (C₁ * C₂ * ‖E‖ ^ 2) * ∫ u in Set.Ioo (0 : ℝ) 1,
        u ^ ((μ.re - ε) + (2 * m : ℕ) - 1) * (1 - u) ^ ((β.re - ε) - 1) := by
    rw [← MeasureTheory.integral_const_mul]
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans (MeasureTheory.integral_mono_ae
      (LE.integrable_comp (integrableOn_matrixBeta hQm hB)).norm hint_rhs ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [matrixPow_add_nat_smul_one_sub_one Q (Complex.ofReal_ne_zero.mpr hu.1.ne') (2 * m),
      smul_mul_assoc, smul_mul_assoc, mul_idem_split hE (matrixPow_comm hB1E.symm).symm,
      ← matrixPow_spectralBlockShift_mul (w := μ - 1) _ hE hQ1E,
      ← matrixPow_spectralBlockShift_mul (w := β - 1) _ hE hB1E,
      norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hu.1.le]
    have hm1 := (norm_mul_le _ E).trans (mul_le_mul_of_nonneg_right (hB₁ u hu) (norm_nonneg E))
    have hm2 := (norm_mul_le _ E).trans (mul_le_mul_of_nonneg_right
      (hB₂ (1 - u) ⟨sub_pos.mpr hu.2, sub_lt_self 1 hu.1⟩) (norm_nonneg E))
    refine (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
      (mul_le_mul hm1 hm2 (norm_nonneg _) ((norm_nonneg _).trans hm1)))
      (pow_nonneg hu.1.le _)).trans_eq ?_
    rw [← Real.rpow_natCast u (2 * m), show u ^ ((2 * m : ℕ) : ℝ) *
        (C₁ * u ^ ((μ - 1).re - ε) * ‖E‖ * (C₂ * (1 - u) ^ ((β - 1).re - ε) * ‖E‖)) =
        C₁ * C₂ * ‖E‖ ^ 2 * ((u ^ ((μ - 1).re - ε) * u ^ ((2 * m : ℕ) : ℝ)) *
          (1 - u) ^ ((β - 1).re - ε)) by ring, ← Real.rpow_add hu.1,
      show (μ - 1).re - ε + (2 * m : ℕ) = μ.re - ε + (2 * m : ℕ) - 1 by simp; ring,
      show (β - 1).re - ε = β.re - ε - 1 by simp; ring]
  refine (hnorm_le.trans (mul_le_mul_of_nonneg_left (hB₃ m) (by positivity))).trans ?_
  rw [← mul_assoc]; gcongr; linarith

private lemma three_two_half_step_diff_le {P Q R E : Matrix n n ℂ} {ν : ℂ} {d : ℕ}
    (hPQ : Commute P Q) (hPR : Commute P R) (hQR : Commute Q R)
    (hR : IsPositiveStable R)
    (hE : E * E = E) (hPE : Commute P E) (hQE : Commute Q E) (hRE : Commute R E)
    (hd : 1 ≤ d) (hNilR : (R - ν • (1 : Matrix n n ℂ)) ^ d * E = 0) (hnu : 0 < ν.re)
    {C_inv C c δ : ℝ}
    (hB_inv : ∀ r : ℝ, 0 ≤ r → ‖(spectralBlockShift R E ν + (r : ℂ) • 1)⁻¹‖ ≤ C_inv / (r + 1))
    (m : ℕ)
    (h_am : ‖(((m.factorial : ℂ)⁻¹) • (matrixPochhammer P m *
      (matrixPochhammer Q (2 * m) * (matrixPochhammer R (2 * m))⁻¹))) * E‖ ≤
      C * (m + 1 : ℝ) ^ (c - 1 - δ)) :
    let a := fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹) •
      (matrixPochhammer P k * (matrixPochhammer Q (2 * k) * (matrixPochhammer R (2 * k))⁻¹))
    let A₂ : Matrix n n ℂ := (4 : ℂ) • P + (4 : ℂ) • Q - (4 : ℂ) • R - (4 : ℂ) • 1
    let A₁ : Matrix n n ℂ := Q * Q + Q + (4 : ℂ) • (P * Q) + (2 : ℂ) • P - R * R - (5 : ℂ) • R -
      (2 : ℂ) • 1
    let A₀ : Matrix n n ℂ := P * (Q * Q) + P * Q - R * R - R
    ‖(a (m + 1) - a m) * E‖ ≤
      (C * (‖A₂‖ + ‖A₁‖ + ‖A₀‖) * (C_inv * ‖E‖) ^ 2 + 1) * (m + 1 : ℝ) ^ (c - 2 - δ) := by
  intro a A₂ A₁ A₀
  let Q₂ : Matrix n n ℂ :=
    (Q + ((2 * m : ℕ) : ℂ) • 1) * (Q + ((2 * m + 1 : ℕ) : ℂ) • 1)
  let R₀ : Matrix n n ℂ := R + ((2 * m : ℕ) : ℂ) • 1
  let R₁ : Matrix n n ℂ := R + ((2 * m + 1 : ℕ) : ℂ) • 1
  let R₂ : Matrix n n ℂ := R₀ * R₁
  have hR₀_u : IsUnit R₀ := isUnit_add_nat_smul_one_of_isPositiveStable hR (2 * m)
  have hR₁_u : IsUnit R₁ := isUnit_add_nat_smul_one_of_isPositiveStable hR (2 * m + 1)
  have hR₂_u : IsUnit R₂ := hR₀_u.mul hR₁_u
  have hR_poch_u : IsUnit (matrixPochhammer R (2 * m)) :=
    isUnit_matrixPochhammer_of_isPositiveStable hR (2 * m)
  have hR₀R₁_comm : Commute R₀ R₁ :=
    ((Commute.refl R).add_right ((Commute.one_right R).smul_right _)).add_left
      (((Commute.one_left R).add_right ((Commute.one_right 1).smul_right _)).smul_left _)
  have hR₂_inv : R₂⁻¹ = R₀⁻¹ * R₁⁻¹ := inv_mul_of_commute hR₀_u hR₁_u hR₀R₁_comm
  have hR_succ : matrixPochhammer R (2 * (m + 1)) = matrixPochhammer R (2 * m) * R₂ := by
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, matrixPochhammer_succ,
      matrixPochhammer_succ, Matrix.mul_assoc]
  have hQ_succ : matrixPochhammer Q (2 * (m + 1)) = matrixPochhammer Q (2 * m) * Q₂ := by
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, matrixPochhammer_succ,
      matrixPochhammer_succ, Matrix.mul_assoc]
  have hR₀R : Commute R₀ R := (Commute.refl R).add_left ((Commute.one_left R).smul_left _)
  have hR₁R : Commute R₁ R := (Commute.refl R).add_left ((Commute.one_left R).smul_left _)
  have hcomm_poch_R₂ : Commute (matrixPochhammer R (2 * m)) R₂ :=
    (matrixPochhammer_comm hR₀R (2 * m)).symm.mul_right (matrixPochhammer_comm hR₁R (2 * m)).symm
  have hinv_succ : (matrixPochhammer R (2 * (m + 1)))⁻¹ =
      (matrixPochhammer R (2 * m))⁻¹ * R₂⁻¹ := by
    rw [hR_succ]
    exact inv_mul_of_commute hR_poch_u hR₂_u hcomm_poch_R₂
  have hP_Q₂_comm : Commute (P + (m : ℂ) • 1) (matrixPochhammer Q (2 * m)) :=
    matrixPochhammer_comm (hPQ.add_left ((Commute.one_left Q).smul_left _)) (2 * m)
  have hP_R_comm : Commute (P + (m : ℂ) • 1) (matrixPochhammer R (2 * m))⁻¹ :=
    inv_matrixPochhammer_comm (hPR.add_left ((Commute.one_left R).smul_left _)) (2 * m) hR_poch_u
  have hQ₂_R_comm : Commute Q₂ (matrixPochhammer R (2 * m))⁻¹ :=
    inv_matrixPochhammer_comm ((hQR.add_left ((Commute.one_left R).smul_left _)).mul_left
      (hQR.add_left ((Commute.one_left R).smul_left _))) (2 * m) hR_poch_u
  have ha_succ : a (m + 1) = a m * (((m + 1 : ℂ)⁻¹) • ((P + (m : ℂ) • 1) * Q₂ * R₂⁻¹)) := by
    dsimp only [a]
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_inv, mul_comm ((m : ℂ) + 1)⁻¹,
      matrixPochhammer_succ P m, hQ_succ, hinv_succ, ← smul_smul, smul_mul_assoc, mul_smul_comm]
    congr 1; congr 1
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (P + (m : ℂ) • 1) (matrixPochhammer Q (2 * m)), hP_Q₂_comm.eq,
      Matrix.mul_assoc, ← Matrix.mul_assoc Q₂ (matrixPochhammer R (2 * m))⁻¹, hQ₂_R_comm.eq,
      Matrix.mul_assoc (matrixPochhammer R (2 * m))⁻¹,
      ← Matrix.mul_assoc (P + (m : ℂ) • 1) (matrixPochhammer R (2 * m))⁻¹, hP_R_comm.eq,
      Matrix.mul_assoc]
  have ha_m_eq : a m = a m * (((m + 1 : ℂ)⁻¹) • ((m + 1 : ℂ) • R₂ * R₂⁻¹)) := by
    rw [smul_mul_assoc (m + 1 : ℂ), smul_smul, inv_mul_cancel₀ (Nat.cast_add_one_ne_zero m),
      one_smul, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hR₂_u),
      Matrix.mul_one]
  let k' : ℂ := m
  have hQ₂_exp : Q₂ = Q * Q + (4 * k' + 1) • Q + (4 * k' ^ 2 + 2 * k') • (1 : Matrix n n ℂ) := by
    dsimp only [Q₂, k']
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    simp only [Matrix.add_mul, Matrix.mul_add, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
      Matrix.one_mul, Matrix.mul_one]
    module
  have hR₂_exp : R₂ = R * R + (4 * k' + 1) • R + (4 * k' ^ 2 + 2 * k') • (1 : Matrix n n ℂ) := by
    dsimp only [R₂, R₀, R₁, k']
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    simp only [Matrix.add_mul, Matrix.mul_add, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
      Matrix.one_mul, Matrix.mul_one]
    module
  have hpoly_diff : (P + (m : ℂ) • 1) * Q₂ - (m + 1 : ℂ) • R₂ =
      k' ^ 2 • A₂ + k' • A₁ + A₀ := by
    rw [hQ₂_exp, hR₂_exp]
    simp only [Matrix.add_mul, Matrix.mul_add, mul_smul_comm, smul_mul_assoc, Matrix.mul_one,
      Matrix.one_mul, smul_add, smul_smul, A₂, A₁, A₀, smul_sub]
    module
  have hA₂E : Commute A₂ E := (((((hPE.smul_left _).add_left
    (hQE.smul_left _)).sub_left (hRE.smul_left _)).sub_left
    ((Commute.one_left _).smul_left _)))
  have hA₁E : Commute A₁ E := (((((((hQE.mul_left hQE).add_left hQE).add_left
    ((hPE.mul_left hQE).smul_left _)).add_left (hPE.smul_left _)).sub_left
    (hRE.mul_left hRE)).sub_left (hRE.smul_left _)).sub_left ((Commute.one_left _).smul_left _))
  have hA₀E : Commute A₀ E := ((((hPE.mul_left (hQE.mul_left hQE)).add_left
    (hPE.mul_left hQE)).sub_left (hRE.mul_left hRE)).sub_left hRE)
  have hR₀E : Commute R₀⁻¹ E := by
    simpa only [matrixPochhammer_one] using (inv_matrixPochhammer_comm
      (hRE.add_left ((Commute.one_left _).smul_left _)).symm 1
      (by simpa only [matrixPochhammer_one] using hR₀_u)).symm
  have hR₁E : Commute R₁⁻¹ E := by
    simpa only [matrixPochhammer_one] using (inv_matrixPochhammer_comm
      (hRE.add_left ((Commute.one_left _).smul_left _)).symm 1
      (by simpa only [matrixPochhammer_one] using hR₁_u)).symm
  have hR₂E : Commute R₂⁻¹ E := hR₂_inv ▸ hR₀E.mul_left hR₁E
  have hcomm_diff : Commute (((m + 1 : ℂ)⁻¹) • ((k' ^ 2 • A₂ + k' • A₁ + A₀) * R₂⁻¹)) E :=
    ((((hA₂E.smul_left _).add_left (hA₁E.smul_left _)).add_left hA₀E).mul_left hR₂E).smul_left _
  have hdiff_id : (a (m + 1) - a m) * E = (a m * E) * (((m + 1 : ℂ)⁻¹) •
      ((k' ^ 2 • A₂ + k' • A₁ + A₀) * ((R₀⁻¹ * E) * (R₁⁻¹ * E)))) := by
    rw [show a (m + 1) - a m = a m * (((m + 1 : ℂ)⁻¹) •
        ((k' ^ 2 • A₂ + k' • A₁ + A₀) * R₂⁻¹)) by
      rw [ha_succ]; nth_rw 2 [ha_m_eq]; rw [← Matrix.mul_sub, ← smul_sub, ← Matrix.sub_mul,
        hpoly_diff],
      mul_idem_split hE hcomm_diff, smul_mul_assoc ((m + 1 : ℂ)⁻¹),
      Matrix.mul_assoc (k' ^ 2 • A₂ + k' • A₁ + A₀), hR₂_inv,
      mul_idem_split hE hR₁E]
  have hm_poly : ‖((m + 1 : ℂ)⁻¹) • (k' ^ 2 • A₂ + k' • A₁ + A₀)‖ ≤
      (‖A₂‖ + ‖A₁‖ + ‖A₀‖) * (m + 1 : ℝ) := by
    rw [norm_smul, norm_inv, show (m + 1 : ℂ) = ((m + 1 : ℕ) : ℂ) by push_cast; rfl,
      Complex.norm_natCast, inv_mul_le_iff₀ (by positivity : (0 : ℝ) < (m + 1 : ℕ))]
    have hk_norm : ‖k'‖ = (m : ℝ) := Complex.norm_natCast m
    have h1 : ‖k' ^ 2 • A₂ + k' • A₁ + A₀‖ ≤ (m : ℝ) ^ 2 * ‖A₂‖ + (m : ℝ) * ‖A₁‖ + ‖A₀‖ :=
      calc ‖k' ^ 2 • A₂ + k' • A₁ + A₀‖
          ≤ ‖k' ^ 2 • A₂ + k' • A₁‖ + ‖A₀‖ := norm_add_le _ _
        _ ≤ (‖k' ^ 2 • A₂‖ + ‖k' • A₁‖) + ‖A₀‖ := add_le_add (norm_add_le _ _) le_rfl
        _ = (m : ℝ) ^ 2 * ‖A₂‖ + (m : ℝ) * ‖A₁‖ + ‖A₀‖ := by
          rw [norm_smul, norm_smul, norm_pow, hk_norm]
    have hm1_r : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
    have h1_r : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
    have h12 : (m : ℝ) ^ 2 ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by
      exact pow_le_pow_left₀ (Nat.cast_nonneg m) hm1_r 2
    have h2 : (m : ℝ) ^ 2 * ‖A₂‖ + (m : ℝ) * ‖A₁‖ + ‖A₀‖ ≤
        ((m + 1 : ℕ) : ℝ) ^ 2 * ‖A₂‖ + ((m + 1 : ℕ) : ℝ) ^ 2 * ‖A₁‖ +
          ((m + 1 : ℕ) : ℝ) ^ 2 * ‖A₀‖ := by
      have hm_le2 : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := hm1_r.trans (le_self_pow₀ h1_r (by omega))
      have h1_le2 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := one_le_pow₀ h1_r
      refine add_le_add (add_le_add (mul_le_mul_of_nonneg_right h12 (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hm_le2 (norm_nonneg _)))
        (le_mul_of_one_le_left (norm_nonneg _) h1_le2)
    refine h1.trans (h2.trans_eq ?_)
    have hcast : (((m + 1 : ℕ) : ℝ)) = (m + 1 : ℝ) := by push_cast; rfl
    rw [hcast]; ring
  have hC_inv_nn : 0 ≤ C_inv := by
    have h0 : 0 ≤ C_inv / ((0 : ℝ) + 1) := (norm_nonneg _).trans (hB_inv 0 le_rfl)
    linarith
  have hinv_le : ∀ j : ℕ, m + 1 ≤ j + 1 →
      ‖(R + (j : ℂ) • (1 : Matrix n n ℂ))⁻¹ * E‖ ≤ (C_inv * ‖E‖) / (m + 1 : ℝ) :=
    fun j hj ↦ by
      rw [← inv_add_nat_smul_spectralBlockShift_mul hE hRE hR hnu hd hNilR j]
      have hjb := hB_inv (j : ℝ) (Nat.cast_nonneg j)
      have hj_le : C_inv / ((j : ℝ) + 1) ≤ C_inv / (m + 1 : ℝ) :=
        div_le_div_of_nonneg_left hC_inv_nn (by positivity) (by exact_mod_cast hj)
      rw [show (j : ℂ) = ((j : ℝ) : ℂ) from (Complex.ofReal_natCast j).symm]
      refine ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
        (hjb.trans hj_le) (norm_nonneg _))).trans_eq (by ring)
  have hR₂_le : ‖(R₀⁻¹ * E) * (R₁⁻¹ * E)‖ ≤ (C_inv * ‖E‖) ^ 2 / (m + 1 : ℝ) ^ 2 := by
    have h0 := hinv_le (2 * m) (by omega)
    have h1 := hinv_le (2 * m + 1) (by omega)
    exact ((norm_mul_le _ _).trans (mul_le_mul h0 h1 (norm_nonneg _) (by positivity))).trans_eq
      (by rw [div_mul_div_comm, ← sq, ← sq])
  rw [hdiff_id, ← smul_mul_assoc]
  refine ((norm_mul_le _ _).trans (mul_le_mul h_am ((norm_mul_le _ _).trans
    (mul_le_mul hm_poly hR₂_le (norm_nonneg _) (by positivity))) (norm_nonneg _)
    ((norm_nonneg _).trans h_am))).trans ?_
  rw [show (C * (m + 1 : ℝ) ^ (c - 1 - δ)) * (((‖A₂‖ + ‖A₁‖ + ‖A₀‖) * (m + 1 : ℝ)) *
          ((C_inv * ‖E‖) ^ 2 / (m + 1 : ℝ) ^ 2)) =
        (C * (‖A₂‖ + ‖A₁‖ + ‖A₀‖) * (C_inv * ‖E‖) ^ 2) *
          ((m + 1 : ℝ) ^ (c - 1 - δ) / (m + 1 : ℝ)) by
      have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
      field_simp [hm1]]
  nth_rw 2 [← Real.rpow_one (m + 1 : ℝ)]
  rw [← Real.rpow_sub (by positivity : (0 : ℝ) < m + 1),
    show c - 1 - δ - 1 = c - 2 - δ by ring]
  gcongr; linarith

private lemma three_two_half_block_decay {P Q R : Matrix n n ℂ}
    (hPQ : Commute P Q) (hPR : Commute P R) (hQR : Commute Q R)
    (hQ : IsPositiveStable Q) (hR : IsPositiveStable R) (hRQ : IsPositiveStable (R - Q))
    {c : ℝ} (hcond : IsPositiveStable (R - Q - P + (c : ℂ) • (1 : Matrix n n ℂ))) :
    ∃ (T : Finset (ℂ × ℂ × ℂ)) (E : ℂ × ℂ × ℂ → Matrix n n ℂ),
      (∑ t ∈ T, E t = 1) ∧ ∀ t ∈ T, ∃ C > 0, ∃ C' > 0, ∃ δ > 0, ∀ m : ℕ,
        let a := fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹) •
          (matrixPochhammer P k * (matrixPochhammer Q (2 * k) * (matrixPochhammer R (2 * k))⁻¹))
        ‖a m * E t‖ ≤ C * (m + 1 : ℝ) ^ (c - 1 - δ) ∧
        ‖(a (m + 1) - a m) * E t‖ ≤ C' * (m + 1 : ℝ) ^ (c - 2 - δ) := by
  obtain ⟨T, E, D, hD, _, hE_sum, hE_idem, _, hE_comm, hE_nil, hE_spec⟩ :=
    exists_joint_spectral_idempotents hPQ hPR hQR
  refine ⟨T, E, hE_sum, fun t ht ↦ ?_⟩
  by_cases hEt : E t = 0
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, 1, zero_lt_one, fun _ ↦ ?_⟩
    simp only [hEt, Matrix.mul_zero, norm_zero, one_mul]
    exact ⟨Real.rpow_nonneg (by positivity) _, Real.rpow_nonneg (by positivity) _⟩
  obtain ⟨ε, hε_pos, hεμ, hεβ, h2εγ⟩ := min3_div4_bounds
    (spec_re_pos (hE_spec t ht hEt) hQ t.2.1 0 1 0 0 (by module) (by ring))
    (spec_re_pos (hE_spec t ht hEt) hRQ (t.2.2 - t.2.1) 0 (-1) 1 0 (by module) (by ring))
    (spec_re_pos (hE_spec t ht hEt) hcond (t.2.2 - t.2.1 - t.1 + (c : ℂ))
      (-1) (-1) 1 (c : ℂ) (by module) (by ring))
  let δ : ℝ := (t.2.2 - t.2.1 - t.1 + (c : ℂ)).re - 2 * ε
  have hδ_pos : 0 < δ := sub_pos.mpr h2εγ
  obtain ⟨C₁, hC₁_pos, hB₁⟩ := norm_matrixPochhammer_div_factorial_le_of_spectrum_singleton
    (spectrum_spectralBlockShift_subset (hE_idem t ht) (hE_comm t ht).1 hD
      (nil_lin (hE_nil t ht) t.1 1 0 0 0 (by module) (by ring))) hε_pos
  obtain ⟨C₂, _, hB₂⟩ := norm_matrixBeta_add_double_le (hE_idem t ht) (hE_comm t ht).2.1
    ((hE_comm t ht).2.2.sub_left (hE_comm t ht).2.1) hD
    (nil_lin (hE_nil t ht) (t.2.1 - 1) 0 1 0 (-1) (by module) (by ring))
    (nil_lin (hE_nil t ht) (t.2.2 - t.2.1 - 1) 0 (-1) 1 (-1) (by module) (by ring))
    hQ hRQ hε_pos hεμ hεβ
  let S_R := spectralBlockShift R (E t) t.2.2
  have hnu := spec_re_pos (hE_spec t ht hEt) hR t.2.2 0 0 1 0 (by module) (by ring)
  obtain ⟨C_inv, _, hB_inv⟩ := norm_add_ofReal_smul_one_inv_le_of_spectrum_singleton
    (spectrum_spectralBlockShift_subset (hE_idem t ht) (hE_comm t ht).2.2 hD
      (nil_lin (hE_nil t ht) t.2.2 0 0 1 0 (by module) (by ring))) hnu
  let C_g := matrixGamma R * (matrixGamma Q)⁻¹ * (matrixGamma (R - Q))⁻¹
  have hcomm_C := commute_gammaPrefactor_three hPQ hPR hQ hR hRQ
  let C : ℝ := ‖C_g‖ * C₁ * C₂ + 1
  let A₂ : Matrix n n ℂ := (4 : ℂ) • P + (4 : ℂ) • Q - (4 : ℂ) • R - (4 : ℂ) • 1
  let A₁ : Matrix n n ℂ := Q * Q + Q + (4 : ℂ) • (P * Q) + (2 : ℂ) • P - R * R - (5 : ℂ) • R -
    (2 : ℂ) • 1
  let A₀ : Matrix n n ℂ := P * (Q * Q) + P * Q - R * R - R
  let C' : ℝ := C * (‖A₂‖ + ‖A₁‖ + ‖A₀‖) * (C_inv * ‖E t‖) ^ 2 + 1
  refine ⟨C, by positivity, C', by positivity, δ, hδ_pos, fun m ↦ ?_⟩
  let a := fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹) •
    (matrixPochhammer P k * (matrixPochhammer Q (2 * k) * (matrixPochhammer R (2 * k))⁻¹))
  have h_am : ‖a m * E t‖ ≤ C * (m + 1 : ℝ) ^ (c - 1 - δ) := by
    have hQm : IsPositiveStable (Q + ((2 * m : ℕ) : ℂ) • (1 : Matrix n n ℂ)) :=
      isPositiveStable_add_smul_one hQ (by rw [Complex.natCast_re]; exact Nat.cast_nonneg _)
    have hBetaE := matrixBeta_comm ((hE_comm t ht).2.1.add_left ((Commute.one_left _).smul_left _))
      ((hE_comm t ht).2.2.sub_left (hE_comm t ht).2.1) hQm hRQ
    have hid : a m * E t = C_g * ((((m.factorial : ℂ)⁻¹) •
          matrixPochhammer (spectralBlockShift P (E t) t.1) m) *
        (matrixBeta (Q + ((2 * m : ℕ) : ℂ) • 1) (R - Q) * E t)) := by
      dsimp only [a]
      rw [matrixPochhammer_div_eq_beta hQR hQ hRQ (2 * m),
        ← Matrix.mul_assoc (matrixPochhammer P m),
        (matrixPochhammer_comm hcomm_C.symm m).symm.eq, smul_mul_assoc, Matrix.mul_assoc C_g,
        Matrix.mul_assoc C_g, ← mul_smul_comm ((m.factorial : ℂ)⁻¹) C_g]
      congr 1
      rw [mul_idem_split (hE_idem t ht) hBetaE,
        (matrixPochhammer_spectralBlockShift_mul (hE_idem t ht) (hE_comm t ht).1 m).symm,
        ← mul_idem_split (hE_idem t ht) hBetaE, Matrix.mul_assoc, ← smul_mul_assoc]
    rw [hid]
    refine ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
      (mul_le_mul (hB₁ m) (hB₂ m) (norm_nonneg _) (by positivity))) (norm_nonneg C_g))).trans ?_
    have hexp : t.1.re - 1 + ε + -(t.2.2 - t.2.1).re + ε = c - 1 - δ := by
      dsimp [δ]; ring
    rw [show ‖C_g‖ * ((C₁ * (m + 1 : ℝ) ^ (t.1.re - 1 + ε)) *
          (C₂ * (m + 1 : ℝ) ^ (-((t.2.2 - t.2.1).re - ε)))) =
        (‖C_g‖ * C₁ * C₂) * ((m + 1 : ℝ) ^ (t.1.re - 1 + ε) *
          (m + 1 : ℝ) ^ (-((t.2.2 - t.2.1).re - ε))) by ring,
      ← Real.rpow_add (by positivity : (0 : ℝ) < m + 1),
      show t.1.re - 1 + ε + -((t.2.2 - t.2.1).re - ε) = c - 1 - δ by linarith]
    exact mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (Real.rpow_nonneg (by positivity) _)
  refine ⟨h_am, ?_⟩
  exact three_two_half_step_diff_le hPQ hPR hQR hR (hE_idem t ht) (hE_comm t ht).1
    (hE_comm t ht).2.1 (hE_comm t ht).2.2 hD
    (nil_lin (hE_nil t ht) t.2.2 0 0 1 0 (by module) (by ring)) hnu
    hB_inv m h_am

private lemma summable_alternating_of_block_decay
    {T : Finset (ℂ × ℂ × ℂ)} {E : ℂ × ℂ × ℂ → Matrix n n ℂ}
    (hE_sum : ∑ t ∈ T, E t = 1) (a : ℕ → Matrix n n ℂ)
    (hDecay : ∀ t ∈ T, ∃ C : ℝ, 0 < C ∧ ∃ C' : ℝ, 0 < C' ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ m : ℕ,
      ‖a m * E t‖ ≤ C * (m + 1 : ℝ) ^ (-δ) ∧
      ‖(a (m + 1) - a m) * E t‖ ≤ C' * (m + 1 : ℝ) ^ (-1 - δ)) :
    ∃ S : Matrix n n ℂ, Filter.Tendsto
      (fun N : ℕ ↦ ∑ m ∈ Finset.range N, ((-1 : ℂ) ^ m) • a m) Filter.atTop (𝓝 S) := by
  have hblock_conv : ∀ t ∈ T, Filter.Tendsto (fun m : ℕ ↦ a m * E t) Filter.atTop (𝓝 0) ∧
      Summable fun m : ℕ ↦ ‖(a (m + 1) - a m) * E t‖ := fun t ht ↦ by
    obtain ⟨C, _, C', _, δ, hδ_pos, hbound⟩ := hDecay t ht
    refine ⟨tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun m ↦ (hbound m).1) ?_), ((summable_nat_add_one_rpow (by linarith : -1 - δ < -1)).mul_left
        C').of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ (hbound m).2⟩
    simpa only [Function.comp_apply, Nat.cast_add, Nat.cast_one, mul_zero] using
      ((tendsto_rpow_neg_atTop hδ_pos).comp
        (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))).const_mul C
  have hsum_tend : ∀ S : Finset (ℂ × ℂ × ℂ), (∀ t ∈ S, Filter.Tendsto (fun m : ℕ ↦ a m * E t)
      Filter.atTop (𝓝 0)) → Filter.Tendsto (fun m ↦ ∑ t ∈ S, a m * E t) Filter.atTop (𝓝 0) :=
    fun S ↦ Finset.induction_on S (fun _ ↦ by simp) fun t S ht ih hS ↦ by
      simp_rw [Finset.sum_insert ht]
      simpa only [add_zero] using (hS t (Finset.mem_insert_self t S)).add
        (ih fun u hu ↦ hS u (Finset.mem_insert_of_mem hu))
  have ha_tend : Filter.Tendsto a Filter.atTop (𝓝 0) :=
    (hsum_tend T fun t ht ↦ (hblock_conv t ht).1).congr fun m ↦ by
      rw [← Finset.mul_sum, hE_sum, Matrix.mul_one]
  exact @tendsto_sum_range_alternating_of_diff (Matrix n n ℂ) _ _
    (FiniteDimensional.completeSpace ℂ (Matrix n n ℂ)) a ha_tend
    ((summable_sum fun t ht ↦ (hblock_conv t ht).2).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun m ↦ (congrArg norm (by rw [← Finset.mul_sum, hE_sum, Matrix.mul_one])).trans_le
        (norm_sum_le T fun t ↦ (a (m + 1) - a m) * E t))

/-- Sharp conditionally convergent repair of Corollary 3 (`main.tex:261-266`): adds
`IsPositiveStable (R - Q - P + 1)` so ordered partial sums of
`{}_3F_2(P, Q/2, (Q+I)/2; R/2, (R+I)/2; -1)` converge to
`(1/2)^P * ∑' m, (-2)⁻ᵐ binom(-P, m) {}_3F_2(-mI, Q/2, (Q+I)/2; R/2, (R+I)/2; 1)`. -/
theorem cor3_repaired_tendsto {P Q R : Matrix n n ℂ}
    (hPQ : Commute P Q) (hPR : Commute P R) (hQR : Commute Q R)
    (hQ : IsPositiveStable Q) (hR : IsPositiveStable R) (hRQ : IsPositiveStable (R - Q))
    (hcond : IsPositiveStable (R - Q - P + 1)) :
    Filter.Tendsto
      (fun N : ℕ ↦ ∑ m ∈ Finset.range N,
        genHypergeomTerm [P, (2⁻¹ : ℂ) • Q, (2⁻¹ : ℂ) • (Q + 1)]
          [(2⁻¹ : ℂ) • R, (2⁻¹ : ℂ) • (R + 1)] (-1) m)
      Filter.atTop
      (𝓝 (matrixPow (1 / 2 : ℂ) P * ∑' m : ℕ,
        ((-2 : ℂ)⁻¹ ^ m) •
          (matrixChoose (-P) m *
            hypergeomMatrix3F2 (-(m : ℂ) • (1 : Matrix n n ℂ)) ((2⁻¹ : ℂ) • Q)
              ((2⁻¹ : ℂ) • (Q + 1)) ((2⁻¹ : ℂ) • R) ((2⁻¹ : ℂ) • (R + 1)) 1))) := by
  rcases isEmpty_or_nonempty n with _ | _
  · exact tendsto_const_nhds.congr fun _ ↦ Subsingleton.elim _ _
  obtain ⟨T, E, hE_sum, hDecay⟩ := three_two_half_block_decay hPQ hPR hQR hQ hR hRQ (c := 1)
    (by simpa using hcond)
  obtain ⟨S, hS_term⟩ := summable_alternating_of_block_decay hE_sum _ fun t ht ↦ by
    obtain ⟨C, hC, C', hC', δ, hδ, hb⟩ := hDecay t ht
    refine ⟨C, hC, C', hC', δ, hδ, fun m ↦ ?_⟩
    simpa only [sub_self, zero_sub, show (1 : ℝ) - 2 - δ = -1 - δ by ring] using hb m
  have hS_lhs : Filter.Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N,
      genHypergeomTerm [P, (2⁻¹ : ℂ) • Q, (2⁻¹ : ℂ) • (Q + 1)]
        [(2⁻¹ : ℂ) • R, (2⁻¹ : ℂ) • (R + 1)] (-1) m) Filter.atTop (𝓝 S) :=
    hS_term.congr fun N ↦ Finset.sum_congr rfl fun m _ ↦ by
      rw [genHypergeomTerm_three_two_half_eq hR (-1) m, smul_smul, mul_comm ((-1 : ℂ) ^ m)]
  have habel : Filter.Tendsto (fun r : ℝ ↦
      hypergeomMatrix3F2 P ((2⁻¹ : ℂ) • Q) ((2⁻¹ : ℂ) • (Q + 1))
        ((2⁻¹ : ℂ) • R) ((2⁻¹ : ℂ) • (R + 1)) (-(r : ℂ))) (𝓝[<] (1 : ℝ)) (𝓝 S) := by
    refine (tendsto_tsum_pow_nhdsLT_one hS_lhs).congr fun r ↦ ?_
    simp only [hypergeomMatrix3F2_def, genHypergeomMatrix_def]
    exact tsum_congr fun m ↦ by
      rw [genHypergeomTerm_smul_pow _ _ (-1) m, genHypergeomTerm_smul_pow _ _ (-(r : ℂ)) m,
        smul_smul, show -(r : ℂ) = (r : ℂ) * (-1 : ℂ) by ring, mul_pow]
  let C_g := matrixGamma R * (matrixGamma Q)⁻¹ * (matrixGamma (R - Q))⁻¹
  let betaKer : ℝ → Matrix n n ℂ := fun u ↦
    matrixPow (u : ℂ) (Q - 1) * matrixPow ((1 - u : ℝ) : ℂ) (R - Q - 1)
  have hbeta_int : IntegrableOn betaKer (Set.Ioo (0 : ℝ) 1) := integrableOn_matrixBeta hQ hRQ
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    ((continuousOn_matrixPow_Ioi (-P)).mono fun x hx ↦
      Set.mem_Ioi.mpr (by linarith [(Set.mem_Icc.mp hx).1]))
  let M : ℝ := max M₀ 0
  have hcongr_ru : ∀ r u : ℝ,
      matrixPow (1 - (-(r : ℂ)) * (u : ℂ) ^ 2) (-P) =
        matrixPow ((1 + r * u ^ 2 : ℝ) : ℂ) (-P) := fun r u ↦ by
    congr 1; push_cast; ring
  have hint_tend : Filter.Tendsto (fun r : ℝ ↦ ∫ u in Set.Ioo (0 : ℝ) 1,
        betaKer u * matrixPow (1 - (-(r : ℂ)) * (u : ℂ) ^ 2) (-P))
      (𝓝[<] (1 : ℝ))
      (𝓝 (∫ u in Set.Ioo (0 : ℝ) 1, betaKer u * matrixPow (1 + (u : ℂ) ^ 2) (-P))) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun u ↦ M * ‖betaKer u‖) ?_ ?_ (hbeta_int.norm.const_mul M) ?_
    · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r (hr : r ∈ Set.Ioo 0 1)
      refine ContinuousOn.aestronglyMeasurable
        ((continuousOn_matrixPow_Ioo_beta Q (R - Q)).mul (ContinuousOn.congr
          ((continuousOn_matrixPow_Ioi (-P)).comp
            (continuous_const.add (continuous_const.mul (continuous_pow 2))).continuousOn
            fun u hu ↦ Set.mem_Ioi.mpr (by change 0 < 1 + r * u ^ 2; nlinarith [hr.1, hu.1]))
          fun u _ ↦ hcongr_ru r u)) measurableSet_Ioo
    · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
      refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun u hu ↦ ?_)
      have hnorm : ‖matrixPow (1 - (-(r : ℂ)) * (u : ℂ) ^ 2) (-P)‖ ≤ M := by
        rw [hcongr_ru]
        exact (hM₀ (1 + r * u ^ 2)
          ⟨by nlinarith [hr.1, hu.1], by nlinarith [hr.2, hu.1, hu.2]⟩).trans
          (le_max_left _ _)
      exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)).trans_eq
        (mul_comm _ M))
    · rw [ae_restrict_iff' measurableSet_Ioo]; filter_upwards with u hu
      have hcont_at : ContinuousAt (fun r : ℝ ↦ matrixPow ((1 + r * u ^ 2 : ℝ) : ℂ) (-P)) 1 :=
        ContinuousAt.comp (g := fun x : ℝ ↦ matrixPow (x : ℂ) (-P))
          (f := fun r : ℝ ↦ 1 + r * u ^ 2) (x := (1 : ℝ))
          ((continuousOn_matrixPow_Ioi (-P)).continuousAt
            (Ioi_mem_nhds (by nlinarith [hu.1] : (0 : ℝ) < 1 + 1 * u ^ 2)))
          (continuousAt_const.add (continuousAt_id.mul continuousAt_const))
      have hlim := (Filter.Tendsto.const_mul (betaKer u)
        (hcont_at.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ))))).congr
        fun r ↦ congrArg (betaKer u * ·) (hcongr_ru r u).symm
      rwa [show ((1 + 1 * u ^ 2 : ℝ) : ℂ) = 1 + (u : ℂ) ^ 2 by push_cast; ring] at hlim
  have hS_eq := tendsto_nhds_unique (habel.congr' (by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
    exact thm1 hPQ hPR hQR hQ hR hRQ
      (by rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hr.1.le]; exact hr.2)))
    (hint_tend.const_mul C_g)
  rw [← cor3_rhs_eq_integral hPQ hPR hQR hQ hR hRQ] at hS_eq
  rwa [hS_eq] at hS_lhs

/-- Unconditional summability of the repaired Corollary 3 left-hand series at `z = -1` when
`IsPositiveStable (R - Q - P)`. -/
theorem cor3_repaired_summable {P Q R : Matrix n n ℂ}
    (hPQ : Commute P Q) (hPR : Commute P R) (hQR : Commute Q R)
    (hQ : IsPositiveStable Q) (hR : IsPositiveStable R) (hRQ : IsPositiveStable (R - Q))
    (hcond : IsPositiveStable (R - Q - P)) :
    Summable (genHypergeomTerm [P, (2⁻¹ : ℂ) • Q, (2⁻¹ : ℂ) • (Q + 1)]
      [(2⁻¹ : ℂ) • R, (2⁻¹ : ℂ) • (R + 1)] (-1)) := by
  rcases isEmpty_or_nonempty n with _ | _
  · exact summable_zero.congr fun _ ↦ Subsingleton.elim _ _
  obtain ⟨T, E, hE_sum, hDecay⟩ := three_two_half_block_decay hPQ hPR hQR hQ hR hRQ (c := 0)
    (by simpa using hcond)
  refine (summable_sum fun t ht ↦ ?_).congr fun m ↦ by rw [← Finset.mul_sum, hE_sum, Matrix.mul_one]
  obtain ⟨C, _, _, _, δ, _, hb⟩ := hDecay t ht
  refine ((summable_nat_add_one_rpow (by linarith : -1 - δ < -1)).mul_left C).of_norm_bounded
    fun m ↦ ?_
  rw [genHypergeomTerm_three_two_half_eq hR (-1) m, smul_mul_assoc, mul_comm _ ((-1 : ℂ) ^ m),
    mul_smul, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul, ← smul_mul_assoc]
  simpa only [zero_sub] using (hb m).1

/-- Unconditional `tsum` repair of Corollary 3 (`main.tex:261-266`): adds
`IsPositiveStable (R - Q - P)` so both the left-hand `{}_3F_2(\dots; -1)` series and the
right-hand series are unconditionally summable and equal. -/
theorem cor3_repaired {P Q R : Matrix n n ℂ}
    (hPQ : Commute P Q) (hPR : Commute P R) (hQR : Commute Q R)
    (hQ : IsPositiveStable Q) (hR : IsPositiveStable R) (hRQ : IsPositiveStable (R - Q))
    (hcond : IsPositiveStable (R - Q - P)) :
    hypergeomMatrix3F2 P ((2⁻¹ : ℂ) • Q) ((2⁻¹ : ℂ) • (Q + 1))
        ((2⁻¹ : ℂ) • R) ((2⁻¹ : ℂ) • (R + 1)) (-1) =
      matrixPow (1 / 2 : ℂ) P * ∑' m : ℕ,
        ((-2 : ℂ)⁻¹ ^ m) •
          (matrixChoose (-P) m *
            hypergeomMatrix3F2 (-(m : ℂ) • (1 : Matrix n n ℂ)) ((2⁻¹ : ℂ) • Q)
              ((2⁻¹ : ℂ) • (Q + 1)) ((2⁻¹ : ℂ) • R) ((2⁻¹ : ℂ) • (R + 1)) 1) := by
  have hsum := cor3_repaired_summable hPQ hPR hQR hQ hR hRQ hcond
  have htend := cor3_repaired_tendsto hPQ hPR hQR hQ hR hRQ
    (by simpa using isPositiveStable_add_smul_one hcond (c := (1 : ℂ)) (by simp))
  rw [hypergeomMatrix3F2_def, genHypergeomMatrix_def]
  exact tendsto_nhds_unique hsum.hasSum.tendsto_sum_nat htend

end CorollaryThree

section RemarkAfterTheoremSix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Remark following Theorem 6 (`main.tex:257-259`): at `w = 1`, the Theorem 6 argument,
prefactor, and series summands reduce identically to Corollary 2 (and via `cor1` to Theorem 3),
and at `w = -2`, they reduce identically to Corollary 3; moreover, the resulting `tsum` identities
hold whenever the respective convergence conditions `IsPositiveStable (Q - 2 • P)` and
`IsPositiveStable (R - Q - P)` are imposed. -/
theorem remarkAfterThm6 {P Q R : Matrix n n ℂ} :
    (((1 : ℂ) + 1)⁻¹ = (1 / 2 : ℂ) ∧
      matrixPow (((1 + 1 : ℝ) / 1 : ℝ) : ℂ) P = matrixPow 2 P ∧
      (∀ m : ℕ, ((1 : ℂ)⁻¹ ^ m) • (matrixChoose (-P) m *
          hypergeomMatrix3F2 (-(m : ℂ) • (1 : Matrix n n ℂ)) ((2⁻¹ : ℂ) • Q) ((2⁻¹ : ℂ) • (Q + 1))
            ((2⁻¹ : ℂ) • R) ((2⁻¹ : ℂ) • (R + 1)) 1) =
        matrixChoose (-P) m * hypergeomMatrix3F2 (-(m : ℂ) • 1) ((2⁻¹ : ℂ) • Q)
          ((2⁻¹ : ℂ) • (Q + 1)) ((2⁻¹ : ℂ) • R) ((2⁻¹ : ℂ) • (R + 1)) 1)) ∧
    ((((-2 : ℂ) + 1)⁻¹ = (-1 : ℂ)) ∧
      matrixPow (((-2 + 1 : ℝ) / (-2 : ℝ) : ℝ) : ℂ) P = matrixPow (1 / 2 : ℂ) P ∧
      (∀ m : ℕ, ((-2 : ℂ)⁻¹ ^ m) • (matrixChoose (-P) m *
          hypergeomMatrix3F2 (-(m : ℂ) • (1 : Matrix n n ℂ)) ((2⁻¹ : ℂ) • Q) ((2⁻¹ : ℂ) • (Q + 1))
            ((2⁻¹ : ℂ) • R) ((2⁻¹ : ℂ) • (R + 1)) 1) =
        ((-2 : ℂ)⁻¹ ^ m) • (matrixChoose (-P) m *
          hypergeomMatrix3F2 (-(m : ℂ) • 1) ((2⁻¹ : ℂ) • Q) ((2⁻¹ : ℂ) • (Q + 1))
            ((2⁻¹ : ℂ) • R) ((2⁻¹ : ℂ) • (R + 1)) 1))) ∧
    (Commute P Q → Commute P R → Commute Q R → IsPositiveStable Q → IsPositiveStable R →
      IsPositiveStable (R - Q) → IsPositiveStable (Q - (2 : ℂ) • P) →
      hypergeomMatrix3F2 P ((2⁻¹ : ℂ) • Q) ((2⁻¹ : ℂ) • (Q + 1))
          ((2⁻¹ : ℂ) • R) ((2⁻¹ : ℂ) • (R + 1)) (((1 : ℂ) + 1)⁻¹) =
        matrixPow (((1 + 1 : ℝ) / 1 : ℝ) : ℂ) P * ∑' m : ℕ, ((1 : ℂ)⁻¹ ^ m) •
          (matrixChoose (-P) m * hypergeomMatrix3F2 (-(m : ℂ) • 1) ((2⁻¹ : ℂ) • Q)
            ((2⁻¹ : ℂ) • (Q + 1)) ((2⁻¹ : ℂ) • R) ((2⁻¹ : ℂ) • (R + 1)) 1)) ∧
    (Commute P Q → Commute P R → Commute Q R → IsPositiveStable Q → IsPositiveStable R →
      IsPositiveStable (R - Q) → IsPositiveStable (R - Q - P) →
      hypergeomMatrix3F2 P ((2⁻¹ : ℂ) • Q) ((2⁻¹ : ℂ) • (Q + 1))
          ((2⁻¹ : ℂ) • R) ((2⁻¹ : ℂ) • (R + 1)) (((-2 : ℂ) + 1)⁻¹) =
        matrixPow (((-2 + 1 : ℝ) / (-2 : ℝ) : ℝ) : ℂ) P * ∑' m : ℕ, ((-2 : ℂ)⁻¹ ^ m) •
          (matrixChoose (-P) m * hypergeomMatrix3F2 (-(m : ℂ) • 1) ((2⁻¹ : ℂ) • Q)
            ((2⁻¹ : ℂ) • (Q + 1)) ((2⁻¹ : ℂ) • R) ((2⁻¹ : ℂ) • (R + 1)) 1)) := by
  refine ⟨⟨by norm_num, by norm_num, fun _ ↦ by simp⟩,
    ⟨by norm_num, by norm_num, fun _ ↦ rfl⟩, ?_, ?_⟩
  · intro hPQ hPR hQR hQ hR hRQ hcond
    simpa only [show ((1 : ℂ) + 1)⁻¹ = (1 / 2 : ℂ) by norm_num,
      show (((1 + 1 : ℝ) / 1 : ℝ) : ℂ) = 2 by norm_num, inv_one, one_pow, one_smul] using
      cor2_repaired hPQ hPR hQR hQ hR hRQ hcond
  · intro hPQ hPR hQR hQ hR hRQ hcond
    simpa only [show ((-2 : ℂ) + 1)⁻¹ = (-1 : ℂ) by norm_num,
      show (((-2 + 1 : ℝ) / (-2 : ℝ) : ℝ) : ℂ) = 1 / 2 by norm_num] using
      cor3_repaired hPQ hPR hQR hQ hR hRQ hcond

end RemarkAfterTheoremSix

end Papers.arxiv_2302_14322
