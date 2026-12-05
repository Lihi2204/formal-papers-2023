module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walter Van Assche, "A Golub-Welsch version
   for simultaneous Gaussian quadrature", arXiv:2309.11864v1, https://arxiv.org/abs/2309.11864,
   DOI: https://doi.org/10.1007/s11075-024-01767-2. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_11864.BesselKWeights
public import Papers.arxiv_2309_11864.GeneralTheory

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Turan
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Modified Bessel `(K_ν, K_{ν+1})` Multiple Orthogonal Polynomials

Formalization of Section 2.2 (`Property 1`, `Property 2`, stepline normality) and Section 6.1
(`A, D` matrices, Golub–Welsch instantiation, `α = 1, ν = 0, N = 2` witness) of Walter Van Assche,
*A Golub-Welsch version for simultaneous Gaussian quadrature* (`arXiv:2309.11864v1`), proved under
standard Lean axioms.

## Main declarations
* `Papers.arxiv_2309_11864.isNormalMultiIndex_besselKPair_stepline`,
  `Papers.arxiv_2309_11864.besselKSteplinePoly` (`_def`, `monic_`, `natDegree_`),
  `finiteDiff_eval_eq_zero_of_degree_lt`, `isTypeIIMOP_besselKSteplinePoly`,
  `typeIIMOP_besselKPair_stepline`, `besselKRecB`/`C`/`D` (`_def`),
  `besselKSteplinePoly_recurrence`, `steplineRecCoeff_besselKPair_zero`/`_one`/`_two`,
  `typeIIMOP_besselKPair_recurrence`, `typeIFunction_besselKPair_recurrence`.
* `Papers.arxiv_2309_11864.rodriguesKStep` (`_zero`, `_succ`, `_mem_degreeLT`),
  `Papers.arxiv_2309_11864.rodriguesKPair` (`_def`),
  `iteratedDeriv_pow_mul_besselKAlphaWeight`, `typeIMOP_besselKPair_eq_smul_rodriguesKPair`,
  `typeIFunction_besselKPair_eq_iteratedDeriv`,
  `mul_typeIFunction_macdonaldWeight_eq_iteratedDeriv`,
  `not_rodrigues_besselK_unnormalized_eq_normalized`, `not_forall_rodrigues_besselK_paper`,
  `steplineTypeIMatrix_besselKPair` (`_one_zero`),
  `steplineTypeIIMomentMatrix_besselKPair_one_zero`, `golubWelsch_besselKPair`
  (`_one_zero_witness`).

## Source correspondence & errata
`main.tex` (`arXiv:2309.11864v1`): Section 2.2 (`\label{prop1}`,
lines 213–217; `\label{prop2}`, lines 219–230) and Section 6.1 (lines 587–605). In `\label{prop1}`,
the Rodrigues identities omit `((-1)^m m! \Gamma(m + \alpha + \nu + 1)\Gamma(m + \alpha + 1))^{-1}`
required by `(2.1)`, proved in `typeIMOP_besselKPair_eq_smul_rodriguesKPair`,
`typeIFunction_besselKPair_eq_iteratedDeriv`, and
`mul_typeIFunction_macdonaldWeight_eq_iteratedDeriv`, with counterexample
`not_rodrigues_besselK_unnormalized_eq_normalized` and universal refutation
`not_forall_rodrigues_besselK_paper`.
-/

public section
noncomputable section

namespace Papers.arxiv_2309_11864

open Filter Finset MeasureTheory Polynomial Set
open scoped Matrix Topology

/-! ### Section 1: Vandermonde Stepline Normality (`-1 < α`, `-1 < α + ν`) -/

private lemma gamma_add_nat_eq_prod {x : ℝ} (hx : 0 < x) (k : ℕ) :
    Real.Gamma (x + k) = (∏ t ∈ Finset.range k, (x + t)) * Real.Gamma x := by
  induction k with | zero => simp | succ k ih => rw [Nat.cast_add, Nat.cast_one, ← add_assoc,
    Real.Gamma_add_one (by linarith [Nat.cast_nonneg (α := ℝ) k]), ih, Finset.prod_range_succ]; ring

private def vandermondeMomentPoly (α ν : ℝ) (r : ℕ) : ℝ[X] :=
  (∏ t ∈ Finset.range ((r + 1) / 2), (X + C (α + ν + 1 + t))) *
    (∏ t ∈ Finset.range (r / 2), (X + C (α + 1 + t)))

private lemma monic_natDegree_vandermondeMomentPoly (α ν : ℝ) (r : ℕ) :
    (vandermondeMomentPoly α ν r).Monic ∧ (vandermondeMomentPoly α ν r).natDegree = r := by
  have hm (k : ℕ) (f : ℕ → ℝ) : (∏ t ∈ Finset.range k, (X + C (f t))).Monic :=
    Finset.prod_induction _ (fun p : ℝ[X] ↦ p.Monic) (fun _ _ a b ↦ a.mul b) monic_one
      fun _ _ ↦ monic_X_add_C _
  have hd (k : ℕ) (f : ℕ → ℝ) : (∏ t ∈ Finset.range k, (X + C (f t))).natDegree = k := by
    induction k with | zero => simp | succ k ih => rw [Finset.prod_range_succ, natDegree_mul
      (hm k f).ne_zero (monic_X_add_C (f k)).ne_zero, ih, natDegree_X_add_C]
  refine ⟨(hm _ _).mul (hm _ _), ?_⟩
  rw [vandermondeMomentPoly, natDegree_mul (hm _ _).ne_zero (hm _ _).ne_zero, hd, hd]; omega

private def steplineInterleaveEquiv (N : ℕ) :
    Fin N ≃ (j : Fin 2) × Fin (steplineIndex 2 N j) where
  toFun r := ⟨⟨r % 2, Nat.mod_lt r two_pos⟩, ⟨r / 2, by
    have hr := r.isLt; simp only [steplineIndex_def]
    rcases Nat.lt_or_ge ((r : ℕ) % 2) (N % 2) with h | h <;>
      [rw [ite_eq_left h]; rw [ite_eq_right (not_lt.mpr h)]] <;> omega⟩⟩
  invFun jm := ⟨2 * jm.2 + jm.1, by
    have h1 := jm.1.isLt; have h2 := jm.2.isLt; simp only [steplineIndex_def] at h2
    by_cases h : (jm.1 : ℕ) < N % 2 <;>
      [rw [ite_eq_left h] at h2; rw [ite_eq_right h] at h2] <;> omega⟩
  left_inv r := Fin.ext (by dsimp; omega)
  right_inv jm := by
    rcases jm with ⟨⟨j, hj⟩, ⟨m, hm⟩⟩
    exact Sigma.ext (Fin.ext (by dsimp; omega)) ((Fin.heq_ext_iff
      (by simp [steplineIndex_def, show (2 * m + j) % 2 = j by omega])).mpr (by dsimp; omega))

private lemma besselKPair_moment_eq_vandermondeMomentPoly {α ν : ℝ} (hα : -1 < α)
    (hαν : -1 < α + ν) (r j : ℕ) :
    ∫ x : ℝ, x ^ (r / 2 + j) ∂(besselKPair α ν ⟨r % 2, Nat.mod_lt r two_pos⟩) =
      (vandermondeMomentPoly α ν r).eval (j : ℝ) *
        (Real.Gamma ((j : ℝ) + α + ν + 1) * Real.Gamma ((j : ℝ) + α + 1)) := by
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hν' : -1 < α + (ν + ((r % 2 : ℕ) : ℝ)) := by linarith [Nat.cast_nonneg (α := ℝ) (r % 2)]
  rw [besselKPair_apply, Fin.val_mk, integral_pow_besselKMeasure hα hν',
    show ((r / 2 + j : ℕ) : ℝ) + α + (ν + ((r % 2 : ℕ) : ℝ)) + 1 = ((j : ℝ) + α + ν + 1) +
      ((r + 1) / 2 : ℕ) by rw [show (r + 1) / 2 = r / 2 + r % 2 by omega]; push_cast; ring,
    show ((r / 2 + j : ℕ) : ℝ) + α + 1 = ((j : ℝ) + α + 1) + (r / 2 : ℕ) by push_cast; ring,
    gamma_add_nat_eq_prod (by linarith), gamma_add_nat_eq_prod (by linarith)]
  simp only [vandermondeMomentPoly, eval_mul, eval_prod, eval_add, eval_X, eval_C]
  rw [Finset.prod_congr rfl (fun (t : ℕ) _ ↦ show (j : ℝ) + α + ν + 1 + t = (j : ℝ) +
      (α + ν + 1 + t) by ring), Finset.prod_congr rfl (fun (t : ℕ) _ ↦ show (j : ℝ) + α + 1 + t
      = (j : ℝ) + (α + 1 + t) by ring)]; ring

/-- **Stepline normality for `(K_ν, K_{ν+1})`**: for `-1 < α` and `-1 < α + ν`, every stepline
multi-index `steplineIndex 2 N` is normal for `besselKPair α ν`. -/
theorem isNormalMultiIndex_besselKPair_stepline {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν)
    (N : ℕ) : IsNormalMultiIndex (besselKPair α ν) (steplineIndex 2 N) := by
  refine isNormalMultiIndex_iff.mpr ⟨hasFiniteMoments_besselKPair hα hαν, ?_⟩
  have hN : multiIndexNorm (steplineIndex 2 N) = N := multiIndexNorm_steplineIndex (by omega) N
  let A := Matrix.reindex (finCongr hN) (finCongr hN)
    (mopMomentMatrix (besselKPair α ν) (steplineIndex 2 N))
  let π : Equiv.Perm (Fin N) := (steplineInterleaveEquiv N).trans
    ((multiIndexEquiv (steplineIndex 2 N)).trans (finCongr hN))
  let d : Fin N → ℝ := fun j ↦ Real.Gamma ((j : ℝ) + α + ν + 1) * Real.Gamma ((j : ℝ) + α + 1)
  let V : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun j r ↦ (vandermondeMomentPoly α ν r).eval (j : ℝ)
  have hM_eq : A.submatrix π id = Vᵀ * Matrix.diagonal d := by
    ext r j; simp only [A, Matrix.submatrix_apply, Matrix.reindex_apply, id_eq, Matrix.mul_diagonal,
      Matrix.transpose_apply, V]
    rw [show (finCongr hN).symm (π r) = multiIndexEquiv (steplineIndex 2 N)
      (steplineInterleaveEquiv N r) by simp [π], mopMomentMatrix_def]
    simpa [d, steplineInterleaveEquiv] using besselKPair_moment_eq_vandermondeMomentPoly hα hαν
      (r : ℕ) (j : ℕ)
  have hd_ne : (Matrix.diagonal d).det ≠ 0 := by
    rw [Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ mul_ne_zero
      (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) j])).ne'
      (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) j])).ne'
  rw [← Matrix.det_reindex_self (finCongr hN) (mopMomentMatrix (besselKPair α ν) _)]
  intro hA0; have h0 : (A.submatrix π id).det = 0 := by rw [Matrix.det_permute π A, hA0, mul_zero]
  rw [hM_eq, Matrix.det_mul, Matrix.det_transpose,
    (Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde (fun j : Fin N ↦ (j : ℝ))
      (fun r : Fin N ↦ vandermondeMomentPoly α ν r)
      (fun r ↦ (monic_natDegree_vandermondeMomentPoly α ν r).2)
      (fun r ↦ (monic_natDegree_vandermondeMomentPoly α ν r).1)).symm] at h0
  exact mul_ne_zero (Matrix.det_vandermonde_ne_zero_iff.mpr fun _ _ h ↦
    Fin.ext (Nat.cast_injective h)) hd_ne h0

/-! ### Section 2: Explicit Type II Stepline Polynomial and Property 2 Recurrence -/

/-- Explicit monic Type II stepline multiple orthogonal polynomial for `(K_ν, K_{ν+1})`. -/
def besselKSteplinePoly (α ν : ℝ) (N : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (N + 1), C ((-1 : ℝ) ^ (N - j) * (N.choose j : ℝ) *
    ∏ t ∈ Finset.Ico j N, ((α + 1 + t) * (α + ν + 1 + t))) * X ^ j

/-- Definitional unfolding of `besselKSteplinePoly`. -/
lemma besselKSteplinePoly_def (α ν : ℝ) (N : ℕ) : besselKSteplinePoly α ν N =
    ∑ j ∈ Finset.range (N + 1), C ((-1 : ℝ) ^ (N - j) * (N.choose j : ℝ) *
      ∏ t ∈ Finset.Ico j N, ((α + 1 + t) * (α + ν + 1 + t))) * X ^ j := by rfl

private lemma besselKSteplinePoly_coeff (α ν : ℝ) (n j : ℕ) :
    (besselKSteplinePoly α ν n).coeff j = if j ≤ n then (-1 : ℝ) ^ (n - j) * (n.choose j : ℝ) *
      ∏ t ∈ Finset.Ico j n, ((α + 1 + t) * (α + ν + 1 + t)) else 0 := by
  rw [besselKSteplinePoly, Polynomial.finsetSum_coeff]
  simp only [coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]

private lemma besselKSteplinePoly_tail_lt (α ν : ℝ) (N : ℕ) :
    (besselKSteplinePoly α ν N - X ^ N).degree < (N : WithBot ℕ) := by
  rw [show besselKSteplinePoly α ν N - X ^ N = ∑ j ∈ Finset.range N, C ((-1 : ℝ) ^ (N - j) *
      (N.choose j : ℝ) * ∏ t ∈ Finset.Ico j N, ((α + 1 + t) * (α + ν + 1 + t))) * X ^ j by
    rw [besselKSteplinePoly_def, Finset.sum_range_succ]; simp]
  exact (Polynomial.degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe N)).mpr
    fun j hj ↦ (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.mpr
      (Finset.mem_range.mp hj)))

/-- `besselKSteplinePoly α ν N` is monic. -/
theorem monic_besselKSteplinePoly (α ν : ℝ) (N : ℕ) : (besselKSteplinePoly α ν N).Monic :=
  (show besselKSteplinePoly α ν N = X ^ N + (besselKSteplinePoly α ν N - X ^ N) by ring) ▸
    Polynomial.monic_X_pow_add (besselKSteplinePoly_tail_lt α ν N)

/-- `besselKSteplinePoly α ν N` has `natDegree = N`. -/
theorem natDegree_besselKSteplinePoly (α ν : ℝ) (N : ℕ) :
    (besselKSteplinePoly α ν N).natDegree = N := by
  have hlt := besselKSteplinePoly_tail_lt α ν N
  rw [show besselKSteplinePoly α ν N = X ^ N + (besselKSteplinePoly α ν N - X ^ N) by ring,
    Polynomial.natDegree_add_eq_left_of_degree_lt (by simpa using hlt), natDegree_X_pow]

/-- **Finite-difference vanishing**: `∑ j ≤ N, (-1)^(N - j) C(N, j) Q(j) = 0` for `deg Q < N`. -/
theorem finiteDiff_eval_eq_zero_of_degree_lt :
    ∀ {N : ℕ} {Q : ℝ[X]}, Q.degree < N →
      ∑ j ∈ Finset.range (N + 1), (-1 : ℝ) ^ (N - j) * (N.choose j : ℝ) * Q.eval (j : ℝ) = 0
  | 0, Q, hQ => by
      have hQ0 : Q = 0 := by
        by_contra hne; rw [degree_eq_natDegree hne] at hQ
        exact absurd hQ (not_lt.mpr (by exact_mod_cast Nat.zero_le _))
      simp [hQ0]
  | N + 1, Q, hQ => by
      let ΔQ : ℝ[X] := Q.comp (X + 1) - Q
      have hΔ_deg : ΔQ.degree < N := by
        by_cases hQ0 : Q = 0; · simp [ΔQ, hQ0]
        have hX1 : (X + 1 : ℝ[X]).natDegree = 1 := natDegree_X_add_C 1
        have hlc : (Q.comp (X + 1)).leadingCoeff = Q.leadingCoeff := by
          rw [leadingCoeff_comp (by rw [hX1]; omega), show (X + 1 : ℝ[X]) = X + C 1 by simp,
            (monic_X_add_C (1 : ℝ)).leadingCoeff, one_pow, mul_one]
        have hc0 : Q.comp (X + 1) ≠ 0 := fun h ↦ by rw [h, leadingCoeff_zero] at hlc
                                                    exact leadingCoeff_ne_zero.mpr hQ0 hlc.symm
        have hdeq : (Q.comp (X + 1)).degree = Q.degree := by
          rw [degree_eq_natDegree hc0, degree_eq_natDegree hQ0, natDegree_comp, hX1, mul_one]
        exact (degree_sub_lt_left hdeq hc0 hlc).trans_le (hdeq ▸ Order.le_of_lt_succ hQ)
      rw [Finset.sum_congr rfl (fun j _ ↦ show (-1 : ℝ) ^ (N + 1 - j) * ((N + 1).choose j : ℝ) *
            Q.eval (j : ℝ) = (if 0 < j then (-1 : ℝ) ^ (N + 1 - j) * (N.choose (j - 1) : ℝ) *
            Q.eval (j : ℝ) else 0) + (-1 : ℝ) ^ (N + 1 - j) * (N.choose j : ℝ) * Q.eval (j : ℝ) by
          cases j with | zero => simp | succ j => simp [Nat.choose_succ_succ]; ring),
        Finset.sum_add_distrib, show (∑ j ∈ Finset.range (N + 2), if 0 < j then (-1 : ℝ) ^
            (N + 1 - j) * (N.choose (j - 1) : ℝ) * Q.eval (j : ℝ) else 0) =
          ∑ j ∈ Finset.range (N + 1), (-1 : ℝ) ^ (N - j) * (N.choose j : ℝ) *
            Q.eval ((j : ℝ) + 1) by rw [Finset.sum_range_succ']; simp [Nat.cast_add],
        show (∑ j ∈ Finset.range (N + 2), (-1 : ℝ) ^ (N + 1 - j) * (N.choose j : ℝ) *
            Q.eval (j : ℝ)) = -∑ j ∈ Finset.range (N + 1), (-1 : ℝ) ^ (N - j) * (N.choose j : ℝ) *
            Q.eval (j : ℝ) by
          rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self N), Nat.cast_zero,
            mul_zero, zero_mul, add_zero, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun j hj ↦ by rw [show N + 1 - j = (N - j) + 1 by
            have := Finset.mem_range.mp hj; omega, pow_succ]; ring,
        ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans (finiteDiff_eval_eq_zero_of_degree_lt hΔ_deg)
      simp only [ΔQ, eval_sub, eval_comp, eval_add, eval_X, eval_one]; ring

private lemma prod_Ico_mul_gamma_add_nat {x : ℝ} (hx : 0 < x) {j N : ℕ} (hjN : j ≤ N) :
    (∏ t ∈ Finset.Ico j N, (x + t)) * Real.Gamma (x + j) = Real.Gamma (x + N) := by
  rw [gamma_add_nat_eq_prod hx j, gamma_add_nat_eq_prod hx N, ← mul_assoc, mul_comm
    (∏ t ∈ Finset.Ico j N, (x + t)), ← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range,
    Finset.prod_Ico_consecutive (fun t ↦ x + (t : ℝ)) (Nat.zero_le j) hjN]

/-- `besselKSteplinePoly α ν N` is Type II orthogonal for `(besselKPair α ν, steplineIndex 2 N)`
whenever `-1 < α` and `-1 < α + ν`. -/
theorem isTypeIIMOP_besselKSteplinePoly {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν) (N : ℕ) :
    IsTypeIIMOP (besselKPair α ν) (steplineIndex 2 N) (besselKSteplinePoly α ν N) := by
  rw [isTypeIIMOP_iff_of_hasFiniteMoments (hasFiniteMoments_besselKPair hα hαν)]
  refine ⟨Polynomial.mem_degreeLE.mpr ?_, fun i k hk ↦ ?_⟩
  · rw [Polynomial.degree_eq_natDegree (monic_besselKSteplinePoly α ν N).ne_zero,
      natDegree_besselKSteplinePoly, multiIndexNorm_steplineIndex (by omega)]
  · let c (j : ℕ) : ℝ := (-1 : ℝ) ^ (N - j) * (N.choose j : ℝ) *
      ∏ t ∈ Finset.Ico j N, ((α + 1 + t) * (α + ν + 1 + t))
    rw [show (fun x : ℝ ↦ (besselKSteplinePoly α ν N).eval x * x ^ k) = fun x : ℝ ↦
        ∑ j ∈ Finset.range (N + 1), (C (c j) * X ^ j).eval x * x ^ k by
      ext x; rw [besselKSteplinePoly_def, eval_finsetSum, Finset.sum_mul]]
    rw [integral_finsetSum _ fun j _ ↦ by
      simpa only [eval_X_pow] using integrable_mul_eval_of_hasFiniteMoments
        (hasFiniteMoments_besselKPair hα hαν i) (C (c j) * X ^ j) (X ^ k)]
    have hQ_deg : (vandermondeMomentPoly α ν (2 * k + (i : ℕ))).degree < N := by
      rw [degree_eq_natDegree (monic_natDegree_vandermondeMomentPoly α ν _).1.ne_zero,
        (monic_natDegree_vandermondeMomentPoly α ν _).2, Nat.cast_lt]
      fin_cases i <;> simp [steplineIndex_def] at hk ⊢ <;> split_ifs at hk <;> omega
    have hterm : ∀ j ∈ Finset.range (N + 1), (∫ x : ℝ, (C (c j) * X ^ j).eval x * x ^ k ∂
        (besselKPair α ν i)) = (Real.Gamma ((N : ℝ) + α + ν + 1) * Real.Gamma ((N : ℝ) + α + 1))
        * ((-1 : ℝ) ^ (N - j) * (N.choose j : ℝ) *
          (vandermondeMomentPoly α ν (2 * k + (i : ℕ))).eval (j : ℝ)) := by
      intro j hj; have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hμ' : -1 < α + (ν + (i : ℕ)) := by linarith [Nat.cast_nonneg (α := ℝ) (i : ℕ)]
      simp only [eval_mul, eval_C, eval_pow, eval_X, mul_assoc, integral_const_mul,
        besselKPair_apply, show ∫ x : ℝ, x ^ j * x ^ k ∂(besselKMeasure α (ν + (i : ℕ))) =
          ∫ x : ℝ, x ^ (j + k) ∂(besselKMeasure α (ν + (i : ℕ))) by congr 1; ext x; rw [pow_add],
        integral_pow_besselKMeasure hα hμ']
      have hG (d : ℕ) (a : ℝ) (ha : 0 < a) : Real.Gamma (((j + k + d : ℕ) : ℝ) + a) =
          (∏ t ∈ Finset.range (k + d), ((j : ℝ) + a + t)) * Real.Gamma (a + (j : ℝ)) := by
        rw [show (((j + k + d : ℕ) : ℝ) + a) = ((j : ℝ) + a) + ((k + d : ℕ) : ℝ) by push_cast; ring,
          gamma_add_nat_eq_prod (by linarith [Nat.cast_nonneg (α := ℝ) j]), add_comm a (j : ℝ)]
      rw [show (((j + k : ℕ) : ℝ) + α + (ν + (i : ℕ)) + 1) = (((j + k + (i : ℕ) : ℕ) : ℝ) +
            (α + ν + 1)) by push_cast; ring, hG (i : ℕ) (α + ν + 1) (by linarith),
          show (((j + k : ℕ) : ℝ) + α + 1) = (((j + k + 0 : ℕ) : ℝ) + (α + 1)) by push_cast; ring,
          hG 0 (α + 1) (by linarith), Nat.add_zero,
          show (vandermondeMomentPoly α ν (2 * k + (i : ℕ))).eval (j : ℝ) =
            (∏ t ∈ Finset.range (k + (i : ℕ)), ((j : ℝ) + (α + ν + 1) + t)) *
              (∏ t ∈ Finset.range k, ((j : ℝ) + (α + 1) + t)) by
            simp only [vandermondeMomentPoly, eval_mul, eval_prod, eval_add, eval_X, eval_C,
              show (2 * k + (i : ℕ) + 1) / 2 = k + (i : ℕ) by omega,
              show (2 * k + (i : ℕ)) / 2 = k by omega]
            congr 1 <;> refine Finset.prod_congr rfl fun t _ ↦ by ring]
      dsimp only [c]; rw [Finset.prod_mul_distrib]
      have hI1 := prod_Ico_mul_gamma_add_nat (by linarith : 0 < α + ν + 1) hjN
      have hI2 := prod_Ico_mul_gamma_add_nat (by linarith : 0 < α + 1) hjN
      rw [show α + ν + 1 + N = N + α + ν + 1 by ring] at hI1; rw [show α + 1 + N =
        N + α + 1 by ring] at hI2
      calc _ = (-1 : ℝ) ^ (N - j) * (N.choose j : ℝ) * (((∏ t ∈ Finset.Ico j N, (α + ν + 1 + t))
                * Real.Gamma (α + ν + 1 + (j : ℝ))) * ((∏ t ∈ Finset.Ico j N, (α + 1 + t)) *
                Real.Gamma (α + 1 + (j : ℝ)))) * ((∏ t ∈ Finset.range (k + (i : ℕ)),
                ((j : ℝ) + (α + ν + 1) + t)) * (∏ t ∈ Finset.range k, ((j : ℝ) + (α + 1) + t))) :=
              by ring
        _ = _ := by rw [hI1, hI2]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, finiteDiff_eval_eq_zero_of_degree_lt hQ_deg,
      mul_zero]

/-- `typeIIMOP (besselKPair α ν) (steplineIndex 2 N) = besselKSteplinePoly α ν N`. -/
theorem typeIIMOP_besselKPair_stepline {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν) (N : ℕ) :
    typeIIMOP (besselKPair α ν) (steplineIndex 2 N) = besselKSteplinePoly α ν N :=
  (eq_typeIIMOP_of_isTypeIIMOP (isNormalMultiIndex_besselKPair_stepline hα hαν N)
    (monic_besselKSteplinePoly α ν N) (isTypeIIMOP_besselKSteplinePoly hα hαν N)).symm

/-- Property 2 diagonal coefficient `b_n = (n + α + 1)(3n + α + 2ν) - (α + 1)(ν - 1)`. -/
def besselKRecB (α ν : ℝ) (n : ℕ) : ℝ := (n + α + 1) * (3 * n + α + 2 * ν) - (α + 1) * (ν - 1)
/-- Definitional unfolding of `besselKRecB`. -/
lemma besselKRecB_def (α ν : ℝ) (n : ℕ) :
    besselKRecB α ν n = (n + α + 1) * (3 * n + α + 2 * ν) - (α + 1) * (ν - 1) := by rfl
/-- Property 2 first subdiagonal coefficient `c_n = n(n + α)(n + α + ν)(3n + 2α + ν)`. -/
def besselKRecC (α ν : ℝ) (n : ℕ) : ℝ := n * (n + α) * (n + α + ν) * (3 * n + 2 * α + ν)
/-- Definitional unfolding of `besselKRecC`. -/
lemma besselKRecC_def (α ν : ℝ) (n : ℕ) :
    besselKRecC α ν n = n * (n + α) * (n + α + ν) * (3 * n + 2 * α + ν) := by rfl
/-- Property 2 second subdiagonal coefficient
`d_n = n(n - 1)(n + α)(n + α - 1)(n + α + ν)(n + α + ν - 1)`. -/
def besselKRecD (α ν : ℝ) (n : ℕ) : ℝ := n * ((n : ℝ) - 1) * (n + α) * (n + α - 1) *
  (n + α + ν) * (n + α + ν - 1)
/-- Definitional unfolding of `besselKRecD`. -/
lemma besselKRecD_def (α ν : ℝ) (n : ℕ) : besselKRecD α ν n =
    n * ((n : ℝ) - 1) * (n + α) * (n + α - 1) * (n + α + ν) * (n + α + ν - 1) := by rfl

private lemma choose_sub_one_mul_eq {n j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) :
    ((n : ℝ) + 1 - j) * (n.choose (j - 1) : ℝ) = (j : ℝ) * (n.choose j : ℝ) := by
  have hn : 1 ≤ n := hj.trans hjn; have h1 := Nat.choose_mul_succ_eq (n - 1) (j - 1)
  have h2 := Nat.add_one_mul_choose_eq (n - 1) (j - 1)
  rw [show n - 1 + 1 = n by omega, show n - (j - 1) = n + 1 - j by omega] at h1
  rw [show n - 1 + 1 = n by omega, show j - 1 + 1 = j by omega] at h2
  rw [← Nat.cast_one, ← Nat.cast_add, ← Nat.cast_sub (by omega : j ≤ n + 1)]
  exact_mod_cast (by nlinarith : (n + 1 - j) * n.choose (j - 1) = j * n.choose j)

private lemma choose_pred_mul_eq {n j : ℕ} (hn : 1 ≤ n) (hjn : j ≤ n) :
    (n : ℝ) * ((n - 1).choose j : ℝ) = ((n : ℝ) - j) * (n.choose j : ℝ) := by
  have h := Nat.choose_mul_succ_eq (n - 1) j; rw [show n - 1 + 1 = n by omega] at h
  have hc : ((n - 1).choose j : ℝ) * n = (n.choose j : ℝ) * ((n - j : ℕ) : ℝ) := by exact_mod_cast h
  rw [Nat.cast_sub hjn] at hc; linarith

private lemma choose_pred_two_mul_eq (n j : ℕ) (hjn : j ≤ n) :
    (n : ℝ) * ((n : ℝ) - 1) * ((n - 2).choose j : ℝ) =
      ((n : ℝ) - j) * ((n : ℝ) - 1 - j) * (n.choose j : ℝ) := by
  rcases Nat.lt_or_ge n 2 with hn2 | hn2
  · rw [show (n : ℝ) * ((n : ℝ) - 1) = 0 by interval_cases n <;> norm_num, zero_mul,
      show ((n : ℝ) - j) * ((n : ℝ) - 1 - j) = 0 by
        interval_cases n <;> interval_cases j <;> norm_num at *, zero_mul]
  · rcases Nat.lt_or_ge (n - 1) j with hlt | hle
    · rw [Nat.choose_eq_zero_of_lt (by omega : n - 2 < j), Nat.cast_zero, mul_zero,
        show j = n by omega, sub_self, zero_mul, zero_mul]
    · have h1 := choose_pred_mul_eq (by omega : 1 ≤ n) hjn
      have h2 := choose_pred_mul_eq (n := n - 1) (j := j) (by omega) hle
      rw [show ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 by rw [Nat.cast_sub (by omega), Nat.cast_one],
        show n - 1 - 1 = n - 2 by omega] at h2
      linear_combination (n : ℝ) * h2 + ((n : ℝ) - 1 - j) * h1

private lemma besselKSteplinePoly_coeff_mul_C (α ν : ℝ) {n j : ℕ} (hjn : j ≤ n) :
    besselKRecC α ν n * (besselKSteplinePoly α ν (n - 1)).coeff j =
      (-1 : ℝ) ^ (n + 1 - j) * ((n : ℝ) - j) * (n.choose j : ℝ) * (3 * n + 2 * α + ν) *
        ∏ t ∈ Finset.Ico j n, ((α + 1 + t) * (α + ν + 1 + t)) := by
  let f : ℕ → ℝ := fun t ↦ (α + 1 + t) * (α + ν + 1 + t); rw [besselKSteplinePoly_coeff]
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · obtain rfl : j = 0 := by omega
    simp [besselKRecC_def]
  · split_ifs with hjm
    · have hch := choose_pred_mul_eq hn_pos hjn
      have hIco : ∏ t ∈ Finset.Ico j n, f t = f (n - 1) * ∏ t ∈ Finset.Ico j (n - 1), f t := by
        simpa [Nat.sub_add_cancel hn_pos, mul_comm] using Finset.prod_Ico_succ_top hjm f
      rw [show (-1 : ℝ) ^ (n - 1 - j) = (-1 : ℝ) ^ (n + 1 - j) by
          rw [show n + 1 - j = (n - 1 - j) + 2 by omega, pow_add]; norm_num, besselKRecC_def,
        hIco, show f (n - 1) = (n + α) * (n + α + ν) by
          dsimp [f]; rw [Nat.cast_sub hn_pos, Nat.cast_one]; ring]
      linear_combination ((n : ℝ) + α) * ((n : ℝ) + α + ν) * (3 * n + 2 * α + ν) *
        (-1 : ℝ) ^ (n + 1 - j) * (∏ t ∈ Finset.Ico j (n - 1), f t) * hch
    · obtain rfl : j = n := by omega
      simp

private lemma besselKSteplinePoly_coeff_mul_D (α ν : ℝ) {n j : ℕ} (hjn : j ≤ n) :
    besselKRecD α ν n * (besselKSteplinePoly α ν (n - 2)).coeff j =
      -((-1 : ℝ) ^ (n + 1 - j) * ((n : ℝ) - j) * ((n : ℝ) - 1 - j) * (n.choose j : ℝ) *
        ∏ t ∈ Finset.Ico j n, ((α + 1 + t) * (α + ν + 1 + t))) := by
  let f : ℕ → ℝ := fun t ↦ (α + 1 + t) * (α + ν + 1 + t)
  rw [besselKSteplinePoly_coeff]; have hch := choose_pred_two_mul_eq n j hjn
  rcases Nat.lt_or_ge n 2 with hn2 | hn2
  · have h0 : ((n : ℝ) - j) * ((n : ℝ) - 1 - j) = 0 := by
      interval_cases n <;> interval_cases j <;> norm_num at *
    rw [show besselKRecD α ν n = 0 by interval_cases n <;> simp [besselKRecD_def], zero_mul]
    linear_combination (-1 : ℝ) ^ (n + 1 - j) * (n.choose j : ℝ) * (∏ t ∈ Finset.Ico j n, f t) * h0
  · split_ifs with hjm2
    · have hIco1 : ∏ t ∈ Finset.Ico j n, f t = f (n - 1) * ∏ t ∈ Finset.Ico j (n - 1), f t := by
        simpa [show n - 1 + 1 = n by omega, mul_comm] using
          Finset.prod_Ico_succ_top (by omega : j ≤ n - 1) f
      have hIco2 : ∏ t ∈ Finset.Ico j (n - 1), f t = f (n - 2) * ∏ t ∈ Finset.Ico j (n - 2), f t :=
        by simpa [show n - 2 + 1 = n - 1 by omega, mul_comm] using Finset.prod_Ico_succ_top hjm2 f
      rw [show (-1 : ℝ) ^ (n - 2 - j) = -(-1 : ℝ) ^ (n + 1 - j) by
          rw [show n + 1 - j = (n - 2 - j) + 3 by omega, pow_add]; norm_num, besselKRecD_def,
        hIco1, hIco2, show f (n - 1) = (n + α) * (n + α + ν) by
          dsimp [f]; rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring,
        show f (n - 2) = (n + α - 1) * (n + α + ν - 1) by
          dsimp [f]; rw [Nat.cast_sub hn2, show ((2 : ℕ) : ℝ) = 2 by norm_num]; ring]
      linear_combination -((-1 : ℝ) ^ (n + 1 - j) * (∏ t ∈ Finset.Ico j (n - 2), f t) *
        ((n + α) * (n + α + ν) * ((n + α - 1) * (n + α + ν - 1))) * hch)
    · rw [Nat.choose_eq_zero_of_lt (by omega : n - 2 < j), Nat.cast_zero, mul_zero] at hch
      rcases (by omega : j = n ∨ j = n - 1) with rfl | rfl <;>
        [simp; simp [Nat.cast_sub (by omega : 1 ≤ n)]]

private lemma besselKSteplinePoly_recurrence_coeff_le (α ν : ℝ) {n j : ℕ} (hjn : j ≤ n) :
    (X * besselKSteplinePoly α ν n).coeff j =
      (besselKSteplinePoly α ν (n + 1) + C (besselKRecB α ν n) * besselKSteplinePoly α ν n +
        C (besselKRecC α ν n) * besselKSteplinePoly α ν (n - 1) +
        C (besselKRecD α ν n) * besselKSteplinePoly α ν (n - 2)).coeff j := by
  let f : ℕ → ℝ := fun t ↦ (α + 1 + t) * (α + ν + 1 + t); simp only [coeff_add, coeff_C_mul]
  rw [besselKSteplinePoly_coeff_mul_C α ν hjn, besselKSteplinePoly_coeff_mul_D α ν hjn,
    besselKSteplinePoly_coeff, besselKSteplinePoly_coeff, ite_eq_left (by omega : j ≤ n + 1),
    ite_eq_left hjn, show ∏ t ∈ Finset.Ico j (n + 1), ((α + 1 + t) * (α + ν + 1 + t)) =
      f n * ∏ t ∈ Finset.Ico j n, f t by rw [Finset.prod_Ico_succ_top hjn f]; ring,
    show ∏ t ∈ Finset.Ico j n, ((α + 1 + t) * (α + ν + 1 + t)) = ∏ t ∈ Finset.Ico j n, f t from
      rfl, show (-1 : ℝ) ^ (n - j) = -(-1 : ℝ) ^ (n + 1 - j) by
      rw [show n + 1 - j = (n - j) + 1 by omega, pow_succ]; ring]
  have halg : f n - besselKRecB α ν n + ((n : ℝ) - j) * (3 * n + 2 * α + ν) -
      ((n : ℝ) - j) * ((n : ℝ) - 1 - j) + (j : ℝ) * (n + j + 2 * α + ν + 1) = 0 := by
    dsimp [f, besselKRecB]; ring
  cases j with
  | zero => simp only [coeff_X_mul_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
      Nat.cast_zero, sub_zero, zero_mul, add_zero] at halg ⊢
            linear_combination (-1 : ℝ) ^ (n + 1) * (∏ t ∈ Finset.Ico 0 n, f t) * (-halg)
  | succ k =>
      have hlhs : (X * besselKSteplinePoly α ν n).coeff (k + 1) = (-1 : ℝ) ^ (n + 1 - (k + 1)) *
          (n.choose k : ℝ) * (f k * ∏ t ∈ Finset.Ico (k + 1) n, f t) := by
        rw [coeff_X_mul, besselKSteplinePoly_coeff, ite_eq_left (by omega : k ≤ n)]
        change (-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) * (∏ t ∈ Finset.Ico k n, f t) = _
        rw [Finset.prod_eq_prod_Ico_succ_bot hjn f, show n + 1 - (k + 1) = n - k by omega]
      have hch := choose_sub_one_mul_eq (by omega : 1 ≤ k + 1) hjn
      have hdiff_j : (n.choose k : ℝ) * (f n - f k) = ((k + 1 : ℕ) : ℝ) *
          (n.choose (k + 1) : ℝ) * (n + (k + 1 : ℕ) + 2 * α + ν + 1) := by
        rw [show f n - f k = ((n : ℝ) - k) * ((n : ℝ) + (k + 1 : ℕ) + 2 * α + ν + 1) by
            dsimp [f]; push_cast; ring,
          show (n : ℝ) - k = (n : ℝ) + 1 - (k + 1 : ℕ) by push_cast; ring]
        simp only [Nat.add_sub_cancel] at hch
        linear_combination ((n : ℝ) + (k + 1 : ℕ) + 2 * α + ν + 1) * hch
      rw [hlhs, Nat.choose_succ_succ, Nat.cast_add]; linear_combination (-1 : ℝ) ^
        (n + 1 - (k + 1)) * (∏ t ∈ Finset.Ico (k + 1) n, f t) *
          (-(hdiff_j + (n.choose (k + 1) : ℝ) * halg))

/-- **Property 2 (algebraic four-term stepline recurrence)**:
`X * P_n = P_{n+1} + b_n P_n + c_n P_{n-1} + d_n P_{n-2}` for all `n : ℕ`. -/
theorem besselKSteplinePoly_recurrence (α ν : ℝ) (n : ℕ) :
    X * besselKSteplinePoly α ν n = besselKSteplinePoly α ν (n + 1) + C (besselKRecB α ν n) *
        besselKSteplinePoly α ν n + C (besselKRecC α ν n) * besselKSteplinePoly α ν (n - 1) +
        C (besselKRecD α ν n) * besselKSteplinePoly α ν (n - 2) := by
  ext j; rcases lt_trichotomy j (n + 1) with hj_lt | rfl | hj_gt
  · exact besselKSteplinePoly_recurrence_coeff_le α ν (Nat.lt_succ_iff.mp hj_lt)
  · simp only [coeff_X_mul, coeff_add, coeff_C_mul, besselKSteplinePoly_coeff, ite_eq_left le_rfl,
      Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one, Finset.Ico_self,
      Finset.prod_empty, show ¬(n + 1 ≤ n) by omega, ↓reduceIte, show ¬(n + 1 ≤ n - 1) by omega,
      show ¬(n + 1 ≤ n - 2) by omega, mul_zero, add_zero]
  · cases j with | zero => omega | succ k => simp only [coeff_X_mul, coeff_add, coeff_C_mul,
      besselKSteplinePoly_coeff, show ¬(k ≤ n) by omega, ↓reduceIte, show ¬(k + 1 ≤ n + 1) by
      omega, show ¬(k + 1 ≤ n) by omega, show ¬(k + 1 ≤ n - 1) by omega,
      show ¬(k + 1 ≤ n - 2) by omega, mul_zero, add_zero]

private lemma eq_zero_of_stepline_poly_comb {P : ℕ → ℝ[X]} (hPm : ∀ m, (P m).Monic)
    (hPd : ∀ m, (P m).natDegree = m) {n : ℕ} {a b c : ℝ} (hb0 : n = 0 → b = 0)
    (hc0 : n ≤ 1 → c = 0) (h : C a * P n + C b * P (n - 1) + C c * P (n - 2) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hPc (m : ℕ) : (P m).coeff m = 1 := by nth_rw 2 [← hPd m]; exact (hPm m).coeff_natDegree
  have hPgt {m k : ℕ} (hmk : m < k) : (P m).coeff k = 0 :=
    coeff_eq_zero_of_natDegree_lt (by rw [hPd m]; exact hmk)
  have hc (k : ℕ) := congrArg (fun p : ℝ[X] ↦ p.coeff k) h
  simp only [coeff_add, coeff_C_mul, coeff_zero] at hc
  rcases (by omega : n = 0 ∨ n = 1 ∨ 2 ≤ n) with rfl | rfl | hn2
  · have h0 := hc 0; simp only [hb0 rfl, hc0 (by omega), hPc 0, mul_one, add_zero] at h0
    exact ⟨h0, hb0 rfl, hc0 (by omega)⟩
  · have h0 := hc 1; simp only [hc0 (by omega), hPc 1, hPgt (show 1 - 1 < 1 by omega), mul_one,
      mul_zero, add_zero] at h0
    have h1 := hc 0; simp only [h0, hc0 (by omega), hPc 0, zero_mul, mul_one, add_zero, zero_add]
      at h1; exact ⟨h0, h1, hc0 (by omega)⟩
  · have h0 := hc n; simp only [hPc n, mul_one, hPgt (show n - 1 < n by omega),
      hPgt (show n - 2 < n by omega), mul_zero, add_zero] at h0
    have h1 := hc (n - 1); simp only [h0, hPc (n - 1), hPgt (show n - 2 < n - 1 by omega),
      zero_mul, mul_one, mul_zero, zero_add, add_zero] at h1
    have h2 := hc (n - 2); simp only [h0, h1, hPc (n - 2), zero_mul, mul_one, zero_add] at h2
    exact ⟨h0, h1, h2⟩

private lemma steplineRecCoeff_besselKPair_eq {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν)
    (n : ℕ) : steplineRecCoeff (besselKPair α ν) n 0 = besselKRecB α ν n ∧
      steplineRecCoeff (besselKPair α ν) n 1 = besselKRecC α ν n ∧
      steplineRecCoeff (besselKPair α ν) n 2 = besselKRecD α ν n := by
  let μ := besselKPair α ν; let P : ℕ → ℝ[X] := fun m ↦ typeIIMOP μ (steplineIndex 2 m)
  have hP_eq (m : ℕ) : P m = besselKSteplinePoly α ν m := typeIIMOP_besselKPair_stepline hα hαν m
  have h1 := stepline_recurrence_typeII (r := 2) (by omega) n fun m _ ↦
    isNormalMultiIndex_besselKPair_stepline hα hαν m
  have h2 := besselKSteplinePoly_recurrence α ν n
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.sub_zero] at h1; simp_rw [← hP_eq] at h2
  have hdiff : C (steplineRecCoeff μ n 0 - besselKRecB α ν n) * P n +
      C (steplineRecCoeff μ n 1 - besselKRecC α ν n) * P (n - 1) +
      C (steplineRecCoeff μ n 2 - besselKRecD α ν n) * P (n - 2) = 0 := by
    simp only [map_sub, sub_mul]; linear_combination h2 - h1
  obtain ⟨h0, h1', h2'⟩ := eq_zero_of_stepline_poly_comb (P := P)
    (fun m ↦ by rw [hP_eq]; exact monic_besselKSteplinePoly α ν m)
    (fun m ↦ by rw [hP_eq]; exact natDegree_besselKSteplinePoly α ν m)
    (fun hn0 ↦ by subst hn0; simp [besselKRecC_def, steplineRecCoeff_of_lt])
    (fun hn1 ↦ by rw [steplineRecCoeff_of_lt μ (by omega)]; rcases (by omega : n = 0 ∨ n = 1)
                    with rfl | rfl <;> simp [besselKRecD_def]) hdiff
  exact ⟨sub_eq_zero.mp h0, sub_eq_zero.mp h1', sub_eq_zero.mp h2'⟩

/-- Exact Property 2 diagonal stepline recurrence coefficient `c_{n,0} = b_n`. -/
theorem steplineRecCoeff_besselKPair_zero {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν) (n : ℕ) :
    steplineRecCoeff (besselKPair α ν) n 0 = besselKRecB α ν n :=
  (steplineRecCoeff_besselKPair_eq hα hαν n).1
/-- Exact Property 2 subdiagonal stepline recurrence coefficient `c_{n,1} = c_n`. -/
theorem steplineRecCoeff_besselKPair_one {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν) (n : ℕ) :
    steplineRecCoeff (besselKPair α ν) n 1 = besselKRecC α ν n :=
  (steplineRecCoeff_besselKPair_eq hα hαν n).2.1
/-- Exact Property 2 lowest band stepline recurrence coefficient `c_{n,2} = d_n`. -/
theorem steplineRecCoeff_besselKPair_two {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν) (n : ℕ) :
    steplineRecCoeff (besselKPair α ν) n 2 = besselKRecD α ν n :=
  (steplineRecCoeff_besselKPair_eq hα hαν n).2.2

/-- **Property 2 (Type II recurrence)** for `besselKPair α ν`:
`X * P_n = P_{n+1} + b_n P_n + c_n P_{n-1} + d_n P_{n-2}`. -/
theorem typeIIMOP_besselKPair_recurrence {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν) (n : ℕ) :
    X * typeIIMOP (besselKPair α ν) (steplineIndex 2 n) = typeIIMOP (besselKPair α ν)
        (steplineIndex 2 (n + 1)) + C (besselKRecB α ν n) * typeIIMOP (besselKPair α ν)
        (steplineIndex 2 n) + C (besselKRecC α ν n) * typeIIMOP (besselKPair α ν)
        (steplineIndex 2 (n - 1)) + C (besselKRecD α ν n) * typeIIMOP (besselKPair α ν)
        (steplineIndex 2 (n - 2)) := by
  simp only [typeIIMOP_besselKPair_stepline hα hαν]; exact besselKSteplinePoly_recurrence α ν n

/-- **Property 2 (Type I function recurrence)** for `besselKPair α ν` (`1 ≤ n`):
`x * Q_n(x) = Q_{n-1}(x) + b_{n-1} Q_n(x) + c_n Q_{n+1}(x) + d_{n+1} Q_{n+2}(x)`. -/
theorem typeIFunction_besselKPair_recurrence {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν)
    {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    let w : Fin 2 → ℝ → ℝ := ![besselKAlphaWeight α ν, besselKAlphaWeight α (ν + 1)]
    let Q : ℕ → ℝ → ℝ := fun m ↦ typeIFunction w (typeIMOP (besselKPair α ν) (steplineIndex 2 m))
    x * Q n x = Q (n - 1) x + besselKRecB α ν (n - 1) * Q n x + besselKRecC α ν n * Q (n + 1) x
      + besselKRecD α ν (n + 1) * Q (n + 2) x := by
  intro w Q; have hrec := typeIFunction_stepline_recurrence (r := 2) (by omega) w hn
    (fun m _ ↦ isNormalMultiIndex_besselKPair_stepline hα hαν m) x
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.add_zero,
    show n + 1 - 1 = n by omega, show n + 2 - 1 = n + 1 by omega,
    steplineRecCoeff_besselKPair_zero hα hαν, steplineRecCoeff_besselKPair_one hα hαν,
    steplineRecCoeff_besselKPair_two hα hαν, ← add_assoc] at hrec; exact hrec

/-! ### Section 3: Rodrigues Formula (Property 1) and Normalization Witness -/

/-- Recursive polynomial coefficient pair `(A_{m,k}, B_{m,k})` arising in the `k`-th derivative
of `x^m x^α ρ_ν(x)`. -/
def rodriguesKStep (m : ℕ) (α ν : ℝ) : ℕ → ℝ[X] × ℝ[X]
  | 0 => (1, 0)
  | k + 1 => let pq := rodriguesKStep m α ν k
      (X * pq.1.derivative + C (((m - k : ℕ) : ℝ) + α + ν) * pq.1 - X * pq.2,
        -pq.1 + X * pq.2.derivative + C (((m - k : ℕ) : ℝ) + α) * pq.2)
/-- Base value `rodriguesKStep m α ν 0 = (1, 0)`. -/
@[simp, grind =] lemma rodriguesKStep_zero (m : ℕ) (α ν : ℝ) : rodriguesKStep m α ν 0 = (1, 0) :=
  by rfl
/-- Recursive step `rodriguesKStep m α ν (k + 1)`. -/
lemma rodriguesKStep_succ (m : ℕ) (α ν : ℝ) (k : ℕ) :
    rodriguesKStep m α ν (k + 1) = let pq := rodriguesKStep m α ν k
      (X * pq.1.derivative + C (((m - k : ℕ) : ℝ) + α + ν) * pq.1 - X * pq.2,
        -pq.1 + X * pq.2.derivative + C (((m - k : ℕ) : ℝ) + α) * pq.2) := by rfl
/-- Terminal Rodrigues polynomial pair `(A_m, B_m) = rodriguesKStep m α ν m`. -/
def rodriguesKPair (m : ℕ) (α ν : ℝ) : ℝ[X] × ℝ[X] := rodriguesKStep m α ν m
/-- Definitional unfolding of `rodriguesKPair`. -/
lemma rodriguesKPair_def (m : ℕ) (α ν : ℝ) : rodriguesKPair m α ν = rodriguesKStep m α ν m := by rfl

private lemma hasDerivAt_rodrigues_step (α ν : ℝ) (a : ℕ) (p q : ℝ[X]) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ t ^ (a + 1) * (p.eval t * besselKAlphaWeight α ν t +
        q.eval t * besselKAlphaWeight α (ν + 1) t))
      (x ^ a * ((X * p.derivative + C ((a : ℝ) + 1 + α + ν) * p - X * q).eval x *
          besselKAlphaWeight α ν x + (-p + X * q.derivative + C ((a : ℝ) + 1 + α) * q).eval x
          * besselKAlphaWeight α (ν + 1) x)) x := by
  rw [show (fun t : ℝ ↦ t ^ (a + 1) * (p.eval t * besselKAlphaWeight α ν t +
      q.eval t * besselKAlphaWeight α (ν + 1) t)) = fun t : ℝ ↦ (t ^ a * p.eval t) *
      (t * besselKAlphaWeight α ν t) + (t ^ a * q.eval t) *
      (t * besselKAlphaWeight α (ν + 1) t) by ext t; rw [pow_succ]; ring]
  refine (((hasDerivAt_pow a x).mul (p.hasDerivAt x)).mul
      (hasDerivAt_mul_besselKAlphaWeight_fst α ν hx) |>.add
    (((hasDerivAt_pow a x).mul (q.hasDerivAt x)).mul
      (hasDerivAt_mul_besselKAlphaWeight_snd α ν hx))).congr_deriv ?_
  simp only [Pi.mul_apply, eval_add, eval_sub, eval_neg, eval_mul, eval_X, eval_C]
  linear_combination (p.eval x * besselKAlphaWeight α ν x + q.eval x *
    besselKAlphaWeight α (ν + 1) x) * (by
      cases a with | zero => simp | succ b => rw [Nat.add_sub_cancel, pow_succ]; ring :
      (a : ℝ) * x ^ (a - 1) * x = (a : ℝ) * x ^ a)

/-- **Rodrigues derivative identity**: for all `k ≤ m` and `0 < x`,
`(d^k / dx^k) [x^m * w_{α,ν}(x)] = x^{m-k} * (p_k(x) w_{α,ν}(x) + q_k(x) w_{α,ν+1}(x))`. -/
theorem iteratedDeriv_pow_mul_besselKAlphaWeight (m : ℕ) (α ν : ℝ) :
    ∀ {k : ℕ}, k ≤ m → ∀ {x : ℝ}, 0 < x →
      iteratedDeriv k (fun t : ℝ ↦ t ^ m * besselKAlphaWeight α ν t) x =
        x ^ (m - k) * ((rodriguesKStep m α ν k).1.eval x * besselKAlphaWeight α ν x +
          (rodriguesKStep m α ν k).2.eval x * besselKAlphaWeight α (ν + 1) x)
  | 0, _, _, _ => by simp
  | k + 1, hk, x, hx => by
      let pq := rodriguesKStep m α ν k
      have hev : iteratedDeriv k (fun t : ℝ ↦ t ^ m * besselKAlphaWeight α ν t) =ᶠ[𝓝 x]
          fun t : ℝ ↦ t ^ ((m - (k + 1)) + 1) * (pq.1.eval t * besselKAlphaWeight α ν t +
            pq.2.eval t * besselKAlphaWeight α (ν + 1) t) := by
        filter_upwards [eventually_gt_nhds hx] with t ht
        rw [iteratedDeriv_pow_mul_besselKAlphaWeight m α ν (Nat.le_of_succ_le hk) ht,
          show m - k = m - (k + 1) + 1 by omega]
      rw [iteratedDeriv_succ, ((hasDerivAt_rodrigues_step α ν (m - (k + 1)) pq.1 pq.2
          hx).congr_of_eventuallyEq hev).deriv, rodriguesKStep_succ,
        show ((m - (k + 1) : ℕ) : ℝ) + 1 = ((m - k : ℕ) : ℝ) by
          exact_mod_cast (by omega : m - (k + 1) + 1 = m - k)]

private lemma X_mul_derivative_mem_degreeLT {d : ℕ} {p : ℝ[X]}
    (hp : p ∈ Polynomial.degreeLT ℝ d) : X * p.derivative ∈ Polynomial.degreeLT ℝ d := by
  rw [Polynomial.mem_degreeLT] at hp ⊢; by_cases hp' : p.derivative = 0; · simp [hp']
  have hp0 : p ≠ 0 := fun h ↦ hp' (by simp [h])
  have hnat : p.natDegree < d := by rwa [Polynomial.degree_eq_natDegree hp0, Nat.cast_lt] at hp
  have hd : p.derivative.natDegree + 1 ≤ p.natDegree := by
    have := Polynomial.natDegree_derivative_le (p := p); have hpos : 1 ≤ p.natDegree := by
      by_contra! h0; exact hp' (Polynomial.derivative_of_natDegree_zero (by omega))
    omega
  refine (Polynomial.degree_mul_le _ _).trans_lt ?_
  rw [Polynomial.degree_X, Polynomial.degree_eq_natDegree hp']
  exact_mod_cast (by omega : 1 + p.derivative.natDegree < d)

private lemma X_mul_mem_degreeLT_succ {d : ℕ} {p : ℝ[X]}
    (hp : p ∈ Polynomial.degreeLT ℝ d) : X * p ∈ Polynomial.degreeLT ℝ (d + 1) := by
  rw [Polynomial.mem_degreeLT] at hp ⊢; by_cases hp0 : p = 0; · simp [hp0]
  have hnat : p.natDegree < d := by rwa [Polynomial.degree_eq_natDegree hp0, Nat.cast_lt] at hp
  refine (Polynomial.degree_mul_le _ _).trans_lt ?_
  rw [Polynomial.degree_X, Polynomial.degree_eq_natDegree hp0]
  exact_mod_cast (by omega : 1 + p.natDegree < d + 1)

/-- Degree bounds for `rodriguesKStep`:
`p_k ∈ degreeLT ℝ (steplineIndex 2 (k + 1) 0)` and
`q_k ∈ degreeLT ℝ (steplineIndex 2 (k + 1) 1)`. -/
theorem rodriguesKStep_mem_degreeLT (m : ℕ) (α ν : ℝ) (k : ℕ) :
    (rodriguesKStep m α ν k).1 ∈ Polynomial.degreeLT ℝ (steplineIndex 2 (k + 1) 0) ∧
      (rodriguesKStep m α ν k).2 ∈ Polynomial.degreeLT ℝ (steplineIndex 2 (k + 1) 1) := by
  induction k with
  | zero => simp only [rodriguesKStep_zero, steplineIndex_two_odd 0, Matrix.cons_val_zero,
      Matrix.cons_val_one, Polynomial.mem_degreeLT]; exact ⟨by compute_degree!, by simp⟩
  | succ k ih =>
      have hst0 (n : ℕ) : steplineIndex 2 n 0 = (n + 1) / 2 := by
        simp only [steplineIndex_def, Fin.val_zero]; split_ifs <;> omega
      have hst1 (n : ℕ) : steplineIndex 2 n 1 = n / 2 := by
        simp only [steplineIndex_def, Fin.val_one]
        rw [ite_eq_right (not_lt.mpr (Nat.lt_succ_iff.mp (Nat.mod_lt n two_pos))), add_zero]
      have ih10 := Polynomial.degreeLT_mono (n := steplineIndex 2 (k + 2) 0)
        (by rw [hst0, hst0]; omega) ih.1
      have ih21 := Polynomial.degreeLT_mono (n := steplineIndex 2 (k + 2) 1)
        (by rw [hst1, hst1]; omega) ih.2
      have hC {d : ℕ} (c : ℝ) {p : ℝ[X]} (hp : p ∈ Polynomial.degreeLT ℝ d) :
          C c * p ∈ Polynomial.degreeLT ℝ d := by
        rw [← Polynomial.smul_eq_C_mul]; exact Submodule.smul_mem _ c hp
      rw [rodriguesKStep_succ]
      exact ⟨Submodule.sub_mem _ (Submodule.add_mem _ (X_mul_derivative_mem_degreeLT ih10)
          (hC _ ih10)) (Polynomial.degreeLT_mono (n := steplineIndex 2 (k + 2) 0)
            (by rw [hst1, hst0]; omega) (X_mul_mem_degreeLT_succ ih.2)),
        Submodule.add_mem _ (Submodule.add_mem _ (Submodule.neg_mem _ (Polynomial.degreeLT_mono
          (n := steplineIndex 2 (k + 2) 1) (by rw [hst0, hst1]) ih.1))
          (X_mul_derivative_mem_degreeLT ih21)) (hC _ ih21)⟩

private lemma integrableOn_poly_mul_besselKAlphaWeight {α ν : ℝ} (hα : -1 < α)
    (hαν : -1 < α + ν) (R : ℝ[X]) :
    IntegrableOn (fun t : ℝ ↦ R.eval t * besselKAlphaWeight α ν t) (Ioi 0) :=
  (integrable_besselKMeasure_iff_integrableOn_Ioi α ν _).mp
    (integrable_eval_of_hasFiniteMoments (hasFiniteMoments_besselKMeasure hα hαν) R)

private lemma integrableOn_poly_mul_iteratedDeriv_besselK {m : ℕ} {α ν : ℝ} (hα : -1 < α)
    (hν : 0 ≤ ν) {k : ℕ} (hk : k ≤ m) (Q : ℝ[X]) : IntegrableOn (fun t : ℝ ↦ Q.eval t *
      iteratedDeriv k (fun s : ℝ ↦ s ^ m * besselKAlphaWeight α ν s) t) (Ioi 0) := by
  refine ((integrableOn_poly_mul_besselKAlphaWeight hα (ν := ν) (by linarith) (Q * X ^ (m - k) *
    (rodriguesKStep m α ν k).1)).add (integrableOn_poly_mul_besselKAlphaWeight hα (ν := ν + 1)
      (by linarith) (Q * X ^ (m - k) * (rodriguesKStep m α ν k).2))).congr_fun
    (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
  rw [iteratedDeriv_pow_mul_besselKAlphaWeight m α ν hk ht]; dsimp only [Pi.add_apply]
  simp only [eval_mul, eval_pow, eval_X]; ring

private lemma pow_mul_poly_mul_besselK_eq_sum (α ν : ℝ) (r : ℕ) (R : ℝ[X]) :
    (fun t : ℝ ↦ t ^ r * R.eval t * besselKAlphaWeight α ν t) = fun t : ℝ ↦
      ∑ i ∈ Finset.range (R.natDegree + 1), R.coeff i * (t ^ (r + i) *
        besselKAlphaWeight α ν t) := by
  ext t; rw [Polynomial.eval_eq_sum_range, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_add]; ring

private lemma integral_Ioi_poly_mul_iteratedDeriv_eq (m : ℕ) {α ν : ℝ} (hα : -1 < α)
    (hν : 0 ≤ ν) : ∀ {k : ℕ}, k ≤ m → ∀ Q : ℝ[X],
      ∫ t in Ioi (0 : ℝ), Q.eval t *
          iteratedDeriv k (fun s : ℝ ↦ s ^ m * besselKAlphaWeight α ν s) t =
        (-1 : ℝ) ^ k * ∫ t in Ioi (0 : ℝ),
          (Polynomial.derivative^[k] Q).eval t * (t ^ m * besselKAlphaWeight α ν t)
  | 0, _, Q => by simp
  | k + 1, hk, Q => by
      have hk_lt : k < m := hk; let f : ℝ → ℝ := fun s ↦ s ^ m * besselKAlphaWeight α ν s
      let pq := rodriguesKStep m α ν k
      let g : ℝ → ℝ := fun t ↦ t ^ (m - k) * (Q * pq.1).eval t * besselKAlphaWeight α ν t +
        t ^ (m - k) * (Q * pq.2).eval t * besselKAlphaWeight α (ν + 1) t
      have hfg : ∀ {t : ℝ}, 0 < t → Q.eval t * iteratedDeriv k f t = g t := fun {t} ht ↦ by
        rw [iteratedDeriv_pow_mul_besselKAlphaWeight m α ν hk_lt.le ht]; simp [g, eval_mul]; ring
      have hv : ∀ x ∈ Ioi (0 : ℝ),
          HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f x) x := fun x hx ↦ by
        have hev : iteratedDeriv k f =ᶠ[𝓝 x] fun t : ℝ ↦ t ^ ((m - (k + 1)) + 1) *
            (pq.1.eval t * besselKAlphaWeight α ν t +
              pq.2.eval t * besselKAlphaWeight α (ν + 1) t) := by
          filter_upwards [eventually_gt_nhds hx] with t ht
          rw [iteratedDeriv_pow_mul_besselKAlphaWeight m α ν hk_lt.le ht,
            show m - k = m - (k + 1) + 1 by omega]
        rw [iteratedDeriv_pow_mul_besselKAlphaWeight m α ν hk hx, rodriguesKStep_succ]
        simpa only [show ((m - (k + 1) : ℕ) : ℝ) + 1 = ((m - k : ℕ) : ℝ) by
          exact_mod_cast (by omega : m - (k + 1) + 1 = m - k)] using
            (hasDerivAt_rodrigues_step α ν (m - (k + 1)) pq.1 pq.2 hx).congr_of_eventuallyEq hev
      have ht_top (ν' : ℝ) (R : ℝ[X]) : Tendsto (fun t : ℝ ↦
          t ^ (m - k) * R.eval t * besselKAlphaWeight α ν' t) atTop (𝓝 0) := by
        rw [pow_mul_poly_mul_besselK_eq_sum]; simpa using tendsto_finsetSum (Finset.range
          (R.natDegree + 1)) fun i _ ↦ (tendsto_pow_mul_besselKAlphaWeight_atTop α ν'
            (m - k + i)).const_mul (R.coeff i)
      have ht_zero {ν' : ℝ} (hν' : 0 ≤ ν') (R : ℝ[X]) : Tendsto (fun t : ℝ ↦
          t ^ (m - k) * R.eval t * besselKAlphaWeight α ν' t) (𝓝[>] 0) (𝓝 0) := by
        rw [pow_mul_poly_mul_besselK_eq_sum]; simpa using tendsto_finsetSum (Finset.range
          (R.natDegree + 1)) fun i _ ↦ (tendsto_pow_mul_besselKAlphaWeight_nhdsGT_zero
            (by omega) hα hν').const_mul (R.coeff i)
      have h0 : Tendsto (fun t : ℝ ↦ Q.eval t * iteratedDeriv k f t) (𝓝[>] 0) (𝓝 0) :=
        (by simpa [g] using (ht_zero hν (Q * pq.1)).add (ht_zero (by linarith) (Q * pq.2)) :
          Tendsto g (𝓝[>] 0) (𝓝 0)).congr' (by
            filter_upwards [self_mem_nhdsWithin] with t ht; exact (hfg ht).symm)
      have htop : Tendsto (fun t : ℝ ↦ Q.eval t * iteratedDeriv k f t) atTop (𝓝 0) :=
        (by simpa [g] using (ht_top ν (Q * pq.1)).add (ht_top (ν + 1) (Q * pq.2)) :
          Tendsto g atTop (𝓝 0)).congr' (by
            filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht; exact (hfg ht).symm)
      rw [MeasureTheory.integral_Ioi_mul_deriv_eq_deriv_mul (fun x _ ↦ Q.hasDerivAt x) hv
          (integrableOn_poly_mul_iteratedDeriv_besselK hα hν hk Q)
          (integrableOn_poly_mul_iteratedDeriv_besselK hα hν hk_lt.le Q.derivative) h0 htop,
        sub_self, zero_sub, integral_Ioi_poly_mul_iteratedDeriv_eq m hα hν hk_lt.le Q.derivative,
        Function.iterate_succ_apply, pow_succ]; ring

private lemma typeIPairing_rodriguesKPair_eq_integral_Ioi (m : ℕ) {α ν : ℝ} (hα : -1 < α)
    (hν : 0 ≤ ν) (Q : ℝ[X]) :
    typeIPairing (besselKPair α ν) ![(rodriguesKPair m α ν).1, (rodriguesKPair m α ν).2] Q.eval =
      ∫ t in Ioi (0 : ℝ), Q.eval t *
        iteratedDeriv m (fun s : ℝ ↦ s ^ m * besselKAlphaWeight α ν s) t := by
  have hint (ν' : ℝ) (hν' : -1 < α + ν') (r : ℝ[X]) : IntegrableOn (fun t : ℝ ↦
      Q.eval t * r.eval t * besselKAlphaWeight α ν' t) (Ioi 0) :=
    (integrableOn_poly_mul_besselKAlphaWeight hα hν' (Q * r)).congr_fun
      (fun t _ ↦ by simp [eval_mul]) measurableSet_Ioi
  rw [typeIPairing_def, Fin.sum_univ_two]; simp only [Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, besselKPair_apply, Fin.val_zero, Nat.cast_zero, add_zero, Fin.val_one,
    Nat.cast_one, ← integral_eval_mul_besselKAlphaWeight_eq_integral_besselKMeasure]
  rw [← integral_add (hint ν (by linarith) _) (hint (ν + 1) (by linarith) _)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  rw [iteratedDeriv_pow_mul_besselKAlphaWeight m α ν le_rfl ht, Nat.sub_self, pow_zero, one_mul]
  dsimp [rodriguesKPair]; ring

/-- **Rodrigues Type I normalization**: for `-1 < α` and `0 ≤ ν`, the normalized Type I vector at
`steplineIndex 2 (m + 1)` equals
`((-1)^m m! Γ(m + α + ν + 1) Γ(m + α + 1))⁻¹ • ![(rodriguesKPair m α ν).1, ...]`. -/
theorem typeIMOP_besselKPair_eq_smul_rodriguesKPair {α ν : ℝ} (hα : -1 < α) (hν : 0 ≤ ν)
    (m : ℕ) : typeIMOP (besselKPair α ν) (steplineIndex 2 (m + 1)) =
      ((-1 : ℝ) ^ m * (m.factorial : ℝ) * Real.Gamma ((m : ℝ) + α + ν + 1) *
          Real.Gamma ((m : ℝ) + α + 1))⁻¹ •
        ![(rodriguesKPair m α ν).1, (rodriguesKPair m α ν).2] := by
  have hαν : -1 < α + ν := by linarith
  let c : ℝ := (-1 : ℝ) ^ m * (m.factorial : ℝ) * Real.Gamma ((m : ℝ) + α + ν + 1) *
    Real.Gamma ((m : ℝ) + α + 1)
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hc_ne : c ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero m (by norm_num))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))) (Real.Gamma_pos_of_pos (by linarith)).ne')
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  let A : Fin 2 → ℝ[X] := ![(rodriguesKPair m α ν).1, (rodriguesKPair m α ν).2]
  have hpair (B : Fin 2 → ℝ[X]) (r : ℕ) : (∑ j : Fin 2, ∫ x : ℝ, (B j).eval x * x ^ r ∂
      (besselKPair α ν j)) = typeIPairing (besselKPair α ν) B (X ^ r : ℝ[X]).eval := by
    rw [typeIPairing_def]; exact Finset.sum_congr rfl fun j _ ↦ by congr 1; ext x; simp; ring
  have hA_typeI : IsTypeIMOP (besselKPair α ν) (steplineIndex 2 (m + 1)) A := by
    rw [isTypeIMOP_iff_of_hasFiniteMoments (hasFiniteMoments_besselKPair hα hαν)]
    refine ⟨fun j ↦ by fin_cases j <;> simp [A, rodriguesKPair, rodriguesKStep_mem_degreeLT],
      fun k hk ↦ ?_⟩
    rw [multiIndexNorm_steplineIndex (by omega)] at hk
    rw [hpair A k, typeIPairing_rodriguesKPair_eq_integral_Ioi m hα hν (X ^ k),
      integral_Ioi_poly_mul_iteratedDeriv_eq m hα hν le_rfl (X ^ k),
      Polynomial.iterate_derivative_eq_zero_of_degree_lt
        (by simpa using (Nat.cast_lt (α := WithBot ℕ)).mpr (by omega : k < m))]; simp
  refine (eq_typeIMOP_of_isNormalizedTypeIMOP (isNormalMultiIndex_besselKPair_stepline hα hαν
    (m + 1)) ?_).symm
  rw [isNormalizedTypeIMOP_iff_of_hasFiniteMoments (hasFiniteMoments_besselKPair hα hαν)
    (by rw [multiIndexNorm_steplineIndex (by omega)]; omega)]
  refine ⟨hA_typeI.smul c⁻¹, ?_⟩
  rw [multiIndexNorm_steplineIndex (by omega), Nat.add_sub_cancel, hpair, typeIPairing_smul_left,
    typeIPairing_rodriguesKPair_eq_integral_Ioi m hα hν (X ^ m),
    integral_Ioi_poly_mul_iteratedDeriv_eq m hα hν le_rfl (X ^ m),
    Polynomial.iterate_derivative_X_pow_eq_C_mul]
  simp only [Nat.descFactorial_self, Nat.sub_self, pow_zero, eval_C, mul_one]
  rw [show (∫ t in Ioi (0 : ℝ), (m.factorial : ℝ) * (t ^ m * besselKAlphaWeight α ν t)) =
      (m.factorial : ℝ) * ∫ t in Ioi (0 : ℝ), t ^ (m : ℝ) * besselKAlphaWeight α ν t by
    rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      rw [Real.rpow_natCast], integral_rpow_mul_besselKAlphaWeight (by linarith) (by linarith),
    show (-1 : ℝ) ^ m * ((m.factorial : ℝ) * (Real.Gamma ((m : ℝ) + α + ν + 1) *
      Real.Gamma ((m : ℝ) + α + 1))) = c by dsimp [c]; ring, inv_mul_cancel₀ hc_ne]

private lemma typeIFunction_besselKPair_stepline_eq_iteratedDeriv {α ν : ℝ} (hα : -1 < α)
    (hν : 0 ≤ ν) (m : ℕ) {x : ℝ} (hx : 0 < x) :
    typeIFunction ![besselKAlphaWeight α ν, besselKAlphaWeight α (ν + 1)]
        (typeIMOP (besselKPair α ν) (steplineIndex 2 (m + 1))) x = ((-1 : ℝ) ^ m * (m.factorial : ℝ)
        * Real.Gamma ((m : ℝ) + α + ν + 1) * Real.Gamma ((m : ℝ) + α + 1))⁻¹ *
        iteratedDeriv m (fun t : ℝ ↦ t ^ m * besselKAlphaWeight α ν t) x := by
  rw [typeIMOP_besselKPair_eq_smul_rodriguesKPair hα hν m,
    iteratedDeriv_pow_mul_besselKAlphaWeight m α ν le_rfl hx, Nat.sub_self, pow_zero, one_mul,
    typeIFunction_def, Fin.sum_univ_two]
  simp only [Pi.smul_apply, Polynomial.eval_smul, smul_eq_mul, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, rodriguesKPair]; ring

/-- **Property 1 (normalized Rodrigues formula)** for `(n, n)` and `(n, n - 1)` (`1 ≤ n`). -/
theorem typeIFunction_besselKPair_eq_iteratedDeriv {α ν : ℝ} (hα : -1 < α) (hν : 0 ≤ ν)
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    let w : Fin 2 → ℝ → ℝ := ![besselKAlphaWeight α ν, besselKAlphaWeight α (ν + 1)]
    let c (m : ℕ) : ℝ := (-1 : ℝ) ^ m * (m.factorial : ℝ) *
      Real.Gamma ((m : ℝ) + α + ν + 1) * Real.Gamma ((m : ℝ) + α + 1)
    (typeIFunction w (typeIMOP (besselKPair α ν) ![n, n]) x = (c (2 * n - 1))⁻¹ *
      iteratedDeriv (2 * n - 1) (fun t : ℝ ↦ t ^ (2 * n - 1) * besselKAlphaWeight α ν t) x) ∧
    (typeIFunction w (typeIMOP (besselKPair α ν) ![n, n - 1]) x = (c (2 * n - 2))⁻¹ *
      iteratedDeriv (2 * n - 2) (fun t : ℝ ↦ t ^ (2 * n - 2) *
        besselKAlphaWeight α ν t) x) := by
  refine ⟨?_, ?_⟩
  · rw [← show steplineIndex 2 (2 * n - 1 + 1) = ![n, n] by rw [show 2 * n - 1 + 1 = 2 * n by omega,
      steplineIndex_two_even]]; exact typeIFunction_besselKPair_stepline_eq_iteratedDeriv hα hν _ hx
  · rw [← show steplineIndex 2 (2 * n - 2 + 1) = ![n, n - 1] by rw [show 2 * n - 2 + 1 =
      2 * (n - 1) + 1 by omega, steplineIndex_two_odd, show n - 1 + 1 = n by omega]]
    exact typeIFunction_besselKPair_stepline_eq_iteratedDeriv hα hν _ hx

/-- **Counterexample to unnormalized Property 1**: at `α = 1, ν = 0, n = 1, x = 1`, the
unnormalized Rodrigues derivative `(t * w_{1,0}(t))'(1)` equals `-4 * q` (`≠ q`). -/
theorem not_rodrigues_besselK_unnormalized_eq_normalized :
    let w : Fin 2 → ℝ → ℝ := ![besselKAlphaWeight 1 0, besselKAlphaWeight 1 1]
    let q := typeIFunction w (typeIMOP (besselKPair 1 0) ![1, 1]) 1
    iteratedDeriv 1 (fun t : ℝ ↦ t * besselKAlphaWeight 1 0 t) 1 = -4 * q ∧
      iteratedDeriv 1 (fun t : ℝ ↦ t * besselKAlphaWeight 1 0 t) 1 ≠ q := by
  intro w q
  have h1 := (typeIFunction_besselKPair_eq_iteratedDeriv (α := 1) (ν := 0) (n := 1)
    (by norm_num) le_rfl le_rfl zero_lt_one).1
  dsimp only at h1
  norm_num [Real.Gamma_nat_eq_factorial, Nat.factorial] at h1
  have hderiv : iteratedDeriv 1 (fun t : ℝ ↦ t * besselKAlphaWeight 1 0 t) 1 = -4 * q := by
    change iteratedDeriv 1 (fun t : ℝ ↦ t * besselKAlphaWeight 1 0 t) 1 = -4 *
      typeIFunction w (typeIMOP (besselKPair 1 0) ![1, 1]) 1
    rw [iteratedDeriv_one, h1]
    ring
  refine ⟨hderiv, ?_⟩
  rw [hderiv]
  intro h4
  have hlog := Real.besselKLogDeriv_zero_lt_sqrt_sq_add_self_add_inv (x := 2) zero_lt_two
  rw [Real.besselKLogDeriv_eq_add_one 0 zero_lt_two, zero_add, sub_zero] at hlog
  have hr : 2 * Real.besselK 1 2 / Real.besselK 0 2 < 4 :=
    hlog.trans (by rw [Real.sqrt_lt' (by norm_num)]; norm_num)
  rw [div_lt_iff₀ (Real.besselK_pos 0 zero_lt_two)] at hr
  have hrodr := typeIMOP_besselKPair_eq_smul_rodriguesKPair (α := 1) (ν := 0) (by norm_num)
    le_rfl 1
  rw [steplineIndex_two_even 1] at hrodr
  have hq_eval : q = -(Real.besselK 0 2 - 1 / 2 * Real.besselK 1 2) := by
    change typeIFunction w (typeIMOP (besselKPair 1 0) ![1, 1]) 1 = _
    rw [hrodr, show rodriguesKPair 1 1 0 = (C 2, C (-1)) by
      simp only [rodriguesKPair, rodriguesKStep_succ, rodriguesKStep_zero, derivative_one, mul_zero,
        zero_add, sub_zero, mul_one, add_zero, Nat.sub_zero, Nat.cast_one]
      norm_num [show (1 : ℝ) + 1 = 2 by norm_num]]
    simp only [typeIFunction_def, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.smul_apply, Polynomial.eval_smul, smul_eq_mul, eval_C,
      besselKAlphaWeight_of_pos _ _ zero_lt_one, macdonaldWeight_of_pos _ zero_lt_one, w]
    norm_num [Real.Gamma_nat_eq_factorial, Nat.factorial]
    ring
  linarith

private lemma iteratedDeriv_eq_on_Ioi (f g : ℝ → ℝ) (h : ∀ t : ℝ, 0 < t → f t = g t) :
    ∀ (k : ℕ) {x : ℝ}, 0 < x → iteratedDeriv k f x = iteratedDeriv k g x
  | 0, _, hx => h _ hx
  | k + 1, x, hx => by
      rw [iteratedDeriv_succ, iteratedDeriv_succ]
      have hev : iteratedDeriv k f =ᶠ[𝓝 x] iteratedDeriv k g := by
        filter_upwards [eventually_gt_nhds hx] with y hy
        exact iteratedDeriv_eq_on_Ioi f g h k hy
      exact hev.deriv_eq

private lemma mul_typeIFunction_macdonaldWeight_eq {α ν x : ℝ} (hx : 0 < x)
    (A : Fin 2 → ℝ[X]) :
    x ^ α * typeIFunction ![macdonaldWeight ν, macdonaldWeight (ν + 1)] A x =
      typeIFunction ![besselKAlphaWeight α ν, besselKAlphaWeight α (ν + 1)] A x := by
  simp only [typeIFunction_def, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, besselKAlphaWeight_of_pos _ _ hx]
  ring

private lemma iteratedDeriv_rpow_macdonaldWeight_eq (m : ℕ) (α ν : ℝ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv m (fun t : ℝ ↦ t ^ ((m : ℝ) + α) * macdonaldWeight ν t) x =
      iteratedDeriv m (fun t : ℝ ↦ t ^ m * besselKAlphaWeight α ν t) x :=
  iteratedDeriv_eq_on_Ioi _ _
    (fun t ht ↦ by rw [besselKAlphaWeight_of_pos α ν ht, Real.rpow_add ht, Real.rpow_natCast,
      mul_assoc])
    m hx

/-- **Property 1 (repaired, directly in terms of `macdonaldWeight`)**: for `-1 < α`, `0 ≤ ν`,
`1 ≤ n`, and `0 < x`, `x^α q_{n,n}^α(x)` and `x^α q_{n,n-1}^α(x)` equal the normalized iterated
derivatives of `t^{2n-1+α} ρ_ν(t)` and `t^{2n-2+α} ρ_ν(t)`. -/
theorem mul_typeIFunction_macdonaldWeight_eq_iteratedDeriv {α ν : ℝ} (hα : -1 < α) (hν : 0 ≤ ν)
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    let w : Fin 2 → ℝ → ℝ := ![macdonaldWeight ν, macdonaldWeight (ν + 1)]
    let c (m : ℕ) : ℝ := (-1 : ℝ) ^ m * (m.factorial : ℝ) *
      Real.Gamma ((m : ℝ) + α + ν + 1) * Real.Gamma ((m : ℝ) + α + 1)
    (x ^ α * typeIFunction w (typeIMOP (besselKPair α ν) ![n, n]) x =
      (c (2 * n - 1))⁻¹ *
        iteratedDeriv (2 * n - 1)
          (fun t : ℝ ↦ t ^ (((2 * n - 1 : ℕ) : ℝ) + α) * macdonaldWeight ν t) x) ∧
    (x ^ α * typeIFunction w (typeIMOP (besselKPair α ν) ![n, n - 1]) x =
      (c (2 * n - 2))⁻¹ *
        iteratedDeriv (2 * n - 2)
          (fun t : ℝ ↦ t ^ (((2 * n - 2 : ℕ) : ℝ) + α) * macdonaldWeight ν t) x) := by
  have h := typeIFunction_besselKPair_eq_iteratedDeriv hα hν hn hx
  dsimp only at h ⊢
  rw [mul_typeIFunction_macdonaldWeight_eq hx, mul_typeIFunction_macdonaldWeight_eq hx,
    iteratedDeriv_rpow_macdonaldWeight_eq (2 * n - 1) α ν hx,
    iteratedDeriv_rpow_macdonaldWeight_eq (2 * n - 2) α ν hx]
  exact h

/-- **Universal `¬ ∀` refutation of unnormalized Property 1** (`arXiv:2309.11864v1`, lines
215–216): neither printed unnormalized Rodrigues equation holds universally for `-1 < α`,
`0 ≤ ν`, `1 ≤ n`, and `0 < x`. -/
theorem not_forall_rodrigues_besselK_paper :
    (¬ ∀ (α ν : ℝ) (n : ℕ) (x : ℝ), -1 < α → 0 ≤ ν → 1 ≤ n → 0 < x →
      x ^ α * typeIFunction ![macdonaldWeight ν, macdonaldWeight (ν + 1)]
          (typeIMOP (besselKPair α ν) ![n, n]) x =
        iteratedDeriv (2 * n - 1)
          (fun t : ℝ ↦ t ^ (((2 * n - 1 : ℕ) : ℝ) + α) * macdonaldWeight ν t) x) ∧
    (¬ ∀ (α ν : ℝ) (n : ℕ) (x : ℝ), -1 < α → 0 ≤ ν → 1 ≤ n → 0 < x →
      x ^ α * typeIFunction ![macdonaldWeight ν, macdonaldWeight (ν + 1)]
          (typeIMOP (besselKPair α ν) ![n, n - 1]) x =
        iteratedDeriv (2 * n - 2)
          (fun t : ℝ ↦ t ^ (((2 * n - 2 : ℕ) : ℝ) + α) * macdonaldWeight ν t) x) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := h 1 0 1 1 (by norm_num) le_rfl le_rfl zero_lt_one
    rw [mul_typeIFunction_macdonaldWeight_eq zero_lt_one,
      show (2 * 1 - 1 : ℕ) = 1 from rfl,
      iteratedDeriv_rpow_macdonaldWeight_eq 1 1 0 zero_lt_one] at h1
    simp only [pow_one, zero_add] at h1
    exact not_rodrigues_besselK_unnormalized_eq_normalized.2 h1.symm
  · have h1 := h 2 0 1 1 (by norm_num) le_rfl le_rfl zero_lt_one
    have hrep := (mul_typeIFunction_macdonaldWeight_eq_iteratedDeriv (α := 2) (ν := 0) (n := 1)
      (by norm_num) le_rfl le_rfl zero_lt_one).2
    dsimp only at hrep
    rw [h1] at hrep
    norm_num [iteratedDeriv_zero, Real.Gamma_nat_eq_factorial, Nat.factorial] at hrep
    have hpos : 0 < Real.besselK 0 2 := Real.besselK_pos 0 zero_lt_two
    linarith

/-! ### Section 4: Section 6.1 Exact Matrices and Golub–Welsch Instantiation -/

private lemma integral_const_besselKMeasure {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν) (c : ℝ) :
    ∫ _ : ℝ, c ∂(besselKMeasure α ν) = c * Real.Gamma (α + ν + 1) * Real.Gamma (α + 1) := by
  rw [show (fun _ : ℝ ↦ c) = fun x : ℝ ↦ c * x ^ 0 by ext; simp, integral_const_mul,
    integral_pow_besselKMeasure hα hαν 0, Nat.cast_zero, zero_add, mul_assoc]

private lemma eq_typeIMOP_besselKPair_stepline {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν)
    {N : ℕ} (hN : 1 ≤ N) (A : Fin 2 → ℝ[X])
    (hdeg : ∀ j : Fin 2, A j ∈ Polynomial.degreeLT ℝ (steplineIndex 2 N j))
    (horth : ∀ k : ℕ, k + 1 < N →
      ∑ j : Fin 2, ∫ x : ℝ, (A j).eval x * x ^ k ∂(besselKPair α ν j) = 0)
    (htop : ∑ j : Fin 2, ∫ x : ℝ, (A j).eval x * x ^ (N - 1) ∂(besselKPair α ν j) = 1) :
    typeIMOP (besselKPair α ν) (steplineIndex 2 N) = A := by
  refine (eq_typeIMOP_of_isNormalizedTypeIMOP (isNormalMultiIndex_besselKPair_stepline hα hαν N)
    ?_).symm
  rw [isNormalizedTypeIMOP_iff_of_hasFiniteMoments (hasFiniteMoments_besselKPair hα hαν) (by
      rw [multiIndexNorm_steplineIndex (by omega)]; omega), isTypeIMOP_iff_of_hasFiniteMoments
      (hasFiniteMoments_besselKPair hα hαν), multiIndexNorm_steplineIndex (by omega)]
  exact ⟨⟨hdeg, horth⟩, htop⟩

private lemma typeIMOP_besselKPair_one {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν) :
    typeIMOP (besselKPair α ν) (steplineIndex 2 1) =
      ![C (Real.Gamma (α + ν + 1) * Real.Gamma (α + 1))⁻¹, 0] := by
  have hG1 := (Real.Gamma_pos_of_pos (by linarith : 0 < α + ν + 1)).ne'
  have hG2 := (Real.Gamma_pos_of_pos (by linarith : 0 < α + 1)).ne'
  refine eq_typeIMOP_besselKPair_stepline hα hαν le_rfl _ (fun j ↦ ?_) (fun k hk ↦ by omega) ?_
  · fin_cases j <;> [exact Polynomial.mem_degreeLT.mpr (Polynomial.degree_C_le.trans_lt
      (by simp [steplineIndex_two_odd 0])); simp [steplineIndex_two_odd 0]]
  · simp [Fin.sum_univ_two, besselKPair_apply, integral_const_besselKMeasure hα hαν]
    field_simp [hG1, hG2]

private lemma typeIMOP_besselKPair_two {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν) :
    typeIMOP (besselKPair α ν) (steplineIndex 2 2) =
      ![C (-(α + ν + 1) / (Real.Gamma (α + ν + 2) * Real.Gamma (α + 2))),
        C (Real.Gamma (α + ν + 2) * Real.Gamma (α + 2))⁻¹] := by
  have hG1 := (Real.Gamma_pos_of_pos (by linarith : 0 < α + ν + 2)).ne'
  have hG2 := (Real.Gamma_pos_of_pos (by linarith : 0 < α + 2)).ne'
  refine eq_typeIMOP_besselKPair_stepline hα hαν (by omega) _ (fun j ↦ ?_) (fun k hk ↦ ?_) ?_
  · fin_cases j <;> exact Polynomial.mem_degreeLT.mpr (Polynomial.degree_C_le.trans_lt
      (by simp [steplineIndex_two_even 1]))
  · obtain rfl : k = 0 := by omega
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, eval_C,
      pow_zero, mul_one, besselKPair_apply, Fin.val_zero, Nat.cast_zero, add_zero, Fin.val_one,
      Nat.cast_one]
    rw [integral_const_besselKMeasure hα hαν, integral_const_besselKMeasure hα (by linarith), show
      α + (ν + 1) + 1 = α + ν + 2 by ring, show α + ν + 2 = (α + ν + 1) + 1 by ring,
      Real.Gamma_add_one (by linarith)]; field_simp [hG1, hG2]; ring
  · have hi (ν' : ℝ) (hν' : -1 < α + ν') (c : ℝ) : ∫ x : ℝ, c * x ∂(besselKMeasure α ν') =
        c * (Real.Gamma (α + ν' + 2) * Real.Gamma (α + 2)) := by
      rw [integral_const_mul, show (fun x : ℝ ↦ x) = fun x : ℝ ↦ x ^ 1 by ext; simp,
        integral_pow_besselKMeasure hα hν' 1, Nat.cast_one]
      congr 1; congr 1 <;> [congr 1; congr 1] <;> ring
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, eval_C,
      show 2 - 1 = 1 by rfl, pow_one, besselKPair_apply, Fin.val_zero, Nat.cast_zero, add_zero,
      Fin.val_one, Nat.cast_one]
    rw [hi ν hαν _, hi (ν + 1) (by linarith) _, show α + (ν + 1) + 2 = α + ν + 3 by ring, show
      α + ν + 3 = (α + ν + 2) + 1 by ring, Real.Gamma_add_one (by linarith)]
    field_simp [hG1, hG2]; ring

/-- **Section 6.1 base Type I matrix `A`** for `besselKPair α ν` (`-1 < α`, `-1 < α + ν`). -/
theorem steplineTypeIMatrix_besselKPair {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν) :
    steplineTypeIMatrix (besselKPair α ν) = Matrix.of ![![(Real.Gamma (α + ν + 1) *
        Real.Gamma (α + 1))⁻¹, 0], ![-(α + ν + 1) / (Real.Gamma (α + ν + 2) * Real.Gamma (α + 2)),
        (Real.Gamma (α + ν + 2) * Real.Gamma (α + 2))⁻¹]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [steplineTypeIMatrix_apply,
    typeIMOP_besselKPair_one hα hαν, typeIMOP_besselKPair_two hα hαν]

/-- Exact Section 6.1 matrix `A` at `α = 1, ν = 0`: `[[1, 0], [-1/2, 1/4]]`. -/
theorem steplineTypeIMatrix_besselKPair_one_zero :
    steplineTypeIMatrix (besselKPair 1 0) = Matrix.of ![![1, 0], ![-(1 / 2), 1 / 4]] := by
  rw [steplineTypeIMatrix_besselKPair (α := 1) (ν := 0) (by norm_num) (by norm_num)]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [Real.Gamma_nat_eq_factorial, Nat.factorial]

/-- Exact Section 6.1 matrix `D = A⁻¹` at `α = 1, ν = 0`: `[[1, 0], [2, 4]]`. -/
theorem steplineTypeIIMomentMatrix_besselKPair_one_zero :
    steplineTypeIIMomentMatrix (besselKPair 1 0) = Matrix.of ![![1, 0], ![2, 4]] := by
  rw [← inv_steplineTypeIMatrix (fun m _ ↦ isNormalMultiIndex_besselKPair_stepline
      (by norm_num) (by norm_num) m), steplineTypeIMatrix_besselKPair_one_zero]
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  norm_num

/-- **Golub–Welsch theorem specialized to `besselKPair α ν`** (`1 ≤ N`, `-1 < α`, `-1 < α + ν`). -/
theorem golubWelsch_besselKPair {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν) {N : ℕ} (hN : 1 ≤ N) :
    let μ := besselKPair α ν
    (∀ x : ℝ, ((∃ v : Fin N → ℝ, v ≠ 0 ∧ bandedHessenberg 2 (steplineRecCoeff μ) N *ᵥ v = x • v)
        ↔ (typeIIMOP μ (steplineIndex 2 N)).eval x = 0) ∧
      ((∃ u : Fin N → ℝ, u ≠ 0 ∧ u ᵥ* bandedHessenberg 2 (steplineRecCoeff μ) N = x • u) ↔
        (typeIIMOP μ (steplineIndex 2 N)).eval x = 0)) ∧
    (steplineTypeIMatrix μ * steplineTypeIIMomentMatrix μ = 1 ∧
      (steplineTypeIMatrix μ)⁻¹ = steplineTypeIIMomentMatrix μ) ∧
    (∀ {x : ℝ} {u v : Fin N → ℝ}, (typeIIMOP μ (steplineIndex 2 N)).eval x = 0 →
      (typeIIMOP μ (steplineIndex 2 N)).derivative.eval x ≠ 0 → u ≠ 0 →
      u ᵥ* bandedHessenberg 2 (steplineRecCoeff μ) N = x • u → v ⟨0, hN⟩ = 1 →
      bandedHessenberg 2 (steplineRecCoeff μ) N *ᵥ v = x • v → dotProduct u v ≠ 0 ∧
        simultaneousQuadWeight (μ 0) (typeIIMOP μ (steplineIndex 2 N)) x =
          (steplineTypeIIMomentMatrix μ 0 0 * u ⟨0, hN⟩) / dotProduct u v ∧
        (∀ hN2 : 2 ≤ N, simultaneousQuadWeight (μ 1) (typeIIMOP μ (steplineIndex 2 N)) x =
          (steplineTypeIIMomentMatrix μ 1 0 * u ⟨0, hN⟩ +
            steplineTypeIIMomentMatrix μ 1 1 * u ⟨1, hN2⟩) / dotProduct u v) ∧
        (N = 1 → simultaneousQuadWeight (μ 1) (typeIIMOP μ (steplineIndex 2 N)) x =
          (steplineTypeIIMomentMatrix μ 1 0 * u ⟨0, hN⟩) / dotProduct u v)) :=
  golubWelsch_simultaneous_quadrature hN fun m _ ↦ isNormalMultiIndex_besselKPair_stepline hα hαν m

/-- **Section 6.1 concrete `N = 2` Golub–Welsch witness** at `α = 1, ν = 0`. -/
theorem golubWelsch_besselKPair_one_zero_witness (k : Fin 2) :
    let μ : Fin 2 → Measure ℝ := besselKPair 1 0
    let x : ℝ := ![9 - 3 * Real.sqrt 5, 9 + 3 * Real.sqrt 5] k
    let v : Fin 2 → ℝ := ![1, x - 4]
    let u : Fin 2 → ℝ := ![20, x - 4]
    typeIIMOP μ (steplineIndex 2 2) = X ^ 2 - C 18 * X + C 36 ∧
      (typeIIMOP μ (steplineIndex 2 2)).eval x = 0 ∧
      (typeIIMOP μ (steplineIndex 2 2)).derivative.eval x ≠ 0 ∧
      bandedHessenberg 2 (steplineRecCoeff μ) 2 = Matrix.of ![![4, 1], ![20, 14]] ∧
      steplineTypeIMatrix μ = Matrix.of ![![1, 0], ![-(1 / 2), 1 / 4]] ∧
      (steplineTypeIMatrix μ)⁻¹ = Matrix.of ![![1, 0], ![2, 4]] ∧
      bandedHessenberg 2 (steplineRecCoeff μ) 2 *ᵥ v = x • v ∧
      u ᵥ* bandedHessenberg 2 (steplineRecCoeff μ) 2 = x • u ∧
      dotProduct u v = 10 * x ∧ dotProduct u v ≠ 0 ∧
      simultaneousQuadWeight (μ 0) (typeIIMOP μ (steplineIndex 2 2)) x = 2 / x ∧
      simultaneousQuadWeight (μ 1) (typeIIMOP μ (steplineIndex 2 2)) x =
        (2 * x + 12) / (5 * x) := by
  intro μ x v u
  have hP2 : typeIIMOP μ (steplineIndex 2 2) = X ^ 2 - C 18 * X + C 36 := by
    rw [typeIIMOP_besselKPair_stepline (by norm_num) (by norm_num) 2, besselKSteplinePoly_def]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      show Finset.Ico 0 2 = {0, 1} by decide, show Finset.Ico 1 2 = {1} by decide, show Finset.Ico 2
        2 = ∅ by decide, Finset.prod_insert, Finset.mem_singleton, Finset.prod_singleton,
      Finset.prod_empty, Nat.reduceEqDiff, not_false_eq_true]
    norm_num [Nat.choose]
    ring
  have hH2 : bandedHessenberg 2 (steplineRecCoeff μ) 2 = Matrix.of ![![4, 1], ![20, 14]] := by
    dsimp only [μ]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [bandedHessenberg_apply,
      steplineRecCoeff_besselKPair_zero (α := 1) (ν := 0) (by norm_num) (by norm_num),
      steplineRecCoeff_besselKPair_one (α := 1) (ν := 0) (by norm_num) (by norm_num),
      besselKRecB_def, besselKRecC_def] <;> norm_num
  have hx_sq : x ^ 2 = 18 * x - 36 := by
    have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    fin_cases k
    · change (9 - 3 * Real.sqrt 5) ^ 2 = 18 * (9 - 3 * Real.sqrt 5) - 36
      nlinarith
    · change (9 + 3 * Real.sqrt 5) ^ 2 = 18 * (9 + 3 * Real.sqrt 5) - 36
      nlinarith
  have hx_root : (typeIIMOP μ (steplineIndex 2 2)).eval x = 0 := by
    rw [hP2]
    simp
    linarith [hx_sq]
  have hx_deriv : (typeIIMOP μ (steplineIndex 2 2)).derivative.eval x ≠ 0 := by
    rw [hP2, show (X ^ 2 - C 18 * X + C 36 : ℝ[X]).derivative = 2 * X - C 18 by
      simp [derivative_sub, derivative_add]
      ring]
    simp only [eval_sub, eval_mul, eval_ofNat, eval_X, eval_C]
    have hsq5 : Real.sqrt 5 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    fin_cases k
    · change 2 * (9 - 3 * Real.sqrt 5) - 18 ≠ 0
      intro h0
      apply hsq5
      linarith
    · change 2 * (9 + 3 * Real.sqrt 5) - 18 ≠ 0
      intro h0
      apply hsq5
      linarith
  have hv_eig : bandedHessenberg 2 (steplineRecCoeff μ) 2 *ᵥ v = x • v := by
    rw [hH2]
    ext i
    fin_cases i
    · simp [v, Matrix.mulVec, dotProduct]
    · simp [v, Matrix.mulVec, dotProduct]
      linarith [hx_sq]
  have hu_eig : u ᵥ* bandedHessenberg 2 (steplineRecCoeff μ) 2 = x • u := by
    rw [hH2]
    ext i
    fin_cases i
    · simp [u, Matrix.vecMul, dotProduct]
      linarith [hx_sq]
    · simp [u, Matrix.vecMul, dotProduct]
      linarith [hx_sq]
  have hdot : dotProduct u v = 10 * x := by
    simp only [u, v, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    linarith [hx_sq]
  obtain ⟨_, ⟨_, hinv⟩, hweights⟩ := golubWelsch_besselKPair (α := 1) (ν := 0) (by norm_num)
    (by norm_num) (N := 2) (by omega)
  obtain ⟨hdot_ne, hw0, hw1, _⟩ := hweights hx_root hx_deriv (fun h0 ↦ (by norm_num : (20 : ℝ) ≠ 0)
    (by simpa [u] using congrFun h0 0)) hu_eig rfl hv_eig
  have hx_ne : x ≠ 0 := fun hx0 ↦ hdot_ne (by rw [hdot, hx0, mul_zero])
  refine ⟨hP2, hx_root, hx_deriv, hH2, steplineTypeIMatrix_besselKPair_one_zero, hinv.trans
    steplineTypeIIMomentMatrix_besselKPair_one_zero, hv_eig, hu_eig, hdot, hdot_ne, ?_, ?_⟩
  · rw [hw0, steplineTypeIIMomentMatrix_besselKPair_one_zero, hdot]
    change (1 * 20) / (10 * x) = 2 / x
    field_simp [hx_ne]
    norm_num
  · rw [hw1 le_rfl, steplineTypeIIMomentMatrix_besselKPair_one_zero, hdot]
    change (2 * 20 + 4 * (x - 4)) / (10 * x) = (2 * x + 12) / (5 * x)
    field_simp [hx_ne]
    ring

end Papers.arxiv_2309_11864
end
