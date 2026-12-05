module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ryu Sasaki,
"Multivariate Hahn polynomials and difference equations", arXiv:2305.09170 (v3),
https://arxiv.org/abs/2305.09170. Original paper copyright (c) 2023-2025 Ryu Sasaki,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2305_09170.BivariateSpectral

/-!
# Bivariate Shape Invariance and Appendix A Rodrigues Creation Step

This module extends `Papers.arxiv-2305.09170.BivariateSpectral` with the shape-invariance
identity `\mathcal{B}(α, β) \mathcal{B}(α, β)^T =
\mathcal{B}(α + 1, β + 1)^T \mathcal{B}(α + 1, β + 1) + (α + β) \mathrm{Id}` and the
Appendix A Rodrigues creation step for `hahnTypeTwoBivPoly` (`arXiv:2305.09170v3`).

## Main declarations

* `Papers.arxiv_2305_09170.bivExchangeFactorOp_comp_adjoint`: shape invariance
  `\mathcal{B}(α, β)\mathcal{B}(α, β)^T = \mathcal{B}(α+1, β+1)^T\mathcal{B}(α+1, β+1) + (α+β)I`.
* `Papers.arxiv_2305_09170.bivExchangeFactorOp_adjoint_hahnTypeTwoBivPoly_mul_groundState`:
  Appendix A Rodrigues creation step for `hahnTypeTwoBivPoly`.

## Source correspondence

* `main.tex` (`arXiv:2305.09170v3`):
  * `\label{shapeinvB}`, `\label{appendA}`:
    `bivExchangeFactorOp_comp_adjoint`,
    `bivExchangeFactorOp_adjoint_hahnTypeTwoBivPoly_mul_groundState`.
-/

@[expose] public section

namespace Papers.arxiv_2305_09170

open MvPolynomial Finset

/-! ### Shape Invariance and Appendix A Rodrigues Creation Step -/

/-- Shape invariance of `bivExchangeFactorOp` on `EuclideanSpace ℝ (BivSimplex (N + 1))`:
`\mathcal{B}(α, β) \mathcal{B}(α, β)^T =
\mathcal{B}(α + 1, β + 1)^T \mathcal{B}(α + 1, β + 1) + (α + β) \mathrm{Id}`. -/
theorem bivExchangeFactorOp_comp_adjoint {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (N : ℕ) :
    bivExchangeFactorOp α β (N + 1) ∘ₗ LinearMap.adjoint (bivExchangeFactorOp α β (N + 1)) =
      LinearMap.adjoint (bivExchangeFactorOp (α + 1) (β + 1) N) ∘ₗ
        bivExchangeFactorOp (α + 1) (β + 1) N + (α + β) • LinearMap.id := by
  ext f p
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    bivExchangeFactorOp_apply, bivExchangeFactorOp_adjoint_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]
  have hpy : 0 < (bivUpY p).1 1 := Nat.succ_pos (p.1 1)
  have hpx : 0 < (bivUpX p).1 0 := Nat.succ_pos (p.1 0)
  rw [dite_eq_left hpy, dite_eq_left hpx, bivDnY_bivUpY, bivDnX_bivUpX]
  simp only [bivUpY_zero, bivUpY_one, bivUpX_zero, bivUpX_one, Nat.cast_add, Nat.cast_one]
  have hsq_y1 : Real.sqrt (((p.1 1 : ℝ) + 1) * ((p.1 0 : ℝ) + α)) *
      Real.sqrt (((p.1 1 : ℝ) + 1) * ((p.1 0 : ℝ) + α)) =
      ((p.1 1 : ℝ) + 1) * ((p.1 0 : ℝ) + α) := Real.mul_self_sqrt (by positivity)
  have hsq_x1 : Real.sqrt (((p.1 0 : ℝ) + 1) * ((p.1 1 : ℝ) + β)) *
      Real.sqrt (((p.1 0 : ℝ) + 1) * ((p.1 1 : ℝ) + β)) =
      ((p.1 0 : ℝ) + 1) * ((p.1 1 : ℝ) + β) := Real.mul_self_sqrt (by positivity)
  have hdiag1 : (if h1 : 0 < p.1 1 then
      Real.sqrt ((p.1 1 : ℝ) * ((p.1 0 : ℝ) + (α + 1))) *
        (Real.sqrt ((((bivDnY p h1).1 1 : ℝ) + 1) * (((bivDnY p h1).1 0 : ℝ) + (α + 1))) *
          f (bivUpY (bivDnY p h1)))
    else 0) = (p.1 1 : ℝ) * ((p.1 0 : ℝ) + α + 1) * f p := by
    by_cases h1 : 0 < p.1 1
    · rw [dite_eq_left h1]
      have heq1 : bivUpY (bivDnY p h1) = p := bivUpY_bivDnY p h1
      have hc1 : ((p.1 1 - 1 : ℕ) : ℝ) + 1 = (p.1 1 : ℝ) := by
        rw [Nat.cast_sub h1]; push_cast; ring
      have hsq : Real.sqrt ((p.1 1 : ℝ) * ((p.1 0 : ℝ) + (α + 1))) *
          Real.sqrt ((p.1 1 : ℝ) * ((p.1 0 : ℝ) + (α + 1))) =
          (p.1 1 : ℝ) * ((p.1 0 : ℝ) + (α + 1)) := Real.mul_self_sqrt (by positivity)
      rw [heq1, bivDnY_zero, bivDnY_one, hc1, ← mul_assoc, hsq]; ring
    · rw [dite_eq_right h1]; simp [Nat.eq_zero_of_not_pos h1]
  have hdiag0 : (if h0 : 0 < p.1 0 then
      Real.sqrt ((p.1 0 : ℝ) * ((p.1 1 : ℝ) + (β + 1))) *
        (Real.sqrt ((((bivDnX p h0).1 1 : ℝ) + 1) * (((bivDnX p h0).1 0 : ℝ) + (α + 1))) *
          f (bivUpY (bivDnX p h0)))
    else 0) -
    (if h0 : 0 < p.1 0 then
      Real.sqrt ((p.1 0 : ℝ) * ((p.1 1 : ℝ) + (β + 1))) *
        (Real.sqrt ((((bivDnX p h0).1 0 : ℝ) + 1) * (((bivDnX p h0).1 1 : ℝ) + (β + 1))) *
          f (bivUpX (bivDnX p h0)))
    else 0) =
    (if h0 : 0 < p.1 0 then
      Real.sqrt ((p.1 0 : ℝ) * ((p.1 1 : ℝ) + β + 1)) *
        Real.sqrt (((p.1 1 : ℝ) + 1) * ((p.1 0 : ℝ) + α)) *
        f (bivUpY (bivDnX p h0))
    else 0) - (p.1 0 : ℝ) * ((p.1 1 : ℝ) + β + 1) * f p := by
    by_cases h0 : 0 < p.1 0
    · rw [dite_eq_left h0, dite_eq_left h0, dite_eq_left h0]
      have heq0 : bivUpX (bivDnX p h0) = p := bivUpX_bivDnX p h0
      have hc0 : ((p.1 0 - 1 : ℕ) : ℝ) + 1 = (p.1 0 : ℝ) := by
        rw [Nat.cast_sub h0]; push_cast; ring
      have hc0a : ((p.1 0 - 1 : ℕ) : ℝ) + (α + 1) = (p.1 0 : ℝ) + α := by
        rw [Nat.cast_sub h0]; push_cast; ring
      have hsq : Real.sqrt ((p.1 0 : ℝ) * ((p.1 1 : ℝ) + (β + 1))) *
          Real.sqrt ((p.1 0 : ℝ) * ((p.1 1 : ℝ) + (β + 1))) =
          (p.1 0 : ℝ) * ((p.1 1 : ℝ) + (β + 1)) := Real.mul_self_sqrt (by positivity)
      rw [heq0, bivDnX_zero, bivDnX_one, hc0, hc0a, ← mul_assoc _ _ (f p), hsq]; ring_nf
    · rw [dite_eq_right h0, dite_eq_right h0, dite_eq_right h0]
      simp [Nat.eq_zero_of_not_pos h0]
  have hoff1 : (if h1 : 0 < p.1 1 then
      Real.sqrt ((p.1 1 : ℝ) * ((p.1 0 : ℝ) + (α + 1))) *
        (Real.sqrt ((((bivDnY p h1).1 0 : ℝ) + 1) * (((bivDnY p h1).1 1 : ℝ) + (β + 1))) *
          f (bivUpX (bivDnY p h1)))
    else 0) =
    if h1 : 0 < p.1 1 then
      Real.sqrt ((p.1 1 : ℝ) * ((p.1 0 : ℝ) + α + 1)) *
        Real.sqrt (((p.1 0 : ℝ) + 1) * ((p.1 1 : ℝ) + β)) *
        f (bivUpX (bivDnY p h1))
    else 0 := by
    by_cases h1 : 0 < p.1 1
    · rw [dite_eq_left h1, dite_eq_left h1, bivDnY_zero, bivDnY_one]
      have hc1b : ((p.1 1 - 1 : ℕ) : ℝ) + (β + 1) = (p.1 1 : ℝ) + β := by
        rw [Nat.cast_sub h1]; push_cast; ring
      rw [hc1b]; ring_nf
    · rw [dite_eq_right h1, dite_eq_right h1]
  have hLHS_y :
      (if h1 : 0 < (bivUpX p).1 1 then
        Real.sqrt (((p.1 0 : ℝ) + 1) * ((p.1 1 : ℝ) + β)) *
          (Real.sqrt (((bivUpX p).1 1 : ℝ) * (((bivUpX p).1 0 : ℝ) + α)) *
            f (bivDnY (bivUpX p) h1))
      else 0) =
      if h1 : 0 < p.1 1 then
        Real.sqrt ((p.1 1 : ℝ) * ((p.1 0 : ℝ) + α + 1)) *
          Real.sqrt (((p.1 0 : ℝ) + 1) * ((p.1 1 : ℝ) + β)) *
          f (bivUpX (bivDnY p h1))
      else 0 := by
    by_cases h1 : 0 < p.1 1
    · have h1' : 0 < (bivUpX p).1 1 := by simpa using h1
      rw [dite_eq_left h1', dite_eq_left h1]
      have heq_yx : bivDnY (bivUpX p) h1' = bivUpX (bivDnY p h1) := by
        ext i; fin_cases i <;> simp
      rw [heq_yx, bivUpX_zero, bivUpX_one, Nat.cast_add, Nat.cast_one]; ring_nf
    · have h1' : ¬ 0 < (bivUpX p).1 1 := by simpa using h1
      rw [dite_eq_right h1', dite_eq_right h1]
  have hLHS_x :
      (if h0 : 0 < (bivUpY p).1 0 then
        Real.sqrt (((p.1 1 : ℝ) + 1) * ((p.1 0 : ℝ) + α)) *
          (Real.sqrt (((bivUpY p).1 0 : ℝ) * (((bivUpY p).1 1 : ℝ) + β)) *
            f (bivDnX (bivUpY p) h0))
      else 0) =
      if h0 : 0 < p.1 0 then
        Real.sqrt ((p.1 0 : ℝ) * ((p.1 1 : ℝ) + β + 1)) *
          Real.sqrt (((p.1 1 : ℝ) + 1) * ((p.1 0 : ℝ) + α)) *
          f (bivUpY (bivDnX p h0))
      else 0 := by
    by_cases h0 : 0 < p.1 0
    · have h0' : 0 < (bivUpY p).1 0 := by simpa using h0
      rw [dite_eq_left h0', dite_eq_left h0]
      have heq_xy : bivDnX (bivUpY p) h0' = bivUpY (bivDnX p h0) := by
        ext i; fin_cases i <;> simp
      rw [heq_xy, bivUpY_zero, bivUpY_one, Nat.cast_add, Nat.cast_one]; ring_nf
    · have h0' : ¬ 0 < (bivUpY p).1 0 := by simpa using h0
      rw [dite_eq_right h0', dite_eq_right h0]
  calc Real.sqrt (((p.1 1 : ℝ) + 1) * ((p.1 0 : ℝ) + α)) *
          (Real.sqrt (((p.1 1 : ℝ) + 1) * ((p.1 0 : ℝ) + α)) * f p -
            if h0 : 0 < p.1 0 then
              Real.sqrt ((p.1 0 : ℝ) * ((p.1 1 : ℝ) + 1 + β)) *
                f (bivDnX (bivUpY p) (by simpa using h0))
            else 0) -
        Real.sqrt (((p.1 0 : ℝ) + 1) * ((p.1 1 : ℝ) + β)) *
          ((if h1 : 0 < p.1 1 then
              Real.sqrt ((p.1 1 : ℝ) * ((p.1 0 : ℝ) + 1 + α)) *
                f (bivDnY (bivUpX p) (by simpa using h1))
            else 0) -
            Real.sqrt (((p.1 0 : ℝ) + 1) * ((p.1 1 : ℝ) + β)) * f p)
      = Real.sqrt (((p.1 1 : ℝ) + 1) * ((p.1 0 : ℝ) + α)) *
          (Real.sqrt (((p.1 1 : ℝ) + 1) * ((p.1 0 : ℝ) + α)) * f p -
            if h0 : 0 < (bivUpY p).1 0 then
              Real.sqrt (((bivUpY p).1 0 : ℝ) * (((bivUpY p).1 1 : ℝ) + β)) *
                f (bivDnX (bivUpY p) h0)
            else 0) -
        Real.sqrt (((p.1 0 : ℝ) + 1) * ((p.1 1 : ℝ) + β)) *
          ((if h1 : 0 < (bivUpX p).1 1 then
              Real.sqrt (((bivUpX p).1 1 : ℝ) * (((bivUpX p).1 0 : ℝ) + α)) *
                f (bivDnY (bivUpX p) h1)
            else 0) -
            Real.sqrt (((p.1 0 : ℝ) + 1) * ((p.1 1 : ℝ) + β)) * f p) := by
        simp only [bivUpY_zero, bivUpY_one, bivUpX_zero, bivUpX_one, Nat.cast_add, Nat.cast_one]
    _ = (Real.sqrt (((p.1 1 : ℝ) + 1) * ((p.1 0 : ℝ) + α)) *
            Real.sqrt (((p.1 1 : ℝ) + 1) * ((p.1 0 : ℝ) + α)) +
          Real.sqrt (((p.1 0 : ℝ) + 1) * ((p.1 1 : ℝ) + β)) *
            Real.sqrt (((p.1 0 : ℝ) + 1) * ((p.1 1 : ℝ) + β))) * f p -
        (if h0 : 0 < (bivUpY p).1 0 then
          Real.sqrt (((p.1 1 : ℝ) + 1) * ((p.1 0 : ℝ) + α)) *
            (Real.sqrt (((bivUpY p).1 0 : ℝ) * (((bivUpY p).1 1 : ℝ) + β)) *
              f (bivDnX (bivUpY p) h0))
        else 0) -
        (if h1 : 0 < (bivUpX p).1 1 then
          Real.sqrt (((p.1 0 : ℝ) + 1) * ((p.1 1 : ℝ) + β)) *
            (Real.sqrt (((bivUpX p).1 1 : ℝ) * (((bivUpX p).1 0 : ℝ) + α)) *
              f (bivDnY (bivUpX p) h1))
        else 0) := by split_ifs <;> ring
    _ = (((p.1 1 : ℝ) + 1) * ((p.1 0 : ℝ) + α) + ((p.1 0 : ℝ) + 1) * ((p.1 1 : ℝ) + β)) * f p -
        (if h0 : 0 < p.1 0 then
          Real.sqrt ((p.1 0 : ℝ) * ((p.1 1 : ℝ) + β + 1)) *
            Real.sqrt (((p.1 1 : ℝ) + 1) * ((p.1 0 : ℝ) + α)) * f (bivUpY (bivDnX p h0))
        else 0) -
        (if h1 : 0 < p.1 1 then
          Real.sqrt ((p.1 1 : ℝ) * ((p.1 0 : ℝ) + α + 1)) *
            Real.sqrt (((p.1 0 : ℝ) + 1) * ((p.1 1 : ℝ) + β)) * f (bivUpX (bivDnY p h1))
        else 0) := by rw [hsq_y1, hsq_x1, hLHS_x, hLHS_y]
    _ = ((p.1 1 : ℝ) * ((p.1 0 : ℝ) + α + 1) * f p -
          if h1 : 0 < p.1 1 then
            Real.sqrt ((p.1 1 : ℝ) * ((p.1 0 : ℝ) + α + 1)) *
              Real.sqrt (((p.1 0 : ℝ) + 1) * ((p.1 1 : ℝ) + β)) * f (bivUpX (bivDnY p h1))
          else 0) -
        ((if h0 : 0 < p.1 0 then
            Real.sqrt ((p.1 0 : ℝ) * ((p.1 1 : ℝ) + β + 1)) *
              Real.sqrt (((p.1 1 : ℝ) + 1) * ((p.1 0 : ℝ) + α)) * f (bivUpY (bivDnX p h0))
          else 0) - (p.1 0 : ℝ) * ((p.1 1 : ℝ) + β + 1) * f p) + (α + β) * f p := by ring
    _ = _ := by rw [← hdiag1, ← hoff1, ← hdiag0]; split_ifs <;> ring

private lemma bivTrinomialWeight_rodrigues_step {α β b' : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hb : 0 < b') (N : ℕ) (q : BivSimplex (N + 1)) :
    (∀ h1 : 0 < q.1 1,
      (q.1 1 : ℝ) * ((q.1 0 : ℝ) + α) *
        bivTrinomialWeight (α + 1) (β + 1) b' N (bivDnY q h1) =
      (((α + β + b') * (α + β + b' + 1)) /
        (((N : ℝ) + 1) * α * β * (α + β + b' + (N : ℝ) + 1))) *
        ((q.1 1 : ℝ) * ((q.1 0 : ℝ) + α)) ^ 2 * bivTrinomialWeight α β b' (N + 1) q) ∧
    (∀ h0 : 0 < q.1 0,
      (q.1 0 : ℝ) * ((q.1 1 : ℝ) + β) *
        bivTrinomialWeight (α + 1) (β + 1) b' N (bivDnX q h0) =
      (((α + β + b') * (α + β + b' + 1)) /
        (((N : ℝ) + 1) * α * β * (α + β + b' + (N : ℝ) + 1))) *
        ((q.1 0 : ℝ) * ((q.1 1 : ℝ) + β)) ^ 2 * bivTrinomialWeight α β b' (N + 1) q) := by
  have hS : (α + β + b') * (α + β + b' + 1) *
      (ascPochhammer ℝ N).eval (α + 1 + (β + 1) + b') =
      (ascPochhammer ℝ (N + 1)).eval (α + β + b') * (α + β + b' + (N : ℝ) + 1) := by
    have h1 := congrArg (fun p : Polynomial ℝ ↦ p.eval (α + β + b'))
      (ascPochhammer_succ_left ℝ (N + 1))
    have h2 := congrArg (fun p : Polynomial ℝ ↦ p.eval (α + β + b' + 1))
      (ascPochhammer_succ_left ℝ N)
    have h3 := congrArg (fun p : Polynomial ℝ ↦ p.eval (α + β + b'))
      (ascPochhammer_succ_right ℝ (N + 1))
    simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_one, Polynomial.eval_natCast] at h1 h2 h3
    rw [show α + 1 + (β + 1) + b' = α + β + b' + 1 + 1 by ring]
    rw [h2] at h1; push_cast at h3; linarith [h1, h3]
  have hN_fac : ((N + 1).factorial : ℝ) = ((N : ℝ) + 1) * (N.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hN1_ne : ((N : ℝ) + 1) ≠ 0 := by positivity
  have hS_ne : (ascPochhammer ℝ (N + 1)).eval (α + β + b') ≠ 0 :=
    (ascPochhammer_pos _ _ (by linarith)).ne'
  have hS2_ne : (ascPochhammer ℝ N).eval (α + 1 + (β + 1) + b') ≠ 0 :=
    (ascPochhammer_pos _ _ (by linarith)).ne'
  have hSN_ne : α + β + b' + (N : ℝ) + 1 ≠ 0 := by positivity
  constructor
  · intro h1
    have hy_fac : ((q.1 1).factorial : ℝ) = (q.1 1 : ℝ) * ((q.1 1 - 1).factorial : ℝ) := by
      exact_mod_cast (Nat.mul_factorial_pred h1.ne').symm
    have hx_poch : α * (ascPochhammer ℝ (q.1 0)).eval (α + 1) =
        (ascPochhammer ℝ (q.1 0)).eval α * ((q.1 0 : ℝ) + α) := by
      have h := ascPochhammer_eval_succ (q.1 0) α; linarith
    have hy_poch : β * (ascPochhammer ℝ (q.1 1 - 1)).eval (β + 1) =
        (ascPochhammer ℝ (q.1 1)).eval β := by
      have h := congrArg (fun p : Polynomial ℝ ↦ p.eval β)
        (ascPochhammer_succ_left ℝ (q.1 1 - 1))
      simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_add,
        Polynomial.eval_one] at h
      rw [Nat.sub_add_cancel h1] at h; exact h.symm
    have hnum : α * (ascPochhammer ℝ (q.1 0)).eval (α + 1) *
        (β * (ascPochhammer ℝ (q.1 1 - 1)).eval (β + 1)) *
        ((ascPochhammer ℝ (N + 1)).eval (α + β + b') * (α + β + b' + (N : ℝ) + 1)) =
        ((α + β + b') * (α + β + b' + 1) *
          (ascPochhammer ℝ N).eval (α + 1 + (β + 1) + b')) *
          ((ascPochhammer ℝ (q.1 0)).eval α * ((q.1 0 : ℝ) + α)) *
          (ascPochhammer ℝ (q.1 1)).eval β := by
      rw [hx_poch, hy_poch, ← hS]; ring
    have hsub : N - q.1 0 - (q.1 1 - 1) = N + 1 - q.1 0 - q.1 1 := by omega
    simp only [bivTrinomialWeight_def, bivDnY_zero, bivDnY_one, hsub]
    rw [hN_fac, hy_fac]
    set F0 : ℝ := ((q.1 0).factorial : ℝ)
    set F1 : ℝ := ((q.1 1 - 1).factorial : ℝ)
    set Fb : ℝ := ((N + 1 - q.1 0 - q.1 1).factorial : ℝ)
    set P0 := (ascPochhammer ℝ (q.1 0)).eval (α + 1)
    set P1 := (ascPochhammer ℝ (q.1 1 - 1)).eval (β + 1)
    set P0' := (ascPochhammer ℝ (q.1 0)).eval α
    set P1' := (ascPochhammer ℝ (q.1 1)).eval β
    set PS0 := (ascPochhammer ℝ (N + 1)).eval (α + β + b')
    set PS2 := (ascPochhammer ℝ N).eval (α + 1 + (β + 1) + b')
    set Pb := (ascPochhammer ℝ (N + 1 - q.1 0 - q.1 1)).eval b'
    have hF0 : F0 ≠ 0 := by positivity
    have hF1 : F1 ≠ 0 := by positivity
    have hFb : Fb ≠ 0 := by positivity
    have hq1_ne : (q.1 1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h1.ne'
    have hLHS_rew : (q.1 1 : ℝ) * ((q.1 0 : ℝ) + α) *
        (((N.factorial : ℝ) / (F0 * F1 * Fb)) * (P0 * P1 * Pb / PS2)) =
        ((q.1 1 : ℝ) * ((q.1 0 : ℝ) + α) * (N.factorial : ℝ) * Pb / (F0 * F1 * Fb)) *
          ((α * P0) * (β * P1) / (α * β * PS2)) := by
      field_simp [hα.ne', hβ.ne']
    have hRHS_rew : (α + β + b') * (α + β + b' + 1) /
          (((N : ℝ) + 1) * α * β * (α + β + b' + (N : ℝ) + 1)) *
          ((q.1 1 : ℝ) * ((q.1 0 : ℝ) + α)) ^ 2 *
          ((((N : ℝ) + 1) * (N.factorial : ℝ) / (F0 * ((q.1 1 : ℝ) * F1) * Fb)) *
            (P0' * P1' * Pb / PS0)) =
        ((q.1 1 : ℝ) * ((q.1 0 : ℝ) + α) * (N.factorial : ℝ) * Pb / (F0 * F1 * Fb)) *
          (((α + β + b') * (α + β + b' + 1) * (P0' * ((q.1 0 : ℝ) + α)) * P1') /
            (α * β * (PS0 * (α + β + b' + (N : ℝ) + 1)))) := by
      field_simp [hN1_ne, hq1_ne]
    have hcore : (α * P0) * (β * P1) / (α * β * PS2) =
        ((α + β + b') * (α + β + b' + 1) * (P0' * ((q.1 0 : ℝ) + α)) * P1') /
          (α * β * (PS0 * (α + β + b' + (N : ℝ) + 1))) := by
      have hd1 : α * β * PS2 ≠ 0 := mul_ne_zero (mul_ne_zero hα.ne' hβ.ne') hS2_ne
      have hd2 : α * β * (PS0 * (α + β + b' + (N : ℝ) + 1)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hα.ne' hβ.ne') (mul_ne_zero hS_ne hSN_ne)
      rw [div_eq_div_iff hd1 hd2]
      linear_combination (α * β) * hnum
    dsimp only [F0, F1, Fb] at hLHS_rew hRHS_rew
    change (q.1 1 : ℝ) * ((q.1 0 : ℝ) + α) * (((N.factorial : ℝ) /
        (((q.1 0).factorial : ℝ) * ((q.1 1 - 1).factorial : ℝ) *
          ((N + 1 - q.1 0 - q.1 1).factorial : ℝ))) * (P0 * P1 * Pb / PS2)) =
      (α + β + b') * (α + β + b' + 1) / (((N : ℝ) + 1) * α * β * (α + β + b' + (N : ℝ) + 1)) *
        ((q.1 1 : ℝ) * ((q.1 0 : ℝ) + α)) ^ 2 *
        ((((N : ℝ) + 1) * (N.factorial : ℝ) / (((q.1 0).factorial : ℝ) *
            ((q.1 1 : ℝ) * ((q.1 1 - 1).factorial : ℝ)) *
            ((N + 1 - q.1 0 - q.1 1).factorial : ℝ))) * (P0' * P1' * Pb / PS0))
    rw [hLHS_rew, hRHS_rew, hcore]
  · intro h0
    have hx_fac : ((q.1 0).factorial : ℝ) = (q.1 0 : ℝ) * ((q.1 0 - 1).factorial : ℝ) := by
      exact_mod_cast (Nat.mul_factorial_pred h0.ne').symm
    have hy_poch : β * (ascPochhammer ℝ (q.1 1)).eval (β + 1) =
        (ascPochhammer ℝ (q.1 1)).eval β * ((q.1 1 : ℝ) + β) := by
      have h := ascPochhammer_eval_succ (q.1 1) β; linarith
    have hx_poch : α * (ascPochhammer ℝ (q.1 0 - 1)).eval (α + 1) =
        (ascPochhammer ℝ (q.1 0)).eval α := by
      have h := congrArg (fun p : Polynomial ℝ ↦ p.eval α)
        (ascPochhammer_succ_left ℝ (q.1 0 - 1))
      simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_add,
        Polynomial.eval_one] at h
      rw [Nat.sub_add_cancel h0] at h; exact h.symm
    have hnum : α * (ascPochhammer ℝ (q.1 0 - 1)).eval (α + 1) *
        (β * (ascPochhammer ℝ (q.1 1)).eval (β + 1)) *
        ((ascPochhammer ℝ (N + 1)).eval (α + β + b') * (α + β + b' + (N : ℝ) + 1)) =
        ((α + β + b') * (α + β + b' + 1) *
          (ascPochhammer ℝ N).eval (α + 1 + (β + 1) + b')) *
          (ascPochhammer ℝ (q.1 0)).eval α *
          ((ascPochhammer ℝ (q.1 1)).eval β * ((q.1 1 : ℝ) + β)) := by
      rw [hx_poch, hy_poch, ← hS]; ring
    have hsub : N - (q.1 0 - 1) - q.1 1 = N + 1 - q.1 0 - q.1 1 := by omega
    simp only [bivTrinomialWeight_def, bivDnX_zero, bivDnX_one, hsub]
    rw [hN_fac, hx_fac]
    set F0 : ℝ := ((q.1 0 - 1).factorial : ℝ)
    set F1 : ℝ := ((q.1 1).factorial : ℝ)
    set Fb : ℝ := ((N + 1 - q.1 0 - q.1 1).factorial : ℝ)
    set P0 := (ascPochhammer ℝ (q.1 0 - 1)).eval (α + 1)
    set P1 := (ascPochhammer ℝ (q.1 1)).eval (β + 1)
    set P0' := (ascPochhammer ℝ (q.1 0)).eval α
    set P1' := (ascPochhammer ℝ (q.1 1)).eval β
    set PS0 := (ascPochhammer ℝ (N + 1)).eval (α + β + b')
    set PS2 := (ascPochhammer ℝ N).eval (α + 1 + (β + 1) + b')
    set Pb := (ascPochhammer ℝ (N + 1 - q.1 0 - q.1 1)).eval b'
    have hq0_ne : (q.1 0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0.ne'
    have hLHS_rew : (q.1 0 : ℝ) * ((q.1 1 : ℝ) + β) *
        (((N.factorial : ℝ) / (F0 * F1 * Fb)) * (P0 * P1 * Pb / PS2)) =
        ((q.1 0 : ℝ) * ((q.1 1 : ℝ) + β) * (N.factorial : ℝ) * Pb / (F0 * F1 * Fb)) *
          ((α * P0) * (β * P1) / (α * β * PS2)) := by
      field_simp [hα.ne', hβ.ne']
    have hRHS_rew : (α + β + b') * (α + β + b' + 1) /
          (((N : ℝ) + 1) * α * β * (α + β + b' + (N : ℝ) + 1)) *
          ((q.1 0 : ℝ) * ((q.1 1 : ℝ) + β)) ^ 2 *
          ((((N : ℝ) + 1) * (N.factorial : ℝ) / ((q.1 0 : ℝ) * F0 * F1 * Fb)) *
            (P0' * P1' * Pb / PS0)) =
        ((q.1 0 : ℝ) * ((q.1 1 : ℝ) + β) * (N.factorial : ℝ) * Pb / (F0 * F1 * Fb)) *
          (((α + β + b') * (α + β + b' + 1) * P0' * (P1' * ((q.1 1 : ℝ) + β))) /
            (α * β * (PS0 * (α + β + b' + (N : ℝ) + 1)))) := by
      field_simp [hN1_ne, hq0_ne]
    have hcore : (α * P0) * (β * P1) / (α * β * PS2) =
        ((α + β + b') * (α + β + b' + 1) * P0' * (P1' * ((q.1 1 : ℝ) + β))) /
          (α * β * (PS0 * (α + β + b' + (N : ℝ) + 1))) := by
      have hd1 : α * β * PS2 ≠ 0 := mul_ne_zero (mul_ne_zero hα.ne' hβ.ne') hS2_ne
      have hd2 : α * β * (PS0 * (α + β + b' + (N : ℝ) + 1)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hα.ne' hβ.ne') (mul_ne_zero hS_ne hSN_ne)
      rw [div_eq_div_iff hd1 hd2]
      linear_combination (α * β) * hnum
    dsimp only [F0, F1, Fb] at hLHS_rew hRHS_rew
    change (q.1 0 : ℝ) * ((q.1 1 : ℝ) + β) * (((N.factorial : ℝ) /
        (((q.1 0 - 1).factorial : ℝ) * ((q.1 1).factorial : ℝ) *
          ((N + 1 - q.1 0 - q.1 1).factorial : ℝ))) * (P0 * P1 * Pb / PS2)) =
      (α + β + b') * (α + β + b' + 1) / (((N : ℝ) + 1) * α * β * (α + β + b' + (N : ℝ) + 1)) *
        ((q.1 0 : ℝ) * ((q.1 1 : ℝ) + β)) ^ 2 *
        ((((N : ℝ) + 1) * (N.factorial : ℝ) / (((q.1 0 : ℝ) * ((q.1 0 - 1).factorial : ℝ)) *
            ((q.1 1).factorial : ℝ) * ((N + 1 - q.1 0 - q.1 1).factorial : ℝ))) *
          (P0' * P1' * Pb / PS0))
    rw [hLHS_rew, hRHS_rew, hcore]

/-- Appendix A Rodrigues creation step for `hahnTypeTwoBivPoly`: applying
`LinearMap.adjoint (bivExchangeFactorOp α β N)` to `P_m(α + 1, β + 1) * φ₀(α + 1, β + 1, b', N)`
produces `c * P_{m + 1}(α, β) * φ₀(α, β, b', N + 1)`. -/
theorem bivExchangeFactorOp_adjoint_hahnTypeTwoBivPoly_mul_groundState {α β b' : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hb : 0 < b') (N m : ℕ) :
    LinearMap.adjoint (bivExchangeFactorOp α β N)
        (WithLp.toLp 2 fun p : BivSimplex N ↦
          eval ![(p.1 0 : ℝ), (p.1 1 : ℝ)] (hahnTypeTwoBivPoly (α + 1) (β + 1) m) *
            bivGroundState (α + 1) (β + 1) b' N p) =
      Real.sqrt (((α + β + b') * (α + β + b' + 1)) /
        (((N : ℝ) + 1) * α * β * (α + β + b' + (N : ℝ) + 1))) •
        WithLp.toLp 2 fun q : BivSimplex (N + 1) ↦
          eval ![(q.1 0 : ℝ), (q.1 1 : ℝ)] (hahnTypeTwoBivPoly α β (m + 1)) *
            bivGroundState α β b' (N + 1) q := by
  ext q
  rw [bivExchangeFactorOp_adjoint_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp]
  set c_sq := ((α + β + b') * (α + β + b' + 1)) /
    (((N : ℝ) + 1) * α * β * (α + β + b' + (N : ℝ) + 1))
  have ⟨hw1, hw0⟩ := bivTrinomialWeight_rodrigues_step hα hβ hb N q
  have ht1 :
      (if h1 : 0 < q.1 1 then
        Real.sqrt ((q.1 1 : ℝ) * ((q.1 0 : ℝ) + α)) *
          (WithLp.toLp 2 fun p : BivSimplex N ↦
            eval ![(p.1 0 : ℝ), (p.1 1 : ℝ)] (hahnTypeTwoBivPoly (α + 1) (β + 1) m) *
              bivGroundState (α + 1) (β + 1) b' N p) (bivDnY q h1)
      else 0) =
        Real.sqrt c_sq * bivGroundState α β b' (N + 1) q *
          ((q.1 1 : ℝ) * ((q.1 0 : ℝ) + α) *
            eval ![(q.1 0 : ℝ), (q.1 1 : ℝ) - 1] (hahnTypeTwoBivPoly (α + 1) (β + 1) m)) := by
    by_cases h1 : 0 < q.1 1
    · rw [dite_eq_left h1, WithLp.ofLp_toLp]
      have hsq : Real.sqrt ((q.1 1 : ℝ) * ((q.1 0 : ℝ) + α)) *
          bivGroundState (α + 1) (β + 1) b' N (bivDnY q h1) =
          Real.sqrt c_sq * ((q.1 1 : ℝ) * ((q.1 0 : ℝ) + α)) *
            bivGroundState α β b' (N + 1) q := by
        rw [bivGroundState_apply, bivGroundState_apply,
          ← Real.sqrt_mul (by positivity : 0 ≤ (q.1 1 : ℝ) * ((q.1 0 : ℝ) + α)),
          hw1 h1, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          Real.sqrt_sq (by positivity)]
      have hcast : ((q.1 1 - 1 : ℕ) : ℝ) = (q.1 1 : ℝ) - 1 := by
        rw [Nat.cast_sub h1]; push_cast; ring
      simp only [bivDnY_zero, bivDnY_one, hcast]
      linear_combination eval ![(q.1 0 : ℝ), (q.1 1 : ℝ) - 1]
        (hahnTypeTwoBivPoly (α + 1) (β + 1) m) * hsq
    · rw [dite_eq_right h1]; simp [Nat.eq_zero_of_not_pos h1]
  have ht0 :
      (if h0 : 0 < q.1 0 then
        Real.sqrt ((q.1 0 : ℝ) * ((q.1 1 : ℝ) + β)) *
          (WithLp.toLp 2 fun p : BivSimplex N ↦
            eval ![(p.1 0 : ℝ), (p.1 1 : ℝ)] (hahnTypeTwoBivPoly (α + 1) (β + 1) m) *
              bivGroundState (α + 1) (β + 1) b' N p) (bivDnX q h0)
      else 0) =
        Real.sqrt c_sq * bivGroundState α β b' (N + 1) q *
          ((q.1 0 : ℝ) * ((q.1 1 : ℝ) + β) *
            eval ![(q.1 0 : ℝ) - 1, (q.1 1 : ℝ)] (hahnTypeTwoBivPoly (α + 1) (β + 1) m)) := by
    by_cases h0 : 0 < q.1 0
    · rw [dite_eq_left h0, WithLp.ofLp_toLp]
      have hsq : Real.sqrt ((q.1 0 : ℝ) * ((q.1 1 : ℝ) + β)) *
          bivGroundState (α + 1) (β + 1) b' N (bivDnX q h0) =
          Real.sqrt c_sq * ((q.1 0 : ℝ) * ((q.1 1 : ℝ) + β)) *
            bivGroundState α β b' (N + 1) q := by
        rw [bivGroundState_apply, bivGroundState_apply,
          ← Real.sqrt_mul (by positivity : 0 ≤ (q.1 0 : ℝ) * ((q.1 1 : ℝ) + β)),
          hw0 h0, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          Real.sqrt_sq (by positivity)]
      have hcast : ((q.1 0 - 1 : ℕ) : ℝ) = (q.1 0 : ℝ) - 1 := by
        rw [Nat.cast_sub h0]; push_cast; ring
      simp only [bivDnX_zero, bivDnX_one, hcast]
      linear_combination eval ![(q.1 0 : ℝ) - 1, (q.1 1 : ℝ)]
        (hahnTypeTwoBivPoly (α + 1) (β + 1) m) * hsq
    · rw [dite_eq_right h0]; simp [Nat.eq_zero_of_not_pos h0]
  rw [ht1, ht0, ← mul_sub, eval_hahnTypeTwoBivPoly_backward_shift]; ring

end Papers.arxiv_2305_09170
