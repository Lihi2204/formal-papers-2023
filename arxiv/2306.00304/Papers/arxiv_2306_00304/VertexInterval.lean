module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shinsuke Iwao, "On flagged $K$-theoretic
   symmetric polynomials", arXiv:2306.00304 (v1), https://arxiv.org/abs/2306.00304v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_00304.GenFun
public import PaperLib.Algebra.Vertex.FreeFermion.NegVertexOperators
public import Mathlib.Data.Finset.Card

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Interval Bosonic Vertex Operators and Mode-Support Bounds

This module develops extended interval bosonic vertex operators `expPosVertex`, `expPosVertexUnit`,
and `expNegBetaUnit` for `arXiv:2306.00304v1` (Section 3.1), proves their splitting, Weyl
commutation, and fermion-conjugation identities, factorizes `genSeriesDoubleBracket` and
`invGenSeriesDoubleBracket`, and establishes finite mode vanishing bounds for `psiEnd` and
`psiStarEnd`. All declarations are proved under standard Lean axioms.

## Main declarations

* `intervalCoupling`, `expPosVertex`, `expPosVertexUnit`: extended bosonic interval couplings
  `H(x^{[p/q]}) = H(x^{[p]}) - H(x^{[q-1]})` and invertible positive vertex operators.
* `expNegBetaUnit`: the negative bosonic vertex operator `e^{H^*(-β)}` and its fermion
  conjugations.
* `oneAddBetaUnit`, `oneSubZUnit`, `grothBetaUnit`, `grothZUnit`, `zSeriesToLaurentβ`,
  `genSeriesDoubleBracket_eq_factor`, `invGenSeriesDoubleBracket_eq_factor`: `PowerSeries` units
  and factorizations of `genSeriesDoubleBracket` and `invGenSeriesDoubleBracket`.
* `expPosVertex_conj_psiEnd`, `expPosVertex_conj_psiStarEnd`,
  `expPosVertex_mul_expNegBetaUnit_inv`, `expNegBetaUnit_mul_expPosVertex_inv`: Weyl and fermion
  conjugation laws on `expPosVertex`.
* `exists_lt_psiEnd_eq_zero`, `exists_gt_psiStarEnd_eq_zero`,
  `exists_lt_psiEnd_eq_zero_finset`, `exists_gt_psiStarEnd_eq_zero_finset`: uniform mode-vanishing
  bounds on `FockSpace R`.

## Source correspondence

* Section 3.1 (`main.tex:324-366`), extended Hamiltonian `H(x^{[p/q]})` and vertex operator
  `e^{H(x^{[p/q]})}`: `intervalCoupling`, `intervalCoupling_eq_sub`, `expPosVertex`,
  `expPosVertex_split`.
* Section 3.1 (`main.tex:344-388`), negative vertex `e^{H^*(-β)}` and conjugation / Weyl laws:
  `expNegBetaUnit`, `expNegBetaUnit_zpow_conj_psiEnd`, `expNegBetaUnit_zpow_conj_psiStarEnd`,
  `expPosVertex_conj_psiEnd`, `expPosVertex_conj_psiStarEnd`,
  `expPosVertex_mul_expNegBetaUnit_inv`, `expNegBetaUnit_mul_expPosVertex_inv`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_00304

open FreeFermion

/-! ### Extended bosonic interval couplings and vertex operators -/

section IntervalVertex

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Extended bosonic coupling `H(x^{[p/q]})`: `∑_{k=q}^p H(x_k)` when `q ≤ p`, `0` when
`p = q - 1`, and `-∑_{k=p+1}^{q-1} H(x_k)` when `p < q - 1`. -/
def intervalCoupling (x : ℤ → R) (p q : ℤ) (n : ℕ) : R :=
  if q ≤ p then ∑ k ∈ Finset.Icc q p, singleVarCoupling (x k) n
  else if p = q - 1 then 0
  else -∑ k ∈ Finset.Icc (p + 1) (q - 1), singleVarCoupling (x k) n

theorem intervalCoupling_def (x : ℤ → R) (p q : ℤ) :
    intervalCoupling x p q = fun n ↦
      if q ≤ p then ∑ k ∈ Finset.Icc q p, singleVarCoupling (x k) n
      else if p = q - 1 then 0
      else -∑ k ∈ Finset.Icc (p + 1) (q - 1), singleVarCoupling (x k) n := by
  ext n; rw [intervalCoupling]

@[simp]
theorem intervalCoupling_apply (x : ℤ → R) (p q : ℤ) (n : ℕ) :
    intervalCoupling x p q n =
      if q ≤ p then ∑ k ∈ Finset.Icc q p, singleVarCoupling (x k) n
      else if p = q - 1 then 0
      else -∑ k ∈ Finset.Icc (p + 1) (q - 1), singleVarCoupling (x k) n := by
  rw [intervalCoupling]

/-- Branch `q ≤ p` of `intervalCoupling`. -/
theorem intervalCoupling_of_le (x : ℤ → R) {p q : ℤ} (h : q ≤ p) :
    intervalCoupling x p q = ∑ k ∈ Finset.Icc q p, singleVarCoupling (x k) := by
  ext n
  simp [intervalCoupling_apply, h]

/-- Vanishing of `intervalCoupling` on the empty interval `[q / q - 1]`. -/
theorem intervalCoupling_pred (x : ℤ → R) (q : ℤ) :
    intervalCoupling x (q - 1) q = 0 := by
  ext n
  rw [intervalCoupling_apply, ite_eq_right_iff.mpr (by lia),
    ite_eq_left_iff.mpr (fun hnot ↦ absurd rfl hnot), Pi.zero_apply]

/-- Vanishing of `intervalCoupling` when `p = q - 1`. -/
theorem intervalCoupling_of_eq_pred (x : ℤ → R) {p q : ℤ} (h : p = q - 1) :
    intervalCoupling x p q = 0 := by
  subst h
  exact intervalCoupling_pred x q

/-- Inverted branch `p < q - 1` of `intervalCoupling`. -/
theorem intervalCoupling_of_lt_pred (x : ℤ → R) {p q : ℤ} (h : p < q - 1) :
    intervalCoupling x p q = -∑ k ∈ Finset.Icc (p + 1) (q - 1), singleVarCoupling (x k) := by
  ext n
  rw [intervalCoupling_apply, ite_eq_right_iff.mpr (by lia), ite_eq_right_iff.mpr (by lia)]
  simp

/-- Mode `n = 0` of `intervalCoupling` vanishes identically. -/
theorem intervalCoupling_zero (x : ℤ → R) (p q : ℤ) :
    intervalCoupling x p q 0 = 0 := by
  simp [singleVarCoupling_zero]

/-- Single-element specialization `intervalCoupling x p p = singleVarCoupling (x p)`. -/
theorem intervalCoupling_self (x : ℤ → R) (p : ℤ) :
    intervalCoupling x p p = singleVarCoupling (x p) := by
  rw [intervalCoupling_of_le x (le_refl p), Finset.Icc_self, Finset.sum_singleton]

private lemma sum_Icc_split_coupling (x : ℤ → R) {a b c : ℤ} (hab : a ≤ b + 1) (hbc : b ≤ c) :
    (∑ k ∈ Finset.Icc a b, singleVarCoupling (x k)) +
        (∑ k ∈ Finset.Icc (b + 1) c, singleVarCoupling (x k)) =
      ∑ k ∈ Finset.Icc a c, singleVarCoupling (x k) := by
  have hdisj : Disjoint (Finset.Icc a b) (Finset.Icc (b + 1) c) :=
    Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
      simp only [Finset.mem_Icc] at hk1 hk2
      lia
  have hunion : Finset.Icc a b ∪ Finset.Icc (b + 1) c = Finset.Icc a c := by
    ext k
    simp only [Finset.mem_union, Finset.mem_Icc]
    lia
  rw [← Finset.sum_union hdisj, hunion]

private lemma intervalCoupling_eq_sub_of_le (x : ℤ → R) {M p q : ℤ}
    (hq : M ≤ q) (hp : M ≤ p + 1) :
    intervalCoupling x p q =
      (∑ k ∈ Finset.Icc M p, singleVarCoupling (x k)) -
        ∑ k ∈ Finset.Icc M (q - 1), singleVarCoupling (x k) := by
  rcases lt_trichotomy p (q - 1) with hlt | heq | hgt
  · rw [intervalCoupling_of_lt_pred x hlt, ← sum_Icc_split_coupling x hp (by lia : p ≤ q - 1)]
    abel
  · rw [intervalCoupling_of_eq_pred x heq, heq, sub_self]
  · rw [intervalCoupling_of_le x (by lia : q ≤ p),
      ← sum_Icc_split_coupling x (by lia : M ≤ (q - 1) + 1) (by lia : q - 1 ≤ p)]
    simp only [sub_add_cancel]
    abel

/-- Splitting identity `H(x^{[p/(m+1)]}) + H(x^{[m/q]}) = H(x^{[p/q]})`. -/
theorem intervalCoupling_split (x : ℤ → R) (p m q : ℤ) :
    intervalCoupling x p (m + 1) + intervalCoupling x m q = intervalCoupling x p q := by
  let M := min q (min (m + 1) (p + 1))
  rw [intervalCoupling_eq_sub_of_le x (M := M) (by lia) (by lia),
    intervalCoupling_eq_sub_of_le x (M := M) (by lia) (by lia),
    intervalCoupling_eq_sub_of_le x (M := M) (by lia) (by lia)]
  simp only [add_sub_cancel_right]
  abel

/-- Decomposition `H(x^{[p/q]}) = H(x^{[p]}) - H(x^{[q-1]})`. -/
theorem intervalCoupling_eq_sub (x : ℤ → R) (p q : ℤ) :
    intervalCoupling x p q = intervalCoupling x p 1 - intervalCoupling x (q - 1) 1 := by
  have h := intervalCoupling_split x p (q - 1) 1
  rw [sub_add_cancel] at h
  rw [← h, add_sub_cancel_right]

/-- Negating an interval coupling reverses its bounds. -/
theorem intervalCoupling_neg (x : ℤ → R) (p q : ℤ) :
    -intervalCoupling x p q = intervalCoupling x (q - 1) (p + 1) := by
  let M := min q (p + 1)
  rw [intervalCoupling_eq_sub_of_le x (M := M) (by lia) (by lia),
    intervalCoupling_eq_sub_of_le x (M := M) (by lia) (by lia)]
  simp only [add_sub_cancel_right]
  abel

/-- Identifies `intervalCoupling x p q` with `powerSumCoupling` over `[q, p]` when `q ≤ p`. -/
theorem intervalCoupling_of_le_eq_powerSum (x : ℤ → R) {p q : ℤ} (h : q ≤ p) :
    intervalCoupling x p q =
      powerSumCoupling (fun k : {k : ℤ // k ∈ Finset.Icc q p} ↦ x k.1) := by
  classical
  rw [intervalCoupling_of_le x h, powerSumCoupling_def]
  exact (Finset.sum_coe_sort (Finset.Icc q p) fun k ↦ singleVarCoupling (x k)).symm

/-- Identifies `intervalCoupling x p q` with `-powerSumCoupling` over `[p + 1, q - 1]` when
`p < q - 1`. -/
theorem intervalCoupling_of_lt_pred_eq_neg_powerSum (x : ℤ → R) {p q : ℤ} (h : p < q - 1) :
    intervalCoupling x p q =
      -(powerSumCoupling (ι := ↥(Finset.Icc (p + 1) (q - 1))) fun k ↦ x k.1) := by
  classical
  rw [intervalCoupling_of_lt_pred x h, powerSumCoupling_def]
  congr 1
  exact (Finset.sum_coe_sort (Finset.Icc (p + 1) (q - 1)) fun k ↦ singleVarCoupling (x k)).symm

/-- Positive bosonic vertex operator `e^{H(x^{[p/q]})}` on `FockSpace R`. -/
def expPosVertex (x : ℤ → R) (p q : ℤ) : Module.End R (FockSpace R) :=
  expPosEnd (intervalCoupling x p q)

theorem expPosVertex_def (x : ℤ → R) (p q : ℤ) :
    expPosVertex x p q = expPosEnd (intervalCoupling x p q) := by
  rw [expPosVertex]

@[simp]
theorem expPosVertex_apply (x : ℤ → R) (p q : ℤ) (v : FockSpace R) :
    expPosVertex x p q v = expPosEnd (intervalCoupling x p q) v := by
  rw [expPosVertex]

/-- Invertible positive bosonic vertex operator `e^{H(x^{[p/q]})}` in
`(Module.End R (FockSpace R))ˣ`. -/
def expPosVertexUnit (x : ℤ → R) (p q : ℤ) : (Module.End R (FockSpace R))ˣ :=
  expPosUnit (intervalCoupling x p q)

theorem expPosVertexUnit_def (x : ℤ → R) (p q : ℤ) :
    expPosVertexUnit x p q = expPosUnit (intervalCoupling x p q) := by
  rw [expPosVertexUnit]

@[simp]
theorem val_expPosVertexUnit (x : ℤ → R) (p q : ℤ) :
    (expPosVertexUnit x p q : Module.End R (FockSpace R)) = expPosVertex x p q := by
  rw [expPosVertexUnit_def, val_expPosUnit, expPosVertex_def]

/-- Inverting `expPosVertexUnit x p q` reverses interval bounds. -/
theorem expPosVertexUnit_inv (x : ℤ → R) (p q : ℤ) :
    (expPosVertexUnit x p q)⁻¹ = expPosVertexUnit x (q - 1) (p + 1) := by
  rw [expPosVertexUnit_def, expPosUnit_inv, intervalCoupling_neg, expPosVertexUnit_def]

/-- Underlying endomorphism of `(expPosVertexUnit x p q)⁻¹`. -/
theorem val_inv_expPosVertexUnit (x : ℤ → R) (p q : ℤ) :
    (((expPosVertexUnit x p q)⁻¹ : (Module.End R (FockSpace R))ˣ) :
        Module.End R (FockSpace R)) =
      expPosVertex x (q - 1) (p + 1) := by
  rw [expPosVertexUnit_inv, val_expPosVertexUnit]

/-- Empty-interval identity `expPosVertex x (q - 1) q = 1`. -/
theorem expPosVertex_pred (x : ℤ → R) (q : ℤ) :
    expPosVertex x (q - 1) q = 1 := by
  rw [expPosVertex_def, intervalCoupling_pred, expPosEnd_zero]

/-- Empty-interval identity `expPosVertexUnit x (q - 1) q = 1`. -/
theorem expPosVertexUnit_pred (x : ℤ → R) (q : ℤ) :
    expPosVertexUnit x (q - 1) q = 1 := by
  rw [expPosVertexUnit_def, intervalCoupling_pred, expPosUnit_zero]

/-- Right inverse law for `expPosVertex x p q`. -/
theorem expPosVertex_mul_inv (x : ℤ → R) (p q : ℤ) :
    expPosVertex x p q * expPosVertex x (q - 1) (p + 1) = 1 := by
  rw [expPosVertex_def, expPosVertex_def, ← intervalCoupling_neg, expPosEnd_mul_neg]

/-- Left inverse law for `expPosVertex x p q`. -/
theorem expPosVertex_inv_mul (x : ℤ → R) (p q : ℤ) :
    expPosVertex x (q - 1) (p + 1) * expPosVertex x p q = 1 := by
  rw [expPosVertex_def, expPosVertex_def, ← intervalCoupling_neg, expPosEnd_neg_mul]

/-- Commutativity of positive interval vertex operators. -/
theorem expPosVertex_comm (x : ℤ → R) (p q p' q' : ℤ) :
    expPosVertex x p q * expPosVertex x p' q' = expPosVertex x p' q' * expPosVertex x p q :=
  expPosEnd_comm _ _

/-- Interval splitting law `e^{H(x^{[p/(m+1)]})} e^{H(x^{[m/q]})} = e^{H(x^{[p/q]})}`. -/
theorem expPosVertex_split (x : ℤ → R) (p m q : ℤ) :
    expPosVertex x p (m + 1) * expPosVertex x m q = expPosVertex x p q := by
  rw [expPosVertex_def, expPosVertex_def, expPosVertex_def, ← expPosEnd_add,
    intervalCoupling_split]

/-- Interval splitting law for `expPosVertexUnit`. -/
theorem expPosVertexUnit_split (x : ℤ → R) (p m q : ℤ) :
    expPosVertexUnit x p (m + 1) * expPosVertexUnit x m q = expPosVertexUnit x p q := by
  apply Units.ext
  rw [Units.val_mul, val_expPosVertexUnit, val_expPosVertexUnit, val_expPosVertexUnit,
    expPosVertex_split]

/-- Factorizes `expPosVertex x p q` as `expPosVertex x p 1 * expPosVertex x 0 q`. -/
theorem expPosVertex_eq_prefix_mul_inv (x : ℤ → R) (p q : ℤ) :
    expPosVertex x p q = expPosVertex x p 1 * expPosVertex x 0 q := by
  have h := expPosVertex_split x p (q - 1) 1
  rw [sub_add_cancel] at h
  have h10 : expPosVertex x (q - 1) 1 * expPosVertex x 0 q = 1 := by
    simpa using expPosVertex_inv_mul x 0 q
  calc
    expPosVertex x p q
        = expPosVertex x p q * 1 := (mul_one _).symm
    _ = expPosVertex x p q * (expPosVertex x (q - 1) 1 * expPosVertex x 0 q) := by rw [h10]
    _ = (expPosVertex x p q * expPosVertex x (q - 1) 1) * expPosVertex x 0 q := by rw [mul_assoc]
    _ = expPosVertex x p 1 * expPosVertex x 0 q := by rw [h]

/-- Factorizes `expPosVertexUnit x p q` as `expPosVertexUnit x p 1 * expPosVertexUnit x 0 q`. -/
theorem expPosVertexUnit_eq_prefix_mul_inv (x : ℤ → R) (p q : ℤ) :
    expPosVertexUnit x p q = expPosVertexUnit x p 1 * expPosVertexUnit x 0 q := by
  apply Units.ext
  rw [Units.val_mul, val_expPosVertexUnit, val_expPosVertexUnit, val_expPosVertexUnit,
    expPosVertex_eq_prefix_mul_inv]

/-- `expPosVertex x p q` fixes every shifted vacuum `|r⟩`. -/
theorem expPosVertex_shiftedVacuum (x : ℤ → R) (p q r : ℤ) :
    expPosVertex x p q (shiftedVacuum r) = shiftedVacuum r := by
  rw [expPosVertex_def, expPosEnd_shiftedVacuum]

/-- `expPosVertex x p q` fixes the vacuum `|0⟩`. -/
theorem expPosVertex_vacuum (x : ℤ → R) (p q : ℤ) :
    expPosVertex x p q (vacuum R) = vacuum R := by
  rw [expPosVertex_def, expPosEnd_vacuum]

/-- Right invariance of `vevSeries` under `expPosVertex x p q` acting on `|r⟩`. -/
theorem vevSeries_mul_expPosVertex_shiftedVacuum (w : DualFockSpace R)
    (Φ : PowerSeries (Module.End R (FockSpace R))) (x : ℤ → R) (p q r : ℤ) :
    vevSeries w (Φ * PowerSeries.C (expPosVertex x p q)) (shiftedVacuum r) =
      vevSeries w Φ (shiftedVacuum r) := by
  rw [expPosVertex_def]
  exact vevSeries_mul_expPosEnd_shiftedVacuum w Φ _ r

variable (R) in
/-- The negative bosonic vertex operator `e^{H^*(-\beta)}` as a unit of
`PowerSeries (Module.End R (FockSpace R))`. -/
def expNegBetaUnit : (PowerSeries (Module.End R (FockSpace R)))ˣ :=
  expNegSingleUnit (-PowerSeries.X)

theorem expNegBetaUnit_def :
    expNegBetaUnit R = expNegSingleUnit (-PowerSeries.X) := by
  rw [expNegBetaUnit]

/-- Underlying power series of `expNegBetaUnit R`. -/
theorem val_expNegBetaUnit :
    (expNegBetaUnit R : PowerSeries (Module.End R (FockSpace R))) =
      expNegSingle (-PowerSeries.X) := by
  rw [expNegBetaUnit_def, val_expNegSingleUnit]

/-- Left invariance of `vevSeries` under integer powers `(expNegBetaUnit R)^k` on `⟨r|`. -/
theorem vevSeries_shiftedDualVacuum_expNegBetaUnit_zpow_mul (r k : ℤ)
    (Φ : PowerSeries (Module.End R (FockSpace R))) (v : FockSpace R) :
    vevSeries (shiftedDualVacuum R r)
        ((↑(expNegBetaUnit R ^ k) : PowerSeries (Module.End R (FockSpace R))) * Φ) v =
      vevSeries (shiftedDualVacuum R r) Φ v := by
  rw [expNegBetaUnit_def]
  exact vevSeries_shiftedDualVacuum_expNegSingleUnit_zpow_mul r (-PowerSeries.X) k Φ v

/-- Left invariance of `vevSeries` under integer powers `(expNegBetaUnit R)^k` on `⟨0|`. -/
theorem vevSeries_dualVacuum_expNegBetaUnit_zpow_mul (k : ℤ)
    (Φ : PowerSeries (Module.End R (FockSpace R))) (v : FockSpace R) :
    vevSeries (dualVacuum R)
        ((↑(expNegBetaUnit R ^ k) : PowerSeries (Module.End R (FockSpace R))) * Φ) v =
      vevSeries (dualVacuum R) Φ v := by
  rw [expNegBetaUnit_def]
  exact vevSeries_dualVacuum_expNegSingleUnit_zpow_mul (-PowerSeries.X) k Φ v

/-- Binomial conjugation of `psiEnd m` by `(expNegBetaUnit R)^k`. -/
theorem expNegBetaUnit_zpow_conj_psiEnd (k m : ℤ) :
    ((expNegBetaUnit R ^ k : _) : PowerSeries (Module.End R (FockSpace R))) *
        PowerSeries.C (psiEnd m) *
        (↑(expNegBetaUnit R ^ (-k)) : PowerSeries (Module.End R (FockSpace R))) =
      PowerSeries.mk fun d ↦ Ring.choose (-k) d • psiEnd (m + (d : ℤ)) := by
  rw [expNegBetaUnit_def]
  exact expNegSingleUnit_neg_X_zpow_conj_psiEnd k m

/-- Binomial conjugation of `psiStarEnd m` by `(expNegBetaUnit R)^k`. -/
theorem expNegBetaUnit_zpow_conj_psiStarEnd (k m : ℤ) :
    ((expNegBetaUnit R ^ k : _) : PowerSeries (Module.End R (FockSpace R))) *
        PowerSeries.C (psiStarEnd m) *
        (↑(expNegBetaUnit R ^ (-k)) : PowerSeries (Module.End R (FockSpace R))) =
      PowerSeries.mk fun d ↦ Ring.choose k d • psiStarEnd (m - (d : ℤ)) := by
  rw [expNegBetaUnit_def]
  exact expNegSingleUnit_neg_X_zpow_conj_psiStarEnd k m

/-- Conjugation of `psiEnd m` by `expNegBetaUnit R`. -/
theorem expNegBetaUnit_conj_psiEnd (m : ℤ) :
    (expNegBetaUnit R : PowerSeries (Module.End R (FockSpace R))) *
        PowerSeries.C (psiEnd m) *
        (↑(expNegBetaUnit R)⁻¹ : PowerSeries (Module.End R (FockSpace R))) =
      PowerSeries.mk fun d ↦ Ring.choose (-1 : ℤ) d • psiEnd (m + (d : ℤ)) := by
  simpa using expNegBetaUnit_zpow_conj_psiEnd (R := R) 1 m

/-- Two-term conjugation `e^{-H^*(-β)} ψ_m e^{H^*(-β)} = ψ_m + β ψ_{m+1}`. -/
theorem expNegBetaUnit_inv_conj_psiEnd (m : ℤ) :
    (↑(expNegBetaUnit R)⁻¹ : PowerSeries (Module.End R (FockSpace R))) *
        PowerSeries.C (psiEnd m) *
        (expNegBetaUnit R : PowerSeries (Module.End R (FockSpace R))) =
      PowerSeries.C (psiEnd m) + PowerSeries.X * PowerSeries.C (psiEnd (m + 1)) := by
  rw [expNegBetaUnit_def]
  have h := expNegSingleUnit_inv_conj_psiEnd (R := R) (y := -PowerSeries.X) (by simp) m
  simpa [centralSeries_X, sub_neg_eq_add] using h

/-- Two-term conjugation `e^{H^*(-β)} ψ*_m e^{-H^*(-β)} = ψ*_m + β ψ*_{m-1}`. -/
theorem expNegBetaUnit_conj_psiStarEnd (m : ℤ) :
    (expNegBetaUnit R : PowerSeries (Module.End R (FockSpace R))) *
        PowerSeries.C (psiStarEnd m) *
        (↑(expNegBetaUnit R)⁻¹ : PowerSeries (Module.End R (FockSpace R))) =
      PowerSeries.C (psiStarEnd m) + PowerSeries.X * PowerSeries.C (psiStarEnd (m - 1)) := by
  rw [expNegBetaUnit_def]
  have h := expNegSingleUnit_conj_psiStarEnd (R := R) (y := -PowerSeries.X) (by simp) m
  simpa [centralSeries_X, sub_neg_eq_add] using h

/-- Inverse conjugation of `psiStarEnd m` by `expNegBetaUnit R`. -/
theorem expNegBetaUnit_inv_conj_psiStarEnd (m : ℤ) :
    (↑(expNegBetaUnit R)⁻¹ : PowerSeries (Module.End R (FockSpace R))) *
        PowerSeries.C (psiStarEnd m) *
        (expNegBetaUnit R : PowerSeries (Module.End R (FockSpace R))) =
      PowerSeries.mk fun d ↦ Ring.choose (-1 : ℤ) d • psiStarEnd (m - (d : ℤ)) := by
  simpa using expNegBetaUnit_zpow_conj_psiStarEnd (R := R) (-1) m

end IntervalVertex

/-! ### Conjugation and Weyl commutation on `expPosVertex` -/

section VertexConjugation

variable {R : Type*} [CommRing R]

/-- The unit `1 + c X` in `(PowerSeries R)ˣ` with inverse `∑_{n ≥ 0} (-c)^n X^n`. -/
def oneAddBetaUnit (c : R) : (PowerSeries R)ˣ where
  val := 1 + PowerSeries.C c * PowerSeries.X
  inv := PowerSeries.mk fun n ↦ (-c) ^ n
  val_inv := by
    ext n
    cases n with
    | zero => simp
    | succ n =>
      rw [add_mul, one_mul, mul_assoc, map_add, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
        PowerSeries.coeff_one, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero n)),
        pow_succ', ← add_mul, neg_add_cancel, zero_mul]
  inv_val := by
    rw [mul_comm]
    ext n
    cases n with
    | zero => simp
    | succ n =>
      rw [add_mul, one_mul, mul_assoc, map_add, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
        PowerSeries.coeff_one, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero n)),
        pow_succ', ← add_mul, neg_add_cancel, zero_mul]

theorem oneAddBetaUnit_def (c : R) :
    (oneAddBetaUnit c : PowerSeries R) = 1 + PowerSeries.C c * PowerSeries.X := by
  rw [oneAddBetaUnit]

@[simp]
theorem val_oneAddBetaUnit (c : R) :
    (oneAddBetaUnit c : PowerSeries R) = 1 + PowerSeries.C c * PowerSeries.X := by
  rw [oneAddBetaUnit]

@[simp]
theorem inv_oneAddBetaUnit (c : R) :
    ((oneAddBetaUnit c)⁻¹ : (PowerSeries R)ˣ).val = PowerSeries.mk fun n ↦ (-c) ^ n := by
  rw [oneAddBetaUnit]; rfl

/-- The unit `1 - c X` in `(PowerSeries R)ˣ` with inverse `∑_{n ≥ 0} c^n X^n`. -/
def oneSubZUnit (c : R) : (PowerSeries R)ˣ where
  val := 1 - PowerSeries.C c * PowerSeries.X
  inv := PowerSeries.mk fun n ↦ c ^ n
  val_inv := by
    ext n
    cases n with
    | zero => simp
    | succ n =>
      rw [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
        PowerSeries.coeff_one, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero n)),
        pow_succ', sub_self]
  inv_val := by
    rw [mul_comm]
    ext n
    cases n with
    | zero => simp
    | succ n =>
      rw [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
        PowerSeries.coeff_one, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero n)),
        pow_succ', sub_self]

theorem oneSubZUnit_def (c : R) :
    (oneSubZUnit c : PowerSeries R) = 1 - PowerSeries.C c * PowerSeries.X := by
  rw [oneSubZUnit]

@[simp]
theorem val_oneSubZUnit (c : R) :
    (oneSubZUnit c : PowerSeries R) = 1 - PowerSeries.C c * PowerSeries.X := by
  rw [oneSubZUnit]

@[simp]
theorem inv_oneSubZUnit (c : R) :
    ((oneSubZUnit c)⁻¹ : (PowerSeries R)ˣ).val = PowerSeries.mk fun n ↦ c ^ n := by
  rw [oneSubZUnit]; rfl

/-- Extended interval product `\prod_{k=q}^p (1 + \beta x_k)` in `(PowerSeries R)ˣ`. -/
def grothBetaUnit (x : ℤ → R) (p q : ℤ) : (PowerSeries R)ˣ :=
  intervalProdUnit (fun k ↦ oneAddBetaUnit (x k)) q p

theorem grothBetaUnit_def (x : ℤ → R) (p q : ℤ) :
    grothBetaUnit x p q = intervalProdUnit (fun k ↦ oneAddBetaUnit (x k)) q p := by
  rw [grothBetaUnit]

/-- Extended interval product `\prod_{k=q}^p (1 - x_k z)^{-1}` in `(PowerSeries R)ˣ`. -/
def grothZUnit (x : ℤ → R) (p q : ℤ) : (PowerSeries R)ˣ :=
  intervalProdUnit (fun k ↦ (oneSubZUnit (x k))⁻¹) q p

theorem grothZUnit_def (x : ℤ → R) (p q : ℤ) :
    grothZUnit x p q = intervalProdUnit (fun k ↦ (oneSubZUnit (x k))⁻¹) q p := by
  rw [grothZUnit]

private lemma grothBetaUnit_inv (x : ℤ → R) (p q : ℤ) :
    (grothBetaUnit x p q)⁻¹ = grothBetaUnit x (q - 1) (p + 1) := by
  rw [grothBetaUnit_def, inv_intervalProdUnit, grothBetaUnit_def]

/-- Canonical ring homomorphism `R[[z]] →+* R((z))[[β]]`. -/
def zSeriesToLaurentβ : PowerSeries R →+* Laurentβ R :=
  PowerSeries.C.comp (HahnSeries.ofPowerSeries ℤ R)

@[simp]
theorem coeff_zSeriesToLaurentβ (f : PowerSeries R) (d : ℕ) :
    PowerSeries.coeff d (zSeriesToLaurentβ f) =
      if d = 0 then HahnSeries.ofPowerSeries ℤ R f else 0 := by
  rw [zSeriesToLaurentβ, RingHom.comp_apply, PowerSeries.coeff_C]

private lemma units_map_intervalProdUnit {G H : Type*} [CommGroup G] [CommGroup H]
    (f : G →* H) (X : ℤ → G) (q p : ℤ) :
    f (intervalProdUnit X q p) = intervalProdUnit (fun k ↦ f (X k)) q p := by
  rcases lt_trichotomy p (q - 1) with hlt | heq | hgt
  · simp [intervalProdUnit_of_lt_pred _ hlt, map_inv, map_prod]
  · simp [intervalProdUnit_of_eq_pred _ heq]
  · simp [intervalProdUnit_of_le _ (by lia : q ≤ p), map_prod]

private lemma units_map_beta_oneAddBetaUnit (c : R) :
    Units.map betaSeriesToLaurentβ.toMonoidHom (oneAddBetaUnit c) = oneAddBetaScalarUnit c := by
  apply Units.ext
  simp [val_oneAddBetaScalarUnit, mul_comm (betaVar : Laurentβ R)]

private lemma units_map_z_oneSubZUnit (c : R) :
    Units.map zSeriesToLaurentβ.toMonoidHom (oneSubZUnit c) = oneSubScalarZUnit c := by
  apply Units.ext
  change zSeriesToLaurentβ (oneSubZUnit c : PowerSeries R) = (oneSubScalarZUnit c : Laurentβ R)
  rw [val_oneSubZUnit, val_oneSubScalarZUnit, map_sub, map_one, map_mul]
  congr 2
  · ext d n
    by_cases hd : d = 0 <;> by_cases hn : n = 0 <;>
      simp [zSeriesToLaurentβ, hd, hn]
  · ext d n
    by_cases hd : d = 0 <;> by_cases hn : n = 1 <;>
      simp [zSeriesToLaurentβ, zPow_def, hd, hn]

/-- Factorization of `genSeriesDoubleBracket x p q` into a `β`-series unit `(∏ (1 + β x_k))`,
`(1 + β z⁻¹)⁻¹`, and a `z`-series unit `(∏ (1 - x_k z)⁻¹)`. -/
theorem genSeriesDoubleBracket_eq_factor (x : ℤ → R) (p q : ℤ) :
    genSeriesDoubleBracket x p q =
      betaSeriesToLaurentβ (grothBetaUnit x p q : PowerSeries R) *
        (((oneAddBetaZInvUnit R)⁻¹ : (Laurentβ R)ˣ).val *
          zSeriesToLaurentβ (grothZUnit x p q : PowerSeries R)) := by
  have hb : betaSeriesToLaurentβ (grothBetaUnit x p q : PowerSeries R) =
      (intervalProdUnit (fun k ↦ oneAddBetaScalarUnit (x k)) q p : (Laurentβ R)ˣ).val := by
    change (Units.map betaSeriesToLaurentβ.toMonoidHom (grothBetaUnit x p q) : Laurentβ R) = _
    rw [grothBetaUnit_def, units_map_intervalProdUnit]
    simp_rw [units_map_beta_oneAddBetaUnit]
  have hz : zSeriesToLaurentβ (grothZUnit x p q : PowerSeries R) =
      (intervalProdUnit (fun k ↦ (oneSubScalarZUnit (x k))⁻¹) q p : (Laurentβ R)ˣ).val := by
    change (Units.map zSeriesToLaurentβ.toMonoidHom (grothZUnit x p q) : Laurentβ R) = _
    rw [grothZUnit_def, units_map_intervalProdUnit]
    simp_rw [map_inv, units_map_z_oneSubZUnit]
  rw [genSeriesDoubleBracket_def, hb, hz]
  have hprod : intervalProdUnit (fun k ↦ grothFactorUnit (x k)) q p =
      intervalProdUnit (fun k ↦ oneAddBetaScalarUnit (x k)) q p *
        intervalProdUnit (fun k ↦ (oneSubScalarZUnit (x k))⁻¹) q p := by
    simp_rw [grothFactorUnit_def]
    exact intervalProdUnit_mul _ _ q p
  rw [hprod, Units.val_mul]
  ring

/-- Factorization of `invGenSeriesDoubleBracket x p q` into `β`- and `z`-series units. -/
theorem invGenSeriesDoubleBracket_eq_factor (x : ℤ → R) (p q : ℤ) :
    invGenSeriesDoubleBracket x p q =
      betaSeriesToLaurentβ ((grothBetaUnit x p q)⁻¹ : (PowerSeries R)ˣ).val *
        ((oneAddBetaZInvUnit R : Laurentβ R) *
          zSeriesToLaurentβ ((grothZUnit x p q)⁻¹ : (PowerSeries R)ˣ).val) := by
  have hb : betaSeriesToLaurentβ ((grothBetaUnit x p q)⁻¹ : (PowerSeries R)ˣ).val =
      ((intervalProdUnit (fun k ↦ oneAddBetaScalarUnit (x k)) q p)⁻¹ : (Laurentβ R)ˣ).val := by
    change (Units.map betaSeriesToLaurentβ.toMonoidHom (grothBetaUnit x p q)⁻¹ : Laurentβ R) = _
    rw [map_inv, grothBetaUnit_def, units_map_intervalProdUnit]
    simp_rw [units_map_beta_oneAddBetaUnit]
  have hz : zSeriesToLaurentβ ((grothZUnit x p q)⁻¹ : (PowerSeries R)ˣ).val =
      ((intervalProdUnit (fun k ↦ (oneSubScalarZUnit (x k))⁻¹) q p)⁻¹ : (Laurentβ R)ˣ).val := by
    change (Units.map zSeriesToLaurentβ.toMonoidHom (grothZUnit x p q)⁻¹ : Laurentβ R) = _
    rw [map_inv, grothZUnit_def, units_map_intervalProdUnit]
    simp_rw [map_inv, units_map_z_oneSubZUnit]
  rw [invGenSeriesDoubleBracket_def, hb, hz]
  have hprod : (intervalProdUnit (fun k ↦ grothFactorUnit (x k)) q p)⁻¹ =
      (intervalProdUnit (fun k ↦ oneAddBetaScalarUnit (x k)) q p)⁻¹ *
        (intervalProdUnit (fun k ↦ (oneSubScalarZUnit (x k))⁻¹) q p)⁻¹ := by
    simp_rw [grothFactorUnit_def]
    rw [intervalProdUnit_mul, mul_inv]
  rw [hprod, Units.val_mul]
  ring

variable [Algebra ℚ R]

/-- Conjugation of `psiEnd n` by the interval vertex operator `e^{H(x^{[p/q]})}` yields
`psiShiftSeriesOp (grothZUnit x p q) n`. -/
theorem expPosVertex_conj_psiEnd (x : ℤ → R) (p q n : ℤ) :
    expPosVertex x p q * psiEnd n * expPosVertex x (q - 1) (p + 1) =
      psiShiftSeriesOp (grothZUnit x p q : PowerSeries R) n := by
  classical
  rcases lt_trichotomy p (q - 1) with hlt | heq | hgt
  · have hcp := intervalCoupling_of_lt_pred_eq_neg_powerSum x hlt
    have hcn : intervalCoupling x (q - 1) (p + 1) =
        powerSumCoupling (ι := ↥(Finset.Icc (p + 1) (q - 1))) fun k ↦ x k.1 := by
      rw [← intervalCoupling_neg, hcp, neg_neg]
    have hz : (grothZUnit x p q : PowerSeries R) =
        ∏ k : {k : ℤ // k ∈ Finset.Icc (p + 1) (q - 1)},
          (1 - PowerSeries.C (x k.1) * PowerSeries.X) := by
      rw [grothZUnit_def, intervalProdUnit_of_lt_pred _ hlt, ← Finset.prod_inv_distrib]
      change Units.coeHom (PowerSeries R)
          (∏ k ∈ Finset.Icc (p + 1) (q - 1), ((oneSubZUnit (x k))⁻¹)⁻¹) = _
      rw [map_prod (Units.coeHom (PowerSeries R))]
      simp only [Units.coeHom_apply, inv_inv, val_oneSubZUnit]
      exact (Finset.prod_coe_sort (Finset.Icc (p + 1) (q - 1)) fun k ↦
        1 - PowerSeries.C (x k) * PowerSeries.X).symm
    rw [expPosVertex_def, expPosVertex_def, hcp, hcn, expPosEnd_neg_powerSum_conj_psiEnd, hz]
  · subst heq
    rw [expPosVertex_pred, show q - 1 + 1 = q by lia, expPosVertex_pred, one_mul, mul_one,
      grothZUnit_def, intervalProdUnit_pred, Units.val_one, psiShiftSeriesOp_one]
  · have hle : q ≤ p := by lia
    have hcp := intervalCoupling_of_le_eq_powerSum x hle
    have hcn : intervalCoupling x (q - 1) (p + 1) =
        -powerSumCoupling (fun k : {k : ℤ // k ∈ Finset.Icc q p} ↦ x k.1) := by
      rw [← intervalCoupling_neg, hcp]
    have hz : (grothZUnit x p q : PowerSeries R) =
        ∏ k : {k : ℤ // k ∈ Finset.Icc q p}, PowerSeries.mk fun j ↦ x k.1 ^ j := by
      rw [grothZUnit_def, intervalProdUnit_of_le _ hle]
      change (Units.coeHom (PowerSeries R) (∏ k ∈ Finset.Icc q p, (oneSubZUnit (x k))⁻¹)) = _
      rw [map_prod (Units.coeHom (PowerSeries R))]
      simp only [Units.coeHom_apply, inv_oneSubZUnit]
      exact (Finset.prod_coe_sort (Finset.Icc q p) fun k ↦ PowerSeries.mk fun j ↦ x k ^ j).symm
    rw [expPosVertex_def, expPosVertex_def, hcp, hcn, expPosEnd_powerSum_conj_psiEnd, hz]

/-- Conjugation of `psiStarEnd n` by the interval vertex operator `e^{H(x^{[p/q]})}` yields
`psiStarShiftSeriesOp (grothZUnit x p q)⁻¹ n`. -/
theorem expPosVertex_conj_psiStarEnd (x : ℤ → R) (p q n : ℤ) :
    expPosVertex x p q * psiStarEnd n * expPosVertex x (q - 1) (p + 1) =
      psiStarShiftSeriesOp ((grothZUnit x p q)⁻¹ : (PowerSeries R)ˣ).val n := by
  classical
  rcases lt_trichotomy p (q - 1) with hlt | heq | hgt
  · have hcp := intervalCoupling_of_lt_pred_eq_neg_powerSum x hlt
    have hcn : intervalCoupling x (q - 1) (p + 1) =
        powerSumCoupling (ι := ↥(Finset.Icc (p + 1) (q - 1))) fun k ↦ x k.1 := by
      rw [← intervalCoupling_neg, hcp, neg_neg]
    have hz : ((grothZUnit x p q)⁻¹ : (PowerSeries R)ˣ).val =
        ∏ k : {k : ℤ // k ∈ Finset.Icc (p + 1) (q - 1)}, PowerSeries.mk fun j ↦ x k.1 ^ j := by
      rw [grothZUnit_def, intervalProdUnit_of_lt_pred _ hlt, inv_inv]
      change (Units.coeHom (PowerSeries R) (∏ k ∈ Finset.Icc (p + 1) (q - 1),
        (oneSubZUnit (x k))⁻¹)) = _
      rw [map_prod (Units.coeHom (PowerSeries R))]
      simp only [Units.coeHom_apply, inv_oneSubZUnit]
      exact (Finset.prod_coe_sort (Finset.Icc (p + 1) (q - 1)) fun k ↦
        PowerSeries.mk fun j ↦ x k ^ j).symm
    rw [expPosVertex_def, expPosVertex_def, hcp, hcn, expPosEnd_neg_powerSum_conj_psiStarEnd, hz]
  · subst heq
    rw [expPosVertex_pred, show q - 1 + 1 = q by lia, expPosVertex_pred, one_mul, mul_one,
      grothZUnit_def, intervalProdUnit_pred, inv_one, Units.val_one, psiStarShiftSeriesOp_one]
  · have hle : q ≤ p := by lia
    have hcp := intervalCoupling_of_le_eq_powerSum x hle
    have hcn : intervalCoupling x (q - 1) (p + 1) =
        -powerSumCoupling (fun k : {k : ℤ // k ∈ Finset.Icc q p} ↦ x k.1) := by
      rw [← intervalCoupling_neg, hcp]
    have hz : ((grothZUnit x p q)⁻¹ : (PowerSeries R)ˣ).val =
        ∏ k : {k : ℤ // k ∈ Finset.Icc q p}, (1 - PowerSeries.C (x k.1) * PowerSeries.X) := by
      rw [grothZUnit_def, intervalProdUnit_of_le _ hle, ← Finset.prod_inv_distrib]
      change (Units.coeHom (PowerSeries R) (∏ k ∈ Finset.Icc q p, ((oneSubZUnit (x k))⁻¹)⁻¹)) = _
      rw [map_prod (Units.coeHom (PowerSeries R))]
      simp only [Units.coeHom_apply, inv_inv, val_oneSubZUnit]
      exact (Finset.prod_coe_sort (Finset.Icc q p) fun k ↦
        1 - PowerSeries.C (x k) * PowerSeries.X).symm
    rw [expPosVertex_def, expPosVertex_def, hcp, hcn, expPosEnd_powerSum_conj_psiStarEnd, hz]

private lemma expPosVertex_mul_expNegBetaUnit_inv_of_le (x : ℤ → R) {p q : ℤ} (h : q ≤ p) :
    PowerSeries.C (expPosVertex x p q) *
        (↑(expNegBetaUnit R)⁻¹ : PowerSeries (Module.End R (FockSpace R))) =
      centralSeries (grothBetaUnit x p q : PowerSeries R) *
        (↑(expNegBetaUnit R)⁻¹ : PowerSeries (Module.End R (FockSpace R))) *
        PowerSeries.C (expPosVertex x p q) := by
  classical
  have hcp := intervalCoupling_of_le_eq_powerSum x h
  have hunit : (expNegAlphabetUnit (fun _ : Unit ↦ (-PowerSeries.X : PowerSeries R)))⁻¹ =
      (expNegBetaUnit R)⁻¹ := by
    congr 1
    apply Units.ext
    rw [val_expNegAlphabetUnit, expNegAlphabet_def, negAlphabetHamiltonian_def, Fintype.sum_unique,
      val_expNegBetaUnit, expNegSingle_def]
  have hweyl := expPosEnd_powerSum_mul_expNegAlphabetUnit_inv
    (fun k : {k : ℤ // k ∈ Finset.Icc q p} ↦ x k.1)
    (fun _ : Unit ↦ (-PowerSeries.X : PowerSeries R)) (fun _ ↦ by simp)
  have hb : (∏ i : {k : ℤ // k ∈ Finset.Icc q p}, ∏ _ : Unit,
      (1 - x i.1 • (-PowerSeries.X : PowerSeries R))) =
      (grothBetaUnit x p q : PowerSeries R) := by
    rw [grothBetaUnit_def, intervalProdUnit_of_le _ h]
    change _ = Units.coeHom (PowerSeries R) (∏ k ∈ Finset.Icc q p, oneAddBetaUnit (x k))
    rw [map_prod (Units.coeHom (PowerSeries R))]
    simp only [Units.coeHom_apply, val_oneAddBetaUnit, Fintype.prod_unique, smul_neg,
      sub_neg_eq_add]
    have hsort :
        (∏ i : {k : ℤ // k ∈ Finset.Icc q p}, ((1 : PowerSeries R) + x i.1 • PowerSeries.X)) =
          ∏ k ∈ Finset.Icc q p, ((1 : PowerSeries R) + x k • PowerSeries.X) :=
      Finset.prod_coe_sort (Finset.Icc q p) fun k ↦ ((1 : PowerSeries R) + x k • PowerSeries.X)
    rw [hsort]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    ext n
    simp [PowerSeries.coeff_C_mul]
  have hpos : expPosEnd (powerSumCoupling fun k : {k : ℤ // k ∈ Finset.Icc q p} ↦ x k.1) =
      expPosVertex x p q := by
    rw [expPosVertex_def, hcp]
  rw [hpos, hunit, hb] at hweyl
  exact hweyl

/-- Interval Weyl commutation: `e^{H(x^{[p/q]})} e^{-H^*(-β)} = (∏ (1 + β x_k)) e^{-H^*(-β)}
e^{H(x^{[p/q]})}` for arbitrary integers `p, q`. -/
theorem expPosVertex_mul_expNegBetaUnit_inv (x : ℤ → R) (p q : ℤ) :
    PowerSeries.C (expPosVertex x p q) *
        (↑(expNegBetaUnit R)⁻¹ : PowerSeries (Module.End R (FockSpace R))) =
      centralSeries (grothBetaUnit x p q : PowerSeries R) *
        (↑(expNegBetaUnit R)⁻¹ : PowerSeries (Module.End R (FockSpace R))) *
        PowerSeries.C (expPosVertex x p q) := by
  rcases lt_trichotomy p (q - 1) with hlt | heq | hgt
  · have hle : p + 1 ≤ q - 1 := by lia
    have hrev := expPosVertex_mul_expNegBetaUnit_inv_of_le x hle
    set P := PowerSeries.C (expPosVertex x p q)
    set Pinv := PowerSeries.C (expPosVertex x (q - 1) (p + 1))
    set Ninv : PowerSeries (Module.End R (FockSpace R)) := ↑(expNegBetaUnit R)⁻¹
    set b : PowerSeries R := (grothBetaUnit x p q : PowerSeries R)
    set binv : PowerSeries R := ((grothBetaUnit x p q)⁻¹ : (PowerSeries R)ˣ).val
    set B := centralSeries (E := Module.End R (FockSpace R)) b
    set Binv := centralSeries (E := Module.End R (FockSpace R)) binv
    have hPPinv : P * Pinv = 1 := by
      rw [← map_mul, expPosVertex_mul_inv, map_one]
    have hPinvP : Pinv * P = 1 := by
      rw [← map_mul, expPosVertex_inv_mul, map_one]
    have hBBinv : B * Binv = 1 := by
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    have hBinv_eq : centralSeries (E := Module.End R (FockSpace R))
        (grothBetaUnit x (q - 1) (p + 1) : PowerSeries R) = Binv := by
      rw [← grothBetaUnit_inv]
    rw [hBinv_eq] at hrev
    have hcommBinv : P * Binv = Binv * P :=
      (commute_centralSeries (E := Module.End R (FockSpace R)) binv P).symm.eq
    calc
      P * Ninv = (B * Binv) * (P * (Ninv * (Pinv * P))) := by
          rw [hBBinv, one_mul, hPinvP, mul_one]
      _ = B * ((Binv * P) * (Ninv * Pinv)) * P := by simp only [mul_assoc]
      _ = B * ((P * Binv) * (Ninv * Pinv)) * P := by rw [hcommBinv]
      _ = B * (P * (Binv * Ninv * Pinv)) * P := by simp only [mul_assoc]
      _ = B * (P * (Pinv * Ninv)) * P := by rw [← hrev]
      _ = B * ((P * Pinv) * Ninv) * P := by simp only [mul_assoc]
      _ = B * Ninv * P := by rw [hPPinv, one_mul]
  · subst heq
    rw [expPosVertex_pred, map_one, one_mul, mul_one, grothBetaUnit_def, intervalProdUnit_pred,
      Units.val_one, map_one, one_mul]
  · exact expPosVertex_mul_expNegBetaUnit_inv_of_le x (by lia)

/-- Inverse interval Weyl commutation: `e^{H^*(-β)} e^{-H(x^{[p/q]})} =
(∏ (1 + β x_k))⁻¹ e^{-H(x^{[p/q]})} e^{H^*(-β)}`. -/
theorem expNegBetaUnit_mul_expPosVertex_inv (x : ℤ → R) (p q : ℤ) :
    (expNegBetaUnit R : PowerSeries (Module.End R (FockSpace R))) *
        PowerSeries.C (expPosVertex x (q - 1) (p + 1)) =
      centralSeries ((grothBetaUnit x p q)⁻¹ : (PowerSeries R)ˣ).val *
        PowerSeries.C (expPosVertex x (q - 1) (p + 1)) *
        (expNegBetaUnit R : PowerSeries (Module.End R (FockSpace R))) := by
  have h := expPosVertex_mul_expNegBetaUnit_inv x p q
  set P := PowerSeries.C (expPosVertex x p q)
  set Pinv := PowerSeries.C (expPosVertex x (q - 1) (p + 1))
  set N : PowerSeries (Module.End R (FockSpace R)) := ↑(expNegBetaUnit R)
  set Ninv : PowerSeries (Module.End R (FockSpace R)) := ↑(expNegBetaUnit R)⁻¹
  set b : PowerSeries R := (grothBetaUnit x p q : PowerSeries R)
  set B := centralSeries (E := Module.End R (FockSpace R)) b
  set Binv := centralSeries (E := Module.End R (FockSpace R))
    ((grothBetaUnit x p q)⁻¹ : (PowerSeries R)ˣ).val
  have hPPinv : P * Pinv = 1 := by rw [← map_mul, expPosVertex_mul_inv, map_one]
  have hPinvP : Pinv * P = 1 := by rw [← map_mul, expPosVertex_inv_mul, map_one]
  have hNNinv : N * Ninv = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hNinvN : Ninv * N = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hBinvB : Binv * B = 1 := by
    rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  calc
    N * Pinv = (Binv * B) * (N * Pinv) * (Ninv * N) := by
        rw [hBinvB, one_mul, hNinvN, mul_one]
    _ = Binv * (N * Pinv * B) * Ninv * N := by
        rw [mul_assoc Binv B (N * Pinv)]
        have hc := centralSeries_mul_comm b (N * Pinv)
        change Binv * (B * (N * Pinv)) * (Ninv * N) = Binv * (N * Pinv * B) * Ninv * N
        rw [hc]
        dsimp only [B]
        simp only [mul_assoc]
    _ = Binv * N * Pinv * (B * Ninv * P) * Pinv * N := by
        simp only [mul_assoc, hPPinv, mul_one]
    _ = Binv * N * Pinv * (P * Ninv) * Pinv * N := by rw [← h]
    _ = Binv * (N * (Pinv * P) * Ninv) * Pinv * N := by simp only [mul_assoc]
    _ = Binv * Pinv * N := by rw [hPinvP, mul_one, hNNinv, mul_one]

end VertexConjugation

/-! ### Mode-level and `Laurentβ` Grothendieck commutation laws -/

section ModeCommutation

variable {R : Type*} [CommRing R]

private lemma sum_support_smul_fockBasis (v : FockSpace R) :
    ∑ S ∈ v.support, v S • fockBasis S = v := by
  change (v.sum fun S c ↦ c • fockBasis S) = v
  simp only [fockBasis_def, Finsupp.smul_single, smul_eq_mul, mul_one]
  exact Finsupp.sum_single v

private lemma exists_lt_notMem (s : Finset ℤ) : ∃ B : ℤ, ∀ m < B, m < 0 ∧ m ∉ s := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun m hm ↦ ⟨hm, by simp⟩⟩
  | insert a s _ ih =>
    rcases ih with ⟨B, hB⟩
    refine ⟨min B a, fun m hm ↦ ?_⟩
    have hmB : m < B := lt_of_lt_of_le hm (min_le_left B a)
    have hma : m < a := lt_of_lt_of_le hm (min_le_right B a)
    exact ⟨(hB m hmB).1, by simp [ne_of_lt hma, (hB m hmB).2]⟩

private lemma exists_gt_notMem (s : Finset ℤ) : ∃ B : ℤ, ∀ m : ℤ, B < m → 0 ≤ m ∧ m ∉ s := by
  induction s using Finset.induction_on with
  | empty => exact ⟨-1, fun m hm ↦ ⟨by lia, by simp⟩⟩
  | insert a s _ ih =>
    rcases ih with ⟨B, hB⟩
    refine ⟨max B a, fun m hm ↦ ?_⟩
    have hmB : B < m := lt_of_le_of_lt (le_max_left B a) hm
    have hma : a < m := lt_of_le_of_lt (le_max_right B a) hm
    exact ⟨(hB m hmB).1, by simp [ne_of_gt hma, (hB m hmB).2]⟩

/-- Every `v : FockSpace R` is annihilated by `psiEnd m` for all sufficiently negative `m`. -/
theorem exists_lt_psiEnd_eq_zero (v : FockSpace R) :
    ∃ B : ℤ, ∀ m : ℤ, m < B → psiEnd (R := R) m v = 0 := by
  classical
  obtain ⟨B, hB⟩ := exists_lt_notMem (v.support.biUnion id)
  refine ⟨B, fun m hm ↦ ?_⟩
  obtain ⟨hm0, hnot⟩ := hB m hm
  rw [← sum_support_smul_fockBasis v, map_sum]
  refine Finset.sum_eq_zero fun S hS ↦ ?_
  have hmS : m ∉ S := fun hmem ↦ hnot (Finset.mem_biUnion.mpr ⟨S, hS, hmem⟩)
  rw [map_smul, psiEnd_of_neg hm0, annihilOp_fockBasis,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hmS), smul_zero]

/-- Every `v : FockSpace R` is annihilated by `psiStarEnd m` for all sufficiently large `m`. -/
theorem exists_gt_psiStarEnd_eq_zero (v : FockSpace R) :
    ∃ B : ℤ, ∀ m : ℤ, B < m → psiStarEnd (R := R) m v = 0 := by
  classical
  obtain ⟨B, hB⟩ := exists_gt_notMem (v.support.biUnion id)
  refine ⟨B, fun m hm ↦ ?_⟩
  obtain ⟨hm0, hnot⟩ := hB m hm
  rw [← sum_support_smul_fockBasis v, map_sum]
  refine Finset.sum_eq_zero fun S hS ↦ ?_
  have hmS : m ∉ S := fun hmem ↦ hnot (Finset.mem_biUnion.mpr ⟨S, hS, hmem⟩)
  rw [map_smul, psiStarEnd_of_nonneg hm0, annihilOp_fockBasis,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hmS), smul_zero]

/-- Uniform negative mode-vanishing bound for a finite family `v : ι → FockSpace R` under
`psiEnd`. -/
theorem exists_lt_psiEnd_eq_zero_finset {ι : Type*} (s : Finset ι)
    (v : ι → FockSpace R) :
    ∃ B : ℤ, ∀ i ∈ s, ∀ m : ℤ, m < B → psiEnd (R := R) m (v i) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ hi ↦ by simp at hi⟩
  | insert a s _ ih =>
    obtain ⟨Ba, hBa⟩ := exists_lt_psiEnd_eq_zero (v a)
    obtain ⟨Bs, hBs⟩ := ih
    refine ⟨min Ba Bs, fun i hi m hm ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact hBa m (lt_of_lt_of_le hm (min_le_left _ _))
    · exact hBs i his m (lt_of_lt_of_le hm (min_le_right _ _))

/-- Uniform positive mode-vanishing bound for a finite family `v : ι → FockSpace R` under
`psiStarEnd`. -/
theorem exists_gt_psiStarEnd_eq_zero_finset {ι : Type*} (s : Finset ι)
    (v : ι → FockSpace R) :
    ∃ B : ℤ, ∀ i ∈ s, ∀ m : ℤ, B < m → psiStarEnd (R := R) m (v i) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ hi ↦ by simp at hi⟩
  | insert a s _ ih =>
    obtain ⟨Ba, hBa⟩ := exists_gt_psiStarEnd_eq_zero (v a)
    obtain ⟨Bs, hBs⟩ := ih
    refine ⟨max Ba Bs, fun i hi m hm ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact hBa m (lt_of_le_of_lt (le_max_left _ _) hm)
    · exact hBs i his m (lt_of_le_of_lt (le_max_right _ _) hm)


end ModeCommutation

end Papers.arxiv_2306_00304
