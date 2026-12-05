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

public import Papers.arxiv_2305_09170.OperatorProperties
public import Papers.arxiv_2305_09170.BivariateKrawtchouk
public import Papers.arxiv_2305_09170.UnivariateLimits

import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Multivariate Krawtchouk Difference Operators, Multinomial Measure, and Eigenpolynomials

Formalization of the first half of Section 5 (`\label{sec:newmKra}`, lines 1267–1345) of
Ryu Sasaki, "Multivariate Hahn polynomials and difference equations" (`arXiv:2305.09170v3`) under
standard Lean axioms: Krawtchouk difference operators, degree preservation, mutual
commutativity, multinomial orthogonality measure and symmetry, type-one eigenpolynomials, and
multivariate type-two polynomials.
-/

@[expose] public section
namespace Papers.arxiv_2305_09170

open MvPolynomial Finset
open scoped Polynomial

/-! ### 1. Multivariate Krawtchouk Difference Operators -/
section KrawtchoukOperators

/-- Linear subset exchange operator `∑ j ∈ S, ∑ k ∈ S.erase j, X_j a_k (1 - e^{-∂_j + ∂_k})`. -/
noncomputable def krawtchoukSubsetExchangeOp {n : ℕ} (a : Fin n → ℝ) (S : Finset (Fin n)) :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ where
  toFun p := ∑ j ∈ S, ∑ k ∈ S.erase j, X j * C (a k) * (p - coordShiftExch j k p)
  map_add' p q := by simp only [map_add, ← Finset.sum_add_distrib]
                     exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  map_smul' r p := by
    simp only [smul_eq_C_mul, RingHom.id_apply, map_mul, coordShiftExch_C, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

theorem krawtchoukSubsetExchangeOp_def {n : ℕ} (a : Fin n → ℝ) (S : Finset (Fin n))
    (p : MvPolynomial (Fin n) ℝ) : krawtchoukSubsetExchangeOp a S p =
      ∑ j ∈ S, ∑ k ∈ S.erase j, X j * C (a k) * (p - coordShiftExch j k p) := rfl

@[simp, grind =]
theorem krawtchoukSubsetExchangeOp_apply {n : ℕ} (a : Fin n → ℝ) (S : Finset (Fin n))
    (p : MvPolynomial (Fin n) ℝ) : krawtchoukSubsetExchangeOp a S p =
      ∑ j ∈ S, ∑ k ∈ S.erase j, X j * C (a k) * (p - coordShiftExch j k p) := rfl

@[grind =]
theorem eval_krawtchoukSubsetExchangeOp {n : ℕ} (a : Fin n → ℝ) (S : Finset (Fin n))
    (x : Fin n → ℝ) (p : MvPolynomial (Fin n) ℝ) :
    eval x (krawtchoukSubsetExchangeOp a S p) = ∑ j ∈ S, ∑ k ∈ S.erase j,
      x j * a k * (eval x p - eval (x - Pi.single j 1 + Pi.single k 1) p) := by simp

/-- Birth-death Krawtchouk difference operator `\widetilde{\mathcal H}_{K0}`. -/
noncomputable def krawtchoukBirthDeathDiffOp {n : ℕ} (a : Fin n → ℝ) (N : ℝ) :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ where
  toFun p := ∑ j : Fin n, (C N - totalCoordPoly n) * C (a j) * (p - coordShiftPos j p) +
    ∑ j : Fin n, X j * (p - coordShiftNeg j p)
  map_add' p q := by simp only [map_add, ← Finset.sum_add_distrib]
                     exact Finset.sum_congr rfl fun _ _ ↦ by ring
  map_smul' r p := by
    simp only [smul_eq_C_mul, RingHom.id_apply, map_mul, coordShiftPos_C, coordShiftNeg_C,
      Finset.mul_sum, mul_add]; congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem krawtchoukBirthDeathDiffOp_def {n : ℕ} (a : Fin n → ℝ) (N : ℝ)
    (p : MvPolynomial (Fin n) ℝ) : krawtchoukBirthDeathDiffOp a N p =
      ∑ j : Fin n, (C N - totalCoordPoly n) * C (a j) * (p - coordShiftPos j p) +
        ∑ j : Fin n, X j * (p - coordShiftNeg j p) := rfl

@[simp, grind =]
theorem krawtchoukBirthDeathDiffOp_apply {n : ℕ} (a : Fin n → ℝ) (N : ℝ)
    (p : MvPolynomial (Fin n) ℝ) : krawtchoukBirthDeathDiffOp a N p =
      ∑ j : Fin n, (C N - totalCoordPoly n) * C (a j) * (p - coordShiftPos j p) +
        ∑ j : Fin n, X j * (p - coordShiftNeg j p) := rfl

/-- Factored form `\widetilde{\mathcal H}_{K0}(p) =
\sum_j ((N - |x|)a_j - x_j e^{-\partial_j})(1 - e^{\partial_j}) p`. -/
theorem krawtchoukBirthDeathDiffOp_apply_factored {n : ℕ} (a : Fin n → ℝ) (N : ℝ)
    (p : MvPolynomial (Fin n) ℝ) : krawtchoukBirthDeathDiffOp a N p =
      ∑ j : Fin n, ((C N - totalCoordPoly n) * C (a j) * (p - coordShiftPos j p) -
        X j * coordShiftNeg j (p - coordShiftPos j p)) := by
  rw [krawtchoukBirthDeathDiffOp_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_sub, coordShiftNeg_coordShiftPos]; ring

/-- Nested exchange Krawtchouk operator `\widetilde{\mathcal H}_{Kr}`. -/
noncomputable def krawtchoukMinorDiffOp {n : ℕ} (a : Fin n → ℝ) (r : ℕ) :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ :=
  krawtchoukSubsetExchangeOp a (Finset.univ.filter fun j : Fin n ↦ r ≤ (j : ℕ))

theorem krawtchoukMinorDiffOp_def {n : ℕ} (a : Fin n → ℝ) (r : ℕ) : krawtchoukMinorDiffOp a r =
    krawtchoukSubsetExchangeOp a (Finset.univ.filter fun j : Fin n ↦ r ≤ (j : ℕ)) := rfl

theorem krawtchoukMinorDiffOp_apply {n : ℕ} (a : Fin n → ℝ) (r : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    krawtchoukMinorDiffOp a r p = ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ r ≤ (j : ℕ)),
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ r ≤ (k : ℕ) ∧ k ≠ j),
        X j * C (a k) * (p - coordShiftExch j k p) := by
  rw [krawtchoukMinorDiffOp_def, krawtchoukSubsetExchangeOp_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show (Finset.univ.filter fun k : Fin n ↦ r ≤ (k : ℕ)).erase j =
    Finset.univ.filter (fun k : Fin n ↦ r ≤ (k : ℕ) ∧ k ≠ j) by ext k; simp [and_comm]]

@[simp]
theorem krawtchoukMinorDiffOp_zero {n : ℕ} (a : Fin n → ℝ) :
    krawtchoukMinorDiffOp a 0 = krawtchoukSubsetExchangeOp a Finset.univ := by
  simp [krawtchoukMinorDiffOp_def]

/-- Commuting family of `n` Krawtchouk difference operators indexed by `i : Fin n`. -/
noncomputable def krawtchoukDiffOpFamily {n : ℕ} (a : Fin n → ℝ) (N : ℝ) (i : Fin n) :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ :=
  if (i : ℕ) = 0 then krawtchoukBirthDeathDiffOp a N else krawtchoukMinorDiffOp a ((i : ℕ) - 1)

theorem krawtchoukDiffOpFamily_def {n : ℕ} (a : Fin n → ℝ) (N : ℝ) (i : Fin n) :
    krawtchoukDiffOpFamily a N i = if (i : ℕ) = 0 then krawtchoukBirthDeathDiffOp a N
      else krawtchoukMinorDiffOp a ((i : ℕ) - 1) := rfl

/-- The total Krawtchouk difference operator `\widetilde{\mathcal H}_{KT}`. -/
noncomputable def krawtchoukTotalDiffOp {n : ℕ} (a : Fin n → ℝ) (N : ℝ) :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ :=
  krawtchoukBirthDeathDiffOp a N + krawtchoukMinorDiffOp a 0

theorem krawtchoukTotalDiffOp_def {n : ℕ} (a : Fin n → ℝ) (N : ℝ) :
    krawtchoukTotalDiffOp a N = krawtchoukBirthDeathDiffOp a N + krawtchoukMinorDiffOp a 0 := rfl

@[simp, grind =]
theorem krawtchoukTotalDiffOp_apply {n : ℕ} (a : Fin n → ℝ) (N : ℝ) (p : MvPolynomial (Fin n) ℝ) :
    krawtchoukTotalDiffOp a N p =
      krawtchoukBirthDeathDiffOp a N p + krawtchoukMinorDiffOp a 0 p := rfl

@[grind =]
theorem eval_krawtchoukTotalDiffOp {n : ℕ} (a : Fin n → ℝ) (N : ℝ) (x : Fin n → ℝ)
    (p : MvPolynomial (Fin n) ℝ) : eval x (krawtchoukTotalDiffOp a N p) =
      ∑ j : Fin n, (N - ∑ r : Fin n, x r) * a j * (eval x p - eval (x + Pi.single j 1) p) +
        ∑ j : Fin n, x j * (eval x p - eval (x - Pi.single j 1) p) +
        ∑ j : Fin n, ∑ k ∈ Finset.univ.erase j,
          x j * a k * (eval x p - eval (x - Pi.single j 1 + Pi.single k 1) p) := by
  rw [krawtchoukTotalDiffOp_apply, krawtchoukBirthDeathDiffOp_apply, krawtchoukMinorDiffOp_zero,
    krawtchoukSubsetExchangeOp_apply]; simp [add_assoc]

private lemma totalDegree_neg_k {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    (-p).totalDegree = p.totalDegree :=
  le_antisymm (by rw [← neg_one_smul ℝ p]; exact totalDegree_smul_le _ _)
    (by have h := totalDegree_smul_le (-1 : ℝ) (-p); rwa [neg_one_smul, neg_neg] at h)

private lemma totalDegree_mul_sub_taylor_le_k {n M : ℕ} {q p : MvPolynomial (Fin n) ℝ}
    (hq : q.totalDegree ≤ 1) (hp : p.totalDegree ≤ M) (h : Fin n → ℝ) :
    (q * (p - taylor h p)).totalDegree ≤ M := by
  rw [show p - taylor h p = -fwdDiff h p by rw [fwdDiff_apply, neg_sub]]
  by_cases hp0 : p.totalDegree = 0
  · simp [show fwdDiff h p = 0 by
      simpa using iterate_fwdDiff_eq_zero_of_totalDegree_lt h (k := 1) (p := p) (by omega)]
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_neg_k]; have := totalDegree_fwdDiff_le h p; omega

/-- `krawtchoukTotalDiffOp` preserves `restrictTotalDegree (Fin n) ℝ M`. -/
theorem krawtchoukTotalDiffOp_mem_restrictTotalDegree {n M : ℕ} (a : Fin n → ℝ) (N : ℝ)
    {p : MvPolynomial (Fin n) ℝ} (hp : p ∈ restrictTotalDegree (Fin n) ℝ M) :
    krawtchoukTotalDiffOp a N p ∈ restrictTotalDegree (Fin n) ℝ M := by
  rw [mem_restrictTotalDegree] at hp ⊢
  rw [krawtchoukTotalDiffOp_apply, krawtchoukBirthDeathDiffOp_apply, krawtchoukMinorDiffOp_zero,
    krawtchoukSubsetExchangeOp_apply]
  have htot1 : (totalCoordPoly n).totalDegree ≤ 1 :=
    totalDegree_finsetSum_le fun r _ ↦ by simp [totalDegree_X]
  refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
  · refine totalDegree_finsetSum_le fun j _ ↦ ?_
    rw [coordShiftPos_def, taylorAlgEquiv_apply]; refine totalDegree_mul_sub_taylor_le_k ?_ hp _
    refine (totalDegree_mul _ _).trans ?_; rw [totalDegree_C, add_zero, sub_eq_add_neg]
    exact (totalDegree_add _ _).trans
      (max_le (by rw [totalDegree_C]; exact Nat.zero_le 1) (by rw [totalDegree_neg_k]; exact htot1))
  · exact totalDegree_finsetSum_le fun j _ ↦ by
      rw [coordShiftNeg_def, taylorAlgEquiv_apply]
      exact totalDegree_mul_sub_taylor_le_k (by simp [totalDegree_X]) hp _
  · exact totalDegree_finsetSum_le fun j _ ↦ totalDegree_finsetSum_le fun k _ ↦ by
      rw [coordShiftExch_def, taylorAlgEquiv_apply]
      exact totalDegree_mul_sub_taylor_le_k
        ((totalDegree_mul _ _).trans (by rw [totalDegree_X, totalDegree_C])) hp _

section CommutativityK

private noncomputable def krawtchoukSubsetForwardOp {n : ℕ} (a : Fin n → ℝ) (S : Finset (Fin n)) :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ where
  toFun p := ∑ k ∈ S, C (a k) * coordShiftPos k p
  map_add' p q := by simp only [map_add, mul_add, Finset.sum_add_distrib]
  map_smul' r p := by
    simp only [smul_eq_C_mul, RingHom.id_apply, map_mul, coordShiftPos_C, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sum_erase_swap_k {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    (S : Finset α) (g : α → α → β) :
    ∑ j ∈ S, ∑ k ∈ S.erase j, g j k = ∑ j ∈ S, ∑ k ∈ S.erase j, g k j := by
  simp_rw [← Finset.filter_ne', Finset.sum_filter]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    by_cases h : j = k
    · subst h; simp
    · simp [h, Ne.symm h]

private lemma sum_prod_mul_k {α R : Type*} [CommRing R] (A B : Finset α) (f g : α → R) (p : R) :
    ∑ j ∈ A, ∑ k ∈ B, f j * g k * p = (∑ j ∈ A, f j) * (∑ k ∈ B, g k) * p := by
  rw [Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum, Finset.sum_mul]

private lemma commute_apply_k {n : ℕ} {f g : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ}
    (h : Commute f g) (p : MvPolynomial (Fin n) ℝ) : f (g p) = g (f p) := LinearMap.congr_fun h.eq p

private lemma krawtchoukSubsetExchangeOp_add_fb {n : ℕ} (a : Fin n → ℝ)
    (S : Finset (Fin n)) (p : MvPolynomial (Fin n) ℝ) :
    krawtchoukSubsetExchangeOp a S p + krawtchoukSubsetForwardOp a S (subsetBackwardOp S p) =
      C (∑ k ∈ S, a k) * (subsetCoordPoly S + 1) * p := by
  refine MvPolynomial.funext fun x ↦ ?_
  simp only [map_add, map_mul, eval_krawtchoukSubsetExchangeOp, krawtchoukSubsetForwardOp,
    LinearMap.coe_mk, AddHom.coe_mk, map_sum, eval_C, eval_coordShiftPos, eval_subsetBackwardOp,
    eval_subsetCoordPoly, map_one, mul_sub, Finset.sum_sub_distrib]
  have hfg : ∑ k ∈ S, a k * ∑ j ∈ S, (x + Pi.single (M := fun _ ↦ ℝ) k 1) j *
        eval (x + Pi.single (M := fun _ ↦ ℝ) k 1 - Pi.single j 1) p =
      (∑ k ∈ S, a k * (x k + 1)) * eval x p +
        ∑ j ∈ S, ∑ k ∈ S.erase j, x j * a k * eval (x - Pi.single j 1 + Pi.single k 1) p := by
    have hsp : ∀ k ∈ S, a k * ∑ j ∈ S, (x + Pi.single (M := fun _ ↦ ℝ) k 1) j *
          eval (x + Pi.single (M := fun _ ↦ ℝ) k 1 - Pi.single j 1) p =
        a k * (x k + 1) * eval x p +
          ∑ j ∈ S.erase k, x j * a k * eval (x - Pi.single j 1 + Pi.single k 1) p := fun k hk ↦ by
      rw [← Finset.add_sum_erase S _ hk, mul_add, Finset.mul_sum]; congr 1
      · simp [mul_assoc]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [show x + Pi.single (M := fun _ ↦ ℝ) k 1 - Pi.single j 1 =
          x - Pi.single j 1 + Pi.single k 1 by abel]
        simp [(Finset.mem_erase.mp hj).1]; ring
    rw [Finset.sum_congr rfl hsp, Finset.sum_add_distrib, ← Finset.sum_mul]
    conv_lhs => arg 2; rw [sum_erase_swap_k S (fun k j ↦ x j * a k *
      eval (x - Pi.single (M := fun _ ↦ ℝ) j 1 + Pi.single (M := fun _ ↦ ℝ) k 1) p)]
  have hd : (∑ j ∈ S, ∑ k ∈ S.erase j, x j * a k) + ∑ k ∈ S, a k * (x k + 1) =
      (∑ k ∈ S, a k) * ((∑ k ∈ S, x k) + 1) := by
    have h1 : ∀ j ∈ S, (∑ k ∈ S.erase j, x j * a k) + a j * (x j + 1) =
        x j * (∑ k ∈ S, a k) + a j := fun j hj ↦ by
      rw [mul_add, mul_one, ← add_assoc, add_comm (∑ k ∈ S.erase j, x j * a k),
        mul_comm (a j) (x j), ← Finset.mul_sum, ← mul_add, Finset.add_sum_erase S a hj]
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl h1, Finset.sum_add_distrib,
      ← Finset.sum_mul]; ring
  have h1 : ∑ j ∈ S, ∑ k ∈ S.erase j, x j * a k * eval x p =
      (∑ j ∈ S, ∑ k ∈ S.erase j, x j * a k) * eval x p := by simp_rw [Finset.sum_mul]
  rw [hfg]
  set A := ∑ j ∈ S, ∑ k ∈ S.erase j, x j * a k * eval (x - Pi.single j 1 + Pi.single k 1) p
  rw [show (∑ j ∈ S, ∑ k ∈ S.erase j, x j * a k * eval x p) - A +
      ((∑ k ∈ S, a k * (x k + 1)) * eval x p + A) =
      (∑ j ∈ S, ∑ k ∈ S.erase j, x j * a k * eval x p) +
        (∑ k ∈ S, a k * (x k + 1)) * eval x p by abel,
    h1, ← add_mul, hd]

private lemma krawtchoukSubsetExchangeOp_add_bf {n : ℕ} (a : Fin n → ℝ)
    (S : Finset (Fin n)) (p : MvPolynomial (Fin n) ℝ) :
    krawtchoukSubsetExchangeOp a S p + subsetBackwardOp S (krawtchoukSubsetForwardOp a S p) =
      C (∑ k ∈ S, a k) * subsetCoordPoly S * p := by
  refine MvPolynomial.funext fun x ↦ ?_
  simp only [map_add, map_mul, eval_krawtchoukSubsetExchangeOp, eval_subsetBackwardOp,
    krawtchoukSubsetForwardOp, LinearMap.coe_mk, AddHom.coe_mk, map_sum, eval_C,
    eval_coordShiftPos, eval_subsetCoordPoly, mul_sub, Finset.sum_sub_distrib, ← mul_assoc]
  have hgf : ∑ k ∈ S, ∑ j ∈ S, x j * a k *
        eval (x - Pi.single (M := fun _ ↦ ℝ) j 1 + Pi.single k 1) p =
      (∑ j ∈ S, x j * a j) * eval x p +
        ∑ j ∈ S, ∑ k ∈ S.erase j, x j * a k * eval (x - Pi.single j 1 + Pi.single k 1) p := by
    rw [Finset.sum_comm]
    have hsp : ∀ j ∈ S, ∑ k ∈ S, x j * a k *
          eval (x - Pi.single (M := fun _ ↦ ℝ) j 1 + Pi.single k 1) p =
        x j * a j * eval x p +
          ∑ k ∈ S.erase j, x j * a k * eval (x - Pi.single j 1 + Pi.single k 1) p := fun j hj ↦ by
      rw [← Finset.add_sum_erase S _ hj]; simp
    rw [Finset.sum_congr rfl hsp, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hd : (∑ j ∈ S, ∑ k ∈ S.erase j, x j * a k) + ∑ j ∈ S, x j * a j =
      (∑ k ∈ S, a k) * ∑ k ∈ S, x k := by
    rw [← Finset.sum_add_distrib]
    have h1 : ∀ j ∈ S, (∑ k ∈ S.erase j, x j * a k) + x j * a j = x j * ∑ k ∈ S, a k :=
      fun j hj ↦ by rw [add_comm, ← Finset.mul_sum, ← mul_add, Finset.add_sum_erase S a hj]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_mul]; ring
  have h1 : ∑ j ∈ S, ∑ k ∈ S.erase j, x j * a k * eval x p =
      (∑ j ∈ S, ∑ k ∈ S.erase j, x j * a k) * eval x p := by simp_rw [Finset.sum_mul]
  rw [hgf]
  set B := ∑ j ∈ S, ∑ k ∈ S.erase j, x j * a k * eval (x - Pi.single j 1 + Pi.single k 1) p
  rw [show (∑ j ∈ S, ∑ k ∈ S.erase j, x j * a k * eval x p) - B +
      ((∑ j ∈ S, x j * a j) * eval x p + B) =
      (∑ j ∈ S, ∑ k ∈ S.erase j, x j * a k * eval x p) + (∑ j ∈ S, x j * a j) * eval x p by abel,
    h1, ← add_mul, hd]

private lemma commute_krawtchoukSubsetForwardOp_exchange {n : ℕ} (a : Fin n → ℝ)
    (S : Finset (Fin n)) :
    Commute (krawtchoukSubsetForwardOp a S) (krawtchoukSubsetExchangeOp a S) := by
  refine LinearMap.ext fun p ↦ ?_; simp only [mul_apply_eq_comp]
  have h1 := krawtchoukSubsetExchangeOp_add_fb a S (krawtchoukSubsetForwardOp a S p)
  have h2 := congrArg (krawtchoukSubsetForwardOp a S) (krawtchoukSubsetExchangeOp_add_bf a S p)
  have hmulS : ∀ q, krawtchoukSubsetForwardOp a S (subsetCoordPoly S * q) =
      (subsetCoordPoly S + 1) * krawtchoukSubsetForwardOp a S q := fun q ↦ by
    simp only [krawtchoukSubsetForwardOp, LinearMap.coe_mk, AddHom.coe_mk, map_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k hk ↦ by rw [coordShiftPos_subsetCoordPoly_of_mem hk]; ring
  have hmulC : ∀ (c : ℝ) q, krawtchoukSubsetForwardOp a S (C c * q) =
      C c * krawtchoukSubsetForwardOp a S q := fun c q ↦ by
    simpa [smul_eq_C_mul] using (krawtchoukSubsetForwardOp a S).map_smul c q
  rw [map_add, mul_assoc, hmulC, hmulS, ← mul_assoc] at h2
  exact (eq_sub_of_add_eq h2).trans (eq_sub_of_add_eq h1).symm

private lemma commute_subsetBackwardOp_krawtchoukExchange {n : ℕ} (a : Fin n → ℝ)
    (S : Finset (Fin n)) :
    Commute (subsetBackwardOp S) (krawtchoukSubsetExchangeOp a S) := by
  refine LinearMap.ext fun p ↦ ?_; simp only [mul_apply_eq_comp]
  have h1 := krawtchoukSubsetExchangeOp_add_bf a S (subsetBackwardOp S p)
  have h2 := congrArg (subsetBackwardOp S) (krawtchoukSubsetExchangeOp_add_fb a S p)
  have hmulC : ∀ (c : ℝ) q, subsetBackwardOp S (C c * q) = C c * subsetBackwardOp S q :=
    fun c q ↦ by simpa [smul_eq_C_mul] using (subsetBackwardOp S).map_smul c q
  rw [map_add, mul_assoc, hmulC,
    show (subsetCoordPoly S + 1) * p = subsetCoordPoly S * p + p by rw [add_mul, one_mul],
    map_add, subsetBackwardOp_mul_subsetCoordPoly] at h2
  rw [eq_sub_of_add_eq h2, eq_sub_of_add_eq h1]
  congr 1; rw [mul_assoc, sub_mul, one_mul, sub_add_cancel]

private lemma krawtchoukSubsetExchangeOp_mul_inv {n : ℕ} (a : Fin n → ℝ)
    (S : Finset (Fin n)) {q : MvPolynomial (Fin n) ℝ}
    (hq : ∀ j ∈ S, ∀ k ∈ S.erase j, coordShiftExch j k q = q) (p : MvPolynomial (Fin n) ℝ) :
    krawtchoukSubsetExchangeOp a S (q * p) = q * krawtchoukSubsetExchangeOp a S p := by
  simp only [krawtchoukSubsetExchangeOp_apply, map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun k hk ↦ by rw [hq j hj k hk]; ring

private lemma krawtchoukSubsetExchangeOp_taylor_eq_zero {n : ℕ} (a : Fin n → ℝ)
    (S : Finset (Fin n)) {v : Fin n → ℝ} (hv : ∀ j ∈ S, v j = 0) (p : MvPolynomial (Fin n) ℝ) :
    krawtchoukSubsetExchangeOp a S (taylorAlgEquiv v p) =
      taylorAlgEquiv v (krawtchoukSubsetExchangeOp a S p) := by
  simp only [krawtchoukSubsetExchangeOp_apply, map_sum, map_mul, map_sub, taylorAlgEquiv_apply,
    taylor_X, taylor_C]
  refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  have hcomm : coordShiftExch j k (taylor v p) = taylor v (coordShiftExch j k p) := by
    simp only [coordShiftExch_def, taylorAlgEquiv_apply, taylor_taylor, add_comm]
  rw [hv j hj, map_zero, add_zero, hcomm]

private lemma commute_krawtchoukSubsetForwardOp_disjoint {n : ℕ} (a : Fin n → ℝ)
    {D S : Finset (Fin n)} (hDS : Disjoint D S) :
    Commute (krawtchoukSubsetForwardOp a D) (krawtchoukSubsetExchangeOp a S) := by
  refine LinearMap.ext fun p ↦ ?_
  simp only [mul_apply_eq_comp, krawtchoukSubsetForwardOp, LinearMap.coe_mk, AddHom.coe_mk,
    map_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmS : m ∉ S := Finset.disjoint_left.mp hDS hm
  rw [krawtchoukSubsetExchangeOp_mul_inv a S (fun _ _ _ _ ↦ by simp), coordShiftPos_def]
  exact congrArg (C (a m) * ·) (krawtchoukSubsetExchangeOp_taylor_eq_zero a S
    (fun j hj ↦ Pi.single_eq_of_ne (M := fun _ ↦ ℝ) (fun h : j = m ↦ hmS (h ▸ hj)) (1 : ℝ)) p).symm

private lemma commute_subsetBackwardOp_krawtchoukExchange_disjoint {n : ℕ} (a : Fin n → ℝ)
    {D S : Finset (Fin n)} (hDS : Disjoint D S) :
    Commute (subsetBackwardOp D) (krawtchoukSubsetExchangeOp a S) := by
  refine LinearMap.ext fun p ↦ ?_
  simp only [mul_apply_eq_comp, subsetBackwardOp_apply, map_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmS : m ∉ S := Finset.disjoint_left.mp hDS hm
  rw [krawtchoukSubsetExchangeOp_mul_inv a S (fun j hj k hk ↦ by
      simp [show m ≠ j from fun h ↦ hmS (h ▸ hj),
        show m ≠ k from fun h ↦ hmS (h ▸ Finset.mem_of_mem_erase hk)]), coordShiftNeg_def]
  exact congrArg (X m * ·) (krawtchoukSubsetExchangeOp_taylor_eq_zero a S
    (fun j hj ↦ Pi.single_eq_of_ne (M := fun _ ↦ ℝ) (fun h : j = m ↦ hmS (h ▸ hj)) (-1 : ℝ)) p).symm

private lemma commute_krawtchoukSubsetExchangeOp_of_subset {n : ℕ} (a : Fin n → ℝ)
    {S T : Finset (Fin n)} (hST : S ⊆ T) :
    Commute (krawtchoukSubsetExchangeOp a T) (krawtchoukSubsetExchangeOp a S) := by
  let D := T \ S; have hDS : Disjoint D S := Finset.sdiff_disjoint
  have hHD : Commute (krawtchoukSubsetExchangeOp a D) (krawtchoukSubsetExchangeOp a S) := by
    refine LinearMap.ext fun p ↦ ?_
    simp only [mul_apply_eq_comp, krawtchoukSubsetExchangeOp_apply (S := D), map_sum]
    refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun l hl ↦ ?_
    have hmS : m ∉ S := Finset.disjoint_left.mp hDS hm
    have hlS : l ∉ S := Finset.disjoint_left.mp hDS (Finset.mem_of_mem_erase hl)
    rw [krawtchoukSubsetExchangeOp_mul_inv a S (fun j hj k hk ↦ by
        simp [show m ≠ j from fun h ↦ hmS (h ▸ hj),
          show m ≠ k from fun h ↦ hmS (h ▸ Finset.mem_of_mem_erase hk)]),
      map_sub, coordShiftExch_def]
    congr 1; refine congrArg (krawtchoukSubsetExchangeOp a S p - ·) ?_
    exact (krawtchoukSubsetExchangeOp_taylor_eq_zero a S (fun j hj ↦ by
      simp [Pi.sub_apply,
        Pi.single_eq_of_ne (M := fun _ ↦ ℝ) (fun h : j = l ↦ hlS (h ▸ hj)) (1 : ℝ),
        Pi.single_eq_of_ne (M := fun _ ↦ ℝ) (fun h : j = m ↦ hmS (h ▸ hj)) (1 : ℝ)]) p).symm
  have hunion : ∀ q, krawtchoukSubsetExchangeOp a (D ∪ S) q =
      krawtchoukSubsetExchangeOp a D q + krawtchoukSubsetExchangeOp a S q +
        C (∑ k ∈ S, a k) * subsetCoordPoly D * q + C (∑ k ∈ D, a k) * subsetCoordPoly S * q -
        subsetBackwardOp D (krawtchoukSubsetForwardOp a S q) -
        krawtchoukSubsetForwardOp a D (subsetBackwardOp S q) := by
    intro q; refine MvPolynomial.funext fun x ↦ ?_
    simp only [map_sub, map_add, map_mul, eval_krawtchoukSubsetExchangeOp, Finset.sum_union hDS,
      eval_C, eval_subsetCoordPoly, eval_subsetBackwardOp, krawtchoukSubsetForwardOp,
      LinearMap.coe_mk, AddHom.coe_mk, map_sum, eval_coordShiftPos]
    have he1 : ∀ j ∈ D, (∑ k ∈ (D ∪ S).erase j, x j * a k *
          (eval x q - eval (x - Pi.single j 1 + Pi.single k 1) q)) =
        (∑ k ∈ D.erase j, x j * a k * (eval x q - eval (x - Pi.single j 1 + Pi.single k 1) q)) +
          ∑ k ∈ S, x j * a k * (eval x q - eval (x - Pi.single j 1 + Pi.single k 1) q) :=
      fun j hj ↦ by
        have her : (D ∪ S).erase j = D.erase j ∪ S := by
          ext k; by_cases hkj : k = j <;> simp [hkj, Finset.disjoint_left.mp hDS hj]
        rw [her, Finset.sum_union (hDS.mono_left (Finset.erase_subset ..))]
    have he2 : ∀ j ∈ S, (∑ k ∈ (D ∪ S).erase j, x j * a k *
          (eval x q - eval (x - Pi.single j 1 + Pi.single k 1) q)) =
        (∑ k ∈ D, x j * a k * (eval x q - eval (x - Pi.single j 1 + Pi.single k 1) q)) +
          ∑ k ∈ S.erase j, x j * a k * (eval x q - eval (x - Pi.single j 1 + Pi.single k 1) q) :=
      fun j hj ↦ by
        have her : (D ∪ S).erase j = D ∪ S.erase j := by
          ext k; by_cases hkj : k = j <;> simp [hkj, Finset.disjoint_right.mp hDS hj]
        rw [her, Finset.sum_union (hDS.mono_right (Finset.erase_subset ..))]
    rw [Finset.sum_congr rfl he1, Finset.sum_congr rfl he2, Finset.sum_add_distrib,
      Finset.sum_add_distrib]
    have hc1 : ∑ j ∈ D, ∑ k ∈ S, x j * a k *
          (eval x q - eval (x - Pi.single j 1 + Pi.single k 1) q) =
        (∑ j ∈ D, x j) * (∑ k ∈ S, a k) * eval x q -
          ∑ k ∈ S, ∑ j ∈ D, x j * a k * eval (x - Pi.single j 1 + Pi.single k 1) q := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      conv_lhs => rw [sum_prod_mul_k D S x a]
      congr 1; rw [Finset.sum_comm]
    have hc2 : ∑ j ∈ S, ∑ k ∈ D, x j * a k *
          (eval x q - eval (x - Pi.single j 1 + Pi.single k 1) q) =
        (∑ j ∈ S, x j) * (∑ k ∈ D, a k) * eval x q -
          ∑ k ∈ D, a k * ∑ j ∈ S, (x + Pi.single (M := fun _ ↦ ℝ) k 1) j *
            eval (x + Pi.single (M := fun _ ↦ ℝ) k 1 - Pi.single j 1) q := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      conv_lhs => rw [sum_prod_mul_k S D x a]
      congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hsh : x + Pi.single (M := fun _ ↦ ℝ) k 1 - Pi.single j 1 =
          x - Pi.single j 1 + Pi.single k 1 := by abel
      simp [show j ≠ k from fun h ↦ Finset.disjoint_left.mp hDS hk (h ▸ hj), hsh]; ring
    set ex := eval x q
    rw [hc1, hc2]; simp only [mul_sub, Finset.sum_sub_distrib, ← mul_assoc]; ring
  have hmulD : ∀ q, krawtchoukSubsetExchangeOp a S (subsetCoordPoly D * q) =
      subsetCoordPoly D * krawtchoukSubsetExchangeOp a S q := fun q ↦
    krawtchoukSubsetExchangeOp_mul_inv a S (fun j hj k hk ↦
      coordShiftExch_subsetCoordPoly_of_notMem (Finset.disjoint_right.mp hDS hj)
        (Finset.disjoint_right.mp hDS (Finset.mem_of_mem_erase hk))) q
  have hmulS : ∀ q, krawtchoukSubsetExchangeOp a S (subsetCoordPoly S * q) =
      subsetCoordPoly S * krawtchoukSubsetExchangeOp a S q := fun q ↦
    krawtchoukSubsetExchangeOp_mul_inv a S (fun j hj k hk ↦
      coordShiftExch_subsetCoordPoly_of_mem hj (Finset.mem_of_mem_erase hk)) q
  have hmulC : ∀ (c : ℝ) q, krawtchoukSubsetExchangeOp a S (C c * q) =
      C c * krawtchoukSubsetExchangeOp a S q := fun c q ↦ by
    simpa [smul_eq_C_mul] using (krawtchoukSubsetExchangeOp a S).map_smul c q
  refine LinearMap.ext fun p ↦ ?_; simp only [mul_apply_eq_comp]
  rw [← Finset.sdiff_union_of_subset hST, hunion p, hunion (krawtchoukSubsetExchangeOp a S p)]
  simp only [map_sub, map_add, mul_assoc, hmulC, hmulD, hmulS]
  rw [commute_apply_k hHD p, commute_apply_k (commute_krawtchoukSubsetForwardOp_exchange a S) p,
    commute_apply_k (commute_subsetBackwardOp_krawtchoukExchange_disjoint a hDS)
      (krawtchoukSubsetForwardOp a S p),
    commute_apply_k (commute_subsetBackwardOp_krawtchoukExchange a S) p,
    commute_apply_k (commute_krawtchoukSubsetForwardOp_disjoint a hDS) (subsetBackwardOp S p)]

private lemma commute_krawtchoukBirthDeath_minor {n : ℕ} (a : Fin n → ℝ) (N : ℝ) (r : ℕ) :
    Commute (krawtchoukBirthDeathDiffOp a N) (krawtchoukMinorDiffOp a r) := by
  let S : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ r ≤ (j : ℕ)
  have hsplit : ∀ p, krawtchoukBirthDeathDiffOp a N p =
      ((C N - totalCoordPoly n) * C (∑ j : Fin n, a j) + totalCoordPoly n) * p -
        (C N - totalCoordPoly n) *
          (krawtchoukSubsetForwardOp a Sᶜ p + krawtchoukSubsetForwardOp a S p) -
        (subsetBackwardOp Sᶜ p + subsetBackwardOp S p) := fun p ↦ by
    rw [krawtchoukBirthDeathDiffOp_apply]
    have hF : krawtchoukSubsetForwardOp a Sᶜ p + krawtchoukSubsetForwardOp a S p =
        ∑ j : Fin n, C (a j) * coordShiftPos j p := by
      simp only [krawtchoukSubsetForwardOp, LinearMap.coe_mk, AddHom.coe_mk, add_comm,
        S.sum_add_sum_compl]
    have hG : subsetBackwardOp Sᶜ p + subsetBackwardOp S p =
        ∑ j : Fin n, X j * coordShiftNeg j p := by
      simp only [subsetBackwardOp_apply, add_comm, S.sum_add_sum_compl]
    have h1 : ∑ j : Fin n, (C N - totalCoordPoly n) * C (a j) * (p - coordShiftPos j p) =
        (C N - totalCoordPoly n) * C (∑ j : Fin n, a j) * p -
          (C N - totalCoordPoly n) * ∑ j : Fin n, C (a j) * coordShiftPos j p := by
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, map_sum, Finset.sum_mul,
        mul_assoc]
    have h2 : ∑ j : Fin n, X j * (p - coordShiftNeg j p) =
        totalCoordPoly n * p - ∑ j : Fin n, X j * coordShiftNeg j p := by
      simp only [mul_sub, Finset.sum_sub_distrib, totalCoordPoly_def, Finset.sum_mul]
    rw [hF, hG, h1, h2]; ring
  have hdisj : Disjoint Sᶜ S :=
    Finset.disjoint_left.mpr fun j hjc hj ↦ (Finset.mem_compl.mp hjc) hj
  have hFc := commute_krawtchoukSubsetForwardOp_disjoint a hdisj
  have hGc := commute_subsetBackwardOp_krawtchoukExchange_disjoint a hdisj
  have hinv1 : ∀ r' : MvPolynomial (Fin n) ℝ, krawtchoukSubsetExchangeOp a S
      (((C N - totalCoordPoly n) * C (∑ j : Fin n, a j) + totalCoordPoly n) * r') =
    ((C N - totalCoordPoly n) * C (∑ j : Fin n, a j) + totalCoordPoly n) *
      krawtchoukSubsetExchangeOp a S r' :=
    fun r' ↦ krawtchoukSubsetExchangeOp_mul_inv a S (fun _ _ _ _ ↦ by simp) r'
  have hinv2 : ∀ r' : MvPolynomial (Fin n) ℝ,
      krawtchoukSubsetExchangeOp a S ((C N - totalCoordPoly n) * r') =
    (C N - totalCoordPoly n) * krawtchoukSubsetExchangeOp a S r' :=
    fun r' ↦ krawtchoukSubsetExchangeOp_mul_inv a S (fun _ _ _ _ ↦ by simp) r'
  refine LinearMap.ext fun p ↦ ?_; simp only [mul_apply_eq_comp]
  rw [hsplit p, hsplit (krawtchoukMinorDiffOp a r p), krawtchoukMinorDiffOp_def,
    show (Finset.univ.filter fun j : Fin n ↦ r ≤ (j : ℕ)) = S from rfl]
  simp only [map_sub, map_add, hinv1, hinv2,
    commute_apply_k hFc p, commute_apply_k (commute_krawtchoukSubsetForwardOp_exchange a S) p,
    commute_apply_k hGc p, commute_apply_k (commute_subsetBackwardOp_krawtchoukExchange a S) p]

/-- Any two nested Krawtchouk minor exchange operators commute. -/
theorem commute_krawtchoukMinorDiffOp {n : ℕ} (a : Fin n → ℝ) (r s : ℕ) :
    Commute (krawtchoukMinorDiffOp a r) (krawtchoukMinorDiffOp a s) := by
  rw [krawtchoukMinorDiffOp_def, krawtchoukMinorDiffOp_def]
  rcases le_total r s with hrs | hsr
  · exact commute_krawtchoukSubsetExchangeOp_of_subset a fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hrs.trans hj
  · exact (commute_krawtchoukSubsetExchangeOp_of_subset a fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hsr.trans hj).symm

/-- All operators in `krawtchoukDiffOpFamily` mutually commute. -/
theorem commute_krawtchoukDiffOpFamily {n : ℕ} (a : Fin n → ℝ) (N : ℝ) (i j : Fin n) :
    Commute (krawtchoukDiffOpFamily a N i) (krawtchoukDiffOpFamily a N j) := by
  rw [krawtchoukDiffOpFamily_def, krawtchoukDiffOpFamily_def]; split_ifs
  · exact Commute.refl _
  · exact commute_krawtchoukBirthDeath_minor a N _
  · exact (commute_krawtchoukBirthDeath_minor a N _).symm
  · exact commute_krawtchoukMinorDiffOp a _ _

/-- The total Krawtchouk difference operator commutes with every operator in
`krawtchoukDiffOpFamily`. -/
theorem commute_krawtchoukTotalDiffOp_krawtchoukDiffOpFamily {n : ℕ} (a : Fin n → ℝ) (N : ℝ)
    (i : Fin n) : Commute (krawtchoukTotalDiffOp a N) (krawtchoukDiffOpFamily a N i) := by
  rw [krawtchoukTotalDiffOp_def, krawtchoukDiffOpFamily_def]; refine Commute.add_left ?_ ?_
  · split_ifs <;> [exact Commute.refl _; exact commute_krawtchoukBirthDeath_minor a N _]
  · split_ifs <;> [exact (commute_krawtchoukBirthDeath_minor a N 0).symm;
      exact commute_krawtchoukMinorDiffOp a 0 _]

end CommutativityK
end KrawtchoukOperators

/-! ### 2. Multinomial Orthogonality Measure and Weighted Inner Product -/

section MultinomialMeasure

private def simplexLatticeSuccEquivK (n N : ℕ) :
    SimplexLattice (n + 1) N ≃ Σ k : Fin (N + 1), SimplexLattice n (N - k.1) where
  toFun x :=
    have hsum : x.1 0 + ∑ i : Fin n, x.1 i.succ ≤ N := by
      simpa [Fin.sum_univ_succ] using mem_simplexLattice.mp x.2
    ⟨⟨x.1 0, Nat.lt_succ_of_le (Nat.le_of_add_right_le hsum)⟩,
      ⟨Fin.tail x.1, mem_simplexLattice.mpr (by change ∑ i : Fin n, x.1 i.succ ≤ N - x.1 0; omega)⟩⟩
  invFun p := ⟨Fin.cons p.1.1 p.2.1, mem_simplexLattice.mpr (by
    rw [Fin.sum_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ]
    have hp1 : p.1.1 ≤ N := Nat.lt_succ_iff.mp p.1.2
    have hp2 : ∑ i : Fin n, p.2.1 i ≤ N - p.1.1 := mem_simplexLattice.mp p.2.2; omega)⟩
  left_inv x := Subtype.ext (Fin.cons_self_tail x.1)
  right_inv := fun ⟨⟨k, hk⟩, ⟨y, hy⟩⟩ ↦
    Sigma.ext (Fin.ext (by simp)) ((Subtype.heq_iff_coe_eq (fun _ ↦ by simp)).mpr (by ext _; simp))

/-- Increment coordinate `j` by `1` on `SimplexLattice n N` when `∑ i, x.1 i < N`. -/
def stepPosLatticeK {n N : ℕ} (x : SimplexLattice n N) (hx : ∑ i, x.1 i < N) (j : Fin n) :
    SimplexLattice n N :=
  ⟨x.1 + (Pi.single j 1 : Fin n → ℕ), by
    rw [mem_simplexLattice, show ∑ i, (x.1 + (Pi.single j 1 : Fin n → ℕ)) i =
      ∑ i, x.1 i + 1 by simp [sum_add_distrib, sum_pi_single']]; omega⟩

private def stepNegAt {n N : ℕ} (x : SimplexLattice n N) (j : Fin n) : SimplexLattice n N :=
  ⟨x.1 - (Pi.single j 1 : Fin n → ℕ), mem_simplexLattice.mpr
    ((sum_le_sum fun _ _ ↦ Nat.sub_le _ _).trans (mem_simplexLattice.mp x.2))⟩

/-- Coordinate sum invariance under exchanging one unit from `j` to `k`. -/
lemma sum_stepExchAt_fn {n : ℕ} (v : Fin n → ℕ) {j k : Fin n} (hjk : j ≠ k) (hj : 0 < v j) :
    ∑ i, (v - (Pi.single j 1 : Fin n → ℕ) + (Pi.single k 1 : Fin n → ℕ)) i = ∑ i, v i := by
  rw [← sum_erase_add univ _ (mem_univ j), ← sum_erase_add univ _ (mem_univ j)]
  have hk_er : k ∈ univ.erase j := mem_erase.mpr ⟨hjk.symm, mem_univ k⟩
  rw [← sum_erase_add (univ.erase j) _ hk_er, ← sum_erase_add (univ.erase j) _ hk_er]
  have hrest : ∑ i ∈ (univ.erase j).erase k,
      (v - (Pi.single j 1 : Fin n → ℕ) + (Pi.single k 1 : Fin n → ℕ)) i =
      ∑ i ∈ (univ.erase j).erase k, v i :=
    sum_congr rfl fun i hi ↦ by simp [(mem_erase.mp hi).1, (mem_erase.mp (mem_erase.mp hi).2).1]
  rw [hrest]; simp [hjk, hjk.symm]; omega

/-- Exchange step `x - e_j + e_k` on `SimplexLattice n N` when `j ≠ k` and `0 < x_j`. -/
def stepExchAt {n N : ℕ} (x : SimplexLattice n N) {j k : Fin n}
    (hjk : j ≠ k) (hj : 0 < x.1 j) : SimplexLattice n N :=
  ⟨x.1 - (Pi.single j 1 : Fin n → ℕ) + (Pi.single k 1 : Fin n → ℕ),
    mem_simplexLattice.mpr ((sum_stepExchAt_fn x.1 hjk hj).le.trans (mem_simplexLattice.mp x.2))⟩

private lemma stepExchAt_symm {n N : ℕ} {x : SimplexLattice n N} {j k : Fin n}
    (hjk : j ≠ k) (hj : 0 < x.1 j) :
    stepExchAt (stepExchAt x hjk hj) hjk.symm (by simp [stepExchAt, hjk.symm]) = x := by
  ext r; by_cases hrj : r = j
  · subst hrj; simp [stepExchAt, hjk]; omega
  · by_cases hrk : r = k
    · subst hrk; simp only [stepExchAt, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne hjk.symm, Nat.sub_zero, add_zero, Nat.add_sub_cancel]
    · simp [stepExchAt, hrj, hrk]

private lemma stepExchAt_inj {n N : ℕ} {x₁ x₂ : SimplexLattice n N} {j k : Fin n}
    (hjk : j ≠ k) (h₁ : 0 < x₁.1 j) (h₂ : 0 < x₂.1 j)
    (heq : stepExchAt x₁ hjk h₁ = stepExchAt x₂ hjk h₂) : x₁ = x₂ := by
  ext r; have hr := congrArg (fun z : SimplexLattice n N ↦ z.1 r) heq
  by_cases hrj : r = j
  · subst hrj; simp [stepExchAt, hjk] at hr; omega
  · by_cases hrk : r = k
    · subst hrk; simp [stepExchAt, hjk.symm] at hr; omega
    · simp only [stepExchAt, Pi.add_apply, Pi.sub_apply, Pi.single_eq_of_ne hrj,
        Pi.single_eq_of_ne hrk, Nat.sub_zero, add_zero] at hr; exact hr

private noncomputable def multinomialTerm {n : ℕ} (a : Fin n → ℝ) (N : ℕ) (x : Fin n → ℕ) : ℝ :=
  (∏ i : Fin n, a i ^ x i) /
    ((∏ i : Fin n, ((x i).factorial : ℝ)) * ((N - ∑ i : Fin n, x i).factorial : ℝ))

private lemma sum_multinomialTerm (n : ℕ) (a : Fin n → ℝ) (N : ℕ) :
    ∑ x : SimplexLattice n N, multinomialTerm a N x.1 =
      (1 + ∑ i : Fin n, a i) ^ N / (N.factorial : ℝ) := by
  induction n generalizing N with
  | zero =>
    let : Unique (SimplexLattice 0 N) :=
      { default := ⟨0, zero_mem_simplexLattice 0 N⟩
        uniq := fun _ ↦ Subtype.ext (Subsingleton.elim _ _) }
    rw [Fintype.sum_unique]; simp [multinomialTerm]
  | succ n ih =>
    rw [(Equiv.sum_comp (simplexLatticeSuccEquivK n N).symm
      (fun x : SimplexLattice (n + 1) N ↦ multinomialTerm a N x.1)).symm, Fintype.sum_sigma]
    have hstep : ∀ k : Fin (N + 1), ∑ y : SimplexLattice n (N - k.1),
          multinomialTerm a N ((simplexLatticeSuccEquivK n N).symm ⟨k, y⟩).1 =
        (a 0 ^ k.1 / (k.1.factorial : ℝ)) *
          ((1 + ∑ i : Fin n, Fin.tail a i) ^ (N - k.1) / ((N - k.1).factorial : ℝ)) := fun k ↦ by
      have hterm : ∀ y : SimplexLattice n (N - k.1),
          multinomialTerm a N ((simplexLatticeSuccEquivK n N).symm ⟨k, y⟩).1 =
            (a 0 ^ k.1 / (k.1.factorial : ℝ)) *
              multinomialTerm (Fin.tail a) (N - k.1) y.1 := fun y ↦ by
        simp only [simplexLatticeSuccEquivK, Equiv.coe_fn_symm_mk, multinomialTerm,
          Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
        rw [show N - (k.1 + ∑ i : Fin n, y.1 i) = N - k.1 - ∑ i : Fin n, y.1 i by omega]
        change (a 0 ^ k.1 * ∏ i : Fin n, Fin.tail a i ^ y.1 i) /
          (((k.1.factorial : ℝ) * ∏ i : Fin n, ((y.1 i).factorial : ℝ)) *
            ((N - k.1 - ∑ i : Fin n, y.1 i).factorial : ℝ)) = _; ring
      simp_rw [hterm, ← mul_sum, ih]
    simp_rw [hstep]
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (a 0 ^ k / (k.factorial : ℝ)) *
        ((1 + ∑ i : Fin n, Fin.tail a i) ^ (N - k) / ((N - k).factorial : ℝ))) (N + 1)]
    have hchoose : ∀ k ∈ range (N + 1), (a 0 ^ k / (k.factorial : ℝ)) *
          ((1 + ∑ i : Fin n, Fin.tail a i) ^ (N - k) / ((N - k).factorial : ℝ)) =
        (a 0 ^ k * (1 + ∑ i : Fin n, Fin.tail a i) ^ (N - k) * (N.choose k : ℝ)) /
          (N.factorial : ℝ) := fun k hk ↦ by
      have hcast :
          ((N.choose k * k.factorial * (N - k).factorial : ℕ) : ℝ) = (N.factorial : ℝ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.lt_succ_iff.mp (mem_range.mp hk))
      push_cast at hcast
      rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero (Nat.cast_ne_zero.mpr k.factorial_ne_zero)
          (Nat.cast_ne_zero.mpr (N - k).factorial_ne_zero))
        (Nat.cast_ne_zero.mpr N.factorial_ne_zero)]
      linear_combination -a 0 ^ k * (1 + ∑ i : Fin n, Fin.tail a i) ^ (N - k) * hcast
    rw [sum_congr rfl hchoose, ← sum_div, ← add_pow]
    exact congrArg (fun s ↦ (s ^ N) / (N.factorial : ℝ))
      (by rw [Fin.sum_univ_succ]; dsimp [Fin.tail]; ring)

/-- The multinomial distribution `W_K(x; a, N)` on `SimplexLattice n N`. -/
noncomputable def multinomialSimplexWeight {n : ℕ} (a : Fin n → ℝ) (N : ℕ)
    (x : SimplexLattice n N) : ℝ :=
  ((N.factorial : ℝ) /
      ((∏ i : Fin n, ((x.1 i).factorial : ℝ)) * ((N - ∑ i : Fin n, x.1 i).factorial : ℝ))) *
    ((∏ i : Fin n, a i ^ x.1 i) / (1 + ∑ i : Fin n, a i) ^ N)

theorem multinomialSimplexWeight_def {n : ℕ} (a : Fin n → ℝ) (N : ℕ) (x : SimplexLattice n N) :
    multinomialSimplexWeight a N x = ((N.factorial : ℝ) /
      ((∏ i : Fin n, ((x.1 i).factorial : ℝ)) * ((N - ∑ i : Fin n, x.1 i).factorial : ℝ))) *
    ((∏ i : Fin n, a i ^ x.1 i) / (1 + ∑ i : Fin n, a i) ^ N) := rfl

/-- Positivity of `multinomialSimplexWeight a N x` for positive parameters `a i > 0`. -/
theorem multinomialSimplexWeight_pos {n : ℕ} {a : Fin n → ℝ} {N : ℕ} (ha : ∀ i, 0 < a i)
    (x : SimplexLattice n N) : 0 < multinomialSimplexWeight a N x := by
  have h1a : 0 < 1 + ∑ i : Fin n, a i := by
    have hs : 0 ≤ ∑ i : Fin n, a i := sum_nonneg fun i _ ↦ (ha i).le; linarith
  exact mul_pos (div_pos (Nat.cast_pos.mpr N.factorial_pos)
      (mul_pos (prod_pos fun i _ ↦ Nat.cast_pos.mpr (x.1 i).factorial_pos)
        (Nat.cast_pos.mpr (N - ∑ i : Fin n, x.1 i).factorial_pos)))
    (div_pos (prod_pos fun i _ ↦ pow_pos (ha i) _) (pow_pos h1a N))

/-- Normalization of the multinomial distribution: `∑ x : SimplexLattice n N, W_K(x; a, N) = 1`. -/
theorem sum_multinomialSimplexWeight_eq_one {n : ℕ} {a : Fin n → ℝ} (N : ℕ)
    (ha : ∀ i, 0 < a i) : ∑ x : SimplexLattice n N, multinomialSimplexWeight a N x = 1 := by
  have h1a : 0 < 1 + ∑ i : Fin n, a i := by
    have hs : 0 ≤ ∑ i : Fin n, a i := sum_nonneg fun i _ ↦ (ha i).le; linarith
  have hterm : ∀ x : SimplexLattice n N, multinomialSimplexWeight a N x =
      ((N.factorial : ℝ) / (1 + ∑ i : Fin n, a i) ^ N) * multinomialTerm a N x.1 :=
    fun x ↦ by simp only [multinomialSimplexWeight_def, multinomialTerm]; ring
  simp_rw [hterm, ← mul_sum, sum_multinomialTerm]
  rw [div_mul_div_cancel₀ (pow_ne_zero N h1a.ne'),
    div_self (Nat.cast_ne_zero.mpr N.factorial_ne_zero)]

/-- Birth-death detailed balance `(N - |x|) a_j W_K(x) = (x_j + 1) W_K(x + e_j)`. -/
theorem multinomialSimplexWeight_detailed_balance_bd {n : ℕ} (a : Fin n → ℝ) {N : ℕ}
    {x : SimplexLattice n N} (hx : ∑ i, x.1 i < N) (j : Fin n) :
    ((N : ℝ) - ∑ i, (x.1 i : ℝ)) * a j * multinomialSimplexWeight a N x =
      ((x.1 j : ℝ) + 1) * multinomialSimplexWeight a N (stepPosLatticeK x hx j) := by
  set x' := stepPosLatticeK x hx j
  have hs' : ∑ i : Fin n, x'.1 i = ∑ i : Fin n, x.1 i + 1 := by
    simp [x', stepPosLatticeK, sum_add_distrib, sum_pi_single']
  have hxj' : x'.1 j = x.1 j + 1 := by simp [x', stepPosLatticeK]
  have hfac_prod : ((x.1 j : ℝ) + 1) * ∏ i : Fin n, ((x.1 i).factorial : ℝ) =
      ∏ i : Fin n, ((x'.1 i).factorial : ℝ) := by
    have her : ∏ i ∈ univ.erase j, ((x'.1 i).factorial : ℝ) =
        ∏ i ∈ univ.erase j, ((x.1 i).factorial : ℝ) := prod_congr rfl fun i hi ↦ by
      have hij : i ≠ j := (mem_erase.mp hi).1
      simp only [x', stepPosLatticeK, Pi.add_apply, Pi.single_eq_of_ne hij, add_zero]
    rw [← mul_prod_erase univ _ (mem_univ j), ← mul_prod_erase univ _ (mem_univ j),
      her, hxj', Nat.factorial_succ]; push_cast; ring
  have hfac_rem : ((N - ∑ i, x.1 i).factorial : ℝ) =
      ((N : ℝ) - ∑ i, (x.1 i : ℝ)) * ((N - ∑ i, x'.1 i).factorial : ℝ) := by
    have hsub : N - ∑ i, x.1 i = (N - ∑ i, x'.1 i) + 1 := by omega
    have hcast : ((N - ∑ i, x.1 i : ℕ) : ℝ) = (N : ℝ) - ∑ i, (x.1 i : ℝ) := by
      rw [Nat.cast_sub (mem_simplexLattice.mp x.2), Nat.cast_sum]
    rw [hsub, Nat.factorial_succ]; push_cast; rw [← hcast, hsub]; push_cast; ring
  have hpow : a j * ∏ i : Fin n, a i ^ x.1 i = ∏ i : Fin n, a i ^ x'.1 i := by
    have her : ∏ i ∈ univ.erase j, a i ^ x'.1 i = ∏ i ∈ univ.erase j, a i ^ x.1 i :=
      prod_congr rfl fun i hi ↦ by
        have hij : i ≠ j := (mem_erase.mp hi).1
        simp only [x', stepPosLatticeK, Pi.add_apply, Pi.single_eq_of_ne hij, add_zero]
    rw [← mul_prod_erase univ _ (mem_univ j), ← mul_prod_erase univ _ (mem_univ j),
      her, hxj', pow_succ']; ring
  have hrem_ne : ((N : ℝ) - ∑ i, (x.1 i : ℝ)) ≠ 0 := by
    have : (∑ i : Fin n, (x.1 i : ℝ)) < (N : ℝ) := by exact_mod_cast hx
    linarith
  have hp_ne : (∏ i : Fin n, ((x.1 i).factorial : ℝ)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ ↦ (Nat.cast_ne_zero (R := ℝ)).mpr (x.1 i).factorial_ne_zero
  simp only [multinomialSimplexWeight_def]; rw [← hfac_prod, hfac_rem, ← hpow]
  field_simp [hp_ne, (Nat.cast_ne_zero (R := ℝ)).mpr (N - ∑ i, x'.1 i).factorial_ne_zero,
    (by positivity : (x.1 j : ℝ) + 1 ≠ 0), hrem_ne]

/-- Exchange detailed balance `x_j a_k W_K(x) = (x_k + 1) a_j W_K(x - e_j + e_k)`. -/
theorem multinomialSimplexWeight_detailed_balance_exch {n : ℕ} (a : Fin n → ℝ) {N : ℕ}
    {x : SimplexLattice n N} {j k : Fin n} (hjk : j ≠ k) (hj : 0 < x.1 j) :
    ((x.1 j : ℝ) * a k) * multinomialSimplexWeight a N x =
      (((x.1 k : ℝ) + 1) * a j) * multinomialSimplexWeight a N (stepExchAt x hjk hj) := by
  set x' := stepExchAt x hjk hj
  have hsum_eq : ∑ i, x'.1 i = ∑ i, x.1 i := sum_stepExchAt_fn x.1 hjk hj
  have hxj : x.1 j = x'.1 j + 1 := by simp [x', stepExchAt, hjk]; omega
  have hxk' : x'.1 k = x.1 k + 1 := by simp [x', stepExchAt, hjk.symm]
  have hk_er : k ∈ univ.erase j := mem_erase.mpr ⟨hjk.symm, mem_univ k⟩
  have hfac : ((x.1 k : ℝ) + 1) * ∏ i : Fin n, ((x.1 i).factorial : ℝ) =
      (x.1 j : ℝ) * ∏ i : Fin n, ((x'.1 i).factorial : ℝ) := by
    have her : ∏ i ∈ (univ.erase j).erase k, ((x'.1 i).factorial : ℝ) =
        ∏ i ∈ (univ.erase j).erase k, ((x.1 i).factorial : ℝ) := prod_congr rfl fun i hi ↦ by
      simp [x', stepExchAt, (mem_erase.mp hi).1, (mem_erase.mp (mem_erase.mp hi).2).1]
    rw [← mul_prod_erase univ _ (mem_univ j), ← mul_prod_erase univ _ (mem_univ j),
      ← mul_prod_erase (univ.erase j) _ hk_er, ← mul_prod_erase (univ.erase j) _ hk_er,
      her, hxj, hxk', Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  have hpow : a k * ∏ i : Fin n, a i ^ x.1 i = a j * ∏ i : Fin n, a i ^ x'.1 i := by
    have her : ∏ i ∈ (univ.erase j).erase k, a i ^ x'.1 i =
        ∏ i ∈ (univ.erase j).erase k, a i ^ x.1 i := prod_congr rfl fun i hi ↦ by
      simp [x', stepExchAt, (mem_erase.mp hi).1, (mem_erase.mp (mem_erase.mp hi).2).1]
    rw [← mul_prod_erase univ _ (mem_univ j), ← mul_prod_erase univ _ (mem_univ j),
      ← mul_prod_erase (univ.erase j) _ hk_er, ← mul_prod_erase (univ.erase j) _ hk_er,
      her, hxj, hxk', pow_succ', pow_succ']; ring
  simp only [multinomialSimplexWeight_def]
  have h1 : ((x.1 j : ℝ) * a k) * ((N.factorial : ℝ) * (∏ i, a i ^ x.1 i) *
        ((∏ i, ((x'.1 i).factorial : ℝ)) * ((N - ∑ i, x'.1 i).factorial : ℝ))) =
      (((x.1 k : ℝ) + 1) * a j) * ((N.factorial : ℝ) * (∏ i, a i ^ x'.1 i) *
          ((∏ i, ((x.1 i).factorial : ℝ)) * ((N - ∑ i, x.1 i).factorial : ℝ))) := by
    calc _ = (N.factorial : ℝ) * ((N - ∑ i, x.1 i).factorial : ℝ) * (a k * ∏ i, a i ^ x.1 i) *
          ((x.1 j : ℝ) * ∏ i, ((x'.1 i).factorial : ℝ)) := by rw [hsum_eq]; ring
      _ = (N.factorial : ℝ) * ((N - ∑ i, x.1 i).factorial : ℝ) * (a j * ∏ i, a i ^ x'.1 i) *
          (((x.1 k : ℝ) + 1) * ∏ i, ((x.1 i).factorial : ℝ)) := by rw [hpow, ← hfac]
      _ = _ := by ring
  by_cases h1a : (1 + ∑ i : Fin n, a i) ^ N = 0
  · simp [h1a]
  · simp only [← mul_div_assoc, div_mul_eq_mul_div, div_div]
    rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero (prod_ne_zero_iff.mpr fun i _ ↦
        (Nat.cast_ne_zero (R := ℝ)).mpr (x.1 i).factorial_ne_zero)
        ((Nat.cast_ne_zero (R := ℝ)).mpr (N - ∑ i, x.1 i).factorial_ne_zero)) h1a)
      (mul_ne_zero (mul_ne_zero (prod_ne_zero_iff.mpr fun i _ ↦
        (Nat.cast_ne_zero (R := ℝ)).mpr (x'.1 i).factorial_ne_zero)
        ((Nat.cast_ne_zero (R := ℝ)).mpr (N - ∑ i, x'.1 i).factorial_ne_zero)) h1a)]
    linear_combination h1 * (1 + ∑ i : Fin n, a i) ^ N

/-- The multinomial-weighted polynomial inner product on `SimplexLattice n N`. -/
noncomputable def krawtchoukWeightedInner {n : ℕ} (a : Fin n → ℝ) (N : ℕ)
    (p q : MvPolynomial (Fin n) ℝ) : ℝ :=
  ∑ x : SimplexLattice n N,
    eval (fun r ↦ (x.1 r : ℝ)) p * eval (fun r ↦ (x.1 r : ℝ)) q * multinomialSimplexWeight a N x

theorem krawtchoukWeightedInner_def {n : ℕ} (a : Fin n → ℝ) (N : ℕ)
    (p q : MvPolynomial (Fin n) ℝ) : krawtchoukWeightedInner a N p q =
    ∑ x : SimplexLattice n N, eval (fun r ↦ (x.1 r : ℝ)) p *
      eval (fun r ↦ (x.1 r : ℝ)) q * multinomialSimplexWeight a N x := rfl

theorem krawtchoukWeightedInner_comm {n : ℕ} (a : Fin n → ℝ) (N : ℕ)
    (p q : MvPolynomial (Fin n) ℝ) :
    krawtchoukWeightedInner a N p q = krawtchoukWeightedInner a N q p :=
  sum_congr rfl fun _ _ ↦ by ring

/-- Symmetry of `krawtchoukBirthDeathDiffOp` with respect to `krawtchoukWeightedInner a N`. -/
theorem krawtchoukWeightedInner_krawtchoukBirthDeathDiffOp_symm {n : ℕ} (a : Fin n → ℝ) (N : ℕ)
    (p q : MvPolynomial (Fin n) ℝ) :
    krawtchoukWeightedInner a N (krawtchoukBirthDeathDiffOp a (N : ℝ) p) q =
      krawtchoukWeightedInner a N p (krawtchoukBirthDeathDiffOp a (N : ℝ) q) := by
  suffices hdir : ∀ p' q' : MvPolynomial (Fin n) ℝ,
      krawtchoukWeightedInner a N (krawtchoukBirthDeathDiffOp a (N : ℝ) p') q' =
        ∑ j : Fin n, ∑ x ∈ univ.filter (fun x : SimplexLattice n N ↦ ∑ i, x.1 i < N),
          ((N : ℝ) - ∑ i, (x.1 i : ℝ)) * a j * multinomialSimplexWeight a N x *
            (eval (fun r ↦ (x.1 r : ℝ)) p' - eval ((fun r ↦ (x.1 r : ℝ)) + Pi.single j 1) p') *
            (eval (fun r ↦ (x.1 r : ℝ)) q' - eval ((fun r ↦ (x.1 r : ℝ)) + Pi.single j 1) q') by
    rw [hdir p q, krawtchoukWeightedInner_comm, hdir q p]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  intro p' q'; rw [krawtchoukWeightedInner_def]
  simp only [krawtchoukBirthDeathDiffOp_apply, map_add, map_sum, map_mul, map_sub, eval_C, eval_X,
    eval_totalCoordPoly, eval_coordShiftPos, eval_coordShiftNeg]
  have hdist : ∀ x : SimplexLattice n N,
      ((∑ j : Fin n, ((N : ℝ) - ∑ r, (x.1 r : ℝ)) * a j *
          (eval (fun r ↦ (x.1 r : ℝ)) p' - eval ((fun r ↦ (x.1 r : ℝ)) + Pi.single j 1) p')) +
        ∑ j : Fin n, (x.1 j : ℝ) *
          (eval (fun r ↦ (x.1 r : ℝ)) p' - eval ((fun r ↦ (x.1 r : ℝ)) - Pi.single j 1) p')) *
      eval (fun r ↦ (x.1 r : ℝ)) q' * multinomialSimplexWeight a N x =
    (∑ j : Fin n, ((N : ℝ) - ∑ r, (x.1 r : ℝ)) * a j *
        (eval (fun r ↦ (x.1 r : ℝ)) p' - eval ((fun r ↦ (x.1 r : ℝ)) + Pi.single j 1) p') *
        eval (fun r ↦ (x.1 r : ℝ)) q' * multinomialSimplexWeight a N x) +
      ∑ j : Fin n, (x.1 j : ℝ) *
        (eval (fun r ↦ (x.1 r : ℝ)) p' - eval ((fun r ↦ (x.1 r : ℝ)) - Pi.single j 1) p') *
        eval (fun r ↦ (x.1 r : ℝ)) q' * multinomialSimplexWeight a N x := fun x ↦ by
    rw [add_mul, add_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  rw [sum_congr rfl fun x _ ↦ hdist x, sum_add_distrib]
  conv_lhs => arg 1; rw [sum_comm]
  conv_lhs => arg 2; rw [sum_comm]
  rw [← sum_add_distrib]; refine sum_congr rfl fun j _ ↦ ?_
  rw [← sum_filter_add_sum_filter_not univ (fun x : SimplexLattice n N ↦ ∑ i, x.1 i < N),
    ← sum_filter_add_sum_filter_not univ (fun x : SimplexLattice n N ↦ 0 < x.1 j)]
  have hz1 : ∑ x ∈ univ.filter (fun x : SimplexLattice n N ↦ ¬ ∑ i, x.1 i < N),
      ((N : ℝ) - ∑ r, (x.1 r : ℝ)) * a j *
        (eval (fun r ↦ (x.1 r : ℝ)) p' - eval ((fun r ↦ (x.1 r : ℝ)) + Pi.single j 1) p') *
        eval (fun r ↦ (x.1 r : ℝ)) q' * multinomialSimplexWeight a N x = 0 :=
    sum_eq_zero fun x hx ↦ by
      have heq : ∑ r : Fin n, (x.1 r : ℝ) = (N : ℝ) := by
        exact_mod_cast le_antisymm (mem_simplexLattice.mp x.2) (Nat.not_lt.mp (mem_filter.mp hx).2)
      rw [heq]; ring
  have hz2 : ∑ x' ∈ univ.filter (fun x' : SimplexLattice n N ↦ ¬ 0 < x'.1 j), (x'.1 j : ℝ) *
      (eval (fun r ↦ (x'.1 r : ℝ)) p' - eval ((fun r ↦ (x'.1 r : ℝ)) - Pi.single j 1) p') *
      eval (fun r ↦ (x'.1 r : ℝ)) q' * multinomialSimplexWeight a N x' = 0 :=
    sum_eq_zero fun x' hx' ↦ by
      rw [Nat.cast_eq_zero.mpr (Nat.eq_zero_of_not_pos (mem_filter.mp hx').2)]; ring
  have hsum_neg : ∀ x' : SimplexLattice n N, 0 < x'.1 j → ∑ i, (stepNegAt x' j).1 i < N :=
    fun x' hpos ↦ by
      have h1 := sum_erase_add univ (fun i ↦ (stepNegAt x' j).1 i) (mem_univ j)
      have h2 := sum_erase_add univ (fun i ↦ x'.1 i) (mem_univ j)
      have h3 : ∑ i ∈ univ.erase j, (stepNegAt x' j).1 i = ∑ i ∈ univ.erase j, x'.1 i :=
        sum_congr rfl fun i hi ↦ by simp [stepNegAt, (mem_erase.mp hi).1]
      have h4 : (stepNegAt x' j).1 j + 1 = x'.1 j := by simp [stepNegAt]; omega
      have h5 := mem_simplexLattice.mp x'.2
      omega
  have hbij : ∑ x' ∈ univ.filter (fun x' : SimplexLattice n N ↦ 0 < x'.1 j), (x'.1 j : ℝ) *
        (eval (fun r ↦ (x'.1 r : ℝ)) p' - eval ((fun r ↦ (x'.1 r : ℝ)) - Pi.single j 1) p') *
        eval (fun r ↦ (x'.1 r : ℝ)) q' * multinomialSimplexWeight a N x' =
      ∑ x ∈ univ.filter (fun x : SimplexLattice n N ↦ ∑ i, x.1 i < N),
        ((N : ℝ) - ∑ r, (x.1 r : ℝ)) * a j * multinomialSimplexWeight a N x *
          (eval ((fun r ↦ (x.1 r : ℝ)) + Pi.single j 1) p' - eval (fun r ↦ (x.1 r : ℝ)) p') *
          eval ((fun r ↦ (x.1 r : ℝ)) + Pi.single j 1) q' := by
    refine sum_bij (fun x' _ ↦ stepNegAt x' j)
      (fun x' hx' ↦ mem_filter.mpr ⟨mem_univ _, hsum_neg x' (mem_filter.mp hx').2⟩)
      (fun x₁ hx₁ x₂ hx₂ heq ↦ by
        ext r; have h1 := (mem_filter.mp hx₁).2; have h2 := (mem_filter.mp hx₂).2
        have hr := congrArg (fun y : SimplexLattice n N ↦ y.1 r) heq
        by_cases hrj : r = j
        · subst hrj; simp [stepNegAt] at hr; omega
        · simpa [stepNegAt, hrj] using hr)
      (fun x hx ↦ ⟨stepPosLatticeK x (mem_filter.mp hx).2 j,
        mem_filter.mpr ⟨mem_univ _, by simp [stepPosLatticeK]⟩, by
        ext r; by_cases hr : r = j <;> simp [stepNegAt, stepPosLatticeK, hr]⟩)
      (fun x' hx' ↦ by
        have hpos := (mem_filter.mp hx').2; set x := stepNegAt x' j; have hlt := hsum_neg x' hpos
        have hx'_eq : x' = stepPosLatticeK x hlt j := by
          ext r; by_cases hr : r = j
          · subst hr; simp [x, stepNegAt, stepPosLatticeK]; omega
          · simp [x, stepNegAt, stepPosLatticeK, hr]
        have hcast' : (fun r : Fin n ↦ (x'.1 r : ℝ)) =
            (fun r : Fin n ↦ (x.1 r : ℝ)) + Pi.single j 1 := by
          ext r; by_cases hr : r = j
          · subst hr; simp only [x, stepNegAt, Pi.sub_apply, Pi.single_eq_same, Pi.add_apply]
            rw [Nat.cast_sub (Nat.succ_le_of_lt hpos)]; push_cast; ring
          · simp [x, stepNegAt, hr]
        have hcast : (fun r : Fin n ↦ (x.1 r : ℝ)) =
            (fun r : Fin n ↦ (x'.1 r : ℝ)) - Pi.single j 1 := by rw [hcast']; abel
        have hx'j : (x'.1 j : ℝ) = (x.1 j : ℝ) + 1 := by
          have := congrFun hcast' j; simpa using this
        have hdb := multinomialSimplexWeight_detailed_balance_bd a hlt j; rw [← hx'_eq] at hdb
        rw [← hcast, hcast', hx'j]
        have h1 := congrArg (· * ((eval ((fun r ↦ (x.1 r : ℝ)) + Pi.single j 1) p' -
            eval (fun r ↦ (x.1 r : ℝ)) p') *
          eval ((fun r ↦ (x.1 r : ℝ)) + Pi.single j 1) q')) hdb
        simpa [mul_assoc, mul_left_comm, mul_comm] using h1.symm)
  rw [hz1, hz2, add_zero, add_zero, hbij, ← sum_add_distrib]
  refine sum_congr rfl fun x _ ↦ ?_
  set p0 := eval (fun r ↦ (x.1 r : ℝ)) p'; set p1 := eval ((fun r ↦ (x.1 r : ℝ)) + Pi.single j 1) p'
  set q0 := eval (fun r ↦ (x.1 r : ℝ)) q'; set q1 := eval ((fun r ↦ (x.1 r : ℝ)) + Pi.single j 1) q'
  ring

/-- Symmetry of `krawtchoukSubsetExchangeOp a S` with respect to `krawtchoukWeightedInner a N`. -/
theorem krawtchoukWeightedInner_krawtchoukSubsetExchangeOp_symm {n : ℕ} (a : Fin n → ℝ) (N : ℕ)
    (S : Finset (Fin n)) (p q : MvPolynomial (Fin n) ℝ) :
    krawtchoukWeightedInner a N (krawtchoukSubsetExchangeOp a S p) q =
      krawtchoukWeightedInner a N p (krawtchoukSubsetExchangeOp a S q) := by
  suffices hdir : ∀ p' q' : MvPolynomial (Fin n) ℝ,
      2 * krawtchoukWeightedInner a N (krawtchoukSubsetExchangeOp a S p') q' =
        ∑ j ∈ S, ∑ k ∈ S.erase j,
          ∑ x ∈ univ.filter (fun x : SimplexLattice n N ↦ 0 < x.1 j),
            (x.1 j : ℝ) * a k * multinomialSimplexWeight a N x *
              (eval (fun r ↦ (x.1 r : ℝ)) p' -
                eval ((fun r ↦ (x.1 r : ℝ)) - Pi.single j 1 + Pi.single k 1) p') *
              (eval (fun r ↦ (x.1 r : ℝ)) q' -
                eval ((fun r ↦ (x.1 r : ℝ)) - Pi.single j 1 + Pi.single k 1) q') by
    have h1 := hdir p q; have h2 := hdir q p; rw [krawtchoukWeightedInner_comm] at h2
    refine mul_left_cancel₀ (two_ne_zero (α := ℝ)) ?_; rw [h1, h2]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  intro p' q'
  have hsingle : krawtchoukWeightedInner a N (krawtchoukSubsetExchangeOp a S p') q' =
      ∑ j ∈ S, ∑ k ∈ S.erase j,
        ∑ x ∈ univ.filter (fun x : SimplexLattice n N ↦ 0 < x.1 j),
          (x.1 j : ℝ) * a k * multinomialSimplexWeight a N x *
            (eval (fun r ↦ (x.1 r : ℝ)) p' -
              eval ((fun r ↦ (x.1 r : ℝ)) - Pi.single j 1 + Pi.single k 1) p') *
            eval (fun r ↦ (x.1 r : ℝ)) q' := by
    rw [krawtchoukWeightedInner_def]; simp only [eval_krawtchoukSubsetExchangeOp]
    have hdist : ∀ x : SimplexLattice n N,
        (∑ j ∈ S, ∑ k ∈ S.erase j, (x.1 j : ℝ) * a k * (eval (fun r ↦ (x.1 r : ℝ)) p' -
            eval ((fun r ↦ (x.1 r : ℝ)) - Pi.single j 1 + Pi.single k 1) p')) *
          eval (fun r ↦ (x.1 r : ℝ)) q' * multinomialSimplexWeight a N x =
        ∑ j ∈ S, ∑ k ∈ S.erase j, (x.1 j : ℝ) * a k * multinomialSimplexWeight a N x *
          (eval (fun r ↦ (x.1 r : ℝ)) p' -
            eval ((fun r ↦ (x.1 r : ℝ)) - Pi.single j 1 + Pi.single k 1) p') *
          eval (fun r ↦ (x.1 r : ℝ)) q' := fun x ↦ by
      rw [Finset.sum_mul, Finset.sum_mul]; refine sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul, Finset.sum_mul]; refine sum_congr rfl fun k _ ↦ ?_
      set d := eval (fun r ↦ (x.1 r : ℝ)) p' -
        eval ((fun r ↦ (x.1 r : ℝ)) - Pi.single j 1 + Pi.single k 1) p'
      set qx := eval (fun r ↦ (x.1 r : ℝ)) q'; ring
    rw [sum_congr rfl fun x _ ↦ hdist x, sum_comm]; refine sum_congr rfl fun j _ ↦ ?_
    rw [sum_comm]; refine sum_congr rfl fun k _ ↦ ?_
    rw [← sum_filter_add_sum_filter_not univ (fun x : SimplexLattice n N ↦ 0 < x.1 j), add_comm,
      sum_eq_zero fun x hx ↦ by
        rw [Nat.cast_eq_zero.mpr (Nat.eq_zero_of_not_pos (mem_filter.mp hx).2)]; ring, zero_add]
  have hexch_sum : ∀ j ∈ S, ∀ k ∈ S.erase j,
      (∑ x ∈ univ.filter (fun x : SimplexLattice n N ↦ 0 < x.1 k),
          (x.1 k : ℝ) * a j * multinomialSimplexWeight a N x *
            (eval (fun r ↦ (x.1 r : ℝ)) p' -
              eval ((fun r ↦ (x.1 r : ℝ)) - Pi.single k 1 + Pi.single j 1) p') *
            eval (fun r ↦ (x.1 r : ℝ)) q') =
        ∑ x ∈ univ.filter (fun x : SimplexLattice n N ↦ 0 < x.1 j),
          (x.1 j : ℝ) * a k * multinomialSimplexWeight a N x *
            (eval ((fun r ↦ (x.1 r : ℝ)) - Pi.single j 1 + Pi.single k 1) p' -
              eval (fun r ↦ (x.1 r : ℝ)) p') *
            eval ((fun r ↦ (x.1 r : ℝ)) - Pi.single j 1 + Pi.single k 1) q' := fun j _ k hk ↦ by
    have hkj : k ≠ j := (mem_erase.mp hk).1
    refine sum_bij (fun x' hx' ↦ stepExchAt x' hkj (mem_filter.mp hx').2)
      (fun x' _ ↦ mem_filter.mpr ⟨mem_univ _, by simp [stepExchAt, hkj.symm]⟩)
      (fun x₁ hx₁ x₂ hx₂ heq ↦ stepExchAt_inj hkj (mem_filter.mp hx₁).2 (mem_filter.mp hx₂).2 heq)
      (fun x hx ↦ ⟨stepExchAt x hkj.symm (mem_filter.mp hx).2,
        mem_filter.mpr ⟨mem_univ _, by simp [stepExchAt, hkj]⟩,
        stepExchAt_symm hkj.symm (mem_filter.mp hx).2⟩)
      (fun x' hx' ↦ by
        have hpos : 0 < x'.1 k := (mem_filter.mp hx').2; set x := stepExchAt x' hkj hpos
        have hcast' : (fun r : Fin n ↦ (x'.1 r : ℝ)) =
            (fun r : Fin n ↦ (x.1 r : ℝ)) - Pi.single j 1 + Pi.single k 1 := by
          ext r; by_cases hrk : r = k
          · subst hrk; simp only [x, stepExchAt, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same,
              Pi.single_eq_of_ne hkj, Nat.add_zero]
            rw [Nat.cast_sub (Nat.succ_le_of_lt hpos)]; push_cast; ring
          · by_cases hrj : r = j
            · subst hrj; simp only [x, stepExchAt, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same,
                Pi.single_eq_of_ne hkj.symm, Nat.sub_zero, Nat.cast_add, Nat.cast_one]; ring
            · simp only [x, stepExchAt, Pi.add_apply, Pi.sub_apply, Pi.single_eq_of_ne hrk,
                Pi.single_eq_of_ne hrj, Nat.sub_zero, add_zero, sub_zero]
        have hcast : (fun r : Fin n ↦ (x.1 r : ℝ)) =
            (fun r : Fin n ↦ (x'.1 r : ℝ)) - Pi.single k 1 + Pi.single j 1 := by rw [hcast']; abel
        have hx'k : (x'.1 k : ℝ) = (x.1 k : ℝ) + 1 := by
          have h := congrFun hcast' k
          simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same,
            Pi.single_eq_of_ne hkj, sub_zero] at h; exact h
        have hxj' : (x.1 j : ℝ) = (x'.1 j : ℝ) + 1 := by
          simp only [x, stepExchAt, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same,
            Pi.single_eq_of_ne hkj.symm, Nat.sub_zero, Nat.cast_add, Nat.cast_one]
        have hdb := multinomialSimplexWeight_detailed_balance_exch a hkj hpos
        change _ = (((x'.1 j : ℝ) + 1) * a k) * multinomialSimplexWeight a N x at hdb
        rw [← hxj', hx'k] at hdb; rw [← hcast, hcast', hx'k]
        have h1 := congrArg (· * ((eval ((fun r ↦ (x.1 r : ℝ)) - Pi.single j 1 + Pi.single k 1) p' -
            eval (fun r ↦ (x.1 r : ℝ)) p') *
          eval ((fun r ↦ (x.1 r : ℝ)) - Pi.single j 1 + Pi.single k 1) q')) hdb
        simpa [mul_assoc, mul_left_comm, mul_comm] using h1)
  rw [two_mul]; conv_lhs => arg 1; rw [hsingle]
  conv_lhs => arg 2; rw [hsingle, sum_erase_swap_k S]
  rw [← sum_add_distrib]; refine sum_congr rfl fun j hj ↦ ?_
  rw [← sum_add_distrib]; refine sum_congr rfl fun k hk ↦ ?_
  rw [hexch_sum j hj k hk, ← sum_add_distrib]; refine sum_congr rfl fun x _ ↦ ?_
  set p0 := eval (fun r ↦ (x.1 r : ℝ)) p'
  set p1 := eval ((fun r ↦ (x.1 r : ℝ)) - Pi.single j 1 + Pi.single k 1) p'
  set q0 := eval (fun r ↦ (x.1 r : ℝ)) q'
  set q1 := eval ((fun r ↦ (x.1 r : ℝ)) - Pi.single j 1 + Pi.single k 1) q'
  ring

/-- Symmetry of `krawtchoukMinorDiffOp a r` with respect to `krawtchoukWeightedInner a N`. -/
theorem krawtchoukWeightedInner_krawtchoukMinorDiffOp_symm {n : ℕ} (a : Fin n → ℝ) (N r : ℕ)
    (p q : MvPolynomial (Fin n) ℝ) :
    krawtchoukWeightedInner a N (krawtchoukMinorDiffOp a r p) q =
      krawtchoukWeightedInner a N p (krawtchoukMinorDiffOp a r q) :=
  krawtchoukWeightedInner_krawtchoukSubsetExchangeOp_symm a N _ p q

/-- Symmetry of every member `krawtchoukDiffOpFamily a N i` with respect to
`krawtchoukWeightedInner a N`. -/
theorem krawtchoukWeightedInner_krawtchoukDiffOpFamily_symm {n : ℕ} (a : Fin n → ℝ) (N : ℕ)
    (i : Fin n) (p q : MvPolynomial (Fin n) ℝ) :
    krawtchoukWeightedInner a N (krawtchoukDiffOpFamily a (N : ℝ) i p) q =
      krawtchoukWeightedInner a N p (krawtchoukDiffOpFamily a (N : ℝ) i q) := by
  rw [krawtchoukDiffOpFamily_def]; split_ifs
  · exact krawtchoukWeightedInner_krawtchoukBirthDeathDiffOp_symm a N p q
  · exact krawtchoukWeightedInner_krawtchoukMinorDiffOp_symm a N _ p q

/-- Symmetry of `krawtchoukTotalDiffOp a N` with respect to `krawtchoukWeightedInner a N`. -/
theorem krawtchoukWeightedInner_krawtchoukTotalDiffOp_symm {n : ℕ} (a : Fin n → ℝ) (N : ℕ)
    (p q : MvPolynomial (Fin n) ℝ) :
    krawtchoukWeightedInner a N (krawtchoukTotalDiffOp a (N : ℝ) p) q =
      krawtchoukWeightedInner a N p (krawtchoukTotalDiffOp a (N : ℝ) q) := by
  have h1 : ∀ f g, krawtchoukWeightedInner a N (krawtchoukTotalDiffOp a (N : ℝ) f) g =
      krawtchoukWeightedInner a N (krawtchoukBirthDeathDiffOp a (N : ℝ) f) g +
        krawtchoukWeightedInner a N (krawtchoukMinorDiffOp a 0 f) g := fun f g ↦ by
    simp only [krawtchoukWeightedInner_def, krawtchoukTotalDiffOp_apply, map_add]
    exact (sum_congr rfl fun _ _ ↦ by ring).trans (sum_add_distrib ..)
  rw [h1 p q, krawtchoukWeightedInner_comm a N p (krawtchoukTotalDiffOp a (N : ℝ) q),
    h1 q p, krawtchoukWeightedInner_comm a N _ p, krawtchoukWeightedInner_comm a N _ p,
    krawtchoukWeightedInner_krawtchoukBirthDeathDiffOp_symm,
    krawtchoukWeightedInner_krawtchoukMinorDiffOp_symm]

end MultinomialMeasure

/-! ### 3. Type-One Krawtchouk Eigenpolynomials -/
section TypeOneKrawtchouk

private lemma algEquiv_aeval_subsetCoordPoly {n : ℕ}
    (φ : MvPolynomial (Fin n) ℝ ≃ₐ[ℝ] MvPolynomial (Fin n) ℝ)
    (J : Finset (Fin n)) (p : ℝ[X]) :
    φ (Polynomial.aeval (subsetCoordPoly J) p) = Polynomial.aeval (φ (subsetCoordPoly J)) p := by
  refine Polynomial.induction_on' p (fun p₁ p₂ hp₁ hp₂ ↦ by simp [hp₁, hp₂]) fun k c ↦ ?_
  simp only [Polynomial.aeval_monomial, map_mul, map_pow, mul_eq_mul_right_iff]
  exact Or.inl (AlgEquiv.commutes φ c)

/-- The type-one multivariate Krawtchouk eigenpolynomial `K_m(x_J; a_J / (1 + |a|), N)`
associated with a coordinate subset `J : Finset (Fin n)`. -/
noncomputable def typeOneKrawtchoukPoly {n : ℕ} (a : Fin n → ℝ) (N : ℝ) (J : Finset (Fin n))
    (m : ℕ) : MvPolynomial (Fin n) ℝ :=
  Polynomial.aeval (subsetCoordPoly J)
    (sasakiKrawtchoukPoly ((∑ j ∈ J, a j) / (1 + ∑ i : Fin n, a i)) N m)

theorem typeOneKrawtchoukPoly_def {n : ℕ} (a : Fin n → ℝ) (N : ℝ) (J : Finset (Fin n)) (m : ℕ) :
    typeOneKrawtchoukPoly a N J m = Polynomial.aeval (subsetCoordPoly J)
      (sasakiKrawtchoukPoly ((∑ j ∈ J, a j) / (1 + ∑ i : Fin n, a i)) N m) := rfl

/-- Reduction of `krawtchoukTotalDiffOp a N` on any univariate polynomial in `subsetCoordPoly J`. -/
theorem krawtchoukTotalDiffOp_aeval_subsetCoordPoly {n : ℕ} (a : Fin n → ℝ) (N : ℝ)
    (J : Finset (Fin n)) (p : ℝ[X]) :
    krawtchoukTotalDiffOp a N (Polynomial.aeval (subsetCoordPoly J) p) =
      (C N - subsetCoordPoly J) * C (∑ j ∈ J, a j) *
        Polynomial.aeval (subsetCoordPoly J) (p - p.comp (Polynomial.X + 1)) +
      subsetCoordPoly J * C (1 + ∑ i : Fin n, a i - ∑ j ∈ J, a j) *
        Polynomial.aeval (subsetCoordPoly J) (p - p.comp (Polynomial.X - 1)) := by
  classical
  set P := Polynomial.aeval (subsetCoordPoly J) p
  set Pp := Polynomial.aeval (subsetCoordPoly J) (p.comp (Polynomial.X + 1))
  set Pm := Polynomial.aeval (subsetCoordPoly J) (p.comp (Polynomial.X - 1))
  rw [krawtchoukTotalDiffOp_apply, krawtchoukBirthDeathDiffOp_apply, krawtchoukMinorDiffOp_zero,
    krawtchoukSubsetExchangeOp_apply]
  have hpos_mem : ∀ j ∈ J, coordShiftPos j P = Pp := fun j hj ↦ by
    dsimp [Pp]; rw [algEquiv_aeval_subsetCoordPoly, coordShiftPos_subsetCoordPoly_of_mem hj,
      Polynomial.aeval_comp]; simp
  have hpos_not : ∀ j ∉ J, coordShiftPos j P = P := fun j hj ↦ by
    rw [algEquiv_aeval_subsetCoordPoly, coordShiftPos_subsetCoordPoly_of_notMem hj]
  have hneg_mem : ∀ j ∈ J, coordShiftNeg j P = Pm := fun j hj ↦ by
    dsimp [Pm]; rw [algEquiv_aeval_subsetCoordPoly, coordShiftNeg_subsetCoordPoly_of_mem hj,
      Polynomial.aeval_comp]; simp
  have hneg_not : ∀ j ∉ J, coordShiftNeg j P = P := fun j hj ↦ by
    rw [algEquiv_aeval_subsetCoordPoly, coordShiftNeg_subsetCoordPoly_of_notMem hj]
  have hex_same : ∀ j k, (j ∈ J ↔ k ∈ J) → coordShiftExch j k P = P := fun j k hjk ↦ by
    rw [algEquiv_aeval_subsetCoordPoly]; by_cases hj : j ∈ J
    · rw [coordShiftExch_subsetCoordPoly_of_mem hj (hjk.mp hj)]
    · rw [coordShiftExch_subsetCoordPoly_of_notMem hj (mt hjk.mpr hj)]
  have hex_io : ∀ j ∈ J, ∀ k ∉ J, coordShiftExch j k P = Pm := fun j hj k hk ↦ by
    rw [coordShiftExch_eq_comp, hneg_mem j hj, algEquiv_aeval_subsetCoordPoly,
      coordShiftPos_subsetCoordPoly_of_notMem hk]
  have hex_oi : ∀ j ∉ J, ∀ k ∈ J, coordShiftExch j k P = Pp := fun j hj k hk ↦ by
    dsimp [Pp]; rw [coordShiftExch_eq_comp, hneg_not j hj, algEquiv_aeval_subsetCoordPoly,
      coordShiftPos_subsetCoordPoly_of_mem hk, Polynomial.aeval_comp]; simp
  have hfJ : Finset.univ.filter (· ∈ J) = J := by ext j; simp
  have hfJc : Finset.univ.filter (· ∉ J) = Jᶜ := by ext j; simp
  have hB : ∑ j : Fin n, (C N - totalCoordPoly n) * C (a j) * (P - coordShiftPos j P) =
      (C N - totalCoordPoly n) * C (∑ j ∈ J, a j) * (P - Pp) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ J), hfJ, hfJc, add_comm,
      Finset.sum_eq_zero fun j hj ↦ by rw [hpos_not j (Finset.mem_compl.mp hj), sub_self, mul_zero],
      zero_add, Finset.sum_congr rfl fun j hj ↦ by rw [hpos_mem j hj],
      ← Finset.sum_mul, ← Finset.mul_sum, map_sum]
  have hD : ∑ j : Fin n, X j * (P - coordShiftNeg j P) = subsetCoordPoly J * (P - Pm) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ J), hfJ, hfJc, add_comm,
      Finset.sum_eq_zero fun j hj ↦ by rw [hneg_not j (Finset.mem_compl.mp hj), sub_self, mul_zero],
      zero_add, Finset.sum_congr rfl fun j hj ↦ by rw [hneg_mem j hj],
      ← Finset.sum_mul, subsetCoordPoly_def]
  have hE1 : ∑ j ∈ Jᶜ, ∑ k ∈ Finset.univ.erase j, X j * C (a k) * (P - coordShiftExch j k P) =
      subsetCoordPoly Jᶜ * C (∑ k ∈ J, a k) * (P - Pp) := by
    conv_rhs => rw [subsetCoordPoly_def, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_; have hj' : j ∉ J := Finset.mem_compl.mp hj
    have hdiff : (Finset.univ.erase j).filter (· ∈ J) = J := by
      ext k; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun h ↦ h.2, fun hk ↦ ⟨fun hkj ↦ hj' (hkj ▸ hk), hk⟩⟩
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase j) (· ∈ J), hdiff,
      Finset.sum_eq_zero (s := (Finset.univ.erase j).filter (· ∉ J)) fun k hk ↦ by
        rw [hex_same j k (iff_of_false hj' (Finset.mem_filter.mp hk).2), sub_self, mul_zero],
      add_zero, Finset.sum_congr rfl fun k hk ↦ by rw [hex_oi j hj' k hk, mul_assoc],
      ← Finset.mul_sum, ← Finset.sum_mul, ← map_sum, ← mul_assoc]
  have hE2 : ∑ j ∈ J, ∑ k ∈ Finset.univ.erase j, X j * C (a k) * (P - coordShiftExch j k P) =
      subsetCoordPoly J * C (∑ k ∈ Jᶜ, a k) * (P - Pm) := by
    conv_rhs => rw [subsetCoordPoly_def, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hdiff : (Finset.univ.erase j).filter (· ∉ J) = Jᶜ := by
      ext k; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
        Finset.mem_compl]; exact ⟨fun h ↦ h.2, fun hk ↦ ⟨fun hkj ↦ hk (hkj ▸ hj), hk⟩⟩
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase j) (· ∈ J), hdiff,
      Finset.sum_eq_zero (s := (Finset.univ.erase j).filter (· ∈ J)) fun k hk ↦ by
        rw [hex_same j k (iff_of_true hj (Finset.mem_filter.mp hk).2), sub_self, mul_zero],
      zero_add,
      Finset.sum_congr rfl fun k hk ↦ by rw [hex_io j hj k (Finset.mem_compl.mp hk), mul_assoc],
      ← Finset.mul_sum, ← Finset.sum_mul, ← map_sum, ← mul_assoc]
  have hE : ∑ j : Fin n, ∑ k ∈ Finset.univ.erase j, X j * C (a k) * (P - coordShiftExch j k P) =
      subsetCoordPoly Jᶜ * C (∑ k ∈ J, a k) * (P - Pp) +
        subsetCoordPoly J * C (∑ k ∈ Jᶜ, a k) * (P - Pm) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ J), hfJ, hfJc, hE1, hE2, add_comm]
  rw [hB, hD, hE, ← (by rw [subsetCoordPoly_def, subsetCoordPoly_def, totalCoordPoly_def,
      Finset.sum_add_sum_compl] : subsetCoordPoly J + subsetCoordPoly Jᶜ = totalCoordPoly n),
    ← Finset.sum_add_sum_compl J a]; simp only [map_add, map_sub, map_one]; ring

/-- Eigenvalue equation for type-one multivariate Krawtchouk polynomials:
`\widetilde{\mathcal H}_{KT} K_m(x_J; a_J/(1+|a|), N) = m(|a|+1) K_m(x_J; a_J/(1+|a|), N)`. -/
theorem krawtchoukTotalDiffOp_typeOneKrawtchoukPoly {n : ℕ} (a : Fin n → ℝ) (N : ℝ)
    (J : Finset (Fin n)) (m : ℕ) (haJ : ∑ j ∈ J, a j ≠ 0)
    (h1a : 1 + ∑ i : Fin n, a i ≠ 0) (hN : (ascPochhammer ℝ m).eval (-N) ≠ 0) :
    krawtchoukTotalDiffOp a N (typeOneKrawtchoukPoly a N J m) =
      ((m : ℝ) * (∑ i : Fin n, a i + 1)) • typeOneKrawtchoukPoly a N J m := by
  rw [typeOneKrawtchoukPoly_def, krawtchoukTotalDiffOp_aeval_subsetCoordPoly]
  have hde := congrArg (Polynomial.aeval (subsetCoordPoly J))
    (sasakiKrawtchoukPoly_diffEq (∑ j ∈ J, a j) (∑ i : Fin n, a i) N m haJ h1a hN)
  simp only [map_add, map_sub, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
    MvPolynomial.algebraMap_eq] at hde ⊢
  rw [hde, smul_eq_C_mul]; simp only [map_mul, map_add, map_one]

end TypeOneKrawtchouk

/-! ### 4. Multivariate Type-Two Krawtchouk Polynomials -/

section TypeTwoKrawtchouk

private noncomputable abbrev tailCoordPolyK {n : ℕ} (i : Fin n) : MvPolynomial (Fin n) ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), X j
private abbrev tailParamSumK {n : ℕ} (a : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), a j
private noncomputable abbrev embedBivPolyK {n : ℕ} (i : Fin n) (p : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial (Fin n) ℝ := MvPolynomial.aeval ![X i, tailCoordPolyK i] p

private lemma bivShift_zero_zero_k (p : MvPolynomial (Fin 2) ℝ) : bivShift 0 0 p = p :=
  DFunLike.congr_fun
    (MvPolynomial.algHom_ext fun k ↦ by fin_cases k <;> simp :
      (bivShift 0 0).toAlgHom = AlgHom.id ℝ (MvPolynomial (Fin 2) ℝ)) p

private lemma algHom_embedBivPolyK {n : ℕ}
    (φ : MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ) (i : Fin n) (dx dy : ℝ)
    (h0 : φ (X i) = X i + C dx) (h1 : φ (tailCoordPolyK i) = tailCoordPolyK i + C dy)
    (p : MvPolynomial (Fin 2) ℝ) : φ (embedBivPolyK i p) = embedBivPolyK i (bivShift dx dy p) :=
  DFunLike.congr_fun
    (MvPolynomial.algHom_ext fun k ↦ by fin_cases k <;> [simpa using h0; simpa using h1] :
      φ.comp (MvPolynomial.aeval ![X i, tailCoordPolyK i]) =
        (MvPolynomial.aeval ![X i, tailCoordPolyK i]).comp (bivShift dx dy).toAlgHom) p

private lemma coordShiftPos_embedBivPolyK_self {n : ℕ} (i : Fin n) (p : MvPolynomial (Fin 2) ℝ) :
    coordShiftPos i (embedBivPolyK i p) = embedBivPolyK i (bivShift 1 0 p) :=
  algHom_embedBivPolyK (coordShiftPos i).toAlgHom i 1 0 (by simp) (by
    simpa [subsetCoordPoly_def] using
      coordShiftPos_subsetCoordPoly_of_notMem (by simp : i ∉ Finset.univ.filter (i < ·))) p

private lemma coordShiftPos_embedBivPolyK_of_lt {n : ℕ} {i j : Fin n} (hij : i < j)
    (p : MvPolynomial (Fin 2) ℝ) :
    coordShiftPos j (embedBivPolyK i p) = embedBivPolyK i (bivShift 0 1 p) :=
  algHom_embedBivPolyK (coordShiftPos j).toAlgHom i 0 1 (by simp [Pi.single_eq_of_ne hij.ne]) (by
    simpa [subsetCoordPoly_def] using
      coordShiftPos_subsetCoordPoly_of_mem (mem_filter.mpr ⟨mem_univ j, hij⟩)) p

private lemma coordShiftPos_embedBivPolyK_of_gt {n : ℕ} {i j : Fin n} (hji : j < i)
    (p : MvPolynomial (Fin 2) ℝ) : coordShiftPos j (embedBivPolyK i p) = embedBivPolyK i p :=
  (algHom_embedBivPolyK (coordShiftPos j).toAlgHom i 0 0 (by simp [Pi.single_eq_of_ne hji.ne']) (by
    simpa [subsetCoordPoly_def] using
      coordShiftPos_subsetCoordPoly_of_notMem (by simp [not_lt_of_gt hji])) p).trans
    (congrArg (embedBivPolyK i) (bivShift_zero_zero_k p))

private lemma coordShiftNeg_embedBivPolyK_self {n : ℕ} (i : Fin n) (p : MvPolynomial (Fin 2) ℝ) :
    coordShiftNeg i (embedBivPolyK i p) = embedBivPolyK i (bivShift (-1) 0 p) :=
  algHom_embedBivPolyK (coordShiftNeg i).toAlgHom i (-1) 0 (by simp) (by
    simpa [subsetCoordPoly_def] using
      coordShiftNeg_subsetCoordPoly_of_notMem (by simp : i ∉ Finset.univ.filter (i < ·))) p

private lemma coordShiftNeg_embedBivPolyK_of_lt {n : ℕ} {i j : Fin n} (hij : i < j)
    (p : MvPolynomial (Fin 2) ℝ) :
    coordShiftNeg j (embedBivPolyK i p) = embedBivPolyK i (bivShift 0 (-1) p) :=
  algHom_embedBivPolyK (coordShiftNeg j).toAlgHom i 0 (-1) (by simp [Pi.single_eq_of_ne hij.ne]) (by
    simpa [subsetCoordPoly_def, sub_eq_add_neg] using
      coordShiftNeg_subsetCoordPoly_of_mem (mem_filter.mpr ⟨mem_univ j, hij⟩)) p

private lemma coordShiftNeg_embedBivPolyK_of_gt {n : ℕ} {i j : Fin n} (hji : j < i)
    (p : MvPolynomial (Fin 2) ℝ) : coordShiftNeg j (embedBivPolyK i p) = embedBivPolyK i p :=
  (algHom_embedBivPolyK (coordShiftNeg j).toAlgHom i 0 0 (by simp [Pi.single_eq_of_ne hji.ne']) (by
    simpa [subsetCoordPoly_def] using
      coordShiftNeg_subsetCoordPoly_of_notMem (by simp [not_lt_of_gt hji])) p).trans
    (congrArg (embedBivPolyK i) (bivShift_zero_zero_k p))

private lemma coordShiftExch_embedBivPolyK_self_lt {n : ℕ} {i k : Fin n} (hik : i < k)
    (p : MvPolynomial (Fin 2) ℝ) :
    coordShiftExch i k (embedBivPolyK i p) = embedBivPolyK i (bivShift (-1) 1 p) := by
  rw [coordShiftExch_eq_comp, coordShiftNeg_embedBivPolyK_self,
    coordShiftPos_embedBivPolyK_of_lt hik, bivShift_comp_apply]; norm_num

private lemma coordShiftExch_embedBivPolyK_lt_self {n : ℕ} {i j : Fin n} (hij : i < j)
    (p : MvPolynomial (Fin 2) ℝ) :
    coordShiftExch j i (embedBivPolyK i p) = embedBivPolyK i (bivShift 1 (-1) p) := by
  rw [coordShiftExch_eq_comp, coordShiftNeg_embedBivPolyK_of_lt hij,
    coordShiftPos_embedBivPolyK_self, bivShift_comp_apply]; norm_num

private lemma coordShiftExch_embedBivPolyK_of_lt_lt {n : ℕ} {i j k : Fin n}
    (hij : i < j) (hik : i < k) (p : MvPolynomial (Fin 2) ℝ) :
    coordShiftExch j k (embedBivPolyK i p) = embedBivPolyK i p := by
  rw [coordShiftExch_eq_comp, coordShiftNeg_embedBivPolyK_of_lt hij,
    coordShiftPos_embedBivPolyK_of_lt hik, bivShift_comp_apply]; norm_num

private lemma erase_ge_self_k {n : ℕ} (i : Fin n) :
    (Finset.univ.filter fun k : Fin n ↦ (i : ℕ) ≤ (k : ℕ)).erase i =
      Finset.univ.filter fun k : Fin n ↦ i < k := by
  ext k; simp only [mem_erase, mem_filter, mem_univ, true_and, Fin.lt_def]; omega

private lemma krawtchoukMinorDiffOp_embedBivPolyK_self {n : ℕ} (a : Fin n → ℝ) (i : Fin n)
    (p : MvPolynomial (Fin 2) ℝ) :
    krawtchoukMinorDiffOp a i (embedBivPolyK i p) =
      embedBivPolyK i (krawtchoukReducedBivDiffOp (a i) (tailParamSumK a i) p) := by
  rw [krawtchoukMinorDiffOp_apply]
  set S : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ (i : ℕ) ≤ (j : ℕ)
  set T : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ i < j
  rw [← Finset.add_sum_erase S _ (by simp [S] : i ∈ S), erase_ge_self_k i]
  have hfirst : ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ (i : ℕ) ≤ (k : ℕ) ∧ k ≠ i),
        X i * C (a k) * (embedBivPolyK i p - coordShiftExch i k (embedBivPolyK i p)) =
      embedBivPolyK i (X 0 * C (tailParamSumK a i) * (p - bivShift (-1) 1 p)) := by
    rw [show Finset.univ.filter (fun k : Fin n ↦ (i : ℕ) ≤ (k : ℕ) ∧ k ≠ i) = T by
      ext k; simp only [T, mem_filter, mem_univ, true_and, Fin.lt_def]; omega]
    simp only [map_mul, map_sub, aeval_X, aeval_C, Matrix.cons_val_zero, algebraMap_eq,
      map_sum, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k hk ↦ by
      rw [coordShiftExch_embedBivPolyK_self_lt (mem_filter.mp hk).2]
  have hsecond : ∑ j ∈ T, ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ (i : ℕ) ≤ (k : ℕ) ∧ k ≠ j),
        X j * C (a k) * (embedBivPolyK i p - coordShiftExch j k (embedBivPolyK i p)) =
      embedBivPolyK i (X 1 * C (a i) * (p - bivShift 1 (-1) p)) := by
    simp only [map_mul, map_sub, aeval_X, aeval_C, Matrix.cons_val_one, algebraMap_eq]
    change ∑ j ∈ T, ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ (i : ℕ) ≤ (k : ℕ) ∧ k ≠ j),
        X j * C (a k) * (embedBivPolyK i p - coordShiftExch j k (embedBivPolyK i p)) =
      (∑ j ∈ T, X j) * C (a i) * (embedBivPolyK i p - embedBivPolyK i (bivShift 1 (-1) p))
    rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i < j := (mem_filter.mp hj).2
    have hi_mem : i ∈ Finset.univ.filter (fun k : Fin n ↦ (i : ℕ) ≤ (k : ℕ) ∧ k ≠ j) := by
      simp [hij.ne]
    rw [← Finset.add_sum_erase _ _ hi_mem, Finset.sum_eq_zero fun k hk ↦ by
        rw [coordShiftExch_embedBivPolyK_of_lt_lt hij
          (lt_of_le_of_ne (mem_filter.mp (mem_erase.mp hk).2).2.1 (Ne.symm (mem_erase.mp hk).1)),
          sub_self, mul_zero],
      add_zero, coordShiftExch_embedBivPolyK_lt_self hij]
  rw [hfirst, hsecond, ← map_add, krawtchoukReducedBivDiffOp_apply]

/-- The degree-`m` multivariate type-two Krawtchouk eigenpolynomial
`\mathcal{P}_{Km}^{(i)}(x_i, x_{>i}; a_i, a_{>i})`. -/
noncomputable def typeTwoKrawtchoukPoly {n : ℕ} (a : Fin n → ℝ) (i : Fin n) (m : ℕ) :
    MvPolynomial (Fin n) ℝ :=
  MvPolynomial.aeval ![X i, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), X j]
    (krawtchoukTypeTwoBivPoly (a i) (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), a j) m)

theorem typeTwoKrawtchoukPoly_def {n : ℕ} (a : Fin n → ℝ) (i : Fin n) (m : ℕ) :
    typeTwoKrawtchoukPoly a i m =
      MvPolynomial.aeval ![X i, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), X j]
        (krawtchoukTypeTwoBivPoly (a i)
          (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), a j) m) := rfl

@[simp, grind =]
theorem eval_typeTwoKrawtchoukPoly {n : ℕ} (a : Fin n → ℝ) (i : Fin n) (m : ℕ) (x : Fin n → ℝ) :
    eval x (typeTwoKrawtchoukPoly a i m) =
      eval ![x i, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), x j]
        (krawtchoukTypeTwoBivPoly (a i)
          (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), a j) m) :=
  DFunLike.congr_fun (MvPolynomial.algHom_ext fun k ↦ by fin_cases k <;> simp :
    (MvPolynomial.aeval x : MvPolynomial (Fin n) ℝ →ₐ[ℝ] ℝ).comp
      (MvPolynomial.aeval ![X i, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), X j]) =
    MvPolynomial.aeval ![x i, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), x j]) _

@[simp, grind =]
theorem typeTwoKrawtchoukPoly_zero {n : ℕ} (a : Fin n → ℝ) (i : Fin n) :
    typeTwoKrawtchoukPoly a i 0 = 1 := by simp [typeTwoKrawtchoukPoly_def]

/-- Boundary evaluation `\mathcal{P}_{Km}^{(i)}(0, m; a_i, a_{>i}) = (-1)^m m!`. -/
theorem eval_typeTwoKrawtchoukPoly_zero_self {n : ℕ} (a : Fin n → ℝ) (i : Fin n) (m : ℕ)
    (x : Fin n → ℝ) (hxi : x i = 0)
    (hxtail : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), x j = (m : ℝ)) :
    eval x (typeTwoKrawtchoukPoly a i m) = (-1 : ℝ) ^ m * (m.factorial : ℝ) := by
  rw [eval_typeTwoKrawtchoukPoly, hxi, hxtail, eval_krawtchoukTypeTwoBivPoly_zero_self]

private lemma biv_krawtchouk_residuals {n : ℕ} (a : Fin n → ℝ) (i : Fin n) (m : ℕ) (hai : a i ≠ 0) :
    let P := krawtchoukTypeTwoBivPoly (a i) (tailParamSumK a i) m
    (C (a i) * (embedBivPolyK i P - embedBivPolyK i (bivShift 1 0 P)) +
        C (tailParamSumK a i) * (embedBivPolyK i P - embedBivPolyK i (bivShift 0 1 P)) = 0) ∧
      (X i * (embedBivPolyK i P - embedBivPolyK i (bivShift (-1) 0 P)) +
        tailCoordPolyK i * (embedBivPolyK i P - embedBivPolyK i (bivShift 0 (-1) P)) =
          C (m : ℝ) * embedBivPolyK i P) := by
  intro P; refine ⟨?_, ?_⟩
  · have hf := congrArg (embedBivPolyK i)
      (krawtchoukTypeTwoBivPoly_forward_recursion (a i) (tailParamSumK a i) m hai)
    rw [krawtchoukBivForwardOp_apply] at hf
    simp only [map_add, map_mul, aeval_C, algebraMap_eq] at hf; linear_combination -hf
  · have hb := congrArg (embedBivPolyK i)
      (krawtchoukTypeTwoBivPoly_backward_recursion (a i) (tailParamSumK a i) m)
    rw [bivBackwardOp_apply] at hb
    simp only [map_add, map_mul, map_sub, aeval_X, aeval_C,
      Matrix.cons_val_zero, Matrix.cons_val_one, algebraMap_eq] at hb; linear_combination -hb

/-- Eigenrelation `\widetilde{\mathcal H}_{Ki} \mathcal{P}_{Km}^{(i)} = m(a_i + a_{>i})
\mathcal{P}_{Km}^{(i)}`. -/
theorem krawtchoukMinorDiffOp_typeTwoKrawtchoukPoly_self {n : ℕ} (a : Fin n → ℝ) (i : Fin n)
    (m : ℕ) (hai : a i ≠ 0) :
    krawtchoukMinorDiffOp a i (typeTwoKrawtchoukPoly a i m) =
      ((m : ℝ) * (a i + ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), a j)) •
        typeTwoKrawtchoukPoly a i m := by
  rw [typeTwoKrawtchoukPoly_def, krawtchoukMinorDiffOp_embedBivPolyK_self,
    krawtchoukReducedBivDiffOp_krawtchoukTypeTwoBivPoly _ _ m hai, smul_eq_C_mul, smul_eq_C_mul]
  simp only [map_mul, aeval_C, algebraMap_eq]

/-- Zero-mode relation `\widetilde{\mathcal H}_{Kr} \mathcal{P}_{Km}^{(i)} = 0` for `i < r`. -/
theorem krawtchoukMinorDiffOp_typeTwoKrawtchoukPoly_of_gt {n : ℕ} (a : Fin n → ℝ) {i : Fin n}
    {r : ℕ} (hir : (i : ℕ) < r) (m : ℕ) :
    krawtchoukMinorDiffOp a r (typeTwoKrawtchoukPoly a i m) = 0 := by
  rw [typeTwoKrawtchoukPoly_def, krawtchoukMinorDiffOp_apply]
  refine Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun k hk ↦ ?_
  rw [coordShiftExch_embedBivPolyK_of_lt_lt (hir.trans_le (mem_filter.mp hj).2)
    (hir.trans_le (mem_filter.mp hk).2.1), sub_self, mul_zero]

/-- Eigenrelation `\widetilde{\mathcal H}_{Kr} \mathcal{P}_{Km}^{(i)} = m(a_r + \cdots + a_n)
\mathcal{P}_{Km}^{(i)}` for `r ≤ i`. -/
theorem krawtchoukMinorDiffOp_typeTwoKrawtchoukPoly_of_le {n : ℕ} (a : Fin n → ℝ) {i : Fin n}
    {r : ℕ} (hri : r ≤ (i : ℕ)) (m : ℕ) (hai : a i ≠ 0) :
    krawtchoukMinorDiffOp a r (typeTwoKrawtchoukPoly a i m) =
      ((m : ℝ) * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ r ≤ (j : ℕ)), a j) •
        typeTwoKrawtchoukPoly a i m := by
  set M : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ r ≤ (k : ℕ) ∧ (k : ℕ) < (i : ℕ)
  set S : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ (i : ℕ) ≤ (k : ℕ)
  set T : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ i < k
  have hdisj : Disjoint M S := Finset.disjoint_filter.mpr fun k _ h1 h2 ↦ by omega
  have hunion : M ∪ S = Finset.univ.filter fun k : Fin n ↦ r ≤ (k : ℕ) := by
    ext k; simp only [M, S, mem_union, mem_filter, mem_univ, true_and]; omega
  have hiS : i ∈ S := by simp [S]
  have hSerase : S.erase i = T := erase_ge_self_k i
  obtain ⟨hf_res, hb_res⟩ := biv_krawtchouk_residuals a i m hai
  set P := krawtchoukTypeTwoBivPoly (a i) (tailParamSumK a i) m; set E := embedBivPolyK i P
  have hHr : krawtchoukMinorDiffOp a r E =
      krawtchoukSubsetExchangeOp a M E + krawtchoukSubsetExchangeOp a S E +
        (∑ j ∈ M, ∑ k ∈ S, X j * C (a k) * (E - coordShiftExch j k E)) +
        (∑ j ∈ S, ∑ k ∈ M, X j * C (a k) * (E - coordShiftExch j k E)) := by
    rw [krawtchoukMinorDiffOp_def, ← hunion, krawtchoukSubsetExchangeOp_apply,
      Finset.sum_union hdisj]
    have h1 : ∑ j ∈ M, ∑ k ∈ (M ∪ S).erase j, X j * C (a k) * (E - coordShiftExch j k E) =
        krawtchoukSubsetExchangeOp a M E +
          ∑ j ∈ M, ∑ k ∈ S, X j * C (a k) * (E - coordShiftExch j k E) := by
      rw [krawtchoukSubsetExchangeOp_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [show (M ∪ S).erase j = M.erase j ∪ S by
        ext k; by_cases hkj : k = j <;> simp [hkj, Finset.disjoint_left.mp hdisj hj],
        Finset.sum_union (hdisj.mono_left (Finset.erase_subset ..))]
    have h2 : ∑ j ∈ S, ∑ k ∈ (M ∪ S).erase j, X j * C (a k) * (E - coordShiftExch j k E) =
        (∑ j ∈ S, ∑ k ∈ M, X j * C (a k) * (E - coordShiftExch j k E)) +
          krawtchoukSubsetExchangeOp a S E := by
      rw [krawtchoukSubsetExchangeOp_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [show (M ∪ S).erase j = M ∪ S.erase j by
        ext k; by_cases hkj : k = j <;> simp [hkj, Finset.disjoint_right.mp hdisj hj],
        Finset.sum_union (hdisj.mono_right (Finset.erase_subset ..))]
    rw [h1, h2]; ring
  have hMM : krawtchoukSubsetExchangeOp a M E = 0 := by
    rw [krawtchoukSubsetExchangeOp_apply]
    refine Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun k hk ↦ ?_
    rw [coordShiftExch_eq_comp, coordShiftNeg_embedBivPolyK_of_gt (mem_filter.mp hj).2.2,
      coordShiftPos_embedBivPolyK_of_gt (mem_filter.mp (mem_erase.mp hk).2).2.2, sub_self, mul_zero]
  have hMS : (∑ j ∈ M, ∑ k ∈ S, X j * C (a k) * (E - coordShiftExch j k E)) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_; have hji : j < i := (mem_filter.mp hj).2.2
    rw [← Finset.add_sum_erase S _ hiS, hSerase, coordShiftExch_eq_comp,
      coordShiftNeg_embedBivPolyK_of_gt hji, coordShiftPos_embedBivPolyK_self,
      show ∑ k ∈ T, X j * C (a k) * (E - coordShiftExch j k E) =
        X j * C (tailParamSumK a i) * (E - embedBivPolyK i (bivShift 0 1 P)) by
        rw [map_sum, Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun k hk ↦ by
          rw [coordShiftExch_eq_comp, coordShiftNeg_embedBivPolyK_of_gt hji,
            coordShiftPos_embedBivPolyK_of_lt (mem_filter.mp hk).2]]
    linear_combination X j * hf_res
  have hSM : (∑ j ∈ S, ∑ k ∈ M, X j * C (a k) * (E - coordShiftExch j k E)) =
      ((m : ℝ) * ∑ k ∈ M, a k) • E := by
    rw [← Finset.add_sum_erase S _ hiS, hSerase]
    have hiTerm : ∑ k ∈ M, X i * C (a k) * (E - coordShiftExch i k E) =
        C (∑ k ∈ M, a k) * (X i * (E - embedBivPolyK i (bivShift (-1) 0 P))) := by
      rw [map_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [coordShiftExch_eq_comp, coordShiftNeg_embedBivPolyK_self,
        coordShiftPos_embedBivPolyK_of_gt (mem_filter.mp hk).2.2]; ring
    have hTTerm : ∑ j ∈ T, ∑ k ∈ M, X j * C (a k) * (E - coordShiftExch j k E) =
        C (∑ k ∈ M, a k) * (tailCoordPolyK i * (E - embedBivPolyK i (bivShift 0 (-1) P))) := by
      rw [Finset.sum_comm, Finset.sum_congr rfl (fun k hk ↦ ?_), ← Finset.sum_mul, map_sum]
      rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [coordShiftExch_eq_comp, coordShiftNeg_embedBivPolyK_of_lt (mem_filter.mp hj).2,
        coordShiftPos_embedBivPolyK_of_gt (mem_filter.mp hk).2.2]; ring
    rw [hiTerm, hTTerm, ← mul_add, hb_res, smul_eq_C_mul, map_mul C]; ring
  have hsum_split : (∑ k ∈ M, a k) + (a i + tailParamSumK a i) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ r ≤ (j : ℕ)), a j := by
    rw [← hunion, Finset.sum_union hdisj, ← Finset.add_sum_erase S _ hiS, hSerase]
  have hself := krawtchoukMinorDiffOp_typeTwoKrawtchoukPoly_self a i m hai
  rw [typeTwoKrawtchoukPoly_def] at hself ⊢
  rw [hHr, hMM, zero_add, hMS, add_zero, hSM, ← krawtchoukMinorDiffOp_def, hself, ← add_smul]
  congr 1; linear_combination (m : ℝ) * hsum_split

/-- Eigenrelation `\widetilde{\mathcal H}_{KT} \mathcal{P}_{Km}^{(i)} = m(|a|+1)
\mathcal{P}_{Km}^{(i)}`. -/
theorem krawtchoukTotalDiffOp_typeTwoKrawtchoukPoly {n : ℕ} (a : Fin n → ℝ) (N : ℝ) (i : Fin n)
    (m : ℕ) (hai : a i ≠ 0) :
    krawtchoukTotalDiffOp a N (typeTwoKrawtchoukPoly a i m) =
      ((m : ℝ) * (∑ j : Fin n, a j + 1)) • typeTwoKrawtchoukPoly a i m := by
  obtain ⟨hf_res, hb_res⟩ := biv_krawtchouk_residuals a i m hai
  set P := krawtchoukTypeTwoBivPoly (a i) (tailParamSumK a i) m; set E := embedBivPolyK i P
  have h0 : krawtchoukBirthDeathDiffOp a N (typeTwoKrawtchoukPoly a i m) =
      (m : ℝ) • typeTwoKrawtchoukPoly a i m := by
    rw [typeTwoKrawtchoukPoly_def, krawtchoukBirthDeathDiffOp_apply]
    set L : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j < i
    set S : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ (i : ℕ) ≤ (j : ℕ)
    set T : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ i < j
    have hdisj : Disjoint L S := Finset.disjoint_filter.mpr fun j _ h1 h2 ↦ by
      rw [Fin.lt_def] at h1; omega
    have hunion : L ∪ S = Finset.univ := by
      ext j; simp only [L, S, mem_union, mem_filter, mem_univ, true_and, Fin.lt_def]
      exact iff_true_intro (lt_or_ge (j : ℕ) (i : ℕ))
    have hiS : i ∈ S := by simp [S]
    have hSerase : S.erase i = T := erase_ge_self_k i
    have hB : ∑ j : Fin n, (C N - totalCoordPoly n) * C (a j) * (E - coordShiftPos j E) = 0 := by
      rw [← hunion, Finset.sum_union hdisj, ← Finset.add_sum_erase S _ hiS, hSerase,
        Finset.sum_eq_zero fun j hj ↦ by
          rw [coordShiftPos_embedBivPolyK_of_gt (mem_filter.mp hj).2, sub_self, mul_zero],
        zero_add, coordShiftPos_embedBivPolyK_self,
        show ∑ j ∈ T, (C N - totalCoordPoly n) * C (a j) * (E - coordShiftPos j E) =
          (C N - totalCoordPoly n) * C (tailParamSumK a i) *
            (E - embedBivPolyK i (bivShift 0 1 P)) by
          rw [map_sum, Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun j hj ↦ by
            rw [coordShiftPos_embedBivPolyK_of_lt (mem_filter.mp hj).2]]
      linear_combination (C N - totalCoordPoly n) * hf_res
    have hD : ∑ j : Fin n, X j * (E - coordShiftNeg j E) = (m : ℝ) • E := by
      rw [← hunion, Finset.sum_union hdisj, ← Finset.add_sum_erase S _ hiS, hSerase,
        Finset.sum_eq_zero fun j hj ↦ by
          rw [coordShiftNeg_embedBivPolyK_of_gt (mem_filter.mp hj).2, sub_self, mul_zero],
        zero_add, coordShiftNeg_embedBivPolyK_self,
        show ∑ j ∈ T, X j * (E - coordShiftNeg j E) =
          tailCoordPolyK i * (E - embedBivPolyK i (bivShift 0 (-1) P)) by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j hj ↦ by
            rw [coordShiftNeg_embedBivPolyK_of_lt (mem_filter.mp hj).2], hb_res, smul_eq_C_mul]
    rw [hB, hD, zero_add]
  rw [krawtchoukTotalDiffOp_apply, h0,
    krawtchoukMinorDiffOp_typeTwoKrawtchoukPoly_of_le a (Nat.zero_le _) m hai, ← add_smul,
    show (Finset.univ.filter fun j : Fin n ↦ 0 ≤ (j : ℕ)) = Finset.univ by ext j; simp]
  congr 1; ring

/-- Mutual orthogonality of type-two Krawtchouk polynomials `\mathcal{P}_{Km}^{(i)}` and
`\mathcal{P}_{Km}^{(j)}` (`i ≠ j`, `1 ≤ m`) under the multinomial inner product. -/
theorem krawtchoukWeightedInner_typeTwoKrawtchoukPoly_eq_zero {n : ℕ} {a : Fin n → ℝ} (N : ℕ)
    (ha : ∀ r, 0 < a r) {i j : Fin n} (hij : i ≠ j) {m : ℕ} (hm : 1 ≤ m) :
    krawtchoukWeightedInner a N
      (typeTwoKrawtchoukPoly a i m) (typeTwoKrawtchoukPoly a j m) = 0 := by
  have horth_lt : ∀ {u v : Fin n}, u < v →
      krawtchoukWeightedInner a N (typeTwoKrawtchoukPoly a u m) (typeTwoKrawtchoukPoly a v m) = 0 :=
    fun {u v} huv ↦ by
      have hsymm := krawtchoukWeightedInner_krawtchoukMinorDiffOp_symm a N (v : ℕ)
        (typeTwoKrawtchoukPoly a u m) (typeTwoKrawtchoukPoly a v m)
      rw [krawtchoukMinorDiffOp_typeTwoKrawtchoukPoly_of_gt a huv m,
        krawtchoukMinorDiffOp_typeTwoKrawtchoukPoly_self a v m (ha v).ne',
        krawtchoukWeightedInner_def, krawtchoukWeightedInner_def] at hsymm
      simp only [map_zero, zero_mul, sum_const_zero, smul_eq_C_mul, map_mul, eval_C] at hsymm
      have hmul : ((m : ℝ) * (a v + ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ v < j), a j)) *
          krawtchoukWeightedInner a N (typeTwoKrawtchoukPoly a u m) (typeTwoKrawtchoukPoly a v m) =
            0 := by
        rw [krawtchoukWeightedInner_def, Finset.mul_sum, hsymm]
        exact sum_congr rfl fun x _ ↦ by ring
      exact (mul_eq_zero.mp hmul).resolve_left (mul_pos (Nat.cast_pos.mpr (by omega))
        (add_pos_of_pos_of_nonneg (ha v) (sum_nonneg fun k _ ↦ (ha k).le))).ne'
  rcases lt_trichotomy i j with hij_lt | rfl | hji_lt
  · exact horth_lt hij_lt
  · exact absurd rfl hij
  · rw [krawtchoukWeightedInner_comm]; exact horth_lt hji_lt

end TypeTwoKrawtchouk
end Papers.arxiv_2305_09170
