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
public import Papers.arxiv_2305_09170.GeneralEigenpoly
public import Papers.arxiv_2305_09170.MultivariateKrawtchoukOps

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Multivariate Meixner Difference Operators and Negative Multinomial Measure

Formalization of the first part of Section 6 (`\label{sec:newmMei}`, lines 1438–1473) of Ryu Sasaki,
"Multivariate Hahn polynomials and difference equations" (`arXiv:2305.09170v3`) under standard
Lean axioms:

* Multivariate Meixner difference operators, degree preservation, and mutual commutativity.
* Negative multinomial distribution, detailed balance, summability,
  normalization `∑' x, W_M(x; a, β) = 1`, and `tsum` symmetry of the Meixner difference operators.
-/

@[expose] public section

namespace Papers.arxiv_2305_09170

open MvPolynomial Finset Filter
open scoped Topology

/-! ### 1. Multivariate Meixner Difference Operators -/

section MeixnerOperators

/-- Birth-death Meixner difference operator `\widetilde{\mathcal H}_{M0}`. -/
noncomputable def meixnerBirthDeathDiffOp {n : ℕ} (a : Fin n → ℝ) (β : ℝ) :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ where
  toFun p := ∑ j : Fin n, (C β + totalCoordPoly n) * C (a j) * (p - coordShiftPos j p) +
    ∑ j : Fin n, X j * (p - coordShiftNeg j p)
  map_add' p q := by
    simp only [map_add, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  map_smul' r p := by
    simp only [smul_eq_C_mul, RingHom.id_apply, map_mul, coordShiftPos_C, coordShiftNeg_C,
      Finset.mul_sum, mul_add]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem meixnerBirthDeathDiffOp_def {n : ℕ} (a : Fin n → ℝ) (β : ℝ) (p : MvPolynomial (Fin n) ℝ) :
    meixnerBirthDeathDiffOp a β p =
      ∑ j : Fin n, (C β + totalCoordPoly n) * C (a j) * (p - coordShiftPos j p) +
        ∑ j : Fin n, X j * (p - coordShiftNeg j p) := rfl

@[simp, grind =]
theorem meixnerBirthDeathDiffOp_apply {n : ℕ} (a : Fin n → ℝ) (β : ℝ)
    (p : MvPolynomial (Fin n) ℝ) :
    meixnerBirthDeathDiffOp a β p =
      ∑ j : Fin n, (C β + totalCoordPoly n) * C (a j) * (p - coordShiftPos j p) +
        ∑ j : Fin n, X j * (p - coordShiftNeg j p) := rfl

/-- Factored form `\widetilde{\mathcal H}_{M0}(p) =
\sum_j ((\beta + |x|)a_j - x_j e^{-\partial_j})(1 - e^{\partial_j}) p`. -/
theorem meixnerBirthDeathDiffOp_apply_factored {n : ℕ} (a : Fin n → ℝ) (β : ℝ)
    (p : MvPolynomial (Fin n) ℝ) :
    meixnerBirthDeathDiffOp a β p =
      ∑ j : Fin n, ((C β + totalCoordPoly n) * C (a j) * (p - coordShiftPos j p) -
        X j * coordShiftNeg j (p - coordShiftPos j p)) := by
  rw [meixnerBirthDeathDiffOp_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_sub, coordShiftNeg_coordShiftPos]; ring

/-- Nested exchange Meixner operator `\widetilde{\mathcal H}_{Mr} = -\widetilde{\mathcal
H}_{Kr}`. -/
noncomputable def meixnerMinorDiffOp {n : ℕ} (a : Fin n → ℝ) (r : ℕ) :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ := -krawtchoukMinorDiffOp a r

theorem meixnerMinorDiffOp_def {n : ℕ} (a : Fin n → ℝ) (r : ℕ) :
    meixnerMinorDiffOp a r = -krawtchoukMinorDiffOp a r := rfl

theorem meixnerMinorDiffOp_apply {n : ℕ} (a : Fin n → ℝ) (r : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    meixnerMinorDiffOp a r p =
      -(∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ r ≤ (j : ℕ)),
        ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ r ≤ (k : ℕ) ∧ k ≠ j),
          X j * C (a k) * (p - coordShiftExch j k p)) := by
  rw [meixnerMinorDiffOp_def, LinearMap.neg_apply, krawtchoukMinorDiffOp_apply]

@[simp]
theorem meixnerMinorDiffOp_zero {n : ℕ} (a : Fin n → ℝ) :
    meixnerMinorDiffOp a 0 = -krawtchoukSubsetExchangeOp a Finset.univ := by
  simp [meixnerMinorDiffOp_def]

/-- Commuting family of `n` Meixner difference operators indexed by `i : Fin n`. -/
noncomputable def meixnerDiffOpFamily {n : ℕ} (a : Fin n → ℝ) (β : ℝ) (i : Fin n) :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ :=
  if (i : ℕ) = 0 then meixnerBirthDeathDiffOp a β else meixnerMinorDiffOp a ((i : ℕ) - 1)

theorem meixnerDiffOpFamily_def {n : ℕ} (a : Fin n → ℝ) (β : ℝ) (i : Fin n) :
    meixnerDiffOpFamily a β i =
      if (i : ℕ) = 0 then meixnerBirthDeathDiffOp a β else meixnerMinorDiffOp a ((i : ℕ) - 1) := rfl

/-- Total Meixner difference operator `\widetilde{\mathcal H}_{MT}`. -/
noncomputable def meixnerTotalDiffOp {n : ℕ} (a : Fin n → ℝ) (β : ℝ) :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ :=
  meixnerBirthDeathDiffOp a β + meixnerMinorDiffOp a 0

theorem meixnerTotalDiffOp_def {n : ℕ} (a : Fin n → ℝ) (β : ℝ) :
    meixnerTotalDiffOp a β = meixnerBirthDeathDiffOp a β + meixnerMinorDiffOp a 0 := rfl

@[simp, grind =]
theorem meixnerTotalDiffOp_apply {n : ℕ} (a : Fin n → ℝ) (β : ℝ) (p : MvPolynomial (Fin n) ℝ) :
    meixnerTotalDiffOp a β p = meixnerBirthDeathDiffOp a β p + meixnerMinorDiffOp a 0 p := rfl

@[grind =]
theorem eval_meixnerTotalDiffOp {n : ℕ} (a : Fin n → ℝ) (β : ℝ) (x : Fin n → ℝ)
    (p : MvPolynomial (Fin n) ℝ) :
    eval x (meixnerTotalDiffOp a β p) =
      ∑ j : Fin n, (β + ∑ r : Fin n, x r) * a j * (eval x p - eval (x + Pi.single j 1) p) +
        ∑ j : Fin n, x j * (eval x p - eval (x - Pi.single j 1) p) -
        ∑ j : Fin n, ∑ k ∈ Finset.univ.erase j,
          x j * a k * (eval x p - eval (x - Pi.single j 1 + Pi.single k 1) p) := by
  rw [meixnerTotalDiffOp_apply, meixnerBirthDeathDiffOp_apply, meixnerMinorDiffOp_zero,
    LinearMap.neg_apply, krawtchoukSubsetExchangeOp_apply]; simp [sub_eq_add_neg, add_assoc]

private lemma totalDegree_neg_m {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    (-p).totalDegree = p.totalDegree :=
  le_antisymm (by rw [← neg_one_smul ℝ p]; exact totalDegree_smul_le _ _)
    (by have h := totalDegree_smul_le (-1 : ℝ) (-p); rwa [neg_one_smul, neg_neg] at h)

private lemma totalDegree_mul_sub_taylor_le_m {n M : ℕ} {q p : MvPolynomial (Fin n) ℝ}
    (hq : q.totalDegree ≤ 1) (hp : p.totalDegree ≤ M) (h : Fin n → ℝ) :
    (q * (p - taylor h p)).totalDegree ≤ M := by
  rw [show p - taylor h p = -fwdDiff h p by rw [fwdDiff_apply, neg_sub]]
  by_cases hp0 : p.totalDegree = 0
  · simp [show fwdDiff h p = 0 by
      simpa using iterate_fwdDiff_eq_zero_of_totalDegree_lt h (k := 1) (p := p) (by omega)]
  · refine (totalDegree_mul _ _).trans ?_; rw [totalDegree_neg_m]
    have := totalDegree_fwdDiff_le h p; omega

/-- `meixnerTotalDiffOp` preserves `restrictTotalDegree (Fin n) ℝ M`. -/
theorem meixnerTotalDiffOp_mem_restrictTotalDegree {n M : ℕ} (a : Fin n → ℝ) (β : ℝ)
    {p : MvPolynomial (Fin n) ℝ} (hp : p ∈ restrictTotalDegree (Fin n) ℝ M) :
    meixnerTotalDiffOp a β p ∈ restrictTotalDegree (Fin n) ℝ M := by
  rw [mem_restrictTotalDegree] at hp ⊢
  rw [meixnerTotalDiffOp_apply, meixnerBirthDeathDiffOp_apply, meixnerMinorDiffOp_zero,
    LinearMap.neg_apply, krawtchoukSubsetExchangeOp_apply]
  have htot1 : (totalCoordPoly n).totalDegree ≤ 1 :=
    totalDegree_finsetSum_le fun r _ ↦ by simp [totalDegree_X]
  refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
  · refine totalDegree_finsetSum_le fun j _ ↦ ?_; rw [coordShiftPos_def, taylorAlgEquiv_apply]
    refine totalDegree_mul_sub_taylor_le_m ?_ hp _
    refine (totalDegree_mul _ _).trans ?_; rw [totalDegree_C, add_zero]
    exact (totalDegree_add _ _).trans (max_le (by rw [totalDegree_C]; exact Nat.zero_le 1) htot1)
  · exact totalDegree_finsetSum_le fun j _ ↦ by
      rw [coordShiftNeg_def, taylorAlgEquiv_apply]
      exact totalDegree_mul_sub_taylor_le_m (by simp [totalDegree_X]) hp _
  · rw [totalDegree_neg_m]
    exact totalDegree_finsetSum_le fun j _ ↦ totalDegree_finsetSum_le fun k _ ↦ by
      rw [coordShiftExch_def, taylorAlgEquiv_apply]
      exact totalDegree_mul_sub_taylor_le_m
        ((totalDegree_mul _ _).trans (by rw [totalDegree_X, totalDegree_C])) hp _

/-- Any two nested Meixner minor exchange operators commute. -/
theorem commute_meixnerMinorDiffOp {n : ℕ} (a : Fin n → ℝ) (r s : ℕ) :
    Commute (meixnerMinorDiffOp a r) (meixnerMinorDiffOp a s) :=
  (commute_krawtchoukMinorDiffOp a r s).neg_left.neg_right

private lemma commute_subsetBackwardOp_univ_krawtchoukExchange {n : ℕ} (a : Fin n → ℝ)
    (S : Finset (Fin n)) :
    Commute (subsetBackwardOp Finset.univ) (krawtchoukSubsetExchangeOp a S) := by
  refine LinearMap.ext fun p ↦ MvPolynomial.funext fun x ↦ ?_
  simp only [mul_apply_eq_comp, subsetBackwardOp_apply, krawtchoukSubsetExchangeOp_apply,
    map_sum, map_mul, map_sub, eval_X, eval_C, eval_coordShiftNeg, eval_coordShiftExch]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
  have hker : k ∈ (Finset.univ : Finset (Fin n)).erase j :=
    Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩
  rw [← add_sum_erase univ _ (mem_univ j), ← add_sum_erase (univ.erase j) _ hker,
    ← add_sum_erase univ _ (mem_univ j), ← add_sum_erase (univ.erase j) _ hker]
  have hrest :
      (∑ m ∈ (univ.erase j).erase k, x m * ((x - Pi.single m 1 : Fin n → ℝ) j * a k *
        (eval (x - Pi.single m 1) p -
          eval (x - Pi.single m 1 - Pi.single j 1 + Pi.single k 1) p))) =
      ∑ m ∈ (univ.erase j).erase k, x j * a k * (x m * (eval (x - Pi.single m 1) p) -
        (x - Pi.single j 1 + Pi.single k 1 : Fin n → ℝ) m *
          (eval (x - Pi.single j 1 + Pi.single k 1 - Pi.single m 1) p)) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmk : m ≠ k := (Finset.mem_erase.mp hm).1
    have hmj : m ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
    have hmj_val : (x - Pi.single m 1 : Fin n → ℝ) j = x j := by simp [hmj.symm]
    have hm_val : (x - Pi.single j 1 + Pi.single k 1 : Fin n → ℝ) m = x m := by
      simp [hmj.symm, hmk.symm]
    have hsh : x - Pi.single m 1 - Pi.single j 1 + Pi.single k 1 =
        x - Pi.single j 1 + Pi.single k 1 - Pi.single m 1 := by abel
    rw [hmj_val, hm_val, hsh]; ring
  have h1 : x - Pi.single j 1 - Pi.single j 1 + Pi.single k 1 =
      x - Pi.single j 1 * 2 + Pi.single k 1 := by ext i; simp; ring
  have h1_rhs : x - Pi.single j 1 + Pi.single k 1 - Pi.single j 1 =
      x - Pi.single j 1 * 2 + Pi.single k 1 := by ext i; simp; ring
  have h2 : x - Pi.single k 1 - Pi.single j 1 + Pi.single k 1 = x - Pi.single j 1 := by abel
  have h3 : x - Pi.single j 1 + Pi.single k 1 - Pi.single k 1 = x - Pi.single j 1 := by abel
  have hjj : (x - Pi.single j 1 : Fin n → ℝ) j = x j - 1 := by simp
  have hkj_val : (x - Pi.single k 1 : Fin n → ℝ) j = x j := by simp [hkj.symm]
  have hjk_j : (x - Pi.single j 1 + Pi.single k 1 : Fin n → ℝ) j = x j - 1 := by simp [hkj.symm]
  have hjk_k : (x - Pi.single j 1 + Pi.single k 1 : Fin n → ℝ) k = x k + 1 := by simp [hkj]
  rw [h1, h1_rhs, h2, h3, hjj, hkj_val, hjk_j, hjk_k, hrest, ← add_assoc, ← add_assoc]
  refine congrArg₂ (· + ·) ?_ rfl
  generalize eval (x - Pi.single j 1) p = Pj; generalize eval (x - Pi.single k 1) p = Pk
  generalize eval (x - Pi.single j 1 * 2 + Pi.single k 1) p = Pjk; ring

/-- `meixnerBirthDeathDiffOp` commutes with `meixnerMinorDiffOp`. -/
theorem commute_meixnerBirthDeathDiffOp_meixnerMinorDiffOp {n : ℕ} (a : Fin n → ℝ) (β : ℝ)
    (r : ℕ) : Commute (meixnerBirthDeathDiffOp a β) (meixnerMinorDiffOp a r) := by
  by_cases hr : r + 1 < n
  · have h0 := commute_krawtchoukDiffOpFamily a (-β) ⟨0, by omega⟩ ⟨r + 1, hr⟩
    simp only [krawtchoukDiffOpFamily_def, ↓reduceIte,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero r)), Nat.add_sub_cancel] at h0
    have hdiff : ∀ p : MvPolynomial (Fin n) ℝ,
        meixnerBirthDeathDiffOp a β p + krawtchoukBirthDeathDiffOp a (-β) p =
          (2 : ℝ) • (totalCoordPoly n * p - subsetBackwardOp Finset.univ p) := fun p ↦ by
      rw [meixnerBirthDeathDiffOp_apply, krawtchoukBirthDeathDiffOp_apply, subsetBackwardOp_apply]
      simp only [map_neg, smul_eq_C_mul, map_ofNat]
      have hcancel : (∑ j : Fin n, (C β + totalCoordPoly n) * C (a j) * (p - coordShiftPos j p)) +
          ∑ j : Fin n, (-C β - totalCoordPoly n) * C (a j) * (p - coordShiftPos j p) = 0 := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_eq_zero fun j _ ↦ by ring
      have hsum_id : (∑ j : Fin n, X j * (p - coordShiftNeg j p)) +
          (∑ j : Fin n, X j * coordShiftNeg j p) = totalCoordPoly n * p := by
        rw [← Finset.sum_add_distrib, totalCoordPoly_def, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      linear_combination hcancel + 2 * hsum_id
    have hinv : ∀ q : MvPolynomial (Fin n) ℝ,
        krawtchoukMinorDiffOp a r (totalCoordPoly n * q) =
          totalCoordPoly n * krawtchoukMinorDiffOp a r q := fun q ↦ by
      simp only [krawtchoukMinorDiffOp_apply, map_mul]; conv_rhs => rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; conv_rhs => rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by simp only [coordShiftExch_totalCoordPoly]; ring
    have hGc := LinearMap.congr_fun (commute_subsetBackwardOp_univ_krawtchoukExchange a
      (Finset.univ.filter fun j : Fin n ↦ r ≤ (j : ℕ))).eq
    rw [← krawtchoukMinorDiffOp_def] at hGc
    have hk0 := LinearMap.congr_fun h0.eq; simp only [mul_apply_eq_comp] at hGc hk0
    refine LinearMap.ext fun p ↦ ?_; simp only [mul_apply_eq_comp]
    have h1 := congrArg (krawtchoukMinorDiffOp a r) (hdiff p)
    have h2 := hdiff (krawtchoukMinorDiffOp a r p)
    rw [meixnerMinorDiffOp_def, LinearMap.neg_apply, LinearMap.neg_apply, map_neg]; congr 1
    rw [map_add, LinearMap.map_smul, map_sub, hinv, ← hGc] at h1; linear_combination h2 - h1 - hk0 p
  · have hzero : meixnerMinorDiffOp a r = 0 := by
      refine LinearMap.ext fun p ↦ ?_; rw [meixnerMinorDiffOp_apply, LinearMap.zero_apply]
      have hsum0 : ∑ j ∈ univ.filter (fun j : Fin n ↦ r ≤ (j : ℕ)),
          ∑ k ∈ univ.filter (fun k : Fin n ↦ r ≤ (k : ℕ) ∧ k ≠ j),
            X j * C (a k) * (p - coordShiftExch j k p) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun k hk ↦ by
          have hjr := (mem_filter.mp hj).2; have hkr := (mem_filter.mp hk).2.1
          have hne : (k : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne (mem_filter.mp hk).2.2; omega
      rw [hsum0, neg_zero]
    rw [hzero]; exact Commute.zero_right _

/-- All operators in `meixnerDiffOpFamily` mutually commute. -/
theorem commute_meixnerDiffOpFamily {n : ℕ} (a : Fin n → ℝ) (β : ℝ) (i j : Fin n) :
    Commute (meixnerDiffOpFamily a β i) (meixnerDiffOpFamily a β j) := by
  rw [meixnerDiffOpFamily_def, meixnerDiffOpFamily_def]; split_ifs
  · exact Commute.refl _
  · exact commute_meixnerBirthDeathDiffOp_meixnerMinorDiffOp a β _
  · exact (commute_meixnerBirthDeathDiffOp_meixnerMinorDiffOp a β _).symm
  · exact commute_meixnerMinorDiffOp a _ _

/-- The total Meixner difference operator commutes with every operator in
`meixnerDiffOpFamily`. -/
theorem commute_meixnerTotalDiffOp_meixnerDiffOpFamily {n : ℕ} (a : Fin n → ℝ) (β : ℝ)
    (i : Fin n) : Commute (meixnerTotalDiffOp a β) (meixnerDiffOpFamily a β i) := by
  rw [meixnerTotalDiffOp_def, meixnerDiffOpFamily_def]; refine Commute.add_left ?_ ?_
  · split_ifs <;>
      [exact Commute.refl _; exact commute_meixnerBirthDeathDiffOp_meixnerMinorDiffOp a β _]
  · split_ifs <;>
      [exact (commute_meixnerBirthDeathDiffOp_meixnerMinorDiffOp a β 0).symm;
       exact commute_meixnerMinorDiffOp a 0 _]

end MeixnerOperators

/-! ### 2. Negative Multinomial Distribution and `tsum` Symmetry -/

section NegMultinomialMeasure

/-- The negative multinomial probability weight
`W_M(x; a, β) = ((β)_{|x|} ∏_i a_i^{x_i} / ∏_i x_i!) (1 - |a|)^β`. -/
noncomputable def negMultinomialWeight {n : ℕ} (a : Fin n → ℝ) (β : ℝ) (x : Fin n → ℕ) : ℝ :=
  (((ascPochhammer ℝ (∑ i : Fin n, x i)).eval β * ∏ i : Fin n, a i ^ x i) /
    ∏ i : Fin n, ((x i).factorial : ℝ)) * (1 - ∑ i : Fin n, a i) ^ β

theorem negMultinomialWeight_def {n : ℕ} (a : Fin n → ℝ) (β : ℝ) (x : Fin n → ℕ) :
    negMultinomialWeight a β x =
      (((ascPochhammer ℝ (∑ i : Fin n, x i)).eval β * ∏ i : Fin n, a i ^ x i) /
        ∏ i : Fin n, ((x i).factorial : ℝ)) * (1 - ∑ i : Fin n, a i) ^ β := rfl

/-- Strict positivity of `negMultinomialWeight a β x` for `a_i > 0`, `|a| < 1`, and `β > 0`. -/
theorem negMultinomialWeight_pos {n : ℕ} {a : Fin n → ℝ} {β : ℝ} (ha : ∀ i, 0 < a i)
    (hsum : ∑ i : Fin n, a i < 1) (hβ : 0 < β) (x : Fin n → ℕ) :
    0 < negMultinomialWeight a β x := by
  rw [negMultinomialWeight_def]
  exact mul_pos (div_pos (mul_pos (ascPochhammer_pos _ β hβ)
    (Finset.prod_pos fun i _ ↦ pow_pos (ha i) _))
    (Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (x i).factorial_pos))
    (Real.rpow_pos_of_pos (sub_pos.mpr hsum) β)

/-- Birth-death detailed balance
`(β + |x|) a_j W_M(x; a, β) = (x_j + 1) W_M(x + e_j; a, β)`. -/
theorem negMultinomialWeight_detailed_balance_bd {n : ℕ} (a : Fin n → ℝ) (β : ℝ)
    (x : Fin n → ℕ) (j : Fin n) :
    (β + ∑ i : Fin n, (x i : ℝ)) * a j * negMultinomialWeight a β x =
      ((x j : ℝ) + 1) * negMultinomialWeight a β (x + Pi.single j 1) := by
  set x' : Fin n → ℕ := x + Pi.single j 1
  have hs' : ∑ i : Fin n, x' i = (∑ i : Fin n, x i) + 1 := by
    simp [x', Finset.sum_add_distrib, Finset.sum_pi_single']
  have hxj' : x' j = x j + 1 := by simp [x']
  have hpoch : (ascPochhammer ℝ (∑ i : Fin n, x' i)).eval β =
      (ascPochhammer ℝ (∑ i : Fin n, x i)).eval β * (β + ∑ i : Fin n, (x i : ℝ)) := by
    rw [hs', ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_natCast, Nat.cast_sum]
  have hfac : ((x j : ℝ) + 1) * ∏ i : Fin n, ((x i).factorial : ℝ) =
      ∏ i : Fin n, ((x' i).factorial : ℝ) := by
    have her : ∏ i ∈ univ.erase j, ((x' i).factorial : ℝ) =
        ∏ i ∈ univ.erase j, ((x i).factorial : ℝ) :=
      prod_congr rfl fun i hi ↦ by simp [x', (Finset.mem_erase.mp hi).1]
    rw [← mul_prod_erase univ _ (mem_univ j), ← mul_prod_erase univ _ (mem_univ j),
      her, hxj', Nat.factorial_succ]; push_cast; ring
  have hpow : a j * ∏ i : Fin n, a i ^ x i = ∏ i : Fin n, a i ^ x' i := by
    have her : ∏ i ∈ univ.erase j, a i ^ x' i = ∏ i ∈ univ.erase j, a i ^ x i :=
      prod_congr rfl fun i hi ↦ by simp [x', (Finset.mem_erase.mp hi).1]
    rw [← mul_prod_erase univ _ (mem_univ j), ← mul_prod_erase univ _ (mem_univ j),
      her, hxj', pow_succ']; ring
  have hp_ne : (∏ i : Fin n, ((x i).factorial : ℝ)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ ↦ (Nat.cast_ne_zero (R := ℝ)).mpr (x i).factorial_ne_zero
  simp only [negMultinomialWeight_def]; rw [hpoch, ← hfac, ← hpow]
  field_simp [hp_ne, (by positivity : (x j : ℝ) + 1 ≠ 0)]

/-- Exchange detailed balance
`x_j a_k W_M(x; a, β) = (x_k + 1) a_j W_M(x - e_j + e_k; a, β)`. -/
theorem negMultinomialWeight_detailed_balance_exch {n : ℕ} (a : Fin n → ℝ) (β : ℝ)
    (x : Fin n → ℕ) {j k : Fin n} (hjk : j ≠ k) (hj : 0 < x j) :
    ((x j : ℝ) * a k) * negMultinomialWeight a β x =
      (((x k : ℝ) + 1) * a j) * negMultinomialWeight a β (x - Pi.single j 1 + Pi.single k 1) := by
  set x' : Fin n → ℕ := x - Pi.single j 1 + Pi.single k 1
  have hxj : x j = x' j + 1 := by simp [x', hjk]; omega
  have hxk' : x' k = x k + 1 := by simp [x', hjk.symm]
  have hk_er : k ∈ univ.erase j := Finset.mem_erase.mpr ⟨hjk.symm, mem_univ k⟩
  have hfac : ((x k : ℝ) + 1) * ∏ i : Fin n, ((x i).factorial : ℝ) =
      (x j : ℝ) * ∏ i : Fin n, ((x' i).factorial : ℝ) := by
    have her : ∏ i ∈ (univ.erase j).erase k, ((x' i).factorial : ℝ) =
        ∏ i ∈ (univ.erase j).erase k, ((x i).factorial : ℝ) := prod_congr rfl fun i hi ↦ by
      simp [x', (Finset.mem_erase.mp hi).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1]
    rw [← mul_prod_erase univ _ (mem_univ j), ← mul_prod_erase univ _ (mem_univ j),
      ← mul_prod_erase (univ.erase j) _ hk_er, ← mul_prod_erase (univ.erase j) _ hk_er,
      her, hxj, hxk', Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  have hpow : a k * ∏ i : Fin n, a i ^ x i = a j * ∏ i : Fin n, a i ^ x' i := by
    have her : ∏ i ∈ (univ.erase j).erase k, a i ^ x' i =
        ∏ i ∈ (univ.erase j).erase k, a i ^ x i := prod_congr rfl fun i hi ↦ by
      simp [x', (Finset.mem_erase.mp hi).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1]
    rw [← mul_prod_erase univ _ (mem_univ j), ← mul_prod_erase univ _ (mem_univ j),
      ← mul_prod_erase (univ.erase j) _ hk_er, ← mul_prod_erase (univ.erase j) _ hk_er,
      her, hxj, hxk', pow_succ', pow_succ']; ring
  have hp1 : (∏ i : Fin n, ((x i).factorial : ℝ)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ ↦ (Nat.cast_ne_zero (R := ℝ)).mpr (x i).factorial_ne_zero
  have hp2 : (∏ i : Fin n, ((x' i).factorial : ℝ)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ ↦ (Nat.cast_ne_zero (R := ℝ)).mpr (x' i).factorial_ne_zero
  rw [negMultinomialWeight_def, negMultinomialWeight_def, sum_stepExchAt_fn x hjk hj]
  have h1 : (((x j : ℝ) * a k) * (((ascPochhammer ℝ (∑ i, x i)).eval β * ∏ i, a i ^ x i) /
      ∏ i, ((x i).factorial : ℝ))) =
      (((x k : ℝ) + 1) * a j) * (((ascPochhammer ℝ (∑ i, x i)).eval β * ∏ i, a i ^ x' i) /
        ∏ i, ((x' i).factorial : ℝ)) := by
    field_simp [hp1, hp2]
    calc ((x j : ℝ) * a k * (ascPochhammer ℝ (∑ i, x i)).eval β * ∏ i, a i ^ x i) *
          ∏ i, ((x' i).factorial : ℝ)
        = (ascPochhammer ℝ (∑ i, x i)).eval β * (a k * ∏ i, a i ^ x i) *
            ((x j : ℝ) * ∏ i, ((x' i).factorial : ℝ)) := by ring
      _ = (ascPochhammer ℝ (∑ i, x i)).eval β * (a j * ∏ i, a i ^ x' i) *
            (((x k : ℝ) + 1) * ∏ i, ((x i).factorial : ℝ)) := by rw [hpow, ← hfac]
      _ = _ := by ring
  calc _ = (((x j : ℝ) * a k) * (((ascPochhammer ℝ (∑ i, x i)).eval β * ∏ i, a i ^ x i) /
        ∏ i, ((x i).factorial : ℝ))) * (1 - ∑ i, a i) ^ β := by ring
    _ = _ := by rw [h1]; ring

private noncomputable def shellLattice (n N : ℕ) : Finset (Fin n → ℕ) :=
  (simplexLattice n N).filter (fun x ↦ ∑ i, x i = N)

private lemma mem_shellLattice {n N : ℕ} {x : Fin n → ℕ} : x ∈ shellLattice n N ↔ ∑ i, x i = N := by
  simp only [shellLattice, Finset.mem_filter, mem_simplexLattice, and_iff_right_iff_imp]
  exact fun h ↦ h.le

private def shellSuccEquiv (n N : ℕ) :
    {x : Fin (n + 1) → ℕ // x ∈ shellLattice (n + 1) N} ≃
      Σ k : Fin (N + 1), {y : Fin n → ℕ // y ∈ shellLattice n (N - k.1)} where
  toFun x :=
    have hsum : x.1 0 + ∑ i : Fin n, x.1 i.succ = N := by
      simpa [Fin.sum_univ_succ] using mem_shellLattice.mp x.2
    ⟨⟨x.1 0, by omega⟩, ⟨Fin.tail x.1, mem_shellLattice.mpr
      (by change ∑ i : Fin n, x.1 i.succ = N - x.1 0; omega)⟩⟩
  invFun p := ⟨Fin.cons p.1.1 p.2.1, mem_shellLattice.mpr (by
    rw [Fin.sum_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ]
    have hp1 : p.1.1 ≤ N := Nat.lt_succ_iff.mp p.1.2
    have hp2 : ∑ i : Fin n, p.2.1 i = N - p.1.1 := mem_shellLattice.mp p.2.2; omega)⟩
  left_inv x := Subtype.ext (Fin.cons_self_tail x.1)
  right_inv := fun ⟨⟨k, hk⟩, ⟨y, hy⟩⟩ ↦
    Sigma.ext (Fin.ext (by simp)) ((Subtype.heq_iff_coe_eq (fun _ ↦ by simp)).mpr (by ext _; simp))

private lemma sum_shellLattice_negMultinomialWeight (n : ℕ) (a : Fin n → ℝ) (β : ℝ) (N : ℕ) :
    ∑ x ∈ shellLattice n N, negMultinomialWeight a β x =
      (((ascPochhammer ℝ N).eval β / (N.factorial : ℝ)) * (∑ i : Fin n, a i) ^ N) *
        (1 - ∑ i : Fin n, a i) ^ β := by
  suffices hmult : ∑ x ∈ shellLattice n N,
      (∏ i : Fin n, a i ^ x i) / (∏ i : Fin n, ((x i).factorial : ℝ)) =
        (∑ i : Fin n, a i) ^ N / (N.factorial : ℝ) by
    have hterm : ∀ x ∈ shellLattice n N, negMultinomialWeight a β x =
        ((ascPochhammer ℝ N).eval β * (1 - ∑ i : Fin n, a i) ^ β) *
          ((∏ i : Fin n, a i ^ x i) / (∏ i : Fin n, ((x i).factorial : ℝ))) := fun x hx ↦ by
      rw [negMultinomialWeight_def, mem_shellLattice.mp hx]; ring
    rw [sum_congr rfl hterm, ← mul_sum, hmult]; ring
  induction n generalizing N with
  | zero =>
    cases N with
    | zero =>
      rw [show shellLattice 0 0 = {0} by ext x; simp [mem_shellLattice, Subsingleton.elim x 0]]
      simp
    | succ N => rw [show shellLattice 0 (N + 1) = ∅ by ext x; simp [mem_shellLattice]]; simp
  | succ n ih =>
    rw [← Finset.sum_coe_sort (shellLattice (n + 1) N),
      (Equiv.sum_comp (shellSuccEquiv n N).symm _).symm, Fintype.sum_sigma]
    have hstep : ∀ k : Fin (N + 1),
        ∑ y : {y : Fin n → ℕ // y ∈ shellLattice n (N - k.1)},
          (∏ i : Fin (n + 1), a i ^ ((shellSuccEquiv n N).symm ⟨k, y⟩).1 i) /
            (∏ i : Fin (n + 1), (((shellSuccEquiv n N).symm ⟨k, y⟩).1 i).factorial : ℝ) =
        (a 0 ^ k.1 / (k.1.factorial : ℝ)) *
          ((∑ i : Fin n, Fin.tail a i) ^ (N - k.1) / ((N - k.1).factorial : ℝ)) := fun k ↦ by
      have hterm : ∀ y : {y : Fin n → ℕ // y ∈ shellLattice n (N - k.1)},
          (∏ i : Fin (n + 1), a i ^ ((shellSuccEquiv n N).symm ⟨k, y⟩).1 i) /
            (∏ i : Fin (n + 1), (((shellSuccEquiv n N).symm ⟨k, y⟩).1 i).factorial : ℝ) =
          (a 0 ^ k.1 / (k.1.factorial : ℝ)) *
            ((∏ i : Fin n, Fin.tail a i ^ y.1 i) / (∏ i : Fin n, ((y.1 i).factorial : ℝ))) :=
        fun y ↦ by
          simp only [shellSuccEquiv, Equiv.coe_fn_symm_mk, Fin.prod_univ_succ,
            Fin.cons_zero, Fin.cons_succ]
          change (a 0 ^ k.1 * ∏ i : Fin n, Fin.tail a i ^ y.1 i) /
            ((k.1.factorial : ℝ) * ∏ i : Fin n, ((y.1 i).factorial : ℝ)) = _; ring
      simp_rw [hterm, ← mul_sum]
      rw [Finset.sum_coe_sort (shellLattice n (N - k.1))
        (fun y ↦ (∏ i : Fin n, Fin.tail a i ^ y i) / ∏ i : Fin n, ((y i).factorial : ℝ)), ih]
    simp_rw [hstep]
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (a 0 ^ k / (k.factorial : ℝ)) *
      ((∑ i : Fin n, Fin.tail a i) ^ (N - k) / ((N - k).factorial : ℝ))) (N + 1)]
    have hchoose : ∀ k ∈ range (N + 1), (a 0 ^ k / (k.factorial : ℝ)) *
          ((∑ i : Fin n, Fin.tail a i) ^ (N - k) / ((N - k).factorial : ℝ)) =
        (a 0 ^ k * (∑ i : Fin n, Fin.tail a i) ^ (N - k) * (N.choose k : ℝ)) /
          (N.factorial : ℝ) := fun k hk ↦ by
      have hcast :
          ((N.choose k * k.factorial * (N - k).factorial : ℕ) : ℝ) = (N.factorial : ℝ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.lt_succ_iff.mp (mem_range.mp hk))
      push_cast at hcast
      rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero (Nat.cast_ne_zero.mpr k.factorial_ne_zero)
          (Nat.cast_ne_zero.mpr (N - k).factorial_ne_zero))
        (Nat.cast_ne_zero.mpr N.factorial_ne_zero)]
      linear_combination -a 0 ^ k * (∑ i : Fin n, Fin.tail a i) ^ (N - k) * hcast
    rw [sum_congr rfl hchoose, ← sum_div, ← add_pow]
    exact congrArg (fun s ↦ s ^ N / (N.factorial : ℝ)) (by rw [Fin.sum_univ_succ]; rfl)

private lemma hasSum_ascPochhammer_rpow {β r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun N : ℕ ↦ ((ascPochhammer ℝ N).eval β / (N.factorial : ℝ)) * r ^ N)
      (1 / (1 - r) ^ β) := by
  have hball := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero β).hasSum (y := r)
    (by rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hr0]
        exact ENNReal.ofReal_lt_one.mpr hr1)
  have hch : ∀ N : ℕ, Ring.choose (β + (N : ℝ) - 1) N =
      (ascPochhammer ℝ N).eval β / (N.factorial : ℝ) := fun N ↦ by
    simp only [Ring.choose_eq_smul, Polynomial.descPochhammer_smeval_eq_ascPochhammer,
      Polynomial.ascPochhammer_smeval_eq_eval, smul_eq_mul, inv_mul_eq_div]; congr 2; ring
  simpa only [FormalMultilinearSeries.ofScalars, smul_apply,
    ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.prod_ofFn, Finset.prod_const,
    Finset.card_fin, smul_eq_mul, hch, zero_add] using hball

private def fiberSigmaEquiv (n : ℕ) :
    (Σ N : ℕ, {x : Fin n → ℕ // x ∈ shellLattice n N}) ≃ (Fin n → ℕ) where
  toFun p := p.2.1
  invFun x := ⟨∑ i, x i, ⟨x, mem_shellLattice.mpr rfl⟩⟩
  left_inv := fun ⟨N, ⟨x, hx⟩⟩ ↦ by have hN : ∑ i, x i = N := mem_shellLattice.mp hx; subst hN; rfl
  right_inv _ := rfl

private lemma tsum_shellLattice_negMultinomialWeight (n : ℕ) (a : Fin n → ℝ) (β : ℝ) (N : ℕ) :
    (∑' y : {x : Fin n → ℕ // x ∈ shellLattice n N}, negMultinomialWeight a β y.1) =
      (((ascPochhammer ℝ N).eval β / (N.factorial : ℝ)) * (∑ i : Fin n, a i) ^ N) *
        (1 - ∑ i : Fin n, a i) ^ β := by
  rw [Finset.tsum_subtype (shellLattice n N) (negMultinomialWeight a β),
    sum_shellLattice_negMultinomialWeight]

private lemma summable_shellLattice_subtype (n : ℕ) (a : Fin n → ℝ) (β : ℝ) (N : ℕ) :
    Summable fun y : {x : Fin n → ℕ // x ∈ shellLattice n N} ↦ negMultinomialWeight a β y.1 :=
  ((summable_of_ne_finset_zero (s := shellLattice n N) fun _ hx ↦
    Set.indicator_of_notMem hx (negMultinomialWeight a β)).subtype (· ∈ shellLattice n N)).congr
      fun y ↦ Set.indicator_of_mem y.2 _

private lemma summable_negMultinomialWeight_shell {n : ℕ} {a : Fin n → ℝ} {β : ℝ}
    (ha : ∀ i, 0 < a i) (hsum : ∑ i : Fin n, a i < 1) (hβ : 0 < β) :
    Summable fun p : Σ N : ℕ, {x : Fin n → ℕ // x ∈ shellLattice n N} ↦
      negMultinomialWeight a β p.2.1 := by
  have hnn : ∀ p : Σ N : ℕ, {x : Fin n → ℕ // x ∈ shellLattice n N},
      0 ≤ negMultinomialWeight a β p.2.1 := fun p ↦ (negMultinomialWeight_pos ha hsum hβ p.2.1).le
  refine (summable_sigma_of_nonneg hnn).mpr ⟨summable_shellLattice_subtype n a β, ?_⟩
  simp_rw [tsum_shellLattice_negMultinomialWeight]
  exact (hasSum_ascPochhammer_rpow (β := β) (r := ∑ i : Fin n, a i)
    (Finset.sum_nonneg fun i _ ↦ (ha i).le) hsum).summable.mul_right ((1 - ∑ i : Fin n, a i) ^ β)

/-- Summability of `negMultinomialWeight a β` on `Fin n → ℕ` for `a_i > 0`, `|a| < 1`, `β > 0`. -/
theorem summable_negMultinomialWeight {n : ℕ} {a : Fin n → ℝ} {β : ℝ} (ha : ∀ i, 0 < a i)
    (hsum : ∑ i : Fin n, a i < 1) (hβ : 0 < β) : Summable (negMultinomialWeight a β) :=
  (fiberSigmaEquiv n).summable_iff.mp (summable_negMultinomialWeight_shell ha hsum hβ)

/-- Normalization of the negative multinomial distribution: `∑' x, W_M(x; a, β) = 1`. -/
theorem tsum_negMultinomialWeight_eq_one {n : ℕ} {a : Fin n → ℝ} {β : ℝ} (ha : ∀ i, 0 < a i)
    (hsum : ∑ i : Fin n, a i < 1) (hβ : 0 < β) :
    ∑' x : Fin n → ℕ, negMultinomialWeight a β x = 1 := by
  have hsig := summable_negMultinomialWeight_shell ha hsum hβ
  rw [← (fiberSigmaEquiv n).tsum_eq]; dsimp only [fiberSigmaEquiv, Equiv.coe_fn_mk]
  rw [hsig.tsum_sigma' (summable_shellLattice_subtype n a β)]
  simp_rw [tsum_shellLattice_negMultinomialWeight]
  have h1d := (hasSum_ascPochhammer_rpow (β := β) (r := ∑ i : Fin n, a i)
    (Finset.sum_nonneg fun i _ ↦ (ha i).le) hsum).mul_right ((1 - ∑ i : Fin n, a i) ^ β)
  rw [h1d.tsum_eq, one_div_mul_cancel (Real.rpow_pos_of_pos (sub_pos.mpr hsum) β).ne']

private lemma nat_succ_pow_mul_ascPochhammer_le (D : ℕ) :
    ∀ {β : ℝ}, 0 < β → ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ,
      ((N : ℝ) + 1) ^ D * (ascPochhammer ℝ N).eval β ≤
        K * (ascPochhammer ℝ N).eval (β + (D : ℝ)) := by
  have hstep : ∀ {β : ℝ}, 0 < β → ∀ N : ℕ,
      ((N : ℝ) + 1) * (ascPochhammer ℝ N).eval β ≤ max 1 β * (ascPochhammer ℝ N).eval (β + 1) := by
    intro β hβ N
    have hrel : β * (ascPochhammer ℝ N).eval (β + 1) =
        (ascPochhammer ℝ N).eval β * (β + (N : ℝ)) := by
      have h1 := congrArg (fun p : Polynomial ℝ ↦ p.eval β) (ascPochhammer_succ_left ℝ N)
      have h2 := congrArg (fun p : Polynomial ℝ ↦ p.eval β) (ascPochhammer_succ_right ℝ N)
      simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_add,
        Polynomial.eval_one, Polynomial.eval_natCast] at h1 h2; linarith
    have hbound : ((N : ℝ) + 1) * β ≤ max 1 β * (β + (N : ℝ)) := by
      nlinarith [le_max_left 1 β, le_max_right 1 β, (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    exact le_of_mul_le_mul_right (by
      calc (((N : ℝ) + 1) * (ascPochhammer ℝ N).eval β) * β
          = (ascPochhammer ℝ N).eval β * (((N : ℝ) + 1) * β) := by ring
        _ ≤ (ascPochhammer ℝ N).eval β * (max 1 β * (β + (N : ℝ))) :=
            mul_le_mul_of_nonneg_left hbound (ascPochhammer_pos N β hβ).le
        _ = max 1 β * (β * (ascPochhammer ℝ N).eval (β + 1)) := by rw [hrel]; ring
        _ = (max 1 β * (ascPochhammer ℝ N).eval (β + 1)) * β := by ring) hβ
  induction D with
  | zero => intro β _; exact ⟨1, zero_le_one, fun _ ↦ by simp⟩
  | succ D ih =>
    intro β hβ; obtain ⟨K, hK0, hK⟩ := ih (by linarith : 0 < β + 1)
    refine ⟨K * max 1 β, mul_nonneg hK0 (le_trans zero_le_one (le_max_left 1 β)), fun N ↦ ?_⟩
    have hpow_nn : 0 ≤ ((N : ℝ) + 1) ^ D := by positivity
    calc ((N : ℝ) + 1) ^ (D + 1) * (ascPochhammer ℝ N).eval β
        = ((N : ℝ) + 1) ^ D * (((N : ℝ) + 1) * (ascPochhammer ℝ N).eval β) := by rw [pow_succ]; ring
      _ ≤ ((N : ℝ) + 1) ^ D * (max 1 β * (ascPochhammer ℝ N).eval (β + 1)) :=
          mul_le_mul_of_nonneg_left (hstep hβ N) hpow_nn
      _ = max 1 β * (((N : ℝ) + 1) ^ D * (ascPochhammer ℝ N).eval (β + 1)) := by ring
      _ ≤ max 1 β * (K * (ascPochhammer ℝ N).eval (β + 1 + (D : ℝ))) :=
          mul_le_mul_of_nonneg_left (hK N) (le_trans zero_le_one (le_max_left 1 β))
      _ = (K * max 1 β) * (ascPochhammer ℝ N).eval (β + ((D + 1 : ℕ) : ℝ)) := by
          rw [Nat.cast_add, Nat.cast_one, add_assoc, add_comm (1 : ℝ)]; ring

private lemma abs_eval_le_const_mul_sum_pow {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℕ) :
    |eval (fun r ↦ (x r : ℝ)) p| ≤
      (∑ d ∈ p.support, |p.coeff d|) * ((∑ i : Fin n, (x i : ℝ)) + 1) ^ p.totalDegree := by
  conv_lhs => rw [p.as_sum, map_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_; rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun d hd ↦ ?_; rw [MvPolynomial.eval_monomial, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hbase_ge : (1 : ℝ) ≤ (∑ i : Fin n, (x i : ℝ)) + 1 := by
    linarith [Finset.sum_nonneg (s := univ) fun i _ ↦ (Nat.cast_nonneg (x i) : (0 : ℝ) ≤ x i)]
  have hprod : |d.prod fun i e ↦ (x i : ℝ) ^ e| ≤
      ((∑ i : Fin n, (x i : ℝ)) + 1) ^ (∑ i : Fin n, d i) := by
    rw [Finsupp.prod_fintype _ _ (by simp),
      abs_of_nonneg (Finset.prod_nonneg (s := univ) fun i _ ↦ by positivity),
      ← Finset.prod_pow_eq_pow_sum]
    gcongr with i
    linarith [Finset.single_le_sum (f := fun r : Fin n ↦ (x r : ℝ))
      (fun r _ ↦ Nat.cast_nonneg _) (Finset.mem_univ i)]
  exact hprod.trans (pow_le_pow_right₀ hbase_ge
    (by simpa [Finsupp.sum_fintype] using le_totalDegree hd))

/-- Summability of `p(x) * negMultinomialWeight a β x` for any multivariate polynomial `p`. -/
theorem summable_eval_mul_negMultinomialWeight {n : ℕ} {a : Fin n → ℝ} {β : ℝ}
    (ha : ∀ i, 0 < a i) (hsum : ∑ i : Fin n, a i < 1) (hβ : 0 < β) (p : MvPolynomial (Fin n) ℝ) :
    Summable fun x : Fin n → ℕ ↦ eval (fun r ↦ (x r : ℝ)) p * negMultinomialWeight a β x := by
  obtain ⟨K, hK0, hK⟩ := nat_succ_pow_mul_ascPochhammer_le p.totalDegree hβ
  set C0 : ℝ := (∑ d ∈ p.support, |p.coeff d|) * K *
    ((1 - ∑ i : Fin n, a i) ^ β / (1 - ∑ i : Fin n, a i) ^ (β + (p.totalDegree : ℝ)))
  have h1a : 0 < 1 - ∑ i : Fin n, a i := sub_pos.mpr hsum
  have hβD : 0 < β + (p.totalDegree : ℝ) := add_pos_of_pos_of_nonneg hβ (Nat.cast_nonneg _)
  refine ((summable_negMultinomialWeight ha hsum hβD).mul_left C0).of_norm_bounded fun x ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (negMultinomialWeight_pos ha hsum hβ x)]
  have hp_le := abs_eval_le_const_mul_sum_pow p x; rw [← Nat.cast_sum] at hp_le
  have hpoch_le := hK (∑ i : Fin n, x i)
  have hnonneg_rest : 0 ≤ ((∏ i : Fin n, a i ^ x i) / ∏ i : Fin n, ((x i).factorial : ℝ)) *
      (1 - ∑ i : Fin n, a i) ^ β :=
    mul_nonneg (div_nonneg (Finset.prod_nonneg (s := univ) fun i _ ↦ pow_nonneg (ha i).le _)
      (Finset.prod_nonneg (s := univ) fun i _ ↦ Nat.cast_nonneg _)) (Real.rpow_nonneg h1a.le _)
  calc |eval (fun r ↦ (x r : ℝ)) p| * negMultinomialWeight a β x
      ≤ ((∑ d ∈ p.support, |p.coeff d|) * (((∑ i : Fin n, x i : ℕ) : ℝ) + 1) ^ p.totalDegree) *
          negMultinomialWeight a β x :=
        mul_le_mul_of_nonneg_right hp_le (negMultinomialWeight_pos ha hsum hβ x).le
    _ = (∑ d ∈ p.support, |p.coeff d|) *
          ((((∑ i : Fin n, x i : ℕ) : ℝ) + 1) ^ p.totalDegree *
            (ascPochhammer ℝ (∑ i : Fin n, x i)).eval β) *
          (((∏ i : Fin n, a i ^ x i) / ∏ i : Fin n, ((x i).factorial : ℝ)) *
            (1 - ∑ i : Fin n, a i) ^ β) := by simp only [negMultinomialWeight_def]; ring
    _ ≤ (∑ d ∈ p.support, |p.coeff d|) *
          (K * (ascPochhammer ℝ (∑ i : Fin n, x i)).eval (β + (p.totalDegree : ℝ))) *
          (((∏ i : Fin n, a i ^ x i) / ∏ i : Fin n, ((x i).factorial : ℝ)) *
            (1 - ∑ i : Fin n, a i) ^ β) := by gcongr
    _ = C0 * negMultinomialWeight a (β + (p.totalDegree : ℝ)) x := by
          dsimp only [C0]; simp only [negMultinomialWeight_def]
          field_simp [(Real.rpow_pos_of_pos h1a _).ne']

private lemma tendsto_sum_simplexLattice {n : ℕ} {g : (Fin n → ℕ) → ℝ} (hg : Summable g) :
    Tendsto (fun M : ℕ ↦ ∑ x ∈ simplexLattice n M, g x) atTop (nhds (∑' x : Fin n → ℕ, g x)) :=
  hg.hasSum.comp (tendsto_atTop_atTop.mpr fun s ↦
    ⟨s.sup fun x ↦ ∑ i, x i, fun _ hM _x hx ↦ mem_simplexLattice.mpr ((Finset.le_sup hx).trans hM)⟩)

private def stepExchNat {n : ℕ} (x : Fin n → ℕ) (j k : Fin n) : Fin n → ℕ :=
  x - Pi.single j 1 + Pi.single k 1

private lemma stepExchNat_symm {n : ℕ} {x : Fin n → ℕ} {j k : Fin n} (hjk : j ≠ k) (hj : 0 < x j) :
    stepExchNat (stepExchNat x j k) k j = x := by
  ext r; by_cases hrj : r = j
  · subst hrj; simp [stepExchNat, hjk]; omega
  · by_cases hrk : r = k
    · subst hrk; simp only [stepExchNat, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne hjk.symm, Nat.sub_zero, add_zero, Nat.add_sub_cancel]
    · simp [stepExchNat, hrj, hrk]

private lemma stepExchNat_inj {n : ℕ} {x₁ x₂ : Fin n → ℕ} {j k : Fin n} (hjk : j ≠ k)
    (h₁ : 0 < x₁ j) (h₂ : 0 < x₂ j) (heq : stepExchNat x₁ j k = stepExchNat x₂ j k) :
    x₁ = x₂ := by
  ext r; have hr := congrFun heq r; by_cases hrj : r = j
  · subst hrj; simp [stepExchNat, hjk] at hr; omega
  · by_cases hrk : r = k
    · subst hrk; simp [stepExchNat, hjk.symm] at hr; omega
    · simp only [stepExchNat, Pi.add_apply, Pi.sub_apply, Pi.single_eq_of_ne hrj,
        Pi.single_eq_of_ne hrk, Nat.sub_zero, add_zero] at hr; exact hr

private lemma cast_stepExchNat {n : ℕ} {x : Fin n → ℕ} {j k : Fin n} (hjk : j ≠ k) (hj : 0 < x j) :
    (fun r : Fin n ↦ ((stepExchNat x j k) r : ℝ)) =
      (fun r : Fin n ↦ (x r : ℝ)) - Pi.single j 1 + Pi.single k 1 := by
  ext r; by_cases hrj : r = j
  · subst hrj; simp only [stepExchNat, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne hjk, Nat.add_zero]
    rw [Nat.cast_sub (Nat.succ_le_of_lt hj)]; push_cast; ring
  · by_cases hrk : r = k
    · subst hrk; simp only [stepExchNat, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne hjk.symm, Nat.sub_zero, Nat.cast_add, Nat.cast_one]; ring
    · simp only [stepExchNat, Pi.add_apply, Pi.sub_apply, Pi.single_eq_of_ne hrj,
        Pi.single_eq_of_ne hrk, Nat.sub_zero, add_zero, sub_zero]

/-- Symmetry of `meixnerMinorDiffOp a r` under the negative multinomial `tsum` inner product. -/
theorem tsum_eval_meixnerMinorDiffOp_mul_negMultinomialWeight_symm {n : ℕ} {a : Fin n → ℝ}
    {β : ℝ} (ha : ∀ i, 0 < a i) (hsum : ∑ i : Fin n, a i < 1) (hβ : 0 < β) (r : ℕ)
    (p q : MvPolynomial (Fin n) ℝ) :
    (∑' x : Fin n → ℕ, eval (fun i ↦ (x i : ℝ)) (meixnerMinorDiffOp a r p) *
        eval (fun i ↦ (x i : ℝ)) q * negMultinomialWeight a β x) =
      ∑' x : Fin n → ℕ, eval (fun i ↦ (x i : ℝ)) p *
        eval (fun i ↦ (x i : ℝ)) (meixnerMinorDiffOp a r q) * negMultinomialWeight a β x := by
  let ev : MvPolynomial (Fin n) ℝ → (Fin n → ℕ) → ℝ := fun f x ↦ eval (fun i ↦ (x i : ℝ)) f
  let w : (Fin n → ℕ) → ℝ := negMultinomialWeight a β
  let S : Finset (Fin n) := univ.filter fun j : Fin n ↦ r ≤ (j : ℕ)
  have hs1 : Summable fun x : Fin n → ℕ ↦ ev (meixnerMinorDiffOp a r p) x * ev q x * w x := by
    simpa [ev, w, map_mul] using
      summable_eval_mul_negMultinomialWeight ha hsum hβ (meixnerMinorDiffOp a r p * q)
  have hs2 : Summable fun x : Fin n → ℕ ↦ ev p x * ev (meixnerMinorDiffOp a r q) x * w x := by
    simpa [ev, w, map_mul] using
      summable_eval_mul_negMultinomialWeight ha hsum hβ (p * meixnerMinorDiffOp a r q)
  refine tendsto_nhds_unique (tendsto_sum_simplexLattice hs1)
    ((tendsto_sum_simplexLattice hs2).congr fun M ↦ ?_)
  suffices hdir : ∀ p' q' : MvPolynomial (Fin n) ℝ,
      2 * (∑ x ∈ simplexLattice n M, ev (krawtchoukSubsetExchangeOp a S p') x * ev q' x * w x) =
        ∑ j ∈ S, ∑ k ∈ S.erase j, ∑ x ∈ (simplexLattice n M).filter (fun x ↦ 0 < x j),
          (x j : ℝ) * a k * w x * (ev p' x - ev p' (stepExchNat x j k)) *
            (ev q' x - ev q' (stepExchNat x j k)) by
    simp only [ev, w, meixnerMinorDiffOp_def, krawtchoukMinorDiffOp_def, LinearMap.neg_apply,
      map_neg, neg_mul, sum_neg_distrib, mul_neg]
    refine congrArg Neg.neg (mul_left_cancel₀ (two_ne_zero (α := ℝ)) ?_)
    have hq := hdir q p; have hp := hdir p q; dsimp only [ev, w] at hq hp ⊢
    rw [sum_congr rfl (fun _ _ ↦ by ring : ∀ x ∈ simplexLattice n M,
        eval (fun i ↦ (x i : ℝ)) p * eval (fun i ↦ (x i : ℝ)) (krawtchoukSubsetExchangeOp a S q) *
          negMultinomialWeight a β x = eval (fun i ↦ (x i : ℝ)) (krawtchoukSubsetExchangeOp a S q) *
          eval (fun i ↦ (x i : ℝ)) p * negMultinomialWeight a β x), hq, hp]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  intro p' q'
  have hsingle :
      (∑ x ∈ simplexLattice n M, ev (krawtchoukSubsetExchangeOp a S p') x * ev q' x * w x) =
      ∑ j ∈ S, ∑ k ∈ S.erase j, ∑ x ∈ (simplexLattice n M).filter (fun x ↦ 0 < x j),
        (x j : ℝ) * a k * w x * (ev p' x - ev p' (stepExchNat x j k)) * ev q' x := by
    have hdist : ∀ x : Fin n → ℕ, ev (krawtchoukSubsetExchangeOp a S p') x * ev q' x * w x =
        ∑ j ∈ S, ∑ k ∈ S.erase j,
          (x j : ℝ) * a k * w x * (ev p' x - ev p' (stepExchNat x j k)) * ev q' x := fun x ↦ by
      simp only [ev, eval_krawtchoukSubsetExchangeOp, Finset.sum_mul]
      refine sum_congr rfl fun j _ ↦ sum_congr rfl fun k hk ↦ ?_
      by_cases hxj : 0 < x j
      · rw [cast_stepExchNat (Finset.mem_erase.mp hk).1.symm hxj]; ring
      · rw [Nat.cast_eq_zero.mpr (Nat.eq_zero_of_not_pos hxj)]; ring
    rw [sum_congr rfl fun x _ ↦ hdist x, sum_comm]; refine sum_congr rfl fun j _ ↦ ?_
    rw [sum_comm]; refine sum_congr rfl fun k _ ↦ ?_
    rw [← sum_filter_add_sum_filter_not (simplexLattice n M) (fun x ↦ 0 < x j), add_comm,
      sum_eq_zero fun x hx ↦ by
        rw [Nat.cast_eq_zero.mpr (Nat.eq_zero_of_not_pos (mem_filter.mp hx).2)]; ring, zero_add]
  have hexch : ∀ j ∈ S, ∀ k ∈ S.erase j,
      (∑ x ∈ (simplexLattice n M).filter (fun x ↦ 0 < x k),
          (x k : ℝ) * a j * w x * (ev p' x - ev p' (stepExchNat x k j)) * ev q' x) =
        ∑ x ∈ (simplexLattice n M).filter (fun x ↦ 0 < x j),
          (x j : ℝ) * a k * w x * (ev p' (stepExchNat x j k) - ev p' x) *
            ev q' (stepExchNat x j k) := fun j _ k hk ↦ by
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    refine sum_bij (fun x' _ ↦ stepExchNat x' k j)
      (fun x' hx' ↦ mem_filter.mpr ⟨mem_simplexLattice.mpr (by
        rw [stepExchNat, sum_stepExchAt_fn x' hkj (mem_filter.mp hx').2]
        exact mem_simplexLattice.mp (mem_filter.mp hx').1), by simp [stepExchNat, hkj.symm]⟩)
      (fun x₁ hx₁ x₂ hx₂ heq ↦ stepExchNat_inj hkj (mem_filter.mp hx₁).2 (mem_filter.mp hx₂).2 heq)
      (fun x hx ↦ ⟨stepExchNat x j k, mem_filter.mpr ⟨mem_simplexLattice.mpr (by
        rw [stepExchNat, sum_stepExchAt_fn x hkj.symm (mem_filter.mp hx).2]
        exact mem_simplexLattice.mp (mem_filter.mp hx).1), by simp [stepExchNat, hkj]⟩,
        stepExchNat_symm hkj.symm (mem_filter.mp hx).2⟩)
      (fun x' hx' ↦ by
        have hpos := (mem_filter.mp hx').2; set x := stepExchNat x' k j
        have hdb := negMultinomialWeight_detailed_balance_exch a β x' hkj hpos
        change (x' k : ℝ) * a j * w x' = (((x' j : ℝ) + 1) * a k) * w x at hdb
        have hxj' : (x j : ℝ) = (x' j : ℝ) + 1 := by
          simp only [x, stepExchNat, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same,
            Pi.single_eq_of_ne hkj.symm, Nat.sub_zero, Nat.cast_add, Nat.cast_one]
        rw [← hxj'] at hdb; rw [stepExchNat_symm hkj hpos]
        calc (x' k : ℝ) * a j * w x' * (ev p' x' - ev p' x) * ev q' x'
            = ((x' k : ℝ) * a j * w x') * ((ev p' x' - ev p' x) * ev q' x') := by ring
          _ = ((x j : ℝ) * a k * w x) * ((ev p' x' - ev p' x) * ev q' x') := by rw [hdb]
          _ = _ := by ring)
  have hswap : ∀ g : Fin n → Fin n → ℝ,
      ∑ j ∈ S, ∑ k ∈ S.erase j, g j k = ∑ j ∈ S, ∑ k ∈ S.erase j, g k j := fun g ↦ by
    simp_rw [← Finset.filter_ne', Finset.sum_filter]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : j = k; · subst h; simp
    · simp [h, Ne.symm h]
  rw [two_mul]
  conv_lhs => arg 1; rw [hsingle]
  conv_lhs => arg 2; rw [hsingle, hswap]
  rw [← sum_add_distrib]; refine sum_congr rfl fun j hj ↦ ?_
  rw [← sum_add_distrib]; refine sum_congr rfl fun k hk ↦ ?_
  rw [hexch j hj k hk, ← sum_add_distrib]; refine sum_congr rfl fun x _ ↦ by ring

/-- Symmetry of `meixnerBirthDeathDiffOp a β` under the negative multinomial `tsum`
inner product. -/
theorem tsum_eval_meixnerBirthDeathDiffOp_mul_negMultinomialWeight_symm {n : ℕ} {a : Fin n → ℝ}
    {β : ℝ} (ha : ∀ i, 0 < a i) (hsum : ∑ i : Fin n, a i < 1) (hβ : 0 < β)
    (p q : MvPolynomial (Fin n) ℝ) :
    (∑' x : Fin n → ℕ, eval (fun i ↦ (x i : ℝ)) (meixnerBirthDeathDiffOp a β p) *
        eval (fun i ↦ (x i : ℝ)) q * negMultinomialWeight a β x) =
      ∑' x : Fin n → ℕ, eval (fun i ↦ (x i : ℝ)) p *
        eval (fun i ↦ (x i : ℝ)) (meixnerBirthDeathDiffOp a β q) * negMultinomialWeight a β x := by
  let ev : MvPolynomial (Fin n) ℝ → (Fin n → ℕ) → ℝ := fun f x ↦ eval (fun i ↦ (x i : ℝ)) f
  let w : (Fin n → ℕ) → ℝ := negMultinomialWeight a β
  have hs1 : Summable fun x : Fin n → ℕ ↦ ev (meixnerBirthDeathDiffOp a β p) x * ev q x * w x := by
    simpa [ev, w, map_mul] using
      summable_eval_mul_negMultinomialWeight ha hsum hβ (meixnerBirthDeathDiffOp a β p * q)
  have hs2 : Summable fun x : Fin n → ℕ ↦ ev p x * ev (meixnerBirthDeathDiffOp a β q) x * w x := by
    simpa [ev, w, map_mul] using
      summable_eval_mul_negMultinomialWeight ha hsum hβ (p * meixnerBirthDeathDiffOp a β q)
  suffices hdiff0 : Tendsto (fun M : ℕ ↦ ∑ x ∈ simplexLattice n M,
      (ev (meixnerBirthDeathDiffOp a β p) x * ev q x * w x -
        ev p x * ev (meixnerBirthDeathDiffOp a β q) x * w x)) atTop (nhds 0) by
    have hsub := (tendsto_sum_simplexLattice hs1).sub (tendsto_sum_simplexLattice hs2)
    simp_rw [← sum_sub_distrib] at hsub; exact sub_eq_zero.mp (tendsto_nhds_unique hsub hdiff0)
  let bnd : MvPolynomial (Fin n) ℝ → MvPolynomial (Fin n) ℝ → (Fin n → ℕ) → ℝ :=
    fun p' q' x ↦ ∑ j : Fin n, (β + ∑ r : Fin n, (x r : ℝ)) * a j * w x *
      (ev p' x - ev p' (x + Pi.single j 1)) * ev q' x
  have hpart : ∀ (M : ℕ) (p' q' : MvPolynomial (Fin n) ℝ),
      (∑ x ∈ simplexLattice n (M + 1), ev (meixnerBirthDeathDiffOp a β p') x * ev q' x * w x) =
        (∑ x ∈ simplexLattice n M, ∑ j : Fin n, (β + ∑ r : Fin n, (x r : ℝ)) * a j * w x *
          (ev p' x - ev p' (x + Pi.single j 1)) * (ev q' x - ev q' (x + Pi.single j 1))) +
          ∑ x ∈ shellLattice n (M + 1), bnd p' q' x := by
    intro M p' q'
    have hsplit_lat : simplexLattice n (M + 1) = simplexLattice n M ∪ shellLattice n (M + 1) := by
      ext x; simp only [mem_simplexLattice, mem_union, mem_shellLattice]; omega
    have hdisj_lat : Disjoint (simplexLattice n M) (shellLattice n (M + 1)) :=
      Finset.disjoint_left.mpr fun x h1 h2 ↦ by
        have := mem_simplexLattice.mp h1; have := mem_shellLattice.mp h2; omega
    have hbij : ∀ j : Fin n,
        (∑ x' ∈ simplexLattice n (M + 1), (x' j : ℝ) *
          (ev p' x' - ev p' (x' - Pi.single j 1)) * ev q' x' * w x') =
        ∑ x ∈ simplexLattice n M, (β + ∑ r, (x r : ℝ)) * a j * w x *
          (ev p' (x + Pi.single j 1) - ev p' x) * ev q' (x + Pi.single j 1) := by
      intro j
      rw [← sum_filter_add_sum_filter_not (simplexLattice n (M + 1)) (fun x' ↦ 0 < x' j),
        add_comm, sum_eq_zero fun x' hx' ↦ by
          rw [Nat.cast_eq_zero.mpr (Nat.eq_zero_of_not_pos (mem_filter.mp hx').2)]; ring, zero_add]
      refine sum_bij (fun x' _ ↦ x' - Pi.single j 1)
        (fun x' hx' ↦ by
          have hm := mem_filter.mp hx'; rw [mem_simplexLattice] at hm ⊢
          rw [← sum_erase_add univ _ (mem_univ j)] at hm ⊢
          have her : ∑ i ∈ univ.erase j, ((x' - Pi.single j 1 : Fin n → ℕ) i) =
              ∑ i ∈ univ.erase j, x' i := sum_congr rfl fun i hi ↦ by
            simp [Pi.sub_apply, Pi.single_eq_of_ne (Finset.mem_erase.mp hi).1]
          rw [her]; simp; omega)
        (fun x₁ hx₁ x₂ hx₂ heq ↦ by
          ext r; have h1 := (mem_filter.mp hx₁).2; have h2 := (mem_filter.mp hx₂).2
          have hr := congrFun heq r; by_cases hrj : r = j
          · subst hrj; simp at hr; omega
          · simpa [hrj] using hr)
        (fun x hx ↦ ⟨x + Pi.single j 1, mem_filter.mpr ⟨mem_simplexLattice.mpr (by
          have := mem_simplexLattice.mp hx; simp [sum_add_distrib, sum_pi_single']; omega),
          by simp⟩, by ext r; by_cases hr : r = j <;> simp [hr]⟩)
        (fun x' hx' ↦ by
          have hpos := (mem_filter.mp hx').2; set x := x' - Pi.single j 1
          have hx'_eq : x' = x + Pi.single j 1 := by
            ext r; by_cases hr : r = j <;> simp [x, hr]; omega
          have hdb := negMultinomialWeight_detailed_balance_bd a β x j
          dsimp only [w] at *; rw [hx'_eq]
          simp only [Pi.add_apply, Pi.single_eq_same, Nat.cast_add, Nat.cast_one]
          calc ((x j : ℝ) + 1) * (ev p' (x + Pi.single j 1) - ev p' x) *
                ev q' (x + Pi.single j 1) * negMultinomialWeight a β (x + Pi.single j 1)
              = (((x j : ℝ) + 1) * negMultinomialWeight a β (x + Pi.single j 1)) *
                  ((ev p' (x + Pi.single j 1) - ev p' x) * ev q' (x + Pi.single j 1)) := by ring
            _ = _ := by rw [← hdb]; ring)
    have hdist : ∀ x : Fin n → ℕ, ev (meixnerBirthDeathDiffOp a β p') x * ev q' x * w x =
        (∑ j : Fin n, (β + ∑ r, (x r : ℝ)) * a j * w x *
          (ev p' x - ev p' (x + Pi.single j 1)) * ev q' x) +
        ∑ j : Fin n, (x j : ℝ) * (ev p' x - ev p' (x - Pi.single j 1)) * ev q' x * w x := fun x ↦ by
      simp only [ev, meixnerBirthDeathDiffOp_apply, map_add, map_sum, map_mul, map_sub, eval_C,
        eval_X, eval_totalCoordPoly, eval_coordShiftPos, eval_coordShiftNeg, add_mul,
        Finset.sum_mul]
      congr 1 <;> refine sum_congr rfl fun j _ ↦ ?_
      · rw [show (fun r : Fin n ↦ (x r : ℝ)) + Pi.single j 1 =
            fun r : Fin n ↦ ((x + Pi.single (M := fun _ ↦ ℕ) j 1) r : ℝ) by
          ext r; by_cases hr : r = j <;> simp [hr]]; simp_rw [← Finset.sum_mul]; ring
      · by_cases hxj : 0 < x j
        · rw [show (fun r : Fin n ↦ (x r : ℝ)) - Pi.single j 1 =
              fun r : Fin n ↦ ((x - Pi.single (M := fun _ ↦ ℕ) j 1) r : ℝ) by
            ext r; by_cases hr : r = j
            · subst hr; simp only [Pi.sub_apply, Pi.single_eq_same]
              rw [Nat.cast_sub (Nat.succ_le_of_lt hxj)]; norm_num
            · simp [hr]]
        · rw [Nat.cast_eq_zero.mpr (Nat.eq_zero_of_not_pos hxj)]; ring
    rw [sum_congr rfl fun x _ ↦ hdist x, sum_add_distrib]
    conv_lhs => arg 1; rw [sum_comm]
    conv_lhs => arg 2; rw [sum_comm]
    rw [sum_congr rfl fun j _ ↦ hbij j, ← sum_add_distrib]
    have hsp : ∀ j : Fin n,
        (∑ x ∈ simplexLattice n (M + 1), (β + ∑ r, (x r : ℝ)) * a j * w x *
          (ev p' x - ev p' (x + Pi.single j 1)) * ev q' x) =
        (∑ x ∈ simplexLattice n M, (β + ∑ r, (x r : ℝ)) * a j * w x *
          (ev p' x - ev p' (x + Pi.single j 1)) * ev q' x) +
        ∑ x ∈ shellLattice n (M + 1), (β + ∑ r, (x r : ℝ)) * a j * w x *
          (ev p' x - ev p' (x + Pi.single j 1)) * ev q' x :=
      fun j ↦ by rw [hsplit_lat, sum_union hdisj_lat]
    simp_rw [hsp, sum_add_distrib]; rw [add_right_comm]; dsimp only [bnd]
    refine congrArg₂ (· + ·) ?_ (sum_comm (s := univ) (t := shellLattice n (M + 1)))
    rw [← sum_add_distrib, sum_comm]; refine sum_congr rfl fun _ _ ↦ ?_
    rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ ↦ by ring
  have hshell_tendsto : ∀ p' q' : MvPolynomial (Fin n) ℝ,
      Tendsto (fun N : ℕ ↦ ∑ x ∈ shellLattice n N, bnd p' q' x) atTop (nhds 0) := by
    intro p' q'
    let R : Fin n → MvPolynomial (Fin n) ℝ := fun j ↦ (p' - coordShiftPos j p') * q'
    set D : ℕ := 1 + ∑ j : Fin n, (R j).totalDegree
    obtain ⟨K, hK0, hK⟩ := nat_succ_pow_mul_ascPochhammer_le D hβ
    set CR : ℝ := ∑ j : Fin n, ∑ d ∈ (R j).support, |(R j).coeff d|
    set Mconst : ℝ := max 1 β * (∑ j : Fin n, a j) * CR * K * (1 - ∑ i : Fin n, a i) ^ β
    have h1d := (hasSum_ascPochhammer_rpow (β := β + (D : ℝ)) (r := ∑ i : Fin n, a i)
      (Finset.sum_nonneg fun i _ ↦ (ha i).le) hsum).summable.mul_left Mconst
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) h1d.tendsto_atTop_zero)
    rw [Real.norm_eq_abs]; refine (abs_sum_le_sum_abs _ _).trans ?_
    have hN1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
    have hβN : β + (N : ℝ) ≤ max 1 β * ((N : ℝ) + 1) := by
      nlinarith [le_max_left 1 β, le_max_right 1 β, (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    have hterm_le : ∀ x ∈ shellLattice n N, |bnd p' q' x| ≤
        (max 1 β * (∑ j : Fin n, a j) * CR * ((N : ℝ) + 1) ^ D) * w x := by
      intro x hx
      have hxN : ∑ r : Fin n, (x r : ℝ) = (N : ℝ) := by rw [← Nat.cast_sum, mem_shellLattice.mp hx]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have hj_le : ∀ j ∈ (univ : Finset (Fin n)),
          |(β + ∑ r : Fin n, (x r : ℝ)) * a j * w x *
            (ev p' x - ev p' (x + Pi.single j 1)) * ev q' x| ≤
          (max 1 β * a j * CR * ((N : ℝ) + 1) ^ D) * w x := fun j _ ↦ by
        have hrew : (β + ∑ r : Fin n, (x r : ℝ)) * a j * w x *
            (ev p' x - ev p' (x + Pi.single j 1)) * ev q' x =
          (β + (N : ℝ)) * a j * ev (R j) x * w x := by
          have hcast : (fun r : Fin n ↦ ((x + Pi.single (M := fun _ ↦ ℕ) j 1) r : ℝ)) =
              (fun r : Fin n ↦ (x r : ℝ)) + Pi.single (M := fun _ ↦ ℝ) j 1 := by
            ext r; by_cases hr : r = j <;> simp [hr]
          dsimp only [ev, R]; simp only [map_mul, map_sub, eval_coordShiftPos, hxN, hcast]; ring
        rw [hrew, abs_mul, abs_mul, abs_mul,
          abs_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) N] : 0 < β + (N : ℝ)),
          abs_of_pos (ha j), abs_of_pos (negMultinomialWeight_pos ha hsum hβ x)]
        have hRj : |ev (R j) x| ≤ CR * ((N : ℝ) + 1) ^ (R j).totalDegree := by
          have h1 := abs_eval_le_const_mul_sum_pow (R j) x; rw [hxN] at h1
          have hc : ∑ d ∈ (R j).support, |(R j).coeff d| ≤ CR :=
            Finset.single_le_sum (f := fun j : Fin n ↦ ∑ d ∈ (R j).support, |(R j).coeff d|)
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (mem_univ j)
          exact h1.trans (mul_le_mul_of_nonneg_right hc (by positivity))
        have hd_le : 1 + (R j).totalDegree ≤ D := by
          have := Finset.single_le_sum (f := fun j : Fin n ↦ (R j).totalDegree)
            (fun _ _ ↦ Nat.zero_le _) (mem_univ j); omega
        have hnn_w := (negMultinomialWeight_pos ha hsum hβ x).le; have hnn_a := (ha j).le
        have hnn_c : 0 ≤ max 1 β * a j * CR := by positivity
        calc (β + (N : ℝ)) * a j * |ev (R j) x| * w x
            ≤ (max 1 β * ((N : ℝ) + 1)) * a j * (CR * ((N : ℝ) + 1) ^ (R j).totalDegree) * w x := by
              gcongr
          _ = max 1 β * a j * CR * ((N : ℝ) + 1) ^ (1 + (R j).totalDegree) * w x := by
              rw [pow_add, pow_one]; ring
          _ ≤ max 1 β * a j * CR * ((N : ℝ) + 1) ^ D * w x := by gcongr
      refine (Finset.sum_le_sum hj_le).trans ?_; simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
      exact le_of_eq (by ring)
    refine (Finset.sum_le_sum hterm_le).trans ?_
    rw [← Finset.mul_sum]; dsimp only [w, Mconst]; rw [sum_shellLattice_negMultinomialWeight]
    have h1a_nn : 0 ≤ (1 - ∑ i : Fin n, a i) ^ β := Real.rpow_nonneg (sub_pos.mpr hsum).le _
    have hA_nn : 0 ≤ (∑ i : Fin n, a i) ^ N := pow_nonneg (Finset.sum_nonneg fun i _ ↦ (ha i).le) _
    have hfac_pos : (0 : ℝ) < (N.factorial : ℝ) := Nat.cast_pos.mpr N.factorial_pos
    have hCR_nn : 0 ≤ CR := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hA_sum_nn : 0 ≤ ∑ j : Fin n, a j := Finset.sum_nonneg fun i _ ↦ (ha i).le
    have hm1_nn : 0 ≤ max 1 β := le_trans zero_le_one (le_max_left 1 β)
    have hK' := hK N
    calc (max 1 β * ∑ j : Fin n, a j) * CR * ((N : ℝ) + 1) ^ D *
          (((ascPochhammer ℝ N).eval β / (N.factorial : ℝ)) * (∑ i : Fin n, a i) ^ N *
            (1 - ∑ i : Fin n, a i) ^ β)
        = (max 1 β * ∑ j : Fin n, a j) * CR *
            (((N : ℝ) + 1) ^ D * (ascPochhammer ℝ N).eval β) *
            ((∑ i : Fin n, a i) ^ N * (1 - ∑ i : Fin n, a i) ^ β / (N.factorial : ℝ)) := by ring
      _ ≤ (max 1 β * ∑ j : Fin n, a j) * CR *
            (K * (ascPochhammer ℝ N).eval (β + (D : ℝ))) *
            ((∑ i : Fin n, a i) ^ N * (1 - ∑ i : Fin n, a i) ^ β / (N.factorial : ℝ)) := by gcongr
      _ = _ := by ring
  have hlim_sub : Tendsto (fun M : ℕ ↦ ∑ x ∈ simplexLattice n (M + 1),
      (ev (meixnerBirthDeathDiffOp a β p) x * ev q x * w x -
        ev p x * ev (meixnerBirthDeathDiffOp a β q) x * w x)) atTop (nhds 0) := by
    have h0 := (tendsto_add_atTop_iff_nat 1).mpr ((hshell_tendsto p q).sub (hshell_tendsto q p))
    rw [sub_zero] at h0; refine h0.congr fun M ↦ ?_
    rw [sum_sub_distrib, hpart M p q, sum_congr rfl (fun _ _ ↦ by ring :
        ∀ x ∈ simplexLattice n (M + 1), ev p x * ev (meixnerBirthDeathDiffOp a β q) x * w x =
          ev (meixnerBirthDeathDiffOp a β q) x * ev p x * w x), hpart M q p,
      sum_congr rfl (fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring :
        ∀ x ∈ simplexLattice n M, ∑ j : Fin n, (β + ∑ r : Fin n, (x r : ℝ)) * a j * w x *
          (ev p x - ev p (x + Pi.single j 1)) * (ev q x - ev q (x + Pi.single j 1)) =
        ∑ j : Fin n, (β + ∑ r : Fin n, (x r : ℝ)) * a j * w x *
          (ev q x - ev q (x + Pi.single j 1)) * (ev p x - ev p (x + Pi.single j 1)))]
    linarith
  exact (tendsto_add_atTop_iff_nat 1).mp hlim_sub

/-- Symmetry of `meixnerTotalDiffOp a β` under the negative multinomial `tsum` inner product. -/
theorem tsum_eval_meixnerTotalDiffOp_mul_negMultinomialWeight_symm {n : ℕ} {a : Fin n → ℝ}
    {β : ℝ} (ha : ∀ i, 0 < a i) (hsum : ∑ i : Fin n, a i < 1) (hβ : 0 < β)
    (p q : MvPolynomial (Fin n) ℝ) :
    (∑' x : Fin n → ℕ, eval (fun i ↦ (x i : ℝ)) (meixnerTotalDiffOp a β p) *
        eval (fun i ↦ (x i : ℝ)) q * negMultinomialWeight a β x) =
      ∑' x : Fin n → ℕ, eval (fun i ↦ (x i : ℝ)) p *
        eval (fun i ↦ (x i : ℝ)) (meixnerTotalDiffOp a β q) * negMultinomialWeight a β x := by
  have hbd1 := summable_eval_mul_negMultinomialWeight ha hsum hβ (meixnerBirthDeathDiffOp a β p * q)
  have hmin1 := summable_eval_mul_negMultinomialWeight ha hsum hβ (meixnerMinorDiffOp a 0 p * q)
  have hbd2 := summable_eval_mul_negMultinomialWeight ha hsum hβ (p * meixnerBirthDeathDiffOp a β q)
  have hmin2 := summable_eval_mul_negMultinomialWeight ha hsum hβ (p * meixnerMinorDiffOp a 0 q)
  simp only [map_mul] at hbd1 hmin1 hbd2 hmin2
  have h1 : (∑' x : Fin n → ℕ, eval (fun i ↦ (x i : ℝ)) (meixnerTotalDiffOp a β p) *
      eval (fun i ↦ (x i : ℝ)) q * negMultinomialWeight a β x) =
      (∑' x : Fin n → ℕ, eval (fun i ↦ (x i : ℝ)) (meixnerBirthDeathDiffOp a β p) *
        eval (fun i ↦ (x i : ℝ)) q * negMultinomialWeight a β x) +
      ∑' x : Fin n → ℕ, eval (fun i ↦ (x i : ℝ)) (meixnerMinorDiffOp a 0 p) *
        eval (fun i ↦ (x i : ℝ)) q * negMultinomialWeight a β x := by
    rw [← hbd1.tsum_add hmin1]
    exact tsum_congr fun x ↦ by simp only [meixnerTotalDiffOp_apply, map_add]; ring
  have h2 : (∑' x : Fin n → ℕ, eval (fun i ↦ (x i : ℝ)) p *
      eval (fun i ↦ (x i : ℝ)) (meixnerTotalDiffOp a β q) * negMultinomialWeight a β x) =
      (∑' x : Fin n → ℕ, eval (fun i ↦ (x i : ℝ)) p *
        eval (fun i ↦ (x i : ℝ)) (meixnerBirthDeathDiffOp a β q) * negMultinomialWeight a β x) +
      ∑' x : Fin n → ℕ, eval (fun i ↦ (x i : ℝ)) p *
        eval (fun i ↦ (x i : ℝ)) (meixnerMinorDiffOp a 0 q) * negMultinomialWeight a β x := by
    rw [← hbd2.tsum_add hmin2]
    exact tsum_congr fun x ↦ by simp only [meixnerTotalDiffOp_apply, map_add]; ring
  rw [h1, h2, tsum_eval_meixnerBirthDeathDiffOp_mul_negMultinomialWeight_symm ha hsum hβ p q,
    tsum_eval_meixnerMinorDiffOp_mul_negMultinomialWeight_symm ha hsum hβ 0 p q]

end NegMultinomialMeasure

end Papers.arxiv_2305_09170
