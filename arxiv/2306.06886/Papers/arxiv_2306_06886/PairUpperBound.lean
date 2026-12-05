module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Brown-Sarre, Gerardo González Robert,
   Mumtaz Hussain, "Metrical properties of weighted products of consecutive L\"uroth digits",
   arXiv:2306.06886 (arXiv:2306.06886v1), https://arxiv.org/abs/2306.06886v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_06886.SingleDigitDimension

import PaperLib.Dynamics.IntervalMap.AffineCantorSet
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Log

/-!
# Two-Weight Upper Bound, First-Case Lower Bound, and Higher-Weight Conjecture

This module formalizes three parts of Brown-Sarre, González Robert, and Hussain
(`arXiv:2306.06886v1`), proved under standard Lean axioms:

1. **Section 5.2.1 & 5.3 (Upper bound of Theorems 5.1 and 1.3)**: for $\mathbf{t} \in
   \mathbb{R}_{>0}^2$ and $B > 1$, $\dim_{\mathrm{H}} \mathcal{E}_{\mathbf{t}}(B) \le s_0(B)$ via
   splitting at the balance base $A \in (1, B)$, extending to any $\Psi$ with $B(\Psi) = B$ by
   continuity of $B \mapsto s_0(B)$.
2. **Section 5.2.2 (Lemma 5.7)**: when
   $\frac{s_0(B)}{t_1} - \frac{2 s_0(B) - 1}{t_0} \le 0$, one has
   $\dim_{\mathrm{H}} \mathcal{E}_{\mathbf{t}}(\Psi) \ge s_0(B)$ (and in particular
   $\dim_{\mathrm{H}} \mathcal{E}_{\mathbf{t}}(B) \ge s_0(B)$).
3. **Section 6 (Conjecture 6.1)**: refutation of the literal printed recurrence
   (`literalHigherWeightExp`, `LiteralHigherWeightConjecture`, `not_literalHigherWeightConjecture`)
   and formulation of the repaired scaling-homogeneous BHKW recurrence (`bhkwWeightExp`,
   `HigherWeightDimensionConjecture`).

## Main declarations

* `Papers.arxiv_2306_06886.pairExpLurothSet`, `Papers.arxiv_2306_06886.lowerGrowthRate_pow`,
  `Papers.arxiv_2306_06886.weightedLurothSet_scale`: $\mathcal{E}_{\mathbf{t}}(B)$, growth rate
  of $B^n$, and scaling invariance $\mathcal{E}_{c \mathbf{t}}(\Psi^c) =
  \mathcal{E}_{\mathbf{t}}(\Psi)$.
* `Papers.arxiv_2306_06886.dimH_pairExpLurothSet_le_pairDimRoot`,
  `Papers.arxiv_2306_06886.dimH_weightedLurothSet_pair_le`: upper Hausdorff dimension bounds
  $\dim_{\mathrm{H}} \mathcal{E}_{\mathbf{t}}(B) \le s_0(B)$ and
  $\dim_{\mathrm{H}} \mathcal{E}_{\mathbf{t}}(\Psi) \le s_0(B)$.
* `Papers.arxiv_2306_06886.pairDimRoot_le_dimH_weightedLurothSet_of_case1`,
  `Papers.arxiv_2306_06886.pairDimRoot_le_dimH_pairExpLurothSet_of_case1`: first-case lower
  bounds for general $\Psi$ and $\mathcal{E}_{\mathbf{t}}(B)$.
* `Papers.arxiv_2306_06886.literalHigherWeightExp`,
  `Papers.arxiv_2306_06886.LiteralHigherWeightConjecture`,
  `Papers.arxiv_2306_06886.not_literalHigherWeightConjecture`: literal Section 6 recurrence and
  scaling counterexample at $m = 3$.
* `Papers.arxiv_2306_06886.bhkwWeightExp`, `Papers.arxiv_2306_06886.bhkwWeightExp_one`,
  `Papers.arxiv_2306_06886.bhkwWeightExp_two`, `Papers.arxiv_2306_06886.bhkwWeightExp_scale`,
  `Papers.arxiv_2306_06886.HigherWeightDimensionConjecture`: repaired homogeneous BHKW recurrence
  and conjecture.

## Source correspondence

* Section 5 (`\label{LEM:TEO:Aux}`, lines 815–827, 988–1081): `pairExpLurothSet`,
  `dimH_pairExpLurothSet_le_pairDimRoot`.
* Section 5.2.2 (`\label{LE:LEM:TEO:Aux:02}`, lines 1136–1147) & Section 5.3 (lines 1962–1975):
  `dimH_weightedLurothSet_pair_le`, `pairDimRoot_le_dimH_weightedLurothSet_of_case1`,
  `pairDimRoot_le_dimH_pairExpLurothSet_of_case1`.
* Section 6 (`\label{SEC:FINALREMARKS}`, lines 2107–2121): `literalHigherWeightExp`,
  `LiteralHigherWeightConjecture`, `not_literalHigherWeightConjecture`, `bhkwWeightExp`,
  `HigherWeightDimensionConjecture`.

## Formalization Notes

* In Section 5.2.1 (`arXiv:2306.06886v1`, line 1023), the displayed ceiling writes
  $B^n / d_n^{t_0 / t_1}$ in place of $(B^n / d_n^{t_0})^{1 / t_1}$ (corrected on line 1025), and
  lines 1051–1055 omit a logarithmic factor $O(n)$ when $s(2 - t_0 / t_1) = 1$; since $n q^n$ is
  summable for $q < 1$, the upper bound $\dim_{\mathrm{H}} \mathcal{E}_{\mathbf{t}}(B) \le s_0(B)$
  remains valid.
* In Section 6 (`arXiv:2306.06886v1`, lines 2109–2121), the printed recurrence omits the factor
  $t_j$ before $(2 s - 1) / \max\{t_0, \dots, t_{j - 1}\}$, violating scaling invariance
  $\mathcal{E}_{c \mathbf{t}}(\Psi^c) = \mathcal{E}_{\mathbf{t}}(\Psi)$ and refuting literal
  Conjecture 6.1 (`not_literalHigherWeightConjecture`). Restoring $t_j$ yields `bhkwWeightExp`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2306_06886

/-! ### 1. Pair Exponential Set $\mathcal{E}_{\mathbf{t}}(B)$ and Scaling Identities -/

/-- The two-weight exponential Lüroth limsup set
$\mathcal{E}_{\mathbf{t}}(B) = \{x \in (0, 1] \mid d_n(x)^{t_0} d_{n+1}(x)^{t_1} \ge B^n
\text{ for infinitely many } n \ge 1\}$. -/
def pairExpLurothSet (t : Fin 2 → ℝ) (B : ℝ) : Set ℝ :=
  weightedLurothSet t (fun n ↦ B ^ n)

theorem pairExpLurothSet_def (t : Fin 2 → ℝ) (B : ℝ) :
    pairExpLurothSet t B = weightedLurothSet t (fun n ↦ B ^ n) := by rfl

@[simp, grind =] theorem mem_pairExpLurothSet_iff {t : Fin 2 → ℝ} {B x : ℝ} :
    x ∈ pairExpLurothSet t B ↔
      x ∈ Set.Ioc 0 1 ∧
        {n : ℕ | 1 ≤ n ∧
          B ^ n ≤ (lurothDigit n x : ℝ) ^ (t 0) *
            (lurothDigit (n + 1) x : ℝ) ^ (t 1)}.Infinite := by
  simp [pairExpLurothSet_def, mem_weightedLurothSet_iff, Fin.prod_univ_two]

/-- For $B > 0$, the exponential threshold $\Psi(n) = B^n$ has lower exponential growth rate $B$. -/
theorem lowerGrowthRate_pow {B : ℝ} (hB : 0 < B) :
    lowerGrowthRate (fun n ↦ B ^ n) = ENNReal.ofReal B := by
  rw [lowerGrowthRate_eq_ofReal_iff hB,
    lowerGrowthLog_eq_liminf_log_div (fun n _ ↦ pow_pos hB n)]
  have hconst : (fun k : ℕ ↦ ((Real.log (B ^ (k + 1)) / ((k + 1 : ℕ) : ℝ) : ℝ) : EReal)) =
      fun _ ↦ (Real.log B : EReal) := by
    ext k
    have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [Real.log_pow, mul_div_cancel_left₀ _ hk]
  rw [hconst, Filter.liminf_const]

/-- Scaling invariance $\mathcal{E}_{c \mathbf{t}}(\Psi^c) = \mathcal{E}_{\mathbf{t}}(\Psi)$ for
any $c > 0$ and $\Psi$ nonnegative on $n \ge 1$. -/
theorem weightedLurothSet_scale {m : ℕ} (t : Fin m → ℝ) {Ψ : ℕ → ℝ} (hΨ : ∀ n ≥ 1, 0 ≤ Ψ n)
    {c : ℝ} (hc : 0 < c) :
    weightedLurothSet (fun i ↦ c * t i) (fun n ↦ (Ψ n) ^ c) = weightedLurothSet t Ψ := by
  ext x; simp only [mem_weightedLurothSet_iff]
  refine and_congr_right fun hx ↦ ?_
  have hset :
      {n : ℕ | 1 ≤ n ∧ (Ψ n) ^ c ≤ ∏ i : Fin m, (lurothDigit (n + i.1) x : ℝ) ^ (c * t i)} =
        {n : ℕ | 1 ≤ n ∧ Ψ n ≤ ∏ i : Fin m, (lurothDigit (n + i.1) x : ℝ) ^ (t i)} := by
    ext n; simp only [Set.mem_ofPred_eq]
    refine and_congr_right fun hn ↦ ?_
    have hd_pos : ∀ i : Fin m, (0 : ℝ) < (lurothDigit (n + i.1) x : ℝ) := fun i ↦ by
      have := two_le_lurothDigit hx (by omega : 1 ≤ n + i.1); positivity
    have hprod_eq : ∏ i : Fin m, (lurothDigit (n + i.1) x : ℝ) ^ (c * t i) =
        (∏ i : Fin m, (lurothDigit (n + i.1) x : ℝ) ^ (t i)) ^ c := by
      symm
      rw [← Real.finsetProd_rpow _ _ (fun i _ ↦ (Real.rpow_pos_of_pos (hd_pos i) _).le)]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [← Real.rpow_mul (hd_pos i).le, mul_comm]
    have hprod_nonneg : 0 ≤ ∏ i : Fin m, (lurothDigit (n + i.1) x : ℝ) ^ (t i) :=
      Finset.prod_nonneg fun i _ ↦ (Real.rpow_pos_of_pos (hd_pos i) _).le
    rw [hprod_eq, Real.rpow_le_rpow_iff (hΨ n hn) hprod_nonneg hc]
  rw [hset]

/-! ### 2. Section 5.2.1: Upper Bound of Theorem 5.1 -/

private lemma id_strictMono_Ioi : StrictMonoOn (id : ℝ → ℝ) (Set.Ioi 0) := fun _ _ _ _ h ↦ h
private lemma id_cont_Ioi : ContinuousOn (id : ℝ → ℝ) (Set.Ioi 0) := continuous_id.continuousOn
private lemma id_pos_Ioi : ∀ s > 0, 0 < (id : ℝ → ℝ) s := fun _ hs ↦ hs

private lemma rpow_inv_pow_rpow {a r : ℝ} (ha : 0 < a) (hr : r ≠ 0) (n : ℕ) :
    ((a ^ (1 / r)) ^ n) ^ r = a ^ n := by
  rw [← Real.rpow_natCast (a ^ (1 / r)) n, ← Real.rpow_mul ha.le, ← Real.rpow_mul ha.le,
    show 1 / r * (n : ℝ) * r = (n : ℝ) by field_simp, Real.rpow_natCast]

private lemma pow_rpow_comm {a r : ℝ} (ha : 0 ≤ a) (n : ℕ) : (a ^ n) ^ r = (a ^ r) ^ n := by
  rw [← Real.rpow_natCast a n, ← Real.rpow_mul ha, ← Real.rpow_natCast (a ^ r) n,
    ← Real.rpow_mul ha, mul_comm]

private lemma sum_Ico_one_two_pow {α : Type*} [AddCommMonoid α] (m : ℕ) (f : ℕ → α) :
    ∑ k ∈ Finset.Ico 1 (2 ^ m), f k =
      ∑ j ∈ Finset.range m, ∑ k ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), f k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih]
    exact (Finset.sum_Ico_consecutive f Nat.one_le_two_pow
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m))).symm

private lemma sum_Icc_two_rpow_le (e : ℝ) {K : ℕ} (hK : 1 ≤ K) :
    ∑ k ∈ Finset.Icc 2 K, (k : ℝ) ^ (-e) ≤
      ((Nat.log 2 K + 1 : ℕ) : ℝ) * max 1 ((2 : ℝ) ^ (-e)) * max 1 ((K : ℝ) ^ (1 - e)) := by
  let m : ℕ := Nat.log 2 K + 1
  have hsub : Finset.Icc 2 K ⊆ Finset.Ico 1 (2 ^ m) := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk; rw [Finset.mem_Ico]
    exact ⟨by omega, hk.2.trans_lt (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) K)⟩
  have hstep1 : ∑ k ∈ Finset.Icc 2 K, (k : ℝ) ^ (-e) ≤
      ∑ k ∈ Finset.Ico (1 : ℕ) (2 ^ m), (k : ℝ) ^ (-e) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg k) _
  have hblock : ∀ j ∈ Finset.range m,
      ∑ k ∈ Finset.Ico ((2 : ℕ) ^ j) (2 ^ (j + 1)), (k : ℝ) ^ (-e) ≤
        max 1 ((2 : ℝ) ^ (-e)) * max 1 ((K : ℝ) ^ (1 - e)) := fun j hj ↦ by
    rw [Finset.mem_range] at hj
    have hpow_pos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
    have hpow_ge1 : (1 : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := by
      exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ j)
    have hsum_le : ∑ k ∈ Finset.Ico ((2 : ℕ) ^ j) (2 ^ (j + 1)), (k : ℝ) ^ (-e) ≤
        ∑ _k ∈ Finset.Ico ((2 : ℕ) ^ j) (2 ^ (j + 1)),
          max 1 ((2 : ℝ) ^ (-e)) * ((2 ^ j : ℕ) : ℝ) ^ (-e) :=
      Finset.sum_le_sum fun k hk ↦ by
        rw [Finset.mem_Ico] at hk
        have hkl : ((2 ^ j : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
        have hku : (k : ℝ) ≤ 2 * ((2 ^ j : ℕ) : ℝ) := by
          exact_mod_cast (by rw [pow_succ'] at hk; omega : k ≤ 2 * 2 ^ j)
        rcases le_or_gt 0 e with he | he
        · exact (Real.rpow_le_rpow_of_nonpos hpow_pos hkl (neg_nonpos.mpr he)).trans
            (le_mul_of_one_le_left (Real.rpow_nonneg hpow_pos.le _) (le_max_left _ _))
        · have h1 := Real.rpow_le_rpow (Nat.cast_nonneg k) hku (by linarith : 0 ≤ -e)
          rw [Real.mul_rpow (by norm_num) hpow_pos.le] at h1
          exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    rw [Finset.sum_const, Nat.card_Ico, show 2 ^ (j + 1) - 2 ^ j = 2 ^ j by rw [pow_succ]; omega,
      nsmul_eq_mul,
      show ((2 ^ j : ℕ) : ℝ) * (max 1 ((2 : ℝ) ^ (-e)) * ((2 ^ j : ℕ) : ℝ) ^ (-e)) =
        max 1 ((2 : ℝ) ^ (-e)) * (((2 ^ j : ℕ) : ℝ) ^ (1 : ℝ) * ((2 ^ j : ℕ) : ℝ) ^ (-e)) by
          rw [Real.rpow_one]; ring,
      ← Real.rpow_add hpow_pos, ← sub_eq_add_neg] at hsum_le
    have hpow_le_K : ((2 ^ j : ℕ) : ℝ) ≤ (K : ℝ) := by
      exact_mod_cast (Nat.pow_le_pow_right (by norm_num) (by omega : j ≤ Nat.log 2 K)).trans
        (Nat.pow_log_le_self 2 (by omega))
    have hpow_rpow : ((2 ^ j : ℕ) : ℝ) ^ (1 - e) ≤ max 1 ((K : ℝ) ^ (1 - e)) := by
      rcases le_or_gt (1 - e) 0 with hle | hgt
      · exact (Real.rpow_le_one_of_one_le_of_nonpos hpow_ge1 hle).trans (le_max_left _ _)
      · exact (Real.rpow_le_rpow hpow_pos.le hpow_le_K hgt.le).trans (le_max_right _ _)
    exact hsum_le.trans (mul_le_mul_of_nonneg_left hpow_rpow (by positivity))
  rw [sum_Ico_one_two_pow] at hstep1
  exact hstep1.trans ((Finset.sum_le_sum hblock).trans_eq (by simp [m, mul_assoc]))

private lemma max_one_pow_eq {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    max 1 (x ^ n) = (max 1 x) ^ n := by
  rcases le_total x 1 with h | h
  · rw [max_eq_left h, one_pow, max_eq_left (pow_le_one₀ hx h)]
  · rw [max_eq_right h, max_eq_right (one_le_pow₀ h)]

private lemma genInfinitePressure_one_eq_tsum_lurothDigit (s : ℝ) :
    genInfinitePressure 1 id s =
      ∑' d : LurothDigit, ENNReal.ofReal (1 / ((d.1 : ℝ) ^ s * ((d.1 : ℝ) - 1) ^ s)) := by
  let e : ℕ ≃ LurothDigit :=
    { toFun := fun k ↦ ⟨k + 2, by omega⟩, invFun := fun d ↦ d.1 - 2
      left_inv := fun k ↦ by dsimp; omega
      right_inv := fun d ↦ Subtype.ext (by dsimp; have := d.2; omega) }
  rw [genInfinitePressure_def, ← e.tsum_eq]; congr 1 with k; dsimp [e]
  rw [Real.one_rpow, mul_one, show ((k + 2 : ℕ) : ℝ) - 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring]

private lemma tsum_fin_lurothDigit_cylinderLength_rpow (s : ℝ) (m : ℕ) :
    (∑' w : Fin m → LurothDigit,
      ENNReal.ofReal ((lurothCylinderLength (fun j ↦ (w j).1)) ^ s)) =
      (genInfinitePressure 1 id s) ^ m := by
  induction m with
  | zero => simp [tsum_fintype]
  | succ m ih =>
    let hequiv : (LurothDigit × (Fin m → LurothDigit)) ≃ (Fin (m + 1) → LurothDigit) :=
      { toFun := fun p ↦ Fin.snoc p.2 p.1, invFun := fun w ↦ (w (Fin.last m), Fin.init w)
        left_inv := fun p ↦ Prod.ext (by simp) (by simp), right_inv := Fin.snoc_init_self }
    rw [← hequiv.tsum_eq, tsum_prod']
    have hinner : ∀ d : LurothDigit,
        (∑' w : Fin m → LurothDigit,
          ENNReal.ofReal ((lurothCylinderLength (fun j ↦ (hequiv (d, w) j).1)) ^ s)) =
          ENNReal.ofReal (1 / ((d.1 : ℝ) ^ s * ((d.1 : ℝ) - 1) ^ s)) *
            (genInfinitePressure 1 id s) ^ m := fun d ↦ by
      have hd2 : (2 : ℝ) ≤ (d.1 : ℝ) := by exact_mod_cast d.2
      have hd1 : 0 < (d.1 : ℝ) - 1 := by linarith
      rw [← ih, ← ENNReal.tsum_mul_left]; congr 1 with w
      have hsnoc_val : (fun j : Fin (m + 1) ↦ (hequiv (d, w) j).1) =
          Fin.snoc (α := fun _ ↦ ℕ) (fun j ↦ (w j).1) d.1 := by
        ext j; rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl <;> simp [hequiv]
      have hL_pos := lurothCylinderLength_pos (fun j : Fin m ↦ (w j).2)
      rw [hsnoc_val, lurothCylinderLength_snoc, Real.mul_rpow hL_pos.le (by positivity),
        Real.div_rpow zero_le_one (by positivity), Real.one_rpow,
        Real.mul_rpow (by positivity) hd1.le, mul_comm, ENNReal.ofReal_mul (by positivity)]
    simp_rw [hinner, ENNReal.tsum_mul_right, ← genInfinitePressure_one_eq_tsum_lurothDigit,
      pow_succ']

private lemma lurothCylinderLength_le_half_pow {m : ℕ} {c : Fin m → ℕ} (hc : ∀ j, 2 ≤ c j) :
    lurothCylinderLength c ≤ (1 / 2 : ℝ) ^ m := by
  rw [lurothCylinderLength_def]
  refine (Finset.prod_le_prod₀ (g := fun _ ↦ (1 / 2 : ℝ)) (fun j _ ↦ ?_) (fun j _ ↦ ?_)).trans_eq
    (by simp)
  · have hj : (2 : ℝ) ≤ (c j : ℝ) := by exact_mod_cast hc j
    have : 0 < (c j : ℝ) * ((c j : ℝ) - 1) := by nlinarith
    positivity
  · have hj : (2 : ℝ) ≤ (c j : ℝ) := by exact_mod_cast hc j
    exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) (by nlinarith)

private lemma dimH_pairLowerBranch_le {t : Fin 2 → ℝ} (ht : ∀ i, 0 < t i)
    {B s : ℝ} (hB : 1 < B) (hs : s ∈ Set.Ioo (1 / 2) 1) (hP_lt1 : infinitePressure t B s < 1) :
    let A := balanceBase t B s
    dimH {x ∈ Set.Ioc 0 1 | {n : ℕ | 1 ≤ n ∧ (lurothDigit n x : ℝ) ^ (t 0) ≤ A ^ n ∧
      B ^ n / (lurothDigit n x : ℝ) ^ (t 0) ≤ (lurothDigit (n + 1) x : ℝ) ^ (t 1)}.Infinite} ≤
      ENNReal.ofReal s := by
  intro A
  have ht0 : 0 < t 0 := ht 0; have ht1 : 0 < t 1 := ht 1
  have hB0 : 0 < B := zero_lt_one.trans hB; have hs0 : 0 < s := by linarith [hs.1]
  obtain ⟨h1A, hAB⟩ := one_lt_balanceBase_and_lt_B ht hB hs
  have hA0 : 0 < A := zero_lt_one.trans h1A
  let α₀ : ℝ := A ^ (1 / t 0); let α₁ : ℝ := (B / A) ^ (1 / t 1)
  have hα₀ : 1 < α₀ := Real.one_lt_rpow h1A (by positivity)
  have hα₁ : 1 < α₁ := Real.one_lt_rpow ((one_lt_div hA0).2 hAB) (by positivity)
  let E' : Set ℝ :=
    {x ∈ Set.Ioc 0 1 | {n : ℕ | 1 ≤ n ∧ (lurothDigit n x : ℝ) ^ (t 0) ≤ A ^ n ∧
      B ^ n / (lurothDigit n x : ℝ) ^ (t 0) ≤ (lurothDigit (n + 1) x : ℝ) ^ (t 1)}.Infinite}
  let R (n d : ℕ) : ℝ := (B ^ n / (d : ℝ) ^ (t 0)) ^ (1 / t 1)
  have hR_pos : ∀ n {d : ℕ}, 2 ≤ d → 0 < R n d := fun n {d} hd ↦ by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    exact Real.rpow_pos_of_pos (div_pos (pow_pos hB0 n) (Real.rpow_pos_of_pos hd_pos _)) _
  have hR_ge_α₁ : ∀ n {d : ℕ}, 2 ≤ d → d ≤ ⌊α₀ ^ n⌋₊ → α₁ ^ n ≤ R n d := fun n {d} hd hdle ↦ by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hdt0 : (d : ℝ) ^ (t 0) ≤ A ^ n := (Real.rpow_le_rpow hd_pos.le
      ((Nat.le_floor_iff (pow_nonneg (zero_lt_one.trans hα₀).le n)).mp hdle) ht0.le).trans_eq
      (rpow_inv_pow_rpow hA0 ht0.ne' n)
    rw [← pow_rpow_comm (by positivity : 0 ≤ B / A) n]
    refine Real.rpow_le_rpow (pow_nonneg (by positivity) n) ?_ (by positivity)
    rw [div_pow]
    exact div_le_div_of_nonneg_left (pow_nonneg hB0.le n) (Real.rpow_pos_of_pos hd_pos _) hdt0
  obtain ⟨M₀, hM₀⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hα₁).eventually_gt_atTop 2).exists
  let Idx (M : ℕ) : Type :=
    Σ (n : {n : ℕ // M + 1 ≤ n}),
      (Fin (n.1 - 1) → LurothDigit) × {k : ℕ // k ∈ Finset.Icc 2 ⌊α₀ ^ n.1⌋₊}
  let coverWord {M : ℕ} (i : Idx M) : Fin (i.1.1 - 1 + 1) → ℕ :=
    Fin.snoc (α := fun _ ↦ ℕ) (fun j ↦ (i.2.1 j).1) i.2.2.1
  have hcoverWord_ge2 : ∀ {M : ℕ} (i : Idx M) (j : Fin (i.1.1 - 1 + 1)), 2 ≤ coverWord i j :=
    fun i j ↦ by
      rcases Fin.eq_castSucc_or_eq_last j with ⟨k, rfl⟩ | rfl
      · simpa [coverWord] using (i.2.1 k).2
      · simpa [coverWord] using (Finset.mem_Icc.1 i.2.2.2).1
  let coverSet (M : ℕ) (i : Idx M) : Set ℝ :=
    Set.Icc (lurothConvergent (coverWord i))
      (lurothConvergent (coverWord i) +
        lurothCylinderLength (coverWord i) * (2 / R i.1.1 i.2.2.1))
  have hediam_eq : ∀ M (i : Idx M), Metric.ediam (coverSet M i) =
      ENNReal.ofReal (lurothCylinderLength (coverWord i) * (2 / R i.1.1 i.2.2.1)) := fun M i ↦ by
    dsimp [coverSet]; rw [Real.ediam_Icc]; congr 1; ring
  have hr_tend : Tendsto (fun M : ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ M)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have hediam_le : ∀ M (i : Idx (M + M₀)),
      Metric.ediam (coverSet (M + M₀) i) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ M) := fun M i ↦ by
    rw [hediam_eq]; refine ENNReal.ofReal_le_ofReal ?_
    have hd_mem := Finset.mem_Icc.1 i.2.2.2
    have hR_gt2 : 2 < R i.1.1 i.2.2.1 :=
      (hM₀.trans_le (pow_le_pow_right₀ hα₁.le (by have := i.1.2; omega))).trans_le
        (hR_ge_α₁ i.1.1 hd_mem.1 hd_mem.2)
    exact ((mul_le_mul (lurothCylinderLength_le_half_pow (hcoverWord_ge2 i))
      ((div_le_one (by linarith)).2 hR_gt2.le) (by positivity) (by positivity)).trans_eq
      (mul_one _)).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (by have := i.1.2; omega))
  have hcov : ∀ M : ℕ, E' ⊆ ⋃ i : Idx (M + M₀), coverSet (M + M₀) i := fun M x ⟨hxIoc, hxInf⟩ ↦ by
    obtain ⟨n, hn_ge, hn1, hdn_up, hdn1_low⟩ :=
      Filter.frequently_atTop.mp (Nat.frequently_atTop_iff_infinite.mpr hxInf) (M + M₀ + 1)
    let w : Fin (n - 1) → LurothDigit := fun j ↦
      ⟨lurothDigit (j.1 + 1) x, two_le_lurothDigit hxIoc (Nat.succ_pos j.1)⟩
    let dn : ℕ := lurothDigit n x; have hdn2 : 2 ≤ dn := two_le_lurothDigit hxIoc hn1
    have hdn_le_α₀ : (dn : ℝ) ≤ α₀ ^ n := by
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg dn) _) hdn_up
        (by positivity : (0 : ℝ) ≤ 1 / t 0)
      rwa [← Real.rpow_mul (Nat.cast_nonneg dn), mul_one_div_cancel ht0.ne', Real.rpow_one,
        pow_rpow_comm hA0.le n] at h1
    let i : Idx (M + M₀) := ⟨⟨n, hn_ge⟩, w, ⟨dn, Finset.mem_Icc.2 ⟨hdn2, Nat.le_floor hdn_le_α₀⟩⟩⟩
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    let dn1 : ℕ := lurothDigit (n + 1) x
    have hdn1_2 : 2 ≤ dn1 := two_le_lurothDigit hxIoc (by omega)
    have hR_le_dn1 : R n dn ≤ (dn1 : ℝ) := by
      have h1 := Real.rpow_le_rpow (div_nonneg (pow_nonneg hB0.le n)
        (Real.rpow_nonneg (Nat.cast_nonneg dn) _)) hdn1_low (by positivity : (0 : ℝ) ≤ 1 / t 1)
      rwa [← Real.rpow_mul (Nat.cast_nonneg dn1), mul_one_div_cancel ht1.ne', Real.rpow_one] at h1
    have hR_gt2 : 2 < R n dn := (hM₀.trans_le (pow_le_pow_right₀ hα₁.le (by omega))).trans_le
      (hR_ge_α₁ n hdn2 (Nat.le_floor hdn_le_α₀))
    have hdiv_le : 1 / ((dn1 : ℝ) - 1) ≤ 2 / R n dn := by
      have hdn1_r : (2 : ℝ) ≤ (dn1 : ℝ) := by exact_mod_cast hdn1_2
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
    have hx_cyl : x ∈ lurothCylinder (Fin.snoc (α := fun _ ↦ ℕ) (coverWord i) dn1) := by
      rw [mem_lurothCylinder_iff]; refine ⟨hxIoc, fun j ↦ ?_⟩
      rcases Fin.eq_castSucc_or_eq_last j with ⟨k, rfl⟩ | rfl
      · rcases Fin.eq_castSucc_or_eq_last k with ⟨k', rfl⟩ | rfl
        · simp [coverWord, i, w]
        · simp [coverWord, i, dn, show n - 1 + 1 = n by omega]
      · simp [i, dn1, show n - 1 + 1 = n by omega]
    have hsnoc_ge2 : ∀ j, 2 ≤ Fin.snoc (α := fun _ ↦ ℕ) (coverWord i) dn1 j := fun j ↦ by
      rcases Fin.eq_castSucc_or_eq_last j with ⟨k, rfl⟩ | rfl
      · simpa using hcoverWord_ge2 i k
      · simpa using hdn1_2
    rw [lurothCylinder_eq_Ioc (Nat.succ_pos _) hsnoc_ge2, lurothConvergent_snoc,
      lurothUpperEndpoint_snoc, Set.mem_Ioc] at hx_cyl
    have hL_pos := lurothCylinderLength_pos (hcoverWord_ge2 i)
    have hup : lurothCylinderLength (coverWord i) / ((dn1 : ℝ) - 1) ≤
        lurothCylinderLength (coverWord i) * (2 / R n dn) := by
      rw [div_eq_mul_inv, ← one_div]; exact mul_le_mul_of_nonneg_left hdiv_le hL_pos.le
    have hdn1_pos : (0 : ℝ) < (dn1 : ℝ) := by exact_mod_cast (by omega : 0 < dn1)
    dsimp only [coverSet]; rw [Set.mem_Icc]
    exact ⟨by linarith [hx_cyl.1, div_pos hL_pos hdn1_pos], by linarith [hx_cyl.2]⟩
  let e : ℝ := s * (2 - t 0 / t 1)
  let Z : ℝ := ∑' d : ℕ, 1 / (((d + 2 : ℕ) : ℝ) ^ s * (((d + 1 : ℕ) : ℝ) ^ s))
  have hZ_sum : Summable (fun d : ℕ ↦ 1 / (((d + 2 : ℕ) : ℝ) ^ s * (((d + 1 : ℕ) : ℝ) ^ s))) := by
    simpa [id_eq] using summable_genInfinitePressureTerm zero_lt_one id hs.1
  have hZ_pos : 0 < Z := hZ_sum.tsum_pos (fun _ ↦ by positivity) 0 (by positivity)
  have hZ_enn : genInfinitePressure 1 id s = ENNReal.ofReal Z := by
    rw [genInfinitePressure_eq_ofReal_tsum zero_lt_one id hs.1]
    congr 1; exact tsum_congr fun _ ↦ by simp [id_eq]
  let q : ℝ := Z / B ^ (twoWeightExp (t 0) (t 1) s)
  have hq_pos : 0 < q := div_pos hZ_pos (Real.rpow_pos_of_pos hB0 _)
  have hq_lt1 : q < 1 := by
    have hP_eq : infinitePressure t B s = ENNReal.ofReal q := by
      rw [infinitePressure_def, genInfinitePressure_eq_ofReal_tsum hB0 _ hs.1]
      congr 1; dsimp [q, Z]; rw [← tsum_div_const]; exact tsum_congr fun _ ↦ by ring
    exact ENNReal.ofReal_lt_one.mp (hP_eq ▸ hP_lt1)
  let L : ℕ := ⌈α₀⌉₊
  have hα₀_le_powL : α₀ ≤ (2 : ℝ) ^ L :=
    (Nat.le_ceil α₀).trans (by exact_mod_cast (Nat.lt_two_pow_self (n := L)).le)
  have hsum_nq : Summable (fun n : ℕ ↦ (n : ℝ) * q ^ n) :=
    (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1
      (by rw [Real.norm_of_nonneg hq_pos.le]; exact hq_lt1)).congr fun _ ↦ by simp
  let C_tot : ℝ := (4 : ℝ) ^ s * ((L + 1 : ℕ) : ℝ) * max 1 ((2 : ℝ) ^ (-e)) * Z⁻¹
  have hC_pos : 0 < C_tot := by positivity
  let M_tot : ℝ≥0∞ := ENNReal.ofReal (C_tot * ∑' n : ℕ, (n : ℝ) * q ^ n)
  refine Dynamics.dimH_le_of_forall_ediam_le_tsum (M := M_tot) hs0.le
    hr_tend (fun M ↦ coverSet (M + M₀)) ENNReal.ofReal_ne_top hediam_le hcov fun M ↦ ?_
  rw [tsum_sigma']
  have hn_bound : ∀ n : {n : ℕ // M + M₀ + 1 ≤ n},
      (∑' p : (Fin (n.1 - 1) → LurothDigit) × {k : ℕ // k ∈ Finset.Icc 2 ⌊α₀ ^ n.1⌋₊},
        Metric.ediam (coverSet (M + M₀) ⟨n, p⟩) ^ s) ≤
        ENNReal.ofReal (C_tot * ((n.1 : ℝ) * q ^ n.1)) := fun n ↦ by
    have hn1 : 1 ≤ n.1 := by have := n.2; omega
    have hK1 : 1 ≤ ⌊α₀ ^ n.1⌋₊ := (Nat.one_le_floor_iff _).2 (one_le_pow₀ hα₀.le)
    have hterm_le : ∀ w : Fin (n.1 - 1) → LurothDigit,
        ∀ dn : {k : ℕ // k ∈ Finset.Icc 2 ⌊α₀ ^ n.1⌋₊},
          Metric.ediam (coverSet (M + M₀) ⟨n, w, dn⟩) ^ s ≤
            ENNReal.ofReal ((lurothCylinderLength (fun j ↦ (w j).1)) ^ s) *
              ENNReal.ofReal ((4 : ℝ) ^ s * (dn.1 : ℝ) ^ (-e) * B ^ (-s * (n.1 : ℝ) / t 1)) := by
      intro w dn
      have hdn2 : 2 ≤ dn.1 := (Finset.mem_Icc.1 dn.2).1
      have hdn_r : (2 : ℝ) ≤ (dn.1 : ℝ) := by exact_mod_cast hdn2
      have hdn_pos : (0 : ℝ) < (dn.1 : ℝ) := by linarith
      have hLw_pos := lurothCylinderLength_pos (fun j : Fin (n.1 - 1) ↦ (w j).2)
      have hinv_dd : 1 / ((dn.1 : ℝ) * ((dn.1 : ℝ) - 1)) ≤ 2 * (dn.1 : ℝ) ^ (-2 : ℝ) := by
        rw [Real.rpow_neg hdn_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        simpa [div_eq_mul_inv] using (div_le_div_iff₀ (by nlinarith) (by positivity)).2
          (by nlinarith : 1 * (dn.1 : ℝ) ^ 2 ≤ 2 * ((dn.1 : ℝ) * ((dn.1 : ℝ) - 1)))
      have hinv_R : 2 / R n.1 dn.1 =
          2 * (dn.1 : ℝ) ^ (t 0 / t 1) * B ^ (-(n.1 : ℝ) / t 1) := by
        dsimp [R]
        rw [Real.div_rpow (pow_nonneg hB0.le n.1) (Real.rpow_nonneg hdn_pos.le _),
          div_div_eq_mul_div, ← Real.rpow_natCast B n.1, ← Real.rpow_mul hB0.le,
          ← Real.rpow_mul hdn_pos.le, div_eq_mul_inv, ← Real.rpow_neg hB0.le,
          show -(n.1 : ℝ) / t 1 = -((n.1 : ℝ) * (1 / t 1)) by ring,
          show t 0 / t 1 = t 0 * (1 / t 1) by ring]
      have hprod_le : lurothCylinderLength (coverWord (M := M + M₀) ⟨n, w, dn⟩) *
            (2 / R n.1 dn.1) ≤
          lurothCylinderLength (fun j ↦ (w j).1) *
            (4 * (dn.1 : ℝ) ^ (-(2 - t 0 / t 1)) * B ^ (-(n.1 : ℝ) / t 1)) := by
        rw [show lurothCylinderLength (coverWord (M := M + M₀) ⟨n, w, dn⟩) =
          lurothCylinderLength (fun j ↦ (w j).1) * (1 / ((dn.1 : ℝ) * ((dn.1 : ℝ) - 1))) by
            dsimp [coverWord]; rw [lurothCylinderLength_snoc], hinv_R]
        refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_dd hLw_pos.le)
          (by positivity)).trans_eq ?_
        have hd_comb : (dn.1 : ℝ) ^ (-2 : ℝ) * (dn.1 : ℝ) ^ (t 0 / t 1) =
            (dn.1 : ℝ) ^ (-(2 - t 0 / t 1)) := by rw [← Real.rpow_add hdn_pos]; congr 1; ring
        rw [← hd_comb]; ring
      have hpos_ediam : 0 < lurothCylinderLength (coverWord (M := M + M₀) ⟨n, w, dn⟩) *
          (2 / R n.1 dn.1) :=
        mul_pos (lurothCylinderLength_pos (hcoverWord_ge2 _)) (div_pos two_pos (hR_pos n.1 hdn2))
      rw [hediam_eq, ENNReal.ofReal_rpow_of_pos hpos_ediam, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal
        ((Real.rpow_le_rpow hpos_ediam.le hprod_le hs0.le).trans_eq ?_)
      rw [Real.mul_rpow hLw_pos.le (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by norm_num) (by positivity),
        ← Real.rpow_mul hdn_pos.le, ← Real.rpow_mul hB0.le,
        show -(2 - t 0 / t 1) * s = -e by dsimp [e]; ring,
        show -(n.1 : ℝ) / t 1 * s = -s * (n.1 : ℝ) / t 1 by ring]
    rw [tsum_prod']
    calc
      (∑' w : Fin (n.1 - 1) → LurothDigit,
        ∑' dn : {k : ℕ // k ∈ Finset.Icc 2 ⌊α₀ ^ n.1⌋₊},
          Metric.ediam (coverSet (M + M₀) ⟨n, w, dn⟩) ^ s)
        ≤ ∑' w : Fin (n.1 - 1) → LurothDigit,
            ∑' dn : {k : ℕ // k ∈ Finset.Icc 2 ⌊α₀ ^ n.1⌋₊},
              ENNReal.ofReal ((lurothCylinderLength (fun j ↦ (w j).1)) ^ s) *
                ENNReal.ofReal ((4 : ℝ) ^ s * (dn.1 : ℝ) ^ (-e) * B ^ (-s * (n.1 : ℝ) / t 1)) :=
          tsum_le_tsum fun w ↦ tsum_le_tsum fun dn ↦ hterm_le w dn
      _ = ENNReal.ofReal (Z ^ (n.1 - 1)) *
          ENNReal.ofReal ((4 : ℝ) ^ s * B ^ (-s * (n.1 : ℝ) / t 1) *
            ∑ k ∈ Finset.Icc 2 ⌊α₀ ^ n.1⌋₊, (k : ℝ) ^ (-e)) := by
          simp_rw [ENNReal.tsum_mul_left]
          rw [ENNReal.tsum_mul_right, tsum_fin_lurothDigit_cylinderLength_rpow, hZ_enn,
            ← ENNReal.ofReal_pow hZ_pos.le, tsum_fintype,
            ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity),
            Finset.sum_coe_sort (Finset.Icc 2 ⌊α₀ ^ n.1⌋₊)
              (fun k ↦ (4 : ℝ) ^ s * (k : ℝ) ^ (-e) * B ^ (-s * (n.1 : ℝ) / t 1))]
          congr 2; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ENNReal.ofReal (C_tot * ((n.1 : ℝ) * q ^ n.1)) := by
          rw [← ENNReal.ofReal_mul (pow_nonneg hZ_pos.le _)]; refine ENNReal.ofReal_le_ofReal ?_
          have hlog_le : ((Nat.log 2 ⌊α₀ ^ n.1⌋₊ + 1 : ℕ) : ℝ) ≤
              ((L + 1 : ℕ) : ℝ) * (n.1 : ℝ) := by
            have hK_le : ⌊α₀ ^ n.1⌋₊ ≤ 2 ^ (L * n.1) := Nat.floor_le_of_le <|
              (pow_le_pow_left₀ (zero_lt_one.trans hα₀).le hα₀_le_powL n.1).trans_eq
                (by rw [← pow_mul]; norm_cast)
            have hlog_nat : Nat.log 2 ⌊α₀ ^ n.1⌋₊ ≤ L * n.1 :=
              (Nat.log_mono_right hK_le).trans_eq (Nat.log_pow (by norm_num : 1 < 2) (L * n.1))
            exact_mod_cast (by nlinarith : Nat.log 2 ⌊α₀ ^ n.1⌋₊ + 1 ≤ (L + 1) * n.1)
          have hmax_le : max 1 ((⌊α₀ ^ n.1⌋₊ : ℝ) ^ (1 - e)) ≤ (max 1 (α₀ ^ (1 - e))) ^ n.1 := by
            have hpow_le : max 1 ((⌊α₀ ^ n.1⌋₊ : ℝ) ^ (1 - e)) ≤
                max 1 ((α₀ ^ n.1) ^ (1 - e)) := by
              rcases le_or_gt (1 - e) 0 with hle | hgt
              · rw [max_eq_left (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hK1) hle)]
                exact le_max_left _ _
              · exact max_le_max_left 1 (Real.rpow_le_rpow (Nat.cast_nonneg _)
                  (Nat.floor_le (pow_nonneg (zero_lt_one.trans hα₀).le n.1)) hgt.le)
            exact hpow_le.trans_eq (by
              rw [pow_rpow_comm (zero_lt_one.trans hα₀).le n.1, max_one_pow_eq (by positivity)])
          have hsum_dn' : ∑ k ∈ Finset.Icc 2 ⌊α₀ ^ n.1⌋₊, (k : ℝ) ^ (-e) ≤
              ((L + 1 : ℕ) : ℝ) * (n.1 : ℝ) * max 1 ((2 : ℝ) ^ (-e)) *
                (max 1 (α₀ ^ (1 - e))) ^ n.1 :=
            (sum_Icc_two_rpow_le e hK1).trans (mul_le_mul
              (mul_le_mul_of_nonneg_right hlog_le (by positivity)) hmax_le
              (by positivity) (by positivity))
          have hB_pow : B ^ (-s * (n.1 : ℝ) / t 1) * (max 1 (α₀ ^ (1 - e))) ^ n.1 =
              (1 / B ^ (twoWeightExp (t 0) (t 1) s)) ^ n.1 := by
            have hB_split : B ^ (-s * (n.1 : ℝ) / t 1) = (1 / B ^ (s / t 1)) ^ n.1 := by
              rw [one_div, ← Real.rpow_neg hB0.le, ← Real.rpow_natCast, ← Real.rpow_mul hB0.le]
              congr 1; ring
            have hα₀_exp : α₀ ^ (1 - e) = A ^ ((1 - s * (2 - t 0 / t 1)) / t 0) := by
              dsimp [α₀, e]; rw [← Real.rpow_mul hA0.le, one_div_mul_eq_div]
            rw [hB_split, ← mul_pow, mul_comm, ← div_eq_mul_one_div, hα₀_exp,
              max_one_balanceBase_rpow_div ht hB hs]
          have hZ_pow : Z ^ (n.1 - 1) = Z⁻¹ * Z ^ n.1 := by
            have h1 : Z ^ n.1 = Z * Z ^ (n.1 - 1) := by
              conv_lhs => rw [show n.1 = (n.1 - 1) + 1 by omega, pow_succ']
            rw [h1, inv_mul_cancel_left₀ hZ_pos.ne']
          have hfac_nn : 0 ≤ Z ^ (n.1 - 1) * ((4 : ℝ) ^ s * B ^ (-s * (n.1 : ℝ) / t 1)) := by
            positivity
          refine (mul_le_mul_of_nonneg_left hsum_dn' hfac_nn).trans_eq' (by ring) |>.trans_eq ?_
          calc
            Z ^ (n.1 - 1) * ((4 : ℝ) ^ s * B ^ (-s * (n.1 : ℝ) / t 1)) *
                (((L + 1 : ℕ) : ℝ) * (n.1 : ℝ) * max 1 ((2 : ℝ) ^ (-e)) *
                  (max 1 (α₀ ^ (1 - e))) ^ n.1)
              = (4 : ℝ) ^ s * ((L + 1 : ℕ) : ℝ) * max 1 ((2 : ℝ) ^ (-e)) * (n.1 : ℝ) *
                  (Z ^ (n.1 - 1) *
                    (B ^ (-s * (n.1 : ℝ) / t 1) * (max 1 (α₀ ^ (1 - e))) ^ n.1)) := by ring
            _ = C_tot * ((n.1 : ℝ) * q ^ n.1) := by
                rw [hB_pow, hZ_pow]; dsimp [C_tot, q]; rw [div_pow, div_pow, one_pow]; ring
  calc
    (∑' n : {n : ℕ // M + M₀ + 1 ≤ n},
      ∑' p : (Fin (n.1 - 1) → LurothDigit) × {k : ℕ // k ∈ Finset.Icc 2 ⌊α₀ ^ n.1⌋₊},
        Metric.ediam (coverSet (M + M₀) ⟨n, p⟩) ^ s)
      ≤ ∑' n : {n : ℕ // M + M₀ + 1 ≤ n}, ENNReal.ofReal (C_tot * ((n.1 : ℝ) * q ^ n.1)) :=
        tsum_le_tsum hn_bound
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (C_tot * ((n : ℝ) * q ^ n)) :=
        tsum_comp_le_tsum_of_injective (f := fun n : {n : ℕ // M + M₀ + 1 ≤ n} ↦ n.1)
          Subtype.val_injective (fun n : ℕ ↦ ENNReal.ofReal (C_tot * ((n : ℝ) * q ^ n)))
    _ = M_tot := by
        dsimp [M_tot]
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (hsum_nq.mul_left C_tot),
          tsum_mul_left]

/-- **Theorem 5.1 (`\label{LEM:TEO:Aux}`, upper bound)**: for $\mathbf{t} \in \mathbb{R}_{>0}^2$
and $B > 1$, $\dim_{\mathrm{H}} \mathcal{E}_{\mathbf{t}}(B) \le s_0(B)$. -/
theorem dimH_pairExpLurothSet_le_pairDimRoot {t : Fin 2 → ℝ} (ht : ∀ i, 0 < t i)
    {B : ℝ} (hB : 1 < B) :
    dimH (pairExpLurothSet t B) ≤ ENNReal.ofReal (pairDimRoot t B) := by
  obtain ⟨hs₀_half, hs₀_lt1⟩ := half_lt_pairDimRoot_and_lt_one ht hB
  refine le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_
  rcases eq_or_ne y ⊤ with rfl | hy_top
  · exact le_top
  · have hs₀_pos : 0 < pairDimRoot t B := by linarith
    have hs_gt : pairDimRoot t B < y.toReal :=
      (ENNReal.ofReal_lt_iff_lt_toReal hs₀_pos.le hy_top).mp hy
    let s : ℝ := min ((pairDimRoot t B + 1) / 2) y.toReal
    have hs_root : pairDimRoot t B < s := lt_min (by linarith) hs_gt
    have hs_half : 1 / 2 < s := hs₀_half.trans hs_root
    have hs_lt1 : s < 1 := (min_le_left _ _).trans_lt (by linarith)
    have hP_lt1 : infinitePressure t B s < 1 := (pairDimRoot_lt_iff ht hB).mp hs_root
    let A : ℝ := balanceBase t B s
    obtain ⟨h1A, _⟩ := one_lt_balanceBase_and_lt_B ht hB ⟨hs_half, hs_lt1⟩
    have hA0 : 0 < A := zero_lt_one.trans h1A
    let E' : Set ℝ :=
      {x ∈ Set.Ioc 0 1 | {n : ℕ | 1 ≤ n ∧ (lurothDigit n x : ℝ) ^ (t 0) ≤ A ^ n ∧
        B ^ n / (lurothDigit n x : ℝ) ^ (t 0) ≤ (lurothDigit (n + 1) x : ℝ) ^ (t 1)}.Infinite}
    let E'' : Set ℝ := lurothLimsupSet (fun n ↦ (A ^ (1 / t 0)) ^ n)
    have hsplit : pairExpLurothSet t B ⊆ E' ∪ E'' := fun x hx ↦ by
      rw [mem_pairExpLurothSet_iff] at hx
      let S' := {n : ℕ | 1 ≤ n ∧ (lurothDigit n x : ℝ) ^ (t 0) ≤ A ^ n ∧
        B ^ n / (lurothDigit n x : ℝ) ^ (t 0) ≤ (lurothDigit (n + 1) x : ℝ) ^ (t 1)}
      let S'' := {n : ℕ | 1 ≤ n ∧ (A ^ (1 / t 0)) ^ n ≤ (lurothDigit n x : ℝ)}
      have hS_sub : {n : ℕ | 1 ≤ n ∧ B ^ n ≤ (lurothDigit n x : ℝ) ^ (t 0) *
          (lurothDigit (n + 1) x : ℝ) ^ (t 1)} ⊆ S' ∪ S'' := fun n hn ↦ by
        rcases le_or_gt ((A ^ (1 / t 0)) ^ n) (lurothDigit n x : ℝ) with hge | hlt
        · exact Or.inr ⟨hn.1, hge⟩
        · refine Or.inl ⟨hn.1, (Real.rpow_le_rpow (Nat.cast_nonneg _) hlt.le (ht 0).le).trans_eq
            (rpow_inv_pow_rpow hA0 (ht 0).ne' n), ?_⟩
          have hdn_pos : (0 : ℝ) < (lurothDigit n x : ℝ) := by
            have := two_le_lurothDigit hx.1 hn.1; positivity
          exact (div_le_iff₀ (Real.rpow_pos_of_pos hdn_pos _)).2 (by simpa [mul_comm] using hn.2)
      rcases Set.infinite_union.mp (hx.2.mono hS_sub) with hS' | hS''
      · exact Or.inl ⟨hx.1, hS'⟩
      · exact Or.inr (mem_lurothLimsupSet_iff.mpr ⟨hx.1, hS''⟩)
    have hE''_le : dimH E'' ≤ ENNReal.ofReal s := by
      have hB₀ : 1 < A ^ (1 / t 0) := Real.one_lt_rpow h1A (div_pos zero_lt_one (ht 0))
      have hP_eq : genInfinitePressure (A ^ (1 / t 0)) id s = infinitePressure t B s := by
        rw [infinitePressure_def, genInfinitePressure_def, genInfinitePressure_def]
        congr 1 with d
        rw [id_eq, ← Real.rpow_mul hA0.le, one_div_mul_eq_div,
          balanceBase_rpow_div ht hB ⟨hs_half, hs_lt1⟩]
      have hroot_lt : singlePressureRoot (A ^ (1 / t 0)) < s := by
        rw [singlePressureRoot_def,
          genInfPressureRoot_lt_iff hB₀ id_strictMono_Ioi id_cont_Ioi id_pos_Ioi, hP_eq]
        exact hP_lt1
      exact (dimH_lurothLimsupSet_pow_le_singlePressureRoot hB₀).trans
        (ENNReal.ofReal_le_ofReal hroot_lt.le)
    have hdim_le : dimH (pairExpLurothSet t B) ≤ ENNReal.ofReal s :=
      (dimH_mono hsplit).trans (by
        rw [dimH_union]
        exact sup_le (dimH_pairLowerBranch_le ht hB ⟨hs_half, hs_lt1⟩ hP_lt1) hE''_le)
    exact (hdim_le.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))).trans_eq
      (ENNReal.ofReal_toReal hy_top)

/-- **Section 5.3 (Upper bound of Theorem 1.3 / `\label{TEO:03}`)**: for $\mathbf{t} \in
\mathbb{R}_{>0}^2$, $B > 1$, and any $\Psi$ with $B(\Psi) = B$,
$\dim_{\mathrm{H}} \mathcal{E}_{\mathbf{t}}(\Psi) \le s_0(B)$. -/
theorem dimH_weightedLurothSet_pair_le {t : Fin 2 → ℝ} (ht : ∀ i, 0 < t i)
    {B : ℝ} (hB : 1 < B) {Ψ : ℕ → ℝ} (hΨ : lowerGrowthRate Ψ = ENNReal.ofReal B) :
    dimH (weightedLurothSet t Ψ) ≤ ENNReal.ofReal (pairDimRoot t B) := by
  have hle_near : ∀ B' ∈ Set.Ioo (1 : ℝ) B,
      dimH (weightedLurothSet t Ψ) ≤ ENNReal.ofReal (pairDimRoot t B') := fun B' hB' ↦ by
    have hlt : ENNReal.ofReal B' < lowerGrowthRate Ψ := by
      rw [hΨ]; exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hB)).mpr hB'.2
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (eventually_pow_lt_of_lt_lowerGrowthRate (zero_lt_one.trans hB'.1) hlt)
    have hsub : weightedLurothSet t Ψ ⊆ pairExpLurothSet t B' := fun x hx ↦ by
      rw [mem_weightedLurothSet_iff] at hx
      rw [pairExpLurothSet_def, mem_weightedLurothSet_iff]
      refine ⟨hx.1, (hx.2.sdiff (Set.finite_lt_nat N)).mono ?_⟩
      rintro n ⟨⟨hn1, hnΨ⟩, hnotlt⟩
      exact ⟨hn1, (hN n (Nat.not_lt.mp hnotlt)).le.trans hnΨ⟩
    exact (dimH_mono hsub).trans (dimH_pairExpLurothSet_le_pairDimRoot ht hB'.1)
  have htend : Tendsto (fun B' : ℝ ↦ ENNReal.ofReal (pairDimRoot t B'))
      (𝓝[<] B) (𝓝 (ENNReal.ofReal (pairDimRoot t B))) :=
    (ENNReal.continuous_ofReal.continuousAt.comp
      ((continuousOn_pairDimRoot ht).continuousAt (Ioi_mem_nhds hB))).continuousWithinAt.tendsto
  exact ge_of_tendsto htend (Filter.mem_of_superset (Ioo_mem_nhdsLT hB) hle_near)

/-! ### 3. Lemma 5.7: First-Case Lower Bound -/

private lemma singlePressureRoot_rpow_eq_pairDimRoot {t : Fin 2 → ℝ} (ht : ∀ i, 0 < t i)
    {B : ℝ} (hB : 1 < B)
    (hcase : pairDimRoot t B / t 1 - (2 * pairDimRoot t B - 1) / t 0 ≤ 0) :
    singlePressureRoot (B ^ (1 / t 1)) = pairDimRoot t B := by
  have hB1 : 1 < B ^ (1 / t 1) := Real.one_lt_rpow hB (div_pos zero_lt_one (ht 1))
  have hB1_pos : 0 < B ^ (1 / t 1) := zero_lt_one.trans hB1
  have hinf : genInfinitePressure (B ^ (1 / t 1)) id (pairDimRoot t B) = 1 := by
    rw [genInfinitePressure_def]
    refine (tsum_congr fun d ↦ ?_).trans (pairDimRoot_is_unique_single_solution ht hB hcase).1
    congr 1
    have hd2 : (0 : ℝ) < ((d + 2 : ℕ) : ℝ) := by positivity
    have hd1 : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
    rw [id_eq, Real.div_rpow zero_le_one (by positivity), Real.one_rpow,
      Real.mul_rpow (mul_pos hd2 hd1).le hB1_pos.le, Real.mul_rpow hd2.le hd1.le]
  rw [singlePressureRoot_def]
  exact (genInfPressureRoot_eq_of_eq_one hB1 id_strictMono_Ioi id_cont_Ioi id_pos_Ioi hinf).symm

/-- **Lemma 5.7 (`\label{LE:LEM:TEO:Aux:02}`, general $\Psi$)**: in the first lower-bound regime
$\frac{s_0(B)}{t_1} - \frac{2 s_0(B) - 1}{t_0} \le 0$, every $\Psi$ with $B(\Psi) = B > 1$
satisfies $s_0(B) \le \dim_{\mathrm{H}} \mathcal{E}_{\mathbf{t}}(\Psi)$. -/
theorem pairDimRoot_le_dimH_weightedLurothSet_of_case1 {t : Fin 2 → ℝ} (ht : ∀ i, 0 < t i)
    {B : ℝ} (hB : 1 < B) {Ψ : ℕ → ℝ} (hΨ : lowerGrowthRate Ψ = ENNReal.ofReal B)
    (hcase : pairDimRoot t B / t 1 - (2 * pairDimRoot t B - 1) / t 0 ≤ 0) :
    ENNReal.ofReal (pairDimRoot t B) ≤ dimH (weightedLurothSet t Ψ) := by
  have hB0 : 0 < B := zero_lt_one.trans hB
  have hle_gt : ∀ B' : ℝ, B < B' →
      ENNReal.ofReal (singlePressureRoot (B' ^ (1 / t 1))) ≤ dimH (weightedLurothSet t Ψ) := by
    intro B' hBB'
    have hB' : 1 < B' := hB.trans hBB'
    have hB'0 : 0 < B' := zero_lt_one.trans hB'
    have hB'1 : 1 < B' ^ (1 / t 1) := Real.one_lt_rpow hB' (div_pos zero_lt_one (ht 1))
    let S : Set ℕ := Nat.succ '' {n : ℕ | 1 ≤ n ∧ Ψ n ≤ B' ^ n}
    have hS_inf : S.Infinite := (infinite_le_pow_of_lowerGrowthRate_lt hB'0
      (by rw [hΨ]; exact (ENNReal.ofReal_lt_ofReal_iff hB'0).mpr hBB')).image
      Nat.succ_injective.injOn
    have hsub : expLurothStrictSetAlong (B' ^ (1 / t 1)) S ⊆ weightedLurothSet t Ψ := by
      intro x hx; rw [mem_expLurothStrictSetAlong_iff] at hx; rw [mem_weightedLurothSet_iff]
      refine ⟨hx.1, ?_⟩
      let U : Set ℕ := {m : ℕ | m ∈ S ∧ 1 ≤ m ∧ (B' ^ (1 / t 1)) ^ m < (lurothDigit m x : ℝ)}
      have hinj : Set.InjOn (fun m : ℕ ↦ m - 1) U := fun m₁ hm₁ m₂ hm₂ h ↦ by
        dsimp at h; have := hm₁.2.1; have := hm₂.2.1; omega
      refine (hx.2.image hinj).mono ?_
      rintro n ⟨m, ⟨⟨k, ⟨hk1, hkΨ⟩, rfl⟩, _, hm_lt⟩, rfl⟩
      simp only [Nat.succ_sub_one, Set.mem_ofPred_eq, Fin.prod_univ_two, Fin.val_zero, add_zero,
        Fin.val_one]
      refine ⟨hk1, ?_⟩
      have hdk_rpow : (1 : ℝ) ≤ (lurothDigit k x : ℝ) ^ (t 0) := Real.one_le_rpow
        (by have := two_le_lurothDigit hx.1 hk1; exact_mod_cast (by omega : 1 ≤ _)) (ht 0).le
      have hB'k_le : B' ^ k ≤ (lurothDigit (k + 1) x : ℝ) ^ (t 1) := by
        rw [← rpow_inv_pow_rpow hB'0 (ht 1).ne' k]
        exact Real.rpow_le_rpow (pow_nonneg (zero_lt_one.trans hB'1).le k)
          ((pow_le_pow_right₀ hB'1.le (Nat.le_succ k)).trans_lt hm_lt).le (ht 1).le
      exact (by linarith : Ψ k ≤ 1 * B' ^ k).trans
        (mul_le_mul hdk_rpow hB'k_le (pow_nonneg hB'0.le k) (by positivity))
    exact (singlePressureRoot_le_dimH_expLurothStrictSetAlong hB'1 hS_inf).trans (dimH_mono hsub)
  have hB1 : 1 < B ^ (1 / t 1) := Real.one_lt_rpow hB (div_pos zero_lt_one (ht 1))
  have hcont_pow : ContinuousAt (fun B' : ℝ ↦ B' ^ (1 / t 1)) B :=
    continuousAt_id.rpow continuousAt_const (Or.inl hB0.ne')
  have hcont_dim : ContinuousAt expLurothDim (B ^ (1 / t 1)) :=
    continuousOn_expLurothDim.continuousAt (Ioi_mem_nhds hB1)
  have htend_exp : Tendsto (fun B' : ℝ ↦ ENNReal.ofReal (expLurothDim (B' ^ (1 / t 1))))
      (𝓝[>] B) (𝓝 (ENNReal.ofReal (expLurothDim (B ^ (1 / t 1))))) :=
    (ENNReal.continuous_ofReal.continuousAt.comp
      (ContinuousAt.comp (g := expLurothDim) (f := fun B' : ℝ ↦ B' ^ (1 / t 1))
        hcont_dim hcont_pow)).continuousWithinAt.tendsto
  have htend : Tendsto (fun B' : ℝ ↦ ENNReal.ofReal (singlePressureRoot (B' ^ (1 / t 1))))
      (𝓝[>] B) (𝓝 (ENNReal.ofReal (singlePressureRoot (B ^ (1 / t 1))))) := by
    rw [← expLurothDim_eq_singlePressureRoot hB1]
    refine htend_exp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with B' hB'
    rw [expLurothDim_eq_singlePressureRoot
      (Real.one_lt_rpow (hB.trans hB') (div_pos zero_lt_one (ht 1)))]
  rw [← singlePressureRoot_rpow_eq_pairDimRoot ht hB hcase]
  exact le_of_tendsto htend (Filter.mem_of_superset self_mem_nhdsWithin fun B' hB' ↦ hle_gt B' hB')

/-- **Lemma 5.7**: in the first lower-bound regime
$\frac{s_0(B)}{t_1} - \frac{2 s_0(B) - 1}{t_0} \le 0$, one has
$s_0(B) \le \dim_{\mathrm{H}} \mathcal{E}_{\mathbf{t}}(B)$. -/
theorem pairDimRoot_le_dimH_pairExpLurothSet_of_case1 {t : Fin 2 → ℝ} (ht : ∀ i, 0 < t i)
    {B : ℝ} (hB : 1 < B)
    (hcase : pairDimRoot t B / t 1 - (2 * pairDimRoot t B - 1) / t 0 ≤ 0) :
    ENNReal.ofReal (pairDimRoot t B) ≤ dimH (pairExpLurothSet t B) :=
  pairDimRoot_le_dimH_weightedLurothSet_of_case1 ht hB
    (lowerGrowthRate_pow (zero_lt_one.trans hB)) hcase

/-! ### 4. Section 6 (Conjecture 6.1): Literal Recurrence Disproof and Repaired BHKW Recurrence -/

/-- Literal higher-weight exponent recurrence printed in Section 6 (lines 2109–2114) of
`arXiv:2306.06886v1`, omitting $t_j$ before $(2 s - 1) / \max\{t_0, \dots, t_{j - 1}\}$. -/
noncomputable def literalHigherWeightExp : {m : ℕ} → (Fin (m + 1) → ℝ) → ℝ → ℝ
  | 0, t, s => s / t 0
  | _ + 1, t, s =>
    let prev := literalHigherWeightExp (Fin.init t) s
    let M := maxWeight (Fin.init t)
    (s * prev) / (t (Fin.last _) * prev + max 0 (s - (2 * s - 1) / M))

@[simp, grind =] theorem literalHigherWeightExp_one (t : Fin 1 → ℝ) (s : ℝ) :
    literalHigherWeightExp t s = s / t 0 := by rfl

theorem literalHigherWeightExp_succ {m : ℕ} (t : Fin (m + 2) → ℝ) (s : ℝ) :
    literalHigherWeightExp t s =
      let prev := literalHigherWeightExp (Fin.init t) s
      let M := maxWeight (Fin.init t)
      (s * prev) / (t (Fin.last (m + 1)) * prev + max 0 (s - (2 * s - 1) / M)) := by rfl

/-- Literal statement of Conjecture 6.1 (Section 6, lines 2109–2121 of `arXiv:2306.06886v1`)
using the printed recurrence `literalHigherWeightExp`. -/
def LiteralHigherWeightConjecture : Prop :=
  ∀ (m : ℕ), 2 ≤ m → ∀ (t : Fin (m + 1) → ℝ), (∀ i, 0 < t i) →
    ∀ (B : ℝ), 1 < B → ∀ (Ψ : ℕ → ℝ), lowerGrowthRate Ψ = ENNReal.ofReal B →
      (∃! s : ℝ, 0 < s ∧ genInfinitePressure B (literalHigherWeightExp t) s = 1) ∧
        ∀ s : ℝ, 0 < s → genInfinitePressure B (literalHigherWeightExp t) s = 1 →
          dimH (weightedLurothSet t Ψ) = ENNReal.ofReal s

theorem LiteralHigherWeightConjecture_def :
    LiteralHigherWeightConjecture ↔
      ∀ (m : ℕ), 2 ≤ m → ∀ (t : Fin (m + 1) → ℝ), (∀ i, 0 < t i) →
        ∀ (B : ℝ), 1 < B → ∀ (Ψ : ℕ → ℝ), lowerGrowthRate Ψ = ENNReal.ofReal B →
          (∃! s : ℝ, 0 < s ∧ genInfinitePressure B (literalHigherWeightExp t) s = 1) ∧
            ∀ s : ℝ, 0 < s → genInfinitePressure B (literalHigherWeightExp t) s = 1 →
              dimH (weightedLurothSet t Ψ) = ENNReal.ofReal s := by rfl

private lemma maxWeight_const {m : ℕ} [NeZero m] (c : ℝ) :
    maxWeight (fun _ : Fin m ↦ c) = c := by
  refine le_antisymm ?_ (le_maxWeight (fun _ : Fin m ↦ c) 0)
  obtain ⟨_, hi⟩ := exists_eq_maxWeight (fun _ : Fin m ↦ c); exact hi.symm.le

private lemma maxWeight_mul_left {m : ℕ} [NeZero m] (t : Fin m → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    maxWeight (fun i ↦ c * t i) = c * maxWeight t := by
  refine le_antisymm ?_ ?_
  · obtain ⟨i, hi⟩ := exists_eq_maxWeight (fun i ↦ c * t i)
    rw [← hi]; exact mul_le_mul_of_nonneg_left (le_maxWeight t i) hc
  · obtain ⟨i, hi⟩ := exists_eq_maxWeight t; rw [← hi]; exact le_maxWeight (fun j ↦ c * t j) i

private lemma literalHigherWeightExp_const_one_fin3 {s : ℝ} (hs1 : s ≤ 1) :
    literalHigherWeightExp (fun _ : Fin 3 ↦ (1 : ℝ)) s = s ^ 3 / (s ^ 2 + 1 - s) := by
  have h2 : literalHigherWeightExp (fun _ : Fin 2 ↦ (1 : ℝ)) s = s ^ 2 := by
    rw [literalHigherWeightExp_succ]; dsimp only
    rw [show Fin.init (fun _ : Fin 2 ↦ (1 : ℝ)) = fun _ ↦ 1 from rfl, literalHigherWeightExp_one,
      maxWeight_const, div_one, div_one, one_mul, show s - (2 * s - 1) = 1 - s by ring,
      max_eq_right (by linarith)]
    ring_nf
  rw [literalHigherWeightExp_succ]; dsimp only
  rw [show Fin.init (fun _ : Fin 3 ↦ (1 : ℝ)) = fun _ ↦ 1 from rfl, h2, maxWeight_const, div_one,
    one_mul, show s - (2 * s - 1) = 1 - s by ring, max_eq_right (by linarith)]
  ring_nf

private lemma literalHigherWeightExp_const_two_fin3 {s : ℝ} (hs0 : 0 < s) :
    literalHigherWeightExp (fun _ : Fin 3 ↦ (2 : ℝ)) s =
      2 * s ^ 3 / (4 * s ^ 2 + 2 * s + 1) := by
  have hden1 : 2 * s + 1 ≠ 0 := by linarith
  have hden2 : 4 * s ^ 2 + 2 * s + 1 ≠ 0 := by nlinarith
  have h2 : literalHigherWeightExp (fun _ : Fin 2 ↦ (2 : ℝ)) s = s ^ 2 / (2 * s + 1) := by
    rw [literalHigherWeightExp_succ]; dsimp only
    rw [show Fin.init (fun _ : Fin 2 ↦ (2 : ℝ)) = fun _ ↦ 2 from rfl, literalHigherWeightExp_one,
      maxWeight_const, show s - (2 * s - 1) / 2 = 1 / 2 by ring, max_eq_right (by norm_num)]
    field_simp
  rw [literalHigherWeightExp_succ]; dsimp only
  rw [show Fin.init (fun _ : Fin 3 ↦ (2 : ℝ)) = fun _ ↦ 2 from rfl, h2, maxWeight_const,
    show s - (2 * s - 1) / 2 = 1 / 2 by ring, max_eq_right (by norm_num)]
  field_simp; ring

/-- **Refutation of literal Conjecture 6.1**: the printed recurrence `literalHigherWeightExp`
violates scaling invariance at $m = 3$ on $\mathbf{t}_1 = (1, 1, 1), \Psi_1(n) = 2^n$ versus
$\mathbf{t}_2 = (2, 2, 2), \Psi_2(n) = 4^n$, forcing $s = 1 / 2$ against $1 / 2 < s$. -/
theorem not_literalHigherWeightConjecture : ¬ LiteralHigherWeightConjecture := by
  intro hconj
  let t₁ : Fin 3 → ℝ := fun _ ↦ 1; let t₂ : Fin 3 → ℝ := fun _ ↦ 2
  let Ψ₁ : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ n; let Ψ₂ : ℕ → ℝ := fun n ↦ (4 : ℝ) ^ n
  obtain ⟨⟨s₁, ⟨hs₁_pos, hs₁_eq⟩, _⟩, hdim₁⟩ :=
    hconj 2 le_rfl t₁ (fun _ ↦ zero_lt_one) 2 (by norm_num) Ψ₁ (lowerGrowthRate_pow two_pos)
  obtain ⟨⟨s₂, ⟨hs₂_pos, hs₂_eq⟩, _⟩, hdim₂⟩ :=
    hconj 2 le_rfl t₂ (fun _ ↦ two_pos) 4 (by norm_num) Ψ₂ (lowerGrowthRate_pow (by norm_num))
  have hset_eq : weightedLurothSet t₂ Ψ₂ = weightedLurothSet t₁ Ψ₁ := by
    have ht_eq : t₂ = fun i ↦ 2 * t₁ i := by ext; dsimp [t₁, t₂]; ring
    have hΨ_eq : Ψ₂ = fun n ↦ (Ψ₁ n) ^ (2 : ℝ) := by
      ext n; dsimp [Ψ₁, Ψ₂]
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul, mul_comm,
        pow_mul]; norm_num
    rw [ht_eq, hΨ_eq]; exact weightedLurothSet_scale t₁ (fun n _ ↦ by positivity) two_pos
  have hs_eq : s₁ = s₂ := by
    have h1 := hdim₁ s₁ hs₁_pos hs₁_eq; have h2 := hdim₂ s₂ hs₂_pos hs₂_eq
    rw [hset_eq, h1] at h2; exact (ENNReal.ofReal_eq_ofReal_iff hs₁_pos.le hs₂_pos.le).mp h2
  subst hs_eq
  have hs_half : 1 / 2 < s₁ := by
    by_contra hle; push Not at hle
    exact ENNReal.top_ne_one (genInfinitePressure_eq_top_of_le_half two_pos _ hle ▸ hs₁_eq)
  have hs_le1 : s₁ ≤ 1 := ENNReal.ofReal_le_one.mp
    (by rw [← hdim₁ s₁ hs₁_pos hs₁_eq]; exact Dynamics.dimH_le_one _)
  let Z : ℝ := ∑' d : ℕ, 1 / (((d + 2 : ℕ) : ℝ) ^ s₁ * (((d + 1 : ℕ) : ℝ) ^ s₁))
  have hZ_sum : Summable (fun d : ℕ ↦ 1 / (((d + 2 : ℕ) : ℝ) ^ s₁ * (((d + 1 : ℕ) : ℝ) ^ s₁))) := by
    simpa [id_eq] using summable_genInfinitePressureTerm zero_lt_one id hs_half
  have hZ_pos : 0 < Z := hZ_sum.tsum_pos (fun _ ↦ by positivity) 0 (by positivity)
  have hpow_of_eq : ∀ {B : ℝ}, 0 < B → ∀ {f : ℝ → ℝ}, genInfinitePressure B f s₁ = 1 →
      B ^ (f s₁) = Z := fun {B} hB0 {f} hP ↦ by
    rw [genInfinitePressure_eq_ofReal_tsum hB0 f hs_half] at hP
    have htsum : (∑' d : ℕ,
        1 / (((d + 2 : ℕ) : ℝ) ^ s₁ * (((d + 1 : ℕ) : ℝ) ^ s₁) * B ^ (f s₁))) =
        Z / B ^ (f s₁) := by dsimp [Z]; rw [← tsum_div_const]; exact tsum_congr fun _ ↦ by ring
    rw [htsum, ← ENNReal.ofReal_one, ENNReal.ofReal_eq_ofReal_iff (by positivity) zero_le_one] at hP
    exact ((div_eq_one_iff_eq (Real.rpow_pos_of_pos hB0 _).ne').mp hP).symm
  have hexp_eq : literalHigherWeightExp t₁ s₁ = 2 * literalHigherWeightExp t₂ s₁ := by
    refine (Real.strictMono_rpow_of_base_gt_one (by norm_num : (1 : ℝ) < 2)).injective ?_
    rw [hpow_of_eq two_pos hs₁_eq, ← hpow_of_eq (by norm_num : (0 : ℝ) < 4) hs₂_eq,
      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
  rw [literalHigherWeightExp_const_one_fin3 hs_le1,
    literalHigherWeightExp_const_two_fin3 hs₁_pos,
    show 2 * (2 * s₁ ^ 3 / (4 * s₁ ^ 2 + 2 * s₁ + 1)) =
      4 * s₁ ^ 3 / (4 * s₁ ^ 2 + 2 * s₁ + 1) by ring,
    div_eq_div_iff (by nlinarith) (by nlinarith)] at hexp_eq
  linarith [mul_pos (pow_pos hs₁_pos 3) (by linarith : 0 < 6 * s₁ - 3)]

/-- Repaired scaling-homogeneous BHKW higher-weight exponent recurrence restoring the factor $t_j$
before $(2 s - 1) / \max\{t_0, \dots, t_{j - 1}\}$. -/
noncomputable def bhkwWeightExp : {m : ℕ} → (Fin (m + 1) → ℝ) → ℝ → ℝ
  | 0, t, s => s / t 0
  | _ + 1, t, s =>
    let prev := bhkwWeightExp (Fin.init t) s
    let M := maxWeight (Fin.init t)
    (s * prev) / (t (Fin.last _) * prev + max 0 (s - t (Fin.last _) * ((2 * s - 1) / M)))

@[simp, grind =] theorem bhkwWeightExp_one (t : Fin 1 → ℝ) (s : ℝ) :
    bhkwWeightExp t s = s / t 0 := by rfl

theorem bhkwWeightExp_succ {m : ℕ} (t : Fin (m + 2) → ℝ) (s : ℝ) :
    bhkwWeightExp t s =
      let prev := bhkwWeightExp (Fin.init t) s
      let M := maxWeight (Fin.init t)
      (s * prev) / (t (Fin.last (m + 1)) * prev +
        max 0 (s - t (Fin.last (m + 1)) * ((2 * s - 1) / M))) := by rfl

/-- For two weights $\mathbf{t} = (t_0, t_1) \in \mathbb{R}_{>0}^2$ and $s > 0$, `bhkwWeightExp`
coincides with `twoWeightExp (t 0) (t 1) s`. -/
theorem bhkwWeightExp_two {t : Fin 2 → ℝ} (ht : ∀ i, 0 < t i) {s : ℝ} (hs : 0 < s) :
    bhkwWeightExp t s = twoWeightExp (t 0) (t 1) s := by
  rw [bhkwWeightExp_succ]; dsimp only
  have hM : maxWeight (Fin.init t) = t 0 := by
    refine le_antisymm ?_ (le_maxWeight (Fin.init t) 0)
    obtain ⟨i, hi⟩ := exists_eq_maxWeight (Fin.init t); fin_cases i; exact hi.symm.le
  rw [show bhkwWeightExp (Fin.init t) s = s / t 0 from rfl, hM, show t (Fin.last 1) = t 1 from rfl]
  have ht0_ne : t 0 ≠ 0 := (ht 0).ne'; have ht1_ne : t 1 ≠ 0 := (ht 1).ne'
  have hs_ne : s ≠ 0 := hs.ne'
  rcases le_total (s / t 1 - (2 * s - 1) / t 0) 0 with hcase | hcase
  · have hsub : s - t 1 * ((2 * s - 1) / t 0) ≤ 0 := by
      linarith [mul_le_mul_of_nonneg_left hcase (ht 1).le,
        show t 1 * (s / t 1 - (2 * s - 1) / t 0) = s - t 1 * ((2 * s - 1) / t 0) by field_simp]
    rw [max_eq_left hsub, add_zero, twoWeightExp_eq_div_right_of_nonpos (ht 0) (ht 1) hs hcase]
    field_simp
  · have hsub : 0 ≤ s - t 1 * ((2 * s - 1) / t 0) := by
      linarith [mul_le_mul_of_nonneg_left hcase (ht 1).le,
        show t 1 * (s / t 1 - (2 * s - 1) / t 0) = s - t 1 * ((2 * s - 1) / t 0) by field_simp]
    have hden_ne : t 0 * s + (1 - s) * t 1 ≠ 0 :=
      (linear_denom_pos_of_sub_nonneg (ht 0) (ht 1) hs hcase).ne'
    rw [max_eq_right hsub, twoWeightExp_eq_sq_div_of_nonneg (ht 0) (ht 1) hs hcase]
    field_simp; ring

/-- Scaling homogeneity $f_{c \mathbf{t}}(s) = f_{\mathbf{t}}(s) / c$ of `bhkwWeightExp` for
every $c > 0$. -/
theorem bhkwWeightExp_scale {m : ℕ} (t : Fin (m + 1) → ℝ) {c : ℝ} (hc : 0 < c) (s : ℝ) :
    bhkwWeightExp (fun i ↦ c * t i) s = bhkwWeightExp t s / c := by
  induction m with
  | zero => rw [bhkwWeightExp_one, bhkwWeightExp_one, div_mul_eq_div_div_swap]
  | succ m ih =>
    rw [bhkwWeightExp_succ, bhkwWeightExp_succ]; dsimp only
    rw [show Fin.init (fun i : Fin (m + 2) ↦ c * t i) = fun i ↦ c * Fin.init t i from rfl,
      ih (Fin.init t), maxWeight_mul_left (Fin.init t) hc.le,
      show c * t (Fin.last (m + 1)) * (bhkwWeightExp (Fin.init t) s / c) =
        t (Fin.last (m + 1)) * bhkwWeightExp (Fin.init t) s by field_simp [hc.ne'],
      show c * t (Fin.last (m + 1)) * ((2 * s - 1) / (c * maxWeight (Fin.init t))) =
        t (Fin.last (m + 1)) * ((2 * s - 1) / maxWeight (Fin.init t)) by
          by_cases hM : maxWeight (Fin.init t) = 0
          · simp [hM]
          · field_simp [hc.ne', hM]]
    ring

/-- Repaired Conjecture 6.1 (Section 6, lines 2109–2121 of `arXiv:2306.06886v1`) formulated with
the scaling-homogeneous BHKW recurrence `bhkwWeightExp`: for every $m \ge 3$,
$\mathbf{t} \in \mathbb{R}_{>0}^m$, $B > 1$, and $\Psi$ with $B(\Psi) = B$,
$\dim_{\mathrm{H}} \mathcal{E}_{\mathbf{t}}(\Psi)$ equals the unique positive root $s$ of
$\sum_{d=2}^{\infty} \frac{1}{d^s (d - 1)^s B^{f_{\mathbf{t}}(s)}} = 1$. -/
def HigherWeightDimensionConjecture : Prop :=
  ∀ (m : ℕ), 2 ≤ m → ∀ (t : Fin (m + 1) → ℝ), (∀ i, 0 < t i) →
    ∀ (B : ℝ), 1 < B → ∀ (Ψ : ℕ → ℝ), lowerGrowthRate Ψ = ENNReal.ofReal B →
      (∃! s : ℝ, 0 < s ∧ genInfinitePressure B (bhkwWeightExp t) s = 1) ∧
        ∀ s : ℝ, 0 < s → genInfinitePressure B (bhkwWeightExp t) s = 1 →
          dimH (weightedLurothSet t Ψ) = ENNReal.ofReal s

theorem HigherWeightDimensionConjecture_def :
    HigherWeightDimensionConjecture ↔
      ∀ (m : ℕ), 2 ≤ m → ∀ (t : Fin (m + 1) → ℝ), (∀ i, 0 < t i) →
        ∀ (B : ℝ), 1 < B → ∀ (Ψ : ℕ → ℝ), lowerGrowthRate Ψ = ENNReal.ofReal B →
          (∃! s : ℝ, 0 < s ∧ genInfinitePressure B (bhkwWeightExp t) s = 1) ∧
            ∀ s : ℝ, 0 < s → genInfinitePressure B (bhkwWeightExp t) s = 1 →
              dimH (weightedLurothSet t Ψ) = ENNReal.ofReal s := by rfl

end Papers.arxiv_2306_06886
end
