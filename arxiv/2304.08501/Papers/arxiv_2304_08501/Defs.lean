module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shamil Asgarli, Michael Hartglass, Daniel
   Ostrov, Byron Walden, "A Fair Shake: How close can the sum of $n$-sided dice be to a uniform
   distribution?", arXiv:2304.08501 (v2), https://arxiv.org/abs/2304.08501v2. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import PaperLib.Probability.ProbabilityMassFunction.ProductDistribution
public import Mathlib.Algebra.Polynomial.BigOperators

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Notation, Sum Distributions, Generating Polynomials, and PMF Bridges for $n$-Sided Dice

This module formalizes the foundational notation and identities from Sections 1 and 2 of
Asgarli, Hartglass, Ostrov, and Walden (`arXiv:2304.08501v2`):

- Side-weight vectors $p : \mathrm{Fin}\,n \to \mathbb{R}$ (with index $i$ representing die face
  $i + 1 \in \{1, \dots, n\}$), symmetry `IsSymmetricDie`, two-dice sum weights
  `twoDiceSumProb`, and $m$-dice sum weights `multiDiceSumWeight`.
- Sum-of-squares distances `twoDiceUniformDist` and `multiDiceUniformDist` from the uniform
  distribution on $\{2, \dots, 2n\}$ and $\{m, \dots, mn\}$, together with the variance-style
  expansion $D = \sum_j c_j^2 - \frac{1}{m(n-1)+1}$.
- Bridges to canonical `PMF` convolution (`twoDiceSumPMF`, `multiDiceSumPMF`) via
  `ProbabilityTheory.IsProbDist.toPMF` and `ProbabilityTheory.prodPMF`, and to univariate
  generating polynomials (`diePoly`, `dieGenPoly`) in $\mathbb{R}[X]$.
- The fair six-sided dice benchmark (`fairDie`), verifying $c_3 = 2/36$ and the triangular
  distribution on $\{2, \dots, 12\}$.

## Main declarations

- `Papers.arxiv_2304_08501.IsSymmetricDie`
- `Papers.arxiv_2304_08501.twoDiceSumProb`, `Papers.arxiv_2304_08501.twoDiceUniformDist`
- `Papers.arxiv_2304_08501.multiDiceSumWeight`,
  `Papers.arxiv_2304_08501.multiDiceUniformDist`
- `Papers.arxiv_2304_08501.twoDiceSumPMF`, `Papers.arxiv_2304_08501.multiDiceSumPMF`
- `Papers.arxiv_2304_08501.diePoly`, `Papers.arxiv_2304_08501.dieGenPoly`
- `Papers.arxiv_2304_08501.fairDie`

## Source correspondence

- `main.tex`:
  - Section 1: `fairDie`, `twoDiceSumProb_fairDie`.
  - Section 2: `twoDiceSumProb`, `multiDiceSumWeight`,
    `twoDiceUniformDist`, `multiDiceUniformDist`, `sum_twoDiceSumProb`, `sum_multiDiceSumWeight`,
    `twoDiceSumProb_fairDie_six_three`.
  - Section 3 (display equation for $D$): `twoDiceUniformDist_eq_sum_sq_sub`.
  - Section 4 (generating polynomials for $m$ dice): `diePoly`, `dieGenPoly`,
    `coeff_prod_diePoly`, `coeff_prod_dieGenPoly`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_08501

open scoped BigOperators ENNReal Polynomial

section Symmetry

/-- A die weight vector $p : \mathrm{Fin}\,n \to \mathbb{R}$ is symmetric if $p_i = p_{n + 1 - i}$
for every side $i \in \{1, \dots, n\}$ (represented in zero-based indexing by `Fin.rev i`). -/
def IsSymmetricDie (n : ℕ) (p : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, p (Fin.rev i) = p i

/-- Unfolding formula for `IsSymmetricDie`. -/
lemma isSymmetricDie_def (n : ℕ) (p : Fin n → ℝ) :
    IsSymmetricDie n p = ∀ i : Fin n, p (Fin.rev i) = p i :=
  rfl

/-- Characterization of `IsSymmetricDie`. -/
@[simp, grind =]
lemma isSymmetricDie_iff (n : ℕ) {p : Fin n → ℝ} :
    IsSymmetricDie n p ↔ ∀ i : Fin n, p (Fin.rev i) = p i :=
  Iff.rfl

/-- Reversing the side index leaves a symmetric die weight unchanged. -/
lemma IsSymmetricDie.apply_rev {n : ℕ} {p : Fin n → ℝ} (hp : IsSymmetricDie n p) (i : Fin n) :
    p (Fin.rev i) = p i :=
  hp i

/-- Any constant weight vector is symmetric. -/
lemma isSymmetricDie_const (n : ℕ) (c : ℝ) : IsSymmetricDie n (fun _ ↦ c) :=
  fun _ ↦ rfl

end Symmetry

section TwoDice

/-- The probability (or weight) $c_j = \sum_{i_1 + i_2 = j} p_{i_1} q_{i_2}$ that two
$n$-sided dice with side weights $p, q : \mathrm{Fin}\,n \to \mathbb{R}$ sum to $j \in \mathbb{N}$,
where index $a : \mathrm{Fin}\,n$ represents side label $a + 1$. -/
def twoDiceSumProb (n : ℕ) (p q : Fin n → ℝ) (j : ℕ) : ℝ :=
  ∑ a : Fin n, ∑ b : Fin n, if a.val + b.val + 2 = j then p a * q b else 0

/-- Unfolding formula for `twoDiceSumProb`. -/
lemma twoDiceSumProb_def (n : ℕ) (p q : Fin n → ℝ) (j : ℕ) :
    twoDiceSumProb n p q j =
      ∑ a : Fin n, ∑ b : Fin n, if a.val + b.val + 2 = j then p a * q b else 0 :=
  rfl

/-- The two-dice sum weight vanishes for $j < 2$. -/
lemma twoDiceSumProb_eq_zero_of_lt (n : ℕ) (p q : Fin n → ℝ) {j : ℕ} (hj : j < 2) :
    twoDiceSumProb n p q j = 0 := by
  rw [twoDiceSumProb_def]
  refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)

/-- The two-dice sum weight vanishes for $j > 2n$. -/
lemma twoDiceSumProb_eq_zero_of_gt (n : ℕ) (p q : Fin n → ℝ) {j : ℕ} (hj : 2 * n < j) :
    twoDiceSumProb n p q j = 0 := by
  rw [twoDiceSumProb_def]
  refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)

/-- Swapping the two dice does not change the sum distribution $c_j$. -/
lemma twoDiceSumProb_comm (n : ℕ) (p q : Fin n → ℝ) (j : ℕ) :
    twoDiceSumProb n p q j = twoDiceSumProb n q p j := by
  rw [twoDiceSumProb_def, twoDiceSumProb_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  split_ifs with h1 h2 h2
  · exact mul_comm _ _
  · exact absurd (by omega) h2
  · exact absurd (by omega) h1
  · rfl

/-- Nonnegative side weights produce nonnegative sum probabilities. -/
lemma twoDiceSumProb_nonneg {n : ℕ} {p q : Fin n → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (j : ℕ) :
    0 ≤ twoDiceSumProb n p q j := by
  rw [twoDiceSumProb_def]
  refine Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ ?_
  split_ifs
  · exact mul_nonneg (hp a) (hq b)
  · exact le_rfl

/-- Single-sum representation of `twoDiceSumProb n p q j`. -/
lemma twoDiceSumProb_eq_sum_ite (n : ℕ) (p q : Fin n → ℝ) (j : ℕ) :
    twoDiceSumProb n p q j =
      ∑ a : Fin n,
        if h : a.val + 2 ≤ j ∧ j ≤ a.val + n + 1 then
          p a * q ⟨j - a.val - 2, by omega⟩
        else 0 := by
  rw [twoDiceSumProb_def]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨j - a.val - 2, by omega⟩]
    · exact ite_eq_left_iff.mpr fun hne ↦ absurd (by dsimp at hne; omega) hne
    · intro b _ hb
      refine ite_eq_right_iff.mpr fun heq ↦ absurd ?_ hb
      ext
      dsimp
      omega
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · refine Finset.sum_eq_zero fun b _ ↦ ?_
    exact ite_eq_right_iff.mpr fun heq ↦ absurd ⟨by omega, by omega⟩ h

/-- For $n \ge 1$, $c_2 = p_1 q_1$. -/
lemma twoDiceSumProb_two {n : ℕ} (hn : 1 ≤ n) (p q : Fin n → ℝ) :
    twoDiceSumProb n p q 2 = p ⟨0, hn⟩ * q ⟨0, hn⟩ := by
  rw [twoDiceSumProb_eq_sum_ite, Finset.sum_eq_single ⟨0, hn⟩]
  · simp [hn]
  · intro a _ ha
    refine dite_eq_right_iff.mpr fun h ↦ absurd ?_ ha
    ext
    dsimp
    omega
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- For $n \ge 1$, $c_{2n} = p_n q_n$. -/
lemma twoDiceSumProb_two_mul {n : ℕ} (hn : 1 ≤ n) (p q : Fin n → ℝ) :
    twoDiceSumProb n p q (2 * n) =
      p ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ * q ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by
  rw [twoDiceSumProb_eq_sum_ite, Finset.sum_eq_single ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩]
  · split_ifs with h
    · congr 1
      congr 1
      ext
      dsimp
      omega
    · dsimp at h
      exact absurd ⟨by omega, by omega⟩ h
  · intro a _ ha
    refine dite_eq_right_iff.mpr fun h ↦ absurd ?_ ha
    ext
    dsimp
    omega
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- For all $n$, $c_{n+1} = \sum_{i=1}^n p_i q_{n+1-i}$. -/
lemma twoDiceSumProb_succ (n : ℕ) (p q : Fin n → ℝ) :
    twoDiceSumProb n p q (n + 1) = ∑ i : Fin n, p i * q (Fin.rev i) := by
  rw [twoDiceSumProb_eq_sum_ite]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hi
  · congr 1
    congr 1
    ext
    simp [Fin.rev]
    omega
  · exact absurd ⟨by omega, by omega⟩ hi

/-- The sum of $c_j$ over $j \in \{2, \dots, 2n\}$ equals $(\sum_i p_i)(\sum_i q_i)$. -/
lemma sum_twoDiceSumProb (n : ℕ) (p q : Fin n → ℝ) :
    ∑ j ∈ Finset.Icc 2 (2 * n), twoDiceSumProb n p q j =
      (∑ i : Fin n, p i) * (∑ i : Fin n, q i) := by
  simp_rw [twoDiceSumProb_def]
  rw [Finset.sum_comm]
  have hswap :
      (∑ a : Fin n, ∑ j ∈ Finset.Icc 2 (2 * n), ∑ b : Fin n,
        if a.val + b.val + 2 = j then p a * q b else 0) =
      ∑ a : Fin n, ∑ b : Fin n, ∑ j ∈ Finset.Icc 2 (2 * n),
        if a.val + b.val + 2 = j then p a * q b else 0 :=
    Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
  rw [hswap, Fintype.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_ite_eq]
  have hmem : a.val + b.val + 2 ∈ Finset.Icc 2 (2 * n) := by
    rw [Finset.mem_Icc]
    omega
  exact ite_eq_left_iff.mpr fun hnot ↦ absurd hmem hnot

/-- When each die's weights sum to $1$, $\sum_{j=2}^{2n} c_j = 1$. -/
lemma sum_twoDiceSumProb_eq_one {n : ℕ} {p q : Fin n → ℝ}
    (hp : ∑ i : Fin n, p i = 1) (hq : ∑ i : Fin n, q i = 1) :
    ∑ j ∈ Finset.Icc 2 (2 * n), twoDiceSumProb n p q j = 1 := by
  rw [sum_twoDiceSumProb, hp, hq, mul_one]

/-- The sum-of-squares distance $D = \sum_{j=2}^{2n} \left(c_j - \frac{1}{2n-1}\right)^2$
between the two-dice sum distribution and the uniform distribution on $\{2, \dots, 2n\}$. -/
noncomputable def twoDiceUniformDist (n : ℕ) (p q : Fin n → ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 2 (2 * n), (twoDiceSumProb n p q j - 1 / (2 * (n : ℝ) - 1)) ^ 2

/-- Unfolding formula for `twoDiceUniformDist`. -/
lemma twoDiceUniformDist_def (n : ℕ) (p q : Fin n → ℝ) :
    twoDiceUniformDist n p q =
      ∑ j ∈ Finset.Icc 2 (2 * n), (twoDiceSumProb n p q j - 1 / (2 * (n : ℝ) - 1)) ^ 2 :=
  rfl

/-- `twoDiceUniformDist` is always nonnegative. -/
lemma twoDiceUniformDist_nonneg (n : ℕ) (p q : Fin n → ℝ) :
    0 ≤ twoDiceUniformDist n p q :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Swapping the two dice preserves `twoDiceUniformDist`. -/
lemma twoDiceUniformDist_comm (n : ℕ) (p q : Fin n → ℝ) :
    twoDiceUniformDist n p q = twoDiceUniformDist n q p := by
  rw [twoDiceUniformDist_def, twoDiceUniformDist_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [twoDiceSumProb_comm]

/-- For $n \ge 1$ and dice weights summing to $1$,
$D = \sum_{j=2}^{2n} c_j^2 - \frac{1}{2n-1}$. -/
lemma twoDiceUniformDist_eq_sum_sq_sub {n : ℕ} (hn : 1 ≤ n) {p q : Fin n → ℝ}
    (hp : ∑ i : Fin n, p i = 1) (hq : ∑ i : Fin n, q i = 1) :
    twoDiceUniformDist n p q =
      (∑ j ∈ Finset.Icc 2 (2 * n), (twoDiceSumProb n p q j) ^ 2) - 1 / (2 * (n : ℝ) - 1) := by
  have hn_pos : (0 : ℝ) < 2 * (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    linarith
  have hcard : ((Finset.Icc 2 (2 * n)).card : ℝ) = 2 * (n : ℝ) - 1 := by
    rw [Nat.card_Icc]
    have hle : 2 ≤ 2 * n + 1 := by omega
    rw [Nat.cast_sub hle]
    push_cast
    ring
  have hsum : ∑ j ∈ Finset.Icc 2 (2 * n), twoDiceSumProb n p q j = 1 :=
    sum_twoDiceSumProb_eq_one hp hq
  rw [twoDiceUniformDist_def]
  have hexp :
      ∑ j ∈ Finset.Icc 2 (2 * n), (twoDiceSumProb n p q j - 1 / (2 * (n : ℝ) - 1)) ^ 2 =
        (∑ j ∈ Finset.Icc 2 (2 * n), (twoDiceSumProb n p q j) ^ 2) -
          2 * (1 / (2 * (n : ℝ) - 1)) * (∑ j ∈ Finset.Icc 2 (2 * n), twoDiceSumProb n p q j) +
          ((Finset.Icc 2 (2 * n)).card : ℝ) * (1 / (2 * (n : ℝ) - 1)) ^ 2 := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hexp, hsum, hcard]
  field_simp [hn_pos.ne']
  ring

/-- `twoDiceUniformDist` vanishes if and only if every sum $j \in \{2, \dots, 2n\}$ has weight
$\frac{1}{2n-1}$. -/
lemma twoDiceUniformDist_eq_zero_iff (n : ℕ) (p q : Fin n → ℝ) :
    twoDiceUniformDist n p q = 0 ↔
      ∀ j ∈ Finset.Icc 2 (2 * n), twoDiceSumProb n p q j = 1 / (2 * (n : ℝ) - 1) := by
  rw [twoDiceUniformDist_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  refine ⟨fun h j hj ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (h j hj)), fun h j hj ↦ ?_⟩
  rw [h j hj, sub_self, sq, zero_mul]

end TwoDice

section MultiDice

/-- The probability (or weight) $c_j = \sum_{i_1 + \dots + i_m = j} w_{1, i_1} \cdots w_{m, i_m}$
that $m$ $n$-sided dice with side weights $w : \mathrm{Fin}\,m \to \mathrm{Fin}\,n \to \mathbb{R}$
sum to $j \in \mathbb{N}$. -/
def multiDiceSumWeight (m n : ℕ) (w : Fin m → Fin n → ℝ) (j : ℕ) : ℝ :=
  ∑ x : Fin m → Fin n,
    if (∑ k : Fin m, ((x k).val + 1)) = j then ∏ k : Fin m, w k (x k) else 0

/-- Unfolding formula for `multiDiceSumWeight`. -/
lemma multiDiceSumWeight_def (m n : ℕ) (w : Fin m → Fin n → ℝ) (j : ℕ) :
    multiDiceSumWeight m n w j =
      ∑ x : Fin m → Fin n,
        if (∑ k : Fin m, ((x k).val + 1)) = j then ∏ k : Fin m, w k (x k) else 0 :=
  rfl

/-- The $m$-dice sum weight vanishes for $j < m$. -/
lemma multiDiceSumWeight_eq_zero_of_lt (m n : ℕ) (w : Fin m → Fin n → ℝ) {j : ℕ} (hj : j < m) :
    multiDiceSumWeight m n w j = 0 := by
  rw [multiDiceSumWeight_def]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  have hge : m ≤ ∑ k : Fin m, ((x k).val + 1) := by
    calc
      m = ∑ _k : Fin m, 1 := by simp
      _ ≤ ∑ k : Fin m, ((x k).val + 1) := Finset.sum_le_sum fun k _ ↦ Nat.le_add_left 1 _
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)

/-- The $m$-dice sum weight vanishes for $j > mn$. -/
lemma multiDiceSumWeight_eq_zero_of_gt (m n : ℕ) (w : Fin m → Fin n → ℝ) {j : ℕ}
    (hj : m * n < j) :
    multiDiceSumWeight m n w j = 0 := by
  rw [multiDiceSumWeight_def]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  have hle : ∑ k : Fin m, ((x k).val + 1) ≤ m * n := by
    calc
      ∑ k : Fin m, ((x k).val + 1) ≤ ∑ _k : Fin m, n :=
        Finset.sum_le_sum fun k _ ↦ Nat.succ_le_of_lt (x k).isLt
      _ = m * n := by simp
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)

/-- Nonnegative side weights produce nonnegative $m$-dice sum weights. -/
lemma multiDiceSumWeight_nonneg {m n : ℕ} {w : Fin m → Fin n → ℝ}
    (hw : ∀ k i, 0 ≤ w k i) (j : ℕ) :
    0 ≤ multiDiceSumWeight m n w j := by
  rw [multiDiceSumWeight_def]
  refine Finset.sum_nonneg fun x _ ↦ ?_
  split_ifs
  · exact Finset.prod_nonneg fun k _ ↦ hw k (x k)
  · exact le_rfl

/-- For $m = 2$, `multiDiceSumWeight 2 n ![p, q]` agrees with `twoDiceSumProb n p q`. -/
lemma multiDiceSumWeight_two (n : ℕ) (p q : Fin n → ℝ) (j : ℕ) :
    multiDiceSumWeight 2 n ![p, q] j = twoDiceSumProb n p q j := by
  rw [multiDiceSumWeight_def, twoDiceSumProb_def]
  let e : (Fin n × Fin n) ≃ (Fin 2 → Fin n) :=
    { toFun := fun ab ↦ ![ab.1, ab.2]
      invFun := fun x ↦ (x 0, x 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun x ↦ by
        ext k
        fin_cases k <;> rfl }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [e, Equiv.coe_fn_mk, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.prod_univ_two]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (by omega) h2
  · exact absurd (by omega) h1
  · rfl

/-- The sum of $c_j$ over $j \in \{m, \dots, mn\}$ equals
$\prod_{k=1}^m \sum_{i=1}^n w_{k, i}$. -/
lemma sum_multiDiceSumWeight (m n : ℕ) (w : Fin m → Fin n → ℝ) :
    ∑ j ∈ Finset.Icc m (m * n), multiDiceSumWeight m n w j =
      ∏ k : Fin m, ∑ i : Fin n, w k i := by
  simp_rw [multiDiceSumWeight_def]
  rw [Finset.sum_comm]
  have hprod :
      ∏ k : Fin m, ∑ i : Fin n, w k i =
        ∑ x : Fin m → Fin n, ∏ k : Fin m, w k (x k) :=
    Fintype.prod_sum w
  rw [hprod]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_ite_eq]
  have hge : m ≤ ∑ k : Fin m, ((x k).val + 1) := by
    calc
      m = ∑ _k : Fin m, 1 := by simp
      _ ≤ ∑ k : Fin m, ((x k).val + 1) := Finset.sum_le_sum fun k _ ↦ Nat.le_add_left 1 _
  have hle : ∑ k : Fin m, ((x k).val + 1) ≤ m * n := by
    calc
      ∑ k : Fin m, ((x k).val + 1) ≤ ∑ _k : Fin m, n :=
        Finset.sum_le_sum fun k _ ↦ Nat.succ_le_of_lt (x k).isLt
      _ = m * n := by simp
  have hmem : (∑ k : Fin m, ((x k).val + 1)) ∈ Finset.Icc m (m * n) :=
    Finset.mem_Icc.mpr ⟨hge, hle⟩
  exact ite_eq_left_iff.mpr fun hnot ↦ absurd hmem hnot

/-- When each of the $m$ dice has weights summing to $1$, $\sum_{j=m}^{mn} c_j = 1$. -/
lemma sum_multiDiceSumWeight_eq_one {m n : ℕ}
    {w : Fin m → Fin n → ℝ} (hw : ∀ k : Fin m, ∑ i : Fin n, w k i = 1) :
    ∑ j ∈ Finset.Icc m (m * n), multiDiceSumWeight m n w j = 1 := by
  rw [sum_multiDiceSumWeight]
  exact Finset.prod_eq_one fun k _ ↦ hw k

/-- The sum-of-squares distance $D = \sum_{j=m}^{mn} \left(c_j - \frac{1}{m(n-1)+1}\right)^2$
between the $m$-dice sum distribution and the uniform distribution on $\{m, \dots, mn\}$. -/
noncomputable def multiDiceUniformDist (m n : ℕ) (w : Fin m → Fin n → ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc m (m * n),
    (multiDiceSumWeight m n w j - 1 / ((m * (n - 1) + 1 : ℕ) : ℝ)) ^ 2

/-- Unfolding formula for `multiDiceUniformDist`. -/
lemma multiDiceUniformDist_def (m n : ℕ) (w : Fin m → Fin n → ℝ) :
    multiDiceUniformDist m n w =
      ∑ j ∈ Finset.Icc m (m * n),
        (multiDiceSumWeight m n w j - 1 / ((m * (n - 1) + 1 : ℕ) : ℝ)) ^ 2 :=
  rfl

/-- `multiDiceUniformDist` is always nonnegative. -/
lemma multiDiceUniformDist_nonneg (m n : ℕ) (w : Fin m → Fin n → ℝ) :
    0 ≤ multiDiceUniformDist m n w :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- For $m = 2$ and $n \ge 1$, `multiDiceUniformDist 2 n ![p, q]` agrees with
`twoDiceUniformDist n p q`. -/
lemma multiDiceUniformDist_two {n : ℕ} (hn : 1 ≤ n) (p q : Fin n → ℝ) :
    multiDiceUniformDist 2 n ![p, q] = twoDiceUniformDist n p q := by
  rw [multiDiceUniformDist_def, twoDiceUniformDist_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [multiDiceSumWeight_two]
  have hcast : ((2 * (n - 1) + 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
    have hsub : 2 * (n - 1) + 1 = 2 * n - 1 := by omega
    rw [hsub, Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hcast]

/-- For $n \ge 1$ and dice weights summing to $1$,
$D = \sum_{j=m}^{mn} c_j^2 - \frac{1}{m(n-1)+1}$. -/
lemma multiDiceUniformDist_eq_sum_sq_sub {m n : ℕ} (hn : 1 ≤ n)
    {w : Fin m → Fin n → ℝ} (hw : ∀ k : Fin m, ∑ i : Fin n, w k i = 1) :
    multiDiceUniformDist m n w =
      (∑ j ∈ Finset.Icc m (m * n), (multiDiceSumWeight m n w j) ^ 2) -
        1 / ((m * (n - 1) + 1 : ℕ) : ℝ) := by
  have hN_pos : (0 : ℝ) < ((m * (n - 1) + 1 : ℕ) : ℝ) := by positivity
  have hcard : ((Finset.Icc m (m * n)).card : ℝ) = ((m * (n - 1) + 1 : ℕ) : ℝ) := by
    rw [Nat.card_Icc]
    have heq : m * n + 1 - m = m * (n - 1) + 1 := by
      have : m * (n - 1) + m = m * n := by
        calc
          m * (n - 1) + m = m * (n - 1 + 1) := by ring
          _ = m * n := by rw [Nat.sub_add_cancel hn]
      omega
    rw [heq]
  have hsum : ∑ j ∈ Finset.Icc m (m * n), multiDiceSumWeight m n w j = 1 :=
    sum_multiDiceSumWeight_eq_one hw
  rw [multiDiceUniformDist_def]
  have hexp :
      ∑ j ∈ Finset.Icc m (m * n),
        (multiDiceSumWeight m n w j - 1 / ((m * (n - 1) + 1 : ℕ) : ℝ)) ^ 2 =
        (∑ j ∈ Finset.Icc m (m * n), (multiDiceSumWeight m n w j) ^ 2) -
          2 * (1 / ((m * (n - 1) + 1 : ℕ) : ℝ)) *
            (∑ j ∈ Finset.Icc m (m * n), multiDiceSumWeight m n w j) +
          ((Finset.Icc m (m * n)).card : ℝ) * (1 / ((m * (n - 1) + 1 : ℕ) : ℝ)) ^ 2 := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hexp, hsum, hcard]
  field_simp [hN_pos.ne']
  ring

/-- `multiDiceUniformDist` vanishes if and only if every sum $j \in \{m, \dots, mn\}$ has weight
$\frac{1}{m(n-1)+1}$. -/
lemma multiDiceUniformDist_eq_zero_iff (m n : ℕ) (w : Fin m → Fin n → ℝ) :
    multiDiceUniformDist m n w = 0 ↔
      ∀ j ∈ Finset.Icc m (m * n),
        multiDiceSumWeight m n w j = 1 / ((m * (n - 1) + 1 : ℕ) : ℝ) := by
  rw [multiDiceUniformDist_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  refine ⟨fun h j hj ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (h j hj)), fun h j hj ↦ ?_⟩
  rw [h j hj, sub_self, sq, zero_mul]

end MultiDice

section Bridges

/-- The probability mass function on $\mathbb{N}$ of the sum of two independent $n$-sided dice
with probability distributions `hp` and `hq`. -/
noncomputable def twoDiceSumPMF {n : ℕ} {p q : Fin n → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hq : ProbabilityTheory.IsProbDist q) : PMF ℕ :=
  hp.toPMF.bind fun a ↦ hq.toPMF.map fun b ↦ a.val + b.val + 2

/-- Unfolding formula for `twoDiceSumPMF`. -/
lemma twoDiceSumPMF_def {n : ℕ} {p q : Fin n → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hq : ProbabilityTheory.IsProbDist q) :
    twoDiceSumPMF hp hq = hp.toPMF.bind fun a ↦ hq.toPMF.map fun b ↦ a.val + b.val + 2 :=
  rfl

/-- Evaluating `twoDiceSumPMF` via `.toReal` recovers `twoDiceSumProb`. -/
lemma toReal_twoDiceSumPMF_apply {n : ℕ} {p q : Fin n → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hq : ProbabilityTheory.IsProbDist q) (j : ℕ) :
    (twoDiceSumPMF hp hq j).toReal = twoDiceSumProb n p q j := by
  rw [twoDiceSumPMF_def, PMF.bind_apply, tsum_fintype]
  rw [ENNReal.toReal_sum (fun a _ ↦ ENNReal.mul_ne_top (hp.toPMF.apply_ne_top a)
    ((hq.toPMF.map _).apply_ne_top j)), twoDiceSumProb_def]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [ENNReal.toReal_mul, hp.toReal_toPMF_apply a, PMF.map_apply, tsum_fintype]
  rw [ENNReal.toReal_sum (fun b _ ↦ by
    split_ifs
    · exact hq.toPMF.apply_ne_top b
    · exact ENNReal.zero_ne_top), Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  split_ifs with h1 h2 h2
  · rw [hq.toReal_toPMF_apply b]
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · simp

/-- The probability mass function on $\mathbb{N}$ of the sum of $m$ independent $n$-sided dice
with probability distributions `hw`. -/
noncomputable def multiDiceSumPMF {m n : ℕ} {w : Fin m → Fin n → ℝ}
    (hw : ∀ k : Fin m, ProbabilityTheory.IsProbDist (w k)) : PMF ℕ :=
  (ProbabilityTheory.prodPMF fun k ↦ (hw k).toPMF).map fun x ↦ ∑ k : Fin m, ((x k).val + 1)

/-- Unfolding formula for `multiDiceSumPMF`. -/
lemma multiDiceSumPMF_def {m n : ℕ} {w : Fin m → Fin n → ℝ}
    (hw : ∀ k : Fin m, ProbabilityTheory.IsProbDist (w k)) :
    multiDiceSumPMF hw =
      (ProbabilityTheory.prodPMF fun k ↦ (hw k).toPMF).map fun x ↦ ∑ k : Fin m, ((x k).val + 1) :=
  rfl

/-- Evaluating `multiDiceSumPMF` via `.toReal` recovers `multiDiceSumWeight`. -/
lemma toReal_multiDiceSumPMF_apply {m n : ℕ} {w : Fin m → Fin n → ℝ}
    (hw : ∀ k : Fin m, ProbabilityTheory.IsProbDist (w k)) (j : ℕ) :
    (multiDiceSumPMF hw j).toReal = multiDiceSumWeight m n w j := by
  rw [multiDiceSumPMF_def, PMF.map_apply, tsum_fintype]
  rw [ENNReal.toReal_sum (fun x _ ↦ by
    split_ifs
    · exact (ProbabilityTheory.prodPMF _).apply_ne_top x
    · exact ENNReal.zero_ne_top), multiDiceSumWeight_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  split_ifs with h1 h2 h2
  · rw [ProbabilityTheory.toReal_prodPMF_apply]
    refine Finset.prod_congr rfl fun k _ ↦ (hw k).toReal_toPMF_apply (x k)
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · simp

/-- The shifted die generating polynomial $P_p(X) = \sum_{i=0}^{n-1} p_{i+1} X^i \in \mathbb{R}[X]$
associated to side weights $p : \mathrm{Fin}\,n \to \mathbb{R}$. -/
noncomputable def diePoly (n : ℕ) (p : Fin n → ℝ) : ℝ[X] :=
  ∑ i : Fin n, Polynomial.C (p i) * Polynomial.X ^ i.val

/-- Unfolding formula for `diePoly`. -/
lemma diePoly_def (n : ℕ) (p : Fin n → ℝ) :
    diePoly n p = ∑ i : Fin n, Polynomial.C (p i) * Polynomial.X ^ i.val :=
  rfl

/-- The full die generating polynomial $X \cdot P_p(X) = \sum_{i=1}^n p_i X^i \in \mathbb{R}[X]$. -/
noncomputable def dieGenPoly (n : ℕ) (p : Fin n → ℝ) : ℝ[X] :=
  Polynomial.X * diePoly n p

/-- Unfolding formula for `dieGenPoly`. -/
lemma dieGenPoly_def (n : ℕ) (p : Fin n → ℝ) :
    dieGenPoly n p = Polynomial.X * diePoly n p :=
  rfl

/-- Coefficient formula for `diePoly`. -/
@[simp, grind =]
lemma coeff_diePoly (n : ℕ) (p : Fin n → ℝ) (s : ℕ) :
    (diePoly n p).coeff s = if hs : s < n then p ⟨s, hs⟩ else 0 := by
  rw [diePoly_def, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs with hs
  · rw [Finset.sum_eq_single ⟨s, hs⟩]
    · simp
    · intro i _ hi
      have hne : s ≠ i.val := fun h ↦ hi (Fin.ext h.symm)
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne : s ≠ i.val := by omega
    simp [hne]

/-- Degree bound `(diePoly n p).natDegree ≤ n - 1`. -/
lemma natDegree_diePoly_le (n : ℕ) (p : Fin n → ℝ) :
    (diePoly n p).natDegree ≤ n - 1 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro s hs
  rw [coeff_diePoly]
  exact dite_eq_right_iff.mpr (fun hlt ↦ by omega)

/-- Evaluating `diePoly n p` at $1$ gives $\sum_{i : \mathrm{Fin}\,n} p_i$. -/
@[simp, grind =]
lemma eval_one_diePoly (n : ℕ) (p : Fin n → ℝ) :
    (diePoly n p).eval 1 = ∑ i : Fin n, p i := by
  rw [diePoly_def, ← Polynomial.coe_evalRingHom, map_sum]
  simp

/-- The $s$-th coefficient of $\prod_{k=1}^m P_{w_k}(X)$ equals
`multiDiceSumWeight m n w (m + s)`. -/
lemma coeff_prod_diePoly (m n : ℕ) (w : Fin m → Fin n → ℝ) (s : ℕ) :
    (∏ k : Fin m, diePoly n (w k)).coeff s = multiDiceSumWeight m n w (m + s) := by
  have hprod :
      ∏ k : Fin m, diePoly n (w k) =
        ∑ x : Fin m → Fin n,
          Polynomial.C (∏ k : Fin m, w k (x k)) *
            Polynomial.X ^ (∑ k : Fin m, (x k).val) := by
    simp_rw [diePoly_def]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.prod_mul_distrib, map_prod, Finset.prod_pow_eq_pow_sum]
  rw [hprod, ← Polynomial.lcoeff_apply, map_sum, multiDiceSumWeight_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  have hsum_eq : (∑ k : Fin m, ((x k).val + 1)) = m + ∑ k : Fin m, (x k).val := by
    rw [Finset.sum_add_distrib]
    simp [add_comm]
  split_ifs with h1 h2 h2
  · exact mul_one _
  · exact absurd (by omega) h2
  · exact absurd (by omega) h1
  · exact mul_zero _

/-- The $j$-th coefficient of $\prod_{k=1}^m (X P_{w_k}(X))$ equals `multiDiceSumWeight m n w j`. -/
lemma coeff_prod_dieGenPoly (m n : ℕ) (w : Fin m → Fin n → ℝ) (j : ℕ) :
    (∏ k : Fin m, dieGenPoly n (w k)).coeff j = multiDiceSumWeight m n w j := by
  have hprod :
      ∏ k : Fin m, dieGenPoly n (w k) =
        Polynomial.X ^ m * ∏ k : Fin m, diePoly n (w k) := by
    simp_rw [dieGenPoly_def]
    rw [Finset.prod_mul_distrib]
    simp
  rw [hprod, Polynomial.coeff_X_pow_mul']
  by_cases hj : m ≤ j
  · rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hj hnot), coeff_prod_diePoly]
    congr 1
    omega
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj),
      multiDiceSumWeight_eq_zero_of_lt m n w (by omega)]

end Bridges

section FairDiceBenchmark

/-- The fair $n$-sided die assigning probability $\frac{1}{n}$ to each side. -/
noncomputable def fairDie (n : ℕ) : Fin n → ℝ :=
  fun _ ↦ 1 / (n : ℝ)

/-- Unfolding formula for `fairDie`. -/
lemma fairDie_def (n : ℕ) : fairDie n = fun _ ↦ 1 / (n : ℝ) :=
  rfl

/-- Pointwise evaluation of `fairDie`. -/
@[simp, grind =]
lemma fairDie_apply (n : ℕ) (i : Fin n) : fairDie n i = 1 / (n : ℝ) :=
  rfl

/-- For $n \ge 1$, `fairDie n` is a probability distribution. -/
lemma isProbDist_fairDie {n : ℕ} (hn : 1 ≤ n) :
    ProbabilityTheory.IsProbDist (fairDie n) := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun _ ↦ one_div_nonneg.mpr (Nat.cast_nonneg n), ?_⟩
  simp only [fairDie_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn_ne]

/-- `fairDie n` is symmetric for every $n$. -/
lemma isSymmetricDie_fairDie (n : ℕ) : IsSymmetricDie n (fairDie n) :=
  isSymmetricDie_const n (1 / (n : ℝ))

/-- For two standard six-sided dice ($n = 6$), the probability of rolling a sum of $3$ is
$\frac{2}{36}$. -/
lemma twoDiceSumProb_fairDie_six_three :
    twoDiceSumProb 6 (fairDie 6) (fairDie 6) 3 = 2 / 36 := by
  rw [twoDiceSumProb_eq_sum_ite, Fin.sum_univ_six]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, fairDie_apply]
  norm_num

/-- Closed-form triangular distribution for two fair $n$-sided dice ($n \ge 1$): for $j \in
\{2, \dots, 2n\}$, the number of ordered pairs $(a, b) \in \{1, \dots, n\}^2$ summing to $j$
is $\min(j - 1, 2n + 1 - j)$, so $c_j = \frac{\min(j - 1, 2n + 1 - j)}{n^2}$. -/
lemma twoDiceSumProb_fairDie {n : ℕ} {j : ℕ} (hj : j ∈ Finset.Icc 2 (2 * n)) :
    twoDiceSumProb n (fairDie n) (fairDie n) j =
      ((min (j - 1) (2 * n + 1 - j) : ℕ) : ℝ) / (n : ℝ) ^ 2 := by
  rw [Finset.mem_Icc] at hj
  rw [twoDiceSumProb_eq_sum_ite]
  have hterm :
      (∑ a : Fin n,
        if h : a.val + 2 ≤ j ∧ j ≤ a.val + n + 1 then
          fairDie n a * fairDie n ⟨j - a.val - 2, by omega⟩
        else 0) =
      ∑ a : Fin n,
        if a.val + 2 ≤ j ∧ j ≤ a.val + n + 1 then (1 : ℝ) / (n : ℝ) ^ 2 else 0 := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs
    · simp only [fairDie_apply]
      ring
    · rfl
  rw [hterm]
  have hcount :
      (Finset.univ.filter fun a : Fin n ↦ a.val + 2 ≤ j ∧ j ≤ a.val + n + 1).card =
        min (j - 1) (2 * n + 1 - j) := by
    let lo : ℕ := j - n - 1
    let hi : ℕ := min n (j - 1)
    have hbij :
        Finset.univ.filter (fun a : Fin n ↦ a.val + 2 ≤ j ∧ j ≤ a.val + n + 1) =
          (Finset.Ico lo hi).attach.image fun k ↦
            ⟨k.1, lt_of_lt_of_le (Finset.mem_Ico.mp k.2).2 (min_le_left _ _)⟩ := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Finset.mem_Ico, Subtype.exists]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨a.val, ⟨by omega, by omega⟩, by ext; rfl⟩, ?_⟩
      rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
      dsimp
      have hk_le : k < n ∧ k < j - 1 := lt_min_iff.mp hk2
      omega
    rw [hbij, Finset.card_image_of_injective _ (fun x y h ↦ Subtype.ext (Fin.mk.inj h)),
      Finset.card_attach, Nat.card_Ico]
    omega
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcount]
  ring

end FairDiceBenchmark

end Papers.arxiv_2304_08501
