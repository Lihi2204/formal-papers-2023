module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun-Han Li, Ryan Gabrys, Jin Sima, Ilan
   Shomorony, Olgica Milenkovic, "Finding a Burst of Positives via Nonadaptive Semiquantitative
   Group Testing", arXiv:2304.01365 (v1), https://arxiv.org/abs/2304.01365v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2304_01365.Formulation
import Mathlib.Tactic

/-!
# The Saturation SQGT Model for Bounded-Length Bursts

This module formalizes Section IV-B ("The Saturation SQGT Model for $B(n, \le \ell,
\underline{\eta})$") of Yun-Han Li, Ryan Gabrys, Jin Sima, Ilan Shomorony, and Olgica Milenkovic,
*"Finding a Burst of Positives via Nonadaptive Semiquantitative Group Testing"*
(`arXiv:2304.01365v1`), under standard Lean axioms.

## Main declarations

* The Integer code scheme for $s \ge \ell$:
  - `indexMatrix`: the $\lceil \log_2(n) \rceil \times n$ binary matrix whose $j$-th column is the
    binary expansion of $j$.
  - `allOnesRow`: the $1 \times n$ all-ones row vector $\mathbf{1}^{1 \times n}$.
  - `integerCodeMatrix`: the $(\lceil \log_2(n) \rceil + 1) \times n$ Integer code matrix
    $\mathbf{N}$.
  - `integerCodeMatrix_eight`: explicit $4 \times 8$ Integer code matrix for $n = 8$.
  - `sum_pow_two_mul_bit`, `sum_pow_two_mul_measApply_indexMatrix`,
    `two_mul_sum_burst_indices`: binary expansion identity and recovery of
    $\sum_{j = h_{\mathbf{b}}}^{t_{\mathbf{b}}} j =
    \frac{h_{\mathbf{b}} + t_{\mathbf{b}}}{2} \ell_{\mathbf{b}}$.
  - `eq_of_measOutcome_integerCodeMatrix_eq`: unique recovery of any burst of length at most $s$
    from its saturation outcome under $\mathbf{N}$.
  - `theorem_Integer_code`, `minMeasBounded_saturation_le_of_le`: for $\ell \le s \le n$, the
    Integer code matrix $\mathbf{N}$ solves $B(n, \le \ell, (1, \dots, s))$ using
    $\lceil \log_2(n) \rceil + 1$ measurements.
* The adapted Colbourn saturation scheme for $s < \ell$:
  - `div_lt_pow_clog_ceil_div`, `colbournPhase1Matrix`: Colbourn's Phase 1 matrix
    $\mathbf{C}_1 = [\mathbf{G}_{2, \lceil \log_2 \lceil n / \ell \rceil \rceil}
    \otimes \mathbf{1}^\ell]^\infty$ truncated to $n$ columns.
  - `burstDist_head_lt_of_measOutcome_colbournPhase1Matrix_eq`: bursts of length at most $\ell$
    with identical saturation outcomes under $\mathbf{C}_1$ have head distance strictly less than
    $2\ell$ (at most $2\ell - 2$).
  - `cyclicBlockMatrix`: the cyclic block indicator matrix
    $\mathbf{C}_2 = [\mathbf{I}_{\lceil 2\ell / s \rceil} \otimes \mathbf{1}^s]^\infty$ truncated
    to $n$ columns.
  - `sum_measOutcome_cyclicBlockMatrix`: the sum of the saturation outcomes of $\mathbf{C}_2$
    recovers the exact burst length $\ell_{\mathbf{b}}$ for any burst of length at most $\ell$.
  - `head_mod_eq_of_measOutcome_cyclicBlockMatrix_eq`: bursts of length in $(s, \ell]$ with
    identical saturation outcomes under $\mathbf{C}_2$ have congruent heads modulo
    $\lceil 2\ell / s \rceil s \ge 2\ell$.
  - `colbournSaturationMatrix`: the combined matrix
    $\mathbf{C} = [\mathbf{C}_1^\intercal, \mathbf{C}_2^\intercal, \mathbf{N}^\intercal]^\intercal$.
  - `clog_ceil_div_le_log`, `theorem_changes_colbourn_code`, `minMeasBounded_saturation_le_of_lt`,
    `minMeasBounded_saturation_le_div_add_three`,
    `minMeasBounded_saturation_le_four_mul_max`: for $0 < s < \ell \le n$, $\mathbf{C}$
    solves $B(n, \le \ell, (1, \dots, s))$ using
    $\lceil \log_2 \lceil n / \ell \rceil \rceil + \lceil 2\ell / s \rceil +
    \lceil \log_2(n) \rceil + 1 \le \lfloor 2\ell / s \rfloor + 2 \lceil \log_2(n) \rceil + 3$
    measurements, which is at most $4 \max(\lceil \log_2(n) \rceil, \lceil \ell / s \rceil)$.

## Source correspondence

* Theorem 6 and Example 4 (`sec_results.tex`, lines 229–250): `indexMatrix`, `allOnesRow`,
  `integerCodeMatrix`, `integerCodeMatrix_eight`, `sum_pow_two_mul_measApply_indexMatrix`,
  `two_mul_sum_burst_indices`, `eq_of_measOutcome_integerCodeMatrix_eq`, `theorem_Integer_code`,
  `minMeasBounded_saturation_le_of_le`.
* Theorem 7 (`sec_results.tex`, lines 252–270): `colbournPhase1Matrix`, `cyclicBlockMatrix`,
  `colbournSaturationMatrix`, `burstDist_head_lt_of_measOutcome_colbournPhase1Matrix_eq`,
  `sum_measOutcome_cyclicBlockMatrix`, `head_mod_eq_of_measOutcome_cyclicBlockMatrix_eq`,
  `theorem_changes_colbourn_code`, `minMeasBounded_saturation_le_of_lt`,
  `minMeasBounded_saturation_le_div_add_three`,
  `minMeasBounded_saturation_le_four_mul_max`.
-/

public section

namespace Papers.arxiv_2304_01365

/-! ### The Integer Code Scheme for $s \ge \ell$ -/

/-- The $\lceil \log_2(n) \rceil \times n$ binary Index matrix whose $(r, j)$ entry is the $r$-th
bit $\lfloor j / 2^r \rfloor \bmod 2$ of the binary representation of $j$. -/
def indexMatrix (n : ℕ) : Fin (Nat.clog 2 n) → Fin n → ℕ :=
  fun r j ↦ (j.1 / 2 ^ r.1) % 2

@[simp]
theorem indexMatrix_apply (n : ℕ) (r : Fin (Nat.clog 2 n)) (j : Fin n) :
    indexMatrix n r j = (j.1 / 2 ^ r.1) % 2 := by
  rfl

theorem isBinaryMatrix_indexMatrix (n : ℕ) : IsBinaryMatrix (indexMatrix n) := by
  intro r j; simp only [indexMatrix_apply]; omega

/-- The $1 \times n$ all-ones row matrix $\mathbf{1}^{1 \times n}$. -/
def allOnesRow (n : ℕ) : Fin 1 → Fin n → ℕ :=
  fun _ _ ↦ 1

@[simp]
theorem allOnesRow_apply (n : ℕ) (r : Fin 1) (j : Fin n) :
    allOnesRow n r j = 1 := by
  rfl

theorem isBinaryMatrix_allOnesRow (n : ℕ) : IsBinaryMatrix (allOnesRow n) :=
  fun _ _ ↦ Or.inr rfl

/-- The $(\lceil \log_2(n) \rceil + 1) \times n$ Integer code measurement matrix
$\mathbf{N} = \begin{bmatrix} \text{Index} \\ \mathbf{1}^{1 \times n} \end{bmatrix}$. -/
def integerCodeMatrix (n : ℕ) : Fin (Nat.clog 2 n + 1) → Fin n → ℕ :=
  vcat (indexMatrix n) (allOnesRow n)

theorem integerCodeMatrix_def (n : ℕ) :
    integerCodeMatrix n = vcat (indexMatrix n) (allOnesRow n) := by
  rfl

theorem isBinaryMatrix_integerCodeMatrix (n : ℕ) : IsBinaryMatrix (integerCodeMatrix n) :=
  (isBinaryMatrix_indexMatrix n).vcat (isBinaryMatrix_allOnesRow n)

/-- Explicit $4 \times 8$ Integer code matrix $\mathbf{N}$ for $n = 8$: rows $0, 1, 2$ give the
$3$-bit binary representations of columns $0, \dots, 7$, and row $3$ is the all-ones row. -/
theorem integerCodeMatrix_eight :
    (∀ j : Fin 8, integerCodeMatrix 8 0 j = [0, 1, 0, 1, 0, 1, 0, 1].getD j.1 0) ∧
    (∀ j : Fin 8, integerCodeMatrix 8 1 j = [0, 0, 1, 1, 0, 0, 1, 1].getD j.1 0) ∧
    (∀ j : Fin 8, integerCodeMatrix 8 2 j = [0, 0, 0, 0, 1, 1, 1, 1].getD j.1 0) ∧
    (∀ j : Fin 8, integerCodeMatrix 8 3 j = [1, 1, 1, 1, 1, 1, 1, 1].getD j.1 0) := by
  decide

/-- Every natural number $j < 2^d$ is equal to the value $\sum_{r=0}^{d-1} 2^r ((j / 2^r) \bmod 2)$
of its $d$-bit binary expansion. -/
theorem sum_pow_two_mul_bit (d : ℕ) :
    ∀ j : ℕ, j < 2 ^ d → (∑ r : Fin d, 2 ^ r.1 * ((j / 2 ^ r.1) % 2)) = j := by
  induction d with
  | zero =>
    intro j hj
    have hj0 : j = 0 := by simp only [pow_zero] at hj; omega
    simp [hj0]
  | succ d ih =>
    intro j hj
    rw [Fin.sum_univ_succ]
    have h0 : 2 ^ (0 : Fin (d + 1)).1 * ((j / 2 ^ (0 : Fin (d + 1)).1) % 2) = j % 2 := by simp
    have hrest :
        (∑ r : Fin d, 2 ^ r.succ.1 * ((j / 2 ^ r.succ.1) % 2)) =
          2 * ∑ r : Fin d, 2 ^ r.1 * (((j / 2) / 2 ^ r.1) % 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hpow : 2 ^ r.succ.1 = 2 * 2 ^ r.1 := by change 2 ^ (r.1 + 1) = _; rw [pow_succ']
      have hdiv : j / 2 ^ r.succ.1 = (j / 2) / 2 ^ r.1 := by rw [hpow, Nat.div_div_eq_div_mul]
      rw [hdiv, hpow]; ring
    have hj_div : j / 2 < 2 ^ d := Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using hj)
    rw [h0, hrest, ih (j / 2) hj_div, Nat.mod_add_div]

/-- Summing a function $f$ over the active indices $j \in \text{Fin } n$ of a burst $\mathbf{b}$
equals summing $f$ over the integer interval $[h_{\mathbf{b}}, t_{\mathbf{b}}]$. -/
theorem sum_filter_burst {n : ℕ} (b : Burst n) (f : ℕ → ℕ) :
    (∑ j : Fin n with b.head ≤ j.1 ∧ j.1 ≤ b.tail, f j.1) =
      ∑ k ∈ Finset.Icc b.head b.tail, f k := by
  refine Finset.sum_bij (fun j _ ↦ j.1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact Finset.mem_Icc.mpr hj
  · intro j₁ _ j₂ _ hEq; exact Fin.ext hEq
  · intro k hk
    rw [Finset.mem_Icc] at hk
    exact ⟨⟨k, Nat.lt_of_le_of_lt hk.2 b.tail_lt⟩, by simp [hk.1, hk.2], rfl⟩

/-- The dot product of any row $m : \text{Fin } n \to \mathbb{N}$ with a burst indicator vector
$\mathbf{b}$ equals the sum of $m(j)$ over $h_{\mathbf{b}} \le j \le t_{\mathbf{b}}$. -/
theorem measDot_toVec {n : ℕ} (m : Fin n → ℕ) (b : Burst n) :
    measDot m b.toVec = ∑ j : Fin n with b.head ≤ j.1 ∧ j.1 ≤ b.tail, m j := by
  rw [measDot_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [b.toVec_apply]; split_ifs <;> ring

/-- The number of active indices $j \in \text{Fin } n$ in a burst $\mathbf{b}$ is
$\ell_{\mathbf{b}}$. -/
theorem card_filter_burst {n : ℕ} (b : Burst n) :
    (Finset.univ.filter (fun j : Fin n ↦ b.head ≤ j.1 ∧ j.1 ≤ b.tail)).card = b.length := by
  have h1 := sum_filter_burst b (fun _ ↦ 1)
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Nat.card_Icc] at h1
  rw [h1, Burst.length_def]; have := b.head_le_tail; omega

/-- The sum of the entries of a burst indicator vector $\mathbf{b}$ equals $\ell_{\mathbf{b}}$. -/
theorem sum_toVec {n : ℕ} (b : Burst n) :
    (∑ j : Fin n, b.toVec j) = b.length := by
  have h1 : (∑ j : Fin n, b.toVec j) = measDot (fun _ ↦ 1) b.toVec := by rw [measDot_def]; simp
  rw [h1, measDot_toVec]
  simpa using card_filter_burst b

/-- For any binary measurement matrix $\mathbf{M}$ and burst $\mathbf{b}$, every row of
$\mathbf{M}\mathbf{b}$ has value at most $\ell_{\mathbf{b}}$. -/
theorem IsBinaryMatrix.measApply_toVec_le_length {m n : ℕ} {M : Fin m → Fin n → ℕ}
    (hM : IsBinaryMatrix M) (b : Burst n) (r : Fin m) :
    measApply M b.toVec r ≤ b.length := by
  rw [measApply_apply, ← sum_toVec b]
  exact measDot_le_sum_right (M r) b.toVec (hM.le_one r)

/-- Under the saturation SQGT model $\underline{\eta} = (1, \dots, s)$, if a binary measurement
matrix $\mathbf{M}$ is applied to a burst $\mathbf{b}$ of length $\ell_{\mathbf{b}} \le s$, the
quantized outcome $\underline{\eta}(\mathbf{M}\mathbf{b})$ equals the unquantized product
$\mathbf{M}\mathbf{b}$. -/
theorem IsBinaryMatrix.measOutcome_saturation_eq_measApply_of_length_le
    {s m n : ℕ} (hsn : s ≤ n) {M : Fin m → Fin n → ℕ} (hM : IsBinaryMatrix M)
    (b : Burst n) (hb : b.length ≤ s) :
    measOutcome (saturationThresholds s n hsn) M b.toVec = measApply M b.toVec := by
  ext r
  rw [measOutcome_apply, quantize_saturation]
  exact Nat.min_eq_left ((hM.measApply_toVec_le_length b r).trans hb)

/-- The all-ones row $\mathbf{1}^{1 \times n}$ applied to a burst $\mathbf{b}$ outputs its exact
length $\ell_{\mathbf{b}}$. -/
theorem measApply_allOnesRow {n : ℕ} (b : Burst n) (r : Fin 1) :
    measApply (allOnesRow n) b.toVec r = b.length := by
  rw [measApply_apply, measDot_toVec]
  simpa using card_filter_burst b

/-- The binary-weighted sum of the rows of the Index matrix applied to a burst $\mathbf{b}$ equals
the sum of the active burst indices $\sum_{j = h_{\mathbf{b}}}^{t_{\mathbf{b}}} j$. -/
theorem sum_pow_two_mul_measApply_indexMatrix {n : ℕ} (b : Burst n) :
    (∑ r : Fin (Nat.clog 2 n), 2 ^ r.1 * measApply (indexMatrix n) b.toVec r) =
      ∑ j : Fin n with b.head ≤ j.1 ∧ j.1 ≤ b.tail, j.1 := by
  have h1 :
      (∑ r : Fin (Nat.clog 2 n), 2 ^ r.1 * measApply (indexMatrix n) b.toVec r) =
        ∑ r : Fin (Nat.clog 2 n),
          ∑ j : Fin n with b.head ≤ j.1 ∧ j.1 ≤ b.tail, 2 ^ r.1 * ((j.1 / 2 ^ r.1) % 2) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [measApply_apply, measDot_toVec, Finset.mul_sum]; rfl
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact sum_pow_two_mul_bit (Nat.clog 2 n) j.1
    (Nat.lt_of_lt_of_le j.2 (Nat.le_pow_clog (by decide) n))

private theorem two_mul_sum_Icc (h d : ℕ) :
    2 * (∑ k ∈ Finset.Icc h (h + d), k) = (h + (h + d)) * (d + 1) := by
  induction d with
  | zero => simp; ring
  | succ d ih =>
    have hEq : h + (d + 1) = (h + d) + 1 := by omega
    rw [hEq, Finset.sum_Icc_succ_top (by omega : h ≤ (h + d) + 1), Nat.mul_add, ih]; ring

/-- Twice the sum of the active indices of a burst $\mathbf{b}$ equals
$(h_{\mathbf{b}} + t_{\mathbf{b}}) \ell_{\mathbf{b}}$. -/
theorem two_mul_sum_burst_indices {n : ℕ} (b : Burst n) :
    2 * (∑ j : Fin n with b.head ≤ j.1 ∧ j.1 ≤ b.tail, j.1) =
      (b.head + b.tail) * b.length := by
  rw [sum_filter_burst b (fun x ↦ x)]
  have htail : b.tail = b.head + (b.tail - b.head) := (Nat.add_sub_of_le b.head_le_tail).symm
  have hlen : b.length = (b.tail - b.head) + 1 := rfl
  rw [hlen]; conv_lhs => rw [htail]
  simpa [← htail] using two_mul_sum_Icc b.head (b.tail - b.head)

/-- Arithmetic identity $(h_{\mathbf{b}} + t_{\mathbf{b}}) \ell_{\mathbf{b}} =
(2 h_{\mathbf{b}} + \ell_{\mathbf{b}} - 1) \ell_{\mathbf{b}}$. -/
theorem head_add_tail_mul_length {n : ℕ} (b : Burst n) :
    (b.head + b.tail) * b.length = (2 * b.head + b.length - 1) * b.length := by
  congr 1; have := b.head_add_length; omega

/-- Under the saturation SQGT model $\underline{\eta} = (1, \dots, s)$, the quantized outcome of
the Integer code matrix $\mathbf{N}$ on any burst $\mathbf{b}$ of length $\ell_{\mathbf{b}} \le s$
equals the unquantized product $\mathbf{N}\mathbf{b}$. -/
theorem measOutcome_saturation_integerCodeMatrix_of_length_le {s n : ℕ} (hsn : s ≤ n)
    (b : Burst n) (hb : b.length ≤ s) :
    measOutcome (saturationThresholds s n hsn) (integerCodeMatrix n) b.toVec =
      measApply (integerCodeMatrix n) b.toVec :=
  (isBinaryMatrix_integerCodeMatrix n).measOutcome_saturation_eq_measApply_of_length_le hsn b hb

/-- Any two bursts $\mathbf{b}_1, \mathbf{b}_2$ of length at most $s$ producing the same quantized
outcome under the Integer code matrix $\mathbf{N}$ in the saturation SQGT model are equal. -/
theorem eq_of_measOutcome_integerCodeMatrix_eq {s n : ℕ} (hsn : s ≤ n)
    {b₁ b₂ : Burst n} (hb₁ : b₁.length ≤ s) (hb₂ : b₂.length ≤ s)
    (hEq : measOutcome (saturationThresholds s n hsn) (integerCodeMatrix n) b₁.toVec =
      measOutcome (saturationThresholds s n hsn) (integerCodeMatrix n) b₂.toVec) :
    b₁ = b₂ := by
  have hlen : b₁.length = b₂.length := by
    have hbot := congrFun hEq ⟨Nat.clog 2 n + (0 : Fin 1).1, by omega⟩
    rw [integerCodeMatrix_def, measOutcome_vcat_bot, measOutcome_vcat_bot] at hbot
    rw [(isBinaryMatrix_allOnesRow n).measOutcome_saturation_eq_measApply_of_length_le hsn b₁ hb₁,
      (isBinaryMatrix_allOnesRow n).measOutcome_saturation_eq_measApply_of_length_le hsn b₂ hb₂,
      measApply_allOnesRow, measApply_allOnesRow] at hbot
    exact hbot
  have hidx : measApply (indexMatrix n) b₁.toVec = measApply (indexMatrix n) b₂.toVec := by
    ext r
    have htop := congrFun hEq ⟨r.1, by have := r.2; omega⟩
    rw [integerCodeMatrix_def, measOutcome_vcat_top, measOutcome_vcat_top] at htop
    rw [(isBinaryMatrix_indexMatrix n).measOutcome_saturation_eq_measApply_of_length_le hsn b₁ hb₁,
      (isBinaryMatrix_indexMatrix n).measOutcome_saturation_eq_measApply_of_length_le hsn b₂ hb₂]
      at htop
    exact htop
  have hsum :
      (∑ j : Fin n with b₁.head ≤ j.1 ∧ j.1 ≤ b₁.tail, j.1) =
        ∑ j : Fin n with b₂.head ≤ j.1 ∧ j.1 ≤ b₂.tail, j.1 := by
    rw [← sum_pow_two_mul_measApply_indexMatrix b₁, ← sum_pow_two_mul_measApply_indexMatrix b₂,
      hidx]
  have hmul : (b₁.head + b₁.tail) * b₁.length = (b₂.head + b₂.tail) * b₁.length := by
    calc
      (b₁.head + b₁.tail) * b₁.length =
          2 * (∑ j : Fin n with b₁.head ≤ j.1 ∧ j.1 ≤ b₁.tail, j.1) :=
        (two_mul_sum_burst_indices b₁).symm
      _ = 2 * (∑ j : Fin n with b₂.head ≤ j.1 ∧ j.1 ≤ b₂.tail, j.1) := by rw [hsum]
      _ = (b₂.head + b₂.tail) * b₂.length := two_mul_sum_burst_indices b₂
      _ = (b₂.head + b₂.tail) * b₁.length := by rw [hlen]
  have hadd : b₁.head + b₁.tail = b₂.head + b₂.tail :=
    Nat.eq_of_mul_eq_mul_right b₁.length_pos hmul
  have := b₁.head_add_length; have := b₂.head_add_length
  ext <;> omega

/-- For $\ell \le s \le n$, the $(\lceil \log_2(n) \rceil + 1) \times n$ Integer code matrix
$\mathbf{N}$ solves the bounded-length burst identification problem
$B(n, \le \ell, (1, \dots, s))$ under the saturation SQGT model. -/
theorem theorem_Integer_code {n ℓ s : ℕ} (hℓs : ℓ ≤ s) (hsn : s ≤ n) :
    SolvesBoundedBurst n ℓ (saturationThresholds s n hsn) (integerCodeMatrix n) := by
  refine ⟨isBinaryMatrix_integerCodeMatrix n, fun b₁ b₂ hb₁ hb₂ hne hEq ↦ hne ?_⟩
  exact eq_of_measOutcome_integerCodeMatrix_eq hsn (hb₁.trans hℓs) (hb₂.trans hℓs) hEq

/-- For $\ell \le s \le n$, the optimal number of measurements for $B(n, \le \ell, (1, \dots, s))$
under the saturation SQGT model is at most $\lceil \log_2(n) \rceil + 1$. -/
theorem minMeasBounded_saturation_le_of_le {n ℓ s : ℕ} (hℓs : ℓ ≤ s) (hsn : s ≤ n) :
    minMeasBounded n ℓ (saturationThresholds s n hsn) ≤ Nat.clog 2 n + 1 :=
  minMeasBounded_le_of_solves (theorem_Integer_code hℓs hsn)

/-! ### Component 1 of the Colbourn Saturation Scheme ($\mathbf{C}_1$) -/

private theorem div_eq_iff_le_and_lt {j s q : ℕ} (hs : 0 < s) :
    j / s = q ↔ q * s ≤ j ∧ j < (q + 1) * s := by
  constructor
  · rintro rfl
    have h1 := (Nat.div_add_mod j s).symm
    have h2 := Nat.mod_lt j hs
    have h3 : (j / s) * s = s * (j / s) := Nat.mul_comm _ _
    have h4 : (j / s + 1) * s = s * (j / s) + s := by ring
    omega
  · rintro ⟨h1, h2⟩
    have hle : q ≤ j / s := (Nat.le_div_iff_mul_le hs).mpr h1
    have hlt : j / s < q + 1 := Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using h2)
    omega

theorem isBinaryMatrix_grayCode_two (h : ℕ) : IsBinaryMatrix (grayCode 2 h) := by
  intro r j; have := (isGrayCode_grayCode 2 h).1 r j; omega

theorem div_lt_pow_clog_ceil_div {j n ℓ : ℕ} (hj : j < n) (hℓ : 0 < ℓ) :
    j / ℓ < 2 ^ Nat.clog 2 ((n + ℓ - 1) / ℓ) := by
  have hle : (j / ℓ + 1) * ℓ ≤ n + ℓ - 1 := by
    have h1 := Nat.div_mul_le_self j ℓ
    have h2 : (j / ℓ + 1) * ℓ = (j / ℓ) * ℓ + ℓ := by ring
    omega
  have hdiv : j / ℓ + 1 ≤ (n + ℓ - 1) / ℓ := (Nat.le_div_iff_mul_le hℓ).mpr hle
  exact Nat.lt_of_lt_of_le (by omega) (Nat.le_pow_clog Nat.one_lt_two _)

/-- Colbourn's Phase 1 measurement matrix
$\mathbf{C}_1 = [\mathbf{G}_{2, \lceil \log_2 \lceil n / \ell \rceil \rceil}
\otimes \mathbf{1}^\ell]^\infty$ truncated to $n$ columns, repeating each column of the binary
Gray code of length $\lceil \log_2 \lceil n / \ell \rceil \rceil$ consecutively $\ell$ times. -/
def colbournPhase1Matrix (n ℓ : ℕ) : Fin (Nat.clog 2 ((n + ℓ - 1) / ℓ)) → Fin n → ℕ :=
  periodicCols n (kronOnes ℓ (grayCode 2 (Nat.clog 2 ((n + ℓ - 1) / ℓ))))

theorem isBinaryMatrix_colbournPhase1Matrix (n ℓ : ℕ) :
    IsBinaryMatrix (colbournPhase1Matrix n ℓ) :=
  ((isBinaryMatrix_grayCode_two (Nat.clog 2 ((n + ℓ - 1) / ℓ))).kronOnes ℓ).periodicCols n

/-- For $\ell > 0$, column $j < n$ of $\mathbf{C}_1$ equals column $\lfloor j / \ell \rfloor$ of
the binary Gray code $\mathbf{G}_{2, \lceil \log_2 \lceil n / \ell \rceil \rceil}$. -/
theorem colbournPhase1Matrix_apply_of_pos {n ℓ : ℕ} (hℓ : 0 < ℓ)
    (r : Fin (Nat.clog 2 ((n + ℓ - 1) / ℓ))) (j : Fin n) :
    colbournPhase1Matrix n ℓ r j =
      grayCode 2 (Nat.clog 2 ((n + ℓ - 1) / ℓ)) r
        ⟨j.1 / ℓ, div_lt_pow_clog_ceil_div j.2 hℓ⟩ := by
  set d := Nat.clog 2 ((n + ℓ - 1) / ℓ)
  have hceil_le : (n + ℓ - 1) / ℓ ≤ 2 ^ d := Nat.le_pow_clog Nat.one_lt_two _
  have hn_le : n ≤ 2 ^ d * ℓ := by
    have h1 : n - 1 < ((n + ℓ - 1) / ℓ) * ℓ := by
      have hdiv := Nat.div_add_mod (n + ℓ - 1) ℓ
      have hmod := Nat.mod_lt (n + ℓ - 1) hℓ
      have hmul : ℓ * ((n + ℓ - 1) / ℓ) = ((n + ℓ - 1) / ℓ) * ℓ := Nat.mul_comm _ _
      have hj := j.2
      omega
    have h2 : ((n + ℓ - 1) / ℓ) * ℓ ≤ 2 ^ d * ℓ := Nat.mul_le_mul_right ℓ hceil_le
    omega
  have hw_pos : 0 < 2 ^ d * ℓ := Nat.mul_pos (Nat.pow_pos Nat.two_pos) hℓ
  have hj_lt : j.1 < 2 ^ d * ℓ := Nat.lt_of_lt_of_le j.2 hn_le
  unfold colbournPhase1Matrix
  rw [periodicCols_apply_of_pos _ _ hw_pos, kronOnes_apply_of_pos _ _ hℓ]
  congr 1; ext; simp [Nat.mod_eq_of_lt hj_lt]

private theorem burst_tail_div_eq_or_succ {n ℓ : ℕ} (b : Burst n) (hb : b.length ≤ ℓ) :
    b.tail / ℓ = b.head / ℓ ∨ b.tail / ℓ = b.head / ℓ + 1 := by
  have hℓ : 0 < ℓ := Nat.lt_of_lt_of_le b.length_pos hb
  have hle : b.head / ℓ ≤ b.tail / ℓ := Nat.div_le_div_right b.head_le_tail
  have hhead := (div_eq_iff_le_and_lt hℓ).mp (@rfl _ (b.head / ℓ))
  have hlen := b.head_add_length
  have hmul : (b.head / ℓ + 2) * ℓ = (b.head / ℓ + 1) * ℓ + ℓ := by ring
  have hdiv_lt : b.tail / ℓ < b.head / ℓ + 2 :=
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
  omega

private theorem measOutcome_colbournPhase1Matrix_pos_iff
    {s n ℓ : ℕ} (hs : 0 < s) (hsn : s ≤ n) (b : Burst n) (hb : b.length ≤ ℓ)
    (r : Fin (Nat.clog 2 ((n + ℓ - 1) / ℓ))) :
    0 < measOutcome (saturationThresholds s n hsn) (colbournPhase1Matrix n ℓ) b.toVec r ↔
      grayCode 2 (Nat.clog 2 ((n + ℓ - 1) / ℓ)) r
        ⟨b.head / ℓ, div_lt_pow_clog_ceil_div b.head_lt (Nat.lt_of_lt_of_le b.length_pos hb)⟩ =
          1 ∨
      grayCode 2 (Nat.clog 2 ((n + ℓ - 1) / ℓ)) r
        ⟨b.tail / ℓ, div_lt_pow_clog_ceil_div b.tail_lt (Nat.lt_of_lt_of_le b.length_pos hb)⟩ =
          1 := by
  have hℓ : 0 < ℓ := Nat.lt_of_lt_of_le b.length_pos hb
  rw [measOutcome_apply, quantize_saturation, lt_min_iff, and_iff_left hs,
    measApply_apply, measDot_toVec, Finset.sum_pos_iff]
  constructor
  · rintro ⟨j, hj, hj_pos⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [colbournPhase1Matrix_apply_of_pos hℓ] at hj_pos
    have hlt2 := (isGrayCode_grayCode 2 (Nat.clog 2 ((n + ℓ - 1) / ℓ))).1 r
      ⟨j.1 / ℓ, div_lt_pow_clog_ceil_div j.2 hℓ⟩
    have hj_eq_one :
        grayCode 2 (Nat.clog 2 ((n + ℓ - 1) / ℓ)) r
          ⟨j.1 / ℓ, div_lt_pow_clog_ceil_div j.2 hℓ⟩ = 1 := by omega
    have hdiv_le1 : b.head / ℓ ≤ j.1 / ℓ := Nat.div_le_div_right hj.1
    have hdiv_le2 : j.1 / ℓ ≤ b.tail / ℓ := Nat.div_le_div_right hj.2
    have hcases := burst_tail_div_eq_or_succ b hb
    have hj_div : j.1 / ℓ = b.head / ℓ ∨ j.1 / ℓ = b.tail / ℓ := by omega
    rcases hj_div with h1 | h2
    · left; convert hj_eq_one using 2; ext; exact h1.symm
    · right; convert hj_eq_one using 2; ext; exact h2.symm
  · rintro (hhead | htail)
    · refine ⟨⟨b.head, b.head_lt⟩, by simp [b.head_le_tail], ?_⟩
      rw [colbournPhase1Matrix_apply_of_pos hℓ, hhead]; exact Nat.one_pos
    · refine ⟨⟨b.tail, b.tail_lt⟩, by simp [b.head_le_tail], ?_⟩
      rw [colbournPhase1Matrix_apply_of_pos hℓ, htail]; exact Nat.one_pos

/-- For any burst $\mathbf{b}$ of length at most $\ell$ and saturation threshold $s > 0$, the
binary support indicator of $\underline{\eta}(\mathbf{C}_1 \mathbf{b})$ coincides with column
$q_{\mathbf{b}}$ of $\mathbf{G}_{2, \lceil \log_2 \lceil n / \ell \rceil \rceil}$ for some
$q_{\mathbf{b}} \in \{\lfloor h_{\mathbf{b}} / \ell \rfloor,
\lfloor t_{\mathbf{b}} / \ell \rfloor\}$. -/
theorem exists_grayCode_col_of_colbournPhase1Matrix
    {s n ℓ : ℕ} (hs : 0 < s) (hsn : s ≤ n) (b : Burst n) (hb : b.length ≤ ℓ) :
    ∃ (q : ℕ) (hq : q < 2 ^ Nat.clog 2 ((n + ℓ - 1) / ℓ)),
      (q = b.head / ℓ ∨ q = b.tail / ℓ) ∧
      ∀ r : Fin (Nat.clog 2 ((n + ℓ - 1) / ℓ)),
        (if 0 < measOutcome (saturationThresholds s n hsn) (colbournPhase1Matrix n ℓ) b.toVec r
          then 1 else 0) =
        grayCode 2 (Nat.clog 2 ((n + ℓ - 1) / ℓ)) r ⟨q, hq⟩ := by
  have hℓ : 0 < ℓ := Nat.lt_of_lt_of_le b.length_pos hb
  have hqh_lt : b.head / ℓ < 2 ^ Nat.clog 2 ((n + ℓ - 1) / ℓ) :=
    div_lt_pow_clog_ceil_div b.head_lt hℓ
  have hqt_lt : b.tail / ℓ < 2 ^ Nat.clog 2 ((n + ℓ - 1) / ℓ) :=
    div_lt_pow_clog_ceil_div b.tail_lt hℓ
  rcases burst_tail_div_eq_or_succ b hb with hEq | hSucc
  · refine ⟨b.head / ℓ, hqh_lt, Or.inl rfl, fun r ↦ ?_⟩
    have hiff := measOutcome_colbournPhase1Matrix_pos_iff hs hsn b hb r
    have hsame :
        (⟨b.tail / ℓ, hqt_lt⟩ : Fin (2 ^ Nat.clog 2 ((n + ℓ - 1) / ℓ))) = ⟨b.head / ℓ, hqh_lt⟩ :=
      Fin.ext hEq
    rw [hsame, or_self] at hiff
    have hbin := isBinaryMatrix_grayCode_two (Nat.clog 2 ((n + ℓ - 1) / ℓ)) r ⟨b.head / ℓ, hqh_lt⟩
    split_ifs with hpos
    · exact (hiff.mp hpos).symm
    · rcases hbin with h0 | h1
      · exact h0.symm
      · exact absurd (hiff.mpr h1) hpos
  · have hqh1_lt : b.head / ℓ + 1 < 2 ^ Nat.clog 2 ((n + ℓ - 1) / ℓ) := hSucc ▸ hqt_lt
    rcases (isGrayCode_grayCode 2 (Nat.clog 2 ((n + ℓ - 1) / ℓ))).2.1 (b.head / ℓ) hqh1_lt with
      ⟨r₀, hr₀_dist, hr₀_rest⟩
    have hsame_t :
        (⟨b.tail / ℓ, hqt_lt⟩ : Fin (2 ^ Nat.clog 2 ((n + ℓ - 1) / ℓ))) =
          ⟨b.head / ℓ + 1, hqh1_lt⟩ :=
      Fin.ext hSucc
    by_cases hr₀_h : grayCode 2 (Nat.clog 2 ((n + ℓ - 1) / ℓ)) r₀ ⟨b.head / ℓ, hqh_lt⟩ = 1
    · refine ⟨b.head / ℓ, hqh_lt, Or.inl rfl, fun r ↦ ?_⟩
      have hiff := measOutcome_colbournPhase1Matrix_pos_iff hs hsn b hb r
      by_cases hr : r = r₀
      · subst hr
        have hpos := hiff.mpr (Or.inl hr₀_h)
        split_ifs; exact hr₀_h.symm
      · rw [hsame_t, hr₀_rest r hr, or_self] at hiff
        have hbin :=
          isBinaryMatrix_grayCode_two (Nat.clog 2 ((n + ℓ - 1) / ℓ)) r ⟨b.head / ℓ, hqh_lt⟩
        split_ifs with hpos
        · exact (hiff.mp hpos).symm
        · rcases hbin with h0 | h1
          · exact h0.symm
          · exact absurd (hiff.mpr h1) hpos
    · have hbin₀_h :=
        isBinaryMatrix_grayCode_two (Nat.clog 2 ((n + ℓ - 1) / ℓ)) r₀ ⟨b.head / ℓ, hqh_lt⟩
      have hr₀_h0 :
          grayCode 2 (Nat.clog 2 ((n + ℓ - 1) / ℓ)) r₀ ⟨b.head / ℓ, hqh_lt⟩ = 0 := by omega
      have hr₀_t1 :
          grayCode 2 (Nat.clog 2 ((n + ℓ - 1) / ℓ)) r₀ ⟨b.head / ℓ + 1, hqh1_lt⟩ = 1 := by
        rw [hr₀_h0, burstDist_eq_sub_of_le (Nat.zero_le _), Nat.sub_zero] at hr₀_dist
        exact hr₀_dist
      refine ⟨b.tail / ℓ, hqt_lt, Or.inr rfl, fun r ↦ ?_⟩
      have hiff := measOutcome_colbournPhase1Matrix_pos_iff hs hsn b hb r
      by_cases hr : r = r₀
      · subst hr
        have hr₀_t1' :
            grayCode 2 (Nat.clog 2 ((n + ℓ - 1) / ℓ)) r ⟨b.tail / ℓ, hqt_lt⟩ = 1 := by
          rw [hsame_t]; exact hr₀_t1
        have hpos := hiff.mpr (Or.inr hr₀_t1')
        split_ifs; exact hr₀_t1'.symm
      · have hrest' :
            grayCode 2 (Nat.clog 2 ((n + ℓ - 1) / ℓ)) r ⟨b.head / ℓ, hqh_lt⟩ =
              grayCode 2 (Nat.clog 2 ((n + ℓ - 1) / ℓ)) r ⟨b.tail / ℓ, hqt_lt⟩ := by
          rw [hsame_t, hr₀_rest r hr]
        rw [hrest', or_self] at hiff
        have hbin :=
          isBinaryMatrix_grayCode_two (Nat.clog 2 ((n + ℓ - 1) / ℓ)) r ⟨b.tail / ℓ, hqt_lt⟩
        split_ifs with hpos
        · exact (hiff.mp hpos).symm
        · rcases hbin with h0 | h1
          · exact h0.symm
          · exact absurd (hiff.mpr h1) hpos

private theorem head_bounds_of_eq_div {n ℓ : ℕ} (b : Burst n) (hb : b.length ≤ ℓ)
    {q : ℕ} (hq : q = b.head / ℓ ∨ q = b.tail / ℓ) :
    q * ℓ < b.head + ℓ ∧ b.head < (q + 1) * ℓ := by
  have hℓ : 0 < ℓ := Nat.lt_of_lt_of_le b.length_pos hb
  have hhead_le := b.head_le_tail
  have hlen := b.head_add_length
  rcases hq with rfl | rfl
  · have := (div_eq_iff_le_and_lt hℓ).mp (@rfl _ (b.head / ℓ))
    omega
  · have := (div_eq_iff_le_and_lt hℓ).mp (@rfl _ (b.tail / ℓ))
    omega

/-- If two bursts $\mathbf{b}_1, \mathbf{b}_2$ of length at most $\ell$ produce identical quantized
outcomes under Colbourn's Phase 1 matrix $\mathbf{C}_1$ in the saturation SQGT model ($s > 0$),
their head distance satisfies $|h_{\mathbf{b}_1} - h_{\mathbf{b}_2}| < 2\ell$. -/
theorem burstDist_head_lt_of_measOutcome_colbournPhase1Matrix_eq
    {s n ℓ : ℕ} (hs : 0 < s) (hsn : s ≤ n)
    {b₁ b₂ : Burst n} (hb₁ : b₁.length ≤ ℓ) (hb₂ : b₂.length ≤ ℓ)
    (hEq : measOutcome (saturationThresholds s n hsn) (colbournPhase1Matrix n ℓ) b₁.toVec =
      measOutcome (saturationThresholds s n hsn) (colbournPhase1Matrix n ℓ) b₂.toVec) :
    burstDist b₁.head b₂.head < 2 * ℓ := by
  rcases exists_grayCode_col_of_colbournPhase1Matrix hs hsn b₁ hb₁ with ⟨q₁, hq₁, hq₁_or, hcol₁⟩
  rcases exists_grayCode_col_of_colbournPhase1Matrix hs hsn b₂ hb₂ with ⟨q₂, hq₂, hq₂_or, hcol₂⟩
  have hcol_eq :
      (fun r ↦ grayCode 2 (Nat.clog 2 ((n + ℓ - 1) / ℓ)) r ⟨q₁, hq₁⟩) =
        (fun r ↦ grayCode 2 (Nat.clog 2 ((n + ℓ - 1) / ℓ)) r ⟨q₂, hq₂⟩) := by
    funext r; rw [← hcol₁ r, ← hcol₂ r, hEq]
  have hq_eq : q₁ = q₂ :=
    congrArg Fin.val ((isGrayCode_grayCode 2 (Nat.clog 2 ((n + ℓ - 1) / ℓ))).2.2 hcol_eq)
  subst hq_eq
  have hbnd₁ := head_bounds_of_eq_div b₁ hb₁ hq₁_or
  have hbnd₂ := head_bounds_of_eq_div b₂ hb₂ hq₂_or
  have hmul : (q₁ + 1) * ℓ = q₁ * ℓ + ℓ := by ring
  rw [burstDist_def]
  omega

/-! ### Component 2 of the Colbourn Saturation Scheme ($\mathbf{C}_2$) -/

/-- The cyclic block measurement matrix
$\mathbf{C}_2 = [\mathbf{I}_{\lceil 2\ell / s \rceil} \otimes \mathbf{1}^s]^\infty$ truncated to
$n$ columns, of size $\lceil 2\ell / s \rceil \times n$. -/
def cyclicBlockMatrix (n ℓ s : ℕ) : Fin ((2 * ℓ + s - 1) / s) → Fin n → ℕ :=
  fun r j ↦ if (j.1 / s) % ((2 * ℓ + s - 1) / s) = r.1 then 1 else 0

@[simp]
theorem cyclicBlockMatrix_apply (n ℓ s : ℕ) (r : Fin ((2 * ℓ + s - 1) / s)) (j : Fin n) :
    cyclicBlockMatrix n ℓ s r j =
      if (j.1 / s) % ((2 * ℓ + s - 1) / s) = r.1 then 1 else 0 := by
  rfl

theorem isBinaryMatrix_cyclicBlockMatrix (n ℓ s : ℕ) :
    IsBinaryMatrix (cyclicBlockMatrix n ℓ s) := by
  intro r j; simp only [cyclicBlockMatrix_apply]; split_ifs <;> omega

private theorem two_mul_le_numCyclicBlocks_mul {ℓ s : ℕ} (hs : 0 < s) :
    2 * ℓ ≤ ((2 * ℓ + s - 1) / s) * s := by
  have h1 := Nat.div_add_mod (2 * ℓ + s - 1) s
  have h2 : (2 * ℓ + s - 1) % s < s := Nat.mod_lt _ hs
  have h3 : s * ((2 * ℓ + s - 1) / s) = ((2 * ℓ + s - 1) / s) * s := Nat.mul_comm _ _
  omega

private theorem three_le_numCyclicBlocks {ℓ s : ℕ} (hs : 0 < s) (hsl : s < ℓ) :
    3 ≤ (2 * ℓ + s - 1) / s := by
  have h1 := two_mul_le_numCyclicBlocks_mul (ℓ := ℓ) hs
  by_contra hlt
  have hmul : ((2 * ℓ + s - 1) / s) * s ≤ 2 * s := Nat.mul_le_mul_right s (by omega)
  omega

private theorem ell_lt_pred_numCyclicBlocks_mul {ℓ s : ℕ} (hs : 0 < s) (hsl : s < ℓ) :
    ℓ < ((2 * ℓ + s - 1) / s - 1) * s := by
  have h1 := two_mul_le_numCyclicBlocks_mul (ℓ := ℓ) hs
  have h3 := three_le_numCyclicBlocks hs hsl
  have hsub : ((2 * ℓ + s - 1) / s - 1) * s = ((2 * ℓ + s - 1) / s) * s - s := Nat.sub_one_mul _ s
  omega

private theorem add_le_of_mod_eq_of_lt {q₁ q₂ k : ℕ} (hmod : q₁ % k = q₂ % k) (hlt : q₁ < q₂) :
    q₁ + k ≤ q₂ := by
  have h1 := (Nat.div_add_mod q₁ k).symm
  have h2 := (Nat.div_add_mod q₂ k).symm
  have hdiv_lt : q₁ / k < q₂ / k := by
    by_contra hge
    have := Nat.mul_le_mul_left k (by omega : q₂ / k ≤ q₁ / k)
    omega
  have hdiv_le : k * (q₁ / k + 1) ≤ k * (q₂ / k) := Nat.mul_le_mul_left k hdiv_lt
  have hmul : k * (q₁ / k + 1) = k * (q₁ / k) + k := by ring
  omega

private theorem tail_div_sub_head_div_lt_numCyclicBlocks
    {n ℓ s : ℕ} (hs : 0 < s) (hsl : s < ℓ) (b : Burst n) (hb : b.length ≤ ℓ) :
    b.tail / s - b.head / s < (2 * ℓ + s - 1) / s := by
  have hk3 : 3 ≤ (2 * ℓ + s - 1) / s := three_le_numCyclicBlocks hs hsl
  by_cases hle : b.tail / s ≤ b.head / s
  · omega
  · have hhead_lt := ((div_eq_iff_le_and_lt hs).mp (@rfl _ (b.head / s))).2
    have htail_ge : (b.tail / s) * s ≤ b.tail := Nat.div_mul_le_self b.tail s
    have hdiff_mul : (b.tail / s - b.head / s - 1) * s < b.length := by
      have hmul :
          (b.tail / s - b.head / s - 1) * s + (b.head / s + 1) * s = (b.tail / s) * s := by
        rw [← Nat.add_mul]; congr 1; omega
      have hlen := b.head_add_length; omega
    have hell_lt := ell_lt_pred_numCyclicBlocks_mul hs hsl
    have hsub_lt : b.tail / s - b.head / s - 1 < (2 * ℓ + s - 1) / s - 1 :=
      (Nat.mul_lt_mul_right hs).mp (Nat.lt_of_lt_of_le hdiff_mul (hb.trans (Nat.le_of_lt hell_lt)))
    omega

private theorem eq_of_mod_numCyclicBlocks_eq
    {n ℓ s : ℕ} (hs : 0 < s) (hsl : s < ℓ) (b : Burst n) (hb : b.length ≤ ℓ)
    {q₁ q₂ : ℕ} (hq₁ : b.head / s ≤ q₁ ∧ q₁ ≤ b.tail / s)
    (hq₂ : b.head / s ≤ q₂ ∧ q₂ ≤ b.tail / s)
    (hmod : q₁ % ((2 * ℓ + s - 1) / s) = q₂ % ((2 * ℓ + s - 1) / s)) :
    q₁ = q₂ := by
  have hspan := tail_div_sub_head_div_lt_numCyclicBlocks hs hsl b hb
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := add_le_of_mod_eq_of_lt hmod hlt; omega
  · have := add_le_of_mod_eq_of_lt hmod.symm hgt; omega

private def burstQuotCount {n : ℕ} (b : Burst n) (s q : ℕ) : ℕ :=
  (Finset.univ.filter (fun j : Fin n ↦ (b.head ≤ j.1 ∧ j.1 ≤ b.tail) ∧ j.1 / s = q)).card

private theorem burstQuotCount_le_s {n : ℕ} (b : Burst n) {s : ℕ} (hs : 0 < s) (q : ℕ) :
    burstQuotCount b s q ≤ s := by
  unfold burstQuotCount
  have hle :
      (Finset.univ.filter (fun j : Fin n ↦ (b.head ≤ j.1 ∧ j.1 ≤ b.tail) ∧ j.1 / s = q)).card ≤
        (Finset.range s).card := by
    refine Finset.card_le_card_of_injOn (fun j : Fin n ↦ j.1 % s)
      (fun j _ ↦ Finset.mem_range.mpr (Nat.mod_lt j.1 hs)) ?_
    intro j₁ hj₁ j₂ hj₂ hmod
    dsimp at hmod
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
    ext
    have h1 := (Nat.div_add_mod j₁.1 s).symm
    have h2 := (Nat.div_add_mod j₂.1 s).symm
    rw [h1, h2, hj₁.2, hj₂.2, hmod]
  simpa using hle

private theorem measApply_cyclicBlockMatrix_eq_burstQuotCount
    {n ℓ s : ℕ} (hs : 0 < s) (hsl : s < ℓ) (b : Burst n) (hb : b.length ≤ ℓ)
    {q : ℕ} (hq : b.head / s ≤ q ∧ q ≤ b.tail / s) :
    measApply (cyclicBlockMatrix n ℓ s) b.toVec
      ⟨q % ((2 * ℓ + s - 1) / s),
        Nat.mod_lt q (Nat.lt_of_lt_of_le (by decide : 0 < 3) (three_le_numCyclicBlocks hs hsl))⟩ =
      burstQuotCount b s q := by
  rw [measApply_apply, measDot_toVec]
  unfold burstQuotCount
  simp only [cyclicBlockMatrix_apply, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one,
    Finset.filter_filter]
  congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine and_congr_right fun hj ↦ ?_
  have hj_q : b.head / s ≤ j.1 / s ∧ j.1 / s ≤ b.tail / s :=
    ⟨Nat.div_le_div_right hj.1, Nat.div_le_div_right hj.2⟩
  exact ⟨fun hmod ↦ eq_of_mod_numCyclicBlocks_eq hs hsl b hb hj_q hq hmod, fun hEq ↦ by rw [hEq]⟩

private theorem measApply_cyclicBlockMatrix_eq_zero_of_forall_ne
    {n ℓ s : ℕ} (b : Burst n) (r : Fin ((2 * ℓ + s - 1) / s))
    (hne : ∀ q, b.head / s ≤ q ∧ q ≤ b.tail / s → q % ((2 * ℓ + s - 1) / s) ≠ r.1) :
    measApply (cyclicBlockMatrix n ℓ s) b.toVec r = 0 := by
  rw [measApply_apply, measDot_toVec]
  apply Finset.sum_eq_zero
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  have h1 := hne (j.1 / s) ⟨Nat.div_le_div_right hj.1, Nat.div_le_div_right hj.2⟩
  simp [cyclicBlockMatrix_apply, h1]

/-- For $0 < s < \ell$ and any burst $\mathbf{b}$ of length at most $\ell$, every row of
$\mathbf{C}_2 \mathbf{b}$ has value at most $s$. -/
theorem measApply_cyclicBlockMatrix_le_s
    {n ℓ s : ℕ} (hs : 0 < s) (hsl : s < ℓ) (b : Burst n) (hb : b.length ≤ ℓ)
    (r : Fin ((2 * ℓ + s - 1) / s)) :
    measApply (cyclicBlockMatrix n ℓ s) b.toVec r ≤ s := by
  by_cases hex : ∃ q, (b.head / s ≤ q ∧ q ≤ b.tail / s) ∧ q % ((2 * ℓ + s - 1) / s) = r.1
  · rcases hex with ⟨q, hq, hmod⟩
    have hr :
        r = ⟨q % ((2 * ℓ + s - 1) / s),
          Nat.mod_lt q (Nat.lt_of_lt_of_le (by decide : 0 < 3)
            (three_le_numCyclicBlocks hs hsl))⟩ := Fin.ext hmod.symm
    rw [hr, measApply_cyclicBlockMatrix_eq_burstQuotCount hs hsl b hb hq]
    exact burstQuotCount_le_s b hs q
  · push Not at hex
    rw [measApply_cyclicBlockMatrix_eq_zero_of_forall_ne b r hex]
    exact Nat.zero_le s

/-- Under the saturation SQGT model $\underline{\eta} = (1, \dots, s)$ with $0 < s < \ell$, the
quantized outcome $\underline{\eta}(\mathbf{C}_2 \mathbf{b})$ equals the unquantized product
$\mathbf{C}_2 \mathbf{b}$ for every burst $\mathbf{b}$ of length at most $\ell$. -/
theorem measOutcome_saturation_cyclicBlockMatrix_eq_measApply
    {n ℓ s : ℕ} (hs : 0 < s) (hsl : s < ℓ) (hsn : s ≤ n)
    (b : Burst n) (hb : b.length ≤ ℓ) :
    measOutcome (saturationThresholds s n hsn) (cyclicBlockMatrix n ℓ s) b.toVec =
      measApply (cyclicBlockMatrix n ℓ s) b.toVec := by
  ext r
  rw [measOutcome_apply, quantize_saturation]
  exact Nat.min_eq_left (measApply_cyclicBlockMatrix_le_s hs hsl b hb r)

/-- For $0 < s < \ell$, the sum of the saturation outcomes across all rows of $\mathbf{C}_2$ on any
burst $\mathbf{b}$ of length at most $\ell$ equals the burst length $\ell_{\mathbf{b}}$. -/
theorem sum_measOutcome_cyclicBlockMatrix
    {n ℓ s : ℕ} (hs : 0 < s) (hsl : s < ℓ) (hsn : s ≤ n)
    (b : Burst n) (hb : b.length ≤ ℓ) :
    (∑ r : Fin ((2 * ℓ + s - 1) / s),
      measOutcome (saturationThresholds s n hsn) (cyclicBlockMatrix n ℓ s) b.toVec r) =
      b.length := by
  rw [measOutcome_saturation_cyclicBlockMatrix_eq_measApply hs hsl hsn b hb]
  have hk_pos : 0 < (2 * ℓ + s - 1) / s :=
    Nat.lt_of_lt_of_le (by decide : 0 < 3) (three_le_numCyclicBlocks hs hsl)
  have h1 :
      (∑ r : Fin ((2 * ℓ + s - 1) / s), measApply (cyclicBlockMatrix n ℓ s) b.toVec r) =
        ∑ r : Fin ((2 * ℓ + s - 1) / s), ∑ j : Fin n with b.head ≤ j.1 ∧ j.1 ≤ b.tail,
          cyclicBlockMatrix n ℓ s r j :=
    Finset.sum_congr rfl fun r _ ↦ by rw [measApply_apply, measDot_toVec]
  rw [h1, Finset.sum_comm]
  have hcol : ∀ j : Fin n, (∑ r : Fin ((2 * ℓ + s - 1) / s), cyclicBlockMatrix n ℓ s r j) = 1 := by
    intro j
    let r₀ : Fin ((2 * ℓ + s - 1) / s) := ⟨(j.1 / s) % ((2 * ℓ + s - 1) / s), Nat.mod_lt _ hk_pos⟩
    rw [Finset.sum_eq_single r₀]
    · simp [r₀, cyclicBlockMatrix_apply]
    · intro r _ hr
      have hne : (j.1 / s) % ((2 * ℓ + s - 1) / s) ≠ r.1 := fun hEq ↦ hr (Fin.ext hEq.symm)
      simp [cyclicBlockMatrix_apply, hne]
    · intro hnot; exact (hnot (Finset.mem_univ r₀)).elim
  have h2 :
      (∑ j : Fin n with b.head ≤ j.1 ∧ j.1 ≤ b.tail,
        ∑ r : Fin ((2 * ℓ + s - 1) / s), cyclicBlockMatrix n ℓ s r j) =
      (Finset.univ.filter (fun j : Fin n ↦ b.head ≤ j.1 ∧ j.1 ≤ b.tail)).card := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_congr rfl fun j _ ↦ hcol j
  rw [h2, card_filter_burst]

private theorem head_div_lt_tail_div_of_s_lt_length
    {n s : ℕ} (hs : 0 < s) (b : Burst n) (hbs : s < b.length) :
    b.head / s < b.tail / s := by
  have hle : b.head / s ≤ b.tail / s := Nat.div_le_div_right b.head_le_tail
  by_contra hnot
  have hEq : b.tail / s = b.head / s := by omega
  have h1 := (div_eq_iff_le_and_lt hs).mp (@rfl _ (b.head / s))
  have h2 := (div_eq_iff_le_and_lt hs).mp hEq
  have hmul : (b.head / s + 1) * s = (b.head / s) * s + s := by ring
  have hlen := b.head_add_length
  omega

private theorem card_filter_Ico {n a c : ℕ} (hcn : c ≤ n) :
    (Finset.univ.filter (fun j : Fin n ↦ a ≤ j.1 ∧ j.1 < c)).card = c - a := by
  have hbij :
      (Finset.univ.filter (fun j : Fin n ↦ a ≤ j.1 ∧ j.1 < c)).card =
        (Finset.Ico a c).card := by
    refine Finset.card_bij (fun j _ ↦ j.1) ?_ (fun _ _ _ _ hEq ↦ Fin.ext hEq) ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Finset.mem_Ico.mpr hj
    · intro k hk
      rw [Finset.mem_Ico] at hk
      exact ⟨⟨k, Nat.lt_of_lt_of_le hk.2 hcn⟩, by simp [hk.1, hk.2], rfl⟩
  rw [hbij, Nat.card_Ico]

private theorem burstQuotCount_head_of_lt {n s : ℕ} (hs : 0 < s) (b : Burst n)
    (hlt : b.head / s < b.tail / s) :
    burstQuotCount b s (b.head / s) = s - b.head % s := by
  unfold burstQuotCount
  have hqh1_le_tail : (b.head / s + 1) * s ≤ b.tail :=
    (Nat.mul_le_mul_right s hlt).trans (Nat.div_mul_le_self b.tail s)
  have hhead_bounds := (div_eq_iff_le_and_lt hs).mp (@rfl _ (b.head / s))
  have hfilter :
      Finset.univ.filter
        (fun j : Fin n ↦ (b.head ≤ j.1 ∧ j.1 ≤ b.tail) ∧ j.1 / s = b.head / s) =
        Finset.univ.filter (fun j : Fin n ↦ b.head ≤ j.1 ∧ j.1 < (b.head / s + 1) * s) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, div_eq_iff_le_and_lt hs]
    omega
  have hhead_eq : b.head = s * (b.head / s) + b.head % s := (Nat.div_add_mod b.head s).symm
  have hhead_mod : b.head % s < s := Nat.mod_lt b.head hs
  have hmul : (b.head / s + 1) * s = s * (b.head / s) + s := by ring
  rw [hfilter, card_filter_Ico (Nat.le_of_lt (Nat.lt_of_le_of_lt hqh1_le_tail b.tail_lt))]
  omega

private theorem burstQuotCount_tail_of_lt {n s : ℕ} (hs : 0 < s) (b : Burst n)
    (hlt : b.head / s < b.tail / s) :
    burstQuotCount b s (b.tail / s) = b.tail % s + 1 := by
  unfold burstQuotCount
  have hhead_lt_qt : b.head < (b.tail / s) * s :=
    Nat.lt_of_lt_of_le ((div_eq_iff_le_and_lt hs).mp (@rfl _ (b.head / s))).2
      (Nat.mul_le_mul_right s hlt)
  have htail_bounds := (div_eq_iff_le_and_lt hs).mp (@rfl _ (b.tail / s))
  have hfilter :
      Finset.univ.filter
        (fun j : Fin n ↦ (b.head ≤ j.1 ∧ j.1 ≤ b.tail) ∧ j.1 / s = b.tail / s) =
        Finset.univ.filter (fun j : Fin n ↦ (b.tail / s) * s ≤ j.1 ∧ j.1 < b.tail + 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, div_eq_iff_le_and_lt hs]
    omega
  have htail_eq : b.tail = s * (b.tail / s) + b.tail % s := (Nat.div_add_mod b.tail s).symm
  have hmul : (b.tail / s) * s = s * (b.tail / s) := Nat.mul_comm (b.tail / s) s
  rw [hfilter, card_filter_Ico b.tail_lt]
  omega

private theorem burstQuotCount_mid_of_lt {n s : ℕ} (hs : 0 < s) (b : Burst n)
    {q : ℕ} (hq1 : b.head / s < q) (hq2 : q < b.tail / s) :
    burstQuotCount b s q = s := by
  unfold burstQuotCount
  have hhead_lt : b.head < q * s :=
    Nat.lt_of_lt_of_le ((div_eq_iff_le_and_lt hs).mp (@rfl _ (b.head / s))).2
      (Nat.mul_le_mul_right s hq1)
  have hq1_le_tail : (q + 1) * s ≤ b.tail :=
    (Nat.mul_le_mul_right s hq2).trans (Nat.div_mul_le_self b.tail s)
  have hfilter :
      Finset.univ.filter (fun j : Fin n ↦ (b.head ≤ j.1 ∧ j.1 ≤ b.tail) ∧ j.1 / s = q) =
        Finset.univ.filter (fun j : Fin n ↦ q * s ≤ j.1 ∧ j.1 < (q + 1) * s) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, div_eq_iff_le_and_lt hs]
    omega
  have hmul : (q + 1) * s = q * s + s := by ring
  rw [hfilter, card_filter_Ico (Nat.le_of_lt (Nat.lt_of_le_of_lt hq1_le_tail b.tail_lt))]
  omega

private theorem burstQuotCount_pos_of_mem {n s : ℕ} (hs : 0 < s) (b : Burst n)
    (hbs : s < b.length) {q : ℕ} (hq : b.head / s ≤ q ∧ q ≤ b.tail / s) :
    0 < burstQuotCount b s q := by
  have hlt := head_div_lt_tail_div_of_s_lt_length hs b hbs
  by_cases h1 : q = b.head / s
  · subst h1; rw [burstQuotCount_head_of_lt hs b hlt]; have := Nat.mod_lt b.head hs; omega
  · by_cases h2 : q = b.tail / s
    · subst h2; rw [burstQuotCount_tail_of_lt hs b hlt]; omega
    · rw [burstQuotCount_mid_of_lt hs b (by omega) (by omega)]; exact hs

private theorem measApply_cyclicBlockMatrix_pos_iff
    {n ℓ s : ℕ} (hs : 0 < s) (hsl : s < ℓ) (b : Burst n) (hbs : s < b.length) (hb : b.length ≤ ℓ)
    (r : Fin ((2 * ℓ + s - 1) / s)) :
    0 < measApply (cyclicBlockMatrix n ℓ s) b.toVec r ↔
      ∃ q, (b.head / s ≤ q ∧ q ≤ b.tail / s) ∧ q % ((2 * ℓ + s - 1) / s) = r.1 := by
  constructor
  · intro hpos
    by_contra hnot; push Not at hnot
    rw [measApply_cyclicBlockMatrix_eq_zero_of_forall_ne b r hnot] at hpos; omega
  · rintro ⟨q, hq, hmod⟩
    have hr :
        r = ⟨q % ((2 * ℓ + s - 1) / s),
          Nat.mod_lt q (Nat.lt_of_lt_of_le (by decide : 0 < 3)
            (three_le_numCyclicBlocks hs hsl))⟩ := Fin.ext hmod.symm
    rw [hr, measApply_cyclicBlockMatrix_eq_burstQuotCount hs hsl b hb hq]
    exact burstQuotCount_pos_of_mem hs b hbs hq

private theorem pred_mod_eq_add_pred_mod {q r k : ℕ} (hq : 0 < q) (hk : 0 < k)
    (hmod : q % k = r) : (q - 1) % k = (r + k - 1) % k := by
  have h1 : q - 1 + k = q + (k - 1) := by omega
  rw [← Nat.add_mod_right (q - 1) k, h1, Nat.add_mod, hmod, Nat.add_mod_mod, Nat.add_sub_assoc hk]

private theorem add_pred_mod_eq {q r k : ℕ} (hk : 0 < k) (hmod : q % k = r) :
    (q + (k - 1)) % k = (r + k - 1) % k := by
  rw [Nat.add_mod, hmod, Nat.add_mod_mod, Nat.add_sub_assoc hk]

private theorem mod_eq_of_succ_mod_eq {a b k : ℕ} (hk : 0 < k) (h : (a + 1) % k = (b + 1) % k) :
    a % k = b % k := by
  have h1 : a + k = (a + 1) + (k - 1) := by omega
  have h2 : b + k = (b + 1) + (k - 1) := by omega
  rw [← Nat.add_mod_right a k, ← Nat.add_mod_right b k, h1, h2, Nat.add_mod (a + 1), h,
    ← Nat.add_mod]

private theorem add_sub_mod_eq {a r k : ℕ} (hk : 0 < k) (hr : r < k) :
    (a + (r + k - a % k) % k) % k = r := by
  have hmod_lt : a % k < k := Nat.mod_lt a hk
  have hadd : a % k + (r + k - a % k) = r + k := by omega
  rw [Nat.add_mod_mod, ← Nat.mod_add_mod, hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hr]

private theorem mod_mul_eq_div_mod_mul_add_mod (x k s : ℕ) (hk : 0 < k) (hs : 0 < s) :
    x % (k * s) = ((x / s) % k) * s + x % s := by
  have hx1 : x = s * (x / s) + x % s := (Nat.div_add_mod x s).symm
  have hx2 : x / s = k * ((x / s) / k) + (x / s) % k := (Nat.div_add_mod (x / s) k).symm
  have hx3 : x = (k * s) * ((x / s) / k) + (((x / s) % k) * s + x % s) := by
    calc
      x = s * (k * ((x / s) / k) + (x / s) % k) + x % s := by rw [← hx2, ← hx1]
      _ = (k * s) * ((x / s) / k) + (((x / s) % k) * s + x % s) := by ring
  have hrem_lt : ((x / s) % k) * s + x % s < k * s := by
    have h1 : ((x / s) % k) * s ≤ (k - 1) * s :=
      Nat.mul_le_mul_right s (Nat.le_sub_one_of_lt (Nat.mod_lt _ hk))
    have h2 : (k - 1) * s + s = k * s := by
      rw [Nat.sub_one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left s hk)]
    have h3 := Nat.mod_lt x hs
    omega
  conv_lhs => rw [hx3]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]

private theorem char_head_row_of_sub_lt
    {n ℓ s : ℕ} (hs : 0 < s) (hsl : s < ℓ) (b : Burst n) (hbs : s < b.length) (hb : b.length ≤ ℓ)
    (hsub : b.tail / s - b.head / s < (2 * ℓ + s - 1) / s - 1)
    (r : Fin ((2 * ℓ + s - 1) / s)) :
    (0 < measApply (cyclicBlockMatrix n ℓ s) b.toVec r ∧
      measApply (cyclicBlockMatrix n ℓ s) b.toVec
        ⟨(r.1 + ((2 * ℓ + s - 1) / s) - 1) % ((2 * ℓ + s - 1) / s),
          Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide : 0 < 3)
            (three_le_numCyclicBlocks hs hsl))⟩ = 0) ↔
      r.1 = (b.head / s) % ((2 * ℓ + s - 1) / s) := by
  have hk3 : 3 ≤ (2 * ℓ + s - 1) / s := three_le_numCyclicBlocks hs hsl
  have hk_pos : 0 < (2 * ℓ + s - 1) / s := by omega
  constructor
  · rintro ⟨hpos, hzero⟩
    rcases (measApply_cyclicBlockMatrix_pos_iff hs hsl b hbs hb r).mp hpos with ⟨q, hq, hmod⟩
    by_cases hqh : q = b.head / s
    · rw [← hmod, hqh]
    · have hq_gt : b.head / s < q := by omega
      have hq_pred : b.head / s ≤ q - 1 ∧ q - 1 ≤ b.tail / s := ⟨by omega, by omega⟩
      have hpred_mod := pred_mod_eq_add_pred_mod (Nat.zero_lt_of_lt hq_gt) hk_pos hmod
      have hpos_pred :
          0 < measApply (cyclicBlockMatrix n ℓ s) b.toVec
            ⟨(r.1 + ((2 * ℓ + s - 1) / s) - 1) % ((2 * ℓ + s - 1) / s),
              Nat.mod_lt _ hk_pos⟩ :=
        (measApply_cyclicBlockMatrix_pos_iff hs hsl b hbs hb _).mpr ⟨q - 1, hq_pred, hpred_mod⟩
      omega
  · intro hr_eq
    have hqh_mem : b.head / s ≤ b.head / s ∧ b.head / s ≤ b.tail / s :=
      ⟨le_rfl, Nat.div_le_div_right b.head_le_tail⟩
    refine ⟨(measApply_cyclicBlockMatrix_pos_iff hs hsl b hbs hb r).mpr
      ⟨b.head / s, hqh_mem, hr_eq.symm⟩, ?_⟩
    apply measApply_cyclicBlockMatrix_eq_zero_of_forall_ne
    intro q ⟨hq1, hq2⟩ hq_mod
    dsimp at hq_mod
    have hpred_mod := add_pred_mod_eq hk_pos hr_eq.symm
    have hadd := add_le_of_mod_eq_of_lt (hq_mod.trans hpred_mod.symm) (by omega)
    omega

private theorem char_mid_row_of_sub_eq
    {n ℓ s : ℕ} (hs : 0 < s) (hsl : s < ℓ) (b : Burst n) (hb : b.length ≤ ℓ)
    (hsub : b.tail / s - b.head / s = (2 * ℓ + s - 1) / s - 1) :
    (2 * ℓ + s - 1) / s = 3 ∧
      (∀ r : Fin ((2 * ℓ + s - 1) / s), 0 < measApply (cyclicBlockMatrix n ℓ s) b.toVec r) ∧
      (∀ r : Fin ((2 * ℓ + s - 1) / s),
        measApply (cyclicBlockMatrix n ℓ s) b.toVec r = s ↔
          r.1 = (b.head / s + 1) % ((2 * ℓ + s - 1) / s)) := by
  have hk3 : 3 ≤ (2 * ℓ + s - 1) / s := three_le_numCyclicBlocks hs hsl
  have hk_pos : 0 < (2 * ℓ + s - 1) / s := by omega
  have h2len : 2 * b.length ≤ ((2 * ℓ + s - 1) / s) * s :=
    (Nat.mul_le_mul_left 2 hb).trans (two_mul_le_numCyclicBlocks_mul hs)
  have hhead_eq : b.head = s * (b.head / s) + b.head % s := (Nat.div_add_mod b.head s).symm
  have htail_eq : b.tail = s * (b.tail / s) + b.tail % s := (Nat.div_add_mod b.tail s).symm
  have hhead_mod : b.head % s < s := Nat.mod_lt b.head hs
  have htail_mod : b.tail % s < s := Nat.mod_lt b.tail hs
  have hlen_decomp :
      b.length = ((2 * ℓ + s - 1) / s - 2) * s + (s - b.head % s) + (b.tail % s + 1) := by
    have h1 := b.head_add_length
    have h2 : s * (b.tail / s) = s * (b.head / s) + ((2 * ℓ + s - 1) / s - 2) * s + s := by
      have hqt : b.tail / s = b.head / s + ((2 * ℓ + s - 1) / s - 2) + 1 := by omega
      rw [hqt]; ring
    omega
  have hk_eq_3 : (2 * ℓ + s - 1) / s = 3 := by
    by_contra hne
    have hmul : ((2 * ℓ + s - 1) / s) * s ≤ 2 * ((2 * ℓ + s - 1) / s - 2) * s :=
      Nat.mul_le_mul_right s (by omega)
    have hmul2 :
        2 * (((2 * ℓ + s - 1) / s - 2) * s) = 2 * ((2 * ℓ + s - 1) / s - 2) * s := by ring
    omega
  have h1s : ((2 * ℓ + s - 1) / s - 2) * s = s := by rw [hk_eq_3]; ring
  have h3s : ((2 * ℓ + s - 1) / s) * s = 3 * s := by rw [hk_eq_3]
  have ha_lt_s : s - b.head % s < s := by omega
  have hc_lt_s : b.tail % s + 1 < s := by omega
  have hbs : s < b.length := by omega
  have hlt_div : b.head / s < b.tail / s := head_div_lt_tail_div_of_s_lt_length hs b hbs
  have hforall_pos :
      ∀ r : Fin ((2 * ℓ + s - 1) / s), 0 < measApply (cyclicBlockMatrix n ℓ s) b.toVec r := by
    intro r
    rw [measApply_cyclicBlockMatrix_pos_iff hs hsl b hbs hb r]
    have hd_lt :
        (r.1 + ((2 * ℓ + s - 1) / s) - (b.head / s) % ((2 * ℓ + s - 1) / s)) %
          ((2 * ℓ + s - 1) / s) < (2 * ℓ + s - 1) / s := Nat.mod_lt _ hk_pos
    exact ⟨b.head / s + (r.1 + ((2 * ℓ + s - 1) / s) - (b.head / s) % ((2 * ℓ + s - 1) / s)) %
      ((2 * ℓ + s - 1) / s), ⟨by omega, by omega⟩, add_sub_mod_eq hk_pos r.2⟩
  refine ⟨hk_eq_3, hforall_pos, fun r ↦ ?_⟩
  constructor
  · intro hr_s
    have hpos : 0 < measApply (cyclicBlockMatrix n ℓ s) b.toVec r := by omega
    rcases (measApply_cyclicBlockMatrix_pos_iff hs hsl b hbs hb r).mp hpos with ⟨q, hq, hmod⟩
    have hr_fin : r = ⟨q % ((2 * ℓ + s - 1) / s), Nat.mod_lt q hk_pos⟩ := Fin.ext hmod.symm
    rw [hr_fin, measApply_cyclicBlockMatrix_eq_burstQuotCount hs hsl b hb hq] at hr_s
    have hq_cases : q = b.head / s ∨ q = b.head / s + 1 ∨ q = b.tail / s := by omega
    rcases hq_cases with rfl | rfl | rfl
    · rw [burstQuotCount_head_of_lt hs b hlt_div] at hr_s; omega
    · exact hmod.symm
    · rw [burstQuotCount_tail_of_lt hs b hlt_div] at hr_s; omega
  · intro hr_eq
    have hr_fin : r = ⟨(b.head / s + 1) % ((2 * ℓ + s - 1) / s), Nat.mod_lt _ hk_pos⟩ :=
      Fin.ext hr_eq
    rw [hr_fin, measApply_cyclicBlockMatrix_eq_burstQuotCount hs hsl b hb ⟨by omega, by omega⟩]
    exact burstQuotCount_mid_of_lt hs b (by omega) (by omega)

/-- For $0 < s < \ell \le n$, if two bursts $\mathbf{b}_1, \mathbf{b}_2$ of length at most $\ell$
with $\ell_{\mathbf{b}_1} > s$ produce identical quantized outcomes under $\mathbf{C}_2$ in the
saturation SQGT model, then their head indices are congruent modulo
$\lceil 2\ell / s \rceil s$. -/
theorem head_mod_eq_of_measOutcome_cyclicBlockMatrix_eq
    {n ℓ s : ℕ} (hs : 0 < s) (hsl : s < ℓ) (hsn : s ≤ n)
    {b₁ b₂ : Burst n} (hb₁ : b₁.length ≤ ℓ) (hb₂ : b₂.length ≤ ℓ) (hbs₁ : s < b₁.length)
    (hEq : measOutcome (saturationThresholds s n hsn) (cyclicBlockMatrix n ℓ s) b₁.toVec =
      measOutcome (saturationThresholds s n hsn) (cyclicBlockMatrix n ℓ s) b₂.toVec) :
    b₁.head % (((2 * ℓ + s - 1) / s) * s) = b₂.head % (((2 * ℓ + s - 1) / s) * s) := by
  have hk3 : 3 ≤ (2 * ℓ + s - 1) / s := three_le_numCyclicBlocks hs hsl
  have hk_pos : 0 < (2 * ℓ + s - 1) / s := by omega
  have hlen : b₁.length = b₂.length := by
    rw [← sum_measOutcome_cyclicBlockMatrix hs hsl hsn b₁ hb₁,
      ← sum_measOutcome_cyclicBlockMatrix hs hsl hsn b₂ hb₂, hEq]
  have hbs₂ : s < b₂.length := hlen ▸ hbs₁
  have hApp : measApply (cyclicBlockMatrix n ℓ s) b₁.toVec =
      measApply (cyclicBlockMatrix n ℓ s) b₂.toVec := by
    rw [← measOutcome_saturation_cyclicBlockMatrix_eq_measApply hs hsl hsn b₁ hb₁,
      ← measOutcome_saturation_cyclicBlockMatrix_eq_measApply hs hsl hsn b₂ hb₂, hEq]
  have hspan₁ := tail_div_sub_head_div_lt_numCyclicBlocks hs hsl b₁ hb₁
  have hspan₂ := tail_div_sub_head_div_lt_numCyclicBlocks hs hsl b₂ hb₂
  have hqh_mod :
      (b₁.head / s) % ((2 * ℓ + s - 1) / s) = (b₂.head / s) % ((2 * ℓ + s - 1) / s) := by
    by_cases hsub₁ : b₁.tail / s - b₁.head / s < (2 * ℓ + s - 1) / s - 1
    · let r₁ : Fin ((2 * ℓ + s - 1) / s) :=
        ⟨(b₁.head / s) % ((2 * ℓ + s - 1) / s), Nat.mod_lt _ hk_pos⟩
      have hr₁_char := (char_head_row_of_sub_lt hs hsl b₁ hbs₁ hb₁ hsub₁ r₁).mpr rfl
      have hsub₂ : b₂.tail / s - b₂.head / s < (2 * ℓ + s - 1) / s - 1 := by
        by_contra hnot
        have hpos₂ := (char_mid_row_of_sub_eq hs hsl b₂ hb₂ (by omega)).2.1
          ⟨(r₁.1 + ((2 * ℓ + s - 1) / s) - 1) % ((2 * ℓ + s - 1) / s), Nat.mod_lt _ hk_pos⟩
        rw [← hApp] at hpos₂; exact absurd hr₁_char.2 (Nat.ne_of_gt hpos₂)
      rw [hApp] at hr₁_char
      exact (char_head_row_of_sub_lt hs hsl b₂ hbs₂ hb₂ hsub₂ r₁).mp hr₁_char
    · have hmid₁ := char_mid_row_of_sub_eq hs hsl b₁ hb₁ (by omega)
      have hsub₂ : b₂.tail / s - b₂.head / s = (2 * ℓ + s - 1) / s - 1 := by
        by_contra hnot
        let r₂ : Fin ((2 * ℓ + s - 1) / s) :=
          ⟨(b₂.head / s) % ((2 * ℓ + s - 1) / s), Nat.mod_lt _ hk_pos⟩
        have hr₂_char := (char_head_row_of_sub_lt hs hsl b₂ hbs₂ hb₂ (by omega) r₂).mpr rfl
        have hpos₁ := hmid₁.2.1
          ⟨(r₂.1 + ((2 * ℓ + s - 1) / s) - 1) % ((2 * ℓ + s - 1) / s), Nat.mod_lt _ hk_pos⟩
        rw [hApp] at hpos₁; exact absurd hr₂_char.2 (Nat.ne_of_gt hpos₁)
      have hmid₂ := char_mid_row_of_sub_eq hs hsl b₂ hb₂ hsub₂
      let r_mid : Fin ((2 * ℓ + s - 1) / s) :=
        ⟨(b₁.head / s + 1) % ((2 * ℓ + s - 1) / s), Nat.mod_lt _ hk_pos⟩
      have hrmid_s : measApply (cyclicBlockMatrix n ℓ s) b₂.toVec r_mid = s := by
        rw [← hApp]; exact (hmid₁.2.2 r_mid).mpr rfl
      exact mod_eq_of_succ_mod_eq hk_pos ((hmid₂.2.2 r_mid).mp hrmid_s)
  have hhead_mod_s : b₁.head % s = b₂.head % s := by
    have hlt₁ := head_div_lt_tail_div_of_s_lt_length hs b₁ hbs₁
    have hlt₂ := head_div_lt_tail_div_of_s_lt_length hs b₂ hbs₂
    have h1 := measApply_cyclicBlockMatrix_eq_burstQuotCount hs hsl b₁ hb₁
      ⟨le_rfl, Nat.div_le_div_right b₁.head_le_tail⟩
    have h2 := measApply_cyclicBlockMatrix_eq_burstQuotCount hs hsl b₂ hb₂
      ⟨le_rfl, Nat.div_le_div_right b₂.head_le_tail⟩
    rw [burstQuotCount_head_of_lt hs b₁ hlt₁] at h1
    rw [burstQuotCount_head_of_lt hs b₂ hlt₂] at h2
    have hrow_eq :
        (⟨(b₁.head / s) % ((2 * ℓ + s - 1) / s), Nat.mod_lt _ hk_pos⟩ :
          Fin ((2 * ℓ + s - 1) / s)) =
          ⟨(b₂.head / s) % ((2 * ℓ + s - 1) / s), Nat.mod_lt _ hk_pos⟩ := Fin.ext hqh_mod
    have hsub_eq : s - b₁.head % s = s - b₂.head % s := by rw [← h1, ← h2, hApp, hrow_eq]
    have := Nat.mod_lt b₁.head hs; have := Nat.mod_lt b₂.head hs
    omega
  rw [mod_mul_eq_div_mod_mul_add_mod b₁.head _ s hk_pos hs,
    mod_mul_eq_div_mod_mul_add_mod b₂.head _ s hk_pos hs, hqh_mod, hhead_mod_s]

/-! ### Combined Colbourn Saturation Matrix and Theorem 7 -/

/-- The combined measurement matrix
$\mathbf{C} = [\mathbf{C}_1^\intercal, \mathbf{C}_2^\intercal, \mathbf{N}^\intercal]^\intercal$
of size $(\lceil \log_2 \lceil n / \ell \rceil \rceil + \lceil 2\ell / s \rceil +
\lceil \log_2(n) \rceil + 1) \times n$ for $B(n, \le \ell, (1, \dots, s))$ when
$0 < s < \ell \le n$. -/
def colbournSaturationMatrix (n ℓ s : ℕ) :
    Fin (Nat.clog 2 ((n + ℓ - 1) / ℓ) + ((2 * ℓ + s - 1) / s + (Nat.clog 2 n + 1))) →
      Fin n → ℕ :=
  vcat (colbournPhase1Matrix n ℓ) (vcat (cyclicBlockMatrix n ℓ s) (integerCodeMatrix n))

theorem isBinaryMatrix_colbournSaturationMatrix (n ℓ s : ℕ) :
    IsBinaryMatrix (colbournSaturationMatrix n ℓ s) :=
  (isBinaryMatrix_colbournPhase1Matrix n ℓ).vcat
    ((isBinaryMatrix_cyclicBlockMatrix n ℓ s).vcat (isBinaryMatrix_integerCodeMatrix n))

/-- For $0 < s < \ell \le n$, the combined Colbourn saturation matrix $\mathbf{C}$ solves the
bounded-length burst identification problem $B(n, \le \ell, (1, \dots, s))$ under the saturation
SQGT model. -/
theorem theorem_changes_colbourn_code {n ℓ s : ℕ} (hs : 0 < s) (hsl : s < ℓ) (hℓn : ℓ ≤ n) :
    SolvesBoundedBurst n ℓ
      (saturationThresholds s n (Nat.le_of_lt (Nat.lt_of_lt_of_le hsl hℓn)))
      (colbournSaturationMatrix n ℓ s) := by
  set hsn : s ≤ n := Nat.le_of_lt (Nat.lt_of_lt_of_le hsl hℓn)
  set T := saturationThresholds s n hsn
  refine ⟨isBinaryMatrix_colbournSaturationMatrix n ℓ s, fun b₁ b₂ hb₁ hb₂ hne hEq ↦ hne ?_⟩
  have hC₁ : measOutcome T (colbournPhase1Matrix n ℓ) b₁.toVec =
      measOutcome T (colbournPhase1Matrix n ℓ) b₂.toVec := by
    ext r
    have htop := congrFun hEq ⟨r.1, Nat.lt_add_right _ r.2⟩
    unfold colbournSaturationMatrix at htop
    rwa [measOutcome_vcat_top, measOutcome_vcat_top] at htop
  have hC₂₃ : measOutcome T (vcat (cyclicBlockMatrix n ℓ s) (integerCodeMatrix n)) b₁.toVec =
      measOutcome T (vcat (cyclicBlockMatrix n ℓ s) (integerCodeMatrix n)) b₂.toVec := by
    ext r
    have hbot := congrFun hEq ⟨Nat.clog 2 ((n + ℓ - 1) / ℓ) + r.1, Nat.add_lt_add_left r.2 _⟩
    unfold colbournSaturationMatrix at hbot
    rwa [measOutcome_vcat_bot, measOutcome_vcat_bot] at hbot
  have hC₂ : measOutcome T (cyclicBlockMatrix n ℓ s) b₁.toVec =
      measOutcome T (cyclicBlockMatrix n ℓ s) b₂.toVec := by
    ext r
    have htop := congrFun hC₂₃ ⟨r.1, Nat.lt_add_right _ r.2⟩
    rwa [measOutcome_vcat_top, measOutcome_vcat_top] at htop
  have hC₃ : measOutcome T (integerCodeMatrix n) b₁.toVec =
      measOutcome T (integerCodeMatrix n) b₂.toVec := by
    ext r
    have hbot := congrFun hC₂₃ ⟨(2 * ℓ + s - 1) / s + r.1, Nat.add_lt_add_left r.2 _⟩
    rwa [measOutcome_vcat_bot, measOutcome_vcat_bot] at hbot
  have hlen : b₁.length = b₂.length := by
    rw [← sum_measOutcome_cyclicBlockMatrix hs hsl hsn b₁ hb₁,
      ← sum_measOutcome_cyclicBlockMatrix hs hsl hsn b₂ hb₂, hC₂]
  by_cases hbs : b₁.length ≤ s
  · exact eq_of_measOutcome_integerCodeMatrix_eq hsn hbs (hlen ▸ hbs) hC₃
  · have hdist : burstDist b₁.head b₂.head < 2 * ℓ :=
      burstDist_head_lt_of_measOutcome_colbournPhase1Matrix_eq hs hsn hb₁ hb₂ hC₁
    have hmod :
        b₁.head % (((2 * ℓ + s - 1) / s) * s) = b₂.head % (((2 * ℓ + s - 1) / s) * s) :=
      head_mod_eq_of_measOutcome_cyclicBlockMatrix_eq hs hsl hsn hb₁ hb₂ (by omega) hC₂
    have hks : 2 * ℓ ≤ ((2 * ℓ + s - 1) / s) * s := two_mul_le_numCyclicBlocks_mul hs
    have hhead_eq : b₁.head = b₂.head := by
      by_contra hhead_ne
      rcases lt_or_gt_of_ne hhead_ne with hlt | hgt
      · have hadd := add_le_of_mod_eq_of_lt hmod hlt
        rw [burstDist_comm, burstDist_eq_sub_of_le (Nat.le_of_lt hlt)] at hdist; omega
      · have hadd := add_le_of_mod_eq_of_lt hmod.symm hgt
        rw [burstDist_eq_sub_of_le (Nat.le_of_lt hgt)] at hdist; omega
    have := b₁.head_add_length; have := b₂.head_add_length
    ext <;> omega

/-- For $0 < s < \ell \le n$, the optimal number of measurements for $B(n, \le \ell, (1, \dots, s))$
under the saturation SQGT model is at most
$\lceil \log_2 \lceil n / \ell \rceil \rceil + \lceil 2\ell / s \rceil +
\lceil \log_2(n) \rceil + 1$. -/
theorem minMeasBounded_saturation_le_of_lt {n ℓ s : ℕ} (hs : 0 < s) (hsl : s < ℓ) (hℓn : ℓ ≤ n) :
    minMeasBounded n ℓ
      (saturationThresholds s n (Nat.le_of_lt (Nat.lt_of_lt_of_le hsl hℓn))) ≤
      Nat.clog 2 ((n + ℓ - 1) / ℓ) + ((2 * ℓ + s - 1) / s + (Nat.clog 2 n + 1)) :=
  minMeasBounded_le_of_solves (theorem_changes_colbourn_code hs hsl hℓn)

private theorem ceil_div_le_half_succ {n ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (n + ℓ - 1) / ℓ ≤ (n + 1) / 2 := by
  set q := (n + 1) / 2
  have hdiv := (Nat.div_add_mod (n + 1) 2).symm
  have hmod : (n + 1) % 2 < 2 := Nat.mod_lt _ Nat.two_pos
  have hn_le : n ≤ 2 * q := by omega
  have hmul : 2 * q ≤ ℓ * q := Nat.mul_le_mul_right q hℓ
  have hnum : n + ℓ - 1 ≤ ℓ * q + (ℓ - 1) := by omega
  have hdiv_eq : (ℓ * q + (ℓ - 1)) / ℓ = q := by
    rw [Nat.mul_add_div (by omega : 0 < ℓ), Nat.div_eq_of_lt (by omega : ℓ - 1 < ℓ), add_zero]
  exact (Nat.div_le_div_right hnum).trans_eq hdiv_eq

theorem clog_ceil_div_le_log {n ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    Nat.clog 2 ((n + ℓ - 1) / ℓ) ≤ Nat.log 2 n := by
  have hpow : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two n
  have hpow2 : 2 ^ (Nat.log 2 n + 1) = 2 * 2 ^ Nat.log 2 n := by rw [pow_succ']
  have hhalf : (n + 1) / 2 ≤ 2 ^ Nat.log 2 n :=
    (Nat.div_le_iff_le_mul_add_pred Nat.two_pos).mpr (by omega)
  exact (Nat.clog_mono_right 2 (ceil_div_le_half_succ hℓ)).trans
    ((Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr hhalf)

private theorem clog_ceil_div_add_clog_succ_le {n ℓ : ℕ} (hn : 2 ≤ n) (hℓ : 2 ≤ ℓ) :
    Nat.clog 2 ((n + ℓ - 1) / ℓ) + (Nat.clog 2 n + 1) ≤ 2 * Nat.clog 2 n := by
  set k := Nat.log 2 n
  have hk_pow : 2 ^ k ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hk_lt : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two n
  have hk_pos : 1 ≤ k := (Nat.le_log_iff_pow_le Nat.one_lt_two (by omega)).mpr hn
  by_cases heq : n = 2 ^ k
  · have hclog_n : Nat.clog 2 n = k := by
      rw [heq]; exact Nat.clog_pow 2 k Nat.one_lt_two
    have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk_pos, pow_succ']
    have hhalf : (n + 1) / 2 ≤ 2 ^ (k - 1) := by
      rw [heq, h2k, Nat.mul_add_div Nat.two_pos]
      norm_num
    have hc1 : Nat.clog 2 ((n + ℓ - 1) / ℓ) ≤ k - 1 :=
      (Nat.clog_mono_right 2 (ceil_div_le_half_succ hℓ)).trans
        ((Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr hhalf)
    omega
  · have hk_lt_n : 2 ^ k < n := lt_of_le_of_ne hk_pow (Ne.symm heq)
    have hk_lt_clog : k < Nat.clog 2 n := (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr hk_lt_n
    have hc1 := clog_ceil_div_le_log (n := n) hℓ
    omega

/-- The row count of $\mathbf{C}$ is at most
$\lfloor 2\ell / s \rfloor + 2 \lceil \log_2(n) \rceil + 2$. -/
theorem colbournSaturationMatrix_rows_le_div_add {n ℓ s : ℕ} (hs : 0 < s) (hsl : s < ℓ) :
    Nat.clog 2 ((n + ℓ - 1) / ℓ) + ((2 * ℓ + s - 1) / s + (Nat.clog 2 n + 1)) ≤
      (2 * ℓ) / s + 2 * Nat.clog 2 n + 2 := by
  have hc1 : Nat.clog 2 ((n + ℓ - 1) / ℓ) ≤ Nat.clog 2 n :=
    (clog_ceil_div_le_log (by omega)).trans (Nat.log_le_clog 2 n)
  have hceil : (2 * ℓ + s - 1) / s ≤ (2 * ℓ) / s + 1 := by
    have h1 : 2 * ℓ + s - 1 ≤ s * ((2 * ℓ) / s + 1) + (s - 1) := by
      have hdiv := (Nat.div_add_mod (2 * ℓ) s).symm
      have hmod := Nat.mod_lt (2 * ℓ) hs
      have hmul : s * ((2 * ℓ) / s + 1) = s * ((2 * ℓ) / s) + s := by ring
      omega
    have h2 : (s * ((2 * ℓ) / s + 1) + (s - 1)) / s = (2 * ℓ) / s + 1 := by
      rw [Nat.mul_add_div hs, Nat.div_eq_of_lt (Nat.sub_lt hs Nat.one_pos), add_zero]
    exact (Nat.div_le_div_right h1).trans_eq h2
  omega

/-- For $0 < s < \ell \le n$, the optimal number of measurements for $B(n, \le \ell, (1, \dots, s))$
under the saturation SQGT model is at most
$\lfloor 2\ell / s \rfloor + 2 \lceil \log_2(n) \rceil + 3$. -/
theorem minMeasBounded_saturation_le_div_add_three
    {n ℓ s : ℕ} (hs : 0 < s) (hsl : s < ℓ) (hℓn : ℓ ≤ n) :
    minMeasBounded n ℓ
      (saturationThresholds s n (Nat.le_of_lt (Nat.lt_of_lt_of_le hsl hℓn))) ≤
      (2 * ℓ) / s + 2 * Nat.clog 2 n + 3 := by
  have h1 := minMeasBounded_saturation_le_of_lt hs hsl hℓn
  have h2 := colbournSaturationMatrix_rows_le_div_add (n := n) (ℓ := ℓ) hs hsl
  omega

/-- The row count of $\mathbf{C}$ is at most
$4 \max(\lceil \log_2(n) \rceil, \lceil \ell / s \rceil)$. -/
theorem colbournSaturationMatrix_rows_le_four_mul_max {n ℓ s : ℕ} (hs : 0 < s) (hsl : s < ℓ)
    (hℓn : ℓ ≤ n) :
    Nat.clog 2 ((n + ℓ - 1) / ℓ) + ((2 * ℓ + s - 1) / s + (Nat.clog 2 n + 1)) ≤
      4 * max (Nat.clog 2 n) ((ℓ + s - 1) / s) := by
  have hc13 := clog_ceil_div_add_clog_succ_le (n := n) (ℓ := ℓ) (by omega) (by omega)
  have hq : ℓ ≤ s * ((ℓ + s - 1) / s) := by
    have hdiv := Nat.div_add_mod (ℓ + s - 1) s
    have hmod := Nat.mod_lt (ℓ + s - 1) hs
    omega
  have h2q : (2 * ℓ + s - 1) / s ≤ 2 * ((ℓ + s - 1) / s) := by
    have h1 : 2 * ℓ + s - 1 ≤ s * (2 * ((ℓ + s - 1) / s)) + (s - 1) := by
      have hmul : s * (2 * ((ℓ + s - 1) / s)) = 2 * (s * ((ℓ + s - 1) / s)) := by ring
      omega
    have h2 : (s * (2 * ((ℓ + s - 1) / s)) + (s - 1)) / s = 2 * ((ℓ + s - 1) / s) := by
      rw [Nat.mul_add_div hs, Nat.div_eq_of_lt (Nat.sub_lt hs Nat.one_pos), add_zero]
    exact (Nat.div_le_div_right h1).trans_eq h2
  have hle1 : Nat.clog 2 n ≤ max (Nat.clog 2 n) ((ℓ + s - 1) / s) := le_max_left _ _
  have hle2 : (ℓ + s - 1) / s ≤ max (Nat.clog 2 n) ((ℓ + s - 1) / s) := le_max_right _ _
  omega

/-- For $0 < s < \ell \le n$, the optimal number of measurements for $B(n, \le \ell, (1, \dots, s))$
under the saturation SQGT model is at most
$4 \max(\lceil \log_2(n) \rceil, \lceil \ell / s \rceil)$. -/
theorem minMeasBounded_saturation_le_four_mul_max
    {n ℓ s : ℕ} (hs : 0 < s) (hsl : s < ℓ) (hℓn : ℓ ≤ n) :
    minMeasBounded n ℓ
      (saturationThresholds s n (Nat.le_of_lt (Nat.lt_of_lt_of_le hsl hℓn))) ≤
      4 * max (Nat.clog 2 n) ((ℓ + s - 1) / s) :=
  (minMeasBounded_saturation_le_of_lt hs hsl hℓn).trans
    (colbournSaturationMatrix_rows_le_four_mul_max hs hsl hℓn)

attribute [nolint defsWithUnderscore] indexMatrix allOnesRow integerCodeMatrix
  colbournPhase1Matrix cyclicBlockMatrix colbournSaturationMatrix

end Papers.arxiv_2304_01365
