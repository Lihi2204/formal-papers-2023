module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi-Qiang Chen,
   "The lower bound of weighted representation function", arXiv:2306.16025 (v1),
   https://arxiv.org/abs/2306.16025. Original paper copyright (c) 2023 Shi-Qiang Chen,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original author is implied. See README.md.
-/

public import Papers.arxiv_2306_16025.Defs

/-!
# Weighted Representation Balance Lemmas and Yang–Chen Partition Theorems

This module establishes the linearized complement-balance criterion for weighted representation
functions $R_{k_1, k_2}(A, n)$, the recurrence and $k$-adic block-alternation lemmas for subsets
$A \subseteq \mathbb{N}$ satisfying $R_{1, k}(A, n) = R_{1, k}(\mathbb{N} \setminus A, n)$ for all
$n \ge n_0$, and the existence and coprime nonexistence theorems of Yang and Chen:

1. **Linearized complement-balance identity
   (`Papers.arxiv_2306_16025.weightedRepCount_compl_add_sum_charNat`,
   `Papers.arxiv_2306_16025.weightedRepCount_eq_compl_iff_sum_charNat`)**: subtraction-free identity
   in $\mathbb{N}$ characterizing $R_{k_1, k_2}(A, n) = R_{k_1, k_2}(\mathbb{N} \setminus A, n)$
   via single-variable characteristic sums over `Papers.arxiv_2306_16025.weightedSolFinset`,
   together with sharpness at $n = 0$ (`Papers.arxiv_2306_16025.weightedRepCount_zero_ne_compl`).
2. **Recurrence characterization for $(1, k)$ weights
   (`Papers.arxiv_2306_16025.forall_weightedRepCount_one_eq_compl_iff`,
   `charNat_add_charNat_div_eq_one`)**: equivalence between eventual $(1, k)$
   complement balance on $[n_0, \infty)$ and initial-window balance on $[n_0, k + n_0)$ paired with
   the floor recurrence $\chi_A(n) + \chi_A(\lfloor n / k \rfloor) = 1$ for $n \ge k + n_0$.
3. **$k$-adic block parity and interval dichotomies
   (`Papers.arxiv_2306_16025.charNat_pow_mul_add_of_weightedRepCount_eq`,
   `Papers.arxiv_2306_16025.Icc_pow_mul_subset_or_subset_compl`,
   `Papers.arxiv_2306_16025.union_Icc_pow_mul_subset_or_subset_compl`,
   `Papers.arxiv_2306_16025.ncard_inter_pair_eq_one`)**: parity laws for $\chi_A(k^i n + j)$
   across $0 \le j < k^i$ above the threshold $T = \lfloor (n_0 + k) / k \rfloor + 1$, monochromatic
   $k$-adic block inclusions into $A$ or $A^c$, and the threshold pair dichotomy
   $|A \cap \{T, k T\}| = 1$ yielding positive prefix counts `1 ≤ A.natCount (k * T)` and
   `1 ≤ Aᶜ.natCount (k * T)`.
4. **Yang–Chen partition existence and coprime nonexistence (`Papers.arxiv_2306_16025.yangChenMem`,
   `Papers.arxiv_2306_16025.yangChenSet`,
   `Papers.arxiv_2306_16025.yangChenSet_weightedRepCount_eq_compl`,
   `Papers.arxiv_2306_16025.exists_weightedRepCount_one_eq_compl`,
   `Papers.arxiv_2306_16025.not_exists_weightedRepCount_eq_compl_of_coprime`)**: explicit
   construction of $A \subseteq \mathbb{N}$ with
   $R_{1, k}(A, n) = R_{1, k}(\mathbb{N} \setminus A, n)$ for all $n \ge 1$ when $k \ge 2$, and
   impossibility of eventual complement balance for coprime weights $2 \le k_1 < k_2$.

## Main declarations

- `Papers.arxiv_2306_16025.weightedRepCount_compl_add_sum_charNat`,
  `Papers.arxiv_2306_16025.weightedRepCount_eq_compl_iff_sum_charNat`,
  `Papers.arxiv_2306_16025.weightedRepCount_zero_ne_compl`: linearized complement-balance criterion
  and $n = 0$ obstruction.
- `Papers.arxiv_2306_16025.forall_weightedRepCount_one_eq_compl_iff`,
  `Papers.arxiv_2306_16025.charNat_add_charNat_div_eq_one`,
  `Papers.arxiv_2306_16025.mem_iff_div_notMem_of_weightedRepCount_eq`: initial-window plus
  floor-division recurrence characterization of eventual $(1, k)$ complement balance.
- `Papers.arxiv_2306_16025.charNat_pow_mul_add_of_weightedRepCount_eq`,
  `Papers.arxiv_2306_16025.charNat_add_pow_mul_add_eq_one_of_odd`,
  `Papers.arxiv_2306_16025.charNat_pow_mul_add_eq_of_even`: $k$-adic digit-block alternation and
  invariance laws for $\chi_A(k^i n + j)$.
- `Papers.arxiv_2306_16025.Icc_pow_mul_subset_or_subset_compl`,
  `Papers.arxiv_2306_16025.union_Icc_pow_mul_subset_or_subset_compl`,
  `Papers.arxiv_2306_16025.charNat_add_charNat_mul_eq_one`,
  `Papers.arxiv_2306_16025.ncard_inter_pair_eq_one`,
  `Papers.arxiv_2306_16025.one_le_natCount_mul`,
  `Papers.arxiv_2306_16025.one_le_compl_natCount_mul`,
  `Papers.arxiv_2306_16025.exists_le_and_insert_Icc_subset_or_subset_compl`: monochromatic
  block-inclusion corollaries and threshold prefix-count bounds.
- `Papers.arxiv_2306_16025.yangChenMem`, `Papers.arxiv_2306_16025.yangChenSet`,
  `Papers.arxiv_2306_16025.yangChenSet_weightedRepCount_eq_compl`,
  `Papers.arxiv_2306_16025.exists_weightedRepCount_one_eq_compl`: canonical $(1, k)$ balanced
  partition witness for $k \ge 2$ and $n \ge 1$.
- `Papers.arxiv_2306_16025.not_exists_weightedRepCount_eq_compl_of_coprime`: nonexistence of
  eventually balanced subsets for coprime weights $2 \le k_1 < k_2$.

## Source correspondence

Corresponds to Section 1 (`line 70`), Section 2 (Lemma 2.1, Lemma 2.2), and intermediate
block/threshold deductions in Section 3 of `main.tex` (`arXiv:2306.16025v1`):

- Section 1 (`line 70`, Yang–Chen coprime nonexistence for $k_2 > k_1 \ge 2$, $\gcd(k_1, k_2) = 1$):
  `Papers.arxiv_2306_16025.not_exists_weightedRepCount_eq_compl_of_coprime`
- Section 1 (`line 70`, Yang–Chen $(1, k)$ partition existence for $k \ge 2$ and $n \ge 1$):
  `Papers.arxiv_2306_16025.yangChenMem`, `Papers.arxiv_2306_16025.yangChenSet`,
  `Papers.arxiv_2306_16025.yangChenSet_weightedRepCount_eq_compl`,
  `Papers.arxiv_2306_16025.exists_weightedRepCount_one_eq_compl`
- Section 2 (Lemma 2.1, equations `(2.1)` and `(2.2)`):
  `Papers.arxiv_2306_16025.weightedRepCount_eq_compl_iff_sum_charNat`,
  `Papers.arxiv_2306_16025.forall_weightedRepCount_one_eq_compl_iff`,
  `Papers.arxiv_2306_16025.charNat_add_charNat_div_eq_one`
- Section 2 (Lemma 2.2, equation `(2.3)`):
  `Papers.arxiv_2306_16025.charNat_pow_mul_add_of_weightedRepCount_eq`,
  `Papers.arxiv_2306_16025.charNat_add_pow_mul_add_eq_one_of_odd`,
  `Papers.arxiv_2306_16025.charNat_pow_mul_add_eq_of_even`
- Section 3 (`lines 175, 193–195, 200–203`, monochromatic blocks and $|A \cap \{T, k T\}| = 1$):
  `Papers.arxiv_2306_16025.Icc_pow_mul_subset_or_subset_compl`,
  `Papers.arxiv_2306_16025.union_Icc_pow_mul_subset_or_subset_compl`,
  `Papers.arxiv_2306_16025.ncard_inter_pair_eq_one`,
  `Papers.arxiv_2306_16025.one_le_natCount_mul`,
  `Papers.arxiv_2306_16025.one_le_compl_natCount_mul`,
  `Papers.arxiv_2306_16025.exists_le_and_insert_Icc_subset_or_subset_compl`
-/

@[expose] public section

namespace Papers.arxiv_2306_16025

open Set

/-! ### 1. Linearized complement-balance identity and $(1, k)$ step recurrences -/

section BalanceIdentity

/-- Subtraction-free linear identity relating `Aᶜ.weightedRepCount k₁ k₂ n` and
`A.weightedRepCount k₁ k₂ n` via single-coordinate `Set.charNat` sums over
`Set.weightedSolFinset k₁ k₂ n` for positive weights `1 ≤ k₁` and `1 ≤ k₂`. -/
theorem weightedRepCount_compl_add_sum_charNat {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (A : Set ℕ) (n : ℕ) :
    weightedRepCount Aᶜ k₁ k₂ n +
        (∑ p ∈ weightedSolFinset k₁ k₂ n, charNat A p.1) +
        (∑ p ∈ weightedSolFinset k₁ k₂ n, charNat A p.2) =
      (∑ _ ∈ weightedSolFinset k₁ k₂ n, 1) + weightedRepCount A k₁ k₂ n := by
  rw [weightedRepCount_eq_sum_charNat hk₁ hk₂ n, weightedRepCount_eq_sum_charNat hk₁ hk₂ n,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ ↦ charNat_compl_mul_charNat_compl_add A p.1 p.2

/-- For positive weights `1 ≤ k₁` and `1 ≤ k₂`, `weightedRepCount A k₁ k₂ n` equals
`weightedRepCount Aᶜ k₁ k₂ n` if and only if the total number of nonnegative integer solutions to
`k₁ * a₁ + k₂ * a₂ = n` equals the sum of first-coordinate and second-coordinate `charNat`
values over `weightedSolFinset k₁ k₂ n`. -/
theorem weightedRepCount_eq_compl_iff_sum_charNat {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    {A : Set ℕ} {n : ℕ} :
    weightedRepCount A k₁ k₂ n = weightedRepCount Aᶜ k₁ k₂ n ↔
      ∑ _ ∈ weightedSolFinset k₁ k₂ n, 1 =
        (∑ p ∈ weightedSolFinset k₁ k₂ n, charNat A p.1) +
          (∑ p ∈ weightedSolFinset k₁ k₂ n, charNat A p.2) := by
  have h := weightedRepCount_compl_add_sum_charNat hk₁ hk₂ A n
  omega

/-- For positive weights `1 ≤ k₁` and `1 ≤ k₂`, no subset `A ⊆ ℕ` satisfies
`weightedRepCount A k₁ k₂ 0 = weightedRepCount Aᶜ k₁ k₂ 0`. -/
theorem weightedRepCount_zero_ne_compl {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (A : Set ℕ) :
    weightedRepCount A k₁ k₂ 0 ≠ weightedRepCount Aᶜ k₁ k₂ 0 := by
  intro heq
  have hsum := (weightedRepCount_eq_compl_iff_sum_charNat hk₁ hk₂).mp heq
  have hsol : weightedSolFinset k₁ k₂ 0 = {(0, 0)} := by
    ext ⟨a₁, a₂⟩
    simp only [mem_weightedSolFinset hk₁ hk₂, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · intro h
      have h1 : a₁ ≤ k₁ * a₁ := Nat.le_mul_of_pos_left a₁ hk₁
      have h2 : a₂ ≤ k₂ * a₂ := Nat.le_mul_of_pos_left a₂ hk₂
      omega
    · rintro ⟨rfl, rfl⟩
      simp
  rw [hsol, Finset.sum_singleton, Finset.sum_singleton, Finset.sum_singleton] at hsum
  dsimp only at hsum
  omega

private lemma Iic_eq_range (q : ℕ) : Finset.Iic q = Finset.range (q + 1) := by
  ext x
  simp

private lemma sum_weightedSolFinset_one_const_add {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    ∑ _ ∈ weightedSolFinset 1 k (m + k), 1 =
      (∑ _ ∈ weightedSolFinset 1 k m, 1) + 1 := by
  rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.sum_const, smul_eq_mul, mul_one,
    card_weightedSolFinset_one hk (m + k), card_weightedSolFinset_one hk m,
    Nat.add_div_right m hk]

private lemma sum_weightedSolFinset_one_fst_add {k : ℕ} (hk : 1 ≤ k) (A : Set ℕ) (m : ℕ) :
    ∑ p ∈ weightedSolFinset 1 k (m + k), charNat A p.1 =
      (∑ p ∈ weightedSolFinset 1 k m, charNat A p.1) + charNat A (m + k) := by
  rw [sum_weightedSolFinset_one hk (m + k), sum_weightedSolFinset_one hk m,
    Nat.add_div_right m hk, Iic_eq_range (m / k + 1), Iic_eq_range (m / k),
    Finset.sum_range_succ']
  simp only [mul_zero, Nat.sub_zero]
  congr 1
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hsub : m + k - k * (b + 1) = m - k * b := by
    rw [mul_add, mul_one]
    omega
  rw [hsub]

private lemma sum_weightedSolFinset_one_snd_add {k : ℕ} (hk : 1 ≤ k) (A : Set ℕ) (m : ℕ) :
    ∑ p ∈ weightedSolFinset 1 k (m + k), charNat A p.2 =
      (∑ p ∈ weightedSolFinset 1 k m, charNat A p.2) + charNat A ((m + k) / k) := by
  rw [sum_weightedSolFinset_one hk (m + k), sum_weightedSolFinset_one hk m,
    Nat.add_div_right m hk, Iic_eq_range (m / k + 1), Iic_eq_range (m / k),
    Finset.sum_range_succ]

/-- For `2 ≤ k` and `A ⊆ ℕ`, `weightedRepCount A 1 k n = weightedRepCount Aᶜ 1 k n` holds for all
`n ≥ n₀` if and only if the linearized solution-sum equation holds on the initial window
`n₀ ≤ n < k + n₀` and `charNat A n + charNat A (n / k) = 1` holds for all `n ≥ k + n₀`. -/
theorem forall_weightedRepCount_one_eq_compl_iff {k n₀ : ℕ} (hk : 2 ≤ k) {A : Set ℕ} :
    (∀ n ≥ n₀, weightedRepCount A 1 k n = weightedRepCount Aᶜ 1 k n) ↔
      (∀ n, n₀ ≤ n → n < k + n₀ →
        ∑ _ ∈ weightedSolFinset 1 k n, 1 =
          (∑ p ∈ weightedSolFinset 1 k n, charNat A p.1) +
            (∑ p ∈ weightedSolFinset 1 k n, charNat A p.2)) ∧
        ∀ n ≥ k + n₀, charNat A n + charNat A (n / k) = 1 := by
  have hk₁ : 1 ≤ k := Nat.one_le_of_lt hk
  constructor
  · intro hA
    refine ⟨fun n hn₀ _ ↦ (weightedRepCount_eq_compl_iff_sum_charNat le_rfl hk₁).mp (hA n hn₀),
      fun n hn ↦ ?_⟩
    have hm₀ : n₀ ≤ n - k := by omega
    have hnk : n - k + k = n := by omega
    have hprev := (weightedRepCount_eq_compl_iff_sum_charNat le_rfl hk₁).mp (hA (n - k) hm₀)
    have hcurr := (weightedRepCount_eq_compl_iff_sum_charNat le_rfl hk₁).mp (hA n (by omega))
    rw [← hnk, sum_weightedSolFinset_one_const_add hk₁ (n - k),
      sum_weightedSolFinset_one_fst_add hk₁ A (n - k),
      sum_weightedSolFinset_one_snd_add hk₁ A (n - k), hnk] at hcurr
    omega
  · rintro ⟨hinit, hrec⟩ n hn₀
    rw [weightedRepCount_eq_compl_iff_sum_charNat le_rfl hk₁]
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hlt : n < k + n₀
      · exact hinit n hn₀ hlt
      · have hm_lt : n - k < n := by omega
        have hm₀ : n₀ ≤ n - k := by omega
        have hnk : n - k + k = n := by omega
        have hprev := ih (n - k) hm_lt hm₀
        have hstep := hrec n (by omega)
        rw [← hnk, sum_weightedSolFinset_one_const_add hk₁ (n - k),
          sum_weightedSolFinset_one_fst_add hk₁ A (n - k),
          sum_weightedSolFinset_one_snd_add hk₁ A (n - k), hnk]
        omega

/-- If `2 ≤ k` and `weightedRepCount A 1 k m = weightedRepCount Aᶜ 1 k m` for all `m ≥ n₀`, then
`charNat A n + charNat A (n / k) = 1` for every `n ≥ k + n₀`. -/
theorem charNat_add_charNat_div_eq_one {k n₀ : ℕ} (hk : 2 ≤ k) {A : Set ℕ}
    (hA : ∀ m ≥ n₀, weightedRepCount A 1 k m = weightedRepCount Aᶜ 1 k m) {n : ℕ}
    (hn : k + n₀ ≤ n) :
    charNat A n + charNat A (n / k) = 1 :=
  ((forall_weightedRepCount_one_eq_compl_iff hk).mp hA).2 n hn

/-- If `2 ≤ k` and `weightedRepCount A 1 k m = weightedRepCount Aᶜ 1 k m` for all `m ≥ n₀`, then
`n ∈ A ↔ n / k ∉ A` for every `n ≥ k + n₀`. -/
theorem mem_iff_div_notMem_of_weightedRepCount_eq {k n₀ : ℕ} (hk : 2 ≤ k) {A : Set ℕ}
    (hA : ∀ m ≥ n₀, weightedRepCount A 1 k m = weightedRepCount Aᶜ 1 k m) {n : ℕ}
    (hn : k + n₀ ≤ n) :
    n ∈ A ↔ n / k ∉ A := by
  have hsum := charNat_add_charNat_div_eq_one hk hA hn
  by_cases hdiv : n / k ∈ A
  · rw [charNat_of_mem hdiv] at hsum
    have h0 : charNat A n = 0 := by omega
    simp [charNat_eq_zero_iff.mp h0, hdiv]
  · rw [charNat_of_notMem hdiv] at hsum
    have h1 : charNat A n = 1 := by omega
    simp [charNat_eq_one_iff.mp h1, hdiv]

end BalanceIdentity

/-! ### 2. $k$-adic block parity laws and monochromatic interval dichotomies -/

section BlockParity

private lemma charNat_mul_add_step {k n₀ : ℕ} (hk : 2 ≤ k) {A : Set ℕ}
    (hA : ∀ m ≥ n₀, weightedRepCount A 1 k m = weightedRepCount Aᶜ 1 k m)
    {m u : ℕ} (hm : (n₀ + k) / k + 1 ≤ m) (hu : u < k) :
    charNat A (k * m + u) + charNat A m = 1 := by
  have hk_pos : 0 < k := by omega
  have hmod : (n₀ + k) % k < k := Nat.mod_lt (n₀ + k) hk_pos
  have hdiv : k * ((n₀ + k) / k) + (n₀ + k) % k = n₀ + k := Nat.div_add_mod (n₀ + k) k
  have hkm : k * ((n₀ + k) / k + 1) ≤ k * m := Nat.mul_le_mul_left k hm
  have hge : k + n₀ ≤ k * m + u := by
    rw [mul_add, mul_one] at hkm
    omega
  have hquot : (k * m + u) / k = m := by
    rw [show k * m + u = u + m * k by ring, Nat.add_mul_div_right u m hk_pos,
      Nat.div_eq_of_lt hu, zero_add]
  have h := charNat_add_charNat_div_eq_one hk hA hge
  rwa [hquot] at h

/-- If `2 ≤ k` and `weightedRepCount A 1 k m = weightedRepCount Aᶜ 1 k m` holds for all `m ≥ n₀`,
then for every `n ≥ (n₀ + k) / k + 1`, exponent `i : ℕ`, and digit offset `j < k ^ i`,
`charNat A n + charNat A (k ^ i * n + j) = 1` when `i` is odd and
`charNat A n = charNat A (k ^ i * n + j)` when `i` is even. -/
theorem charNat_pow_mul_add_of_weightedRepCount_eq {k n₀ : ℕ} (hk : 2 ≤ k) {A : Set ℕ}
    (hA : ∀ m ≥ n₀, weightedRepCount A 1 k m = weightedRepCount Aᶜ 1 k m)
    {n : ℕ} (hn : (n₀ + k) / k + 1 ≤ n) (i : ℕ) {j : ℕ} (hj : j < k ^ i) :
    (Odd i → charNat A n + charNat A (k ^ i * n + j) = 1) ∧
      (Even i → charNat A n = charNat A (k ^ i * n + j)) := by
  induction i generalizing j with
  | zero =>
    have hj0 : j = 0 := by
      simp only [pow_zero] at hj
      omega
    subst hj0
    refine ⟨fun ⟨c, hc⟩ ↦ by omega, fun _ ↦ ?_⟩
    simp
  | succ s ih =>
    have hk_pos : 0 < k := by omega
    let q := j / k
    let u := j % k
    have hu : u < k := Nat.mod_lt j hk_pos
    have hqu : k * q + u = j := Nat.div_add_mod j k
    have hq : q < k ^ s := by
      by_contra hge
      have hle : k * k ^ s ≤ k * q := Nat.mul_le_mul_left k (Nat.le_of_not_lt hge)
      have hj_lt : j < k * k ^ s := by
        rwa [pow_succ'] at hj
      omega
    have hm : (n₀ + k) / k + 1 ≤ k ^ s * n + q :=
      le_trans hn (le_trans (Nat.le_mul_of_pos_left n (Nat.one_le_pow s k hk_pos))
        (Nat.le_add_right _ _))
    have hstep := charNat_mul_add_step hk hA hm hu
    have hrew : k ^ (s + 1) * n + j = k * (k ^ s * n + q) + u := by
      rw [pow_succ', ← hqu]
      ring
    rw [hrew]
    constructor
    · rintro ⟨c, hc⟩
      have he : Even s := ⟨c, by omega⟩
      have hprev := (ih hq).2 he
      omega
    · rintro ⟨c, hc⟩
      have ho : Odd s := ⟨c - 1, by omega⟩
      have hprev := (ih hq).1 ho
      omega

/-- Odd-exponent projection: if `2 ≤ k`, eventual `(1, k)` complement balance holds from `n₀`,
`n ≥ (n₀ + k) / k + 1`, `i` is odd, and `j < k ^ i`, then
`charNat A n + charNat A (k ^ i * n + j) = 1`. -/
theorem charNat_add_pow_mul_add_eq_one_of_odd {k n₀ : ℕ} (hk : 2 ≤ k) {A : Set ℕ}
    (hA : ∀ m ≥ n₀, weightedRepCount A 1 k m = weightedRepCount Aᶜ 1 k m)
    {n : ℕ} (hn : (n₀ + k) / k + 1 ≤ n) {i : ℕ} (hi : Odd i) {j : ℕ} (hj : j < k ^ i) :
    charNat A n + charNat A (k ^ i * n + j) = 1 :=
  (charNat_pow_mul_add_of_weightedRepCount_eq hk hA hn i hj).1 hi

/-- Even-exponent projection: if `2 ≤ k`, eventual `(1, k)` complement balance holds from `n₀`,
`n ≥ (n₀ + k) / k + 1`, `i` is even, and `j < k ^ i`, then
`charNat A n = charNat A (k ^ i * n + j)`. -/
theorem charNat_pow_mul_add_eq_of_even {k n₀ : ℕ} (hk : 2 ≤ k) {A : Set ℕ}
    (hA : ∀ m ≥ n₀, weightedRepCount A 1 k m = weightedRepCount Aᶜ 1 k m)
    {n : ℕ} (hn : (n₀ + k) / k + 1 ≤ n) {i : ℕ} (hi : Even i) {j : ℕ} (hj : j < k ^ i) :
    charNat A n = charNat A (k ^ i * n + j) :=
  (charNat_pow_mul_add_of_weightedRepCount_eq hk hA hn i hj).2 hi

private lemma Icc_pow_mul_subset_of_even {k n₀ : ℕ} (hk : 2 ≤ k) {A : Set ℕ}
    (hA : ∀ m ≥ n₀, weightedRepCount A 1 k m = weightedRepCount Aᶜ 1 k m)
    {n : ℕ} (hn : (n₀ + k) / k + 1 ≤ n) {i : ℕ} (hi : Even i) :
    (n ∈ A → Set.Icc (k ^ i * n) (k ^ i * n + k ^ i - 1) ⊆ A) ∧
      (n ∉ A → Set.Icc (k ^ i * n) (k ^ i * n + k ^ i - 1) ⊆ Aᶜ) := by
  have hpow : 1 ≤ k ^ i := Nat.one_le_pow i k (by omega)
  constructor
  · intro hnA x ⟨hx₁, hx₂⟩
    have hj : x - k ^ i * n < k ^ i := by omega
    have heq := charNat_pow_mul_add_eq_of_even hk hA hn hi hj
    rw [show k ^ i * n + (x - k ^ i * n) = x by omega, charNat_of_mem hnA] at heq
    exact charNat_eq_one_iff.mp heq.symm
  · intro hnA x ⟨hx₁, hx₂⟩
    have hj : x - k ^ i * n < k ^ i := by omega
    have heq := charNat_pow_mul_add_eq_of_even hk hA hn hi hj
    rw [show k ^ i * n + (x - k ^ i * n) = x by omega, charNat_of_notMem hnA] at heq
    exact Set.mem_compl (charNat_eq_zero_iff.mp heq.symm)

private lemma Icc_pow_mul_subset_of_odd {k n₀ : ℕ} (hk : 2 ≤ k) {A : Set ℕ}
    (hA : ∀ m ≥ n₀, weightedRepCount A 1 k m = weightedRepCount Aᶜ 1 k m)
    {n : ℕ} (hn : (n₀ + k) / k + 1 ≤ n) {i : ℕ} (hi : Odd i) :
    (n ∈ A → Set.Icc (k ^ i * n) (k ^ i * n + k ^ i - 1) ⊆ Aᶜ) ∧
      (n ∉ A → Set.Icc (k ^ i * n) (k ^ i * n + k ^ i - 1) ⊆ A) := by
  have hpow : 1 ≤ k ^ i := Nat.one_le_pow i k (by omega)
  constructor
  · intro hnA x ⟨hx₁, hx₂⟩
    have hj : x - k ^ i * n < k ^ i := by omega
    have hsum := charNat_add_pow_mul_add_eq_one_of_odd hk hA hn hi hj
    rw [show k ^ i * n + (x - k ^ i * n) = x by omega, charNat_of_mem hnA] at hsum
    exact Set.mem_compl (charNat_eq_zero_iff.mp (by omega))
  · intro hnA x ⟨hx₁, hx₂⟩
    have hj : x - k ^ i * n < k ^ i := by omega
    have hsum := charNat_add_pow_mul_add_eq_one_of_odd hk hA hn hi hj
    rw [show k ^ i * n + (x - k ^ i * n) = x by omega, charNat_of_notMem hnA] at hsum
    exact charNat_eq_one_iff.mp (by omega)

/-- For `2 ≤ k`, eventual `(1, k)` complement balance from `n₀`, `n ≥ (n₀ + k) / k + 1`, and any
`i : ℕ`, the $k$-adic block `Set.Icc (k ^ i * n) (k ^ i * n + k ^ i - 1)` is contained wholly in
`A` or wholly in `Aᶜ`. -/
theorem Icc_pow_mul_subset_or_subset_compl {k n₀ : ℕ} (hk : 2 ≤ k) {A : Set ℕ}
    (hA : ∀ m ≥ n₀, weightedRepCount A 1 k m = weightedRepCount Aᶜ 1 k m)
    {n : ℕ} (hn : (n₀ + k) / k + 1 ≤ n) (i : ℕ) :
    Set.Icc (k ^ i * n) (k ^ i * n + k ^ i - 1) ⊆ A ∨
      Set.Icc (k ^ i * n) (k ^ i * n + k ^ i - 1) ⊆ Aᶜ := by
  rcases Nat.even_or_odd i with hi | hi
  · by_cases hnA : n ∈ A
    · exact Or.inl ((Icc_pow_mul_subset_of_even hk hA hn hi).1 hnA)
    · exact Or.inr ((Icc_pow_mul_subset_of_even hk hA hn hi).2 hnA)
  · by_cases hnA : n ∈ A
    · exact Or.inr ((Icc_pow_mul_subset_of_odd hk hA hn hi).1 hnA)
    · exact Or.inl ((Icc_pow_mul_subset_of_odd hk hA hn hi).2 hnA)

/-- For `2 ≤ k`, eventual `(1, k)` complement balance from `n₀`, `t ≥ (n₀ + k) / k + 1`, any
`i : ℕ`, and odd `j : ℕ`, the union of $k$-adic blocks at exponents `i + j - 1` and `i` above `t`
is contained wholly in `A` or wholly in `Aᶜ`. -/
theorem union_Icc_pow_mul_subset_or_subset_compl {k n₀ : ℕ} (hk : 2 ≤ k) {A : Set ℕ}
    (hA : ∀ m ≥ n₀, weightedRepCount A 1 k m = weightedRepCount Aᶜ 1 k m)
    {t : ℕ} (ht : (n₀ + k) / k + 1 ≤ t) (i : ℕ) {j : ℕ} (hj : Odd j) :
    Set.Icc (k ^ (i + j - 1) * t) (k ^ (i + j - 1) * t + k ^ (i + j - 1) - 1) ∪
        Set.Icc (k ^ i * t) (k ^ i * t + k ^ i - 1) ⊆ A ∨
      Set.Icc (k ^ (i + j - 1) * t) (k ^ (i + j - 1) * t + k ^ (i + j - 1) - 1) ∪
        Set.Icc (k ^ i * t) (k ^ i * t + k ^ i - 1) ⊆ Aᶜ := by
  rcases hj with ⟨c, rfl⟩
  rcases Nat.even_or_odd i with ⟨d, rfl⟩ | ⟨d, rfl⟩
  · have he₁ : Even (d + d + (2 * c + 1) - 1) := ⟨d + c, by omega⟩
    have he₂ : Even (d + d) := ⟨d, rfl⟩
    by_cases htA : t ∈ A
    · exact Or.inl (Set.union_subset ((Icc_pow_mul_subset_of_even hk hA ht he₁).1 htA)
        ((Icc_pow_mul_subset_of_even hk hA ht he₂).1 htA))
    · exact Or.inr (Set.union_subset ((Icc_pow_mul_subset_of_even hk hA ht he₁).2 htA)
        ((Icc_pow_mul_subset_of_even hk hA ht he₂).2 htA))
  · have ho₁ : Odd (2 * d + 1 + (2 * c + 1) - 1) := ⟨d + c, by omega⟩
    have ho₂ : Odd (2 * d + 1) := ⟨d, rfl⟩
    by_cases htA : t ∈ A
    · exact Or.inr (Set.union_subset ((Icc_pow_mul_subset_of_odd hk hA ht ho₁).1 htA)
        ((Icc_pow_mul_subset_of_odd hk hA ht ho₂).1 htA))
    · exact Or.inl (Set.union_subset ((Icc_pow_mul_subset_of_odd hk hA ht ho₁).2 htA)
        ((Icc_pow_mul_subset_of_odd hk hA ht ho₂).2 htA))

/-- For `2 ≤ k`, eventual `(1, k)` complement balance from `n₀`, and `T ≥ (n₀ + k) / k + 1`,
exactly one of `T` and `k * T` belongs to `A`, expressed as
`charNat A T + charNat A (k * T) = 1`. -/
theorem charNat_add_charNat_mul_eq_one {k n₀ : ℕ} (hk : 2 ≤ k) {A : Set ℕ}
    (hA : ∀ m ≥ n₀, weightedRepCount A 1 k m = weightedRepCount Aᶜ 1 k m)
    {T : ℕ} (hT : (n₀ + k) / k + 1 ≤ T) :
    charNat A T + charNat A (k * T) = 1 := by
  have h := charNat_add_pow_mul_add_eq_one_of_odd hk hA hT (i := 1) ⟨0, rfl⟩
    (j := 0) (by simp; omega)
  simpa using h

/-- For `2 ≤ k`, eventual `(1, k)` complement balance from `n₀`, and `T ≥ (n₀ + k) / k + 1`, the
intersection `A ∩ {T, k * T}` has cardinality `1`. -/
theorem ncard_inter_pair_eq_one {k n₀ : ℕ} (hk : 2 ≤ k) {A : Set ℕ}
    (hA : ∀ m ≥ n₀, weightedRepCount A 1 k m = weightedRepCount Aᶜ 1 k m)
    {T : ℕ} (hT : (n₀ + k) / k + 1 ≤ T) :
    (A ∩ {T, k * T}).ncard = 1 := by
  have hsum := charNat_add_charNat_mul_eq_one hk hA hT
  by_cases hTA : T ∈ A
  · rw [charNat_of_mem hTA] at hsum
    have hkTA : k * T ∉ A := charNat_eq_zero_iff.mp (by omega)
    have hinter : A ∩ {T, k * T} = {T} := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨hxA, hx⟩ ↦ hx.elim id fun hxk ↦ (hkTA (hxk ▸ hxA)).elim,
        fun hx ↦ ⟨hx ▸ hTA, Or.inl hx⟩⟩
    rw [hinter, Set.ncard_singleton]
  · rw [charNat_of_notMem hTA] at hsum
    have hkTA : k * T ∈ A := charNat_eq_one_iff.mp (by omega)
    have hinter : A ∩ {T, k * T} = {k * T} := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨hxA, hx⟩ ↦ hx.elim (fun hxT ↦ (hTA (hxT ▸ hxA)).elim) id,
        fun hx ↦ ⟨hx ▸ hkTA, Or.inr hx⟩⟩
    rw [hinter, Set.ncard_singleton]

/-- For `2 ≤ k`, eventual `(1, k)` complement balance from `n₀`, and `T ≥ (n₀ + k) / k + 1`, the
prefix count `A.natCount (k * T)` is at least `1`. -/
theorem one_le_natCount_mul {k n₀ : ℕ} (hk : 2 ≤ k) {A : Set ℕ}
    (hA : ∀ m ≥ n₀, weightedRepCount A 1 k m = weightedRepCount Aᶜ 1 k m)
    {T : ℕ} (hT : (n₀ + k) / k + 1 ≤ T) :
    1 ≤ A.natCount (k * T) := by
  have hsum := charNat_add_charNat_mul_eq_one hk hA hT
  have hT_le : T ≤ k * T := Nat.le_mul_of_pos_left T (by omega)
  by_cases hTA : T ∈ A
  · exact natCount_pos_of_mem_le hTA hT_le
  · rw [charNat_of_notMem hTA] at hsum
    exact natCount_pos_of_mem_le (charNat_eq_one_iff.mp (by omega)) le_rfl

/-- For `2 ≤ k`, eventual `(1, k)` complement balance from `n₀`, and `T ≥ (n₀ + k) / k + 1`, the
complement prefix count `Aᶜ.natCount (k * T)` is at least `1`. -/
theorem one_le_compl_natCount_mul {k n₀ : ℕ} (hk : 2 ≤ k) {A : Set ℕ}
    (hA : ∀ m ≥ n₀, weightedRepCount A 1 k m = weightedRepCount Aᶜ 1 k m)
    {T : ℕ} (hT : (n₀ + k) / k + 1 ≤ T) :
    1 ≤ Aᶜ.natCount (k * T) := by
  have hsum := charNat_add_charNat_mul_eq_one hk hA hT
  have hT_le : T ≤ k * T := Nat.le_mul_of_pos_left T (by omega)
  by_cases hTA : T ∈ A
  · rw [charNat_of_mem hTA] at hsum
    have hkTA : k * T ∈ Aᶜ := Set.mem_compl (charNat_eq_zero_iff.mp (by omega))
    exact natCount_pos_of_mem_le hkTA le_rfl
  · exact natCount_pos_of_mem_le (Set.mem_compl hTA) hT_le

/-- For `2 ≤ k`, eventual `(1, k)` complement balance from `n₀`, `T ≥ (n₀ + k) / k + 1`,
`m ≥ (n₀ + k) / k + 1`, and `i : ℕ`, there exists an element `a ≤ k * T` lying in the same side
(`A` or `Aᶜ`) as the entire block `Set.Icc (k ^ i * m) (k ^ i * m + k ^ i - 1)`. -/
theorem exists_le_and_insert_Icc_subset_or_subset_compl {k n₀ : ℕ} (hk : 2 ≤ k) {A : Set ℕ}
    (hA : ∀ m ≥ n₀, weightedRepCount A 1 k m = weightedRepCount Aᶜ 1 k m)
    {T : ℕ} (hT : (n₀ + k) / k + 1 ≤ T) {m : ℕ} (hm : (n₀ + k) / k + 1 ≤ m) (i : ℕ) :
    ∃ a ≤ k * T,
      insert a (Set.Icc (k ^ i * m) (k ^ i * m + k ^ i - 1)) ⊆ A ∨
        insert a (Set.Icc (k ^ i * m) (k ^ i * m + k ^ i - 1)) ⊆ Aᶜ := by
  rcases Icc_pow_mul_subset_or_subset_compl hk hA hm i with hsub | hsub
  · obtain ⟨a, haA, ha_le⟩ := natCount_pos_iff.mp (one_le_natCount_mul hk hA hT)
    exact ⟨a, ha_le, Or.inl (Set.insert_subset haA hsub)⟩
  · obtain ⟨a, haAc, ha_le⟩ := natCount_pos_iff.mp (one_le_compl_natCount_mul hk hA hT)
    exact ⟨a, ha_le, Or.inr (Set.insert_subset haAc hsub)⟩

end BlockParity

/-! ### 3. Yang–Chen $(1, k)$ partition witness and intended-domain non-vacuity -/

section YangChenExistence

/-- Boolean membership recurrence for the canonical `(1, k)` complement-balanced subset of `ℕ`:
for `2 ≤ k`, `0` maps to `false`, `[1, k]` maps to `true`, and `n ≥ k + 1` maps to
`!yangChenMem k (n / k)` (defaulting to `false` when `k < 2`). -/
def yangChenMem (k n : ℕ) : Bool :=
  if 2 ≤ k then
    if n = 0 then
      false
    else if n ≤ k then
      true
    else
      !yangChenMem k (n / k)
  else
    false
termination_by n
decreasing_by
  exact Nat.div_lt_self (by omega) (by omega)

/-- One-step recursive unfolding of `Set.yangChenMem`. -/
theorem yangChenMem_def (k n : ℕ) :
    yangChenMem k n =
      if 2 ≤ k then
        if n = 0 then false else if n ≤ k then true else !yangChenMem k (n / k)
      else
        false :=
  yangChenMem.eq_1 k n

@[simp, grind =]
theorem yangChenMem_zero (k : ℕ) : yangChenMem k 0 = false := by
  rw [yangChenMem_def]
  simp

/-- For `2 ≤ k` and `1 ≤ n ≤ k`, `yangChenMem k n` evaluates to `true`. -/
theorem yangChenMem_of_le {k n : ℕ} (hk : 2 ≤ k) (hn₁ : 1 ≤ n) (hn₂ : n ≤ k) :
    yangChenMem k n = true := by
  have hn0 : n ≠ 0 := by omega
  rw [yangChenMem_def]
  simp [hk, hn0, hn₂]

/-- For `2 ≤ k` and `k + 1 ≤ n`, `yangChenMem k n` negates `yangChenMem k (n / k)`. -/
theorem yangChenMem_of_gt {k n : ℕ} (hk : 2 ≤ k) (hn : k + 1 ≤ n) :
    yangChenMem k n = !yangChenMem k (n / k) := by
  have hn0 : n ≠ 0 := by omega
  have hnk : ¬ n ≤ k := by omega
  rw [yangChenMem_def]
  simp [hk, hn0, hnk]

/-- For degenerate weights `k < 2`, `yangChenMem k n` is identically `false`. -/
theorem yangChenMem_of_lt_two {k : ℕ} (hk : k < 2) (n : ℕ) :
    yangChenMem k n = false := by
  have hnk : ¬ 2 ≤ k := by omega
  rw [yangChenMem_def]
  simp [hnk]

/-- Canonical subset `A ⊆ ℕ` satisfying `A.weightedRepCount 1 k n = Aᶜ.weightedRepCount 1 k n`
for every `2 ≤ k` and `n ≥ 1`, defined by `0 ∉ A`, `[1, k] ⊆ A`, and
`n ∈ A ↔ n / k ∉ A` for `n ≥ k + 1`. -/
def yangChenSet (k : ℕ) : Set ℕ :=
  {n | yangChenMem k n = true}

/-- Definitional unfolding of `Set.yangChenSet`. -/
theorem yangChenSet_def (k : ℕ) :
    yangChenSet k = {n | yangChenMem k n = true} := rfl

/-- Membership in `Set.yangChenSet` as a `Bool` equality on `Set.yangChenMem`. -/
theorem mem_yangChenSet_iff {k n : ℕ} :
    n ∈ yangChenSet k ↔ yangChenMem k n = true := Iff.rfl

@[simp]
theorem zero_notMem_yangChenSet (k : ℕ) : 0 ∉ yangChenSet k := by
  simp [yangChenSet_def]

/-- For `2 ≤ k` and `1 ≤ n ≤ k`, `n` belongs to `Set.yangChenSet k`. -/
theorem mem_yangChenSet_of_le {k n : ℕ} (hk : 2 ≤ k) (hn₁ : 1 ≤ n) (hn₂ : n ≤ k) :
    n ∈ yangChenSet k := by
  rw [mem_yangChenSet_iff]
  exact yangChenMem_of_le hk hn₁ hn₂

/-- For `2 ≤ k` and `k + 1 ≤ n`, `n ∈ yangChenSet k` holds if and only if
`n / k ∉ yangChenSet k`. -/
theorem mem_yangChenSet_iff_div_notMem {k n : ℕ} (hk : 2 ≤ k) (hn : k + 1 ≤ n) :
    n ∈ yangChenSet k ↔ n / k ∉ yangChenSet k := by
  rw [mem_yangChenSet_iff, mem_yangChenSet_iff, yangChenMem_of_gt hk hn]
  cases yangChenMem k (n / k) <;> simp

/-- For `2 ≤ k` and `1 ≤ n`, `Set.yangChenSet k` and `(Set.yangChenSet k)ᶜ` have equal
`(1, k)`-weighted representation counts at `n`. -/
theorem yangChenSet_weightedRepCount_eq_compl {k : ℕ} (hk : 2 ≤ k) {n : ℕ} (hn : 1 ≤ n) :
    weightedRepCount (yangChenSet k) 1 k n = weightedRepCount (yangChenSet k)ᶜ 1 k n := by
  have hk₁ : 1 ≤ k := Nat.one_le_of_lt hk
  refine (forall_weightedRepCount_one_eq_compl_iff (n₀ := 1) hk).mpr ⟨?_, ?_⟩ n hn
  · intro m hm₁ hmk
    rw [sum_weightedSolFinset_one hk₁ m, sum_weightedSolFinset_one hk₁ m,
      sum_weightedSolFinset_one hk₁ m]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hmk) with hlt | heq
    · rw [Nat.div_eq_of_lt hlt]
      have hIic0 : Finset.Iic (0 : ℕ) = {0} := by ext x; simp
      have hm_mem : m ∈ yangChenSet k := mem_yangChenSet_of_le hk hm₁ hlt.le
      rw [hIic0, Finset.sum_singleton, Finset.sum_singleton, Finset.sum_singleton]
      simp [hm_mem]
    · rw [heq, Nat.div_self (by omega)]
      have hIic1 : Finset.Iic (1 : ℕ) = {0, 1} := by
        ext x
        simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_singleton]
        omega
      have hk_mem : k ∈ yangChenSet k := mem_yangChenSet_of_le hk hk₁ le_rfl
      have h1_mem : 1 ∈ yangChenSet k := mem_yangChenSet_of_le hk le_rfl hk₁
      rw [hIic1, Finset.sum_pair zero_ne_one, Finset.sum_pair zero_ne_one,
        Finset.sum_pair zero_ne_one]
      simp [hk_mem, h1_mem]
  · intro m hm
    have hiff := mem_yangChenSet_iff_div_notMem hk hm
    by_cases hdiv : m / k ∈ yangChenSet k
    · have hm_not : m ∉ yangChenSet k := fun hmA ↦ (hiff.mp hmA) hdiv
      simp [hm_not, hdiv]
    · have hm_mem : m ∈ yangChenSet k := hiff.mpr hdiv
      simp [hm_mem, hdiv]

/-- For every integer `k ≥ 2`, there exists a subset `A ⊆ ℕ` satisfying
`weightedRepCount A 1 k n = weightedRepCount Aᶜ 1 k n` for all integers `n ≥ 1`. -/
theorem exists_weightedRepCount_one_eq_compl {k : ℕ} (hk : 2 ≤ k) :
    ∃ A : Set ℕ, ∀ n ≥ 1, weightedRepCount A 1 k n = weightedRepCount Aᶜ 1 k n :=
  ⟨yangChenSet k, fun _ hn ↦ yangChenSet_weightedRepCount_eq_compl hk hn⟩

end YangChenExistence

/-! ### 4. Yang–Chen coprime nonexistence theorem -/

section YangChenCoprimeNonexistence

private lemma sum_weightedSolFinset_fst_add_right {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (f : ℕ → ℕ) (m : ℕ) [Decidable (k₁ ∣ m + k₂)] :
    ∑ p ∈ weightedSolFinset k₁ k₂ (m + k₂), f p.1 =
      (∑ p ∈ weightedSolFinset k₁ k₂ m, f p.1) +
        if k₁ ∣ m + k₂ then f ((m + k₂) / k₁) else 0 := by
  let S := weightedSolFinset k₁ k₂ (m + k₂)
  rw [← Finset.sum_filter_add_sum_filter_not S (fun p ↦ p.2 = 0), add_comm]
  congr 1
  · have himg : S.filter (fun p ↦ ¬ p.2 = 0) =
        (weightedSolFinset k₁ k₂ m).image (fun q ↦ (q.1, q.2 + 1)) := by
      ext ⟨a₁, a₂⟩
      simp only [S, Finset.mem_filter, mem_weightedSolFinset hk₁ hk₂, Finset.mem_image,
        Prod.mk.injEq]
      constructor
      · rintro ⟨heq, ha₂⟩
        refine ⟨(a₁, a₂ - 1), ?_, rfl, by omega⟩
        have hmul : k₂ * (a₂ - 1) + k₂ = k₂ * a₂ := by
          cases a₂ with
          | zero => contradiction
          | succ b =>
            simp only [Nat.add_sub_cancel]
            ring
        dsimp only
        omega
      · rintro ⟨⟨b₁, b₂⟩, hsol, rfl, rfl⟩
        exact ⟨by linarith, Nat.succ_ne_zero b₂⟩
    rw [himg, Finset.sum_image]
    intro ⟨x₁, x₂⟩ _ ⟨y₁, y₂⟩ _ h
    simp only [Prod.mk.injEq] at h ⊢
    omega
  · by_cases hdvd : k₁ ∣ m + k₂
    · have hfil : S.filter (fun p ↦ p.2 = 0) = {((m + k₂) / k₁, 0)} := by
        ext ⟨a₁, a₂⟩
        simp only [S, Finset.mem_filter, mem_weightedSolFinset hk₁ hk₂, Finset.mem_singleton,
          Prod.mk.injEq]
        have hq : k₁ * ((m + k₂) / k₁) = m + k₂ := Nat.mul_div_cancel' hdvd
        constructor
        · rintro ⟨heq, rfl⟩
          rw [mul_zero, add_zero, ← hq] at heq
          exact ⟨Nat.eq_of_mul_eq_mul_left (by omega) heq, rfl⟩
        · rintro ⟨rfl, rfl⟩
          exact ⟨by omega, rfl⟩
      simp only [hdvd, ↓reduceIte, hfil, Finset.sum_singleton]
    · have hfil : S.filter (fun p ↦ p.2 = 0) = ∅ := by
        ext ⟨a₁, a₂⟩
        simp only [S, Finset.mem_filter, mem_weightedSolFinset hk₁ hk₂, Finset.notMem_empty,
          iff_false, not_and]
        rintro heq rfl
        exact hdvd ⟨a₁, by omega⟩
      simp only [hdvd, ↓reduceIte, hfil, Finset.sum_empty]

private lemma sum_weightedSolFinset_snd_add_left {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (f : ℕ → ℕ) (m : ℕ) [Decidable (k₂ ∣ m + k₁)] :
    ∑ p ∈ weightedSolFinset k₁ k₂ (m + k₁), f p.2 =
      (∑ p ∈ weightedSolFinset k₁ k₂ m, f p.2) +
        if k₂ ∣ m + k₁ then f ((m + k₁) / k₂) else 0 := by
  have hswap : ∀ n, weightedSolFinset k₁ k₂ n = (weightedSolFinset k₂ k₁ n).image Prod.swap := by
    intro n
    ext ⟨a₁, a₂⟩
    simp only [mem_weightedSolFinset hk₁ hk₂, Finset.mem_image, mem_weightedSolFinset hk₂ hk₁,
      Prod.swap, Prod.mk.injEq]
    constructor
    · intro h
      exact ⟨(a₂, a₁), by dsimp only; omega, rfl, rfl⟩
    · rintro ⟨⟨b₂, b₁⟩, hb, rfl, rfl⟩
      dsimp only at hb ⊢
      omega
  rw [hswap (m + k₁), hswap m, Finset.sum_image (fun _ _ _ _ h ↦ Prod.swap_injective h),
    Finset.sum_image (fun _ _ _ _ h ↦ Prod.swap_injective h)]
  exact sum_weightedSolFinset_fst_add_right hk₂ hk₁ f m

private lemma charNat_second_diff_of_balance {k₁ k₂ n₀ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    {A : Set ℕ}
    (hbal : ∀ n ≥ n₀,
      ∑ _ ∈ weightedSolFinset k₁ k₂ n, 1 =
        (∑ p ∈ weightedSolFinset k₁ k₂ n, charNat A p.1) +
          (∑ p ∈ weightedSolFinset k₁ k₂ n, charNat A p.2))
    {m : ℕ} (hm : n₀ ≤ m) [Decidable (k₁ ∣ m + k₂)] [Decidable (k₂ ∣ m + k₁)] :
    (if k₁ ∣ m + k₂ then charNat A ((m + k₂) / k₁) else 0) +
        (if k₂ ∣ m + k₁ then charNat A ((m + k₁) / k₂) else 0) =
      (if k₁ ∣ m + k₂ then charNat A ((m + k₂) / k₁ + 1) else 0) +
        (if k₂ ∣ m + k₁ then charNat A ((m + k₁) / k₂ + 1) else 0) := by
  classical
  have h0 := hbal m hm
  have h1 := hbal (m + k₁) (by omega)
  have h2 := hbal (m + k₂) (by omega)
  have h12 := hbal (m + k₁ + k₂) (by omega)
  have hc2 := sum_weightedSolFinset_fst_add_right hk₁ hk₂ (fun _ ↦ 1) m
  have hc12 := sum_weightedSolFinset_fst_add_right hk₁ hk₂ (fun _ ↦ 1) (m + k₁)
  have hf1_2 := sum_weightedSolFinset_fst_add_right hk₁ hk₂ (charNat A) m
  have hf1_12 := sum_weightedSolFinset_fst_add_right hk₁ hk₂ (charNat A) (m + k₁)
  have hf2_1 := sum_weightedSolFinset_snd_add_left hk₁ hk₂ (charNat A) m
  have hf2_12 : ∑ p ∈ weightedSolFinset k₁ k₂ (m + k₁ + k₂), charNat A p.2 =
      (∑ p ∈ weightedSolFinset k₁ k₂ (m + k₂), charNat A p.2) +
        if k₂ ∣ m + k₂ + k₁ then charNat A ((m + k₂ + k₁) / k₂) else 0 := by
    rw [show m + k₁ + k₂ = m + k₂ + k₁ by omega]
    exact sum_weightedSolFinset_snd_add_left hk₁ hk₂ (charNat A) (m + k₂)
  have hdvd1 : (k₁ ∣ m + k₁ + k₂) ↔ (k₁ ∣ m + k₂) := by
    rw [show m + k₁ + k₂ = (m + k₂) + k₁ by omega]
    exact Nat.dvd_add_self_right
  have hdvd2 : (k₂ ∣ m + k₂ + k₁) ↔ (k₂ ∣ m + k₁) := by
    rw [show m + k₂ + k₁ = (m + k₁) + k₂ by omega]
    exact Nat.dvd_add_self_right
  have hdiv1 : (m + k₁ + k₂) / k₁ = (m + k₂) / k₁ + 1 := by
    rw [show m + k₁ + k₂ = (m + k₂) + k₁ by omega, Nat.add_div_right (m + k₂) hk₁]
  have hdiv2 : (m + k₂ + k₁) / k₂ = (m + k₁) / k₂ + 1 := by
    rw [show m + k₂ + k₁ = (m + k₁) + k₂ by omega, Nat.add_div_right (m + k₁) hk₂]
  simp only [hdvd1, hdiv1] at hc12 hf1_12
  simp only [hdvd2, hdiv2] at hf2_12
  by_cases hd₁ : k₁ ∣ m + k₂ <;> by_cases hd₂ : k₂ ∣ m + k₁ <;>
    simp only [hd₁, hd₂, ↓reduceIte] at hc2 hc12 hf1_2 hf1_12 hf2_1 hf2_12 ⊢ <;> omega

private lemma charNat_succ_eq_of_not_pow_dvd {k₁ k₂ n₀ : ℕ} (hk₁ : 2 ≤ k₁) (hlt : k₁ < k₂)
    (hcop : Nat.Coprime k₁ k₂) {A : Set ℕ}
    (hbal : ∀ n ≥ n₀,
      ∑ _ ∈ weightedSolFinset k₁ k₂ n, 1 =
        (∑ p ∈ weightedSolFinset k₁ k₂ n, charNat A p.1) +
          (∑ p ∈ weightedSolFinset k₁ k₂ n, charNat A p.2)) :
    ∀ (d r : ℕ), n₀ + k₁ + 1 ≤ r → ¬ (k₁ ^ (d + 1) ∣ r + 1) →
      charNat A (r + 1) = charNat A r := by
  classical
  have hk₁_pos : 1 ≤ k₁ := by omega
  have hk₂_pos : 1 ≤ k₂ := by omega
  intro d
  induction d with
  | zero =>
    intro r hr hndvd
    rw [pow_one] at hndvd
    let m := k₂ * r - k₁
    have hk₁_le : k₁ ≤ k₂ * r := by
      have h2r : 2 * r ≤ k₂ * r := Nat.mul_le_mul_right r (by omega)
      omega
    have hm₀ : n₀ ≤ m := by
      have h2r : 2 * r ≤ k₂ * r := Nat.mul_le_mul_right r (by omega)
      omega
    have hmk₁ : m + k₁ = k₂ * r := by omega
    have hmk₂ : m + k₂ = k₂ * (r + 1) - k₁ := by
      rw [mul_add, mul_one]
      omega
    have hd₂ : k₂ ∣ m + k₁ := ⟨r, hmk₁⟩
    have hq₂ : (m + k₁) / k₂ = r := by
      rw [hmk₁, Nat.mul_div_right r hk₂_pos]
    have hnd₁ : ¬ (k₁ ∣ m + k₂) := by
      intro hd₁
      have hd_sum : k₁ ∣ m + k₂ + k₁ := dvd_add hd₁ (dvd_refl k₁)
      have hsum_eq : m + k₂ + k₁ = k₂ * (r + 1) := by
        rw [hmk₂]
        have hk₁_le' : k₁ ≤ k₂ * (r + 1) := by
          rw [mul_add, mul_one]
          omega
        omega
      rw [hsum_eq] at hd_sum
      exact hndvd (hcop.dvd_of_dvd_mul_left hd_sum)
    have hdiff := charNat_second_diff_of_balance hk₁_pos hk₂_pos hbal hm₀
    simp only [hnd₁, hd₂, ↓reduceIte, hq₂, zero_add] at hdiff
    exact hdiff.symm
  | succ d ih =>
    intro r hr hndvd
    by_cases hdvd1 : k₁ ∣ r + 1
    · obtain ⟨u, hu_eq⟩ := hdvd1
      have hu_pos : 1 ≤ u := by
        rcases eq_or_ne u 0 with rfl | hu0
        · simp at hu_eq
        · omega
      let m := k₂ * r - k₁
      have hk₁_le : k₁ ≤ k₂ * r := by
        have h2r : 2 * r ≤ k₂ * r := Nat.mul_le_mul_right r (by omega)
        omega
      have hm₀ : n₀ ≤ m := by
        have h2r : 2 * r ≤ k₂ * r := Nat.mul_le_mul_right r (by omega)
        omega
      have hmk₁ : m + k₁ = k₂ * r := by omega
      have hku_pos : 1 ≤ k₂ * u := Nat.mul_pos (by omega) hu_pos
      have hmk₂ : m + k₂ = k₁ * (k₂ * u - 1) := by
        have h1 : m + k₂ = k₂ * (r + 1) - k₁ := by
          rw [mul_add, mul_one]
          omega
        have h2 : k₁ * (k₂ * u - 1) + k₁ = k₂ * (k₁ * u) := by
          rcases Nat.exists_eq_succ_of_ne_zero (by omega : k₂ * u ≠ 0) with ⟨v, hv⟩
          rw [hv, Nat.succ_sub_one]
          calc
            k₁ * v + k₁ = k₁ * (v + 1) := by ring
            _ = k₁ * (k₂ * u) := by rw [hv]
            _ = k₂ * (k₁ * u) := by ring
        rw [h1, hu_eq]
        omega
      have hd₁ : k₁ ∣ m + k₂ := ⟨k₂ * u - 1, hmk₂⟩
      have hq₁ : (m + k₂) / k₁ = k₂ * u - 1 := by
        rw [hmk₂, Nat.mul_div_right (k₂ * u - 1) hk₁_pos]
      have hd₂ : k₂ ∣ m + k₁ := ⟨r, hmk₁⟩
      have hq₂ : (m + k₁) / k₂ = r := by
        rw [hmk₁, Nat.mul_div_right r hk₂_pos]
      have hdiff := charNat_second_diff_of_balance hk₁_pos hk₂_pos hbal hm₀
      simp only [hd₁, hd₂, ↓reduceIte, hq₁, hq₂, show k₂ * u - 1 + 1 = k₂ * u by omega] at hdiff
      let r' := k₂ * u - 1
      have hr'_lt : r < r' := by
        have hmul_lt : k₁ * u < k₂ * u := Nat.mul_lt_mul_of_pos_right hlt hu_pos
        omega
      have hr'_ge : n₀ + k₁ + 1 ≤ r' := by omega
      have hr'_succ : r' + 1 = k₂ * u := by omega
      have hndvd' : ¬ (k₁ ^ (d + 1) ∣ r' + 1) := by
        rw [hr'_succ]
        intro hd'
        have hu_dvd : k₁ ^ (d + 1) ∣ u := (hcop.pow_left (d + 1)).dvd_of_dvd_mul_left hd'
        apply hndvd
        rw [hu_eq, pow_succ']
        exact mul_dvd_mul_left k₁ hu_dvd
      have hih := ih r' hr'_ge hndvd'
      rw [hr'_succ] at hih
      change charNat A (k₂ * u) = charNat A (k₂ * u - 1) at hih
      omega
    · exact ih r hr fun hd' ↦ hdvd1 ( dvd_trans ⟨k₁ ^ d, by rw [pow_succ']⟩ hd' )

/-- For coprime integers `2 ≤ k₁ < k₂`, there do not exist a subset `A ⊆ ℕ` and a threshold
`n₀ : ℕ` such that `weightedRepCount A k₁ k₂ n = weightedRepCount Aᶜ k₁ k₂ n` for all `n ≥ n₀`. -/
theorem not_exists_weightedRepCount_eq_compl_of_coprime {k₁ k₂ : ℕ} (hk₁ : 2 ≤ k₁)
    (hlt : k₁ < k₂) (hcop : Nat.Coprime k₁ k₂) :
    ¬ ∃ (A : Set ℕ) (n₀ : ℕ), ∀ n ≥ n₀,
      weightedRepCount A k₁ k₂ n = weightedRepCount Aᶜ k₁ k₂ n := by
  rintro ⟨A, n₀, hA⟩
  have hk₁_pos : 1 ≤ k₁ := by omega
  have hk₂_pos : 1 ≤ k₂ := by omega
  have hbal : ∀ n ≥ n₀,
      ∑ _ ∈ weightedSolFinset k₁ k₂ n, 1 =
        (∑ p ∈ weightedSolFinset k₁ k₂ n, charNat A p.1) +
          (∑ p ∈ weightedSolFinset k₁ k₂ n, charNat A p.2) :=
    fun n hn ↦ (weightedRepCount_eq_compl_iff_sum_charNat hk₁_pos hk₂_pos).mp (hA n hn)
  let R₀ := n₀ + k₁ + 1
  have hstep : ∀ r ≥ R₀, charNat A (r + 1) = charNat A r := by
    intro r hr
    refine charNat_succ_eq_of_not_pow_dvd hk₁ hlt hcop hbal r r hr fun hdvd ↦ ?_
    exact Nat.not_le_of_gt (Nat.lt_pow_self hk₁) (Nat.le_of_dvd (by omega) hdvd)
  have hconst : ∀ t : ℕ, charNat A (R₀ + t) = charNat A R₀ := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => rw [Nat.add_succ, hstep (R₀ + t) (by omega), ih]
  have htail : ∀ x ≥ R₀, charNat A x = charNat A R₀ := by
    intro x hx
    simpa [Nat.add_sub_of_le hx] using hconst (x - R₀)
  let N := (k₁ + k₂) * R₀
  have hN : n₀ ≤ N := by
    have hR : R₀ ≤ N := Nat.le_mul_of_pos_left R₀ (by omega)
    omega
  have hAN := hA N hN
  by_cases hR₀ : R₀ ∈ A
  · have hN_pos : 0 < weightedRepCount A k₁ k₂ N :=
      (weightedRepCount_pos_iff_exists hk₁_pos hk₂_pos).mpr ⟨R₀, hR₀, R₀, hR₀, by ring⟩
    rw [hAN] at hN_pos
    obtain ⟨a₁, ha₁, a₂, ha₂, heq⟩ := (weightedRepCount_pos_iff_exists hk₁_pos hk₂_pos).mp hN_pos
    have ha₁_lt : a₁ < R₀ := by
      by_contra hge
      have hc := htail a₁ (Nat.le_of_not_lt hge)
      rw [charNat_of_mem hR₀] at hc
      exact ha₁ (charNat_eq_one_iff.mp hc)
    have ha₂_lt : a₂ < R₀ := by
      by_contra hge
      have hc := htail a₂ (Nat.le_of_not_lt hge)
      rw [charNat_of_mem hR₀] at hc
      exact ha₂ (charNat_eq_one_iff.mp hc)
    have hlt₁ : k₁ * a₁ < k₁ * R₀ := Nat.mul_lt_mul_of_pos_left ha₁_lt hk₁_pos
    have hlt₂ : k₂ * a₂ < k₂ * R₀ := Nat.mul_lt_mul_of_pos_left ha₂_lt hk₂_pos
    have hN_eq : (k₁ + k₂) * R₀ = k₁ * R₀ + k₂ * R₀ := by ring
    omega
  · have hR₀c : R₀ ∈ Aᶜ := Set.mem_compl hR₀
    have hN_pos : 0 < weightedRepCount Aᶜ k₁ k₂ N :=
      (weightedRepCount_pos_iff_exists hk₁_pos hk₂_pos).mpr ⟨R₀, hR₀c, R₀, hR₀c, by ring⟩
    rw [← hAN] at hN_pos
    obtain ⟨a₁, ha₁, a₂, ha₂, heq⟩ := (weightedRepCount_pos_iff_exists hk₁_pos hk₂_pos).mp hN_pos
    have ha₁_lt : a₁ < R₀ := by
      by_contra hge
      have hc := htail a₁ (Nat.le_of_not_lt hge)
      rw [charNat_of_notMem hR₀] at hc
      exact charNat_eq_zero_iff.mp hc ha₁
    have ha₂_lt : a₂ < R₀ := by
      by_contra hge
      have hc := htail a₂ (Nat.le_of_not_lt hge)
      rw [charNat_of_notMem hR₀] at hc
      exact charNat_eq_zero_iff.mp hc ha₂
    have hlt₁ : k₁ * a₁ < k₁ * R₀ := Nat.mul_lt_mul_of_pos_left ha₁_lt hk₁_pos
    have hlt₂ : k₂ * a₂ < k₂ * R₀ := Nat.mul_lt_mul_of_pos_left ha₂_lt hk₂_pos
    have hN_eq : (k₁ + k₂) * R₀ = k₁ * R₀ + k₂ * R₀ := by ring
    omega

end YangChenCoprimeNonexistence

end Papers.arxiv_2306_16025
