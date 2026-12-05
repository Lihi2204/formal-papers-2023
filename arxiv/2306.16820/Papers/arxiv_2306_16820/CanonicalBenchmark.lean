module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi--Qiang Chen, Yuchen Ding, Xiaodong Lü,
   Yuhan Zhang, "Correct order on some certain weighted representation functions",
   arXiv:2306.16820, https://arxiv.org/abs/2306.16820, DOI: https://doi.org/10.5802/crmath.573.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.WeightedRepresentation

/-!
# Sharpened Balanced Upper Bounds, Multiplicative Dependence, and Canonical Block Decomposition

This module formalizes three components of the analysis of balanced `(1, k)`-weighted additive
representation functions `r_{1, k}(A, n)` for subsets `A ∈ Ψ_k` (`Set.equalWeightedRepSet k`) from
Shi--Qiang Chen, Yuchen Ding, Xiaodong Lü, and Yuhan Zhang, *Correct order on some certain weighted
representation functions* (`arXiv:2306.16820`, `main.tex`), proved
under standard Lean axioms:

1. **Complementary pair disjointness and sharpened balanced upper bounds**: disjointness of
   `(1, k)`-representation pairs in `A × A` and `Aᶜ × Aᶜ` yields
   `r_{1, k}(A, n) + r_{1, k}(Aᶜ, n) ≤ n / k + 1`; for `A ∈ Ψ_k` (`1 ≤ k`), eventual equality of
   the two counts implies `2 * r_{1, k}(A, n) ≤ n / k + 1`, hence `r_{1, k}(A, n) ≤ n / k` both in
   `ℕ` and in `ℝ`, and sharpens the asymptotic upper limit to
   `limsup_{n → ∞} r_{1, k}(A, n) / n ≤ 1 / (2 * k)`.
2. **Multiplicative-dependence necessity on `Ψ_k ∩ Ψ_ℓ`**: combining alternating block
   decompositions with Qu's odd dilation-shift theorem in both bases `k ≥ 2` and `ℓ ≥ 2` shows
   that any `A ∈ Ψ_k ∩ Ψ_ℓ` forces `k ^ b = ℓ ^ a` for odd natural numbers `a` and `b`, whence
   `Ψ_k` and `Ψ_ℓ` are disjoint whenever `k` and `ℓ` share no common odd power.
3. **Explicit alternating block decomposition of `Set.canonicalEqualWeightedRep k`**: defines the
   endpoint sequence `canonicalWeightedBlock k` (`0, 1, k + 1, k * (k + 1), k ^ 2 * (k + 1), …`)
   for `k ≥ 2`, proves strict monotonicity and exact step-`1` dilation `t (i + 1) = k * t i` for
   `i ≥ 2`, and establishes `Set.canonicalEqualWeightedRep k = ⋃ i, [t (2 * i), t (2 * i + 1))` as
   an explicit intended-domain benchmark witness in `Ψ_k`.

## Main declarations

In `namespace Papers.arxiv_2306_16820`:

- `weightedRepCount_one_left_add_compl_le`,
  `eventually_two_mul_weightedRepCount_le_div_add_one`,
  `eventually_weightedRepCount_one_left_le_div_of_mem_equalWeightedRepSet`,
  `eventually_weightedRepCount_one_left_le_div_real_of_mem_equalWeightedRepSet`,
  `limsup_weightedRepCount_one_left_div_le_one_div_two_mul`.
- `exists_odd_pow_eq_of_mem_inter_equalWeightedRepSet`,
  `disjoint_equalWeightedRepSet_of_forall_odd_pow_ne`.
- `canonicalWeightedBlock`, `strictMono_canonicalWeightedBlock`,
  `canonicalWeightedBlock_add_one`,
  `canonicalEqualWeightedRep_eq_iUnion_canonicalWeightedBlock`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2306.16820`):

- Abstract (line 123) and Introduction upper-bound discussion (lines 162--167):
  `weightedRepCount_one_left_add_compl_le`,
  `eventually_two_mul_weightedRepCount_le_div_add_one`,
  `eventually_weightedRepCount_one_left_le_div_of_mem_equalWeightedRepSet`,
  `eventually_weightedRepCount_one_left_le_div_real_of_mem_equalWeightedRepSet`,
  `limsup_weightedRepCount_one_left_div_le_one_div_two_mul`
- Introduction common-membership criterion on `Ψ_k ∩ Ψ_ℓ` (lines 144--148):
  `exists_odd_pow_eq_of_mem_inter_equalWeightedRepSet`,
  `disjoint_equalWeightedRepSet_of_forall_odd_pow_ne`
- `\label{lemma1}` and `\label{thm1}` intended-domain alternating-block benchmark witness:
  `canonicalWeightedBlock`, `strictMono_canonicalWeightedBlock`,
  `canonicalWeightedBlock_add_one`,
  `canonicalEqualWeightedRep_eq_iUnion_canonicalWeightedBlock`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_16820

open Set

/-! ### 1. Complementary pair disjointness and sharpened balanced upper bounds -/

section BalancedUpperBounds

/-- For any `A ⊆ ℕ`, `1 ≤ k`, and `n : ℕ`, the `(1, k)`-weighted representation counts of `A` and
`Aᶜ` satisfy `A.weightedRepCount 1 k n + Aᶜ.weightedRepCount 1 k n ≤ n / k + 1`. -/
theorem weightedRepCount_one_left_add_compl_le (A : Set ℕ) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    A.weightedRepCount 1 k n + Aᶜ.weightedRepCount 1 k n ≤ n / k + 1 := by
  let S₁ := {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ 1 * p.1 + k * p.2 = n}
  let S₂ := {p : ℕ × ℕ | p.1 ∈ Aᶜ ∧ p.2 ∈ Aᶜ ∧ 1 * p.1 + k * p.2 = n}
  let U := {p : ℕ × ℕ | p.1 ∈ (Set.univ : Set ℕ) ∧ p.2 ∈ (Set.univ : Set ℕ) ∧
    1 * p.1 + k * p.2 = n}
  have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun p h₁ h₂ ↦ h₂.1 h₁.1
  have hsub : S₁ ∪ S₂ ⊆ U := fun p hp ↦ by
    rcases hp with ⟨-, -, hs⟩ | ⟨-, -, hs⟩ <;> exact ⟨trivial, trivial, hs⟩
  calc A.weightedRepCount 1 k n + Aᶜ.weightedRepCount 1 k n
      = (S₁ ∪ S₂).ncard := by
        rw [weightedRepCount_def, weightedRepCount_def, ← Set.ncard_union_eq hdisj
          (finite_weightedRepPairs A le_rfl hk n) (finite_weightedRepPairs Aᶜ le_rfl hk n)]
    _ ≤ U.ncard := Set.ncard_le_ncard hsub (finite_weightedRepPairs Set.univ le_rfl hk n)
    _ = n / k + 1 := by rw [← weightedRepCount_def, weightedRepCount_univ_one_left hk n]

/-- For `1 ≤ k` and `A ∈ Set.equalWeightedRepSet k`, eventually
`2 * A.weightedRepCount 1 k n ≤ n / k + 1`. -/
theorem eventually_two_mul_weightedRepCount_le_div_add_one {k : ℕ} (hk : 1 ≤ k) {A : Set ℕ}
    (hA : A ∈ Set.equalWeightedRepSet k) :
    ∀ᶠ n : ℕ in Filter.atTop, 2 * A.weightedRepCount 1 k n ≤ n / k + 1 := by
  rw [mem_equalWeightedRepSet_iff, isBalancedWeightedRep_def] at hA
  refine hA.mono fun n hn ↦ ?_
  have hle := weightedRepCount_one_left_add_compl_le A hk n
  omega

/-- For `1 ≤ k` and `A ∈ Set.equalWeightedRepSet k`, eventually
`A.weightedRepCount 1 k n ≤ n / k`. -/
theorem eventually_weightedRepCount_one_left_le_div_of_mem_equalWeightedRepSet {k : ℕ}
    (hk : 1 ≤ k) {A : Set ℕ} (hA : A ∈ Set.equalWeightedRepSet k) :
    ∀ᶠ n : ℕ in Filter.atTop, A.weightedRepCount 1 k n ≤ n / k :=
  (eventually_two_mul_weightedRepCount_le_div_add_one hk hA).mono fun n hn ↦ by
    generalize n / k = q at hn ⊢
    omega

/-- For `1 ≤ k` and `A ∈ Set.equalWeightedRepSet k`, eventually
`(A.weightedRepCount 1 k n : ℝ) ≤ (n : ℝ) / (k : ℝ)`. -/
theorem eventually_weightedRepCount_one_left_le_div_real_of_mem_equalWeightedRepSet {k : ℕ}
    (hk : 1 ≤ k) {A : Set ℕ} (hA : A ∈ Set.equalWeightedRepSet k) :
    ∀ᶠ n : ℕ in Filter.atTop, (A.weightedRepCount 1 k n : ℝ) ≤ (n : ℝ) / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  refine (eventually_weightedRepCount_one_left_le_div_of_mem_equalWeightedRepSet hk hA).mono
    fun n hn ↦ ?_
  have hcount : (A.weightedRepCount 1 k n : ℝ) ≤ ((n / k : ℕ) : ℝ) := by exact_mod_cast hn
  have hdiv : ((n / k : ℕ) : ℝ) ≤ (n : ℝ) / (k : ℝ) := by
    rw [le_div_iff₀ hk_pos]
    exact_mod_cast Nat.div_mul_le_self n k
  exact hcount.trans hdiv

/-- For `1 ≤ k` and `A ∈ Set.equalWeightedRepSet k`, the asymptotic upper limit of
`A.weightedRepCount 1 k n / n` is at most `1 / (2 * k)`. -/
theorem limsup_weightedRepCount_one_left_div_le_one_div_two_mul {k : ℕ} (hk : 1 ≤ k)
    {A : Set ℕ} (hA : A ∈ Set.equalWeightedRepSet k) :
    Filter.limsup (fun n : ℕ ↦ (A.weightedRepCount 1 k n : ℝ) / (n : ℝ)) Filter.atTop ≤
      1 / (2 * (k : ℝ)) := by
  refine (Filter.limsup_le_iff (isCoboundedUnder_le_weightedRepCount_one_left_div A k)
    (isBoundedUnder_le_weightedRepCount_one_left_div A hk)).mpr fun y hy ↦ ?_
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    (eventually_two_mul_weightedRepCount_le_div_add_one hk hA)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hε : 0 < y - 1 / (2 * (k : ℝ)) := sub_pos.mpr hy
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (1 / (y - 1 / (2 * (k : ℝ))))
  refine Filter.eventually_atTop.mpr ⟨max (max N₀ N₁) 1, fun n hn ↦ ?_⟩
  have hn0 : N₀ ≤ n := le_of_max_le_left (le_of_max_le_left hn)
  have hn1 : N₁ ≤ n := le_of_max_le_right (le_of_max_le_left hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (le_of_max_le_right hn)
  have hcount : 2 * (A.weightedRepCount 1 k n : ℝ) ≤ ((n / k : ℕ) : ℝ) + 1 := by
    exact_mod_cast hN₀ n hn0
  have hdiv : ((n / k : ℕ) : ℝ) ≤ (n : ℝ) / (k : ℝ) :=
    (le_div_iff₀ hk_pos).mpr (by exact_mod_cast Nat.div_mul_le_self n k)
  have hub : (A.weightedRepCount 1 k n : ℝ) / (n : ℝ) ≤
      1 / (2 * (k : ℝ)) + 1 / (2 * (n : ℝ)) := by
    rw [div_le_iff₀ hn_pos]
    have hmul : (1 / (2 * (k : ℝ)) + 1 / (2 * (n : ℝ))) * (n : ℝ) =
        ((n : ℝ) / (k : ℝ) + 1) / 2 := by
      have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
      have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
      field_simp
    rw [hmul]
    linarith
  have hgt : 1 / (y - 1 / (2 * (k : ℝ))) < (n : ℝ) := hN₁.trans_le (by exact_mod_cast hn1)
  have hinv_lt : 1 / (n : ℝ) < y - 1 / (2 * (k : ℝ)) :=
    (div_lt_iff₀ hn_pos).mpr (((div_lt_iff₀ hε).mp hgt).trans_eq (mul_comm _ _))
  have hhalf_le : 1 / (2 * (n : ℝ)) ≤ 1 / (n : ℝ) := by
    rw [one_div_le_one_div (by positivity) hn_pos]
    linarith
  linarith

end BalancedUpperBounds

/-! ### 2. Multiplicative-dependence necessity on `Ψ_k ∩ Ψ_ℓ` -/

section MultiplicativeDependence

/-- If `2 ≤ k`, `2 ≤ ℓ`, and `A ∈ Set.equalWeightedRepSet k ∩ Set.equalWeightedRepSet ℓ`, then
there exist odd natural numbers `a` and `b` such that `k ^ b = ℓ ^ a`. -/
theorem exists_odd_pow_eq_of_mem_inter_equalWeightedRepSet {k ℓ : ℕ} (hk : 2 ≤ k)
    (hℓ : 2 ≤ ℓ) {A : Set ℕ} (hA : A ∈ Set.equalWeightedRepSet k ∩ Set.equalWeightedRepSet ℓ) :
    ∃ a b : ℕ, Odd a ∧ Odd b ∧ k ^ b = ℓ ^ a := by
  obtain ⟨hAk, hAℓ⟩ := hA
  obtain ⟨t, ht, hAt⟩ := exists_strictMono_iUnion_Ico_of_mem_equalWeightedRepSet hk hAk
  obtain ⟨a, i₁, ha, -, hsk⟩ := exists_odd_shift_eq_mul_of_mem_equalWeightedRepSet hk hAk ht hAt
  obtain ⟨b, i₂, hb, -, hsℓ⟩ := exists_odd_shift_eq_mul_of_mem_equalWeightedRepSet hℓ hAℓ ht hAt
  let i₀ : ℕ := max (max i₁ i₂) 1
  have hi₁ : i₁ ≤ i₀ := le_of_max_le_left (le_max_left _ _)
  have hi₂ : i₂ ≤ i₀ := le_of_max_le_right (le_max_left _ _)
  have hti₀_pos : 0 < t i₀ := (le_max_right (max i₁ i₂) 1).trans (ht.id_le i₀)
  have hk_pow : t (i₀ + b * a) = k ^ b * t i₀ := block_add_mul_eq_pow_mul hsk b hi₁
  have hℓ_pow : t (i₀ + a * b) = ℓ ^ a * t i₀ := block_add_mul_eq_pow_mul hsℓ a hi₂
  have hmul_eq : k ^ b * t i₀ = ℓ ^ a * t i₀ := by
    rw [← hk_pow, ← hℓ_pow, mul_comm b a]
  exact ⟨a, b, ha, hb, Nat.eq_of_mul_eq_mul_right hti₀_pos hmul_eq⟩

/-- For `2 ≤ k` and `2 ≤ ℓ`, if `k ^ b ≠ ℓ ^ a` for all odd natural numbers `a` and `b`, then
`Set.equalWeightedRepSet k` and `Set.equalWeightedRepSet ℓ` are disjoint. -/
theorem disjoint_equalWeightedRepSet_of_forall_odd_pow_ne {k ℓ : ℕ} (hk : 2 ≤ k)
    (hℓ : 2 ≤ ℓ) (hne : ∀ a b : ℕ, Odd a → Odd b → k ^ b ≠ ℓ ^ a) :
    Disjoint (Set.equalWeightedRepSet k) (Set.equalWeightedRepSet ℓ) :=
  Set.disjoint_left.mpr fun A hAk hAℓ ↦ by
    obtain ⟨a, b, ha, hb, heq⟩ :=
      exists_odd_pow_eq_of_mem_inter_equalWeightedRepSet hk hℓ ⟨hAk, hAℓ⟩
    exact hne a b ha hb heq

end MultiplicativeDependence

/-! ### 3. Explicit alternating block endpoints of `Set.canonicalEqualWeightedRep k` -/

/-- Explicit block-endpoint sequence for `Set.canonicalEqualWeightedRep k`:
`0`, `1`, and `k ^ m * (k + 1)` at index `m + 2`. -/
def canonicalWeightedBlock (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | m + 2 => k ^ m * (k + 1)

theorem canonicalWeightedBlock_def (k m : ℕ) :
    canonicalWeightedBlock k m =
      if m = 0 then 0 else if m = 1 then 1 else k ^ (m - 2) * (k + 1) := by
  rcases m with _ | _ | m <;> rfl

@[simp, grind =] theorem canonicalWeightedBlock_zero (k : ℕ) :
    canonicalWeightedBlock k 0 = 0 := by rfl

@[simp, grind =] theorem canonicalWeightedBlock_one (k : ℕ) :
    canonicalWeightedBlock k 1 = 1 := by rfl

@[simp, grind =] theorem canonicalWeightedBlock_add_two (k m : ℕ) :
    canonicalWeightedBlock k (m + 2) = k ^ m * (k + 1) := by rfl

/-- For `2 ≤ k`, `canonicalWeightedBlock k` is strictly increasing. -/
theorem strictMono_canonicalWeightedBlock {k : ℕ} (hk : 2 ≤ k) :
    StrictMono (canonicalWeightedBlock k) :=
  strictMono_nat_of_lt_succ fun m ↦ by
    rcases m with _ | _ | m
    · exact zero_lt_one
    · change 1 < canonicalWeightedBlock k (0 + 2)
      simp only [canonicalWeightedBlock_add_two, pow_zero, one_mul]
      omega
    · change canonicalWeightedBlock k (m + 2) < canonicalWeightedBlock k ((m + 1) + 2)
      simp only [canonicalWeightedBlock_add_two]
      exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self m))
        (by omega)

/-- Step-`1` dilation identity `canonicalWeightedBlock k (i + 1) = k * canonicalWeightedBlock k i`
for `2 ≤ i`. -/
theorem canonicalWeightedBlock_add_one (k : ℕ) {i : ℕ} (hi : 2 ≤ i) :
    canonicalWeightedBlock k (i + 1) = k * canonicalWeightedBlock k i := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, i = m + 2 := ⟨i - 2, by omega⟩
  rw [hm, show m + 2 + 1 = (m + 1) + 2 from rfl, canonicalWeightedBlock_add_two,
    canonicalWeightedBlock_add_two, pow_succ']
  ring

section CanonicalBlockDecomposition

private lemma mul_canonicalWeightedBlock_le_succ (k : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    k * canonicalWeightedBlock k r ≤ canonicalWeightedBlock k (r + 1) := by
  rcases eq_or_lt_of_le hr with rfl | hgt
  · change k * canonicalWeightedBlock k 1 ≤ canonicalWeightedBlock k (0 + 2)
    simp only [canonicalWeightedBlock_one, mul_one, canonicalWeightedBlock_add_two,
      pow_zero, one_mul]
    omega
  · exact (canonicalWeightedBlock_add_one k hgt).symm.le

private lemma balancedWeightedSign_eq_one_iff_even_of_mem_canonicalWeightedBlock_Ico
    {k : ℕ} (hk : 2 ≤ k) :
    ∀ m x : ℕ,
      x ∈ Set.Ico (canonicalWeightedBlock k m) (canonicalWeightedBlock k (m + 1)) →
        (Nat.balancedWeightedSign k x = 1 ↔ Even m)
  | 0, x, hx => by
    simp only [Set.mem_Ico, zero_add, canonicalWeightedBlock_zero,
      canonicalWeightedBlock_one] at hx
    have hx0 : x = 0 := by omega
    simp [hx0]
  | 1, x, hx => by
    change x ∈ Set.Ico (canonicalWeightedBlock k 1) (canonicalWeightedBlock k (0 + 2)) at hx
    simp only [Set.mem_Ico, canonicalWeightedBlock_one, canonicalWeightedBlock_add_two,
      pow_zero, one_mul] at hx
    rw [Nat.balancedWeightedSign_of_le hk hx.1 (by omega)]
    decide
  | r + 2, x, hx => by
    have ht := strictMono_canonicalWeightedBlock hk
    have hk_lt_x : k < x := by
      have ht2 : k + 1 ≤ canonicalWeightedBlock k (r + 2) := by
        simpa using ht.monotone (Nat.le_add_left 2 r)
      exact (Nat.lt_succ_self k).trans_le (ht2.trans hx.1)
    have hx_div : x / k ∈ Set.Ico (canonicalWeightedBlock k (r + 1))
        (canonicalWeightedBlock k (r + 2)) := by
      refine ⟨(Nat.le_div_iff_mul_le (by omega)).mpr ?_,
        (Nat.div_lt_iff_lt_mul (by omega)).mpr ?_⟩
      · rw [mul_comm]
        exact (mul_canonicalWeightedBlock_le_succ k (Nat.le_add_left 1 r)).trans hx.1
      · rw [mul_comm, ← canonicalWeightedBlock_add_one k (Nat.le_add_left 2 r)]
        exact hx.2
    have ih := balancedWeightedSign_eq_one_iff_even_of_mem_canonicalWeightedBlock_Ico hk
      (r + 1) (x / k) hx_div
    rw [Nat.balancedWeightedSign_of_gt hk hk_lt_x]
    have hnot : -Nat.balancedWeightedSign k (x / k) = 1 ↔
        ¬ Nat.balancedWeightedSign k (x / k) = 1 := by
      rcases Nat.balancedWeightedSign_eq_one_or_neg_one k (x / k) with h1 | h1 <;> simp [h1]
    rw [hnot, ih]
    simp [Nat.even_add_one]

/-- Explicit alternating half-open block decomposition of `Set.canonicalEqualWeightedRep k`
for `2 ≤ k`. -/
theorem canonicalEqualWeightedRep_eq_iUnion_canonicalWeightedBlock {k : ℕ} (hk : 2 ≤ k) :
    Set.canonicalEqualWeightedRep k =
      ⋃ i : ℕ, Set.Ico (canonicalWeightedBlock k (2 * i))
        (canonicalWeightedBlock k (2 * i + 1)) := by
  have ht := strictMono_canonicalWeightedBlock hk
  ext x
  obtain ⟨m, hx⟩ := exists_mem_block_Ico_of_le ht (by simp : canonicalWeightedBlock k 0 ≤ x)
  rw [mem_canonicalEqualWeightedRep_iff,
    balancedWeightedSign_eq_one_iff_even_of_mem_canonicalWeightedBlock_Ico hk m x hx,
    ← mem_iff_even_of_mem_block_Ico ht rfl hx]

end CanonicalBlockDecomposition

end Papers.arxiv_2306_16820
