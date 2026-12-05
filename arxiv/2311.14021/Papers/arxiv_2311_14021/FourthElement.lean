module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson and Kevin O'Bryant,
"The fourth positive element in the greedy $B_h$-set", arXiv:2311.14021 (v1),
https://arxiv.org/abs/2311.14021 (published in Journal of Integer Sequences 27 (2024),
Article 24.7.3, pp. 1--10).
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2311_14021/README.md.
-/

public import Papers.arxiv_2311_14021.LowerBound
public import Papers.arxiv_2311_14021.UpperBound

/-!
# Exact Formula for the Fourth Positive Element in the Greedy $B_h$-Set

This module establishes the exact quasi-polynomial formula for $a_4(h)$ (`Nat.greedyBhSeq h 4`),
the fourth positive element of the greedy $B_h$-set, for every positive integer $h \ge 1$:
$$
  a_4(h) = \begin{cases}
    (h^3 + 3h^2 + 3h + 1) / 2 & \text{if } h \text{ is odd,} \\
    (h^3 + 2h^2 + 3h + 2) / 2 & \text{if } h \text{ is even.}
  \end{cases}
$$
Combining the admissible-extension upper bound for $h \ge 1$, the interval-covering lower bound for
$h \ge 2$, and the $h = 1$ identity sequence $a_k(1) = k$, we derive parity-specialized and
factorized forms, division-free doubling and exact rational/real cast identities, the unified
floor-function representation
$$
  a_4(h) = \left\lfloor \frac{h + 3}{2} \right\rfloor h^2 + \left\lfloor \frac{3h}{2} \right\rfloor
    + 1,
$$
the explicit five-element prefix $A_4(h)$, strict monotonicity $a_4(h) < a_4(h + 1)$ across
$h \ge 1$, and concrete evaluations at $h = 2, 3, 4, 5, 6$.

## Main declarations

* `Papers.arxiv_2311_14021.greedyBhSeq_four`,
  `Papers.arxiv_2311_14021.greedyBhSeq_four_of_odd`,
  `Papers.arxiv_2311_14021.greedyBhSeq_four_of_odd_eq_succ_cube`,
  `Papers.arxiv_2311_14021.greedyBhSeq_four_of_even`,
  `Papers.arxiv_2311_14021.greedyBhSeq_four_eq_mul_greedyBhFourFactor`,
  `Papers.arxiv_2311_14021.two_mul_greedyBhSeq_four`,
  `Papers.arxiv_2311_14021.cast_greedyBhSeq_four_rat`,
  `Papers.arxiv_2311_14021.cast_greedyBhSeq_four_real`: exact quasi-polynomial formula for
  $a_4(h)$, odd/even and $(h + 1) H(h)$ factorizations, division-free doubling identity, and exact
  rational and real cast identities.
* `Papers.arxiv_2311_14021.greedyBhSeq_four_eq_div_add`,
  `Papers.arxiv_2311_14021.cast_greedyBhSeq_four_eq_floor_rat`,
  `Papers.arxiv_2311_14021.cast_greedyBhSeq_four_eq_floor_real`: unified floor-function formula
  for $a_4(h)$ via natural-number floor division and `Int.floor` over $\mathbb{Q}$ and
  $\mathbb{R}$.
* `Papers.arxiv_2311_14021.greedyBhPrefix_four`,
  `Papers.arxiv_2311_14021.greedyBhSeq_four_lt_succ`,
  `Papers.arxiv_2311_14021.strictMonoOn_greedyBhSeq_four`: explicit five-element greedy prefix
  $A_4(h)$ and strict monotonicity of $h \mapsto a_4(h)$ on $\{h \in \mathbb{N} \mid 1 \le h\}$.
* `Papers.arxiv_2311_14021.greedyBhSeq_two_four`,
  `Papers.arxiv_2311_14021.greedyBhSeq_three_four`,
  `Papers.arxiv_2311_14021.greedyBhSeq_four_four`,
  `Papers.arxiv_2311_14021.greedyBhSeq_five_four`,
  `Papers.arxiv_2311_14021.greedyBhSeq_six_four`,
  `Papers.arxiv_2311_14021.isAddSidonOfOrder_greedyBhPrefix_three_four`: concrete evaluations at
  orders $h = 2, 3, 4, 5, 6$ and certified $B_3[1]$ five-element prefix $\{0, 1, 4, 13, 32\}$ at
  $h = 3$.

## Source correspondence

Corresponds to Section 1 and the concluding proof of Melvyn B. Nathanson and Kevin O'Bryant,
*The fourth positive element in the greedy $B_h$-set* (`arXiv:2311.14021v1`):
* Theorem 1 and concluding synthesis: `Papers.arxiv_2311_14021.greedyBhSeq_four`,
  `Papers.arxiv_2311_14021.greedyBhSeq_four_of_odd`,
  `Papers.arxiv_2311_14021.greedyBhSeq_four_of_odd_eq_succ_cube`,
  `Papers.arxiv_2311_14021.greedyBhSeq_four_of_even`,
  `Papers.arxiv_2311_14021.greedyBhSeq_four_eq_mul_greedyBhFourFactor`,
  `Papers.arxiv_2311_14021.two_mul_greedyBhSeq_four`,
  `Papers.arxiv_2311_14021.cast_greedyBhSeq_four_rat`,
  `Papers.arxiv_2311_14021.cast_greedyBhSeq_four_real`.
* Floor-function representation $a_4(h) = \lfloor (h + 3) / 2 \rfloor h^2 + \lfloor 3h / 2 \rfloor
  + 1$: `Papers.arxiv_2311_14021.greedyBhSeq_four_eq_div_add`,
  `Papers.arxiv_2311_14021.cast_greedyBhSeq_four_eq_floor_rat`,
  `Papers.arxiv_2311_14021.cast_greedyBhSeq_four_eq_floor_real`.
* Initial-segment formulas, strict monotonicity in $h$ at $k = 4$, and small-$h$ specializations
  (shifted Mian–Chowla at $h = 2$ and OEIS A365300–A365304):
  `Papers.arxiv_2311_14021.greedyBhPrefix_four`,
  `Papers.arxiv_2311_14021.greedyBhSeq_four_lt_succ`,
  `Papers.arxiv_2311_14021.strictMonoOn_greedyBhSeq_four`,
  `Papers.arxiv_2311_14021.greedyBhSeq_two_four`,
  `Papers.arxiv_2311_14021.greedyBhSeq_three_four`,
  `Papers.arxiv_2311_14021.greedyBhSeq_four_four`,
  `Papers.arxiv_2311_14021.greedyBhSeq_five_four`,
  `Papers.arxiv_2311_14021.greedyBhSeq_six_four`,
  `Papers.arxiv_2311_14021.isAddSidonOfOrder_greedyBhPrefix_three_four`.
-/

@[expose] public section

namespace Papers.arxiv_2311_14021

/-! ### Exact Quasi-Polynomial Formula for $a_4(h)$ -/

/-- For every positive integer `h`, the fourth positive element `Nat.greedyBhSeq h 4` of the greedy
$B_h$-set equals `(h ^ 3 + 3 * h ^ 2 + 3 * h + 1) / 2` when `h` is odd and
`(h ^ 3 + 2 * h ^ 2 + 3 * h + 2) / 2` when `h` is even. -/
theorem greedyBhSeq_four {h : ℕ} (hh : 1 ≤ h) :
    Nat.greedyBhSeq h 4 =
      if Odd h then (h ^ 3 + 3 * h ^ 2 + 3 * h + 1) / 2
      else (h ^ 3 + 2 * h ^ 2 + 3 * h + 2) / 2 := by
  rcases eq_or_lt_of_le hh with rfl | hh2
  · simp only [Nat.greedyBhSeq_one_left, odd_one, ↓reduceIte]
    norm_num
  · exact le_antisymm (greedyBhSeq_four_le hh) (greedyBhSeq_four_ge hh2)

/-- Odd-order formula for the fourth positive element of the greedy $B_h$-set: for every odd
integer `h` with `1 ≤ h`, `Nat.greedyBhSeq h 4 = (h ^ 3 + 3 * h ^ 2 + 3 * h + 1) / 2`. -/
theorem greedyBhSeq_four_of_odd {h : ℕ} (hh : 1 ≤ h) (hodd : Odd h) :
    Nat.greedyBhSeq h 4 = (h ^ 3 + 3 * h ^ 2 + 3 * h + 1) / 2 := by
  simpa only [hodd, ↓reduceIte] using greedyBhSeq_four hh

/-- Factored odd-order formula for the fourth positive element of the greedy $B_h$-set: for every
odd integer `h` with `1 ≤ h`, `Nat.greedyBhSeq h 4 = (h + 1) ^ 3 / 2`. -/
theorem greedyBhSeq_four_of_odd_eq_succ_cube {h : ℕ} (hh : 1 ≤ h) (hodd : Odd h) :
    Nat.greedyBhSeq h 4 = (h + 1) ^ 3 / 2 := by
  rw [greedyBhSeq_four_of_odd hh hodd]
  congr 1
  ring

/-- Even-order formula for the fourth positive element of the greedy $B_h$-set: for every even
integer `h` with `1 ≤ h`, `Nat.greedyBhSeq h 4 = (h ^ 3 + 2 * h ^ 2 + 3 * h + 2) / 2`. -/
theorem greedyBhSeq_four_of_even {h : ℕ} (hh : 1 ≤ h) (heven : Even h) :
    Nat.greedyBhSeq h 4 = (h ^ 3 + 2 * h ^ 2 + 3 * h + 2) / 2 := by
  simpa only [Nat.not_odd_iff_even.mpr heven, ↓reduceIte] using greedyBhSeq_four hh

/-- Factorized formula identifying `Nat.greedyBhSeq h 4` with
`(h + 1) * Papers.arxiv_2311_14021.greedyBhFourFactor h` for every positive integer `h`. -/
theorem greedyBhSeq_four_eq_mul_greedyBhFourFactor {h : ℕ} (hh : 1 ≤ h) :
    Nat.greedyBhSeq h 4 = (h + 1) * greedyBhFourFactor h := by
  rw [greedyBhSeq_four hh, mul_greedyBhFourFactor_eq]

/-- Division-free doubling identity for `Nat.greedyBhSeq h 4` for `1 ≤ h`, witnessing that the
division by `2` in the cubic quasi-polynomial formula has zero remainder in both parity cases. -/
theorem two_mul_greedyBhSeq_four {h : ℕ} (hh : 1 ≤ h) :
    2 * Nat.greedyBhSeq h 4 =
      if Odd h then h ^ 3 + 3 * h ^ 2 + 3 * h + 1
      else h ^ 3 + 2 * h ^ 2 + 3 * h + 2 := by
  rw [greedyBhSeq_four_eq_mul_greedyBhFourFactor hh]
  calc 2 * ((h + 1) * greedyBhFourFactor h)
      = (h + 1) * (2 * greedyBhFourFactor h) := by ring
    _ = if Odd h then h ^ 3 + 3 * h ^ 2 + 3 * h + 1
        else h ^ 3 + 2 * h ^ 2 + 3 * h + 2 := by
        rw [two_mul_greedyBhFourFactor]
        split_ifs <;> ring

/-- Exact rational-division formula for `Nat.greedyBhSeq h 4` for every positive integer `h`. -/
theorem cast_greedyBhSeq_four_rat {h : ℕ} (hh : 1 ≤ h) :
    (Nat.greedyBhSeq h 4 : ℚ) =
      if Odd h then ((h : ℚ) ^ 3 + 3 * h ^ 2 + 3 * h + 1) / 2
      else ((h : ℚ) ^ 3 + 2 * h ^ 2 + 3 * h + 2) / 2 := by
  have h2 := two_mul_greedyBhSeq_four hh
  by_cases hodd : Odd h
  · simp only [hodd, ↓reduceIte] at h2 ⊢
    have hq : ((2 * Nat.greedyBhSeq h 4 : ℕ) : ℚ) =
        ((h ^ 3 + 3 * h ^ 2 + 3 * h + 1 : ℕ) : ℚ) := by exact_mod_cast h2
    push_cast at hq
    linarith
  · simp only [hodd, ↓reduceIte] at h2 ⊢
    have hq : ((2 * Nat.greedyBhSeq h 4 : ℕ) : ℚ) =
        ((h ^ 3 + 2 * h ^ 2 + 3 * h + 2 : ℕ) : ℚ) := by exact_mod_cast h2
    push_cast at hq
    linarith

/-- Exact real-division formula for `Nat.greedyBhSeq h 4` for every positive integer `h`. -/
theorem cast_greedyBhSeq_four_real {h : ℕ} (hh : 1 ≤ h) :
    (Nat.greedyBhSeq h 4 : ℝ) =
      if Odd h then ((h : ℝ) ^ 3 + 3 * h ^ 2 + 3 * h + 1) / 2
      else ((h : ℝ) ^ 3 + 2 * h ^ 2 + 3 * h + 2) / 2 := by
  have hq := congrArg (Rat.cast : ℚ → ℝ) (cast_greedyBhSeq_four_rat hh)
  split_ifs at hq ⊢ <;>
    · push_cast at hq
      exact hq

/-! ### Unified Floor-Function Formula -/

/-- Unified natural-number floor-division formula for `Nat.greedyBhSeq h 4`: for every `1 ≤ h`,
`Nat.greedyBhSeq h 4 = (h + 3) / 2 * h ^ 2 + 3 * h / 2 + 1`. -/
theorem greedyBhSeq_four_eq_div_add {h : ℕ} (hh : 1 ≤ h) :
    Nat.greedyBhSeq h 4 = (h + 3) / 2 * h ^ 2 + 3 * h / 2 + 1 := by
  rw [greedyBhSeq_four hh]
  by_cases hodd : Odd h
  · simp only [hodd, ↓reduceIte]
    obtain ⟨k, rfl⟩ := hodd
    have h1 : (2 * k + 1 + 3) / 2 = k + 2 := by omega
    have h2 : 3 * (2 * k + 1) / 2 = 3 * k + 1 := by omega
    have h3 : (2 * k + 1) ^ 3 + 3 * (2 * k + 1) ^ 2 + 3 * (2 * k + 1) + 1 =
        2 * ((k + 2) * (2 * k + 1) ^ 2 + (3 * k + 1) + 1) := by ring
    rw [h1, h2, h3, Nat.mul_div_right _ (by omega : 0 < 2)]
  · simp only [hodd, ↓reduceIte]
    obtain ⟨k, rfl⟩ := Nat.not_odd_iff_even.mp hodd
    have h1 : (k + k + 3) / 2 = k + 1 := by omega
    have h2 : 3 * (k + k) / 2 = 3 * k := by omega
    have h3 : (k + k) ^ 3 + 2 * (k + k) ^ 2 + 3 * (k + k) + 2 =
        2 * ((k + 1) * (k + k) ^ 2 + 3 * k + 1) := by ring
    rw [h1, h2, h3, Nat.mul_div_right _ (by omega : 0 < 2)]

private lemma floor_natCast_div_two {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [FloorRing K] (n : ℕ) :
    ⌊(n : K) / 2⌋ = ((n / 2 : ℕ) : ℤ) := by
  rw [Int.floor_eq_iff, Int.cast_natCast]
  have hle_nat : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
  have hlt_nat : n < 2 * (n / 2) + 2 := by omega
  have hle : ((2 * (n / 2) : ℕ) : K) ≤ (n : K) := by exact_mod_cast hle_nat
  have hlt : (n : K) < ((2 * (n / 2) + 2 : ℕ) : K) := by exact_mod_cast hlt_nat
  push_cast at hle hlt
  constructor <;> linarith

/-- Floor-function formula over `ℚ` for `Nat.greedyBhSeq h 4`: for every positive integer `h`,
`(Nat.greedyBhSeq h 4 : ℤ) = ⌊((h : ℚ) + 3) / 2⌋ * (h : ℤ) ^ 2 + ⌊3 * (h : ℚ) / 2⌋ + 1`. -/
theorem cast_greedyBhSeq_four_eq_floor_rat {h : ℕ} (hh : 1 ≤ h) :
    (Nat.greedyBhSeq h 4 : ℤ) =
      ⌊((h : ℚ) + 3) / 2⌋ * (h : ℤ) ^ 2 + ⌊3 * (h : ℚ) / 2⌋ + 1 := by
  have h1 : ⌊((h : ℚ) + 3) / 2⌋ = (((h + 3) / 2 : ℕ) : ℤ) := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using floor_natCast_div_two (K := ℚ) (h + 3)
  have h2 : ⌊3 * (h : ℚ) / 2⌋ = ((3 * h / 2 : ℕ) : ℤ) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using floor_natCast_div_two (K := ℚ) (3 * h)
  rw [h1, h2, greedyBhSeq_four_eq_div_add hh]
  push_cast
  ring

/-- Floor-function formula over `ℝ` for `Nat.greedyBhSeq h 4`: for every positive integer `h`,
`(Nat.greedyBhSeq h 4 : ℤ) = ⌊((h : ℝ) + 3) / 2⌋ * (h : ℤ) ^ 2 + ⌊3 * (h : ℝ) / 2⌋ + 1`. -/
theorem cast_greedyBhSeq_four_eq_floor_real {h : ℕ} (hh : 1 ≤ h) :
    (Nat.greedyBhSeq h 4 : ℤ) =
      ⌊((h : ℝ) + 3) / 2⌋ * (h : ℤ) ^ 2 + ⌊3 * (h : ℝ) / 2⌋ + 1 := by
  have h1 : ⌊((h : ℝ) + 3) / 2⌋ = (((h + 3) / 2 : ℕ) : ℤ) := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using floor_natCast_div_two (K := ℝ) (h + 3)
  have h2 : ⌊3 * (h : ℝ) / 2⌋ = ((3 * h / 2 : ℕ) : ℤ) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using floor_natCast_div_two (K := ℝ) (3 * h)
  rw [h1, h2, greedyBhSeq_four_eq_div_add hh]
  push_cast
  ring

/-! ### Five-Element Prefix, Monotonicity in $h$, and Concrete Evaluations -/

/-- Explicit evaluation of the five-element greedy $B_h$-prefix `Nat.greedyBhPrefix h 4` for every
positive integer `h`. -/
theorem greedyBhPrefix_four {h : ℕ} (hh : 1 ≤ h) :
    Nat.greedyBhPrefix h 4 =
      {0, 1, h + 1, h ^ 2 + h + 1, (h + 3) / 2 * h ^ 2 + 3 * h / 2 + 1} := by
  rw [Nat.greedyBhPrefix_succ, ← Nat.greedyBhSeq_succ, Nat.greedyBhPrefix_three hh,
    greedyBhSeq_four_eq_div_add hh]
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- Stepwise strict monotonicity of the fourth positive greedy $B_h$-term in the order `h`: for
every `1 ≤ h`, `Nat.greedyBhSeq h 4 < Nat.greedyBhSeq (h + 1) 4`. -/
theorem greedyBhSeq_four_lt_succ {h : ℕ} (hh : 1 ≤ h) :
    Nat.greedyBhSeq h 4 < Nat.greedyBhSeq (h + 1) 4 := by
  rw [greedyBhSeq_four_eq_div_add hh, greedyBhSeq_four_eq_div_add (by omega : 1 ≤ h + 1)]
  have hdiv : (h + 3) / 2 ≤ (h + 1 + 3) / 2 := by omega
  have hsq : h ^ 2 ≤ (h + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hmul : (h + 3) / 2 * h ^ 2 ≤ (h + 1 + 3) / 2 * (h + 1) ^ 2 := Nat.mul_le_mul hdiv hsq
  have hlin : 3 * h / 2 < 3 * (h + 1) / 2 := by omega
  omega

/-- The map `h ↦ Nat.greedyBhSeq h 4` is strictly increasing on `Set.Ici 1 = {h : ℕ | 1 ≤ h}`. -/
theorem strictMonoOn_greedyBhSeq_four :
    StrictMonoOn (fun h ↦ Nat.greedyBhSeq h 4) (Set.Ici 1) := by
  intro a ha b hb hab
  have ha1 : 1 ≤ a := ha
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hab)
  clear ha hb hab
  induction d with
  | zero => exact greedyBhSeq_four_lt_succ ha1
  | succ d ih => exact ih.trans (greedyBhSeq_four_lt_succ (by omega))

/-- At order `h = 2` (shifted Mian–Chowla sequence), the fourth positive greedy $B_2$-element is
`Nat.greedyBhSeq 2 4 = 12`. -/
theorem greedyBhSeq_two_four : Nat.greedyBhSeq 2 4 = 12 := by
  rw [greedyBhSeq_four_eq_div_add (by omega)]
  norm_num

/-- At order `h = 3`, the fourth positive greedy $B_3$-element is `Nat.greedyBhSeq 3 4 = 32`. -/
theorem greedyBhSeq_three_four : Nat.greedyBhSeq 3 4 = 32 := by
  rw [greedyBhSeq_four_eq_div_add (by omega)]
  norm_num

/-- At order `h = 4`, the fourth positive greedy $B_4$-element is `Nat.greedyBhSeq 4 4 = 55`. -/
theorem greedyBhSeq_four_four : Nat.greedyBhSeq 4 4 = 55 := by
  rw [greedyBhSeq_four_eq_div_add (by omega)]
  norm_num

/-- At order `h = 5`, the fourth positive greedy $B_5$-element is `Nat.greedyBhSeq 5 4 = 108`. -/
theorem greedyBhSeq_five_four : Nat.greedyBhSeq 5 4 = 108 := by
  rw [greedyBhSeq_four_eq_div_add (by omega)]
  norm_num

/-- At order `h = 6`, the fourth positive greedy $B_6$-element is `Nat.greedyBhSeq 6 4 = 154`. -/
theorem greedyBhSeq_six_four : Nat.greedyBhSeq 6 4 = 154 := by
  rw [greedyBhSeq_four_eq_div_add (by omega)]
  norm_num

/-- Certified five-element $B_3[1]$-prefix at order `h = 3`: `Nat.greedyBhPrefix 3 4` equals
`{0, 1, 4, 13, 32}` and forms an additive $B_3[1]$ set. -/
theorem isAddSidonOfOrder_greedyBhPrefix_three_four :
    Set.IsAddSidonOfOrder (({0, 1, 4, 13, 32} : Finset ℕ) : Set ℕ) 3 1 ∧
      Nat.greedyBhPrefix 3 4 = {0, 1, 4, 13, 32} := by
  have hpref : Nat.greedyBhPrefix 3 4 = {0, 1, 4, 13, 32} := by
    rw [greedyBhPrefix_four (by omega)]
    norm_num
  exact ⟨hpref ▸ Nat.isAddSidonOfOrder_greedyBhPrefix 3 4, hpref⟩

end Papers.arxiv_2311_14021
