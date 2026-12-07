module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michitaka Furuya, Shoichi Tsuchiya, "A New
   Strategy for Finding Spanning Trees without Small Degree Stems", arXiv:2303.03762v4,
   https://arxiv.org/abs/2303.03762, DOI: https://doi.org/10.37236/13074. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.IrreducibleSpanningTree.Defs

/-!
# Order Thresholds and Degree-Product Constants for `[2, k]`-Spanning Trees

Analytic threshold constants and algebraic inequalities governing the degree-sum and
degree-product existence theorems for `[2, k]`-spanning trees:

1. **Degree-sum order thresholds (`degSumOrderThreshold0`, `degSumOrderThreshold1`)**: minimal
   positive integers `n₀(k)` and `n₁(k)` for the radical degree-sum bounds, exact evaluations
   `n₀(2) = 295` and `n₁(2) = 1091`, cubic bound `k³ < n₁(k)`, linear order bounds `2k + 1 ≤ n`
   and `2k + 5 ≤ n`, and properties `(N1)`, `(N'1)`, `(N'2)`, and `(N'3)`.
2. **Degree-product coefficient (`degProdConst`)**: the constant `p_k`, its square factorization
   and square root `(3 c_k + √(c_k² + 4k² + 8k + 4)) / 2`, strict bound `2 c_k < √p_k`, and
   properties `(M1)`–`(M3)`.

## Main declarations

- `Papers.arxiv_2303_03762.degSumOrderThreshold0`,
  `Papers.arxiv_2303_03762.one_le_degSumOrderThreshold0`,
  `Papers.arxiv_2303_03762.sub_ge_zero_of_degSumOrderThreshold0_le`,
  `Papers.arxiv_2303_03762.degSumOrderThreshold0_le_iff`,
  `Papers.arxiv_2303_03762.two_mul_add_one_le_of_degSumOrderThreshold0_le`,
  `Papers.arxiv_2303_03762.degSumOrderThreshold0_two`
- `Papers.arxiv_2303_03762.degSumOrderThreshold1`,
  `Papers.arxiv_2303_03762.one_le_degSumOrderThreshold1`,
  `Papers.arxiv_2303_03762.sub_ge_zero_of_degSumOrderThreshold1_le`,
  `Papers.arxiv_2303_03762.degSumOrderThreshold1_le_iff`,
  `Papers.arxiv_2303_03762.cube_lt_degSumOrderThreshold1`,
  `Papers.arxiv_2303_03762.two_mul_sq_lt_stemFreeConst_mul_sqrt`,
  `Papers.arxiv_2303_03762.add_lt_div_four_of_degSumOrderThreshold1_le`,
  `Papers.arxiv_2303_03762.div_four_lt_of_degSumOrderThreshold1_le`,
  `Papers.arxiv_2303_03762.five_mul_sq_add_lt_div_four_of_degSumOrderThreshold1_le`,
  `Papers.arxiv_2303_03762.two_mul_add_five_le_of_degSumOrderThreshold1_le`,
  `Papers.arxiv_2303_03762.degSumOrderThreshold1_two`
- `Papers.arxiv_2303_03762.degProdConst`,
  `Papers.arxiv_2303_03762.degProdConst_eq_sq`,
  `Papers.arxiv_2303_03762.degProdConst_pos`,
  `Papers.arxiv_2303_03762.sqrt_degProdConst`,
  `Papers.arxiv_2303_03762.two_mul_stemFreeConst_lt_sqrt_degProdConst`,
  `Papers.arxiv_2303_03762.one_lt_stemFreeConst_mul_sub`,
  `Papers.arxiv_2303_03762.stemFreeConst_mul_sub_sub_one_pos`,
  `Papers.arxiv_2303_03762.sqrt_degProdConst_sub_mul_sub`,
  `Papers.arxiv_2303_03762.div_lt_degProdConst`

## Source correspondence

Corresponds to `arXiv:2303.03762v4` (`Part2_202412.tex`):
- `\label{sec1}` (lines 208–210, 229, 243–244, 293–297): `n_0(k)` (`degSumOrderThreshold0`,
  `degSumOrderThreshold0_two`), `n_1(k)` (`degSumOrderThreshold1`, `degSumOrderThreshold1_two`),
  and `p_k` (`degProdConst`).
- `\label{sec-pf-thm3}` (lines 569, 580–615, 1052):
  `two_mul_add_one_le_of_degSumOrderThreshold0_le`, `(N1)`
  (`sub_ge_zero_of_degSumOrderThreshold0_le`), `(N'1)`
  (`sub_ge_zero_of_degSumOrderThreshold1_le`), `cube_lt_degSumOrderThreshold1`,
  `\label{eq-3-new1}` (`two_mul_sq_lt_stemFreeConst_mul_sqrt`), `(N'2)`
  (`add_lt_div_four_of_degSumOrderThreshold1_le`, `div_four_lt_of_degSumOrderThreshold1_le`),
  `(N'3)` (`five_mul_sq_add_lt_div_four_of_degSumOrderThreshold1_le`), and
  `two_mul_add_five_le_of_degSumOrderThreshold1_le`.
- `\label{sec-pf-thm4}` (lines 1088–1113): `\label{eq-thm4-pk-1}` (`degProdConst_eq_sq`,
  `sqrt_degProdConst`, `two_mul_stemFreeConst_lt_sqrt_degProdConst`), `(M1)`
  (`one_lt_stemFreeConst_mul_sub`, `stemFreeConst_mul_sub_sub_one_pos`), `(M2)`
  (`div_lt_degProdConst`), and `(M3)` (`sqrt_degProdConst_sub_mul_sub`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_03762

open SimpleGraph

/-! ### 1. Order Thresholds `n₀(k)` and `n₁(k)` for Degree-Sum Conditions -/

section OrderThresholds

private lemma exists_nat_ge_mul_sqrt_add (a b : ℝ) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀, a * Real.sqrt (n : ℝ) + b ≤ (n : ℝ) := by
  let M : ℕ := Nat.ceil a + Nat.ceil b + 1
  have hM1 : 1 ≤ M := by omega
  refine ⟨M ^ 2, by nlinarith, fun n hn ↦ ?_⟩
  have hM_le_sqrt : (M : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_sq (Nat.cast_nonneg M)]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hsqrt_ge_one : 1 ≤ Real.sqrt (n : ℝ) := le_trans (by exact_mod_cast hM1) hM_le_sqrt
  have hn_eq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg n)
  have hmul : (M : ℝ) * Real.sqrt (n : ℝ) ≤ (n : ℝ) := by nlinarith [Real.sqrt_nonneg (n : ℝ)]
  have hexp : (M : ℝ) * Real.sqrt (n : ℝ) =
      (Nat.ceil a : ℝ) * Real.sqrt (n : ℝ) + ((Nat.ceil b : ℝ) + 1) * Real.sqrt (n : ℝ) := by
    push_cast [M]; ring
  have ha_le : a * Real.sqrt (n : ℝ) ≤ (Nat.ceil a : ℝ) * Real.sqrt (n : ℝ) :=
    mul_le_mul_of_nonneg_right (Nat.le_ceil a) (Real.sqrt_nonneg _)
  have hb_le : b ≤ ((Nat.ceil b : ℝ) + 1) * Real.sqrt (n : ℝ) :=
    le_trans (by linarith [Nat.le_ceil b]) (le_mul_of_one_le_right (by positivity) hsqrt_ge_one)
  linarith

private lemma mul_sqrt_le_of_sq_le {c x : ℝ} {n : ℕ} (hx : 0 ≤ x)
    (hsq : c ^ 2 * (n : ℝ) ≤ x ^ 2) : c * Real.sqrt (n : ℝ) ≤ x := by
  refine le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) hx ?_
  rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]

private lemma not_mul_sqrt_le_of_sq_gt {c m x : ℝ} (hc : 0 ≤ c) (hm : 0 ≤ m)
    (hgt : x ^ 2 < c ^ 2 * m) : ¬ c * Real.sqrt m ≤ x := fun hle ↦ by
  have hsq : (c * Real.sqrt m) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by positivity) hle 2
  rw [mul_pow, Real.sq_sqrt hm] at hsq; linarith

/-- Existence of a positive integer `n₀` above which `n - 4 c_k √n - 2k² - 4k - 4 ≥ 0` holds
permanently. -/
theorem exists_degSumOrderThreshold0 (k : ℕ) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀,
      0 ≤ (n : ℝ) - 4 * stemFreeConst k * Real.sqrt (n : ℝ) -
        2 * (k : ℝ) ^ 2 - 4 * (k : ℝ) - 4 := by
  obtain ⟨n₀, hn₀, hall⟩ :=
    exists_nat_ge_mul_sqrt_add (4 * stemFreeConst k) (2 * (k : ℝ) ^ 2 + 4 * (k : ℝ) + 4)
  exact ⟨n₀, hn₀, fun n hn ↦ by linarith [hall n hn]⟩

/-- The smallest positive integer `n₀(k)` such that `n - 4 c_k √n - 2k² - 4k - 4 ≥ 0` holds for
every integer `n ≥ n₀(k)`. -/
noncomputable def degSumOrderThreshold0 (k : ℕ) : ℕ := by
  classical exact Nat.find (exists_degSumOrderThreshold0 k)

/-- The order threshold `n₀(k)` is a positive integer (`1 ≤ n₀(k)`). -/
theorem one_le_degSumOrderThreshold0 (k : ℕ) : 1 ≤ degSumOrderThreshold0 k := by
  classical rw [degSumOrderThreshold0]; exact (Nat.find_spec (exists_degSumOrderThreshold0 k)).1

/-- Property `(N1)`: for every integer `n ≥ n₀(k)`, `0 ≤ n - 4 c_k √n - 2k² - 4k - 4`. -/
theorem sub_ge_zero_of_degSumOrderThreshold0_le {k n : ℕ} (hn : degSumOrderThreshold0 k ≤ n) :
    0 ≤ (n : ℝ) - 4 * stemFreeConst k * Real.sqrt (n : ℝ) -
      2 * (k : ℝ) ^ 2 - 4 * (k : ℝ) - 4 := by
  classical
  rw [degSumOrderThreshold0] at hn
  exact (Nat.find_spec (exists_degSumOrderThreshold0 k)).2 n hn

/-- Minimality characterization of `degSumOrderThreshold0`: for `m ≥ 1`, `n₀(k) ≤ m` if and only
if `n - 4 c_k √n - 2k² - 4k - 4 ≥ 0` holds for all `n ≥ m`. -/
theorem degSumOrderThreshold0_le_iff {k m : ℕ} (hm : 1 ≤ m) :
    degSumOrderThreshold0 k ≤ m ↔ ∀ n ≥ m,
      0 ≤ (n : ℝ) - 4 * stemFreeConst k * Real.sqrt (n : ℝ) -
        2 * (k : ℝ) ^ 2 - 4 * (k : ℝ) - 4 := by
  classical
  refine ⟨fun hle n hnm ↦ sub_ge_zero_of_degSumOrderThreshold0_le (hle.trans hnm), fun hall ↦ ?_⟩
  rw [degSumOrderThreshold0]; exact Nat.find_min' (exists_degSumOrderThreshold0 k) ⟨hm, hall⟩

/-- Every `n ≥ n₀(k)` satisfies `2k + 1 ≤ n`. -/
theorem two_mul_add_one_le_of_degSumOrderThreshold0_le {k n : ℕ}
    (hn : degSumOrderThreshold0 k ≤ n) : 2 * k + 1 ≤ n := by
  have h := sub_ge_zero_of_degSumOrderThreshold0_le hn
  have hnn : 0 ≤ 4 * stemFreeConst k * Real.sqrt (n : ℝ) :=
    mul_nonneg (mul_nonneg (by norm_num) (stemFreeConst_nonneg k)) (Real.sqrt_nonneg _)
  have hcast : (2 * (k : ℝ) + 1) ≤ (n : ℝ) := by
    linarith [sq_nonneg (k : ℝ), Nat.cast_nonneg (α := ℝ) k]
  exact_mod_cast hcast

/-- Exact evaluation `n₀(2) = 295`. -/
theorem degSumOrderThreshold0_two : degSumOrderThreshold0 2 = 295 := by
  apply le_antisymm
  · rw [degSumOrderThreshold0_le_iff (by decide : 1 ≤ 295)]
    intro n hn; rw [stemFreeConst_two]
    have hn_cast : (295 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h16 : 16 * Real.sqrt (n : ℝ) ≤ (n : ℝ) - 20 := mul_sqrt_le_of_sq_le (by linarith) (by
      have : ((n : ℝ) - 20) ^ 2 - 16 ^ 2 * (n : ℝ) = ((n : ℝ) - 295) * ((n : ℝ) - 1) + 105 := by
        ring
      linarith [mul_nonneg (sub_nonneg.mpr hn_cast) (show 0 ≤ (n : ℝ) - 1 by linarith)])
    norm_num at h16 ⊢; linarith
  · by_contra! hlt
    have h294 := sub_ge_zero_of_degSumOrderThreshold0_le (Nat.le_of_lt_succ hlt : _ ≤ 294)
    rw [stemFreeConst_two] at h294
    exact not_mul_sqrt_le_of_sq_gt (c := 16) (m := 294) (x := 274)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num at h294; linarith)

/-- Existence of a positive integer `n₁` above which
`(n + 2k - 2) / 4 - 2 c_k √n - k² - 2k - 1 ≥ 0` holds permanently. -/
theorem exists_degSumOrderThreshold1 (k : ℕ) :
    ∃ n₁ : ℕ, 1 ≤ n₁ ∧ ∀ n ≥ n₁,
      0 ≤ ((n : ℝ) + 2 * (k : ℝ) - 2) / 4 -
        2 * stemFreeConst k * Real.sqrt (n : ℝ) - (k : ℝ) ^ 2 - 2 * (k : ℝ) - 1 := by
  obtain ⟨n₁, hn₁, hall⟩ :=
    exists_nat_ge_mul_sqrt_add (8 * stemFreeConst k) (4 * (k : ℝ) ^ 2 + 6 * (k : ℝ) + 6)
  exact ⟨n₁, hn₁, fun n hn ↦ by linarith [hall n hn]⟩

/-- The smallest positive integer `n₁(k)` such that `(n + 2k - 2) / 4 - 2 c_k √n - k² - 2k - 1 ≥ 0`
holds for every integer `n ≥ n₁(k)`. -/
noncomputable def degSumOrderThreshold1 (k : ℕ) : ℕ := by
  classical exact Nat.find (exists_degSumOrderThreshold1 k)

/-- The order threshold `n₁(k)` is a positive integer (`1 ≤ n₁(k)`). -/
theorem one_le_degSumOrderThreshold1 (k : ℕ) : 1 ≤ degSumOrderThreshold1 k := by
  classical rw [degSumOrderThreshold1]; exact (Nat.find_spec (exists_degSumOrderThreshold1 k)).1

/-- Property `(N'1)`: for every integer `n ≥ n₁(k)`,
`0 ≤ (n + 2k - 2) / 4 - 2 c_k √n - k² - 2k - 1`. -/
theorem sub_ge_zero_of_degSumOrderThreshold1_le {k n : ℕ} (hn : degSumOrderThreshold1 k ≤ n) :
    0 ≤ ((n : ℝ) + 2 * (k : ℝ) - 2) / 4 -
      2 * stemFreeConst k * Real.sqrt (n : ℝ) - (k : ℝ) ^ 2 - 2 * (k : ℝ) - 1 := by
  classical
  rw [degSumOrderThreshold1] at hn
  exact (Nat.find_spec (exists_degSumOrderThreshold1 k)).2 n hn

/-- Minimality characterization of `degSumOrderThreshold1`: for `m ≥ 1`, `n₁(k) ≤ m` if and only
if `(n + 2k - 2) / 4 - 2 c_k √n - k² - 2k - 1 ≥ 0` holds for all `n ≥ m`. -/
theorem degSumOrderThreshold1_le_iff {k m : ℕ} (hm : 1 ≤ m) :
    degSumOrderThreshold1 k ≤ m ↔ ∀ n ≥ m,
      0 ≤ ((n : ℝ) + 2 * (k : ℝ) - 2) / 4 -
        2 * stemFreeConst k * Real.sqrt (n : ℝ) - (k : ℝ) ^ 2 - 2 * (k : ℝ) - 1 := by
  classical
  refine ⟨fun hle n hnm ↦ sub_ge_zero_of_degSumOrderThreshold1_le (hle.trans hnm), fun hall ↦ ?_⟩
  rw [degSumOrderThreshold1]; exact Nat.find_min' (exists_degSumOrderThreshold1 k) ⟨hm, hall⟩

/-- Strict cubic lower bound `k³ < n₁(k)` for every `2 ≤ k`. -/
theorem cube_lt_degSumOrderThreshold1 {k : ℕ} (hk : 2 ≤ k) : k ^ 3 < degSumOrderThreshold1 k := by
  by_contra! hle
  have hspec := sub_ge_zero_of_degSumOrderThreshold1_le hle
  rw [Nat.cast_pow] at hspec
  have hck : Real.sqrt ((k : ℝ) ^ 3) < stemFreeConst k := sqrt_cube_lt_stemFreeConst hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hsqrt_pos : 0 < Real.sqrt ((k : ℝ) ^ 3) := Real.sqrt_pos.mpr (by positivity)
  have hmul : 2 * (k : ℝ) ^ 3 < 2 * stemFreeConst k * Real.sqrt ((k : ℝ) ^ 3) := by
    nlinarith [Real.mul_self_sqrt (show 0 ≤ (k : ℝ) ^ 3 by positivity)]
  linarith [sq_nonneg (k : ℝ), show 0 < (k : ℝ) ^ 3 by positivity]

/-- For `2 ≤ k` and `n ≥ n₁(k)`, `2k² < c_k √n`. -/
theorem two_mul_sq_lt_stemFreeConst_mul_sqrt {k n : ℕ} (hk : 2 ≤ k)
    (hn : degSumOrderThreshold1 k ≤ n) :
    2 * (k : ℝ) ^ 2 < stemFreeConst k * Real.sqrt (n : ℝ) := by
  have hlt_cast : (k : ℝ) ^ 3 < (n : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (cube_lt_degSumOrderThreshold1 hk) hn
  have hcube_lt : (k : ℝ) ^ 3 < stemFreeConst k * Real.sqrt (n : ℝ) := by
    calc
      (k : ℝ) ^ 3 = Real.sqrt ((k : ℝ) ^ 3) * Real.sqrt ((k : ℝ) ^ 3) :=
        (Real.mul_self_sqrt (by positivity)).symm
      _ < stemFreeConst k * Real.sqrt (n : ℝ) :=
        mul_lt_mul'' (sqrt_cube_lt_stemFreeConst hk) (Real.sqrt_lt_sqrt (by positivity) hlt_cast)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
  nlinarith [sq_nonneg (k : ℝ)]

/-- Lower part of property `(N'2)`: for `2 ≤ k` and `n ≥ n₁(k)`,
`c_k √n + 3k² + 2k + 1 < (n + 2k - 2) / 4`. -/
theorem add_lt_div_four_of_degSumOrderThreshold1_le {k n : ℕ} (hk : 2 ≤ k)
    (hn : degSumOrderThreshold1 k ≤ n) :
    stemFreeConst k * Real.sqrt (n : ℝ) + 3 * (k : ℝ) ^ 2 + 2 * (k : ℝ) + 1 <
      ((n : ℝ) + 2 * (k : ℝ) - 2) / 4 := by
  linarith [sub_ge_zero_of_degSumOrderThreshold1_le hn, two_mul_sq_lt_stemFreeConst_mul_sqrt hk hn]

/-- Upper part of property `(N'2)`: for `2 ≤ k` and `n ≥ n₁(k)`, `(n + 2k - 2) / 4 < n`. -/
theorem div_four_lt_of_degSumOrderThreshold1_le {k n : ℕ} (hk : 2 ≤ k)
    (hn : degSumOrderThreshold1 k ≤ n) :
    ((n : ℝ) + 2 * (k : ℝ) - 2) / 4 < (n : ℝ) := by
  have hlt_cast : (k : ℝ) ^ 3 < (n : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (cube_lt_degSumOrderThreshold1 hk) hn
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
  have hk_sq : 4 ≤ (k : ℝ) ^ 2 := by nlinarith
  nlinarith

/-- Property `(N'3)`: for `2 ≤ k` and `n ≥ n₁(k)`, `5k² + 2k + 1 < (n + 2k - 2) / 4`. -/
theorem five_mul_sq_add_lt_div_four_of_degSumOrderThreshold1_le {k n : ℕ} (hk : 2 ≤ k)
    (hn : degSumOrderThreshold1 k ≤ n) :
    5 * (k : ℝ) ^ 2 + 2 * (k : ℝ) + 1 < ((n : ℝ) + 2 * (k : ℝ) - 2) / 4 := by
  linarith [add_lt_div_four_of_degSumOrderThreshold1_le hk hn,
    two_mul_sq_lt_stemFreeConst_mul_sqrt hk hn]

/-- Every `n ≥ n₁(k)` with `2 ≤ k` satisfies `2k + 5 ≤ n` (equivalently `k + 1 ≤ (n - 3) / 2`). -/
theorem two_mul_add_five_le_of_degSumOrderThreshold1_le {k n : ℕ} (hk : 2 ≤ k)
    (hn : degSumOrderThreshold1 k ≤ n) : 2 * k + 5 ≤ n := by
  have h := five_mul_sq_add_lt_div_four_of_degSumOrderThreshold1_le hk hn
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
  have hcast : (2 * (k : ℝ) + 5) ≤ (n : ℝ) := by linarith [sq_nonneg (k : ℝ)]
  exact_mod_cast hcast

/-- Exact evaluation `n₁(2) = 1091`. -/
theorem degSumOrderThreshold1_two : degSumOrderThreshold1 2 = 1091 := by
  apply le_antisymm
  · rw [degSumOrderThreshold1_le_iff (by decide : 1 ≤ 1091)]
    intro n hn; rw [stemFreeConst_two]
    have hn_cast : (1091 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h32 : 32 * Real.sqrt (n : ℝ) ≤ (n : ℝ) - 34 := mul_sqrt_le_of_sq_le (by linarith) (by
      have : ((n : ℝ) - 34) ^ 2 - 32 ^ 2 * (n : ℝ) = ((n : ℝ) - 1091) * ((n : ℝ) - 1) + 65 := by
        ring
      linarith [mul_nonneg (sub_nonneg.mpr hn_cast) (show 0 ≤ (n : ℝ) - 1 by linarith)])
    norm_num at h32 ⊢; linarith
  · by_contra! hlt
    have h1090 := sub_ge_zero_of_degSumOrderThreshold1_le (Nat.le_of_lt_succ hlt : _ ≤ 1090)
    rw [stemFreeConst_two] at h1090
    exact not_mul_sqrt_le_of_sq_gt (c := 32) (m := 1090) (x := 1056)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num at h1090; linarith)

end OrderThresholds

/-! ### 2. Degree-Product Constant `p_k` and Properties `(M1)`–`(M3)` -/

section DegProdConst

/-- The degree-product threshold constant
`p_k = (5 c_k² + 3 c_k √(c_k² + 4k² + 8k + 4)) / 2 + k² + 2k + 1`. -/
noncomputable def degProdConst (k : ℕ) : ℝ :=
  (5 * stemFreeConst k ^ 2 +
    3 * stemFreeConst k * Real.sqrt (stemFreeConst k ^ 2 + 4 * (k : ℝ) ^ 2 + 8 * (k : ℝ) + 4)) /
    2 + (k : ℝ) ^ 2 + 2 * (k : ℝ) + 1

theorem degProdConst_def (k : ℕ) :
    degProdConst k =
      (5 * stemFreeConst k ^ 2 + 3 * stemFreeConst k *
        Real.sqrt (stemFreeConst k ^ 2 + 4 * (k : ℝ) ^ 2 + 8 * (k : ℝ) + 4)) / 2 +
        (k : ℝ) ^ 2 + 2 * (k : ℝ) + 1 := by rfl

/-- Squared factorization `p_k = ((3 c_k + √(c_k² + 4k² + 8k + 4)) / 2)²`. -/
theorem degProdConst_eq_sq (k : ℕ) :
    degProdConst k =
      ((3 * stemFreeConst k +
        Real.sqrt (stemFreeConst k ^ 2 + 4 * (k : ℝ) ^ 2 + 8 * (k : ℝ) + 4)) / 2) ^ 2 := by
  let r := Real.sqrt (stemFreeConst k ^ 2 + 4 * (k : ℝ) ^ 2 + 8 * (k : ℝ) + 4)
  have hsq : r ^ 2 = stemFreeConst k ^ 2 + 4 * (k : ℝ) ^ 2 + 8 * (k : ℝ) + 4 :=
    Real.sq_sqrt (by positivity)
  calc
    degProdConst k = (5 * stemFreeConst k ^ 2 + 3 * stemFreeConst k * r) / 2 +
        (k : ℝ) ^ 2 + 2 * (k : ℝ) + 1 := rfl
    _ = (9 * stemFreeConst k ^ 2 + 6 * stemFreeConst k * r +
          (stemFreeConst k ^ 2 + 4 * (k : ℝ) ^ 2 + 8 * (k : ℝ) + 4)) / 4 := by ring
    _ = (9 * stemFreeConst k ^ 2 + 6 * stemFreeConst k * r + r ^ 2) / 4 := by rw [← hsq]
    _ = ((3 * stemFreeConst k + r) / 2) ^ 2 := by ring

/-- Positivity of `p_k` for every `k : ℕ`. -/
theorem degProdConst_pos (k : ℕ) : 0 < degProdConst k := by
  rw [degProdConst_def]
  have h1 : 0 ≤ 3 * stemFreeConst k *
      Real.sqrt (stemFreeConst k ^ 2 + 4 * (k : ℝ) ^ 2 + 8 * (k : ℝ) + 4) :=
    mul_nonneg (mul_nonneg (by norm_num) (stemFreeConst_nonneg k)) (Real.sqrt_nonneg _)
  linarith [show 0 ≤ 5 * stemFreeConst k ^ 2 by positivity,
    show 0 ≤ (k : ℝ) ^ 2 + 2 * (k : ℝ) by positivity]

/-- Exact formula for `√p_k = (3 c_k + √(c_k² + 4k² + 8k + 4)) / 2`. -/
theorem sqrt_degProdConst (k : ℕ) :
    Real.sqrt (degProdConst k) =
      (3 * stemFreeConst k +
        Real.sqrt (stemFreeConst k ^ 2 + 4 * (k : ℝ) ^ 2 + 8 * (k : ℝ) + 4)) / 2 := by
  have hnn : 0 ≤ (3 * stemFreeConst k +
      Real.sqrt (stemFreeConst k ^ 2 + 4 * (k : ℝ) ^ 2 + 8 * (k : ℝ) + 4)) / 2 :=
    div_nonneg (add_nonneg (mul_nonneg (by norm_num) (stemFreeConst_nonneg k))
      (Real.sqrt_nonneg _)) (by norm_num)
  rw [degProdConst_eq_sq, Real.sqrt_sq hnn]

/-- Strict inequality `2 c_k < √p_k` for every `k : ℕ`. -/
theorem two_mul_stemFreeConst_lt_sqrt_degProdConst (k : ℕ) :
    2 * stemFreeConst k < Real.sqrt (degProdConst k) := by
  rw [sqrt_degProdConst]
  have hc_lt : stemFreeConst k <
      Real.sqrt (stemFreeConst k ^ 2 + 4 * (k : ℝ) ^ 2 + 8 * (k : ℝ) + 4) := by
    conv_lhs => rw [← Real.sqrt_sq (stemFreeConst_nonneg k)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _)
      (by linarith [show 0 ≤ 4 * (k : ℝ) ^ 2 + 8 * (k : ℝ) by positivity])
  linarith

/-- Property `(M1)` in inequality form: `1 < c_k (√p_k - c_k)` for all `2 ≤ k`. -/
theorem one_lt_stemFreeConst_mul_sub {k : ℕ} (hk : 2 ≤ k) :
    1 < stemFreeConst k * (Real.sqrt (degProdConst k) - stemFreeConst k) := by
  nlinarith [four_le_stemFreeConst hk, two_mul_stemFreeConst_lt_sqrt_degProdConst k]

/-- Property `(M1)` in positivity form: `0 < c_k (√p_k - c_k) - 1` for all `2 ≤ k`. -/
theorem stemFreeConst_mul_sub_sub_one_pos {k : ℕ} (hk : 2 ≤ k) :
    0 < stemFreeConst k * (Real.sqrt (degProdConst k) - stemFreeConst k) - 1 := by
  linarith [one_lt_stemFreeConst_mul_sub hk]

/-- Property `(M3)`: `(√p_k - 2 c_k)(√p_k - c_k) = k² + 2k + 1`. -/
theorem sqrt_degProdConst_sub_mul_sub (k : ℕ) :
    (Real.sqrt (degProdConst k) - 2 * stemFreeConst k) *
      (Real.sqrt (degProdConst k) - stemFreeConst k) =
      (k : ℝ) ^ 2 + 2 * (k : ℝ) + 1 := by
  rw [sqrt_degProdConst]
  let r := Real.sqrt (stemFreeConst k ^ 2 + 4 * (k : ℝ) ^ 2 + 8 * (k : ℝ) + 4)
  have hsq : r ^ 2 = stemFreeConst k ^ 2 + 4 * (k : ℝ) ^ 2 + 8 * (k : ℝ) + 4 :=
    Real.sq_sqrt (by positivity)
  calc
    ((3 * stemFreeConst k + r) / 2 - 2 * stemFreeConst k) *
        ((3 * stemFreeConst k + r) / 2 - stemFreeConst k)
      = (r ^ 2 - stemFreeConst k ^ 2) / 4 := by ring
    _ = (k : ℝ) ^ 2 + 2 * (k : ℝ) + 1 := by rw [hsq]; ring

/-- Property `(M2)`: `k √p_k / (√p_k - c_k) < p_k` for every `k : ℕ`. -/
theorem div_lt_degProdConst (k : ℕ) :
    (k : ℝ) * Real.sqrt (degProdConst k) / (Real.sqrt (degProdConst k) - stemFreeConst k) <
      degProdConst k := by
  have hc0 : 0 ≤ stemFreeConst k := stemFreeConst_nonneg k
  have h2c : 2 * stemFreeConst k < Real.sqrt (degProdConst k) :=
    two_mul_stemFreeConst_lt_sqrt_degProdConst k
  rw [div_lt_iff₀ (by linarith)]
  have hk_lt : (k : ℝ) < Real.sqrt (degProdConst k) *
      (Real.sqrt (degProdConst k) - stemFreeConst k) := by
    nlinarith [sqrt_degProdConst_sub_mul_sub k, sq_nonneg (k : ℝ), Nat.cast_nonneg (α := ℝ) k]
  nlinarith [Real.sqrt_pos.mpr (degProdConst_pos k), Real.mul_self_sqrt (degProdConst_pos k).le]

end DegProdConst

end Papers.arxiv_2303_03762
