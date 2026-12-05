module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, "Proof of a conjecture of
   Krawchuk and Rampersad", arXiv:2301.11473v1, https://arxiv.org/abs/2301.11473v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2301_11473.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.LiminfLimsup

import «Papers».arxiv_2301_11473.ClosedForms
import «Papers».arxiv_2301_11473.ExceptionalSets
import «Papers».arxiv_2301_11473.LowerBoundRec
import «Papers».arxiv_2301_11473.ThueMorseCyclic
import Mathlib.Tactic

/-!
# Lower Bound on Cyclic Complexity of Thue–Morse (Section 4)

This module transfers Lemma 6 (i)–(vii), the simultaneous lower-bound induction, Theorem 5
(`c n ≥ (4 / 3) * n - 4`), and the `setB` equality characterization from `ClosedForms` and
`LowerBoundRec` onto the actual cyclic complexity `c` over `ℝ`, and establishes Corollary 7
(`Filter.liminf (fun n ↦ (c n : ℝ) / n) Filter.atTop = 4 / 3`) and Theorem 8
(`(c n : ℝ) = (4 / 3) * n - 4 ↔ n ∈ setJ`).

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2301.11473».c_setA_ge`, `c_setB_ge`, `c_setD_eq`, `c_setJ_eq`, `c_setJ_closed`,
  `c_four_setJ_add_three_eq`, `c_four_setJ_add_three_ge`, `c_two_setJ_add_three_eq`,
  `c_two_setJ_sub_five_eq`, `lemma_six`: Lemma 6 (i)–(vii) on `c`.
* `Papers.«arxiv-2301.11473».lower_bound_sim`, `theorem_five`: simultaneous induction and
  Theorem 5 on `c`.
* `Papers.«arxiv-2301.11473».corollary_seven`: `liminf c(n)/n = 4/3`.
* `Papers.«arxiv-2301.11473».c_setB_eq_iff`, `theorem_eight`: equality characterization
  `c n = (4 / 3) * n - 4 ↔ n ∈ setJ`.

## Source correspondence

Corresponds to Section 4 (`kraw4.tex:465-734`) in `kraw4.tex`
(`arXiv:2301.11473`):
* Theorem 5 (`kraw4.tex:470-473`): `theorem_five`
* Lemma 6 (`kraw4.tex:489-513`): `lemma_six` and component lemmas
* Simultaneous induction (`kraw4.tex:554-707`): `lower_bound_sim`
* Corollary 7 (`kraw4.tex:709-711`): `corollary_seven`
* Theorem 8 (`kraw4.tex:714-716`): `theorem_eight`
-/

public section

namespace Papers.arxiv_2301_11473

private lemma rat_le_real_of_rat_le {a b : ℚ} (h : a ≤ b) : (a : ℝ) ≤ (b : ℝ) :=
  Rat.cast_le.mpr h

private lemma rat_eq_real_of_rat_eq {a b : ℚ} (h : a = b) : (a : ℝ) = (b : ℝ) :=
  congrArg (Rat.cast (K := ℝ)) h

/-! ### Lemma 6 (i)–(vii) on `c` -/

/-- Lower bound on `setA`: `c n ≥ (4 / 3) * n - 2` for `n ∈ setA` (Lemma 6 (i)). -/
theorem c_setA_ge {n : ℕ} (hn : n ∈ setA) : (4 / 3 : ℝ) * n - 2 ≤ c n := by
  have hr := rat_le_real_of_rat_le (cRec_setA_ge hn)
  push_cast at hr
  simpa only [c_eq_cRec] using hr

/-- Lower bound on `setB`: `c n ≥ (4 / 3) * n - 4` for `n ∈ setB` (Lemma 6 (ii)). -/
theorem c_setB_ge {n : ℕ} (hn : n ∈ setB) : (4 / 3 : ℝ) * n - 4 ≤ c n := by
  have hr := rat_le_real_of_rat_le (cRec_setB_ge hn)
  push_cast at hr
  simpa only [c_eq_cRec] using hr

/-- Exact recurrence on `setD`: `c n = 2 * c ((n + 3) / 4) + c ((n + 1) / 2)` for `n ∈ setD`
(Lemma 6 (iii)). -/
theorem c_setD_eq {n : ℕ} (hn : n ∈ setD) : c n = 2 * c ((n + 3) / 4) + c ((n + 1) / 2) := by
  simp only [c_eq_cRec]
  exact cRec_setD_eq hn

/-- Exact linear formula on `setJ`: `c n = (4 / 3) * n - 4` for `n ∈ setJ`. -/
theorem c_setJ_eq {n : ℕ} (hn : n ∈ setJ) : (c n : ℝ) = (4 / 3 : ℝ) * n - 4 := by
  have hr := rat_eq_real_of_rat_eq (cRec_setJ_eq hn)
  push_cast at hr
  simpa only [c_eq_cRec] using hr

/-- Closed forms for `c` on `setJ` (`i ≥ 1`, `j ≥ 0`, Lemma 6 (iv)). -/
theorem c_setJ_closed {i j : ℕ} (hi : 1 ≤ i) :
    (c ((2 ^ (2 * i + 1) + 1) * 2 ^ j) : ℝ) =
        (8 / 3) * (2 : ℝ) ^ (2 * i + j) + (4 / 3) * (2 : ℝ) ^ j - 4 ∧
      (c ((2 ^ (2 * i + 1) + 1) * 2 ^ j) : ℝ) =
        (4 / 3) * (((2 ^ (2 * i + 1) + 1) * 2 ^ j : ℕ) : ℝ) - 4 := by
  refine ⟨?_, c_setJ_eq (mem_setJ_iff.mpr ⟨i, j, hi, rfl⟩)⟩
  have hr := rat_eq_real_of_rat_eq (cRec_setJ (j := j) hi)
  push_cast at hr
  simpa only [c_eq_cRec] using hr

/-- Exact closed form for `c` on `4 * setJ + 3` (`i ≥ 1`, `j ≥ 0`, Lemma 6 (v)). -/
theorem c_four_setJ_add_three_eq {i j : ℕ} (hi : 1 ≤ i) :
    (c ((2 ^ (2 * i + 1) + 1) * 2 ^ (j + 2) + 3) : ℝ) =
      (104 * (2 : ℝ) ^ (2 * i + j) + 64 * (2 : ℝ) ^ j +
        4 * (2 : ℝ) ^ (2 * i) * (-1 : ℝ) ^ j - 10 * (-1 : ℝ) ^ j + 18) / 9 := by
  have hr := rat_eq_real_of_rat_eq (cRec_four_setJ_add_three (j := j) hi)
  push_cast at hr
  simpa only [c_eq_cRec] using hr

/-- Lower bound for `c` on `4 * setJ + 3` with `(i, j) ≠ (1, 0)` (Lemma 6 (v) inequality). -/
theorem c_four_setJ_add_three_ge {i j : ℕ} (hi : 1 ≤ i) (hij : (i, j) ≠ (1, 0)) :
    (4 * (((2 ^ (2 * i + 1) + 1) * 2 ^ (j + 2) + 3 : ℕ) : ℝ) + 16) / 3 ≤
      c ((2 ^ (2 * i + 1) + 1) * 2 ^ (j + 2) + 3) := by
  have hr := rat_le_real_of_rat_le (cRec_four_setJ_add_three_ge hi hij)
  push_cast at hr ⊢
  simpa only [c_eq_cRec] using hr

/-- Exact closed form for `c` on `2 * setJ + 3` (`i ≥ 1`, `j ≥ 1`, Lemma 6 (vi)). -/
theorem c_two_setJ_add_three_eq {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    (c ((2 ^ (2 * i + 1) + 1) * 2 ^ (j + 1) + 3) : ℝ) =
      (52 * (2 : ℝ) ^ (2 * i + j) + 32 * (2 : ℝ) ^ j -
        4 * (2 : ℝ) ^ (2 * i) * (-1 : ℝ) ^ j + 10 * (-1 : ℝ) ^ j + 18) / 9 := by
  have hr := rat_eq_real_of_rat_eq (cRec_two_setJ_add_three hi hj)
  push_cast at hr
  simpa only [c_eq_cRec] using hr

/-- Exact closed form for `c` on `2 * setJ - 5` (`i ≥ 1`, `j ≥ 2`, Lemma 6 (vii)). -/
theorem c_two_setJ_sub_five_eq {i j : ℕ} (hi : 1 ≤ i) (hj : 2 ≤ j) :
    (c ((2 ^ (2 * i + 1) + 1) * 2 ^ (j + 1) - 5) : ℝ) =
      6 * (2 : ℝ) ^ (2 * i + j) + 4 * (2 : ℝ) ^ j +
        (8 / 3) * (2 : ℝ) ^ (2 * i) * (-1 : ℝ) ^ j - (2 / 3) * (-1 : ℝ) ^ j - 14 := by
  have hr := rat_eq_real_of_rat_eq (cRec_two_setJ_sub_five hi hj)
  push_cast at hr
  simpa only [c_eq_cRec] using hr

/-- **Lemma 6** (`kraw4.tex:489-513`): seven-part exceptional-set lemma for `c` covering `setA`,
`setB`, `setD`, `setJ`, `4 * setJ + 3`, `2 * setJ + 3`, and `2 * setJ - 5`. -/
theorem lemma_six :
    (∀ n : ℕ, n ∈ setA → (4 / 3 : ℝ) * n - 2 ≤ c n) ∧
      (∀ n : ℕ, n ∈ setB → (4 / 3 : ℝ) * n - 4 ≤ c n) ∧
      (∀ n : ℕ, n ∈ setD → c n = 2 * c ((n + 3) / 4) + c ((n + 1) / 2)) ∧
      (∀ i j : ℕ, 1 ≤ i →
        (c ((2 ^ (2 * i + 1) + 1) * 2 ^ j) : ℝ) =
            (8 / 3) * (2 : ℝ) ^ (2 * i + j) + (4 / 3) * (2 : ℝ) ^ j - 4 ∧
          (c ((2 ^ (2 * i + 1) + 1) * 2 ^ j) : ℝ) =
            (4 / 3) * (((2 ^ (2 * i + 1) + 1) * 2 ^ j : ℕ) : ℝ) - 4) ∧
      (∀ i j : ℕ, 1 ≤ i →
        (c ((2 ^ (2 * i + 1) + 1) * 2 ^ (j + 2) + 3) : ℝ) =
            (104 * (2 : ℝ) ^ (2 * i + j) + 64 * (2 : ℝ) ^ j +
              4 * (2 : ℝ) ^ (2 * i) * (-1 : ℝ) ^ j - 10 * (-1 : ℝ) ^ j + 18) / 9 ∧
          ((i, j) ≠ (1, 0) →
            (4 * (((2 ^ (2 * i + 1) + 1) * 2 ^ (j + 2) + 3 : ℕ) : ℝ) + 16) / 3 ≤
              c ((2 ^ (2 * i + 1) + 1) * 2 ^ (j + 2) + 3))) ∧
      (∀ i j : ℕ, 1 ≤ i → 1 ≤ j →
        (c ((2 ^ (2 * i + 1) + 1) * 2 ^ (j + 1) + 3) : ℝ) =
          (52 * (2 : ℝ) ^ (2 * i + j) + 32 * (2 : ℝ) ^ j -
            4 * (2 : ℝ) ^ (2 * i) * (-1 : ℝ) ^ j + 10 * (-1 : ℝ) ^ j + 18) / 9) ∧
      (∀ i j : ℕ, 1 ≤ i → 2 ≤ j →
        (c ((2 ^ (2 * i + 1) + 1) * 2 ^ (j + 1) - 5) : ℝ) =
          6 * (2 : ℝ) ^ (2 * i + j) + 4 * (2 : ℝ) ^ j +
            (8 / 3) * (2 : ℝ) ^ (2 * i) * (-1 : ℝ) ^ j - (2 / 3) * (-1 : ℝ) ^ j - 14) :=
  ⟨fun _ hn ↦ c_setA_ge hn, fun _ hn ↦ c_setB_ge hn, fun _ hn ↦ c_setD_eq hn,
    fun _ _ hi ↦ c_setJ_closed hi,
    fun _ _ hi ↦ ⟨c_four_setJ_add_three_eq hi, fun hij ↦ c_four_setJ_add_three_ge hi hij⟩,
    fun _ _ hi hj ↦ c_two_setJ_add_three_eq hi hj,
    fun _ _ hi hj ↦ c_two_setJ_sub_five_eq hi hj⟩

/-! ### Simultaneous lower-bound induction and Theorem 5 -/

/-- Simultaneous three-part lower-bound induction on `c` covering all `n : ℕ`. -/
theorem lower_bound_sim (n : ℕ) :
    ((4 / 3 : ℝ) * n - 4 ≤ c n) ∧
      (n % 2 = 0 → n ∉ setJ → (4 / 3 : ℝ) * n - 2 ≤ c n) ∧
      (n % 2 = 1 → 47 ≤ n → n ∉ setA → n ∉ setB → (4 * (n : ℝ) + 16) / 3 ≤ c n) := by
  obtain ⟨h1, h2, h3⟩ := lower_bound_sim_cRec n
  refine ⟨?_, fun hev hnJ ↦ ?_, fun hodd h47 hnA hnB ↦ ?_⟩
  · have hr := rat_le_real_of_rat_le h1
    push_cast at hr
    simpa only [c_eq_cRec] using hr
  · have hr := rat_le_real_of_rat_le (h2 hev hnJ)
    push_cast at hr
    simpa only [c_eq_cRec] using hr
  · have hr := rat_le_real_of_rat_le (h3 hodd h47 hnA hnB)
    push_cast at hr
    simpa only [c_eq_cRec] using hr

/-- **Theorem 5** (`kraw4.tex:470-473`): `c n ≥ (4 / 3) * n - 4` for all `n : ℕ`. -/
theorem theorem_five (n : ℕ) : (4 / 3 : ℝ) * n - 4 ≤ c n :=
  (lower_bound_sim n).1

/-! ### Corollary 7 and Theorem 8 -/

/-- **Corollary 7** (`kraw4.tex:709-711`): `liminf_{n → ∞} c(n) / n = 4 / 3`. -/
theorem corollary_seven :
    Filter.liminf (fun n : ℕ ↦ (c n : ℝ) / (n : ℝ)) Filter.atTop = 4 / 3 := by
  let u : ℕ → ℝ := fun n ↦ (c n : ℝ) / (n : ℝ)
  have h_freq_le : ∃ᶠ n in Filter.atTop, u n ≤ 4 / 3 := by
    rw [Filter.frequently_atTop]
    intro N
    let n : ℕ := (2 ^ (2 * 1 + 1) + 1) * 2 ^ N
    have hNpow : N ≤ 2 ^ N := Nat.le_of_lt Nat.lt_two_pow_self
    have hn_ge : N ≤ n := by
      dsimp [n]
      nlinarith
    have hn_pos : (0 : ℝ) < n := by
      dsimp [n]
      positivity
    have hnJ : n ∈ setJ := mem_setJ_iff.mpr ⟨1, N, le_rfl, rfl⟩
    refine ⟨n, hn_ge, ?_⟩
    have hc := c_setJ_eq hnJ
    have hu : u n = 4 / 3 - 4 / (n : ℝ) := by
      dsimp [u]
      rw [hc]
      field_simp
    rw [hu]
    have hnonneg : (0 : ℝ) ≤ 4 / (n : ℝ) := by positivity
    linarith
  have hcobdd : Filter.atTop.IsCoboundedUnder (· ≥ ·) u :=
    Filter.IsCoboundedUnder.of_frequently_le h_freq_le
  have h_ev_ge : ∀ᶠ n in Filter.atTop, (-8 / 3 : ℝ) ≤ u n := by
    rw [Filter.eventually_atTop]
    refine ⟨1, fun n hn ↦ ?_⟩
    have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn_pos : (0 : ℝ) < n := by linarith
    have hthm := theorem_five n
    have hdiv : ((4 / 3 : ℝ) * n - 4) / (n : ℝ) ≤ u n :=
      div_le_div_of_nonneg_right hthm hn_pos.le
    have hfour : 4 / (n : ℝ) ≤ 4 := (div_le_iff₀ hn_pos).mpr (by linarith)
    have hid : ((4 / 3 : ℝ) * n - 4) / (n : ℝ) = 4 / 3 - 4 / (n : ℝ) := by
      field_simp
    linarith
  have hbdd : Filter.atTop.IsBoundedUnder (· ≥ ·) u :=
    Filter.isBoundedUnder_of_eventually_ge h_ev_ge
  have hle : Filter.liminf u Filter.atTop ≤ 4 / 3 :=
    Filter.liminf_le_of_frequently_le h_freq_le hbdd
  have hge : 4 / 3 ≤ Filter.liminf u Filter.atTop := by
    refine (Filter.le_liminf_iff' hcobdd hbdd).mpr fun y hy ↦ ?_
    have hd : 0 < 4 / 3 - y := by linarith
    obtain ⟨N, hN⟩ := exists_nat_gt (4 / (4 / 3 - y))
    rw [Filter.eventually_atTop]
    refine ⟨N + 1, fun n hn ↦ ?_⟩
    have hn_gt : 4 / (4 / 3 - y) < (n : ℝ) := by
      have hN1 : (N : ℝ) < n := by exact_mod_cast (by omega : N < n)
      exact hN.trans hN1
    have hn_pos : (0 : ℝ) < n := by
      have : (0 : ℝ) < 4 / (4 / 3 - y) := by positivity
      exact this.trans hn_gt
    have hmul : 4 < (n : ℝ) * (4 / 3 - y) := (div_lt_iff₀ hd).mp hn_gt
    have h4n : 4 / (n : ℝ) < 4 / 3 - y := (div_lt_iff₀ hn_pos).mpr (by linarith)
    have hthm := theorem_five n
    have hdiv : ((4 / 3 : ℝ) * n - 4) / (n : ℝ) ≤ u n :=
      div_le_div_of_nonneg_right hthm hn_pos.le
    have hid : ((4 / 3 : ℝ) * n - 4) / (n : ℝ) = 4 / 3 - 4 / (n : ℝ) := by
      field_simp
    linarith
  exact le_antisymm hle hge

/-- Equality characterization on `setB`: `(c n : ℝ) = (4 / 3) * n - 4 ↔ n ∈ setJ`. -/
theorem c_setB_eq_iff {n : ℕ} (hn : n ∈ setB) :
    (c n : ℝ) = (4 / 3 : ℝ) * n - 4 ↔ n ∈ setJ := by
  constructor
  · intro heq
    have hq : (cRec n : ℚ) = (4 / 3 : ℚ) * n - 4 := by
      rw [c_eq_cRec] at heq
      have h3 : (3 * cRec n + 12 : ℝ) = (4 * n : ℝ) := by linarith
      have h3q : (3 * cRec n + 12 : ℚ) = (4 * n : ℚ) := by exact_mod_cast h3
      linarith
    exact (cRec_setB_eq_iff hn).mp hq
  · exact c_setJ_eq

private lemma theorem_eight_small_all :
    ((List.range 47).all fun m ↦ decide (3 * cRec m + 12 = 4 * m → isInJB m = true)) = true := by
  decide

private lemma theorem_eight_small {n : ℕ} (hn : n < 47) (heq : (c n : ℝ) = (4 / 3 : ℝ) * n - 4) :
    n ∈ setJ := by
  have h3r : (3 * cRec n + 12 : ℝ) = (4 * n : ℝ) := by
    rw [c_eq_cRec] at heq
    linarith
  have h3n : 3 * cRec n + 12 = 4 * n := by exact_mod_cast h3r
  have hall := List.all_eq_true.mp theorem_eight_small_all n (List.mem_range.mpr hn)
  exact isInJB_eq_true_iff.mp ((of_decide_eq_true hall) h3n)

/-- **Theorem 8** (`kraw4.tex:714-716`): `(c n : ℝ) = (4 / 3) * n - 4` if and only if
`n ∈ setJ`. -/
theorem theorem_eight (n : ℕ) : (c n : ℝ) = (4 / 3 : ℝ) * n - 4 ↔ n ∈ setJ := by
  refine ⟨fun heq ↦ ?_, c_setJ_eq⟩
  rcases lt_or_ge n 47 with h47 | h47
  · exact theorem_eight_small h47 heq
  · rcases Nat.mod_two_eq_zero_or_one n with hev | hodd
    · by_contra hnJ
      have h2 := (lower_bound_sim n).2.1 hev hnJ
      linarith
    · by_cases hnA : n ∈ setA
      · have hA := c_setA_ge hnA
        linarith
      · by_cases hnB : n ∈ setB
        · exact (c_setB_eq_iff hnB).mp heq
        · have h3 := (lower_bound_sim n).2.2 hodd h47 hnA hnB
          linarith

end Papers.arxiv_2301_11473
