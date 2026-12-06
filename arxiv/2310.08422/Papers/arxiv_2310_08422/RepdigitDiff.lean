module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bilizimbeye Edjeou, Bernadette Faye, "Pell
   and Pell-Lucas numbers as difference of two repdigits", arXiv:2310.08422,
   https://arxiv.org/abs/2310.08422v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_08422/README.md.
-/

public import PaperLib.Data.Nat.Repdigit

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-!
# Base-`g` Repdigit Differences and Bounded Decision Procedure (`arXiv:2310.08422`)

This module extends `PaperLib.Data.Nat.Repdigit` (`Nat.repunit`, `Nat.IsRepdigit`) with sharp
quotient and exponential lower bounds for positive differences `a₁ * Nat.repunit g n -
a₂ * Nat.repunit g m` of two base-`g` repdigits, together with a fast `O((log_g N)^2)` Boolean
recognizer `isRepdigitDiffMinLen` used to decide `k ≤ 65` for `arXiv:2310.08422v1`.

## Main declarations

* `Papers.arxiv_2310_08422.pow_pred_le_repunit`,
  `Papers.arxiv_2310_08422.repunit_lt_pow`, `Papers.arxiv_2310_08422.strictMono_repunit`:
  power enclosures and strict monotonicity for `Nat.repunit`.
* `Papers.arxiv_2310_08422.mul_repunit_lt_repunit`,
  `Papers.arxiv_2310_08422.pow_pred_le_mul_sub_one_repunit_sub`:
  upper and exponential lower bounds for repdigit differences `a₁ * R_n^{(g)} - a₂ * R_m^{(g)}`.
* `Papers.arxiv_2310_08422.isRepdigitDiffMinLen`,
  `Papers.arxiv_2310_08422.isRepdigitDiffMinLen_eq_true_iff`,
  `Papers.arxiv_2310_08422.isRepdigitDiffMinLen_eq_true_iff_int`:
  fast `O((log_g N)^2)` Boolean recognizer and soundness/completeness equivalences.
* `Papers.arxiv_2310_08422.repunit_ten_eq`,
  `Papers.arxiv_2310_08422.isRepdigit_mul_repunit`:
  bridges to `(10^m - 1) / 9` and `Nat.IsRepdigit`.

## Source correspondence

* Supports the base-`10` repdigit definitions (`main.tex:290-311`) and finite-range exhaustive
  verifications (`main.tex:427, 604`) of `main.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_08422

open Finset

/-! ### Power Enclosures and Monotonicity for `Nat.repunit` -/

/-- Leading-term lower bound `g ^ (m - 1) ≤ Nat.repunit g m` for `1 ≤ m`. -/
theorem pow_pred_le_repunit {g m : ℕ} (hm : 1 ≤ m) : g ^ (m - 1) ≤ Nat.repunit g m := by
  rcases m with _ | m
  · omega
  · simp only [Nat.add_sub_cancel, Nat.repunit_succ]
    exact Nat.le_add_right _ _

/-- Upper bound `Nat.repunit g m < g ^ m` for `2 ≤ g`. -/
theorem repunit_lt_pow {g : ℕ} (hg : 2 ≤ g) (m : ℕ) : Nat.repunit g m < g ^ m := by
  have h1 : 1 ≤ g ^ m := Nat.one_le_pow m g (by omega)
  have hle : Nat.repunit g m ≤ (g - 1) * Nat.repunit g m := Nat.le_mul_of_pos_left _ (by omega)
  rw [Nat.sub_one_mul_repunit g m] at hle
  omega

/-- For `2 ≤ g`, `Nat.repunit g` is strictly increasing in the length `m`. -/
theorem strictMono_repunit {g : ℕ} (hg : 2 ≤ g) : StrictMono (Nat.repunit g) :=
  strictMono_nat_of_lt_succ fun m ↦ by
    rw [Nat.repunit_succ]
    exact Nat.lt_add_of_pos_left (Nat.pow_pos (by omega))

/-- Closed-form decimal repunit formula `Nat.repunit 10 m = (10 ^ m - 1) / 9`. -/
theorem repunit_ten_eq (m : ℕ) : Nat.repunit 10 m = (10 ^ m - 1) / 9 :=
  Nat.repunit_eq_pow_sub_one_div (by decide) m

/-- Every `a * Nat.repunit g m` with `1 ≤ m` and `1 ≤ a < g` satisfies `Nat.IsRepdigit g`. -/
theorem isRepdigit_mul_repunit {g a m : ℕ} (hm : 1 ≤ m) (ha1 : 1 ≤ a) (hag : a < g) :
    Nat.IsRepdigit g (a * Nat.repunit g m) :=
  ⟨m, a, hm, ha1, hag, rfl⟩

/-! ### Repdigit-Difference Bounds -/

/-- Radix-power upper bound `a * Nat.repunit g m < g ^ m` for `2 ≤ g` and `a < g`. -/
theorem mul_repunit_lt_pow {g a : ℕ} (hg : 2 ≤ g) (ha : a < g) (m : ℕ) :
    a * Nat.repunit g m < g ^ m := by
  have h1 : 1 ≤ g ^ m := Nat.one_le_pow m g (by omega)
  have hle : a * Nat.repunit g m ≤ g ^ m - 1 := by
    calc
      a * Nat.repunit g m ≤ (g - 1) * Nat.repunit g m := Nat.mul_le_mul_right _ (by omega)
      _ = g ^ m - 1 := Nat.sub_one_mul_repunit g m
  omega

/-- Any base-`g` repdigit (`2 ≤ g`, `a < g`) of length `m < n` is strictly smaller than the
length-`n` repunit `Nat.repunit g n`. -/
theorem mul_repunit_lt_repunit {g m n a : ℕ} (hg : 2 ≤ g) (hmn : m < n) (ha : a < g) :
    a * Nat.repunit g m < Nat.repunit g n := by
  calc
    a * Nat.repunit g m < g ^ m := mul_repunit_lt_pow hg ha m
    _ ≤ g ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ Nat.repunit g n := pow_pred_le_repunit (by omega)

/-- Sharp scaled lower bound
`g ^ (n - 1) + (g - 2) ≤ (g - 1) * (a₁ * Nat.repunit g n - a₂ * Nat.repunit g m)`
when `2 ≤ g`, `2 ≤ n`, `m ≤ n - 1`, `1 ≤ a₁`, and `a₂ < g`. -/
theorem pow_pred_add_sub_two_le_mul_repunit_sub {g m n a₁ a₂ : ℕ} (hg : 2 ≤ g) (hn : 2 ≤ n)
    (hmn : m ≤ n - 1) (ha₁ : 1 ≤ a₁) (ha₂ : a₂ < g) :
    g ^ (n - 1) + (g - 2) ≤ (g - 1) * (a₁ * Nat.repunit g n - a₂ * Nat.repunit g m) := by
  have hpow : 1 ≤ g ^ (n - 1) := Nat.one_le_pow (n - 1) g (by omega)
  have hle₁ : Nat.repunit g n ≤ a₁ * Nat.repunit g n := Nat.le_mul_of_pos_left _ ha₁
  have hle₂ : a₂ * Nat.repunit g m ≤ g ^ (n - 1) - 1 := by
    calc
      a₂ * Nat.repunit g m ≤ (g - 1) * Nat.repunit g (n - 1) := by
        refine Nat.mul_le_mul (by omega) ?_
        rcases eq_or_lt_of_le hmn with rfl | hlt
        · exact le_rfl
        · exact (strictMono_repunit hg hlt).le
      _ = g ^ (n - 1) - 1 := Nat.sub_one_mul_repunit g (n - 1)
  have hRn : Nat.repunit g n = Nat.repunit g (n - 1) + g ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.repunit_succ]
    omega
  have hdiff : Nat.repunit g (n - 1) + 1 ≤ a₁ * Nat.repunit g n - a₂ * Nat.repunit g m := by
    omega
  have hmul :
      (g - 1) * (Nat.repunit g (n - 1) + 1) ≤
        (g - 1) * (a₁ * Nat.repunit g n - a₂ * Nat.repunit g m) :=
    Nat.mul_le_mul_left (g - 1) hdiff
  rw [Nat.mul_add, Nat.mul_one, Nat.sub_one_mul_repunit g (n - 1)] at hmul
  omega

/-- Unified exponential bound
`g ^ (n - 1) ≤ (g - 1) * (a₁ * Nat.repunit g n - a₂ * Nat.repunit g m)` for every positive
difference of two base-`g` repdigits (`2 ≤ g`, `1 ≤ m ≤ n`, `1 ≤ a₁`, `a₂ < g`,
`a₂ * Nat.repunit g m < a₁ * Nat.repunit g n`). -/
theorem pow_pred_le_mul_sub_one_repunit_sub {g m n a₁ a₂ : ℕ} (hg : 2 ≤ g) (hm : 1 ≤ m)
    (hmn : m ≤ n) (ha₁ : 1 ≤ a₁) (ha₂g : a₂ < g)
    (hlt : a₂ * Nat.repunit g m < a₁ * Nat.repunit g n) :
    g ^ (n - 1) ≤ (g - 1) * (a₁ * Nat.repunit g n - a₂ * Nat.repunit g m) := by
  rcases eq_or_lt_of_le hmn with rfl | hlt_mn
  · have ha : a₂ < a₁ := (Nat.mul_lt_mul_right (Nat.repunit_pos g hm)).mp hlt
    have hpow : g ^ (m - 1) ≤ (a₁ - a₂) * Nat.repunit g m := by
      calc
        g ^ (m - 1) ≤ Nat.repunit g m := pow_pred_le_repunit hm
        _ ≤ (a₁ - a₂) * Nat.repunit g m := Nat.le_mul_of_pos_left _ (by omega)
    rw [← Nat.sub_mul]
    exact hpow.trans (Nat.le_mul_of_pos_left _ (by omega))
  · exact le_trans (Nat.le_add_right _ _)
      (pow_pred_add_sub_two_le_mul_repunit_sub hg (by omega) (by omega) ha₁ ha₂g)

/-! ### Fast `O((log_g N)^2)` Bounded Repdigit-Difference Recognizer -/

/-- Fast `O((log_g N)^2)` Boolean recognizer testing whether `N` is a positive difference
`a₁ * Nat.repunit g n - a₂ * Nat.repunit g m` for some `minLen ≤ n`, `1 ≤ m ≤ n`, and
`1 ≤ a₁, a₂ < g`, using `g ^ (n - 1) ≤ (g - 1) * N` and Euclidean quotient extraction. -/
@[expose] def isRepdigitDiffMinLen (g minLen N : ℕ) : Bool :=
  decide (2 ≤ g) && decide (0 < N) &&
    let lo := max minLen 1
    let hi := Nat.log g ((g - 1) * N) + 2
    (List.range' lo (hi - lo)).any fun n ↦
      let rn := Nat.repunit g n
      (decide (N % rn = 0) && decide (1 ≤ N / rn) && decide (N / rn + 1 < g)) ||
        (List.range' 1 (n - 1)).any fun m ↦
          let rm := Nat.repunit g m
          let a₁ := N / rn + 1
          let rem := a₁ * rn - N
          decide (a₁ < g) && decide (rem % rm = 0) &&
            decide (1 ≤ rem / rm) && decide (rem / rm < g)

/-- Definitional expansion of `isRepdigitDiffMinLen`. -/
theorem isRepdigitDiffMinLen_def (g minLen N : ℕ) :
    isRepdigitDiffMinLen g minLen N =
      (decide (2 ≤ g) && decide (0 < N) &&
        let lo := max minLen 1
        let hi := Nat.log g ((g - 1) * N) + 2
        (List.range' lo (hi - lo)).any fun n ↦
          let rn := Nat.repunit g n
          (decide (N % rn = 0) && decide (1 ≤ N / rn) && decide (N / rn + 1 < g)) ||
            (List.range' 1 (n - 1)).any fun m ↦
              let rm := Nat.repunit g m
              let a₁ := N / rn + 1
              let rem := a₁ * rn - N
              decide (a₁ < g) && decide (rem % rm = 0) &&
                decide (1 ≤ rem / rm) && decide (rem / rm < g)) := rfl

private lemma same_len_check_iff {g n N : ℕ} (hn : 1 ≤ n) :
    (N % Nat.repunit g n = 0 ∧ 1 ≤ N / Nat.repunit g n ∧ N / Nat.repunit g n + 1 < g) ↔
      ∃ a₁, 1 ≤ a₁ ∧ a₁ < g ∧ ∃ a₂, 1 ≤ a₂ ∧ a₂ < g ∧
        a₂ * Nat.repunit g n < a₁ * Nat.repunit g n ∧
        N = a₁ * Nat.repunit g n - a₂ * Nat.repunit g n := by
  have hrn : 0 < Nat.repunit g n := Nat.repunit_pos g hn
  constructor
  · rintro ⟨hmod, hq1, hqg⟩
    refine ⟨N / Nat.repunit g n + 1, by omega, hqg, 1, le_rfl, by omega, ?_, ?_⟩
    · exact (Nat.mul_lt_mul_right hrn).mpr (by omega)
    · rw [← Nat.sub_mul, Nat.add_sub_cancel]
      exact (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)).symm
  · rintro ⟨a₁, _, ha₁g, a₂, ha₂1, _, hlt, rfl⟩
    have ha : a₂ < a₁ := (Nat.mul_lt_mul_right hrn).mp hlt
    rw [← Nat.sub_mul, Nat.mul_mod_left, Nat.mul_div_left _ hrn]
    exact ⟨rfl, by omega, by omega⟩

private lemma diff_len_check_iff {g m n N : ℕ} (hg : 2 ≤ g) (hN : 0 < N) (hm : 1 ≤ m)
    (hmn : m < n) :
    (let rn := Nat.repunit g n
     let rm := Nat.repunit g m
     let a₁ := N / rn + 1
     let rem := a₁ * rn - N
     a₁ < g ∧ rem % rm = 0 ∧ 1 ≤ rem / rm ∧ rem / rm < g) ↔
      ∃ a₁, 1 ≤ a₁ ∧ a₁ < g ∧ ∃ a₂, 1 ≤ a₂ ∧ a₂ < g ∧
        a₂ * Nat.repunit g m < a₁ * Nat.repunit g n ∧
        N = a₁ * Nat.repunit g n - a₂ * Nat.repunit g m := by
  dsimp only
  have hrn : 0 < Nat.repunit g n := Nat.repunit_pos g (by omega)
  have hrm : 0 < Nat.repunit g m := Nat.repunit_pos g hm
  constructor
  · rintro ⟨ha₁g, hmod, hq1, hqg⟩
    have hN_lt : N < (N / Nat.repunit g n + 1) * Nat.repunit g n := by
      have hdiv := Nat.mod_add_div N (Nat.repunit g n)
      have hlt_mod : N % Nat.repunit g n < Nat.repunit g n := Nat.mod_lt N hrn
      have heq : (N / Nat.repunit g n + 1) * Nat.repunit g n =
          Nat.repunit g n + Nat.repunit g n * (N / Nat.repunit g n) := by ring
      omega
    have hrem_eq : ((N / Nat.repunit g n + 1) * Nat.repunit g n - N) / Nat.repunit g m *
        Nat.repunit g m = (N / Nat.repunit g n + 1) * Nat.repunit g n - N :=
      Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)
    refine ⟨N / Nat.repunit g n + 1, Nat.le_add_left 1 _, ha₁g,
      ((N / Nat.repunit g n + 1) * Nat.repunit g n - N) / Nat.repunit g m, hq1, hqg, ?_, ?_⟩
    · rw [hrem_eq]
      exact Nat.sub_lt (lt_trans hN hN_lt) hN
    · rw [hrem_eq]
      exact (Nat.sub_sub_self hN_lt.le).symm
  · rintro ⟨a₁, ha₁1, ha₁g, a₂, ha₂1, ha₂g, _, rfl⟩
    have hlt_rn : a₂ * Nat.repunit g m < Nat.repunit g n :=
      mul_repunit_lt_repunit hg hmn ha₂g
    have hpos₂ : 0 < a₂ * Nat.repunit g m := Nat.mul_pos ha₂1 hrm
    have hsplit : a₁ * Nat.repunit g n - a₂ * Nat.repunit g m =
        (Nat.repunit g n - a₂ * Nat.repunit g m) + Nat.repunit g n * (a₁ - 1) := by
      have h1 : a₁ * Nat.repunit g n = Nat.repunit g n + Nat.repunit g n * (a₁ - 1) := by
        calc
          a₁ * Nat.repunit g n = (1 + (a₁ - 1)) * Nat.repunit g n := by
            rw [Nat.add_sub_cancel' ha₁1]
          _ = Nat.repunit g n + Nat.repunit g n * (a₁ - 1) := by ring
      omega
    have hdiv_eq : (a₁ * Nat.repunit g n - a₂ * Nat.repunit g m) / Nat.repunit g n + 1 = a₁ := by
      rw [hsplit, Nat.add_mul_div_left _ _ hrn, Nat.div_eq_of_lt (by omega), zero_add,
        Nat.sub_add_cancel ha₁1]
    rw [hdiv_eq]
    have hle : a₂ * Nat.repunit g m ≤ a₁ * Nat.repunit g n :=
      le_trans hlt_rn.le (Nat.le_mul_of_pos_left _ ha₁1)
    have hrem :
        a₁ * Nat.repunit g n - (a₁ * Nat.repunit g n - a₂ * Nat.repunit g m) =
          a₂ * Nat.repunit g m :=
      Nat.sub_sub_self hle
    rw [hrem, Nat.mul_mod_left, Nat.mul_div_left _ hrm]
    exact ⟨ha₁g, rfl, ha₂1, ha₂g⟩

/-- Exact soundness and completeness of `isRepdigitDiffMinLen`: it returns `true` iff `N` is a
positive difference `a₁ * Nat.repunit g n - a₂ * Nat.repunit g m` with `minLen ≤ n`,
`1 ≤ m ≤ n`, and `1 ≤ a₁, a₂ < g`. -/
theorem isRepdigitDiffMinLen_eq_true_iff {g minLen N : ℕ} :
    isRepdigitDiffMinLen g minLen N = true ↔
      ∃ n, minLen ≤ n ∧ ∃ m, 1 ≤ m ∧ m ≤ n ∧
        ∃ a₁, 1 ≤ a₁ ∧ a₁ < g ∧ ∃ a₂, 1 ≤ a₂ ∧ a₂ < g ∧
          a₂ * Nat.repunit g m < a₁ * Nat.repunit g n ∧
          N = a₁ * Nat.repunit g n - a₂ * Nat.repunit g m := by
  rw [isRepdigitDiffMinLen_def]
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, List.mem_range'_1,
    decide_eq_true_eq, and_assoc]
  constructor
  · rintro ⟨hg, hN, n, hlo, hhi, hcase⟩
    have hn1 : 1 ≤ n := le_trans (le_max_right minLen 1) hlo
    have hn_min : minLen ≤ n := le_trans (le_max_left minLen 1) hlo
    rcases hcase with hsame | ⟨m, hm1, hmn_sub, hdiff⟩
    · obtain ⟨a₁, ha₁1, ha₁g, a₂, ha₂1, ha₂g, hlt, hEq⟩ := (same_len_check_iff hn1).mp hsame
      exact ⟨n, hn_min, n, hn1, le_rfl, a₁, ha₁1, ha₁g, a₂, ha₂1, ha₂g, hlt, hEq⟩
    · have hmn : m < n := by omega
      obtain ⟨a₁, ha₁1, ha₁g, a₂, ha₂1, ha₂g, hlt, hEq⟩ :=
        (diff_len_check_iff hg hN hm1 hmn).mp hdiff
      exact ⟨n, hn_min, m, hm1, hmn.le, a₁, ha₁1, ha₁g, a₂, ha₂1, ha₂g, hlt, hEq⟩
  · rintro ⟨n, hn_min, m, hm1, hmn, a₁, ha₁1, ha₁g, a₂, ha₂1, ha₂g, hlt, rfl⟩
    set N' := a₁ * Nat.repunit g n - a₂ * Nat.repunit g m
    have hg : 2 ≤ g := by omega
    have hN' : 0 < N' := Nat.sub_pos_of_lt hlt
    have hn1 : 1 ≤ n := le_trans hm1 hmn
    have hlo : max minLen 1 ≤ n := max_le hn_min hn1
    have hpow : g ^ (n - 1) ≤ (g - 1) * N' :=
      pow_pred_le_mul_sub_one_repunit_sub hg hm1 hmn ha₁1 ha₂g hlt
    have hmul_ne : (g - 1) * N' ≠ 0 := (Nat.mul_pos (by omega) hN').ne'
    have hlog : n - 1 ≤ Nat.log g ((g - 1) * N') :=
      (Nat.le_log_iff_pow_le (by omega) hmul_ne).mpr hpow
    have hhi : n < max minLen 1 + (Nat.log g ((g - 1) * N') + 2 - max minLen 1) := by omega
    refine ⟨hg, hN', n, hlo, hhi, ?_⟩
    rcases eq_or_lt_of_le hmn with rfl | hlt_mn
    · exact Or.inl ((same_len_check_iff hm1).mpr ⟨a₁, ha₁1, ha₁g, a₂, ha₂1, ha₂g, hlt, rfl⟩)
    · exact Or.inr ⟨m, hm1, by omega,
        (diff_len_check_iff hg hN' hm1 hlt_mn).mpr ⟨a₁, ha₁1, ha₁g, a₂, ha₂1, ha₂g, hlt, rfl⟩⟩

/-- Signed `ℤ`-subtraction form of `isRepdigitDiffMinLen_eq_true_iff` for `0 < N`. -/
theorem isRepdigitDiffMinLen_eq_true_iff_int {g minLen N : ℕ} (hN : 0 < N) :
    isRepdigitDiffMinLen g minLen N = true ↔
      ∃ n, minLen ≤ n ∧ ∃ m, 1 ≤ m ∧ m ≤ n ∧
        ∃ a₁, 1 ≤ a₁ ∧ a₁ < g ∧ ∃ a₂, 1 ≤ a₂ ∧ a₂ < g ∧
          (N : ℤ) = (a₁ * Nat.repunit g n : ℤ) - (a₂ * Nat.repunit g m : ℤ) := by
  rw [isRepdigitDiffMinLen_eq_true_iff]
  refine ⟨fun ⟨n, hn, m, hm, hmn, a₁, ha₁1, ha₁g, a₂, ha₂1, ha₂g, hlt, hEq⟩ ↦
    ⟨n, hn, m, hm, hmn, a₁, ha₁1, ha₁g, a₂, ha₂1, ha₂g, by omega⟩,
    fun ⟨n, hn, m, hm, hmn, a₁, ha₁1, ha₁g, a₂, ha₂1, ha₂g, hEq⟩ ↦
    ⟨n, hn, m, hm, hmn, a₁, ha₁1, ha₁g, a₂, ha₂1, ha₂g, by omega, by omega⟩⟩

end Papers.arxiv_2310_08422
