module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasmin Fiedler, Christian Weiß, "Weak
   Poissonian box correlations of higher order", arXiv:2312.11105 (v1),
   https://arxiv.org/abs/2312.11105. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_11105.Defs
public import PaperLib.NumberTheory.Discrepancy.Sequence

import Papers.arxiv_2312_11105.Kronecker
import Papers.arxiv_2312_11105.DiscrepancyCorr
import Papers.arxiv_2312_11105.GapObstruction
import Papers.arxiv_2312_11105.EquivCorr
import PaperLib.Dynamics.Circle.ThreeDistance

/-!
# Van der Corput Sequence Gap Counts, Discrepancy, and Box Correlations

Exact and upper circular and nearest-integer gap counts, four-gap sharpness when $x_0 = 0$ is
omitted, $O(\log N / N)$ extreme discrepancy, $(k, \beta)$-Poissonian box correlations for
$0 < \beta < 1$, and failure of $(k, 1)$-Poissonian correlations for base-$b$ van der Corput
sequences (`NumberTheory.Discrepancy.radicalInverse b` for $b \ge 2$) from Fiedler and Weiß,
*"Weak Poissonian box correlations of higher order"* (`arXiv:2312.11105v1`), formalized under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2312.11105».injective_radicalInverse`: injectivity of `radicalInverse b`
  ($b \ge 2$).
* `Papers.«arxiv-2312.11105».card_sortedCircleGaps_radicalInverse_range_pow`,
  `Papers.«arxiv-2312.11105».card_sortedCircleGaps_radicalInverse_range_eq_two`: exact 1-gap count
  on $\{0, \dots, b^m - 1\}$ and exact 2-gap count on $\{0, \dots, n\}$ for $2 \le n < b - 1$.
* `Papers.«arxiv-2312.11105».hasAtMostCircleGaps_radicalInverse_range`,
  `Papers.«arxiv-2312.11105».hasAtMostCircleGaps_radicalInverse_two_range`: three-gap bound on
  $\{0, \dots, n\}$ for $b \ge 2$ and two-gap bound for $b = 2$.
* `Papers.«arxiv-2312.11105».hasAtMostCircleGaps_radicalInverse_Icc`,
  `Papers.«arxiv-2312.11105».card_sortedCircleGaps_radicalInverse_five_Icc_six`: four-gap bound on
  $\{1, \dots, N\}$ (omitting $x_0 = 0$) and exact four-gap sharpness at $b = 5, N = 6$.
* `Papers.«arxiv-2312.11105».exists_seqExtremeDiscrepancy_radicalInverse_le`,
  `Papers.«arxiv-2312.11105».hasPoissonianBoxCorr_radicalInverse`,
  `Papers.«arxiv-2312.11105».not_hasPoissonianBoxCorr_radicalInverse_one`: $O(\log N / N)$
  discrepancy, $(k, \beta)$-Poissonian box correlations ($0 < \beta < 1$), and failure at
  $\beta = 1$.

## Source correspondence

* `main.tex` (`arXiv:2312.11105v1`, Sections 1 and 3):
  - Line 179 and Section 3 van der Corput example (lines 463–472):
    `hasAtMostCircleGaps_radicalInverse_range`,
    `hasAtMostCircleGaps_radicalInverse_two_range`,
    `card_sortedCircleGaps_radicalInverse_range_pow`,
    `card_sortedCircleGaps_radicalInverse_range_eq_two`,
    `hasAtMostCircleGaps_radicalInverse_Icc`,
    `card_sortedCircleGaps_radicalInverse_five_Icc_six`,
    `exists_seqExtremeDiscrepancy_radicalInverse_le`,
    `hasPoissonianBoxCorr_radicalInverse`,
    `not_hasPoissonianBoxCorr_radicalInverse_one`,
    `not_hasPoissonianCorr_radicalInverse_one`,
    `not_hasPoissonianPairCorr_radicalInverse`.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace Papers.arxiv_2312_11105

/-! ### 1. Van der Corput Sequences: Exact Gap Counts, Discrepancy, and Correlations -/

private def revDigits (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | e + 1, n => (n % b) * b ^ e + revDigits b e (n / b)

private lemma revDigits_lt {b : ℕ} (hb : 1 < b) : ∀ e n, revDigits b e n < b ^ e
  | 0, _ => by simp [revDigits]
  | e + 1, n => by
    simp only [revDigits]
    have h1 := revDigits_lt hb e (n / b)
    calc (n % b) * b ^ e + revDigits b e (n / b) < (n % b + 1) * b ^ e := by nlinarith
      _ ≤ b * b ^ e := Nat.mul_le_mul_right _ (Nat.mod_lt n (by omega))
      _ = b ^ (e + 1) := (pow_succ' b e).symm

private lemma revDigits_mod {b : ℕ} (hb : 1 < b) :
    ∀ e n, revDigits b e (n % b ^ e) = revDigits b e n
  | 0, _ => rfl
  | e + 1, n => by
    simp only [revDigits]
    rw [show (n % b ^ (e + 1)) % b = n % b by rw [pow_succ, Nat.mod_mul_left_mod],
      show (n % b ^ (e + 1)) / b = (n / b) % b ^ e by rw [pow_succ', Nat.mod_mul_right_div_self],
      revDigits_mod hb e (n / b)]

private lemma revDigits_succ_right (b : ℕ) :
    ∀ m k, revDigits b (m + 1) k = b * revDigits b m k + (k / b ^ m) % b
  | 0, k => by simp [revDigits]
  | m + 1, k => by
    rw [revDigits, revDigits_succ_right b m (k / b), Nat.div_div_eq_div_mul, ← pow_succ',
      revDigits]; ring

private lemma revDigits_revDigits {b : ℕ} (hb : 1 < b) :
    ∀ e {k : ℕ}, k < b ^ e → revDigits b e (revDigits b e k) = k
  | 0, k, hk => by simp [revDigits] at hk ⊢; omega
  | e + 1, k, hk => by
    have hbe : 0 < b ^ e := pow_pos (by omega) e
    have hk_div : k / b < b ^ e := Nat.div_lt_of_lt_mul (by rwa [← pow_succ'])
    have hrem_lt := revDigits_lt hb e (k / b)
    calc revDigits b (e + 1) (revDigits b (e + 1) k)
        = b * revDigits b e ((k % b) * b ^ e + revDigits b e (k / b)) +
            (((k % b) * b ^ e + revDigits b e (k / b)) / b ^ e) % b := by
          rw [revDigits_succ_right]; rfl
      _ = b * (k / b) + k % b := by
          rw [← revDigits_mod hb e ((k % b) * b ^ e + _),
            Nat.mul_comm (k % b), Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hrem_lt,
            revDigits_revDigits hb e hk_div, Nat.mul_add_div hbe, Nat.div_eq_of_lt hrem_lt,
            add_zero, Nat.mod_eq_of_lt (Nat.mod_lt k (by omega))]
      _ = k := Nat.div_add_mod k b

private lemma revDigits_injOn {b : ℕ} (hb : 1 < b) (e : ℕ) {m n : ℕ}
    (hm : m < b ^ e) (hn : n < b ^ e) (h : revDigits b e m = revDigits b e n) : m = n := by
  rw [← revDigits_revDigits hb e hm, h, revDigits_revDigits hb e hn]

private lemma radicalInverse_eq_revDigits_add {b : ℕ} (hb : 1 < b) :
    ∀ e n, NumberTheory.Discrepancy.radicalInverse b n =
      ((revDigits b e n : ℝ) + NumberTheory.Discrepancy.radicalInverse b (n / b ^ e)) /
        (b : ℝ) ^ e
  | 0, n => by simp [revDigits]
  | e + 1, n => by
    have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
    have hbe : (0 : ℝ) < (b : ℝ) ^ e := pow_pos hbpos e
    rw [NumberTheory.Discrepancy.radicalInverse_rec hb n,
      radicalInverse_eq_revDigits_add hb e (n / b)]
    simp only [revDigits, Nat.div_div_eq_div_mul, ← pow_succ']
    push_cast; field_simp [hbpos.ne', hbe.ne']; rw [pow_succ']; ring

private lemma radicalInverse_eq_revDigits_div_pow {b : ℕ} (hb : 1 < b) {e n : ℕ}
    (hn : n < b ^ e) :
    NumberTheory.Discrepancy.radicalInverse b n = (revDigits b e n : ℝ) / (b : ℝ) ^ e := by
  rw [radicalInverse_eq_revDigits_add hb e n, Nat.div_eq_of_lt hn,
    NumberTheory.Discrepancy.radicalInverse_zero, add_zero]

private lemma distInt_of_mem_Ico {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Real.distInt x = if x ≤ 1 / 2 then x else 1 - x := by
  rw [← abs_signedDistInt, signedDistInt_def, Int.fract_eq_self.mpr ⟨hx0, hx1⟩]
  split_ifs with h
  · exact abs_of_nonneg hx0
  · rw [abs_of_neg (by linarith)]; ring

/-- For every integer base `2 ≤ b`, `NumberTheory.Discrepancy.radicalInverse b` is injective
on `ℕ`. -/
theorem injective_radicalInverse {b : ℕ} (hb : 2 ≤ b) :
    Function.Injective (NumberTheory.Discrepancy.radicalInverse b) := fun n₁ n₂ h ↦ by
  let e : ℕ := max n₁ n₂ + 1
  have hpow : ∀ k ≤ max n₁ n₂, k < b ^ e := fun k hk ↦
    (Nat.lt_succ_of_le hk).trans_le (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hb e))
  have hn₁ := hpow n₁ (le_max_left _ _); have hn₂ := hpow n₂ (le_max_right _ _)
  have hbe : ((b : ℝ) ^ e) ≠ 0 := pow_ne_zero e (by exact_mod_cast (show b ≠ 0 by omega))
  rw [radicalInverse_eq_revDigits_div_pow (by omega) hn₁,
    radicalInverse_eq_revDigits_div_pow (by omega) hn₂, div_left_inj₀ hbe] at h
  exact revDigits_injOn (by omega) e hn₁ hn₂ (by exact_mod_cast h)

/-- On `{0, ..., b^m - 1}` (`Finset.range (b ^ m)`), the base-`b` van der Corput sequence (`2 ≤ b`)
has exactly `1` circular arc gap length (`1 / b^m`). -/
theorem card_sortedCircleGaps_radicalInverse_range_pow {b : ℕ} (hb : 2 ≤ b) (m : ℕ) :
    (sortedCircleGaps (NumberTheory.Discrepancy.radicalInverse b) (Finset.range (b ^ m))).card =
      1 := by
  have hbm_pos : 0 < b ^ m := pow_pos (by omega : 0 < b) m
  let M : ℕ := b ^ m - 1
  have hM_eq : b ^ m = M + 1 := by omega
  have hBpos : (0 : ℝ) < (b : ℝ) ^ m := by positivity
  let f : Fin (M + 1) → ℝ := fun i ↦ (i.val : ℝ) / (b : ℝ) ^ m
  have hf : StrictMono f := fun i₁ i₂ h ↦ div_lt_div_of_pos_right (by exact_mod_cast h) hBpos
  have hmem : ∀ i : Fin (M + 1), ∃ k ∈ Finset.range (b ^ m),
      NumberTheory.Discrepancy.radicalInverse b k = f i := fun i ↦
    ⟨revDigits b m i.val, Finset.mem_range.mpr (revDigits_lt (by omega) m i.val),
      by rw [radicalInverse_eq_revDigits_div_pow (by omega) (revDigits_lt (by omega) m i.val),
        revDigits_revDigits (by omega) m (by omega : i.val < b ^ m)]⟩
  rw [sortedCircleGaps_eq_of_strictMono (by rw [Finset.card_range, hM_eq]) hf hmem]
  have hconst : ∀ j : Fin (M + 1), Dynamics.circlePartitionGap f j = 1 / (b : ℝ) ^ m := fun j ↦ by
    rw [Dynamics.circlePartitionGap_def]; split_ifs with hj
    · dsimp [f]; push_cast; ring
    · have hjM : j.val = M := by omega
      have hcast : ((b : ℝ) ^ m) = (M : ℝ) + 1 := by exact_mod_cast hM_eq
      simp only [f, hjM, Fin.val_zero, Nat.cast_zero, zero_div, add_zero]
      field_simp [hBpos.ne']; linarith
  have himg : Finset.univ.image (Dynamics.circlePartitionGap f) = {1 / (b : ℝ) ^ m} := by
    ext g; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton, hconst]
    exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨0, h.symm⟩⟩
  rw [himg, Finset.card_singleton]

/-- On `{0, ..., b^m - 1}` (`Finset.range (b ^ m)`), the base-`b` van der Corput sequence (`2 ≤ b`)
has exactly `1` nearest-integer gap length. -/
theorem card_sortedDistIntGaps_radicalInverse_range_pow {b : ℕ} (hb : 2 ≤ b) (m : ℕ) :
    (sortedDistIntGaps (NumberTheory.Discrepancy.radicalInverse b) (Finset.range (b ^ m))).card =
      1 := by
  obtain ⟨g, hg⟩ := Finset.card_eq_one.mp (card_sortedCircleGaps_radicalInverse_range_pow hb m)
  rw [sortedDistIntGaps_eq_image_distInt, hg, Finset.image_singleton, Finset.card_singleton]

/-- Equivalent `n = b ^ m - 1` form: on `Finset.range ((b ^ m - 1) + 1)`, the base-`b` van der
Corput sequence (`2 ≤ b`) has exactly `1` circular arc gap length. -/
theorem card_sortedCircleGaps_radicalInverse_range_pow_sub_one {b : ℕ} (hb : 2 ≤ b) (m : ℕ) :
    (sortedCircleGaps (NumberTheory.Discrepancy.radicalInverse b)
      (Finset.range (b ^ m - 1 + 1))).card = 1 := by
  rw [Nat.sub_add_cancel (pow_pos (by omega : 0 < b) m)]
  exact card_sortedCircleGaps_radicalInverse_range_pow hb m

/-- Equivalent `n = b ^ m - 1` form: on `Finset.range ((b ^ m - 1) + 1)`, the base-`b` van der
Corput sequence (`2 ≤ b`) has exactly `1` nearest-integer gap length. -/
theorem card_sortedDistIntGaps_radicalInverse_range_pow_sub_one {b : ℕ} (hb : 2 ≤ b) (m : ℕ) :
    (sortedDistIntGaps (NumberTheory.Discrepancy.radicalInverse b)
      (Finset.range (b ^ m - 1 + 1))).card = 1 := by
  rw [Nat.sub_add_cancel (pow_pos (by omega : 0 < b) m)]
  exact card_sortedDistIntGaps_radicalInverse_range_pow hb m

private lemma sortedCircleGaps_radicalInverse_range_lt_base {b n : ℕ} (hn1 : 1 ≤ n)
    (hnb : n + 1 < b) :
    sortedCircleGaps (NumberTheory.Discrepancy.radicalInverse b) (Finset.range (n + 1)) =
      {1 / (b : ℝ), ((b - n : ℕ) : ℝ) / (b : ℝ)} := by
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  let f : Fin (n + 1) → ℝ := fun i ↦ (i.val : ℝ) / (b : ℝ)
  have hf : StrictMono f := fun i₁ i₂ h ↦ div_lt_div_of_pos_right (by exact_mod_cast h) hbpos
  have hmem : ∀ i : Fin (n + 1), ∃ k ∈ Finset.range (n + 1),
      NumberTheory.Discrepancy.radicalInverse b k = f i := fun i ↦ by
    have hik : i.val < b := lt_trans i.isLt hnb
    exact ⟨i.val, Finset.mem_range.mpr i.isLt, by
      rw [NumberTheory.Discrepancy.radicalInverse_rec (by omega) i.val,
        Nat.mod_eq_of_lt hik, Nat.div_eq_of_lt hik,
        NumberTheory.Discrepancy.radicalInverse_zero, add_zero]⟩
  rw [sortedCircleGaps_eq_of_strictMono (Finset.card_range (n + 1)) hf hmem]
  ext g; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨j, rfl⟩; rw [Dynamics.circlePartitionGap_def]; split_ifs with hj
    · left; dsimp [f]; push_cast; ring
    · right; dsimp [f]; rw [show j.val = n by omega, Nat.cast_sub (by omega : n ≤ b)]
      field_simp [hbpos.ne']; ring
  · rintro (rfl | rfl)
    · exact ⟨⟨0, by omega⟩, by
        rw [Dynamics.circlePartitionGap_def,
          dite_eq_left (show (⟨0, by omega⟩ : Fin (n + 1)).val < n by dsimp; omega)]
        dsimp [f]; norm_num⟩
    · refine ⟨⟨n, lt_add_one n⟩, ?_⟩
      rw [Dynamics.circlePartitionGap_def, dite_eq_right (Nat.lt_irrefl n)]
      dsimp [f]; rw [Nat.cast_sub (by omega : n ≤ b)]; field_simp [hbpos.ne']; ring

/-- When `2 ≤ n` and `n < b - 1`, `{0, ..., n}` (`Finset.range (n + 1)`) gives exactly `2`
circular arc gap lengths (`1 / b` and `(b - n) / b`). -/
theorem card_sortedCircleGaps_radicalInverse_range_eq_two {b n : ℕ} (hn2 : 2 ≤ n)
    (hnb : n < b - 1) :
    (sortedCircleGaps (NumberTheory.Discrepancy.radicalInverse b) (Finset.range (n + 1))).card =
      2 := by
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  rw [sortedCircleGaps_radicalInverse_range_lt_base (by omega) (by omega)]
  refine Finset.card_pair fun h ↦ ?_
  rw [div_left_inj₀ hbpos.ne'] at h
  have hnat : 1 = b - n := by exact_mod_cast h
  omega

/-- When `2 ≤ n` and `n < b - 1`, `{0, ..., n}` (`Finset.range (n + 1)`) gives exactly `2`
nearest-integer gap lengths. -/
theorem card_sortedDistIntGaps_radicalInverse_range_eq_two {b n : ℕ} (hn2 : 2 ≤ n)
    (hnb : n < b - 1) :
    (sortedDistIntGaps (NumberTheory.Discrepancy.radicalInverse b) (Finset.range (n + 1))).card =
      2 := by
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  rw [sortedDistIntGaps_eq_image_distInt,
    sortedCircleGaps_radicalInverse_range_lt_base (by omega) (by omega),
    Finset.image_insert, Finset.image_singleton]
  refine Finset.card_pair fun h ↦ ?_
  have hd1 : Real.distInt (1 / (b : ℝ)) ≤ 1 / (b : ℝ) := by
    rw [distInt_of_mem_Ico (by positivity)
      ((div_lt_one hbpos).mpr (by exact_mod_cast (show 1 < b by omega)))]; split_ifs <;> linarith
  have hd2 : 2 / (b : ℝ) ≤ Real.distInt (((b - n : ℕ) : ℝ) / (b : ℝ)) := by
    rw [distInt_of_mem_Ico (by positivity)
      ((div_lt_one hbpos).mpr (by exact_mod_cast (show b - n < b by omega)))]; split_ifs
    · exact div_le_div_of_nonneg_right (by exact_mod_cast (show 2 ≤ b - n by omega)) hbpos.le
    · rw [show 1 - ((b - n : ℕ) : ℝ) / (b : ℝ) = (n : ℝ) / (b : ℝ) by
        rw [Nat.cast_sub (by omega : n ≤ b)]; field_simp [hbpos.ne']; ring]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hn2) hbpos.le
  linarith [div_lt_div_of_pos_right one_lt_two hbpos]

private lemma sortedCircleGaps_radicalInverse_range_subset {b : ℕ} (hb : 2 ≤ b) {n : ℕ}
    (hn : 1 ≤ n) :
    sortedCircleGaps (NumberTheory.Discrepancy.radicalInverse b) (Finset.range (n + 1)) ⊆
      {(1 : ℝ) / (b : ℝ) ^ (Nat.log b n + 1),
       ((b - n / b ^ Nat.log b n : ℕ) : ℝ) / (b : ℝ) ^ (Nat.log b n + 1),
       ((b + 1 - n / b ^ Nat.log b n : ℕ) : ℝ) / (b : ℝ) ^ (Nat.log b n + 1)} := by
  have hb1 : 1 < b := by omega
  let m : ℕ := Nat.log b n; let c : ℕ := n / b ^ m; let B : ℝ := (b : ℝ) ^ (m + 1)
  have hBpos : 0 < B := by positivity
  have hbpow_le : b ^ m ≤ n := Nat.pow_log_le_self b (by omega)
  have hn_lt : n < b ^ (m + 1) := Nat.lt_pow_succ_log_self hb1 n
  have hbm_pos : 0 < b ^ m := pow_pos (by omega : 0 < b) m
  have hc1 : 1 ≤ c := (Nat.le_div_iff_mul_le hbm_pos).mpr (by simpa using hbpow_le)
  have hcb : c < b := Nat.div_lt_of_lt_mul (by rwa [← pow_succ])
  let S := Finset.range (n + 1); let U : Finset ℕ := S.image (revDigits b (m + 1))
  have hU_iff : ∀ u, u ∈ U ↔ u < b ^ (m + 1) ∧ revDigits b (m + 1) u ≤ n := fun u ↦ by
    simp only [U, S, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨k, hk, hku⟩ ↦ ⟨hku ▸ revDigits_lt hb1 (m + 1) k,
        by rw [← hku, revDigits_revDigits hb1 (m + 1) (by omega)]; omega⟩,
      fun ⟨hu, hle⟩ ↦ ⟨revDigits b (m + 1) u, by omega, revDigits_revDigits hb1 (m + 1) hu⟩⟩
  have hcell_iff : ∀ t < b ^ m, ∀ d < b,
      b * t + d ∈ U ↔ d * b ^ m + revDigits b m t ≤ n := fun t ht d hd ↦ by
    have hlt : b * t + d < b ^ (m + 1) := by rw [pow_succ']; nlinarith
    have hrev : revDigits b (m + 1) (b * t + d) = d * b ^ m + revDigits b m t := by
      simp only [revDigits, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hd,
        Nat.mul_add_div (by omega : 0 < b), Nat.div_eq_of_lt hd, add_zero]
    rw [hU_iff, hrev]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hlt, h⟩⟩
  have hU_base : ∀ t < b ^ m, b * t + (c - 1) ∈ U := fun t ht ↦
    (hcell_iff t ht (c - 1) (by omega)).mpr <| le_of_lt <| calc
      (c - 1) * b ^ m + revDigits b m t < (c - 1 + 1) * b ^ m := by
        have := revDigits_lt hb1 m t; nlinarith
      _ = c * b ^ m := by rw [Nat.sub_add_cancel hc1]
      _ ≤ n := Nat.div_mul_le_self n (b ^ m)
  have hU_down : ∀ t < b ^ m, ∀ d < b, ∀ d' ≤ d, b * t + d ∈ U → b * t + d' ∈ U :=
    fun t ht d hd d' hd' hmem ↦ (hcell_iff t ht d' (lt_of_le_of_lt hd' hd)).mpr <|
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ hd') _).trans ((hcell_iff t ht d hd).mp hmem)
  have hU_lt : ∀ u ∈ U, u / b < b ^ m ∧ u % b ≤ c := fun u hu ↦ by
    have hu_lt := (hU_iff u).mp hu |>.1
    have ht : u / b < b ^ m := Nat.div_lt_of_lt_mul (by rwa [← pow_succ'])
    have hd : u % b < b := Nat.mod_lt u (by omega)
    have hle := (hcell_iff (u / b) ht (u % b) hd).mp (by rwa [Nat.div_add_mod])
    refine ⟨ht, ?_⟩
    by_contra hgt
    have hc_div : n < (c + 1) * b ^ m := by
      have hdiv := Nat.lt_div_mul_add (a := n) hbm_pos; dsimp [c]; linarith
    have hge : (c + 1) * b ^ m ≤ (u % b) * b ^ m + revDigits b m (u / b) :=
      (Nat.mul_le_mul_right _ (by omega : c + 1 ≤ u % b)).trans (Nat.le_add_right _ _)
    omega
  have hU_card : U.card = n + 1 := by
    rw [Finset.card_image_of_injOn (fun k₁ hk₁ k₂ hk₂ h ↦ revDigits_injOn hb1 (m + 1)
      (lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₁)) hn_lt)
      (lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₂)) hn_lt) h), Finset.card_range]
  let e : Fin (n + 1) ≃o U := U.orderIsoOfFin hU_card
  let uOf : Fin (n + 1) → ℕ := fun i ↦ (e i).val
  let f : Fin (n + 1) → ℝ := fun i ↦ (uOf i : ℝ) / B
  have hf_strict : StrictMono f := fun i₁ i₂ h ↦
    div_lt_div_of_pos_right (by exact_mod_cast e.strictMono h) hBpos
  have hmem : ∀ i : Fin (n + 1), ∃ k ∈ S, NumberTheory.Discrepancy.radicalInverse b k = f i :=
    fun i ↦ by
      obtain ⟨k, hkS, hku⟩ := Finset.mem_image.mp (e i).prop
      exact ⟨k, hkS, by rw [radicalInverse_eq_revDigits_div_pow hb1
        (lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hkS)) hn_lt), hku]⟩
  rw [sortedCircleGaps_eq_of_strictMono (Finset.card_range (n + 1)) hf_strict hmem]
  intro g hg; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hg
  rw [Dynamics.circlePartitionGap_def]; simp only [Finset.mem_insert, Finset.mem_singleton]
  have hno_between : ∀ (i : Fin (n + 1)) (hi : i.val + 1 < n + 1), ∀ w ∈ U,
      ¬ (uOf i < w ∧ w < uOf ⟨i.val + 1, hi⟩) := fun i hi w hw ⟨h1, h2⟩ ↦ by
    have hlt1 : i.val < (e.symm ⟨w, hw⟩).val := Fin.lt_def.mp (e.lt_symm_apply.mpr h1)
    have hlt2 : (e.symm ⟨w, hw⟩).val < i.val + 1 :=
      Fin.lt_def.mp (e.symm_apply_lt.mpr (show (⟨w, hw⟩ : U) < e ⟨i.val + 1, hi⟩ from h2))
    omega
  have hsub_gap : ∀ t d : ℕ, c - 1 ≤ d → d ≤ c →
      (((b * (t + 1) : ℕ) : ℝ) - ((b * t + d : ℕ) : ℝ)) / B = ((b - c : ℕ) : ℝ) / B ∨
        (((b * (t + 1) : ℕ) : ℝ) - ((b * t + d : ℕ) : ℝ)) / B = ((b + 1 - c : ℕ) : ℝ) / B :=
    fun t d hd1 hd2 ↦ by
      rcases (show d = c ∨ d = c - 1 by omega) with rfl | rfl
      · left; rw [Nat.cast_sub (by omega : c ≤ b)]; congr 1; push_cast; ring
      · right; rw [Nat.cast_sub (by omega : c ≤ b + 1)]; congr 1; push_cast
        rw [Nat.cast_sub hc1]; ring
  split_ifs with hj
  · let j' : Fin (n + 1) := ⟨j.val + 1, Nat.succ_lt_succ hj⟩
    have hul : uOf j < uOf j' := e.strictMono (Fin.lt_def.mpr (Nat.lt_succ_self j.val))
    by_cases hsucc : uOf j + 1 ∈ U
    · have heq : uOf j' = uOf j + 1 := by
        by_contra hne
        exact hno_between j (Nat.succ_lt_succ hj) (uOf j + 1) hsucc
          ⟨Nat.lt_succ_self _, lt_of_le_of_ne (Nat.succ_le_of_lt hul) (Ne.symm hne)⟩
      left; dsimp [f]; change (uOf j' : ℝ) / B - (uOf j : ℝ) / B = _; rw [heq]; push_cast; ring
    · right
      let t : ℕ := uOf j / b; let d : ℕ := uOf j % b
      have htd : uOf j = b * t + d := (Nat.div_add_mod (uOf j) b).symm
      obtain ⟨ht_lt, hd_le_c⟩ := hU_lt (uOf j) (e j).prop
      have hd_ge : c - 1 ≤ d := by
        by_contra hlt_d; apply hsucc
        rw [htd, show b * t + d + 1 = b * t + (d + 1) by omega]
        exact hU_down t ht_lt (c - 1) (by omega) (d + 1) (by omega) (hU_base t ht_lt)
      obtain ⟨ht'_lt, hd'_le_c⟩ := hU_lt (uOf j') (e j').prop
      have htd' : uOf j' = b * (uOf j' / b) + uOf j' % b := (Nat.div_add_mod (uOf j') b).symm
      have ht1_lt : t + 1 < b ^ m := by
        by_contra hge
        have hmul_le : b * (uOf j' / b) ≤ b * t := Nat.mul_le_mul_left b (by omega)
        exact hsucc ((show uOf j' = uOf j + 1 by omega) ▸ (e j').prop)
      have hnext_mem : b * (t + 1) ∈ U := by
        simpa using hU_down (t + 1) ht1_lt (c - 1) (by omega) 0 (Nat.zero_le _)
          (hU_base (t + 1) ht1_lt)
      have hu'_le_next : uOf j' ≤ b * (t + 1) := by
        by_contra hgt
        have hd_lt_b : d < b := Nat.mod_lt _ (by omega)
        exact hno_between j (Nat.succ_lt_succ hj) (b * (t + 1)) hnext_mem
          ⟨by rw [htd]; nlinarith, not_le.mp hgt⟩
      have hu'_ge_next : b * (t + 1) ≤ uOf j' := by
        by_contra hlt_next
        have ht'_lt_t1 : uOf j' / b < t + 1 :=
          Nat.div_lt_of_lt_mul (by have := not_le.mp hlt_next; nlinarith)
        have ht_le_t' : t ≤ uOf j' / b :=
          (Nat.le_div_iff_mul_le (by omega : 0 < b)).mpr (by rw [Nat.mul_comm]; omega)
        have ht'_eq : uOf j' / b = t := by omega
        apply hsucc
        rw [htd, show b * t + d + 1 = b * t + (d + 1) by omega]
        exact hU_down t ht_lt (uOf j' % b) (Nat.mod_lt _ (by omega)) (d + 1)
          (by rw [ht'_eq] at htd'; omega) (by rw [← ht'_eq, Nat.div_add_mod]; exact (e j').prop)
      have hu'_eq : uOf j' = b * (t + 1) := le_antisymm hu'_le_next hu'_ge_next
      change (uOf j' : ℝ) / B - (uOf j : ℝ) / B = _ ∨ (uOf j' : ℝ) / B - (uOf j : ℝ) / B = _
      rw [← sub_div, hu'_eq, htd]; exact hsub_gap t d hd_ge hd_le_c
  · right
    have hj_lt : j.val < n + 1 := j.isLt
    have hj_eq : j = ⟨n, lt_add_one n⟩ := Fin.ext (by dsimp; omega)
    have h0_mem : 0 ∈ U := by
      simpa using hU_down 0 hbm_pos (c - 1) (by omega) 0 (Nat.zero_le _) (hU_base 0 hbm_pos)
    have hu0 : uOf 0 = 0 := by
      have hle : uOf 0 ≤ uOf (e.symm ⟨0, h0_mem⟩) := e.monotone (Fin.zero_le _)
      dsimp [uOf] at hle; rw [e.apply_symm_apply] at hle; exact Nat.eq_zero_of_le_zero hle
    let t : ℕ := uOf j / b; let d : ℕ := uOf j % b
    have htd : uOf j = b * t + d := (Nat.div_add_mod (uOf j) b).symm
    obtain ⟨ht_lt, hd_le_c⟩ := hU_lt (uOf j) (e j).prop
    have hlast_mem : b * (b ^ m - 1) + (c - 1) ∈ U := hU_base (b ^ m - 1) (by omega)
    have hge_last : b * (b ^ m - 1) + (c - 1) ≤ uOf j := by
      have hle : uOf (e.symm ⟨_, hlast_mem⟩) ≤ uOf j := e.monotone <| by
        rw [hj_eq]; exact Fin.le_def.mpr (Nat.le_of_lt_succ (e.symm _).isLt)
      dsimp [uOf] at hle; rwa [e.apply_symm_apply] at hle
    have ht_eq : t = b ^ m - 1 := by
      have hd_lt_b : d < b := Nat.mod_lt _ (by omega)
      by_contra hne
      have hmul : b * (t + 1) ≤ b * (b ^ m - 1) := Nat.mul_le_mul_left b (by omega)
      nlinarith
    have hb_mul : b * (t + 1) = b ^ (m + 1) := by
      rw [ht_eq, Nat.sub_add_cancel hbm_pos, ← pow_succ']
    have hd_ge : c - 1 ≤ d := by rw [htd, ht_eq] at hge_last; omega
    have h1B : 1 + f 0 - f j = (((b * (t + 1) : ℕ) : ℝ) - ((b * t + d : ℕ) : ℝ)) / B := by
      dsimp only [f]; rw [hu0, Nat.cast_zero, zero_div, add_zero, htd, sub_div, hb_mul,
        Nat.cast_pow, show (b : ℝ) ^ (m + 1) = B from rfl, div_self hBpos.ne']
    rw [h1B]; exact hsub_gap t d hd_ge hd_le_c

/-- Every prefix `{0, ..., n}` (`Finset.range (n + 1)`) of the base-`b` van der Corput sequence
(`2 ≤ b`) has at most `3` circular arc gap lengths. -/
theorem hasAtMostCircleGaps_radicalInverse_range {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    HasAtMostCircleGaps (NumberTheory.Discrepancy.radicalInverse b) (Finset.range (n + 1)) 3 := by
  rw [hasAtMostCircleGaps_def]; rcases eq_or_ne n 0 with rfl | hn0
  · rw [zero_add, ← pow_zero b, card_sortedCircleGaps_radicalInverse_range_pow hb 0]; omega
  · exact (Finset.card_le_card (sortedCircleGaps_radicalInverse_range_subset hb (by omega))).trans
      ((Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1))

/-- Every prefix `{0, ..., n}` (`Finset.range (n + 1)`) of the base-`b` van der Corput sequence
(`2 ≤ b`) has at most `3` nearest-integer gap lengths. -/
theorem hasAtMostDistIntGaps_radicalInverse_range {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    HasAtMostDistIntGaps (NumberTheory.Discrepancy.radicalInverse b) (Finset.range (n + 1)) 3 :=
  (card_sortedDistIntGaps_le_card_sortedCircleGaps _ _).trans
    (hasAtMostCircleGaps_radicalInverse_range hb n)

/-- Every prefix `{0, ..., n}` (`Finset.range (n + 1)`) of the base-`2` van der Corput sequence
has at most `2` circular arc gap lengths. -/
theorem hasAtMostCircleGaps_radicalInverse_two_range (n : ℕ) :
    HasAtMostCircleGaps (NumberTheory.Discrepancy.radicalInverse 2) (Finset.range (n + 1)) 2 := by
  rw [hasAtMostCircleGaps_def]; rcases eq_or_ne n 0 with rfl | hn0
  · rw [zero_add, ← pow_zero 2, card_sortedCircleGaps_radicalInverse_range_pow le_rfl 0]; omega
  · have hsub := sortedCircleGaps_radicalInverse_range_subset (le_rfl : 2 ≤ 2) (by omega : 1 ≤ n)
    have hc1 : 1 ≤ n / 2 ^ Nat.log 2 n :=
      (Nat.le_div_iff_mul_le (pow_pos zero_lt_two _)).mpr (by simpa using Nat.pow_log_le_self 2 hn0)
    have hc2 : n / 2 ^ Nat.log 2 n < 2 :=
      Nat.div_lt_of_lt_mul (by rw [← pow_succ]; exact Nat.lt_pow_succ_log_self one_lt_two n)
    have hceq : n / 2 ^ Nat.log 2 n = 1 := by omega
    have hsub2 : sortedCircleGaps (NumberTheory.Discrepancy.radicalInverse 2)
        (Finset.range (n + 1)) ⊆
        {(1 : ℝ) / 2 ^ (Nat.log 2 n + 1), (2 : ℝ) / 2 ^ (Nat.log 2 n + 1)} := fun x hx ↦ by
      have hx' := hsub hx
      simp only [hceq, Finset.mem_insert, Finset.mem_singleton] at hx' ⊢
      norm_num at hx' ⊢; exact hx'
    exact (Finset.card_le_card hsub2).trans ((Finset.card_insert_le _ _).trans (by simp))

/-- Every prefix `{0, ..., n}` (`Finset.range (n + 1)`) of the base-`2` van der Corput sequence
has at most `2` nearest-integer gap lengths. -/
theorem hasAtMostDistIntGaps_radicalInverse_two_range (n : ℕ) :
    HasAtMostDistIntGaps (NumberTheory.Discrepancy.radicalInverse 2) (Finset.range (n + 1)) 2 :=
  (card_sortedDistIntGaps_le_card_sortedCircleGaps _ _).trans
    (hasAtMostCircleGaps_radicalInverse_two_range n)

/-- Omitting `x_0 = 0`, every prefix `{1, ..., N}` (`Finset.Icc 1 N`) of the base-`b` van der
Corput sequence (`2 ≤ b`) has at most `4` circular arc gap lengths. -/
theorem hasAtMostCircleGaps_radicalInverse_Icc {b : ℕ} (hb : 2 ≤ b) (N : ℕ) :
    HasAtMostCircleGaps (NumberTheory.Discrepancy.radicalInverse b) (Finset.Icc 1 N) 4 := by
  classical
  rw [hasAtMostCircleGaps_def]; cases N with
  | zero => simp [sortedCircleGaps_def]
  | succ m =>
    let φ := NumberTheory.Discrepancy.radicalInverse b
    let S := Finset.Icc 1 (m + 1); let V : Finset ℝ := S.image φ
    have hV_card : V.card = m + 1 := by
      rw [Finset.card_image_of_injective _ (injective_radicalInverse hb)]; simp [S]
    let e : Fin (m + 1) ≃o V := V.orderIsoOfFin hV_card
    let f : Fin (m + 1) → ℝ := fun i ↦ (e i).val
    have hf_strict : StrictMono f := fun i₁ i₂ h ↦ e.strictMono h
    have hmem : ∀ i : Fin (m + 1), ∃ k ∈ S, φ k = f i := fun i ↦ Finset.mem_image.mp (e i).prop
    have hf_pos : ∀ i : Fin (m + 1), 0 < f i := fun i ↦ by
      obtain ⟨k, hkS, hfk⟩ := hmem i
      have hne : f i ≠ 0 := fun h0 ↦ (by have := (Finset.mem_Icc.mp hkS).1; omega : k ≠ 0) <|
        injective_radicalInverse hb (by
          dsimp [φ] at hfk; rw [hfk, h0, NumberTheory.Discrepancy.radicalInverse_zero])
      exact lt_of_le_of_ne (hfk ▸ NumberTheory.Discrepancy.radicalInverse_nonneg b k) hne.symm
    let f₀ : Fin (m + 2) → ℝ := Fin.cons 0 f
    have hf₀_strict : StrictMono f₀ := fun i₁ i₂ hlt ↦ by
      rcases Fin.eq_zero_or_eq_succ i₁ with rfl | ⟨j₁, rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ i₂ with rfl | ⟨j₂, rfl⟩
      · exact absurd hlt (lt_irrefl 0)
      · simpa [f₀] using hf_pos j₂
      · exact absurd (Fin.lt_def.mp hlt) (by simp)
      · simpa [f₀] using hf_strict (Fin.succ_lt_succ_iff.mp hlt)
    have hmem₀ : ∀ i : Fin (m + 2), ∃ k ∈ Finset.range (m + 2), φ k = f₀ i := fun i ↦ by
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · exact ⟨0, Finset.mem_range.mpr (by omega), NumberTheory.Discrepancy.radicalInverse_zero b⟩
      · obtain ⟨k, hkS, hfk⟩ := hmem j
        exact ⟨k, Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hkS).2; omega), hfk⟩
    have hgap₀ := sortedCircleGaps_eq_of_strictMono (Finset.card_range (m + 2)) hf₀_strict hmem₀
    rw [sortedCircleGaps_eq_of_strictMono (by simp [S] : S.card = m + 1) hf_strict hmem]
    have hsub : Finset.univ.image (Dynamics.circlePartitionGap f) ⊆
        insert (Dynamics.circlePartitionGap f ⟨m, lt_add_one m⟩)
          (sortedCircleGaps φ (Finset.range (m + 2))) := fun g hg ↦ by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hg
      by_cases hj : j.val < m
      · refine Finset.mem_insert_of_mem
          (hgap₀ ▸ Finset.mem_image.mpr ⟨j.succ, Finset.mem_univ _, ?_⟩)
        have hj' : (j.succ).val < m + 1 := Nat.succ_lt_succ hj
        rw [Dynamics.circlePartitionGap_def, Dynamics.circlePartitionGap_def,
          dite_eq_left hj', dite_eq_left hj]
        change f₀ (⟨j.val + 1, Nat.succ_lt_succ hj⟩ : Fin (m + 1)).succ - f₀ j.succ =
          f ⟨j.val + 1, Nat.succ_lt_succ hj⟩ - f j
        simp only [f₀, Fin.cons_succ]
      · have := j.isLt
        rw [show j = ⟨m, lt_add_one m⟩ from Fin.ext (by dsimp; omega)]
        exact Finset.mem_insert_self _ _
    exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right (hasAtMostCircleGaps_radicalInverse_range hb (m + 1)) 1))

/-- Omitting `x_0 = 0`, every prefix `{1, ..., N}` (`Finset.Icc 1 N`) of the base-`b` van der
Corput sequence (`2 ≤ b`) has at most `4` nearest-integer gap lengths. -/
theorem hasAtMostDistIntGaps_radicalInverse_Icc {b : ℕ} (hb : 2 ≤ b) (N : ℕ) :
    HasAtMostDistIntGaps (NumberTheory.Discrepancy.radicalInverse b) (Finset.Icc 1 N) 4 :=
  (card_sortedDistIntGaps_le_card_sortedCircleGaps _ _).trans
    (hasAtMostCircleGaps_radicalInverse_Icc hb N)

private lemma sortedCircleGaps_radicalInverse_five_Icc_six_eq :
    sortedCircleGaps (NumberTheory.Discrepancy.radicalInverse 5) (Finset.Icc 1 6) =
      {4 / 25, 1 / 25, 5 / 25, 6 / 25} := by
  let f : Fin 6 → ℝ := ![1 / 25, 5 / 25, 6 / 25, 10 / 25, 15 / 25, 20 / 25]
  let idx : Fin 6 → ℕ := ![5, 1, 6, 2, 3, 4]
  have hf : StrictMono f := fun i₁ i₂ h ↦ by
    fin_cases i₁ <;> fin_cases i₂ <;> simp [f] at h ⊢ <;> norm_num
  have hrec := NumberTheory.Discrepancy.radicalInverse_rec (b := 5) (by omega)
  have h0 := NumberTheory.Discrepancy.radicalInverse_zero 5
  have hmem : ∀ i : Fin 6, ∃ k ∈ Finset.Icc 1 6,
      NumberTheory.Discrepancy.radicalInverse 5 k = f i := fun i ↦
    ⟨idx i, by fin_cases i <;> decide,
      by fin_cases i <;> dsimp [idx, f] <;> rw [hrec, hrec, h0] <;> norm_num⟩
  rw [sortedCircleGaps_eq_of_strictMono (by decide : (Finset.Icc 1 6).card = 5 + 1) hf hmem]
  ext g; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  refine ⟨fun ⟨j, hr⟩ ↦ by subst hr; fin_cases j <;> rw [Dynamics.circlePartitionGap_def] <;>
    simp [f] <;> norm_num, ?_⟩
  rintro (rfl | rfl | rfl | rfl)
  · exact ⟨0, by rw [Dynamics.circlePartitionGap_def]; simp [f]; norm_num⟩
  · exact ⟨1, by rw [Dynamics.circlePartitionGap_def]; simp [f]; norm_num⟩
  · exact ⟨3, by rw [Dynamics.circlePartitionGap_def]; simp [f]; norm_num⟩
  · exact ⟨5, by rw [Dynamics.circlePartitionGap_def]; simp [f]; norm_num⟩

/-- Sharpness of the four-gap bound when `x_0 = 0` is omitted: at `b = 5` and `N = 6`,
`{x_1, ..., x_6}` has exactly `4` circular arc gap lengths (`1/25`, `4/25`, `5/25`, `6/25`). -/
theorem card_sortedCircleGaps_radicalInverse_five_Icc_six :
    (sortedCircleGaps (NumberTheory.Discrepancy.radicalInverse 5) (Finset.Icc 1 6)).card = 4 := by
  rw [sortedCircleGaps_radicalInverse_five_Icc_six_eq,
    Finset.card_insert_of_notMem (by norm_num), Finset.card_insert_of_notMem (by norm_num),
    Finset.card_insert_of_notMem (by norm_num), Finset.card_singleton]

/-- Sharpness of the four-gap bound for nearest-integer distances when `x_0 = 0` is omitted: at
`b = 5` and `N = 6`, `{x_1, ..., x_6}` has exactly `4` nearest-integer gap lengths. -/
theorem card_sortedDistIntGaps_radicalInverse_five_Icc_six :
    (sortedDistIntGaps (NumberTheory.Discrepancy.radicalInverse 5) (Finset.Icc 1 6)).card = 4 := by
  rw [sortedDistIntGaps_eq_image_distInt, sortedCircleGaps_radicalInverse_five_Icc_six_eq]
  have hid : ∀ g ∈ ({4 / 25, 1 / 25, 5 / 25, 6 / 25} : Finset ℝ), Real.distInt g = g :=
    fun g hg ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl | rfl | rfl <;>
        (rw [distInt_of_mem_Ico (by norm_num) (by norm_num)]; norm_num)
  rw [Finset.image_congr hid, Finset.image_id',
    Finset.card_insert_of_notMem (by norm_num), Finset.card_insert_of_notMem (by norm_num),
    Finset.card_insert_of_notMem (by norm_num), Finset.card_singleton]

private lemma abs_card_Ico_pow_radicalInverse_le_one {b : ℕ} (hb : 2 ≤ b) (j q : ℕ)
    {a d : ℝ} (ha : 0 ≤ a) (had : a ≤ d) (hd : d ≤ 1) :
    |(((Finset.Ico (q * b ^ j) ((q + 1) * b ^ j)).filter fun n ↦
        a ≤ NumberTheory.Discrepancy.radicalInverse b n ∧
          NumberTheory.Discrepancy.radicalInverse b n < d).card : ℝ) -
      ((b ^ j : ℕ) : ℝ) * (d - a)| ≤ 1 := by
  classical
  have hbj_pos : 0 < b ^ j := pow_pos (by omega : 0 < b) j
  let B : ℝ := ((b ^ j : ℕ) : ℝ)
  have hBpos : 0 < B := by positivity
  let θ : ℝ := NumberTheory.Discrepancy.radicalInverse b q
  obtain ⟨hθ0, hθ1⟩ := NumberTheory.Discrepancy.radicalInverse_mem_Ico b q
  let L : ℤ := ⌈B * a - θ⌉; let R : ℤ := ⌈B * d - θ⌉
  have hLR : L ≤ R := Int.ceil_mono (by nlinarith)
  have hval : ∀ {n : ℕ}, q * b ^ j ≤ n → n < (q + 1) * b ^ j →
      NumberTheory.Discrepancy.radicalInverse b n =
        ((revDigits b j (n - q * b ^ j) : ℝ) + θ) / B := fun {n} hlo hhi ↦ by
    have hr_lt : n - q * b ^ j < b ^ j := by rw [add_mul, one_mul] at hhi; omega
    have hn_eq : n = b ^ j * q + (n - q * b ^ j) := by rw [Nat.mul_comm]; omega
    rw [radicalInverse_eq_revDigits_add (by omega) j n, ← revDigits_mod (by omega) j n,
      show n % b ^ j = n - q * b ^ j by
        conv_lhs => rw [hn_eq]
        rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hr_lt],
      show n / b ^ j = q by
        conv_lhs => rw [hn_eq]
        rw [Nat.mul_add_div hbj_pos, Nat.div_eq_of_lt hr_lt, add_zero],
      show (b : ℝ) ^ j = B by dsimp [B]; push_cast; rfl]
  have hbij : (((Finset.Ico (q * b ^ j) ((q + 1) * b ^ j)).filter fun n ↦
        a ≤ NumberTheory.Discrepancy.radicalInverse b n ∧
          NumberTheory.Discrepancy.radicalInverse b n < d).card) = (Finset.Ico L R).card :=
    Finset.card_bij (fun n _ ↦ (revDigits b j (n - q * b ^ j) : ℤ))
      (fun n hn ↦ by
        obtain ⟨hnI, h1, h2⟩ := Finset.mem_filter.mp hn
        obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hnI
        rw [hval hlo hhi, le_div_iff₀ hBpos] at h1; rw [hval hlo hhi, div_lt_iff₀ hBpos] at h2
        exact Finset.mem_Ico.mpr ⟨Int.ceil_le.mpr (by push_cast; linarith),
          Int.lt_ceil.mpr (by push_cast; linarith)⟩)
      (fun n₁ hn₁ n₂ hn₂ h ↦ by
        obtain ⟨hlo₁, hhi₁⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hn₁).1
        obtain ⟨hlo₂, hhi₂⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hn₂).1
        rw [add_mul, one_mul] at hhi₁ hhi₂
        have := revDigits_injOn (by omega) j (by omega) (by omega) (Int.ofNat.inj h); omega)
      (fun z hz ↦ by
        obtain ⟨hzL, hzR⟩ := Finset.mem_Ico.mp hz
        have hza : B * a - θ ≤ (z : ℝ) := Int.ceil_le.mp hzL
        have hzd : (z : ℝ) < B * d - θ := Int.lt_ceil.mp hzR
        have hz0 : 0 ≤ z := by
          have : (-1 : ℝ) < (z : ℝ) := by nlinarith
          exact_mod_cast (show (-1 : ℤ) < z by exact_mod_cast this)
        have hzt_cast : ((z.toNat : ℕ) : ℝ) = (z : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hz0
        have hzt_lt : z.toNat < b ^ j := by
          exact_mod_cast (show ((z.toNat : ℕ) : ℝ) < ((b ^ j : ℕ) : ℝ) by rw [hzt_cast]; nlinarith)
        let r := revDigits b j z.toNat; let n := q * b ^ j + r
        have hnlo : q * b ^ j ≤ n := Nat.le_add_right _ _
        have hnhi : n < (q + 1) * b ^ j := by
          have := revDigits_lt (by omega : 1 < b) j z.toNat; rw [add_mul, one_mul]; omega
        have hrev_r : revDigits b j (n - q * b ^ j) = z.toNat := by
          rw [show n - q * b ^ j = r by omega]; exact revDigits_revDigits (by omega) j hzt_lt
        refine ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hnlo, hnhi⟩, ?_⟩,
          by rw [hrev_r, Int.toNat_of_nonneg hz0]⟩
        rw [hval hnlo hnhi, hrev_r, le_div_iff₀ hBpos, div_lt_iff₀ hBpos, hzt_cast]
        exact ⟨by linarith, by linarith⟩)
  rw [hbij, Int.card_Ico, show (((R - L).toNat : ℕ) : ℝ) = (R : ℝ) - (L : ℝ) from
    (congrArg (Int.cast : ℤ → ℝ) (Int.toNat_of_nonneg (sub_nonneg.mpr hLR))).trans
      (Int.cast_sub R L)]
  have := Int.le_ceil (B * a - θ); have := Int.ceil_lt_add_one (B * a - θ)
  have := Int.le_ceil (B * d - θ); have := Int.ceil_lt_add_one (B * d - θ)
  exact abs_le.mpr ⟨by dsimp [L, R, B] at *; linarith, by dsimp [L, R, B] at *; linarith⟩

private lemma abs_card_Ico_add_le (f : ℕ → ℝ) (M L₁ L₂ : ℕ) {a d E₁ E₂ : ℝ}
    (h₁ : |(((Finset.Ico M (M + L₁)).filter fun n ↦ a ≤ f n ∧ f n < d).card : ℝ) -
        (L₁ : ℝ) * (d - a)| ≤ E₁)
    (h₂ : |(((Finset.Ico (M + L₁) (M + L₁ + L₂)).filter fun n ↦
        a ≤ f n ∧ f n < d).card : ℝ) - (L₂ : ℝ) * (d - a)| ≤ E₂) :
    |(((Finset.Ico M (M + (L₁ + L₂))).filter fun n ↦ a ≤ f n ∧ f n < d).card : ℝ) -
        ((L₁ + L₂ : ℕ) : ℝ) * (d - a)| ≤ E₁ + E₂ := by
  classical
  let A₁ := Finset.Ico M (M + L₁)
  let A₂ := Finset.Ico (M + L₁) (M + L₁ + L₂)
  have hdisj : Disjoint A₁ A₂ := Finset.disjoint_left.mpr fun n hn1 hn2 ↦ by
    have := (Finset.mem_Ico.mp hn1).2; have := (Finset.mem_Ico.mp hn2).1; omega
  have hunion : Finset.Ico M (M + (L₁ + L₂)) = A₁ ∪ A₂ := by
    ext n; simp only [A₁, A₂, Finset.mem_union, Finset.mem_Ico]; omega
  rw [hunion, Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj), Nat.cast_add]
  have hsplit : (((A₁.filter fun n ↦ a ≤ f n ∧ f n < d).card : ℝ) +
        ((A₂.filter fun n ↦ a ≤ f n ∧ f n < d).card : ℝ)) - ((L₁ + L₂ : ℕ) : ℝ) * (d - a) =
      (((A₁.filter fun n ↦ a ≤ f n ∧ f n < d).card : ℝ) - (L₁ : ℝ) * (d - a)) +
        (((A₂.filter fun n ↦ a ≤ f n ∧ f n < d).card : ℝ) - (L₂ : ℝ) * (d - a)) := by
    push_cast; ring
  rw [hsplit]; exact (abs_add_le _ _).trans (add_le_add h₁ h₂)

private lemma seqExtremeDiscrepancy_finOne_le_of_abs_card_Icc_le (f : ℕ → ℝ) {N : ℕ} {B : ℝ}
    (hN : 1 ≤ N)
    (hB : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      |(((Finset.Icc 1 N).filter fun n ↦ a ≤ f n ∧ f n < b).card : ℝ) - (N : ℝ) * (b - a)| ≤ B) :
    NumberTheory.Discrepancy.seqExtremeDiscrepancy (fun n (_ : Fin 1) ↦ f n) N ≤ B / (N : ℝ) := by
  classical
  let ω : ℕ → Fin 1 → ℝ := fun n _ ↦ f n
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  rw [NumberTheory.Discrepancy.seqExtremeDiscrepancy_def]
  refine div_le_div_of_nonneg_right ?_ hNpos.le
  rw [NumberTheory.Discrepancy.linfExtremeDiscrepancy_def]
  refine csSup_le ⟨|NumberTheory.Discrepancy.localDiscrepancy
      (NumberTheory.Discrepancy.seqPrefix ω N) (NumberTheory.Discrepancy.axisBox 0 0)|,
      0, ⟨le_rfl, fun _ ↦ zero_le_one⟩, 0, ⟨le_rfl, fun _ ↦ zero_le_one⟩, fun _ ↦ le_rfl, rfl⟩ ?_
  rintro _ ⟨x, hx, y, hy, hxy, rfl⟩
  have hvol : volume.real (NumberTheory.Discrepancy.axisBox x y) = y 0 - x 0 := by
    rw [NumberTheory.Discrepancy.volume_real_axisBox hxy]; simp
  have hcnt : NumberTheory.Discrepancy.pointCount (NumberTheory.Discrepancy.seqPrefix ω N)
      (NumberTheory.Discrepancy.axisBox x y) =
      ((Finset.Icc 1 N).filter fun n ↦ x 0 ≤ f n ∧ f n < y 0).card := by
    rw [NumberTheory.Discrepancy.pointCount_seqPrefix_eq_card_Icc]
    refine congrArg Finset.card (Finset.filter_congr fun n _ ↦ ?_)
    rw [NumberTheory.Discrepancy.mem_axisBox]
    exact ⟨fun h ↦ h 0, fun h i ↦ by fin_cases i; exact h⟩
  rw [NumberTheory.Discrepancy.localDiscrepancy_def, hcnt, hvol]
  exact hB (x 0) (y 0) (hx.1 0) (hxy 0) (hy.2 0)

private lemma abs_card_Ico_mul_pow_radicalInverse_le {b : ℕ} (hb : 2 ≤ b) (j m₀ c : ℕ)
    {a d : ℝ} (ha : 0 ≤ a) (had : a ≤ d) (hd : d ≤ 1) :
    |(((Finset.Ico (m₀ * b ^ j) (m₀ * b ^ j + c * b ^ j)).filter fun n ↦
        a ≤ NumberTheory.Discrepancy.radicalInverse b n ∧
          NumberTheory.Discrepancy.radicalInverse b n < d).card : ℝ) -
      ((c * b ^ j : ℕ) : ℝ) * (d - a)| ≤ (c : ℝ) := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [show (c + 1) * b ^ j = c * b ^ j + b ^ j by ring]
    have hstep := abs_card_Ico_pow_radicalInverse_le_one hb j (m₀ + c) ha had hd
    rw [show (m₀ + c) * b ^ j = m₀ * b ^ j + c * b ^ j by ring,
      show (m₀ + c + 1) * b ^ j = m₀ * b ^ j + c * b ^ j + b ^ j by ring] at hstep
    exact (abs_card_Ico_add_le _ _ _ _ ih hstep).trans_eq (by push_cast; ring)

private lemma abs_card_Ico_prefix_radicalInverse_le {b : ℕ} (hb : 2 ≤ b) :
    ∀ (K q N : ℕ), N < b ^ K → ∀ {a d : ℝ}, 0 ≤ a → a ≤ d → d ≤ 1 →
      |(((Finset.Ico (q * b ^ K) (q * b ^ K + N)).filter fun n ↦
          a ≤ NumberTheory.Discrepancy.radicalInverse b n ∧
            NumberTheory.Discrepancy.radicalInverse b n < d).card : ℝ) -
        (N : ℝ) * (d - a)| ≤ (b : ℝ) * (K : ℝ)
  | 0, q, N, hN, a, d, _, _, _ => by
    have hN0 : N = 0 := by simp at hN; omega
    subst hN0; simp
  | K + 1, q, N, hN, a, d, ha, had, hd => by
    let c : ℕ := N / b ^ K; let r : ℕ := N % b ^ K
    have hc_lt : c < b := Nat.div_lt_of_lt_mul (by rwa [← pow_succ])
    have hr_lt : r < b ^ K := Nat.mod_lt N (pow_pos (by omega : 0 < b) K)
    rw [show q * b ^ (K + 1) = (q * b) * b ^ K by rw [pow_succ]; ring,
      show N = c * b ^ K + r by rw [Nat.mul_comm c]; exact (Nat.div_add_mod N (b ^ K)).symm]
    have h1 := abs_card_Ico_mul_pow_radicalInverse_le hb K (q * b) c ha had hd
    have h2 := abs_card_Ico_prefix_radicalInverse_le hb K (q * b + c) r hr_lt ha had hd
    rw [show (q * b + c) * b ^ K = q * b * b ^ K + c * b ^ K by ring] at h2
    refine (abs_card_Ico_add_le _ _ _ _ h1 h2).trans ?_
    have hc_le : (c : ℝ) ≤ (b : ℝ) := by exact_mod_cast hc_lt.le
    push_cast; linarith

/-- For every integer base `2 ≤ b`, the van der Corput sequence
`NumberTheory.Discrepancy.radicalInverse b` has extreme discrepancy `O(log N / N)` for `N ≥ 2`. -/
theorem exists_seqExtremeDiscrepancy_radicalInverse_le {b : ℕ} (hb : 2 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      NumberTheory.Discrepancy.seqExtremeDiscrepancy
        (fun n (_ : Fin 1) ↦ NumberTheory.Discrepancy.radicalInverse b n) N ≤
          C * Real.log (N : ℝ) / (N : ℝ) := by
  classical
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C : ℝ := (3 * (b : ℝ) + 2) / Real.log 2
  refine ⟨C, by positivity, fun N hN ↦ ?_⟩
  let K : ℕ := Nat.log 2 (N + 1) + 1
  have hN1_lt : N + 1 < b ^ K :=
    (Nat.lt_pow_succ_log_self one_lt_two (N + 1)).trans_le (Nat.pow_le_pow_left hb K)
  have hlog_ge : 1 ≤ Real.log (N : ℝ) / Real.log 2 :=
    (one_le_div hlog2).mpr (Real.log_le_log zero_lt_two (by exact_mod_cast hN))
  have hK_le : (K : ℝ) ≤ 3 * (Real.log (N : ℝ) / Real.log 2) := by
    have hpow : (2 : ℝ) ^ Nat.log 2 (N + 1) ≤ 2 * (N : ℝ) := by
      have h1 : 2 ^ Nat.log 2 (N + 1) ≤ N + 1 := Nat.pow_log_le_self 2 (by omega)
      exact_mod_cast h1.trans (by omega : N + 1 ≤ 2 * N)
    have hmul : (Nat.log 2 (N + 1) : ℝ) * Real.log 2 ≤ Real.log 2 + Real.log (N : ℝ) := by
      rw [← Real.log_pow, ← Real.log_mul two_ne_zero (by positivity)]
      exact Real.log_le_log (by positivity) hpow
    have hdiv := (le_div_iff₀ hlog2).mpr hmul
    rw [add_div, div_self hlog2.ne'] at hdiv
    have hK_cast : (K : ℝ) = (Nat.log 2 (N + 1) : ℝ) + 1 := by push_cast [K]; ring
    linarith
  refine seqExtremeDiscrepancy_finOne_le_of_abs_card_Icc_le
    (NumberTheory.Discrepancy.radicalInverse b) (by omega) fun a d ha had hd ↦ ?_
  have hpref := abs_card_Ico_prefix_radicalInverse_le hb K 0 (N + 1) hN1_lt ha had hd
  rw [zero_mul, zero_add] at hpref
  let P : ℕ → Prop := fun n ↦
    a ≤ NumberTheory.Discrepancy.radicalInverse b n ∧
      NumberTheory.Discrepancy.radicalInverse b n < d
  have hcard_diff : |(((Finset.Icc 1 N).filter P).card : ℝ) -
      (((Finset.Ico 0 (N + 1)).filter P).card : ℝ)| ≤ 1 := by
    rw [show Finset.Ico 0 (N + 1) = insert 0 (Finset.Icc 1 N) by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.filter_insert]
    split_ifs
    · rw [Finset.card_insert_of_notMem (by simp [Finset.mem_filter, Finset.mem_Icc])]; push_cast
      norm_num
    · norm_num
  have htri : |(((Finset.Icc 1 N).filter P).card : ℝ) - (N : ℝ) * (d - a)| ≤
      |(((Finset.Icc 1 N).filter P).card : ℝ) - (((Finset.Ico 0 (N + 1)).filter P).card : ℝ)| +
        (|(((Finset.Ico 0 (N + 1)).filter P).card : ℝ) - ((N + 1 : ℕ) : ℝ) * (d - a)| +
          |(d - a)|) := by
    rw [show (((Finset.Icc 1 N).filter P).card : ℝ) - (N : ℝ) * (d - a) =
      ((((Finset.Icc 1 N).filter P).card : ℝ) - (((Finset.Ico 0 (N + 1)).filter P).card : ℝ)) +
        ((((Finset.Ico 0 (N + 1)).filter P).card : ℝ) - ((N + 1 : ℕ) : ℝ) * (d - a) +
          (d - a)) by push_cast; ring]
    exact (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
  calc |(((Finset.Icc 1 N).filter P).card : ℝ) - (N : ℝ) * (d - a)|
      ≤ 1 + ((b : ℝ) * (K : ℝ) + 1) :=
        htri.trans (add_le_add hcard_diff (add_le_add hpref
          (abs_le.mpr ⟨by linarith, by linarith⟩)))
    _ ≤ 1 + ((b : ℝ) * (3 * (Real.log (N : ℝ) / Real.log 2)) + 1) := by nlinarith
    _ ≤ C * Real.log (N : ℝ) := by
        dsimp [C]
        calc 1 + ((b : ℝ) * (3 * (Real.log (N : ℝ) / Real.log 2)) + 1)
            = 3 * (b : ℝ) * (Real.log (N : ℝ) / Real.log 2) + 2 := by ring
          _ ≤ 3 * (b : ℝ) * (Real.log (N : ℝ) / Real.log 2) +
                2 * (Real.log (N : ℝ) / Real.log 2) := by linarith
          _ = (3 * (b : ℝ) + 2) / Real.log 2 * Real.log (N : ℝ) := by ring

/-- For every integer base `2 ≤ b` and every `ε > 0`,
`N^{1 - ε} D_N(radicalInverse b) → 0` as `N → ∞`. -/
theorem tendsto_rpow_mul_seqExtremeDiscrepancy_radicalInverse_zero {b : ℕ} (hb : 2 ≤ b)
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (1 - ε) * NumberTheory.Discrepancy.seqExtremeDiscrepancy
        (fun n (_ : Fin 1) ↦ NumberTheory.Discrepancy.radicalInverse b n) N)
      Filter.atTop (nhds 0) := by
  obtain ⟨C, _, hC⟩ := exists_seqExtremeDiscrepancy_radicalInverse_le hb
  exact tendsto_rpow_mul_seqExtremeDiscrepancy_zero_of_log_div hε
    ((Filter.eventually_ge_atTop 2).mono hC)

/-- For every integer base `2 ≤ b`, `1 ≤ k`, and `0 < β < 1`, the van der Corput sequence
`NumberTheory.Discrepancy.radicalInverse b` has `(k, β)`-Poissonian box correlations. -/
theorem hasPoissonianBoxCorr_radicalInverse {b : ℕ} (hb : 2 ≤ b)
    {k : ℕ} (hk : 1 ≤ k) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    HasPoissonianBoxCorr (NumberTheory.Discrepancy.radicalInverse b) k β :=
  hasPoissonianBoxCorr_of_tendsto_seqExtremeDiscrepancy_of_one_le
    (fun n ↦ ⟨NumberTheory.Discrepancy.radicalInverse_nonneg b n,
      (NumberTheory.Discrepancy.radicalInverse_lt_one b n).le⟩)
    (ε := (1 - β) / 2) (by linarith)
    (tendsto_rpow_mul_seqExtremeDiscrepancy_radicalInverse_zero hb (by linarith))
    hk hβ0 (by linarith)

/-- For every integer base `2 ≤ b` and `2 ≤ k`, the van der Corput sequence
`NumberTheory.Discrepancy.radicalInverse b` does not have `(k, 1)`-Poissonian box correlations. -/
theorem not_hasPoissonianBoxCorr_radicalInverse_one {b : ℕ} (hb : 2 ≤ b) {k : ℕ} (hk : 2 ≤ k) :
    ¬ HasPoissonianBoxCorr (NumberTheory.Discrepancy.radicalInverse b) k 1 :=
  not_hasPoissonianBoxCorr_of_frequently_hasAtMostCircleGaps
    (NumberTheory.Discrepancy.radicalInverse b)
    (NumberTheory.Discrepancy.radicalInverse_mem_Ico b)
    ⟨4, (Filter.Eventually.of_forall (hasAtMostCircleGaps_radicalInverse_Icc hb)).frequently⟩ hk

/-- For every integer base `2 ≤ b` and `2 ≤ k`, the van der Corput sequence
`NumberTheory.Discrepancy.radicalInverse b` does not have functional `(k, 1)`-Poissonian
correlations. -/
theorem not_hasPoissonianCorr_radicalInverse_one {b : ℕ} (hb : 2 ≤ b) {k : ℕ} (hk : 2 ≤ k) :
    ¬ HasPoissonianCorr (NumberTheory.Discrepancy.radicalInverse b) k 1 := fun h ↦
  not_hasPoissonianBoxCorr_radicalInverse_one hb hk
    (hasPoissonianBoxCorr_of_hasPoissonianCorr _ hk 1 h)

/-- For every integer base `2 ≤ b`, the van der Corput sequence
`NumberTheory.Discrepancy.radicalInverse b` does not have classical Poissonian pair
correlations. -/
theorem not_hasPoissonianPairCorr_radicalInverse {b : ℕ} (hb : 2 ≤ b) :
    ¬ HasPoissonianPairCorr (NumberTheory.Discrepancy.radicalInverse b) :=
  not_hasPoissonianBoxCorr_radicalInverse_one hb le_rfl

end Papers.arxiv_2312_11105
