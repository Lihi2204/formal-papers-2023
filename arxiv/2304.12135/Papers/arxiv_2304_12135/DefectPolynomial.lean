module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Porter,
   "Strongly Reduced Lattice Bases", arXiv:2304.12135 (v2),
   https://arxiv.org/abs/2304.12135v2 (2023). Original paper copyright (c) 2023
   Christian Porter, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Orthogonality Defect Polynomial, Unimodal Maximization, and HKZ Comparison

Algebraic and analytic theory of the orthogonality defect upper-bound factor for strongly reduced
lattice bases from Christian Porter, *Strongly Reduced Lattice Bases* (`arXiv:2304.12135v2`),
together with its comparison against the Korkine–Zolotarev (HKZ) orthogonality defect factor and
certified rational and decimal evaluations for all ten benchmark ranks in the paper's numerical
comparison table.

## Main declarations

- **Rising-step product and telescoping ratio**:
  `strongDefectProd`, `strongDefectProd_def`, `strongDefectProd_zero`,
  `strongDefectProd_pos`, `strongDefectProd_succ_div_eq`.
- **Quartic polynomial and unique positive root**:
  `strongDefectQuartic`, `strongDefectQuartic_def`,
  `existsUnique_pos_root_strongDefectQuartic`, `strongDefectBeta`,
  `strongDefectBeta_pos`, `strongDefectQuartic_strongDefectBeta`,
  `strongDefectBeta_unique`, `strongDefectQuartic_nonpos_iff`,
  `strongDefectQuartic_nonneg_iff`, `strongDefectBeta_four`,
  `four_lt_strongDefectBeta_and_lt_nat`,
  `nat_le_floor_strongDefectBeta_of_le_four`.
- **Orthogonality defect bound factor and subset maximization**:
  `strongDefectAlphaProd`, `strongDefectAlphaProd_def`,
  `strongDefectFactor`, `strongDefectFactor_def`,
  `strongDefectAlphaProd_eq_strongDefectProd`,
  `strongDefectAlphaProd_sub_eq_strongDefectProd`,
  `strongDefectFactor_eq_one_of_le_four`,
  `strongDefectFactor_eq_alphaProd_floor`, `one_le_strongDefectFactor`,
  `strongDefectProd_le_strongDefectFactor_of_four_le`,
  `strongDefectProd_le_strongDefectFactor`, `prod_subset_le_strongDefectFactor`.
- **HKZ comparison and benchmark evaluations**:
  `hkzDefectFactor`, `hkzDefectFactor_def`, `hkzDefectFactor_zero`,
  `hkzDefectFactor_succ`, `one_le_hkzDefectFactor`,
  `strongDefectFactor_le_hkzDefectFactor`,
  `strongDefectFactor_lt_hkzDefectFactor`, and exact rational values plus tight decimal
  error bounds across `n ∈ {4, 5, 6, 7, 8, 9, 10, 15, 20, 30}`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2304.12135v2`):
- `\label{orthogonalitydefect}` and its proof (lines 91–97, 142–167):
  `strongDefectProd`, `strongDefectProd_succ_div_eq`,
  `strongDefectQuartic`, `existsUnique_pos_root_strongDefectQuartic`,
  `strongDefectBeta`, `strongDefectAlphaProd`, `strongDefectFactor`,
  `strongDefectProd_le_strongDefectFactor`, `prod_subset_le_strongDefectFactor`.
- HKZ orthogonality defect comparison and `\label{table}` (lines 168–190):
  `hkzDefectFactor`, `strongDefectFactor_le_hkzDefectFactor`,
  `strongDefectFactor_lt_hkzDefectFactor`, and the
  `n ∈ {4, 5, 6, 7, 8, 9, 10, 15, 20, 30}` evaluation and approximation theorems.

## Formalization Notes

- In the displayed formula of `\label{orthogonalitydefect}` (line 94) and the summary definition of
  $f_S(n)$ (line 172) in `arXiv:2304.12135v2`, the product is written with an unbound index $i$ as
  $\prod_{j=\alpha_n}^n \bigl(\frac{n - \alpha_n + 1}{4} + \frac{i}{16}\bigr)$, mixing $k$ and
  $\alpha_n = \sigma = n - k$ from $f(n, k) = \prod_{i=0}^{k-1} \bigl(\frac{n - k + 1}{4} +
  \frac{i}{16}\bigr)$ (line 147). Reindexing $j = \alpha_n + 1 + i$ for $0 \le i < n - \alpha_n$
  gives $\prod_{j=\alpha_n + 1}^n \bigl(\frac{\alpha_n + 1}{4} + \frac{j - \alpha_n - 1}{16}\bigr)$
  (`strongDefectAlphaProd`), which matches $f(n, n - \alpha_n)$ identically and reproduces
  every numerical value of $f_S(n)$ reported in `\label{table}`.
- In `\label{table}` (line 185), $f_H(15) = 32564156625 / 32768 = 993779.193878\ldots$ is printed
  as `993779.193` (truncated at the third decimal place rather than rounded to `993779.194`), so
  its distance from the printed entry is bounded by $10^{-3}$
  (`hkzDefectFactor_fifteen_approx`).
-/

public section

namespace Papers.arxiv_2304_12135

/-! ## Product `f(n, k)` and Telescoping Ratio Identity -/

/-- The rising-step product `f(n, k) = ∏_{i=0}^{k-1} ((n - k + 1) / 4 + i / 16)` governing the
product of length-to-successive-minimum ratios when the `k` basis vectors exceeding their
successive minima occupy the final `k` positions of a rank-`n` strongly reduced basis. -/
noncomputable def strongDefectProd (n k : ℕ) : ℝ :=
  ∏ i ∈ Finset.range k, (((n : ℝ) - (k : ℝ) + 1) / 4 + (i : ℝ) / 16)

/-- Definitional equality unfolding `strongDefectProd`. -/
theorem strongDefectProd_def (n k : ℕ) :
    strongDefectProd n k =
      ∏ i ∈ Finset.range k, (((n : ℝ) - (k : ℝ) + 1) / 4 + (i : ℝ) / 16) :=
  (rfl)

@[simp, grind =]
theorem strongDefectProd_zero (n : ℕ) : strongDefectProd n 0 = 1 := by
  simp [strongDefectProd_def]

/-- When `k ≤ n`, every factor of `strongDefectProd n k` is strictly positive, so the
product is strictly positive. -/
theorem strongDefectProd_pos {n k : ℕ} (hk : k ≤ n) : 0 < strongDefectProd n k := by
  rw [strongDefectProd_def]
  refine Finset.prod_pos fun i _ ↦ ?_
  have hkn : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hk
  have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
  linarith

private lemma rising_four_shift_prod (a : ℝ) (k : ℕ) :
    (∏ i ∈ Finset.range (k + 1), (a + (i : ℝ))) *
        (a + (k : ℝ) + 1) * (a + (k : ℝ) + 2) * (a + (k : ℝ) + 3) =
      a * (a + 1) * (a + 2) * (a + 3) * ∏ i ∈ Finset.range k, (a + 4 + (i : ℝ)) := by
  induction k with
  | zero =>
    rw [Finset.prod_range_one, Finset.prod_range_zero]
    simp only [Nat.cast_zero]; ring
  | succ k ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ (fun i ↦ a + 4 + (i : ℝ))]
    push_cast
    calc
      ((∏ i ∈ Finset.range (k + 1), (a + (i : ℝ))) * (a + ((k : ℝ) + 1))) *
            (a + ((k : ℝ) + 1) + 1) * (a + ((k : ℝ) + 1) + 2) * (a + ((k : ℝ) + 1) + 3) =
          ((∏ i ∈ Finset.range (k + 1), (a + (i : ℝ))) *
            (a + (k : ℝ) + 1) * (a + (k : ℝ) + 2) * (a + (k : ℝ) + 3)) *
            (a + 4 + (k : ℝ)) := by ring
      _ = (a * (a + 1) * (a + 2) * (a + 3) * ∏ i ∈ Finset.range k, (a + 4 + (i : ℝ))) *
            (a + 4 + (k : ℝ)) := by rw [ih]
      _ = a * (a + 1) * (a + 2) * (a + 3) *
            ((∏ i ∈ Finset.range k, (a + 4 + (i : ℝ))) * (a + 4 + (k : ℝ))) := by ring

private lemma strongDefectProd_eq_pow_mul_rising (n k : ℕ) :
    strongDefectProd n k =
      ((1 : ℝ) / 16) ^ k * ∏ i ∈ Finset.range k, (4 * ((n : ℝ) - (k : ℝ)) + 4 + (i : ℝ)) := by
  rw [strongDefectProd_def]
  have h16 : ((1 : ℝ) / 16) ^ k = ∏ _i ∈ Finset.range k, ((1 : ℝ) / 16) := by
    rw [Finset.prod_const, Finset.card_range]
  rw [h16, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by ring

/-- Exact telescoping ratio identity expressing `f(n, k + 1) / f(n, k)` for `k < n` as a rational
function of `σ = n - k`. -/
theorem strongDefectProd_succ_div_eq {n k : ℕ} (hk : k < n) :
    strongDefectProd n (k + 1) / strongDefectProd n k =
      4 * ((n : ℝ) - k) * (4 * ((n : ℝ) - k) + 1) *
        (4 * ((n : ℝ) - k) + 2) * (4 * ((n : ℝ) - k) + 3) /
      (16 * ((n : ℝ) + 3 * ((n : ℝ) - k) + 1) *
        ((n : ℝ) + 3 * ((n : ℝ) - k) + 2) *
        ((n : ℝ) + 3 * ((n : ℝ) - k) + 3)) := by
  have hprod_ne : strongDefectProd n k ≠ 0 := (strongDefectProd_pos hk.le).ne'
  have hsub_pos : 0 < (n : ℝ) - (k : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hk)
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hden_pos :
      0 < 16 * ((n : ℝ) + 3 * ((n : ℝ) - k) + 1) *
        ((n : ℝ) + 3 * ((n : ℝ) - k) + 2) * ((n : ℝ) + 3 * ((n : ℝ) - k) + 3) := by positivity
  rw [div_eq_div_iff hprod_ne hden_pos.ne',
    strongDefectProd_eq_pow_mul_rising n (k + 1), strongDefectProd_eq_pow_mul_rising n k]
  set a : ℝ := 4 * ((n : ℝ) - (k : ℝ))
  have hsucc_prod :
      (∏ i ∈ Finset.range (k + 1), (4 * ((n : ℝ) - ((k + 1 : ℕ) : ℝ)) + 4 + (i : ℝ))) =
        ∏ i ∈ Finset.range (k + 1), (a + (i : ℝ)) :=
    Finset.prod_congr rfl fun i _ ↦ by push_cast; ring
  rw [hsucc_prod, show (n : ℝ) + 3 * ((n : ℝ) - k) + 1 = a + k + 1 by ring,
    show (n : ℝ) + 3 * ((n : ℝ) - k) + 2 = a + k + 2 by ring,
    show (n : ℝ) + 3 * ((n : ℝ) - k) + 3 = a + k + 3 by ring, pow_succ]
  calc
    ((1 : ℝ) / 16) ^ k * (1 / 16) * (∏ i ∈ Finset.range (k + 1), (a + (i : ℝ))) *
          (16 * (a + (k : ℝ) + 1) * (a + (k : ℝ) + 2) * (a + (k : ℝ) + 3)) =
        ((1 : ℝ) / 16) ^ k *
          ((∏ i ∈ Finset.range (k + 1), (a + (i : ℝ))) *
            (a + (k : ℝ) + 1) * (a + (k : ℝ) + 2) * (a + (k : ℝ) + 3)) := by ring
    _ = ((1 : ℝ) / 16) ^ k *
          (a * (a + 1) * (a + 2) * (a + 3) * ∏ i ∈ Finset.range k, (a + 4 + (i : ℝ))) := by
        rw [rising_four_shift_prod]
    _ = a * (a + 1) * (a + 2) * (a + 3) *
          (((1 : ℝ) / 16) ^ k * ∏ i ∈ Finset.range k, (a + 4 + (i : ℝ))) := by ring

/-! ## Quartic Polynomial `P_n(σ)` and Unique Positive Root `β_n` -/

/-- The quartic polynomial
`P_n(σ) = 4σ(4σ + 1)(4σ + 2)(4σ + 3) - 16(n + 3σ + 1)(n + 3σ + 2)(n + 3σ + 3)` whose sign for
`σ = n - k > 0` determines whether `f(n, k + 1) ≥ f(n, k)`. -/
def strongDefectQuartic (n : ℕ) (σ : ℝ) : ℝ :=
  4 * σ * (4 * σ + 1) * (4 * σ + 2) * (4 * σ + 3) -
    16 * ((n : ℝ) + 3 * σ + 1) * ((n : ℝ) + 3 * σ + 2) * ((n : ℝ) + 3 * σ + 3)

/-- Definitional equality unfolding `strongDefectQuartic`. -/
theorem strongDefectQuartic_def (n : ℕ) (σ : ℝ) :
    strongDefectQuartic n σ =
      4 * σ * (4 * σ + 1) * (4 * σ + 2) * (4 * σ + 3) -
        16 * ((n : ℝ) + 3 * σ + 1) * ((n : ℝ) + 3 * σ + 2) * ((n : ℝ) + 3 * σ + 3) :=
  (rfl)

private def quarticLhs (σ : ℝ) : ℝ := 4 * σ * (4 * σ + 1) * (4 * σ + 2) * (4 * σ + 3)

private def quarticRhs (n : ℕ) (σ : ℝ) : ℝ :=
  16 * ((n : ℝ) + 3 * σ + 1) * ((n : ℝ) + 3 * σ + 2) * ((n : ℝ) + 3 * σ + 3)

private lemma quarticRhs_pos (n : ℕ) {σ : ℝ} (hσ : 0 ≤ σ) : 0 < quarticRhs n σ := by
  unfold quarticRhs
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  positivity

private lemma cross_factor_lt (n : ℕ) {x y c : ℝ} (hc : 0 < c) (hxy : x < y) :
    (4 * x + c) * ((n : ℝ) + 3 * y + c) < (4 * y + c) * ((n : ℝ) + 3 * x + c) := by
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hdiff :
      (4 * y + c) * ((n : ℝ) + 3 * x + c) - (4 * x + c) * ((n : ℝ) + 3 * y + c) =
        (4 * (n : ℝ) + c) * (y - x) := by ring
  have hpos : 0 < (4 * (n : ℝ) + c) * (y - x) := mul_pos (by linarith) (sub_pos.mpr hxy)
  linarith

private lemma quartic_cross_strictMono (n : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    quarticLhs x * quarticRhs n y < quarticLhs y * quarticRhs n x := by
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hy : 0 < y := lt_of_le_of_lt hx hxy
  have hf1 := cross_factor_lt n (c := 1) (by norm_num) hxy
  have hf2 := cross_factor_lt n (c := 2) (by norm_num) hxy
  have hf3 := cross_factor_lt n (c := 3) (by norm_num) hxy
  have h12 := mul_lt_mul'' hf1 hf2 (by positivity) (by positivity)
  have h123 := mul_lt_mul'' h12 hf3 (by positivity) (by positivity)
  have hfull := mul_lt_mul'' (by linarith : 64 * x < 64 * y) h123 (by positivity) (by positivity)
  unfold quarticLhs quarticRhs
  linarith

private lemma strongDefectQuartic_pos_of_nonneg_of_lt {n : ℕ} {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x < y) (hpx : 0 ≤ strongDefectQuartic n x) :
    0 < strongDefectQuartic n y := by
  change 0 ≤ quarticLhs x - quarticRhs n x at hpx
  change 0 < quarticLhs y - quarticRhs n y
  have hcross := quartic_cross_strictMono n hx hxy
  have hrx : 0 < quarticRhs n x := quarticRhs_pos n hx
  have hry : 0 < quarticRhs n y := quarticRhs_pos n (hx.trans hxy.le)
  have h1 : quarticRhs n x * quarticRhs n y ≤ quarticLhs x * quarticRhs n y :=
    mul_le_mul_of_nonneg_right (sub_nonneg.mp hpx) hry.le
  exact sub_pos.mpr (lt_of_mul_lt_mul_left (by linarith) hrx.le)

private lemma strongDefectQuartic_zero_lt_zero (n : ℕ) : strongDefectQuartic n 0 < 0 := by
  rw [strongDefectQuartic_def]
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hpos :
      0 < 16 * ((n : ℝ) + 3 * 0 + 1) * ((n : ℝ) + 3 * 0 + 2) * ((n : ℝ) + 3 * 0 + 3) := by
    positivity
  linarith

private lemma strongDefectQuartic_add_four_pos (n : ℕ) :
    0 < strongDefectQuartic n ((n : ℝ) + 4) := by
  rw [strongDefectQuartic_def]
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hid :
      4 * ((n : ℝ) + 4) * (4 * ((n : ℝ) + 4) + 1) *
          (4 * ((n : ℝ) + 4) + 2) * (4 * ((n : ℝ) + 4) + 3) -
        16 * ((n : ℝ) + 3 * ((n : ℝ) + 4) + 1) *
          ((n : ℝ) + 3 * ((n : ℝ) + 4) + 2) * ((n : ℝ) + 3 * ((n : ℝ) + 4) + 3) =
      256 * (n : ℝ) ^ 4 + 3456 * (n : ℝ) ^ 3 + 18608 * (n : ℝ) ^ 2 +
        47832 * (n : ℝ) + 49344 := by ring
  rw [hid]; positivity

/-- For every rank `n : ℕ`, the quartic polynomial `strongDefectQuartic n` admits a unique
strictly positive real root. -/
theorem existsUnique_pos_root_strongDefectQuartic (n : ℕ) :
    ∃! β : ℝ, 0 < β ∧ strongDefectQuartic n β = 0 := by
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hcont : Continuous (strongDefectQuartic n) := by unfold strongDefectQuartic; fun_prop
  have h0 : strongDefectQuartic n 0 < 0 := strongDefectQuartic_zero_lt_zero n
  have htop : 0 < strongDefectQuartic n ((n : ℝ) + 4) := strongDefectQuartic_add_four_pos n
  obtain ⟨β, hβIcc, hβroot⟩ :=
    intermediate_value_Icc (by linarith : (0 : ℝ) ≤ (n : ℝ) + 4) hcont.continuousOn
      ⟨h0.le, htop.le⟩
  have hβpos : 0 < β := by
    rcases eq_or_lt_of_le hβIcc.1 with rfl | hpos
    · linarith
    · exact hpos
  refine ⟨β, ⟨hβpos, hβroot⟩, fun γ ⟨hγpos, hγroot⟩ ↦ ?_⟩
  rcases lt_trichotomy γ β with hlt | rfl | hgt
  · linarith [strongDefectQuartic_pos_of_nonneg_of_lt hγpos.le hlt hγroot.ge]
  · rfl
  · linarith [strongDefectQuartic_pos_of_nonneg_of_lt hβpos.le hgt hβroot.ge]

/-- The unique strictly positive real root `β_n` of `strongDefectQuartic n`. -/
noncomputable def strongDefectBeta (n : ℕ) : ℝ :=
  (existsUnique_pos_root_strongDefectQuartic n).choose

/-- The positive root `β_n` of `strongDefectQuartic n` is strictly positive. -/
theorem strongDefectBeta_pos (n : ℕ) : 0 < strongDefectBeta n :=
  (existsUnique_pos_root_strongDefectQuartic n).choose_spec.1.1

@[simp]
theorem strongDefectQuartic_strongDefectBeta (n : ℕ) :
    strongDefectQuartic n (strongDefectBeta n) = 0 :=
  (existsUnique_pos_root_strongDefectQuartic n).choose_spec.1.2

/-- Uniqueness characterization of `strongDefectBeta n` as the sole positive real root of
`strongDefectQuartic n`. -/
theorem strongDefectBeta_unique {n : ℕ} {β : ℝ} (hβ : 0 < β)
    (hroot : strongDefectQuartic n β = 0) :
    β = strongDefectBeta n :=
  (existsUnique_pos_root_strongDefectQuartic n).choose_spec.2 β ⟨hβ, hroot⟩

/-- For `σ ≥ 0`, `strongDefectQuartic n σ ≤ 0` if and only if `σ ≤ strongDefectBeta n`. -/
theorem strongDefectQuartic_nonpos_iff {n : ℕ} {σ : ℝ} (hσ : 0 ≤ σ) :
    strongDefectQuartic n σ ≤ 0 ↔ σ ≤ strongDefectBeta n := by
  refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
  · by_contra! hgt
    linarith [strongDefectQuartic_pos_of_nonneg_of_lt (strongDefectBeta_pos n).le hgt
      (strongDefectQuartic_strongDefectBeta n).ge]
  · rcases eq_or_lt_of_le hle with rfl | hlt
    · exact (strongDefectQuartic_strongDefectBeta n).le
    · by_contra! hpos
      linarith [strongDefectQuartic_pos_of_nonneg_of_lt hσ hlt hpos.le,
        strongDefectQuartic_strongDefectBeta n]

/-- For `σ ≥ 0`, `0 ≤ strongDefectQuartic n σ` if and only if `strongDefectBeta n ≤ σ`. -/
theorem strongDefectQuartic_nonneg_iff {n : ℕ} {σ : ℝ} (hσ : 0 ≤ σ) :
    0 ≤ strongDefectQuartic n σ ↔ strongDefectBeta n ≤ σ := by
  refine ⟨fun hge ↦ ?_, fun hge ↦ ?_⟩
  · by_contra! hlt
    linarith [strongDefectQuartic_pos_of_nonneg_of_lt hσ hlt hge,
      strongDefectQuartic_strongDefectBeta n]
  · rcases eq_or_lt_of_le hge with rfl | hlt
    · exact (strongDefectQuartic_strongDefectBeta n).ge
    · exact (strongDefectQuartic_pos_of_nonneg_of_lt (strongDefectBeta_pos n).le hlt
        (strongDefectQuartic_strongDefectBeta n).ge).le

private lemma strongDefectQuartic_self (n : ℕ) :
    strongDefectQuartic n (n : ℝ) =
      4 * ((n : ℝ) - 4) * (4 * (n : ℝ) + 1) * (4 * (n : ℝ) + 2) * (4 * (n : ℝ) + 3) := by
  rw [strongDefectQuartic_def]; ring

@[simp]
theorem strongDefectBeta_four : strongDefectBeta 4 = 4 :=
  (strongDefectBeta_unique (by norm_num) (by norm_num [strongDefectQuartic_def])).symm

/-- For every rank `n ≥ 5`, the unique positive root `β_n` satisfies `4 < β_n < n`. -/
theorem four_lt_strongDefectBeta_and_lt_nat {n : ℕ} (hn : 5 ≤ n) :
    4 < strongDefectBeta n ∧ strongDefectBeta n < (n : ℝ) := by
  have hn_real : (5 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  refine ⟨?_, ?_⟩
  · by_contra! hle
    have hq4 := (strongDefectQuartic_nonneg_iff (by norm_num : (0 : ℝ) ≤ 4)).mpr hle
    have h4_val : strongDefectQuartic n 4 =
        49344 - 9392 * (n : ℝ) - 672 * (n : ℝ) ^ 2 - 16 * (n : ℝ) ^ 3 := by
      rw [strongDefectQuartic_def]; ring
    have hn3 : 0 ≤ (n : ℝ) ^ 3 := by positivity
    nlinarith
  · by_contra! hge
    have hle_zero := (strongDefectQuartic_nonpos_iff (Nat.cast_nonneg n)).mpr hge
    rw [strongDefectQuartic_self] at hle_zero
    have hsub : 0 < (n : ℝ) - 4 := by linarith
    have hpos : 0 < 4 * ((n : ℝ) - 4) * (4 * (n : ℝ) + 1) *
        (4 * (n : ℝ) + 2) * (4 * (n : ℝ) + 3) := by positivity
    linarith

/-- For `n ≤ 4`, the floor of `β_n` is at least `n`. -/
theorem nat_le_floor_strongDefectBeta_of_le_four {n : ℕ} (hn : n ≤ 4) :
    (n : ℤ) ≤ ⌊strongDefectBeta n⌋ := by
  rw [Int.le_floor, Int.cast_natCast]
  refine (strongDefectQuartic_nonpos_iff (Nat.cast_nonneg n)).mp ?_
  rw [strongDefectQuartic_self]
  have hn_real : (n : ℝ) ≤ 4 := Nat.cast_le.mpr hn
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hpos : 0 < (4 * (n : ℝ) + 1) * (4 * (n : ℝ) + 2) * (4 * (n : ℝ) + 3) := by positivity
  nlinarith

/-! ## Orthogonality Defect Bound Factor `f_S(n)` and Unimodal Maximization -/

/-- The candidate product `∏_{j = α + 1}^n ((α + 1) / 4 + (j - α - 1) / 16)` parameterized by an
integer threshold `α` corresponding to `n - k`. -/
noncomputable def strongDefectAlphaProd (n : ℕ) (α : ℤ) : ℝ :=
  ∏ j ∈ Finset.Icc (α + 1) (n : ℤ),
    (((α : ℝ) + 1) / 4 + ((j : ℝ) - (α : ℝ) - 1) / 16)

/-- Definitional equality unfolding `strongDefectAlphaProd`. -/
theorem strongDefectAlphaProd_def (n : ℕ) (α : ℤ) :
    strongDefectAlphaProd n α =
      ∏ j ∈ Finset.Icc (α + 1) (n : ℤ),
        (((α : ℝ) + 1) / 4 + ((j : ℝ) - (α : ℝ) - 1) / 16) :=
  (rfl)

/-- The normalized orthogonality defect bound factor `f_S(n)` for strongly reduced bases of rank
`n`, defined as the maximum of `strongDefectAlphaProd n α` over
`α ∈ {⌊β_n⌋, ⌈β_n⌉}`. -/
noncomputable def strongDefectFactor (n : ℕ) : ℝ :=
  max (strongDefectAlphaProd n ⌊strongDefectBeta n⌋)
      (strongDefectAlphaProd n ⌈strongDefectBeta n⌉)

/-- Definitional equality unfolding `strongDefectFactor`. -/
theorem strongDefectFactor_def (n : ℕ) :
    strongDefectFactor n =
      max (strongDefectAlphaProd n ⌊strongDefectBeta n⌋)
          (strongDefectAlphaProd n ⌈strongDefectBeta n⌉) :=
  (rfl)

/-- Reindexing `j = n - k + 1 + i` identifies `strongDefectAlphaProd n (n - k)` with
`strongDefectProd n k` for all `n k : ℕ`. -/
theorem strongDefectAlphaProd_sub_eq_strongDefectProd (n k : ℕ) :
    strongDefectAlphaProd n ((n : ℤ) - (k : ℤ)) = strongDefectProd n k := by
  rw [strongDefectAlphaProd_def, strongDefectProd_def]
  symm
  refine Finset.prod_bij (fun (i : ℕ) _ ↦ (n : ℤ) - (k : ℤ) + 1 + (i : ℤ)) ?_ ?_ ?_ ?_
  · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
  · intro i₁ _ i₂ _ h; omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    exact ⟨(j - ((n : ℤ) - (k : ℤ) + 1)).toNat, by rw [Finset.mem_range]; omega, by omega⟩
  · intro i _; push_cast; ring

/-- For every `n : ℕ` and `α : ℤ`, `strongDefectAlphaProd n α` agrees with
`strongDefectProd n ((n - α).toNat)`. -/
theorem strongDefectAlphaProd_eq_strongDefectProd (n : ℕ) (α : ℤ) :
    strongDefectAlphaProd n α = strongDefectProd n ((n : ℤ) - α).toNat := by
  by_cases hα : α ≤ (n : ℤ)
  · have hα_eq : α = (n : ℤ) - (((n : ℤ) - α).toNat : ℤ) := by omega
    conv_lhs => rw [hα_eq]
    exact strongDefectAlphaProd_sub_eq_strongDefectProd n ((n : ℤ) - α).toNat
  · rw [Int.toNat_of_nonpos (by omega), strongDefectProd_zero, strongDefectAlphaProd_def,
      Finset.Icc_eq_empty (by omega), Finset.prod_empty]

@[simp]
theorem strongDefectFactor_eq_one_of_le_four {n : ℕ} (hn : n ≤ 4) :
    strongDefectFactor n = 1 := by
  have hfl : (n : ℤ) ≤ ⌊strongDefectBeta n⌋ := nat_le_floor_strongDefectBeta_of_le_four hn
  have hce : (n : ℤ) ≤ ⌈strongDefectBeta n⌉ := hfl.trans (Int.floor_le_ceil _)
  rw [strongDefectFactor_def, strongDefectAlphaProd_eq_strongDefectProd,
    strongDefectAlphaProd_eq_strongDefectProd, Int.toNat_of_nonpos (by omega),
    Int.toNat_of_nonpos (by omega), strongDefectProd_zero, max_self]

private lemma strongDefectProd_le_succ_of_lt_beta {n j : ℕ} (hj : j < n)
    (hβ : strongDefectBeta n ≤ (n : ℝ) - (j : ℝ)) :
    strongDefectProd n j ≤ strongDefectProd n (j + 1) := by
  have hsub_pos : 0 < (n : ℝ) - (j : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hj)
  have hq := (strongDefectQuartic_nonneg_iff hsub_pos.le).mpr hβ
  rw [strongDefectQuartic_def] at hq
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hD : 0 < 16 * ((n : ℝ) + 3 * ((n : ℝ) - j) + 1) *
      ((n : ℝ) + 3 * ((n : ℝ) - j) + 2) * ((n : ℝ) + 3 * ((n : ℝ) - j) + 3) := by positivity
  refine (one_le_div (strongDefectProd_pos hj.le)).mp ?_
  rw [strongDefectProd_succ_div_eq hj, one_le_div hD]; linarith

private lemma strongDefectProd_succ_le_of_le_beta {n j : ℕ} (hj : j < n)
    (hβ : (n : ℝ) - (j : ℝ) ≤ strongDefectBeta n) :
    strongDefectProd n (j + 1) ≤ strongDefectProd n j := by
  have hsub_pos : 0 < (n : ℝ) - (j : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hj)
  have hq := (strongDefectQuartic_nonpos_iff hsub_pos.le).mpr hβ
  rw [strongDefectQuartic_def] at hq
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hD : 0 < 16 * ((n : ℝ) + 3 * ((n : ℝ) - j) + 1) *
      ((n : ℝ) + 3 * ((n : ℝ) - j) + 2) * ((n : ℝ) + 3 * ((n : ℝ) - j) + 3) := by positivity
  refine (div_le_one (strongDefectProd_pos hj.le)).mp ?_
  rw [strongDefectProd_succ_div_eq hj, div_le_one hD]; linarith

private lemma floor_beta_bounds_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    4 ≤ ⌊strongDefectBeta n⌋ ∧ ⌊strongDefectBeta n⌋ ≤ (n : ℤ) := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · simp
  · obtain ⟨h4, hlt⟩ := four_lt_strongDefectBeta_and_lt_nat hgt
    exact ⟨Int.le_floor.mpr (by norm_num; linarith), (Int.floor_lt.mpr (by exact_mod_cast hlt)).le⟩

private lemma strongDefectProd_le_alphaProd_floor_of_four_le {n k : ℕ}
    (hn : 4 ≤ n) (hk : k ≤ n) :
    strongDefectProd n k ≤ strongDefectAlphaProd n ⌊strongDefectBeta n⌋ := by
  obtain ⟨hfl4, hfln⟩ := floor_beta_bounds_of_four_le hn
  rw [strongDefectAlphaProd_eq_strongDefectProd]
  set m : ℕ := ((n : ℤ) - ⌊strongDefectBeta n⌋).toNat
  have hm_int : (m : ℤ) = (n : ℤ) - ⌊strongDefectBeta n⌋ := Int.toNat_of_nonneg (by omega)
  rcases le_or_gt k m with hkm | hmk
  · obtain ⟨d, hm_eq⟩ := Nat.exists_eq_add_of_le hkm
    have hchain : ∀ t : ℕ, k + t ≤ m → strongDefectProd n k ≤ strongDefectProd n (k + t) := by
      intro t; induction t with
      | zero => intro _; simp
      | succ t ih =>
        intro hkt
        refine (ih (by omega)).trans (strongDefectProd_le_succ_of_lt_beta (by omega) ?_)
        have hlt1 : ⌊strongDefectBeta n⌋ + 1 ≤ (n : ℤ) - ((k + t : ℕ) : ℤ) := by omega
        have hcast : ((⌊strongDefectBeta n⌋ + 1 : ℤ) : ℝ) ≤ (n : ℝ) - ((k + t : ℕ) : ℝ) := by
          exact_mod_cast hlt1
        push_cast at hcast ⊢; linarith [Int.lt_floor_add_one (strongDefectBeta n)]
    simpa [← hm_eq] using hchain d (by omega)
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk.le
    clear hmk; induction d with
    | zero => simp
    | succ d ih =>
      have hstep : strongDefectProd n (m + d + 1) ≤ strongDefectProd n (m + d) := by
        apply strongDefectProd_succ_le_of_le_beta (by omega)
        have hle1 : (n : ℤ) - ((m + d : ℕ) : ℤ) ≤ ⌊strongDefectBeta n⌋ := by omega
        have hcast : (n : ℝ) - ((m + d : ℕ) : ℝ) ≤ (⌊strongDefectBeta n⌋ : ℝ) := by
          exact_mod_cast hle1
        linarith [Int.floor_le (strongDefectBeta n)]
      exact hstep.trans (ih (by omega))

/-- For `n ≥ 4` and any `k ≤ n`, `f(n, k)` is bounded above by `f_S(n)`. -/
theorem strongDefectProd_le_strongDefectFactor_of_four_le {n k : ℕ}
    (hn : 4 ≤ n) (hk : k ≤ n) :
    strongDefectProd n k ≤ strongDefectFactor n :=
  (strongDefectProd_le_alphaProd_floor_of_four_le hn hk).trans (le_max_left _ _)

/-- For every rank `n : ℕ`, the strong orthogonality defect factor satisfies `1 ≤ f_S(n)`. -/
theorem one_le_strongDefectFactor (n : ℕ) : 1 ≤ strongDefectFactor n := by
  rcases le_or_gt 4 n with hn | hn
  · simpa using strongDefectProd_le_strongDefectFactor_of_four_le hn (Nat.zero_le n)
  · rw [strongDefectFactor_eq_one_of_le_four (by omega)]

/-- For every rank `n : ℕ`, `f_S(n)` is achieved at the floor candidate `α_n = ⌊β_n⌋`. -/
theorem strongDefectFactor_eq_alphaProd_floor (n : ℕ) :
    strongDefectFactor n = strongDefectAlphaProd n ⌊strongDefectBeta n⌋ := by
  rcases le_or_gt n 4 with hn | hn
  · have hfl : (n : ℤ) ≤ ⌊strongDefectBeta n⌋ := nat_le_floor_strongDefectBeta_of_le_four hn
    rw [strongDefectFactor_eq_one_of_le_four hn, strongDefectAlphaProd_eq_strongDefectProd,
      Int.toNat_of_nonpos (by omega), strongDefectProd_zero]
  · rw [strongDefectFactor_def, max_eq_left_iff,
      strongDefectAlphaProd_eq_strongDefectProd n ⌈strongDefectBeta n⌉]
    obtain ⟨h4, _⟩ := four_lt_strongDefectBeta_and_lt_nat hn
    have hce : (4 : ℤ) ≤ ⌈strongDefectBeta n⌉ := Int.le_ceil_iff.mpr (by norm_num; linarith)
    exact strongDefectProd_le_alphaProd_floor_of_four_le (by omega) (by omega)

/-- Whenever `k + 4 ≤ n` or `k = 0`, the product `f(n, k)` is bounded above by `f_S(n)`. -/
theorem strongDefectProd_le_strongDefectFactor {n k : ℕ} (hk : k + 4 ≤ n ∨ k = 0) :
    strongDefectProd n k ≤ strongDefectFactor n := by
  rcases hk with h | rfl
  · exact strongDefectProd_le_strongDefectFactor_of_four_le (by omega) (by omega)
  · simpa using one_le_strongDefectFactor n

private lemma orderEmb_fin_bounds {k n : ℕ} (f : Fin k ↪o Fin n) (r : Fin k) :
    (r : ℕ) ≤ (f r : ℕ) ∧ (f r : ℕ) + k ≤ n + (r : ℕ) := by
  have hstep : ∀ a d : ℕ, (ha : a < k) → (had : a + d < k) →
      (f ⟨a, ha⟩ : ℕ) + d ≤ (f ⟨a + d, had⟩ : ℕ) := by
    intro a d
    induction d with
    | zero => intro _ _; simp
    | succ d ih =>
      intro ha had
      have had' : a + d < k := by omega
      have hlt : f ⟨a + d, had'⟩ < f ⟨a + (d + 1), had⟩ := f.strictMono (by simp)
      have hval : (f ⟨a + d, had'⟩ : ℕ) + 1 ≤ (f ⟨a + (d + 1), had⟩ : ℕ) := hlt
      have := ih ha had'
      omega
  have h0 : 0 < k := Nat.zero_lt_of_lt r.isLt
  have hid := hstep 0 (r : ℕ) h0 (by simp)
  have hreq : (⟨0 + (r : ℕ), by simp⟩ : Fin k) = r := by ext; simp
  rw [hreq] at hid
  have hlast : (r : ℕ) + (k - 1 - (r : ℕ)) < k := by omega
  have htop := hstep (r : ℕ) (k - 1 - (r : ℕ)) r.isLt hlast
  rw [Fin.eta r] at htop
  have hfin : (f ⟨(r : ℕ) + (k - 1 - (r : ℕ)), hlast⟩ : ℕ) < n := (f _).isLt
  exact ⟨by omega, by omega⟩

/-- Subset maximization bound: for any subset `T ⊆ Fin n` whose indices all satisfy `4 ≤ i`,
the product of `((i + 1 - |{j ∈ T : j < i}|) / 4 + |{j ∈ T : j < i}| / 16)` over `i ∈ T` is at
most `strongDefectFactor n`. -/
theorem prod_subset_le_strongDefectFactor {n : ℕ} (T : Finset (Fin n))
    (hT : ∀ i ∈ T, 4 ≤ (i : ℕ)) :
    (∏ i ∈ T,
      ((((i : ℕ) : ℝ) + 1 - ((T.filter (· < i)).card : ℝ)) / 4 +
        ((T.filter (· < i)).card : ℝ) / 16)) ≤
      strongDefectFactor n := by
  set k := T.card
  set e : Fin k ↪o Fin n := T.orderEmbOfFin rfl
  have hmap : Finset.univ.map e.toEmbedding = T := Finset.map_orderEmbOfFin_univ T rfl
  have hcard_lt : ∀ r : Fin k, (T.filter (· < e r)).card = (r : ℕ) := by
    intro r
    rw [← hmap, Finset.filter_map, Finset.card_map]
    have hfilter : Finset.univ.filter ((· < e r) ∘ e.toEmbedding) = Finset.Iio r := by
      ext s; simp [Function.comp]
    rw [hfilter, Fin.card_Iio]
  have hprod_eq :
      (∏ i ∈ T,
        ((((i : ℕ) : ℝ) + 1 - ((T.filter (· < i)).card : ℝ)) / 4 +
          ((T.filter (· < i)).card : ℝ) / 16)) =
      ∏ r : Fin k, ((((e r : ℕ) : ℝ) + 1 - ((r : ℕ) : ℝ)) / 4 + ((r : ℕ) : ℝ) / 16) := by
    conv_lhs => rw [← hmap, Finset.prod_map]
    exact Finset.prod_congr rfl fun r _ ↦ by
      simp only [RelEmbedding.coe_toEmbedding, hmap, hcard_lt]
  have hle_prod :
      (∏ r : Fin k, ((((e r : ℕ) : ℝ) + 1 - ((r : ℕ) : ℝ)) / 4 + ((r : ℕ) : ℝ) / 16)) ≤
      strongDefectProd n k := by
    rw [strongDefectProd_def, ← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_le_prod₀ (fun r _ ↦ ?_) (fun r _ ↦ ?_)
    · have hr_cast : ((r : ℕ) : ℝ) ≤ ((e r : ℕ) : ℝ) :=
        Nat.cast_le.mpr (orderEmb_fin_bounds e r).1
      have hr_nonneg : (0 : ℝ) ≤ ((r : ℕ) : ℝ) := Nat.cast_nonneg r
      linarith
    · have hcast : ((e r : ℕ) : ℝ) + (k : ℝ) ≤ (n : ℝ) + ((r : ℕ) : ℝ) := by
        exact_mod_cast (orderEmb_fin_bounds e r).2
      linarith
  have hk_cond : k + 4 ≤ n ∨ k = 0 := by
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · exact Or.inr hk0
    · left
      let r0 : Fin k := ⟨0, hkpos⟩
      have h4 : 4 ≤ (e r0 : ℕ) := hT (e r0) (Finset.orderEmbOfFin_mem T rfl r0)
      have hbound0 : (e r0 : ℕ) + k ≤ n + 0 := (orderEmb_fin_bounds e r0).2
      omega
  exact (hprod_eq.le.trans hle_prod).trans (strongDefectProd_le_strongDefectFactor hk_cond)

/-! ## HKZ Orthogonality Defect Factor `f_H(n)`, Strict Comparison, and Table 1 -/

/-- The normalized Korkine–Zolotarev (HKZ) orthogonality defect upper-bound factor
`f_H(n) = ∏_{i = 1}^n ((i + 3) / 4)`. -/
noncomputable def hkzDefectFactor (n : ℕ) : ℝ :=
  ∏ i ∈ Finset.Icc 1 n, (((i : ℝ) + 3) / 4)

/-- Definitional equality unfolding `hkzDefectFactor`. -/
theorem hkzDefectFactor_def (n : ℕ) :
    hkzDefectFactor n = ∏ i ∈ Finset.Icc 1 n, (((i : ℝ) + 3) / 4) :=
  (rfl)

@[simp, grind =]
theorem hkzDefectFactor_zero : hkzDefectFactor 0 = 1 := by
  simp [hkzDefectFactor_def]

/-- Step recurrence `f_H(n + 1) = f_H(n) * ((n + 4) / 4)` for the HKZ orthogonality defect
factor. -/
theorem hkzDefectFactor_succ (n : ℕ) :
    hkzDefectFactor (n + 1) = hkzDefectFactor n * (((n : ℝ) + 4) / 4) := by
  rw [hkzDefectFactor_def, hkzDefectFactor_def]
  have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.prod_insert (by simp)]; push_cast; ring

private lemma hkzDefectFactor_eq_prod_range (n : ℕ) :
    hkzDefectFactor n = ∏ r ∈ Finset.range n, (((r : ℝ) + 4) / 4) := by
  induction n with
  | zero => simp
  | succ n ih => rw [hkzDefectFactor_succ, ih, Finset.prod_range_succ]

/-- For every rank `n : ℕ`, the HKZ orthogonality defect factor satisfies `1 ≤ f_H(n)`. -/
theorem one_le_hkzDefectFactor (n : ℕ) : 1 ≤ hkzDefectFactor n := by
  rw [hkzDefectFactor_eq_prod_range]
  refine Finset.one_le_prod₀ fun r _ ↦ ?_
  have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  linarith

private lemma one_lt_prod_range_hkz {m : ℕ} (hm : 2 ≤ m) :
    1 < ∏ r ∈ Finset.range m, (((r : ℝ) + 4) / 4) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Finset.prod_range_add]
  have hhead : (5 : ℝ) / 4 = ∏ r ∈ Finset.range 2, (((r : ℝ) + 4) / 4) := by
    simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num
  have htail : 1 ≤ ∏ x ∈ Finset.range d, ((((2 + x : ℕ) : ℝ) + 4) / 4) :=
    Finset.one_le_prod₀ fun x _ ↦ by
      have hx : (0 : ℝ) ≤ ((2 + x : ℕ) : ℝ) := Nat.cast_nonneg _; linarith
  rw [← hhead]; linarith

private lemma strongDefectProd_lt_hkzDefectFactor_of_sub_ge_two {n k : ℕ}
    (hk : k ≤ n) (hsub : 2 ≤ n - k) :
    strongDefectProd n k < hkzDefectFactor n := by
  have hn_split : n = (n - k) + k := (Nat.sub_add_cancel hk).symm
  conv_rhs => rw [hkzDefectFactor_eq_prod_range, hn_split, Finset.prod_range_add]
  have hfirst : 1 < ∏ r ∈ Finset.range (n - k), (((r : ℝ) + 4) / 4) := one_lt_prod_range_hkz hsub
  have hsecond :
      strongDefectProd n k ≤ ∏ i ∈ Finset.range k, (((((n - k + i : ℕ) : ℝ)) + 4) / 4) := by
    rw [strongDefectProd_def]
    refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) (fun i _ ↦ ?_)
    · have hkn : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hk
      have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
      linarith
    · have hcast : ((n - k + i : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) + (i : ℝ) := by
        rw [Nat.cast_add, Nat.cast_sub hk]
      have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
      linarith
  have hpos : 0 < strongDefectProd n k := strongDefectProd_pos hk
  nlinarith [lt_of_lt_of_le hpos hsecond]

/-- For every rank `n ≥ 2`, the strongly reduced orthogonality defect factor `f_S(n)` is strictly
smaller than the HKZ orthogonality defect factor `f_H(n)`. -/
theorem strongDefectFactor_lt_hkzDefectFactor {n : ℕ} (hn : 2 ≤ n) :
    strongDefectFactor n < hkzDefectFactor n := by
  rcases le_or_gt n 4 with hn4 | hn5
  · rw [strongDefectFactor_eq_one_of_le_four hn4, hkzDefectFactor_eq_prod_range]
    exact one_lt_prod_range_hkz hn
  · rw [strongDefectFactor_eq_alphaProd_floor, strongDefectAlphaProd_eq_strongDefectProd]
    obtain ⟨hfl4, hfln⟩ := floor_beta_bounds_of_four_le (by omega : 4 ≤ n)
    exact strongDefectProd_lt_hkzDefectFactor_of_sub_ge_two (by omega) (by omega)

/-- For every rank `n : ℕ`, the strongly reduced orthogonality defect factor is at most the HKZ
orthogonality defect factor. -/
theorem strongDefectFactor_le_hkzDefectFactor (n : ℕ) :
    strongDefectFactor n ≤ hkzDefectFactor n := by
  rcases le_or_gt 2 n with hn | hn
  · exact (strongDefectFactor_lt_hkzDefectFactor hn).le
  · rw [strongDefectFactor_eq_one_of_le_four (by omega)]
    exact one_le_hkzDefectFactor n

/-! ### Exact Rational Values and Decimal Bounds for Table 1 (`n ∈ {4..10, 15, 20, 30}`) -/

private lemma strongDefectFactor_eq_range_of_quartic {n m : ℕ} (hm : m ≤ n)
    (h : strongDefectQuartic n (m : ℝ) ≤ 0 ∧ 0 < strongDefectQuartic n ((m : ℝ) + 1)) :
    strongDefectFactor n =
      ∏ i ∈ Finset.range (n - m), (((n : ℝ) - ((n - m : ℕ) : ℝ) + 1) / 4 + (i : ℝ) / 16) := by
  have hfl : ⌊strongDefectBeta n⌋ = (m : ℤ) := by
    rw [Int.floor_eq_iff, Int.cast_natCast]
    refine ⟨(strongDefectQuartic_nonpos_iff (Nat.cast_nonneg m)).mp h.1, ?_⟩
    by_contra! hge
    have hnonneg : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
    linarith [(strongDefectQuartic_nonpos_iff hnonneg).mpr hge, h.2]
  have htoNat : ((n : ℤ) - (m : ℤ)).toNat = n - m := by omega
  rw [strongDefectFactor_eq_alphaProd_floor, hfl, strongDefectAlphaProd_eq_strongDefectProd,
    htoNat, strongDefectProd_def]

/-- Exact value `f_S(4) = 1`. -/
theorem strongDefectFactor_four : strongDefectFactor 4 = 1 :=
  strongDefectFactor_eq_one_of_le_four le_rfl

/-- Exact value `f_S(5) = 5 / 4 = 1.25`. -/
theorem strongDefectFactor_five : strongDefectFactor 5 = 5 / 4 := by
  rw [strongDefectFactor_eq_range_of_quartic (m := 4) (by omega)
    (by norm_num [strongDefectQuartic_def])]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num

/-- Exact value `f_S(6) = 105 / 64`. -/
theorem strongDefectFactor_six : strongDefectFactor 6 = 105 / 64 := by
  rw [strongDefectFactor_eq_range_of_quartic (m := 4) (by omega)
    (by norm_num [strongDefectQuartic_def])]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num

/-- Exact value `f_S(7) = 75 / 32`. -/
theorem strongDefectFactor_seven : strongDefectFactor 7 = 75 / 32 := by
  rw [strongDefectFactor_eq_range_of_quartic (m := 5) (by omega)
    (by norm_num [strongDefectQuartic_def])]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num

/-- Exact value `f_S(8) = 975 / 256`. -/
theorem strongDefectFactor_eight : strongDefectFactor 8 = 975 / 256 := by
  rw [strongDefectFactor_eq_range_of_quartic (m := 5) (by omega)
    (by norm_num [strongDefectQuartic_def])]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num

/-- Exact value `f_S(9) = 26325 / 4096`. -/
theorem strongDefectFactor_nine : strongDefectFactor 9 = 26325 / 4096 := by
  rw [strongDefectFactor_eq_range_of_quartic (m := 5) (by omega)
    (by norm_num [strongDefectQuartic_def])]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num

/-- Exact value `f_S(10) = 94395 / 8192`. -/
theorem strongDefectFactor_ten : strongDefectFactor 10 = 94395 / 8192 := by
  rw [strongDefectFactor_eq_range_of_quartic (m := 6) (by omega)
    (by norm_num [strongDefectQuartic_def])]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num

/-- Exact value `f_S(15) = 4844995155 / 8388608`. -/
theorem strongDefectFactor_fifteen : strongDefectFactor 15 = 4844995155 / 8388608 := by
  rw [strongDefectFactor_eq_range_of_quartic (m := 7) (by omega)
    (by norm_num [strongDefectQuartic_def])]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num

/-- Exact value `f_S(20) = 24441899033076525 / 274877906944`. -/
theorem strongDefectFactor_twenty : strongDefectFactor 20 = 24441899033076525 / 274877906944 := by
  rw [strongDefectFactor_eq_range_of_quartic (m := 8) (by omega)
    (by norm_num [strongDefectQuartic_def])]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num

/-- Exact value `f_S(30) = 501818576542612001231934375 / 18014398509481984`. -/
theorem strongDefectFactor_thirty :
    strongDefectFactor 30 = 501818576542612001231934375 / 18014398509481984 := by
  rw [strongDefectFactor_eq_range_of_quartic (m := 11) (by omega)
    (by norm_num [strongDefectQuartic_def])]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num

/-- Exact value `f_H(4) = 105 / 32`. -/
theorem hkzDefectFactor_four : hkzDefectFactor 4 = 105 / 32 := by
  rw [hkzDefectFactor_eq_prod_range]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num

/-- Exact value `f_H(5) = 105 / 16`. -/
theorem hkzDefectFactor_five : hkzDefectFactor 5 = 105 / 16 := by
  rw [hkzDefectFactor_succ 4, hkzDefectFactor_four]; norm_num

/-- Exact value `f_H(6) = 945 / 64`. -/
theorem hkzDefectFactor_six : hkzDefectFactor 6 = 945 / 64 := by
  rw [hkzDefectFactor_succ 5, hkzDefectFactor_five]; norm_num

/-- Exact value `f_H(7) = 4725 / 128`. -/
theorem hkzDefectFactor_seven : hkzDefectFactor 7 = 4725 / 128 := by
  rw [hkzDefectFactor_succ 6, hkzDefectFactor_six]; norm_num

/-- Exact value `f_H(8) = 51975 / 512`. -/
theorem hkzDefectFactor_eight : hkzDefectFactor 8 = 51975 / 512 := by
  rw [hkzDefectFactor_succ 7, hkzDefectFactor_seven]; norm_num

/-- Exact value `f_H(9) = 155925 / 512`. -/
theorem hkzDefectFactor_nine : hkzDefectFactor 9 = 155925 / 512 := by
  rw [hkzDefectFactor_succ 8, hkzDefectFactor_eight]; norm_num

/-- Exact value `f_H(10) = 2027025 / 2048`. -/
theorem hkzDefectFactor_ten : hkzDefectFactor 10 = 2027025 / 2048 := by
  rw [hkzDefectFactor_succ 9, hkzDefectFactor_nine]; norm_num

private lemma hkzDefectFactor_add (a b : ℕ) :
    hkzDefectFactor (a + b) =
      hkzDefectFactor a * ∏ r ∈ Finset.range b, ((((a + r : ℕ) : ℝ) + 4) / 4) := by
  rw [hkzDefectFactor_eq_prod_range, Finset.prod_range_add, ← hkzDefectFactor_eq_prod_range]

/-- Exact value `f_H(15) = 32564156625 / 32768`. -/
theorem hkzDefectFactor_fifteen : hkzDefectFactor 15 = 32564156625 / 32768 := by
  rw [hkzDefectFactor_add 10 5, hkzDefectFactor_ten]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num

/-- Exact value `f_H(20) = 16436269594119375 / 4194304`. -/
theorem hkzDefectFactor_twenty : hkzDefectFactor 20 = 16436269594119375 / 4194304 := by
  rw [hkzDefectFactor_add 15 5, hkzDefectFactor_fifteen]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num

/-- Exact value `f_H(30) = 1347828286825972065254765625 / 1073741824`. -/
theorem hkzDefectFactor_thirty :
    hkzDefectFactor 30 = 1347828286825972065254765625 / 1073741824 := by
  rw [hkzDefectFactor_add 20 10, hkzDefectFactor_twenty]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num

/-- Tight decimal error bound `|f_S(6) - 1.641| < 1 / 2000`. -/
theorem strongDefectFactor_six_approx : |strongDefectFactor 6 - 1.641| < 1 / 2000 := by
  rw [strongDefectFactor_six]; norm_num

/-- Tight decimal error bound `|f_S(7) - 2.344| < 1 / 2000`. -/
theorem strongDefectFactor_seven_approx : |strongDefectFactor 7 - 2.344| < 1 / 2000 := by
  rw [strongDefectFactor_seven]; norm_num

/-- Tight decimal error bound `|f_S(8) - 3.809| < 1 / 2000`. -/
theorem strongDefectFactor_eight_approx : |strongDefectFactor 8 - 3.809| < 1 / 2000 := by
  rw [strongDefectFactor_eight]; norm_num

/-- Tight decimal error bound `|f_S(9) - 6.427| < 1 / 2000`. -/
theorem strongDefectFactor_nine_approx : |strongDefectFactor 9 - 6.427| < 1 / 2000 := by
  rw [strongDefectFactor_nine]; norm_num

/-- Tight decimal error bound `|f_S(10) - 11.523| < 1 / 2000`. -/
theorem strongDefectFactor_ten_approx : |strongDefectFactor 10 - 11.523| < 1 / 2000 := by
  rw [strongDefectFactor_ten]; norm_num

/-- Tight decimal error bound `|f_S(15) - 577.568| < 1 / 2000`. -/
theorem strongDefectFactor_fifteen_approx : |strongDefectFactor 15 - 577.568| < 1 / 2000 := by
  rw [strongDefectFactor_fifteen]; norm_num

/-- Tight decimal error bound `|f_S(20) - 88919.111| < 1 / 2000`. -/
theorem strongDefectFactor_twenty_approx : |strongDefectFactor 20 - 88919.111| < 1 / 2000 := by
  rw [strongDefectFactor_twenty]; norm_num

/-- Tight scientific-notation error bound `|f_S(30) - 2.786 * 10 ^ 10| < 5 * 10 ^ 6`. -/
theorem strongDefectFactor_thirty_approx :
    |strongDefectFactor 30 - 2.786 * 10 ^ 10| < 5 * 10 ^ 6 := by
  rw [strongDefectFactor_thirty]; norm_num

/-- Tight decimal error bound `|f_H(4) - 3.281| < 1 / 2000`. -/
theorem hkzDefectFactor_four_approx : |hkzDefectFactor 4 - 3.281| < 1 / 2000 := by
  rw [hkzDefectFactor_four]; norm_num

/-- Tight decimal error bound `|f_H(5) - 6.563| ≤ 1 / 2000` (exact midpoint rounding). -/
theorem hkzDefectFactor_five_approx : |hkzDefectFactor 5 - 6.563| ≤ 1 / 2000 := by
  rw [hkzDefectFactor_five]; norm_num

/-- Tight decimal error bound `|f_H(6) - 14.766| < 1 / 2000`. -/
theorem hkzDefectFactor_six_approx : |hkzDefectFactor 6 - 14.766| < 1 / 2000 := by
  rw [hkzDefectFactor_six]; norm_num

/-- Tight decimal error bound `|f_H(7) - 36.914| < 1 / 2000`. -/
theorem hkzDefectFactor_seven_approx : |hkzDefectFactor 7 - 36.914| < 1 / 2000 := by
  rw [hkzDefectFactor_seven]; norm_num

/-- Tight decimal error bound `|f_H(8) - 101.514| < 1 / 2000`. -/
theorem hkzDefectFactor_eight_approx : |hkzDefectFactor 8 - 101.514| < 1 / 2000 := by
  rw [hkzDefectFactor_eight]; norm_num

/-- Tight decimal error bound `|f_H(9) - 304.541| < 1 / 2000`. -/
theorem hkzDefectFactor_nine_approx : |hkzDefectFactor 9 - 304.541| < 1 / 2000 := by
  rw [hkzDefectFactor_nine]; norm_num

/-- Tight decimal error bound `|f_H(10) - 989.758| < 1 / 2000`. -/
theorem hkzDefectFactor_ten_approx : |hkzDefectFactor 10 - 989.758| < 1 / 2000 := by
  rw [hkzDefectFactor_ten]; norm_num

/-- Tight decimal error bound `|f_H(15) - 993779.193| < 1 / 1000` (truncated decimal). -/
theorem hkzDefectFactor_fifteen_approx : |hkzDefectFactor 15 - 993779.193| < 1 / 1000 := by
  rw [hkzDefectFactor_fifteen]; norm_num

/-- Tight scientific-notation error bound `|f_H(20) - 3.919 * 10 ^ 9| < 5 * 10 ^ 5`. -/
theorem hkzDefectFactor_twenty_approx :
    |hkzDefectFactor 20 - 3.919 * 10 ^ 9| < 5 * 10 ^ 5 := by
  rw [hkzDefectFactor_twenty]; norm_num

/-- Tight scientific-notation error bound `|f_H(30) - 1.255 * 10 ^ 18| < 5 * 10 ^ 14`. -/
theorem hkzDefectFactor_thirty_approx :
    |hkzDefectFactor 30 - 1.255 * 10 ^ 18| < 5 * 10 ^ 14 := by
  rw [hkzDefectFactor_thirty]; norm_num

end Papers.arxiv_2304_12135
