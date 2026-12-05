module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Mushkarov, Nikolai Nikolov, "Areas
   associated to a quadrilateral", arXiv:2305.13070 (v1), https://arxiv.org/abs/2305.13070, DOI:
   https://doi.org/10.53656/math2023-5-1-are. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_13070.QuadrilateralArea

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-Segment Areas, Three-Term Determinants `Δ_i`, and Hyperplanes in `ℝ^n`

Foundational algebraic definitions and lemmas for Section 3 (`main.tex`, lines 308–411) of
Oleg Mushkarov and Nikolai Nikolov, *Areas associated to a quadrilateral* (`arXiv:2305.13070v1`):

* The `n = 2` open-angle characterization `areaAttainableFin_two`, showing that
  `AreaAttainableFin 2 p p' = OpenAngle (vecV3Fin p p') (vecV4Fin p p')` (`main.tex`,
  lines 322–326).
* The three-term determinants `deltaAt` and `deltaAtFin` (`Δ_i` for `2 ≤ i ≤ n - 1` in 1-indexed
  notation, corresponding to `1 ≤ i` and `i + 1 < n` in 0-indexed notation).
* The ratio recurrence `q_{i+1} - q'_{i+1} = ((1 + q'_{i+1}) q_{i+1} / (1 + q_i)) (q_i - q'_i)`
  when `Δ_i = 0`, deducing strict monotonicity of `p_{i+1} / p'_{i+1}` when `q_1 ≠ q'_1` and
  proportionality of `p` and `p'` when `q_1 = q'_1` (`main.tex`, lines 367–375).
* Sequence prefix cross-weights `seqPrefixWeight`, `3 × 3` row determinants `det3`, Cramer's
  rule coefficients `cramerCPrev`, `cramerCCurr`, `cramerCNext`, and the defining hyperplane
  equations `(5)` (`hyperplane5At`), `(6)` (`hyperplane6At`), and `(9)` (`hyperplane9At`).
-/

@[expose] public section

namespace Papers.arxiv_2305_13070

open scoped BigOperators

/-! ### Case `n = 2`: Open angle between `v₃` and `v₄` -/

theorem vecV3Fin_two_zero (p p' : Fin 2 → ℝ) :
    vecV3Fin p p' 0 = p 0 * p' 0 := by
  simp [vecV3Fin_apply, prefixWeight_def, Finset.sum_filter]; ring

theorem vecV3Fin_two_one (p p' : Fin 2 → ℝ) :
    vecV3Fin p p' 1 = p 1 * p' 1 + p 1 * p' 0 + p' 1 * p 0 := by
  simp [vecV3Fin_apply, prefixWeight_def, Finset.sum_filter, Fin.sum_univ_two]; ring

theorem vecV3Fin_two_eq (p p' : Fin 2 → ℝ) :
    vecV3Fin p p' = mkE2 (p 0 * p' 0) (p 1 * p' 1 + p 1 * p' 0 + p' 1 * p 0) := by
  ext i; fin_cases i
  · exact vecV3Fin_two_zero p p'
  · exact vecV3Fin_two_one p p'

theorem vecV4Fin_two_zero (p p' : Fin 2 → ℝ) :
    vecV4Fin p p' 0 = p 0 * p' 0 + p 0 * p' 1 + p' 0 * p 1 := by
  simp [vecV4Fin_apply, suffixWeight_def, Fin.sum_univ_two]; ring

theorem vecV4Fin_two_one (p p' : Fin 2 → ℝ) :
    vecV4Fin p p' 1 = p 1 * p' 1 := by
  simp [vecV4Fin_apply, suffixWeight_def, Finset.sum_filter, Fin.sum_univ_two]; ring

theorem vecV4Fin_two_eq (p p' : Fin 2 → ℝ) :
    vecV4Fin p p' = mkE2 (p 0 * p' 0 + p 0 * p' 1 + p' 0 * p 1) (p 1 * p' 1) := by
  ext i; fin_cases i
  · exact vecV4Fin_two_zero p p'
  · exact vecV4Fin_two_one p p'

/-- In any dimension `n ≥ 1`, `OpenAngle v₃ v₄ ⊆ AreaAttainableFin n p p'`. -/
theorem openAngle_vecV3Fin_vecV4Fin_subset {n : ℕ} [NeZero n] {p p' : Fin n → ℝ}
    (hp : ∀ i, 0 < p i) (hp' : ∀ i, 0 < p' i) :
    OpenAngle (vecV3Fin p p') (vecV4Fin p p') ⊆ AreaAttainableFin n p p' := by
  rw [areaAttainableFin_eq_union hp hp']
  have hP : 0 < ∑ j : Fin n, p j := Finset.sum_pos (fun j _ ↦ hp j) ⟨0, Finset.mem_univ 0⟩
  have hP' : 0 < ∑ j : Fin n, p' j := Finset.sum_pos (fun j _ ↦ hp' j) ⟨0, Finset.mem_univ 0⟩
  exact openAngle_subset_union_trihedral hP' hP (vecV3Fin_add_vecV4Fin p p')

/-- If `v₁` and `v₂` lie in `OpenAngle v₃ v₄`, then `AreaAttainableFin n p p' ⊆ OpenAngle v₃ v₄`. -/
theorem areaAttainableFin_subset_openAngle_of_endpoints {n : ℕ} [NeZero n] {p p' : Fin n → ℝ}
    (hp : ∀ i, 0 < p i) (hp' : ∀ i, 0 < p' i)
    (hv1 : vecV1Fin p ∈ OpenAngle (vecV3Fin p p') (vecV4Fin p p'))
    (hv2 : vecV2Fin p' ∈ OpenAngle (vecV3Fin p p') (vecV4Fin p p')) :
    AreaAttainableFin n p p' ⊆ OpenAngle (vecV3Fin p p') (vecV4Fin p p') := by
  rw [areaAttainableFin_eq_union hp hp']
  rcases hv1 with ⟨α₁, β₁, hα₁, hβ₁, hv₁⟩
  rcases hv2 with ⟨α₂, β₂, hα₂, hβ₂, hv₂⟩
  rintro x ((⟨a, b, ha, hb, rfl⟩ | ⟨a, b, c, ha, hb, hc, rfl⟩) | ⟨a, b, c, ha, hb, hc, rfl⟩)
  · exact ⟨a * α₁ + b * α₂, a * β₁ + b * β₂, by positivity, by positivity,
      by rw [hv₁, hv₂]; module⟩
  · exact ⟨a * α₁ + b * α₂ + c, a * β₁ + b * β₂, by positivity, by positivity,
      by rw [hv₁, hv₂]; module⟩
  · exact ⟨a * α₁ + b * α₂, a * β₁ + b * β₂ + c, by positivity, by positivity,
      by rw [hv₁, hv₂]; module⟩

theorem vecV1Fin_two_mem_openAngle {p p' : Fin 2 → ℝ}
    (hp0 : 0 < p 0) (hp1 : 0 < p 1) (hp'0 : 0 < p' 0) (hp'1 : 0 < p' 1) :
    vecV1Fin p ∈ OpenAngle (vecV3Fin p p') (vecV4Fin p p') := by
  set D := (p 0 + p 1) * (p' 0 + p' 1) * (p 0 * p' 1 + p 1 * p' 0)
  have hD : 0 < D := by positivity
  refine ⟨p 1 * p' 0 * (p 0 + p 1) / D, p 0 * p' 1 * (p 0 + p 1) / D,
    div_pos (by positivity) hD, div_pos (by positivity) hD, ?_⟩
  ext i; fin_cases i
  · change p 0 = _ * vecV3Fin p p' 0 + _ * vecV4Fin p p' 0
    rw [vecV3Fin_two_zero, vecV4Fin_two_zero]; field_simp [ne_of_gt hD]; dsimp [D]; ring
  · change p 1 = _ * vecV3Fin p p' 1 + _ * vecV4Fin p p' 1
    rw [vecV3Fin_two_one, vecV4Fin_two_one]; field_simp [ne_of_gt hD]; dsimp [D]; ring

theorem vecV2Fin_two_mem_openAngle {p p' : Fin 2 → ℝ}
    (hp0 : 0 < p 0) (hp1 : 0 < p 1) (hp'0 : 0 < p' 0) (hp'1 : 0 < p' 1) :
    vecV2Fin p' ∈ OpenAngle (vecV3Fin p p') (vecV4Fin p p') := by
  set D := (p 0 + p 1) * (p' 0 + p' 1) * (p 0 * p' 1 + p 1 * p' 0)
  have hD : 0 < D := by positivity
  refine ⟨p' 1 * p 0 * (p' 0 + p' 1) / D, p' 0 * p 1 * (p' 0 + p' 1) / D,
    div_pos (by positivity) hD, div_pos (by positivity) hD, ?_⟩
  ext i; fin_cases i
  · change p' 0 = _ * vecV3Fin p p' 0 + _ * vecV4Fin p p' 0
    rw [vecV3Fin_two_zero, vecV4Fin_two_zero]; field_simp [ne_of_gt hD]; dsimp [D]; ring
  · change p' 1 = _ * vecV3Fin p p' 1 + _ * vecV4Fin p p' 1
    rw [vecV3Fin_two_one, vecV4Fin_two_one]; field_simp [ne_of_gt hD]; dsimp [D]; ring

/-- For `n = 2` segments, `AreaAttainableFin 2 p p'` is the open angle between `vecV3Fin p p'`
and `vecV4Fin p p'`. -/
theorem areaAttainableFin_two {p p' : Fin 2 → ℝ}
    (hp0 : 0 < p 0) (hp1 : 0 < p 1) (hp'0 : 0 < p' 0) (hp'1 : 0 < p' 1) :
    AreaAttainableFin 2 p p' = OpenAngle (vecV3Fin p p') (vecV4Fin p p') := by
  have hp : ∀ i : Fin 2, 0 < p i := fun i ↦ by fin_cases i <;> assumption
  have hp' : ∀ i : Fin 2, 0 < p' i := fun i ↦ by fin_cases i <;> assumption
  exact Set.Subset.antisymm
    (areaAttainableFin_subset_openAngle_of_endpoints hp hp'
      (vecV1Fin_two_mem_openAngle hp0 hp1 hp'0 hp'1)
      (vecV2Fin_two_mem_openAngle hp0 hp1 hp'0 hp'1))
    (openAngle_vecV3Fin_vecV4Fin_subset hp hp')

/-! ### Three-term determinant `Δ_i` and ratio recurrence -/

/-- Three-term determinant `Δ_i` on infinite sequences `p, p' : ℕ → ℝ` (for `1 ≤ i`, corresponding
to `2 ≤ i ≤ n - 1` in 1-indexed notation). -/
def deltaAt (p p' : ℕ → ℝ) (i : ℕ) : ℝ :=
  (p (i - 1) + p i + p (i + 1)) * p' (i - 1) * p' (i + 1) * p i -
    (p' (i - 1) + p' i + p' (i + 1)) * p (i - 1) * p (i + 1) * p' i

theorem deltaAt_def (p p' : ℕ → ℝ) (i : ℕ) :
    deltaAt p p' i =
      (p (i - 1) + p i + p (i + 1)) * p' (i - 1) * p' (i + 1) * p i -
        (p' (i - 1) + p' i + p' (i + 1)) * p (i - 1) * p (i + 1) * p' i := rfl

theorem deltaAt_swap (p p' : ℕ → ℝ) (i : ℕ) : deltaAt p' p i = -deltaAt p p' i := by
  dsimp [deltaAt]; ring

/-- Zero-extension of a finite tuple `p : Fin n → ℝ` to `ℕ → ℝ`. -/
def extendFin {n : ℕ} (p : Fin n → ℝ) (i : ℕ) : ℝ :=
  if h : i < n then p ⟨i, h⟩ else 0

@[simp]
theorem extendFin_lt {n : ℕ} (p : Fin n → ℝ) {i : ℕ} (hi : i < n) :
    extendFin p i = p ⟨i, hi⟩ := by
  simp [extendFin, hi]

@[simp]
theorem extendFin_ge {n : ℕ} (p : Fin n → ℝ) {i : ℕ} (hi : n ≤ i) :
    extendFin p i = 0 := by
  simp [extendFin, Nat.not_lt.mpr hi]

@[simp]
theorem extendFin_add {n : ℕ} (p q : Fin n → ℝ) (j : ℕ) :
    extendFin (p + q) j = extendFin p j + extendFin q j := by
  by_cases hj : j < n <;> simp [extendFin_lt, extendFin_ge, hj, Nat.not_lt.mp]

@[simp]
theorem extendFin_smul {n : ℕ} (c : ℝ) (p : Fin n → ℝ) (j : ℕ) :
    extendFin (c • p) j = c * extendFin p j := by
  by_cases hj : j < n <;> simp [extendFin_lt, extendFin_ge, hj, Nat.not_lt.mp]

@[simp]
theorem extendFin_zero {n : ℕ} (j : ℕ) :
    extendFin (0 : Fin n → ℝ) j = 0 := by
  by_cases hj : j < n <;> simp [extendFin_lt, extendFin_ge, hj, Nat.not_lt.mp]

theorem extendFin_ofLp_add {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) (j : ℕ) :
    extendFin (⇑(x + y)) j = extendFin (⇑x) j + extendFin (⇑y) j := by
  simp only [WithLp.ofLp_add, extendFin_add]

theorem extendFin_ofLp_smul {n : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) (j : ℕ) :
    extendFin (⇑(c • x)) j = c * extendFin (⇑x) j := by
  simp only [WithLp.ofLp_smul, extendFin_smul]

theorem extendFin_ofLp_zero {n : ℕ} (j : ℕ) :
    extendFin (⇑(0 : EuclideanSpace ℝ (Fin n))) j = 0 := by
  simp only [WithLp.ofLp_zero, extendFin_zero]

/-- Three-term determinant `Δ_i` on finite tuples `p, p' : Fin n → ℝ` (for `1 ≤ i` and
`i + 1 < n`). -/
def deltaAtFin {n : ℕ} (p p' : Fin n → ℝ) (i : ℕ) : ℝ :=
  if h : 1 ≤ i ∧ i + 1 < n then
    (p ⟨i - 1, by omega⟩ + p ⟨i, by omega⟩ + p ⟨i + 1, by omega⟩) *
      p' ⟨i - 1, by omega⟩ * p' ⟨i + 1, by omega⟩ * p ⟨i, by omega⟩ -
    (p' ⟨i - 1, by omega⟩ + p' ⟨i, by omega⟩ + p' ⟨i + 1, by omega⟩) *
      p ⟨i - 1, by omega⟩ * p ⟨i + 1, by omega⟩ * p' ⟨i, by omega⟩
  else 0

theorem deltaAtFin_def {n : ℕ} (p p' : Fin n → ℝ) (i : ℕ) :
    deltaAtFin p p' i =
      if h : 1 ≤ i ∧ i + 1 < n then
        (p ⟨i - 1, by omega⟩ + p ⟨i, by omega⟩ + p ⟨i + 1, by omega⟩) *
          p' ⟨i - 1, by omega⟩ * p' ⟨i + 1, by omega⟩ * p ⟨i, by omega⟩ -
        (p' ⟨i - 1, by omega⟩ + p' ⟨i, by omega⟩ + p' ⟨i + 1, by omega⟩) *
          p ⟨i - 1, by omega⟩ * p ⟨i + 1, by omega⟩ * p' ⟨i, by omega⟩
      else 0 := rfl

theorem deltaAtFin_eq_deltaAt_extendFin {n : ℕ} (p p' : Fin n → ℝ) {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i + 1 < n) :
    deltaAtFin p p' i = deltaAt (extendFin p) (extendFin p') i := by
  simp only [deltaAtFin, hi1, hi2, and_self, ↓reduceDIte, deltaAt,
    extendFin_lt p (by omega : i - 1 < n), extendFin_lt p (by omega : i < n),
    extendFin_lt p (by omega : i + 1 < n), extendFin_lt p' (by omega : i - 1 < n),
    extendFin_lt p' (by omega : i < n), extendFin_lt p' (by omega : i + 1 < n)]

/-- Proportionality relation `p_i p'_j = p_j p'_i` for finite tuples `p, p' : Fin n → ℝ`. -/
def IsProportionalFin {n : ℕ} (p p' : Fin n → ℝ) : Prop :=
  ∀ i j : Fin n, p i * p' j = p j * p' i

theorem isProportionalFin_def {n : ℕ} (p p' : Fin n → ℝ) :
    IsProportionalFin p p' ↔ ∀ i j : Fin n, p i * p' j = p j * p' i := Iff.rfl

/-- Consecutive ratio `q_i = p_i / p_{i-1}` (for `1 ≤ i`). -/
noncomputable def ratioStep (p : ℕ → ℝ) (i : ℕ) : ℝ :=
  p i / p (i - 1)

theorem ratioStep_def (p : ℕ → ℝ) (i : ℕ) :
    ratioStep p i = p i / p (i - 1) := rfl

/-- Ratio recurrence (`main.tex`, line 370): when `Δ_i = 0` (`1 ≤ i`),
`q_{i+1} - q'_{i+1} = ((1 + q'_{i+1}) q_{i+1} / (1 + q_i)) * (q_i - q'_i)`. -/
theorem ratioStep_sub_eq_of_deltaAt_eq_zero {p p' : ℕ → ℝ} {i : ℕ}
    (hp0 : p (i - 1) ≠ 0) (hp1 : p i ≠ 0) (hp'0 : p' (i - 1) ≠ 0) (hp'1 : p' i ≠ 0)
    (hq : 1 + ratioStep p i ≠ 0) (hdelta : deltaAt p p' i = 0) :
    ratioStep p (i + 1) - ratioStep p' (i + 1) =
      ((1 + ratioStep p' (i + 1)) * ratioStep p (i + 1) / (1 + ratioStep p i)) *
        (ratioStep p i - ratioStep p' i) := by
  have him : i + 1 - 1 = i := Nat.add_sub_cancel i 1
  have hsum_ne : p (i - 1) + p i ≠ 0 := by
    intro h0; apply hq; simp only [ratioStep]; field_simp [hp0]; linear_combination h0
  simp only [ratioStep, him]; dsimp [deltaAt] at hdelta
  field_simp [hp0, hp1, hp'0, hp'1, hsum_ne]; linear_combination -hdelta

theorem deltaAt_eq_zero_ratio_dichotomy {p p' : ℕ → ℝ} {m : ℕ}
    (hp : ∀ i, i ≤ m → 0 < p i) (hp' : ∀ i, i ≤ m → 0 < p' i)
    (hdelta : ∀ i, 1 ≤ i → i + 1 ≤ m → deltaAt p p' i = 0) :
    (ratioStep p 1 = ratioStep p' 1 → ∀ i, i ≤ m → p i * p' 0 = p 0 * p' i) ∧
    (ratioStep p' 1 < ratioStep p 1 → ∀ i j, i < j → j ≤ m → p i / p' i < p j / p' j) ∧
    (ratioStep p 1 < ratioStep p' 1 → ∀ i j, i < j → j ≤ m → p j / p' j < p i / p' i) := by
  have hstep : ∀ i, 1 ≤ i → i + 1 ≤ m →
      (ratioStep p (i + 1) = ratioStep p' (i + 1) ↔ ratioStep p i = ratioStep p' i) ∧
      (ratioStep p' (i + 1) < ratioStep p (i + 1) ↔ ratioStep p' i < ratioStep p i) := by
    intro i hi1 hi2
    have hpm := hp (i - 1) (by omega); have hpi := hp i (by omega); have hpp := hp (i + 1) hi2
    have hp'm := hp' (i - 1) (by omega); have hp'i := hp' i (by omega); have hp'p := hp' (i + 1) hi2
    have him : i + 1 - 1 = i := Nat.add_sub_cancel i 1
    have hq1 : 0 < ratioStep p i := div_pos hpi hpm
    have hq2 : 0 < ratioStep p (i + 1) := by rw [ratioStep, him]; exact div_pos hpp hpi
    have hq'2 : 0 < ratioStep p' (i + 1) := by rw [ratioStep, him]; exact div_pos hp'p hp'i
    have hden : 0 < 1 + ratioStep p i := by linarith
    have hfac : 0 < (1 + ratioStep p' (i + 1)) * ratioStep p (i + 1) / (1 + ratioStep p i) := by
      positivity
    have hrec := ratioStep_sub_eq_of_deltaAt_eq_zero (ne_of_gt hpm) (ne_of_gt hpi)
      (ne_of_gt hp'm) (ne_of_gt hp'i) (ne_of_gt hden) (hdelta i hi1 hi2)
    refine ⟨⟨fun h ↦ ?_, fun h ↦ ?_⟩, ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
    · have h0 : ((1 + ratioStep p' (i + 1)) * ratioStep p (i + 1) / (1 + ratioStep p i)) *
          (ratioStep p i - ratioStep p' i) = 0 := by linarith
      rcases mul_eq_zero.mp h0 with h1 | h2 <;> linarith
    · rw [sub_eq_zero.mpr h, mul_zero] at hrec; linarith
    · by_contra hge; push Not at hge
      have := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hfac) (sub_nonpos.mpr hge); linarith
    · have := mul_neg_of_pos_of_neg hfac (sub_neg.mpr h); linarith
  have h1 : ratioStep p 1 = ratioStep p' 1 → ∀ i, i ≤ m → p i * p' 0 = p 0 * p' i := by
    intro heq1 i
    induction i using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      cases n with
      | zero => ring
      | succ k =>
        rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
        · simp only [ratioStep, Nat.sub_self] at heq1
          field_simp [ne_of_gt (hp 0 (by omega)), ne_of_gt (hp' 0 (by omega))] at heq1; exact heq1
        · have hp0_ne := ne_of_gt (hp 0 (by omega)); have hp'0_ne := ne_of_gt (hp' 0 (by omega))
          have hq_k : ratioStep p k = ratioStep p' k := by
            simp only [ratioStep]
            have ih1 := ih k (by omega) (by omega); have ih2 := ih (k - 1) (by omega) (by omega)
            field_simp [ne_of_gt (hp (k - 1) (by omega)), ne_of_gt (hp' (k - 1) (by omega))]
            have hmul : (p k * p' (k - 1)) * (p 0 * p' 0) = (p (k - 1) * p' k) * (p 0 * p' 0) := by
              calc (p k * p' (k - 1)) * (p 0 * p' 0) = (p k * p' 0) * (p 0 * p' (k - 1)) := by ring
                _ = (p 0 * p' k) * (p (k - 1) * p' 0) := by rw [ih1, ← ih2]
                _ = (p (k - 1) * p' k) * (p 0 * p' 0) := by ring
            exact mul_right_cancel₀ (mul_ne_zero hp0_ne hp'0_ne) hmul
          have hq_succ := ((hstep k hk hn).1).mpr hq_k
          have him : k + 1 - 1 = k := Nat.add_sub_cancel k 1
          simp only [ratioStep, him] at hq_succ
          have hpk_ne := ne_of_gt (hp k (by omega)); have hp'k_ne := ne_of_gt (hp' k (by omega))
          field_simp [hpk_ne, hp'k_ne] at hq_succ
          have ihk := ih k (by omega) (by omega)
          have hmul : (p (k + 1) * p' 0) * (p k * p' k) = (p 0 * p' (k + 1)) * (p k * p' k) := by
            calc (p (k + 1) * p' 0) * (p k * p' k) = (p (k + 1) * p' k) * (p k * p' 0) := by ring
              _ = (p k * p' (k + 1)) * (p 0 * p' k) := by rw [hq_succ, ihk]
              _ = (p 0 * p' (k + 1)) * (p k * p' k) := by ring
          exact mul_right_cancel₀ (mul_ne_zero hpk_ne hp'k_ne) hmul
  have h2_gen : ∀ (a a' : ℕ → ℝ), (∀ i, i ≤ m → 0 < a i) → (∀ i, i ≤ m → 0 < a' i) →
      (∀ i, 1 ≤ i → i + 1 ≤ m → deltaAt a a' i = 0) →
      ratioStep a' 1 < ratioStep a 1 → ∀ i j, i < j → j ≤ m → a i / a' i < a j / a' j := by
    intro a a' ha ha' hda hlt1
    have hq_all : ∀ k, 1 ≤ k → k ≤ m → ratioStep a' k < ratioStep a k := by
      intro k hk1 hkm
      induction k with
      | zero => omega
      | succ r ih =>
        rcases eq_or_lt_of_le (Nat.zero_le r) with rfl | hr
        · exact hlt1
        · have ham := ha (r - 1) (by omega); have hai := ha r (by omega); have hap := ha (r + 1) hkm
          have ha'm := ha' (r - 1) (by omega); have ha'i := ha' r (by omega)
          have ha'p := ha' (r + 1) hkm
          have him : r + 1 - 1 = r := Nat.add_sub_cancel r 1
          have hq1 : 0 < ratioStep a r := div_pos hai ham
          have hq2 : 0 < ratioStep a (r + 1) := by rw [ratioStep, him]; exact div_pos hap hai
          have hq'2 : 0 < ratioStep a' (r + 1) := by rw [ratioStep, him]; exact div_pos ha'p ha'i
          have hden : 0 < 1 + ratioStep a r := by linarith
          have hfac : 0 < (1 + ratioStep a' (r + 1)) * ratioStep a (r + 1) /
              (1 + ratioStep a r) := by positivity
          have hrec := ratioStep_sub_eq_of_deltaAt_eq_zero (ne_of_gt ham) (ne_of_gt hai)
            (ne_of_gt ha'm) (ne_of_gt ha'i) (ne_of_gt hden) (hda r hr hkm)
          have := mul_pos hfac (sub_pos.mpr (ih hr (by omega))); linarith
    have hsucc : ∀ r, r + 1 ≤ m → a r / a' r < a (r + 1) / a' (r + 1) := by
      intro r hr
      have hqr := hq_all (r + 1) (by omega) hr
      have him : r + 1 - 1 = r := Nat.add_sub_cancel r 1
      simp only [ratioStep, him] at hqr
      rw [div_lt_div_iff₀ (ha' r (by omega)) (ha r (by omega))] at hqr
      rw [div_lt_div_iff₀ (ha' r (by omega)) (ha' (r + 1) hr)]; linarith
    intro i j hij hjm
    induction j with
    | zero => omega
    | succ r ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hlt | rfl
      · exact lt_trans (ih hlt (by omega)) (hsucc _ hjm)
      · exact hsucc _ hjm
  refine ⟨h1, h2_gen p p' hp hp' hdelta, fun hlt1 i j hij hjm ↦ ?_⟩
  have hswap := h2_gen p' p hp' hp
    (fun r hr1 hr2 ↦ by rw [deltaAt_swap, hdelta r hr1 hr2, neg_zero]) hlt1 i j hij hjm
  rw [div_lt_div_iff₀ (hp i (by omega)) (hp j hjm)] at hswap
  rw [div_lt_div_iff₀ (hp' j hjm) (hp' i (by omega))]; linarith

/-- Dichotomy for finite tuples when `Δ_i = 0` for all `1 ≤ i ≤ n - 2`: either `p` and `p'` are
proportional, or `i ↦ p_i / p'_i` is strictly monotone (hence all pairwise ratios differ). -/
theorem deltaAtFin_eq_zero_dichotomy {n : ℕ} (hn : 2 ≤ n) {p p' : Fin n → ℝ}
    (hp : ∀ i, 0 < p i) (hp' : ∀ i, 0 < p' i)
    (hdelta : ∀ i, 1 ≤ i → i + 1 < n → deltaAtFin p p' i = 0) :
    IsProportionalFin p p' ∨
      (StrictMono (fun i : Fin n ↦ p i / p' i) ∨ StrictAnti (fun i : Fin n ↦ p i / p' i)) := by
  have h1 : 0 < n := by omega
  have hsub := deltaAt_eq_zero_ratio_dichotomy (p := extendFin p) (p' := extendFin p')
    (m := n - 1)
    (fun i hi ↦ by simp only [extendFin_lt p (by omega : i < n)]; exact hp _)
    (fun i hi ↦ by simp only [extendFin_lt p' (by omega : i < n)]; exact hp' _)
    (fun i hi1 hi2 ↦ by
      rw [← deltaAtFin_eq_deltaAt_extendFin p p' hi1 (by omega)]; exact hdelta i hi1 (by omega))
  rcases lt_trichotomy (ratioStep (extendFin p') 1) (ratioStep (extendFin p) 1) with
    hlt | heq | hgt
  · right; left; intro i j hij
    have h := hsub.2.1 hlt i.1 j.1 hij (by omega)
    simpa only [extendFin_lt p i.2, extendFin_lt p' i.2, extendFin_lt p j.2, extendFin_lt p' j.2]
      using h
  · left; intro i j
    have hi := hsub.1 heq.symm i.1 (by omega); have hj := hsub.1 heq.symm j.1 (by omega)
    simp only [extendFin_lt p i.2, extendFin_lt p' i.2, extendFin_lt p j.2, extendFin_lt p' j.2,
      extendFin_lt p h1, extendFin_lt p' h1] at hi hj
    have hmul : (p i * p' j) * (p ⟨0, h1⟩ * p' ⟨0, h1⟩) =
        (p j * p' i) * (p ⟨0, h1⟩ * p' ⟨0, h1⟩) := by
      calc (p i * p' j) * (p ⟨0, h1⟩ * p' ⟨0, h1⟩) =
            (p i * p' ⟨0, h1⟩) * (p ⟨0, h1⟩ * p' j) := by ring
        _ = (p ⟨0, h1⟩ * p' i) * (p j * p' ⟨0, h1⟩) := by rw [hi, ← hj]
        _ = (p j * p' i) * (p ⟨0, h1⟩ * p' ⟨0, h1⟩) := by ring
    exact mul_right_cancel₀ (mul_ne_zero (ne_of_gt (hp ⟨0, h1⟩)) (ne_of_gt (hp' ⟨0, h1⟩))) hmul
  · right; right; intro i j hij
    have h := hsub.2.2 hgt i.1 j.1 hij (by omega)
    simpa only [extendFin_lt p i.2, extendFin_lt p' i.2, extendFin_lt p j.2, extendFin_lt p' j.2]
      using h

/-! ### Prefix weights, `3 × 3` determinants, and hyperplanes `(5)`, `(6)`, `(9)` -/

/-- Sequence prefix cross-weight `s_i = -p_i p'_i + p_i ∑_{j ≤ i} p'_j + p'_i ∑_{j ≤ i} p_j`. -/
def seqPrefixWeight (p p' : ℕ → ℝ) (i : ℕ) : ℝ :=
  -p i * p' i + p i * (∑ j ∈ Finset.range (i + 1), p' j) +
    p' i * (∑ j ∈ Finset.range (i + 1), p j)

theorem seqPrefixWeight_def (p p' : ℕ → ℝ) (i : ℕ) :
    seqPrefixWeight p p' i =
      -p i * p' i + p i * (∑ j ∈ Finset.range (i + 1), p' j) +
        p' i * (∑ j ∈ Finset.range (i + 1), p j) := rfl

theorem seqPrefixWeight_extendFin {n : ℕ} (p p' : Fin n → ℝ) (i : Fin n) :
    seqPrefixWeight (extendFin p) (extendFin p') i.1 = prefixWeight p p' i := by
  have hsum (f : Fin n → ℝ) :
      ∑ j ∈ Finset.range (i.1 + 1), extendFin f j =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ≤ i), f j := by
    symm
    refine Finset.sum_bij (fun (j : Fin n) _ ↦ (j : ℕ)) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val] at hj
      exact Finset.mem_range.mpr (by omega)
    · intro j₁ _ j₂ _ h; exact Fin.ext h
    · intro m hm
      have hm' := Finset.mem_range.mp hm
      refine ⟨⟨m, by omega⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val]; omega
    · intro j _; rw [extendFin_lt f j.2]
  simp only [seqPrefixWeight, prefixWeight_def, extendFin_lt p i.2, extendFin_lt p' i.2,
    hsum p, hsum p']

theorem extendFin_vecV3Fin {n : ℕ} (p p' : Fin n → ℝ) :
    extendFin (⇑(vecV3Fin p p')) = seqPrefixWeight (extendFin p) (extendFin p') := by
  ext j
  by_cases hj : j < n
  · rw [extendFin_lt _ hj, vecV3Fin_apply, ← seqPrefixWeight_extendFin]
  · rw [extendFin_ge _ (Nat.not_lt.mp hj)]
    simp [seqPrefixWeight, extendFin_ge p (Nat.not_lt.mp hj),
      extendFin_ge p' (Nat.not_lt.mp hj)]

/-- Explicit `3 × 3` determinant on row entries `(a₁, a₂, a₃)`, `(b₁, b₂, b₃)`, `(c₁, c₂, c₃)`. -/
def det3 (a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ : ℝ) : ℝ :=
  a₁ * (b₂ * c₃ - b₃ * c₂) - a₂ * (b₁ * c₃ - b₃ * c₁) + a₃ * (b₁ * c₂ - b₂ * c₁)

theorem det3_def (a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ : ℝ) :
    det3 a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ =
      a₁ * (b₂ * c₃ - b₃ * c₂) - a₂ * (b₁ * c₃ - b₃ * c₁) + a₃ * (b₁ * c₂ - b₂ * c₁) := rfl

theorem det3_seqPrefixWeight_eq_neg_deltaAt (p p' : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    det3 (p (k - 1)) (p k) (p (k + 1)) (p' (k - 1)) (p' k) (p' (k + 1))
      (seqPrefixWeight p p' (k - 1)) (seqPrefixWeight p p' k) (seqPrefixWeight p p' (k + 1)) =
      -deltaAt p p' k := by
  have hk0 : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have hs0 : seqPrefixWeight p p' (k - 1) =
      -p (k - 1) * p' (k - 1) + p (k - 1) * (∑ j ∈ Finset.range k, p' j) +
      p' (k - 1) * (∑ j ∈ Finset.range k, p j) := by simp only [seqPrefixWeight, hk0]
  have hs1 : seqPrefixWeight p p' k =
      p k * p' k + p k * (∑ j ∈ Finset.range k, p' j) +
      p' k * (∑ j ∈ Finset.range k, p j) := by
    simp only [seqPrefixWeight, Finset.sum_range_succ]; ring
  have hs2 : seqPrefixWeight p p' (k + 1) =
      p (k + 1) * p' (k + 1) + p (k + 1) * p' k + p' (k + 1) * p k +
      p (k + 1) * (∑ j ∈ Finset.range k, p' j) +
      p' (k + 1) * (∑ j ∈ Finset.range k, p j) := by
    simp only [seqPrefixWeight, Finset.sum_range_succ]; ring
  rw [hs0, hs1, hs2]; dsimp [det3, deltaAt]; ring

/-- Cramer's rule coefficient `c_{k-1, i}` in hyperplane equation `(9)` (`main.tex`, line 401). -/
noncomputable def cramerCPrev (p p' : ℕ → ℝ) (k i : ℕ) : ℝ :=
  let s := seqPrefixWeight p p'
  det3 (-p i) (p k) (p (k + 1)) (-p' i) (p' k) (p' (k + 1)) (-s i) (s k) (s (k + 1)) /
    det3 (p (k - 1)) (p k) (p (k + 1)) (p' (k - 1)) (p' k) (p' (k + 1))
      (s (k - 1)) (s k) (s (k + 1))

theorem cramerCPrev_def (p p' : ℕ → ℝ) (k i : ℕ) :
    cramerCPrev p p' k i =
      let s := seqPrefixWeight p p'
      det3 (-p i) (p k) (p (k + 1)) (-p' i) (p' k) (p' (k + 1)) (-s i) (s k) (s (k + 1)) /
        det3 (p (k - 1)) (p k) (p (k + 1)) (p' (k - 1)) (p' k) (p' (k + 1))
          (s (k - 1)) (s k) (s (k + 1)) := rfl

/-- Cramer's rule coefficient `c_{k, i}` in hyperplane equation `(9)` (`main.tex`, line 401). -/
noncomputable def cramerCCurr (p p' : ℕ → ℝ) (k i : ℕ) : ℝ :=
  let s := seqPrefixWeight p p'
  det3 (p (k - 1)) (-p i) (p (k + 1)) (p' (k - 1)) (-p' i) (p' (k + 1))
      (s (k - 1)) (-s i) (s (k + 1)) /
    det3 (p (k - 1)) (p k) (p (k + 1)) (p' (k - 1)) (p' k) (p' (k + 1))
      (s (k - 1)) (s k) (s (k + 1))

theorem cramerCCurr_def (p p' : ℕ → ℝ) (k i : ℕ) :
    cramerCCurr p p' k i =
      let s := seqPrefixWeight p p'
      det3 (p (k - 1)) (-p i) (p (k + 1)) (p' (k - 1)) (-p' i) (p' (k + 1))
          (s (k - 1)) (-s i) (s (k + 1)) /
        det3 (p (k - 1)) (p k) (p (k + 1)) (p' (k - 1)) (p' k) (p' (k + 1))
          (s (k - 1)) (s k) (s (k + 1)) := rfl

/-- Cramer's rule coefficient `c_{k+1, i}` in hyperplane equation `(9)` (`main.tex`, line 401). -/
noncomputable def cramerCNext (p p' : ℕ → ℝ) (k i : ℕ) : ℝ :=
  let s := seqPrefixWeight p p'
  det3 (p (k - 1)) (p k) (-p i) (p' (k - 1)) (p' k) (-p' i) (s (k - 1)) (s k) (-s i) /
    det3 (p (k - 1)) (p k) (p (k + 1)) (p' (k - 1)) (p' k) (p' (k + 1))
      (s (k - 1)) (s k) (s (k + 1))

theorem cramerCNext_def (p p' : ℕ → ℝ) (k i : ℕ) :
    cramerCNext p p' k i =
      let s := seqPrefixWeight p p'
      det3 (p (k - 1)) (p k) (-p i) (p' (k - 1)) (p' k) (-p' i) (s (k - 1)) (s k) (-s i) /
        det3 (p (k - 1)) (p k) (p (k + 1)) (p' (k - 1)) (p' k) (p' (k + 1))
          (s (k - 1)) (s k) (s (k + 1)) := rfl

/-- Hyperplane equation `(9)` (`main.tex`, line 401):
`x_i + c_{k-1, i} x_{k-1} + c_{k, i} x_k + c_{k+1, i} x_{k+1} = 0`. -/
def hyperplane9At (p p' x : ℕ → ℝ) (k i : ℕ) : Prop :=
  x i + cramerCPrev p p' k i * x (k - 1) + cramerCCurr p p' k i * x k +
    cramerCNext p p' k i * x (k + 1) = 0

theorem hyperplane9At_def (p p' x : ℕ → ℝ) (k i : ℕ) :
    hyperplane9At p p' x k i ↔
      x i + cramerCPrev p p' k i * x (k - 1) + cramerCCurr p p' k i * x k +
        cramerCNext p p' k i * x (k + 1) = 0 := Iff.rfl

theorem det3_seqPrefixWeight_ne_zero (p p' : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k)
    (hdelta : deltaAt p p' k ≠ 0) :
    det3 (p (k - 1)) (p k) (p (k + 1)) (p' (k - 1)) (p' k) (p' (k + 1))
      (seqPrefixWeight p p' (k - 1)) (seqPrefixWeight p p' k)
      (seqPrefixWeight p p' (k + 1)) ≠ 0 := by
  rw [det3_seqPrefixWeight_eq_neg_deltaAt p p' hk]; exact neg_ne_zero.mpr hdelta

theorem hyperplane9At_left (p p' : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k)
    (hdelta : deltaAt p p' k ≠ 0) (i : ℕ) : hyperplane9At p p' p k i := by
  have hD := det3_seqPrefixWeight_ne_zero p p' hk hdelta
  simp only [hyperplane9At, cramerCPrev, cramerCCurr, cramerCNext]
  field_simp [hD]; dsimp [det3]; ring

theorem hyperplane9At_right (p p' : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k)
    (hdelta : deltaAt p p' k ≠ 0) (i : ℕ) : hyperplane9At p p' p' k i := by
  have hD := det3_seqPrefixWeight_ne_zero p p' hk hdelta
  simp only [hyperplane9At, cramerCPrev, cramerCCurr, cramerCNext]
  field_simp [hD]; dsimp [det3]; ring

theorem hyperplane9At_seqPrefixWeight (p p' : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k)
    (hdelta : deltaAt p p' k ≠ 0) (i : ℕ) :
    hyperplane9At p p' (seqPrefixWeight p p') k i := by
  have hD := det3_seqPrefixWeight_ne_zero p p' hk hdelta
  simp only [hyperplane9At, cramerCPrev, cramerCCurr, cramerCNext]
  field_simp [hD]; dsimp [det3]; ring

theorem hyperplane9At_linear (p p' x y : ℕ → ℝ) (k i : ℕ) (a b : ℝ)
    (hx : hyperplane9At p p' x k i) (hy : hyperplane9At p p' y k i) :
    hyperplane9At p p' (fun j ↦ a * x j + b * y j) k i := by
  simp only [hyperplane9At] at hx hy ⊢; linear_combination a * hx + b * hy

/-- Hyperplane equation `(5)` (`main.tex`, line 381) for non-proportional tuples with `Δ_i = 0`. -/
def hyperplane5At (p p' x : ℕ → ℝ) (i : ℕ) : Prop :=
  (p i * p' (i + 1) - p (i + 1) * p' i) * x (i - 1) +
    (p (i + 1) * p' (i - 1) - p (i - 1) * p' (i + 1)) * x i +
    (p (i - 1) * p' i - p i * p' (i - 1)) * x (i + 1) = 0

theorem hyperplane5At_def (p p' x : ℕ → ℝ) (i : ℕ) :
    hyperplane5At p p' x i ↔
      (p i * p' (i + 1) - p (i + 1) * p' i) * x (i - 1) +
        (p (i + 1) * p' (i - 1) - p (i - 1) * p' (i + 1)) * x i +
        (p (i - 1) * p' i - p i * p' (i - 1)) * x (i + 1) = 0 := Iff.rfl

theorem hyperplane5At_left (p p' : ℕ → ℝ) (i : ℕ) : hyperplane5At p p' p i := by
  dsimp [hyperplane5At]; ring

theorem hyperplane5At_right (p p' : ℕ → ℝ) (i : ℕ) : hyperplane5At p p' p' i := by
  dsimp [hyperplane5At]; ring

theorem hyperplane5At_seqPrefixWeight_iff (p p' : ℕ → ℝ) {i : ℕ} (hi : 1 ≤ i) :
    hyperplane5At p p' (seqPrefixWeight p p') i ↔ deltaAt p p' i = 0 := by
  have hi0 : i - 1 + 1 = i := Nat.sub_add_cancel hi
  have hs0 : seqPrefixWeight p p' (i - 1) =
      -p (i - 1) * p' (i - 1) + p (i - 1) * (∑ j ∈ Finset.range i, p' j) +
      p' (i - 1) * (∑ j ∈ Finset.range i, p j) := by simp only [seqPrefixWeight, hi0]
  have hs1 : seqPrefixWeight p p' i =
      p i * p' i + p i * (∑ j ∈ Finset.range i, p' j) +
      p' i * (∑ j ∈ Finset.range i, p j) := by
    simp only [seqPrefixWeight, Finset.sum_range_succ]; ring
  have hs2 : seqPrefixWeight p p' (i + 1) =
      p (i + 1) * p' (i + 1) + p (i + 1) * p' i + p' (i + 1) * p i +
      p (i + 1) * (∑ j ∈ Finset.range i, p' j) +
      p' (i + 1) * (∑ j ∈ Finset.range i, p j) := by
    simp only [seqPrefixWeight, Finset.sum_range_succ]; ring
  have hid : (p i * p' (i + 1) - p (i + 1) * p' i) * seqPrefixWeight p p' (i - 1) +
      (p (i + 1) * p' (i - 1) - p (i - 1) * p' (i + 1)) * seqPrefixWeight p p' i +
      (p (i - 1) * p' i - p i * p' (i - 1)) * seqPrefixWeight p p' (i + 1) =
      -deltaAt p p' i := by rw [hs0, hs1, hs2]; dsimp [deltaAt]; ring
  simp only [hyperplane5At, hid, neg_eq_zero]

theorem hyperplane5At_linear (p p' x y : ℕ → ℝ) (i : ℕ) (a b : ℝ)
    (hx : hyperplane5At p p' x i) (hy : hyperplane5At p p' y i) :
    hyperplane5At p p' (fun j ↦ a * x j + b * y j) i := by
  simp only [hyperplane5At] at hx hy ⊢; linear_combination a * hx + b * hy

/-- Hyperplane equation `(6)` (`main.tex`, line 385) for proportional tuples. -/
def hyperplane6At (p x : ℕ → ℝ) (i : ℕ) : Prop :=
  ((p (i + 1) + p i) / p (i - 1)) * x (i - 1) -
    ((p (i - 1) + 2 * p i + p (i + 1)) / p i) * x i +
    ((p (i - 1) + p i) / p (i + 1)) * x (i + 1) = 0

theorem hyperplane6At_def (p x : ℕ → ℝ) (i : ℕ) :
    hyperplane6At p x i ↔
      ((p (i + 1) + p i) / p (i - 1)) * x (i - 1) -
        ((p (i - 1) + 2 * p i + p (i + 1)) / p i) * x i +
        ((p (i - 1) + p i) / p (i + 1)) * x (i + 1) = 0 := Iff.rfl

theorem hyperplane6At_self (p : ℕ → ℝ) {i : ℕ}
    (h0 : p (i - 1) ≠ 0) (h1 : p i ≠ 0) (h2 : p (i + 1) ≠ 0) : hyperplane6At p p i := by
  dsimp [hyperplane6At]; field_simp [h0, h1, h2]; ring

theorem hyperplane6At_seqPrefixWeight_of_proportional (p p' : ℕ → ℝ) {i : ℕ} (hi : 1 ≤ i)
    (h0 : p (i - 1) ≠ 0) (h1 : p i ≠ 0) (h2 : p (i + 1) ≠ 0)
    (c : ℝ) (hprop : ∀ j, p' j = c * p j) :
    hyperplane6At p (seqPrefixWeight p p') i := by
  have hi0 : i - 1 + 1 = i := Nat.sub_add_cancel hi
  have hs0 : seqPrefixWeight p p' (i - 1) =
      c * (-p (i - 1) ^ 2 + 2 * p (i - 1) * (∑ j ∈ Finset.range i, p j)) := by
    simp only [seqPrefixWeight, hi0, hprop, ← Finset.mul_sum]; ring
  have hs1 : seqPrefixWeight p p' i =
      c * (p i ^ 2 + 2 * p i * (∑ j ∈ Finset.range i, p j)) := by
    simp only [seqPrefixWeight, Finset.sum_range_succ, hprop, ← Finset.mul_sum]; ring
  have hs2 : seqPrefixWeight p p' (i + 1) =
      c * (p (i + 1) ^ 2 + 2 * p (i + 1) * p i + 2 * p (i + 1) * (∑ j ∈ Finset.range i, p j)) := by
    simp only [seqPrefixWeight, Finset.sum_range_succ, hprop, ← Finset.mul_sum]; ring
  dsimp [hyperplane6At]; rw [hs0, hs1, hs2]; field_simp [h0, h1, h2]; ring

theorem hyperplane6At_linear (p x y : ℕ → ℝ) (i : ℕ) (a b : ℝ)
    (hx : hyperplane6At p x i) (hy : hyperplane6At p y i) :
    hyperplane6At p (fun j ↦ a * x j + b * y j) i := by
  simp only [hyperplane6At] at hx hy ⊢; linear_combination a * hx + b * hy

/-- Finite-dimensional hyperplane predicate `(5)` on `EuclideanSpace ℝ (Fin n)`. -/
def hyperplane5AtFin {n : ℕ} (p p' : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : ℕ) : Prop :=
  hyperplane5At (extendFin p) (extendFin p') (extendFin x) i

theorem hyperplane5AtFin_def {n : ℕ} (p p' : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : ℕ) :
    hyperplane5AtFin p p' x i ↔
      hyperplane5At (extendFin p) (extendFin p') (extendFin x) i := Iff.rfl

/-- Finite-dimensional hyperplane predicate `(6)` on `EuclideanSpace ℝ (Fin n)`. -/
def hyperplane6AtFin {n : ℕ} (p : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : ℕ) : Prop :=
  hyperplane6At (extendFin p) (extendFin x) i

theorem hyperplane6AtFin_def {n : ℕ} (p : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : ℕ) :
    hyperplane6AtFin p x i ↔ hyperplane6At (extendFin p) (extendFin x) i := Iff.rfl

/-- Finite-dimensional hyperplane predicate `(9)` on `EuclideanSpace ℝ (Fin n)`. -/
def hyperplane9AtFin {n : ℕ} (p p' : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) (k i : ℕ) : Prop :=
  hyperplane9At (extendFin p) (extendFin p') (extendFin x) k i

theorem hyperplane9AtFin_def {n : ℕ} (p p' : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) (k i : ℕ) :
    hyperplane9AtFin p p' x k i ↔
      hyperplane9At (extendFin p) (extendFin p') (extendFin x) k i := Iff.rfl

end Papers.arxiv_2305_13070
