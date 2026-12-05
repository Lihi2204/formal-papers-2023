module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Prałat, Harjas Singh, "Power of $k$
   Choices in the Semi-Random Graph Process", arXiv:2302.13330,
   https://arxiv.org/abs/2302.13330, DOI: https://doi.org/10.37236/11909. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13330.ConcentrationAndODE

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Section 5.1 ODE `(12)` Vector Field, Lipschitz Bounds, and Maximal Solution Invariants

ODE `(12)` vector field and bounded open domain, uniform and Lipschitz bounds, maximal solution
`(x, y, r)`, and exact structural invariants (`0 ≤ x, y, r`, `5 r ≤ x`, `x + y < 1`) under
standard Lean axioms for *Power of $k$ Choices in the Semi-Random Graph Process* by Paweł Prałat
and Harjas Singh (`arXiv:2302.13330`).

## Main declarations

* `hamODEField`, `hamODEDomain`, `hamODEBound`, `hamODELipConst`, `hamODEField_abs_le`,
  `hamODEField_lipschitzOn`: vector field, open bounded domain, and Lipschitz bounds for ODE `(12)`.
* `hamMaxTime`, `hamMaxSol`, `hamMaxSol_maximal`, `hamMaxSol_invariants`: maximal solution of
  ODE `(12)` and exact invariants `0 ≤ x, y, r`, `5 r ≤ x`, `x + y < 1`.

## Source correspondence

Source file: `main.tex`:
* Section 5.1 (`\label{sec:ham_upperbound}`, lines 522--648).

## Formalization Notes

* None in ODE `(12)` analysis.
-/

public section

namespace Papers.arxiv_2302_13330

open Filter MeasureTheory Metric Real Set
open scoped ENNReal NNReal Topology

/-! ### Section 1: Section 5.1 ODE Vector Field `(12)` and Domain -/

section ODEField

/-- Section 5.1 ODE vector field `(12)` on `ℝ × (Fin 3 → ℝ)` with state `(x, y, r)`. -/
noncomputable def hamODEField (k : ℕ) : Fin 3 → ℝ × (Fin 3 → ℝ) → ℝ
  | ⟨0, _⟩, p =>
    2 * ((p.2 0 + p.2 1) ^ k - (p.2 0) ^ k) +
      (1 + p.2 1 / (1 - p.2 0)) * ((p.2 0) ^ k - (p.2 0 - 2 * p.2 2) ^ k)
  | ⟨1, _⟩, p =>
    2 * (1 - (p.2 0 + p.2 1) ^ k) - 2 * ((p.2 0 + p.2 1) ^ k - (p.2 0) ^ k) -
      2 * ((p.2 0) ^ k - (p.2 0 - 2 * p.2 2) ^ k) * p.2 1 / (1 - p.2 0)
  | ⟨2, _⟩, p =>
    -(2 * p.2 2 / (1 - p.2 0)) * ((p.2 0 + p.2 1) ^ k - (p.2 0) ^ k) -
      ((1 - p.2 0 + p.2 1) * p.2 2 / (1 - p.2 0) ^ 2 + 1) *
        ((p.2 0) ^ k - (p.2 0 - 2 * p.2 2) ^ k) +
      ((p.2 0 - 2 * p.2 2) ^ k - (3 * p.2 2) ^ k)

@[simp]
theorem hamODEField_zero (k : ℕ) (p : ℝ × (Fin 3 → ℝ)) :
    hamODEField k 0 p =
      2 * ((p.2 0 + p.2 1) ^ k - (p.2 0) ^ k) +
        (1 + p.2 1 / (1 - p.2 0)) * ((p.2 0) ^ k - (p.2 0 - 2 * p.2 2) ^ k) := (rfl)

@[simp]
theorem hamODEField_one (k : ℕ) (p : ℝ × (Fin 3 → ℝ)) :
    hamODEField k 1 p =
      2 * (1 - (p.2 0 + p.2 1) ^ k) - 2 * ((p.2 0 + p.2 1) ^ k - (p.2 0) ^ k) -
        2 * ((p.2 0) ^ k - (p.2 0 - 2 * p.2 2) ^ k) * p.2 1 / (1 - p.2 0) := (rfl)

@[simp]
theorem hamODEField_two (k : ℕ) (p : ℝ × (Fin 3 → ℝ)) :
    hamODEField k 2 p =
      -(2 * p.2 2 / (1 - p.2 0)) * ((p.2 0 + p.2 1) ^ k - (p.2 0) ^ k) -
        ((1 - p.2 0 + p.2 1) * p.2 2 / (1 - p.2 0) ^ 2 + 1) *
          ((p.2 0) ^ k - (p.2 0 - 2 * p.2 2) ^ k) +
        ((p.2 0 - 2 * p.2 2) ^ k - (3 * p.2 2) ^ k) := (rfl)

/-- Open bounded ODE domain `𝒟_ε` from Section 5.1 (`p.2 0 < 1 - ε / 3`). -/
def hamODEDomain (ε : ℝ) : Set (ℝ × (Fin 3 → ℝ)) :=
  {p | -1 < p.1 ∧ p.1 < 3 ∧ -1 < p.2 0 ∧ p.2 0 < 1 - ε / 3 ∧
    -1 < p.2 1 ∧ p.2 1 < 2 ∧ -1 < p.2 2 ∧ p.2 2 < 2}

@[simp]
theorem mem_hamODEDomain {ε : ℝ} {p : ℝ × (Fin 3 → ℝ)} :
    p ∈ hamODEDomain ε ↔ -1 < p.1 ∧ p.1 < 3 ∧ -1 < p.2 0 ∧ p.2 0 < 1 - ε / 3 ∧
      -1 < p.2 1 ∧ p.2 1 < 2 ∧ -1 < p.2 2 ∧ p.2 2 < 2 := (Iff.rfl)

theorem isOpen_hamODEDomain (ε : ℝ) : IsOpen (hamODEDomain ε) :=
  (isOpen_lt continuous_const continuous_fst).inter <|
    (isOpen_lt continuous_fst continuous_const).inter <|
    (isOpen_lt continuous_const ((continuous_apply 0).comp continuous_snd)).inter <|
    (isOpen_lt ((continuous_apply 0).comp continuous_snd) continuous_const).inter <|
    (isOpen_lt continuous_const ((continuous_apply 1).comp continuous_snd)).inter <|
    (isOpen_lt ((continuous_apply 1).comp continuous_snd) continuous_const).inter <|
    (isOpen_lt continuous_const ((continuous_apply 2).comp continuous_snd)).inter
      (isOpen_lt ((continuous_apply 2).comp continuous_snd) continuous_const)

theorem isBounded_hamODEDomain {ε : ℝ} (hε : 0 < ε) : Bornology.IsBounded (hamODEDomain ε) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ × (Fin 3 → ℝ))]
  refine ⟨3, fun p hp ↦ ?_⟩
  rcases hp with ⟨hs0, hs1, hx0, hx1, hy0, hy1, hr0, hr1⟩
  rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff]
  refine ⟨by rw [Real.dist_eq, Prod.fst_zero, sub_zero, abs_le]; exact ⟨by linarith, by linarith⟩,
    ?_⟩
  rw [dist_pi_le_iff (by norm_num)]
  intro i; rw [Real.dist_eq, Prod.snd_zero, Pi.zero_apply, sub_zero, abs_le]
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
  · exact ⟨by linarith, by linarith⟩
  · exact ⟨by linarith, by linarith⟩
  · exact ⟨by linarith, by linarith⟩

theorem zero_mem_hamODEDomain {ε : ℝ} (hε : ε ≤ 1 / 8) :
    ((0 : ℝ), (0 : Fin 3 → ℝ)) ∈ hamODEDomain ε := by
  simp only [mem_hamODEDomain, Pi.zero_apply]
  exact ⟨by norm_num, by norm_num, by norm_num, by linarith,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem le_infDist_frontier_hamODEDomain {ε r : ℝ} (hε : 0 < ε) {p : ℝ × (Fin 3 → ℝ)}
    (hp : p ∈ hamODEDomain ε) (_hr0 : 0 ≤ r) (h1 : r ≤ p.1 + 1) (h2 : r ≤ 3 - p.1)
    (h3 : r ≤ p.2 0 + 1) (h4 : r ≤ 1 - ε / 3 - p.2 0)
    (h5 : r ≤ p.2 1 + 1) (h6 : r ≤ 2 - p.2 1)
    (h7 : r ≤ p.2 2 + 1) (h8 : r ≤ 2 - p.2 2) :
    r ≤ Metric.infDist p (frontier (hamODEDomain ε)) := by
  rw [← infDist_compl_eq_infDist_frontier_of_isBounded (isBounded_hamODEDomain hε) hp]
  refine (Metric.le_infDist (compl_nonempty_of_isBounded (isBounded_hamODEDomain hε))).mpr
    fun q hq ↦ ?_
  by_contra! hlt; rw [Prod.dist_eq, max_lt_iff] at hlt
  have hlt2 := (dist_pi_lt_iff (lt_of_le_of_lt dist_nonneg hlt.1)).mp hlt.2
  have d1 := abs_lt.mp (by simpa [Real.dist_eq, abs_sub_comm] using hlt.1 : |q.1 - p.1| < r)
  have dx := abs_lt.mp (by simpa [Real.dist_eq, abs_sub_comm] using hlt2 0 : |q.2 0 - p.2 0| < r)
  have dy := abs_lt.mp (by simpa [Real.dist_eq, abs_sub_comm] using hlt2 1 : |q.2 1 - p.2 1| < r)
  have dr := abs_lt.mp (by simpa [Real.dist_eq, abs_sub_comm] using hlt2 2 : |q.2 2 - p.2 2| < r)
  exact hq ⟨by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith⟩

theorem ham_abs_pow_sub_pow_le {a b M : ℝ} {k : ℕ} (hM : 0 ≤ M)
    (ha : |a| ≤ M) (hb : |b| ≤ M) :
    |a ^ k - b ^ k| ≤ (k : ℝ) * M ^ (k - 1) * |a - b| := by
  induction k with
  | zero => simp
  | succ k _ =>
    have hbk : |b ^ k| ≤ M ^ k := (abs_pow b k).symm ▸ pow_le_pow_left₀ (abs_nonneg _) hb k
    calc |a ^ (k + 1) - b ^ (k + 1)| = |a * (a ^ k - b ^ k) + (a - b) * b ^ k| := by ring_nf
      _ ≤ |a * (a ^ k - b ^ k)| + |(a - b) * b ^ k| := abs_add_le _ _
      _ ≤ M * ((k : ℝ) * M ^ (k - 1) * |a - b|) + |a - b| * M ^ k := by
          rw [abs_mul, abs_mul]; gcongr
      _ = ((k + 1 : ℕ) : ℝ) * M ^ (k + 1 - 1) * |a - b| := by
          cases k with | zero => simp | succ m => simp [pow_succ]; ring

/-- Explicit uniform bound `R` for `hamODEField k` on `hamODEDomain ε`. -/
noncomputable def hamODEBound (k : ℕ) (ε : ℝ) : ℝ := 288 * (6 : ℝ) ^ k / ε ^ 2 + 1

theorem hamODEBound_def (k : ℕ) (ε : ℝ) :
    hamODEBound k ε = 288 * (6 : ℝ) ^ k / ε ^ 2 + 1 := (rfl)

theorem one_le_hamODEBound (k : ℕ) {ε : ℝ} (_hε : 0 < ε) : 1 ≤ hamODEBound k ε := by
  rw [hamODEBound_def]
  have : 0 ≤ 288 * (6 : ℝ) ^ k / ε ^ 2 := by positivity
  linarith

theorem hamODEField_abs_le {k : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε_le : ε ≤ 1 / 8)
    {p : ℝ × (Fin 3 → ℝ)} (hp : p ∈ hamODEDomain ε) (i : Fin 3) :
    |hamODEField k i p| ≤ hamODEBound k ε := by
  set δ := ε / 3
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by dsimp [δ]; linarith
  rcases hp with ⟨_, _, hpx0, hpx1, hpy0, hpy1, hpr0, hpr1⟩
  have hx0 : |p.2 0| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hy0 : |p.2 1| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hr0 : |p.2 2| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hu_ge : δ ≤ 1 - p.2 0 := by dsimp [δ]; linarith
  have hu_pos : 0 < 1 - p.2 0 := lt_of_lt_of_le hδ0 hu_ge
  obtain ⟨P, hP_def⟩ : ∃ P : ℝ, P = (6 : ℝ) ^ k := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := hP_def ▸ one_le_pow₀ (by norm_num)
  have hP_nn : 0 ≤ P := by linarith
  have hpow : ∀ z : ℝ, |z| ≤ 6 → |z ^ k| ≤ P := fun z hz ↦ by
    rw [hP_def, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg z) hz k
  have hxy : |(p.2 0 + p.2 1) ^ k| ≤ P := hpow _ (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hx : |(p.2 0) ^ k| ≤ P := hpow _ (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hxr : |(p.2 0 - 2 * p.2 2) ^ k| ≤ P := hpow _ (abs_le.mpr ⟨by linarith, by linarith⟩)
  have h3r : |(3 * p.2 2) ^ k| ≤ P := hpow _ (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hd1 : |(p.2 0 + p.2 1) ^ k - (p.2 0) ^ k| ≤ 2 * P := (abs_sub _ _).trans (by linarith)
  have hd2 : |(p.2 0) ^ k - (p.2 0 - 2 * p.2 2) ^ k| ≤ 2 * P := (abs_sub _ _).trans (by linarith)
  have hdu : ∀ a : ℝ, |a / (1 - p.2 0)| ≤ |a| / δ := fun a ↦ by
    rw [abs_div, abs_of_pos hu_pos]; exact div_le_div_of_nonneg_left (abs_nonneg a) hδ0 hu_ge
  have hdu2 : ∀ a : ℝ, |a / (1 - p.2 0) ^ 2| ≤ |a| / δ ^ 2 := fun a ↦ by
    rw [abs_div, abs_of_pos (sq_pos_of_pos hu_pos)]
    exact div_le_div_of_nonneg_left (abs_nonneg a) (sq_pos_of_pos hδ0) (by nlinarith)
  have hS0 : P ≤ P / δ ^ 2 :=
    (le_div_iff₀ (sq_pos_of_pos hδ0)).mpr (by nlinarith [pow_le_one₀ hδ0.le hδ1 (n := 2)])
  have hS1 : P / δ ≤ P / δ ^ 2 :=
    div_le_div_of_nonneg_left hP_nn (sq_pos_of_pos hδ0) (by nlinarith)
  have hbd : hamODEBound k ε = 32 * (P / δ ^ 2) + 1 := by
    rw [hamODEBound_def, hP_def]; dsimp [δ]; ring
  rw [hbd]
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
  · rw [hamODEField_zero]
    have hA : |2 * ((p.2 0 + p.2 1) ^ k - (p.2 0) ^ k)| ≤ 4 * P := by
      rw [abs_mul, abs_of_pos two_pos]; linarith
    have hB1 : |1 + p.2 1 / (1 - p.2 0)| ≤ 1 + 2 / δ := by
      have := (hdu _).trans (div_le_div_of_nonneg_right hy0 hδ0.le)
      linarith [abs_add_le 1 (p.2 1 / (1 - p.2 0)), abs_one (α := ℝ)]
    have hB : |(1 + p.2 1 / (1 - p.2 0)) * ((p.2 0) ^ k - (p.2 0 - 2 * p.2 2) ^ k)| ≤
        2 * P + 4 * (P / δ) := by
      rw [abs_mul]; exact (mul_le_mul hB1 hd2 (abs_nonneg _) (by positivity)).trans_eq (by ring)
    exact (abs_add_le _ _).trans (by linarith)
  · rw [hamODEField_one]
    have hA : |2 * (1 - (p.2 0 + p.2 1) ^ k)| ≤ 4 * P := by
      rw [abs_mul, abs_of_pos two_pos]
      have : |1 - (p.2 0 + p.2 1) ^ k| ≤ 1 + P := by
        linarith [abs_sub (1 : ℝ) ((p.2 0 + p.2 1) ^ k), abs_one (α := ℝ)]
      linarith
    have hB : |2 * ((p.2 0 + p.2 1) ^ k - (p.2 0) ^ k)| ≤ 4 * P := by
      rw [abs_mul, abs_of_pos two_pos]; linarith
    have hC : |2 * ((p.2 0) ^ k - (p.2 0 - 2 * p.2 2) ^ k) * p.2 1 / (1 - p.2 0)| ≤
        8 * (P / δ) := by
      refine (hdu _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos two_pos]
      have hm : 2 * |(p.2 0) ^ k - (p.2 0 - 2 * p.2 2) ^ k| * |p.2 1| ≤ 8 * P := by
        have := mul_le_mul (mul_le_mul_of_nonneg_left hd2 (by norm_num : (0 : ℝ) ≤ 2)) hy0
          (abs_nonneg _) (by positivity)
        linarith
      exact (div_le_div_of_nonneg_right hm hδ0.le).trans_eq (by ring)
    have htri := (abs_sub (2 * (1 - (p.2 0 + p.2 1) ^ k) - 2 * ((p.2 0 + p.2 1) ^ k - (p.2 0) ^ k))
      (2 * ((p.2 0) ^ k - (p.2 0 - 2 * p.2 2) ^ k) * p.2 1 / (1 - p.2 0))).trans
      (add_le_add (abs_sub _ _) le_rfl)
    linarith
  · rw [hamODEField_two]
    have hA : |-(2 * p.2 2 / (1 - p.2 0)) * ((p.2 0 + p.2 1) ^ k - (p.2 0) ^ k)| ≤
        8 * (P / δ) := by
      rw [abs_mul, abs_neg]
      have h1 : |2 * p.2 2 / (1 - p.2 0)| ≤ 4 / δ :=
        (hdu _).trans (by
          rw [abs_mul, abs_of_pos two_pos]
          exact div_le_div_of_nonneg_right (by linarith) hδ0.le)
      exact (mul_le_mul h1 hd1 (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hB : |((1 - p.2 0 + p.2 1) * p.2 2 / (1 - p.2 0) ^ 2 + 1) *
        ((p.2 0) ^ k - (p.2 0 - 2 * p.2 2) ^ k)| ≤ 16 * (P / δ ^ 2) + 2 * P := by
      rw [abs_mul]
      have h1_4 : |1 - p.2 0 + p.2 1| ≤ 4 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hnum : |(1 - p.2 0 + p.2 1) * p.2 2| ≤ 8 := by
        rw [abs_mul]; exact (mul_le_mul h1_4 hr0 (abs_nonneg _) (by norm_num)).trans_eq (by ring)
      have h1 : |(1 - p.2 0 + p.2 1) * p.2 2 / (1 - p.2 0) ^ 2 + 1| ≤ 8 / δ ^ 2 + 1 := by
        have := (hdu2 _).trans (div_le_div_of_nonneg_right hnum (sq_pos_of_pos hδ0).le)
        linarith [abs_add_le ((1 - p.2 0 + p.2 1) * p.2 2 / (1 - p.2 0) ^ 2) 1,
          abs_one (α := ℝ)]
      exact (mul_le_mul h1 hd2 (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hC : |(p.2 0 - 2 * p.2 2) ^ k - (3 * p.2 2) ^ k| ≤ 2 * P :=
      (abs_sub _ _).trans (by linarith)
    have htri := (abs_add_le
      (-(2 * p.2 2 / (1 - p.2 0)) * ((p.2 0 + p.2 1) ^ k - (p.2 0) ^ k) -
        ((1 - p.2 0 + p.2 1) * p.2 2 / (1 - p.2 0) ^ 2 + 1) *
          ((p.2 0) ^ k - (p.2 0 - 2 * p.2 2) ^ k))
      ((p.2 0 - 2 * p.2 2) ^ k - (3 * p.2 2) ^ k)).trans
      (add_le_add (abs_sub _ _) le_rfl)
    linarith

/-- Explicit Lipschitz constant `L` for `hamODEField k` on `hamODEDomain ε` (`0 < ε`). -/
noncomputable def hamODELipConst (k : ℕ) (ε : ℝ) : ℝ≥0 :=
  ⟨max 0 (4320 * ((k : ℝ) + 1) * (6 : ℝ) ^ k / ε ^ 3), le_max_left _ _⟩

theorem hamODELipConst_coe (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (hamODELipConst k ε : ℝ) = 4320 * ((k : ℝ) + 1) * (6 : ℝ) ^ k / ε ^ 3 :=
  max_eq_right (by positivity)

private lemma abs_mul_sub_mul_le {a₁ a₂ b₁ b₂ Ma Mb La Lb d : ℝ}
    (hMa : |a₁| ≤ Ma) (hMb : |b₂| ≤ Mb) (ha : |a₁ - a₂| ≤ La * d) (hb : |b₁ - b₂| ≤ Lb * d)
    (hLa : 0 ≤ La) (hd : 0 ≤ d) :
    |a₁ * b₁ - a₂ * b₂| ≤ (Ma * Lb + Mb * La) * d := by
  rw [show a₁ * b₁ - a₂ * b₂ = a₁ * (b₁ - b₂) + (a₁ - a₂) * b₂ from by ring]
  have h1 : |a₁ * (b₁ - b₂)| ≤ Ma * (Lb * d) := by
    rw [abs_mul]; exact mul_le_mul hMa hb (abs_nonneg _) (le_trans (abs_nonneg _) hMa)
  have h2 : |(a₁ - a₂) * b₂| ≤ (La * d) * Mb := by
    rw [abs_mul]; exact mul_le_mul ha hMb (abs_nonneg _) (mul_nonneg hLa hd)
  exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

private lemma abs_inv_sq_sub_le {u v δ d : ℝ} (hδ : 0 < δ) (hu : δ ≤ u) (hv : δ ≤ v)
    (huv : |u - v| ≤ d) : |(u ^ 2)⁻¹ - (v ^ 2)⁻¹| ≤ (2 / δ ^ 3) * d := by
  have hup : 0 < u := lt_of_lt_of_le hδ hu; have hvp : 0 < v := lt_of_lt_of_le hδ hv
  rw [show (u ^ 2)⁻¹ - (v ^ 2)⁻¹ = (v - u) * (u + v) / (u ^ 2 * v ^ 2) from by
      field_simp [hup.ne', hvp.ne']; ring,
    abs_div, abs_mul, abs_sub_comm v u, abs_of_pos (by positivity : 0 < u + v),
    abs_of_pos (by positivity : 0 < u ^ 2 * v ^ 2)]
  have hprod : δ ^ 3 * (u + v) ≤ 2 * (u ^ 2 * v ^ 2) := by
    have h1 : δ ^ 3 ≤ u * v ^ 2 := by
      calc δ ^ 3 = δ * δ ^ 2 := by ring
        _ ≤ u * v ^ 2 := mul_le_mul hu (pow_le_pow_left₀ hδ.le hv 2) (sq_nonneg δ) hup.le
    have h2 : δ ^ 3 ≤ u ^ 2 * v := by
      calc δ ^ 3 = δ ^ 2 * δ := by ring
        _ ≤ u ^ 2 * v := mul_le_mul (pow_le_pow_left₀ hδ.le hu 2) hv hδ.le (sq_nonneg u)
    calc δ ^ 3 * (u + v) = u * δ ^ 3 + v * δ ^ 3 := by ring
      _ ≤ u * (u * v ^ 2) + v * (u ^ 2 * v) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 hup.le) (mul_le_mul_of_nonneg_left h2 hvp.le)
      _ = 2 * (u ^ 2 * v ^ 2) := by ring
  have hdiv : (u + v) / (u ^ 2 * v ^ 2) ≤ 2 / δ ^ 3 := by
    rw [div_le_div_iff₀ (by positivity) (pow_pos hδ 3)]; linarith
  have hd : 0 ≤ d := (abs_nonneg _).trans huv
  exact (show |u - v| * (u + v) / (u ^ 2 * v ^ 2) = |u - v| * ((u + v) / (u ^ 2 * v ^ 2)) from by
    ring) ▸ (mul_le_mul huv hdiv (by positivity) hd).trans_eq (by ring)

private lemma hamODEField_two_lip {k : ℕ} {δ d P M : ℝ} {p q : ℝ × (Fin 3 → ℝ)}
    (hδ0 : 0 < δ) (hd_nn : 0 ≤ d) (hM_nn : 0 ≤ M)
    (he1 : 1 ≤ 1 / δ) (he2 : 1 / δ ≤ 1 / δ ^ 2) (hδ3_δ2 : δ ^ 3 ≤ δ ^ 2)
    (hup_pos : 0 < 1 - p.2 0) (hpx0 : -1 < p.2 0) (hpy0 : -1 < p.2 1) (hpy1 : p.2 1 < 2)
    (hrp : |p.2 2| ≤ 2) (hrq : |q.2 2| ≤ 2) (hdr : |p.2 2 - q.2 2| ≤ d)
    (hdx_pair : -d ≤ p.2 0 - q.2 0 ∧ p.2 0 - q.2 0 ≤ d)
    (hdy_pair : -d ≤ p.2 1 - q.2 1 ∧ p.2 1 - q.2 1 ≤ d)
    (h1e_u2 : |((1 - p.2 0) ^ 2)⁻¹| ≤ 1 / δ ^ 2)
    (h1e_u2q : |((1 - q.2 0) ^ 2)⁻¹| ≤ 1 / δ ^ 2)
    (hinv_u2_lip : |((1 - p.2 0) ^ 2)⁻¹ - ((1 - q.2 0) ^ 2)⁻¹| ≤ (2 / δ ^ 3) * d)
    (hru_bd : |p.2 2 / (1 - p.2 0)| ≤ 2 / δ)
    (hru_lip : |p.2 2 / (1 - p.2 0) - q.2 2 / (1 - q.2 0)| ≤ (3 / δ ^ 2) * d)
    (hD1_bd : |(q.2 0 + q.2 1) ^ k - (q.2 0) ^ k| ≤ 2 * P)
    (hD1_lip : |((p.2 0 + p.2 1) ^ k - (p.2 0) ^ k) - ((q.2 0 + q.2 1) ^ k - (q.2 0) ^ k)| ≤
      3 * ((k : ℝ) * P) * d)
    (hD2_bd : |(q.2 0) ^ k - (q.2 0 - 2 * q.2 2) ^ k| ≤ 2 * P)
    (hD2_lip : |((p.2 0) ^ k - (p.2 0 - 2 * p.2 2) ^ k) -
      ((q.2 0) ^ k - (q.2 0 - 2 * q.2 2) ^ k)| ≤ 4 * ((k : ℝ) * P) * d)
    (hxr_lip : |(p.2 0 - 2 * p.2 2) ^ k - (q.2 0 - 2 * q.2 2) ^ k| ≤ 3 * ((k : ℝ) * P) * d)
    (h3r_lip : |(3 * p.2 2) ^ k - (3 * q.2 2) ^ k| ≤ 3 * ((k : ℝ) * P) * d)
    (hkP_M : (k : ℝ) * P ≤ M) (hkPe_M : (k : ℝ) * P / δ ≤ M)
    (hkPe2_M : (k : ℝ) * P / δ ^ 2 ≤ M) (hPe2_M : P / δ ^ 2 ≤ M) (hPe3_M : P / δ ^ 3 ≤ M) :
    |hamODEField k 2 p - hamODEField k 2 q| ≤ 160 * M * d := by
  rw [hamODEField_two, hamODEField_two]
  have hnd : ∀ r u a r' u' b : ℝ,
      -(2 * r / u) * a - -(2 * r' / u') * b = -((2 * (r / u)) * a - (2 * (r' / u')) * b) :=
    fun r u a r' u' b ↦ by rw [div_eq_mul_inv, div_eq_mul_inv]; ring
  have h2ru_bd : |2 * (p.2 2 / (1 - p.2 0))| ≤ 4 / δ := by
    rw [abs_mul, abs_of_pos two_pos]
    exact (mul_le_mul_of_nonneg_left hru_bd zero_le_two).trans_eq (by ring)
  have h2ru_lip : |2 * (p.2 2 / (1 - p.2 0)) - 2 * (q.2 2 / (1 - q.2 0))| ≤ (6 / δ ^ 2) * d := by
    rw [← mul_sub, abs_mul, abs_of_pos two_pos]
    exact (mul_le_mul_of_nonneg_left hru_lip zero_le_two).trans_eq (by ring)
  have ht1 : |-(2 * p.2 2 / (1 - p.2 0)) * ((p.2 0 + p.2 1) ^ k - (p.2 0) ^ k) -
      -(2 * q.2 2 / (1 - q.2 0)) * ((q.2 0 + q.2 1) ^ k - (q.2 0) ^ k)| ≤
      (12 * ((k : ℝ) * P / δ) + 12 * (P / δ ^ 2)) * d := by
    rw [hnd, abs_neg]
    exact (abs_mul_sub_mul_le h2ru_bd hD1_bd h2ru_lip hD1_lip (by positivity) hd_nn).trans_eq
      (by ring)
  set bp := (1 - p.2 0 + p.2 1) * p.2 2 / (1 - p.2 0) ^ 2 + 1
  set bq := (1 - q.2 0 + q.2 1) * q.2 2 / (1 - q.2 0) ^ 2 + 1
  have h1_4 : |1 - p.2 0 + p.2 1| ≤ 4 :=
    abs_le.mpr ⟨by linarith only [hup_pos, hpy0], by linarith only [hpx0, hpy1]⟩
  have hnum_bd : |(1 - p.2 0 + p.2 1) * p.2 2| ≤ 8 := by
    rw [abs_mul]; exact (mul_le_mul h1_4 hrp (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have hnum_lip : |(1 - p.2 0 + p.2 1) * p.2 2 - (1 - q.2 0 + q.2 1) * q.2 2| ≤ 8 * d := by
    have h2 : |(1 - p.2 0 + p.2 1) - (1 - q.2 0 + q.2 1)| ≤ 2 * d := abs_le.mpr
      ⟨by linarith only [hdx_pair.1, hdx_pair.2, hdy_pair.1, hdy_pair.2],
       by linarith only [hdx_pair.1, hdx_pair.2, hdy_pair.1, hdy_pair.2]⟩
    exact (abs_mul_sub_mul_le h1_4 hrq h2 ((one_mul d).symm ▸ hdr)
      zero_le_two hd_nn).trans_eq (by ring)
  have hbp_bd : |bp| ≤ 9 / δ ^ 2 := by
    dsimp [bp]
    have h1 : |(1 - p.2 0 + p.2 1) * p.2 2 / (1 - p.2 0) ^ 2| ≤ 8 / δ ^ 2 := by
      rw [div_eq_mul_inv, abs_mul]
      exact (mul_le_mul hnum_bd h1e_u2 (abs_nonneg _) (by norm_num)).trans_eq (by ring)
    exact (abs_add_le _ _).trans (by
      rw [show |(1 : ℝ)| = 1 by norm_num]
      exact (add_le_add h1 (he1.trans he2)).trans_eq (by ring))
  have hbp_lip : |bp - bq| ≤ (24 / δ ^ 3) * d := by
    have he3 : 1 / δ ^ 2 ≤ 1 / δ ^ 3 :=
      div_le_div_of_nonneg_left zero_le_one (pow_pos hδ0 3) hδ3_δ2
    dsimp [bp, bq]; rw [add_sub_add_right_eq_sub]; simp_rw [div_eq_mul_inv]
    exact (abs_mul_sub_mul_le hnum_bd h1e_u2q hnum_lip hinv_u2_lip (by norm_num) hd_nn).trans
      (mul_le_mul_of_nonneg_right (by
        calc 8 * (2 / δ ^ 3) + 1 / δ ^ 2 * 8 = 16 / δ ^ 3 + 8 * (1 / δ ^ 2) := by ring
          _ ≤ 16 / δ ^ 3 + 8 * (1 / δ ^ 3) :=
            add_le_add (le_refl _) (mul_le_mul_of_nonneg_left he3 (by norm_num))
          _ = 24 / δ ^ 3 := by ring) hd_nn)
  have ht2 : |bp * ((p.2 0) ^ k - (p.2 0 - 2 * p.2 2) ^ k) -
      bq * ((q.2 0) ^ k - (q.2 0 - 2 * q.2 2) ^ k)| ≤
      (36 * ((k : ℝ) * P / δ ^ 2) + 48 * (P / δ ^ 3)) * d :=
    (abs_mul_sub_mul_le hbp_bd hD2_bd hbp_lip hD2_lip (by positivity) hd_nn).trans_eq (by ring)
  have ht3 : |((p.2 0 - 2 * p.2 2) ^ k - (3 * p.2 2) ^ k) -
      ((q.2 0 - 2 * q.2 2) ^ k - (3 * q.2 2) ^ k)| ≤ 6 * ((k : ℝ) * P) * d := by
    rw [show ((p.2 0 - 2 * p.2 2) ^ k - (3 * p.2 2) ^ k) -
        ((q.2 0 - 2 * q.2 2) ^ k - (3 * q.2 2) ^ k) =
      ((p.2 0 - 2 * p.2 2) ^ k - (q.2 0 - 2 * q.2 2) ^ k) -
      ((3 * p.2 2) ^ k - (3 * q.2 2) ^ k) from by ring]
    exact (abs_sub _ _).trans ((add_le_add hxr_lip h3r_lip).trans_eq (by ring))
  have hcomb : |-(2 * p.2 2 / (1 - p.2 0)) * ((p.2 0 + p.2 1) ^ k - (p.2 0) ^ k) -
      bp * ((p.2 0) ^ k - (p.2 0 - 2 * p.2 2) ^ k) +
      ((p.2 0 - 2 * p.2 2) ^ k - (3 * p.2 2) ^ k) -
      (-(2 * q.2 2 / (1 - q.2 0)) * ((q.2 0 + q.2 1) ^ k - (q.2 0) ^ k) -
        bq * ((q.2 0) ^ k - (q.2 0 - 2 * q.2 2) ^ k) +
        ((q.2 0 - 2 * q.2 2) ^ k - (3 * q.2 2) ^ k))| ≤
      (12 * ((k : ℝ) * P / δ) + 12 * (P / δ ^ 2) + 36 * ((k : ℝ) * P / δ ^ 2) +
        48 * (P / δ ^ 3) + 6 * ((k : ℝ) * P)) * d := by
    rw [show -(2 * p.2 2 / (1 - p.2 0)) * ((p.2 0 + p.2 1) ^ k - (p.2 0) ^ k) -
        bp * ((p.2 0) ^ k - (p.2 0 - 2 * p.2 2) ^ k) +
        ((p.2 0 - 2 * p.2 2) ^ k - (3 * p.2 2) ^ k) -
        (-(2 * q.2 2 / (1 - q.2 0)) * ((q.2 0 + q.2 1) ^ k - (q.2 0) ^ k) -
          bq * ((q.2 0) ^ k - (q.2 0 - 2 * q.2 2) ^ k) +
          ((q.2 0 - 2 * q.2 2) ^ k - (3 * q.2 2) ^ k)) =
        (-(2 * p.2 2 / (1 - p.2 0)) * ((p.2 0 + p.2 1) ^ k - (p.2 0) ^ k) -
          -(2 * q.2 2 / (1 - q.2 0)) * ((q.2 0 + q.2 1) ^ k - (q.2 0) ^ k)) -
        (bp * ((p.2 0) ^ k - (p.2 0 - 2 * p.2 2) ^ k) -
          bq * ((q.2 0) ^ k - (q.2 0 - 2 * q.2 2) ^ k)) +
        (((p.2 0 - 2 * p.2 2) ^ k - (3 * p.2 2) ^ k) -
          ((q.2 0 - 2 * q.2 2) ^ k - (3 * q.2 2) ^ k)) from by ring]
    exact ((abs_add_le _ _).trans (add_le_add (abs_sub _ _) (le_refl _))).trans
      ((add_le_add (add_le_add ht1 ht2) ht3).trans_eq (by ring))
  exact hcomb.trans (mul_le_mul_of_nonneg_right
    (by linarith only [hkPe_M, hPe2_M, hkPe2_M, hPe3_M, hkP_M, hM_nn]) hd_nn)

theorem hamODEField_lipschitzOn {k : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε_le : ε ≤ 1 / 8) (i : Fin 3) :
    LipschitzOnWith (hamODELipConst k ε) (hamODEField k i) (hamODEDomain ε) := by
  rw [lipschitzOnWith_iff_dist_le_mul]; intro p hp q hq
  rw [hamODELipConst_coe k hε0, Real.dist_eq]
  obtain ⟨δ, hδ_def⟩ : ∃ δ : ℝ, δ = ε / 3 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ_def]; positivity
  have hδ1 : δ ≤ 1 := by rw [hδ_def]; linarith
  obtain ⟨d, hd_def⟩ : ∃ d : ℝ, d = dist p q := ⟨_, rfl⟩
  obtain ⟨P, hP_def⟩ : ∃ P : ℝ, P = (6 : ℝ) ^ k := ⟨_, rfl⟩
  obtain ⟨M, hM_def⟩ : ∃ M : ℝ, M = ((k : ℝ) + 1) * P / δ ^ 3 := ⟨_, rfl⟩
  have hP_nn : 0 ≤ P := by rw [hP_def]; positivity
  have hd_nn : 0 ≤ d := hd_def ▸ dist_nonneg
  have hcoord : ∀ j : Fin 3, |p.2 j - q.2 j| ≤ d := fun j ↦ by
    rw [hd_def, ← Real.dist_eq]
    exact (dist_le_pi_dist p.2 q.2 j).trans (by rw [Prod.dist_eq]; exact le_max_right _ _)
  have hdx := hcoord 0; have hdy := hcoord 1; have hdr := hcoord 2
  rcases hp with ⟨_, _, hpx0, hpx1, hpy0, hpy1, hpr0, hpr1⟩
  rcases hq with ⟨_, _, hqx0, hqx1, hqy0, hqy1, hqr0, hqr1⟩
  have hup : δ ≤ 1 - p.2 0 := by rw [hδ_def]; linarith
  have huq : δ ≤ 1 - q.2 0 := by rw [hδ_def]; linarith
  have hup_pos : 0 < 1 - p.2 0 := lt_of_lt_of_le hδ0 hup
  have huq_pos : 0 < 1 - q.2 0 := lt_of_lt_of_le hδ0 huq
  have hxp : |p.2 0| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hxq : |q.2 0| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hyp : |p.2 1| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hyq : |q.2 1| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hrp : |p.2 2| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hrq : |q.2 2| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have he1 : (1 : ℝ) ≤ 1 / δ := (one_le_div hδ0).mpr hδ1
  have he2 : 1 / δ ≤ 1 / δ ^ 2 := by rw [div_le_div_iff₀ hδ0 (sq_pos_of_pos hδ0)]; nlinarith
  have hkP_nn : 0 ≤ (k : ℝ) * P := by positivity
  have hkP_le : (k : ℝ) * P ≤ ((k : ℝ) + 1) * P := by nlinarith
  have hP_le : P ≤ ((k : ℝ) + 1) * P := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hδ3_1 : δ ^ 3 ≤ 1 := pow_le_one₀ hδ0.le hδ1
  have hδ3_δ : δ ^ 3 ≤ δ := by simpa using pow_le_pow_of_le_one hδ0.le hδ1 (by omega : 1 ≤ 3)
  have hδ3_δ2 : δ ^ 3 ≤ δ ^ 2 := pow_le_pow_of_le_one hδ0.le hδ1 (by omega : 2 ≤ 3)
  have hM0 : ((k : ℝ) + 1) * P ≤ M := by
    rw [hM_def, le_div_iff₀ (pow_pos hδ0 3)]
    exact mul_le_of_le_one_right (by positivity) hδ3_1
  have hM1 : ((k : ℝ) + 1) * P / δ ≤ M := by
    rw [hM_def]
    exact div_le_div_of_nonneg_left (by positivity) (pow_pos hδ0 3) hδ3_δ
  have hM2 : ((k : ℝ) + 1) * P / δ ^ 2 ≤ M := by
    rw [hM_def]
    exact div_le_div_of_nonneg_left (by positivity) (pow_pos hδ0 3) hδ3_δ2
  have hpow_lip : ∀ a b : ℝ, |a| ≤ 6 → |b| ≤ 6 → |a ^ k - b ^ k| ≤ ((k : ℝ) * P) * |a - b| :=
    fun a b ha hb ↦ (ham_abs_pow_sub_pow_le (by norm_num) ha hb).trans (by
      rw [hP_def]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num) (Nat.sub_le k 1)) (Nat.cast_nonneg k)) (abs_nonneg _))
  have hdx_pair := abs_le.mp hdx; have hdy_pair := abs_le.mp hdy; have hdr_pair := abs_le.mp hdr
  have hxy_lip : |(p.2 0 + p.2 1) ^ k - (q.2 0 + q.2 1) ^ k| ≤ 2 * ((k : ℝ) * P) * d := by
    have h1 := hpow_lip (p.2 0 + p.2 1) (q.2 0 + q.2 1)
      (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
    have h2 : |(p.2 0 + p.2 1) - (q.2 0 + q.2 1)| ≤ 2 * d :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    exact (h1.trans (mul_le_mul_of_nonneg_left h2 hkP_nn)).trans_eq (by ring)
  have hx_lip : |(p.2 0) ^ k - (q.2 0) ^ k| ≤ ((k : ℝ) * P) * d :=
    (hpow_lip (p.2 0) (q.2 0) (abs_le.mpr ⟨by linarith, by linarith⟩)
      (abs_le.mpr ⟨by linarith, by linarith⟩)).trans (mul_le_mul_of_nonneg_left hdx hkP_nn)
  have hxr_lip : |(p.2 0 - 2 * p.2 2) ^ k - (q.2 0 - 2 * q.2 2) ^ k| ≤
      3 * ((k : ℝ) * P) * d := by
    have h1 := hpow_lip (p.2 0 - 2 * p.2 2) (q.2 0 - 2 * q.2 2)
      (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
    have h2 : |(p.2 0 - 2 * p.2 2) - (q.2 0 - 2 * q.2 2)| ≤ 3 * d :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    exact (h1.trans (mul_le_mul_of_nonneg_left h2 hkP_nn)).trans_eq (by ring)
  have h3r_lip : |(3 * p.2 2) ^ k - (3 * q.2 2) ^ k| ≤ 3 * ((k : ℝ) * P) * d := by
    have h1 := hpow_lip (3 * p.2 2) (3 * q.2 2)
      (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
    have h2 : |3 * p.2 2 - 3 * q.2 2| ≤ 3 * d := abs_le.mpr ⟨by linarith, by linarith⟩
    exact (h1.trans (mul_le_mul_of_nonneg_left h2 hkP_nn)).trans_eq (by ring)
  have hD1_lip : |((p.2 0 + p.2 1) ^ k - (p.2 0) ^ k) - ((q.2 0 + q.2 1) ^ k - (q.2 0) ^ k)| ≤
      3 * ((k : ℝ) * P) * d := by
    rw [show ((p.2 0 + p.2 1) ^ k - (p.2 0) ^ k) - ((q.2 0 + q.2 1) ^ k - (q.2 0) ^ k) =
      ((p.2 0 + p.2 1) ^ k - (q.2 0 + q.2 1) ^ k) - ((p.2 0) ^ k - (q.2 0) ^ k) from by ring]
    exact (abs_sub _ _).trans ((add_le_add hxy_lip hx_lip).trans_eq (by ring))
  have hD2_lip : |((p.2 0) ^ k - (p.2 0 - 2 * p.2 2) ^ k) -
      ((q.2 0) ^ k - (q.2 0 - 2 * q.2 2) ^ k)| ≤ 4 * ((k : ℝ) * P) * d := by
    rw [show ((p.2 0) ^ k - (p.2 0 - 2 * p.2 2) ^ k) - ((q.2 0) ^ k - (q.2 0 - 2 * q.2 2) ^ k) =
      ((p.2 0) ^ k - (q.2 0) ^ k) -
        ((p.2 0 - 2 * p.2 2) ^ k - (q.2 0 - 2 * q.2 2) ^ k) from by ring]
    exact (abs_sub _ _).trans ((add_le_add hx_lip hxr_lip).trans_eq (by ring))
  have hpow_q : ∀ z : ℝ, |z| ≤ 6 → |z ^ k| ≤ P := fun z hz ↦ by
    rw [hP_def, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg z) hz k
  have hD1_bd : |(q.2 0 + q.2 1) ^ k - (q.2 0) ^ k| ≤ 2 * P :=
    (abs_sub _ _).trans (add_le_add
      (hpow_q _ (abs_le.mpr ⟨by linarith only [hqx0, hqy0], by linarith only [huq_pos, hqy1]⟩))
      (hpow_q _ (abs_le.mpr ⟨by linarith only [hqx0], by linarith only [huq_pos]⟩))) |>.trans_eq
        (by ring)
  have hD2_bd : |(q.2 0) ^ k - (q.2 0 - 2 * q.2 2) ^ k| ≤ 2 * P :=
    (abs_sub _ _).trans (add_le_add
      (hpow_q _ (abs_le.mpr ⟨by linarith only [hqx0], by linarith only [huq_pos]⟩))
      (hpow_q _ (abs_le.mpr ⟨by linarith only [hqx0, hqr1], by linarith only [huq_pos, hqr0]⟩)))
        |>.trans_eq (by ring)
  have h1e_u : |(1 - p.2 0)⁻¹| ≤ 1 / δ := by
    rw [abs_inv, abs_of_pos hup_pos, one_div]; exact inv_anti₀ hδ0 hup
  have h1e_uq : |(1 - q.2 0)⁻¹| ≤ 1 / δ := by
    rw [abs_inv, abs_of_pos huq_pos, one_div]; exact inv_anti₀ hδ0 huq
  have h1e_u2 : |((1 - p.2 0) ^ 2)⁻¹| ≤ 1 / δ ^ 2 := by
    rw [abs_inv, abs_of_pos (sq_pos_of_pos hup_pos), one_div]
    exact inv_anti₀ (sq_pos_of_pos hδ0) (pow_le_pow_left₀ hδ0.le hup 2)
  have h1e_u2q : |((1 - q.2 0) ^ 2)⁻¹| ≤ 1 / δ ^ 2 := by
    rw [abs_inv, abs_of_pos (sq_pos_of_pos huq_pos), one_div]
    exact inv_anti₀ (sq_pos_of_pos hδ0) (pow_le_pow_left₀ hδ0.le huq 2)
  have hinv_u_lip : |(1 - p.2 0)⁻¹ - (1 - q.2 0)⁻¹| ≤ (1 / δ ^ 2) * d := by
    rw [show (1 - p.2 0)⁻¹ - (1 - q.2 0)⁻¹ =
      (p.2 0 - q.2 0) / ((1 - p.2 0) * (1 - q.2 0)) from by
        field_simp [hup_pos.ne', huq_pos.ne']; ring,
      abs_div, abs_of_pos (mul_pos hup_pos huq_pos)]
    exact (div_le_div₀ hd_nn hdx (sq_pos_of_pos hδ0)
      (by rw [sq]; exact mul_le_mul hup huq hδ0.le hup_pos.le)).trans_eq (by ring)
  have hinv_u2_lip : |((1 - p.2 0) ^ 2)⁻¹ - ((1 - q.2 0) ^ 2)⁻¹| ≤ (2 / δ ^ 3) * d :=
    abs_inv_sq_sub_le hδ0 hup huq (by
      rw [show (1 - p.2 0) - (1 - q.2 0) = q.2 0 - p.2 0 from by ring, abs_sub_comm]; exact hdx)
  have h21_3 : 2 * (1 / δ ^ 2) + 1 / δ * 1 ≤ 3 / δ ^ 2 := by
    calc 2 * (1 / δ ^ 2) + 1 / δ * 1 = 2 / δ ^ 2 + 1 / δ := by ring
      _ ≤ 2 / δ ^ 2 + 1 / δ ^ 2 := add_le_add (le_refl _) he2
      _ = 3 / δ ^ 2 := by ring
  have hyu_lip : |p.2 1 / (1 - p.2 0) - q.2 1 / (1 - q.2 0)| ≤ (3 / δ ^ 2) * d := by
    simp_rw [div_eq_mul_inv]
    exact (abs_mul_sub_mul_le hyp h1e_uq ((one_mul d).symm ▸ hdy) hinv_u_lip
      zero_le_one hd_nn).trans (mul_le_mul_of_nonneg_right h21_3 hd_nn)
  have hyu_bd : |p.2 1 / (1 - p.2 0)| ≤ 2 / δ := by
    rw [div_eq_mul_inv, abs_mul]
    exact (mul_le_mul hyp h1e_u (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have hru_lip : |p.2 2 / (1 - p.2 0) - q.2 2 / (1 - q.2 0)| ≤ (3 / δ ^ 2) * d := by
    simp_rw [div_eq_mul_inv]
    exact (abs_mul_sub_mul_le hrp h1e_uq ((one_mul d).symm ▸ hdr) hinv_u_lip
      zero_le_one hd_nn).trans (mul_le_mul_of_nonneg_right h21_3 hd_nn)
  have hru_bd : |p.2 2 / (1 - p.2 0)| ≤ 2 / δ := by
    rw [div_eq_mul_inv, abs_mul]
    exact (mul_le_mul hrp h1e_u (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have hlip_eq : 4320 * ((k : ℝ) + 1) * (6 : ℝ) ^ k / ε ^ 3 * dist p q = 160 * M * d := by
    rw [hM_def, hδ_def, hP_def, hd_def]; ring
  have hM_nn : 0 ≤ M := by rw [hM_def]; positivity
  have hkP_M : (k : ℝ) * P ≤ M := hkP_le.trans hM0
  have hkPe_M : (k : ℝ) * P / δ ≤ M := (div_le_div_of_nonneg_right hkP_le hδ0.le).trans hM1
  have hkPe2_M : (k : ℝ) * P / δ ^ 2 ≤ M :=
    (div_le_div_of_nonneg_right hkP_le (sq_pos_of_pos hδ0).le).trans hM2
  have hPe2_M : P / δ ^ 2 ≤ M := (div_le_div_of_nonneg_right hP_le (sq_pos_of_pos hδ0).le).trans hM2
  have hPe3_M : P / δ ^ 3 ≤ M := by
    rw [hM_def]; exact div_le_div_of_nonneg_right hP_le (pow_pos hδ0 3).le
  have hmd : ∀ a b c : ℝ, 2 * a * b / c = (2 * (b / c)) * a := fun a b c ↦ by
    rw [div_eq_mul_inv, div_eq_mul_inv]; ring
  rw [hlip_eq]
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
  · rw [hamODEField_zero, hamODEField_zero]
    have ht1 : |2 * ((p.2 0 + p.2 1) ^ k - (p.2 0) ^ k) -
        2 * ((q.2 0 + q.2 1) ^ k - (q.2 0) ^ k)| ≤ 6 * ((k : ℝ) * P) * d := by
      rw [← mul_sub, abs_mul, abs_of_pos two_pos]
      exact (mul_le_mul_of_nonneg_left hD1_lip zero_le_two).trans_eq (by ring)
    have ha1_bd : |1 + p.2 1 / (1 - p.2 0)| ≤ 3 / δ :=
      (abs_add_le _ _).trans (by
        rw [show |(1 : ℝ)| = 1 by norm_num]; exact (add_le_add he1 hyu_bd).trans_eq (by ring))
    have ha1_lip : |(1 + p.2 1 / (1 - p.2 0)) - (1 + q.2 1 / (1 - q.2 0))| ≤
        (3 / δ ^ 2) * d := by
      rw [add_sub_add_left_eq_sub]; exact hyu_lip
    have ht2 := abs_mul_sub_mul_le ha1_bd hD2_bd ha1_lip hD2_lip (by positivity) hd_nn
    have hcomb : |2 * ((p.2 0 + p.2 1) ^ k - (p.2 0) ^ k) +
        (1 + p.2 1 / (1 - p.2 0)) * ((p.2 0) ^ k - (p.2 0 - 2 * p.2 2) ^ k) -
        (2 * ((q.2 0 + q.2 1) ^ k - (q.2 0) ^ k) +
          (1 + q.2 1 / (1 - q.2 0)) * ((q.2 0) ^ k - (q.2 0 - 2 * q.2 2) ^ k))| ≤
        (6 * ((k : ℝ) * P) + 12 * ((k : ℝ) * P / δ) + 6 * (P / δ ^ 2)) * d := by
      rw [show 2 * ((p.2 0 + p.2 1) ^ k - (p.2 0) ^ k) +
            (1 + p.2 1 / (1 - p.2 0)) * ((p.2 0) ^ k - (p.2 0 - 2 * p.2 2) ^ k) -
            (2 * ((q.2 0 + q.2 1) ^ k - (q.2 0) ^ k) +
              (1 + q.2 1 / (1 - q.2 0)) * ((q.2 0) ^ k - (q.2 0 - 2 * q.2 2) ^ k)) =
          (2 * ((p.2 0 + p.2 1) ^ k - (p.2 0) ^ k) - 2 * ((q.2 0 + q.2 1) ^ k - (q.2 0) ^ k)) +
          ((1 + p.2 1 / (1 - p.2 0)) * ((p.2 0) ^ k - (p.2 0 - 2 * p.2 2) ^ k) -
            (1 + q.2 1 / (1 - q.2 0)) * ((q.2 0) ^ k - (q.2 0 - 2 * q.2 2) ^ k)) from by ring]
      exact (abs_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by ring))
    exact hcomb.trans (mul_le_mul_of_nonneg_right
      (by linarith only [hkP_M, hkPe_M, hPe2_M, hM_nn]) hd_nn)
  · rw [hamODEField_one, hamODEField_one]
    have ht1 : |2 * (1 - (p.2 0 + p.2 1) ^ k) - 2 * (1 - (q.2 0 + q.2 1) ^ k)| ≤
        4 * ((k : ℝ) * P) * d := by
      rw [show 2 * (1 - (p.2 0 + p.2 1) ^ k) - 2 * (1 - (q.2 0 + q.2 1) ^ k) =
        -(2 * ((p.2 0 + p.2 1) ^ k - (q.2 0 + q.2 1) ^ k)) from by ring,
        abs_neg, abs_mul, abs_of_pos two_pos]
      exact (mul_le_mul_of_nonneg_left hxy_lip zero_le_two).trans_eq (by ring)
    have ht2 : |2 * ((p.2 0 + p.2 1) ^ k - (p.2 0) ^ k) -
        2 * ((q.2 0 + q.2 1) ^ k - (q.2 0) ^ k)| ≤ 6 * ((k : ℝ) * P) * d := by
      rw [← mul_sub, abs_mul, abs_of_pos two_pos]
      exact (mul_le_mul_of_nonneg_left hD1_lip zero_le_two).trans_eq (by ring)
    have ht3 : |2 * ((p.2 0) ^ k - (p.2 0 - 2 * p.2 2) ^ k) * p.2 1 / (1 - p.2 0) -
        2 * ((q.2 0) ^ k - (q.2 0 - 2 * q.2 2) ^ k) * q.2 1 / (1 - q.2 0)| ≤
        (16 * ((k : ℝ) * P / δ) + 12 * (P / δ ^ 2)) * d := by
      rw [hmd, hmd]
      exact (abs_mul_sub_mul_le (Ma := 4 / δ) (La := 6 / δ ^ 2)
        (by rw [abs_mul, abs_of_pos two_pos]
            exact (mul_le_mul_of_nonneg_left hyu_bd zero_le_two).trans_eq (by ring)) hD2_bd
        (by rw [← mul_sub, abs_mul, abs_of_pos two_pos]
            exact (mul_le_mul_of_nonneg_left hyu_lip zero_le_two).trans_eq (by ring))
        hD2_lip (by positivity) hd_nn).trans_eq (by ring)
    have hcomb : |2 * (1 - (p.2 0 + p.2 1) ^ k) - 2 * ((p.2 0 + p.2 1) ^ k - (p.2 0) ^ k) -
        2 * ((p.2 0) ^ k - (p.2 0 - 2 * p.2 2) ^ k) * p.2 1 / (1 - p.2 0) -
        (2 * (1 - (q.2 0 + q.2 1) ^ k) - 2 * ((q.2 0 + q.2 1) ^ k - (q.2 0) ^ k) -
          2 * ((q.2 0) ^ k - (q.2 0 - 2 * q.2 2) ^ k) * q.2 1 / (1 - q.2 0))| ≤
        (10 * ((k : ℝ) * P) + 16 * ((k : ℝ) * P / δ) + 12 * (P / δ ^ 2)) * d := by
      rw [show 2 * (1 - (p.2 0 + p.2 1) ^ k) - 2 * ((p.2 0 + p.2 1) ^ k - (p.2 0) ^ k) -
          2 * ((p.2 0) ^ k - (p.2 0 - 2 * p.2 2) ^ k) * p.2 1 / (1 - p.2 0) -
          (2 * (1 - (q.2 0 + q.2 1) ^ k) - 2 * ((q.2 0 + q.2 1) ^ k - (q.2 0) ^ k) -
            2 * ((q.2 0) ^ k - (q.2 0 - 2 * q.2 2) ^ k) * q.2 1 / (1 - q.2 0)) =
          (2 * (1 - (p.2 0 + p.2 1) ^ k) - 2 * (1 - (q.2 0 + q.2 1) ^ k)) -
          (2 * ((p.2 0 + p.2 1) ^ k - (p.2 0) ^ k) - 2 * ((q.2 0 + q.2 1) ^ k - (q.2 0) ^ k)) -
          (2 * ((p.2 0) ^ k - (p.2 0 - 2 * p.2 2) ^ k) * p.2 1 / (1 - p.2 0) -
            2 * ((q.2 0) ^ k - (q.2 0 - 2 * q.2 2) ^ k) * q.2 1 / (1 - q.2 0)) from by ring]
      exact ((abs_sub _ _).trans (add_le_add (abs_sub _ _) (le_refl _))).trans
        ((add_le_add (add_le_add ht1 ht2) ht3).trans_eq (by ring))
    exact hcomb.trans (mul_le_mul_of_nonneg_right
      (by linarith only [hkP_M, hkPe_M, hPe2_M, hM_nn]) hd_nn)
  · exact hamODEField_two_lip hδ0 hd_nn hM_nn he1 he2 hδ3_δ2 hup_pos hpx0 hpy0 hpy1
      hrp hrq hdr hdx_pair hdy_pair h1e_u2 h1e_u2q hinv_u2_lip hru_bd hru_lip
      hD1_bd hD1_lip hD2_bd hD2_lip hxr_lip h3r_lip hkP_M hkPe_M hkPe2_M hPe2_M hPe3_M

end ODEField

/-! ### Section 2: Maximal ODE `(12)` Solution and Invariants -/

section MaximalODEInvariants

private noncomputable def hamMaxSpec (k : ℕ) (ε : ℝ) :
    {p : ℝ × (ℝ → Fin 3 → ℝ) // 0 < ε ∧ ε ≤ 1 / 8 →
      IsMaximalODESystemSol (hamODEField k) (hamODEDomain ε) 0 p.1 p.2 ∧
      (∀ s ∈ Set.Ioo 0 p.1, ∀ j : Fin 3,
        HasDerivAt (fun u ↦ p.2 u j) (hamODEField k j (s, p.2 s)) s) ∧
      Filter.Tendsto (fun s ↦ Metric.infDist (s, p.2 s) (hamODEDomain ε)ᶜ) (𝓝[<] p.1) (nhds 0) ∧
      (∀ (σ₀ : ℝ) (z : ℝ → Fin 3 → ℝ),
        IsODESystemSolOn (hamODEField k) (hamODEDomain ε) 0 σ₀ z →
        σ₀ ≤ p.1 ∧ Set.EqOn z p.2 (Set.Ico 0 σ₀))} :=
  if hε : 0 < ε ∧ ε ≤ 1 / 8 then
    let ex := exists_maximal_ode_solution (isOpen_hamODEDomain ε)
      (isBounded_hamODEDomain hε.1) (zero_mem_hamODEDomain hε.2)
      (fun j _ _ ↦ ⟨hamODELipConst k ε, hamODEDomain ε, self_mem_nhdsWithin,
        hamODEField_lipschitzOn hε.1 hε.2 j⟩)
    ⟨(ex.choose, ex.choose_spec.choose), fun _ ↦
      ⟨ex.choose_spec.choose_spec.1, ex.choose_spec.choose_spec.2.1,
        ex.choose_spec.choose_spec.2.2.2.1, ex.choose_spec.choose_spec.2.2.2.2.1⟩⟩
  else ⟨(1, 0), fun h ↦ absurd h hε⟩

/-- Maximal existence time of ODE `(12)` on `hamODEDomain ε`. -/
noncomputable def hamMaxTime (k : ℕ) (ε : ℝ) : ℝ := (hamMaxSpec k ε).1.1

/-- Maximal solution `(x, y, r)` of ODE `(12)` on `[0, hamMaxTime k ε)` from `(0, 0, 0)`. -/
noncomputable def hamMaxSol (k : ℕ) (ε : ℝ) : ℝ → Fin 3 → ℝ := (hamMaxSpec k ε).1.2

theorem hamMaxSol_maximal {k : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε_le : ε ≤ 1 / 8) :
    IsMaximalODESystemSol (hamODEField k) (hamODEDomain ε) 0 (hamMaxTime k ε) (hamMaxSol k ε) :=
  ((hamMaxSpec k ε).2 ⟨hε0, hε_le⟩).1

theorem hamMaxSol_hasDerivAt {k : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε_le : ε ≤ 1 / 8)
    {s : ℝ} (hs : s ∈ Set.Ioo 0 (hamMaxTime k ε)) (j : Fin 3) :
    HasDerivAt (fun u ↦ hamMaxSol k ε u j) (hamODEField k j (s, hamMaxSol k ε s)) s :=
  ((hamMaxSpec k ε).2 ⟨hε0, hε_le⟩).2.1 s hs j

theorem hamMaxSol_tendsto_compl {k : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε_le : ε ≤ 1 / 8) :
    Filter.Tendsto (fun s ↦ Metric.infDist (s, hamMaxSol k ε s) (hamODEDomain ε)ᶜ)
      (𝓝[<] hamMaxTime k ε) (nhds 0) :=
  ((hamMaxSpec k ε).2 ⟨hε0, hε_le⟩).2.2.1

theorem hamMaxSol_unique_on {k : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε_le : ε ≤ 1 / 8)
    {σ₀ : ℝ} {z : ℝ → Fin 3 → ℝ} (hz : IsODESystemSolOn (hamODEField k) (hamODEDomain ε) 0 σ₀ z) :
    σ₀ ≤ hamMaxTime k ε ∧ Set.EqOn z (hamMaxSol k ε) (Set.Ico 0 σ₀) :=
  ((hamMaxSpec k ε).2 ⟨hε0, hε_le⟩).2.2.2 σ₀ z hz

theorem hamMaxSol_pos {k : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε_le : ε ≤ 1 / 8) : 0 < hamMaxTime k ε :=
  (isMaximalODESystemSol_iff.mp (hamMaxSol_maximal hε0 hε_le)).1

theorem hamMaxSol_zero {k : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε_le : ε ≤ 1 / 8) (j : Fin 3) :
    hamMaxSol k ε 0 j = 0 :=
  congrFun (isMaximalODESystemSol_iff.mp (hamMaxSol_maximal hε0 hε_le)).2.1 j

theorem hamMaxSol_mem_domain {k : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε_le : ε ≤ 1 / 8)
    {s : ℝ} (hs : s ∈ Set.Ico 0 (hamMaxTime k ε)) : (s, hamMaxSol k ε s) ∈ hamODEDomain ε :=
  (isMaximalODESystemSol_iff.mp (hamMaxSol_maximal hε0 hε_le)).2.2.1 s hs

theorem hamMaxSol_continuousOn {k : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε_le : ε ≤ 1 / 8) (j : Fin 3) :
    ContinuousOn (fun u ↦ hamMaxSol k ε u j) (Set.Ico 0 (hamMaxTime k ε)) := fun s hs ↦
  ((isMaximalODESystemSol_iff.mp (hamMaxSol_maximal hε0 hε_le)).2.2.2.1 s hs j).continuousWithinAt

private lemma nonpos_of_deriv_nonpos {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Set.Icc a b)) (hd : ∀ s ∈ Set.Ioo a b, HasDerivAt f (f' s) s)
    (hle : ∀ s ∈ Set.Ioo a b, f' s ≤ 0) (ha : f a ≤ 0) : f b ≤ 0 := by
  have hanti : AntitoneOn f (Set.Icc a b) := antitoneOn_of_deriv_nonpos (convex_Icc a b) hc
    (fun s hs ↦ (hd s (by simpa [interior_Icc] using hs)).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by
      have hs' : s ∈ Set.Ioo a b := by simpa [interior_Icc] using hs
      rw [(hd s hs').deriv]; exact hle s hs')
  exact (hanti (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab).trans ha

private lemma nonneg_of_deriv_ge_neg_mul {f f' : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Set.Icc a b)) (hd : ∀ s ∈ Set.Ioo a b, HasDerivAt f (f' s) s)
    (hge : ∀ s ∈ Set.Ioo a b, f s < 0 → -C * f s ≤ f' s) (ha : 0 ≤ f a) : 0 ≤ f b := by
  by_contra! hb
  set S : Set ℝ := Set.Icc a b ∩ f ⁻¹' Set.Ici 0
  have hSne : S.Nonempty := ⟨a, Set.left_mem_Icc.mpr hab, ha⟩
  have hSbdd : BddAbove S := ⟨b, fun _ ht ↦ ht.1.2⟩
  set t₀ := sSup S
  have ht₀_mem : t₀ ∈ Set.Icc a b :=
    ⟨le_csSup hSbdd ⟨Set.left_mem_Icc.mpr hab, ha⟩, csSup_le hSne fun _ ht ↦ ht.1.2⟩
  have hS_closed : IsClosed S := hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have ht₀_S : t₀ ∈ S := hS_closed.csSup_mem hSne hSbdd
  have ht₀_nn : 0 ≤ f t₀ := ht₀_S.2
  have ht₀_lt : t₀ < b := lt_of_le_of_ne ht₀_mem.2 fun h ↦ absurd (h ▸ ht₀_nn) (not_le.mpr hb)
  have hneg : ∀ s ∈ Set.Ioc t₀ b, f s < 0 := fun s hs ↦ by
    by_contra! hnn
    exact absurd (le_csSup hSbdd ⟨⟨ht₀_mem.1.trans hs.1.le, hs.2⟩, hnn⟩) (not_le.mpr hs.1)
  have hft₀ : f t₀ = 0 := by
    refine le_antisymm ?_ ht₀_nn
    by_contra! hpos
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousOn_iff.mp hc t₀ ht₀_mem (f t₀) hpos
    let s₁ := min b (t₀ + δ / 2)
    have hs₁_mem : s₁ ∈ Set.Ioc t₀ b := ⟨lt_min ht₀_lt (by linarith), min_le_left _ _⟩
    have hs₁_icc : s₁ ∈ Set.Icc a b := ⟨ht₀_mem.1.trans hs₁_mem.1.le, hs₁_mem.2⟩
    have hdist : dist s₁ t₀ < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs₁_mem.1)]
      linarith [min_le_right b (t₀ + δ / 2)]
    have hlt_f := abs_lt.mp (by simpa [Real.dist_eq] using hball s₁ hs₁_icc hdist)
    linarith [hneg s₁ hs₁_mem]
  let g : ℝ → ℝ := fun s ↦ -Real.exp (C * s) * f s
  have hg_cont : ContinuousOn g (Set.Icc t₀ b) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).neg.continuousOn).mul
      (hc.mono fun s hs ↦ ⟨ht₀_mem.1.trans hs.1, hs.2⟩)
  have hg_deriv : ∀ s ∈ Set.Ioo t₀ b,
      HasDerivAt g (-(Real.exp (C * s) * (f' s + C * f s))) s := fun s hs ↦ by
    have h1 : HasDerivAt (fun t ↦ -Real.exp (C * t)) (-(Real.exp (C * s) * C)) s :=
      ((Real.hasDerivAt_exp (C * s)).comp s ((hasDerivAt_id s).const_mul C)).neg.congr_deriv
        (by ring)
    exact (h1.mul (hd s ⟨ht₀_mem.1.trans_lt hs.1, hs.2⟩)).congr_deriv (by ring)
  have hgb := nonpos_of_deriv_nonpos ht₀_lt.le hg_cont hg_deriv
    (fun s hs ↦ by
      have h1 := hge s ⟨ht₀_mem.1.trans_lt hs.1, hs.2⟩ (hneg s ⟨hs.1, hs.2.le⟩)
      have hpos : 0 < Real.exp (C * s) := Real.exp_pos _
      nlinarith)
    (by simp [g, hft₀])
  have : 0 < -Real.exp (C * b) * f b := by nlinarith [Real.exp_pos (C * b)]
  linarith

private lemma hasDerivAt_negPart_sq {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t ↦ (max (-f t) 0) ^ 2) (-2 * max (-f x) 0 * f') x := by
  have hsq : HasDerivAt (fun a : ℝ ↦ (max (-a) 0) ^ 2) (-2 * max (-f x) 0) (f x) := by
    rcases lt_trichotomy (f x) 0 with hx | hx | hx
    · have hev : (fun a : ℝ ↦ (max (-a) 0) ^ 2) =ᶠ[nhds (f x)] fun a ↦ a ^ 2 := by
        filter_upwards [gt_mem_nhds hx] with a ha
        rw [max_eq_left (by linarith : (0 : ℝ) ≤ -a)]; ring
      have hd : HasDerivAt (fun a : ℝ ↦ a ^ 2) (2 * f x) (f x) := by
        simpa using hasDerivAt_pow 2 (f x)
      refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
      rw [max_eq_left (by linarith : (0 : ℝ) ≤ -f x)]; ring
    · rw [hx, neg_zero, max_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
      have htend : Filter.Tendsto (fun t : ℝ ↦ |t|) (𝓝[≠] 0) (nhds 0) := by
        simpa only [abs_zero] using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm (fun t ↦ ?_) htend
      simp only [zero_add, neg_zero, max_self, zero_pow (by norm_num : 2 ≠ 0), sub_zero,
        smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv, abs_sq]
      by_cases ht : t = 0
      · simp [ht]
      · rw [inv_mul_le_iff₀ (abs_pos.mpr ht), ← sq]
        have hle : max (-t) 0 ≤ |t| :=
          max_le (by rw [← abs_neg]; exact le_abs_self _) (abs_nonneg t)
        exact pow_le_pow_left₀ (le_max_right _ _) hle 2
    · have hev : (fun a : ℝ ↦ (max (-a) 0) ^ 2) =ᶠ[nhds (f x)] fun _ ↦ (0 : ℝ) := by
        filter_upwards [lt_mem_nhds hx] with a ha
        rw [max_eq_right (by linarith : -a ≤ 0)]; ring
      refine ((hasDerivAt_const (f x) (0 : ℝ)).congr_of_eventuallyEq hev).congr_deriv ?_
      rw [max_eq_right (by linarith : -f x ≤ 0)]; ring
  exact (hsq.comp x hf).congr_deriv (by ring)

private lemma hamE_gronwall_algebraic {k : ℕ} (hk : 1 ≤ k) {ε u : ℝ} {z : Fin 3 → ℝ}
    (hε0 : 0 < ε) (hε_le : ε ≤ 1 / 8) (hm : (u, z) ∈ hamODEDomain ε) (hxy1 : z 0 + z 1 < 1) :
    -2 * max (-z 1) 0 * hamODEField k 1 (u, z) +
      -2 * max (-z 2) 0 * hamODEField k 2 (u, z) +
      -2 * max (-(z 0 - 5 * z 2)) 0 *
        (hamODEField k 0 (u, z) - 5 * hamODEField k 2 (u, z)) ≤
      (200 * (40 * ((k : ℝ) * (6 : ℝ) ^ k / (ε / 3) ^ 2) + 40)) *
        ((max (-z 1) 0) ^ 2 + (max (-z 2) 0) ^ 2 + (max (-(z 0 - 5 * z 2)) 0) ^ 2) := by
  obtain ⟨δ, hδ_def⟩ : ∃ δ : ℝ, δ = ε / 3 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ_def]; positivity
  have hδ1 : δ < 1 := by rw [hδ_def]; linarith
  obtain ⟨P, hP_def⟩ : ∃ P : ℝ, P = (6 : ℝ) ^ k := ⟨_, rfl⟩
  have hP1 : (1 : ℝ) ≤ P := hP_def ▸ one_le_pow₀ (by norm_num)
  have hP_nn : 0 ≤ P := by linarith
  obtain ⟨M₀, hM₀_def⟩ : ∃ M₀ : ℝ, M₀ = 40 * ((k : ℝ) * P / δ ^ 2) + 40 := ⟨_, rfl⟩
  have hgoal_eq : 200 * (40 * ((k : ℝ) * (6 : ℝ) ^ k / (ε / 3) ^ 2) + 40) = 200 * M₀ := by
    rw [hM₀_def, hP_def, hδ_def]
  rw [hgoal_eq]
  rcases hm with ⟨_, _, hux0, hux1, huy0, huy1, hur0, hur1⟩
  dsimp only at hux0 hux1 huy0 huy1 hur0 hur1
  obtain ⟨xu, hxu⟩ : ∃ xu : ℝ, xu = z 0 := ⟨_, rfl⟩
  obtain ⟨yu, hyu⟩ : ∃ yu : ℝ, yu = z 1 := ⟨_, rfl⟩
  obtain ⟨ru, hru⟩ : ∃ ru : ℝ, ru = z 2 := ⟨_, rfl⟩
  rw [← hxu, ← hyu] at hxy1
  rw [← hxu] at hux0 hux1; rw [← hyu] at huy0 huy1; rw [← hru] at hur0 hur1
  obtain ⟨py, hpy_def⟩ : ∃ py : ℝ, py = max (-yu) 0 := ⟨_, rfl⟩
  obtain ⟨pr, hpr_def⟩ : ∃ pr : ℝ, pr = max (-ru) 0 := ⟨_, rfl⟩
  obtain ⟨pd, hpd_def⟩ : ∃ pd : ℝ, pd = max (-(xu - 5 * ru)) 0 := ⟨_, rfl⟩
  obtain ⟨F0, hF0⟩ : ∃ F0 : ℝ, F0 = hamODEField k 0 (u, z) := ⟨_, rfl⟩
  obtain ⟨F1, hF1⟩ : ∃ F1 : ℝ, F1 = hamODEField k 1 (u, z) := ⟨_, rfl⟩
  obtain ⟨F2, hF2⟩ : ∃ F2 : ℝ, F2 = hamODEField k 2 (u, z) := ⟨_, rfl⟩
  rw [← hxu, ← hyu, ← hru, ← hpy_def, ← hpr_def, ← hpd_def, ← hF0, ← hF1, ← hF2]
  rw [hamODEField_zero] at hF0; dsimp only at hF0; rw [← hxu, ← hyu, ← hru] at hF0
  rw [hamODEField_one] at hF1; dsimp only at hF1; rw [← hxu, ← hyu, ← hru] at hF1
  rw [hamODEField_two] at hF2; dsimp only at hF2; rw [← hxu, ← hyu, ← hru] at hF2
  have hpy_nn : 0 ≤ py := hpy_def ▸ le_max_right _ _
  have hpr_nn : 0 ≤ pr := hpr_def ▸ le_max_right _ _
  have hpd_nn : 0 ≤ pd := hpd_def ▸ le_max_right _ _
  have hy_ge : -py ≤ yu := by rw [hpy_def]; linarith [le_max_left (-yu) 0]
  have hr_ge : -pr ≤ ru := by rw [hpr_def]; linarith [le_max_left (-ru) 0]
  have hx_ge : -5 * pr - pd ≤ xu := by rw [hpd_def]; linarith [le_max_left (-(xu - 5 * ru)) 0]
  have hu_ge : δ ≤ 1 - xu := by rw [hδ_def]; linarith only [hux1]
  have hu_pos : 0 < 1 - xu := lt_of_lt_of_le hδ0 hu_ge
  have he1 : (1 : ℝ) ≤ 1 / δ := (one_le_div hδ0).mpr hδ1.le
  have he2 : 1 / δ ≤ 1 / δ ^ 2 := by
    rw [div_le_div_iff₀ hδ0 (sq_pos_of_pos hδ0)]; nlinarith only [hδ0, hδ1]
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := (Nat.one_le_cast (α := ℝ)).mpr hk
  have hkP_nn : 0 ≤ (k : ℝ) * P := by positivity
  have h1_40 : (1 : ℝ) ≤ M₀ / 40 := by
    rw [hM₀_def]; linarith only [show 0 ≤ (k : ℝ) * P / δ ^ 2 from by positivity]
  have hP_le_M : (k : ℝ) * P / δ ^ 2 ≤ M₀ / 40 := by rw [hM₀_def]; linarith only []
  have hP_le_M0 : (k : ℝ) * P ≤ M₀ / 40 := by
    have : (k : ℝ) * P ≤ (k : ℝ) * P / δ ^ 2 :=
      (le_div_iff₀ (sq_pos_of_pos hδ0)).mpr
        (mul_le_of_le_one_right hkP_nn (pow_le_one₀ hδ0.le hδ1.le (n := 2)))
    linarith only [this, hP_le_M]
  have hP_le_M1 : (k : ℝ) * P / δ ≤ M₀ / 40 := by
    have hδ2_δ : δ ^ 2 ≤ δ := by
      simpa using pow_le_pow_of_le_one hδ0.le hδ1.le (by omega : 1 ≤ 2)
    have : (k : ℝ) * P / δ ≤ (k : ℝ) * P / δ ^ 2 :=
      div_le_div_of_nonneg_left hkP_nn (sq_pos_of_pos hδ0) hδ2_δ
    linarith only [this, hP_le_M]
  have hpow6 : ∀ a b : ℝ, |a| ≤ 6 → |b| ≤ 6 → |a ^ k - b ^ k| ≤ ((k : ℝ) * P) * |a - b| :=
    fun a b ha hb ↦ (ham_abs_pow_sub_pow_le (by norm_num) ha hb).trans (by
      rw [hP_def]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num) (Nat.sub_le k 1)) (Nat.cast_nonneg k)) (abs_nonneg _))
  have hpow_bd : ∀ a : ℝ, |a| ≤ 6 → |a ^ k| ≤ P := fun a ha ↦ by
    rw [hP_def, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg a) ha k
  have hx6 : |xu| ≤ 6 := abs_le.mpr ⟨by linarith only [hux0], by linarith only [hu_pos]⟩
  have hxy6 : |xu + yu| ≤ 6 := abs_le.mpr
    ⟨by linarith only [hux0, huy0], by linarith only [hu_pos, huy1]⟩
  have hxr6 : |xu - 2 * ru| ≤ 6 := abs_le.mpr
    ⟨by linarith only [hux0, hur1], by linarith only [hu_pos, hur0]⟩
  have h3r6 : |3 * ru| ≤ 6 := abs_le.mpr ⟨by linarith only [hur0], by linarith only [hur1]⟩
  have hr2 : |ru| ≤ 2 := abs_le.mpr ⟨by linarith only [hur0], by linarith only [hur1]⟩
  have hM0_nn : 0 ≤ M₀ := by rw [hM₀_def]; positivity
  have hsum_nn : 0 ≤ py + pr + pd := by linarith only [hpy_nn, hpr_nn, hpd_nn]
  have hT1 : -2 * py * F1 ≤ 4 * M₀ * py * (py + pr + pd) := by
    rcases le_or_gt 0 yu with hy_nn | hy_neg
    · rw [hpy_def, max_eq_right (by linarith only [hy_nn])]; simp
    · have hpy_eq : py = -yu := by rw [hpy_def]; exact max_eq_left (by linarith only [hy_neg])
      have h1 : -(2 * (1 - (xu + yu) ^ k)) ≤ 2 * (1 + P) * (5 * pr + pd + py) := by
        rcases le_or_gt (-1) (xu + yu) with hge | hlt
        · have h1' : |xu + yu| ≤ 1 := abs_le.mpr ⟨hge, by linarith only [hxy1]⟩
          have h2' : |(xu + yu) ^ k| ≤ 1 := by
            rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) h1'
          have hle1 : (xu + yu) ^ k ≤ 1 := (le_abs_self _).trans h2'
          have hnn : 0 ≤ 2 * (1 + P) * (5 * pr + pd + py) :=
            mul_nonneg (by positivity) (by linarith only [hpy_nn, hpr_nn, hpd_nn])
          linarith only [hle1, hnn]
        · have h1lt : 1 < 5 * pr + pd + py := by linarith only [hlt, hx_ge, hy_ge]
          have hbd : -(2 * (1 - (xu + yu) ^ k)) ≤ 2 * (1 + P) := by
            have := (le_abs_self _).trans (hpow_bd (xu + yu) hxy6); linarith only [this]
          have hpos2 : 0 ≤ 2 * (1 + P) := by positivity
          exact hbd.trans (le_mul_of_one_le_right hpos2 h1lt.le)
      have h2 : |2 * ((xu + yu) ^ k - xu ^ k)| ≤ 2 * ((k : ℝ) * P) * py := by
        rw [abs_mul, abs_of_pos two_pos]
        have hp := hpow6 (xu + yu) xu hxy6 hx6
        rw [show xu + yu - xu = yu from by ring, abs_of_neg hy_neg, ← hpy_eq] at hp
        linarith only [hp]
      have h3 : |2 * (xu ^ k - (xu - 2 * ru) ^ k) * yu / (1 - xu)| ≤ 4 * (P / δ) * py := by
        rw [abs_div, abs_of_pos hu_pos, abs_mul, abs_mul, abs_of_pos two_pos,
          abs_of_neg hy_neg, ← hpy_eq]
        have hd : |xu ^ k - (xu - 2 * ru) ^ k| ≤ 2 * P :=
          (abs_sub _ _).trans (by linarith only [hpow_bd xu hx6, hpow_bd _ hxr6])
        have hnum : 2 * |xu ^ k - (xu - 2 * ru) ^ k| * py ≤ 2 * (2 * P) * py :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd zero_le_two) hpy_nn
        have hdiv : 2 * |xu ^ k - (xu - 2 * ru) ^ k| * py / (1 - xu) ≤
            (2 * (2 * P) * py) / δ := div_le_div₀ (mul_nonneg (by positivity) hpy_nn) hnum hδ0 hu_ge
        exact hdiv.trans_eq (by ring)
      have hneg_y' : -F1 ≤ 2 * M₀ * (py + pr + pd) := by
        rw [hF1]
        have hP_le : 1 + P ≤ M₀ / 10 := by
          have : P ≤ (k : ℝ) * P := le_mul_of_one_le_left hP_nn hk1
          linarith only [this, hP_le_M0, h1_40]
        have h4Pe : 4 * (P / δ) ≤ M₀ / 10 := by
          have : P / δ ≤ (k : ℝ) * P / δ :=
            div_le_div_of_nonneg_right (le_mul_of_one_le_left hP_nn hk1) hδ0.le
          linarith only [this, hP_le_M1]
        have s1 : -(2 * (1 - (xu + yu) ^ k)) ≤ M₀ * (py + pr + pd) :=
          h1.trans (by nlinarith only [hP_le, hpy_nn, hpr_nn, hpd_nn, hM0_nn])
        have s2 : 2 * ((xu + yu) ^ k - xu ^ k) ≤ (M₀ / 20) * py :=
          ((le_abs_self _).trans h2).trans (by nlinarith only [hP_le_M0, hpy_nn])
        have s3 : 2 * (xu ^ k - (xu - 2 * ru) ^ k) * yu / (1 - xu) ≤ (M₀ / 10) * py :=
          ((le_abs_self _).trans h3).trans (by nlinarith only [h4Pe, hpy_nn])
        rw [show -(2 * (1 - (xu + yu) ^ k) - 2 * ((xu + yu) ^ k - xu ^ k) -
            2 * (xu ^ k - (xu - 2 * ru) ^ k) * yu / (1 - xu)) =
          -(2 * (1 - (xu + yu) ^ k)) + 2 * ((xu + yu) ^ k - xu ^ k) +
            2 * (xu ^ k - (xu - 2 * ru) ^ k) * yu / (1 - xu) by ring]
        exact (add_le_add (add_le_add s1 s2) s3).trans
          (by nlinarith only [hpy_nn, hpr_nn, hpd_nn, hM0_nn])
      have h2py : 0 ≤ 2 * py := by linarith only [hpy_nn]
      have : -2 * py * F1 = 2 * py * (-F1) := by ring
      rw [this]; exact (mul_le_mul_of_nonneg_left hneg_y' h2py).trans_eq (by ring)
  have hT2 : -2 * pr * F2 ≤ 4 * M₀ * pr * (pr + pd) := by
    rcases le_or_gt 0 ru with hr_nn | hr_neg
    · rw [hpr_def, max_eq_right (by linarith only [hr_nn])]; simp
    · have hpr_eq : pr = -ru := by rw [hpr_def]; exact max_eq_left (by linarith only [hr_neg])
      have hA : |(2 * ru / (1 - xu)) * ((xu + yu) ^ k - xu ^ k)| ≤ 4 * (P / δ) * pr := by
        rw [abs_mul, abs_div, abs_of_pos hu_pos, abs_mul, abs_of_pos two_pos,
          abs_of_neg hr_neg, ← hpr_eq]
        have hd : |(xu + yu) ^ k - xu ^ k| ≤ 2 * P :=
          (abs_sub _ _).trans (by linarith only [hpow_bd _ hxy6, hpow_bd xu hx6])
        have hdiv : 2 * pr / (1 - xu) ≤ 2 * pr / δ :=
          div_le_div_of_nonneg_left (mul_nonneg zero_le_two hpr_nn) hδ0 hu_ge
        exact (mul_le_mul hdiv hd (abs_nonneg _) (div_nonneg (mul_nonneg zero_le_two hpr_nn)
          hδ0.le)).trans_eq (by ring)
      have hB : |((1 - xu + yu) * ru / (1 - xu) ^ 2 + 1) * (xu ^ k - (xu - 2 * ru) ^ k)| ≤
          18 * ((k : ℝ) * P / δ ^ 2) * pr := by
        rw [abs_mul]
        have h1_4 : |1 - xu + yu| ≤ 4 :=
          abs_le.mpr ⟨by linarith only [hu_pos, huy0], by linarith only [hux0, huy1]⟩
        have hnum : |(1 - xu + yu) * ru| ≤ 8 := by
          rw [abs_mul]
          exact (mul_le_mul h1_4 hr2 (abs_nonneg _) (by norm_num)).trans_eq (by ring)
        have hcf : |(1 - xu + yu) * ru / (1 - xu) ^ 2 + 1| ≤ 9 / δ ^ 2 := by
          have h1 : |(1 - xu + yu) * ru / (1 - xu) ^ 2| ≤ 8 / δ ^ 2 := by
            rw [abs_div, abs_of_pos (sq_pos_of_pos hu_pos)]
            exact div_le_div₀ (by norm_num) hnum (sq_pos_of_pos hδ0)
              (pow_le_pow_left₀ hδ0.le hu_ge 2)
          have h9 : 8 / δ ^ 2 + 1 / δ ^ 2 = 9 / δ ^ 2 := by ring
          exact (abs_add_le _ _).trans (by
            rw [show |(1 : ℝ)| = 1 by norm_num]; linarith only [h1, he1.trans he2, h9])
        have hdxr : |xu ^ k - (xu - 2 * ru) ^ k| ≤ 2 * ((k : ℝ) * P) * pr := by
          have hp := hpow6 xu (xu - 2 * ru) hx6 hxr6
          have habs_2r : |xu - (xu - 2 * ru)| = 2 * pr := by
            rw [show xu - (xu - 2 * ru) = 2 * ru by ring, abs_mul, abs_of_pos two_pos,
              abs_of_neg hr_neg, ← hpr_eq]
          rw [habs_2r] at hp; linarith only [hp]
        exact (mul_le_mul hcf hdxr (abs_nonneg _) (by positivity)).trans_eq (by ring)
      have hC : |(3 * ru) ^ k| ≤ 3 * P * pr := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        rw [pow_succ', abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
          abs_of_neg hr_neg, ← hpr_eq, abs_pow, hP_def, pow_succ (6 : ℝ) m]
        have hpm : |3 * ru| ^ m ≤ (6 : ℝ) ^ m := pow_le_pow_left₀ (abs_nonneg _) h3r6 m
        have h1 := mul_le_mul_of_nonneg_left hpm (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hpr_nn)
        have h2 : 3 * pr * (6 : ℝ) ^ m ≤ 3 * ((6 : ℝ) ^ m * 6) * pr := by
          nlinarith only [hpr_nn, show (0 : ℝ) ≤ (6 : ℝ) ^ m from by positivity]
        exact h1.trans h2
      have hD : -((xu - 2 * ru) ^ k) ≤ P * (5 * pr + pd) := by
        rcases le_or_gt 0 (xu - 2 * ru) with hnn | hneg
        · have hp0 : 0 ≤ (xu - 2 * ru) ^ k := pow_nonneg hnn k
          have hkp0 : 0 ≤ P * (5 * pr + pd) :=
            mul_nonneg hP_nn (by linarith only [hpr_nn, hpd_nn])
          linarith only [hp0, hkp0]
        · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
          have hle : |xu - 2 * ru| ≤ 5 * pr + pd := by
            rw [abs_of_neg hneg]; linarith only [hx_ge, hr_neg]
          have hab : |((xu - 2 * ru) ^ (m + 1))| ≤ P * (5 * pr + pd) := by
            rw [pow_succ', abs_mul, abs_pow, hP_def, pow_succ (6 : ℝ) m]
            have hpm : |xu - 2 * ru| ^ m ≤ (6 : ℝ) ^ m := pow_le_pow_left₀ (abs_nonneg _) hxr6 m
            have h1 := mul_le_mul hle hpm (pow_nonneg (abs_nonneg _) m)
              (by linarith only [hpr_nn, hpd_nn])
            have h2 : (5 * pr + pd) * (6 : ℝ) ^ m ≤ ((6 : ℝ) ^ m * 6) * (5 * pr + pd) := by
              nlinarith only [hpr_nn, hpd_nn, show (0 : ℝ) ≤ (6 : ℝ) ^ m from by positivity]
            exact h1.trans h2
          exact (neg_le_abs _).trans hab
      have hneg_r' : -F2 ≤ 2 * M₀ * (pr + pd) := by
        rw [hF2]
        have h4Pe : 4 * (P / δ) ≤ M₀ / 10 := by
          have : P / δ ≤ (k : ℝ) * P / δ :=
            div_le_div_of_nonneg_right (le_mul_of_one_le_left hP_nn hk1) hδ0.le
          linarith only [this, hP_le_M1]
        have hP_M : P ≤ M₀ / 10 := by
          have : P ≤ (k : ℝ) * P := le_mul_of_one_le_left hP_nn hk1
          linarith only [this, hP_le_M0, hM0_nn]
        have sA : (2 * ru / (1 - xu)) * ((xu + yu) ^ k - xu ^ k) ≤ (M₀ / 10) * pr :=
          ((le_abs_self _).trans hA).trans (by nlinarith only [h4Pe, hpr_nn])
        have sB : ((1 - xu + yu) * ru / (1 - xu) ^ 2 + 1) * (xu ^ k - (xu - 2 * ru) ^ k) ≤
            (18 / 40) * M₀ * pr :=
          ((le_abs_self _).trans hB).trans (by nlinarith only [hP_le_M, hpr_nn])
        have sC : (3 * ru) ^ k ≤ (3 / 10) * M₀ * pr :=
          ((le_abs_self _).trans hC).trans (by nlinarith only [hP_M, hpr_nn])
        have sD : -((xu - 2 * ru) ^ k) ≤ (M₀ / 10) * (5 * pr + pd) :=
          hD.trans (by nlinarith only [hP_M, hpr_nn, hpd_nn])
        rw [show -(-(2 * ru / (1 - xu)) * ((xu + yu) ^ k - xu ^ k) -
            ((1 - xu + yu) * ru / (1 - xu) ^ 2 + 1) * (xu ^ k - (xu - 2 * ru) ^ k) +
            ((xu - 2 * ru) ^ k - (3 * ru) ^ k)) =
          (2 * ru / (1 - xu)) * ((xu + yu) ^ k - xu ^ k) +
            ((1 - xu + yu) * ru / (1 - xu) ^ 2 + 1) * (xu ^ k - (xu - 2 * ru) ^ k) +
            (-((xu - 2 * ru) ^ k)) + (3 * ru) ^ k by ring]
        exact (add_le_add (add_le_add (add_le_add sA sB) sD) sC).trans
          (by nlinarith only [hpr_nn, hpd_nn, hM0_nn])
      have h2pr : 0 ≤ 2 * pr := by linarith only [hpr_nn]
      have : -2 * pr * F2 = 2 * pr * (-F2) := by ring
      rw [this]; exact (mul_le_mul_of_nonneg_left hneg_r' h2pr).trans_eq (by ring)
  have hT3 : -2 * pd * (F0 - 5 * F2) ≤ 40 * M₀ * pd * (py + pr + pd) := by
    rcases le_or_gt 0 (xu - 5 * ru) with hd_nn | hd_neg
    · rw [hpd_def, max_eq_right (by linarith only [hd_nn])]; simp
    · have hpd_eq : pd = 5 * ru - xu := by
        rw [hpd_def, max_eq_left (by linarith only [hd_neg])]; ring
      have hdiff_id : -(F0 - 5 * F2) =
          -(10 * ru / (1 - xu) + 2) * ((xu + yu) ^ k - xu ^ k) -
          (5 * ((1 - xu + yu) * ru / (1 - xu) ^ 2) + 6 + yu / (1 - xu)) *
            (xu ^ k - (xu - 2 * ru) ^ k) +
          5 * ((xu - 2 * ru) ^ k - (3 * ru) ^ k) := by
        rw [hF0, hF2]; ring
      have h3c : 5 * ((xu - 2 * ru) ^ k - (3 * ru) ^ k) ≤ 5 * ((k : ℝ) * P) * pd := by
        have hp := hpow6 (xu - 2 * ru) (3 * ru) hxr6 h3r6
        have habs_pd : |(xu - 2 * ru) - 3 * ru| = pd := by
          rw [show (xu - 2 * ru) - 3 * ru = -pd by linarith only [hpd_eq], abs_neg,
            abs_of_nonneg hpd_nn]
        rw [habs_pd] at hp
        have h1 := (le_abs_self _).trans hp; linarith only [h1]
      have h3a : -(10 * ru / (1 - xu) + 2) * ((xu + yu) ^ k - xu ^ k) ≤
          50 * ((k : ℝ) * P / δ) * (py + pr + pd) := by
        have hfac_bd : |10 * ru / (1 - xu) + 2| ≤ 22 / δ := by
          have h1 : |10 * ru / (1 - xu)| ≤ 20 / δ := by
            rw [abs_div, abs_of_pos hu_pos, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
            exact div_le_div₀ (by norm_num) (by linarith only [hr2]) hδ0 hu_ge
          have h2d : |(2 : ℝ)| ≤ 2 / δ := by
            rw [show |(2 : ℝ)| = 2 by norm_num, show (2 : ℝ) / δ = 2 * (1 / δ) by ring]
            exact le_mul_of_one_le_right zero_le_two he1
          exact (abs_add_le _ _).trans ((add_le_add h1 h2d).trans_eq (by ring))
        have hpow_neg : -((xu + yu) ^ k - xu ^ k) ≤ ((k : ℝ) * P) * (py + 10 * pr + 2 * pd) := by
          rcases lt_or_ge yu 0 with hyn | hyp
          · have hp := hpow6 (xu + yu) xu hxy6 hx6
            have hpy_eq : -yu = py := by
              rw [hpy_def]; exact (max_eq_left (by linarith only [hyn])).symm
            have habs_y : |(xu + yu) - xu| = py := by
              rw [show xu + yu - xu = yu by ring, abs_of_neg hyn, hpy_eq]
            rw [habs_y] at hp
            exact ((neg_le_abs _).trans hp).trans
              (mul_le_mul_of_nonneg_left (by linarith only [hpr_nn, hpd_nn]) hkP_nn)
          · rcases le_or_gt 0 xu with hxp | hxn
            · have hpk : xu ^ k ≤ (xu + yu) ^ k :=
                pow_le_pow_left₀ hxp (by linarith only [hyp]) k
              have hnn : 0 ≤ ((k : ℝ) * P) * (py + 10 * pr + 2 * pd) :=
                mul_nonneg hkP_nn (by linarith only [hpy_nn, hpr_nn, hpd_nn])
              linarith only [hpk, hnn]
            · rcases le_or_gt (2 * (-xu)) yu with hbig | hsm
              · have habs : |xu| ≤ |xu + yu| := by
                  rw [abs_of_neg hxn, abs_of_nonneg (by linarith only [hxn, hbig])]
                  linarith only [hbig]
                have hpk : xu ^ k ≤ (xu + yu) ^ k := by
                  calc xu ^ k ≤ |xu ^ k| := le_abs_self _
                    _ = |xu| ^ k := abs_pow _ _
                    _ ≤ |xu + yu| ^ k := pow_le_pow_left₀ (abs_nonneg _) habs k
                    _ = (xu + yu) ^ k := by rw [abs_of_nonneg (by linarith only [hxn, hbig])]
                have hnn : 0 ≤ ((k : ℝ) * P) * (py + 10 * pr + 2 * pd) :=
                  mul_nonneg hkP_nn (by linarith only [hpy_nn, hpr_nn, hpd_nn])
                linarith only [hpk, hnn]
              · have hp := hpow6 (xu + yu) xu hxy6 hx6
                have habs_y : |(xu + yu) - xu| = yu := by
                  rw [show xu + yu - xu = yu by ring, abs_of_nonneg hyp]
                rw [habs_y] at hp
                have hyle : yu ≤ 10 * pr + 2 * pd := by linarith only [hsm, hx_ge]
                exact ((neg_le_abs _).trans hp).trans
                  (mul_le_mul_of_nonneg_left (by linarith only [hyle, hpy_nn]) hkP_nn)
        rcases le_or_gt 0 ru with hrp | hrn
        · have hcf_nn : 0 ≤ 10 * ru / (1 - xu) + 2 :=
            add_nonneg (div_nonneg (mul_nonneg (by norm_num) hrp) hu_pos.le) zero_le_two
          have hcf_le : 10 * ru / (1 - xu) + 2 ≤ 22 / δ := (le_abs_self _).trans hfac_bd
          have h1 : -(10 * ru / (1 - xu) + 2) * ((xu + yu) ^ k - xu ^ k) =
              (10 * ru / (1 - xu) + 2) * (-((xu + yu) ^ k - xu ^ k)) := by ring
          rw [h1]
          rcases le_or_gt 0 (-((xu + yu) ^ k - xu ^ k)) with hpos | hneg
          · have hm1 := mul_le_mul hcf_le hpow_neg hpos (by positivity)
            have hpr0 : pr = 0 := by rw [hpr_def]; exact max_eq_right (by linarith only [hrp])
            rw [hpr0] at hm1 ⊢
            have heq_r : (22 / δ) * (((k : ℝ) * P) * (py + 10 * 0 + 2 * pd)) =
                ((k : ℝ) * P / δ) * (22 * py + 44 * pd) := by ring
            have hnn : 0 ≤ (k : ℝ) * P / δ := by positivity
            exact hm1.trans (heq_r.trans_le (by nlinarith only [hnn, hpy_nn, hpd_nn]))
          · have hle0 : (10 * ru / (1 - xu) + 2) * (-((xu + yu) ^ k - xu ^ k)) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos hcf_nn hneg.le
            have hge0 : 0 ≤ 50 * ((k : ℝ) * P / δ) * (py + pr + pd) :=
              mul_nonneg (by positivity) hsum_nn
            linarith only [hle0, hge0]
        · have hpr_eq : pr = -ru := by rw [hpr_def]; exact max_eq_left (by linarith only [hrn])
          have hA1 : |-(10 * ru / (1 - xu)) * ((xu + yu) ^ k - xu ^ k)| ≤ 20 * (P / δ) * pr := by
            rw [abs_mul, abs_neg, abs_div, abs_of_pos hu_pos, abs_mul,
              abs_of_pos (by norm_num : (0 : ℝ) < 10), abs_of_neg hrn, ← hpr_eq]
            have hd : |(xu + yu) ^ k - xu ^ k| ≤ 2 * P :=
              (abs_sub _ _).trans (by linarith only [hpow_bd _ hxy6, hpow_bd xu hx6])
            have hdiv : 10 * pr / (1 - xu) ≤ 10 * pr / δ :=
              div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hpr_nn) hδ0 hu_ge
            exact (mul_le_mul hdiv hd (abs_nonneg _)
              (div_nonneg (mul_nonneg (by norm_num) hpr_nn) hδ0.le)).trans_eq (by ring)
          have hA2 : -2 * ((xu + yu) ^ k - xu ^ k) ≤
              2 * ((k : ℝ) * P) * (py + 10 * pr + 2 * pd) := by linarith only [hpow_neg]
          have hPe : P / δ ≤ (k : ℝ) * P / δ :=
            div_le_div_of_nonneg_right (le_mul_of_one_le_left hP_nn hk1) hδ0.le
          have hP_e : (k : ℝ) * P ≤ (k : ℝ) * P / δ :=
            (le_div_iff₀ hδ0).mpr (mul_le_of_le_one_right hkP_nn hδ1.le)
          have sA1 : -(10 * ru / (1 - xu)) * ((xu + yu) ^ k - xu ^ k) ≤
              20 * ((k : ℝ) * P / δ) * pr :=
            ((le_abs_self _).trans hA1).trans (by nlinarith only [hPe, hpr_nn])
          have sA2 : -2 * ((xu + yu) ^ k - xu ^ k) ≤
              2 * ((k : ℝ) * P / δ) * (py + 10 * pr + 2 * pd) :=
            hA2.trans (by nlinarith only [hP_e, hpy_nn, hpr_nn, hpd_nn])
          have hnn : 0 ≤ (k : ℝ) * P / δ := by positivity
          rw [show -(10 * ru / (1 - xu) + 2) * ((xu + yu) ^ k - xu ^ k) =
            -(10 * ru / (1 - xu)) * ((xu + yu) ^ k - xu ^ k) +
              -2 * ((xu + yu) ^ k - xu ^ k) by ring]
          exact (add_le_add sA1 sA2).trans (by nlinarith only [hpy_nn, hpr_nn, hpd_nn, hnn])
      have h3b : -(5 * ((1 - xu + yu) * ru / (1 - xu) ^ 2) + 6 + yu / (1 - xu)) *
          (xu ^ k - (xu - 2 * ru) ^ k) ≤ 200 * ((k : ℝ) * P / δ ^ 2) * (py + pr + pd) := by
        obtain ⟨B, hB_def⟩ : ∃ B : ℝ,
            B = 5 * ((1 - xu + yu) * ru / (1 - xu) ^ 2) + 6 + yu / (1 - xu) := ⟨_, rfl⟩
        rw [← hB_def]
        have hδ2_δ : δ ^ 2 ≤ δ := by
          simpa using pow_le_pow_of_le_one hδ0.le hδ1.le (by omega : 1 ≤ 2)
        have hB_bd : |B| ≤ 50 / δ ^ 2 := by
          rw [hB_def]
          have h1 : |5 * ((1 - xu + yu) * ru / (1 - xu) ^ 2)| ≤ 40 / δ ^ 2 := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5), abs_div,
              abs_of_pos (sq_pos_of_pos hu_pos), abs_mul]
            have h1_4 : |1 - xu + yu| ≤ 4 :=
              abs_le.mpr ⟨by linarith only [hu_pos, huy0], by linarith only [hux0, huy1]⟩
            have hn : |1 - xu + yu| * |ru| ≤ 8 :=
              (mul_le_mul h1_4 hr2 (abs_nonneg _) (by norm_num)).trans_eq (by ring)
            have hd := div_le_div₀ (by norm_num) hn (sq_pos_of_pos hδ0)
              (pow_le_pow_left₀ hδ0.le hu_ge 2)
            exact (mul_le_mul_of_nonneg_left hd (by norm_num)).trans_eq (by ring)
          have h2 : |yu / (1 - xu)| ≤ 2 / δ ^ 2 := by
            rw [abs_div, abs_of_pos hu_pos]
            have hy2 : |yu| ≤ 2 := abs_le.mpr ⟨by linarith only [huy0], by linarith only [huy1]⟩
            have h1' := div_le_div₀ (by norm_num) hy2 hδ0 hu_ge
            have h2' := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2)
              (sq_pos_of_pos hδ0) hδ2_δ
            exact h1'.trans h2'
          have h6 : |(6 : ℝ)| ≤ 8 / δ ^ 2 := by
            rw [show |(6 : ℝ)| = 6 by norm_num]
            calc (6 : ℝ) ≤ 8 * 1 := by norm_num
              _ ≤ 8 * (1 / δ ^ 2) := mul_le_mul_of_nonneg_left (he1.trans he2) (by norm_num)
              _ = 8 / δ ^ 2 := by ring
          exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (le_refl _))).trans
            ((add_le_add (add_le_add h1 h6) h2).trans_eq (by ring))
        have hnn_kP : 0 ≤ (k : ℝ) * P / δ ^ 2 := by positivity
        rcases lt_or_ge ru 0 with hrn | hrp
        · have hpr_eq : pr = -ru := by rw [hpr_def]; exact max_eq_left (by linarith only [hrn])
          have hd : |xu ^ k - (xu - 2 * ru) ^ k| ≤ 2 * ((k : ℝ) * P) * pr := by
            have hp := hpow6 xu (xu - 2 * ru) hx6 hxr6
            have habs_2r : |xu - (xu - 2 * ru)| = 2 * pr := by
              rw [show xu - (xu - 2 * ru) = 2 * ru by ring, abs_mul, abs_of_pos two_pos,
                abs_of_neg hrn, ← hpr_eq]
            rw [habs_2r] at hp; linarith only [hp]
          have hab : |-B * (xu ^ k - (xu - 2 * ru) ^ k)| ≤
              100 * ((k : ℝ) * P / δ ^ 2) * pr := by
            rw [abs_mul, abs_neg]
            exact (mul_le_mul hB_bd hd (abs_nonneg _) (by positivity)).trans_eq (by ring)
          exact ((le_abs_self _).trans hab).trans
            (by nlinarith only [hnn_kP, hpy_nn, hpr_nn, hpd_nn])
        · have hB_neg : -B ≤ (12 / δ ^ 2) * py := by
            rw [hB_def]
            have h1 : -(yu / (1 - xu)) ≤ (1 / δ ^ 2) * py := by
              have s1 : -yu / (1 - xu) ≤ py / (1 - xu) :=
                div_le_div_of_nonneg_right (by linarith only [hy_ge]) hu_pos.le
              have s2 : py / (1 - xu) ≤ py / δ := div_le_div_of_nonneg_left hpy_nn hδ0 hu_ge
              have s3 : py / δ ≤ py / δ ^ 2 :=
                div_le_div_of_nonneg_left hpy_nn (sq_pos_of_pos hδ0) hδ2_δ
              rw [show -(yu / (1 - xu)) = -yu / (1 - xu) by ring,
                show (1 / δ ^ 2) * py = py / δ ^ 2 by ring]
              exact (s1.trans s2).trans s3
            have h2 : -(5 * ((1 - xu + yu) * ru / (1 - xu) ^ 2)) ≤ (10 / δ ^ 2) * py := by
              have hru2 : ru ≤ 2 := by linarith only [hur1]
              have hnum : -(1 - xu + yu) * ru ≤ 2 * py := by
                nlinarith only [hu_pos, hy_ge, hrp, hru2, hpy_nn]
              have hd : -(1 - xu + yu) * ru / (1 - xu) ^ 2 ≤ 2 * py / δ ^ 2 :=
                div_le_div₀ (mul_nonneg zero_le_two hpy_nn) hnum (sq_pos_of_pos hδ0)
                  (pow_le_pow_left₀ hδ0.le hu_ge 2)
              rw [show -(5 * ((1 - xu + yu) * ru / (1 - xu) ^ 2)) =
                5 * (-(1 - xu + yu) * ru / (1 - xu) ^ 2) by ring]
              exact (mul_le_mul_of_nonneg_left hd (by norm_num)).trans_eq (by ring)
            rw [show -(5 * ((1 - xu + yu) * ru / (1 - xu) ^ 2) + 6 + yu / (1 - xu)) =
              -(5 * ((1 - xu + yu) * ru / (1 - xu) ^ 2)) + (-(yu / (1 - xu))) - 6 by ring]
            refine (sub_le_self _ (by norm_num)).trans ((add_le_add h2 h1).trans ?_)
            calc (10 / δ ^ 2) * py + (1 / δ ^ 2) * py = 11 * (py / δ ^ 2) := by ring
              _ ≤ 12 * (py / δ ^ 2) :=
                mul_le_mul_of_nonneg_right (by norm_num) (div_nonneg hpy_nn (sq_nonneg δ))
              _ = (12 / δ ^ 2) * py := by ring
          rcases le_or_gt 0 (xu ^ k - (xu - 2 * ru) ^ k) with hdn | hdg
          · have hd2 : xu ^ k - (xu - 2 * ru) ^ k ≤ 2 * P :=
              (le_abs_self _).trans
                ((abs_sub _ _).trans (by linarith only [hpow_bd xu hx6, hpow_bd _ hxr6]))
            rcases le_or_gt 0 B with hBp | hBn
            · have hle0 : -B * (xu ^ k - (xu - 2 * ru) ^ k) ≤ 0 :=
                mul_nonpos_of_nonpos_of_nonneg (by linarith only [hBp]) hdn
              have hge0 : 0 ≤ 200 * ((k : ℝ) * P / δ ^ 2) * (py + pr + pd) :=
                mul_nonneg (by positivity) hsum_nn
              linarith only [hle0, hge0]
            · have h1 : -B * (xu ^ k - (xu - 2 * ru) ^ k) ≤ (12 / δ ^ 2 * py) * (2 * P) :=
                mul_le_mul hB_neg hd2 hdn (mul_nonneg (by positivity) hpy_nn)
              have heq_r : (12 / δ ^ 2 * py) * (2 * P) = 24 * (P / δ ^ 2) * py := by ring
              have hPe2 : P / δ ^ 2 ≤ (k : ℝ) * P / δ ^ 2 :=
                div_le_div_of_nonneg_right (le_mul_of_one_le_left hP_nn hk1) (sq_pos_of_pos hδ0).le
              exact h1.trans (heq_r.trans_le
                (by nlinarith only [hPe2, hnn_kP, hpy_nn, hpr_nn, hpd_nn]))
          · have hru_lt : 4 * ru ≤ pd := by
              by_contra! hbig
              have hxu_ge_r : ru ≤ xu := by linarith only [hbig, hpd_eq]
              have h2 : (xu - 2 * ru) ^ k ≤ xu ^ k := by
                have hab : |xu - 2 * ru| ≤ |xu| := by
                  rw [abs_of_nonneg (a := xu) (by linarith only [hrp, hxu_ge_r]), abs_le]
                  exact ⟨by linarith only [hxu_ge_r], by linarith only [hrp]⟩
                calc (xu - 2 * ru) ^ k ≤ |(xu - 2 * ru) ^ k| := le_abs_self _
                  _ = |xu - 2 * ru| ^ k := abs_pow _ _
                  _ ≤ |xu| ^ k := pow_le_pow_left₀ (abs_nonneg _) hab k
                  _ = xu ^ k := by rw [abs_of_nonneg (by linarith only [hrp, hxu_ge_r])]
              linarith only [hdg, h2]
            have hd : |xu ^ k - (xu - 2 * ru) ^ k| ≤ 2 * ((k : ℝ) * P) * ru := by
              have hp := hpow6 xu (xu - 2 * ru) hx6 hxr6
              have habs_2r : |xu - (xu - 2 * ru)| = 2 * ru := by
                rw [show xu - (xu - 2 * ru) = 2 * ru by ring, abs_mul, abs_of_pos two_pos,
                  abs_of_nonneg hrp]
              rw [habs_2r] at hp; linarith only [hp]
            have hab : |-B * (xu ^ k - (xu - 2 * ru) ^ k)| ≤
                25 * ((k : ℝ) * P / δ ^ 2) * pd := by
              rw [abs_mul, abs_neg]
              have h1 := mul_le_mul hB_bd hd (abs_nonneg _) (by positivity)
              have heq_r : (50 / δ ^ 2) * (2 * ((k : ℝ) * P) * ru) =
                  25 * ((k : ℝ) * P / δ ^ 2) * (4 * ru) := by ring
              have hnn25 : 0 ≤ 25 * ((k : ℝ) * P / δ ^ 2) := by positivity
              exact h1.trans (heq_r.trans_le (mul_le_mul_of_nonneg_left hru_lt hnn25))
            exact ((le_abs_self _).trans hab).trans
              (by nlinarith only [hnn_kP, hpy_nn, hpr_nn, hpd_nn])
      have hcomb : -(F0 - 5 * F2) ≤ 20 * M₀ * (py + pr + pd) := by
        have s3a : -(10 * ru / (1 - xu) + 2) * ((xu + yu) ^ k - xu ^ k) ≤
            (50 / 40) * M₀ * (py + pr + pd) :=
          h3a.trans (by nlinarith only [hP_le_M1, hpy_nn, hpr_nn, hpd_nn])
        have s3b : -(5 * ((1 - xu + yu) * ru / (1 - xu) ^ 2) + 6 + yu / (1 - xu)) *
            (xu ^ k - (xu - 2 * ru) ^ k) ≤ 5 * M₀ * (py + pr + pd) :=
          h3b.trans (by nlinarith only [hP_le_M, hpy_nn, hpr_nn, hpd_nn])
        have s3c : 5 * ((xu - 2 * ru) ^ k - (3 * ru) ^ k) ≤ (5 / 40) * M₀ * pd :=
          h3c.trans (by nlinarith only [hP_le_M0, hpd_nn])
        rw [show -(F0 - 5 * F2) =
          -(10 * ru / (1 - xu) + 2) * ((xu + yu) ^ k - xu ^ k) +
          (-(5 * ((1 - xu + yu) * ru / (1 - xu) ^ 2) + 6 + yu / (1 - xu)) *
            (xu ^ k - (xu - 2 * ru) ^ k)) +
          5 * ((xu - 2 * ru) ^ k - (3 * ru) ^ k) by rw [hdiff_id]; ring]
        exact (add_le_add (add_le_add s3a s3b) s3c).trans
          (by nlinarith only [hpy_nn, hpr_nn, hpd_nn, hM0_nn])
      have h2pd : 0 ≤ 2 * pd := by linarith only [hpd_nn]
      have : -2 * pd * (F0 - 5 * F2) = 2 * pd * (-(F0 - 5 * F2)) := by ring
      rw [this]; exact (mul_le_mul_of_nonneg_left hcomb h2pd).trans_eq (by ring)
  have hAM : 4 * py * (py + pr + pd) + 4 * pr * (pr + pd) + 40 * pd * (py + pr + pd) ≤
      200 * (py ^ 2 + pr ^ 2 + pd ^ 2) := by
    nlinarith only [sq_nonneg (py - pr), sq_nonneg (py - pd), sq_nonneg (pr - pd),
      sq_nonneg py, sq_nonneg pr, sq_nonneg pd]
  have hsum_T : -2 * py * F1 + -2 * pr * F2 + -2 * pd * (F0 - 5 * F2) ≤
      M₀ * (4 * py * (py + pr + pd) + 4 * pr * (pr + pd) + 40 * pd * (py + pr + pd)) :=
    (add_le_add (add_le_add hT1 hT2) hT3).trans_eq (by ring)
  exact hsum_T.trans ((mul_le_mul_of_nonneg_left hAM hM0_nn).trans_eq (by ring))

/-- All five exact invariants of ODE `(12)` on `[0, hamMaxTime k ε)` (`k ≥ 1`, `0 < ε ≤ 1 / 8`):
`0 ≤ x`, `0 ≤ y`, `0 ≤ r`, `5 * r ≤ x`, and `x + y < 1`. -/
theorem hamMaxSol_invariants {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε0 : 0 < ε) (hε_le : ε ≤ 1 / 8)
    {s : ℝ} (hs : s ∈ Set.Ico 0 (hamMaxTime k ε)) :
    let y := hamMaxSol k ε
    0 ≤ y s 0 ∧ 0 ≤ y s 1 ∧ 0 ≤ y s 2 ∧ 5 * y s 2 ≤ y s 0 ∧ y s 0 + y s 1 < 1 := by
  set y := hamMaxSol k ε
  obtain ⟨δ, hδ_def⟩ : ∃ δ : ℝ, δ = ε / 3 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ_def]; positivity
  have hmem : ∀ u ∈ Set.Ico 0 (hamMaxTime k ε), (u, y u) ∈ hamODEDomain ε :=
    fun u hu ↦ hamMaxSol_mem_domain hε0 hε_le hu
  have hderiv : ∀ u ∈ Set.Ioo 0 (hamMaxTime k ε), ∀ j : Fin 3,
      HasDerivAt (fun v ↦ y v j) (hamODEField k j (u, y u)) u :=
    fun u hu j ↦ hamMaxSol_hasDerivAt hε0 hε_le hu j
  have hy0 : ∀ j : Fin 3, y 0 j = 0 := hamMaxSol_zero hε0 hε_le
  have hcont_i : ∀ (j : Fin 3) (t : ℝ), t ∈ Set.Ico 0 (hamMaxTime k ε) →
      ContinuousOn (fun u ↦ y u j) (Set.Icc 0 t) := fun j t ht ↦
    (hamMaxSol_continuousOn hε0 hε_le j).mono (Set.Icc_subset_Ico_right ht.2)
  have hxy_lt1 : ∀ t ∈ Set.Ico 0 (hamMaxTime k ε), y t 0 + y t 1 < 1 := fun t ht ↦ by
    obtain ⟨P, hP_def⟩ : ∃ P : ℝ, P = (6 : ℝ) ^ k := ⟨_, rfl⟩
    have hP_nn : 0 ≤ P := by rw [hP_def]; positivity
    set C := 4 * ((k : ℝ) * P) + 2 * (P / δ)
    have hsum_id : ∀ u ∈ Set.Ico 0 (hamMaxTime k ε),
        hamODEField k 0 (u, y u) + hamODEField k 1 (u, y u) =
          2 * (1 - (y u 0 + y u 1) ^ k) +
            (1 - y u 0 - y u 1) / (1 - y u 0) * ((y u 0) ^ k - (y u 0 - 2 * y u 2) ^ k) := by
      intro u hu
      have hu_pos : 0 < 1 - y u 0 :=
        lt_of_lt_of_le hδ0 (by rw [hδ_def]; linarith [(hmem u hu).2.2.2.1])
      rw [hamODEField_zero, hamODEField_one]; field_simp [hu_pos.ne']; ring
    have hbound_A : ∀ u ∈ Set.Ico 0 (hamMaxTime k ε),
        |hamODEField k 0 (u, y u) + hamODEField k 1 (u, y u)| ≤ C * |1 - y u 0 - y u 1| := by
      intro u hu
      rcases hmem u hu with ⟨_, _, hux0, hux1, huy0, huy1, hur0, hur1⟩
      have hu_ge : δ ≤ 1 - y u 0 := by rw [hδ_def]; linarith
      have hu_pos : 0 < 1 - y u 0 := lt_of_lt_of_le hδ0 hu_ge
      have hpow6 : ∀ z : ℝ, |z| ≤ 6 → |z ^ k| ≤ P := fun z hz ↦ by
        rw [hP_def, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg z) hz k
      have hz6 : |y u 0 + y u 1| ≤ 6 := abs_le.mpr ⟨by linarith, by linarith⟩
      have h1 : |2 * (1 - (y u 0 + y u 1) ^ k)| ≤ 2 * ((k : ℝ) * P) * |1 - y u 0 - y u 1| := by
        rw [abs_mul, abs_of_pos two_pos]
        have hp := ham_abs_pow_sub_pow_le (a := 1) (b := y u 0 + y u 1) (M := 6) (k := k)
          (by norm_num) (by norm_num) hz6
        rw [one_pow, show |1 - (y u 0 + y u 1)| = |1 - y u 0 - y u 1| from by ring_nf] at hp
        have h6 : (6 : ℝ) ^ (k - 1) ≤ P :=
          hP_def ▸ pow_le_pow_right₀ (by norm_num) (Nat.sub_le k 1)
        have hp' := hp.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h6 (Nat.cast_nonneg k)) (abs_nonneg _))
        linarith
      have h2 : |(1 - y u 0 - y u 1) / (1 - y u 0) * ((y u 0) ^ k - (y u 0 - 2 * y u 2) ^ k)| ≤
          2 * (P / δ) * |1 - y u 0 - y u 1| := by
        have hx6 : |y u 0| ≤ 6 := abs_le.mpr ⟨by linarith, by linarith⟩
        have hxr6 : |y u 0 - 2 * y u 2| ≤ 6 := abs_le.mpr ⟨by linarith, by linarith⟩
        have hd : |(y u 0) ^ k - (y u 0 - 2 * y u 2) ^ k| ≤ 2 * P :=
          (abs_sub _ _).trans (by linarith [hpow6 _ hx6, hpow6 _ hxr6])
        rw [abs_mul, abs_div, abs_of_pos hu_pos]
        have hdiv : |1 - y u 0 - y u 1| / (1 - y u 0) ≤ |1 - y u 0 - y u 1| / δ :=
          div_le_div_of_nonneg_left (abs_nonneg _) hδ0 hu_ge
        exact (mul_le_mul hdiv hd (abs_nonneg _) (by positivity)).trans_eq (by ring)
      rw [hsum_id u hu]
      refine (abs_add_le _ _).trans ?_
      have hkP_nn : 0 ≤ (k : ℝ) * P := by positivity
      dsimp [C]; nlinarith only [h1, h2, hkP_nn, abs_nonneg (1 - y u 0 - y u 1)]
    have hsub_deriv : ∀ w ∈ Set.Ioo 0 (hamMaxTime k ε),
        HasDerivAt (fun v ↦ 1 - y v 0 - y v 1)
          (-(hamODEField k 0 (w, y w) + hamODEField k 1 (w, y w))) w := fun w hw ↦
      (((hasDerivAt_const w (1 : ℝ)).sub (hderiv w hw 0)).sub
        (hderiv w hw 1)).congr_deriv (by ring)
    have hnn_all : ∀ u ∈ Set.Icc 0 t, 0 ≤ 1 - y u 0 - y u 1 := fun u hu ↦
      nonneg_of_deriv_ge_neg_mul (f := fun w ↦ 1 - y w 0 - y w 1)
        (f' := fun w ↦ -(hamODEField k 0 (w, y w) + hamODEField k 1 (w, y w))) (C := -C) hu.1
        ((continuousOn_const.sub (hcont_i 0 u ⟨hu.1, lt_of_le_of_lt hu.2 ht.2⟩)).sub
          (hcont_i 1 u ⟨hu.1, lt_of_le_of_lt hu.2 ht.2⟩))
        (fun w (hw : w ∈ Set.Ioo 0 u) ↦
          hsub_deriv w ⟨hw.1, lt_trans (lt_of_lt_of_le hw.2 hu.2) ht.2⟩)
        (fun w (hw : w ∈ Set.Ioo 0 u) hneg ↦ by
          have hb := hbound_A w ⟨hw.1.le, lt_trans (lt_of_lt_of_le hw.2 hu.2) ht.2⟩
          rw [abs_of_neg hneg] at hb
          have h1 := (le_abs_self _).trans hb
          rw [show C * -(1 - y w 0 - y w 1) = -C * (1 - y w 0 - y w 1) by ring] at h1
          linarith only [h1])
        (by rw [hy0 0, hy0 1]; norm_num)
    let g : ℝ → ℝ := fun u ↦ 1 - Real.exp (C * u) * (1 - y u 0 - y u 1)
    have hg_cont : ContinuousOn g (Set.Icc 0 t) :=
      continuousOn_const.sub <|
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
          ((continuousOn_const.sub (hcont_i 0 t ht)).sub (hcont_i 1 t ht))
    have hg_deriv : ∀ u ∈ Set.Ioo 0 t, HasDerivAt g
        (-(Real.exp (C * u) * (C * (1 - y u 0 - y u 1) -
          (hamODEField k 0 (u, y u) + hamODEField k 1 (u, y u))))) u := fun u hu ↦ by
      have hexp_d : HasDerivAt (fun v ↦ Real.exp (C * v)) (Real.exp (C * u) * C) u :=
        ((Real.hasDerivAt_exp (C * u)).comp u ((hasDerivAt_id' u).const_mul C)).congr_deriv
          (by ring)
      exact ((hasDerivAt_const u (1 : ℝ)).sub
        (hexp_d.mul (hsub_deriv u ⟨hu.1, lt_trans hu.2 ht.2⟩))).congr_deriv (by ring)
    have hg_le : g t ≤ 0 :=
      nonpos_of_deriv_nonpos ht.1 hg_cont hg_deriv
        (fun u (hu : u ∈ Set.Ioo 0 t) ↦ by
          have hb := hbound_A u ⟨hu.1.le, lt_trans hu.2 ht.2⟩
          rw [abs_of_nonneg (hnn_all u ⟨hu.1.le, hu.2.le⟩)] at hb
          have h1 := (le_abs_self _).trans hb
          have hexp : 0 < Real.exp (C * u) := Real.exp_pos _
          nlinarith only [h1, hexp])
        (by dsimp [g]; rw [hy0 0, hy0 1]; norm_num)
    have hexp : 0 < Real.exp (C * t) := Real.exp_pos _
    dsimp [g] at hg_le; nlinarith only [hg_le, hexp]
  let C_E := 200 * (40 * ((k : ℝ) * (6 : ℝ) ^ k / (ε / 3) ^ 2) + 40)
  let E : ℝ → ℝ := fun u ↦ (max (-y u 1) 0) ^ 2 + (max (-y u 2) 0) ^ 2 +
    (max (-(y u 0 - 5 * y u 2)) 0) ^ 2
  let E' : ℝ → ℝ := fun u ↦ -2 * max (-y u 1) 0 * hamODEField k 1 (u, y u) +
    -2 * max (-y u 2) 0 * hamODEField k 2 (u, y u) +
    -2 * max (-(y u 0 - 5 * y u 2)) 0 *
      (hamODEField k 0 (u, y u) - 5 * hamODEField k 2 (u, y u))
  have hneg_sq_cont : Continuous (fun a : ℝ ↦ (max (-a) 0) ^ 2) :=
    (continuous_id.neg.max continuous_const).pow 2
  have hE_cont : ContinuousOn E (Set.Icc 0 s) :=
    ((hneg_sq_cont.comp_continuousOn (hcont_i 1 s hs)).add
      (hneg_sq_cont.comp_continuousOn (hcont_i 2 s hs))).add
      (hneg_sq_cont.comp_continuousOn
        ((hcont_i 0 s hs).sub (continuousOn_const.mul (hcont_i 2 s hs))))
  have hE_deriv : ∀ u ∈ Set.Ioo 0 s, HasDerivAt E (E' u) u := fun u hu ↦ by
    have hu' : u ∈ Set.Ioo 0 (hamMaxTime k ε) := ⟨hu.1, lt_trans hu.2 hs.2⟩
    have d0 := hderiv u hu' 0; have d1 := hderiv u hu' 1; have d2 := hderiv u hu' 2
    exact ((hasDerivAt_negPart_sq d1).add (hasDerivAt_negPart_sq d2)).add
      (hasDerivAt_negPart_sq (d0.sub (d2.const_mul 5)))
  have hE_zero : E s ≤ 0 := by
    let F : ℝ → ℝ := fun u ↦ Real.exp (-C_E * u) * E u
    have hF_cont : ContinuousOn F (Set.Icc 0 s) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hE_cont
    have hF_deriv : ∀ u ∈ Set.Ioo 0 s,
        HasDerivAt F (Real.exp (-C_E * u) * (E' u - C_E * E u)) u := fun u hu ↦ by
      have hexp_d : HasDerivAt (fun v ↦ Real.exp (-C_E * v)) (Real.exp (-C_E * u) * (-C_E)) u :=
        ((Real.hasDerivAt_exp (-C_E * u)).comp u
          ((hasDerivAt_id' u).const_mul (-C_E))).congr_deriv (by ring)
      exact (hexp_d.mul (hE_deriv u hu)).congr_deriv (by ring)
    have hFs := nonpos_of_deriv_nonpos hs.1 hF_cont hF_deriv
      (fun u (hu : u ∈ Set.Ioo 0 s) ↦ by
        have hu_ico : u ∈ Set.Ico 0 (hamMaxTime k ε) := ⟨hu.1.le, lt_trans hu.2 hs.2⟩
        have hg : E' u ≤ C_E * E u :=
          hamE_gronwall_algebraic hk hε0 hε_le (hmem u hu_ico) (hxy_lt1 u hu_ico)
        have hexp : 0 < Real.exp (-C_E * u) := Real.exp_pos _
        nlinarith only [hg, hexp])
      (by dsimp [F, E]; rw [hy0 0, hy0 1, hy0 2]; norm_num)
    have hexp : 0 < Real.exp (-C_E * s) := Real.exp_pos _
    dsimp [F] at hFs; nlinarith only [hFs, hexp]
  dsimp [E] at hE_zero
  have hsq1 : (max (-y s 1) 0) ^ 2 = 0 := by
    linarith only [hE_zero, sq_nonneg (max (-y s 1) 0), sq_nonneg (max (-y s 2) 0),
      sq_nonneg (max (-(y s 0 - 5 * y s 2)) 0)]
  have hsq2 : (max (-y s 2) 0) ^ 2 = 0 := by
    linarith only [hE_zero, sq_nonneg (max (-y s 1) 0), sq_nonneg (max (-y s 2) 0),
      sq_nonneg (max (-(y s 0 - 5 * y s 2)) 0)]
  have hsq3 : (max (-(y s 0 - 5 * y s 2)) 0) ^ 2 = 0 := by
    linarith only [hE_zero, sq_nonneg (max (-y s 1) 0), sq_nonneg (max (-y s 2) 0),
      sq_nonneg (max (-(y s 0 - 5 * y s 2)) 0)]
  have hy_nn : 0 ≤ y s 1 := by
    have h0 : max (-y s 1) 0 = 0 := sq_eq_zero_iff.mp hsq1
    linarith [le_max_left (-y s 1) 0]
  have hr_nn : 0 ≤ y s 2 := by
    have h0 : max (-y s 2) 0 = 0 := sq_eq_zero_iff.mp hsq2
    linarith [le_max_left (-y s 2) 0]
  have h5r : 5 * y s 2 ≤ y s 0 := by
    have h0 : max (-(y s 0 - 5 * y s 2)) 0 = 0 := sq_eq_zero_iff.mp hsq3
    linarith [le_max_left (-(y s 0 - 5 * y s 2)) 0]
  exact ⟨by linarith, hy_nn, hr_nn, h5r, hxy_lt1 s hs⟩

end MaximalODEInvariants

end Papers.arxiv_2302_13330
