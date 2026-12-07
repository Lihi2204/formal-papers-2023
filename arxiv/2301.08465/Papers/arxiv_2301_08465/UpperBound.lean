module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Colin Tang, "Hinged-rulers fold in
   $2-\Theta(\frac{1}{2^{n/4}})$", arXiv:2301.08465 (v2), https://arxiv.org/abs/2301.08465v2.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_08465.Basic
public import Papers.arxiv_2301_08465.Reduction
public import Papers.arxiv_2301_08465.DensityOperator

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponentially Improved Upper Bound for Hinged-Ruler Folding

Formalizes the random-walk fringe-concentration upper bound for the one-dimensional hinged-ruler
folding problem under standard Lean axioms: iterated density concentration bounds, fringe mass
estimates and total union bound strictly below `1`, equivalence between the iterated density
evolution and the bidirectional random walk from a uniform midpoint position, and the resulting
upper bounds on `stepCover` and `fit`.

## Main declarations

- `Papers.arxiv_2301_08465.densityIter`: iterated application of `stepDensity` along a finite
  tuple of step lengths.
- `Papers.arxiv_2301_08465.densityIter_two_mul_le`: concentration bound after `2 * t` steps when
  adjacent pairs sum above `1`.
- `Papers.arxiv_2301_08465.fringeSet`, `Papers.arxiv_2301_08465.fringeMass`: boundary fringe
  subsets of `[-1, 1]` and their total density mass.
- `Papers.arxiv_2301_08465.stepProb`, `Papers.arxiv_2301_08465.fwdEnd`,
  `Papers.arxiv_2301_08465.fwdPrefixPos`, `Papers.arxiv_2301_08465.fwdWeight`: random-walk
  transition probabilities, endpoint, prefix positions, and path weights.
- `Papers.arxiv_2301_08465.integral_sum_fwdWeight_mul`: expectation identity equating the random
  walk endpoint distribution with `densityIter`.
- `Papers.arxiv_2301_08465.stepCover_four_mul_le_of_adj`: `stepCover a ≤ 2 - 1 / (2^(m+3) - 7)`
  for reduced sequences of length `4 * m`.
- `Papers.arxiv_2301_08465.fit_four_mul_le`: `fit (4 * m) ≤ 2 - 1 / (2^(m+3) - 7)`.
- `Papers.arxiv_2301_08465.fit_le_upper_general`: general upper bound on `fit n` for all `n`.

## Source correspondence

Formalizes Theorem 1 (, `stepcover.tex:89-91`) and its proof
(`stepcover.tex:99-165, 221`) of Colin Tang (`arXiv:2301.08465v2`). Because the tight two-step
concentration bound yields a total fringe mass at most `1 / 2 < 1`, the probabilistic existence
step succeeds directly without a compactness perturbation.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_08465

open MeasureTheory

/-! ### Iterated density and concentration bounds -/

/-- Iterated application of `stepDensity` along a finite sequence of step lengths `b`. -/
noncomputable def densityIter (q : ℝ → ℝ) : ∀ {k : ℕ}, (Fin k → ℝ) → ℝ → ℝ
  | 0, _ => q
  | _ + 1, b => densityIter (stepDensity q (b 0)) (Fin.tail b)

@[simp]
theorem densityIter_zero (q : ℝ → ℝ) (b : Fin 0 → ℝ) : densityIter q b = q := by
  simp only [densityIter]

@[simp]
theorem densityIter_succ {k : ℕ} (q : ℝ → ℝ) (b : Fin (k + 1) → ℝ) :
    densityIter q b = densityIter (stepDensity q (b 0)) (Fin.tail b) := by
  simp only [densityIter]

private lemma fin_tail_snoc {k : ℕ} (b : Fin (k + 1) → ℝ) (c : ℝ) :
    Fin.tail (Fin.snoc (α := fun _ ↦ ℝ) b c) = Fin.snoc (α := fun _ ↦ ℝ) (Fin.tail b) c := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · change Fin.snoc (α := fun _ ↦ ℝ) b c (Fin.last (k + 1)) =
      Fin.snoc (α := fun _ ↦ ℝ) (Fin.tail b) c (Fin.last k)
    rw [Fin.snoc_last, Fin.snoc_last]
  · change Fin.snoc (α := fun _ ↦ ℝ) b c j.castSucc.succ =
      Fin.snoc (α := fun _ ↦ ℝ) (Fin.tail b) c j.castSucc
    rw [Fin.snoc_castSucc, ← Fin.castSucc_succ, Fin.snoc_castSucc]
    rfl

/-- Appending one step length at the end applies one more `stepDensity` on the outside. -/
theorem densityIter_snoc {k : ℕ} (q : ℝ → ℝ) (b : Fin k → ℝ) (c : ℝ) :
    densityIter q (Fin.snoc (α := fun _ ↦ ℝ) b c) = stepDensity (densityIter q b) c := by
  induction k generalizing q with
  | zero =>
    have h0 : Fin.snoc (α := fun _ ↦ ℝ) b c (Fin.last 0) = c :=
      Fin.snoc_last (α := fun _ ↦ ℝ) c b
    have htail : Fin.tail (Fin.snoc (α := fun _ ↦ ℝ) b c) = b := Subsingleton.elim _ _
    rw [densityIter_succ]
    change densityIter (stepDensity q (Fin.snoc (α := fun _ ↦ ℝ) b c (Fin.last 0))) _ = _
    rw [h0, htail, densityIter_zero, densityIter_zero]
  | succ k ih =>
    have h0 : Fin.snoc (α := fun _ ↦ ℝ) b c (Fin.castSucc (0 : Fin (k + 1))) = b 0 :=
      Fin.snoc_castSucc (α := fun _ ↦ ℝ) c b 0
    rw [densityIter_succ]
    change densityIter
      (stepDensity q (Fin.snoc (α := fun _ ↦ ℝ) b c (Fin.castSucc (0 : Fin (k + 1))))) _ = _
    rw [h0, fin_tail_snoc, ih (stepDensity q (b 0)), densityIter_succ]

private lemma unitCube_tail {k : ℕ} {b : Fin (k + 1) → ℝ} (hb : b ∈ unitCube (k + 1)) :
    Fin.tail b ∈ unitCube k :=
  mem_unitCube_iff.mpr fun i ↦ mem_unitCube_iff.mp hb i.succ

private noncomputable def takeSteps {n : ℕ} (b : Fin n → ℝ) (j : ℕ) : Fin j → ℝ :=
  fun r ↦ if h : (r : ℕ) < n then b ⟨r, h⟩ else 0

private lemma unitCube_takeSteps {n : ℕ} {b : Fin n → ℝ} (hb : b ∈ unitCube n) (j : ℕ) :
    takeSteps b j ∈ unitCube j := by
  rw [mem_unitCube_iff]; intro r; dsimp only [takeSteps]
  split_ifs with h
  · exact mem_unitCube_iff.mp hb ⟨r, h⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- Nonnegativity of `densityIter` on `[-1, 1]` when `q` is nonnegative on `[-1, 1]`. -/
theorem densityIter_nonneg_on_Icc {k : ℕ} {q : ℝ → ℝ} {b : Fin k → ℝ}
    (hq : ∀ y ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ q y) (hb : b ∈ unitCube k) :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ densityIter q b x := by
  induction k generalizing q with
  | zero => intro x hx; rw [densityIter_zero]; exact hq x hx
  | succ k ih =>
    intro x hx; rw [densityIter_succ]
    exact ih (fun y _ ↦ stepDensity_nonneg hq (mem_unitCube_iff.mp hb 0) y)
      (unitCube_tail hb) x hx

/-- Global nonnegativity of `densityIter` when `q` is nonnegative everywhere. -/
theorem densityIter_nonneg {k : ℕ} {q : ℝ → ℝ} {b : Fin k → ℝ}
    (hq : ∀ y : ℝ, 0 ≤ q y) (hb : b ∈ unitCube k) (x : ℝ) :
    0 ≤ densityIter q b x := by
  induction k generalizing q with
  | zero => rw [densityIter_zero]; exact hq x
  | succ k ih =>
    rw [densityIter_succ]
    exact ih (fun y ↦ stepDensity_nonneg (fun z _ ↦ hq z) (mem_unitCube_iff.mp hb 0) y)
      (unitCube_tail hb)

/-- Measurability of `densityIter`. -/
theorem measurable_densityIter {k : ℕ} {q : ℝ → ℝ} (hq : Measurable q) (b : Fin k → ℝ) :
    Measurable (densityIter q b) := by
  induction k generalizing q with
  | zero => rw [densityIter_zero]; exact hq
  | succ k ih => rw [densityIter_succ]; exact ih (measurable_stepDensity hq (b 0)) (Fin.tail b)

private lemma abs_stepDensity_le {q : ℝ → ℝ} {C : ℝ} (hC : ∀ x, |q x| ≤ C) (a x : ℝ) :
    |stepDensity q a x| ≤ 2 * C := by
  have hC0 : 0 ≤ C := (abs_nonneg (q 0)).trans (hC 0)
  have hm : |gammaMinus q a x| ≤ C := by
    rw [gammaMinus_apply]; split_ifs
    · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; linarith [hC (x + a)]
    · exact hC (x + a)
    · simpa only [abs_zero] using hC0
  have hp : |gammaPlus q a x| ≤ C := by
    rw [gammaPlus_apply]; split_ifs
    · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; linarith [hC (x - a)]
    · exact hC (x - a)
    · simpa only [abs_zero] using hC0
  rw [stepDensity_apply]; exact (abs_add_le _ _).trans (by linarith)

/-- Global boundedness of `densityIter` when `q` is globally bounded. -/
theorem densityIter_bounded {k : ℕ} {q : ℝ → ℝ} (hqb : ∃ C, ∀ x, |q x| ≤ C) (b : Fin k → ℝ) :
    ∃ B, ∀ x, |densityIter q b x| ≤ B := by
  induction k generalizing q with
  | zero => simpa [densityIter_zero] using hqb
  | succ k ih =>
    rcases hqb with ⟨C, hC⟩; rw [densityIter_succ]
    exact ih ⟨2 * C, fun x ↦ abs_stepDensity_le hC (b 0) x⟩ (Fin.tail b)

private lemma two_step_density_bounds {k : ℕ} {q : ℝ → ℝ} {b : Fin (k + 2) → ℝ} {M : ℝ}
    (hb : b ∈ unitCube (k + 2)) (hsum0 : 1 < b 0 + Fin.tail b 0) (hM : 0 ≤ M)
    (hq : ∀ y ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ q y ∧ q y ≤ M) :
    ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      0 ≤ stepDensity (stepDensity q (b 0)) (Fin.tail b 0) y ∧
        stepDensity (stepDensity q (b 0)) (Fin.tail b 0) y ≤ 2 * M := fun y _ ↦
  ⟨stepDensity_nonneg
      (fun z _ ↦ stepDensity_nonneg (fun w hw ↦ (hq w hw).1) (mem_unitCube_iff.mp hb 0) z)
      (mem_unitCube_iff.mp (unitCube_tail hb) 0) y,
    stepDensity_two_le_bound (mem_unitCube_iff.mp hb 0)
      (mem_unitCube_iff.mp (unitCube_tail hb) 0) hsum0 hM hq y⟩

/-- Concentration bound after `2 * t` steps when paired entries sum strictly above `1`. -/
theorem densityIter_two_mul_le {t : ℕ} {q : ℝ → ℝ} {b : Fin (2 * t) → ℝ} {M : ℝ}
    (hb : b ∈ unitCube (2 * t))
    (hpair : ∀ j : Fin t, 1 < b ⟨2 * (j : ℕ), by omega⟩ + b ⟨2 * (j : ℕ) + 1, by omega⟩)
    (hM : 0 ≤ M) (hq : ∀ y ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ q y ∧ q y ≤ M)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    densityIter q b x ≤ (2 : ℝ) ^ t * M := by
  induction t generalizing q M with
  | zero => rw [densityIter_zero, pow_zero, one_mul]; exact (hq x hx).2
  | succ t ih =>
    have hsum0 : 1 < b 0 + Fin.tail b 0 := by simpa [Fin.tail] using hpair 0
    have hpair' : ∀ j : Fin t,
        1 < Fin.tail (Fin.tail b) ⟨2 * (j : ℕ), (by omega : 2 * (j : ℕ) < 2 * t)⟩ +
          Fin.tail (Fin.tail b) ⟨2 * (j : ℕ) + 1, (by omega : 2 * (j : ℕ) + 1 < 2 * t)⟩ :=
      fun j ↦ by simpa [Fin.tail, Nat.mul_add] using hpair j.succ
    have hle := ih (unitCube_tail (unitCube_tail hb)) hpair' (mul_nonneg zero_le_two hM)
      (two_step_density_bounds hb hsum0 hM hq)
    rw [densityIter_succ, densityIter_succ]
    exact hle.trans_eq (by ring)

/-- Concentration bound after `2 * t + 1` steps when the first `t` pairs sum above `1`. -/
theorem densityIter_two_mul_add_one_le {t : ℕ} {q : ℝ → ℝ} {b : Fin (2 * t + 1) → ℝ} {M : ℝ}
    (hb : b ∈ unitCube (2 * t + 1))
    (hpair : ∀ j : Fin t, 1 < b ⟨2 * (j : ℕ), by omega⟩ + b ⟨2 * (j : ℕ) + 1, by omega⟩)
    (hM : 0 ≤ M) (hq : ∀ y ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ q y ∧ q y ≤ M) (x : ℝ) :
    densityIter q b x ≤ (2 : ℝ) ^ (t + 1) * M := by
  induction t generalizing q M with
  | zero =>
    rw [densityIter_succ, densityIter_zero]
    exact (stepDensity_le_two_mul_bound (mem_unitCube_iff.mp hb 0) hM hq x).trans_eq (by ring)
  | succ t ih =>
    have hsum0 : 1 < b 0 + Fin.tail b 0 := by simpa [Fin.tail] using hpair 0
    have hpair' : ∀ j : Fin t,
        1 < Fin.tail (Fin.tail b) ⟨2 * (j : ℕ), (by omega : 2 * (j : ℕ) < 2 * t + 1)⟩ +
          Fin.tail (Fin.tail b) ⟨2 * (j : ℕ) + 1, (by omega : 2 * (j : ℕ) + 1 < 2 * t + 1)⟩ :=
      fun j ↦ by simpa [Fin.tail, Nat.mul_add] using hpair j.succ
    have hle := ih (unitCube_tail (unitCube_tail hb)) hpair' (mul_nonneg zero_le_two hM)
      (two_step_density_bounds hb hsum0 hM hq)
    rw [densityIter_succ, densityIter_succ]
    exact hle.trans_eq (by ring)

/-! ### Fringe mass and union bound -/

/-- The left and right boundary fringe intervals of `[-1, 1]` of width `ε / 2` each. -/
noncomputable def fringeSet (ε : ℝ) : Set ℝ :=
  Set.Ico (-1 : ℝ) (-1 + ε / 2) ∪ Set.Ioc (1 - ε / 2) 1

theorem fringeSet_def (ε : ℝ) :
    fringeSet ε = Set.Ico (-1 : ℝ) (-1 + ε / 2) ∪ Set.Ioc (1 - ε / 2) 1 := by
  simp only [fringeSet]

@[simp]
theorem mem_fringeSet_iff {ε x : ℝ} :
    x ∈ fringeSet ε ↔ (-1 ≤ x ∧ x < -1 + ε / 2) ∨ (1 - ε / 2 < x ∧ x ≤ 1) := by
  simp [fringeSet, Set.mem_Ico, Set.mem_Ioc]

/-- Total density mass in the left and right boundary fringes of width `ε / 2`. -/
noncomputable def fringeMass (q : ℝ → ℝ) (ε : ℝ) : ℝ :=
  (∫ x in (-1 : ℝ)..(-1 + ε / 2), q x) + ∫ x in (1 - ε / 2)..1, q x

theorem fringeMass_def (q : ℝ → ℝ) (ε : ℝ) :
    fringeMass q ε = (∫ x in (-1 : ℝ)..(-1 + ε / 2), q x) + ∫ x in (1 - ε / 2)..1, q x := by
  simp only [fringeMass]

theorem fringeMass_apply (q : ℝ → ℝ) (ε : ℝ) :
    fringeMass q ε = (∫ x in (-1 : ℝ)..(-1 + ε / 2), q x) + ∫ x in (1 - ε / 2)..1, q x := by
  simp only [fringeMass]

private lemma intervalIntegrable_of_meas_bdd {g : ℝ → ℝ} (hg : Measurable g)
    {B : ℝ} (hB : ∀ x, |g x| ≤ B) (u v : ℝ) : IntervalIntegrable g volume u v :=
  (intervalIntegrable_const (c := B)).mono_fun hg.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ by
      simpa only [Real.norm_eq_abs] using (hB x).trans (le_abs_self B))

/-- Expressing `fringeMass` as an integral of the fringe indicator against `q` on `[-1, 1]`. -/
theorem fringeMass_eq_integral_indicator {q : ℝ → ℝ} {ε : ℝ} (hε0 : 0 ≤ ε) (hε2 : ε ≤ 2)
    (hq : Measurable q) (hqb : ∃ C, ∀ x, |q x| ≤ C) :
    fringeMass q ε =
      ∫ y in (-1 : ℝ)..1, (fringeSet ε).indicator (fun _ ↦ (1 : ℝ)) y * q y := by
  classical
  rcases hqb with ⟨C, hC⟩
  let ind : ℝ → ℝ := (fringeSet ε).indicator (fun _ ↦ (1 : ℝ))
  let g : ℝ → ℝ := fun y ↦ ind y * q y
  have hS : MeasurableSet (fringeSet ε) := by
    rw [fringeSet_def]; exact measurableSet_Ico.union measurableSet_Ioc
  have hg_bdd : ∀ y, |g y| ≤ C := fun y ↦ by
    dsimp only [g, ind]; rw [Set.indicator_apply]; split_ifs
    · simpa using hC y
    · simpa using (abs_nonneg (q 0)).trans (hC 0)
  have hg_int : ∀ u v, IntervalIntegrable g volume u v :=
    fun u v ↦ intervalIntegrable_of_meas_bdd ((measurable_const.indicator hS).mul hq) hg_bdd u v
  have hsplit : (∫ y in (-1 : ℝ)..1, g y) = (∫ y in (-1 : ℝ)..(-1 + ε / 2), g y) +
      ((∫ y in (-1 + ε / 2)..(1 - ε / 2), g y) + ∫ y in (1 - ε / 2)..1, g y) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hg_int (-1 + ε / 2) (1 - ε / 2))
      (hg_int (1 - ε / 2) 1), intervalIntegral.integral_add_adjacent_intervals
      (hg_int (-1) (-1 + ε / 2)) (hg_int (-1 + ε / 2) 1)]
  have h1 : (∫ y in (-1 : ℝ)..(-1 + ε / 2), g y) = ∫ y in (-1 : ℝ)..(-1 + ε / 2), q y :=
    intervalIntegral.integral_congr_Ioo_of_le (by linarith) fun y hy ↦ by
      simp [g, ind, mem_fringeSet_iff.mpr (Or.inl ⟨hy.1.le, hy.2⟩)]
  have h2 : (∫ y in (-1 + ε / 2)..(1 - ε / 2), g y) = 0 := by
    have heq : (∫ y in (-1 + ε / 2)..(1 - ε / 2), g y) =
        ∫ _ in (-1 + ε / 2)..(1 - ε / 2), (0 : ℝ) :=
      intervalIntegral.integral_congr_Ioo_of_le (by linarith) fun y hy ↦ by
        have hnot : y ∉ fringeSet ε := by
          rw [mem_fringeSet_iff]; rintro (⟨_, hlt⟩ | ⟨hgt, _⟩) <;> linarith [hy.1, hy.2]
        simp [g, ind, hnot]
    rw [heq, intervalIntegral.integral_zero]
  have h3 : (∫ y in (1 - ε / 2)..1, g y) = ∫ y in (1 - ε / 2)..1, q y :=
    intervalIntegral.integral_congr_Ioo_of_le (by linarith) fun y hy ↦ by
      simp [g, ind, mem_fringeSet_iff.mpr (Or.inr ⟨hy.1, hy.2.le⟩)]
  rw [hsplit, h1, h2, h3, zero_add, fringeMass_apply]

/-- Pointwise bound `0 ≤ q ≤ M` on `[-1, 1]` implies `fringeMass q ε ≤ M * ε`. -/
theorem fringeMass_le_mul {q : ℝ → ℝ} {ε M : ℝ} (hε0 : 0 ≤ ε) (hε2 : ε ≤ 2)
    (hq : Measurable q) (hqb : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ q x ∧ q x ≤ M) :
    fringeMass q ε ≤ M * ε := by
  have hM0 : 0 ≤ M := (hqb 0 ⟨by norm_num, by norm_num⟩).1.trans
    (hqb 0 ⟨by norm_num, by norm_num⟩).2
  let q' : ℝ → ℝ := (Set.Icc (-1 : ℝ) 1).indicator q
  have hq'_bdd : ∀ x, |q' x| ≤ M := fun x ↦ by
    dsimp only [q']; rw [Set.indicator_apply]; split_ifs with hx
    · rw [abs_of_nonneg (hqb x hx).1]; exact (hqb x hx).2
    · simpa using hM0
  have hq'_int : ∀ u v, IntervalIntegrable q' volume u v :=
    fun u v ↦ intervalIntegrable_of_meas_bdd (hq.indicator measurableSet_Icc) hq'_bdd u v
  have hint_sub : ∀ {u v : ℝ}, -1 ≤ u → u ≤ v → v ≤ 1 →
      (∫ x in u..v, q x) ≤ (v - u) * M := fun {u v} hu huv hv ↦ by
    have heq : (∫ x in u..v, q x) = ∫ x in u..v, q' x :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [Set.uIcc_of_le huv] at hx
        simp [q', Set.mem_Icc.mpr ⟨hu.trans hx.1, hx.2.trans hv⟩]
    rw [heq]
    have hle := intervalIntegral.integral_mono_on huv (hq'_int u v) intervalIntegrable_const
      fun x hx ↦ by
        have hx' : x ∈ Set.Icc (-1 : ℝ) 1 := ⟨hu.trans hx.1, hx.2.trans hv⟩
        dsimp only [q']; rw [Set.indicator_of_mem hx']; exact (hqb x hx').2
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle; exact hle
  have h1 := hint_sub (u := -1) (v := -1 + ε / 2) le_rfl (by linarith) (by linarith)
  have h2 := hint_sub (u := 1 - ε / 2) (v := 1) (by linarith) (by linarith) le_rfl
  rw [fringeMass_apply]; linarith

private noncomputable def eps (m : ℕ) : ℝ := 1 / ((2 : ℝ) ^ (m + 3) - 7)

private lemma two_pow_add_three_ge (m : ℕ) : (8 : ℝ) ≤ (2 : ℝ) ^ (m + 3) := by
  have h : (2 : ℝ) ^ 3 ≤ (2 : ℝ) ^ (m + 3) := by gcongr <;> [norm_num; omega]
  norm_num at h; exact h

private lemma eps_pos (m : ℕ) : 0 < eps m :=
  one_div_pos.mpr (by linarith [two_pow_add_three_ge m])

private lemma eps_le_two {m : ℕ} (hm : 1 ≤ m) : eps m ≤ 2 := by
  have h1 : (16 : ℝ) ≤ (2 : ℝ) ^ (m + 3) := by
    have hpow : (2 : ℝ) ^ 4 ≤ (2 : ℝ) ^ (m + 3) := by gcongr <;> [norm_num; omega]
    norm_num at hpow; exact hpow
  dsimp only [eps]; rw [div_le_iff₀ (by linarith)]; linarith

private def bR (m : ℕ) (a : Fin (4 * m) → ℝ) : Fin (2 * m) → ℝ :=
  fun i ↦ a ⟨2 * m + i, by omega⟩

private def bL (m : ℕ) (a : Fin (4 * m) → ℝ) : Fin (2 * m) → ℝ :=
  fun i ↦ a ⟨2 * m - 1 - i, by omega⟩

private lemma bR_mem_unitCube {m : ℕ} {a : Fin (4 * m) → ℝ} (ha : a ∈ unitCube (4 * m)) :
    bR m a ∈ unitCube (2 * m) :=
  mem_unitCube_iff.mpr fun i ↦ mem_unitCube_iff.mp ha ⟨2 * m + i, by omega⟩

private lemma bL_mem_unitCube {m : ℕ} {a : Fin (4 * m) → ℝ} (ha : a ∈ unitCube (4 * m)) :
    bL m a ∈ unitCube (2 * m) :=
  mem_unitCube_iff.mpr fun i ↦ mem_unitCube_iff.mp ha ⟨2 * m - 1 - i, by omega⟩

private lemma bR_adj_gt_one {m : ℕ} {a : Fin (4 * m) → ℝ}
    (hadj : ∀ i : Fin (4 * m), ∀ hi : (i : ℕ) + 1 < 4 * m, 1 < a i + a ⟨(i : ℕ) + 1, hi⟩)
    (i : Fin (2 * m)) (hi : (i : ℕ) + 1 < 2 * m) :
    1 < bR m a i + bR m a ⟨(i : ℕ) + 1, hi⟩ := by
  have hidx : 2 * m + (i : ℕ) + 1 < 4 * m := by omega
  simpa [bR, Nat.add_assoc] using hadj ⟨2 * m + i, by omega⟩ hidx

private lemma bL_adj_gt_one {m : ℕ} {a : Fin (4 * m) → ℝ}
    (hadj : ∀ i : Fin (4 * m), ∀ hi : (i : ℕ) + 1 < 4 * m, 1 < a i + a ⟨(i : ℕ) + 1, hi⟩)
    (i : Fin (2 * m)) (hi : (i : ℕ) + 1 < 2 * m) :
    1 < bL m a i + bL m a ⟨(i : ℕ) + 1, hi⟩ := by
  let idx : Fin (4 * m) := ⟨2 * m - 1 - ((i : ℕ) + 1), by omega⟩
  have hidx : (idx : ℕ) + 1 < 4 * m := by dsimp [idx]; omega
  have h := hadj idx hidx
  have heq : (⟨(idx : ℕ) + 1, hidx⟩ : Fin (4 * m)) = ⟨2 * m - 1 - i, by omega⟩ :=
    Fin.ext (by dsimp [idx]; omega)
  rw [heq, add_comm] at h; exact h

private lemma fringeMass_prefix_sum_le {m : ℕ} (hm : 1 ≤ m)
    {b : Fin (2 * m) → ℝ} (hb : b ∈ unitCube (2 * m))
    (hadj : ∀ i : Fin (2 * m), ∀ hi : (i : ℕ) + 1 < 2 * m, 1 < b i + b ⟨(i : ℕ) + 1, hi⟩) :
    ∀ k : ℕ, k ≤ m →
      (∑ j ∈ Finset.Icc 1 (2 * k),
        fringeMass (densityIter (fun _ ↦ (1 / 2 : ℝ)) (takeSteps b j)) (eps m)) ≤
        ((2 : ℝ) ^ (k + 1) - 2) * eps m := by
  intro k hk
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hk_le : k ≤ m := Nat.le_of_succ_le hk
    have hsplit : Finset.Icc 1 (2 * (k + 1)) =
        insert (2 * k + 2) (insert (2 * k + 1) (Finset.Icc 1 (2 * k))) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have hq0 : ∀ y ∈ Set.Icc (-1 : ℝ) 1, (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 / 2 :=
      fun _ _ ↦ ⟨by norm_num, le_rfl⟩
    have hpair_take : ∀ t l : ℕ, ∀ htl : 2 * t ≤ l, l ≤ 2 * m → ∀ j : Fin t,
        1 < takeSteps b l ⟨2 * (j : ℕ), by omega⟩ +
          takeSteps b l ⟨2 * (j : ℕ) + 1, by omega⟩ := fun t l htl hl j ↦ by
      have h1 : 2 * (j : ℕ) < 2 * m := by omega
      have h2 : 2 * (j : ℕ) + 1 < 2 * m := by omega
      simpa [takeSteps, h1, h2] using hadj ⟨2 * (j : ℕ), h1⟩ h2
    have hf1 : fringeMass (densityIter (fun _ ↦ (1 / 2 : ℝ)) (takeSteps b (2 * k + 1)))
        (eps m) ≤ (2 : ℝ) ^ k * eps m :=
      fringeMass_le_mul (eps_pos m).le (eps_le_two hm)
        (measurable_densityIter measurable_const _) fun x _ ↦
        ⟨densityIter_nonneg (fun _ ↦ by norm_num) (unitCube_takeSteps hb _) x,
          (densityIter_two_mul_add_one_le (t := k) (unitCube_takeSteps hb _)
            (hpair_take k (2 * k + 1) (by omega) (by omega)) (by norm_num) hq0 x).trans_eq
            (by ring)⟩
    have hf2 : fringeMass (densityIter (fun _ ↦ (1 / 2 : ℝ)) (takeSteps b (2 * k + 2)))
        (eps m) ≤ (2 : ℝ) ^ k * eps m := by
      change fringeMass (densityIter (fun _ ↦ (1 / 2 : ℝ)) (takeSteps b (2 * (k + 1))))
        (eps m) ≤ (2 : ℝ) ^ k * eps m
      exact fringeMass_le_mul (eps_pos m).le (eps_le_two hm)
        (measurable_densityIter measurable_const _) fun x hx ↦
        ⟨densityIter_nonneg (fun _ ↦ by norm_num) (unitCube_takeSteps hb _) x,
          (densityIter_two_mul_le (t := k + 1) (unitCube_takeSteps hb _)
            (hpair_take (k + 1) (2 * (k + 1)) (by omega) (by omega))
            (by norm_num) hq0 hx).trans_eq (by ring)⟩
    have hih := ih hk_le
    have hpow : (2 : ℝ) ^ (k + 1 + 1) = 2 * (2 : ℝ) ^ (k + 1) := by ring
    have hpow' : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by ring
    calc
      fringeMass (densityIter (fun _ ↦ (1 / 2 : ℝ)) (takeSteps b (2 * k + 2))) (eps m) +
          (fringeMass (densityIter (fun _ ↦ (1 / 2 : ℝ)) (takeSteps b (2 * k + 1))) (eps m) +
            ∑ j ∈ Finset.Icc 1 (2 * k),
              fringeMass (densityIter (fun _ ↦ (1 / 2 : ℝ)) (takeSteps b j)) (eps m))
        ≤ (2 : ℝ) ^ k * eps m + ((2 : ℝ) ^ k * eps m + ((2 : ℝ) ^ (k + 1) - 2) * eps m) := by
          linarith
      _ = ((2 : ℝ) ^ (k + 1 + 1) - 2) * eps m := by rw [hpow, hpow']; ring

private lemma total_fringe_sum_lt_one {m : ℕ} (hm : 1 ≤ m) {a : Fin (4 * m) → ℝ}
    (ha : a ∈ unitCube (4 * m))
    (hadj : ∀ i : Fin (4 * m), ∀ hi : (i : ℕ) + 1 < 4 * m, 1 < a i + a ⟨(i : ℕ) + 1, hi⟩) :
    fringeMass (fun _ ↦ (1 / 2 : ℝ)) (eps m) +
      (∑ j ∈ Finset.Icc 1 (2 * m),
        fringeMass (densityIter (fun _ ↦ (1 / 2 : ℝ)) (takeSteps (bR m a) j)) (eps m)) +
      (∑ j ∈ Finset.Icc 1 (2 * m),
        fringeMass (densityIter (fun _ ↦ (1 / 2 : ℝ)) (takeSteps (bL m a) j)) (eps m)) < 1 := by
  have hf0 : fringeMass (fun _ ↦ (1 / 2 : ℝ)) (eps m) ≤ (1 / 2 : ℝ) * eps m :=
    fringeMass_le_mul (eps_pos m).le (eps_le_two hm) measurable_const
      fun _ _ ↦ ⟨by norm_num, le_rfl⟩
  have hfR := fringeMass_prefix_sum_le hm (bR_mem_unitCube ha) (bR_adj_gt_one hadj) m le_rfl
  have hfL := fringeMass_prefix_sum_le hm (bL_mem_unitCube ha) (bL_adj_gt_one hadj) m le_rfl
  have heps_eq : ((2 : ℝ) ^ (m + 3) - 7) * eps m = 1 := by
    have hne : (2 : ℝ) ^ (m + 3) - 7 ≠ 0 := by linarith [two_pow_add_three_ge m]
    dsimp only [eps]; field_simp [hne]
  have hpow : (2 : ℝ) ^ (m + 3) = 4 * (2 : ℝ) ^ (m + 1) := by ring
  calc
    fringeMass (fun _ ↦ (1 / 2 : ℝ)) (eps m) +
        (∑ j ∈ Finset.Icc 1 (2 * m),
          fringeMass (densityIter (fun _ ↦ (1 / 2 : ℝ)) (takeSteps (bR m a) j)) (eps m)) +
        (∑ j ∈ Finset.Icc 1 (2 * m),
          fringeMass (densityIter (fun _ ↦ (1 / 2 : ℝ)) (takeSteps (bL m a) j)) (eps m))
      ≤ (1 / 2 : ℝ) * eps m + ((2 : ℝ) ^ (m + 1) - 2) * eps m +
          ((2 : ℝ) ^ (m + 1) - 2) * eps m := by linarith
    _ = (1 / 2 : ℝ) * (((2 : ℝ) ^ (m + 3) - 7) * eps m) := by rw [hpow]; ring
    _ = 1 / 2 := by rw [heps_eq, mul_one]
    _ < 1 := by norm_num

/-! ### Random walk and existence of bounded folding -/

/-- Transition probability of taking signed step `u * a` from position `x`. -/
noncomputable def stepProb (a : ℝ) (u : ℤˣ) (x : ℝ) : ℝ :=
  if u = 1 then stepProbPlus a x else stepProbMinus a x

theorem stepProb_def (a : ℝ) (u : ℤˣ) (x : ℝ) :
    stepProb a u x = if u = 1 then stepProbPlus a x else stepProbMinus a x := by
  simp only [stepProb]

theorem stepProb_apply (a : ℝ) (u : ℤˣ) (x : ℝ) :
    stepProb a u x = if u = 1 then stepProbPlus a x else stepProbMinus a x := by
  simp only [stepProb]

@[simp]
theorem stepProb_one (a x : ℝ) : stepProb a 1 x = stepProbPlus a x := by simp [stepProb]

@[simp]
theorem stepProb_neg_one (a x : ℝ) : stepProb a (-1) x = stepProbMinus a x := by
  have h : (-1 : ℤˣ) ≠ 1 := by decide
  simp [stepProb, h]

/-- The signed-step probability `stepProb a u x` is nonnegative. -/
theorem stepProb_nonneg (a : ℝ) (u : ℤˣ) (x : ℝ) : 0 ≤ stepProb a u x := by
  rw [stepProb_apply]; split_ifs
  · exact stepProbPlus_nonneg a x
  · exact stepProbMinus_nonneg a x

/-- The signed-step probability `stepProb a u x` is at most `1`. -/
theorem stepProb_le_one (a : ℝ) (u : ℤˣ) (x : ℝ) : stepProb a u x ≤ 1 := by
  rw [stepProb_apply]; split_ifs
  · rw [stepProbPlus_apply]; split_ifs <;> norm_num
  · rw [stepProbMinus_apply]; split_ifs <;> norm_num

/-- For fixed `a` and `u`, `stepProb a u` is Borel measurable. -/
theorem measurable_stepProb (a : ℝ) (u : ℤˣ) : Measurable (stepProb a u) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · have h : stepProb a 1 = stepProbPlus a := funext (stepProb_one a)
    rw [h]; exact measurable_stepProbPlus a
  · have h : stepProb a (-1) = stepProbMinus a := funext (stepProb_neg_one a)
    rw [h]; exact measurable_stepProbMinus a

private lemma sum_units_int (f : ℤˣ → ℝ) : ∑ u : ℤˣ, f u = f 1 + f (-1) := by
  have huniv : (Finset.univ : Finset ℤˣ) = {1, -1} := by ext u; simp [Int.units_eq_one_or u]
  rw [huniv, Finset.sum_pair (by decide)]

/-- At every `x ∈ [-1, 1]` and `a ∈ [0, 1]`, the signed-step probabilities sum to `1`. -/
theorem sum_stepProb_eq_one {a x : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ∑ u : ℤˣ, stepProb a u x = 1 := by
  rw [sum_units_int, stepProb_one, stepProb_neg_one]
  exact stepProbPlus_add_stepProbMinus ha hx

private lemma mem_Icc_of_stepProb_pos {a x : ℝ} {u : ℤˣ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hpos : 0 < stepProb a u x) :
    x + ((u : ℤ) : ℝ) * a ∈ Set.Icc (-1 : ℝ) 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [stepProb_one] at hpos; simpa using add_mem_Icc_of_stepProbPlus_pos ha hpos
  · rw [stepProb_neg_one] at hpos
    simpa [sub_eq_add_neg] using sub_mem_Icc_of_stepProbMinus_pos ha hpos

/-- Endpoint of a forward random walk starting at `x₀` with steps `b` and signs `e`. -/
def fwdEnd {k : ℕ} (b : Fin k → ℝ) (x₀ : ℝ) (e : Fin k → ℤˣ) : ℝ :=
  x₀ + ∑ i : Fin k, ((e i : ℤ) : ℝ) * b i

theorem fwdEnd_def {k : ℕ} :
    @fwdEnd k = fun (b : Fin k → ℝ) (x₀ : ℝ) (e : Fin k → ℤˣ) ↦
      x₀ + ∑ i : Fin k, ((e i : ℤ) : ℝ) * b i := by
  ext b x₀ e; simp only [fwdEnd]

theorem fwdEnd_apply {k : ℕ} (b : Fin k → ℝ) (x₀ : ℝ) (e : Fin k → ℤˣ) :
    fwdEnd b x₀ e = x₀ + ∑ i : Fin k, ((e i : ℤ) : ℝ) * b i := by
  simp only [fwdEnd]

/-- Position of a forward random walk after `j` steps starting from `x₀`. -/
def fwdPrefixPos {k : ℕ} (b : Fin k → ℝ) (x₀ : ℝ) (e : Fin k → ℤˣ) (j : Fin (k + 1)) : ℝ :=
  x₀ + partialSum e b j

theorem fwdPrefixPos_def {k : ℕ} :
    @fwdPrefixPos k = fun (b : Fin k → ℝ) (x₀ : ℝ) (e : Fin k → ℤˣ) (j : Fin (k + 1)) ↦
      x₀ + partialSum e b j := by
  ext b x₀ e j; simp only [fwdPrefixPos]

theorem fwdPrefixPos_apply {k : ℕ} (b : Fin k → ℝ) (x₀ : ℝ) (e : Fin k → ℤˣ)
    (j : Fin (k + 1)) :
    fwdPrefixPos b x₀ e j = x₀ + partialSum e b j := by
  simp only [fwdPrefixPos]

/-- Probability weight of a sign path `e` in the forward random walk starting at `x₀`. -/
noncomputable def fwdWeight : ∀ {k : ℕ}, (Fin k → ℝ) → ℝ → (Fin k → ℤˣ) → ℝ
  | 0, _, _, _ => 1
  | _ + 1, b, x₀, e =>
    stepProb (b 0) (e 0) x₀ *
      fwdWeight (Fin.tail b) (x₀ + ((e 0 : ℤ) : ℝ) * b 0) (Fin.tail e)

@[simp]
theorem fwdWeight_zero (b : Fin 0 → ℝ) (x₀ : ℝ) (e : Fin 0 → ℤˣ) :
    fwdWeight b x₀ e = 1 := by simp only [fwdWeight]

@[simp]
theorem fwdWeight_succ {k : ℕ} (b : Fin (k + 1) → ℝ) (x₀ : ℝ) (e : Fin (k + 1) → ℤˣ) :
    fwdWeight b x₀ e =
      stepProb (b 0) (e 0) x₀ *
        fwdWeight (Fin.tail b) (x₀ + ((e 0 : ℤ) : ℝ) * b 0) (Fin.tail e) := by
  simp only [fwdWeight]

private def finSuccEquiv (k : ℕ) : (Fin (k + 1) → ℤˣ) ≃ ℤˣ × (Fin k → ℤˣ) where
  toFun e := (e 0, Fin.tail e)
  invFun p := Fin.cons p.1 p.2
  left_inv e := by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
  right_inv p := by ext <;> simp [Fin.tail]

private lemma sum_fin_succ_units {k : ℕ} (g : ℤˣ → (Fin k → ℤˣ) → ℝ) :
    (∑ e : Fin (k + 1) → ℤˣ, g (e 0) (Fin.tail e)) =
      ∑ u : ℤˣ, ∑ e' : Fin k → ℤˣ, g u e' := by
  change (∑ e : Fin (k + 1) → ℤˣ, g ((finSuccEquiv k e).1) ((finSuccEquiv k e).2)) = _
  rw [Fintype.sum_equiv (finSuccEquiv k) _ (fun p ↦ g p.1 p.2) (fun _ ↦ rfl),
    Fintype.sum_prod_type]

private lemma fwdEnd_cons {k : ℕ} (b : Fin (k + 1) → ℝ) (x₀ : ℝ) (e : Fin (k + 1) → ℤˣ) :
    fwdEnd b x₀ e =
      fwdEnd (Fin.tail b) (x₀ + ((e 0 : ℤ) : ℝ) * b 0) (Fin.tail e) := by
  rw [fwdEnd_apply, fwdEnd_apply, Fin.sum_univ_succ, add_assoc]; rfl

private lemma fwdPrefixPos_succ {k : ℕ} (b : Fin (k + 1) → ℝ) (x₀ : ℝ) (e : Fin (k + 1) → ℤˣ)
    (r : Fin (k + 1)) :
    fwdPrefixPos b x₀ e r.succ =
      fwdPrefixPos (Fin.tail b) (x₀ + ((e 0 : ℤ) : ℝ) * b 0) (Fin.tail e) r := by
  rw [fwdPrefixPos_apply, fwdPrefixPos_apply, partialSum_apply, partialSum_apply,
    Fin.sum_univ_succ]
  have h0 : (if ((0 : Fin (k + 1)) : ℕ) < (r.succ : ℕ) then ((e 0 : ℤ) : ℝ) * b 0 else 0) =
      ((e 0 : ℤ) : ℝ) * b 0 := by simp
  have htail : (∑ i : Fin k, if (i.succ : ℕ) < (r.succ : ℕ) then
      ((e i.succ : ℤ) : ℝ) * b i.succ else 0) =
      ∑ i : Fin k, if (i : ℕ) < (r : ℕ) then ((Fin.tail e i : ℤ) : ℝ) * Fin.tail b i else 0 :=
    Finset.sum_congr rfl fun i _ ↦ by simp [Fin.tail]
  rw [h0, htail, add_assoc]

/-- The forward random-walk path weight is nonnegative. -/
theorem fwdWeight_nonneg {k : ℕ} (b : Fin k → ℝ) (x₀ : ℝ) (e : Fin k → ℤˣ) :
    0 ≤ fwdWeight b x₀ e := by
  induction k generalizing x₀ with
  | zero => rw [fwdWeight_zero]; exact zero_le_one
  | succ k ih => rw [fwdWeight_succ]; exact mul_nonneg (stepProb_nonneg _ _ _) (ih _ _ _)

/-- The forward random-walk path weight never exceeds `1`. -/
theorem fwdWeight_le_one {k : ℕ} (b : Fin k → ℝ) (x₀ : ℝ) (e : Fin k → ℤˣ) :
    fwdWeight b x₀ e ≤ 1 := by
  induction k generalizing x₀ with
  | zero => rw [fwdWeight_zero]
  | succ k ih =>
    rw [fwdWeight_succ]
    exact (mul_le_mul_of_nonneg_right (stepProb_le_one _ _ _)
      (fwdWeight_nonneg _ _ _)).trans (by simpa using ih _ _ _)

private lemma measurable_fwdWeight {k : ℕ} (b : Fin k → ℝ) (e : Fin k → ℤˣ) :
    Measurable fun x₀ ↦ fwdWeight b x₀ e := by
  induction k with
  | zero => simp only [fwdWeight_zero]; exact measurable_const
  | succ k ih =>
    simp only [fwdWeight_succ]
    exact (measurable_stepProb _ _).mul ((ih (Fin.tail b) (Fin.tail e)).comp
      (measurable_id.add_const _))

/-- Forward random-walk path weights sum to `1` for every initial position `x₀ ∈ [-1, 1]`. -/
theorem sum_fwdWeight_eq_one {k : ℕ} {b : Fin k → ℝ} (hb : b ∈ unitCube k)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc (-1 : ℝ) 1) :
    ∑ e : Fin k → ℤˣ, fwdWeight b x₀ e = 1 := by
  induction k generalizing x₀ with
  | zero => simp [fwdWeight_zero]
  | succ k ih =>
    simp_rw [fwdWeight_succ]
    rw [sum_fin_succ_units (fun u e' ↦
      stepProb (b 0) u x₀ * fwdWeight (Fin.tail b) (x₀ + ((u : ℤ) : ℝ) * b 0) e')]
    have hterm : ∀ u : ℤˣ,
        (∑ e' : Fin k → ℤˣ, stepProb (b 0) u x₀ *
          fwdWeight (Fin.tail b) (x₀ + ((u : ℤ) : ℝ) * b 0) e') = stepProb (b 0) u x₀ := by
      intro u; rw [← Finset.mul_sum]
      rcases lt_or_ge 0 (stepProb (b 0) u x₀) with hpos | hle
      · rw [ih (unitCube_tail hb) (mem_Icc_of_stepProb_pos (mem_unitCube_iff.mp hb 0) hpos),
          mul_one]
      · rw [le_antisymm hle (stepProb_nonneg _ _ _), zero_mul]
    simp_rw [hterm]
    exact sum_stepProb_eq_one (mem_unitCube_iff.mp hb 0) hx₀

/-- Positive-weight forward paths stay inside `[-1, 1]` at every prefix step. -/
theorem fwdPrefixPos_mem_Icc_of_fwdWeight_pos {k : ℕ} {b : Fin k → ℝ} (hb : b ∈ unitCube k)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc (-1 : ℝ) 1) {e : Fin k → ℤˣ} (hpos : 0 < fwdWeight b x₀ e) :
    ∀ j : Fin (k + 1), fwdPrefixPos b x₀ e j ∈ Set.Icc (-1 : ℝ) 1 := by
  induction k generalizing x₀ with
  | zero => intro j; obtain rfl : j = 0 := Fin.eq_zero j; simpa [fwdPrefixPos_apply] using hx₀
  | succ k ih =>
    rw [fwdWeight_succ] at hpos
    have hp0 : 0 < stepProb (b 0) (e 0) x₀ := by
      by_contra h; rw [le_antisymm (not_lt.mp h) (stepProb_nonneg _ _ _), zero_mul] at hpos
      exact lt_irrefl 0 hpos
    have hpt : 0 < fwdWeight (Fin.tail b) (x₀ + ((e 0 : ℤ) : ℝ) * b 0) (Fin.tail e) := by
      by_contra h; rw [le_antisymm (not_lt.mp h) (fwdWeight_nonneg _ _ _), mul_zero] at hpos
      exact lt_irrefl 0 hpos
    have hx₁ := mem_Icc_of_stepProb_pos (mem_unitCube_iff.mp hb 0) hp0
    intro j
    refine Fin.cases (by simpa [fwdPrefixPos_apply] using hx₀) (fun r ↦ ?_) j
    rw [fwdPrefixPos_succ]
    exact ih (unitCube_tail hb) hx₁ hpt r

/-- Expectation identity relating the forward random walk to `densityIter`. -/
theorem integral_sum_fwdWeight_mul {k : ℕ} {q f : ℝ → ℝ} {b : Fin k → ℝ}
    (hb : b ∈ unitCube k) (hq : Measurable q) (hf : Measurable f)
    (hqb : ∃ C, ∀ x, |q x| ≤ C) (hfb : ∃ D, ∀ x, |f x| ≤ D) :
    (∫ x₀ in (-1 : ℝ)..1,
      (∑ e : Fin k → ℤˣ, fwdWeight b x₀ e * f (fwdEnd b x₀ e)) * q x₀) =
      ∫ y in (-1 : ℝ)..1, f y * densityIter q b y := by
  induction k generalizing q with
  | zero =>
    simp only [densityIter_zero]
    refine intervalIntegral.integral_congr fun x₀ _ ↦ ?_
    simp [fwdWeight_zero, fwdEnd_apply]
  | succ k ih =>
    rcases hqb with ⟨C, hC⟩
    rcases hfb with ⟨D, hD⟩
    rw [densityIter_succ, ← ih (unitCube_tail hb) (measurable_stepDensity hq (b 0))
      ⟨2 * C, fun x ↦ abs_stepDensity_le hC (b 0) x⟩]
    let F : ℝ → ℝ := fun x₁ ↦
      ∑ e' : Fin k → ℤˣ, fwdWeight (Fin.tail b) x₁ e' * f (fwdEnd (Fin.tail b) x₁ e')
    have hF_meas : Measurable F := Finset.measurable_sum _ fun e' _ ↦
      (measurable_fwdWeight (Fin.tail b) e').mul (hf.comp (measurable_id.add_const _))
    have hF_bdd : ∃ D', ∀ x₁, |F x₁| ≤ D' := by
      refine ⟨(Fintype.card (Fin k → ℤˣ) : ℝ) * D, fun x₁ ↦
        (Finset.abs_sum_le_sum_abs _ _).trans ?_⟩
      calc
        ∑ e' : Fin k → ℤˣ, |fwdWeight (Fin.tail b) x₁ e' * f (fwdEnd (Fin.tail b) x₁ e')|
            ≤ ∑ _e' : Fin k → ℤˣ, D := Finset.sum_le_sum fun e' _ ↦ by
              rw [abs_mul, abs_of_nonneg (fwdWeight_nonneg _ _ _)]
              exact (mul_le_mul_of_nonneg_right (fwdWeight_le_one _ _ _) (abs_nonneg _)).trans
                (by simpa using hD _)
        _ = (Fintype.card (Fin k → ℤˣ) : ℝ) * D := by simp
    rw [intervalIntegral_stepDensity_eq (mem_unitCube_iff.mp hb 0) hq hF_meas ⟨C, hC⟩ hF_bdd]
    refine intervalIntegral.integral_congr fun x₀ _ ↦ ?_
    congr 1
    have hstep : (∑ e : Fin (k + 1) → ℤˣ, fwdWeight b x₀ e * f (fwdEnd b x₀ e)) =
        ∑ u : ℤˣ, ∑ e' : Fin k → ℤˣ,
          stepProb (b 0) u x₀ * (fwdWeight (Fin.tail b) (x₀ + ((u : ℤ) : ℝ) * b 0) e' *
            f (fwdEnd (Fin.tail b) (x₀ + ((u : ℤ) : ℝ) * b 0) e')) := by
      rw [← sum_fin_succ_units]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [fwdWeight_succ, fwdEnd_cons, mul_assoc]
    rw [hstep, sum_units_int]
    simp only [← Finset.mul_sum, stepProb_one, stepProb_neg_one]
    simp [F, sub_eq_add_neg]

/-- Marginalizing a forward walk over future steps reduces prefix expectations to shorter walks. -/
theorem sum_fwdWeight_mul_prefix {k j : ℕ} (hj : j ≤ k) {b : Fin k → ℝ} (hb : b ∈ unitCube k)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc (-1 : ℝ) 1) (f : ℝ → ℝ) :
    ∑ e : Fin k → ℤˣ,
      fwdWeight b x₀ e * f (fwdPrefixPos b x₀ e ⟨j, Nat.lt_succ_of_le hj⟩) =
      ∑ e' : Fin j → ℤˣ,
        fwdWeight (fun r : Fin j ↦ b ⟨r, lt_of_lt_of_le r.isLt hj⟩) x₀ e' *
          f (fwdEnd (fun r : Fin j ↦ b ⟨r, lt_of_lt_of_le r.isLt hj⟩) x₀ e') := by
  induction k generalizing j x₀ with
  | zero => obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj; simp [fwdPrefixPos_apply, fwdEnd_apply]
  | succ k ih =>
    cases j with
    | zero =>
      have hl : (∑ e : Fin (k + 1) → ℤˣ, fwdWeight b x₀ e * f (fwdPrefixPos b x₀ e 0)) = f x₀ := by
        have hc : ∀ e : Fin (k + 1) → ℤˣ,
            fwdWeight b x₀ e * f (fwdPrefixPos b x₀ e 0) = fwdWeight b x₀ e * f x₀ :=
          fun e ↦ by simp [fwdPrefixPos_apply, partialSum_apply]
        simp_rw [hc, ← Finset.sum_mul, sum_fwdWeight_eq_one hb hx₀, one_mul]
      exact hl.trans (by simp [fwdEnd_apply])
    | succ j =>
      have hj' : j ≤ k := Nat.le_of_succ_le_succ hj
      let b' : Fin (j + 1) → ℝ := fun r ↦ b ⟨r, lt_of_lt_of_le r.isLt hj⟩
      have hb'0 : b' 0 = b 0 := congrArg b (Fin.ext (by simp))
      have hbtail : Fin.tail b' = fun r : Fin j ↦ Fin.tail b ⟨r, lt_of_lt_of_le r.isLt hj'⟩ := rfl
      have hl : (∑ e : Fin (k + 1) → ℤˣ, fwdWeight b x₀ e *
            f (fwdPrefixPos b x₀ e ⟨j + 1, Nat.lt_succ_of_le hj⟩)) =
          ∑ u : ℤˣ, ∑ e_t : Fin k → ℤˣ, stepProb (b 0) u x₀ *
            (fwdWeight (Fin.tail b) (x₀ + ((u : ℤ) : ℝ) * b 0) e_t *
              f (fwdPrefixPos (Fin.tail b) (x₀ + ((u : ℤ) : ℝ) * b 0) e_t
                ⟨j, Nat.lt_succ_of_le hj'⟩)) := by
        rw [← sum_fin_succ_units]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        have hsucc : (⟨j + 1, Nat.lt_succ_of_le hj⟩ : Fin (k + 2)) =
            (⟨j, Nat.lt_succ_of_le hj'⟩ : Fin (k + 1)).succ := rfl
        rw [fwdWeight_succ, hsucc, fwdPrefixPos_succ, mul_assoc]
      have hr : (∑ e' : Fin (j + 1) → ℤˣ, fwdWeight b' x₀ e' * f (fwdEnd b' x₀ e')) =
          ∑ u : ℤˣ, ∑ e'_t : Fin j → ℤˣ, stepProb (b 0) u x₀ *
            (fwdWeight (Fin.tail b') (x₀ + ((u : ℤ) : ℝ) * b 0) e'_t *
              f (fwdEnd (Fin.tail b') (x₀ + ((u : ℤ) : ℝ) * b 0) e'_t)) := by
        rw [← sum_fin_succ_units]
        exact Finset.sum_congr rfl fun e' _ ↦ by rw [fwdWeight_succ, fwdEnd_cons, hb'0, mul_assoc]
      rw [hl, hr]; refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      rcases lt_or_ge 0 (stepProb (b 0) u x₀) with hpos | hle
      · rw [ih hj' (unitCube_tail hb)
          (mem_Icc_of_stepProb_pos (mem_unitCube_iff.mp hb 0) hpos), hbtail]
      · rw [le_antisymm hle (stepProb_nonneg _ _ _), zero_mul, zero_mul]

private def eL (m : ℕ) (e : Fin (4 * m) → ℤˣ) : Fin (2 * m) → ℤˣ :=
  fun i ↦ -e ⟨2 * m - 1 - i, by omega⟩

private def eR (m : ℕ) (e : Fin (4 * m) → ℤˣ) : Fin (2 * m) → ℤˣ :=
  fun i ↦ e ⟨2 * m + i, by omega⟩

private def splitWalkEquiv (m : ℕ) :
    (Fin (4 * m) → ℤˣ) ≃ (Fin (2 * m) → ℤˣ) × (Fin (2 * m) → ℤˣ) where
  toFun e := (eL m e, eR m e)
  invFun p r := if hr : (r : ℕ) < 2 * m then -p.1 ⟨2 * m - 1 - r, by omega⟩
    else p.2 ⟨(r : ℕ) - 2 * m, by omega⟩
  left_inv e := by
    ext r; dsimp only; split_ifs with hr
    · have heq : (⟨2 * m - 1 - (2 * m - 1 - (r : ℕ)), by omega⟩ : Fin (4 * m)) = r :=
        Fin.ext (by dsimp; omega)
      simp [eL, heq]
    · have heq : (⟨2 * m + ((r : ℕ) - 2 * m), by omega⟩ : Fin (4 * m)) = r :=
        Fin.ext (by dsimp; omega)
      simp [eR, heq]
  right_inv p := by
    ext i
    · have hlt : 2 * m - 1 - (i : ℕ) < 2 * m := by omega
      have heq : (⟨2 * m - 1 - (2 * m - 1 - (i : ℕ)), by omega⟩ : Fin (2 * m)) = i :=
        Fin.ext (by dsimp; omega)
      simp [eL, hlt, heq]
    · simp [eR, show ¬ 2 * m + (i : ℕ) < 2 * m by omega]

private noncomputable def walkWeight {m : ℕ} (a : Fin (4 * m) → ℝ) (x₀ : ℝ)
    (e : Fin (4 * m) → ℤˣ) : ℝ :=
  fwdWeight (bL m a) x₀ (eL m e) * fwdWeight (bR m a) x₀ (eR m e)

private def walkPos {m : ℕ} (a : Fin (4 * m) → ℝ) (x₀ : ℝ)
    (e : Fin (4 * m) → ℤˣ) (i : Fin (4 * m + 1)) : ℝ :=
  x₀ + (partialSum e a i - partialSum e a ⟨2 * m, by omega⟩)

private lemma walkWeight_nonneg {m : ℕ} (a : Fin (4 * m) → ℝ) (x₀ : ℝ)
    (e : Fin (4 * m) → ℤˣ) : 0 ≤ walkWeight a x₀ e :=
  mul_nonneg (fwdWeight_nonneg _ _ _) (fwdWeight_nonneg _ _ _)

private lemma walkWeight_le_one {m : ℕ} (a : Fin (4 * m) → ℝ) (x₀ : ℝ)
    (e : Fin (4 * m) → ℤˣ) : walkWeight a x₀ e ≤ 1 :=
  (mul_le_mul_of_nonneg_right (fwdWeight_le_one _ _ _) (fwdWeight_nonneg _ _ _)).trans
    (by simpa using fwdWeight_le_one (bR m a) x₀ (eR m e))

private lemma sum_walkWeight_eq_one {m : ℕ} {a : Fin (4 * m) → ℝ} (ha : a ∈ unitCube (4 * m))
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc (-1 : ℝ) 1) :
    ∑ e : Fin (4 * m) → ℤˣ, walkWeight a x₀ e = 1 := by
  change (∑ e : Fin (4 * m) → ℤˣ,
    fwdWeight (bL m a) x₀ ((splitWalkEquiv m e).1) *
      fwdWeight (bR m a) x₀ ((splitWalkEquiv m e).2)) = 1
  rw [Fintype.sum_equiv (splitWalkEquiv m) _
    (fun p ↦ fwdWeight (bL m a) x₀ p.1 * fwdWeight (bR m a) x₀ p.2) (fun _ ↦ rfl),
    Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sum_fwdWeight_eq_one (bL_mem_unitCube ha) hx₀,
    sum_fwdWeight_eq_one (bR_mem_unitCube ha) hx₀, mul_one]

private lemma sum_four_mul_split {m : ℕ} (g : Fin (4 * m) → ℝ) :
    ∑ k : Fin (4 * m), g k =
      (∑ k : Fin (2 * m), g ⟨k, by omega⟩) + ∑ k : Fin (2 * m), g ⟨2 * m + k, by omega⟩ := by
  rw [← Equiv.sum_comp (finCongr (by omega : 2 * m + 2 * m = 4 * m)), Fin.sum_univ_add]; rfl

private lemma walkPos_mid {m : ℕ} (a : Fin (4 * m) → ℝ) (x₀ : ℝ) (e : Fin (4 * m) → ℤˣ) :
    walkPos a x₀ e ⟨2 * m, by omega⟩ = x₀ := by simp [walkPos]

private lemma walkPos_right {m : ℕ} (a : Fin (4 * m) → ℝ) (x₀ : ℝ) (e : Fin (4 * m) → ℤˣ)
    {j : ℕ} (hj : j ≤ 2 * m) :
    walkPos a x₀ e ⟨2 * m + j, by omega⟩ =
      fwdPrefixPos (bR m a) x₀ (eR m e) ⟨j, Nat.lt_succ_of_le hj⟩ := by
  rw [walkPos, fwdPrefixPos_apply,
    partialSum_sub_eq_sum e a (show (⟨2 * m, by omega⟩ : Fin (4 * m + 1)) ≤
      ⟨2 * m + j, by omega⟩ by change 2 * m ≤ 2 * m + j; omega), partialSum_apply]
  congr 1; rw [sum_four_mul_split]
  rw [Finset.sum_eq_zero (fun k _ ↦ by simp [show ¬ 2 * m ≤ (k : ℕ) by omega]), zero_add]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : (k : ℕ) < j
  · have hk' : 2 * m ≤ 2 * m + (k : ℕ) ∧ 2 * m + (k : ℕ) < 2 * m + j := by omega
    simp [hk, hk', eR, bR]
  · simp [hk]

private lemma walkPos_left {m : ℕ} (a : Fin (4 * m) → ℝ) (x₀ : ℝ) (e : Fin (4 * m) → ℤˣ)
    {j : ℕ} (hj : j ≤ 2 * m) :
    walkPos a x₀ e ⟨2 * m - j, by omega⟩ =
      fwdPrefixPos (bL m a) x₀ (eL m e) ⟨j, Nat.lt_succ_of_le hj⟩ := by
  rw [walkPos, fwdPrefixPos_apply]
  have hneg : partialSum e a ⟨2 * m - j, by omega⟩ - partialSum e a ⟨2 * m, by omega⟩ =
      -(partialSum e a ⟨2 * m, by omega⟩ - partialSum e a ⟨2 * m - j, by omega⟩) := by ring
  rw [hneg, partialSum_sub_eq_sum e a (show (⟨2 * m - j, by omega⟩ : Fin (4 * m + 1)) ≤
      ⟨2 * m, by omega⟩ by change 2 * m - j ≤ 2 * m; omega), partialSum_apply]
  congr 1; rw [← Finset.sum_neg_distrib, sum_four_mul_split]
  have hright : (∑ k : Fin (2 * m),
      -(if ((⟨2 * m - j, by omega⟩ : Fin (4 * m + 1)) : ℕ) ≤ 2 * m + (k : ℕ) ∧
          2 * m + (k : ℕ) < ((⟨2 * m, by omega⟩ : Fin (4 * m + 1)) : ℕ)
        then ((e ⟨2 * m + k, by omega⟩ : ℤ) : ℝ) * a ⟨2 * m + k, by omega⟩ else 0)) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by simp [show ¬ 2 * m + (k : ℕ) < 2 * m by omega]
  rw [hright, add_zero]
  refine Fintype.sum_equiv Fin.revPerm _
    (fun k ↦ if (k : ℕ) < j then ((eL m e k : ℤ) : ℝ) * bL m a k else 0) fun k ↦ ?_
  simp only [Fin.revPerm_apply, Fin.val_rev]
  by_cases hk : 2 * m - ((k : ℕ) + 1) < j
  · have hk' : 2 * m - j ≤ (k : ℕ) ∧ (k : ℕ) < 2 * m := by omega
    have heq : (⟨2 * m - 1 - (2 * m - ((k : ℕ) + 1)), by omega⟩ : Fin (4 * m)) = ⟨k, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    simp [hk, hk', eL, bL, heq]
  · have hk' : ¬ (2 * m - j ≤ (k : ℕ) ∧ (k : ℕ) < 2 * m) := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ (hk' h).elim),
      ite_eq_right_iff.mpr (fun h ↦ (hk h).elim), neg_zero]

private lemma walkPos_mem_Icc_of_walkWeight_pos {m : ℕ} {a : Fin (4 * m) → ℝ}
    (ha : a ∈ unitCube (4 * m)) {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc (-1 : ℝ) 1)
    {e : Fin (4 * m) → ℤˣ} (hpos : 0 < walkWeight a x₀ e) :
    ∀ i : Fin (4 * m + 1), walkPos a x₀ e i ∈ Set.Icc (-1 : ℝ) 1 := by
  have hpL : 0 < fwdWeight (bL m a) x₀ (eL m e) := by
    by_contra h; dsimp [walkWeight] at hpos
    rw [le_antisymm (not_lt.mp h) (fwdWeight_nonneg _ _ _), zero_mul] at hpos
    exact lt_irrefl 0 hpos
  have hpR : 0 < fwdWeight (bR m a) x₀ (eR m e) := by
    by_contra h; dsimp [walkWeight] at hpos
    rw [le_antisymm (not_lt.mp h) (fwdWeight_nonneg _ _ _), mul_zero] at hpos
    exact lt_irrefl 0 hpos
  have hL := fwdPrefixPos_mem_Icc_of_fwdWeight_pos (bL_mem_unitCube ha) hx₀ hpL
  have hR := fwdPrefixPos_mem_Icc_of_fwdWeight_pos (bR_mem_unitCube ha) hx₀ hpR
  intro i; rcases le_total (i : ℕ) (2 * m) with hi | hi
  · have hi_eq : i = ⟨2 * m - (2 * m - (i : ℕ)), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hi_eq, walkPos_left a x₀ e (by omega)]; exact hL ⟨2 * m - (i : ℕ), by omega⟩
  · have hi_eq : i = ⟨2 * m + ((i : ℕ) - 2 * m), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hi_eq, walkPos_right a x₀ e (by omega)]; exact hR ⟨(i : ℕ) - 2 * m, by omega⟩

private lemma intervalIntegrable_walk_sum {m : ℕ} (a : Fin (4 * m) → ℝ)
    (g : ℝ → (Fin (4 * m) → ℤˣ) → ℝ)
    (hmeas : ∀ e, Measurable fun x₀ ↦ g x₀ e) (hbdd : ∀ e x₀, |g x₀ e| ≤ 1) :
    IntervalIntegrable (fun x₀ ↦ ∑ e : Fin (4 * m) → ℤˣ, walkWeight a x₀ e * g x₀ e)
      volume (-1) 1 := by
  refine intervalIntegrable_of_meas_bdd
    (Finset.measurable_sum _ fun e _ ↦
      ((measurable_fwdWeight _ _).mul (measurable_fwdWeight _ _)).mul (hmeas e))
    (B := (Fintype.card (Fin (4 * m) → ℤˣ) : ℝ)) (fun x₀ ↦ (Finset.abs_sum_le_sum_abs _ _).trans ?_)
    (-1) 1
  calc
    ∑ e : Fin (4 * m) → ℤˣ, |walkWeight a x₀ e * g x₀ e|
        ≤ ∑ _e : Fin (4 * m) → ℤˣ, (1 : ℝ) := Finset.sum_le_sum fun e _ ↦ by
          rw [abs_mul, abs_of_nonneg (walkWeight_nonneg a x₀ e)]
          exact (mul_le_mul_of_nonneg_right (walkWeight_le_one a x₀ e) (abs_nonneg _)).trans
            (by simpa using hbdd e x₀)
    _ = (Fintype.card (Fin (4 * m) → ℤˣ) : ℝ) := by simp

private lemma intervalIntegral_sum_fin {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (u v : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume u v) :
    (∫ x in u..v, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in u..v, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    simp_rw [Finset.sum_insert his]
    have hfs : ∀ j ∈ s, IntervalIntegrable (f j) volume u v :=
      fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hadd := intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
      (IntervalIntegrable.sum s hfs)
    simp only [Finset.sum_apply] at hadd; rw [hadd, ih hfs]

private lemma sum_fin_to_Icc (N : ℕ) (f : ℕ → ℝ) :
    (∑ j : Fin N, f ((j : ℕ) + 1)) = ∑ j ∈ Finset.Icc 1 N, f j := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsplit : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [Fin.sum_univ_castSucc, hsplit, Finset.sum_insert (by simp)]
    simp only [Fin.val_last, Fin.val_castSucc]; rw [ih, add_comm]

private lemma integral_fwdPrefix_fringe {m : ℕ} (hm : 1 ≤ m) {b : Fin (2 * m) → ℝ}
    (hb : b ∈ unitCube (2 * m)) (j : Fin (2 * m))
    {ind : ℝ → ℝ} (hind_meas : Measurable ind) (hind_bdd : ∀ y, |ind y| ≤ 1)
    (hind_eq : ind = (fringeSet (eps m)).indicator (fun _ ↦ (1 : ℝ))) :
    (1 / 2 : ℝ) * (∫ x₀ in (-1 : ℝ)..1,
      ∑ e' : Fin (2 * m) → ℤˣ, fwdWeight b x₀ e' * ind (fwdPrefixPos b x₀ e' j.succ)) =
      fringeMass (densityIter (fun _ ↦ (1 / 2 : ℝ)) (takeSteps b ((j : ℕ) + 1))) (eps m) := by
  have hj : (j : ℕ) + 1 ≤ 2 * m := Nat.succ_le_of_lt j.isLt
  have hjsucc : j.succ = ⟨(j : ℕ) + 1, Nat.lt_succ_of_le hj⟩ := rfl
  have heq : (∫ x₀ in (-1 : ℝ)..1, ∑ e' : Fin (2 * m) → ℤˣ,
        fwdWeight b x₀ e' * ind (fwdPrefixPos b x₀ e' j.succ)) =
      ∫ x₀ in (-1 : ℝ)..1, (∑ e'' : Fin ((j : ℕ) + 1) → ℤˣ,
        fwdWeight (takeSteps b ((j : ℕ) + 1)) x₀ e'' *
          ind (fwdEnd (takeSteps b ((j : ℕ) + 1)) x₀ e'')) * (1 / 2 : ℝ) * 2 := by
    refine intervalIntegral.integral_congr fun x₀ hx₀ ↦ ?_
    rw [Set.uIcc_of_le (by norm_num)] at hx₀
    have hts : (fun r : Fin ((j : ℕ) + 1) ↦ b ⟨r, lt_of_lt_of_le r.isLt hj⟩) =
        takeSteps b ((j : ℕ) + 1) := by ext r; simp [takeSteps, lt_of_lt_of_le r.isLt hj]
    rw [hjsucc, sum_fwdWeight_mul_prefix hj hb hx₀ ind, hts]; ring
  have hiter_bdd := densityIter_bounded (k := (j : ℕ) + 1) (q := fun _ ↦ (1 / 2 : ℝ))
    ⟨1 / 2, fun _ ↦ by norm_num⟩ (takeSteps b ((j : ℕ) + 1))
  rw [heq, intervalIntegral.integral_mul_const,
    integral_sum_fwdWeight_mul (unitCube_takeSteps hb _) measurable_const hind_meas
      ⟨1 / 2, fun _ ↦ by norm_num⟩ ⟨1, hind_bdd⟩, hind_eq,
    ← fringeMass_eq_integral_indicator (eps_pos m).le (eps_le_two hm)
      (measurable_densityIter measurable_const _) hiter_bdd]; ring

private lemma sum_walkWeight_mul_eR {m : ℕ} {a : Fin (4 * m) → ℝ} (ha : a ∈ unitCube (4 * m))
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc (-1 : ℝ) 1) (g : (Fin (2 * m) → ℤˣ) → ℝ) :
    (∑ e : Fin (4 * m) → ℤˣ, walkWeight a x₀ e * g (eR m e)) =
      ∑ e' : Fin (2 * m) → ℤˣ, fwdWeight (bR m a) x₀ e' * g e' := by
  rw [Fintype.sum_equiv (splitWalkEquiv m) _
    (fun p ↦ fwdWeight (bL m a) x₀ p.1 * (fwdWeight (bR m a) x₀ p.2 * g p.2))
    (fun e ↦ by dsimp [walkWeight, splitWalkEquiv]; ring), Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sum_fwdWeight_eq_one (bL_mem_unitCube ha) hx₀,
    one_mul]

private lemma sum_walkWeight_mul_eL {m : ℕ} {a : Fin (4 * m) → ℝ} (ha : a ∈ unitCube (4 * m))
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc (-1 : ℝ) 1) (g : (Fin (2 * m) → ℤˣ) → ℝ) :
    (∑ e : Fin (4 * m) → ℤˣ, walkWeight a x₀ e * g (eL m e)) =
      ∑ e' : Fin (2 * m) → ℤˣ, fwdWeight (bL m a) x₀ e' * g e' := by
  rw [Fintype.sum_equiv (splitWalkEquiv m) _
    (fun p ↦ (fwdWeight (bL m a) x₀ p.1 * g p.1) * fwdWeight (bR m a) x₀ p.2)
    (fun e ↦ by dsimp [walkWeight, splitWalkEquiv]; ring), Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sum_fwdWeight_eq_one (bR_mem_unitCube ha) hx₀,
    mul_one]

private lemma exists_good_walk {m : ℕ} (hm : 1 ≤ m) {a : Fin (4 * m) → ℝ}
    (ha : a ∈ unitCube (4 * m))
    (hadj : ∀ i : Fin (4 * m), ∀ hi : (i : ℕ) + 1 < 4 * m, 1 < a i + a ⟨(i : ℕ) + 1, hi⟩) :
    ∃ x₀ ∈ Set.Icc (-1 : ℝ) 1, ∃ e : Fin (4 * m) → ℤˣ,
      0 < walkWeight a x₀ e ∧ ∀ i : Fin (4 * m + 1), walkPos a x₀ e i ∉ fringeSet (eps m) := by
  classical
  let ε : ℝ := eps m
  let ind : ℝ → ℝ := (fringeSet ε).indicator (fun _ ↦ (1 : ℝ))
  let bad : ℝ → (Fin (4 * m) → ℤˣ) → ℝ :=
    fun x₀ e ↦ if ∃ i : Fin (4 * m + 1), walkPos a x₀ e i ∈ fringeSet ε then 1 else 0
  have hS : MeasurableSet (fringeSet ε) := by
    rw [fringeSet_def]; exact measurableSet_Ico.union measurableSet_Ioc
  have hind_meas : Measurable ind := measurable_const.indicator hS
  have hind_bdd : ∀ y, |ind y| ≤ 1 := fun y ↦ by
    dsimp only [ind]; rw [Set.indicator_apply]; split_ifs <;> norm_num
  have hbad_meas : ∀ e, Measurable fun x₀ ↦ bad x₀ e := fun e ↦ by
    have heq : {x₀ : ℝ | ∃ i : Fin (4 * m + 1), walkPos a x₀ e i ∈ fringeSet ε} =
        ⋃ i : Fin (4 * m + 1), (fun x₀ ↦ walkPos a x₀ e i) ⁻¹' fringeSet ε := by ext; simp
    refine (measurable_const (a := (1 : ℝ))).ite ?_ measurable_const
    rw [heq]; exact MeasurableSet.iUnion fun i ↦ hS.preimage (measurable_id.add_const _)
  let lhsFn : ℝ → ℝ := fun x₀ ↦ ∑ e : Fin (4 * m) → ℤˣ, walkWeight a x₀ e * bad x₀ e
  have hlhs_int := intervalIntegrable_walk_sum a bad hbad_meas fun e x₀ ↦ by
    dsimp only [bad]; split_ifs <;> norm_num
  have hpt : ∀ x₀ ∈ Set.Icc (-1 : ℝ) 1,
      lhsFn x₀ ≤ (∑ e : Fin (4 * m) → ℤˣ, walkWeight a x₀ e * ind x₀) +
        (∑ j : Fin (2 * m), fun x ↦ ∑ e : Fin (4 * m) → ℤˣ,
          walkWeight a x e * ind (fwdPrefixPos (bR m a) x (eR m e) j.succ)) x₀ +
        (∑ j : Fin (2 * m), fun x ↦ ∑ e : Fin (4 * m) → ℤˣ,
          walkWeight a x e * ind (fwdPrefixPos (bL m a) x (eL m e) j.succ)) x₀ := by
    intro x₀ _
    simp only [Finset.sum_apply]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin (2 * m)))),
      Finset.sum_comm (s := (Finset.univ : Finset (Fin (2 * m)))),
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    have hbound : bad x₀ e ≤ ind x₀ +
        (∑ j : Fin (2 * m), ind (fwdPrefixPos (bR m a) x₀ (eR m e) j.succ)) +
        (∑ j : Fin (2 * m), ind (fwdPrefixPos (bL m a) x₀ (eL m e) j.succ)) := by
      have hge0 : ∀ y, 0 ≤ ind y := fun y ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y
      dsimp only [bad]; split_ifs with hbad
      · rcases hbad with ⟨i, hi⟩
        have hR_nn : 0 ≤ ∑ j : Fin (2 * m), ind (fwdPrefixPos (bR m a) x₀ (eR m e) j.succ) :=
          Finset.sum_nonneg fun _ _ ↦ hge0 _
        have hL_nn : 0 ≤ ∑ j : Fin (2 * m), ind (fwdPrefixPos (bL m a) x₀ (eL m e) j.succ) :=
          Finset.sum_nonneg fun _ _ ↦ hge0 _
        rcases lt_trichotomy (i : ℕ) (2 * m) with hlt | heq | hgt
        · let j : Fin (2 * m) := ⟨2 * m - (i : ℕ) - 1, by omega⟩
          have hi_eq : i = ⟨2 * m - ((j : ℕ) + 1), by omega⟩ := Fin.ext (by dsimp [j]; omega)
          have hj_eq : (⟨(j : ℕ) + 1, Nat.lt_succ_of_le (by omega)⟩ : Fin (2 * m + 1)) = j.succ :=
            rfl
          rw [hi_eq, walkPos_left a x₀ e (by omega), hj_eq] at hi
          have h1 : (1 : ℝ) = ind (fwdPrefixPos (bL m a) x₀ (eL m e) j.succ) := by simp [ind, hi]
          have hsingle := Finset.single_le_sum
            (f := fun r : Fin (2 * m) ↦ ind (fwdPrefixPos (bL m a) x₀ (eL m e) r.succ))
            (fun r _ ↦ hge0 _) (Finset.mem_univ j)
          linarith [hge0 x₀]
        · have hi_eq : i = ⟨2 * m, by omega⟩ := Fin.ext heq
          rw [hi_eq, walkPos_mid] at hi; have h1 : ind x₀ = 1 := by simp [ind, hi]
          linarith
        · let j : Fin (2 * m) := ⟨(i : ℕ) - 2 * m - 1, by omega⟩
          have hi_eq : i = ⟨2 * m + ((j : ℕ) + 1), by omega⟩ := Fin.ext (by dsimp [j]; omega)
          have hj_eq : (⟨(j : ℕ) + 1, Nat.lt_succ_of_le (by omega)⟩ : Fin (2 * m + 1)) = j.succ :=
            rfl
          rw [hi_eq, walkPos_right a x₀ e (by omega), hj_eq] at hi
          have h1 : (1 : ℝ) = ind (fwdPrefixPos (bR m a) x₀ (eR m e) j.succ) := by simp [ind, hi]
          have hsingle := Finset.single_le_sum
            (f := fun r : Fin (2 * m) ↦ ind (fwdPrefixPos (bR m a) x₀ (eR m e) r.succ))
            (fun r _ ↦ hge0 _) (Finset.mem_univ j)
          linarith [hge0 x₀]
      · exact add_nonneg (add_nonneg (hge0 _) (Finset.sum_nonneg fun _ _ ↦ hge0 _))
          (Finset.sum_nonneg fun _ _ ↦ hge0 _)
    calc
      walkWeight a x₀ e * bad x₀ e ≤ walkWeight a x₀ e * (ind x₀ +
          (∑ j : Fin (2 * m), ind (fwdPrefixPos (bR m a) x₀ (eR m e) j.succ)) +
          (∑ j : Fin (2 * m), ind (fwdPrefixPos (bL m a) x₀ (eL m e) j.succ))) :=
        mul_le_mul_of_nonneg_left hbound (walkWeight_nonneg a x₀ e)
      _ = _ := by simp_rw [mul_add, Finset.mul_sum]
  have hpiece0 :
      (1 / 2 : ℝ) * (∫ x₀ in (-1 : ℝ)..1, ∑ e : Fin (4 * m) → ℤˣ, walkWeight a x₀ e * ind x₀) =
        fringeMass (fun _ ↦ (1 / 2 : ℝ)) ε := by
    have heq : (∫ x₀ in (-1 : ℝ)..1, ∑ e : Fin (4 * m) → ℤˣ, walkWeight a x₀ e * ind x₀) =
        ∫ x₀ in (-1 : ℝ)..1, ind x₀ * (1 / 2 : ℝ) * 2 :=
      intervalIntegral.integral_congr fun x₀ hx₀ ↦ by
        rw [Set.uIcc_of_le (by norm_num)] at hx₀
        rw [← Finset.sum_mul, sum_walkWeight_eq_one ha hx₀]; ring
    rw [heq, intervalIntegral.integral_mul_const,
      fringeMass_eq_integral_indicator (eps_pos m).le (eps_le_two hm) measurable_const
        ⟨1 / 2, fun _ ↦ by norm_num⟩]; ring
  have hpieceR : ∀ j : Fin (2 * m),
      (1 / 2 : ℝ) * (∫ x₀ in (-1 : ℝ)..1, ∑ e : Fin (4 * m) → ℤˣ,
        walkWeight a x₀ e * ind (fwdPrefixPos (bR m a) x₀ (eR m e) j.succ)) =
      fringeMass (densityIter (fun _ ↦ (1 / 2 : ℝ)) (takeSteps (bR m a) ((j : ℕ) + 1))) ε :=
    fun j ↦ by
      have heq : (∫ x₀ in (-1 : ℝ)..1, ∑ e : Fin (4 * m) → ℤˣ,
            walkWeight a x₀ e * ind (fwdPrefixPos (bR m a) x₀ (eR m e) j.succ)) =
          ∫ x₀ in (-1 : ℝ)..1, ∑ e' : Fin (2 * m) → ℤˣ,
            fwdWeight (bR m a) x₀ e' * ind (fwdPrefixPos (bR m a) x₀ e' j.succ) :=
        intervalIntegral.integral_congr fun x₀ hx₀ ↦ by
          rw [Set.uIcc_of_le (by norm_num)] at hx₀
          exact sum_walkWeight_mul_eR ha hx₀ (fun e' ↦ ind (fwdPrefixPos (bR m a) x₀ e' j.succ))
      rw [heq]; exact integral_fwdPrefix_fringe hm (bR_mem_unitCube ha) j hind_meas hind_bdd rfl
  have hpieceL : ∀ j : Fin (2 * m),
      (1 / 2 : ℝ) * (∫ x₀ in (-1 : ℝ)..1, ∑ e : Fin (4 * m) → ℤˣ,
        walkWeight a x₀ e * ind (fwdPrefixPos (bL m a) x₀ (eL m e) j.succ)) =
      fringeMass (densityIter (fun _ ↦ (1 / 2 : ℝ)) (takeSteps (bL m a) ((j : ℕ) + 1))) ε :=
    fun j ↦ by
      have heq : (∫ x₀ in (-1 : ℝ)..1, ∑ e : Fin (4 * m) → ℤˣ,
            walkWeight a x₀ e * ind (fwdPrefixPos (bL m a) x₀ (eL m e) j.succ)) =
          ∫ x₀ in (-1 : ℝ)..1, ∑ e' : Fin (2 * m) → ℤˣ,
            fwdWeight (bL m a) x₀ e' * ind (fwdPrefixPos (bL m a) x₀ e' j.succ) :=
        intervalIntegral.integral_congr fun x₀ hx₀ ↦ by
          rw [Set.uIcc_of_le (by norm_num)] at hx₀
          exact sum_walkWeight_mul_eL ha hx₀ (fun e' ↦ ind (fwdPrefixPos (bL m a) x₀ e' j.succ))
      rw [heq]; exact integral_fwdPrefix_fringe hm (bL_mem_unitCube ha) j hind_meas hind_bdd rfl
  have hrhs_int0 := intervalIntegrable_walk_sum a (fun x₀ _ ↦ ind x₀) (fun _ ↦ hind_meas)
    fun _ _ ↦ hind_bdd _
  have hrhs_intR : ∀ j ∈ (Finset.univ : Finset (Fin (2 * m))), IntervalIntegrable
      (fun x₀ ↦ ∑ e : Fin (4 * m) → ℤˣ,
        walkWeight a x₀ e * ind (fwdPrefixPos (bR m a) x₀ (eR m e) j.succ)) volume (-1) 1 :=
    fun _ _ ↦ intervalIntegrable_walk_sum a _
      (fun _ ↦ hind_meas.comp (measurable_id.add_const _)) fun _ _ ↦ hind_bdd _
  have hrhs_intL : ∀ j ∈ (Finset.univ : Finset (Fin (2 * m))), IntervalIntegrable
      (fun x₀ ↦ ∑ e : Fin (4 * m) → ℤˣ,
        walkWeight a x₀ e * ind (fwdPrefixPos (bL m a) x₀ (eL m e) j.succ)) volume (-1) 1 :=
    fun _ _ ↦ intervalIntegrable_walk_sum a _
      (fun _ ↦ hind_meas.comp (measurable_id.add_const _)) fun _ _ ↦ hind_bdd _
  have hsum_intR := IntervalIntegrable.sum (Finset.univ : Finset (Fin (2 * m))) hrhs_intR
  have hsum_intL := IntervalIntegrable.sum (Finset.univ : Finset (Fin (2 * m))) hrhs_intL
  have hint_le := intervalIntegral.integral_mono_on (by norm_num) hlhs_int
    ((hrhs_int0.add hsum_intR).add hsum_intL) hpt
  rw [intervalIntegral.integral_add (hrhs_int0.add hsum_intR) hsum_intL,
    intervalIntegral.integral_add hrhs_int0 hsum_intR] at hint_le
  simp only [Finset.sum_apply] at hint_le
  rw [intervalIntegral_sum_fin _ _ _ _ hrhs_intR,
    intervalIntegral_sum_fin _ _ _ _ hrhs_intL] at hint_le
  have hhalf : (1 / 2 : ℝ) * ∫ x₀ in (-1 : ℝ)..1, lhsFn x₀ < 1 := by
    have hmul := mul_le_mul_of_nonneg_left hint_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [mul_add, mul_add, hpiece0, Finset.mul_sum, Finset.mul_sum] at hmul
    simp_rw [hpieceR, hpieceL] at hmul
    rw [sum_fin_to_Icc (2 * m)
        (fun r ↦ fringeMass (densityIter (fun _ ↦ (1 / 2 : ℝ)) (takeSteps (bR m a) r)) ε),
      sum_fin_to_Icc (2 * m)
        (fun r ↦ fringeMass (densityIter (fun _ ↦ (1 / 2 : ℝ)) (takeSteps (bL m a) r)) ε)] at hmul
    exact hmul.trans_lt (total_fringe_sum_lt_one hm ha hadj)
  by_contra hcontra; push Not at hcontra
  have heq : (∫ x₀ in (-1 : ℝ)..1, lhsFn x₀) = ∫ _ in (-1 : ℝ)..1, (1 : ℝ) :=
    intervalIntegral.integral_congr fun x₀ hx₀ ↦ by
      rw [Set.uIcc_of_le (by norm_num)] at hx₀
      have hsum1 : lhsFn x₀ = ∑ e : Fin (4 * m) → ℤˣ, walkWeight a x₀ e :=
        Finset.sum_congr rfl fun e _ ↦ by
          rcases lt_or_ge 0 (walkWeight a x₀ e) with hpos | hle
          · obtain ⟨i, hi⟩ := hcontra x₀ hx₀ e hpos
            have hbad1 : bad x₀ e = 1 := ite_eq_left_iff.mpr fun hn ↦ (hn ⟨i, hi⟩).elim
            rw [hbad1, mul_one]
          · rw [le_antisymm hle (walkWeight_nonneg a x₀ e), zero_mul]
      rw [hsum1, sum_walkWeight_eq_one ha hx₀]
  rw [intervalIntegral.integral_const, smul_eq_mul] at heq; linarith

/-! ### Main upper-bound theorems -/

/-- For a reduced sequence `a ∈ [0, 1]^(4m)` (`m ≥ 1`) whose adjacent pairs sum strictly above `1`,
there exists a folding with range at most `2 - 1 / (2^(m + 3) - 7)`. -/
theorem stepCover_four_mul_le_of_adj {m : ℕ} (hm : 1 ≤ m) {a : Fin (4 * m) → ℝ}
    (ha : a ∈ unitCube (4 * m))
    (hadj : ∀ i : Fin (4 * m), ∀ hi : (i : ℕ) + 1 < 4 * m, 1 < a i + a ⟨(i : ℕ) + 1, hi⟩) :
    stepCover a ≤ 2 - 1 / ((2 : ℝ) ^ (m + 3) - 7) := by
  obtain ⟨x₀, hx₀, e, hpos, havoid⟩ := exists_good_walk hm ha hadj
  have hmem := walkPos_mem_Icc_of_walkWeight_pos ha hx₀ hpos
  have hinner : ∀ i : Fin (4 * m + 1),
      walkPos a x₀ e i ∈ Set.Icc (-1 + eps m / 2) (1 - eps m / 2) := by
    intro i; have hmi := hmem i; have hni := havoid i
    rw [mem_fringeSet_iff] at hni; push Not at hni
    exact ⟨hni.1 hmi.1, not_lt.mp fun hlt ↦ not_le_of_gt (hni.2 hlt) hmi.2⟩
  refine (stepCover_le_hingeRange e a).trans ?_
  rw [hingeRange_le_iff]; intro i j
  have hi := (hinner i).2; have hj := (hinner j).1
  dsimp [walkPos, eps] at hi hj; linarith

/-- For every `m : ℕ`, the worst-case fit in dimension `4 * m` satisfies
`p_{4m} ≤ 2 - 1 / (2^(m + 3) - 7)`. -/
theorem fit_four_mul_le (m : ℕ) :
    fit (4 * m) ≤ 2 - 1 / ((2 : ℝ) ^ (m + 3) - 7) := by
  cases m with
  | zero => norm_num
  | succ m =>
    rw [fit_le_iff]; intro a ha
    obtain ⟨b, hb, hle, hadj⟩ := exists_reduced_adjacent_gt_one ha
    exact hle.trans (stepCover_four_mul_le_of_adj (Nat.succ_le_succ (Nat.zero_le m)) hb hadj)

/-- General upper bound for arbitrary dimension `n : ℕ`, obtained by padding `n` up to the next
multiple of `4`. -/
theorem fit_le_upper_general (n : ℕ) :
    fit n ≤ 2 - 1 / ((2 : ℝ) ^ ((n + 3) / 4 + 3) - 7) :=
  (fit_le_mono (by omega : n ≤ 4 * ((n + 3) / 4))).trans (fit_four_mul_le ((n + 3) / 4))

end Papers.arxiv_2301_08465
