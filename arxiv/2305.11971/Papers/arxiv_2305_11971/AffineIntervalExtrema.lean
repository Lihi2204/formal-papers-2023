module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paulo Manrique-Mirón, "Condition Number of
   Random Tridiagonal Toeplitz Matrix", arXiv:2305.11971, https://arxiv.org/abs/2305.11971.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Affine Interval Extrema and Finite-Set / Chebyshev Node Discretization

Interval extrema of `α ↦ |a + b * α|` on `[-1, 1]`, probability decomposition for two-sided
range events of random affine functions (`lem1427`), finite-set and Chebyshev-node discretization
convergence (`eqnJue20abr1958`) under `P {ω | affineIntervalMin (X ω) (Y ω) = x} = 0`, and a
boundary-atom counterexample showing that the continuity assumption cannot be omitted.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2305_11971

open MeasureTheory Filter Topology
open scoped NNReal ENNReal

public section

/-! ### Pointwise Extrema on `[-1, 1]` -/

/-- Endpoint minimum `min |a - b| |a + b|` of `α ↦ |a + b * α|` on `[-1, 1]`. -/
def affineAbsMin (a b : ℝ) : ℝ := min |a - b| |a + b|

/-- Unapplied definitional equality for `affineAbsMin`. -/
theorem affineAbsMin_def : affineAbsMin = fun a b ↦ min |a - b| |a + b| := by
  unfold affineAbsMin; rfl

/-- Evaluation formula for `affineAbsMin`. -/
@[simp] theorem affineAbsMin_apply (a b : ℝ) : affineAbsMin a b = min |a - b| |a + b| := by
  unfold affineAbsMin; rfl

/-- Endpoint maximum `max |a - b| |a + b|` of `α ↦ |a + b * α|` on `[-1, 1]`. -/
def affineAbsMax (a b : ℝ) : ℝ := max |a - b| |a + b|

/-- Unapplied definitional equality for `affineAbsMax`. -/
theorem affineAbsMax_def : affineAbsMax = fun a b ↦ max |a - b| |a + b| := by
  unfold affineAbsMax; rfl

/-- Evaluation formula for `affineAbsMax`. -/
@[simp] theorem affineAbsMax_apply (a b : ℝ) : affineAbsMax a b = max |a - b| |a + b| := by
  unfold affineAbsMax; rfl

/-- Predicate asserting that `α ↦ a + b * α` has a unique root `-a / b` in `[-1, 1]`. -/
def affineRootInUnit (a b : ℝ) : Prop := b ≠ 0 ∧ -a / b ∈ Set.Icc (-1 : ℝ) 1

/-- Unapplied definitional equality for `affineRootInUnit`. -/
theorem affineRootInUnit_def :
    affineRootInUnit = fun a b ↦ b ≠ 0 ∧ -a / b ∈ Set.Icc (-1 : ℝ) 1 := by
  unfold affineRootInUnit; rfl

/-- Characterization of `affineRootInUnit`. -/
theorem affineRootInUnit_iff (a b : ℝ) :
    affineRootInUnit a b ↔ b ≠ 0 ∧ -a / b ∈ Set.Icc (-1 : ℝ) 1 := Iff.rfl

/-- Minimum of `|a + b * α|` over `α ∈ [-1, 1]`. -/
noncomputable def affineIntervalMin (a b : ℝ) : ℝ := by
  classical exact if affineRootInUnit a b then 0 else affineAbsMin a b

/-- Formula for `affineIntervalMin` when `affineRootInUnit a b` holds. -/
theorem affineIntervalMin_of_root {a b : ℝ} (h : affineRootInUnit a b) :
    affineIntervalMin a b = 0 := by
  unfold affineIntervalMin; classical exact ite_eq_left_iff.mpr fun h' ↦ False.elim (h' h)

/-- Formula for `affineIntervalMin` when `affineRootInUnit a b` fails. -/
theorem affineIntervalMin_of_not_root {a b : ℝ} (h : ¬affineRootInUnit a b) :
    affineIntervalMin a b = affineAbsMin a b := by
  unfold affineIntervalMin; classical exact ite_eq_right_iff.mpr fun h' ↦ False.elim (h h')

/-- Nonnegativity of `affineIntervalMin`. -/
theorem affineIntervalMin_nonneg (a b : ℝ) : 0 ≤ affineIntervalMin a b := by
  by_cases h : affineRootInUnit a b
  · simp [affineIntervalMin_of_root h]
  · simp [affineIntervalMin_of_not_root h]

/-- Nonnegativity of `affineAbsMax`. -/
theorem affineAbsMax_nonneg (a b : ℝ) : 0 ≤ affineAbsMax a b := le_sup_of_le_left (abs_nonneg _)

/-- The interval minimum never exceeds the interval maximum. -/
theorem affineIntervalMin_le_affineAbsMax (a b : ℝ) :
    affineIntervalMin a b ≤ affineAbsMax a b := by
  by_cases h : affineRootInUnit a b
  · rw [affineIntervalMin_of_root h]; exact affineAbsMax_nonneg a b
  · rw [affineIntervalMin_of_not_root h, affineAbsMin_apply, affineAbsMax_apply]; exact min_le_max

private lemma affine_convex_comb (a b α : ℝ) :
    a + b * α = ((1 - α) / 2) * (a - b) + ((1 + α) / 2) * (a + b) := by ring

private lemma root_in_unit_of_opp_signs {a b : ℝ}
    (h : (a - b < 0 ∧ 0 < a + b) ∨ (0 < a - b ∧ a + b < 0)) : affineRootInUnit a b := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hb : 0 < b := by linarith
    exact ⟨hb.ne', (le_div_iff₀ hb).mpr (by linarith), (div_le_iff₀ hb).mpr (by linarith)⟩
  · have hb : b < 0 := by linarith
    exact ⟨hb.ne, (le_div_iff_of_neg hb).mpr (by linarith),
      (div_le_iff_of_neg hb).mpr (by linarith)⟩

/-- Pointwise lower bound by `affineIntervalMin` on `[-1, 1]`. -/
theorem affineIntervalMin_le_apply (a b : ℝ) {α : ℝ} (hα : α ∈ Set.Icc (-1) 1) :
    affineIntervalMin a b ≤ |a + b * α| := by
  by_cases hroot : affineRootInUnit a b
  · rw [affineIntervalMin_of_root hroot]; exact abs_nonneg _
  · rw [affineIntervalMin_of_not_root hroot, affineAbsMin_apply]
    have ht : 0 ≤ (1 - α) / 2 := by linarith [hα.2]
    have hs : 0 ≤ (1 + α) / 2 := by linarith [hα.1]
    have hts : (1 - α) / 2 + (1 + α) / 2 = 1 := by ring
    have hcomb := affine_convex_comb a b α
    by_cases h1 : 0 ≤ a - b
    · have h2 : 0 ≤ a + b := by
        by_contra h2; push Not at h2
        by_cases h1' : a - b = 0
        · apply hroot; have hb : b < 0 := by linarith
          exact ⟨hb.ne, (le_div_iff_of_neg hb).mpr (by linarith),
            (div_le_iff_of_neg hb).mpr (by linarith)⟩
        · exact hroot (root_in_unit_of_opp_signs (Or.inr ⟨lt_of_le_of_ne h1 (Ne.symm h1'), h2⟩))
      have hpos : 0 ≤ a + b * α := by rw [hcomb]; positivity
      have ha1 : |a - b| = a - b := abs_of_nonneg h1
      have ha2 : |a + b| = a + b := abs_of_nonneg h2
      rw [abs_of_nonneg hpos, hcomb]
      calc min |a - b| |a + b|
          = ((1 - α) / 2) * min |a - b| |a + b| + ((1 + α) / 2) * min |a - b| |a + b| := by
              linear_combination hts * min |a - b| |a + b|
        _ ≤ ((1 - α) / 2) * |a - b| + ((1 + α) / 2) * |a + b| := by
            gcongr; exacts [min_le_left _ _, min_le_right _ _]
        _ = ((1 - α) / 2) * (a - b) + ((1 + α) / 2) * (a + b) := by rw [ha1, ha2]
    · push Not at h1
      have h2 : a + b ≤ 0 := by
        by_contra h2; push Not at h2; exact hroot (root_in_unit_of_opp_signs (Or.inl ⟨h1, h2⟩))
      have hneg : a + b * α ≤ 0 := by rw [hcomb]; nlinarith
      have ha1 : |a - b| = -(a - b) := abs_of_nonpos h1.le
      have ha2 : |a + b| = -(a + b) := abs_of_nonpos h2
      rw [abs_of_nonpos hneg, hcomb]
      calc min |a - b| |a + b|
          = ((1 - α) / 2) * min |a - b| |a + b| + ((1 + α) / 2) * min |a - b| |a + b| := by
              linear_combination hts * min |a - b| |a + b|
        _ ≤ ((1 - α) / 2) * |a - b| + ((1 + α) / 2) * |a + b| := by
            gcongr; exacts [min_le_left _ _, min_le_right _ _]
        _ = -(((1 - α) / 2) * (a - b) + ((1 + α) / 2) * (a + b)) := by rw [ha1, ha2]; ring

/-- Attainment of `affineIntervalMin` on `[-1, 1]`. -/
theorem exists_eq_affineIntervalMin (a b : ℝ) :
    ∃ α ∈ Set.Icc (-1) 1, |a + b * α| = affineIntervalMin a b := by
  by_cases hroot : affineRootInUnit a b
  · refine ⟨-a / b, hroot.2, ?_⟩
    have hzero : a + b * (-a / b) = 0 := by field_simp [hroot.1]; ring
    rw [hzero, abs_zero, affineIntervalMin_of_root hroot]
  · rw [affineIntervalMin_of_not_root hroot, affineAbsMin_apply]
    by_cases hle : |a - b| ≤ |a + b|
    · refine ⟨-1, ⟨le_rfl, by norm_num⟩, ?_⟩; rw [min_eq_left hle]; ring_nf
    · refine ⟨1, ⟨by norm_num, le_rfl⟩, ?_⟩; rw [min_eq_right (le_of_not_ge hle)]; ring_nf

/-- Pointwise upper bound by `affineAbsMax` on `[-1, 1]`. -/
theorem apply_le_affineAbsMax (a b : ℝ) {α : ℝ} (hα : α ∈ Set.Icc (-1) 1) :
    |a + b * α| ≤ affineAbsMax a b := by
  rw [affineAbsMax_apply]
  have ht : 0 ≤ (1 - α) / 2 := by linarith [hα.2]
  have hs : 0 ≤ (1 + α) / 2 := by linarith [hα.1]
  have hts : (1 - α) / 2 + (1 + α) / 2 = 1 := by ring
  calc |a + b * α|
      = |((1 - α) / 2) * (a - b) + ((1 + α) / 2) * (a + b)| := by rw [affine_convex_comb]
    _ ≤ ((1 - α) / 2) * |a - b| + ((1 + α) / 2) * |a + b| := by
        simpa [abs_mul, abs_of_nonneg ht, abs_of_nonneg hs] using
          abs_add_le (((1 - α) / 2) * (a - b)) (((1 + α) / 2) * (a + b))
    _ ≤ ((1 - α) / 2) * max |a - b| |a + b| + ((1 + α) / 2) * max |a - b| |a + b| := by
        gcongr; exacts [le_max_left _ _, le_max_right _ _]
    _ = max |a - b| |a + b| := by linear_combination hts * max |a - b| |a + b|

/-- Attainment of `affineAbsMax` on `[-1, 1]`. -/
theorem exists_eq_affineAbsMax (a b : ℝ) :
    ∃ α ∈ Set.Icc (-1) 1, |a + b * α| = affineAbsMax a b := by
  rw [affineAbsMax_apply]
  by_cases hle : |a - b| ≤ |a + b|
  · refine ⟨1, ⟨by norm_num, le_rfl⟩, ?_⟩; rw [max_eq_right hle]; ring_nf
  · refine ⟨-1, ⟨le_rfl, by norm_num⟩, ?_⟩; rw [max_eq_left (le_of_not_ge hle)]; ring_nf

/-- Equivalence between the universal interval range condition and extrema bounds. -/
theorem forall_Icc_Ioc_iff (a b x y : ℝ) :
    (∀ α ∈ Set.Icc (-1 : ℝ) 1, x < |a + b * α| ∧ |a + b * α| ≤ y) ↔
      x < affineIntervalMin a b ∧ affineAbsMax a b ≤ y := by
  refine ⟨fun h ↦ ?_, fun ⟨hx, hy⟩ α hα ↦
    ⟨lt_of_lt_of_le hx (affineIntervalMin_le_apply a b hα),
      le_trans (apply_le_affineAbsMax a b hα) hy⟩⟩
  obtain ⟨α₁, hα₁, heq₁⟩ := exists_eq_affineIntervalMin a b
  obtain ⟨α₂, hα₂, heq₂⟩ := exists_eq_affineAbsMax a b
  exact ⟨heq₁ ▸ (h α₁ hα₁).1, heq₂ ▸ (h α₂ hα₂).2⟩

/-! ### Probabilistic Decomposition (`lem1427`) -/

/-- Measurability of `ω ↦ affineAbsMin (X ω) (Y ω)`. -/
lemma measurable_affineAbsMin {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) : Measurable (fun ω ↦ affineAbsMin (X ω) (Y ω)) :=
  ((hX.sub hY).norm).min ((hX.add hY).norm)

/-- Measurability of `ω ↦ affineAbsMax (X ω) (Y ω)`. -/
lemma measurable_affineAbsMax {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) : Measurable (fun ω ↦ affineAbsMax (X ω) (Y ω)) :=
  ((hX.sub hY).norm).max ((hX.add hY).norm)

/-- Measurability of `{ω | affineRootInUnit (X ω) (Y ω)}`. -/
lemma measurableSet_affineRootInUnit {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) :
    MeasurableSet {ω | affineRootInUnit (X ω) (Y ω)} :=
  ((measurableSet_singleton (0 : ℝ)).compl.preimage hY).inter
    (measurableSet_Icc.preimage (hX.neg.div hY))

/-- Measurability of `ω ↦ affineIntervalMin (X ω) (Y ω)`. -/
lemma measurable_affineIntervalMin {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) :
    Measurable (fun ω ↦ affineIntervalMin (X ω) (Y ω)) := by
  classical
  have hfun : (fun ω ↦ affineIntervalMin (X ω) (Y ω)) =
      fun ω ↦ if affineRootInUnit (X ω) (Y ω) then 0 else affineAbsMin (X ω) (Y ω) := by
    ext ω; unfold affineIntervalMin; rfl
  rw [hfun]
  exact Measurable.ite (measurableSet_affineRootInUnit hX hY) measurable_const
    (measurable_affineAbsMin hX hY)

/-- Decomposition of the two-sided range probability according to whether `-X / Y ∈ [-1, 1]`
(Lemma `lem1427`). -/
theorem lemma_lem1427 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y) (x y : ℝ) :
    P.real {ω | ∀ α ∈ Set.Icc (-1 : ℝ) 1, x < |X ω + Y ω * α| ∧ |X ω + Y ω * α| ≤ y} =
      P.real {ω | x < 0 ∧ 0 ≤ affineAbsMax (X ω) (Y ω) ∧ affineAbsMax (X ω) (Y ω) ≤ y ∧
          affineRootInUnit (X ω) (Y ω)} +
        P.real {ω | x < affineAbsMin (X ω) (Y ω) ∧
          affineAbsMin (X ω) (Y ω) ≤ affineAbsMax (X ω) (Y ω) ∧
          affineAbsMax (X ω) (Y ω) ≤ y ∧ ¬affineRootInUnit (X ω) (Y ω)} := by
  let S : Set Ω := {ω | x < affineIntervalMin (X ω) (Y ω) ∧ affineAbsMax (X ω) (Y ω) ≤ y}
  let R : Set Ω := {ω | affineRootInUnit (X ω) (Y ω)}
  have hS_eq : {ω | ∀ α ∈ Set.Icc (-1 : ℝ) 1,
      x < |X ω + Y ω * α| ∧ |X ω + Y ω * α| ≤ y} = S := by
    ext ω; exact forall_Icc_Ioc_iff (X ω) (Y ω) x y
  have hSR1 : S ∩ R = {ω | x < 0 ∧ 0 ≤ affineAbsMax (X ω) (Y ω) ∧
      affineAbsMax (X ω) (Y ω) ≤ y ∧ affineRootInUnit (X ω) (Y ω)} := by
    ext ω; simp only [S, R, Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨⟨hx, hy⟩, hr⟩ ↦ ?_, fun ⟨hx, _, hy, hr⟩ ↦ ?_⟩
    · rw [affineIntervalMin_of_root hr] at hx; exact ⟨hx, affineAbsMax_nonneg _ _, hy, hr⟩
    · rw [affineIntervalMin_of_root hr]; exact ⟨⟨hx, hy⟩, hr⟩
  have hSR2 : S \ R = {ω | x < affineAbsMin (X ω) (Y ω) ∧
      affineAbsMin (X ω) (Y ω) ≤ affineAbsMax (X ω) (Y ω) ∧
      affineAbsMax (X ω) (Y ω) ≤ y ∧ ¬affineRootInUnit (X ω) (Y ω)} := by
    ext ω; simp only [S, R, Set.mem_sdiff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨⟨hx, hy⟩, hr⟩ ↦ ?_, fun ⟨hx, _, hy, hr⟩ ↦ ?_⟩
    · rw [affineIntervalMin_of_not_root hr] at hx
      refine ⟨hx, ?_, hy, hr⟩; rw [affineAbsMin_apply, affineAbsMax_apply]; exact min_le_max
    · rw [affineIntervalMin_of_not_root hr]; exact ⟨⟨hx, hy⟩, hr⟩
  have hS_meas : MeasurableSet S :=
    (measurableSet_Ioi.preimage (measurable_affineIntervalMin hX hY)).inter
      (measurableSet_Iic.preimage (measurable_affineAbsMax hX hY))
  rw [hS_eq, ← Set.inter_union_sdiff S R,
    measureReal_union disjoint_inf_sdiff (hS_meas.diff (measurableSet_affineRootInUnit hX hY)),
    hSR1, hSR2]

/-! ### Finite-Set Discretization and Limit (`eqnJue20abr1958`) -/

/-- Minimum of `|a + b * α|` over a nonempty finite set `A ⊆ ℝ`. -/
noncomputable def affineSetMin (A : Finset ℝ) (hA : A.Nonempty) (a b : ℝ) : ℝ :=
  A.inf' hA (fun α ↦ |a + b * α|)

/-- Unapplied definitional equality for `affineSetMin`. -/
theorem affineSetMin_def :
    affineSetMin =
      fun (A : Finset ℝ) (hA : A.Nonempty) (a b : ℝ) ↦ A.inf' hA (fun α ↦ |a + b * α|) := by
  unfold affineSetMin; rfl

/-- Evaluation formula for `affineSetMin`. -/
@[simp] theorem affineSetMin_apply (A : Finset ℝ) (hA : A.Nonempty) (a b : ℝ) :
    affineSetMin A hA a b = A.inf' hA (fun α ↦ |a + b * α|) := by
  unfold affineSetMin; rfl

/-- Nonnegativity of `affineSetMin`. -/
theorem affineSetMin_nonneg (A : Finset ℝ) (hA : A.Nonempty) (a b : ℝ) :
    0 ≤ affineSetMin A hA a b := by
  rw [affineSetMin_apply]; exact Finset.le_inf' _ _ fun _ _ ↦ abs_nonneg _

/-- Maximum of `|a + b * α|` over a nonempty finite set `A ⊆ ℝ`. -/
noncomputable def affineSetMax (A : Finset ℝ) (hA : A.Nonempty) (a b : ℝ) : ℝ :=
  A.sup' hA (fun α ↦ |a + b * α|)

/-- Unapplied definitional equality for `affineSetMax`. -/
theorem affineSetMax_def :
    affineSetMax =
      fun (A : Finset ℝ) (hA : A.Nonempty) (a b : ℝ) ↦ A.sup' hA (fun α ↦ |a + b * α|) := by
  unfold affineSetMax; rfl

/-- Evaluation formula for `affineSetMax`. -/
@[simp] theorem affineSetMax_apply (A : Finset ℝ) (hA : A.Nonempty) (a b : ℝ) :
    affineSetMax A hA a b = A.sup' hA (fun α ↦ |a + b * α|) := by
  unfold affineSetMax; rfl

/-- Nonnegativity of `affineSetMax`. -/
theorem affineSetMax_nonneg (A : Finset ℝ) (hA : A.Nonempty) (a b : ℝ) :
    0 ≤ affineSetMax A hA a b := by
  rw [affineSetMax_apply]
  obtain ⟨α, hα⟩ := hA
  exact le_trans (abs_nonneg _) (Finset.le_sup' (fun β ↦ |a + b * β|) hα)

/-- The finite-set minimum never exceeds the finite-set maximum. -/
theorem affineSetMin_le_affineSetMax (A : Finset ℝ) (hA : A.Nonempty) (a b : ℝ) :
    affineSetMin A hA a b ≤ affineSetMax A hA a b := by
  rw [affineSetMin_apply, affineSetMax_apply]
  obtain ⟨α, hα⟩ := hA
  exact le_trans (Finset.inf'_le _ hα) (Finset.le_sup' (fun β ↦ |a + b * β|) hα)

/-- Lower bound `affineIntervalMin a b ≤ affineSetMin A hA a b` when `A ⊆ [-1, 1]`. -/
theorem affineIntervalMin_le_affineSetMin {A : Finset ℝ} (hA : A.Nonempty)
    (hsub : ∀ α ∈ A, α ∈ Set.Icc (-1 : ℝ) 1) (a b : ℝ) :
    affineIntervalMin a b ≤ affineSetMin A hA a b := by
  rw [affineSetMin_apply]
  exact Finset.le_inf' _ _ fun α hα ↦ affineIntervalMin_le_apply a b (hsub α hα)

/-- Upper bound `affineSetMax A hA a b ≤ affineAbsMax a b` when `A ⊆ [-1, 1]`. -/
theorem affineSetMax_le_affineAbsMax {A : Finset ℝ} (hA : A.Nonempty)
    (hsub : ∀ α ∈ A, α ∈ Set.Icc (-1 : ℝ) 1) (a b : ℝ) :
    affineSetMax A hA a b ≤ affineAbsMax a b := by
  rw [affineSetMax_apply]
  exact Finset.sup'_le _ _ fun α hα ↦ apply_le_affineAbsMax a b (hsub α hα)

/-- Equivalence between the finite-set range condition and finite-set extrema bounds. -/
theorem forall_finset_Ioc_iff {A : Finset ℝ} (hA : A.Nonempty) (a b x y : ℝ) :
    (∀ α ∈ A, x < |a + b * α| ∧ |a + b * α| ≤ y) ↔
      x < affineSetMin A hA a b ∧ affineSetMax A hA a b ≤ y := by
  rw [affineSetMin_apply, affineSetMax_apply]
  exact ⟨fun h ↦ ⟨(Finset.lt_inf'_iff _).mpr fun α hα ↦ (h α hα).1,
      Finset.sup'_le _ _ fun α hα ↦ (h α hα).2⟩,
    fun ⟨h1, h2⟩ α hα ↦ ⟨lt_of_lt_of_le h1 (Finset.inf'_le _ hα),
      le_trans (Finset.le_sup' (fun γ ↦ |a + b * γ|) hα) h2⟩⟩

private lemma abs_affine_sub_le (a b α β : ℝ) :
    abs (|a + b * α| - |a + b * β|) ≤ |b| * |α - β| := by
  have heq : |(a + b * α) - (a + b * β)| = |b| * |α - β| := by
    rw [show (a + b * α) - (a + b * β) = b * (α - β) by ring, abs_mul]
  rw [← heq, abs_sub_le_iff]
  exact ⟨abs_sub_abs_le_abs_sub _ _, by rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _⟩

/-- Convergence of the finite-set minimum `affineSetMin` to `affineIntervalMin` as the fill
distance in `[-1, 1]` tends to `0`. -/
theorem tendsto_affineSetMin {A : ℕ → Finset ℝ} (hAne : ∀ᶠ n in atTop, (A n).Nonempty)
    (hsub : ∀ n, ∀ α ∈ A n, α ∈ Set.Icc (-1 : ℝ) 1) {d : ℕ → ℝ} (hd : Tendsto d atTop (nhds 0))
    (hmesh : ∀ᶠ n in atTop, ∀ α ∈ Set.Icc (-1 : ℝ) 1, ∃ β ∈ A n, |α - β| ≤ d n)
    (a b : ℝ) :
    Tendsto (fun n ↦ if hn : (A n).Nonempty then affineSetMin (A n) hn a b else 0)
      atTop (nhds (affineIntervalMin a b)) := by
  have h_upper : Tendsto (fun n ↦ affineIntervalMin a b + |b| * d n)
      atTop (nhds (affineIntervalMin a b)) := by
    simpa using tendsto_const_nhds.add (hd.const_mul |b|)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper ?_ ?_
  · filter_upwards [hAne] with n hn
    simp only [hn, ↓reduceDIte]
    exact affineIntervalMin_le_affineSetMin hn (hsub n) a b
  · filter_upwards [hAne, hmesh] with n hn hmn
    simp only [hn, ↓reduceDIte]
    obtain ⟨α, hα, heq⟩ := exists_eq_affineIntervalMin a b
    obtain ⟨β, hβ, hdβ⟩ := hmn α hα
    have h1 : affineSetMin (A n) hn a b ≤ |a + b * β| := by
      rw [affineSetMin_apply]; exact Finset.inf'_le _ hβ
    have hsub_le := (abs_sub_le_iff.mp (abs_affine_sub_le a b β α)).1
    rw [abs_sub_comm] at hsub_le
    calc affineSetMin (A n) hn a b
        ≤ |a + b * α| + |b| * |α - β| := by linarith
      _ ≤ affineIntervalMin a b + |b| * d n := by rw [heq]; gcongr

/-- Convergence of the finite-set maximum `affineSetMax` to `affineAbsMax` as the fill
distance in `[-1, 1]` tends to `0`. -/
theorem tendsto_affineSetMax {A : ℕ → Finset ℝ} (hAne : ∀ᶠ n in atTop, (A n).Nonempty)
    (hsub : ∀ n, ∀ α ∈ A n, α ∈ Set.Icc (-1 : ℝ) 1) {d : ℕ → ℝ} (hd : Tendsto d atTop (nhds 0))
    (hmesh : ∀ᶠ n in atTop, ∀ α ∈ Set.Icc (-1 : ℝ) 1, ∃ β ∈ A n, |α - β| ≤ d n)
    (a b : ℝ) :
    Tendsto (fun n ↦ if hn : (A n).Nonempty then affineSetMax (A n) hn a b else 0)
      atTop (nhds (affineAbsMax a b)) := by
  have h_lower : Tendsto (fun n ↦ affineAbsMax a b - |b| * d n)
      atTop (nhds (affineAbsMax a b)) := by
    simpa using tendsto_const_nhds.sub (hd.const_mul |b|)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lower tendsto_const_nhds ?_ ?_
  · filter_upwards [hAne, hmesh] with n hn hmn
    simp only [hn, ↓reduceDIte]
    obtain ⟨α, hα, heq⟩ := exists_eq_affineAbsMax a b
    obtain ⟨β, hβ, hdβ⟩ := hmn α hα
    have h1 : |a + b * β| ≤ affineSetMax (A n) hn a b := by
      rw [affineSetMax_apply]; exact Finset.le_sup' (fun γ ↦ |a + b * γ|) hβ
    have hsub_le := (abs_sub_le_iff.mp (abs_affine_sub_le a b α β)).1
    calc affineAbsMax a b - |b| * d n
        ≤ |a + b * α| - |b| * |α - β| := by rw [heq]; gcongr
      _ ≤ affineSetMax (A n) hn a b := by linarith
  · filter_upwards [hAne] with n hn
    simp only [hn, ↓reduceDIte]
    exact affineSetMax_le_affineAbsMax hn (hsub n) a b

private lemma tendsto_indicator_of_mem {Ω : Type*} {E : ℕ → Set Ω} {S : Set Ω} {ω : Ω}
    (hS : ω ∈ S) (hev : ∀ᶠ n in atTop, ω ∈ E n) :
    Tendsto (fun n ↦ (E n).indicator (fun _ ↦ (1 : ℝ)) ω) atTop
      (nhds (S.indicator (fun _ ↦ (1 : ℝ)) ω)) := by
  rw [Set.indicator_of_mem hS]
  exact tendsto_const_nhds.congr'
    (hev.mono fun n hn ↦ (Set.indicator_of_mem hn (fun _ ↦ (1 : ℝ))).symm)

private lemma tendsto_indicator_of_notMem {Ω : Type*} {E : ℕ → Set Ω} {S : Set Ω} {ω : Ω}
    (hS : ω ∉ S) (hev : ∀ᶠ n in atTop, ω ∉ E n) :
    Tendsto (fun n ↦ (E n).indicator (fun _ ↦ (1 : ℝ)) ω) atTop
      (nhds (S.indicator (fun _ ↦ (1 : ℝ)) ω)) := by
  rw [Set.indicator_of_notMem hS]
  exact tendsto_const_nhds.congr'
    (hev.mono fun n hn ↦ (Set.indicator_of_notMem hn (fun _ ↦ (1 : ℝ))).symm)

/-- Dominated convergence for `P.real (E n)` from almost-everywhere indicator convergence. -/
lemma tendsto_measureReal_of_ae_indicator {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {E : ℕ → Set Ω} {S : Set Ω}
    (hE : ∀ n, MeasurableSet (E n)) (hS : MeasurableSet S)
    (hae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ (E n).indicator (fun _ ↦ (1 : ℝ)) ω)
      atTop (nhds (S.indicator (fun _ ↦ (1 : ℝ)) ω))) :
    Tendsto (fun n ↦ P.real (E n)) atTop (nhds (P.real S)) := by
  have hint_E : ∀ n, ∫ ω, (E n).indicator (fun _ ↦ (1 : ℝ)) ω ∂P = P.real (E n) := fun n ↦ by
    rw [integral_indicator_const (1 : ℝ) (hE n), smul_eq_mul, mul_one]
  have hint_S : ∫ ω, S.indicator (fun _ ↦ (1 : ℝ)) ω ∂P = P.real S := by
    rw [integral_indicator_const (1 : ℝ) hS, smul_eq_mul, mul_one]
  simp_rw [← hint_E]; rw [← hint_S]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun n ↦ aestronglyMeasurable_const.indicator (hE n)) (integrable_const (1 : ℝ))
    (fun n ↦ Filter.Eventually.of_forall fun ω ↦ by by_cases hω : ω ∈ E n <;> simp [hω]) hae

private lemma measurableSet_finset_Ioc {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) (A : Finset ℝ) (x y : ℝ) :
    MeasurableSet {ω | ∀ α ∈ A, x < |X ω + Y ω * α| ∧ |X ω + Y ω * α| ≤ y} := by
  have heq : {ω | ∀ α ∈ A, x < |X ω + Y ω * α| ∧ |X ω + Y ω * α| ≤ y} =
      ⋂ α ∈ A, {ω | x < |X ω + Y ω * α|} ∩ {ω | |X ω + Y ω * α| ≤ y} := by ext ω; simp
  rw [heq]
  refine Finset.measurableSet_biInter A fun α _ ↦ ?_
  have hmeas : Measurable (fun ω ↦ |X ω + Y ω * α|) := (hX.add (hY.mul measurable_const)).norm
  exact (measurableSet_Ioi.preimage hmeas).inter (measurableSet_Iic.preimage hmeas)

private lemma measurableSet_finset_le {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) (A : Finset ℝ) (x y : ℝ) :
    MeasurableSet {ω | (if hn : A.Nonempty then affineSetMin A hn (X ω) (Y ω) else 0) ≤ x ∧
      (if hn : A.Nonempty then affineSetMax A hn (X ω) (Y ω) else 0) ≤ y} := by
  by_cases hn : A.Nonempty
  · have heq : {ω | (if hn : A.Nonempty then affineSetMin A hn (X ω) (Y ω) else 0) ≤ x ∧
        (if hn : A.Nonempty then affineSetMax A hn (X ω) (Y ω) else 0) ≤ y} =
        (⋃ α ∈ A, {ω | |X ω + Y ω * α| ≤ x}) ∩ (⋂ α ∈ A, {ω | |X ω + Y ω * α| ≤ y}) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iInter,
        hn, ↓reduceDIte, affineSetMin_apply, affineSetMax_apply]
      refine and_congr
        ⟨fun h ↦ by obtain ⟨α, hα, hle⟩ := (Finset.inf'_le_iff hn).mp h; exact ⟨α, hα, hle⟩,
          fun ⟨α, hα, hle⟩ ↦ (Finset.inf'_le_iff hn).mpr ⟨α, hα, hle⟩⟩
        ⟨fun h α hα ↦ (Finset.sup'_le_iff hn _).mp h α hα,
          fun h ↦ (Finset.sup'_le_iff hn _).mpr fun α hα ↦ h α hα⟩
    rw [heq]
    refine (Finset.measurableSet_biUnion A fun α _ ↦ ?_).inter
      (Finset.measurableSet_biInter A fun α _ ↦ ?_) <;>
      exact measurableSet_Iic.preimage (hX.add (hY.mul measurable_const)).norm
  · have heq : {ω | (if hn : A.Nonempty then affineSetMin A hn (X ω) (Y ω) else 0) ≤ x ∧
        (if hn : A.Nonempty then affineSetMax A hn (X ω) (Y ω) else 0) ≤ y} =
        {ω | (0 : ℝ) ≤ x ∧ (0 : ℝ) ≤ y} := by
      ext ω; simp [hn]
    rw [heq]; exact MeasurableSet.const _

/-- Generalized convergence of the two-sided range probability (`eqnJue20abr1958`) for arbitrary
finite subsets `A n ⊆ [-1, 1]` whose fill distance `d n → 0`, under the boundary non-atom
condition `P {ω | affineIntervalMin (X ω) (Y ω) = x} = 0`. -/
theorem tendsto_prob_affineSet_Ioc {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    {A : ℕ → Finset ℝ} (hAne : ∀ᶠ n in atTop, (A n).Nonempty)
    (hsub : ∀ n, ∀ α ∈ A n, α ∈ Set.Icc (-1 : ℝ) 1)
    {d : ℕ → ℝ} (hd : Tendsto d atTop (nhds 0))
    (hmesh : ∀ᶠ n in atTop, ∀ α ∈ Set.Icc (-1 : ℝ) 1, ∃ β ∈ A n, |α - β| ≤ d n)
    {x y : ℝ} (hno_atom : P {ω | affineIntervalMin (X ω) (Y ω) = x} = 0) :
    Tendsto
      (fun n ↦ P.real {ω | ∀ α ∈ A n, x < |X ω + Y ω * α| ∧ |X ω + Y ω * α| ≤ y})
      atTop
      (nhds (P.real {ω | ∀ α ∈ Set.Icc (-1 : ℝ) 1,
        x < |X ω + Y ω * α| ∧ |X ω + Y ω * α| ≤ y})) := by
  let E : ℕ → Set Ω := fun n ↦ {ω | ∀ α ∈ A n, x < |X ω + Y ω * α| ∧ |X ω + Y ω * α| ≤ y}
  let S : Set Ω := {ω | ∀ α ∈ Set.Icc (-1 : ℝ) 1,
    x < |X ω + Y ω * α| ∧ |X ω + Y ω * α| ≤ y}
  have hS_eq : S = {ω | x < affineIntervalMin (X ω) (Y ω) ∧ affineAbsMax (X ω) (Y ω) ≤ y} := by
    ext ω; exact forall_Icc_Ioc_iff (X ω) (Y ω) x y
  have hS_meas : MeasurableSet S := by
    rw [hS_eq]
    exact (measurableSet_Ioi.preimage (measurable_affineIntervalMin hX hY)).inter
      (measurableSet_Iic.preimage (measurable_affineAbsMax hX hY))
  have hae_neq : ∀ᵐ ω ∂P, affineIntervalMin (X ω) (Y ω) ≠ x := by
    rw [ae_iff]; simpa [not_not] using hno_atom
  refine tendsto_measureReal_of_ae_indicator P (fun n ↦ measurableSet_finset_Ioc hX hY (A n) x y)
    hS_meas ?_
  filter_upwards [hae_neq] with ω hωx
  by_cases hωS : ω ∈ S
  · have hωS' : x < affineIntervalMin (X ω) (Y ω) ∧ affineAbsMax (X ω) (Y ω) ≤ y := by
      rwa [hS_eq] at hωS
    refine tendsto_indicator_of_mem hωS ?_
    filter_upwards [hAne] with n hn
    rw [forall_finset_Ioc_iff hn]
    exact ⟨lt_of_lt_of_le hωS'.1 (affineIntervalMin_le_affineSetMin hn (hsub n) _ _),
      le_trans (affineSetMax_le_affineAbsMax hn (hsub n) _ _) hωS'.2⟩
  · have hωS' : ¬(x < affineIntervalMin (X ω) (Y ω) ∧ affineAbsMax (X ω) (Y ω) ≤ y) := by
      rwa [hS_eq] at hωS
    refine tendsto_indicator_of_notMem hωS ?_
    rw [not_and_or, not_lt, not_le] at hωS'
    rcases hωS' with hle | hgt
    · have htend := (tendsto_affineSetMin hAne hsub hd hmesh (X ω) (Y ω)).eventually
        (gt_mem_nhds (lt_of_le_of_ne hle hωx))
      filter_upwards [hAne, htend] with n hn hmin
      simp only [hn, ↓reduceDIte] at hmin
      rw [forall_finset_Ioc_iff hn, not_and_or, not_lt]; exact Or.inl hmin.le
    · have htend := (tendsto_affineSetMax hAne hsub hd hmesh (X ω) (Y ω)).eventually
        (lt_mem_nhds hgt)
      filter_upwards [hAne, htend] with n hn hmax
      simp only [hn, ↓reduceDIte] at hmax
      rw [forall_finset_Ioc_iff hn, not_and_or, not_le]; exact Or.inr hmax

/-- Generalized convergence of the joint sublevel probability of `affineSetMin` and
`affineSetMax` under `P {ω | affineIntervalMin (X ω) (Y ω) = x} = 0`. -/
theorem tendsto_prob_affineSet_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    {A : ℕ → Finset ℝ} (hAne : ∀ᶠ n in atTop, (A n).Nonempty)
    (hsub : ∀ n, ∀ α ∈ A n, α ∈ Set.Icc (-1 : ℝ) 1)
    {d : ℕ → ℝ} (hd : Tendsto d atTop (nhds 0))
    (hmesh : ∀ᶠ n in atTop, ∀ α ∈ Set.Icc (-1 : ℝ) 1, ∃ β ∈ A n, |α - β| ≤ d n)
    {x y : ℝ} (hno_atom : P {ω | affineIntervalMin (X ω) (Y ω) = x} = 0) :
    Tendsto
      (fun n ↦ P.real {ω |
        (if hn : (A n).Nonempty then affineSetMin (A n) hn (X ω) (Y ω) else 0) ≤ x ∧
        (if hn : (A n).Nonempty then affineSetMax (A n) hn (X ω) (Y ω) else 0) ≤ y})
      atTop
      (nhds (P.real {ω | affineIntervalMin (X ω) (Y ω) ≤ x ∧
        affineAbsMax (X ω) (Y ω) ≤ y})) := by
  let E : ℕ → Set Ω := fun n ↦
    {ω | (if hn : (A n).Nonempty then affineSetMin (A n) hn (X ω) (Y ω) else 0) ≤ x ∧
      (if hn : (A n).Nonempty then affineSetMax (A n) hn (X ω) (Y ω) else 0) ≤ y}
  let S : Set Ω := {ω | affineIntervalMin (X ω) (Y ω) ≤ x ∧ affineAbsMax (X ω) (Y ω) ≤ y}
  have hS_meas : MeasurableSet S :=
    (measurableSet_Iic.preimage (measurable_affineIntervalMin hX hY)).inter
      (measurableSet_Iic.preimage (measurable_affineAbsMax hX hY))
  have hae_neq : ∀ᵐ ω ∂P, affineIntervalMin (X ω) (Y ω) ≠ x := by
    rw [ae_iff]; simpa [not_not] using hno_atom
  refine tendsto_measureReal_of_ae_indicator P (fun n ↦ measurableSet_finset_le hX hY (A n) x y)
    hS_meas ?_
  filter_upwards [hae_neq] with ω hωx
  by_cases hωS : ω ∈ S
  · refine tendsto_indicator_of_mem hωS ?_
    have htend := (tendsto_affineSetMin hAne hsub hd hmesh (X ω) (Y ω)).eventually
      (gt_mem_nhds (lt_of_le_of_ne hωS.1 hωx))
    filter_upwards [hAne, htend] with n hn hmin
    exact ⟨hmin.le, by
      simp only [hn, ↓reduceDIte]
      exact le_trans (affineSetMax_le_affineAbsMax hn (hsub n) _ _) hωS.2⟩
  · refine tendsto_indicator_of_notMem hωS ?_
    have hωS' : x < affineIntervalMin (X ω) (Y ω) ∨ y < affineAbsMax (X ω) (Y ω) := by
      change ¬(affineIntervalMin (X ω) (Y ω) ≤ x ∧ affineAbsMax (X ω) (Y ω) ≤ y) at hωS
      rw [not_and_or, not_le, not_le] at hωS; exact hωS
    rcases hωS' with hgt_x | hgt_y
    · filter_upwards [hAne] with n hn
      change ¬((if hn' : (A n).Nonempty then affineSetMin (A n) hn' (X ω) (Y ω) else 0) ≤ x ∧
        (if hn' : (A n).Nonempty then affineSetMax (A n) hn' (X ω) (Y ω) else 0) ≤ y)
      simp only [hn, ↓reduceDIte, not_and_or, not_le]
      exact Or.inl (lt_of_lt_of_le hgt_x (affineIntervalMin_le_affineSetMin hn (hsub n) _ _))
    · have htend := (tendsto_affineSetMax hAne hsub hd hmesh (X ω) (Y ω)).eventually
        (lt_mem_nhds hgt_y)
      filter_upwards [htend] with n hmax
      change ¬((if hn' : (A n).Nonempty then affineSetMin (A n) hn' (X ω) (Y ω) else 0) ≤ x ∧
        (if hn' : (A n).Nonempty then affineSetMax (A n) hn' (X ω) (Y ω) else 0) ≤ y)
      rw [not_and_or, not_le]; exact Or.inr (not_le.mpr hmax)

/-! ### Chebyshev-Node Discretization (`eqnJue20abr1958`) -/

/-- Chebyshev node `cos(π (j + 1) / (n + 1))` for `j : Fin n`. -/
noncomputable def chebyshevNode (n : ℕ) (j : Fin n) : ℝ :=
  Real.cos (Real.pi * (j.val + 1 : ℝ) / (n + 1 : ℝ))

/-- Unapplied definitional equality for `chebyshevNode`. -/
theorem chebyshevNode_def :
    chebyshevNode =
      fun (n : ℕ) (j : Fin n) ↦ Real.cos (Real.pi * (j.val + 1 : ℝ) / (n + 1 : ℝ)) := by
  unfold chebyshevNode; rfl

/-- Evaluation formula for `chebyshevNode`. -/
@[simp] theorem chebyshevNode_apply (n : ℕ) (j : Fin n) :
    chebyshevNode n j = Real.cos (Real.pi * (j.val + 1 : ℝ) / (n + 1 : ℝ)) := by
  unfold chebyshevNode; rfl

/-- Every Chebyshev node `cos(π (j + 1) / (n + 1))` lies strictly in `(-1, 1)`. -/
lemma chebyshevNode_mem_Ioo {n : ℕ} (j : Fin n) :
    chebyshevNode n j ∈ Set.Ioo (-1) 1 := by
  have hn1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hθ_pos : (0 : ℝ) < Real.pi * (j.val + 1 : ℝ) / (n + 1 : ℝ) := by positivity
  have hθ_lt_pi : Real.pi * (j.val + 1 : ℝ) / (n + 1 : ℝ) < Real.pi := by
    rw [div_lt_iff₀ hn1]; have hj : (j.val : ℝ) < n := Nat.cast_lt.mpr j.isLt
    nlinarith [Real.pi_pos]
  rw [chebyshevNode_apply]
  exact ⟨by simpa [Real.cos_pi] using Real.cos_lt_cos_of_nonneg_of_le_pi hθ_pos.le le_rfl hθ_lt_pi,
    by simpa [Real.cos_zero] using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hθ_lt_pi.le hθ_pos⟩

private lemma chebyshevNode_mem_Icc (n : ℕ) (j : Fin n) : chebyshevNode n j ∈ Set.Icc (-1) 1 :=
  ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩

/-- Minimum of `|a + b * α|` over the `n` Chebyshev nodes. -/
noncomputable def affineChebyshevMin (n : ℕ) (a b : ℝ) : ℝ :=
  if hn : 0 < n then
    Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun j : Fin n ↦ |a + b * chebyshevNode n j|)
  else 0

/-- Formula for `affineChebyshevMin` when `0 < n`. -/
theorem affineChebyshevMin_of_pos {n : ℕ} (hn : 0 < n) (a b : ℝ) :
    affineChebyshevMin n a b =
      Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun j : Fin n ↦ |a + b * chebyshevNode n j|) := by
  unfold affineChebyshevMin; split_ifs; rfl

/-- Maximum of `|a + b * α|` over the `n` Chebyshev nodes. -/
noncomputable def affineChebyshevMax (n : ℕ) (a b : ℝ) : ℝ :=
  if hn : 0 < n then
    Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun j : Fin n ↦ |a + b * chebyshevNode n j|)
  else 0

/-- Formula for `affineChebyshevMax` when `0 < n`. -/
theorem affineChebyshevMax_of_pos {n : ℕ} (hn : 0 < n) (a b : ℝ) :
    affineChebyshevMax n a b =
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun j : Fin n ↦ |a + b * chebyshevNode n j|) := by
  unfold affineChebyshevMax; split_ifs; rfl

/-- Mesh bound showing every point of `[-1, 1]` lies within `π / (n + 1)` of a Chebyshev node. -/
theorem exists_chebyshevNode_dist_le {n : ℕ} (hn : 0 < n) {α : ℝ} (hα : α ∈ Set.Icc (-1) 1) :
    ∃ j : Fin n, |α - chebyshevNode n j| ≤ Real.pi / (n + 1 : ℝ) := by
  let θ := Real.arccos α
  have hθ0 : 0 ≤ θ := Real.arccos_nonneg α
  have hθπ : θ ≤ Real.pi := Real.arccos_le_pi α
  have hn1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  let t := θ * (n + 1 : ℝ) / Real.pi
  have ht0 : 0 ≤ t := by positivity
  have htn1 : t ≤ (n + 1 : ℝ) := by rw [div_le_iff₀ Real.pi_pos]; nlinarith [Real.pi_pos]
  let k := ⌊t⌋₊
  have hk_le : (k : ℝ) ≤ t := Nat.floor_le ht0
  have ht_lt : t < (k : ℝ) + 1 := Nat.lt_floor_add_one t
  have h_exists_j : ∃ j : Fin n, |t - (j.val + 1 : ℝ)| ≤ 1 := by
    by_cases hk0 : k = 0
    · refine ⟨⟨0, hn⟩, ?_⟩
      rw [hk0, Nat.cast_zero, zero_add] at ht_lt
      simp only [Nat.cast_zero, zero_add, abs_le]; constructor <;> linarith
    · by_cases hkn : k ≤ n
      · refine ⟨⟨k - 1, by omega⟩, ?_⟩
        have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
          rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hk0), Nat.cast_one]; ring
        rw [hcast, abs_le]; constructor <;> linarith
      · have hkn1 : k = n + 1 := by
          have : k ≤ n + 1 := Nat.cast_le.mp (by simpa using hk_le.trans htn1); omega
        refine ⟨⟨n - 1, by omega⟩, ?_⟩
        have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by rw [Nat.cast_sub hn, Nat.cast_one]; ring
        have hk_cast : (k : ℝ) = (n : ℝ) + 1 := by rw [hkn1, Nat.cast_add, Nat.cast_one]
        rw [hcast, abs_le]; constructor <;> linarith
  obtain ⟨j, hj⟩ := h_exists_j
  refine ⟨j, ?_⟩
  have hθ_eq : θ - Real.pi * (j.val + 1 : ℝ) / (n + 1 : ℝ) =
      (Real.pi / (n + 1 : ℝ)) * (t - (j.val + 1 : ℝ)) := by
    dsimp [t]; field_simp [Real.pi_pos.ne', hn1.ne']
  calc |α - chebyshevNode n j|
      = |Real.cos θ - Real.cos (Real.pi * (j.val + 1 : ℝ) / (n + 1 : ℝ))| := by
          rw [Real.cos_arccos hα.1 hα.2, chebyshevNode_apply]
    _ ≤ |θ - Real.pi * (j.val + 1 : ℝ) / (n + 1 : ℝ)| := Real.abs_cos_sub_cos_le _ _
    _ = (Real.pi / (n + 1 : ℝ)) * |t - (j.val + 1 : ℝ)| := by
          rw [hθ_eq, abs_mul, abs_of_pos (by positivity)]
    _ ≤ (Real.pi / (n + 1 : ℝ)) * 1 := by gcongr
    _ = Real.pi / (n + 1 : ℝ) := mul_one _

/-- Convergence of `π / (n + 1)` to `0`. -/
lemma tendsto_pi_div_nat_add_one :
    Tendsto (fun n : ℕ ↦ Real.pi / (n + 1 : ℝ)) atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private noncomputable def chebyshevFinset (n : ℕ) : Finset ℝ := by
  classical exact Finset.univ.image (chebyshevNode n)

private lemma chebyshevFinset_nonempty {n : ℕ} (hn : 0 < n) : (chebyshevFinset n).Nonempty := by
  classical
  exact ⟨chebyshevNode n ⟨0, hn⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

private lemma chebyshevFinset_subset (n : ℕ) :
    ∀ α ∈ chebyshevFinset n, α ∈ Set.Icc (-1 : ℝ) 1 := by
  classical
  intro α hα
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hα
  exact chebyshevNode_mem_Icc n j

private lemma chebyshevFinset_mesh :
    ∀ᶠ n in atTop, ∀ α ∈ Set.Icc (-1 : ℝ) 1,
      ∃ β ∈ chebyshevFinset n, |α - β| ≤ Real.pi / (n + 1 : ℝ) := by
  filter_upwards [eventually_gt_atTop 0] with n hn α hα
  obtain ⟨j, hj⟩ := exists_chebyshevNode_dist_le hn hα
  classical
  exact ⟨chebyshevNode n j, Finset.mem_image_of_mem _ (Finset.mem_univ j), hj⟩

private lemma affineSetMin_chebyshevFinset {n : ℕ} (hn : 0 < n) (a b : ℝ) :
    affineSetMin (chebyshevFinset n) (chebyshevFinset_nonempty hn) a b =
      affineChebyshevMin n a b := by
  rw [affineSetMin_apply, affineChebyshevMin_of_pos hn]
  refine le_antisymm (Finset.le_inf' _ _ fun j _ ↦ Finset.inf'_le _ ?_)
    (Finset.le_inf' _ _ fun α hα ↦ ?_)
  · classical exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
  · classical obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hα
    exact Finset.inf'_le _ (Finset.mem_univ j)

private lemma affineSetMax_chebyshevFinset {n : ℕ} (hn : 0 < n) (a b : ℝ) :
    affineSetMax (chebyshevFinset n) (chebyshevFinset_nonempty hn) a b =
      affineChebyshevMax n a b := by
  rw [affineSetMax_apply, affineChebyshevMax_of_pos hn]
  refine le_antisymm (Finset.sup'_le _ _ fun α hα ↦ ?_)
    (Finset.sup'_le _ _ fun j _ ↦ Finset.le_sup' (fun γ ↦ |a + b * γ|) ?_)
  · classical obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hα
    exact Finset.le_sup' (fun k : Fin n ↦ |a + b * chebyshevNode n k|) (Finset.mem_univ j)
  · classical exact Finset.mem_image_of_mem _ (Finset.mem_univ j)

/-- Convergence of Chebyshev-node minimum to `affineIntervalMin`. -/
theorem tendsto_affineChebyshevMin (a b : ℝ) :
    Tendsto (fun n ↦ affineChebyshevMin n a b) atTop (nhds (affineIntervalMin a b)) := by
  have h := tendsto_affineSetMin
    ((eventually_gt_atTop 0).mono fun _ hn ↦ chebyshevFinset_nonempty hn)
    chebyshevFinset_subset tendsto_pi_div_nat_add_one chebyshevFinset_mesh a b
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [chebyshevFinset_nonempty hn, ↓reduceDIte, affineSetMin_chebyshevFinset hn]

/-- Convergence of Chebyshev-node maximum to `affineAbsMax`. -/
theorem tendsto_affineChebyshevMax (a b : ℝ) :
    Tendsto (fun n ↦ affineChebyshevMax n a b) atTop (nhds (affineAbsMax a b)) := by
  have h := tendsto_affineSetMax
    ((eventually_gt_atTop 0).mono fun _ hn ↦ chebyshevFinset_nonempty hn)
    chebyshevFinset_subset tendsto_pi_div_nat_add_one chebyshevFinset_mesh a b
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [chebyshevFinset_nonempty hn, ↓reduceDIte, affineSetMax_chebyshevFinset hn]

private lemma measurableSet_chebyshev_Ioc {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) (n : ℕ) (x y : ℝ) :
    MeasurableSet {ω | ∀ j : Fin n,
      x < |X ω + Y ω * chebyshevNode n j| ∧ |X ω + Y ω * chebyshevNode n j| ≤ y} := by
  have heq : {ω | ∀ j : Fin n,
      x < |X ω + Y ω * chebyshevNode n j| ∧ |X ω + Y ω * chebyshevNode n j| ≤ y} =
      ⋂ j : Fin n, {ω | x < |X ω + Y ω * chebyshevNode n j|} ∩
        {ω | |X ω + Y ω * chebyshevNode n j| ≤ y} := by ext ω; simp
  rw [heq]
  refine MeasurableSet.iInter fun j ↦ ?_
  have hmeas : Measurable (fun ω ↦ |X ω + Y ω * chebyshevNode n j|) :=
    (hX.add (hY.mul measurable_const)).norm
  exact (measurableSet_Ioi.preimage hmeas).inter (measurableSet_Iic.preimage hmeas)

/-- Convergence of the two-sided Chebyshev-node range probability (`eqnJue20abr1958`) under the
boundary non-atom condition `P {ω | affineIntervalMin (X ω) (Y ω) = x} = 0`. -/
theorem tendsto_prob_affineChebyshev_Ioc {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    {x y : ℝ} (hno_atom : P {ω | affineIntervalMin (X ω) (Y ω) = x} = 0) :
    Tendsto
      (fun n ↦ P.real {ω | ∀ j : Fin n,
        x < |X ω + Y ω * chebyshevNode n j| ∧ |X ω + Y ω * chebyshevNode n j| ≤ y})
      atTop
      (nhds (P.real {ω | ∀ α ∈ Set.Icc (-1 : ℝ) 1,
        x < |X ω + Y ω * α| ∧ |X ω + Y ω * α| ≤ y})) := by
  have h := tendsto_prob_affineSet_Ioc P hX hY
    ((eventually_gt_atTop 0).mono fun _ hn ↦ chebyshevFinset_nonempty hn)
    chebyshevFinset_subset tendsto_pi_div_nat_add_one chebyshevFinset_mesh (x := x) (y := y)
    hno_atom
  refine h.congr fun n ↦ ?_
  congr 1; ext ω; classical simp [chebyshevFinset]

/-- Convergence of the joint sublevel probability of `affineChebyshevMin` and
`affineChebyshevMax` under `P {ω | affineIntervalMin (X ω) (Y ω) = x} = 0`. -/
theorem tendsto_prob_affineChebyshev_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    {x y : ℝ} (hno_atom : P {ω | affineIntervalMin (X ω) (Y ω) = x} = 0) :
    Tendsto
      (fun n ↦ P.real {ω | affineChebyshevMin n (X ω) (Y ω) ≤ x ∧
        affineChebyshevMax n (X ω) (Y ω) ≤ y})
      atTop
      (nhds (P.real {ω | affineIntervalMin (X ω) (Y ω) ≤ x ∧
        affineAbsMax (X ω) (Y ω) ≤ y})) := by
  have h := tendsto_prob_affineSet_le P hX hY
    ((eventually_gt_atTop 0).mono fun _ hn ↦ chebyshevFinset_nonempty hn)
    chebyshevFinset_subset tendsto_pi_div_nat_add_one chebyshevFinset_mesh (x := x) (y := y)
    hno_atom
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  congr 1; ext ω
  simp only [chebyshevFinset_nonempty hn, ↓reduceDIte,
    affineSetMin_chebyshevFinset hn, affineSetMax_chebyshevFinset hn]

/-- Boundary-atom counterexample showing that the continuity condition
`P {ω | affineIntervalMin (X ω) (Y ω) = x} = 0` is essential for `eqnJue20abr1958`. -/
theorem counterexample_boundary_atom_eqnJue20abr1958 :
    (∀ n : ℕ, 1 ≤ n →
      (Measure.dirac ()).real {_ω : Unit | ∀ j : Fin n,
        2 < |3 + 1 * chebyshevNode n j| ∧ |3 + 1 * chebyshevNode n j| ≤ 5} = 1) ∧
    (Measure.dirac ()).real {_ω : Unit | ∀ α ∈ Set.Icc (-1 : ℝ) 1,
      2 < |3 + 1 * α| ∧ |3 + 1 * α| ≤ 5} = 0 := by
  constructor
  · intro n _
    have huniv : {_ω : Unit | ∀ j : Fin n,
        2 < |3 + 1 * chebyshevNode n j| ∧ |3 + 1 * chebyshevNode n j| ≤ 5} = Set.univ := by
      ext ⟨⟩
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro j
      obtain ⟨hcos_gt, hcos_le⟩ := chebyshevNode_mem_Ioo j
      rw [abs_of_nonneg (by linarith)]
      exact ⟨by linarith, by linarith⟩
    rw [huniv]; simp
  · have hemp : {_ω : Unit | ∀ α ∈ Set.Icc (-1 : ℝ) 1,
        2 < |3 + 1 * α| ∧ |3 + 1 * α| ≤ 5} = ∅ := by
      ext ⟨⟩
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h; have h1 := (h (-1) ⟨le_rfl, by norm_num⟩).1; norm_num at h1
    rw [hemp]; simp

private noncomputable abbrev μX_nondeg : Measure ℝ :=
  (1 / 2 : ℝ≥0) • Measure.dirac (3 : ℝ) + (1 / 2 : ℝ≥0) • Measure.dirac (5 : ℝ)

private noncomputable abbrev μY_nondeg : Measure ℝ :=
  (1 / 2 : ℝ≥0) • Measure.dirac (1 : ℝ) + (1 / 2 : ℝ≥0) • Measure.dirac (-1 : ℝ)

private lemma isProbabilityMeasure_prod_nondeg :
    IsProbabilityMeasure (μX_nondeg.prod μY_nondeg) := by
  have : IsProbabilityMeasure μX_nondeg :=
    isProbabilityMeasure_iff.mpr <| by simp [ENNReal.smul_def, ENNReal.inv_two_add_inv_two]
  have : IsProbabilityMeasure μY_nondeg :=
    isProbabilityMeasure_iff.mpr <| by simp [ENNReal.smul_def, ENNReal.inv_two_add_inv_two]
  exact inferInstance

private lemma prod_nondeg_apply {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) :
    (μX_nondeg.prod μY_nondeg) s =
      (1 / 2 : ℝ≥0∞) * ((1 / 2 : ℝ≥0∞) * s.indicator 1 (3, 1) +
        (1 / 2 : ℝ≥0∞) * s.indicator 1 (3, -1)) +
      (1 / 2 : ℝ≥0∞) * ((1 / 2 : ℝ≥0∞) * s.indicator 1 (5, 1) +
        (1 / 2 : ℝ≥0∞) * s.indicator 1 (5, -1)) := by
  have : IsProbabilityMeasure μY_nondeg :=
    isProbabilityMeasure_iff.mpr <| by simp [ENNReal.smul_def, ENNReal.inv_two_add_inv_two]
  have hhalf : ((1 / 2 : ℝ≥0) : ℝ≥0∞) = 1 / 2 := by norm_num
  rw [Measure.prod_apply hs]
  simp only [lintegral_add_measure, lintegral_smul_measure, lintegral_dirac,
    add_apply, smul_apply, Measure.dirac_apply, ENNReal.smul_def, smul_eq_mul, hhalf]; rfl

private lemma affineIntervalMin_3_1 : affineIntervalMin 3 1 = 2 := by
  rw [affineIntervalMin_of_not_root (by simp [affineRootInUnit]), affineAbsMin_apply]; norm_num
private lemma affineIntervalMin_3_neg1 : affineIntervalMin 3 (-1) = 2 := by
  rw [affineIntervalMin_of_not_root (by simp [affineRootInUnit]), affineAbsMin_apply]; norm_num
private lemma affineIntervalMin_5_1 : affineIntervalMin 5 1 = 4 := by
  rw [affineIntervalMin_of_not_root (by simp [affineRootInUnit]), affineAbsMin_apply]; norm_num
private lemma affineIntervalMin_5_neg1 : affineIntervalMin 5 (-1) = 4 := by
  rw [affineIntervalMin_of_not_root (by simp [affineRootInUnit]), affineAbsMin_apply]; norm_num

/-- A real-valued random variable attaining two distinct values with probability `1 / 2`
each is not almost surely constant. -/
lemma not_ae_const_of_two_halves {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {f : Ω → ℝ} {a b : ℝ} (hab : a ≠ b)
    (ha : P {ω | f ω = a} = 1 / 2) (hb : P {ω | f ω = b} = 1 / 2) :
    ¬ ∃ c : ℝ, ∀ᵐ ω ∂P, f ω = c := by
  rintro ⟨c, hc⟩
  have hzero : P {ω | f ω ≠ c} = 0 := ae_iff.mp hc
  by_cases hca : c = a
  · subst hca
    have hle : P {ω | f ω = b} ≤ P {ω | f ω ≠ c} :=
      measure_mono fun ω hω heq ↦ hab (heq.symm.trans hω)
    rw [hb, hzero] at hle; norm_num at hle
  · have hle : P {ω | f ω = a} ≤ P {ω | f ω ≠ c} :=
      measure_mono fun ω hω heq ↦ hca (heq.symm.trans hω)
    rw [ha, hzero] at hle; norm_num at hle

private lemma mem_chebyshev_2_7 {a b : ℝ} (ha : a = 3 ∨ a = 5) (hb : b = 1 ∨ b = -1) (n : ℕ) :
    (a, b) ∈ {ω : ℝ × ℝ | ∀ j : Fin n,
      2 < |ω.1 + ω.2 * chebyshevNode n j| ∧ |ω.1 + ω.2 * chebyshevNode n j| ≤ 7} := by
  intro j; obtain ⟨hlo, hhi⟩ := chebyshevNode_mem_Ioo j
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    · rw [abs_of_pos (by linarith)]; exact ⟨by linarith, by linarith⟩

/-- Non-degenerate probability-space boundary-atom counterexample (`Ω = ℝ × ℝ`, `X = Prod.fst`
uniform on `{3, 5}`, `Y = Prod.snd` uniform on `{1, -1}`, `(x, y) = (2, 7)`) showing that the
non-atom hypothesis `P {ω | affineIntervalMin (X ω) (Y ω) = x} = 0` cannot be omitted from
`eqnJue20abr1958` even when `X` and `Y` are non-degenerate random variables. -/
theorem counterexample_nondeg_boundary_atom_eqnJue20abr1958 :
    let μX : Measure ℝ := (1 / 2 : ℝ≥0) • Measure.dirac 3 + (1 / 2 : ℝ≥0) • Measure.dirac 5
    let μY : Measure ℝ := (1 / 2 : ℝ≥0) • Measure.dirac 1 + (1 / 2 : ℝ≥0) • Measure.dirac (-1)
    let P : Measure (ℝ × ℝ) := μX.prod μY
    let X : ℝ × ℝ → ℝ := Prod.fst
    let Y : ℝ × ℝ → ℝ := Prod.snd
    IsProbabilityMeasure P ∧
      (P {ω | X ω = 3} = 1 / 2 ∧ P {ω | X ω = 5} = 1 / 2 ∧ ¬ ∃ c : ℝ, ∀ᵐ ω ∂P, X ω = c) ∧
      (P {ω | Y ω = 1} = 1 / 2 ∧ P {ω | Y ω = -1} = 1 / 2 ∧ ¬ ∃ c : ℝ, ∀ᵐ ω ∂P, Y ω = c) ∧
      P {ω | affineIntervalMin (X ω) (Y ω) = 2} = 1 / 2 ∧
      (∀ n : ℕ, 1 ≤ n →
        P.real {ω | ∀ j : Fin n,
          2 < |X ω + Y ω * chebyshevNode n j| ∧ |X ω + Y ω * chebyshevNode n j| ≤ 7} = 1) ∧
      P.real {ω | ∀ α ∈ Set.Icc (-1 : ℝ) 1,
        2 < |X ω + Y ω * α| ∧ |X ω + Y ω * α| ≤ 7} = 1 / 2 := by
  dsimp only
  have hX3 : (μX_nondeg.prod μY_nondeg) {ω : ℝ × ℝ | ω.1 = 3} = 1 / 2 := by
    have hm : MeasurableSet {ω : ℝ × ℝ | ω.1 = 3} := measurable_fst (measurableSet_singleton 3)
    rw [prod_nondeg_apply hm]; norm_num [ENNReal.inv_two_add_inv_two]
  have hX5 : (μX_nondeg.prod μY_nondeg) {ω : ℝ × ℝ | ω.1 = 5} = 1 / 2 := by
    have hm : MeasurableSet {ω : ℝ × ℝ | ω.1 = 5} := measurable_fst (measurableSet_singleton 5)
    rw [prod_nondeg_apply hm]; norm_num [ENNReal.inv_two_add_inv_two]
  have hY1 : (μX_nondeg.prod μY_nondeg) {ω : ℝ × ℝ | ω.2 = 1} = 1 / 2 := by
    have hm : MeasurableSet {ω : ℝ × ℝ | ω.2 = 1} := measurable_snd (measurableSet_singleton 1)
    rw [prod_nondeg_apply hm]; simp only [Set.indicator_apply, Set.mem_ofPred_eq]; norm_num
    rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
  have hYm1 : (μX_nondeg.prod μY_nondeg) {ω : ℝ × ℝ | ω.2 = -1} = 1 / 2 := by
    have hm : MeasurableSet {ω : ℝ × ℝ | ω.2 = -1} := measurable_snd (measurableSet_singleton (-1))
    rw [prod_nondeg_apply hm]; simp only [Set.indicator_apply, Set.mem_ofPred_eq]; norm_num
    rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
  refine ⟨isProbabilityMeasure_prod_nondeg,
    ⟨hX3, hX5, not_ae_const_of_two_halves _ (by norm_num) hX3 hX5⟩,
    ⟨hY1, hYm1, not_ae_const_of_two_halves _ (by norm_num) hY1 hYm1⟩, ?_, ?_, ?_⟩
  · have hmeas : MeasurableSet {ω : ℝ × ℝ | affineIntervalMin ω.1 ω.2 = 2} :=
      (measurableSet_singleton (2 : ℝ)).preimage
        (measurable_affineIntervalMin measurable_fst measurable_snd)
    rw [prod_nondeg_apply hmeas]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, affineIntervalMin_3_1,
      affineIntervalMin_3_neg1, affineIntervalMin_5_1, affineIntervalMin_5_neg1]
    norm_num [ENNReal.inv_two_add_inv_two]
  · intro n _
    rw [measureReal_def,
      prod_nondeg_apply (measurableSet_chebyshev_Ioc measurable_fst measurable_snd n 2 7),
      Set.indicator_of_mem (mem_chebyshev_2_7 (Or.inl rfl) (Or.inl rfl) n),
      Set.indicator_of_mem (mem_chebyshev_2_7 (Or.inl rfl) (Or.inr rfl) n),
      Set.indicator_of_mem (mem_chebyshev_2_7 (Or.inr rfl) (Or.inl rfl) n),
      Set.indicator_of_mem (mem_chebyshev_2_7 (Or.inr rfl) (Or.inr rfl) n)]
    simp [ENNReal.inv_two_add_inv_two]
  · have hS_eq : {ω : ℝ × ℝ | ∀ α ∈ Set.Icc (-1 : ℝ) 1,
        2 < |ω.1 + ω.2 * α| ∧ |ω.1 + ω.2 * α| ≤ 7} =
        {ω : ℝ × ℝ | 2 < affineIntervalMin ω.1 ω.2 ∧ affineAbsMax ω.1 ω.2 ≤ 7} := by
      ext ω; exact forall_Icc_Ioc_iff ω.1 ω.2 2 7
    have hmeas : MeasurableSet {ω : ℝ × ℝ |
        2 < affineIntervalMin ω.1 ω.2 ∧ affineAbsMax ω.1 ω.2 ≤ 7} :=
      (measurableSet_Ioi.preimage
        (measurable_affineIntervalMin measurable_fst measurable_snd)).inter
        (measurableSet_Iic.preimage (measurable_affineAbsMax measurable_fst measurable_snd))
    rw [hS_eq, measureReal_def, prod_nondeg_apply hmeas]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, affineIntervalMin_3_1,
      affineIntervalMin_3_neg1, affineIntervalMin_5_1, affineIntervalMin_5_neg1, affineAbsMax_apply]
    norm_num [ENNReal.inv_two_add_inv_two]

/-- Non-vacuity witness for `lemma_lem1427`, `tendsto_prob_affineChebyshev_Ioc`, and
`tendsto_prob_affineChebyshev_le` on the non-degenerate product probability space `μX.prod μY`
at `(x, y) = (3, 7)`, where `affineIntervalMin` takes values `2` and `4` so `3` is not an atom. -/
theorem nonvacuity_tendsto_prob_affineChebyshev :
    let μX : Measure ℝ := (1 / 2 : ℝ≥0) • Measure.dirac 3 + (1 / 2 : ℝ≥0) • Measure.dirac 5
    let μY : Measure ℝ := (1 / 2 : ℝ≥0) • Measure.dirac 1 + (1 / 2 : ℝ≥0) • Measure.dirac (-1)
    let P : Measure (ℝ × ℝ) := μX.prod μY
    let X : ℝ × ℝ → ℝ := Prod.fst
    let Y : ℝ × ℝ → ℝ := Prod.snd
    IsProbabilityMeasure P ∧ Measurable X ∧ Measurable Y ∧
      P {ω | affineIntervalMin (X ω) (Y ω) = 3} = 0 ∧
      P.real {ω | affineIntervalMin (X ω) (Y ω) ≤ 3 ∧ affineAbsMax (X ω) (Y ω) ≤ 7} = 1 / 2 ∧
      0 < P.real {ω | affineIntervalMin (X ω) (Y ω) ≤ 3 ∧ affineAbsMax (X ω) (Y ω) ≤ 7} ∧
      P.real {ω | affineIntervalMin (X ω) (Y ω) ≤ 3 ∧ affineAbsMax (X ω) (Y ω) ≤ 7} < 1 := by
  dsimp only
  have hno_atom : (μX_nondeg.prod μY_nondeg) {ω : ℝ × ℝ | affineIntervalMin ω.1 ω.2 = 3} = 0 := by
    have hmeas : MeasurableSet {ω : ℝ × ℝ | affineIntervalMin ω.1 ω.2 = 3} :=
      (measurableSet_singleton (3 : ℝ)).preimage
        (measurable_affineIntervalMin measurable_fst measurable_snd)
    rw [prod_nondeg_apply hmeas]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, affineIntervalMin_3_1,
      affineIntervalMin_3_neg1, affineIntervalMin_5_1, affineIntervalMin_5_neg1]
    norm_num
  have hval : (μX_nondeg.prod μY_nondeg).real
      {ω : ℝ × ℝ | affineIntervalMin ω.1 ω.2 ≤ 3 ∧ affineAbsMax ω.1 ω.2 ≤ 7} = 1 / 2 := by
    have hmeas : MeasurableSet {ω : ℝ × ℝ |
        affineIntervalMin ω.1 ω.2 ≤ 3 ∧ affineAbsMax ω.1 ω.2 ≤ 7} :=
      (measurableSet_Iic.preimage
        (measurable_affineIntervalMin measurable_fst measurable_snd)).inter
        (measurableSet_Iic.preimage (measurable_affineAbsMax measurable_fst measurable_snd))
    rw [measureReal_def, prod_nondeg_apply hmeas]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, affineIntervalMin_3_1,
      affineIntervalMin_3_neg1, affineIntervalMin_5_1, affineIntervalMin_5_neg1, affineAbsMax_apply]
    norm_num [ENNReal.inv_two_add_inv_two]
  refine ⟨isProbabilityMeasure_prod_nondeg, measurable_fst, measurable_snd, hno_atom, hval,
    ?_, ?_⟩ <;> [rw [hval]; rw [hval]] <;> norm_num

end

end Papers.arxiv_2305_11971
