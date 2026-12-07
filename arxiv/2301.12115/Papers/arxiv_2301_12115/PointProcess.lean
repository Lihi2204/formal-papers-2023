module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Hegland, Conrad J. Burden, and
   Zbigniew Stachurski, "Computing expected moments of the Rényi parking problem on the circle",
   arXiv:2301.12115 (2023-01-28), https://arxiv.org/abs/2301.12115. Original paper copyright (c)
   2023 Markus Hegland, Conrad J. Burden, and Zbigniew Stachurski, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2301_12115.SequentialSplitting
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Measure.Dirac

/-!
# Conditioning, Splitting, Mirror Symmetry, and Counting Measure of the Rényi Process

Builds on the sequential Rényi parking construction in `SequentialProcess` and `SequentialSplitting`
to establish:
- Section 5: Conditioning on the first parked car `Y₁ = y`, pathwise configuration and count
  splitting, **Lemma 2** (Section 2.1 lines 128–136) showing conditional independence and exact
  marginal laws `(renyiPointConfigCondLeft a b y, renyiPointConfigCondRight a b y)` matching
  `renyiPointConfig a y` and `renyiPointConfig (y + 1) b`, and expectation disintegration
  `integral_renyiPointConfig_eq_intervalIntegral` and `integral_renyiFinset_eq_intervalIntegral`.
- Section 6: Almost-sure mirror reflection symmetry `renyiFinset_mirrorSample`, and the random
  counting measure `N(a, b)` (`renyiMeasure`, `renyiMeasureCond`, `renyiMeasureCond_splitting`).

## Main declarations

- `Papers.arxiv_2301_12115.renyiConditionRoot`, `Papers.arxiv_2301_12115.renyiFinsetCond`,
  `Papers.arxiv_2301_12115.renyiFinsetCondLeft`, `Papers.arxiv_2301_12115.renyiFinsetCondRight`,
  `Papers.arxiv_2301_12115.renyiSetCond`, `Papers.arxiv_2301_12115.renyiPointConfigCond`,
  `Papers.arxiv_2301_12115.renyiPointConfigCondLeft`,
  `Papers.arxiv_2301_12115.renyiPointConfigCondRight`, `Papers.arxiv_2301_12115.renyiCountCond`.
- `Papers.arxiv_2301_12115.renyiFinsetCond_splitting`,
  `Papers.arxiv_2301_12115.renyiSetCond_splitting`,
  `Papers.arxiv_2301_12115.renyiCountCond_splitting`,
  `Papers.arxiv_2301_12115.map_renyiPointConfigCond_left_right`,
  `Papers.arxiv_2301_12115.indepFun_renyiPointConfig_left_right`,
  `Papers.arxiv_2301_12115.hasLaw_renyiPointConfig_left`,
  `Papers.arxiv_2301_12115.hasLaw_renyiPointConfig_right`,
  `Papers.arxiv_2301_12115.integral_renyiPointConfig_eq_intervalIntegral`,
  `Papers.arxiv_2301_12115.integral_renyiFinset_eq_intervalIntegral`.
- `Papers.arxiv_2301_12115.renyiFinset_mirrorSample`,
  `Papers.arxiv_2301_12115.renyiMeasure`, `Papers.arxiv_2301_12115.renyiMeasureCond`,
  `Papers.arxiv_2301_12115.support_renyiMeasure`,
  `Papers.arxiv_2301_12115.renyiMeasureCond_splitting`.

## Source correspondence

- `main.tex` (arXiv:2301.12115v2, Section 2.1, lines 123–163):
  - Lemma 2 (Splitting Property, lines 123–136): `renyiConditionRoot`, `renyiFinsetCond`,
    `renyiFinsetCondLeft`, `renyiFinsetCondRight`, `renyiFinsetCond_splitting`,
    `renyiCountCond_splitting`, `map_renyiPointConfigCond_left_right`,
    `indepFun_renyiPointConfig_left_right`, `hasLaw_renyiPointConfig_left`,
    `hasLaw_renyiPointConfig_right`, `integral_renyiPointConfig_eq_intervalIntegral`,
    `integral_renyiFinset_eq_intervalIntegral`.
  - Random counting measure `N(a, b)` and Equation (2) (lines 138–162):
    `renyiMeasure`, `renyiMeasureCond`, `renyiMeasure_eq_toMeasure`, `renyiMeasure_apply`,
    `renyiMeasure_real_apply`, `support_renyiMeasure`, `renyiMeasure_Icc_eq_renyiCount`,
    `renyiMeasure_real_Icc_eq_renyiCount`, `renyiMeasureCond_splitting`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2301_12115

open Bornology Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### 5. Conditioning on `Y₁ = y` and Lemma 2 (Splitting Property) -/

/-- Root-overridden sequence `renyiConditionRoot a b y ω` placing the first car at `y ∈ [a, b - 1]`
while leaving the subsequent step draws `ω (n + 1)` intact. -/
noncomputable def renyiConditionRoot (a b y : ℝ) (ω : ℕ → ℝ) : ℕ → ℝ :=
  Function.update ω 0 (if 1 < b - a then (y - a) / (b - 1 - a) else 0)

theorem renyiConditionRoot_def (a b y : ℝ) (ω : ℕ → ℝ) :
    renyiConditionRoot a b y ω =
      Function.update ω 0 (if 1 < b - a then (y - a) / (b - 1 - a) else 0) := (rfl)

@[simp] theorem renyiTail_renyiConditionRoot (a b y : ℝ) (ω : ℕ → ℝ) :
    renyiTail (renyiConditionRoot a b y ω) = renyiTail ω := by
  ext n; simp [renyiTail_apply, renyiConditionRoot_def]

@[simp] theorem renyiRoot_conditionRoot (a b y : ℝ) (ω : ℕ → ℝ) :
    renyiRoot (renyiConditionRoot a b y ω) =
      if 1 < b - a then (y - a) / (b - 1 - a) else 0 := by
  simp [renyiRoot_def, renyiConditionRoot_def]

@[simp] theorem renyiLeftSample_conditionRoot (a b y : ℝ) (ω : ℕ → ℝ) :
    renyiLeftSample (renyiConditionRoot a b y ω) = renyiLeftSample ω := by
  ext n; simp [renyiConditionRoot_def]

@[simp] theorem renyiRightSample_conditionRoot (a b y : ℝ) (ω : ℕ → ℝ) :
    renyiRightSample (renyiConditionRoot a b y ω) = renyiRightSample ω := by
  ext n; simp [renyiConditionRoot_def]

/-- Conditioning the root at `y ∈ [a, b - 1]` places `renyiFirstPoint` at `y`. -/
theorem renyiFirstPoint_conditionRoot {a b y : ℝ} (hy : y ∈ Set.Icc a (b - 1))
    (ω : ℕ → ℝ) : renyiFirstPoint a b (renyiConditionRoot a b y ω) = y := by
  rcases hy with ⟨hay, hyb⟩
  have hab : 1 ≤ b - a := by linarith
  rw [renyiFirstPoint_def, nextPoint_empty hab, Option.getD_some,
    ← renyiRoot_def (renyiConditionRoot a b y ω), renyiRoot_conditionRoot]
  split_ifs with hlt
  · have hpos : 0 < b - 1 - a := by linarith
    have h01 : (y - a) / (b - 1 - a) ∈ Set.Icc 0 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hay) hpos.le, (div_le_one hpos).mpr (by linarith)⟩
    rw [unitClamp_of_mem_Icc h01]
    field_simp
    ring
  · have hba : b - 1 = a := by linarith
    rw [hba, sub_self, zero_mul, add_zero]
    linarith

@[fun_prop]
theorem measurable_renyiConditionRoot_uncurry :
    Measurable fun p : ℝ × ℝ × ℝ × (ℕ → ℝ) ↦ renyiConditionRoot p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  refine measurable_pi_iff.mpr fun n ↦ ?_
  by_cases hn : n = 0
  · subst hn
    simp only [renyiConditionRoot_def, Function.update_self]
    exact Measurable.ite
      (measurableSet_lt measurable_const ((measurable_fst.comp measurable_snd).sub measurable_fst))
      (((measurable_fst.comp (measurable_snd.comp measurable_snd)).sub measurable_fst).div
        (((measurable_fst.comp measurable_snd).sub measurable_const).sub measurable_fst))
      measurable_const
  · simp only [renyiConditionRoot_def, Function.update_of_ne hn]
    exact (measurable_pi_apply n).comp (measurable_snd.comp (measurable_snd.comp measurable_snd))

@[fun_prop]
theorem measurable_renyiConditionRoot (a b y : ℝ) : Measurable (renyiConditionRoot a b y) :=
  measurable_renyiConditionRoot_uncurry.comp
    (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_id)))

/-- Conditional car configuration `α(a, b ∣ Y₁ = y)(ω)`. -/
noncomputable def renyiFinsetCond (a b y : ℝ) (ω : ℕ → ℝ) : Finset ℝ :=
  renyiFinset a b (renyiConditionRoot a b y ω)

theorem renyiFinsetCond_def (a b y : ℝ) (ω : ℕ → ℝ) :
    renyiFinsetCond a b y ω = renyiFinset a b (renyiConditionRoot a b y ω) := (rfl)

/-- Left sub-configuration `α(a, b ∣ Y₁ = y) ∩ [a, y)` strictly to the left of `y`. -/
noncomputable def renyiFinsetCondLeft (a b y : ℝ) (ω : ℕ → ℝ) : Finset ℝ :=
  (renyiFinsetCond a b y ω).filter (· < y)

theorem renyiFinsetCondLeft_def (a b y : ℝ) (ω : ℕ → ℝ) :
    renyiFinsetCondLeft a b y ω = (renyiFinsetCond a b y ω).filter (· < y) := (rfl)

/-- Right sub-configuration `α(a, b ∣ Y₁ = y) ∩ (y, b]` strictly to the right of `y`. -/
noncomputable def renyiFinsetCondRight (a b y : ℝ) (ω : ℕ → ℝ) : Finset ℝ :=
  (renyiFinsetCond a b y ω).filter (y < ·)

theorem renyiFinsetCondRight_def (a b y : ℝ) (ω : ℕ → ℝ) :
    renyiFinsetCondRight a b y ω = (renyiFinsetCond a b y ω).filter (y < ·) := (rfl)

/-- Underlying `Set ℝ` of the conditional configuration `α(a, b ∣ Y₁ = y)`. -/
noncomputable def renyiSetCond (a b y : ℝ) (ω : ℕ → ℝ) : Set ℝ :=
  (renyiFinsetCond a b y ω : Set ℝ)

theorem renyiSetCond_def (a b y : ℝ) (ω : ℕ → ℝ) :
    renyiSetCond a b y ω = (renyiFinsetCond a b y ω : Set ℝ) := (rfl)

/-- Canonical `PointConfig ℝ` carrier for the conditional process `α(a, b ∣ Y₁ = y)`. -/
noncomputable def renyiPointConfigCond (a b y : ℝ) (ω : ℕ → ℝ) : PointConfig ℝ :=
  renyiPointConfig a b (renyiConditionRoot a b y ω)

theorem renyiPointConfigCond_def (a b y : ℝ) (ω : ℕ → ℝ) :
    renyiPointConfigCond a b y ω = renyiPointConfig a b (renyiConditionRoot a b y ω) := (rfl)

/-- `PointConfig ℝ` carrier for the left sub-configuration `renyiFinsetCondLeft a b y ω`. -/
noncomputable def renyiPointConfigCondLeft (a b y : ℝ) (ω : ℕ → ℝ) : PointConfig ℝ :=
  PointConfig.ofFinset (renyiFinsetCondLeft a b y ω)

theorem renyiPointConfigCondLeft_def (a b y : ℝ) (ω : ℕ → ℝ) :
    renyiPointConfigCondLeft a b y ω = PointConfig.ofFinset (renyiFinsetCondLeft a b y ω) := (rfl)

/-- `PointConfig ℝ` carrier for the right sub-configuration `renyiFinsetCondRight a b y ω`. -/
noncomputable def renyiPointConfigCondRight (a b y : ℝ) (ω : ℕ → ℝ) : PointConfig ℝ :=
  PointConfig.ofFinset (renyiFinsetCondRight a b y ω)

theorem renyiPointConfigCondRight_def (a b y : ℝ) (ω : ℕ → ℝ) :
    renyiPointConfigCondRight a b y ω = PointConfig.ofFinset (renyiFinsetCondRight a b y ω) := (rfl)

/-- Conditional car count `K(a, b ∣ Y₁ = y)(ω)`. -/
noncomputable def renyiCountCond (a b y : ℝ) (ω : ℕ → ℝ) : ℕ :=
  renyiCount a b (renyiConditionRoot a b y ω)

theorem renyiCountCond_def (a b y : ℝ) (ω : ℕ → ℝ) :
    renyiCountCond a b y ω = renyiCount a b (renyiConditionRoot a b y ω) := (rfl)

@[fun_prop]
theorem measurable_renyiPointConfigCond (a b y : ℝ) : Measurable (renyiPointConfigCond a b y) :=
  (measurable_renyiPointConfig a b).comp (measurable_renyiConditionRoot a b y)

@[fun_prop]
theorem measurable_renyiPointConfigCondLeft (a b y : ℝ) :
    Measurable (renyiPointConfigCondLeft a b y) := by
  have heq : renyiPointConfigCondLeft a b y =
      PointConfig.window (Set.Iio y) ∘ renyiPointConfigCond a b y := by
    ext ω z
    simp [renyiPointConfigCondLeft_def, renyiPointConfigCond_def, renyiPointConfig_def,
      renyiFinsetCondLeft_def, renyiFinsetCond_def, PointConfig.pts_window,
      PointConfig.pts_ofFinset]
  rw [heq]
  exact (measurable_window_of_measurableSet measurableSet_Iio).comp
    (measurable_renyiPointConfigCond a b y)

@[fun_prop]
theorem measurable_renyiPointConfigCondRight (a b y : ℝ) :
    Measurable (renyiPointConfigCondRight a b y) := by
  have heq : renyiPointConfigCondRight a b y =
      PointConfig.window (Set.Ioi y) ∘ renyiPointConfigCond a b y := by
    ext ω z
    simp [renyiPointConfigCondRight_def, renyiPointConfigCond_def, renyiPointConfig_def,
      renyiFinsetCondRight_def, renyiFinsetCond_def, PointConfig.pts_window,
      PointConfig.pts_ofFinset]
  rw [heq]
  exact (measurable_window_of_measurableSet measurableSet_Ioi).comp
    (measurable_renyiPointConfigCond a b y)

theorem isValidCarSet_renyiFinsetCond (a b y : ℝ) (ω : ℕ → ℝ) :
    IsValidCarSet a b (renyiFinsetCond a b y ω) :=
  isValidCarSet_renyiFinset a b _

theorem renyiFinsetCond_subset_Icc (a b y : ℝ) (ω : ℕ → ℝ) :
    (renyiFinsetCond a b y ω : Set ℝ) ⊆ Set.Icc a (b - 1) :=
  renyiFinset_subset_Icc a b _

theorem mem_renyiFinsetCond_self {a b y : ℝ} (hy : y ∈ Set.Icc a (b - 1)) (ω : ℕ → ℝ) :
    y ∈ renyiFinsetCond a b y ω := by
  rcases eq_or_lt_of_le (show 1 ≤ b - a by linarith [hy.1, hy.2]) with heq | hgt
  · have hba : b = a + 1 := by linarith
    have hya : y = a := by linarith [hy.1, hy.2]
    subst hba hya
    simp [renyiFinsetCond_def]
  · have h1 : 1 ≤ b - a := hgt.le
    have hu01 : (y - a) / (b - 1 - a) ∈ Set.Icc (0 : ℝ) 1 := by
      have hden : 0 < b - 1 - a := by linarith
      exact ⟨div_nonneg (by linarith [hy.1]) hden.le,
        (div_le_one hden).mpr (by linarith [hy.2])⟩
    have hnext : nextPoint a b ∅ ((renyiConditionRoot a b y ω) 0) = some y := by
      rw [renyiConditionRoot_def, Function.update_self, ite_eq_left hgt, nextPoint_empty h1,
        unitClamp_of_mem_Icc hu01]
      congr 1
      have hden : b - 1 - a ≠ 0 := by linarith
      field_simp [hden]
      ring
    rw [renyiFinsetCond_def, renyiFinset_def, renyiRun_succ, hnext]
    exact subset_renyiRun _ {y} _ (Finset.mem_singleton_self y)

theorem renyiFinsetCond_eq_renyiRun_tail {a b y : ℝ} (hab : a + 1 < b)
    (hy : y ∈ Set.Icc a (b - 1)) (ω : ℕ → ℝ) :
    renyiFinsetCond a b y ω = renyiRun a b (Nat.floor (b - a)) {y} (renyiTail ω) := by
  have h1 : 1 ≤ b - a := by linarith
  have hgt : 1 < b - a := by linarith
  have hu01 : (y - a) / (b - 1 - a) ∈ Set.Icc (0 : ℝ) 1 := by
    have hden : 0 < b - 1 - a := by linarith
    exact ⟨div_nonneg (by linarith [hy.1]) hden.le, (div_le_one hden).mpr (by linarith [hy.2])⟩
  have hnext : nextPoint a b ∅ ((renyiConditionRoot a b y ω) 0) = some y := by
    rw [renyiConditionRoot_def, Function.update_self, ite_eq_left hgt, nextPoint_empty h1,
      unitClamp_of_mem_Icc hu01]
    congr 1
    have hden : b - 1 - a ≠ 0 := by linarith
    field_simp [hden]
    ring
  rw [renyiFinsetCond_def, renyiFinset_def, renyiRun_succ, hnext, renyiTail_renyiConditionRoot]
  rfl

theorem lt_of_mem_renyiFinsetCondLeft {a b y x : ℝ} {ω : ℕ → ℝ}
    (hx : x ∈ renyiFinsetCondLeft a b y ω) : x < y := by
  rw [renyiFinsetCondLeft_def, Finset.mem_filter] at hx
  exact hx.2

theorem lt_of_mem_renyiFinsetCondRight {a b y z : ℝ} {ω : ℕ → ℝ}
    (hz : z ∈ renyiFinsetCondRight a b y ω) : y < z := by
  rw [renyiFinsetCondRight_def, Finset.mem_filter] at hz
  exact hz.2

theorem le_sub_one_of_mem_renyiFinsetCondLeft {a b y x : ℝ} (hy : y ∈ Set.Icc a (b - 1))
    {ω : ℕ → ℝ} (hx : x ∈ renyiFinsetCondLeft a b y ω) : x ≤ y - 1 := by
  rw [renyiFinsetCondLeft_def, Finset.mem_filter] at hx
  have hdisj := ((isValidCarSet_def _ _ _).mp (isValidCarSet_renyiFinsetCond a b y ω)).2 hx.1
    (mem_renyiFinsetCond_self hy ω) (ne_of_lt hx.2)
  rcases disjoint_carInterval_iff.mp hdisj with h1 | h2
  · exact h1
  · linarith [hx.2]

theorem add_one_le_of_mem_renyiFinsetCondRight {a b y z : ℝ} (hy : y ∈ Set.Icc a (b - 1))
    {ω : ℕ → ℝ} (hz : z ∈ renyiFinsetCondRight a b y ω) : y + 1 ≤ z := by
  rw [renyiFinsetCondRight_def, Finset.mem_filter] at hz
  have hdisj := ((isValidCarSet_def _ _ _).mp (isValidCarSet_renyiFinsetCond a b y ω)).2
    (mem_renyiFinsetCond_self hy ω) hz.1 (ne_of_lt hz.2)
  rcases disjoint_carInterval_iff.mp hdisj with h1 | h2
  · linarith
  · linarith [hz.2]

theorem isValidCarSet_renyiFinsetCondLeft {a b y : ℝ} (hy : y ∈ Set.Icc a (b - 1)) (ω : ℕ → ℝ) :
    IsValidCarSet a y (renyiFinsetCondLeft a b y ω) := by
  have hS := (isValidCarSet_def _ _ _).mp (isValidCarSet_renyiFinsetCond a b y ω)
  rw [isValidCarSet_def]
  refine ⟨fun x hx ↦ ⟨(hS.1 (Finset.filter_subset _ _ hx)).1,
      le_sub_one_of_mem_renyiFinsetCondLeft hy hx⟩, ?_⟩
  intro x₁ hx₁ x₂ hx₂ hne
  exact hS.2 (Finset.filter_subset _ _ hx₁) (Finset.filter_subset _ _ hx₂) hne

theorem isValidCarSet_renyiFinsetCondRight {a b y : ℝ} (hy : y ∈ Set.Icc a (b - 1))
    (ω : ℕ → ℝ) : IsValidCarSet (y + 1) b (renyiFinsetCondRight a b y ω) := by
  have hS := (isValidCarSet_def _ _ _).mp (isValidCarSet_renyiFinsetCond a b y ω)
  rw [isValidCarSet_def]
  refine ⟨fun z hz ↦ ⟨add_one_le_of_mem_renyiFinsetCondRight hy hz,
      (hS.1 (Finset.filter_subset _ _ hz)).2⟩, ?_⟩
  intro z₁ hz₁ z₂ hz₂ hne
  exact hS.2 (Finset.filter_subset _ _ hz₁) (Finset.filter_subset _ _ hz₂) hne

/-- Pathwise conditional splitting of `renyiFinsetCond a b y ω` into `y`, the left sub-packing
`renyiFinsetCondLeft a b y ω`, and the right sub-packing `renyiFinsetCondRight a b y ω`. -/
theorem renyiFinsetCond_splitting {a b y : ℝ} (hy : y ∈ Set.Icc a (b - 1)) (ω : ℕ → ℝ) :
    renyiFinsetCond a b y ω =
      insert y (renyiFinsetCondLeft a b y ω ∪ renyiFinsetCondRight a b y ω) := by
  ext x
  simp only [Finset.mem_insert, Finset.mem_union, renyiFinsetCondLeft_def,
    renyiFinsetCondRight_def, Finset.mem_filter]
  constructor
  · intro hx
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · exact Or.inr (Or.inl ⟨hx, hlt⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨hx, hgt⟩)
  · rintro (rfl | ⟨hx, _⟩ | ⟨hx, _⟩)
    · exact mem_renyiFinsetCond_self hy ω
    · exact hx
    · exact hx

theorem renyiSetCond_splitting {a b y : ℝ} (hy : y ∈ Set.Icc a (b - 1)) (ω : ℕ → ℝ) :
    renyiSetCond a b y ω =
      insert y ((renyiFinsetCondLeft a b y ω : Set ℝ) ∪
        (renyiFinsetCondRight a b y ω : Set ℝ)) := by
  rw [renyiSetCond_def, renyiFinsetCond_splitting hy, Finset.coe_insert, Finset.coe_union]

theorem renyiCountCond_splitting {a b y : ℝ} (hy : y ∈ Set.Icc a (b - 1)) (ω : ℕ → ℝ) :
    renyiCountCond a b y ω =
      (renyiFinsetCondLeft a b y ω).card + (renyiFinsetCondRight a b y ω).card + 1 := by
  rw [renyiCountCond_def, renyiCount_def, ← renyiFinsetCond_def, renyiFinsetCond_splitting hy,
    card_insert_union_split (isValidCarSet_renyiFinsetCondLeft hy ω)
      (isValidCarSet_renyiFinsetCondRight hy ω)]
  omega



/-- **Lemma 2 (Distributional Splitting, Section 2.1 lines 128–136)**: conditioned on `Y₁ = y`
with `y ∈ [a, b - 1]`, the pair `(renyiPointConfigCondLeft a b y, renyiPointConfigCondRight a b y)`
has exact product law `(renyiSampleMeasure.map (renyiPointConfig a y)).prod
(renyiSampleMeasure.map (renyiPointConfig (y + 1) b))`. -/
theorem map_renyiPointConfigCond_left_right {a b y : ℝ} (hy : y ∈ Set.Icc a (b - 1)) :
    renyiSampleMeasure.map
        (fun ω ↦ (renyiPointConfigCondLeft a b y ω, renyiPointConfigCondRight a b y ω)) =
      (renyiSampleMeasure.map (renyiPointConfig a y)).prod
        (renyiSampleMeasure.map (renyiPointConfig (y + 1) b)) := by
  have heq_pair :
      (fun ω ↦ (renyiPointConfigCondLeft a b y ω, renyiPointConfigCondRight a b y ω)) =
        fun ω ↦ splitCfg y (renyiFinsetCond a b y ω) := by
    ext ω : 1
    rw [splitCfg_def, renyiPointConfigCondLeft_def, renyiPointConfigCondRight_def,
      renyiFinsetCondLeft_def, renyiFinsetCondRight_def]
  rw [heq_pair]
  rcases eq_or_lt_of_le (show 1 ≤ b - a by linarith [hy.1, hy.2]) with hba | hgt
  · have hya : y = a := by linarith [hy.1, hy.2]
    have hby1 : b = y + 1 := by linarith
    have hL : ∀ ω, renyiFinsetCond a b y ω = {a} := fun ω ↦ by
      have : b = a + 1 := by linarith
      subst this; simp [renyiFinsetCond_def]
    have h1 : (fun ω ↦ splitCfg y (renyiFinsetCond a b y ω)) =
        fun _ ↦ (PointConfig.empty, PointConfig.empty) := by
      have hfilt1 : ({a} : Finset ℝ).filter (· < a) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false,
          not_and, not_lt]
        exact fun h ↦ h ▸ le_rfl
      have hfilt2 : ({a} : Finset ℝ).filter (a < ·) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false,
          not_and, not_lt]
        exact fun h ↦ h ▸ le_rfl
      ext ω : 1
      rw [hL ω, hya]
      apply Prod.ext <;> apply PointConfig.ext <;> ext z <;>
        simp only [splitCfg_def, hfilt1, hfilt2, PointConfig.pts_ofFinset, PointConfig.pts_empty,
          Finset.coe_empty]
    have h2 : renyiPointConfig a y = fun _ ↦ PointConfig.empty := by
      ext ω z
      rw [hya]; simp
    have h3 : renyiPointConfig (y + 1) b = fun _ ↦ PointConfig.empty := by
      ext ω z
      rw [← hby1]; simp
    rw [h1, h2, h3, Measure.map_const, Measure.map_const, measure_univ,
      one_smul, one_smul, Measure.dirac_prod_dirac]
  · have hab : a + 1 < b := by linarith
    have heq_tail : (fun ω ↦ splitCfg y (renyiFinsetCond a b y ω)) =
        (fun ω ↦ splitCfg y (renyiRun a b (Nat.floor (b - a)) (insert y (∅ ∪ ∅)) ω)) ∘
          renyiTail := by
      ext ω : 1
      simp only [Function.comp_apply, Finset.empty_union,
        show insert y (∅ : Finset ℝ) = {y} by simp]
      rw [renyiFinsetCond_eq_renyiRun_tail hab hy]
    have hm_sub : Measurable fun ω ↦
        splitCfg y (renyiRun a b (Nat.floor (b - a)) (insert y (∅ ∪ ∅)) ω) :=
      measurable_splitRun (Nat.floor (b - a)) (isValidCarSet_split hy (isValidCarSet_empty a y)
        (isValidCarSet_empty (y + 1) b))
    rw [heq_tail, ← Measure.map_map hm_sub measurable_renyiTail,
      measurePreserving_renyiTail.map_eq]
    have hsplit := map_renyiRun_split_pair hy (Nat.floor (b - a))
      (isValidCarSet_empty a y) (isValidCarSet_empty (y + 1) b) (by
        rw [card_insert_union_split (isValidCarSet_empty a y) (isValidCarSet_empty (y + 1) b),
          Finset.card_empty]
        omega)
    rw [hsplit]
    have hfl := floor_add_floor_add_one_le hy
    congr 1 <;> congr 1 <;> ext ω : 1
    · rw [renyiPointConfig_def, renyiFinset_def,
        renyiRun_fuel_indep (Nat.floor (b - a)) (Nat.floor (y - a) + 1) ω
          (isValidCarSet_empty a y) (by simp; omega) (by simp)]
    · rw [renyiPointConfig_def, renyiFinset_def,
        renyiRun_fuel_indep (Nat.floor (b - a)) (Nat.floor (b - (y + 1)) + 1) ω
          (isValidCarSet_empty (y + 1) b) (by simp; omega) (by simp)]

/-- Marginal law of the left conditional sub-process `renyiPointConfigCondLeft a b y`. -/
theorem hasLaw_renyiPointConfig_left {a b y : ℝ} (hy : y ∈ Set.Icc a (b - 1)) :
    HasLaw (renyiPointConfigCondLeft a b y) (renyiSampleMeasure.map (renyiPointConfig a y))
      renyiSampleMeasure := by
  refine ⟨(measurable_renyiPointConfigCondLeft a b y).aemeasurable, ?_⟩
  have hcomp : renyiPointConfigCondLeft a b y =
      Prod.fst ∘ fun ω ↦ (renyiPointConfigCondLeft a b y ω, renyiPointConfigCondRight a b y ω) :=
    rfl
  have hm_pair : Measurable fun ω ↦
      (renyiPointConfigCondLeft a b y ω, renyiPointConfigCondRight a b y ω) :=
    (measurable_renyiPointConfigCondLeft a b y).prodMk (measurable_renyiPointConfigCondRight a b y)
  rw [hcomp, ← Measure.map_map measurable_fst hm_pair, map_renyiPointConfigCond_left_right hy]
  have hp1 : IsProbabilityMeasure (renyiSampleMeasure.map (renyiPointConfig a y)) :=
    ⟨by rw [Measure.map_apply (measurable_renyiPointConfig a y) MeasurableSet.univ]
        exact measure_univ⟩
  have hp2 : IsProbabilityMeasure (renyiSampleMeasure.map (renyiPointConfig (y + 1) b)) :=
    ⟨by rw [Measure.map_apply (measurable_renyiPointConfig (y + 1) b) MeasurableSet.univ]
        exact measure_univ⟩
  exact Measure.fst_prod

/-- Marginal law of the right conditional sub-process `renyiPointConfigCondRight a b y`. -/
theorem hasLaw_renyiPointConfig_right {a b y : ℝ} (hy : y ∈ Set.Icc a (b - 1)) :
    HasLaw (renyiPointConfigCondRight a b y)
      (renyiSampleMeasure.map (renyiPointConfig (y + 1) b)) renyiSampleMeasure := by
  refine ⟨(measurable_renyiPointConfigCondRight a b y).aemeasurable, ?_⟩
  have hcomp : renyiPointConfigCondRight a b y =
      Prod.snd ∘ fun ω ↦ (renyiPointConfigCondLeft a b y ω, renyiPointConfigCondRight a b y ω) :=
    rfl
  have hm_pair : Measurable fun ω ↦
      (renyiPointConfigCondLeft a b y ω, renyiPointConfigCondRight a b y ω) :=
    (measurable_renyiPointConfigCondLeft a b y).prodMk (measurable_renyiPointConfigCondRight a b y)
  rw [hcomp, ← Measure.map_map measurable_snd hm_pair, map_renyiPointConfigCond_left_right hy]
  have hp1 : IsProbabilityMeasure (renyiSampleMeasure.map (renyiPointConfig a y)) :=
    ⟨by rw [Measure.map_apply (measurable_renyiPointConfig a y) MeasurableSet.univ]
        exact measure_univ⟩
  have hp2 : IsProbabilityMeasure (renyiSampleMeasure.map (renyiPointConfig (y + 1) b)) :=
    ⟨by rw [Measure.map_apply (measurable_renyiPointConfig (y + 1) b) MeasurableSet.univ]
        exact measure_univ⟩
  exact Measure.snd_prod

/-- Conditional independence of `renyiPointConfigCondLeft a b y` and
`renyiPointConfigCondRight a b y` under `renyiSampleMeasure` for `y ∈ [a, b - 1]`. -/
theorem indepFun_renyiPointConfig_left_right {a b y : ℝ} (hy : y ∈ Set.Icc a (b - 1)) :
    IndepFun (renyiPointConfigCondLeft a b y) (renyiPointConfigCondRight a b y)
      renyiSampleMeasure := by
  rw [indepFun_iff_map_prod_eq_prod_map_map
    (measurable_renyiPointConfigCondLeft a b y).aemeasurable
    (measurable_renyiPointConfigCondRight a b y).aemeasurable]
  rw [map_renyiPointConfigCond_left_right hy,
    (hasLaw_renyiPointConfig_left hy).map_eq, (hasLaw_renyiPointConfig_right hy).map_eq]

/-- Expectation disintegration for bounded measurable functionals `Φ : PointConfig ℝ → E` of
`renyiPointConfig a b` with respect to the first parked car `Y₁ ∈ [a, b - 1]`. -/
theorem integral_renyiPointConfig_eq_intervalIntegral {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {a b : ℝ} (hab : a + 1 < b) {Φ : PointConfig ℝ → E} (hΦ : Measurable Φ)
    {C : ℝ} (hbdd : ∀ S : Finset ℝ, IsValidCarSet a b S → ‖Φ (PointConfig.ofFinset S)‖ ≤ C) :
    ∫ ω, Φ (renyiPointConfig a b ω) ∂renyiSampleMeasure =
      (1 / (b - 1 - a)) • ∫ y in a..(b - 1),
        ∫ ω, Φ (renyiPointConfigCond a b y ω) ∂renyiSampleMeasure := by
  let g : ℝ → ℝ := fun u ↦ a + (b - 1 - a) * unitClamp u
  have hg_meas : Measurable g := by fun_prop
  have hg_mem : ∀ u, g u ∈ Set.Icc a (b - 1) := fun u ↦ by
    have hu := unitClamp_mem_Icc u
    exact ⟨by nlinarith [hab, hu.1, hu.2], by nlinarith [hab, hu.1, hu.2]⟩
  have hg_valid : ∀ u, IsValidCarSet a b (insert (g u) ∅) := fun u ↦ by
    rw [show insert (g u) ∅ = ({g u} : Finset ℝ) by simp, isValidCarSet_def]
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · rw [Finset.coe_singleton, Set.mem_singleton_iff] at hx
      exact hx ▸ hg_mem u
    · simp [Set.PairwiseDisjoint]
  let F : ℝ × (ℕ → ℝ) → PointConfig ℝ :=
    fun p ↦ PointConfig.ofFinset (renyiRun a b (Nat.floor (b - a)) (insert (g p.1) ∅) p.2)
  have hF_meas : Measurable F :=
    measurable_renyiRun_pointConfig_insert a b (Nat.floor (b - a)) hg_meas hg_valid
  have hΦF_meas : Measurable fun p : ℝ × (ℕ → ℝ) ↦ Φ (F p) := hΦ.comp hF_meas
  have hΦF_int : Integrable (fun p : ℝ × (ℕ → ℝ) ↦ Φ (F p))
      ((uniformMeasure 0 1).prod renyiSampleMeasure) := by
    refine Integrable.of_bound hΦF_meas.aestronglyMeasurable (max C 0) (.of_forall fun p ↦ ?_)
    exact (hbdd _ (isValidCarSet_renyiRun _ _ (hg_valid p.1))).trans (le_max_left C 0)
  have heq_lhs : (fun ω ↦ Φ (renyiPointConfig a b ω)) =
      fun ω ↦ Φ (F (renyiRoot ω, renyiTail ω)) := by
    ext ω
    dsimp only [F, g]
    rw [renyiPointConfig_def, renyiFinset_def, renyiRun_succ, nextPoint_empty (by linarith),
      renyiRoot_def]
  rw [heq_lhs, ← integral_map (measurable_renyiRoot.prodMk measurable_renyiTail).aemeasurable
      hΦF_meas.aestronglyMeasurable, map_renyiRoot_tail, integral_prod _ hΦF_int]
  let c : ℝ → ℝ := fun y ↦ max a (min (b - 1) y)
  have hc_meas : Measurable c := by fun_prop
  have hc_mem : ∀ y, c y ∈ Set.Icc a (b - 1) := fun y ↦
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hc_eq : ∀ {y}, y ∈ Set.Icc a (b - 1) → c y = y := fun hy ↦ by
    dsimp [c]; rw [min_eq_right hy.2, max_eq_right hy.1]
  have hc_valid : ∀ y, IsValidCarSet a b (insert (c y) ∅) := fun y ↦ by
    rw [show insert (c y) ∅ = ({c y} : Finset ℝ) by simp, isValidCarSet_def]
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · rw [Finset.coe_singleton, Set.mem_singleton_iff] at hx
      exact hx ▸ hc_mem y
    · simp [Set.PairwiseDisjoint]
  let Fc : ℝ × (ℕ → ℝ) → PointConfig ℝ :=
    fun p ↦ PointConfig.ofFinset (renyiRun a b (Nat.floor (b - a)) (insert (c p.1) ∅) p.2)
  have hFc_meas : Measurable Fc :=
    measurable_renyiRun_pointConfig_insert a b (Nat.floor (b - a)) hc_meas hc_valid
  let G : ℝ → E := fun y ↦ ∫ ω', Φ (Fc (y, ω')) ∂renyiSampleMeasure
  have hG_sm : StronglyMeasurable G :=
    (hΦ.comp hFc_meas).stronglyMeasurable.integral_prod_right'
  have hae_u : (fun u : ℝ ↦ ∫ ω', Φ (F (u, ω')) ∂renyiSampleMeasure) =ᵐ[uniformMeasure 0 1]
      fun u ↦ G (a + (b - 1 - a) * u) := by
    filter_upwards [ae_Ioc_zero_one_uniformMeasure] with u hu
    have hu01 := Ioc_subset_Icc_self hu
    have hgu : g u = a + (b - 1 - a) * u := by simp [g, unitClamp_of_mem_Icc hu01]
    have hmem : a + (b - 1 - a) * u ∈ Set.Icc a (b - 1) := by rw [← hgu]; exact hg_mem u
    dsimp only [G, Fc, F]
    rw [hgu, hc_eq hmem]
  rw [integral_congr_ae hae_u]
  have haff_meas : Measurable (fun u : ℝ ↦ a + (b - 1 - a) * u) := by fun_prop
  rw [← integral_map haff_meas.aemeasurable hG_sm.aestronglyMeasurable,
    map_uniformMeasure_affine (by linarith : a < b - 1), uniformMeasure_eq_smul,
    integral_smul_measure, ← intervalIntegral.integral_of_le (by linarith : a ≤ b - 1)]
  have hden_pos : 0 < b - 1 - a := by linarith
  rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hden_pos.le, one_div]
  congr 1
  refine intervalIntegral.integral_congr fun y hy ↦ ?_
  rw [Set.uIcc_of_le (by linarith : a ≤ b - 1)] at hy
  dsimp only [G, Fc]
  rw [hc_eq hy, show insert y (∅ : Finset ℝ) = {y} by simp]
  have hm_tail : Measurable fun ω' : ℕ → ℝ ↦
      Φ (PointConfig.ofFinset (renyiRun a b (Nat.floor (b - a)) {y} ω')) :=
    hΦ.comp (measurable_renyiRun_pointConfig_fixed a b (Nat.floor (b - a)) (by
      rw [isValidCarSet_def]
      refine ⟨fun x hx ↦ ?_, ?_⟩
      · rw [Finset.coe_singleton, Set.mem_singleton_iff] at hx; exact hx ▸ hy
      · simp [Set.PairwiseDisjoint]))
  conv_lhs => rw [← measurePreserving_renyiTail.map_eq]
  rw [integral_map measurable_renyiTail.aemeasurable hm_tail.aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  dsimp only
  rw [renyiPointConfigCond_def, renyiPointConfig_def, ← renyiFinsetCond_def,
    renyiFinsetCond_eq_renyiRun_tail hab hy]

/-- Bochner integrability of `ω ↦ Φ (renyiFinset a b ω)` for bounded measurable window
functionals `Φ : Finset ℝ → E`. -/
theorem integrable_renyiFinset {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Φ : Finset ℝ → E} {a b C : ℝ}
    (hΦ_meas : Measurable fun ξ : PointConfig ℝ ↦
      Φ (ξ.windowFinset (Metric.isBounded_Icc a b)))
    (hΦ_bdd : ∀ S : Finset ℝ, IsValidCarSet a b S → ‖Φ S‖ ≤ C) :
    Integrable (fun ω ↦ Φ (renyiFinset a b ω)) renyiSampleMeasure := by
  have heq : (fun ω ↦ Φ (renyiFinset a b ω)) =
      (fun ξ : PointConfig ℝ ↦ Φ (ξ.windowFinset (Metric.isBounded_Icc a b))) ∘
        renyiPointConfig a b := by
    ext ω
    simp only [Function.comp_apply, renyiPointConfig_def]
    have hsub : (renyiFinset a b ω : Set ℝ) ⊆ Set.Icc a b :=
      (renyiFinset_subset_Icc a b ω).trans fun _ hz ↦ ⟨hz.1, by linarith [hz.2]⟩
    rw [PointConfig.windowFinset_ofFinset _ _ hsub]
  rw [heq]
  exact Integrable.of_bound (hΦ_meas.comp (measurable_renyiPointConfig a b)).aestronglyMeasurable
    (max C 0) (.of_forall fun ω ↦ by
      dsimp only [Function.comp_apply]
      have hsub : (renyiFinset a b ω : Set ℝ) ⊆ Set.Icc a b :=
        (renyiFinset_subset_Icc a b ω).trans fun _ hz ↦ ⟨hz.1, by linarith [hz.2]⟩
      rw [renyiPointConfig_def, PointConfig.windowFinset_ofFinset _ _ hsub]
      exact (hΦ_bdd _ (isValidCarSet_renyiFinset a b ω)).trans (le_max_left C 0))

/-- Bochner integrability of `ω ↦ Φ (renyiFinsetCond a b y ω)` for `y ∈ [a, b - 1]`. -/
theorem integrable_renyiFinsetCond {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Φ : Finset ℝ → E} {a b y C : ℝ} (_hy : y ∈ Set.Icc a (b - 1))
    (hΦ_meas : Measurable fun ξ : PointConfig ℝ ↦
      Φ (ξ.windowFinset (Metric.isBounded_Icc a b)))
    (hΦ_bdd : ∀ S : Finset ℝ, IsValidCarSet a b S → ‖Φ S‖ ≤ C) :
    Integrable (fun ω ↦ Φ (renyiFinsetCond a b y ω)) renyiSampleMeasure := by
  have heq : (fun ω ↦ Φ (renyiFinsetCond a b y ω)) =
      (fun ξ : PointConfig ℝ ↦ Φ (ξ.windowFinset (Metric.isBounded_Icc a b))) ∘
        renyiPointConfigCond a b y := by
    ext ω
    simp only [Function.comp_apply, renyiPointConfigCond_def, renyiPointConfig_def,
      ← renyiFinsetCond_def]
    have hsub : (renyiFinsetCond a b y ω : Set ℝ) ⊆ Set.Icc a b :=
      (renyiFinsetCond_subset_Icc a b y ω).trans fun _ hz ↦ ⟨hz.1, by linarith [hz.2]⟩
    rw [PointConfig.windowFinset_ofFinset _ _ hsub]
  rw [heq]
  exact Integrable.of_bound
    (hΦ_meas.comp (measurable_renyiPointConfigCond a b y)).aestronglyMeasurable
    (max C 0) (.of_forall fun ω ↦ by
      dsimp only [Function.comp_apply]
      have hsub : (renyiFinsetCond a b y ω : Set ℝ) ⊆ Set.Icc a b :=
        (renyiFinsetCond_subset_Icc a b y ω).trans fun _ hz ↦ ⟨hz.1, by linarith [hz.2]⟩
      rw [renyiPointConfigCond_def, renyiPointConfig_def, ← renyiFinsetCond_def,
        PointConfig.windowFinset_ofFinset _ _ hsub]
      exact (hΦ_bdd _ (isValidCarSet_renyiFinsetCond a b y ω)).trans (le_max_left C 0))

/-- Interval integrability on `a..(b - 1)` of `y ↦ ∫ ω, Φ (renyiFinsetCond a b y ω)`. -/
theorem intervalIntegrable_integral_renyiFinsetCond {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Φ : Finset ℝ → E} {a b C : ℝ} (hab : a + 1 < b)
    (hΦ_meas : Measurable fun ξ : PointConfig ℝ ↦
      Φ (ξ.windowFinset (Metric.isBounded_Icc a b)))
    (hΦ_bdd : ∀ S : Finset ℝ, IsValidCarSet a b S → ‖Φ S‖ ≤ C) :
    IntervalIntegrable (fun y ↦ ∫ ω, Φ (renyiFinsetCond a b y ω) ∂renyiSampleMeasure)
      volume a (b - 1) := by
  let Ψ : PointConfig ℝ → E := fun ξ ↦ Φ (ξ.windowFinset (Metric.isBounded_Icc a b))
  let c : ℝ → ℝ := fun y ↦ max a (min (b - 1) y)
  have hc_meas : Measurable c := by fun_prop
  have hc_mem : ∀ y, c y ∈ Set.Icc a (b - 1) := fun y ↦
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hc_eq : ∀ {y}, y ∈ Set.Icc a (b - 1) → c y = y := fun hy ↦ by
    dsimp [c]; rw [min_eq_right hy.2, max_eq_right hy.1]
  have hc_valid : ∀ y, IsValidCarSet a b (insert (c y) ∅) := fun y ↦ by
    rw [show insert (c y) ∅ = ({c y} : Finset ℝ) by simp]
    exact isValidCarSet_singleton (hc_mem y)
  let Fc : ℝ × (ℕ → ℝ) → PointConfig ℝ :=
    fun p ↦ PointConfig.ofFinset (renyiRun a b (Nat.floor (b - a)) (insert (c p.1) ∅) p.2)
  have hFc_meas : Measurable Fc :=
    measurable_renyiRun_pointConfig_insert a b (Nat.floor (b - a)) hc_meas hc_valid
  let G : ℝ → E := fun y ↦ ∫ ω', Ψ (Fc (y, ω')) ∂renyiSampleMeasure
  have hG_sm : StronglyMeasurable G :=
    (hΦ_meas.comp hFc_meas).stronglyMeasurable.integral_prod_right'
  have hG_bdd : ∀ y, ‖G y‖ ≤ max C 0 := fun y ↦ by
    refine (norm_integral_le_integral_norm _).trans ?_
    calc
      ∫ ω', ‖Ψ (Fc (y, ω'))‖ ∂renyiSampleMeasure ≤
          ∫ _ω' : ℕ → ℝ, max C 0 ∂renyiSampleMeasure := by
        refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
          (integrable_const _) (.of_forall fun ω' ↦ ?_)
        dsimp only [Ψ, Fc]
        have hval := isValidCarSet_renyiRun (Nat.floor (b - a)) ω' (hc_valid y)
        have hsub : (renyiRun a b (Nat.floor (b - a)) (insert (c y) ∅) ω' : Set ℝ) ⊆
            Set.Icc a b :=
          ((isValidCarSet_def _ _ _).mp hval).1.trans fun _ hz ↦ ⟨hz.1, by linarith [hz.2]⟩
        rw [PointConfig.windowFinset_ofFinset _ _ hsub]
        exact (hΦ_bdd _ hval).trans (le_max_left C 0)
      _ = max C 0 := by simp
  have hG_int : IntegrableOn G (Set.Ioc a (b - 1)) volume := by
    have : IsFiniteMeasure (volume.restrict (Set.Ioc a (b - 1))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    exact Integrable.of_bound hG_sm.aestronglyMeasurable (max C 0) (.of_forall hG_bdd)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
  refine IntegrableOn.congr_fun hG_int (fun y hy ↦ ?_) measurableSet_Ioc
  have hyIcc : y ∈ Set.Icc a (b - 1) := Set.Ioc_subset_Icc_self hy
  dsimp only [G, Fc]
  rw [hc_eq hyIcc, show insert y (∅ : Finset ℝ) = {y} by simp]
  have hm_tail : Measurable fun ω' : ℕ → ℝ ↦
      Ψ (PointConfig.ofFinset (renyiRun a b (Nat.floor (b - a)) {y} ω')) :=
    hΦ_meas.comp (measurable_renyiRun_pointConfig_fixed a b (Nat.floor (b - a))
      (isValidCarSet_singleton hyIcc))
  conv_lhs => rw [← measurePreserving_renyiTail.map_eq]
  rw [integral_map measurable_renyiTail.aemeasurable hm_tail.aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  dsimp only [Ψ]
  have hsub : (renyiFinsetCond a b y ω : Set ℝ) ⊆ Set.Icc a b :=
    (renyiFinsetCond_subset_Icc a b y ω).trans fun _ hz ↦ ⟨hz.1, by linarith [hz.2]⟩
  rw [← renyiFinsetCond_eq_renyiRun_tail hab hyIcc, PointConfig.windowFinset_ofFinset _ _ hsub]

/-- Disintegration of `∫ ω, Φ (renyiFinset a b ω)` with respect to `Y₁ ∈ [a, b - 1]`. -/
theorem integral_renyiFinset_eq_intervalIntegral {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Φ : Finset ℝ → E} {a b C : ℝ} (hab : a + 1 < b)
    (hΦ_meas : Measurable fun ξ : PointConfig ℝ ↦
      Φ (ξ.windowFinset (Metric.isBounded_Icc a b)))
    (hΦ_bdd : ∀ S : Finset ℝ, IsValidCarSet a b S → ‖Φ S‖ ≤ C) :
    ∫ ω, Φ (renyiFinset a b ω) ∂renyiSampleMeasure =
      (1 / (b - 1 - a)) • ∫ y in a..(b - 1),
        ∫ ω, Φ (renyiFinsetCond a b y ω) ∂renyiSampleMeasure := by
  let Ψ : PointConfig ℝ → E := fun ξ ↦ Φ (ξ.windowFinset (Metric.isBounded_Icc a b))
  have hdis := integral_renyiPointConfig_eq_intervalIntegral hab hΦ_meas (C := C) fun S hS ↦ by
    have hsub : (S : Set ℝ) ⊆ Set.Icc a b :=
      ((isValidCarSet_def _ _ _).mp hS).1.trans fun _ hz ↦ ⟨hz.1, by linarith [hz.2]⟩
    rw [PointConfig.windowFinset_ofFinset _ _ hsub]
    exact hΦ_bdd S hS
  have hlhs : (fun ω ↦ Φ (renyiFinset a b ω)) = fun ω ↦ Ψ (renyiPointConfig a b ω) := by
    ext ω
    dsimp only [Ψ]
    have hsub : (renyiFinset a b ω : Set ℝ) ⊆ Set.Icc a b :=
      (renyiFinset_subset_Icc a b ω).trans fun _ hz ↦ ⟨hz.1, by linarith [hz.2]⟩
    rw [renyiPointConfig_def, PointConfig.windowFinset_ofFinset _ _ hsub]
  rw [hlhs, hdis]
  congr 1
  refine intervalIntegral.integral_congr fun y hy ↦ ?_
  rw [Set.uIcc_of_le (by linarith : a ≤ b - 1)] at hy
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  dsimp only [Ψ]
  have hsub : (renyiFinsetCond a b y ω : Set ℝ) ⊆ Set.Icc a b :=
    (renyiFinsetCond_subset_Icc a b y ω).trans fun _ hz ↦ ⟨hz.1, by linarith [hz.2]⟩
  rw [renyiPointConfigCond_def, renyiPointConfig_def, ← renyiFinsetCond_def,
    PointConfig.windowFinset_ofFinset _ _ hsub]

/-! ### 6. Mirror Symmetry and Random Counting Measure `N(a, b)` -/

private lemma measurable_renyiRun_pointConfig_map_reflect_insert (a b : ℝ) (fuel : ℕ)
    {S : Finset ℝ} {g : ℝ → ℝ} (hg : Measurable g)
    (hins : ∀ u, IsValidCarSet a b (insert (g u) S)) :
    Measurable fun p : ℝ × (ℕ → ℝ) ↦
      PointConfig.ofFinset
        ((renyiRun a b fuel (insert (g p.1) S) p.2).map
          ⟨fun y ↦ a + b - 1 - y, fun _ _ h ↦ by linarith⟩) := by
  classical
  rw [measurable_pointConfig_iff]
  intro Λ hΛb hΛm
  let r : ℝ → ℝ := fun y ↦ a + b - 1 - y
  have hr_meas : Measurable r := measurable_const.sub measurable_id
  let Λ' : Set ℝ := r ⁻¹' Λ
  have hΛ'b : IsBounded Λ' := by
    rw [Metric.isBounded_iff] at hΛb ⊢
    rcases hΛb with ⟨C, hC⟩
    refine ⟨C, fun x hx y hy ↦ ?_⟩
    have hdist : dist x y = dist (r x) (r y) := by
      simp only [Real.dist_eq, r]
      rw [show (a + b - 1 - x) - (a + b - 1 - y) = -(x - y) by ring, abs_neg]
    rw [hdist]
    exact hC hx hy
  have hΛ'm : MeasurableSet Λ' := hΛm.preimage hr_meas
  have hmain := (measurable_ncard_inter_of_isBounded hΛ'b hΛ'm).comp
    (measurable_renyiRun_pointConfig_insert a b fuel hg hins)
  have heq : (fun p : ℝ × (ℕ → ℝ) ↦
      ((PointConfig.ofFinset
        ((renyiRun a b fuel (insert (g p.1) S) p.2).map
          ⟨fun y ↦ a + b - 1 - y, fun _ _ h ↦ by linarith⟩)).pts ∩ Λ).ncard) =
      fun p ↦ ((PointConfig.ofFinset
        (renyiRun a b fuel (insert (g p.1) S) p.2)).pts ∩ Λ').ncard := by
    ext p
    simp only [PointConfig.pts_ofFinset]
    have himg : ((renyiRun a b fuel (insert (g p.1) S) p.2).map
          ⟨fun y ↦ a + b - 1 - y, fun _ _ h ↦ by linarith⟩ : Set ℝ) ∩ Λ =
        r '' ((renyiRun a b fuel (insert (g p.1) S) p.2 : Set ℝ) ∩ Λ') := by
      ext z
      simp only [Finset.coe_map, Set.mem_inter_iff, Set.mem_image, Finset.mem_coe, Λ',
        Set.mem_preimage]
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, hz⟩; exact ⟨y, ⟨hy, hz⟩, rfl⟩
      · rintro ⟨y, ⟨hy, hy'⟩, rfl⟩; exact ⟨⟨y, hy, rfl⟩, hy'⟩
    rw [himg, Set.ncard_image_of_injective _ (fun _ _ h ↦ by dsimp [r] at h; linarith)]
  rw [heq]
  exact hmain

private lemma pointConfig_ofFinset_inj {S₁ S₂ : Finset ℝ}
    (h : PointConfig.ofFinset S₁ = PointConfig.ofFinset S₂) : S₁ = S₂ := by
  apply Finset.coe_injective
  have := congr_arg PointConfig.pts h
  simpa [PointConfig.pts_ofFinset] using this

private lemma ae_Ioo_zero_one_uniformMeasure :
    ∀ᵐ u ∂(uniformMeasure 0 1), u ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [ae_iff, uniformMeasure_eq_smul, smul_apply, smul_eq_mul,
    Measure.restrict_apply' measurableSet_Ioc]
  have hnull : volume ({u : ℝ | u ∉ Set.Ioo (0 : ℝ) 1} ∩ Set.Ioc 0 1) = 0 := by
    have heq : {u : ℝ | u ∉ Set.Ioo (0 : ℝ) 1} ∩ Set.Ioc 0 1 = {(1 : ℝ)} := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_Ioc,
        Set.mem_singleton_iff, not_and, not_lt]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ le_antisymm h3 (h1 h2),
        fun hu ↦ by subst hu; exact ⟨fun _ ↦ le_rfl, zero_lt_one, le_rfl⟩⟩
    rw [heq, Real.volume_singleton]
  rw [hnull, mul_zero]

private lemma renyiRun_mirrorSample_ae {a b : ℝ} :
    ∀ (fuel : ℕ) {S : Finset ℝ}, IsValidCarSet a b S →
      Nat.floor (b - a) + 1 ≤ S.card + fuel →
      ∀ᵐ ω ∂renyiSampleMeasure,
        renyiRun a b fuel (S.map ⟨fun y ↦ a + b - 1 - y, fun _ _ h ↦ by linarith⟩)
            (renyiMirrorSample ω) =
          (renyiRun a b fuel S ω).map ⟨fun y ↦ a + b - 1 - y, fun _ _ h ↦ by linarith⟩
  | 0, S, hS, hfuel => by
    exfalso; have := card_le_floor_of_isValidCarSet hS; omega
  | fuel + 1, S, hS, hfuel => by
    let r : ℝ → ℝ := fun y ↦ a + b - 1 - y
    let r_emb : ℝ ↪ ℝ := ⟨r, fun _ _ h ↦ by dsimp [r] at h; linarith⟩
    change ∀ᵐ ω ∂renyiSampleMeasure,
      renyiRun a b (fuel + 1) (S.map r_emb) (renyiMirrorSample ω) =
        (renyiRun a b (fuel + 1) S ω).map r_emb
    let L := totalLength (gapIntervals a b S)
    rcases eq_or_lt_of_le (totalLength_nonneg (gapIntervals a b S)) with hL0 | hL_pos
    · have hL0' : L = 0 := hL0.symm
      have hLmir0 : totalLength (gapIntervals a b (S.map r_emb)) = 0 := by
        simpa [L, r_emb, r] using (totalLength_gapIntervals_mirror a b S).trans hL0'
      have hS_mir : IsValidCarSet a b (S.map r_emb) := isValidCarSet_mirror hS
      have hcard_mir : (S.map r_emb).card = S.card := Finset.card_map _
      refine .of_forall fun ω ↦ Finset.coe_injective ?_
      rw [renyiRun_of_zero_totalLength (fuel + 1) (renyiMirrorSample ω) hS_mir hLmir0
          (by rw [hcard_mir]; exact hfuel)]
      have hrun_ω : (renyiRun a b (fuel + 1) S ω : Set ℝ) =
          (S : Set ℝ) ∪ availableLocus a b S :=
        renyiRun_of_zero_totalLength (fuel + 1) ω hS hL0' hfuel
      rw [Finset.coe_map, Finset.coe_map, hrun_ω, Set.image_union]
      congr 1
      exact availableLocus_mirror a b S
    · let g : ℝ → ℝ := fun u ↦ (nextPoint a b S u).getD 0
      have hg_meas : Measurable g := measurable_nextPoint_getD a b S
      have hg_some : ∀ u, nextPoint a b S u = some (g u) :=
        nextPoint_eq_some_getD hL_pos
      have hg_avail : ∀ u, g u ∈ availableLocus a b S := fun u ↦
        nextPoint_mem_availableLocus hS (hg_some u)
      have hg_nmem : ∀ u, g u ∉ S := fun u hmem ↦ by
        rcases disjoint_carInterval_iff.mp ((mem_availableLocus.mp (hg_avail u)).2 _ hmem) with
          h1 | h2 <;> linarith
      have hg_valid : ∀ u, IsValidCarSet a b (insert (g u) S) := fun u ↦
        isValidCarSet_insert hS (hg_avail u)
      have hr_valid : ∀ u, IsValidCarSet a b (insert (r (g u)) (S.map r_emb)) := fun u ↦ by
        have := isValidCarSet_mirror (hg_valid u)
        rwa [Finset.map_insert] at this
      let F_L : ℝ × (ℕ → ℝ) → PointConfig ℝ := fun p ↦
        PointConfig.ofFinset
          (renyiRun a b fuel (insert (r (g p.1)) (S.map r_emb)) (renyiMirrorSample p.2))
      let F_R : ℝ × (ℕ → ℝ) → PointConfig ℝ := fun p ↦
        PointConfig.ofFinset ((renyiRun a b fuel (insert (g p.1) S) p.2).map r_emb)
      have hFL_meas : Measurable F_L :=
        (measurable_renyiRun_pointConfig_insert a b fuel
          (measurable_const.sub hg_meas) hr_valid).comp
            (measurable_fst.prodMk (measurable_renyiMirrorSample.comp measurable_snd))
      have hFR_meas : Measurable F_R :=
        measurable_renyiRun_pointConfig_map_reflect_insert a b fuel hg_meas hg_valid
      let A : Set (ℝ × (ℕ → ℝ)) := {p | F_L p = F_R p}
      have hA_meas : MeasurableSet A :=
        measurableSet_eq_pointConfig_uncurry.preimage (hFL_meas.prodMk hFR_meas)
      have hae_u : ∀ᵐ u ∂(uniformMeasure 0 1), ∀ᵐ ω' ∂renyiSampleMeasure, (u, ω') ∈ A := by
        have hsplit := ae_notMem_splitPoints_mul (gapIntervals a b S) hL_pos
        filter_upwards [ae_Ioo_zero_one_uniformMeasure, hsplit] with u _ _
        have ih := renyiRun_mirrorSample_ae fuel (hg_valid u) (by
          rw [Finset.card_insert_of_notMem (hg_nmem u)]
          omega)
        filter_upwards [ih] with ω' hω'
        change F_L (u, ω') = F_R (u, ω')
        dsimp only [F_L, F_R]
        have hmap_ins : insert (r (g u)) (S.map r_emb) = (insert (g u) S).map r_emb := by
          rw [Finset.map_insert]; rfl
        rw [hmap_ins]
        exact congrArg PointConfig.ofFinset hω'
      have hprod_ae : ∀ᵐ p ∂((uniformMeasure 0 1).prod renyiSampleMeasure), p ∈ A := by
        rw [ae_iff]
        have hAc : Aᶜ = {p : ℝ × (ℕ → ℝ) | ¬ p ∈ A} := rfl
        rw [← hAc, Measure.prod_apply hA_meas.compl]
        have hzero : (fun u : ℝ ↦ renyiSampleMeasure (Prod.mk u ⁻¹' Aᶜ)) =ᵐ[uniformMeasure 0 1]
            fun _ ↦ 0 := by
          filter_upwards [hae_u] with u hu
          exact ae_iff.mp hu
        rw [lintegral_congr_ae hzero, lintegral_zero]
      have hae_pull : ∀ᵐ ω ∂renyiSampleMeasure, (renyiRoot ω, renyiTail ω) ∈ A := by
        rw [← map_renyiRoot_tail] at hprod_ae
        exact ae_of_ae_map (measurable_renyiRoot.prodMk measurable_renyiTail).aemeasurable hprod_ae
      have hIoo_ω : ∀ᵐ ω ∂renyiSampleMeasure, renyiRoot ω ∈ Set.Ioo (0 : ℝ) 1 := by
        have h1 := ae_Ioo_zero_one_uniformMeasure
        rw [← hasLaw_renyiRoot.map_eq] at h1
        exact ae_of_ae_map measurable_renyiRoot.aemeasurable h1
      have hsplit_ω : ∀ᵐ ω ∂renyiSampleMeasure,
          renyiRoot ω * L ∉ splitPoints (gapIntervals a b S) 0 := by
        have h1 := ae_notMem_splitPoints_mul (gapIntervals a b S) hL_pos
        rw [← hasLaw_renyiRoot.map_eq] at h1
        exact ae_of_ae_map measurable_renyiRoot.aemeasurable h1
      filter_upwards [hae_pull, hIoo_ω, hsplit_ω] with ω hω hu hnsplit
      have hnext_mir : nextPoint a b (S.map r_emb) ((renyiMirrorSample ω) 0) =
          some (r (g (renyiRoot ω))) := by
        rw [renyiMirrorSample_apply, ← renyiRoot_def ω]
        exact (nextPoint_mirror hL_pos hu hnsplit).trans (by rw [hg_some]; rfl)
      have hnext_orig : nextPoint a b S (ω 0) = some (g (renyiRoot ω)) := by
        rw [← renyiRoot_def ω, hg_some]
      rw [renyiRun_succ, hnext_mir, renyiTail_mirrorSample, renyiRun_succ, hnext_orig]
      exact pointConfig_ofFinset_inj hω

/-- Almost-sure mirror symmetry of the sequential Rényi parking configuration on `[a, b]` under
`renyiMirrorSample`. -/
theorem renyiFinset_mirrorSample (a b : ℝ) :
    ∀ᵐ ω ∂renyiSampleMeasure,
      renyiFinset a b (renyiMirrorSample ω) =
        (renyiFinset a b ω).map ⟨fun y ↦ a + b - 1 - y, fun _ _ h ↦ by linarith⟩ := by
  simpa only [renyiFinset_def, Finset.map_empty] using
    renyiRun_mirrorSample_ae (Nat.floor (b - a) + 1) (isValidCarSet_empty a b) (by simp)

/-- Random counting measure `N(a, b)(ω) = ∑_{y ∈ α(a, b)(ω)} δ_y` (Eq. (1), `main.tex`). -/
noncomputable def renyiMeasure (a b : ℝ) (ω : ℕ → ℝ) : Measure ℝ :=
  (renyiPointConfig a b ω).toMeasure

theorem renyiMeasure_def (a b : ℝ) (ω : ℕ → ℝ) :
    renyiMeasure a b ω = (renyiPointConfig a b ω).toMeasure := (rfl)

theorem renyiMeasure_eq_toMeasure (a b : ℝ) (ω : ℕ → ℝ) :
    renyiMeasure a b ω = (renyiPointConfig a b ω).toMeasure := (rfl)

/-- Joint Giry measurability of `(a, b, ω) ↦ renyiMeasure a b ω`. -/
@[fun_prop] theorem measurable_renyiMeasure_uncurry :
    Measurable fun p : ℝ × ℝ × (ℕ → ℝ) ↦ renyiMeasure p.1 p.2.1 p.2.2 :=
  PointConfig.measurable_toMeasure.comp measurable_renyiPointConfig_uncurry

/-- Giry measurability of `renyiMeasure a b` for fixed endpoints `a, b : ℝ`. -/
@[fun_prop] theorem measurable_renyiMeasure (a b : ℝ) : Measurable (renyiMeasure a b) :=
  measurable_renyiMeasure_uncurry.comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))

private lemma measure_sum_ofFinset_eq_finset_sum (S : Finset ℝ) :
    (PointConfig.ofFinset S).toMeasure = ∑ y ∈ S, Measure.dirac y := by
  classical
  have hfin : ∀ (T : Finset ℝ) (s : Set ℝ),
      (∑ y ∈ T, Measure.dirac y) s = ∑ y ∈ T, Measure.dirac y s := by
    intro T s
    induction T using Finset.induction_on with
    | empty => simp
    | insert y T hy ih => simp [Finset.sum_insert hy, ih]
  rw [PointConfig.toMeasure_def, PointConfig.pts_ofFinset]
  ext s hs
  rw [Measure.sum_apply _ hs, hfin S s, tsum_fintype]
  exact Finset.sum_coe_sort S (fun y ↦ Measure.dirac y s)

theorem renyiMeasure_eq_sum_dirac (a b : ℝ) (ω : ℕ → ℝ) :
    renyiMeasure a b ω = ∑ y ∈ renyiFinset a b ω, Measure.dirac y := by
  rw [renyiMeasure_def, renyiPointConfig_def, measure_sum_ofFinset_eq_finset_sum]

private lemma measure_finset_dirac_apply (S : Finset ℝ) {A : Set ℝ} (hA : MeasurableSet A) :
    (∑ y ∈ S, Measure.dirac y) A = ∑ y ∈ S, A.indicator (1 : ℝ → ℝ≥0∞) y := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert y S hy ih =>
    simp only [Finset.sum_insert hy, add_apply, Measure.dirac_apply' _ hA, ih]

theorem renyiMeasure_apply (a b : ℝ) (ω : ℕ → ℝ) {A : Set ℝ}
    [DecidablePred (· ∈ A)] (hA : MeasurableSet A) :
    renyiMeasure a b ω A = ((renyiFinset a b ω).filter (· ∈ A)).card := by
  rw [renyiMeasure_eq_sum_dirac, measure_finset_dirac_apply _ hA, Finset.card_filter,
    Nat.cast_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : y ∈ A <;> simp [hy]

theorem renyiMeasure_real_apply (a b : ℝ) (ω : ℕ → ℝ) {A : Set ℝ}
    [DecidablePred (· ∈ A)] (hA : MeasurableSet A) :
    (renyiMeasure a b ω).real A = (((renyiFinset a b ω).filter (· ∈ A)).card : ℝ) := by
  rw [Measure.real_def, renyiMeasure_apply a b ω hA, ENNReal.toReal_natCast]

theorem support_renyiMeasure (a b : ℝ) (ω : ℕ → ℝ) :
    (renyiMeasure a b ω).support = renyiSet a b ω := by
  rw [renyiSet_def]
  ext x
  rw [Measure.mem_support_iff_forall]
  constructor
  · intro hx
    by_contra hnot
    have hpos := hx (renyiFinset a b ω : Set ℝ)ᶜ
      ((Finset.finite_toSet _).isClosed.isOpen_compl.mem_nhds hnot)
    rw [renyiMeasure_eq_sum_dirac,
      measure_finset_dirac_apply _ (Finset.finite_toSet _).measurableSet.compl] at hpos
    have hzero : (∑ y ∈ renyiFinset a b ω,
        ((renyiFinset a b ω : Set ℝ)ᶜ).indicator (1 : ℝ → ℝ≥0∞) y) = 0 :=
      Finset.sum_eq_zero fun y hy ↦ Set.indicator_of_notMem (by simp [hy]) 1
    rw [hzero] at hpos
    exact lt_irrefl 0 hpos
  · intro hx s hs
    rcases mem_nhds_iff.mp hs with ⟨t, hts, ht_open, hxt⟩
    have hmeas_t : (renyiMeasure a b ω) t =
        ∑ y ∈ renyiFinset a b ω, t.indicator (1 : ℝ → ℝ≥0∞) y := by
      rw [renyiMeasure_eq_sum_dirac, measure_finset_dirac_apply _ ht_open.measurableSet]
    have hpos : (0 : ℝ≥0∞) < renyiMeasure a b ω t := by
      rw [hmeas_t]
      have hterm : t.indicator (1 : ℝ → ℝ≥0∞) x = 1 := Set.indicator_of_mem hxt 1
      have hle : (1 : ℝ≥0∞) ≤ ∑ y ∈ renyiFinset a b ω, t.indicator (1 : ℝ → ℝ≥0∞) y := by
        rw [← hterm]
        exact Finset.single_le_sum (fun _ _ ↦ by positivity) hx
      exact lt_of_lt_of_le zero_lt_one hle
    exact lt_of_lt_of_le hpos (measure_mono hts)

theorem renyiMeasure_Icc_eq_renyiCount (a b : ℝ) (ω : ℕ → ℝ) :
    renyiMeasure a b ω (Set.Icc a b) = renyiCount a b ω := by
  classical
  rw [renyiMeasure_apply a b ω measurableSet_Icc, renyiCount_def]
  have hfilt : (renyiFinset a b ω).filter (· ∈ Set.Icc a b) = renyiFinset a b ω := by
    rw [Finset.filter_eq_self]
    intro y hy
    have hyI := renyiFinset_subset_Icc a b ω hy
    exact ⟨hyI.1, by linarith [hyI.2]⟩
  congr 1
  convert congrArg Finset.card hfilt

theorem renyiMeasure_real_Icc_eq_renyiCount (a b : ℝ) (ω : ℕ → ℝ) :
    (renyiMeasure a b ω).real (Set.Icc a b) = (renyiCount a b ω : ℝ) := by
  rw [Measure.real_def, renyiMeasure_Icc_eq_renyiCount, ENNReal.toReal_natCast]

/-- Conditional random counting measure `N(a, b ∣ Y₁ = y)(ω)`. -/
noncomputable def renyiMeasureCond (a b y : ℝ) (ω : ℕ → ℝ) : Measure ℝ :=
  renyiMeasure a b (renyiConditionRoot a b y ω)

theorem renyiMeasureCond_def (a b y : ℝ) (ω : ℕ → ℝ) :
    renyiMeasureCond a b y ω = renyiMeasure a b (renyiConditionRoot a b y ω) := (rfl)

/-- **Equation (2) (Section 2.1 lines 158–161)**: conditioned on `Y₁ = y` (`y ∈ [a, b - 1]`),
`N(a, b ∣ Y₁ = y) = N_L + N_R + δ_y`, where `N_L = (renyiPointConfigCondLeft a b y).toMeasure`
and `N_R = (renyiPointConfigCondRight a b y).toMeasure` are independent copies of `N(a, y)` and
`N(y + 1, b)`. -/
theorem renyiMeasureCond_splitting {a b y : ℝ} (hy : y ∈ Set.Icc a (b - 1)) (ω : ℕ → ℝ) :
    renyiMeasureCond a b y ω =
      (renyiPointConfigCondLeft a b y ω).toMeasure +
        (renyiPointConfigCondRight a b y ω).toMeasure + Measure.dirac y := by
  rw [renyiMeasureCond_def, renyiMeasure_eq_sum_dirac, ← renyiFinsetCond_def,
    renyiFinsetCond_splitting hy]
  have hL := (isValidCarSet_def _ _ _).mp (isValidCarSet_renyiFinsetCondLeft hy ω)
  have hR := (isValidCarSet_def _ _ _).mp (isValidCarSet_renyiFinsetCondRight hy ω)
  have hyL : y ∉ renyiFinsetCondLeft a b y ω := fun h ↦ by linarith [(hL.1 h).2]
  have hyR : y ∉ renyiFinsetCondRight a b y ω := fun h ↦ by linarith [(hR.1 h).1]
  have hdisj : Disjoint (renyiFinsetCondLeft a b y ω) (renyiFinsetCondRight a b y ω) :=
    Finset.disjoint_left.mpr fun z hzL hzR ↦ by linarith [(hL.1 hzL).2, (hR.1 hzR).1]
  rw [Finset.sum_insert (by simp [hyL, hyR]), Finset.sum_union hdisj,
    renyiPointConfigCondLeft_def, renyiPointConfigCondRight_def,
    measure_sum_ofFinset_eq_finset_sum, measure_sum_ofFinset_eq_finset_sum]
  abel

end Papers.arxiv_2301_12115
