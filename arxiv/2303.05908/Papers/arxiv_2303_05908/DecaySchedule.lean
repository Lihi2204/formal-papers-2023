module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. V. Talalov, "The turbulence development
   at its initial stage: a scenario based on the idea of vortices decay", arXiv:2303.05908 (v3),
   https://arxiv.org/abs/2303.05908, DOI: https://doi.org/10.1063/5.0145537. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Probability.Distributions.Exponential

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Group.Arithmetic

/-!
# Vortex Decay Schedule and Multi-Step Scenario Probability Weights

Formalization of the vortex decay time schedule, survival and decay probabilities, and multi-step
scenario probability weights from Sections 4–5 of S. V. Talalov, *"The turbulence development at
its initial stage: a scenario based on the idea of vortices decay"*, `arXiv:2303.05908v3`, proved
under standard Lean axioms.

## Main declarations

- **Decay schedule and step counts**:
  `Papers.arxiv_2303_05908.decayStepCount`,
  `Papers.arxiv_2303_05908.decayCountNat`,
  `Papers.arxiv_2303_05908.decayCountNat_eq_of_two_mul_le`,
  `Papers.arxiv_2303_05908.one_le_decayCountNat_of_two_mul_le`,
  `Papers.arxiv_2303_05908.IsOrderedDecaySchedule`.
- **Single-vortex survival and decay probabilities**:
  `Papers.arxiv_2303_05908.vortexSurvivalProb`,
  `Papers.arxiv_2303_05908.singleVortexDecayProb`,
  `Papers.arxiv_2303_05908.vortexDecayMeasure`,
  `Papers.arxiv_2303_05908.isProbabilityMeasure_vortexDecayMeasure`,
  `Papers.arxiv_2303_05908.cdf_vortexDecayMeasure_eq_singleVortexDecayProb`,
  `Papers.arxiv_2303_05908.vortexDecayMeasure_real_Ioi_eq_vortexSurvivalProb`,
  `Papers.arxiv_2303_05908.vortexSurvivalProb_add_singleVortexDecayProb`,
  `Papers.arxiv_2303_05908.vortexSurvivalProb_pos`,
  `Papers.arxiv_2303_05908.vortexSurvivalProb_le_one`,
  `Papers.arxiv_2303_05908.vortexSurvivalProb_lt_one`,
  `Papers.arxiv_2303_05908.singleVortexDecayProb_nonneg`,
  `Papers.arxiv_2303_05908.singleVortexDecayProb_pos`,
  `Papers.arxiv_2303_05908.singleVortexDecayProb_lt_one`.
- **Step and scenario decay weights**:
  `Papers.arxiv_2303_05908.heaviside`,
  `Papers.arxiv_2303_05908.stepDecayWeight`,
  `Papers.arxiv_2303_05908.stepDecayWeight_eq_single_mul_pow`,
  `Papers.arxiv_2303_05908.stepDecayWeight_nonneg`,
  `Papers.arxiv_2303_05908.stepDecayWeight_le_one`,
  `Papers.arxiv_2303_05908.stepDecayWeight_pos_iff`,
  `Papers.arxiv_2303_05908.scenarioDecayWeight`,
  `Papers.arxiv_2303_05908.scenarioDecayWeight_nonneg`,
  `Papers.arxiv_2303_05908.scenarioDecayWeight_le_one`,
  `Papers.arxiv_2303_05908.scenarioDecayWeight_pos_iff`,
  `Papers.arxiv_2303_05908.isOrderedDecaySchedule_iff_scenarioDecayWeight_pos`,
  `Papers.arxiv_2303_05908.measurable_scenarioDecayWeight`,
  `Papers.arxiv_2303_05908.zeroIndex_product_eq_zero`,
  `Papers.arxiv_2303_05908.zeroIndex_product_counterexample`.

## Source correspondence

- `arXiv:2303.05908v3` (`Talalov_2023_revised2.tex`, Sections 4–5):
  - Eq. (16) (Section 4, `Talalov_2023_revised2.tex:372-375`):
    `Papers.arxiv_2303_05908.decayStepCount`,
    `Papers.arxiv_2303_05908.decayCountNat`,
    `Papers.arxiv_2303_05908.decayCountNat_eq_of_two_mul_le`,
    `Papers.arxiv_2303_05908.IsOrderedDecaySchedule`.
  - Eq. (27) (Section 5, `Talalov_2023_revised2.tex:513-516`):
    `Papers.arxiv_2303_05908.vortexSurvivalProb`,
    `Papers.arxiv_2303_05908.vortexDecayMeasure`,
    `Papers.arxiv_2303_05908.isProbabilityMeasure_vortexDecayMeasure`,
    `Papers.arxiv_2303_05908.vortexDecayMeasure_real_Ioi_eq_vortexSurvivalProb`,
    `Papers.arxiv_2303_05908.vortexSurvivalProb_pos`,
    `Papers.arxiv_2303_05908.vortexSurvivalProb_le_one`,
    `Papers.arxiv_2303_05908.vortexSurvivalProb_lt_one`.
  - Eq. (28) (Section 5, `Talalov_2023_revised2.tex:523-526`):
    `Papers.arxiv_2303_05908.singleVortexDecayProb`,
    `Papers.arxiv_2303_05908.cdf_vortexDecayMeasure_eq_singleVortexDecayProb`,
    `Papers.arxiv_2303_05908.vortexSurvivalProb_add_singleVortexDecayProb`,
    `Papers.arxiv_2303_05908.singleVortexDecayProb_nonneg`,
    `Papers.arxiv_2303_05908.singleVortexDecayProb_pos`,
    `Papers.arxiv_2303_05908.singleVortexDecayProb_lt_one`.
  - Eq. (29) (Section 5, `Talalov_2023_revised2.tex:532-535`):
    `Papers.arxiv_2303_05908.heaviside`,
    `Papers.arxiv_2303_05908.stepDecayWeight`,
    `Papers.arxiv_2303_05908.stepDecayWeight_eq_single_mul_pow`,
    `Papers.arxiv_2303_05908.stepDecayWeight_nonneg`,
    `Papers.arxiv_2303_05908.stepDecayWeight_le_one`,
    `Papers.arxiv_2303_05908.stepDecayWeight_pos_iff`.
  - Eq. (30) (Section 5, `Talalov_2023_revised2.tex:538-541`):
    `Papers.arxiv_2303_05908.scenarioDecayWeight`,
    `Papers.arxiv_2303_05908.scenarioDecayWeight_nonneg`,
    `Papers.arxiv_2303_05908.scenarioDecayWeight_le_one`,
    `Papers.arxiv_2303_05908.scenarioDecayWeight_pos_iff`,
    `Papers.arxiv_2303_05908.isOrderedDecaySchedule_iff_scenarioDecayWeight_pos`,
    `Papers.arxiv_2303_05908.measurable_scenarioDecayWeight`,
    `Papers.arxiv_2303_05908.zeroIndex_product_eq_zero`,
    `Papers.arxiv_2303_05908.zeroIndex_product_counterexample`.

## Formalization Notes

- **Lower product index in Eq. (30) (`arXiv:2303.05908v3`, Section 5,
  `Talalov_2023_revised2.tex:538-541`)**: In the prose preceding Eq. (30)
  (`Talalov_2023_revised2.tex:529`), $k$ indexes the $N$ decay intervals $[t_{k-1}, t_k]$ for
  $k = 1, \dots, N$ with $t_0 = 0$. Eq. (30) writes the product starting at $k = 0$
  ($\prod_{k=0}^N w_k(\mathsf{t^v}; t_{k-1}, t_k)$); extending the index down to $k = 0$ with
  $t_{-1} = t_0 = 0$ introduces the factor $w_0(\mathsf{t^v}; 0, 0) = 0$, causing the product to
  vanish identically even for $\mathsf{t^v} > 0$ and ordered decay schedules
  $0 < t_1 < \dots < t_N < t$ (`Papers.arxiv_2303_05908.zeroIndex_product_eq_zero`,
  `Papers.arxiv_2303_05908.zeroIndex_product_counterexample`). Restricting the product to
  $k = 1, \dots, N$ (`Papers.arxiv_2303_05908.scenarioDecayWeight`) repairs
  Eq. (30) so that positivity holds if and only if $0 < t_1 < \dots < t_N$
  (`Papers.arxiv_2303_05908.scenarioDecayWeight_pos_iff`).
-/

public section

namespace Papers.arxiv_2303_05908

/-! ### Decay schedule and step counts -/

/-- Signed integer decay count $\lfloor t / \mathsf{t^v} \rfloor - 1$ for evolution time $t$ and
vortex lifetime scale $\mathsf{t^v}$. -/
noncomputable def decayStepCount (t tv : ℝ) : ℤ :=
  ⌊t / tv⌋ - 1

/-- Unfolding lemma for `decayStepCount`. -/
theorem decayStepCount_def (t tv : ℝ) : decayStepCount t tv = ⌊t / tv⌋ - 1 := by
  rfl

@[simp]
theorem decayStepCount_zero_left (tv : ℝ) : decayStepCount 0 tv = -1 := by
  rw [decayStepCount_def]
  simp

@[simp]
theorem decayStepCount_zero_right (t : ℝ) : decayStepCount t 0 = -1 := by
  rw [decayStepCount_def]
  simp

/-- Natural-number count $N = (\lfloor t / \mathsf{t^v} \rfloor - 1)_+$ of decay events in $[0, t]$
for vortex lifetime scale $\mathsf{t^v}$. -/
noncomputable def decayCountNat (t tv : ℝ) : ℕ :=
  (⌊t / tv⌋ - 1).toNat

/-- Unfolding lemma for `decayCountNat`. -/
theorem decayCountNat_def (t tv : ℝ) : decayCountNat t tv = (⌊t / tv⌋ - 1).toNat := by
  rfl

@[simp]
theorem decayCountNat_zero_left (tv : ℝ) : decayCountNat 0 tv = 0 := by
  rw [decayCountNat_def]
  simp

@[simp]
theorem decayCountNat_zero_right (t : ℝ) : decayCountNat t 0 = 0 := by
  rw [decayCountNat_def]
  simp

private lemma two_le_floor_div {t tv : ℝ} (htv : 0 < tv) (ht : 2 * tv ≤ t) :
    (2 : ℤ) ≤ ⌊t / tv⌋ :=
  Int.le_floor.2 (by exact_mod_cast (le_div_iff₀ htv).2 ht)

/-- When $\mathsf{t^v} > 0$ and $t \ge 2\mathsf{t^v}$, at least one decay step occurs and the
natural-number decay count agrees with `decayStepCount` in $\mathbb{Z}$. -/
theorem decayCountNat_eq_of_two_mul_le {t tv : ℝ} (htv : 0 < tv) (ht : 2 * tv ≤ t) :
    (decayCountNat t tv : ℤ) = decayStepCount t tv := by
  have hfl := two_le_floor_div htv ht
  rw [decayCountNat_def, decayStepCount_def]
  exact Int.toNat_of_nonneg (by omega)

/-- When $\mathsf{t^v} > 0$ and $t \ge 2\mathsf{t^v}$, the decay event count is at least $1$. -/
theorem one_le_decayCountNat_of_two_mul_le {t tv : ℝ} (htv : 0 < tv) (ht : 2 * tv ≤ t) :
    1 ≤ decayCountNat t tv := by
  have hfl := two_le_floor_div htv ht
  rw [decayCountNat_def]
  omega

/-- Predicate expressing that `ts : Fin N → ℝ` is a strictly increasing sequence of decay instants
$0 < t_1 < t_2 < \dots < t_N < t$ inside $(0, t)$. -/
def IsOrderedDecaySchedule (t : ℝ) (N : ℕ) (ts : Fin N → ℝ) : Prop :=
  (∀ k, 0 < ts k ∧ ts k < t) ∧ StrictMono ts

/-- Unfolding equivalence for `IsOrderedDecaySchedule`. -/
theorem isOrderedDecaySchedule_def (t : ℝ) (N : ℕ) (ts : Fin N → ℝ) :
    IsOrderedDecaySchedule t N ts ↔ (∀ k, 0 < ts k ∧ ts k < t) ∧ StrictMono ts := by
  rfl

theorem isOrderedDecaySchedule_iff (t : ℝ) (N : ℕ) (ts : Fin N → ℝ) :
    IsOrderedDecaySchedule t N ts ↔ (∀ k, 0 < ts k ∧ ts k < t) ∧ StrictMono ts := by
  rfl

/-- Positivity of each decay instant in an ordered decay schedule. -/
theorem IsOrderedDecaySchedule.pos {t : ℝ} {N : ℕ} {ts : Fin N → ℝ}
    (h : IsOrderedDecaySchedule t N ts) (k : Fin N) : 0 < ts k := by
  exact (h.1 k).1

/-- Strict upper bound $t_k < t$ for each decay instant in an ordered decay schedule. -/
theorem IsOrderedDecaySchedule.lt {t : ℝ} {N : ℕ} {ts : Fin N → ℝ}
    (h : IsOrderedDecaySchedule t N ts) (k : Fin N) : ts k < t := by
  exact (h.1 k).2

/-- Strict monotonicity $t_1 < \dots < t_N$ of an ordered decay schedule. -/
theorem IsOrderedDecaySchedule.strictMono {t : ℝ} {N : ℕ} {ts : Fin N → ℝ}
    (h : IsOrderedDecaySchedule t N ts) : StrictMono ts := by
  exact h.2

/-- Strict positivity of the horizon $t$ when an ordered decay schedule has $N > 0$ steps. -/
theorem IsOrderedDecaySchedule.t_pos {t : ℝ} {N : ℕ} (hN : 0 < N) {ts : Fin N → ℝ}
    (h : IsOrderedDecaySchedule t N ts) : 0 < t :=
  (h.pos ⟨0, hN⟩).trans (h.lt ⟨0, hN⟩)

/-! ### Single-vortex survival and decay probabilities -/

/-- Single-vortex survival probability $p_1(\mathsf{t^v}; t) = \exp(-t / \mathsf{t^v})$ over a
time interval of duration $t$ for vortex lifetime scale $\mathsf{t^v}$. -/
noncomputable def vortexSurvivalProb (tv t : ℝ) : ℝ :=
  Real.exp (-t / tv)

/-- Unfolding lemma for `vortexSurvivalProb`. -/
theorem vortexSurvivalProb_def (tv t : ℝ) :
    vortexSurvivalProb tv t = Real.exp (-t / tv) := by
  rfl

@[simp]
theorem vortexSurvivalProb_zero_right (tv : ℝ) : vortexSurvivalProb tv 0 = 1 := by
  rw [vortexSurvivalProb_def]
  simp

@[simp]
theorem vortexSurvivalProb_zero_left (t : ℝ) : vortexSurvivalProb 0 t = 1 := by
  rw [vortexSurvivalProb_def]
  simp

/-- Single-vortex decay probability $w_1(\mathsf{t^v}; t) = 1 - \exp(-t / \mathsf{t^v})$ over a
time interval of duration $t$ for vortex lifetime scale $\mathsf{t^v}$. -/
noncomputable def singleVortexDecayProb (tv t : ℝ) : ℝ :=
  1 - Real.exp (-t / tv)

/-- Unfolding lemma for `singleVortexDecayProb`. -/
theorem singleVortexDecayProb_def (tv t : ℝ) :
    singleVortexDecayProb tv t = 1 - Real.exp (-t / tv) := by
  rfl

@[simp]
theorem singleVortexDecayProb_zero_right (tv : ℝ) : singleVortexDecayProb tv 0 = 0 := by
  rw [singleVortexDecayProb_def]
  simp

@[simp]
theorem singleVortexDecayProb_zero_left (t : ℝ) : singleVortexDecayProb 0 t = 0 := by
  rw [singleVortexDecayProb_def]
  simp

/-- Exponential decay-time probability distribution on $\mathbb{R}$ with rate
$(\mathsf{t^v})^{-1}$ underlying `vortexSurvivalProb` and `singleVortexDecayProb`
(Eqs. (27)–(28)). -/
noncomputable def vortexDecayMeasure (tv : ℝ) : MeasureTheory.Measure ℝ :=
  ProbabilityTheory.expMeasure tv⁻¹

/-- Unfolding lemma for `vortexDecayMeasure`. -/
theorem vortexDecayMeasure_def (tv : ℝ) :
    vortexDecayMeasure tv = ProbabilityTheory.expMeasure tv⁻¹ := by rfl

/-- For $\mathsf{t^v} > 0$, `vortexDecayMeasure tv` is a probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_vortexDecayMeasure {tv : ℝ} (htv : 0 < tv) :
    MeasureTheory.IsProbabilityMeasure (vortexDecayMeasure tv) :=
  ProbabilityTheory.isProbabilityMeasure_expMeasure (inv_pos.mpr htv)

/-- For $\mathsf{t^v} > 0$ and $t \ge 0$, the cumulative distribution function of
`vortexDecayMeasure tv` equals `singleVortexDecayProb tv t` (Eq. (28)). -/
theorem cdf_vortexDecayMeasure_eq_singleVortexDecayProb {tv t : ℝ} (htv : 0 < tv)
    (ht : 0 ≤ t) :
    ProbabilityTheory.cdf (vortexDecayMeasure tv) t = singleVortexDecayProb tv t := by
  rw [vortexDecayMeasure, ProbabilityTheory.cdf_expMeasure_eq (inv_pos.mpr htv) t,
    singleVortexDecayProb_def, ite_eq_left_iff.mpr fun h ↦ (h ht).elim]
  have hexp : -(tv⁻¹ * t) = -t / tv := by ring
  rw [hexp]

/-- For $\mathsf{t^v} > 0$ and $t \ge 0$, `vortexSurvivalProb tv t` equals the tail probability
$\mathbb{P}_{\mathrm{Exp}(1/\mathsf{t^v})}((t, \infty))$ of `vortexDecayMeasure tv`
(Eq. (27)). -/
theorem vortexDecayMeasure_real_Ioi_eq_vortexSurvivalProb {tv t : ℝ} (htv : 0 < tv)
    (ht : 0 ≤ t) :
    (vortexDecayMeasure tv).real (Set.Ioi t) = vortexSurvivalProb tv t := by
  have : MeasureTheory.IsProbabilityMeasure (vortexDecayMeasure tv) :=
    isProbabilityMeasure_vortexDecayMeasure htv
  have hle : vortexDecayMeasure tv (Set.Iic t) ≤ 1 :=
    (MeasureTheory.measure_mono (Set.subset_univ _)).trans_eq MeasureTheory.measure_univ
  have hsurv : (vortexDecayMeasure tv).real (Set.Ioi t) =
      1 - ProbabilityTheory.cdf (vortexDecayMeasure tv) t := by
    rw [← Set.compl_Iic, MeasureTheory.measureReal_def,
      MeasureTheory.measure_compl measurableSet_Iic (MeasureTheory.measure_ne_top _ _),
      MeasureTheory.measure_univ, ENNReal.toReal_sub_of_le hle ENNReal.one_ne_top,
      ENNReal.toReal_one, ← MeasureTheory.measureReal_def, ← ProbabilityTheory.cdf_eq_real]
  rw [hsurv, cdf_vortexDecayMeasure_eq_singleVortexDecayProb htv ht, singleVortexDecayProb_def,
    vortexSurvivalProb_def]
  ring

/-- Complementarity between survival and decay probabilities:
$p_1(\mathsf{t^v}; t) + w_1(\mathsf{t^v}; t) = 1$. -/
theorem vortexSurvivalProb_add_singleVortexDecayProb (tv t : ℝ) :
    vortexSurvivalProb tv t + singleVortexDecayProb tv t = 1 := by
  rw [vortexSurvivalProb_def, singleVortexDecayProb_def]
  ring

/-- The single-vortex survival probability is everywhere strictly positive. -/
theorem vortexSurvivalProb_pos (tv t : ℝ) : 0 < vortexSurvivalProb tv t := by
  rw [vortexSurvivalProb_def]
  exact Real.exp_pos _

/-- The single-vortex survival probability is everywhere nonnegative. -/
theorem vortexSurvivalProb_nonneg (tv t : ℝ) : 0 ≤ vortexSurvivalProb tv t :=
  (vortexSurvivalProb_pos tv t).le

/-- For $\mathsf{t^v} > 0$ and $t \ge 0$, the single-vortex survival probability is at most $1$
as the tail probability of `vortexDecayMeasure tv`. -/
theorem vortexSurvivalProb_le_one {tv t : ℝ} (htv : 0 < tv) (ht : 0 ≤ t) :
    vortexSurvivalProb tv t ≤ 1 := by
  have : MeasureTheory.IsProbabilityMeasure (vortexDecayMeasure tv) :=
    isProbabilityMeasure_vortexDecayMeasure htv
  rw [← vortexDecayMeasure_real_Ioi_eq_vortexSurvivalProb htv ht, MeasureTheory.measureReal_def]
  have hle : vortexDecayMeasure tv (Set.Ioi t) ≤ 1 :=
    (MeasureTheory.measure_mono (Set.subset_univ _)).trans_eq MeasureTheory.measure_univ
  exact (ENNReal.toReal_mono ENNReal.one_ne_top hle).trans_eq ENNReal.toReal_one

/-- For $\mathsf{t^v} > 0$ and $t > 0$, the single-vortex survival probability is strictly less
than $1$. -/
theorem vortexSurvivalProb_lt_one {tv t : ℝ} (htv : 0 < tv) (ht : 0 < t) :
    vortexSurvivalProb tv t < 1 := by
  rw [vortexSurvivalProb_def, Real.exp_lt_one_iff, neg_div]
  exact neg_neg_of_pos (div_pos ht htv)

/-- For $\mathsf{t^v} > 0$ and $t \ge 0$, the single-vortex decay probability is nonnegative. -/
theorem singleVortexDecayProb_nonneg {tv t : ℝ} (htv : 0 < tv) (ht : 0 ≤ t) :
    0 ≤ singleVortexDecayProb tv t := by
  rw [singleVortexDecayProb_def, ← vortexSurvivalProb_def]
  exact sub_nonneg.2 (vortexSurvivalProb_le_one htv ht)

/-- For $\mathsf{t^v} > 0$ and $t > 0$, the single-vortex decay probability is strictly
positive. -/
theorem singleVortexDecayProb_pos {tv t : ℝ} (htv : 0 < tv) (ht : 0 < t) :
    0 < singleVortexDecayProb tv t := by
  rw [singleVortexDecayProb_def, ← vortexSurvivalProb_def]
  exact sub_pos.2 (vortexSurvivalProb_lt_one htv ht)

/-- The single-vortex decay probability is everywhere strictly less than $1$. -/
theorem singleVortexDecayProb_lt_one (tv t : ℝ) : singleVortexDecayProb tv t < 1 := by
  rw [singleVortexDecayProb_def]
  exact sub_lt_self 1 (Real.exp_pos _)

/-- The single-vortex decay probability is everywhere at most $1$. -/
theorem singleVortexDecayProb_le_one (tv t : ℝ) : singleVortexDecayProb tv t ≤ 1 :=
  (singleVortexDecayProb_lt_one tv t).le

/-! ### Heaviside step function and k-vortex step decay weight -/

/-- Strict Heaviside step function $\theta(x) = \mathbf{1}_{(0, \infty)}(x)$. -/
noncomputable def heaviside (x : ℝ) : ℝ :=
  if 0 < x then 1 else 0

/-- Unfolding lemma for `heaviside`. -/
theorem heaviside_def (x : ℝ) : heaviside x = if 0 < x then 1 else 0 := by
  rfl

@[simp]
theorem heaviside_pos {x : ℝ} (hx : 0 < x) : heaviside x = 1 := by
  rw [heaviside_def]
  exact ite_eq_left_iff.mpr fun h ↦ (h hx).elim

@[simp]
theorem heaviside_nonpos {x : ℝ} (hx : x ≤ 0) : heaviside x = 0 := by
  rw [heaviside_def]
  exact ite_eq_right_iff.mpr fun h ↦ (not_lt.2 hx h).elim

/-- Nonnegativity of the strict Heaviside step function. -/
theorem heaviside_nonneg (x : ℝ) : 0 ≤ heaviside x := by
  rcases lt_or_ge 0 x with hx | hx
  · rw [heaviside_pos hx]
    exact zero_le_one
  · rw [heaviside_nonpos hx]

/-- Unit upper bound for the strict Heaviside step function. -/
theorem heaviside_le_one (x : ℝ) : heaviside x ≤ 1 := by
  rcases lt_or_ge 0 x with hx | hx
  · rw [heaviside_pos hx]
  · rw [heaviside_nonpos hx]
    exact zero_le_one

/-- Borel measurability of the strict Heaviside step function. -/
theorem measurable_heaviside : Measurable heaviside := by
  have heq : heaviside = fun x : ℝ ↦ if 0 < x then (1 : ℝ) else 0 := funext heaviside_def
  rw [heq]
  exact Measurable.ite measurableSet_Ioi measurable_const measurable_const

/-- Probability weight $w_k(\mathsf{t^v}; t_{k-1}, t_k)$ that among $k$ independent vortices
present on $[t_{k-1}, t_k]$, one decays at $t_k$ and the remaining $k - 1$ survive. -/
noncomputable def stepDecayWeight (tv : ℝ) (k : ℕ) (tPrev tCurr : ℝ) : ℝ :=
  heaviside (tCurr - tPrev) * (1 - Real.exp (-(tCurr - tPrev) / tv)) *
    Real.exp (-((k : ℝ) - 1) * ((tCurr - tPrev) / tv))

/-- Unfolding lemma for `stepDecayWeight`. -/
theorem stepDecayWeight_def (tv : ℝ) (k : ℕ) (tPrev tCurr : ℝ) :
    stepDecayWeight tv k tPrev tCurr =
      heaviside (tCurr - tPrev) * (1 - Real.exp (-(tCurr - tPrev) / tv)) *
        Real.exp (-((k : ℝ) - 1) * ((tCurr - tPrev) / tv)) := by
  rfl

@[simp]
theorem stepDecayWeight_of_le (tv : ℝ) (k : ℕ) {tPrev tCurr : ℝ} (h : tCurr ≤ tPrev) :
    stepDecayWeight tv k tPrev tCurr = 0 := by
  rw [stepDecayWeight_def, heaviside_nonpos (sub_nonpos.2 h), zero_mul, zero_mul]

@[simp]
theorem stepDecayWeight_zero_tv (k : ℕ) (tPrev tCurr : ℝ) :
    stepDecayWeight 0 k tPrev tCurr = 0 := by
  rw [stepDecayWeight_def]
  simp

/-- Factorization of the $k$-vortex step weight for $k \ge 1$ and $t_{k-1} < t_k$:
$w_k(\mathsf{t^v}; t_{k-1}, t_k) =
  w_1(\mathsf{t^v}; t_k - t_{k-1}) \cdot p_1(\mathsf{t^v}; t_k - t_{k-1})^{k - 1}$. -/
theorem stepDecayWeight_eq_single_mul_pow (tv : ℝ) {k : ℕ} (hk : 1 ≤ k)
    {tPrev tCurr : ℝ} (ht : tPrev < tCurr) :
    stepDecayWeight tv k tPrev tCurr =
      singleVortexDecayProb tv (tCurr - tPrev) *
        vortexSurvivalProb tv (tCurr - tPrev) ^ (k - 1) := by
  rw [stepDecayWeight_def, singleVortexDecayProb_def, vortexSurvivalProb_def,
    heaviside_pos (sub_pos.2 ht), one_mul, ← Real.exp_nat_mul, Nat.cast_sub hk]
  congr 2
  simp only [Nat.cast_one]
  ring

/-- For $\mathsf{t^v} > 0$, every step decay weight is nonnegative. -/
theorem stepDecayWeight_nonneg {tv : ℝ} (htv : 0 < tv) (k : ℕ) (tPrev tCurr : ℝ) :
    0 ≤ stepDecayWeight tv k tPrev tCurr := by
  by_cases ht : tCurr ≤ tPrev
  · rw [stepDecayWeight_of_le tv k ht]
  · have ht' : tPrev < tCurr := lt_of_not_ge ht
    rw [stepDecayWeight_def, heaviside_pos (sub_pos.2 ht'), one_mul, ← singleVortexDecayProb_def]
    exact mul_nonneg (singleVortexDecayProb_nonneg htv (sub_nonneg.2 ht'.le))
      (Real.exp_pos _).le

/-- For $\mathsf{t^v} > 0$ and $k \ge 1$, every step decay weight is at most $1$. -/
theorem stepDecayWeight_le_one {tv : ℝ} (htv : 0 < tv) {k : ℕ} (hk : 1 ≤ k)
    (tPrev tCurr : ℝ) : stepDecayWeight tv k tPrev tCurr ≤ 1 := by
  by_cases ht : tCurr ≤ tPrev
  · rw [stepDecayWeight_of_le tv k ht]
    exact zero_le_one
  · have ht' : tPrev < tCurr := lt_of_not_ge ht
    rw [stepDecayWeight_eq_single_mul_pow tv hk ht']
    have hw1 : singleVortexDecayProb tv (tCurr - tPrev) ≤ 1 :=
      singleVortexDecayProb_le_one tv (tCurr - tPrev)
    have hp0 : 0 ≤ vortexSurvivalProb tv (tCurr - tPrev) :=
      vortexSurvivalProb_nonneg tv (tCurr - tPrev)
    have hp1 : vortexSurvivalProb tv (tCurr - tPrev) ≤ 1 :=
      vortexSurvivalProb_le_one htv (sub_nonneg.2 ht'.le)
    calc
      singleVortexDecayProb tv (tCurr - tPrev) *
          vortexSurvivalProb tv (tCurr - tPrev) ^ (k - 1)
        ≤ 1 * 1 ^ (k - 1) :=
          mul_le_mul hw1 (pow_le_pow_left₀ hp0 hp1 (k - 1))
            (pow_nonneg hp0 (k - 1)) zero_le_one
      _ = 1 := by simp

/-- For $\mathsf{t^v} > 0$, the step decay weight $w_k(\mathsf{t^v}; t_{k-1}, t_k)$ is strictly
positive if and only if $t_{k-1} < t_k$. -/
theorem stepDecayWeight_pos_iff {tv : ℝ} (htv : 0 < tv) (k : ℕ) (tPrev tCurr : ℝ) :
    0 < stepDecayWeight tv k tPrev tCurr ↔ tPrev < tCurr := by
  constructor
  · intro hpos
    by_contra hle
    rw [stepDecayWeight_of_le tv k (not_lt.1 hle)] at hpos
    exact lt_irrefl 0 hpos
  · intro ht
    rw [stepDecayWeight_def, heaviside_pos (sub_pos.2 ht), one_mul, ← singleVortexDecayProb_def]
    exact mul_pos (singleVortexDecayProb_pos htv (sub_pos.2 ht)) (Real.exp_pos _)

/-- Joint measurability of `stepDecayWeight` in $(\mathsf{t^v}, t_{k-1}, t_k)$. -/
theorem measurable_stepDecayWeight (k : ℕ) :
    Measurable (fun p : ℝ × ℝ × ℝ ↦ stepDecayWeight p.1 k p.2.1 p.2.2) := by
  simp only [stepDecayWeight_def]
  have hdiff : Measurable (fun p : ℝ × ℝ × ℝ ↦ p.2.2 - p.2.1) :=
    measurable_snd.snd.sub measurable_snd.fst
  refine ((measurable_heaviside.comp hdiff).mul
    (measurable_const.sub (Real.continuous_exp.measurable.comp
      (hdiff.neg.div measurable_fst)))).mul
    (Real.continuous_exp.measurable.comp (measurable_const.mul (hdiff.div measurable_fst)))

/-! ### Multi-step scenario probability weight and zero-index counterexample -/

/-- Total scenario probability weight
$w(\mathsf{t^v}; t_1, \dots, t_N) = \prod_{k=1}^N w_k(\mathsf{t^v}; t_{k-1}, t_k)$ (with $t_0 = 0$)
for an $N$-step decay trajectory $t_1, \dots, t_N$ and vortex lifetime scale $\mathsf{t^v}$. -/
noncomputable def scenarioDecayWeight (tv : ℝ) (N : ℕ) (ts : Fin N → ℝ) : ℝ :=
  ∏ k : Fin N,
    stepDecayWeight tv (k.1 + 1)
      (if _ : k.1 = 0 then 0 else ts ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.1 1) k.isLt⟩)
      (ts k)

/-- Unfolding lemma for `scenarioDecayWeight`. -/
theorem scenarioDecayWeight_def (tv : ℝ) (N : ℕ) (ts : Fin N → ℝ) :
    scenarioDecayWeight tv N ts =
      ∏ k : Fin N,
        stepDecayWeight tv (k.1 + 1)
          (if _ : k.1 = 0 then 0 else ts ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.1 1) k.isLt⟩)
          (ts k) := by
  rfl

@[simp]
theorem scenarioDecayWeight_zero (tv : ℝ) (ts : Fin 0 → ℝ) :
    scenarioDecayWeight tv 0 ts = 1 := by
  rw [scenarioDecayWeight_def]
  simp

@[simp]
theorem scenarioDecayWeight_zero_tv (n : ℕ) (ts : Fin (n + 1) → ℝ) :
    scenarioDecayWeight 0 (n + 1) ts = 0 := by
  rw [scenarioDecayWeight_def, Fin.prod_univ_succ]
  simp

/-- For $\mathsf{t^v} > 0$, the scenario probability weight is nonnegative on $\mathbb{R}^N$. -/
theorem scenarioDecayWeight_nonneg {tv : ℝ} (htv : 0 < tv) (N : ℕ) (ts : Fin N → ℝ) :
    0 ≤ scenarioDecayWeight tv N ts := by
  rw [scenarioDecayWeight_def]
  exact Finset.prod_nonneg fun k _ ↦ stepDecayWeight_nonneg htv _ _ _

/-- For $\mathsf{t^v} > 0$, the scenario probability weight is at most $1$ on $\mathbb{R}^N$. -/
theorem scenarioDecayWeight_le_one {tv : ℝ} (htv : 0 < tv) (N : ℕ) (ts : Fin N → ℝ) :
    scenarioDecayWeight tv N ts ≤ 1 := by
  rw [scenarioDecayWeight_def]
  apply Finset.prod_le_one₀
  · intro k _
    exact stepDecayWeight_nonneg htv _ _ _
  · intro k _
    exact stepDecayWeight_le_one htv (by omega) _ _

/-- For $\mathsf{t^v} > 0$, the scenario probability weight $w(\mathsf{t^v}; t_1, \dots, t_N)$ is
strictly positive if and only if $0 < t_1$ (when $N > 0$) and $t_1 < \dots < t_N$. -/
theorem scenarioDecayWeight_pos_iff {tv : ℝ} (htv : 0 < tv) (N : ℕ) (ts : Fin N → ℝ) :
    0 < scenarioDecayWeight tv N ts ↔
      (∀ h : 0 < N, 0 < ts ⟨0, h⟩) ∧ StrictMono ts := by
  rw [scenarioDecayWeight_def]
  have hpos_iff :
      (0 < ∏ k : Fin N, stepDecayWeight tv (k.1 + 1)
        (if _ : k.1 = 0 then 0 else ts ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.1 1) k.isLt⟩)
        (ts k)) ↔
      ∀ k : Fin N,
        (if _ : k.1 = 0 then 0 else ts ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.1 1) k.isLt⟩) <
          ts k := by
    constructor
    · intro hprod k
      by_contra hle
      have hk0 : stepDecayWeight tv (k.1 + 1)
          (if _ : k.1 = 0 then 0 else ts ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.1 1) k.isLt⟩)
          (ts k) = 0 :=
        stepDecayWeight_of_le tv (k.1 + 1) (not_lt.1 hle)
      have hzero : (∏ j : Fin N, stepDecayWeight tv (j.1 + 1)
          (if _ : j.1 = 0 then 0 else ts ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le j.1 1) j.isLt⟩)
          (ts j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k) hk0
      linarith
    · intro hk
      exact Finset.prod_pos fun k _ ↦ (stepDecayWeight_pos_iff htv _ _ _).2 (hk k)
  rw [hpos_iff]
  constructor
  · intro hk
    refine ⟨fun hN ↦ ?_, ?_⟩
    · have h0 := hk ⟨0, hN⟩
      simpa using h0
    · cases N with
      | zero => exact fun i ↦ Fin.elim0 i
      | succ n =>
        refine Fin.strictMono_iff_lt_succ.2 fun i ↦ ?_
        have hi := hk i.succ
        simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel] at hi
        exact hi
  · rintro ⟨h0, hmono⟩ k
    have hN : 0 < N := Nat.zero_lt_of_lt k.isLt
    by_cases hk0 : k.1 = 0
    · have hk_eq : k = ⟨0, hN⟩ := Fin.ext hk0
      simp only [↓reduceDIte, hk_eq]
      exact h0 hN
    · simp only [hk0, ↓reduceDIte]
      exact hmono (Fin.mk_lt_mk.2 (Nat.sub_lt (Nat.pos_of_ne_zero hk0) zero_lt_one))

/-- Variant of `scenarioDecayWeight_pos_iff` when $N > 0$ is given explicitly. -/
theorem scenarioDecayWeight_pos_iff_of_pos {tv : ℝ} (htv : 0 < tv) {N : ℕ} (hN : 0 < N)
    (ts : Fin N → ℝ) :
    0 < scenarioDecayWeight tv N ts ↔ 0 < ts ⟨0, hN⟩ ∧ StrictMono ts := by
  rw [scenarioDecayWeight_pos_iff htv N ts]
  exact ⟨fun ⟨h0, hs⟩ ↦ ⟨h0 hN, hs⟩, fun ⟨h0, hs⟩ ↦ ⟨fun _ ↦ h0, hs⟩⟩

/-- On $(-\infty, t)^N$ with $\mathsf{t^v} > 0$, strict positivity of the scenario probability
weight characterizes ordered decay schedules $0 < t_1 < \dots < t_N < t$. -/
theorem isOrderedDecaySchedule_iff_scenarioDecayWeight_pos
    {tv t : ℝ} (htv : 0 < tv) (N : ℕ) (ts : Fin N → ℝ) (hts : ∀ k, ts k < t) :
    IsOrderedDecaySchedule t N ts ↔ 0 < scenarioDecayWeight tv N ts := by
  rw [isOrderedDecaySchedule_iff, scenarioDecayWeight_pos_iff htv N ts]
  constructor
  · rintro ⟨hb, hs⟩
    exact ⟨fun hN ↦ (hb ⟨0, hN⟩).1, hs⟩
  · rintro ⟨h0, hs⟩
    refine ⟨fun k ↦ ⟨?_, hts k⟩, hs⟩
    have hN : 0 < N := Nat.zero_lt_of_lt k.isLt
    by_cases hk0 : k.1 = 0
    · have hk_eq : k = ⟨0, hN⟩ := Fin.ext hk0
      rw [hk_eq]
      exact h0 hN
    · exact (h0 hN).trans (hs (Fin.mk_lt_mk.2 (Nat.pos_of_ne_zero hk0)))

/-- Joint measurability of the scenario probability weight in $(\mathsf{t^v}, t_1, \dots, t_N)$. -/
theorem measurable_scenarioDecayWeight (N : ℕ) :
    Measurable (fun p : ℝ × (Fin N → ℝ) ↦ scenarioDecayWeight p.1 N p.2) := by
  simp only [scenarioDecayWeight_def]
  refine Finset.measurable_prod Finset.univ fun k _ ↦ ?_
  have hcurr : Measurable (fun p : ℝ × (Fin N → ℝ) ↦ p.2 k) :=
    (measurable_pi_apply k).comp measurable_snd
  have hprev : Measurable (fun p : ℝ × (Fin N → ℝ) ↦
      if _ : k.1 = 0 then 0 else p.2 ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.1 1) k.isLt⟩) := by
    by_cases hk : k.1 = 0
    · simp only [hk, ↓reduceDIte]
      exact measurable_const
    · simp only [hk, ↓reduceDIte]
      exact (measurable_pi_apply
        (⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.1 1) k.isLt⟩ : Fin N)).comp
        measurable_snd
  exact (measurable_stepDecayWeight (k.1 + 1)).comp
    (measurable_fst.prodMk (hprev.prodMk hcurr))

/-- Extending the scenario probability weight product down to $k = 0$ with $t_{-1} = t_0 = 0$
factors into $w_0(\mathsf{t^v}; 0, 0)$ times the repaired scenario weight `scenarioDecayWeight`. -/
theorem zeroIndex_product_eq_step_mul_scenario (tv : ℝ) (N : ℕ) (ts : Fin N → ℝ) :
    (∏ k : Fin (N + 1),
      stepDecayWeight tv k.1
        (if h1 : k.1 ≤ 1 then 0 else
          ts ⟨k.1 - 2, Nat.sub_lt_left_of_lt_add (Nat.lt_of_not_ge h1)
            (Nat.add_comm N 2 ▸ Nat.lt_succ_of_lt k.isLt)⟩)
        (if h0 : k.1 = 0 then 0 else
          ts ⟨k.1 - 1, Nat.sub_lt_left_of_lt_add (Nat.one_le_iff_ne_zero.2 h0)
            (Nat.add_comm N 1 ▸ k.isLt)⟩)) =
      stepDecayWeight tv 0 0 0 * scenarioDecayWeight tv N ts := by
  rw [Fin.prod_univ_succ, scenarioDecayWeight_def]
  congr 1
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
    Nat.add_sub_cancel]
  by_cases hk : k.1 = 0
  · simp only [hk, ↓reduceDIte]
    congr 2
    exact Fin.ext hk.symm
  · simp [hk]

/-- Extending the scenario probability weight product down to $k = 0$ with $t_{-1} = t_0 = 0$
yields $0$ identically for all $\mathsf{t^v}$ and all sequences $t_1, \dots, t_N$. -/
theorem zeroIndex_product_eq_zero (tv : ℝ) (N : ℕ) (ts : Fin N → ℝ) :
    (∏ k : Fin (N + 1),
      stepDecayWeight tv k.1
        (if h1 : k.1 ≤ 1 then 0 else
          ts ⟨k.1 - 2, Nat.sub_lt_left_of_lt_add (Nat.lt_of_not_ge h1)
            (Nat.add_comm N 2 ▸ Nat.lt_succ_of_lt k.isLt)⟩)
        (if h0 : k.1 = 0 then 0 else
          ts ⟨k.1 - 1, Nat.sub_lt_left_of_lt_add (Nat.one_le_iff_ne_zero.2 h0)
            (Nat.add_comm N 1 ▸ k.isLt)⟩)) = 0 := by
  rw [zeroIndex_product_eq_step_mul_scenario]
  simp

/-- Concrete counterexample on an ordered decay schedule $0 < t_1 < t_2 < t$ with
$\mathsf{t^v} > 0$: the repaired scenario weight is strictly positive, whereas the $k = 0$ product
vanishes. -/
theorem zeroIndex_product_counterexample :
    ∃ (tv t : ℝ) (N : ℕ) (ts : Fin N → ℝ),
      0 < tv ∧ 0 < t ∧ N = decayCountNat t tv ∧ 0 < N ∧
        IsOrderedDecaySchedule t N ts ∧
        0 < scenarioDecayWeight tv N ts ∧
        (∏ k : Fin (N + 1),
          stepDecayWeight tv k.1
            (if h1 : k.1 ≤ 1 then 0 else
              ts ⟨k.1 - 2, Nat.sub_lt_left_of_lt_add (Nat.lt_of_not_ge h1)
                (Nat.add_comm N 2 ▸ Nat.lt_succ_of_lt k.isLt)⟩)
            (if h0 : k.1 = 0 then 0 else
              ts ⟨k.1 - 1, Nat.sub_lt_left_of_lt_add (Nat.one_le_iff_ne_zero.2 h0)
                (Nat.add_comm N 1 ▸ k.isLt)⟩)) = 0 := by
  let ts : Fin 2 → ℝ := fun k ↦ (k.1 : ℝ) + 1
  refine ⟨1, 3, 2, ts, zero_lt_one, by norm_num, ?_, by omega, ?_, ?_,
    zeroIndex_product_eq_zero 1 2 ts⟩
  · rw [decayCountNat_def]
    norm_num
  · refine ⟨fun k ↦ ?_, Fin.strictMono_iff_lt_succ.2 fun i ↦ ?_⟩
    · fin_cases k <;> dsimp [ts] <;> norm_num
    · fin_cases i
      dsimp [ts]
      norm_num
  · rw [scenarioDecayWeight_pos_iff zero_lt_one 2 ts]
    refine ⟨fun _ ↦ by dsimp [ts]; norm_num, Fin.strictMono_iff_lt_succ.2 fun i ↦ ?_⟩
    fin_cases i
    dsimp [ts]
    norm_num

end Papers.arxiv_2303_05908

end
