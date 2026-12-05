module

/- Source paper attribution (adapted work):
   Adapted from: David J. Santana and Luis Rincón, "Ruin probabilities as recurrence sequences
   in a discrete-time risk process", arXiv:2302.05568 (v1), https://arxiv.org/abs/2302.05568v1.
   Copyright (c) 2023 David J. Santana and Luis Rincón, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors is implied.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw
import TauCeti.Probability.GeneratingFunction

/-!
# The Discrete-Time Gerber–Dickson Risk Process and Recursive Equations

This module formalizes the discrete-time Gerber–Dickson risk process (Sections 1, 2, and 4 of
`arXiv:2302.05568v1`) on canonical Mathlib probability spaces `(Ω, P)` carrying an i.i.d. sequence
of `ℕ`-valued claim sizes `Y : ℕ → Ω → ℕ` with common law `μ : Measure ℕ`:

1. **Capital process, ruin time, and law-invariance**:
   `U(t) = u + t - ∑_{j < t} Y_j`, ruin time `τ = inf {t ≥ 1 | U(t) ≤ 0}`, ultimate ruin
   probability `ψ(u) = P(τ < ∞)`, monotonicity in `u`, and law-invariance reducing `ψ(u)` to the
   canonical product measure `Measure.infinitePi (fun _ : ℕ ↦ μ)`.
2. **Claim distribution API**: PMF `f(k) = μ.real {k}`, CDF `F(k) = μ.real (Iic k)`, tail
   `F̄(k) = μ.real (Ioi k)`, mean `μ_Y = ∫ k, (k : ℝ) ∂μ`, tail-sum expectation identity,
   `μ_Y < 1 → f(0) > 0`, and bounded-support utilities.
3. **First-step analysis and second recursive equation**:
   - First recursive equation: `ψ(u) = ∑_{k=0}^u ψ(u + 1 - k) f(k) + F̄(u)` for every `u ≥ 0`.
   - Vanishing at infinity `ψ(u) → 0` under `μ_Y < 1` via the Strong Law of Large Numbers.
   - Second recursive equation: `ψ(u) = ∑_{k=0}^{u-1} ψ(u - k) F̄(k) + ∑'_{k} F̄(u + k)` for all
     `u ≥ 0`, yielding `ψ(0) = μ_Y`, explicit formulas for `ψ(1)` and `ψ(2)`, and `0 < ψ(u) < 1`.

## Main declarations

* `Papers.arxiv_2302_05568.gerberDicksonCapital`, `Papers.arxiv_2302_05568.gerberDicksonRuinEvent`,
  `Papers.arxiv_2302_05568.gerberDicksonRuinTime`, `Papers.arxiv_2302_05568.gerberDicksonRuinProb`,
  `Papers.arxiv_2302_05568.canonRuinProb`,
  `Papers.arxiv_2302_05568.gerberDicksonRuinProb_eq_canonRuinProb`
* `Papers.arxiv_2302_05568.claimPmf`, `Papers.arxiv_2302_05568.claimCdf`,
  `Papers.arxiv_2302_05568.claimTail`, `Papers.arxiv_2302_05568.claimMean`,
  `Papers.arxiv_2302_05568.claimPmf_zero_pos_of_claimMean_lt_one`
* `Papers.arxiv_2302_05568.gerberDicksonRuinProb_firstStep`,
  `Papers.arxiv_2302_05568.tendsto_gerberDicksonRuinProb_atTop`,
  `Papers.arxiv_2302_05568.gerberDicksonRuinProb_secondRec`,
  `Papers.arxiv_2302_05568.gerberDicksonRuinProb_zero_eq_claimMean`,
  `Papers.arxiv_2302_05568.gerberDicksonRuinProb_one_eq`,
  `Papers.arxiv_2302_05568.gerberDicksonRuinProb_two_eq`,
  `Papers.arxiv_2302_05568.gerberDicksonRuinProb_pos`,
  `Papers.arxiv_2302_05568.gerberDicksonRuinProb_lt_one`

## Source correspondence

* `Articulo-6.tex` (`arXiv:2302.05568v1`):
  - Section 1 (`\label{Gerber-Dickson-model}`): `gerberDicksonCapital`,
    `gerberDicksonRuinTime`, `gerberDicksonRuinProb`, `claimPmf_zero_pos_of_claimMean_lt_one`.
  - Section 2 (`\label{Recursive-equation-1}`, `\label{Recursive-equation-2}`):
    `gerberDicksonRuinProb_firstStep`, `tendsto_gerberDicksonRuinProb_atTop`,
    `gerberDicksonRuinProb_secondRec`, `gerberDicksonRuinProb_zero_eq_claimMean`.
  - Section 3 (`0 < ψ(u) < 1` remark): `gerberDicksonRuinProb_pos`,
    `gerberDicksonRuinProb_lt_one`.
  - Section 4 (`\label{psi(1)-formula}`, `\label{psi(2)-formula}`):
    `gerberDicksonRuinProb_one_eq`, `gerberDicksonRuinProb_two_eq`.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2302_05568

/-! ### 1. Gerber–Dickson Risk Process, Ruin Time, and Law-Invariance -/

section RiskProcessDefs

variable {Ω : Type*}

/-- Capital (surplus) at discrete time `t` in the Gerber–Dickson risk process with initial reserve
`u : ℕ`, unit premium per period, and `ℕ`-valued claims `Y : ℕ → Ω → ℕ`:
`U(t) = u + t - ∑_{j < t} Y_j`. -/
def gerberDicksonCapital (u : ℕ) (Y : ℕ → Ω → ℕ) (t : ℕ) (ω : Ω) : ℤ :=
  (u : ℤ) + (t : ℤ) - ∑ j ∈ Finset.range t, (Y j ω : ℤ)

/-- Definitional unfolding of `gerberDicksonCapital`. -/
theorem gerberDicksonCapital_def (u : ℕ) (Y : ℕ → Ω → ℕ) (t : ℕ) (ω : Ω) :
    gerberDicksonCapital u Y t ω =
      (u : ℤ) + (t : ℤ) - ∑ j ∈ Finset.range t, (Y j ω : ℤ) :=
  rfl

/-- At time `t = 0`, the capital equals the initial reserve `u`. -/
@[simp, grind =]
theorem gerberDicksonCapital_zero (u : ℕ) (Y : ℕ → Ω → ℕ) (ω : Ω) :
    gerberDicksonCapital u Y 0 ω = (u : ℤ) := by
  simp [gerberDicksonCapital]

/-- At time `t = 1`, the capital equals `u + 1 - Y 0 ω`. -/
@[simp, grind =]
theorem gerberDicksonCapital_one (u : ℕ) (Y : ℕ → Ω → ℕ) (ω : Ω) :
    gerberDicksonCapital u Y 1 ω = (u : ℤ) + 1 - (Y 0 ω : ℤ) := by
  simp [gerberDicksonCapital]

/-- One-step capital increment identity. -/
theorem gerberDicksonCapital_succ (u : ℕ) (Y : ℕ → Ω → ℕ) (t : ℕ) (ω : Ω) :
    gerberDicksonCapital u Y (t + 1) ω =
      gerberDicksonCapital u Y t ω + 1 - (Y t ω : ℤ) := by
  simp only [gerberDicksonCapital, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
  ring

/-- Shift identity: from time `t + 1` onward, `U_u(t + 1)` equals the shifted surplus starting from
`u + 1 - Y_0` when `Y_0 ≤ u`. -/
theorem gerberDicksonCapital_succ_eq_shift {u : ℕ} {Y : ℕ → Ω → ℕ} {t : ℕ} {ω : Ω}
    (h0 : Y 0 ω ≤ u) :
    gerberDicksonCapital u Y (t + 1) ω =
      gerberDicksonCapital (u + 1 - Y 0 ω) (fun j ω' ↦ Y (j + 1) ω') t ω := by
  simp only [gerberDicksonCapital, Finset.sum_range_succ', Nat.cast_add, Nat.cast_one]
  have hsub : ((u + 1 - Y 0 ω : ℕ) : ℤ) = (u : ℤ) + 1 - (Y 0 ω : ℤ) := by omega
  rw [hsub]
  ring

/-- The ultimate ruin event `{ω | ∃ t ≥ 1, U_u(t, ω) ≤ 0}` for initial capital `u`. -/
def gerberDicksonRuinEvent (u : ℕ) (Y : ℕ → Ω → ℕ) : Set Ω :=
  {ω | ∃ t : ℕ, 1 ≤ t ∧ gerberDicksonCapital u Y t ω ≤ 0}

/-- Definitional unfolding of `gerberDicksonRuinEvent`. -/
theorem gerberDicksonRuinEvent_def (u : ℕ) (Y : ℕ → Ω → ℕ) :
    gerberDicksonRuinEvent u Y =
      {ω | ∃ t : ℕ, 1 ≤ t ∧ gerberDicksonCapital u Y t ω ≤ 0} :=
  rfl

/-- Membership characterization for `gerberDicksonRuinEvent`. -/
@[simp, grind =]
theorem mem_gerberDicksonRuinEvent_iff (u : ℕ) (Y : ℕ → Ω → ℕ) (ω : Ω) :
    ω ∈ gerberDicksonRuinEvent u Y ↔ ∃ t : ℕ, 1 ≤ t ∧ gerberDicksonCapital u Y t ω ≤ 0 :=
  Iff.rfl

/-- The time of ruin `τ = min {t ≥ 1 | U_u(t) ≤ 0}` in `WithTop ℕ` (`⊤` when ruin never occurs). -/
noncomputable def gerberDicksonRuinTime (u : ℕ) (Y : ℕ → Ω → ℕ) (ω : Ω) : WithTop ℕ :=
  sInf ((↑) '' {t : ℕ | 1 ≤ t ∧ gerberDicksonCapital u Y t ω ≤ 0})

/-- Definitional unfolding of `gerberDicksonRuinTime`. -/
theorem gerberDicksonRuinTime_def (u : ℕ) (Y : ℕ → Ω → ℕ) (ω : Ω) :
    gerberDicksonRuinTime u Y ω =
      sInf ((↑) '' {t : ℕ | 1 ≤ t ∧ gerberDicksonCapital u Y t ω ≤ 0}) :=
  rfl

/-- The ruin time is finite if and only if the trajectory belongs to the ultimate ruin event. -/
theorem gerberDicksonRuinTime_lt_top_iff (u : ℕ) (Y : ℕ → Ω → ℕ) (ω : Ω) :
    gerberDicksonRuinTime u Y ω < ⊤ ↔ ω ∈ gerberDicksonRuinEvent u Y := by
  rw [gerberDicksonRuinTime_def, mem_gerberDicksonRuinEvent_iff]
  constructor
  · intro hlt
    by_contra hne
    have hempty : {t : ℕ | 1 ≤ t ∧ gerberDicksonCapital u Y t ω ≤ 0} = ∅ := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun ht ↦ hne ⟨t, ht⟩
    rw [hempty, Set.image_empty, sInf_empty] at hlt
    exact lt_irrefl ⊤ hlt
  · rintro ⟨t, ht1, ht0⟩
    have hle : sInf ((↑) '' {s : ℕ | 1 ≤ s ∧ gerberDicksonCapital u Y s ω ≤ 0}) ≤ (t : WithTop ℕ) :=
      sInf_le ⟨t, ⟨ht1, ht0⟩, rfl⟩
    exact lt_of_le_of_lt hle (WithTop.coe_lt_top t)

/-- Monotonicity (antitonicity) of ruin events in the initial capital `u`. -/
theorem gerberDicksonRuinEvent_anti (Y : ℕ → Ω → ℕ) {u v : ℕ} (huv : u ≤ v) :
    gerberDicksonRuinEvent v Y ⊆ gerberDicksonRuinEvent u Y := by
  rintro ω ⟨t, ht1, htv⟩
  refine ⟨t, ht1, ?_⟩
  simp only [gerberDicksonCapital] at htv ⊢
  omega

/-- Measurability of the capital process `gerberDicksonCapital u Y t`. -/
theorem measurable_gerberDicksonCapital [MeasurableSpace Ω] (u : ℕ) {Y : ℕ → Ω → ℕ}
    (hY : ∀ j, Measurable (Y j)) (t : ℕ) :
    Measurable (gerberDicksonCapital u Y t) := by
  unfold gerberDicksonCapital
  refine Measurable.sub measurable_const ?_
  exact Finset.measurable_sum (Finset.range t) fun j _ ↦
    measurable_from_top.comp (hY j)

/-- Measurability of the ultimate ruin event `gerberDicksonRuinEvent u Y`. -/
theorem measurableSet_gerberDicksonRuinEvent [MeasurableSpace Ω] (u : ℕ) {Y : ℕ → Ω → ℕ}
    (hY : ∀ j, Measurable (Y j)) :
    MeasurableSet (gerberDicksonRuinEvent u Y) := by
  have heq : gerberDicksonRuinEvent u Y =
      ⋃ t : ℕ, ⋃ (_ : 1 ≤ t), {ω | gerberDicksonCapital u Y t ω ≤ 0} := by
    ext ω; simp [gerberDicksonRuinEvent]
  rw [heq]
  exact MeasurableSet.iUnion fun t ↦ MeasurableSet.iUnion fun _ ↦
    measurableSet_le (measurable_gerberDicksonCapital u hY t) measurable_const

/-- Ultimate ruin probability `ψ(u) = P(τ < ∞)` for initial capital `u`. -/
noncomputable def gerberDicksonRuinProb [MeasurableSpace Ω] (P : Measure Ω) (u : ℕ)
    (Y : ℕ → Ω → ℕ) : ℝ :=
  P.real (gerberDicksonRuinEvent u Y)

/-- Definitional unfolding of `gerberDicksonRuinProb`. -/
theorem gerberDicksonRuinProb_def [MeasurableSpace Ω] (P : Measure Ω) (u : ℕ) (Y : ℕ → Ω → ℕ) :
    gerberDicksonRuinProb P u Y = P.real (gerberDicksonRuinEvent u Y) :=
  rfl

/-- Canonical ultimate ruin probability computed on the i.i.d. coordinate product space
`(ℕ → ℕ, Measure.infinitePi (fun _ ↦ μ))`. -/
noncomputable def canonRuinProb (μ : Measure ℕ) (u : ℕ) : ℝ :=
  gerberDicksonRuinProb (Measure.infinitePi (fun _ : ℕ ↦ μ)) u (fun j ω ↦ ω j)

/-- Definitional unfolding of `canonRuinProb`. -/
theorem canonRuinProb_def (μ : Measure ℕ) (u : ℕ) :
    canonRuinProb μ u =
      (Measure.infinitePi (fun _ : ℕ ↦ μ)).real
        (gerberDicksonRuinEvent u (fun j ω ↦ ω j)) :=
  rfl

/-- Nonnegativity of ultimate ruin probabilities. -/
theorem gerberDicksonRuinProb_nonneg [MeasurableSpace Ω] (P : Measure Ω) (u : ℕ)
    (Y : ℕ → Ω → ℕ) :
    0 ≤ gerberDicksonRuinProb P u Y :=
  measureReal_nonneg

/-- Ultimate ruin probabilities are at most `1`. -/
theorem gerberDicksonRuinProb_le_one [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (u : ℕ) (Y : ℕ → Ω → ℕ) :
    gerberDicksonRuinProb P u Y ≤ 1 :=
  measureReal_le_one

/-- Nonnegativity of canonical ultimate ruin probabilities. -/
theorem canonRuinProb_nonneg (μ : Measure ℕ) (u : ℕ) : 0 ≤ canonRuinProb μ u :=
  measureReal_nonneg

/-- Canonical ultimate ruin probabilities are at most `1`. -/
theorem canonRuinProb_le_one (μ : Measure ℕ) [IsProbabilityMeasure μ] (u : ℕ) :
    canonRuinProb μ u ≤ 1 :=
  measureReal_le_one

/-- Ultimate ruin probabilities are antitone in the initial reserve `u`. -/
theorem gerberDicksonRuinProb_anti [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (Y : ℕ → Ω → ℕ) :
    Antitone (fun u ↦ gerberDicksonRuinProb P u Y) :=
  fun _ _ huv ↦ measureReal_mono (gerberDicksonRuinEvent_anti Y huv)

/-- Law-invariance: for any i.i.d. claim sequence `Y` with common law `μ`, the ultimate ruin
probability equals `canonRuinProb μ u`. -/
theorem gerberDicksonRuinProb_eq_canonRuinProb [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℕ} {μ : Measure ℕ}
    (hY_meas : ∀ j, Measurable (Y j)) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ j, HasLaw (Y j) μ P) (u : ℕ) :
    gerberDicksonRuinProb P u Y = canonRuinProb μ u := by
  have hpi : P.map (fun ω j ↦ Y j ω) = Measure.infinitePi (fun _ : ℕ ↦ μ) := by
    rw [hY_indep.map_fun_eq_infinitePi_map hY_meas]
    congr 1
    funext j
    exact (hY_law j).map_eq
  have hmeas_seq : Measurable (fun ω j ↦ Y j ω) := measurable_pi_iff.mpr hY_meas
  have hmeas_evt : MeasurableSet (gerberDicksonRuinEvent u (fun j (ω : ℕ → ℕ) ↦ ω j)) :=
    measurableSet_gerberDicksonRuinEvent u (fun j ↦ measurable_pi_apply j)
  have hpre : (fun ω j ↦ Y j ω) ⁻¹' gerberDicksonRuinEvent u (fun j (ω : ℕ → ℕ) ↦ ω j) =
      gerberDicksonRuinEvent u Y := by
    ext ω; simp [gerberDicksonRuinEvent, gerberDicksonCapital]
  rw [canonRuinProb_def, ← hpi, map_measureReal_apply hmeas_seq hmeas_evt, hpre,
    gerberDicksonRuinProb_def]

end RiskProcessDefs

/-! ### 2. Claim Distribution PMF, CDF, Tail, Mean, and Net-Profit Condition -/

section ClaimDistAPI

variable (μ : Measure ℕ)

/-- Probability mass function `f(k) = P(Y = k)` of a discrete claim law `μ` on `ℕ`. -/
noncomputable def claimPmf (k : ℕ) : ℝ :=
  μ.real {k}

/-- Definitional unfolding of `claimPmf`. -/
theorem claimPmf_def (k : ℕ) : claimPmf μ k = μ.real {k} :=
  rfl

/-- Cumulative distribution function `F(k) = P(Y ≤ k)` of a discrete claim law `μ` on `ℕ`. -/
noncomputable def claimCdf (k : ℕ) : ℝ :=
  μ.real (Set.Iic k)

/-- Definitional unfolding of `claimCdf`. -/
theorem claimCdf_def (k : ℕ) : claimCdf μ k = μ.real (Set.Iic k) :=
  rfl

/-- Tail (survival) function `F̄(k) = P(Y > k)` of a discrete claim law `μ` on `ℕ`. -/
noncomputable def claimTail (k : ℕ) : ℝ :=
  μ.real (Set.Ioi k)

/-- Definitional unfolding of `claimTail`. -/
theorem claimTail_def (k : ℕ) : claimTail μ k = μ.real (Set.Ioi k) :=
  rfl

/-- Mean claim size `μ_Y = E[Y] = ∫ k, (k : ℝ) ∂μ`. -/
noncomputable def claimMean : ℝ :=
  ∫ k : ℕ, (k : ℝ) ∂μ

/-- Definitional unfolding of `claimMean`. -/
theorem claimMean_def : claimMean μ = ∫ k : ℕ, (k : ℝ) ∂μ :=
  rfl

@[simp]
theorem claimPmf_nonneg (k : ℕ) : 0 ≤ claimPmf μ k :=
  measureReal_nonneg

@[simp]
theorem claimCdf_nonneg (k : ℕ) : 0 ≤ claimCdf μ k :=
  measureReal_nonneg

@[simp]
theorem claimTail_nonneg (k : ℕ) : 0 ≤ claimTail μ k :=
  measureReal_nonneg

variable {μ}

theorem claimTail_eq_one_sub_claimCdf [IsProbabilityMeasure μ] (k : ℕ) :
    claimTail μ k = 1 - claimCdf μ k := by
  rw [claimTail_def, claimCdf_def, show Set.Ioi k = (Set.Iic k)ᶜ by ext x; simp,
    probReal_compl_eq_one_sub measurableSet_Iic]

theorem claimCdf_eq_sum_claimPmf [IsFiniteMeasure μ] (k : ℕ) :
    claimCdf μ k = ∑ j ∈ Finset.range (k + 1), claimPmf μ j := by
  have hset : Set.Iic k = ⋃ j ∈ Finset.range (k + 1), ({j} : Set ℕ) := by
    ext x; simp
  rw [claimCdf_def, hset, measureReal_biUnion_finset]
  · rfl
  · intro i _ j _ hij; exact Set.disjoint_singleton.mpr hij
  · intro i _; exact measurableSet_singleton i

theorem claimTail_zero [IsProbabilityMeasure μ] :
    claimTail μ 0 = 1 - claimPmf μ 0 := by
  rw [claimTail_eq_one_sub_claimCdf, claimCdf_eq_sum_claimPmf, Finset.range_one,
    Finset.sum_singleton]

theorem claimTail_sub_claimTail_succ [IsProbabilityMeasure μ] (k : ℕ) :
    claimTail μ k - claimTail μ (k + 1) = claimPmf μ (k + 1) := by
  rw [claimTail_eq_one_sub_claimCdf, claimTail_eq_one_sub_claimCdf,
    claimCdf_eq_sum_claimPmf, claimCdf_eq_sum_claimPmf, Finset.sum_range_succ _ (k + 1)]
  ring

theorem claimTail_anti [IsFiniteMeasure μ] : Antitone (claimTail μ) :=
  fun _ _ h ↦ measureReal_mono (Set.Ioi_subset_Ioi h)

theorem claimTail_le_one [IsProbabilityMeasure μ] (k : ℕ) : claimTail μ k ≤ 1 :=
  measureReal_le_one

theorem hasSum_claimPmf [IsProbabilityMeasure μ] : HasSum (claimPmf μ) 1 := by
  change HasSum (fun n : ℕ ↦ μ.real {n}) 1
  simpa only [TauCeti.Probability.pgf_one, probReal_univ, one_pow, mul_one] using
    TauCeti.Probability.hasSum_pgf μ (t := 1) (by norm_num)

theorem tsum_claimPmf_eq_one [IsProbabilityMeasure μ] : ∑' k : ℕ, claimPmf μ k = 1 :=
  hasSum_claimPmf.tsum_eq

theorem hasSum_claimPmf_mul_nat
    (hint : Integrable (fun k : ℕ ↦ (k : ℝ)) μ) :
    HasSum (fun k : ℕ ↦ (k : ℝ) * claimPmf μ k) (claimMean μ) := by
  have hint_sum : Integrable (fun k : ℕ ↦ (k : ℝ)) (Measure.sum fun k : ℕ ↦ μ {k} • .dirac k) :=
    by rwa [Measure.sum_smul_dirac]
  have h := hasSum_integral_measure hint_sum
  rw [Measure.sum_smul_dirac, ← claimMean_def] at h
  refine h.congr_fun fun k ↦ ?_
  rw [integral_smul_measure, integral_dirac, smul_eq_mul, ← measureReal_def, claimPmf_def,
    mul_comm]

theorem claimMean_eq_tsum_claimPmf
    (hint : Integrable (fun k : ℕ ↦ (k : ℝ)) μ) :
    claimMean μ = ∑' k : ℕ, (k : ℝ) * claimPmf μ k :=
  (hasSum_claimPmf_mul_nat hint).tsum_eq.symm

theorem claimTail_eq_tsum_claimPmf [IsProbabilityMeasure μ] (k : ℕ) :
    claimTail μ k = ∑' j : ℕ, claimPmf μ (k + 1 + j) := by
  have hset : Set.Ioi k = ⋃ j : ℕ, ({k + 1 + j} : Set ℕ) := by
    ext x
    simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_singleton_iff]
    constructor
    · intro hx; exact ⟨x - (k + 1), by omega⟩
    · rintro ⟨j, rfl⟩; omega
  have hmeas : μ (Set.Ioi k) = ∑' j : ℕ, μ {k + 1 + j} := by
    rw [hset]
    exact measure_iUnion (fun i j hij ↦ Set.disjoint_singleton.mpr (by omega))
      (fun j ↦ measurableSet_singleton _)
  have hsum : Summable (fun j : ℕ ↦ claimPmf μ (k + 1 + j)) :=
    hasSum_claimPmf.summable.comp_injective (fun a b h ↦ by omega)
  have htsum_enn : (∑' j : ℕ, μ {k + 1 + j}) =
      ENNReal.ofReal (∑' j : ℕ, claimPmf μ (k + 1 + j)) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun j ↦ claimPmf_nonneg μ _) hsum]
    refine tsum_congr fun j ↦ ?_
    rw [claimPmf_def, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [claimTail_def, measureReal_def, hmeas, htsum_enn,
    ENNReal.toReal_ofReal (tsum_nonneg fun j ↦ claimPmf_nonneg μ _)]

theorem hasSum_claimTail_eq_claimMean [IsProbabilityMeasure μ]
    (hint : Integrable (fun k : ℕ ↦ (k : ℝ)) μ) :
    HasSum (claimTail μ) (claimMean μ) := by
  have hpmf := hasSum_claimPmf_mul_nat hint
  have hpartial : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, claimTail μ k =
        (∑ k ∈ Finset.range (N + 1), (k : ℝ) * claimPmf μ k) + (N : ℝ) * claimTail μ N := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih,
        Finset.sum_range_succ (fun k ↦ (k : ℝ) * claimPmf μ k) (N + 1),
        ← claimTail_sub_claimTail_succ N]
      push_cast
      ring
  have htend_tail : Tendsto (fun N : ℕ ↦ (N : ℝ) * claimTail μ N) atTop (nhds 0) := by
    have hle_sum : ∀ N : ℕ, (N : ℝ) * claimTail μ N ≤
        ∑' j : ℕ, ((N + 1 + j : ℕ) : ℝ) * claimPmf μ (N + 1 + j) := fun N ↦ by
      rw [claimTail_eq_tsum_claimPmf, ← tsum_mul_left]
      have hs1 : Summable (fun j : ℕ ↦ (N : ℝ) * claimPmf μ (N + 1 + j)) :=
        (hasSum_claimPmf.summable.comp_injective (fun a b h ↦ by omega)).mul_left _
      have hs2 : Summable (fun j : ℕ ↦ ((N + 1 + j : ℕ) : ℝ) * claimPmf μ (N + 1 + j)) :=
        hpmf.summable.comp_injective (fun a b h ↦ by omega)
      refine hs1.tsum_le_tsum (fun j ↦ ?_) hs2
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : N ≤ N + 1 + j))
        (claimPmf_nonneg μ _)
    refine squeeze_zero
      (g := fun N : ℕ ↦ ∑' j : ℕ, ((N + 1 + j : ℕ) : ℝ) * claimPmf μ (N + 1 + j))
      (fun N ↦ mul_nonneg (Nat.cast_nonneg N) (claimTail_nonneg μ N)) hle_sum ?_
    · have hrem := (_root_.tendsto_sum_nat_add (fun k : ℕ ↦ (k : ℝ) * claimPmf μ k)).comp
        (tendsto_add_atTop_nat 1)
      simpa only [Function.comp_def, add_comm] using hrem
  rw [hasSum_iff_tendsto_nat_of_nonneg (claimTail_nonneg μ)]
  simp_rw [hpartial]
  have h1 := ((hasSum_iff_tendsto_nat_of_nonneg
    (fun k ↦ mul_nonneg (Nat.cast_nonneg k) (claimPmf_nonneg μ k)) (claimMean μ)).mp hpmf).comp
    (tendsto_add_atTop_nat 1)
  simpa using h1.add htend_tail

theorem summable_claimTail [IsProbabilityMeasure μ]
    (hint : Integrable (fun k : ℕ ↦ (k : ℝ)) μ) :
    Summable (claimTail μ) :=
  (hasSum_claimTail_eq_claimMean hint).summable

theorem claimMean_eq_tsum_claimTail [IsProbabilityMeasure μ]
    (hint : Integrable (fun k : ℕ ↦ (k : ℝ)) μ) :
    claimMean μ = ∑' k : ℕ, claimTail μ k :=
  (hasSum_claimTail_eq_claimMean hint).tsum_eq.symm

/-- Net profit condition `μ_Y < 1` implies `f(0) > 0` (Section 1). -/
theorem claimPmf_zero_pos_of_claimMean_lt_one [IsProbabilityMeasure μ]
    (hint : Integrable (fun k : ℕ ↦ (k : ℝ)) μ) (hmean : claimMean μ < 1) :
    0 < claimPmf μ 0 := by
  have h0 : claimTail μ 0 ≤ claimMean μ := by
    rw [claimMean_eq_tsum_claimTail hint]
    exact (summable_claimTail hint).le_tsum 0 (fun k _ ↦ claimTail_nonneg μ k)
  rw [claimTail_zero] at h0
  linarith

section BoundedSupport

variable {m : ℕ}

theorem claimPmf_eq_zero_of_gt [IsFiniteMeasure μ] (hsupp : μ (Set.Ioi m) = 0)
    {k : ℕ} (hk : m < k) :
    claimPmf μ k = 0 := by
  rw [claimPmf_def, measureReal_eq_zero_iff]
  exact measure_mono_null (Set.singleton_subset_iff.mpr hk) hsupp

theorem claimTail_eq_zero_of_ge [IsFiniteMeasure μ] (hsupp : μ (Set.Ioi m) = 0)
    {k : ℕ} (hk : m ≤ k) :
    claimTail μ k = 0 := by
  rw [claimTail_def, measureReal_eq_zero_iff]
  exact measure_mono_null (Set.Ioi_subset_Ioi hk) hsupp

theorem integrable_natCast_of_support_le [IsFiniteMeasure μ] (hsupp : μ (Set.Ioi m) = 0) :
    Integrable (fun k : ℕ ↦ (k : ℝ)) μ := by
  refine Integrable.mono' (integrable_const (m : ℝ))
    (measurable_from_top.aestronglyMeasurable) ?_
  filter_upwards [ae_iff.mpr (show μ {k : ℕ | ¬ k ≤ m} = 0 by
    simpa [Set.Ioi, not_le] using hsupp)] with k hk
  simp only [Real.norm_eq_abs, Nat.abs_cast]
  exact_mod_cast hk

theorem sum_claimPmf_range_succ_eq_one [IsProbabilityMeasure μ] (hsupp : μ (Set.Ioi m) = 0) :
    ∑ k ∈ Finset.range (m + 1), claimPmf μ k = 1 := by
  have h1 := claimTail_eq_zero_of_ge hsupp (le_refl m)
  rw [claimTail_eq_one_sub_claimCdf, claimCdf_eq_sum_claimPmf] at h1
  linarith

theorem claimMean_eq_sum_claimPmf [IsProbabilityMeasure μ] (hsupp : μ (Set.Ioi m) = 0) :
    claimMean μ = ∑ k ∈ Finset.range (m + 1), (k : ℝ) * claimPmf μ k := by
  rw [claimMean_eq_tsum_claimPmf (integrable_natCast_of_support_le hsupp),
    tsum_eq_sum (s := Finset.range (m + 1))]
  intro k hk
  rw [Finset.mem_range, not_lt] at hk
  rw [claimPmf_eq_zero_of_gt hsupp (Nat.lt_of_succ_le hk), mul_zero]

theorem claimMean_eq_sum_claimTail [IsProbabilityMeasure μ] (hsupp : μ (Set.Ioi m) = 0) :
    claimMean μ = ∑ k ∈ Finset.range m, claimTail μ k := by
  rw [claimMean_eq_tsum_claimTail (integrable_natCast_of_support_le hsupp),
    tsum_eq_sum (s := Finset.range m)]
  intro k hk
  rw [Finset.mem_range, not_lt] at hk
  exact claimTail_eq_zero_of_ge hsupp hk

theorem claimTail_pos_of_lt_of_claimPmf_pos [IsFiniteMeasure μ]
    (hfm : 0 < claimPmf μ m) {k : ℕ} (hk : k < m) :
    0 < claimTail μ k := by
  have hle : claimPmf μ m ≤ claimTail μ k :=
    measureReal_mono (Set.singleton_subset_iff.mpr hk)
  linarith

end BoundedSupport

end ClaimDistAPI

/-! ### 3. First-Step Analysis, Vanishing at Infinity, and Second Recursive Equation -/

section FirstStepAndSecondRec

private lemma infinitePi_map_head_tail (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    (Measure.infinitePi (fun _ : ℕ ↦ μ)).map (fun ω : ℕ → ℕ ↦ (ω 0, fun j ↦ ω (j + 1))) =
      μ.prod (Measure.infinitePi (fun _ : ℕ ↦ μ)) := by
  have hmeas : Measurable (fun ω : ℕ → ℕ ↦ (ω 0, fun j ↦ ω (j + 1))) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (j + 1))
  symm
  refine Measure.prod_eq fun s t hs ht ↦ ?_
  rw [Measure.map_apply hmeas (hs.prod ht)]
  let ν₁ : Measure (ℕ → ℕ) :=
    (Measure.infinitePi (fun _ : ℕ ↦ μ)).restrict {ω | ω 0 ∈ s} |>.map (fun ω j ↦ ω (j + 1))
  let ν₂ : Measure (ℕ → ℕ) := (μ s) • Measure.infinitePi (fun _ : ℕ ↦ μ)
  have hshift_meas : Measurable (fun (ω : ℕ → ℕ) j ↦ ω (j + 1)) :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (j + 1)
  have hν₁ : ν₁ t = Measure.infinitePi (fun _ : ℕ ↦ μ)
      ((fun ω : ℕ → ℕ ↦ (ω 0, fun j ↦ ω (j + 1))) ⁻¹' (s ×ˢ t)) := by
    rw [Measure.map_apply hshift_meas ht, Measure.restrict_apply (hshift_meas ht)]
    congr 1; ext ω; simp [Set.inter_comm]
  have hν₂ : ν₂ t = μ s * Measure.infinitePi (fun _ : ℕ ↦ μ) t := by
    simp [ν₂]
  rw [← hν₁, ← hν₂]
  congr 1
  by_cases hμs : μ s = 0
  · have hzero : (Measure.infinitePi (fun _ : ℕ ↦ μ)) {ω | ω 0 ∈ s} = 0 := by
      have h0 := Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ μ) 0
      rw [← h0, Measure.map_apply (measurable_pi_apply 0) hs] at hμs
      exact hμs
    have hr : (Measure.infinitePi (fun _ : ℕ ↦ μ)).restrict {ω | ω 0 ∈ s} = 0 :=
      Measure.restrict_eq_zero.mpr hzero
    simp [ν₁, ν₂, hr, hμs]
  · have hμs_top : μ s ≠ ⊤ := measure_ne_top μ s
    have hprob : IsProbabilityMeasure ((μ s)⁻¹ • ν₁) := by
      constructor
      rw [smul_apply, smul_eq_mul, Measure.map_apply hshift_meas MeasurableSet.univ,
        Set.preimage_univ, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
      have heval : Measure.infinitePi (fun _ : ℕ ↦ μ) {ω | ω 0 ∈ s} = μ s := by
        have h0 := Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ μ) 0
        exact (Measure.map_apply (measurable_pi_apply 0) hs).symm.trans (congrArg (· s) h0)
      rw [heval, ENNReal.inv_mul_cancel hμs hμs_top]
    have heq : (μ s)⁻¹ • ν₁ = Measure.infinitePi (fun _ : ℕ ↦ μ) := by
      refine Measure.eq_infinitePi _ fun I r hr ↦ ?_
      rw [smul_apply, smul_eq_mul, Measure.map_apply hshift_meas
        (MeasurableSet.pi I.countable_toSet fun j _ ↦ hr j),
        Measure.restrict_apply (hshift_meas (MeasurableSet.pi I.countable_toSet fun j _ ↦ hr j))]
      let I' : Finset ℕ := insert 0 (I.image Nat.succ)
      let r' : ℕ → Set ℕ := fun n ↦ match n with | 0 => s | j + 1 => r j
      have hset : (fun (ω : ℕ → ℕ) j ↦ ω (j + 1)) ⁻¹' ((I : Set ℕ).pi r) ∩ {ω | ω 0 ∈ s} =
          (I' : Set ℕ).pi r' := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_pi, Finset.mem_coe,
          Set.mem_ofPred_eq, I', Finset.mem_insert, Finset.mem_image]
        constructor
        · rintro ⟨h1, h0⟩ n (rfl | ⟨j, hj, rfl⟩)
          · exact h0
          · exact h1 j hj
        · intro h
          exact ⟨fun j hj ↦ h (j + 1) (Or.inr ⟨j, hj, rfl⟩), h 0 (Or.inl rfl)⟩
      rw [hset, Measure.infinitePi_pi (μ := fun _ : ℕ ↦ μ)
        (fun n _ ↦ by cases n with | zero => exact hs | succ j => exact hr j)]
      have h0not : (0 : ℕ) ∉ I.image Nat.succ := by simp
      rw [Finset.prod_insert h0not, Finset.prod_image (fun a _ b _ h ↦ Nat.succ.inj h)]
      simp only [r']
      rw [← mul_assoc, ENNReal.inv_mul_cancel hμs hμs_top, one_mul]
    calc ν₁ = (μ s) • ((μ s)⁻¹ • ν₁) := by
            rw [smul_smul, ENNReal.mul_inv_cancel hμs hμs_top, one_smul]
      _ = ν₂ := by rw [heq]

/-- First-step analysis (Eq. `\label{Recursive-equation-1}`) for `canonRuinProb`:
`ψ(u) = ∑_{k=0}^u ψ(u + 1 - k) f(k) + F̄(u)` for every probability measure `μ` on `ℕ` and
`u ≥ 0`. -/
theorem canonRuinProb_firstStep (μ : Measure ℕ) [IsProbabilityMeasure μ] (u : ℕ) :
    canonRuinProb μ u =
      (∑ k ∈ Finset.range (u + 1), canonRuinProb μ (u + 1 - k) * claimPmf μ k) +
        claimTail μ u := by
  let R := fun v : ℕ ↦ gerberDicksonRuinEvent v (fun j (ω : ℕ → ℕ) ↦ ω j)
  let φ : (ℕ → ℕ) → ℕ × (ℕ → ℕ) := fun ω ↦ (ω 0, fun j ↦ ω (j + 1))
  have hφ : Measurable φ :=
    (measurable_pi_apply 0).prodMk (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (j + 1))
  have hR_meas : ∀ v, MeasurableSet (R v) := fun v ↦
    measurableSet_gerberDicksonRuinEvent v (fun j ↦ measurable_pi_apply j)
  have hdecomp : R u =
      (⋃ k ∈ Finset.range (u + 1), φ ⁻¹' (({k} : Set ℕ) ×ˢ R (u + 1 - k))) ∪
        φ ⁻¹' (Set.Ioi u ×ˢ Set.univ) := by
    ext ω
    simp only [R, φ, Set.mem_union, Set.mem_iUnion, Set.mem_preimage, Set.mem_prod,
      Set.mem_singleton_iff, Set.mem_Ioi, Set.mem_univ, and_true, Finset.mem_range,
      Nat.lt_succ_iff, mem_gerberDicksonRuinEvent_iff]
    constructor
    · rintro ⟨t, ht1, ht0⟩
      by_cases h0 : u < ω 0
      · exact Or.inr h0
      · left
        have hle : ω 0 ≤ u := Nat.le_of_not_lt h0
        refine ⟨ω 0, hle, rfl, ?_⟩
        cases t with
        | zero => omega
        | succ s =>
          cases s with
          | zero =>
            simp only [Nat.zero_add, gerberDicksonCapital_one] at ht0
            omega
          | succ s' =>
            refine ⟨s' + 1, by omega, ?_⟩
            have hcap : gerberDicksonCapital u (fun j ω ↦ ω j) (s' + 2) ω =
                gerberDicksonCapital (u + 1 - ω 0) (fun j ω ↦ ω j) (s' + 1)
                  (fun j ↦ ω (j + 1)) := by
              rw [gerberDicksonCapital_succ_eq_shift hle]
              rfl
            rwa [← hcap]
    · rintro (⟨k, hk, rfl, s, hs1, hs0⟩ | h0)
      · refine ⟨s + 1, by omega, ?_⟩
        have hcap : gerberDicksonCapital u (fun j ω ↦ ω j) (s + 1) ω =
            gerberDicksonCapital (u + 1 - ω 0) (fun j ω ↦ ω j) s
              (fun j ↦ ω (j + 1)) := by
          rw [gerberDicksonCapital_succ_eq_shift hk]
          rfl
        rwa [hcap]
      · refine ⟨1, le_refl 1, ?_⟩
        simp only [gerberDicksonCapital_one]
        omega
  have hdisj_union : Disjoint
      (⋃ k ∈ Finset.range (u + 1), φ ⁻¹' (({k} : Set ℕ) ×ˢ R (u + 1 - k)))
      (φ ⁻¹' (Set.Ioi u ×ˢ Set.univ)) := by
    rw [Set.disjoint_left]
    intro ω h1 h2
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff,
      Set.mem_Ioi, Finset.mem_range, Nat.lt_succ_iff, φ] at h1 h2
    rcases h1 with ⟨k, hk, hωk, _⟩
    omega
  have hdisj_k : PairwiseDisjoint (Finset.range (u + 1) : Set ℕ)
      (fun k ↦ φ ⁻¹' (({k} : Set ℕ) ×ˢ R (u + 1 - k))) := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro ω hi hj
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff, φ] at hi hj
    exact hij (hi.1.symm.trans hj.1)
  have hm_k : ∀ k ∈ Finset.range (u + 1),
      MeasurableSet (φ ⁻¹' (({k} : Set ℕ) ×ˢ R (u + 1 - k))) := fun k _ ↦
    hφ ((measurableSet_singleton k).prod (hR_meas _))
  have hm_tail : MeasurableSet (φ ⁻¹' (Set.Ioi u ×ˢ Set.univ)) :=
    hφ (measurableSet_Ioi.prod MeasurableSet.univ)
  rw [canonRuinProb_def]
  change (Measure.infinitePi (fun _ : ℕ ↦ μ)).real (R u) = _
  rw [hdecomp, measureReal_union hdisj_union hm_tail (measure_ne_top _ _) (measure_ne_top _ _),
    measureReal_biUnion_finset hdisj_k hm_k (fun _ _ ↦ measure_ne_top _ _)]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmap := infinitePi_map_head_tail μ
    have hmprod : MeasurableSet (({k} : Set ℕ) ×ˢ R (u + 1 - k)) :=
      (measurableSet_singleton k).prod (hR_meas _)
    have h1 : (Measure.infinitePi (fun _ : ℕ ↦ μ)).real
          (φ ⁻¹' (({k} : Set ℕ) ×ˢ R (u + 1 - k))) =
        (μ.prod (Measure.infinitePi (fun _ : ℕ ↦ μ))).real
          (({k} : Set ℕ) ×ˢ R (u + 1 - k)) := by
      rw [← hmap, map_measureReal_apply hφ hmprod]
    rw [h1, measureReal_prod_prod, mul_comm]
    rfl
  · have hmap := infinitePi_map_head_tail μ
    have hmprod : MeasurableSet ((Set.Ioi u : Set ℕ) ×ˢ (Set.univ : Set (ℕ → ℕ))) :=
      measurableSet_Ioi.prod MeasurableSet.univ
    have h1 : (Measure.infinitePi (fun _ : ℕ ↦ μ)).real (φ ⁻¹' (Set.Ioi u ×ˢ Set.univ)) =
        (μ.prod (Measure.infinitePi (fun _ : ℕ ↦ μ))).real (Set.Ioi u ×ˢ Set.univ) := by
      rw [← hmap, map_measureReal_apply hφ hmprod]
    rw [h1, measureReal_prod_prod, probReal_univ, mul_one, claimTail_def]

/-- First-step analysis (Eq. `\label{Recursive-equation-1}`) for an arbitrary i.i.d.
Gerber–Dickson risk process. -/
theorem gerberDicksonRuinProb_firstStep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℕ} {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hY_meas : ∀ j, Measurable (Y j)) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ j, HasLaw (Y j) μ P) (u : ℕ) :
    gerberDicksonRuinProb P u Y =
      (∑ k ∈ Finset.range (u + 1), gerberDicksonRuinProb P (u + 1 - k) Y * claimPmf μ k) +
        claimTail μ u := by
  simp_rw [gerberDicksonRuinProb_eq_canonRuinProb hY_meas hY_indep hY_law]
  exact canonRuinProb_firstStep μ u

/-- Under the net profit condition `μ_Y < 1`, the canonical ultimate ruin probability converges to
`0` as initial capital `u → ∞`. -/
theorem tendsto_canonRuinProb_atTop {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun k : ℕ ↦ (k : ℝ)) μ) (hmean : claimMean μ < 1) :
    Tendsto (canonRuinProb μ) atTop (nhds 0) := by
  let P := Measure.infinitePi (fun _ : ℕ ↦ μ)
  let Y : ℕ → (ℕ → ℕ) → ℝ := fun j ω ↦ (ω j : ℝ)
  have hY_meas : ∀ j, Measurable (fun ω : ℕ → ℕ ↦ ω j) := fun j ↦ measurable_pi_apply j
  have hY_indep : iIndepFun (fun j (ω : ℕ → ℕ) ↦ ω j) P :=
    (iIndepFun_iff_map_fun_eq_infinitePi_map hY_meas).mpr (by
      simp [P, Measure.infinitePi_map_eval])
  have hY_real_indep : Pairwise (fun i j ↦ IndepFun (Y i) (Y j) P) := fun i j hij ↦
    (hY_indep.indepFun hij).comp measurable_from_top measurable_from_top
  have hY_ident : ∀ j, IdentDistrib (Y j) (Y 0) P P := fun j ↦ by
    have hev : ∀ k, P.map (fun ω : ℕ → ℕ ↦ ω k) = μ := fun k ↦
      Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ μ) k
    have hmap : ∀ k, P.map (Y k) = μ.map (fun n : ℕ ↦ (n : ℝ)) := fun k ↦ by
      change P.map ((fun n : ℕ ↦ (n : ℝ)) ∘ fun ω : ℕ → ℕ ↦ ω k) = _
      rw [← Measure.map_map measurable_from_top (hY_meas k), hev k]
    exact ⟨(measurable_from_top.comp (hY_meas j)).aemeasurable,
      (measurable_from_top.comp (hY_meas 0)).aemeasurable, (hmap j).trans (hmap 0).symm⟩
  have hmp : MeasurePreserving (fun ω : ℕ → ℕ ↦ ω 0) P μ :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) 0
  have hY0_int : Integrable (Y 0) P :=
    hmp.integrable_comp_of_integrable hint
  have hY0_mean : ∫ ω, Y 0 ω ∂P = claimMean μ := by
    rw [claimMean_def, ← hmp.map_eq,
      integral_map (hY_meas 0).aemeasurable measurable_from_top.aestronglyMeasurable]
  have hslln := ProbabilityTheory.strong_law_ae_real Y hY0_int hY_real_indep hY_ident
  rw [hY0_mean] at hslln
  let R := fun u : ℕ ↦ gerberDicksonRuinEvent u (fun j (ω : ℕ → ℕ) ↦ ω j)
  have hInter_zero : P (⋂ u : ℕ, R u) = 0 := by
    refine measure_mono_null (t := {ω | ¬ Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, Y i ω) / n)
      atTop (nhds (claimMean μ))}) ?_ hslln
    intro ω hω hlim
    have hev : ∀ᶠ n : ℕ in atTop,
        (∑ i ∈ Finset.range n, Y i ω) / (n : ℝ) < (claimMean μ + 1) / 2 :=
      (tendsto_order.mp hlim).2 _ (by linarith)
    rw [Filter.eventually_atTop] at hev
    rcases hev with ⟨N, hN⟩
    let u₀ : ℕ := (∑ j ∈ Finset.range N, ω j) + 1
    rcases Set.mem_iInter.mp hω u₀ with ⟨t, ht1, ht0⟩
    simp only [gerberDicksonCapital] at ht0
    by_cases htN : t < N
    · have hsum_le : ∑ j ∈ Finset.range t, (ω j : ℤ) ≤ ∑ j ∈ Finset.range N, (ω j : ℤ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono htN.le) ?_
        intro j _ _; exact Nat.cast_nonneg _
      have hu₀ : (u₀ : ℤ) = (∑ j ∈ Finset.range N, (ω j : ℤ)) + 1 := by
        simp [u₀]
      omega
    · have htge : N ≤ t := Nat.le_of_not_lt htN
      have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
      have hdiv := hN t htge
      rw [div_lt_iff₀ ht_pos] at hdiv
      have hcast : (∑ i ∈ Finset.range t, Y i ω) =
          ((∑ i ∈ Finset.range t, (ω i : ℤ) : ℤ) : ℝ) := by
        simp [Y]
      have ht0R : (u₀ : ℝ) + (t : ℝ) ≤ ((∑ i ∈ Finset.range t, (ω i : ℤ) : ℤ) : ℝ) := by
        exact_mod_cast (by omega : (u₀ : ℤ) + (t : ℤ) ≤ ∑ i ∈ Finset.range t, (ω i : ℤ))
      have hhalf : (claimMean μ + 1) / 2 < 1 := by linarith
      nlinarith
  have hmeas_R : ∀ u, MeasurableSet (R u) := fun u ↦
    measurableSet_gerberDicksonRuinEvent u hY_meas
  have htend_enn : Tendsto (fun u ↦ P (R u)) atTop (nhds (P (⋂ u, R u))) :=
    tendsto_measure_iInter_atTop (fun u ↦ (hmeas_R u).nullMeasurableSet)
      (fun u v huv ↦ gerberDicksonRuinEvent_anti _ huv) ⟨0, measure_ne_top P _⟩
  rw [hInter_zero] at htend_enn
  have htend_real : Tendsto (fun u ↦ (P (R u)).toReal) atTop (nhds (0 : ℝ≥0∞).toReal) :=
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htend_enn
  have hfun : (fun u ↦ (P (R u)).toReal) = canonRuinProb μ := by
    ext u
    simp [canonRuinProb_def, measureReal_def, P, R]
  simpa only [hfun, ENNReal.toReal_zero] using htend_real

/-- Vanishing at infinity for an arbitrary i.i.d. Gerber–Dickson risk process under `μ_Y < 1`. -/
theorem tendsto_gerberDicksonRuinProb_atTop {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℕ} {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hY_meas : ∀ j, Measurable (Y j)) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ j, HasLaw (Y j) μ P) (hint : Integrable (fun k : ℕ ↦ (k : ℝ)) μ)
    (hmean : claimMean μ < 1) :
    Tendsto (fun u ↦ gerberDicksonRuinProb P u Y) atTop (nhds 0) := by
  have hfun : (fun u ↦ gerberDicksonRuinProb P u Y) = canonRuinProb μ :=
    funext (gerberDicksonRuinProb_eq_canonRuinProb hY_meas hY_indep hY_law)
  rw [hfun]
  exact tendsto_canonRuinProb_atTop hint hmean

private lemma canonRuinProb_telescope_step (μ : Measure ℕ) [IsProbabilityMeasure μ] (j : ℕ) :
    (canonRuinProb μ j - ∑ k ∈ Finset.range j, canonRuinProb μ (j - k) * claimTail μ k) -
      (canonRuinProb μ (j + 1) -
        ∑ k ∈ Finset.range (j + 1), canonRuinProb μ (j + 1 - k) * claimTail μ k) =
      claimTail μ j := by
  have hfirst := canonRuinProb_firstStep μ j
  have hsplit : ∑ k ∈ Finset.range (j + 1), canonRuinProb μ (j + 1 - k) * claimTail μ k =
      canonRuinProb μ (j + 1) * claimTail μ 0 +
        ∑ k ∈ Finset.range j, canonRuinProb μ (j - k) * claimTail μ (k + 1) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
    ring
  have hfirst_split :
      ∑ k ∈ Finset.range (j + 1), canonRuinProb μ (j + 1 - k) * claimPmf μ k =
        canonRuinProb μ (j + 1) * claimPmf μ 0 +
          ∑ k ∈ Finset.range j, canonRuinProb μ (j - k) * claimPmf μ (k + 1) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
    ring
  have hsum_diff :
      (∑ k ∈ Finset.range j, canonRuinProb μ (j - k) * claimTail μ k) -
        (∑ k ∈ Finset.range j, canonRuinProb μ (j - k) * claimTail μ (k + 1)) =
        ∑ k ∈ Finset.range j, canonRuinProb μ (j - k) * claimPmf μ (k + 1) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_sub, claimTail_sub_claimTail_succ]
  have h0 : canonRuinProb μ (j + 1) * claimTail μ 0 =
      canonRuinProb μ (j + 1) - canonRuinProb μ (j + 1) * claimPmf μ 0 := by
    rw [claimTail_zero]
    ring
  linarith

private lemma tendsto_conv_canonRuinProb_claimTail {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun k : ℕ ↦ (k : ℝ)) μ) (hmean : claimMean μ < 1) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, canonRuinProb μ (N - k) * claimTail μ k)
      atTop (nhds 0) := by
  have hψ0 := tendsto_canonRuinProb_atTop hint hmean
  have hsum_F := summable_claimTail hint
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htail_lim : Tendsto (fun K : ℕ ↦ ∑' j : ℕ, claimTail μ (K + j)) atTop (nhds 0) := by
    simpa only [add_comm] using _root_.tendsto_sum_nat_add (claimTail μ)
  obtain ⟨K, hK⟩ := (tendsto_order.mp htail_lim).2 (ε / 2) (by linarith) |>.exists_forall_of_atTop
  have hden_pos : 0 < 2 * (claimMean μ + 1) := by
    have : 0 ≤ claimMean μ := by
      rw [claimMean_eq_tsum_claimTail hint]
      exact tsum_nonneg (claimTail_nonneg μ)
    linarith
  obtain ⟨M, hM⟩ := (tendsto_order.mp hψ0).2 (ε / (2 * (claimMean μ + 1)))
    (div_pos hε hden_pos) |>.exists_forall_of_atTop
  refine ⟨K + M, fun N hN ↦ ?_⟩
  have hnonneg : 0 ≤ ∑ k ∈ Finset.range N, canonRuinProb μ (N - k) * claimTail μ k :=
    Finset.sum_nonneg fun k _ ↦
      mul_nonneg (canonRuinProb_nonneg μ (N - k)) (claimTail_nonneg μ k)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  have hKN : K ≤ N := by omega
  have hsplit : ∑ k ∈ Finset.range N, canonRuinProb μ (N - k) * claimTail μ k =
      (∑ k ∈ Finset.range K, canonRuinProb μ (N - k) * claimTail μ k) +
        ∑ k ∈ Finset.Ico K N, canonRuinProb μ (N - k) * claimTail μ k := by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
      simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega)]
    congr 1; ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  rw [hsplit]
  have hpart1 : ∑ k ∈ Finset.range K, canonRuinProb μ (N - k) * claimTail μ k < ε / 2 := by
    calc ∑ k ∈ Finset.range K, canonRuinProb μ (N - k) * claimTail μ k
        ≤ ∑ k ∈ Finset.range K, (ε / (2 * (claimMean μ + 1))) * claimTail μ k := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [Finset.mem_range] at hk
          exact mul_le_mul_of_nonneg_right (hM (N - k) (by omega)).le (claimTail_nonneg μ k)
      _ = (ε / (2 * (claimMean μ + 1))) * ∑ k ∈ Finset.range K, claimTail μ k := by
          rw [← Finset.mul_sum]
      _ ≤ (ε / (2 * (claimMean μ + 1))) * claimMean μ := by
          refine mul_le_mul_of_nonneg_left ?_ (div_pos hε hden_pos).le
          rw [claimMean_eq_tsum_claimTail hint]
          exact hsum_F.sum_le_tsum (Finset.range K) (fun k _ ↦ claimTail_nonneg μ k)
      _ < (ε / (2 * (claimMean μ + 1))) * (claimMean μ + 1) := by
          exact mul_lt_mul_of_pos_left (by linarith) (div_pos hε hden_pos)
      _ = ε / 2 := by
          have hne : claimMean μ + 1 ≠ 0 := by linarith
          field_simp [hne]
  have hpart2 : ∑ k ∈ Finset.Ico K N, canonRuinProb μ (N - k) * claimTail μ k < ε / 2 := by
    calc ∑ k ∈ Finset.Ico K N, canonRuinProb μ (N - k) * claimTail μ k
        ≤ ∑ k ∈ Finset.Ico K N, 1 * claimTail μ k := by
          refine Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_right (gerberDicksonRuinProb_le_one _ _ _) (claimTail_nonneg μ k)
      _ = ∑ j ∈ Finset.range (N - K), claimTail μ (K + j) := by
          simp only [one_mul]
          refine Finset.sum_nbij' (fun k ↦ k - K) (fun j ↦ K + j) ?_ ?_ ?_ ?_ ?_
          · intro k hk; simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega
          · intro j hj; simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢; omega
          · intro k hk; simp only [Finset.mem_Ico] at hk; omega
          · intro j _; omega
          · intro k hk; simp only [Finset.mem_Ico] at hk; congr 1; omega
      _ ≤ ∑' j : ℕ, claimTail μ (K + j) := by
          have hs : Summable (fun j : ℕ ↦ claimTail μ (K + j)) :=
            hsum_F.comp_injective (fun a b h ↦ by omega)
          exact hs.sum_le_tsum (Finset.range (N - K)) (fun j _ ↦ claimTail_nonneg μ _)
      _ < ε / 2 := hK K (le_refl K)
  linarith

/-- Second recursive equation (Eq. `\label{Recursive-equation-2}`) for `canonRuinProb` under
`μ_Y < 1`: `ψ(u) = ∑_{k=0}^{u-1} ψ(u - k) F̄(k) + ∑'_{k} F̄(u + k)` for all `u ≥ 0`. -/
theorem canonRuinProb_secondRec {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun k : ℕ ↦ (k : ℝ)) μ) (hmean : claimMean μ < 1) (u : ℕ) :
    canonRuinProb μ u =
      (∑ k ∈ Finset.range u, canonRuinProb μ (u - k) * claimTail μ k) +
        ∑' k : ℕ, claimTail μ (u + k) := by
  let g : ℕ → ℝ := fun j ↦
    canonRuinProb μ j - ∑ k ∈ Finset.range j, canonRuinProb μ (j - k) * claimTail μ k
  have htel : ∀ n : ℕ, g u - g (u + n) = ∑ k ∈ Finset.range n, claimTail μ (u + k) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ← ih, show u + (n + 1) = (u + n) + 1 by omega]
      have hstep := canonRuinProb_telescope_step μ (u + n)
      dsimp only [g] at hstep ⊢
      linarith
  have hg_tend : Tendsto (fun n : ℕ ↦ g (u + n)) atTop (nhds 0) := by
    have h1 := (tendsto_canonRuinProb_atTop hint hmean).comp (tendsto_add_atTop_nat u)
    have h2 := (tendsto_conv_canonRuinProb_claimTail hint hmean).comp (tendsto_add_atTop_nat u)
    simpa [g, Function.comp_def, add_comm] using h1.sub h2
  have hlim1 : Tendsto (fun n : ℕ ↦ g u - g (u + n)) atTop (nhds (g u)) := by
    simpa using tendsto_const_nhds.sub hg_tend
  have hs : Summable (fun k : ℕ ↦ claimTail μ (u + k)) :=
    (summable_claimTail hint).comp_injective (fun a b h ↦ by omega)
  have hlim2 : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, claimTail μ (u + k)) atTop
      (nhds (∑' k : ℕ, claimTail μ (u + k))) :=
    (hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ claimTail_nonneg μ (u + k))
      (∑' k : ℕ, claimTail μ (u + k))).mp hs.hasSum
  have heq : g u = ∑' k : ℕ, claimTail μ (u + k) :=
    tendsto_nhds_unique hlim1 (by simpa [htel] using hlim2)
  dsimp only [g] at heq
  linarith

/-- Second recursive equation (Eq. `\label{Recursive-equation-2}`) for an arbitrary i.i.d.
Gerber–Dickson risk process. -/
theorem gerberDicksonRuinProb_secondRec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℕ} {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hY_meas : ∀ j, Measurable (Y j)) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ j, HasLaw (Y j) μ P) (hint : Integrable (fun k : ℕ ↦ (k : ℝ)) μ)
    (hmean : claimMean μ < 1) (u : ℕ) :
    gerberDicksonRuinProb P u Y =
      (∑ k ∈ Finset.range u, gerberDicksonRuinProb P (u - k) Y * claimTail μ k) +
        ∑' k : ℕ, claimTail μ (u + k) := by
  simp_rw [gerberDicksonRuinProb_eq_canonRuinProb hY_meas hY_indep hY_law]
  exact canonRuinProb_secondRec hint hmean u

/-- Zero-initial-capital ruin probability `ψ(0) = μ_Y` (Section 2). -/
theorem canonRuinProb_zero_eq_claimMean {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun k : ℕ ↦ (k : ℝ)) μ) (hmean : claimMean μ < 1) :
    canonRuinProb μ 0 = claimMean μ := by
  have h := canonRuinProb_secondRec hint hmean 0
  simpa [claimMean_eq_tsum_claimTail hint] using h

/-- Zero-initial-capital ruin probability `ψ(0) = μ_Y` for any i.i.d. Gerber–Dickson process. -/
theorem gerberDicksonRuinProb_zero_eq_claimMean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℕ} {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hY_meas : ∀ j, Measurable (Y j)) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ j, HasLaw (Y j) μ P) (hint : Integrable (fun k : ℕ ↦ (k : ℝ)) μ)
    (hmean : claimMean μ < 1) :
    gerberDicksonRuinProb P 0 Y = claimMean μ := by
  rw [gerberDicksonRuinProb_eq_canonRuinProb hY_meas hY_indep hY_law]
  exact canonRuinProb_zero_eq_claimMean hint hmean

/-- Explicit formula (Eq. `\label{psi(1)-formula}`) for `ψ(1)`:
`ψ(1) = 1 - (1 - μ_Y) / f(0)`. -/
theorem canonRuinProb_one_eq {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun k : ℕ ↦ (k : ℝ)) μ) (hmean : claimMean μ < 1) :
    canonRuinProb μ 1 = 1 - (1 - claimMean μ) / claimPmf μ 0 := by
  have hf0 : 0 < claimPmf μ 0 := claimPmf_zero_pos_of_claimMean_lt_one hint hmean
  have h0 := canonRuinProb_firstStep μ 0
  rw [canonRuinProb_zero_eq_claimMean hint hmean, Finset.range_one, Finset.sum_singleton,
    claimTail_zero] at h0
  field_simp [hf0.ne']
  linarith

/-- Explicit formula (Eq. `\label{psi(1)-formula}`) for `ψ(1)` on any i.i.d. process. -/
theorem gerberDicksonRuinProb_one_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℕ} {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hY_meas : ∀ j, Measurable (Y j)) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ j, HasLaw (Y j) μ P) (hint : Integrable (fun k : ℕ ↦ (k : ℝ)) μ)
    (hmean : claimMean μ < 1) :
    gerberDicksonRuinProb P 1 Y = 1 - (1 - claimMean μ) / claimPmf μ 0 := by
  rw [gerberDicksonRuinProb_eq_canonRuinProb hY_meas hY_indep hY_law]
  exact canonRuinProb_one_eq hint hmean

/-- Explicit formula (Eq. `\label{psi(2)-formula}`) for `ψ(2)`:
`ψ(2) = 1 - ((1 - μ_Y) / f(0)) * ((1 - f(1)) / f(0))`. -/
theorem canonRuinProb_two_eq {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun k : ℕ ↦ (k : ℝ)) μ) (hmean : claimMean μ < 1) :
    canonRuinProb μ 2 =
      1 - ((1 - claimMean μ) / claimPmf μ 0) * ((1 - claimPmf μ 1) / claimPmf μ 0) := by
  have hf0 : 0 < claimPmf μ 0 := claimPmf_zero_pos_of_claimMean_lt_one hint hmean
  have h1 := canonRuinProb_firstStep μ 1
  rw [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton] at h1
  have hF1 : claimTail μ 1 = 1 - claimPmf μ 0 - claimPmf μ 1 := by
    rw [claimTail_eq_one_sub_claimCdf, claimCdf_eq_sum_claimPmf, Finset.sum_range_succ,
      Finset.range_one, Finset.sum_singleton]
    ring
  have hψ1 := canonRuinProb_one_eq hint hmean
  rw [hF1] at h1
  have hψ1_mul : canonRuinProb μ 1 * claimPmf μ 0 = claimPmf μ 0 - (1 - claimMean μ) := by
    rw [hψ1]; field_simp [hf0.ne']
  have hψ2_mul : canonRuinProb μ 2 * claimPmf μ 0 =
      canonRuinProb μ 1 * (1 - claimPmf μ 1) - (1 - claimPmf μ 0 - claimPmf μ 1) := by
    linarith
  have hmul : canonRuinProb μ 2 * (claimPmf μ 0 * claimPmf μ 0) =
      claimPmf μ 0 * claimPmf μ 0 - (1 - claimMean μ) * (1 - claimPmf μ 1) := by
    calc canonRuinProb μ 2 * (claimPmf μ 0 * claimPmf μ 0)
        = (canonRuinProb μ 2 * claimPmf μ 0) * claimPmf μ 0 := by ring
      _ = (canonRuinProb μ 1 * (1 - claimPmf μ 1) - (1 - claimPmf μ 0 - claimPmf μ 1)) *
            claimPmf μ 0 := by rw [hψ2_mul]
      _ = (canonRuinProb μ 1 * claimPmf μ 0) * (1 - claimPmf μ 1) -
            (1 - claimPmf μ 0 - claimPmf μ 1) * claimPmf μ 0 := by ring
      _ = (claimPmf μ 0 - (1 - claimMean μ)) * (1 - claimPmf μ 1) -
            (1 - claimPmf μ 0 - claimPmf μ 1) * claimPmf μ 0 := by rw [hψ1_mul]
      _ = claimPmf μ 0 * claimPmf μ 0 - (1 - claimMean μ) * (1 - claimPmf μ 1) := by ring
  field_simp [hf0.ne']
  linarith

/-- Explicit formula (Eq. `\label{psi(2)-formula}`) for `ψ(2)` on any i.i.d. process. -/
theorem gerberDicksonRuinProb_two_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℕ} {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hY_meas : ∀ j, Measurable (Y j)) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ j, HasLaw (Y j) μ P) (hint : Integrable (fun k : ℕ ↦ (k : ℝ)) μ)
    (hmean : claimMean μ < 1) :
    gerberDicksonRuinProb P 2 Y =
      1 - ((1 - claimMean μ) / claimPmf μ 0) * ((1 - claimPmf μ 1) / claimPmf μ 0) := by
  rw [gerberDicksonRuinProb_eq_canonRuinProb hY_meas hY_indep hY_law]
  exact canonRuinProb_two_eq hint hmean

/-- Strict positivity `0 < canonRuinProb μ u` for all `u ≥ 0` when `μ` has bounded support
`{0, ..., m}` with `m ≥ 2`, `f(m) > 0`, and `μ_Y < 1`. -/
theorem canonRuinProb_pos {μ : Measure ℕ} [IsProbabilityMeasure μ] {m : ℕ}
    (hm : 2 ≤ m) (hsupp : μ (Set.Ioi m) = 0) (hfm : 0 < claimPmf μ m)
    (hmean : claimMean μ < 1) :
    ∀ u : ℕ, 0 < canonRuinProb μ u := by
  have hint := integrable_natCast_of_support_le hsupp
  have hf0 : 0 < claimPmf μ 0 := claimPmf_zero_pos_of_claimMean_lt_one hint hmean
  have hF1_pos : 0 < claimTail μ 1 := claimTail_pos_of_lt_of_claimPmf_pos hfm (by omega)
  have h0_pos : 0 < canonRuinProb μ 0 := by
    rw [canonRuinProb_zero_eq_claimMean hint hmean, claimMean_eq_sum_claimTail hsupp]
    have hmem : 1 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
    exact lt_of_lt_of_le hF1_pos
      (Finset.single_le_sum (f := claimTail μ) (fun k _ ↦ claimTail_nonneg μ k) hmem)
  have h1_pos : 0 < canonRuinProb μ 1 := by
    have hrec := canonRuinProb_secondRec hint hmean 1
    rw [Finset.range_one, Finset.sum_singleton, Nat.sub_zero, claimTail_zero] at hrec
    have htsum_ge : claimTail μ 1 ≤ ∑' k : ℕ, claimTail μ (1 + k) := by
      have hs : Summable (fun k : ℕ ↦ claimTail μ (1 + k)) :=
        (summable_claimTail hint).comp_injective (fun a b h ↦ by omega)
      exact hs.le_tsum 0 (fun k _ ↦ claimTail_nonneg μ _)
    nlinarith
  intro u
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    rcases u with _ | u'
    · exact h0_pos
    · rcases u' with _ | u''
      · exact h1_pos
      · have hrec := canonRuinProb_secondRec hint hmean (u'' + 2)
        have htsum_nn : 0 ≤ ∑' k : ℕ, claimTail μ (u'' + 2 + k) :=
          tsum_nonneg fun k ↦ claimTail_nonneg μ _
        have hmem0 : 0 ∈ Finset.range (u'' + 2) := Finset.mem_range.mpr (by omega)
        have hmem1 : 1 ∈ Finset.range (u'' + 2) := Finset.mem_range.mpr (by omega)
        have hsum_split :
            ∑ k ∈ Finset.range (u'' + 2), canonRuinProb μ (u'' + 2 - k) * claimTail μ k ≥
              canonRuinProb μ (u'' + 2) * claimTail μ 0 +
                canonRuinProb μ (u'' + 1) * claimTail μ 1 := by
          have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (u'' + 2) := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ ↦
            mul_nonneg (canonRuinProb_nonneg μ (u'' + 2 - k)) (claimTail_nonneg μ k))
          simpa [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)] using hle
        have hprev : 0 < canonRuinProb μ (u'' + 1) := ih (u'' + 1) (by omega)
        have hmul_pos : 0 < canonRuinProb μ (u'' + 1) * claimTail μ 1 := mul_pos hprev hF1_pos
        rw [claimTail_zero] at hsum_split
        nlinarith

/-- Strict upper bound `canonRuinProb μ u < 1` for all `u ≥ 0` under `μ_Y < 1`. -/
theorem canonRuinProb_lt_one {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun k : ℕ ↦ (k : ℝ)) μ) (hmean : claimMean μ < 1) (u : ℕ) :
    canonRuinProb μ u < 1 := by
  have hle : canonRuinProb μ u ≤ canonRuinProb μ 0 :=
    gerberDicksonRuinProb_anti _ _ (Nat.zero_le u)
  rw [canonRuinProb_zero_eq_claimMean hint hmean] at hle
  linarith

/-- Strict positivity `0 < gerberDicksonRuinProb P u Y` for all `u ≥ 0`. -/
theorem gerberDicksonRuinProb_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℕ} {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hY_meas : ∀ j, Measurable (Y j)) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ j, HasLaw (Y j) μ P) {m : ℕ}
    (hm : 2 ≤ m) (hsupp : μ (Set.Ioi m) = 0) (hfm : 0 < claimPmf μ m)
    (hmean : claimMean μ < 1) (u : ℕ) :
    0 < gerberDicksonRuinProb P u Y := by
  rw [gerberDicksonRuinProb_eq_canonRuinProb hY_meas hY_indep hY_law]
  exact canonRuinProb_pos hm hsupp hfm hmean u

/-- Strict upper bound `gerberDicksonRuinProb P u Y < 1` for all `u ≥ 0`. -/
theorem gerberDicksonRuinProb_lt_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℕ} {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hY_meas : ∀ j, Measurable (Y j)) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ j, HasLaw (Y j) μ P) (hint : Integrable (fun k : ℕ ↦ (k : ℝ)) μ)
    (hmean : claimMean μ < 1) (u : ℕ) :
    gerberDicksonRuinProb P u Y < 1 := by
  rw [gerberDicksonRuinProb_eq_canonRuinProb hY_meas hY_indep hY_law]
  exact canonRuinProb_lt_one hint hmean u

end FirstStepAndSecondRec

end Papers.arxiv_2302_05568
