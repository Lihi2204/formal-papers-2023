module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dexter Kozen, Alexandra Silva, Erik Voogd,
   "Joint Distributions in Probabilistic Semantics", arXiv:2309.06913,
   https://arxiv.org/abs/2309.06913, DOI: https://doi.org/10.46298/entics.12279. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2309_06913.Kernels

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Hahn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# Radon–Nikodym Approximants

This module formalizes Section 5 (`sec:LRN`) of Kozen, Silva, and Voogd,
*Joint Distributions in Probabilistic Semantics* (`arXiv:2309.06913`), constructing
partition-based upper and lower Radon–Nikodym approximants and proving the enhanced
Lebesgue–Radon–Nikodym theorem with uniform convergence on a full-measure set.

## Main definitions

- `Papers.arxiv_2309_06913.ratioSet`: the set `{ν(C) / μ(C) | C ⊆ B, μ(C) > 0} ⊆ ℝ`
  (equation `eq:qset`).
- `Papers.arxiv_2309_06913.upperCell` and `Papers.arxiv_2309_06913.lowerCell`:
  `ℝ≥0∞`-valued cell supremum and infimum of `ν(C) / μ(C)` over measurable `C ⊆ B` with
  `0 < μ C`.
- `Papers.arxiv_2309_06913.HasApproxBounds`: the oscillation and product-oscillation bounds
  (equation `eq:approx2`) on every positive-measure cell of a partition `D`.
- `Papers.arxiv_2309_06913.upperApprox` and `Papers.arxiv_2309_06913.lowerApprox`:
  step-function upper and lower Radon–Nikodym approximants `(dν/dμ)_D^+` and `(dν/dμ)_D^-`
  (equation `eq:fm`).

## Main results

- `Papers.arxiv_2309_06913.exists_partition_hasApproxBounds` and
  `Papers.arxiv_2309_06913.HasApproxBounds.mono_le`: Lemma 2 (`lem:approx`), proved via Hahn
  decompositions of `ν - (ε * log k) • μ`.
- `Papers.arxiv_2309_06913.lowerApprox_ae_le_rnDeriv` and
  `Papers.arxiv_2309_06913.rnDeriv_ae_le_upperApprox`: `μ`-a.e. sandwich of Mathlib's
  `Measure.rnDeriv` between the lower and upper approximants.
- `Papers.arxiv_2309_06913.lebesgue_radon_nikodym_approx`: Theorem 1 (`thm:LRN`), establishing
  simultaneously (i) Lebesgue decomposition, (ii) Radon–Nikodym integral representation
  (equation `eq:RN`), and (iii) monotone pointwise convergence everywhere and uniform convergence
  on the full-measure set `F`.
- `Papers.arxiv_2309_06913.lebesgue_radon_nikodym_approx_of_ac`: specialization when `ν ≪ μ`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2309_06913

section RatioCells

variable {X : Type*} [MeasurableSpace X]

/-- The set of real measure ratios `{ν(C) / μ(C) | C ⊆ B, C measurable, μ(C) > 0}`
(equation `eq:qset` in Section 5 of `arXiv:2309.06913`). -/
def ratioSet (μ ν : Measure X) (B : Set X) : Set ℝ :=
  {r : ℝ | ∃ C : Set X, MeasurableSet C ∧ C ⊆ B ∧ 0 < μ C ∧ r = ν.real C / μ.real C}

/-- `ℝ≥0∞`-valued supremum of `ν(C) / μ(C)` over measurable `C ⊆ B` with `0 < μ C`. -/
noncomputable def upperCell (μ ν : Measure X) (B : Set X) : ℝ≥0∞ :=
  ⨆ (C : Set X) (_ : MeasurableSet C) (_ : C ⊆ B) (_ : 0 < μ C), ν C / μ C

/-- `ℝ≥0∞`-valued infimum of `ν(C) / μ(C)` over measurable `C ⊆ B` with `0 < μ C`. -/
noncomputable def lowerCell (μ ν : Measure X) (B : Set X) : ℝ≥0∞ :=
  ⨅ (C : Set X) (_ : MeasurableSet C) (_ : C ⊆ B) (_ : 0 < μ C), ν C / μ C

/-- Every element of `ratioSet μ ν B` is nonnegative. -/
theorem nonneg_of_mem_ratioSet {μ ν : Measure X} {B : Set X} {r : ℝ}
    (hr : r ∈ ratioSet μ ν B) : 0 ≤ r := by
  rcases hr with ⟨C, _, _, _, rfl⟩
  exact div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- `ratioSet μ ν B` is bounded below by `0`. -/
theorem bddBelow_ratioSet (μ ν : Measure X) (B : Set X) : BddBelow (ratioSet μ ν B) :=
  ⟨0, fun _ hr ↦ nonneg_of_mem_ratioSet hr⟩

/-- When `B` is measurable, `ratioSet μ ν B` is nonempty iff `0 < μ B` (Section 5, line 476 of
`arXiv:2309.06913`). -/
theorem ratioSet_nonempty_iff {μ ν : Measure X} {B : Set X} (hB : MeasurableSet B) :
    (ratioSet μ ν B).Nonempty ↔ 0 < μ B := by
  constructor
  · rintro ⟨_, C, _, hCB, hpos, _⟩
    exact lt_of_lt_of_le hpos (measure_mono hCB)
  · intro hpos
    exact ⟨ν.real B / μ.real B, B, hB, Subset.rfl, hpos, rfl⟩

/-- Upper bound characterization for `upperCell`: if `ν C / μ C ≤ c` for all measurable `C ⊆ B`
with `0 < μ C`, then `upperCell μ ν B ≤ c`. -/
theorem upperCell_le_of_le {μ ν : Measure X} {B : Set X} {c : ℝ≥0∞}
    (h : ∀ C : Set X, MeasurableSet C → C ⊆ B → 0 < μ C → ν C / μ C ≤ c) :
    upperCell μ ν B ≤ c :=
  iSup₂_le fun C hC ↦ iSup₂_le fun hCB hpos ↦ h C hC hCB hpos

/-- `upperCell` is monotone in the cell `B`. -/
theorem upperCell_mono {μ ν : Measure X} {B₁ B₂ : Set X} (h : B₁ ⊆ B₂) :
    upperCell μ ν B₁ ≤ upperCell μ ν B₂ := by
  refine iSup₂_le fun C hC ↦ iSup₂_le fun hCB₁ hpos ↦ ?_
  exact le_iSup₂_of_le C hC (le_iSup₂_of_le (hCB₁.trans h) hpos le_rfl)

/-- `lowerCell` is antitone in the cell `B`. -/
theorem lowerCell_anti {μ ν : Measure X} {B₁ B₂ : Set X} (h : B₁ ⊆ B₂) :
    lowerCell μ ν B₂ ≤ lowerCell μ ν B₁ := by
  refine le_iInf₂ fun C hC ↦ le_iInf₂ fun hCB₁ hpos ↦ ?_
  exact iInf₂_le_of_le C hC (iInf₂_le_of_le (hCB₁.trans h) hpos le_rfl)

/-- For measurable `B` with `0 < μ B`, `lowerCell ≤ ν B / μ B ≤ upperCell`. -/
theorem lowerCell_le_div {μ ν : Measure X} {B : Set X} (hB : MeasurableSet B) (hpos : 0 < μ B) :
    lowerCell μ ν B ≤ ν B / μ B :=
  iInf₂_le_of_le B hB (iInf₂_le_of_le Subset.rfl hpos le_rfl)

/-- For measurable `B` with `0 < μ B`, `ν B / μ B ≤ upperCell μ ν B`. -/
theorem div_le_upperCell {μ ν : Measure X} {B : Set X} (hB : MeasurableSet B) (hpos : 0 < μ B) :
    ν B / μ B ≤ upperCell μ ν B :=
  le_iSup₂_of_le B hB (le_iSup₂_of_le Subset.rfl hpos le_rfl)

/-- For measurable `B` with `0 < μ B`, `lowerCell μ ν B ≤ upperCell μ ν B`. -/
theorem lowerCell_le_upperCell {μ ν : Measure X} {B : Set X} (hB : MeasurableSet B)
    (hpos : 0 < μ B) :
    lowerCell μ ν B ≤ upperCell μ ν B :=
  (lowerCell_le_div hB hpos).trans (div_le_upperCell hB hpos)

/-- For finite measures `μ, ν` and measurable `B` with `0 < μ B`, `lowerCell μ ν B < ⊤`. -/
theorem lowerCell_lt_top {μ ν : Measure X} [IsFiniteMeasure ν] {B : Set X}
    (hB : MeasurableSet B) (hpos : 0 < μ B) :
    lowerCell μ ν B < ⊤ :=
  lt_of_le_of_lt (lowerCell_le_div hB hpos)
    (ENNReal.div_lt_top (measure_ne_top ν B) (ne_of_gt hpos))

/-- Bridge between real and `ℝ≥0∞` ratios for finite measures. -/
private lemma toReal_div_measure {μ ν : Measure X} {C : Set X} :
    (ν C / μ C).toReal = ν.real C / μ.real C := by
  rw [ENNReal.toReal_div]
  rfl

/-- `ratioSet μ ν B` is bounded above iff `upperCell μ ν B < ⊤`. -/
theorem bddAbove_ratioSet_iff_upperCell_lt_top {μ ν : Measure X}
    [IsFiniteMeasure ν] {B : Set X} :
    BddAbove (ratioSet μ ν B) ↔ upperCell μ ν B < ⊤ := by
  constructor
  · rintro ⟨M, hM⟩
    refine lt_of_le_of_lt (b := ENNReal.ofReal (max M 0)) ?_ ENNReal.ofReal_lt_top
    refine iSup₂_le fun C hC ↦ iSup₂_le fun hCB hpos ↦ ?_
    have hlt : ν C / μ C < ⊤ := ENNReal.div_lt_top (measure_ne_top ν C) (ne_of_gt hpos)
    have hmem : ν.real C / μ.real C ∈ ratioSet μ ν B := ⟨C, hC, hCB, hpos, rfl⟩
    have hle : (ν C / μ C).toReal ≤ max M 0 := by
      rw [toReal_div_measure]
      exact (hM hmem).trans (le_max_left M 0)
    rw [← ENNReal.ofReal_toReal (ne_of_lt hlt)]
    exact ENNReal.ofReal_le_ofReal hle
  · intro hlt
    refine ⟨(upperCell μ ν B).toReal, ?_⟩
    rintro _ ⟨C, hC, hCB, hpos, rfl⟩
    rw [← toReal_div_measure]
    exact ENNReal.toReal_mono (ne_of_lt hlt)
      (le_iSup₂_of_le C hC (le_iSup₂_of_le hCB hpos le_rfl))

/-- When `upperCell μ ν B < ⊤` and `0 < μ B`, `sSup (ratioSet μ ν B) = (upperCell μ ν B).toReal`. -/
theorem sSup_ratioSet_eq_toReal_upperCell {μ ν : Measure X} [IsFiniteMeasure ν]
    {B : Set X} (hB : MeasurableSet B) (hpos : 0 < μ B) (hlt : upperCell μ ν B < ⊤) :
    sSup (ratioSet μ ν B) = (upperCell μ ν B).toReal := by
  have hne : (ratioSet μ ν B).Nonempty := (ratioSet_nonempty_iff hB).mpr hpos
  have hbdd : BddAbove (ratioSet μ ν B) := bddAbove_ratioSet_iff_upperCell_lt_top.mpr hlt
  refine le_antisymm ?_ ?_
  · refine csSup_le hne ?_
    rintro _ ⟨C, hC, hCB, hCpos, rfl⟩
    rw [← toReal_div_measure]
    exact ENNReal.toReal_mono (ne_of_lt hlt)
      (le_iSup₂_of_le C hC (le_iSup₂_of_le hCB hCpos le_rfl))
  · have hnonneg : 0 ≤ sSup (ratioSet μ ν B) := by
      obtain ⟨r, hr⟩ := hne
      exact (nonneg_of_mem_ratioSet hr).trans (le_csSup hbdd hr)
    rw [← ENNReal.ofReal_le_ofReal_iff hnonneg, ENNReal.ofReal_toReal (ne_of_lt hlt)]
    refine iSup₂_le fun C hC ↦ iSup₂_le fun hCB hCpos ↦ ?_
    have hClt : ν C / μ C < ⊤ := ENNReal.div_lt_top (measure_ne_top ν C) (ne_of_gt hCpos)
    rw [← ENNReal.ofReal_toReal (ne_of_lt hClt)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [toReal_div_measure]
    exact le_csSup hbdd ⟨C, hC, hCB, hCpos, rfl⟩

/-- When `0 < μ B`, `sInf (ratioSet μ ν B) = (lowerCell μ ν B).toReal`. -/
theorem sInf_ratioSet_eq_toReal_lowerCell {μ ν : Measure X} [IsFiniteMeasure ν]
    {B : Set X} (hB : MeasurableSet B) (hpos : 0 < μ B) :
    sInf (ratioSet μ ν B) = (lowerCell μ ν B).toReal := by
  have hne : (ratioSet μ ν B).Nonempty := (ratioSet_nonempty_iff hB).mpr hpos
  have hlt : lowerCell μ ν B < ⊤ := lowerCell_lt_top hB hpos
  refine le_antisymm ?_ ?_
  · have hnonneg : 0 ≤ sInf (ratioSet μ ν B) :=
      le_csInf hne fun _ hr ↦ nonneg_of_mem_ratioSet hr
    rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (ne_of_lt hlt)]
    refine le_iInf₂ fun C hC ↦ le_iInf₂ fun hCB hCpos ↦ ?_
    have hClt : ν C / μ C < ⊤ := ENNReal.div_lt_top (measure_ne_top ν C) (ne_of_gt hCpos)
    rw [← ENNReal.ofReal_toReal (ne_of_lt hClt)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [toReal_div_measure]
    exact csInf_le (bddBelow_ratioSet μ ν B) ⟨C, hC, hCB, hCpos, rfl⟩
  · refine le_csInf hne ?_
    rintro _ ⟨C, hC, hCB, hCpos, rfl⟩
    have hClt : ν C / μ C < ⊤ := ENNReal.div_lt_top (measure_ne_top ν C) (ne_of_gt hCpos)
    rw [← toReal_div_measure]
    exact ENNReal.toReal_mono (ne_of_lt hClt)
      (iInf₂_le_of_le C hC (iInf₂_le_of_le hCB hCpos le_rfl))

end RatioCells

section Lemma2

variable {X : Type*} [MeasurableSpace X]

/-- The cell-oscillation bounds of Lemma 2 (`lem:approx`, equation `eq:approx2` in Section 5 of
`arXiv:2309.06913`): for every cell `B ∈ D` with `0 < μ B`, `ratioSet μ ν B` is bounded above,
`sup - inf ≤ ε`, and `(sup - inf) * sup ≤ ε ^ 2`. -/
def HasApproxBounds (μ ν : Measure X) (ε : ℝ) (D : CountableMeasurablePartition X) : Prop :=
  ∀ B ∈ D.cells, 0 < μ B →
    BddAbove (ratioSet μ ν B) ∧
    sSup (ratioSet μ ν B) - sInf (ratioSet μ ν B) ≤ ε ∧
    (sSup (ratioSet μ ν B) - sInf (ratioSet μ ν B)) * sSup (ratioSet μ ν B) ≤ ε ^ 2

/-- Second part of Lemma 2 (`lem:approx`, line 486 of `arXiv:2309.06913`): `HasApproxBounds` is
preserved under partition refinement. -/
theorem HasApproxBounds.mono_le {μ ν : Measure X} {ε : ℝ}
    {D D' : CountableMeasurablePartition X} (h : HasApproxBounds μ ν ε D) (hle : D ≤ D') :
    HasApproxBounds μ ν ε D' := by
  intro B' hB' hpos'
  obtain ⟨B, hB, hsub⟩ := hle B' hB'
  have hpos : 0 < μ B := lt_of_lt_of_le hpos' (measure_mono hsub)
  obtain ⟨hbdd, hdiff, hprod⟩ := h B hB hpos
  have hratio_sub : ratioSet μ ν B' ⊆ ratioSet μ ν B := by
    rintro r ⟨C, hC, hCB', hCpos, rfl⟩
    exact ⟨C, hC, hCB'.trans hsub, hCpos, rfl⟩
  have hne' : (ratioSet μ ν B').Nonempty := (ratioSet_nonempty_iff (D'.measurable B' hB')).mpr hpos'
  have hbdd' : BddAbove (ratioSet μ ν B') := hbdd.mono hratio_sub
  have hsup_le : sSup (ratioSet μ ν B') ≤ sSup (ratioSet μ ν B) :=
    csSup_le_csSup hbdd hne' hratio_sub
  have hinf_le : sInf (ratioSet μ ν B) ≤ sInf (ratioSet μ ν B') :=
    csInf_le_csInf (bddBelow_ratioSet μ ν B) hne' hratio_sub
  have hinf_le_sup' : sInf (ratioSet μ ν B') ≤ sSup (ratioSet μ ν B') := by
    obtain ⟨r, hr⟩ := hne'
    exact (csInf_le (bddBelow_ratioSet μ ν B') hr).trans (le_csSup hbdd' hr)
  have hsup_nonneg' : 0 ≤ sSup (ratioSet μ ν B') := by
    obtain ⟨r, hr⟩ := hne'
    exact (nonneg_of_mem_ratioSet hr).trans (le_csSup hbdd' hr)
  refine ⟨hbdd', by linarith, ?_⟩
  calc
    (sSup (ratioSet μ ν B') - sInf (ratioSet μ ν B')) * sSup (ratioSet μ ν B')
      ≤ (sSup (ratioSet μ ν B) - sInf (ratioSet μ ν B)) * sSup (ratioSet μ ν B) := by
        exact mul_le_mul (by linarith) hsup_le hsup_nonneg' (by linarith)
    _ ≤ ε ^ 2 := hprod

/-- Monotonicity of `HasApproxBounds` in `ε`. -/
theorem HasApproxBounds.mono_eps {μ ν : Measure X} {ε₁ ε₂ : ℝ}
    {D : CountableMeasurablePartition X} (h : HasApproxBounds μ ν ε₁ D)
    (hε₁ : 0 ≤ ε₁) (hε : ε₁ ≤ ε₂) :
    HasApproxBounds μ ν ε₂ D := by
  intro B hB hpos
  obtain ⟨hbdd, h1, h2⟩ := h B hB hpos
  refine ⟨hbdd, h1.trans hε, h2.trans ?_⟩
  nlinarith

/-- First part of Lemma 2 (`lem:approx`, lines 478–498 of `arXiv:2309.06913`): for any finite
measures `ν` and `μ` and any `ε > 0`, there exists a countable measurable partition `D`
satisfying `HasApproxBounds μ ν ε D`. -/
theorem exists_partition_hasApproxBounds (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ D : CountableMeasurablePartition X, HasApproxBounds μ ν ε D := by
  classical
  -- Step 1: Construct Hahn decompositions `(A⁺ n, (A⁺ n)ᶜ)` of `ν - (ε * log (n + 1)) • μ`.
  let c : ℕ → ℝ := fun n ↦ ε * Real.log (n + 1 : ℕ)
  have hc_nonneg : ∀ n, 0 ≤ c n := fun n ↦
    mul_nonneg (le_of_lt hε) (Real.log_nonneg (by exact_mod_cast Nat.succ_pos n))
  let s : ℕ → SignedMeasure X :=
    fun n ↦ ν.toSignedMeasure - ((Real.toNNReal (c n)) • μ).toSignedMeasure
  have hs_apply : ∀ (n : ℕ) {C : Set X}, MeasurableSet C →
      s n C = ν.real C - c n * μ.real C := by
    intro n C hC
    rw [Measure.toSignedMeasure_sub_apply hC, Measure.real, Measure.real, smul_apply,
      ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal,
      Real.coe_toNNReal _ (hc_nonneg n)]
    rfl
  have hHahn : ∀ n : ℕ, ∃ A : Set X, MeasurableSet A ∧
      (∀ C : Set X, MeasurableSet C → C ⊆ A → c n * μ.real C ≤ ν.real C) ∧
      (∀ C : Set X, MeasurableSet C → C ⊆ Aᶜ → ν.real C ≤ c n * μ.real C) := by
    intro n
    by_cases hn : n = 0
    · subst hn
      refine ⟨Set.univ, MeasurableSet.univ, ?_, ?_⟩
      · intro C _ _
        simp only [c, Nat.zero_add, Nat.cast_one, Real.log_one, mul_zero, zero_mul]
        exact ENNReal.toReal_nonneg
      · intro C _ hC
        have hCe : C = ∅ := Set.subset_empty_iff.mp (by simpa using hC)
        subst hCe
        simp
    · obtain ⟨A, hA_meas, hpos, hneg⟩ := SignedMeasure.exists_compl_positive_negative (s n)
      refine ⟨A, hA_meas, ?_, ?_⟩
      · intro C hC hCA
        have h0 : 0 ≤ s n C :=
          VectorMeasure.nonneg_of_zero_le_restrict (s n)
            (VectorMeasure.zero_le_restrict_subset (s n) hA_meas hCA hpos)
        rw [hs_apply n hC] at h0
        linarith
      · intro C hC hCAc
        have h0 : s n C ≤ 0 :=
          VectorMeasure.nonpos_of_restrict_le_zero (s n)
            (VectorMeasure.restrict_le_zero_subset (s n) hA_meas.compl hCAc hneg)
        rw [hs_apply n hC] at h0
        linarith
  choose A hA_meas hA_pos hA_neg using hHahn
  -- Ensure `A 0 = Set.univ` explicitly.
  let A' : ℕ → Set X := fun n ↦ if n = 0 then Set.univ else A n
  have hA'_meas : ∀ n, MeasurableSet (A' n) := fun n ↦ by
    by_cases hn : n = 0 <;> simp [A', hn, hA_meas]
  have hA'_pos : ∀ n C, MeasurableSet C → C ⊆ A' n → c n * μ.real C ≤ ν.real C := by
    intro n C hC hsub
    by_cases hn : n = 0
    · subst hn
      simp only [c, Nat.zero_add, Nat.cast_one, Real.log_one, mul_zero, zero_mul]
      exact ENNReal.toReal_nonneg
    · simp only [A', hn, ↓reduceIte] at hsub
      exact hA_pos n C hC hsub
  have hA'_neg : ∀ n C, MeasurableSet C → C ⊆ (A' n)ᶜ → ν.real C ≤ c n * μ.real C := by
    intro n C hC hsub
    by_cases hn : n = 0
    · subst hn
      simp only [A', ↓reduceIte, Set.compl_univ] at hsub
      have hCe : C = ∅ := Set.subset_empty_iff.mp hsub
      subst hCe
      simp
    · simp only [A', hn, ↓reduceIte] at hsub
      exact hA_neg n C hC hsub
  -- Step 2: Build the partition cells `(⋂ i ≤ n, A' i) ∩ (A' (n + 1))ᶜ` and `⋂ i, A' i`.
  let cell : Option ℕ → Set X
    | some n => (⋂ i : Fin (n + 1), A' i.1) ∩ (A' (n + 1))ᶜ
    | none => ⋂ i : ℕ, A' i
  have hcell_meas : ∀ o, MeasurableSet (cell o) := by
    rintro (_ | n)
    · exact MeasurableSet.iInter hA'_meas
    · exact (MeasurableSet.iInter fun i : Fin (n + 1) ↦ hA'_meas i.1).inter (hA'_meas (n + 1)).compl
  have hcell_disj : Pairwise (Function.onFun Disjoint cell) := by
    intro o₁ o₂ hne
    rcases o₁ with _ | n₁ <;> rcases o₂ with _ | n₂
    · exact (hne rfl).elim
    · refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hx₂.2 (Set.mem_iInter.mp hx₁ (n₂ + 1))
    · refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hx₁.2 (Set.mem_iInter.mp hx₂ (n₁ + 1))
    · have hn : n₁ ≠ n₂ := fun h ↦ hne (congrArg some h)
      rcases lt_or_gt_of_ne hn with hlt | hgt
      · refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
        exact hx₁.2 (Set.mem_iInter.mp hx₂.1 ⟨n₁ + 1, Nat.succ_lt_succ hlt⟩)
      · refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
        exact hx₂.2 (Set.mem_iInter.mp hx₁.1 ⟨n₂ + 1, Nat.succ_lt_succ hgt⟩)
  have hcell_cover : ⋃ o, cell o = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hall : ∀ i, x ∈ A' i
    · exact ⟨none, Set.mem_iInter.mpr hall⟩
    · push Not at hall
      let m := Nat.find hall
      have hm_not : x ∉ A' m := Nat.find_spec hall
      have hm_ne0 : m ≠ 0 := by
        intro h0
        rw [h0] at hm_not
        exact hm_not (by simp [A'])
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne0
      refine ⟨some n, ?_, ?_⟩
      · refine Set.mem_iInter.mpr fun i ↦ ?_
        have hilt : i.1 < m := by omega
        by_contra hnot
        exact Nat.find_min hall hilt hnot
      · change x ∉ A' (n + 1)
        rwa [← Nat.succ_eq_add_one, ← hn]
  let D := CountableMeasurablePartition.ofIndexed cell hcell_meas hcell_disj hcell_cover
  -- Step 3: Verify `μ (cell none) = 0`.
  have hnone_null : μ (cell none) = 0 := by
    by_contra hpos_ne
    have hpos : 0 < μ (cell none) := pos_iff_ne_zero.mpr hpos_ne
    have hμr_pos : 0 < μ.real (cell none) :=
      ENNReal.toReal_pos hpos_ne (measure_ne_top μ (cell none))
    obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp (ν.real (cell none) / (ε * μ.real (cell none))))
    have hN1 : Real.exp (ν.real (cell none) / (ε * μ.real (cell none))) < (N + 1 : ℕ) := by
      have : (N : ℝ) < (N + 1 : ℕ) := by exact_mod_cast Nat.lt_succ_self N
      exact hN.trans this
    have hlog : ν.real (cell none) / (ε * μ.real (cell none)) < Real.log (N + 1 : ℕ) := by
      rw [← Real.log_exp (ν.real (cell none) / (ε * μ.real (cell none)))]
      exact Real.log_lt_log (Real.exp_pos _) hN1
    have hlt_mul : ν.real (cell none) < c N * μ.real (cell none) := by
      have hden : 0 < ε * μ.real (cell none) := mul_pos hε hμr_pos
      have h1 := (div_lt_iff₀ hden).mp hlog
      linarith
    have hsub : cell none ⊆ A' N := Set.iInter_subset A' N
    have hge := hA'_pos N (cell none) (hcell_meas none) hsub
    linarith
  -- Step 4: Verify both inequalities on each positive-measure cell `cell (some n)`.
  refine ⟨D, ?_⟩
  intro B hB hBpos
  obtain ⟨o, rfl, _⟩ := CountableMeasurablePartition.mem_ofIndexed_cells_iff.mp hB
  rcases o with _ | n
  · exact ((ne_of_gt hBpos) hnone_null).elim
  · have hmem_bounds : ∀ r ∈ ratioSet μ ν (cell (some n)), c n ≤ r ∧ r ≤ c (n + 1) := by
      rintro _ ⟨C, hC, hCB, hCpos, rfl⟩
      have hμr : 0 < μ.real C := ENNReal.toReal_pos (ne_of_gt hCpos) (measure_ne_top μ C)
      have hsub_n : C ⊆ A' n := hCB.trans (Set.inter_subset_left.trans
        (Set.iInter_subset (fun i : Fin (n + 1) ↦ A' i.1) ⟨n, Nat.lt_succ_self n⟩))
      have hsub_succ : C ⊆ (A' (n + 1))ᶜ := hCB.trans Set.inter_subset_right
      constructor
      · exact (le_div_iff₀ hμr).mpr (hA'_pos n C hC hsub_n)
      · exact (div_le_iff₀ hμr).mpr (hA'_neg (n + 1) C hC hsub_succ)
    have hne : (ratioSet μ ν (cell (some n))).Nonempty :=
      (ratioSet_nonempty_iff (hcell_meas (some n))).mpr hBpos
    have hbdd : BddAbove (ratioSet μ ν (cell (some n))) :=
      ⟨c (n + 1), fun r hr ↦ (hmem_bounds r hr).2⟩
    have hinf_ge : c n ≤ sInf (ratioSet μ ν (cell (some n))) :=
      le_csInf hne fun r hr ↦ (hmem_bounds r hr).1
    have hsup_le : sSup (ratioSet μ ν (cell (some n))) ≤ c (n + 1) :=
      csSup_le hne fun r hr ↦ (hmem_bounds r hr).2
    have hsup_nonneg : 0 ≤ sSup (ratioSet μ ν (cell (some n))) := by
      obtain ⟨r, hr⟩ := hne
      exact (nonneg_of_mem_ratioSet hr).trans (le_csSup hbdd hr)
    have hinf_le_sup :
        sInf (ratioSet μ ν (cell (some n))) ≤ sSup (ratioSet μ ν (cell (some n))) := by
      obtain ⟨r, hr⟩ := hne
      exact (csInf_le (bddBelow_ratioSet μ ν (cell (some n))) hr).trans (le_csSup hbdd hr)
    set k : ℝ := ((n + 1 : ℕ) : ℝ)
    have hk_pos : 0 < k := by dsimp only [k]; positivity
    have hk_ge1 : 1 ≤ k := by
      dsimp only [k]
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    have hk1_eq : ((n + 1 + 1 : ℕ) : ℝ) = k + 1 := by push_cast [k]; ring
    have hdiff_log : c (n + 1) - c n ≤ ε / k := by
      have hlog_sub : Real.log (k + 1) - Real.log k = Real.log (1 + 1 / k) := by
        rw [← Real.log_div (by positivity) (ne_of_gt hk_pos)]
        congr 1
        field_simp [ne_of_gt hk_pos]
      have hlog_le : Real.log (1 + 1 / k) ≤ 1 / k := by
        have h := Real.log_le_sub_one_of_pos (x := 1 + 1 / k) (by positivity)
        linarith
      calc
        c (n + 1) - c n = ε * (Real.log (k + 1) - Real.log k) := by
          simp only [c, hk1_eq]; ring
        _ = ε * Real.log (1 + 1 / k) := by rw [hlog_sub]
        _ ≤ ε * (1 / k) := mul_le_mul_of_nonneg_left hlog_le (le_of_lt hε)
        _ = ε / k := by ring
    have hdiff_le_eps : c (n + 1) - c n ≤ ε := by
      calc
        c (n + 1) - c n ≤ ε / k := hdiff_log
        _ ≤ ε / 1 := div_le_div_of_nonneg_left (le_of_lt hε) zero_lt_one hk_ge1
        _ = ε := div_one ε
    have hcn1_le : c (n + 1) ≤ ε * k := by
      have hlog_k1 : Real.log (k + 1) ≤ k := by
        have h := Real.log_le_sub_one_of_pos (x := k + 1) (by positivity)
        linarith
      simpa only [c, hk1_eq] using mul_le_mul_of_nonneg_left hlog_k1 (le_of_lt hε)
    refine ⟨hbdd, by linarith, ?_⟩
    calc
      (sSup (ratioSet μ ν (cell (some n))) - sInf (ratioSet μ ν (cell (some n)))) *
          sSup (ratioSet μ ν (cell (some n)))
        ≤ (c (n + 1) - c n) * c (n + 1) :=
          mul_le_mul (by linarith) hsup_le hsup_nonneg (by linarith)
      _ ≤ (ε / k) * (ε * k) :=
          mul_le_mul hdiff_log hcn1_le (hc_nonneg (n + 1)) (by positivity)
      _ = ε ^ 2 := by field_simp [ne_of_gt hk_pos]

end Lemma2

section Approximants

variable {X : Type*} [MeasurableSpace X]

/-- The upper Radon–Nikodym step approximant `(dν/dμ)_D^+` (equation `eq:fm`, line 503 of
`arXiv:2309.06913`), taking values in `ℝ≥0∞`. -/
noncomputable def upperApprox (μ ν : Measure X) (D : CountableMeasurablePartition X) (s : X) :
    ℝ≥0∞ :=
  ∑' B : {B // B ∈ D.cells ∧ 0 < μ B}, Set.indicator B.1 (fun _ ↦ upperCell μ ν B.1) s

/-- The lower Radon–Nikodym step approximant `(dν/dμ)_D^-` (equation `eq:fm`, line 504 of
`arXiv:2309.06913`), taking values in `ℝ≥0∞`. -/
noncomputable def lowerApprox (μ ν : Measure X) (D : CountableMeasurablePartition X) (s : X) :
    ℝ≥0∞ :=
  ∑' B : {B // B ∈ D.cells ∧ 0 < μ B}, Set.indicator B.1 (fun _ ↦ lowerCell μ ν B.1) s

/-- Evaluation of `upperApprox` on a positive-measure cell `B ∈ D`. -/
theorem upperApprox_of_mem {μ ν : Measure X} {D : CountableMeasurablePartition X}
    {B : Set X} (hB : B ∈ D.cells) (hpos : 0 < μ B) {s : X} (hs : s ∈ B) :
    upperApprox μ ν D s = upperCell μ ν B := by
  unfold upperApprox
  rw [tsum_eq_single (⟨B, hB, hpos⟩ : {B // B ∈ D.cells ∧ 0 < μ B})]
  · simp [hs]
  · rintro ⟨B', hB', hpos'⟩ hne
    have hval : B' ≠ B := fun h ↦ hne (Subtype.ext h)
    have hnot : s ∉ B' := fun hs' ↦
      Set.disjoint_left.mp (D.pairwiseDisjoint hB' hB hval) hs' hs
    simp [hnot]

/-- Evaluation of `lowerApprox` on a positive-measure cell `B ∈ D`. -/
theorem lowerApprox_of_mem {μ ν : Measure X} {D : CountableMeasurablePartition X}
    {B : Set X} (hB : B ∈ D.cells) (hpos : 0 < μ B) {s : X} (hs : s ∈ B) :
    lowerApprox μ ν D s = lowerCell μ ν B := by
  unfold lowerApprox
  rw [tsum_eq_single (⟨B, hB, hpos⟩ : {B // B ∈ D.cells ∧ 0 < μ B})]
  · simp [hs]
  · rintro ⟨B', hB', hpos'⟩ hne
    have hval : B' ≠ B := fun h ↦ hne (Subtype.ext h)
    have hnot : s ∉ B' := fun hs' ↦
      Set.disjoint_left.mp (D.pairwiseDisjoint hB' hB hval) hs' hs
    simp [hnot]

/-- `upperApprox` vanishes outside `D.posUnion μ` (Section 5, line 507 of `arXiv:2309.06913`). -/
theorem upperApprox_of_notMem_posUnion {μ ν : Measure X} {D : CountableMeasurablePartition X}
    {s : X} (hs : s ∉ D.posUnion μ) :
    upperApprox μ ν D s = 0 := by
  unfold upperApprox
  refine tsum_eq_zero_iff.mpr fun B ↦ ?_
  have hnot : s ∉ B.1 := fun hsB ↦
    hs (CountableMeasurablePartition.mem_posUnion_iff.mpr ⟨B.1, B.2.1, B.2.2, hsB⟩)
  simp [hnot]

/-- `lowerApprox` vanishes outside `D.posUnion μ` (Section 5, line 507 of `arXiv:2309.06913`). -/
theorem lowerApprox_of_notMem_posUnion {μ ν : Measure X} {D : CountableMeasurablePartition X}
    {s : X} (hs : s ∉ D.posUnion μ) :
    lowerApprox μ ν D s = 0 := by
  unfold lowerApprox
  refine tsum_eq_zero_iff.mpr fun B ↦ ?_
  have hnot : s ∉ B.1 := fun hsB ↦
    hs (CountableMeasurablePartition.mem_posUnion_iff.mpr ⟨B.1, B.2.1, B.2.2, hsB⟩)
  simp [hnot]

/-- `upperApprox μ ν D` is measurable. -/
@[fun_prop]
theorem measurable_upperApprox (μ ν : Measure X) (D : CountableMeasurablePartition X) :
    Measurable (upperApprox μ ν D) := by
  have : Countable {B // B ∈ D.cells ∧ 0 < μ B} :=
    (D.countable.mono (s₁ := {B | B ∈ D.cells ∧ 0 < μ B}) fun _ h ↦ h.1).to_subtype
  have hEq : upperApprox μ ν D =
      fun s ↦ ⨆ t : Finset {B // B ∈ D.cells ∧ 0 < μ B},
        ∑ B ∈ t, Set.indicator B.1 (fun _ ↦ upperCell μ ν B.1) s := by
    funext s
    exact tsum_eq_iSup_sum
  rw [hEq]
  exact Measurable.iSup fun t ↦ Finset.measurable_sum t fun B _ ↦
    measurable_const.indicator (D.measurable B.1 B.2.1)

/-- `lowerApprox μ ν D` is measurable. -/
@[fun_prop]
theorem measurable_lowerApprox (μ ν : Measure X) (D : CountableMeasurablePartition X) :
    Measurable (lowerApprox μ ν D) := by
  have : Countable {B // B ∈ D.cells ∧ 0 < μ B} :=
    (D.countable.mono (s₁ := {B | B ∈ D.cells ∧ 0 < μ B}) fun _ h ↦ h.1).to_subtype
  have hEq : lowerApprox μ ν D =
      fun s ↦ ⨆ t : Finset {B // B ∈ D.cells ∧ 0 < μ B},
        ∑ B ∈ t, Set.indicator B.1 (fun _ ↦ lowerCell μ ν B.1) s := by
    funext s
    exact tsum_eq_iSup_sum
  rw [hEq]
  exact Measurable.iSup fun t ↦ Finset.measurable_sum t fun B _ ↦
    measurable_const.indicator (D.measurable B.1 B.2.1)

/-- `lowerApprox μ ν D ≤ upperApprox μ ν D` pointwise everywhere. -/
theorem lowerApprox_le_upperApprox (μ ν : Measure X) (D : CountableMeasurablePartition X) (s : X) :
    lowerApprox μ ν D s ≤ upperApprox μ ν D s := by
  by_cases hs : s ∈ D.posUnion μ
  · obtain ⟨B, hB, hpos, hsB⟩ := CountableMeasurablePartition.mem_posUnion_iff.mp hs
    rw [lowerApprox_of_mem hB hpos hsB, upperApprox_of_mem hB hpos hsB]
    exact lowerCell_le_upperCell (D.measurable B hB) hpos
  · rw [lowerApprox_of_notMem_posUnion hs, upperApprox_of_notMem_posUnion hs]

/-- `upperApprox` is antitone under refinement everywhere on `X` (Section 5, line 551 of
`arXiv:2309.06913`). -/
theorem upperApprox_antitone (μ ν : Measure X) {D₁ D₂ : CountableMeasurablePartition X}
    (hle : D₁ ≤ D₂) (s : X) :
    upperApprox μ ν D₂ s ≤ upperApprox μ ν D₁ s := by
  by_cases hs : s ∈ D₂.posUnion μ
  · obtain ⟨B₂, hB₂, hpos₂, hsB₂⟩ := CountableMeasurablePartition.mem_posUnion_iff.mp hs
    obtain ⟨B₁, hB₁, hsub⟩ := hle B₂ hB₂
    have hpos₁ : 0 < μ B₁ := lt_of_lt_of_le hpos₂ (measure_mono hsub)
    rw [upperApprox_of_mem hB₂ hpos₂ hsB₂, upperApprox_of_mem hB₁ hpos₁ (hsub hsB₂)]
    exact upperCell_mono hsub
  · rw [upperApprox_of_notMem_posUnion hs]
    exact bot_le

/-- `lowerApprox` is monotone under refinement on `D₂.posUnion μ` (Section 5, line 551 of
`arXiv:2309.06913`). -/
theorem lowerApprox_mono_on (μ ν : Measure X) {D₁ D₂ : CountableMeasurablePartition X}
    (hle : D₁ ≤ D₂) {s : X} (hs : s ∈ D₂.posUnion μ) :
    lowerApprox μ ν D₁ s ≤ lowerApprox μ ν D₂ s := by
  obtain ⟨B₂, hB₂, hpos₂, hsB₂⟩ := CountableMeasurablePartition.mem_posUnion_iff.mp hs
  obtain ⟨B₁, hB₁, hsub⟩ := hle B₂ hB₂
  have hpos₁ : 0 < μ B₁ := lt_of_lt_of_le hpos₂ (measure_mono hsub)
  rw [lowerApprox_of_mem hB₂ hpos₂ hsB₂, lowerApprox_of_mem hB₁ hpos₁ (hsub hsB₂)]
  exact lowerCell_anti hsub

/-- When `HasApproxBounds μ ν ε D`, `upperApprox μ ν D s < ⊤` everywhere. -/
theorem upperApprox_lt_top_of_hasApproxBounds {μ ν : Measure X}
    [IsFiniteMeasure ν] {ε : ℝ} {D : CountableMeasurablePartition X}
    (hD : HasApproxBounds μ ν ε D) (s : X) :
    upperApprox μ ν D s < ⊤ := by
  by_cases hs : s ∈ D.posUnion μ
  · obtain ⟨B, hB, hpos, hsB⟩ := CountableMeasurablePartition.mem_posUnion_iff.mp hs
    rw [upperApprox_of_mem hB hpos hsB]
    exact bddAbove_ratioSet_iff_upperCell_lt_top.mp (hD B hB hpos).1
  · rw [upperApprox_of_notMem_posUnion hs]
    exact ENNReal.zero_lt_top

/-- `lowerApprox μ ν D s < ⊤` everywhere for finite `ν`. -/
theorem lowerApprox_lt_top (μ ν : Measure X) [IsFiniteMeasure ν]
    (D : CountableMeasurablePartition X) (s : X) :
    lowerApprox μ ν D s < ⊤ := by
  by_cases hs : s ∈ D.posUnion μ
  · obtain ⟨B, hB, hpos, hsB⟩ := CountableMeasurablePartition.mem_posUnion_iff.mp hs
    rw [lowerApprox_of_mem hB hpos hsB]
    exact lowerCell_lt_top (D.measurable B hB) hpos
  · rw [lowerApprox_of_notMem_posUnion hs]
    exact ENNReal.zero_lt_top

/-- Pointwise oscillation bound `(dν/dμ)_D^+ - (dν/dμ)_D^- ≤ ε` everywhere on `X` when
`HasApproxBounds μ ν ε D` (Section 5, lines 510–511 of `arXiv:2309.06913`). -/
theorem upperApprox_sub_lowerApprox_le {μ ν : Measure X} [IsFiniteMeasure ν]
    {ε : ℝ} (hε : 0 ≤ ε) {D : CountableMeasurablePartition X} (hD : HasApproxBounds μ ν ε D)
    (s : X) :
    (upperApprox μ ν D s).toReal - (lowerApprox μ ν D s).toReal ≤ ε := by
  by_cases hs : s ∈ D.posUnion μ
  · obtain ⟨B, hB, hpos, hsB⟩ := CountableMeasurablePartition.mem_posUnion_iff.mp hs
    have hlt : upperCell μ ν B < ⊤ := bddAbove_ratioSet_iff_upperCell_lt_top.mp (hD B hB hpos).1
    rw [upperApprox_of_mem hB hpos hsB, lowerApprox_of_mem hB hpos hsB,
      ← sSup_ratioSet_eq_toReal_upperCell (D.measurable B hB) hpos hlt,
      ← sInf_ratioSet_eq_toReal_lowerCell (D.measurable B hB) hpos]
    exact (hD B hB hpos).2.1
  · rw [upperApprox_of_notMem_posUnion hs, lowerApprox_of_notMem_posUnion hs]
    simpa using hε

/-- `ℝ≥0∞` form of the oscillation bound: `upperApprox μ ν D s ≤ lowerApprox μ ν D s + ofReal ε`. -/
theorem upperApprox_le_lowerApprox_add {μ ν : Measure X} [IsFiniteMeasure ν]
    {ε : ℝ} (hε : 0 ≤ ε) {D : CountableMeasurablePartition X} (hD : HasApproxBounds μ ν ε D)
    (s : X) :
    upperApprox μ ν D s ≤ lowerApprox μ ν D s + ENNReal.ofReal ε := by
  have hltU := upperApprox_lt_top_of_hasApproxBounds hD s
  have hltL := lowerApprox_lt_top μ ν D s
  rw [← ENNReal.ofReal_toReal (ne_of_lt hltU), ← ENNReal.ofReal_toReal (ne_of_lt hltL),
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg hε]
  exact ENNReal.ofReal_le_ofReal (by linarith [upperApprox_sub_lowerApprox_le hε hD s])

/-- Integral formula for `upperApprox` (equation `eq:supit`, line 568 of `arXiv:2309.06913`):
`∫⁻ s in A, upperApprox μ ν D s ∂μ = ∑' B, upperCell μ ν B * μ (A ∩ B)`. -/
theorem setLIntegral_upperApprox (μ ν : Measure X) (D : CountableMeasurablePartition X)
    (A : Set X) :
    ∫⁻ s in A, upperApprox μ ν D s ∂μ =
      ∑' B : {B // B ∈ D.cells ∧ 0 < μ B}, upperCell μ ν B.1 * μ (A ∩ B.1) := by
  have : Countable {B // B ∈ D.cells ∧ 0 < μ B} :=
    (D.countable.mono (s₁ := {B | B ∈ D.cells ∧ 0 < μ B}) fun _ h ↦ h.1).to_subtype
  let g : {B // B ∈ D.cells ∧ 0 < μ B} → X → ℝ≥0∞ :=
    fun B s ↦ Set.indicator B.1 (fun _ ↦ upperCell μ ν B.1) s
  have hg : ∀ B, AEMeasurable (g B) (μ.restrict A) := fun B ↦
    (measurable_const.indicator (D.measurable B.1 B.2.1)).aemeasurable
  change ∫⁻ s in A, ∑' B, g B s ∂μ = _
  rw [lintegral_tsum hg]
  refine tsum_congr fun B ↦ ?_
  dsimp only [g]
  rw [lintegral_indicator (D.measurable B.1 B.2.1), lintegral_const,
    Measure.restrict_restrict (D.measurable B.1 B.2.1), Measure.restrict_apply_univ,
    Set.inter_comm]

/-- Integral formula for `lowerApprox` (line 584 of `arXiv:2309.06913`):
`∫⁻ s in A, lowerApprox μ ν D s ∂μ = ∑' B, lowerCell μ ν B * μ (A ∩ B)`. -/
theorem setLIntegral_lowerApprox (μ ν : Measure X) (D : CountableMeasurablePartition X)
    (A : Set X) :
    ∫⁻ s in A, lowerApprox μ ν D s ∂μ =
      ∑' B : {B // B ∈ D.cells ∧ 0 < μ B}, lowerCell μ ν B.1 * μ (A ∩ B.1) := by
  have : Countable {B // B ∈ D.cells ∧ 0 < μ B} :=
    (D.countable.mono (s₁ := {B | B ∈ D.cells ∧ 0 < μ B}) fun _ h ↦ h.1).to_subtype
  let g : {B // B ∈ D.cells ∧ 0 < μ B} → X → ℝ≥0∞ :=
    fun B s ↦ Set.indicator B.1 (fun _ ↦ lowerCell μ ν B.1) s
  have hg : ∀ B, AEMeasurable (g B) (μ.restrict A) := fun B ↦
    (measurable_const.indicator (D.measurable B.1 B.2.1)).aemeasurable
  change ∫⁻ s in A, ∑' B, g B s ∂μ = _
  rw [lintegral_tsum hg]
  refine tsum_congr fun B ↦ ?_
  dsimp only [g]
  rw [lintegral_indicator (D.measurable B.1 B.2.1), lintegral_const,
    Measure.restrict_restrict (D.measurable B.1 B.2.1), Measure.restrict_apply_univ,
    Set.inter_comm]

/-- Any `ℝ≥0∞`-valued nonnegative measurable function `f` whose integral over every measurable set
`C` is at most `ν C` satisfies `f ≤ᵐ[μ] upperApprox μ ν D`. -/
theorem ae_le_upperApprox_of_setLIntegral_le {μ ν : Measure X} [IsFiniteMeasure μ]
    (D : CountableMeasurablePartition X) {f : X → ℝ≥0∞} (hf : Measurable f)
    (hle : ∀ C : Set X, MeasurableSet C → ∫⁻ s in C, f s ∂μ ≤ ν C) :
    f ≤ᵐ[μ] upperApprox μ ν D := by
  have : Countable {B // B ∈ D.cells ∧ 0 < μ B} :=
    (D.countable.mono (s₁ := {B | B ∈ D.cells ∧ 0 < μ B}) fun _ h ↦ h.1).to_subtype
  have hbad : ∀ B : {B // B ∈ D.cells ∧ 0 < μ B},
      μ {s ∈ B.1 | upperCell μ ν B.1 < f s} = 0 := by
    intro B
    set M := upperCell μ ν B.1
    set E := {s ∈ B.1 | M < f s}
    have hE : MeasurableSet E :=
      (D.measurable B.1 B.2.1).inter (measurableSet_lt measurable_const hf)
    by_contra hEne
    have hEpos : 0 < μ E := pos_iff_ne_zero.mpr hEne
    by_cases hMtop : M = ⊤
    · have hEempty : E = ∅ := by
        ext s
        simp [E, hMtop]
      exact hEne (by rw [hEempty, measure_empty])
    · have hM_lt : M * μ E < ∫⁻ s in E, f s ∂μ := by
        have hM_fin : M * μ E ≠ ⊤ := ENNReal.mul_ne_top hMtop (measure_ne_top μ E)
        have hsplit : ∫⁻ s in E, f s ∂μ = M * μ E + ∫⁻ s in E, (f s - M) ∂μ := by
          rw [← setLIntegral_const, ← lintegral_add_left measurable_const]
          refine setLIntegral_congr_fun hE fun s hs ↦ (add_tsub_cancel_of_le (le_of_lt hs.2)).symm
        rw [hsplit]
        have hdiff_pos : 0 < ∫⁻ s in E, (f s - M) ∂μ := by
          by_contra h0
          have hzero : ∫⁻ s in E, (f s - M) ∂μ = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
          have hsub_meas : Measurable (fun s ↦ f s - M) := hf.sub measurable_const
          rw [lintegral_eq_zero_iff hsub_meas] at hzero
          have hfalse : ∀ᵐ s ∂(μ.restrict E), False := by
            filter_upwards [hzero, ae_restrict_mem hE] with s hs0 hsE
            have : 0 < f s - M := tsub_pos_iff_lt.mpr hsE.2
            exact (ne_of_gt this) hs0
          rw [ae_iff] at hfalse
          have hE0 : μ E = 0 := by
            simpa only [not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ]
              using hfalse
          exact hEne hE0
        exact ENNReal.lt_add_right hM_fin (ne_of_gt hdiff_pos)
      have hνE : M * μ E < ν E := lt_of_lt_of_le hM_lt (hle E hE)
      have hdiv : M < ν E / μ E := by
        rw [ENNReal.lt_div_iff_mul_lt (Or.inl (ne_of_gt hEpos)) (Or.inl (measure_ne_top μ E))]
        exact hνE
      have hleM : ν E / μ E ≤ M :=
        le_iSup₂_of_le E hE (le_iSup₂_of_le (fun _ h ↦ h.1) hEpos le_rfl)
      exact (not_lt_of_ge hleM) hdiv
  have hcompl : μ (D.posUnion μ)ᶜ = 0 := D.measure_posUnion_compl μ
  have hunion : μ ((D.posUnion μ)ᶜ ∪ ⋃ B : {B // B ∈ D.cells ∧ 0 < μ B},
      {s ∈ B.1 | upperCell μ ν B.1 < f s}) = 0 :=
    measure_union_null hcompl (measure_iUnion_null hbad)
  rw [Filter.EventuallyLE, ae_iff]
  refine measure_mono_null ?_ hunion
  intro s hs
  simp only [Set.mem_ofPred_eq] at hs
  by_cases hpos : s ∈ D.posUnion μ
  · obtain ⟨B, hB, hBpos, hsB⟩ := CountableMeasurablePartition.mem_posUnion_iff.mp hpos
    refine Or.inr (Set.mem_iUnion.mpr ⟨⟨B, hB, hBpos⟩, hsB, ?_⟩)
    rw [upperApprox_of_mem hB hBpos hsB] at hs
    exact not_le.mp hs
  · exact Or.inl hpos

/-- Any `ℝ≥0∞`-valued measurable function `f` whose integral over measurable subsets of a
full-`μ`-measure set `F` equals `ν` satisfies `lowerApprox μ ν D ≤ᵐ[μ] f`. -/
theorem lowerApprox_ae_le_of_setLIntegral_eq_on {μ ν : Measure X} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (D : CountableMeasurablePartition X) {F : Set X} (hF : MeasurableSet F)
    (hFc : μ Fᶜ = 0) {f : X → ℝ≥0∞} (hf : Measurable f)
    (heq : ∀ C : Set X, MeasurableSet C → C ⊆ F → ∫⁻ s in C, f s ∂μ = ν C) :
    lowerApprox μ ν D ≤ᵐ[μ] f := by
  have : Countable {B // B ∈ D.cells ∧ 0 < μ B} :=
    (D.countable.mono (s₁ := {B | B ∈ D.cells ∧ 0 < μ B}) fun _ h ↦ h.1).to_subtype
  have hbad : ∀ B : {B // B ∈ D.cells ∧ 0 < μ B},
      μ {s ∈ B.1 ∩ F | f s < lowerCell μ ν B.1} = 0 := by
    intro B
    set m := lowerCell μ ν B.1
    set E := {s ∈ B.1 ∩ F | f s < m}
    have hE : MeasurableSet E :=
      ((D.measurable B.1 B.2.1).inter hF).inter (measurableSet_lt hf measurable_const)
    by_contra hEne
    have hEpos : 0 < μ E := pos_iff_ne_zero.mpr hEne
    have hm_lt : m < ⊤ := lowerCell_lt_top (D.measurable B.1 B.2.1) B.2.2
    have hint_lt : ∫⁻ s in E, f s ∂μ < m * μ E := by
      have hf_fin : ∫⁻ s in E, f s ∂μ ≠ ⊤ := by
        rw [heq E hE (fun _ h ↦ h.1.2)]
        exact measure_ne_top ν E
      have hsplit : m * μ E = (∫⁻ s in E, f s ∂μ) + ∫⁻ s in E, (m - f s) ∂μ := by
        rw [← setLIntegral_const, ← lintegral_add_left hf]
        refine setLIntegral_congr_fun hE fun s hs ↦ (add_tsub_cancel_of_le (le_of_lt hs.2)).symm
      rw [hsplit]
      have hdiff_pos : 0 < ∫⁻ s in E, (m - f s) ∂μ := by
        by_contra h0
        have hzero : ∫⁻ s in E, (m - f s) ∂μ = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
        have hsub_meas : Measurable (fun s ↦ m - f s) := measurable_const.sub hf
        rw [lintegral_eq_zero_iff hsub_meas] at hzero
        have hfalse : ∀ᵐ s ∂(μ.restrict E), False := by
          filter_upwards [hzero, ae_restrict_mem hE] with s hs0 hsE
          have : 0 < m - f s := tsub_pos_iff_lt.mpr hsE.2
          exact (ne_of_gt this) hs0
        rw [ae_iff] at hfalse
        have hE0 : μ E = 0 := by
          simpa only [not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] using hfalse
        exact hEne hE0
      exact ENNReal.lt_add_right hf_fin (ne_of_gt hdiff_pos)
    rw [heq E hE (fun _ h ↦ h.1.2)] at hint_lt
    have hdiv : ν E / μ E < m := by
      rw [ENNReal.div_lt_iff (Or.inl (ne_of_gt hEpos)) (Or.inl (measure_ne_top μ E))]
      exact hint_lt
    have hm_le : m ≤ ν E / μ E :=
      iInf₂_le_of_le E hE (iInf₂_le_of_le (fun _ h ↦ h.1.1) hEpos le_rfl)
    exact (not_lt_of_ge hm_le) hdiv
  have hunion : μ (Fᶜ ∪ (D.posUnion μ)ᶜ ∪ ⋃ B : {B // B ∈ D.cells ∧ 0 < μ B},
      {s ∈ B.1 ∩ F | f s < lowerCell μ ν B.1}) = 0 :=
    measure_union_null (measure_union_null hFc (D.measure_posUnion_compl μ))
      (measure_iUnion_null hbad)
  rw [Filter.EventuallyLE, ae_iff]
  refine measure_mono_null ?_ hunion
  intro s hs
  simp only [Set.mem_ofPred_eq] at hs
  by_cases hsF : s ∈ F
  · by_cases hpos : s ∈ D.posUnion μ
    · obtain ⟨B, hB, hBpos, hsB⟩ := CountableMeasurablePartition.mem_posUnion_iff.mp hpos
      refine Or.inr (Set.mem_iUnion.mpr ⟨⟨B, hB, hBpos⟩, ⟨hsB, hsF⟩, ?_⟩)
      rw [lowerApprox_of_mem hB hBpos hsB] at hs
      exact not_le.mp hs
    · exact Or.inl (Or.inr hpos)
  · exact Or.inl (Or.inl hsF)

/-- Mathlib's Radon–Nikodym derivative `ν.rnDeriv μ` is bounded above `μ`-a.e. by
`upperApprox μ ν D`. -/
theorem rnDeriv_ae_le_upperApprox (μ ν : Measure X) [IsFiniteMeasure μ]
    (D : CountableMeasurablePartition X) :
    ν.rnDeriv μ ≤ᵐ[μ] upperApprox μ ν D := by
  refine ae_le_upperApprox_of_setLIntegral_le D (Measure.measurable_rnDeriv ν μ) fun C hC ↦ ?_
  calc
    ∫⁻ s in C, ν.rnDeriv μ s ∂μ = (μ.withDensity (ν.rnDeriv μ)) C :=
      (withDensity_apply _ hC).symm
    _ ≤ ν C := Measure.withDensity_rnDeriv_le ν μ C

/-- Mathlib's Radon–Nikodym derivative `ν.rnDeriv μ` is bounded below `μ`-a.e. by
`lowerApprox μ ν D`. -/
theorem lowerApprox_ae_le_rnDeriv (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (D : CountableMeasurablePartition X) :
    lowerApprox μ ν D ≤ᵐ[μ] ν.rnDeriv μ := by
  have hsing : ν.singularPart μ ⟂ₘ μ := Measure.mutuallySingular_singularPart ν μ
  set S := hsing.nullSet
  have hS : MeasurableSet S := hsing.measurableSet_nullSet
  refine lowerApprox_ae_le_of_setLIntegral_eq_on D hS hsing.measure_compl_nullSet
    (Measure.measurable_rnDeriv ν μ) fun C hC hCS ↦ ?_
  have hsingC : ν.singularPart μ C = 0 := measure_mono_null hCS hsing.measure_nullSet
  have hdecomp : ν C = ν.singularPart μ C + μ.withDensity (ν.rnDeriv μ) C := by
    have := congrArg (fun m ↦ m C) (Measure.haveLebesgueDecomposition_add ν μ)
    simpa only [add_apply] using this
  rw [hdecomp, hsingC, zero_add, withDensity_apply _ hC]

end Approximants

section Theorem1

variable {X : Type*} [MeasurableSpace X]

/-- Theorem 1 (`thm:LRN`, Lebesgue–Radon–Nikodym theorem with uniform approximation,
lines 516–536 of `arXiv:2309.06913`): for finite measures `ν` and `μ` on `(X, 𝒜)`, there exist
finite measures `ν₀, ν₁`, a measurable set `F`, a measurable nonnegative real-valued function `f`,
and a monotone chain of countable measurable partitions `D : ℕ → CountableMeasurablePartition X`
satisfying:
(i) Lebesgue decomposition: `ν = ν₀ + ν₁`, `ν₀ ≪ μ`, `ν₁ F = 0`, `μ Fᶜ = 0`;
(ii) Radon–Nikodym representation: `f s = 0` for `s ∉ F` and `∫ s in A, f s ∂μ = ν₀.real A`
     (and `∫⁻ s in A, ENNReal.ofReal (f s) ∂μ = ν₀ A`) for all measurable `A`;
(iii) Uniform approximation: `(dν/dμ)_n^-` is monotone nondecreasing on `F`, `(dν/dμ)_n^+` is
     monotone nonincreasing everywhere, and both sequences converge pointwise everywhere to `f`
     and converge uniformly on `F` to `f`. -/
theorem lebesgue_radon_nikodym_approx (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ∃ (ν₀ ν₁ : Measure X) (F : Set X) (f : X → ℝ) (D : ℕ → CountableMeasurablePartition X),
      IsFiniteMeasure ν₀ ∧ IsFiniteMeasure ν₁ ∧ MeasurableSet F ∧ Measurable f ∧
      (∀ s, 0 ≤ f s) ∧ Monotone D ∧
      -- (i) Lebesgue decomposition
      (ν = ν₀ + ν₁ ∧ ν₀ ≪ μ ∧ ν₁ F = 0 ∧ μ Fᶜ = 0) ∧
      -- (ii) Radon–Nikodym theorem
      ((∀ s, s ∉ F → f s = 0) ∧
        (∀ A : Set X, MeasurableSet A → ∫ s in A, f s ∂μ = ν₀.real A) ∧
        (∀ A : Set X, MeasurableSet A → ∫⁻ s in A, ENNReal.ofReal (f s) ∂μ = ν₀ A)) ∧
      -- (iii) Uniform approximation
      ((∀ s ∈ F, Monotone (fun n ↦ (lowerApprox μ ν (D n) s).toReal)) ∧
        (∀ s : X, Antitone (fun n ↦ (upperApprox μ ν (D n) s).toReal)) ∧
        (∀ s : X, Tendsto (fun n ↦ (lowerApprox μ ν (D n) s).toReal) atTop (𝓝 (f s))) ∧
        (∀ s : X, Tendsto (fun n ↦ (upperApprox μ ν (D n) s).toReal) atTop (𝓝 (f s))) ∧
        TendstoUniformlyOn (fun n s ↦ (lowerApprox μ ν (D n) s).toReal) f atTop F ∧
        TendstoUniformlyOn (fun n s ↦ (upperApprox μ ν (D n) s).toReal) f atTop F) := by
  classical
  -- Step 1: Build a monotone chain `D` where `D n` satisfies `HasApproxBounds μ ν (1 / (n + 1))`.
  have hP : ∀ n : ℕ, ∃ P : CountableMeasurablePartition X,
      HasApproxBounds μ ν (1 / (n + 1 : ℝ)) P :=
    fun n ↦ exists_partition_hasApproxBounds μ ν (by positivity)
  choose P hP_bounds using hP
  let D : ℕ → CountableMeasurablePartition X := Nat.rec (P 0) (fun n acc ↦ acc ⊔ P (n + 1))
  have hD_mono : Monotone D := monotone_nat_of_le_succ fun n ↦ le_sup_left
  have hP_le_D : ∀ n, P n ≤ D n := by
    intro n
    cases n with
    | zero => exact le_rfl
    | succ k => exact le_sup_right
  have hD_bounds : ∀ n : ℕ, HasApproxBounds μ ν (1 / (n + 1 : ℝ)) (D n) :=
    fun n ↦ (hP_bounds n).mono_le (hP_le_D n)
  -- Step 2: Define `F = ⋂ n, (D n).posUnion μ`, `ν₀ = ν.restrict F`, `ν₁ = ν.restrict Fᶜ`,
  -- and `f s = (⨅ n, upperApprox μ ν (D n) s).toReal`.
  let F : Set X := ⋂ n, (D n).posUnion μ
  have hF_meas : MeasurableSet F := MeasurableSet.iInter fun n ↦ (D n).measurableSet_posUnion μ
  have hFc_null : μ Fᶜ = 0 := by
    rw [Set.compl_iInter]
    exact measure_iUnion_null fun n ↦ (D n).measure_posUnion_compl μ
  let ν₀ : Measure X := ν.restrict F
  let ν₁ : Measure X := ν.restrict Fᶜ
  let u : ℕ → X → ℝ := fun n s ↦ (upperApprox μ ν (D n) s).toReal
  let l : ℕ → X → ℝ := fun n s ↦ (lowerApprox μ ν (D n) s).toReal
  let fE : X → ℝ≥0∞ := fun s ↦ ⨅ n, upperApprox μ ν (D n) s
  let f : X → ℝ := fun s ↦ (fE s).toReal
  have hu_lt_top : ∀ n s, upperApprox μ ν (D n) s < ⊤ :=
    fun n s ↦ upperApprox_lt_top_of_hasApproxBounds (hD_bounds n) s
  have hl_lt_top : ∀ n s, lowerApprox μ ν (D n) s < ⊤ :=
    fun n s ↦ lowerApprox_lt_top μ ν (D n) s
  have hfE_lt_top : ∀ s, fE s < ⊤ := fun s ↦ lt_of_le_of_lt (iInf_le _ 0) (hu_lt_top 0 s)
  have hf_meas : Measurable f :=
    (Measurable.iInf fun n ↦ measurable_upperApprox μ ν (D n)).ennreal_toReal
  have hf_nonneg : ∀ s, 0 ≤ f s := fun _ ↦ ENNReal.toReal_nonneg
  -- Step 3: Monotonicity and uniform/pointwise convergence (part (iii)).
  have hu_anti : ∀ s, Antitone (fun n ↦ u n s) := by
    intro s m n hmn
    exact ENNReal.toReal_mono (ne_of_lt (hu_lt_top m s))
      (upperApprox_antitone μ ν (hD_mono hmn) s)
  have hl_mono_on : ∀ s ∈ F, Monotone (fun n ↦ l n s) := by
    intro s hs m n hmn
    have hs_n : s ∈ (D n).posUnion μ := Set.mem_iInter.mp hs n
    exact ENNReal.toReal_mono (ne_of_lt (hl_lt_top n s))
      (lowerApprox_mono_on μ ν (hD_mono hmn) hs_n)
  have hl_le_u : ∀ n s, l n s ≤ u n s := fun n s ↦
    ENNReal.toReal_mono (ne_of_lt (hu_lt_top n s)) (lowerApprox_le_upperApprox μ ν (D n) s)
  have hu_sub_l : ∀ n s, u n s - l n s ≤ 1 / (n + 1 : ℝ) := fun n s ↦
    upperApprox_sub_lowerApprox_le (by positivity) (hD_bounds n) s
  have hf_le_u : ∀ n s, f s ≤ u n s := fun n s ↦
    ENNReal.toReal_mono (ne_of_lt (hu_lt_top n s)) (iInf_le _ n)
  have hl_le_f_on : ∀ n {s}, s ∈ F → l n s ≤ f s := by
    intro n s hs
    have hE_le : lowerApprox μ ν (D n) s ≤ fE s := by
      refine le_iInf fun m ↦ ?_
      rcases le_total n m with hnm | hmn
      · exact (lowerApprox_mono_on μ ν (hD_mono hnm) (Set.mem_iInter.mp hs m)).trans
          (lowerApprox_le_upperApprox μ ν (D m) s)
      · exact (lowerApprox_le_upperApprox μ ν (D n) s).trans
          (upperApprox_antitone μ ν (hD_mono hmn) s)
    exact ENNReal.toReal_mono (ne_of_lt (hfE_lt_top s)) hE_le
  have hf_outside : ∀ s, s ∉ F → f s = 0 := by
    intro s hs
    simp only [F, Set.mem_iInter, not_forall] at hs
    obtain ⟨N, hN⟩ := hs
    have hfE0 : fE s = 0 :=
      nonpos_iff_eq_zero.mp ((iInf_le _ N).trans (by rw [upperApprox_of_notMem_posUnion hN]))
    simp [f, hfE0]
  have hu_tendsto_on : TendstoUniformlyOn u f atTop F := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn s hs ↦ ?_⟩
    have hle1 : 1 / (n + 1 : ℝ) ≤ 1 / (N + 1 : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
    have hdiff : u n s - f s ≤ 1 / (n + 1 : ℝ) := by
      linarith [hl_le_f_on n hs, hu_sub_l n s]
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hf_le_u n s))]
    linarith
  have hl_tendsto_on : TendstoUniformlyOn l f atTop F := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn s hs ↦ ?_⟩
    have hle1 : 1 / (n + 1 : ℝ) ≤ 1 / (N + 1 : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
    have hdiff : f s - l n s ≤ 1 / (n + 1 : ℝ) := by
      linarith [hf_le_u n s, hu_sub_l n s]
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hl_le_f_on n hs))]
    linarith
  have hu_ptwise : ∀ s, Tendsto (fun n ↦ u n s) atTop (𝓝 (f s)) := by
    intro s
    by_cases hs : s ∈ F
    · exact hu_tendsto_on.tendsto_at hs
    · rw [hf_outside s hs]
      simp only [F, Set.mem_iInter, not_forall] at hs
      obtain ⟨N, hN⟩ := hs
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
      have hnot : s ∉ (D n).posUnion μ := fun h ↦ hN (CountableMeasurablePartition.posUnion_antitone
        μ (hD_mono hn) h)
      simp [u, upperApprox_of_notMem_posUnion hnot]
  have hl_ptwise : ∀ s, Tendsto (fun n ↦ l n s) atTop (𝓝 (f s)) := by
    intro s
    by_cases hs : s ∈ F
    · exact hl_tendsto_on.tendsto_at hs
    · rw [hf_outside s hs]
      simp only [F, Set.mem_iInter, not_forall] at hs
      obtain ⟨N, hN⟩ := hs
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
      have hnot : s ∉ (D n).posUnion μ := fun h ↦ hN (CountableMeasurablePartition.posUnion_antitone
        μ (hD_mono hn) h)
      simp [l, lowerApprox_of_notMem_posUnion hnot]
  -- Step 4: Lebesgue decomposition (part (i)): `ν₀ ≪ μ`.
  have hν_eq : ν = ν₀ + ν₁ := (Measure.restrict_add_restrict_compl hF_meas).symm
  have hν₁F : ν₁ F = 0 := by
    rw [Measure.restrict_apply hF_meas, Set.inter_compl_self, measure_empty]
  have hν₀_ac : ν₀ ≪ μ := by
    refine Measure.AbsolutelyContinuous.mk fun C hC hμC ↦ ?_
    rw [Measure.restrict_apply hC]
    set E := C ∩ F
    have hE : MeasurableSet E := hC.inter hF_meas
    have hμE : μ E = 0 := measure_mono_null Set.inter_subset_left hμC
    suffices hreal : ν.real E = 0 by
      exact (ENNReal.toReal_eq_zero_iff (ν E)).mp hreal |>.resolve_right (measure_ne_top ν E)
    refine le_antisymm ?_ ENNReal.toReal_nonneg
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    rw [zero_add]
    -- Choose `n` so `(1 / (n + 1)) * μ.real univ < δ`.
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < δ / (μ.real Set.univ + 1) by positivity)
    have hE_sub : E ⊆ (D n).posUnion μ :=
      Set.inter_subset_right.trans (Set.iInter_subset _ n)
    have hcell_bound : ∀ B : {B // B ∈ (D n).cells ∧ 0 < μ B},
        ν (E ∩ B.1) ≤ ENNReal.ofReal (1 / (n + 1 : ℝ)) * μ B.1 := by
      intro B
      have hBm : MeasurableSet B.1 := (D n).measurable B.1 B.2.1
      have hBpos : 0 < μ B.1 := B.2.2
      have hdiff_meas : MeasurableSet (B.1 \ E) := hBm.diff hE
      have hμ_diff : μ (B.1 \ E) = μ B.1 := measure_sdiff_null hμE
      have hdiff_pos : 0 < μ (B.1 \ E) := by rwa [hμ_diff]
      have hmem1 : ν.real B.1 / μ.real B.1 ∈ ratioSet μ ν B.1 :=
        ⟨B.1, hBm, Subset.rfl, hBpos, rfl⟩
      have hmem2 : ν.real (B.1 \ E) / μ.real (B.1 \ E) ∈ ratioSet μ ν B.1 :=
        ⟨B.1 \ E, hdiff_meas, Set.sdiff_subset, hdiff_pos, rfl⟩
      have hbdd : BddAbove (ratioSet μ ν B.1) := (hD_bounds n B.1 B.2.1 hBpos).1
      have hosc : sSup (ratioSet μ ν B.1) - sInf (ratioSet μ ν B.1) ≤ 1 / (n + 1 : ℝ) :=
        (hD_bounds n B.1 B.2.1 hBpos).2.1
      have h1 : ν.real B.1 / μ.real B.1 ≤ sSup (ratioSet μ ν B.1) := le_csSup hbdd hmem1
      have h2 : sInf (ratioSet μ ν B.1) ≤ ν.real (B.1 \ E) / μ.real (B.1 \ E) :=
        csInf_le (bddBelow_ratioSet μ ν B.1) hmem2
      have hμBr : 0 < μ.real B.1 := ENNReal.toReal_pos (ne_of_gt hBpos) (measure_ne_top μ B.1)
      have hμdiff_r : μ.real (B.1 \ E) = μ.real B.1 := congrArg ENNReal.toReal hμ_diff
      have hsplit_ν : ν B.1 = ν (E ∩ B.1) + ν (B.1 \ E) := by
        have hdisj : Disjoint (E ∩ B.1) (B.1 \ E) :=
          Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.1
        have hun : (E ∩ B.1) ∪ (B.1 \ E) = B.1 := by
          ext x; by_cases hx : x ∈ E <;> simp [hx]
        conv_lhs => rw [← hun]
        exact measure_union hdisj hdiff_meas
      have hsplit_r : ν.real B.1 = ν.real (E ∩ B.1) + ν.real (B.1 \ E) := by
        rw [Measure.real, Measure.real, Measure.real, hsplit_ν,
          ENNReal.toReal_add (measure_ne_top ν _) (measure_ne_top ν _)]
      have hsub_div : ν.real (E ∩ B.1) / μ.real B.1 ≤ 1 / (n + 1 : ℝ) := by
        have : ν.real B.1 / μ.real B.1 - ν.real (B.1 \ E) / μ.real B.1 ≤ 1 / (n + 1 : ℝ) := by
          rw [hμdiff_r] at h2
          linarith
        rwa [← sub_div, hsplit_r, add_sub_cancel_right] at this
      have hmul_r : ν.real (E ∩ B.1) ≤ (1 / (n + 1 : ℝ)) * μ.real B.1 :=
        (div_le_iff₀ hμBr).mp hsub_div
      rw [← ENNReal.ofReal_toReal (measure_ne_top ν (E ∩ B.1)),
        ← ENNReal.ofReal_toReal (measure_ne_top μ B.1),
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal hmul_r
    have hνE_le : ν E ≤ ENNReal.ofReal (1 / (n + 1 : ℝ)) * μ Set.univ := by
      have hsumE : ν E = ∑' B : {B // B ∈ (D n).cells ∧ 0 < μ B}, ν (E ∩ B.1) := by
        have hEq := CountableMeasurablePartition.tsum_measure_cells ν (D n) E
        have : Countable (D n).cells := (D n).countable.to_subtype
        let e : {B // B ∈ (D n).cells ∧ 0 < μ B} ≃ {B : (D n).cells // 0 < μ B.1} :=
          { toFun := fun B ↦ ⟨⟨B.1, B.2.1⟩, B.2.2⟩
            invFun := fun B ↦ ⟨B.1.1, B.1.2, B.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        symm
        calc
          ∑' B : {B // B ∈ (D n).cells ∧ 0 < μ B}, ν (E ∩ B.1)
            = ∑' B : {B : (D n).cells // 0 < μ B.1}, ν (E ∩ B.1.1) :=
              e.tsum_eq (fun B : {B : (D n).cells // 0 < μ B.1} ↦ ν (E ∩ B.1.1))
          _ = ∑' B : (D n).cells, ν (E ∩ B.1) := by
              refine tsum_subtype_eq_of_support_subset
                (f := fun B : (D n).cells ↦ ν (E ∩ B.1))
                (s := {B : (D n).cells | 0 < μ B.1}) fun B hB ↦ ?_
              by_contra hnot
              have hEB_empty : E ∩ B.1 = ∅ := by
                ext x
                simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
                intro hxE hxB
                obtain ⟨B', hB', hB'pos, hxB'⟩ :=
                  CountableMeasurablePartition.mem_posUnion_iff.mp (hE_sub hxE)
                have hBB' : B.1 = B' := by
                  by_contra hne
                  exact Set.disjoint_left.mp ((D n).pairwiseDisjoint B.2 hB' hne) hxB hxB'
                exact hnot (by change 0 < μ B.1; rwa [hBB'])
              exact hB (by simp [hEB_empty])
          _ = ν E := hEq
      calc
        ν E = ∑' B : {B // B ∈ (D n).cells ∧ 0 < μ B}, ν (E ∩ B.1) := hsumE
        _ ≤ ∑' B : {B // B ∈ (D n).cells ∧ 0 < μ B},
            ENNReal.ofReal (1 / (n + 1 : ℝ)) * μ B.1 := tsum_le_tsum hcell_bound
        _ = ENNReal.ofReal (1 / (n + 1 : ℝ)) *
            ∑' B : {B // B ∈ (D n).cells ∧ 0 < μ B}, μ B.1 := ENNReal.tsum_mul_left
        _ = ENNReal.ofReal (1 / (n + 1 : ℝ)) * μ Set.univ := by
            congr 1
            simpa only [Set.univ_inter] using
              CountableMeasurablePartition.tsum_measure_pos_cells μ (D n) Set.univ
    have hreal_le : ν.real E ≤ (1 / (n + 1 : ℝ)) * μ.real Set.univ := by
      have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ _))
        hνE_le
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h1
    have hlt : (1 / (n + 1 : ℝ)) * μ.real Set.univ < δ := by
      have hden : 0 < μ.real Set.univ + 1 := by positivity
      have hmul := (lt_div_iff₀ hden).mp hn
      nlinarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity]
    exact le_of_lt (lt_of_le_of_lt hreal_le hlt)
  -- Step 5: Radon–Nikodym integral representation (part (ii)).
  have hlint_eq : ∀ A : Set X, MeasurableSet A → ∫⁻ s in A, ENNReal.ofReal (f s) ∂μ = ν₀ A := by
    intro A hA
    have hf_eq_fE : ∀ s, ENNReal.ofReal (f s) = fE s :=
      fun s ↦ ENNReal.ofReal_toReal (ne_of_lt (hfE_lt_top s))
    simp_rw [hf_eq_fE]
    -- Sandwich `∫⁻ in A, fE` and `ν₀ A` between the lower and upper approximant integrals.
    have hlower_le_fE : ∀ n, ∫⁻ s in A, lowerApprox μ ν (D n) s ∂μ ≤ ∫⁻ s in A, fE s ∂μ := by
      intro n
      refine setLIntegral_mono_ae' hA ?_
      filter_upwards [ae_iff.mpr hFc_null] with s hs _
      have hsF : s ∈ F := by simpa using hs
      rw [← ENNReal.ofReal_toReal (ne_of_lt (hl_lt_top n s)),
        ← ENNReal.ofReal_toReal (ne_of_lt (hfE_lt_top s))]
      exact ENNReal.ofReal_le_ofReal (hl_le_f_on n hsF)
    have hfE_le_upper : ∀ n, ∫⁻ s in A, fE s ∂μ ≤ ∫⁻ s in A, upperApprox μ ν (D n) s ∂μ :=
      fun n ↦ setLIntegral_mono' hA fun s _ ↦ iInf_le _ n
    have hlower_le_ν₀ : ∀ n, ∫⁻ s in A, lowerApprox μ ν (D n) s ∂μ ≤ ν₀ A := by
      intro n
      rw [setLIntegral_lowerApprox μ ν (D n) A]
      have hterm : ∀ B : {B // B ∈ (D n).cells ∧ 0 < μ B},
          lowerCell μ ν B.1 * μ (A ∩ B.1) ≤ ν₀ (A ∩ B.1) := by
        intro B
        have hBm : MeasurableSet B.1 := (D n).measurable B.1 B.2.1
        have hABm : MeasurableSet (A ∩ B.1 ∩ F) := (hA.inter hBm).inter hF_meas
        have hμ_eq : μ (A ∩ B.1) = μ (A ∩ B.1 ∩ F) := by
          have hdisj : Disjoint (A ∩ B.1 ∩ F) ((A ∩ B.1) \ F) :=
            Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
          have hun : (A ∩ B.1 ∩ F) ∪ ((A ∩ B.1) \ F) = A ∩ B.1 :=
            Set.inter_union_sdiff (A ∩ B.1) F
          have hnull : μ ((A ∩ B.1) \ F) = 0 :=
            measure_mono_null (fun _ h ↦ h.2) hFc_null
          conv_lhs => rw [← hun]
          rw [measure_union hdisj ((hA.inter hBm).diff hF_meas), hnull, add_zero]
        rw [hμ_eq]
        by_cases h0 : μ (A ∩ B.1 ∩ F) = 0
        · simp [h0]
        · have hpos : 0 < μ (A ∩ B.1 ∩ F) := pos_iff_ne_zero.mpr h0
          have hle : lowerCell μ ν B.1 ≤ ν (A ∩ B.1 ∩ F) / μ (A ∩ B.1 ∩ F) :=
            iInf₂_le_of_le (A ∩ B.1 ∩ F) hABm
              (iInf₂_le_of_le (Set.inter_subset_left.trans Set.inter_subset_right) hpos le_rfl)
          calc
            lowerCell μ ν B.1 * μ (A ∩ B.1 ∩ F)
              ≤ (ν (A ∩ B.1 ∩ F) / μ (A ∩ B.1 ∩ F)) * μ (A ∩ B.1 ∩ F) :=
                mul_le_mul_left hle _
            _ = ν (A ∩ B.1 ∩ F) :=
                ENNReal.div_mul_cancel h0 (measure_ne_top μ _)
            _ = ν₀ (A ∩ B.1) := (Measure.restrict_apply (hA.inter hBm)).symm
      calc
        ∑' B : {B // B ∈ (D n).cells ∧ 0 < μ B}, lowerCell μ ν B.1 * μ (A ∩ B.1)
          ≤ ∑' B : {B // B ∈ (D n).cells ∧ 0 < μ B}, ν₀ (A ∩ B.1) := tsum_le_tsum hterm
        _ ≤ ∑' B : (D n).cells, ν₀ (A ∩ B.1) := by
            let e : {B // B ∈ (D n).cells ∧ 0 < μ B} ↪ (D n).cells :=
              ⟨fun B ↦ ⟨B.1, B.2.1⟩,
                fun _ _ h ↦ Subtype.ext (congrArg (fun x : (D n).cells ↦ x.1) h)⟩
            exact tsum_comp_le_tsum_of_injective e.injective fun B ↦ ν₀ (A ∩ B.1)
        _ = ν₀ A := CountableMeasurablePartition.tsum_measure_cells ν₀ (D n) A
    have hν₀_le_upper : ∀ n, ν₀ A ≤ ∫⁻ s in A, upperApprox μ ν (D n) s ∂μ := by
      intro n
      rw [setLIntegral_upperApprox μ ν (D n) A]
      have hterm : ∀ B : {B // B ∈ (D n).cells ∧ 0 < μ B},
          ν₀ (A ∩ B.1) ≤ upperCell μ ν B.1 * μ (A ∩ B.1) := by
        intro B
        have hBm : MeasurableSet B.1 := (D n).measurable B.1 B.2.1
        by_cases h0 : μ (A ∩ B.1) = 0
        · rw [hν₀_ac h0]
          exact bot_le
        · have hpos : 0 < μ (A ∩ B.1) := pos_iff_ne_zero.mpr h0
          have hle : ν (A ∩ B.1) / μ (A ∩ B.1) ≤ upperCell μ ν B.1 :=
            le_iSup₂_of_le (A ∩ B.1) (hA.inter hBm)
              (le_iSup₂_of_le Set.inter_subset_right hpos le_rfl)
          calc
            ν₀ (A ∩ B.1) ≤ ν (A ∩ B.1) := Measure.restrict_le_self _
            _ = (ν (A ∩ B.1) / μ (A ∩ B.1)) * μ (A ∩ B.1) :=
                (ENNReal.div_mul_cancel h0 (measure_ne_top μ _)).symm
            _ ≤ upperCell μ ν B.1 * μ (A ∩ B.1) := mul_le_mul_left hle _
      have hν₀_pos : ν₀ A = ∑' B : {B // B ∈ (D n).cells ∧ 0 < μ B}, ν₀ (A ∩ B.1) := by
        have hEq := CountableMeasurablePartition.tsum_measure_cells ν₀ (D n) A
        have : Countable (D n).cells := (D n).countable.to_subtype
        let e : {B // B ∈ (D n).cells ∧ 0 < μ B} ≃ {B : (D n).cells // 0 < μ B.1} :=
          { toFun := fun B ↦ ⟨⟨B.1, B.2.1⟩, B.2.2⟩
            invFun := fun B ↦ ⟨B.1.1, B.1.2, B.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        symm
        calc
          ∑' B : {B // B ∈ (D n).cells ∧ 0 < μ B}, ν₀ (A ∩ B.1)
            = ∑' B : {B : (D n).cells // 0 < μ B.1}, ν₀ (A ∩ B.1.1) :=
              e.tsum_eq (fun B : {B : (D n).cells // 0 < μ B.1} ↦ ν₀ (A ∩ B.1.1))
          _ = ∑' B : (D n).cells, ν₀ (A ∩ B.1) := by
              refine tsum_subtype_eq_of_support_subset
                (f := fun B : (D n).cells ↦ ν₀ (A ∩ B.1))
                (s := {B : (D n).cells | 0 < μ B.1}) fun B hB ↦ ?_
              by_contra hnot
              have hB0 : μ B.1 = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hnot)
              exact hB (hν₀_ac (measure_mono_null Set.inter_subset_right hB0))
          _ = ν₀ A := hEq
      rw [hν₀_pos]
      exact tsum_le_tsum hterm
    have hgap : ∀ n, ∫⁻ s in A, upperApprox μ ν (D n) s ∂μ ≤
        (∫⁻ s in A, lowerApprox μ ν (D n) s ∂μ) + ENNReal.ofReal (1 / (n + 1 : ℝ)) * μ A := by
      intro n
      calc
        ∫⁻ s in A, upperApprox μ ν (D n) s ∂μ
          ≤ ∫⁻ s in A, (lowerApprox μ ν (D n) s + ENNReal.ofReal (1 / (n + 1 : ℝ))) ∂μ :=
            setLIntegral_mono' hA fun s _ ↦
              upperApprox_le_lowerApprox_add (by positivity) (hD_bounds n) s
        _ = (∫⁻ s in A, lowerApprox μ ν (D n) s ∂μ) + ENNReal.ofReal (1 / (n + 1 : ℝ)) * μ A := by
            rw [lintegral_add_right _ measurable_const, setLIntegral_const]
    -- Both `∫⁻ in A, fE` and `ν₀ A` lie in `[L n, U n]` with `U n - L n ≤ (1/(n+1)) * μ A → 0`.
    have hupper_fin : ∀ n, ∫⁻ s in A, upperApprox μ ν (D n) s ∂μ ≠ ⊤ := fun n ↦
      ne_of_lt (lt_of_le_of_lt ((hgap n).trans (add_le_add_left (hlower_le_ν₀ n) _))
        (ENNReal.add_lt_top.mpr ⟨measure_lt_top ν₀ A,
          ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ A)⟩))
    have hreal_eq : (∫⁻ s in A, fE s ∂μ).toReal = (ν₀ A).toReal := by
      refine le_antisymm ?_ ?_
      · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < δ / (μ.real A + 1) by positivity)
        have h1 : (∫⁻ s in A, fE s ∂μ).toReal ≤ (ν₀ A).toReal + (1 / (n + 1 : ℝ)) * μ.real A := by
          have hle := (hfE_le_upper n).trans ((hgap n).trans (add_le_add_left (hlower_le_ν₀ n) _))
          have hto := ENNReal.toReal_mono
            (ENNReal.add_ne_top.mpr ⟨measure_ne_top ν₀ A,
              ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ A)⟩) hle
          rwa [ENNReal.toReal_add (measure_ne_top ν₀ A)
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ A)),
            ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hto
        have h2 : (1 / (n + 1 : ℝ)) * μ.real A < δ := by
          have hden : 0 < μ.real A + 1 := by positivity
          have hmul := (lt_div_iff₀ hden).mp hn
          nlinarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity]
        linarith
      · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < δ / (μ.real A + 1) by positivity)
        have h1 : (ν₀ A).toReal ≤ (∫⁻ s in A, fE s ∂μ).toReal + (1 / (n + 1 : ℝ)) * μ.real A := by
          have hle := (hν₀_le_upper n).trans ((hgap n).trans (add_le_add_left (hlower_le_fE n) _))
          have hfE_fin : ∫⁻ s in A, fE s ∂μ ≠ ⊤ :=
            ne_of_lt (lt_of_le_of_lt (hfE_le_upper 0) (lt_top_iff_ne_top.mpr (hupper_fin 0)))
          have hto := ENNReal.toReal_mono
            (ENNReal.add_ne_top.mpr ⟨hfE_fin,
              ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ A)⟩) hle
          rwa [ENNReal.toReal_add hfE_fin
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ A)),
            ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hto
        have h2 : (1 / (n + 1 : ℝ)) * μ.real A < δ := by
          have hden : 0 < μ.real A + 1 := by positivity
          have hmul := (lt_div_iff₀ hden).mp hn
          nlinarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity]
        linarith
    have hfE_fin : ∫⁻ s in A, fE s ∂μ ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (hfE_le_upper 0) (lt_top_iff_ne_top.mpr (hupper_fin 0)))
    exact (ENNReal.toReal_eq_toReal_iff' hfE_fin (measure_ne_top ν₀ A)).mp hreal_eq
  have hint_eq : ∀ A : Set X, MeasurableSet A → ∫ s in A, f s ∂μ = ν₀.real A := by
    intro A hA
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf_nonneg)
      hf_meas.aestronglyMeasurable, hlint_eq A hA]
    rfl
  exact ⟨ν₀, ν₁, F, f, D, inferInstance, inferInstance, hF_meas, hf_meas, hf_nonneg, hD_mono,
    ⟨hν_eq, hν₀_ac, hν₁F, hFc_null⟩,
    ⟨hf_outside, hint_eq, hlint_eq⟩,
    ⟨hl_mono_on, hu_anti, hl_ptwise, hu_ptwise, hl_tendsto_on, hu_tendsto_on⟩⟩

/-- Specialization of Theorem 1 (`thm:LRN`, line 537 of `arXiv:2309.06913`) when `ν ≪ μ`:
the singular part vanishes (`ν₀ = ν`, `ν₁ = 0`) and `∫ s in A, f s ∂μ = ν.real A`. -/
theorem lebesgue_radon_nikodym_approx_of_ac (μ ν : Measure X) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hac : ν ≪ μ) :
    ∃ (F : Set X) (f : X → ℝ) (D : ℕ → CountableMeasurablePartition X),
      MeasurableSet F ∧ Measurable f ∧ (∀ s, 0 ≤ f s) ∧ Monotone D ∧
      μ Fᶜ = 0 ∧ (∀ s, s ∉ F → f s = 0) ∧
      (∀ A : Set X, MeasurableSet A → ∫ s in A, f s ∂μ = ν.real A) ∧
      (∀ A : Set X, MeasurableSet A → ∫⁻ s in A, ENNReal.ofReal (f s) ∂μ = ν A) ∧
      (∀ s ∈ F, Monotone (fun n ↦ (lowerApprox μ ν (D n) s).toReal)) ∧
      (∀ s : X, Antitone (fun n ↦ (upperApprox μ ν (D n) s).toReal)) ∧
      (∀ s : X, Tendsto (fun n ↦ (lowerApprox μ ν (D n) s).toReal) atTop (𝓝 (f s))) ∧
      (∀ s : X, Tendsto (fun n ↦ (upperApprox μ ν (D n) s).toReal) atTop (𝓝 (f s))) ∧
      TendstoUniformlyOn (fun n s ↦ (lowerApprox μ ν (D n) s).toReal) f atTop F ∧
      TendstoUniformlyOn (fun n s ↦ (upperApprox μ ν (D n) s).toReal) f atTop F := by
  obtain ⟨ν₀, ν₁, F, f, D, _, _, hF, hf, hf0, hD, ⟨hsum, _, hν₁F, hFc⟩,
    ⟨hout, hint, hlint⟩, happrox⟩ := lebesgue_radon_nikodym_approx μ ν
  have hν₁_zero : ν₁ = 0 := by
    rw [← Measure.measure_univ_eq_zero]
    have h1 : ν₁ Fᶜ = 0 := by
      have hle : ν₁ Fᶜ ≤ ν Fᶜ := by
        rw [hsum, add_apply]
        exact le_add_self
      exact nonpos_iff_eq_zero.mp (hle.trans (le_of_eq (hac hFc)))
    have huniv : F ∪ Fᶜ = Set.univ := Set.union_compl_self F
    rw [← huniv, measure_union disjoint_compl_right hF.compl, hν₁F, h1, add_zero]
  have hν₀_eq : ν₀ = ν := by rw [hsum, hν₁_zero, add_zero]
  subst hν₀_eq
  exact ⟨F, f, D, hF, hf, hf0, hD, hFc, hout, hint, hlint, happrox⟩

end Theorem1

end Papers.arxiv_2309_06913
