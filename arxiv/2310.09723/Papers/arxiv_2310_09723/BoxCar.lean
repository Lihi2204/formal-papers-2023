module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nitish Deshpande, Miguel R. Castellanos,
   Saeed R. Khosravirad, Jinfeng Du, Harish Viswanathan, Robert W. Heath, "A generalization of
   the achievable rate of a MISO system using Bode-Fano wideband matching theory",
   arXiv:2310.09723 (v1), https://arxiv.org/abs/2310.09723v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.arxiv_2310_09723.OptimizationDefs

/-!
# Frequency-Flat Box-Car Matching Policy

Formalization of the frequency-flat box-car transmission coefficient (Sec. 4.2 inline
formulas, L1515–1524; Sec. 4.3 `Eq. (25)`, L1689–1692) under `N_BF` Bode-Fano integral
constraints, together with its passband feasibility and maximality among constant in-band
feasible policies.

## Main declarations

* `BodeFanoProblem.boxCarCoeff`: maximum flat passband transmission `1 - max_i exp(-B_i / ∫ ξ_i)`.
* `BodeFanoProblem.boxCarTransmission`: piecewise-constant profile equal to `boxCarCoeff` on
  `[fMin, fMax]` and `0` elsewhere.
* `BodeFanoProblem.boxCarCoeff_nonneg`, `BodeFanoProblem.boxCarCoeff_lt_one`,
  `BodeFanoProblem.boxCarCoeff_feasible`, `BodeFanoProblem.boxCarCoeff_maximal`: bounds,
  feasibility, and maximality of the box-car policy.

## Source correspondence

Read against `main_Nitish_TWC_preprint.tex` (`arXiv:2310.09723v1`), Section 4.2 (inline
formulas, L1515–1524) and Section 4.3 (`Eq. (25)`, L1689–1692).
-/

public section
noncomputable section

namespace Papers.arxiv_2310_09723

open MeasureTheory Set

/-- Frequency-flat box-car transmission coefficient `1 - max_i exp(-B_{BF,i} / ∫ xi_{BF,i})`
from Section 4.2 (inline formulas, L1515–1524) and Section 4.3 (`Eq. (25)`, L1689–1692). -/
def BodeFanoProblem.boxCarCoeff {N_BF : ℕ} (P : BodeFanoProblem N_BF) [NeZero N_BF] : ℝ :=
  1 - Finset.univ.sup' Finset.univ_nonempty
    (fun i ↦ Real.exp (-P.bBF i / ∫ f in Set.Icc P.fMin P.fMax, P.xiBF i f))

/-- Defining formula for `boxCarCoeff`. -/
theorem BodeFanoProblem.boxCarCoeff_def {N_BF : ℕ} (P : BodeFanoProblem N_BF) [NeZero N_BF] :
    P.boxCarCoeff =
      1 - Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ Real.exp (-P.bBF i / ∫ f in Set.Icc P.fMin P.fMax, P.xiBF i f)) :=
  (rfl)

/-- Constant in-band box-car transmission function taking value `P.boxCarCoeff` on `[fMin, fMax]`
and `0` outside. -/
def BodeFanoProblem.boxCarTransmission {N_BF : ℕ} (P : BodeFanoProblem N_BF) [NeZero N_BF]
    (f : ℝ) : ℝ :=
  if f ∈ Set.Icc P.fMin P.fMax then P.boxCarCoeff else 0

/-- Defining formula for `boxCarTransmission`. -/
theorem BodeFanoProblem.boxCarTransmission_def {N_BF : ℕ} (P : BodeFanoProblem N_BF) [NeZero N_BF]
    (f : ℝ) :
    P.boxCarTransmission f = if f ∈ Set.Icc P.fMin P.fMax then P.boxCarCoeff else 0 :=
  (rfl)

/-- In-band evaluation of `boxCarTransmission`. -/
@[simp]
theorem BodeFanoProblem.boxCarTransmission_of_mem {N_BF : ℕ} (P : BodeFanoProblem N_BF)
    [NeZero N_BF] {f : ℝ} (hf : f ∈ Set.Icc P.fMin P.fMax) :
    P.boxCarTransmission f = P.boxCarCoeff := by
  simp [boxCarTransmission_def, hf]

/-- Out-of-band evaluation of `boxCarTransmission`. -/
@[simp]
theorem BodeFanoProblem.boxCarTransmission_of_notMem {N_BF : ℕ} (P : BodeFanoProblem N_BF)
    [NeZero N_BF] {f : ℝ} (hf : f ∉ Set.Icc P.fMin P.fMax) :
    P.boxCarTransmission f = 0 := by
  simp [boxCarTransmission_def, hf]

/-- Nonnegativity of `boxCarCoeff` when `0 ≤ P.bBF i` and `0 ≤ ∫ xi_{BF,i}`. -/
theorem BodeFanoProblem.boxCarCoeff_nonneg {N_BF : ℕ} (P : BodeFanoProblem N_BF) [NeZero N_BF]
    (hb_nn : ∀ i, 0 ≤ P.bBF i)
    (hxi_nn : ∀ i, 0 ≤ ∫ f in Set.Icc P.fMin P.fMax, P.xiBF i f) :
    0 ≤ P.boxCarCoeff := by
  rw [boxCarCoeff_def, sub_nonneg, Finset.sup'_le_iff]
  intro i _
  rw [Real.exp_le_one_iff, neg_div]
  exact neg_nonpos.mpr (div_nonneg (hb_nn i) (hxi_nn i))

/-- `boxCarCoeff < 1` holds unconditionally since exponentials are strictly positive. -/
theorem BodeFanoProblem.boxCarCoeff_lt_one {N_BF : ℕ} (P : BodeFanoProblem N_BF) [NeZero N_BF] :
    P.boxCarCoeff < 1 := by
  rw [boxCarCoeff_def, sub_lt_self_iff]
  let i₀ : Fin N_BF := ⟨0, NeZero.pos N_BF⟩
  exact lt_of_lt_of_le (Real.exp_pos _)
    (Finset.le_sup' (fun i ↦ Real.exp (-P.bBF i / ∫ f in Set.Icc P.fMin P.fMax, P.xiBF i f))
      (Finset.mem_univ i₀))

/-- **Box-car Feasibility (Sec. 4.2, L1515–1524):** The frequency-flat box-car policy
`boxCarTransmission` is feasible for `P` whenever `0 ≤ fMin`, `0 ≤ bBF i`, and each `xiBF i`
has positive integrable integral over `[fMin, fMax]`. -/
theorem BodeFanoProblem.boxCarCoeff_feasible {N_BF : ℕ} (P : BodeFanoProblem N_BF) [NeZero N_BF]
    (hfMin : 0 ≤ P.fMin) (hb_nn : ∀ i, 0 ≤ P.bBF i)
    (hxi_pos : ∀ i, 0 < ∫ f in Set.Icc P.fMin P.fMax, P.xiBF i f)
    (hxi_int : ∀ i, IntegrableOn (P.xiBF i) (Set.Icc P.fMin P.fMax)) :
    P.IsFeasible P.boxCarTransmission := by
  have hc0 : 0 ≤ P.boxCarCoeff := P.boxCarCoeff_nonneg hb_nn fun i ↦ (hxi_pos i).le
  have hc1 : P.boxCarCoeff < 1 := P.boxCarCoeff_lt_one
  have hadm : P.boxCarTransmission ∈ P.admissibleSet := by
    refine P.mem_admissibleSet_iff.mpr
      ⟨Measurable.ite measurableSet_Icc measurable_const measurable_const,
      fun f ↦ by by_cases hf : f ∈ Set.Icc P.fMin P.fMax <;> simp [hf, hc0],
      fun f ↦ by by_cases hf : f ∈ Set.Icc P.fMin P.fMax <;> simp [hf, hc1],
      fun f hf ↦ by simp [hf], fun i ↦ ?_⟩
    have heq : (fun f ↦ P.xiBF i f * Real.log (1 / (1 - P.boxCarTransmission f))) =
        (Set.Icc P.fMin P.fMax).indicator
          (fun f ↦ P.xiBF i f * Real.log (1 / (1 - P.boxCarCoeff))) := by
      ext f
      by_cases hf : f ∈ Set.Icc P.fMin P.fMax <;> simp [hf]
    rw [heq, IntegrableOn, integrable_indicator_iff measurableSet_Icc, IntegrableOn,
      Measure.restrict_restrict measurableSet_Icc, inter_comm]
    exact IntegrableOn.mono_set ((hxi_int i).mul_const (Real.log (1 / (1 - P.boxCarCoeff))))
      inter_subset_right
  refine (P.isFeasible_iff).mpr ⟨hadm, fun i ↦ ?_⟩
  rw [bodeFanoConstraint_def, P.bodeFanoIntegral_eq_Icc hfMin hadm i]
  have hint_eq : ∫ f in Set.Icc P.fMin P.fMax,
      P.xiBF i f * Real.log (1 / (1 - P.boxCarTransmission f)) =
      (∫ f in Set.Icc P.fMin P.fMax, P.xiBF i f) * Real.log (1 / (1 - P.boxCarCoeff)) := by
    rw [← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Icc fun f hf ↦ ?_
    simp [hf]
  rw [hint_eq]
  have h1c : 1 - P.boxCarCoeff = Finset.univ.sup' Finset.univ_nonempty
      (fun j ↦ Real.exp (-P.bBF j / ∫ f in Set.Icc P.fMin P.fMax, P.xiBF j f)) := by
    rw [boxCarCoeff_def]; ring
  have hle_sup : Real.exp (-P.bBF i / ∫ f in Set.Icc P.fMin P.fMax, P.xiBF i f) ≤
      1 - P.boxCarCoeff := by
    rw [h1c]
    exact Finset.le_sup' (fun j ↦ Real.exp (-P.bBF j / ∫ f in Set.Icc P.fMin P.fMax, P.xiBF j f))
      (Finset.mem_univ i)
  have hlog_le : Real.log (1 / (1 - P.boxCarCoeff)) ≤
      P.bBF i / ∫ f in Set.Icc P.fMin P.fMax, P.xiBF i f := by
    rw [one_div, Real.log_inv]
    have hlog := Real.log_le_log (Real.exp_pos _) hle_sup
    rw [Real.log_exp, neg_div] at hlog
    linarith
  have hI : 0 < ∫ f in Set.Icc P.fMin P.fMax, P.xiBF i f := hxi_pos i
  calc (∫ f in Set.Icc P.fMin P.fMax, P.xiBF i f) * Real.log (1 / (1 - P.boxCarCoeff)) - P.bBF i
      ≤ (∫ f in Set.Icc P.fMin P.fMax, P.xiBF i f) *
          (P.bBF i / ∫ f in Set.Icc P.fMin P.fMax, P.xiBF i f) - P.bBF i :=
          sub_le_sub_right (mul_le_mul_of_nonneg_left hlog_le hI.le) _
    _ = 0 := by rw [mul_div_cancel₀ _ hI.ne', sub_self]

/-- **Box-car Maximality (Sec. 4.2, L1515–1524):** Among all constant in-band feasible
policies, `P.boxCarCoeff` is the largest achievable flat transmission level. -/
theorem BodeFanoProblem.boxCarCoeff_maximal {N_BF : ℕ} (P : BodeFanoProblem N_BF) [NeZero N_BF]
    (hfMin : 0 ≤ P.fMin) (hxi_pos : ∀ i, 0 < ∫ f in Set.Icc P.fMin P.fMax, P.xiBF i f)
    {c : ℝ} (hc_feas : P.IsFeasible (fun f ↦ if f ∈ Set.Icc P.fMin P.fMax then c else 0)) :
    c ≤ P.boxCarCoeff := by
  rw [BodeFanoProblem.isFeasible_iff] at hc_feas
  have hc_u := P.mem_admissibleSet_iff.mp hc_feas.1
  let i₀ : Fin N_BF := ⟨0, NeZero.pos N_BF⟩
  have hne : (Set.Icc P.fMin P.fMax).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h0 := hxi_pos i₀
    simp [hemp] at h0
  obtain ⟨f₀, hf₀⟩ := hne
  have hc_lt1 : c < 1 := by
    have h1 := hc_u.2.2.1 f₀
    simpa [hf₀] using h1
  rw [boxCarCoeff_def, le_sub_comm, Finset.sup'_le_iff]
  intro i _
  have hle := hc_feas.2 i
  rw [bodeFanoConstraint_def, P.bodeFanoIntegral_eq_Icc hfMin hc_feas.1 i] at hle
  have hint_eq : ∫ f in Set.Icc P.fMin P.fMax,
      P.xiBF i f * Real.log (1 / (1 - if f ∈ Set.Icc P.fMin P.fMax then c else 0)) =
      (∫ f in Set.Icc P.fMin P.fMax, P.xiBF i f) * Real.log (1 / (1 - c)) := by
    rw [← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Icc fun f hf ↦ ?_
    simp [hf]
  rw [hint_eq] at hle
  have hI : 0 < ∫ f in Set.Icc P.fMin P.fMax, P.xiBF i f := hxi_pos i
  have hdiv : Real.log (1 / (1 - c)) ≤ P.bBF i / ∫ f in Set.Icc P.fMin P.fMax, P.xiBF i f :=
    (le_div_iff₀' hI).mpr (by linarith)
  rw [one_div, Real.log_inv] at hdiv
  have hlog : -P.bBF i / ∫ f in Set.Icc P.fMin P.fMax, P.xiBF i f ≤ Real.log (1 - c) := by
    rw [neg_div]; linarith
  calc Real.exp (-P.bBF i / ∫ f in Set.Icc P.fMin P.fMax, P.xiBF i f)
      ≤ Real.exp (Real.log (1 - c)) := Real.exp_le_exp.mpr hlog
    _ = 1 - c := Real.exp_log (sub_pos.mpr hc_lt1)

end Papers.arxiv_2310_09723
