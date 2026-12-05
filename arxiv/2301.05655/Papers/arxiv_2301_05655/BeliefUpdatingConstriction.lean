module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michele Caprio, Teddy Seidenfeld,
   "Constriction for sets of probabilities", arXiv:2301.05655, https://arxiv.org/abs/2301.05655.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2301_05655.NonBayesianRules

/-!
# Section 4.3: Constriction under Belief-Function and `2`-Monotone Updating Rules

Formalizes Section 4.3 (`\label{ass-nature}`, lines 663–685) and Section 6 (lines 875–903) of
`main.tex` (`arXiv:2301.05655`) in
`namespace Papers.arxiv_2301_05655` under standard Lean axioms:

1. **Geometric vs. Dempster duality**: `2`-monotone inequality
   (`geom_dempster_diff_identity`, `twoMonotone_geom_dempster_ineq`), `{E, Eᶜ}` duality
   (`IsKMonotoneCapacity 2`, `IsBeliefFunction`, `compatibleCore`), and `Bool × Bool` witnesses
   (`geom_dilates_dempster_constricts_witness`, `dempster_dilates_geom_constricts_witness`).
2. **Gärdenfors' imaging**: `imagingLowerProb_sub_eq_sum`,
   `conjugateCap_sub_imagingUpperProb_eq_sum`, `imaging_{strict,weak}Constricts*_iff`,
   `exists_isImagingKernel_of_pos`, `imaging_partition_*`, `imaging_strictConstricts_witness`.
-/

public section

namespace Papers.arxiv_2301_05655

open MeasureTheory Set
open scoped ENNReal Finset Function NNReal ProbabilityTheory

/-! ### 1. Geometric vs. Dempster duality on `{E, Eᶜ}` -/

section GeometricDempsterDuality

/-- Exact algebraic identity comparing Dempster lower conditional excess on `E` against geometric
lower conditional deficit on `Eᶜ` in terms of the supermodularity discrepancy of `ν`. -/
theorem geom_dempster_diff_identity {Ω : Type*} {ν : Set Ω → ℝ} {A E : Set Ω}
    (hEc : ν Eᶜ ≠ 0) (hconj : conjugateCap ν E ≠ 0) :
    conjugateCap ν E * (capDempsterLower ν A E - ν A) -
        ν Eᶜ * (ν A - capGeomLower ν A Eᶜ) =
      ν (A ∪ Eᶜ) - (ν A + ν Eᶜ - ν (A ∩ Eᶜ)) := by
  rw [capDempsterLower_apply, capDempsterUpper_apply, capGeomLower_apply]
  have hd : conjugateCap ν E * (1 - conjugateCap ν (Aᶜ ∩ E) / conjugateCap ν E - ν A) =
      conjugateCap ν E - conjugateCap ν (Aᶜ ∩ E) - conjugateCap ν E * ν A := by
    rw [mul_sub, mul_sub, mul_one, mul_div_cancel₀ _ hconj]
  have hg : ν Eᶜ * (ν A - ν (A ∩ Eᶜ) / ν Eᶜ) = ν Eᶜ * ν A - ν (A ∩ Eᶜ) := by
    rw [mul_sub, mul_div_cancel₀ _ hEc]
  rw [hd, hg, conjugateCap_apply, conjugateCap_apply,
    show (Aᶜ ∩ E)ᶜ = A ∪ Eᶜ by rw [Set.compl_inter, compl_compl]]; ring

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `2`-monotone capacity inequality coupling geometric (`Eᶜ`) and Dempster (`E`) rules. -/
theorem twoMonotone_geom_dempster_ineq {ν : Set Ω → ℝ} (h2 : IsKMonotoneCapacity 2 ν)
    {A E : Set Ω} (hA : MeasurableSet A) (hE : MeasurableSet E)
    (hEc : 0 < ν Eᶜ) (hconj : 0 < conjugateCap ν E) :
    ν Eᶜ * (ν A - capGeomLower ν A Eᶜ) ≤ conjugateCap ν E * (capDempsterLower ν A E - ν A) := by
  linarith [geom_dempster_diff_identity (A := A) (E := E) hEc.ne' hconj.ne',
    (isKMonotoneCapacity_two_iff.mp h2).2 hA hE.compl]

private lemma twoMonotone_lower_signs {ν : Set Ω → ℝ} (h2 : IsKMonotoneCapacity 2 ν)
    {A E : Set Ω} (hA : MeasurableSet A) (hE : MeasurableSet E)
    (hEc : 0 < ν Eᶜ) (hconj : 0 < conjugateCap ν E) :
    (capGeomLower ν A Eᶜ < ν A → ν A < capDempsterLower ν A E) ∧
      (capGeomLower ν A Eᶜ ≤ ν A → ν A ≤ capDempsterLower ν A E) ∧
      (capDempsterLower ν A E < ν A → ν A < capGeomLower ν A Eᶜ) ∧
      (capDempsterLower ν A E ≤ ν A → ν A ≤ capGeomLower ν A Eᶜ) := by
  have hineq := twoMonotone_geom_dempster_ineq h2 hA hE hEc hconj
  exact ⟨fun h ↦ sub_pos.mp (pos_of_mul_pos_right
      ((mul_pos hEc (sub_pos.mpr h)).trans_le hineq) hconj.le),
    fun h ↦ sub_nonneg.mp (nonneg_of_mul_nonneg_right
      ((mul_nonneg hEc.le (sub_nonneg.mpr h)).trans hineq) hconj),
    fun h ↦ sub_neg.mp (neg_of_mul_neg_right
      (hineq.trans_lt (mul_neg_of_pos_of_neg hconj (sub_neg.mpr h))) hEc.le),
    fun h ↦ sub_nonpos.mp (nonpos_of_mul_nonpos_right
      (hineq.trans (mul_nonpos_of_nonneg_of_nonpos hconj.le (sub_nonpos.mpr h))) hEc)⟩

private lemma twoMonotone_upper_signs {ν : Set Ω → ℝ} (h2 : IsKMonotoneCapacity 2 ν)
    {A E : Set Ω} (hA : MeasurableSet A) (hE : MeasurableSet E)
    (hEc : 0 < ν Eᶜ) (hconj : 0 < conjugateCap ν E) :
    (conjugateCap ν A < capGeomUpper ν A Eᶜ → capDempsterUpper ν A E < conjugateCap ν A) ∧
      (conjugateCap ν A ≤ capGeomUpper ν A Eᶜ → capDempsterUpper ν A E ≤ conjugateCap ν A) ∧
      (conjugateCap ν A < capDempsterUpper ν A E → capGeomUpper ν A Eᶜ < conjugateCap ν A) ∧
      (conjugateCap ν A ≤ capDempsterUpper ν A E → capGeomUpper ν A Eᶜ ≤ conjugateCap ν A) := by
  have hs := twoMonotone_lower_signs h2 hA.compl hE hEc hconj
  simp only [capGeomUpper_apply, capDempsterLower_apply, compl_compl, conjugateCap_apply] at hs ⊢
  exact ⟨fun h ↦ by linarith [hs.1 (by linarith)], fun h ↦ by linarith [hs.2.1 (by linarith)],
    fun h ↦ by linarith [hs.2.2.1 (by linarith)], fun h ↦ by linarith [hs.2.2.2 (by linarith)]⟩

/-- Single-event duality (`Eᶜ` to `E`): geometric dilation implies Dempster constriction. -/
theorem twoMonotone_geom_strictDilates_compl_implies_dempster_strictConstricts {ν : Set Ω → ℝ}
    (h2 : IsKMonotoneCapacity 2 ν) {A E : Set Ω} (hA : MeasurableSet A) (hE : MeasurableSet E)
    (hEc : 0 < ν Eᶜ) (hconj : 0 < conjugateCap ν E)
    (hdil : StrictDilates ν (conjugateCap ν)
      (fun B ↦ capGeomLower ν B Eᶜ) (fun B ↦ capGeomUpper ν B Eᶜ) A) :
    StrictConstricts ν (conjugateCap ν)
      (fun B ↦ capDempsterLower ν B E) (fun B ↦ capDempsterUpper ν B E) A :=
  strictConstricts_iff.mpr ⟨(twoMonotone_lower_signs h2 hA hE hEc hconj).1 (strictDilates_iff.mp
    hdil).1, (twoMonotone_upper_signs h2 hA hE hEc hconj).1 (strictDilates_iff.mp hdil).2⟩

/-- Single-event duality (`E` to `Eᶜ`): Dempster dilation implies geometric constriction. -/
theorem twoMonotone_dempster_strictDilates_implies_geom_strictConstricts_compl {ν : Set Ω → ℝ}
    (h2 : IsKMonotoneCapacity 2 ν) {A E : Set Ω} (hA : MeasurableSet A) (hE : MeasurableSet E)
    (hEc : 0 < ν Eᶜ) (hconj : 0 < conjugateCap ν E)
    (hdil : StrictDilates ν (conjugateCap ν)
      (fun B ↦ capDempsterLower ν B E) (fun B ↦ capDempsterUpper ν B E) A) :
    StrictConstricts ν (conjugateCap ν)
      (fun B ↦ capGeomLower ν B Eᶜ) (fun B ↦ capGeomUpper ν B Eᶜ) A :=
  strictConstricts_iff.mpr ⟨(twoMonotone_lower_signs h2 hA hE hEc hconj).2.2.1
    (strictDilates_iff.mp hdil).1, (twoMonotone_upper_signs h2 hA hE hEc hconj).2.2.1
    (strictDilates_iff.mp hdil).2⟩

private lemma twoMonotone_geom_weakDilates_compl {ν : Set Ω → ℝ} (h2 : IsKMonotoneCapacity 2 ν)
    {A E : Set Ω} (hA : MeasurableSet A) (hE : MeasurableSet E) (hEc : 0 < ν Eᶜ)
    (hconj : 0 < conjugateCap ν E)
    (hdil : WeakConstricts (fun B ↦ capGeomLower ν B Eᶜ) (fun B ↦ capGeomUpper ν B Eᶜ)
      ν (conjugateCap ν) A) :
    WeakConstricts ν (conjugateCap ν)
      (fun B ↦ capDempsterLower ν B E) (fun B ↦ capDempsterUpper ν B E) A := by
  have hl := twoMonotone_lower_signs h2 hA hE hEc hconj
  have hu := twoMonotone_upper_signs h2 hA hE hEc hconj
  exact (weakConstricts_iff.mp hdil).elim
    (fun h ↦ weakConstricts_iff.mpr (Or.inl ⟨hl.1 h.1, hu.2.1 h.2⟩))
    (fun h ↦ weakConstricts_iff.mpr (Or.inr ⟨hl.2.1 h.1, hu.1 h.2⟩))

private lemma twoMonotone_dempster_weakDilates_compl {ν : Set Ω → ℝ}
    (h2 : IsKMonotoneCapacity 2 ν) {A E : Set Ω} (hA : MeasurableSet A) (hE : MeasurableSet E)
    (hEc : 0 < ν Eᶜ) (hconj : 0 < conjugateCap ν E)
    (hdil : WeakConstricts (fun B ↦ capDempsterLower ν B E) (fun B ↦ capDempsterUpper ν B E)
      ν (conjugateCap ν) A) :
    WeakConstricts ν (conjugateCap ν)
      (fun B ↦ capGeomLower ν B Eᶜ) (fun B ↦ capGeomUpper ν B Eᶜ) A := by
  have hl := twoMonotone_lower_signs h2 hA hE hEc hconj
  have hu := twoMonotone_upper_signs h2 hA hE hEc hconj
  exact (weakConstricts_iff.mp hdil).elim
    (fun h ↦ weakConstricts_iff.mpr (Or.inl ⟨hl.2.2.1 h.1, hu.2.2.2 h.2⟩))
    (fun h ↦ weakConstricts_iff.mpr (Or.inr ⟨hl.2.2.2 h.1, hu.2.2.1 h.2⟩))

/-- Binary-partition duality (`{E, Eᶜ}`): geometric dilation implies Dempster constriction. -/
theorem twoMonotone_geom_strictDilates_implies_dempster_strictConstricts {ν : Set Ω → ℝ}
    (h2 : IsKMonotoneCapacity 2 ν) {A E : Set Ω} (hA : MeasurableSet A) (hE : MeasurableSet E)
    (hE_pos : 0 < ν E) (hEc_pos : 0 < ν Eᶜ)
    (hdilE : StrictDilates ν (conjugateCap ν)
      (fun B ↦ capGeomLower ν B E) (fun B ↦ capGeomUpper ν B E) A)
    (hdilEc : StrictDilates ν (conjugateCap ν)
      (fun B ↦ capGeomLower ν B Eᶜ) (fun B ↦ capGeomUpper ν B Eᶜ) A) :
    StrictConstricts ν (conjugateCap ν) (fun B ↦ capDempsterLower ν B E)
        (fun B ↦ capDempsterUpper ν B E) A ∧ StrictConstricts ν (conjugateCap ν)
        (fun B ↦ capDempsterLower ν B Eᶜ) (fun B ↦ capDempsterUpper ν B Eᶜ) A := by
  refine ⟨twoMonotone_geom_strictDilates_compl_implies_dempster_strictConstricts h2 hA hE hEc_pos
    (hE_pos.trans_le (h2.le_conjugateCap hE)) hdilEc, ?_⟩
  simpa only [compl_compl] using
    twoMonotone_geom_strictDilates_compl_implies_dempster_strictConstricts h2 hA hE.compl
      (by simpa using hE_pos) (hEc_pos.trans_le (h2.le_conjugateCap hE.compl))
      (by simpa only [compl_compl] using hdilE)

/-- Binary-partition duality (`{E, Eᶜ}`): Dempster dilation implies geometric constriction. -/
theorem twoMonotone_dempster_strictDilates_implies_geom_strictConstricts {ν : Set Ω → ℝ}
    (h2 : IsKMonotoneCapacity 2 ν) {A E : Set Ω} (hA : MeasurableSet A) (hE : MeasurableSet E)
    (hE_pos : 0 < ν E) (hEc_pos : 0 < ν Eᶜ)
    (hdilE : StrictDilates ν (conjugateCap ν)
      (fun B ↦ capDempsterLower ν B E) (fun B ↦ capDempsterUpper ν B E) A)
    (hdilEc : StrictDilates ν (conjugateCap ν)
      (fun B ↦ capDempsterLower ν B Eᶜ) (fun B ↦ capDempsterUpper ν B Eᶜ) A) :
    StrictConstricts ν (conjugateCap ν) (fun B ↦ capGeomLower ν B E)
        (fun B ↦ capGeomUpper ν B E) A ∧ StrictConstricts ν (conjugateCap ν)
        (fun B ↦ capGeomLower ν B Eᶜ) (fun B ↦ capGeomUpper ν B Eᶜ) A := by
  refine ⟨?_,
    twoMonotone_dempster_strictDilates_implies_geom_strictConstricts_compl h2 hA hE hEc_pos
      (hE_pos.trans_le (h2.le_conjugateCap hE)) hdilE⟩
  simpa only [compl_compl] using
    twoMonotone_dempster_strictDilates_implies_geom_strictConstricts_compl h2 hA hE.compl
      (by simpa using hE_pos) (hEc_pos.trans_le (h2.le_conjugateCap hE.compl)) hdilEc

/-- Binary-partition weak duality: geometric dilation implies Dempster constriction. -/
theorem twoMonotone_geom_weakDilates_implies_dempster_weakConstricts {ν : Set Ω → ℝ}
    (h2 : IsKMonotoneCapacity 2 ν) {A E : Set Ω} (hA : MeasurableSet A) (hE : MeasurableSet E)
    (hE_pos : 0 < ν E) (hEc_pos : 0 < ν Eᶜ)
    (hdilE : WeakConstricts (fun B ↦ capGeomLower ν B E) (fun B ↦ capGeomUpper ν B E)
      ν (conjugateCap ν) A)
    (hdilEc : WeakConstricts (fun B ↦ capGeomLower ν B Eᶜ) (fun B ↦ capGeomUpper ν B Eᶜ)
      ν (conjugateCap ν) A) :
    WeakConstricts ν (conjugateCap ν) (fun B ↦ capDempsterLower ν B E)
        (fun B ↦ capDempsterUpper ν B E) A ∧ WeakConstricts ν (conjugateCap ν)
        (fun B ↦ capDempsterLower ν B Eᶜ) (fun B ↦ capDempsterUpper ν B Eᶜ) A := by
  refine ⟨twoMonotone_geom_weakDilates_compl h2 hA hE hEc_pos
    (hE_pos.trans_le (h2.le_conjugateCap hE)) hdilEc, ?_⟩
  simpa only [compl_compl] using twoMonotone_geom_weakDilates_compl h2 hA hE.compl
    (by simpa using hE_pos) (hEc_pos.trans_le (h2.le_conjugateCap hE.compl))
    (by simpa only [compl_compl] using hdilE)

/-- Binary-partition weak duality: Dempster dilation implies geometric constriction. -/
theorem twoMonotone_dempster_weakDilates_implies_geom_weakConstricts {ν : Set Ω → ℝ}
    (h2 : IsKMonotoneCapacity 2 ν) {A E : Set Ω} (hA : MeasurableSet A) (hE : MeasurableSet E)
    (hE_pos : 0 < ν E) (hEc_pos : 0 < ν Eᶜ)
    (hdilE : WeakConstricts (fun B ↦ capDempsterLower ν B E) (fun B ↦ capDempsterUpper ν B E)
      ν (conjugateCap ν) A)
    (hdilEc : WeakConstricts (fun B ↦ capDempsterLower ν B Eᶜ) (fun B ↦ capDempsterUpper ν B Eᶜ)
      ν (conjugateCap ν) A) :
    WeakConstricts ν (conjugateCap ν) (fun B ↦ capGeomLower ν B E)
        (fun B ↦ capGeomUpper ν B E) A ∧ WeakConstricts ν (conjugateCap ν)
        (fun B ↦ capGeomLower ν B Eᶜ) (fun B ↦ capGeomUpper ν B Eᶜ) A := by
  refine ⟨?_, twoMonotone_dempster_weakDilates_compl h2 hA hE hEc_pos
    (hE_pos.trans_le (h2.le_conjugateCap hE)) hdilE⟩
  simpa only [compl_compl] using twoMonotone_dempster_weakDilates_compl h2 hA hE.compl
    (by simpa using hE_pos) (hEc_pos.trans_le (h2.le_conjugateCap hE.compl)) hdilEc

/-- Strict geometric dilation on `{E, Eᶜ}` implies strict Dempster constriction (belief fn). -/
theorem beliefFunction_geom_strictDilates_implies_dempster_strictConstricts {ν : Set Ω → ℝ}
    (hbel : IsBeliefFunction ν) {A E : Set Ω} (hA : MeasurableSet A) (hE : MeasurableSet E)
    (hE_pos : 0 < ν E) (hEc_pos : 0 < ν Eᶜ)
    (hdilE : StrictDilates ν (conjugateCap ν)
      (fun B ↦ capGeomLower ν B E) (fun B ↦ capGeomUpper ν B E) A)
    (hdilEc : StrictDilates ν (conjugateCap ν)
      (fun B ↦ capGeomLower ν B Eᶜ) (fun B ↦ capGeomUpper ν B Eᶜ) A) :
    StrictConstricts ν (conjugateCap ν) (fun B ↦ capDempsterLower ν B E)
        (fun B ↦ capDempsterUpper ν B E) A ∧ StrictConstricts ν (conjugateCap ν)
        (fun B ↦ capDempsterLower ν B Eᶜ) (fun B ↦ capDempsterUpper ν B Eᶜ) A :=
  twoMonotone_geom_strictDilates_implies_dempster_strictConstricts
    hbel.twoMonotone hA hE hE_pos hEc_pos hdilE hdilEc

/-- Strict Dempster dilation on `{E, Eᶜ}` implies strict geometric constriction (belief fn). -/
theorem beliefFunction_dempster_strictDilates_implies_geom_strictConstricts {ν : Set Ω → ℝ}
    (hbel : IsBeliefFunction ν) {A E : Set Ω} (hA : MeasurableSet A) (hE : MeasurableSet E)
    (hE_pos : 0 < ν E) (hEc_pos : 0 < ν Eᶜ)
    (hdilE : StrictDilates ν (conjugateCap ν)
      (fun B ↦ capDempsterLower ν B E) (fun B ↦ capDempsterUpper ν B E) A)
    (hdilEc : StrictDilates ν (conjugateCap ν)
      (fun B ↦ capDempsterLower ν B Eᶜ) (fun B ↦ capDempsterUpper ν B Eᶜ) A) :
    StrictConstricts ν (conjugateCap ν) (fun B ↦ capGeomLower ν B E)
        (fun B ↦ capGeomUpper ν B E) A ∧ StrictConstricts ν (conjugateCap ν)
        (fun B ↦ capGeomLower ν B Eᶜ) (fun B ↦ capGeomUpper ν B Eᶜ) A :=
  twoMonotone_dempster_strictDilates_implies_geom_strictConstricts
    hbel.twoMonotone hA hE hE_pos hEc_pos hdilE hdilEc

/-- Weak geometric dilation on `{E, Eᶜ}` implies weak Dempster constriction (belief fn). -/
theorem beliefFunction_geom_weakDilates_implies_dempster_weakConstricts {ν : Set Ω → ℝ}
    (hbel : IsBeliefFunction ν) {A E : Set Ω} (hA : MeasurableSet A) (hE : MeasurableSet E)
    (hE_pos : 0 < ν E) (hEc_pos : 0 < ν Eᶜ)
    (hdilE : WeakConstricts (fun B ↦ capGeomLower ν B E) (fun B ↦ capGeomUpper ν B E)
      ν (conjugateCap ν) A)
    (hdilEc : WeakConstricts (fun B ↦ capGeomLower ν B Eᶜ) (fun B ↦ capGeomUpper ν B Eᶜ)
      ν (conjugateCap ν) A) :
    WeakConstricts ν (conjugateCap ν) (fun B ↦ capDempsterLower ν B E)
        (fun B ↦ capDempsterUpper ν B E) A ∧ WeakConstricts ν (conjugateCap ν)
        (fun B ↦ capDempsterLower ν B Eᶜ) (fun B ↦ capDempsterUpper ν B Eᶜ) A :=
  twoMonotone_geom_weakDilates_implies_dempster_weakConstricts
    hbel.twoMonotone hA hE hE_pos hEc_pos hdilE hdilEc

/-- Weak Dempster dilation on `{E, Eᶜ}` implies weak geometric constriction (belief fn). -/
theorem beliefFunction_dempster_weakDilates_implies_geom_weakConstricts {ν : Set Ω → ℝ}
    (hbel : IsBeliefFunction ν) {A E : Set Ω} (hA : MeasurableSet A) (hE : MeasurableSet E)
    (hE_pos : 0 < ν E) (hEc_pos : 0 < ν Eᶜ)
    (hdilE : WeakConstricts (fun B ↦ capDempsterLower ν B E) (fun B ↦ capDempsterUpper ν B E)
      ν (conjugateCap ν) A)
    (hdilEc : WeakConstricts (fun B ↦ capDempsterLower ν B Eᶜ) (fun B ↦ capDempsterUpper ν B Eᶜ)
      ν (conjugateCap ν) A) :
    WeakConstricts ν (conjugateCap ν) (fun B ↦ capGeomLower ν B E)
        (fun B ↦ capGeomUpper ν B E) A ∧ WeakConstricts ν (conjugateCap ν)
        (fun B ↦ capGeomLower ν B Eᶜ) (fun B ↦ capGeomUpper ν B Eᶜ) A :=
  twoMonotone_dempster_weakDilates_implies_geom_weakConstricts
    hbel.twoMonotone hA hE hE_pos hEc_pos hdilE hdilEc

section CredalDuality
variable [Finite Ω] [DiscreteMeasurableSpace Ω]

private lemma credal_strict_duality {ν : Set Ω → ℝ} (hbel : IsBeliefFunction ν) (E A : Set Ω)
    {L₁ U₁ L₂ U₂ cL₁ cU₁ cL₂ cU₂ : Set Ω → Set Ω → ℝ}
    (hL₁ : ∀ B F, L₁ B F = cL₁ B F) (hU₁ : ∀ B F, U₁ B F = cU₁ B F)
    (hL₂ : ∀ B F, L₂ B F = cL₂ B F) (hU₂ : ∀ B F, U₂ B F = cU₂ B F)
    (hcap : StrictDilates ν (conjugateCap ν) (cL₁ · E) (cU₁ · E) A →
      StrictDilates ν (conjugateCap ν) (cL₁ · Eᶜ) (cU₁ · Eᶜ) A →
      StrictConstricts ν (conjugateCap ν) (cL₂ · E) (cU₂ · E) A ∧
        StrictConstricts ν (conjugateCap ν) (cL₂ · Eᶜ) (cU₂ · Eᶜ) A)
    (hdilE : StrictDilatesCredal (compatibleCore ν) (L₁ · E) (U₁ · E) A)
    (hdilEc : StrictDilatesCredal (compatibleCore ν) (L₁ · Eᶜ) (U₁ · Eᶜ) A) :
    StrictConstrictsCredal (compatibleCore ν) (L₂ · E) (U₂ · E) A ∧
      StrictConstrictsCredal (compatibleCore ν) (L₂ · Eᶜ) (U₂ · Eᶜ) A := by
  simp only [strictDilatesCredal_iff, strictConstrictsCredal_iff, hL₁, hU₁, hL₂, hU₂,
    (credalLowerProb_compatibleCore_of_isBeliefFunction hbel).2,
    credalUpperProb_compatibleCore_of_isBeliefFunction hbel] at hdilE hdilEc ⊢
  simp only [strictDilates_iff, strictConstricts_iff] at hcap
  exact hcap hdilE hdilEc

private lemma credal_weak_duality {ν : Set Ω → ℝ} (hbel : IsBeliefFunction ν) (E A : Set Ω)
    {L₁ U₁ L₂ U₂ cL₁ cU₁ cL₂ cU₂ : Set Ω → Set Ω → ℝ}
    (hL₁ : ∀ B F, L₁ B F = cL₁ B F) (hU₁ : ∀ B F, U₁ B F = cU₁ B F)
    (hL₂ : ∀ B F, L₂ B F = cL₂ B F) (hU₂ : ∀ B F, U₂ B F = cU₂ B F)
    (hcap : WeakConstricts (cL₁ · E) (cU₁ · E) ν (conjugateCap ν) A →
      WeakConstricts (cL₁ · Eᶜ) (cU₁ · Eᶜ) ν (conjugateCap ν) A →
      WeakConstricts ν (conjugateCap ν) (cL₂ · E) (cU₂ · E) A ∧
        WeakConstricts ν (conjugateCap ν) (cL₂ · Eᶜ) (cU₂ · Eᶜ) A)
    (hdilE : WeakConstricts (L₁ · E) (U₁ · E)
      (credalLowerProb (compatibleCore ν)) (credalUpperProb (compatibleCore ν)) A)
    (hdilEc : WeakConstricts (L₁ · Eᶜ) (U₁ · Eᶜ)
      (credalLowerProb (compatibleCore ν)) (credalUpperProb (compatibleCore ν)) A) :
    WeakConstrictsCredal (compatibleCore ν) (L₂ · E) (U₂ · E) A ∧
      WeakConstrictsCredal (compatibleCore ν) (L₂ · Eᶜ) (U₂ · Eᶜ) A := by
  simp only [weakConstrictsCredal_iff, weakConstricts_iff, hL₁, hU₁, hL₂, hU₂,
    (credalLowerProb_compatibleCore_of_isBeliefFunction hbel).2,
    credalUpperProb_compatibleCore_of_isBeliefFunction hbel] at hdilE hdilEc hcap ⊢
  exact hcap hdilE hdilEc

/-- `compatibleCore ν`: strict geometric dilation on `{E, Eᶜ}` implies Dempster constriction. -/
theorem compatibleCore_geom_strictDilates_implies_dempster_strictConstricts {ν : Set Ω → ℝ}
    (hbel : IsBeliefFunction ν) {E : Set Ω} (hE_pos : 0 < ν E) (hEc_pos : 0 < ν Eᶜ) (A : Set Ω)
    (hdilE : StrictDilatesCredal (compatibleCore ν)
      (fun B ↦ geomLowerProb (compatibleCore ν) B E)
      (fun B ↦ geomUpperProb (compatibleCore ν) B E) A)
    (hdilEc : StrictDilatesCredal (compatibleCore ν)
      (fun B ↦ geomLowerProb (compatibleCore ν) B Eᶜ)
      (fun B ↦ geomUpperProb (compatibleCore ν) B Eᶜ) A) :
    StrictConstrictsCredal (compatibleCore ν)
        (fun B ↦ dempsterLowerProb (compatibleCore ν) B E)
        (fun B ↦ dempsterUpperProb (compatibleCore ν) B E) A ∧
      StrictConstrictsCredal (compatibleCore ν)
        (fun B ↦ dempsterLowerProb (compatibleCore ν) B Eᶜ)
        (fun B ↦ dempsterUpperProb (compatibleCore ν) B Eᶜ) A :=
  credal_strict_duality hbel E A (geomLowerProb_compatibleCore_eq_capGeomLower hbel)
    (geomUpperProb_compatibleCore_eq_capGeomUpper hbel)
    (dempsterLowerProb_compatibleCore_eq_capDempsterLower hbel)
    (dempsterUpperProb_compatibleCore_eq_capDempsterUpper hbel)
    (beliefFunction_geom_strictDilates_implies_dempster_strictConstricts hbel
      MeasurableSet.of_discrete MeasurableSet.of_discrete hE_pos hEc_pos) hdilE hdilEc

/-- `compatibleCore ν`: strict Dempster dilation on `{E, Eᶜ}` implies geometric constriction. -/
theorem compatibleCore_dempster_strictDilates_implies_geom_strictConstricts {ν : Set Ω → ℝ}
    (hbel : IsBeliefFunction ν) {E : Set Ω} (hE_pos : 0 < ν E) (hEc_pos : 0 < ν Eᶜ) (A : Set Ω)
    (hdilE : StrictDilatesCredal (compatibleCore ν)
      (fun B ↦ dempsterLowerProb (compatibleCore ν) B E)
      (fun B ↦ dempsterUpperProb (compatibleCore ν) B E) A)
    (hdilEc : StrictDilatesCredal (compatibleCore ν)
      (fun B ↦ dempsterLowerProb (compatibleCore ν) B Eᶜ)
      (fun B ↦ dempsterUpperProb (compatibleCore ν) B Eᶜ) A) :
    StrictConstrictsCredal (compatibleCore ν)
        (fun B ↦ geomLowerProb (compatibleCore ν) B E)
        (fun B ↦ geomUpperProb (compatibleCore ν) B E) A ∧
      StrictConstrictsCredal (compatibleCore ν)
        (fun B ↦ geomLowerProb (compatibleCore ν) B Eᶜ)
        (fun B ↦ geomUpperProb (compatibleCore ν) B Eᶜ) A :=
  credal_strict_duality hbel E A (dempsterLowerProb_compatibleCore_eq_capDempsterLower hbel)
    (dempsterUpperProb_compatibleCore_eq_capDempsterUpper hbel)
    (geomLowerProb_compatibleCore_eq_capGeomLower hbel)
    (geomUpperProb_compatibleCore_eq_capGeomUpper hbel)
    (beliefFunction_dempster_strictDilates_implies_geom_strictConstricts hbel
      MeasurableSet.of_discrete MeasurableSet.of_discrete hE_pos hEc_pos) hdilE hdilEc

/-- `compatibleCore ν`: weak geometric dilation on `{E, Eᶜ}` implies Dempster constriction. -/
theorem compatibleCore_geom_weakDilates_implies_dempster_weakConstricts {ν : Set Ω → ℝ}
    (hbel : IsBeliefFunction ν) {E : Set Ω} (hE_pos : 0 < ν E) (hEc_pos : 0 < ν Eᶜ) (A : Set Ω)
    (hdilE : WeakConstricts (fun B ↦ geomLowerProb (compatibleCore ν) B E)
      (fun B ↦ geomUpperProb (compatibleCore ν) B E)
      (credalLowerProb (compatibleCore ν)) (credalUpperProb (compatibleCore ν)) A)
    (hdilEc : WeakConstricts (fun B ↦ geomLowerProb (compatibleCore ν) B Eᶜ)
      (fun B ↦ geomUpperProb (compatibleCore ν) B Eᶜ)
      (credalLowerProb (compatibleCore ν)) (credalUpperProb (compatibleCore ν)) A) :
    WeakConstrictsCredal (compatibleCore ν)
        (fun B ↦ dempsterLowerProb (compatibleCore ν) B E)
        (fun B ↦ dempsterUpperProb (compatibleCore ν) B E) A ∧
      WeakConstrictsCredal (compatibleCore ν)
        (fun B ↦ dempsterLowerProb (compatibleCore ν) B Eᶜ)
        (fun B ↦ dempsterUpperProb (compatibleCore ν) B Eᶜ) A :=
  credal_weak_duality hbel E A (geomLowerProb_compatibleCore_eq_capGeomLower hbel)
    (geomUpperProb_compatibleCore_eq_capGeomUpper hbel)
    (dempsterLowerProb_compatibleCore_eq_capDempsterLower hbel)
    (dempsterUpperProb_compatibleCore_eq_capDempsterUpper hbel)
    (beliefFunction_geom_weakDilates_implies_dempster_weakConstricts hbel
      MeasurableSet.of_discrete MeasurableSet.of_discrete hE_pos hEc_pos) hdilE hdilEc

/-- `compatibleCore ν`: weak Dempster dilation on `{E, Eᶜ}` implies geometric constriction. -/
theorem compatibleCore_dempster_weakDilates_implies_geom_weakConstricts {ν : Set Ω → ℝ}
    (hbel : IsBeliefFunction ν) {E : Set Ω} (hE_pos : 0 < ν E) (hEc_pos : 0 < ν Eᶜ) (A : Set Ω)
    (hdilE : WeakConstricts (fun B ↦ dempsterLowerProb (compatibleCore ν) B E)
      (fun B ↦ dempsterUpperProb (compatibleCore ν) B E)
      (credalLowerProb (compatibleCore ν)) (credalUpperProb (compatibleCore ν)) A)
    (hdilEc : WeakConstricts (fun B ↦ dempsterLowerProb (compatibleCore ν) B Eᶜ)
      (fun B ↦ dempsterUpperProb (compatibleCore ν) B Eᶜ)
      (credalLowerProb (compatibleCore ν)) (credalUpperProb (compatibleCore ν)) A) :
    WeakConstrictsCredal (compatibleCore ν)
        (fun B ↦ geomLowerProb (compatibleCore ν) B E)
        (fun B ↦ geomUpperProb (compatibleCore ν) B E) A ∧
      WeakConstrictsCredal (compatibleCore ν)
        (fun B ↦ geomLowerProb (compatibleCore ν) B Eᶜ)
        (fun B ↦ geomUpperProb (compatibleCore ν) B Eᶜ) A :=
  credal_weak_duality hbel E A (dempsterLowerProb_compatibleCore_eq_capDempsterLower hbel)
    (dempsterUpperProb_compatibleCore_eq_capDempsterUpper hbel)
    (geomLowerProb_compatibleCore_eq_capGeomLower hbel)
    (geomUpperProb_compatibleCore_eq_capGeomUpper hbel)
    (beliefFunction_dempster_weakDilates_implies_geom_weakConstricts hbel
      MeasurableSet.of_discrete MeasurableSet.of_discrete hE_pos hEc_pos) hdilE hdilEc

end CredalDuality
end GeometricDempsterDuality

/-! ### 2. Concrete `Bool × Bool` witnesses for geometric vs. Dempster duality -/

section ConcreteDualityWitnesses

private def wBoolAf : Finset (Bool × Bool) := {(true, false), (true, true)}
private def wBoolEf : Finset (Bool × Bool) := {(true, false), (false, false)}

private def w1MassN (B : Finset (Bool × Bool)) : ℕ :=
  if B.card = 1 then 1 else if B = wBoolEf ∨ B = wBoolEfᶜ then 6
  else if B = wBoolAf ∨ B = wBoolAfᶜ then 2 else 0

private def w2MassN (B : Finset (Bool × Bool)) : ℕ :=
  if B.card = 1 then 1 else if B = Finset.univ then 6 else 0

private lemma wBool_sets_eq :
    (wBoolAf : Set (Bool × Bool)) = {ω | ω.1 = true} ∧
      (wBoolEf : Set (Bool × Bool)) = {ω | ω.2 = false} :=
  ⟨by ext ⟨x, y⟩; cases x <;> cases y <;> simp [wBoolAf],
    by ext ⟨x, y⟩; cases x <;> cases y <;> simp [wBoolEf]⟩

private lemma wBool_symm_eval {ν : Set (Bool × Bool) → ℝ} {mN : Finset (Bool × Bool) → ℕ}
    {d nA nE nAE nAEc : ℕ} {qA qcA qgL qgU qdL qdU : ℝ}
    (hν : ν = beliefOfMass fun B ↦ (mN B : ℝ) / d) (hd : 0 < d)
    (hcnt : mN ∅ = 0 ∧ (∑ B : Finset (Bool × Bool), mN B = d) ∧
      (∑ B ∈ wBoolAf.powerset, mN B = nA) ∧ (∑ B ∈ wBoolAfᶜ.powerset, mN B = nA) ∧
      (∑ B ∈ wBoolEf.powerset, mN B = nE) ∧ (∑ B ∈ wBoolEfᶜ.powerset, mN B = nE) ∧
      (∑ B ∈ (wBoolAf ∩ wBoolEf).powerset, mN B = nAE) ∧
      (∑ B ∈ (wBoolAfᶜ ∩ wBoolEf).powerset, mN B = nAE) ∧
      (∑ B ∈ (wBoolAf ∩ wBoolEfᶜ).powerset, mN B = nAE) ∧
      (∑ B ∈ (wBoolAfᶜ ∩ wBoolEfᶜ).powerset, mN B = nAE) ∧
      (∑ B ∈ (wBoolAf ∩ wBoolEf)ᶜ.powerset, mN B = nAEc) ∧
      (∑ B ∈ (wBoolAfᶜ ∩ wBoolEf)ᶜ.powerset, mN B = nAEc) ∧
      (∑ B ∈ (wBoolAf ∩ wBoolEfᶜ)ᶜ.powerset, mN B = nAEc) ∧
      (∑ B ∈ (wBoolAfᶜ ∩ wBoolEfᶜ)ᶜ.powerset, mN B = nAEc))
    (hq : (nA : ℝ) / d = qA ∧ 1 - (nA : ℝ) / d = qcA ∧ 0 < (nE : ℝ) / d ∧
      ((nAE : ℝ) / d) / ((nE : ℝ) / d) = qgL ∧ 1 - ((nAE : ℝ) / d) / ((nE : ℝ) / d) = qgU ∧
      1 - (1 - (nAEc : ℝ) / d) / (1 - (nE : ℝ) / d) = qdL ∧
      (1 - (nAEc : ℝ) / d) / (1 - (nE : ℝ) / d) = qdU) :
    IsBeliefFunction ν ∧ ν (wBoolAf : Set _) = qA ∧ conjugateCap ν (wBoolAf : Set _) = qcA ∧
      0 < ν (wBoolEf : Set _) ∧ 0 < ν (wBoolEf : Set _)ᶜ ∧
      capGeomLower ν (wBoolAf : Set _) (wBoolEf : Set _) = qgL ∧
      capGeomUpper ν (wBoolAf : Set _) (wBoolEf : Set _) = qgU ∧
      capGeomLower ν (wBoolAf : Set _) (wBoolEf : Set _)ᶜ = qgL ∧
      capGeomUpper ν (wBoolAf : Set _) (wBoolEf : Set _)ᶜ = qgU ∧
      capDempsterLower ν (wBoolAf : Set _) (wBoolEf : Set _) = qdL ∧
      capDempsterUpper ν (wBoolAf : Set _) (wBoolEf : Set _) = qdU ∧
      capDempsterLower ν (wBoolAf : Set _) (wBoolEf : Set _)ᶜ = qdL ∧
      capDempsterUpper ν (wBoolAf : Set _) (wBoolEf : Set _)ᶜ = qdU := by
  subst hν
  rcases hcnt with ⟨h0, htot, hA, hAc, hE, hEc, h1, h2, h3, h4, hc1, hc2, hc3, hc4⟩
  rcases hq with ⟨hqA, hqcA, hqE, hqgL, hqgU, hqdL, hqdU⟩
  have hev : ∀ (U : Finset (Bool × Bool)) (n : ℕ), (∑ B ∈ U.powerset, mN B = n) →
      beliefOfMass (fun B ↦ (mN B : ℝ) / d) (U : Set (Bool × Bool)) = (n : ℝ) / d :=
    fun U n hn ↦ by rw [beliefOfMass_coe, ← Finset.sum_div, ← Nat.cast_sum, hn]
  refine ⟨isBeliefFunction_beliefOfMass (by simp [h0])
      (by rw [← Finset.sum_div, ← Nat.cast_sum, htot, div_self (Nat.cast_ne_zero.mpr hd.ne')])
      (fun _ ↦ div_nonneg (Nat.cast_nonneg _) (by positivity)),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [capGeomLower_apply, capGeomUpper_apply, capDempsterLower_apply,
      capDempsterUpper_apply, conjugateCap_apply, compl_compl, ← Finset.coe_compl,
      ← Finset.coe_inter, hev _ _ hA, hev _ _ hAc, hev _ _ hE, hev _ _ hEc, hev _ _ h1,
      hev _ _ h2, hev _ _ h3, hev _ _ h4, hev _ _ hc1, hev _ _ hc2, hev _ _ hc3,
      hev _ _ hc4] <;> assumption

private lemma wBool_credal_dil {ν : Set (Bool × Bool) → ℝ} (hbel : IsBeliefFunction ν)
    {L' U' cL cU : Set (Bool × Bool) → ℝ} (hL : ∀ B, L' B = cL B) (hU : ∀ B, U' B = cU B)
    (h : StrictDilates ν (conjugateCap ν) cL cU (wBoolAf : Set _)) :
    StrictDilatesCredal (compatibleCore ν) L' U' (wBoolAf : Set _) := by
  rw [strictDilatesCredal_iff, (credalLowerProb_compatibleCore_of_isBeliefFunction hbel).2,
    credalUpperProb_compatibleCore_of_isBeliefFunction hbel, hL, hU]
  exact strictDilates_iff.mp h

/-- Concrete `Bool × Bool` witness where geometric updating on `{E, Eᶜ}` strictly dilates
`A = {ω | ω.1 = true}` from `[1/5, 4/5]` to `[1/8, 7/8]` while Dempster's rule strictly
constricts `A` to `[1/4, 3/4]` on both `E = {ω | ω.2 = false}` and `Eᶜ`. -/
theorem geom_dilates_dempster_constricts_witness :
    ∃ (ν : Set (Bool × Bool) → ℝ) (A E : Set (Bool × Bool)),
      A = {ω | ω.1 = true} ∧ E = {ω | ω.2 = false} ∧
      IsBeliefFunction ν ∧ 0 < ν E ∧ 0 < ν Eᶜ ∧
      ν A = 1 / 5 ∧ conjugateCap ν A = 4 / 5 ∧
      capGeomLower ν A E = 1 / 8 ∧ capGeomUpper ν A E = 7 / 8 ∧
      capGeomLower ν A Eᶜ = 1 / 8 ∧ capGeomUpper ν A Eᶜ = 7 / 8 ∧
      capDempsterLower ν A E = 1 / 4 ∧ capDempsterUpper ν A E = 3 / 4 ∧
      capDempsterLower ν A Eᶜ = 1 / 4 ∧ capDempsterUpper ν A Eᶜ = 3 / 4 ∧
      StrictDilates ν (conjugateCap ν)
        (fun B ↦ capGeomLower ν B E) (fun B ↦ capGeomUpper ν B E) A ∧
      StrictDilates ν (conjugateCap ν)
        (fun B ↦ capGeomLower ν B Eᶜ) (fun B ↦ capGeomUpper ν B Eᶜ) A ∧
      StrictConstricts ν (conjugateCap ν)
        (fun B ↦ capDempsterLower ν B E) (fun B ↦ capDempsterUpper ν B E) A ∧
      StrictConstricts ν (conjugateCap ν)
        (fun B ↦ capDempsterLower ν B Eᶜ) (fun B ↦ capDempsterUpper ν B Eᶜ) A ∧
      StrictDilatesCredal (compatibleCore ν)
        (fun B ↦ geomLowerProb (compatibleCore ν) B E)
        (fun B ↦ geomUpperProb (compatibleCore ν) B E) A ∧
      StrictDilatesCredal (compatibleCore ν)
        (fun B ↦ geomLowerProb (compatibleCore ν) B Eᶜ)
        (fun B ↦ geomUpperProb (compatibleCore ν) B Eᶜ) A ∧
      StrictConstrictsCredal (compatibleCore ν)
        (fun B ↦ dempsterLowerProb (compatibleCore ν) B E)
        (fun B ↦ dempsterUpperProb (compatibleCore ν) B E) A ∧
      StrictConstrictsCredal (compatibleCore ν)
        (fun B ↦ dempsterLowerProb (compatibleCore ν) B Eᶜ)
        (fun B ↦ dempsterUpperProb (compatibleCore ν) B Eᶜ) A := by
  let ν := beliefOfMass (fun B ↦ (w1MassN B : ℝ) / (20 : ℕ))
  obtain ⟨hbel, hvA, hca, hE_pos, hEc_pos, hgLE, hgUE, hgLEc, hgUEc,
      hdLE, hdUE, hdLEc, hdUEc⟩ :=
    wBool_symm_eval (ν := ν) (nA := 4) (nE := 8) (nAE := 1) (nAEc := 11) (qA := 1 / 5)
      (qcA := 4 / 5) (qgL := 1 / 8) (qgU := 7 / 8) (qdL := 1 / 4) (qdU := 3 / 4)
      rfl (by norm_num) (by decide) (by norm_num)
  have hdilE : StrictDilates ν (conjugateCap ν) (fun B ↦ capGeomLower ν B (wBoolEf : Set _))
      (fun B ↦ capGeomUpper ν B (wBoolEf : Set _)) (wBoolAf : Set _) :=
    strictDilates_iff.mpr ⟨by linarith, by linarith⟩
  have hdilEc : StrictDilates ν (conjugateCap ν) (fun B ↦ capGeomLower ν B (wBoolEf : Set _)ᶜ)
      (fun B ↦ capGeomUpper ν B (wBoolEf : Set _)ᶜ) (wBoolAf : Set _) :=
    strictDilates_iff.mpr ⟨by linarith, by linarith⟩
  have hcon := beliefFunction_geom_strictDilates_implies_dempster_strictConstricts hbel
    MeasurableSet.of_discrete MeasurableSet.of_discrete hE_pos hEc_pos hdilE hdilEc
  let g := fun F ↦ wBool_credal_dil hbel (geomLowerProb_compatibleCore_eq_capGeomLower hbel · F)
    (geomUpperProb_compatibleCore_eq_capGeomUpper hbel · F)
  have hconC := compatibleCore_geom_strictDilates_implies_dempster_strictConstricts
    hbel hE_pos hEc_pos _ (g _ hdilE) (g _ hdilEc)
  exact ⟨ν, (wBoolAf : Set _), (wBoolEf : Set _), wBool_sets_eq.1, wBool_sets_eq.2, hbel,
    hE_pos, hEc_pos, hvA, hca, hgLE, hgUE, hgLEc, hgUEc, hdLE, hdUE, hdLEc, hdUEc,
    hdilE, hdilEc, hcon.1, hcon.2, g _ hdilE, g _ hdilEc, hconC.1, hconC.2⟩

/-- Concrete `Bool × Bool` witness where Dempster's rule on `{E, Eᶜ}` strictly dilates
`A = {ω | ω.1 = true}` from `[1/5, 4/5]` to `[1/8, 7/8]` while geometric updating strictly
constricts `A` to `[1/2, 1/2]` on both `E = {ω | ω.2 = false}` and `Eᶜ`. -/
theorem dempster_dilates_geom_constricts_witness :
    ∃ (ν : Set (Bool × Bool) → ℝ) (A E : Set (Bool × Bool)),
      A = {ω | ω.1 = true} ∧ E = {ω | ω.2 = false} ∧
      IsBeliefFunction ν ∧ 0 < ν E ∧ 0 < ν Eᶜ ∧
      ν A = 1 / 5 ∧ conjugateCap ν A = 4 / 5 ∧
      capDempsterLower ν A E = 1 / 8 ∧ capDempsterUpper ν A E = 7 / 8 ∧
      capDempsterLower ν A Eᶜ = 1 / 8 ∧ capDempsterUpper ν A Eᶜ = 7 / 8 ∧
      capGeomLower ν A E = 1 / 2 ∧ capGeomUpper ν A E = 1 / 2 ∧
      capGeomLower ν A Eᶜ = 1 / 2 ∧ capGeomUpper ν A Eᶜ = 1 / 2 ∧
      StrictDilates ν (conjugateCap ν)
        (fun B ↦ capDempsterLower ν B E) (fun B ↦ capDempsterUpper ν B E) A ∧
      StrictDilates ν (conjugateCap ν)
        (fun B ↦ capDempsterLower ν B Eᶜ) (fun B ↦ capDempsterUpper ν B Eᶜ) A ∧
      StrictConstricts ν (conjugateCap ν)
        (fun B ↦ capGeomLower ν B E) (fun B ↦ capGeomUpper ν B E) A ∧
      StrictConstricts ν (conjugateCap ν)
        (fun B ↦ capGeomLower ν B Eᶜ) (fun B ↦ capGeomUpper ν B Eᶜ) A ∧
      StrictDilatesCredal (compatibleCore ν)
        (fun B ↦ dempsterLowerProb (compatibleCore ν) B E)
        (fun B ↦ dempsterUpperProb (compatibleCore ν) B E) A ∧
      StrictDilatesCredal (compatibleCore ν)
        (fun B ↦ dempsterLowerProb (compatibleCore ν) B Eᶜ)
        (fun B ↦ dempsterUpperProb (compatibleCore ν) B Eᶜ) A ∧
      StrictConstrictsCredal (compatibleCore ν)
        (fun B ↦ geomLowerProb (compatibleCore ν) B E)
        (fun B ↦ geomUpperProb (compatibleCore ν) B E) A ∧
      StrictConstrictsCredal (compatibleCore ν)
        (fun B ↦ geomLowerProb (compatibleCore ν) B Eᶜ)
        (fun B ↦ geomUpperProb (compatibleCore ν) B Eᶜ) A := by
  let ν := beliefOfMass (fun B ↦ (w2MassN B : ℝ) / (10 : ℕ))
  obtain ⟨hbel, hvA, hca, hE_pos, hEc_pos, hgLE, hgUE, hgLEc, hgUEc,
      hdLE, hdUE, hdLEc, hdUEc⟩ :=
    wBool_symm_eval (ν := ν) (nA := 2) (nE := 2) (nAE := 1) (nAEc := 3) (qA := 1 / 5)
      (qcA := 4 / 5) (qgL := 1 / 2) (qgU := 1 / 2) (qdL := 1 / 8) (qdU := 7 / 8)
      rfl (by norm_num) (by decide) (by norm_num)
  have hdilE : StrictDilates ν (conjugateCap ν) (fun B ↦ capDempsterLower ν B (wBoolEf : Set _))
      (fun B ↦ capDempsterUpper ν B (wBoolEf : Set _)) (wBoolAf : Set _) :=
    strictDilates_iff.mpr ⟨by linarith, by linarith⟩
  have hdilEc : StrictDilates ν (conjugateCap ν)
      (fun B ↦ capDempsterLower ν B (wBoolEf : Set _)ᶜ)
      (fun B ↦ capDempsterUpper ν B (wBoolEf : Set _)ᶜ) (wBoolAf : Set _) :=
    strictDilates_iff.mpr ⟨by linarith, by linarith⟩
  have hcon := beliefFunction_dempster_strictDilates_implies_geom_strictConstricts hbel
    MeasurableSet.of_discrete MeasurableSet.of_discrete hE_pos hEc_pos hdilE hdilEc
  let d := fun F ↦ wBool_credal_dil hbel
    (dempsterLowerProb_compatibleCore_eq_capDempsterLower hbel · F)
    (dempsterUpperProb_compatibleCore_eq_capDempsterUpper hbel · F)
  have hconC := compatibleCore_dempster_strictDilates_implies_geom_strictConstricts
    hbel hE_pos hEc_pos _ (d _ hdilE) (d _ hdilEc)
  exact ⟨ν, (wBoolAf : Set _), (wBoolEf : Set _), wBool_sets_eq.1, wBool_sets_eq.2, hbel,
    hE_pos, hEc_pos, hvA, hca, hdLE, hdUE, hdLEc, hdUEc, hgLE, hgUE, hgLEc, hgUEc,
    hdilE, hdilEc, hcon.1, hcon.2, d _ hdilE, d _ hdilEc, hconC.1, hconC.2⟩

end ConcreteDualityWitnesses

/-! ### 3. Gärdenfors' generalized imaging constriction criterion -/

section GardenforsImagingConstriction

/-- Exact mass-transfer expansion of `imagingLowerProb ν f A - ν A`. -/
theorem imagingLowerProb_sub_eq_sum {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (ν : Set Ω → ℝ) (f : Finset Ω → Finset Ω → ℝ) (A : Set Ω) :
    imagingLowerProb ν f A - ν A =
      ∑ B ∈ @Finset.filter (Finset Ω) (fun B ↦ (B : Set Ω) ⊆ A) (Classical.decPred _)
        Finset.univ, ((∑ X : Finset Ω, f B X * finsetMass ν X) - finsetMass ν B) := by
  rw [imagingLowerProb_apply, beliefOfMass_apply, apply_eq_sum_finsetMass ν A,
    ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun B _ ↦ by rw [imagingMass_apply]

/-- Exact mass-transfer expansion of `conjugateCap ν A - imagingUpperProb ν f A`. -/
theorem conjugateCap_sub_imagingUpperProb_eq_sum {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (ν : Set Ω → ℝ) (f : Finset Ω → Finset Ω → ℝ) (A : Set Ω) :
    conjugateCap ν A - imagingUpperProb ν f A =
      ∑ B ∈ @Finset.filter (Finset Ω) (fun B ↦ (B : Set Ω) ⊆ Aᶜ) (Classical.decPred _)
        Finset.univ, ((∑ X : Finset Ω, f B X * finsetMass ν X) - finsetMass ν B) := by
  rw [imagingUpperProb_apply, conjugateCap_apply, conjugateCap_apply,
    sub_sub_sub_cancel_left, imagingLowerProb_sub_eq_sum ν f Aᶜ]

/-- Strict uniform constriction criterion under Gärdenfors' generalized imaging (capacity). -/
theorem imaging_strictConstricts_iff {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (ν : Set Ω → ℝ) (f : Finset Ω → Finset Ω → ℝ) (A : Set Ω) :
    StrictConstricts ν (conjugateCap ν) (imagingLowerProb ν f) (imagingUpperProb ν f) A ↔
      (0 < ∑ B ∈ @Finset.filter (Finset Ω) (fun B ↦ (B : Set Ω) ⊆ A) (Classical.decPred _)
          Finset.univ, ((∑ X : Finset Ω, f B X * finsetMass ν X) - finsetMass ν B)) ∧
        (0 < ∑ B ∈ @Finset.filter (Finset Ω) (fun B ↦ (B : Set Ω) ⊆ Aᶜ) (Classical.decPred _)
          Finset.univ, ((∑ X : Finset Ω, f B X * finsetMass ν X) - finsetMass ν B)) := by
  simp only [strictConstricts_iff, ← sub_pos (a := imagingLowerProb ν f A),
    ← sub_pos (a := conjugateCap ν A), imagingLowerProb_sub_eq_sum,
    conjugateCap_sub_imagingUpperProb_eq_sum]

/-- Weak uniform constriction criterion under Gärdenfors' generalized imaging (capacity). -/
theorem imaging_weakConstricts_iff {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (ν : Set Ω → ℝ) (f : Finset Ω → Finset Ω → ℝ) (A : Set Ω) :
    WeakConstricts ν (conjugateCap ν) (imagingLowerProb ν f) (imagingUpperProb ν f) A ↔
      ((0 < ∑ B ∈ @Finset.filter (Finset Ω) (fun B ↦ (B : Set Ω) ⊆ A) (Classical.decPred _)
          Finset.univ, ((∑ X : Finset Ω, f B X * finsetMass ν X) - finsetMass ν B)) ∧
        (0 ≤ ∑ B ∈ @Finset.filter (Finset Ω) (fun B ↦ (B : Set Ω) ⊆ Aᶜ) (Classical.decPred _)
          Finset.univ, ((∑ X : Finset Ω, f B X * finsetMass ν X) - finsetMass ν B))) ∨
      ((0 ≤ ∑ B ∈ @Finset.filter (Finset Ω) (fun B ↦ (B : Set Ω) ⊆ A) (Classical.decPred _)
          Finset.univ, ((∑ X : Finset Ω, f B X * finsetMass ν X) - finsetMass ν B)) ∧
        (0 < ∑ B ∈ @Finset.filter (Finset Ω) (fun B ↦ (B : Set Ω) ⊆ Aᶜ) (Classical.decPred _)
          Finset.univ, ((∑ X : Finset Ω, f B X * finsetMass ν X) - finsetMass ν B))) := by
  simp only [weakConstricts_iff, ← sub_pos (a := imagingLowerProb ν f A),
    ← sub_nonneg (a := imagingLowerProb ν f A), ← sub_pos (a := conjugateCap ν A),
    ← sub_nonneg (a := conjugateCap ν A), imagingLowerProb_sub_eq_sum,
    conjugateCap_sub_imagingUpperProb_eq_sum]

/-- Finset-powerset form of `imaging_strictConstricts_iff` for `A : Finset Ω`. -/
theorem imaging_strictConstricts_finset_iff {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (ν : Set Ω → ℝ) (f : Finset Ω → Finset Ω → ℝ) (A : Finset Ω) :
    StrictConstricts ν (conjugateCap ν) (imagingLowerProb ν f) (imagingUpperProb ν f)
        (A : Set Ω) ↔
      (0 < ∑ B ∈ A.powerset, ((∑ X : Finset Ω, f B X * finsetMass ν X) - finsetMass ν B)) ∧
        (0 < ∑ B ∈ Aᶜ.powerset, ((∑ X : Finset Ω, f B X * finsetMass ν X) - finsetMass ν B)) := by
  have hsub : ∀ U : Finset Ω, imagingLowerProb ν f (U : Set Ω) - ν (U : Set Ω) =
      ∑ B ∈ U.powerset, ((∑ X : Finset Ω, f B X * finsetMass ν X) - finsetMass ν B) := fun U ↦ by
    rw [imagingLowerProb_apply, beliefOfMass_coe, apply_coe_eq_sum_finsetMass ν U,
      ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun B _ ↦ by rw [imagingMass_apply]
  rw [strictConstricts_iff, ← sub_pos (a := imagingLowerProb ν f (A : Set Ω)),
    ← sub_pos (a := conjugateCap ν (A : Set Ω)), imagingUpperProb_apply, conjugateCap_apply,
    conjugateCap_apply, sub_sub_sub_cancel_left, ← Finset.coe_compl, hsub A, hsub Aᶜ]

/-- Credal `compatibleCore ν` form of Gärdenfors' generalized imaging constriction criterion. -/
theorem imaging_strictConstrictsCredal_iff {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] {ν : Set Ω → ℝ} (hbel : IsBeliefFunction ν)
    (f : Finset Ω → Finset Ω → ℝ) (A : Set Ω) :
    StrictConstrictsCredal (compatibleCore ν) (imagingLowerProb ν f) (imagingUpperProb ν f) A ↔
      (0 < ∑ B ∈ @Finset.filter (Finset Ω) (fun B ↦ (B : Set Ω) ⊆ A) (Classical.decPred _)
          Finset.univ, ((∑ X : Finset Ω, f B X * finsetMass ν X) - finsetMass ν B)) ∧
        (0 < ∑ B ∈ @Finset.filter (Finset Ω) (fun B ↦ (B : Set Ω) ⊆ Aᶜ) (Classical.decPred _)
          Finset.univ, ((∑ X : Finset Ω, f B X * finsetMass ν X) - finsetMass ν B)) := by
  rw [strictConstrictsCredal_iff, (credalLowerProb_compatibleCore_of_isBeliefFunction hbel).2 A,
    credalUpperProb_compatibleCore_of_isBeliefFunction hbel A, ← strictConstricts_iff]
  exact imaging_strictConstricts_iff ν f A

/-- Core-to-core credal form of Gärdenfors' generalized imaging constriction criterion. -/
theorem imaging_strictConstricts_compatibleCore_iff {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] {ν : Set Ω → ℝ} (hbel : IsBeliefFunction ν)
    {E : Set Ω} {f : Finset Ω → Finset Ω → ℝ} (hf : IsImagingKernel E f) (A : Set Ω) :
    StrictConstricts (credalLowerProb (compatibleCore ν)) (credalUpperProb (compatibleCore ν))
        (credalLowerProb (compatibleCore (imagingLowerProb ν f)))
        (credalUpperProb (compatibleCore (imagingLowerProb ν f))) A ↔
      (0 < ∑ B ∈ @Finset.filter (Finset Ω) (fun B ↦ (B : Set Ω) ⊆ A) (Classical.decPred _)
          Finset.univ, ((∑ X : Finset Ω, f B X * finsetMass ν X) - finsetMass ν B)) ∧
        (0 < ∑ B ∈ @Finset.filter (Finset Ω) (fun B ↦ (B : Set Ω) ⊆ Aᶜ) (Classical.decPred _)
          Finset.univ, ((∑ X : Finset Ω, f B X * finsetMass ν X) - finsetMass ν B)) := by
  have him := credalLowerProb_compatibleCore_imagingLowerProb hbel hf
  rw [strictConstricts_iff, him.2.1 A, him.2.2 A, ← strictConstrictsCredal_iff]
  exact imaging_strictConstrictsCredal_iff hbel f A

/-- Existence of an imaging kernel whenever `0 < ν E` for a belief function `ν`. -/
theorem exists_isImagingKernel_of_pos {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    {ν : Set Ω → ℝ} (hbel : IsBeliefFunction ν) {E : Set Ω} (hE : 0 < ν E) :
    ∃ f : Finset Ω → Finset Ω → ℝ, IsImagingKernel E f := by
  refine exists_isImagingKernel_of_nonempty (Set.nonempty_iff_ne_empty.mpr fun h ↦ ?_)
  rw [h, hbel.isNormChoquetCapacity.apply_empty] at hE; exact lt_irrefl 0 hE

/-- Partition-wide Gärdenfors imaging constriction criterion (capacity form). -/
theorem imaging_partition_strictConstricts_iff {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω]
    (ν : Set Ω → ℝ) (f : ι → Finset Ω → Finset Ω → ℝ) (A : Set Ω) :
    (∀ i : ι, StrictConstricts ν (conjugateCap ν)
        (imagingLowerProb ν (f i)) (imagingUpperProb ν (f i)) A) ↔
      ∀ i : ι,
        (0 < ∑ B ∈ @Finset.filter (Finset Ω) (fun B ↦ (B : Set Ω) ⊆ A) (Classical.decPred _)
            Finset.univ, ((∑ X : Finset Ω, f i B X * finsetMass ν X) - finsetMass ν B)) ∧
          (0 < ∑ B ∈ @Finset.filter (Finset Ω) (fun B ↦ (B : Set Ω) ⊆ Aᶜ) (Classical.decPred _)
            Finset.univ, ((∑ X : Finset Ω, f i B X * finsetMass ν X) - finsetMass ν B)) :=
  forall_congr' fun i ↦ imaging_strictConstricts_iff ν (f i) A

/-- Partition-wide Gärdenfors imaging constriction criterion (`compatibleCore ν` form). -/
theorem imaging_partition_strictConstrictsCredal_iff {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] {ν : Set Ω → ℝ} (hbel : IsBeliefFunction ν)
    (f : ι → Finset Ω → Finset Ω → ℝ) (A : Set Ω) :
    (∀ i : ι, StrictConstrictsCredal (compatibleCore ν)
        (imagingLowerProb ν (f i)) (imagingUpperProb ν (f i)) A) ↔
      ∀ i : ι,
        (0 < ∑ B ∈ @Finset.filter (Finset Ω) (fun B ↦ (B : Set Ω) ⊆ A) (Classical.decPred _)
            Finset.univ, ((∑ X : Finset Ω, f i B X * finsetMass ν X) - finsetMass ν B)) ∧
          (0 < ∑ B ∈ @Finset.filter (Finset Ω) (fun B ↦ (B : Set Ω) ⊆ Aᶜ) (Classical.decPred _)
            Finset.univ, ((∑ X : Finset Ω, f i B X * finsetMass ν X) - finsetMass ν B)) :=
  forall_congr' fun i ↦ imaging_strictConstrictsCredal_iff hbel (f i) A

/-- Partition-wide Gärdenfors imaging constriction criterion (core-to-core `compatibleCore`). -/
theorem imaging_partition_strictConstricts_compatibleCore_iff {Ω ι : Type*} [Fintype Ω]
    [DecidableEq Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] {ν : Set Ω → ℝ}
    (hbel : IsBeliefFunction ν) {E : ι → Set Ω} {f : ι → Finset Ω → Finset Ω → ℝ}
    (hf : ∀ i, IsImagingKernel (E i) (f i)) (A : Set Ω) :
    (∀ i : ι, StrictConstricts (credalLowerProb (compatibleCore ν))
        (credalUpperProb (compatibleCore ν))
        (credalLowerProb (compatibleCore (imagingLowerProb ν (f i))))
        (credalUpperProb (compatibleCore (imagingLowerProb ν (f i)))) A) ↔
      ∀ i : ι,
        (0 < ∑ B ∈ @Finset.filter (Finset Ω) (fun B ↦ (B : Set Ω) ⊆ A) (Classical.decPred _)
            Finset.univ, ((∑ X : Finset Ω, f i B X * finsetMass ν X) - finsetMass ν B)) ∧
          (0 < ∑ B ∈ @Finset.filter (Finset Ω) (fun B ↦ (B : Set Ω) ⊆ Aᶜ) (Classical.decPred _)
            Finset.univ, ((∑ X : Finset Ω, f i B X * finsetMass ν X) - finsetMass ν B)) :=
  forall_congr' fun i ↦ imaging_strictConstricts_compatibleCore_iff hbel (hf i) A

private def w3MassN (B : Finset (Fin 3)) : ℕ :=
  if B = {0} ∨ B = {2} then 1 else if B = {0, 1} then 2 else 0

private def w3KernelN (B X : Finset (Fin 3)) : ℕ :=
  if B = {0} then (if X = {0} then 2 else if X = {1} ∨ X = {0, 1} then 0 else 1)
  else if B = {1} then (if X = {1} then 2 else if X = {0} then 0 else 1)
  else if B = {0, 1} then (if X = {0, 1} then 1 else 0) else 0

/-- Concrete `Fin 3` witness of strict imaging constriction (`E = {0, 1}`, `A = {0}`,
prior `[1/4, 3/4]`, posterior `[3/8, 5/8]`, capacity and `compatibleCore` forms). -/
theorem imaging_strictConstricts_witness :
    ∃ (ν : Set (Fin 3) → ℝ) (A E : Set (Fin 3)) (f : Finset (Fin 3) → Finset (Fin 3) → ℝ),
      IsBeliefFunction ν ∧ 0 < ν E ∧ 0 < ν Eᶜ ∧ IsImagingKernel E f ∧
      ν A = 1 / 4 ∧ conjugateCap ν A = 3 / 4 ∧
      imagingLowerProb ν f A = 3 / 8 ∧ imagingUpperProb ν f A = 5 / 8 ∧
      StrictConstricts ν (conjugateCap ν) (imagingLowerProb ν f) (imagingUpperProb ν f) A ∧
      StrictConstrictsCredal (compatibleCore ν)
        (imagingLowerProb ν f) (imagingUpperProb ν f) A ∧
      StrictConstricts (credalLowerProb (compatibleCore ν)) (credalUpperProb (compatibleCore ν))
        (credalLowerProb (compatibleCore (imagingLowerProb ν f)))
        (credalUpperProb (compatibleCore (imagingLowerProb ν f))) A := by
  let Ef : Finset (Fin 3) := {0, 1}
  let Af : Finset (Fin 3) := {0}
  let m : Finset (Fin 3) → ℝ := fun B ↦ (w3MassN B : ℝ) / 4
  let f : Finset (Fin 3) → Finset (Fin 3) → ℝ := fun B X ↦ (w3KernelN B X : ℝ) / 2
  let ν := beliefOfMass m
  have hbel : IsBeliefFunction ν := isBeliefFunction_beliefOfMass
    (by simp [m, show w3MassN ∅ = 0 from by decide]) (by simp only [m, ← Finset.sum_div,
      ← Nat.cast_sum, show ∑ B, w3MassN B = 4 from by decide]; norm_num)
    (fun _ ↦ div_nonneg (Nat.cast_nonneg _) (by norm_num))
  have hf : IsImagingKernel (Ef : Set (Fin 3)) f := by
    refine isImagingKernel_iff.mpr ⟨fun B X ↦ ⟨div_nonneg (Nat.cast_nonneg _) (by norm_num),
      div_le_one_of_le₀ (by norm_cast; exact show w3KernelN B X ≤ 2 by revert B X; decide)
        (by norm_num)⟩, fun X ↦ ?_, fun B X hB ↦ ?_, fun X ↦ ?_⟩
    · simp only [f, ← Finset.sum_div, ← Nat.cast_sum,
        show ∑ B, w3KernelN B X = 2 from by revert X; decide]; norm_num
    · rw [← Finset.coe_compl, Finset.coe_subset] at hB
      simp [f, show w3KernelN B X = 0 from by revert B X hB; decide]
    · simp [f, show w3KernelN ∅ X = 0 from by revert X; decide]
  have heval_m : ∀ (U : Finset (Fin 3)) (n : ℕ),
      (∑ B ∈ U.powerset, w3MassN B = n) → ν (U : Set (Fin 3)) = (n : ℝ) / 4 := fun U n hn ↦ by
    dsimp only [ν]; rw [beliefOfMass_coe]; simp only [m, ← Finset.sum_div, ← Nat.cast_sum, hn]
  have heval_im : ∀ (U : Finset (Fin 3)) (n : ℕ),
      (∑ B ∈ U.powerset, ∑ X : Finset (Fin 3), w3KernelN B X * w3MassN X = n) →
      imagingLowerProb ν f (U : Set (Fin 3)) = (n : ℝ) / 8 := fun U n hn ↦ by
    dsimp only [ν]; rw [imagingLowerProb_apply, beliefOfMass_coe, finsetMass_beliefOfMass m]
    have hmul : ∀ B X, f B X * m X = ((w3KernelN B X * w3MassN X : ℕ) : ℝ) / 8 := fun B X ↦ by
      simp only [f, m, Nat.cast_mul]; ring
    simp only [imagingMass_apply, hmul, ← Finset.sum_div, ← Nat.cast_sum, hn]
  have hvA : ν (Af : Set _) = 1 / 4 := by rw [heval_m Af 1 (by decide)]; norm_num
  have hca : conjugateCap ν (Af : Set _) = 3 / 4 := by
    rw [conjugateCap_apply, ← Finset.coe_compl, heval_m Afᶜ 1 (by decide)]; norm_num
  have hiLA : imagingLowerProb ν f (Af : Set _) = 3 / 8 := by
    rw [heval_im Af 3 (by decide)]; norm_num
  have hiUA : imagingUpperProb ν f (Af : Set _) = 5 / 8 := by
    rw [imagingUpperProb_apply, conjugateCap_apply, ← Finset.coe_compl,
      heval_im Afᶜ 3 (by decide)]; norm_num
  have hsc : StrictConstricts ν (conjugateCap ν) (imagingLowerProb ν f) (imagingUpperProb ν f)
      (Af : Set _) := strictConstricts_iff.mpr ⟨by linarith, by linarith⟩
  have hlo := (credalLowerProb_compatibleCore_of_isBeliefFunction hbel).2
  have hhi := credalUpperProb_compatibleCore_of_isBeliefFunction hbel
  exact ⟨ν, (Af : Set _), (Ef : Set _), f, hbel,
    by rw [heval_m Ef 3 (by decide)]; norm_num,
    by rw [← Finset.coe_compl, heval_m Efᶜ 1 (by decide)]; norm_num, hf, hvA, hca, hiLA, hiUA,
    hsc, strictConstrictsCredal_iff.mpr (by rw [hlo, hhi]; exact strictConstricts_iff.mp hsc),
    strictConstricts_iff.mpr (by
      have him := credalLowerProb_compatibleCore_imagingLowerProb hbel hf
      rw [hlo, hhi, him.2.1, him.2.2]; exact strictConstricts_iff.mp hsc)⟩

end GardenforsImagingConstriction

end Papers.arxiv_2301_05655
