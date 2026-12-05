module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert L. Strawderman, Benjamin R. Baer,
   "On the Role of Volterra Integral Equations in Self-Consistent, Product-Limit, Inverse
   Probability of Censoring Weighted, and Redistribution-to-the-Right Estimators for the
   Survival Function", arXiv:2301.09020 (v1), https://arxiv.org/abs/2301.09020. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Survival.ProductIntegral
public import Papers.arxiv_2301_09020.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inverse Probability of Censoring Weighted and Product-Limit Estimators

Formalization under standard Lean axioms of Section 2.3 and the
Supplementary Appendix of Robert L. Strawderman and Benjamin R. Baer, *On the Role of Volterra
Integral Equations in Self-Consistent, Product-Limit, Inverse Probability of Censoring Weighted,
and Redistribution-to-the-Right Estimators for the Survival Function* (`arXiv:2301.09020v1`).

## Main declarations

- `Papers.arxiv_2301_09020.plCdf`, `Papers.arxiv_2301_09020.ipcwCdf`, and
  `Papers.arxiv_2301_09020.ipcwSurvival`: the product-limit CDF estimator
  $\widehat{F}_{\mathrm{PL}}(t) = 1 - \widehat{S}_{\mathrm{PL}}(t)$, the IPCW CDF estimator
  $\widehat{F}_{\mathrm{IPCW}}(t)$, and the direct IPCW survival estimator
  $\widetilde{S}_{\mathrm{IPCW}}(t)$.
- `Papers.arxiv_2301_09020.leftLim_censorKaplanMeier_pos_of_le_sup'` and
  `Papers.arxiv_2301_09020.leftLim_kaplanMeier_eq_atRiskCount_div_leftLim_censorKaplanMeier`:
  positivity of $\widehat{K}(u-)$ for $u \le X_{(m)}$ and Gill's predictable quotient identity
  $\widehat{S}_{\mathrm{PL}}(u-) = (Y(u)/n)/\widehat{K}(u-)$ on $u \le X_{(m)}$.
- `Papers.arxiv_2301_09020.one_sub_kaplanMeier_eq_integral_inv_leftLim_censorKaplanMeier`,
  `Papers.arxiv_2301_09020.plCdf_eq_ipcwCdf`, and
  `Papers.arxiv_2301_09020.kaplanMeier_eq_one_sub_total_ipcw_add_ipcwSurvival`: Volterra
  integral representation (`\eqref{VoltS}`), equivalence $\widehat{F}_{\mathrm{PL}} =
  \widehat{F}_{\mathrm{IPCW}}$ (Proposition 3), and decomposition
  `\eqref{bigres}`.
- `Papers.arxiv_2301_09020.sum_ipcw_weights_add_last_censor_eq_one`,
  `Papers.arxiv_2301_09020.sum_ipcw_weights_eq_one_iff`, and
  `Papers.arxiv_2301_09020.ipcwSurvival_eq_one_sub_ipcwCdf_iff`: total IPCW weight identity
  `\eqref{eq:keysum}`, unit-weight characterization `\eqref{eq:keysum2}`, Proposition 4, and
  right-tail equivalences and separation at $X_{(m)}$.
- `Papers.arxiv_2301_09020.atRiskPlusCount_div_card_jump`,
  `Papers.arxiv_2301_09020.oakes_product_jump`,
  `Papers.arxiv_2301_09020.oakes_km_jump_eq`, and
  `Papers.arxiv_2301_09020.plCdf_eq_ipcwCdf_via_oakes`: Oakes's jump-decomposition alternative
  proof of Proposition 3 (`\eqref{eq:oakes1}`–`\eqref{eq:oakes2}`), including the simplification
  under no common discontinuities.
- `Papers.arxiv_2301_09020.maxEventTime`,
  `Papers.arxiv_2301_09020.kaplanMeier_maxEventTime_eq_zero_iff`, and
  `Papers.arxiv_2301_09020.sum_ipcw_weights_eq_one_iff_via_maxEventTime`: last-failure-time
  $X_{(f)}$ alternative proof of Proposition 4.

## Source correspondence

Cited from compiled `main.tex` (`arXiv:2301.09020v1`):
- Section 2.3: overall subsection scope.
- `\eqref{VoltS}`, `\eqref{eq:ipcw-defs}`: `plCdf`, `ipcwCdf`,
  `one_sub_kaplanMeier_eq_integral_inv_leftLim_censorKaplanMeier`.
- Proposition 3: `plCdf_eq_ipcwCdf`, `plCdf_eq_ipcwCdf_forall`.
- `\eqref{bigres}`: `ipcwSurvival`, `kaplanMeier_eq_one_sub_ipcwCdf`,
  `kaplanMeier_eq_one_sub_total_ipcw_add_ipcwSurvival`.
- Proposition 4, `\eqref{eq:keysum}`, `\eqref{eq:keysum2}`:
  `sum_ipcw_weights_add_last_censor_eq_one`, `sum_ipcw_weights_eq_one_iff`,
  `ipcwSurvival_eq_one_sub_ipcwCdf_iff`, and right-tail equivalences and separation at $X_{(m)}$.
- Supplementary Appendix (Oakes proof of Proposition 3, `\eqref{eq:oakes1}`–`\eqref{eq:oakes2}`):
  `atRiskPlusCount_div_card_jump`, `oakes_product_jump`, `oakes_km_jump_eq`,
  `oakes_km_jump_eq_of_no_common_discontinuities`, `plCdf_eq_ipcwCdf_via_oakes`.
- Supplementary Appendix (last-failure-time proof of Proposition 4): `maxEventTime`,
  `maxEventTime_le_sup'`, `ipcwSurvival_maxEventTime_eq_zero`,
  `kaplanMeier_maxEventTime_eq_kaplanMeier_sup'`, `kaplanMeier_maxEventTime_eq_zero_iff`,
  `sum_ipcw_weights_eq_one_iff_via_maxEventTime`.

## Formalization Notes

None.
-/

open Filter Function MeasureTheory PaperLib.MeasureTheory ProbabilityTheory Set
open scoped Topology

public section

namespace Papers.arxiv_2301_09020

/-! ### Private fiberwise summation and support helpers -/

private lemma sum_ite_event_filter_eq_sum_eventCountAt {ι : Type*} [Fintype ι]
    (X : ι → ℝ) (D : ι → Bool) (P : ℝ → Prop) [DecidablePred P] (g : ℝ → ℝ) :
    (∑ i : ι, if D i = true ∧ P (X i) then g (X i) else 0) =
      ∑ u ∈ (eventTimeFinset X D).filter P, (eventCountAt X D u : ℝ) * g u := by
  classical
  let A : Finset ι := Finset.univ.filter fun i ↦ D i = true ∧ P (X i)
  have hLHS : (∑ i : ι, if D i = true ∧ P (X i) then g (X i) else 0) = ∑ i ∈ A, g (X i) := by
    rw [← Finset.sum_filter]
  have himg : ∀ i ∈ A, X i ∈ (eventTimeFinset X D).filter P := fun i hi ↦ by
    obtain ⟨hD, hP⟩ := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨mem_eventTimeFinset_iff.mpr ⟨i, hD, rfl⟩, hP⟩
  rw [hLHS, ← Finset.sum_fiberwise_of_maps_to himg fun i ↦ g (X i)]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hPu : P u := (Finset.mem_filter.mp hu).2
  have hfib : A.filter (fun i ↦ X i = u) = Finset.univ.filter fun i ↦ X i = u ∧ D i = true := by
    ext i
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨⟨hD, _⟩, hX⟩ ↦ ⟨hX, hD⟩, fun ⟨hX, hD⟩ ↦ ⟨⟨hD, hX.symm ▸ hPu⟩, hX⟩⟩
  have hsum : (∑ i ∈ A.filter (fun i ↦ X i = u), g (X i)) =
      ∑ _i ∈ A.filter (fun i ↦ X i = u), g u :=
    Finset.sum_congr rfl fun i hi ↦ congrArg g (Finset.mem_filter.mp hi).2
  rw [hsum, Finset.sum_const, nsmul_eq_mul, hfib, ← eventCountAt_def]

private lemma sum_ite_event_eq_sum_eventCountAt {ι : Type*} [Fintype ι]
    (X : ι → ℝ) (D : ι → Bool) (g : ℝ → ℝ) :
    (∑ i : ι, if D i = true then g (X i) else 0) =
      ∑ u ∈ eventTimeFinset X D, (eventCountAt X D u : ℝ) * g u := by
  have h := sum_ite_event_filter_eq_sum_eventCountAt X D (fun _ ↦ True) g
  simpa using h

private lemma sum_ite_event_le_eq_sum_eventCountAt {ι : Type*} [Fintype ι]
    (X : ι → ℝ) (D : ι → Bool) (t : ℝ) (g : ℝ → ℝ) :
    (∑ i : ι, if D i = true ∧ X i ≤ t then g (X i) else 0) =
      ∑ u ∈ (eventTimeFinset X D).filter (· ≤ t), (eventCountAt X D u : ℝ) * g u :=
  sum_ite_event_filter_eq_sum_eventCountAt X D (· ≤ t) g

private lemma eventMeasure_Ioc_sdiff_eq_zero {ι : Type*} [Fintype ι]
    (X : ι → ℝ) (D : ι → Bool) (t : ℝ) :
    eventMeasure X D (Set.Ioc 0 t \ (eventTimeFinset X D : Set ℝ)) = 0 :=
  measure_mono_null (sdiff_subset_sdiff_left (Set.subset_univ _))
    (eventMeasure_sdiff_eventTimeFinset X D)

private lemma filter_Ioc_zero_eventTimeFinset {ι : Type*} [Fintype ι]
    {X : ι → ℝ} (D : ι → Bool) (hX : ∀ i, 0 < X i) (t : ℝ) :
    (eventTimeFinset X D).filter (fun u ↦ 0 < u ∧ u ≤ t) =
      (eventTimeFinset X D).filter (· ≤ t) := by
  ext u
  simp only [Finset.mem_filter]
  refine ⟨fun ⟨hu, _, hut⟩ ↦ ⟨hu, hut⟩, fun ⟨hu, hut⟩ ↦ ?_⟩
  obtain ⟨i, _, rfl⟩ := mem_eventTimeFinset_iff.mp hu
  exact ⟨hu, hX i, hut⟩

private lemma censorKaplanMeier_comp_equiv_fun {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : ι' ≃ ι) (X : ι → ℝ) (D : ι → Bool) :
    censorKaplanMeier (X ∘ e) (D ∘ e) = censorKaplanMeier X D := by
  ext t
  exact censorKaplanMeier_comp_equiv e X D t

private lemma inv_leftLim_censorKaplanMeier_nonneg {ι : Type*} [Fintype ι]
    (X : ι → ℝ) (D : ι → Bool) (u : ℝ) :
    0 ≤ (leftLim (censorKaplanMeier X D) u)⁻¹ := by
  refine inv_nonneg.mpr ?_
  rw [leftLim_censorKaplanMeier]
  exact Finset.prod_nonneg fun v _ ↦ by
    have hle : (censorCountAt X D v : ℝ) ≤ (censorAtRiskCount X D v : ℝ) :=
      Nat.cast_le.mpr (censorCountAt_le_censorAtRiskCount X D v)
    rcases Nat.eq_zero_or_pos (censorAtRiskCount X D v) with h0 | hpos
    · simp [h0]
    · exact sub_nonneg.mpr ((div_le_one (Nat.cast_pos.mpr hpos)).mpr hle)

private lemma atRiskCount_sup'_pos {ι : Type*} [Fintype ι] [Nonempty ι] (X : ι → ℝ) :
    0 < atRiskCount X (Finset.univ.sup' Finset.univ_nonempty X) := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty X
  rw [atRiskCount_def]
  exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj.le⟩⟩

/-! ### IPCW and product-limit estimators, positivity, and predictable boundary identities -/

section EstimatorsAndLeftLimits

variable {ι : Type*} [Fintype ι]

/-- Product-limit cumulative distribution function estimator
$\widehat{F}_{\mathrm{PL}}(t) = 1 - \widehat{S}_{\mathrm{PL}}(t)$. -/
noncomputable def plCdf (X : ι → ℝ) (D : ι → Bool) (t : ℝ) : ℝ :=
  1 - kaplanMeier X D t

/-- Definitional expansion of `plCdf`. -/
theorem plCdf_def (X : ι → ℝ) (D : ι → Bool) (t : ℝ) :
    plCdf X D t = 1 - kaplanMeier X D t := by rfl

/-- The product-limit CDF estimator is everywhere nonnegative. -/
theorem plCdf_nonneg (X : ι → ℝ) (D : ι → Bool) (t : ℝ) : 0 ≤ plCdf X D t := by
  rw [plCdf_def]
  exact sub_nonneg.mpr (kaplanMeier_le_one X D t)

/-- The product-limit CDF estimator is everywhere bounded above by `1`. -/
theorem plCdf_le_one (X : ι → ℝ) (D : ι → Bool) (t : ℝ) : plCdf X D t ≤ 1 := by
  rw [plCdf_def]
  exact sub_le_self 1 (kaplanMeier_nonneg X D t)

/-- The product-limit CDF estimator `t ↦ plCdf X D t` is monotone on `ℝ`. -/
theorem monotone_plCdf (X : ι → ℝ) (D : ι → Bool) : Monotone (plCdf X D) := by
  intro t₁ t₂ hle
  rw [plCdf_def, plCdf_def]
  exact sub_le_sub_left (antitone_kaplanMeier X D hle) 1

/-- Reindexing invariance of `plCdf` under an equivalence `e : ι' ≃ ι`. -/
@[simp]
theorem plCdf_comp_equiv {ι' : Type*} [Fintype ι']
    (e : ι' ≃ ι) (X : ι → ℝ) (D : ι → Bool) (t : ℝ) :
    plCdf (X ∘ e) (D ∘ e) t = plCdf X D t := by
  rw [plCdf_def, plCdf_def, kaplanMeier_comp_equiv]

/-- When all uncensored observations occur strictly after `t`, `plCdf X D t = 0`. -/
theorem plCdf_eq_zero_of_forall_gt {X : ι → ℝ} {D : ι → Bool} {t : ℝ}
    (h : ∀ i, D i = true → t < X i) : plCdf X D t = 0 := by
  rw [plCdf_def, kaplanMeier_eq_one_of_forall_gt h, sub_self]

/-- When all observations are strictly positive, `plCdf X D 0 = 0`. -/
theorem plCdf_zero_eq_zero {X : ι → ℝ} (D : ι → Bool) (hX : ∀ i, 0 < X i) :
    plCdf X D 0 = 0 :=
  plCdf_eq_zero_of_forall_gt fun i _ ↦ hX i

/-- Inverse probability of censoring weighted (IPCW) CDF estimator
$\widehat{F}_{\mathrm{IPCW}}(t) =
n^{-1} \sum_{i} D_i \mathbf{1}_{X_i \le t} / \widehat{K}(X_i-)$. -/
noncomputable def ipcwCdf (X : ι → ℝ) (D : ι → Bool) (t : ℝ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ *
    ∑ i : ι, if D i = true ∧ X i ≤ t then (leftLim (censorKaplanMeier X D) (X i))⁻¹ else 0

/-- Definitional expansion of `ipcwCdf`. -/
theorem ipcwCdf_def (X : ι → ℝ) (D : ι → Bool) (t : ℝ) :
    ipcwCdf X D t = (Fintype.card ι : ℝ)⁻¹ *
      ∑ i : ι, if D i = true ∧ X i ≤ t then (leftLim (censorKaplanMeier X D) (X i))⁻¹ else 0 := by
  rfl

/-- The IPCW CDF estimator is everywhere nonnegative. -/
theorem ipcwCdf_nonneg (X : ι → ℝ) (D : ι → Bool) (t : ℝ) : 0 ≤ ipcwCdf X D t := by
  rw [ipcwCdf_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
  split_ifs
  · exact inv_leftLim_censorKaplanMeier_nonneg X D (X i)
  · exact le_rfl

/-- The IPCW CDF estimator `t ↦ ipcwCdf X D t` is monotone on `ℝ`. -/
theorem monotone_ipcwCdf (X : ι → ℝ) (D : ι → Bool) : Monotone (ipcwCdf X D) := by
  intro t₁ t₂ hle
  rw [ipcwCdf_def, ipcwCdf_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
  split_ifs with h₁ h₂ h₂
  · exact le_rfl
  · exact absurd ⟨h₁.1, h₁.2.trans hle⟩ h₂
  · exact inv_leftLim_censorKaplanMeier_nonneg X D (X i)
  · exact le_rfl

/-- Reindexing invariance of `ipcwCdf` under an equivalence `e : ι' ≃ ι`. -/
@[simp]
theorem ipcwCdf_comp_equiv {ι' : Type*} [Fintype ι']
    (e : ι' ≃ ι) (X : ι → ℝ) (D : ι → Bool) (t : ℝ) :
    ipcwCdf (X ∘ e) (D ∘ e) t = ipcwCdf X D t := by
  rw [ipcwCdf_def, ipcwCdf_def, Fintype.card_congr e, censorKaplanMeier_comp_equiv_fun]
  congr 1
  exact Fintype.sum_equiv e _ _ fun i ↦ rfl

/-- When all uncensored observations occur strictly after `t`, `ipcwCdf X D t = 0`. -/
theorem ipcwCdf_eq_zero_of_forall_gt {X : ι → ℝ} {D : ι → Bool} {t : ℝ}
    (h : ∀ i, D i = true → t < X i) : ipcwCdf X D t = 0 := by
  rw [ipcwCdf_def]
  have hsum : (∑ i : ι, if D i = true ∧ X i ≤ t then
      (leftLim (censorKaplanMeier X D) (X i))⁻¹ else 0) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      by_cases hcond : D i = true ∧ X i ≤ t
      · exact absurd hcond.2 (not_le.mpr (h i hcond.1))
      · exact ite_eq_right hcond
  rw [hsum, mul_zero]

/-- When all observations are strictly positive, `ipcwCdf X D 0 = 0`. -/
theorem ipcwCdf_zero_eq_zero {X : ι → ℝ} (D : ι → Bool) (hX : ∀ i, 0 < X i) :
    ipcwCdf X D 0 = 0 :=
  ipcwCdf_eq_zero_of_forall_gt fun i _ ↦ hX i

/-- Direct IPCW survival estimator
$\widetilde{S}_{\mathrm{IPCW}}(t) =
n^{-1} \sum_{i} D_i \mathbf{1}_{X_i > t} / \widehat{K}(X_i-)$. -/
noncomputable def ipcwSurvival (X : ι → ℝ) (D : ι → Bool) (t : ℝ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ *
    ∑ i : ι, if D i = true ∧ t < X i then (leftLim (censorKaplanMeier X D) (X i))⁻¹ else 0

/-- Definitional expansion of `ipcwSurvival`. -/
theorem ipcwSurvival_def (X : ι → ℝ) (D : ι → Bool) (t : ℝ) :
    ipcwSurvival X D t = (Fintype.card ι : ℝ)⁻¹ *
      ∑ i : ι, if D i = true ∧ t < X i then (leftLim (censorKaplanMeier X D) (X i))⁻¹ else 0 := by
  rfl

/-- The direct IPCW survival estimator is everywhere nonnegative. -/
theorem ipcwSurvival_nonneg (X : ι → ℝ) (D : ι → Bool) (t : ℝ) : 0 ≤ ipcwSurvival X D t := by
  rw [ipcwSurvival_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
  split_ifs
  · exact inv_leftLim_censorKaplanMeier_nonneg X D (X i)
  · exact le_rfl

/-- The direct IPCW survival estimator `t ↦ ipcwSurvival X D t` is antitone on `ℝ`. -/
theorem antitone_ipcwSurvival (X : ι → ℝ) (D : ι → Bool) : Antitone (ipcwSurvival X D) := by
  intro t₁ t₂ hle
  rw [ipcwSurvival_def, ipcwSurvival_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
  split_ifs with h₂ h₁ h₁
  · exact le_rfl
  · exact absurd ⟨h₂.1, hle.trans_lt h₂.2⟩ h₁
  · exact inv_leftLim_censorKaplanMeier_nonneg X D (X i)
  · exact le_rfl

/-- Reindexing invariance of `ipcwSurvival` under an equivalence `e : ι' ≃ ι`. -/
@[simp]
theorem ipcwSurvival_comp_equiv {ι' : Type*} [Fintype ι']
    (e : ι' ≃ ι) (X : ι → ℝ) (D : ι → Bool) (t : ℝ) :
    ipcwSurvival (X ∘ e) (D ∘ e) t = ipcwSurvival X D t := by
  rw [ipcwSurvival_def, ipcwSurvival_def, Fintype.card_congr e, censorKaplanMeier_comp_equiv_fun]
  congr 1
  exact Fintype.sum_equiv e _ _ fun i ↦ rfl

/-- Whenever `t` is at least the sample maximum `sup' X`, `ipcwSurvival X D t = 0`. -/
theorem ipcwSurvival_eq_zero_of_sup'_le [Nonempty ι] (X : ι → ℝ) (D : ι → Bool) {t : ℝ}
    (ht : Finset.univ.sup' Finset.univ_nonempty X ≤ t) : ipcwSurvival X D t = 0 := by
  rw [ipcwSurvival_def]
  have hsum : (∑ i : ι, if D i = true ∧ t < X i then
      (leftLim (censorKaplanMeier X D) (X i))⁻¹ else 0) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      have hnot : ¬ (D i = true ∧ t < X i) := fun h ↦
        (h.2.trans_le (Finset.le_sup' X (Finset.mem_univ i))).not_ge ht
      exact ite_eq_right hnot
  rw [hsum, mul_zero]

/-- Partition identity decomposing the total IPCW failure-weight sum into `ipcwCdf X D t` and
`ipcwSurvival X D t`. -/
theorem ipcwCdf_add_ipcwSurvival (X : ι → ℝ) (D : ι → Bool) (t : ℝ) :
    ipcwCdf X D t + ipcwSurvival X D t =
      (Fintype.card ι : ℝ)⁻¹ *
        ∑ i : ι, (if D i = true then (leftLim (censorKaplanMeier X D) (X i))⁻¹ else 0) := by
  rw [ipcwCdf_def, ipcwSurvival_def, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hD : D i = true
  · by_cases hle : X i ≤ t
    · have hnot : ¬ t < X i := not_lt.mpr hle
      simp [hD, hle, hnot]
    · have hlt : t < X i := not_le.mp hle
      simp [hD, hle, hlt]
  · simp [hD]

/-- For every `u ≤ sup' X`, the left limit `leftLim (censorKaplanMeier X D) u` is strictly
positive. -/
theorem leftLim_censorKaplanMeier_pos_of_le_sup' [Nonempty ι] (X : ι → ℝ) (D : ι → Bool)
    {u : ℝ} (hu : u ≤ Finset.univ.sup' Finset.univ_nonempty X) :
    0 < leftLim (censorKaplanMeier X D) u := by
  refine leftLim_censorKaplanMeier_pos_of_atRiskPlusCount_pos fun v _ hvu ↦ ?_
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty X
  have hvj : v < X j := by
    have hvM : v < Finset.univ.sup' Finset.univ_nonempty X := hvu.trans_le hu
    rwa [hj] at hvM
  rw [atRiskPlusCount_def]
  exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hvj⟩⟩

/-- At every sample observation `X i`, `leftLim (censorKaplanMeier X D) (X i)` is strictly
positive. -/
theorem leftLim_censorKaplanMeier_pos_at [Nonempty ι] (X : ι → ℝ) (D : ι → Bool) (i : ι) :
    0 < leftLim (censorKaplanMeier X D) (X i) :=
  leftLim_censorKaplanMeier_pos_of_le_sup' X D (Finset.le_sup' X (Finset.mem_univ i))

/-- Predictable quotient identity for `u ≤ sup' X`:
`leftLim (kaplanMeier X D) u = ((atRiskCount X u : ℝ) / card) / leftLim (censorKaplanMeier X D) u`.
-/
theorem leftLim_kaplanMeier_eq_atRiskCount_div_leftLim_censorKaplanMeier [Nonempty ι]
    (X : ι → ℝ) (D : ι → Bool) {u : ℝ} (hu : u ≤ Finset.univ.sup' Finset.univ_nonempty X) :
    leftLim (kaplanMeier X D) u =
      ((atRiskCount X u : ℝ) / (Fintype.card ι : ℝ)) / leftLim (censorKaplanMeier X D) u := by
  have hgill := atRiskCount_div_card_eq_leftLim_kaplanMeier_mul_censorKaplanMeier X D u
  have hKpos := leftLim_censorKaplanMeier_pos_of_le_sup' X D hu
  exact eq_div_of_mul_eq hKpos.ne' hgill.symm

end EstimatorsAndLeftLimits

/-! ### Volterra representation, IPCW CDF equivalence, and decomposition identity -/

section PropositionThree

variable {ι : Type*} [Fintype ι]

/-- Evaluation of the IPCW integral over `(0, t]` against `eventMeasure X D` as `ipcwCdf X D t`. -/
theorem inv_card_mul_integral_inv_leftLim_censorKaplanMeier_eq_ipcwCdf (X : ι → ℝ) (D : ι → Bool)
    (hX : ∀ i, 0 < X i) (t : ℝ) :
    (Fintype.card ι : ℝ)⁻¹ *
        ∫ u in Ioc 0 t, (leftLim (censorKaplanMeier X D) u)⁻¹ ∂(eventMeasure X D) =
      ipcwCdf X D t := by
  have hsupp := eventMeasure_Ioc_sdiff_eq_zero X D t
  rw [setIntegral_Ioc_eq_sum_of_measure_sdiff_eq_zero (eventMeasure X D) le_rfl le_rfl hsupp,
    filter_Ioc_zero_eventTimeFinset D hX t, ipcwCdf_def,
    sum_ite_event_le_eq_sum_eventCountAt X D t fun u ↦ (leftLim (censorKaplanMeier X D) u)⁻¹]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [eventMeasure_real_singleton]

section

variable [Nonempty ι]

/-- Integral representation of `1 - kaplanMeier X D t` derived from the non-anticipating Volterra
equation and Gill's predictable quotient identity for `0 ≤ t`. -/
theorem one_sub_kaplanMeier_eq_integral_inv_leftLim_censorKaplanMeier (X : ι → ℝ) (D : ι → Bool)
    (hX : ∀ i, 0 < X i) {t : ℝ} (ht : 0 ≤ t) :
    1 - kaplanMeier X D t =
      (Fintype.card ι : ℝ)⁻¹ *
        ∫ u in Ioc 0 t, (leftLim (censorKaplanMeier X D) u)⁻¹ ∂(eventMeasure X D) := by
  have hvolt := kaplanMeier_eq_one_sub_integral X D (fun i _ ↦ hX i) ht
  have hsupp := eventMeasure_Ioc_sdiff_eq_zero X D t
  have hLHS : 1 - kaplanMeier X D t =
      ∫ u in Ioc 0 t, leftLim (kaplanMeier X D) u * (atRiskCount X u : ℝ)⁻¹ ∂(eventMeasure X D) :=
    sub_eq_of_eq_add (eq_add_of_sub_eq' hvolt.symm)
  rw [hLHS, setIntegral_Ioc_eq_sum_of_measure_sdiff_eq_zero (eventMeasure X D) le_rfl le_rfl hsupp,
    setIntegral_Ioc_eq_sum_of_measure_sdiff_eq_zero (eventMeasure X D) le_rfl le_rfl hsupp,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  obtain ⟨huD, _, _⟩ := Finset.mem_filter.mp hu
  obtain ⟨i, _, rfl⟩ := mem_eventTimeFinset_iff.mp huD
  have hYpos : (atRiskCount X (X i) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (atRiskCount_pos_of_mem_eventTimeFinset huD).ne'
  have hKpos : leftLim (censorKaplanMeier X D) (X i) ≠ 0 :=
    (leftLim_censorKaplanMeier_pos_at X D i).ne'
  have hll := leftLim_kaplanMeier_eq_atRiskCount_div_leftLim_censorKaplanMeier X D
    (Finset.le_sup' X (Finset.mem_univ i))
  rw [hll]
  field_simp

/-- Equivalence of the product-limit and IPCW CDF estimators for all `t ≥ 0`. -/
theorem plCdf_eq_ipcwCdf (X : ι → ℝ) (D : ι → Bool) (hX : ∀ i, 0 < X i) {t : ℝ} (ht : 0 ≤ t) :
    plCdf X D t = ipcwCdf X D t := by
  rw [plCdf_def, one_sub_kaplanMeier_eq_integral_inv_leftLim_censorKaplanMeier X D hX ht,
    inv_card_mul_integral_inv_leftLim_censorKaplanMeier_eq_ipcwCdf X D hX t]

/-- Equivalence of the product-limit and IPCW CDF estimators across all real `t`. -/
theorem plCdf_eq_ipcwCdf_forall (X : ι → ℝ) (D : ι → Bool) (hX : ∀ i, 0 < X i) (t : ℝ) :
    plCdf X D t = ipcwCdf X D t := by
  rcases le_or_gt 0 t with ht | ht
  · exact plCdf_eq_ipcwCdf X D hX ht
  · have hgt : ∀ i, D i = true → t < X i := fun i _ ↦ ht.trans (hX i)
    rw [plCdf_eq_zero_of_forall_gt hgt, ipcwCdf_eq_zero_of_forall_gt hgt]

/-- Representation `kaplanMeier X D t = 1 - ipcwCdf X D t` for all real `t`. -/
theorem kaplanMeier_eq_one_sub_ipcwCdf (X : ι → ℝ) (D : ι → Bool) (hX : ∀ i, 0 < X i) (t : ℝ) :
    kaplanMeier X D t = 1 - ipcwCdf X D t := by
  have h := plCdf_eq_ipcwCdf_forall X D hX t
  rw [plCdf_def] at h
  linarith

/-- Decomposition identity expressing `kaplanMeier X D t` as one minus the total IPCW failure-weight
sum plus `ipcwSurvival X D t`. -/
theorem kaplanMeier_eq_one_sub_total_ipcw_add_ipcwSurvival (X : ι → ℝ) (D : ι → Bool)
    (hX : ∀ i, 0 < X i) (t : ℝ) :
    kaplanMeier X D t =
      1 - (Fintype.card ι : ℝ)⁻¹ *
          ∑ i : ι, (if D i = true then (leftLim (censorKaplanMeier X D) (X i))⁻¹ else 0) +
        ipcwSurvival X D t := by
  have h1 := kaplanMeier_eq_one_sub_ipcwCdf X D hX t
  have h2 := ipcwCdf_add_ipcwSurvival X D t
  linarith

end

end PropositionThree

/-! ### Total IPCW weight identity and characterization of direct IPCW survival -/

section PropositionFour

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- At the sample maximum `sup' X`, the at-risk count decomposes into event and censoring counts:
`atRiskCount X M = eventCountAt X D M + censorCountAt X D M`. -/
theorem atRiskCount_sup'_eq_add_eventCountAt_censorCountAt (X : ι → ℝ) (D : ι → Bool) :
    atRiskCount X (Finset.univ.sup' Finset.univ_nonempty X) =
      eventCountAt X D (Finset.univ.sup' Finset.univ_nonempty X) +
        censorCountAt X D (Finset.univ.sup' Finset.univ_nonempty X) := by
  have h0 : atRiskPlusCount X (Finset.univ.sup' Finset.univ_nonempty X) = 0 := by
    rw [atRiskPlusCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ hlt
    exact hlt.not_ge (Finset.le_sup' X (Finset.mem_univ i))
  have h := atRiskCount_eq_add_eventCountAt_censorCountAt X D
    (Finset.univ.sup' Finset.univ_nonempty X)
  omega

/-- At the sample maximum `sup' X`, all at-risk observations are events iff no censoring occurs at
`sup' X`. -/
theorem eventCountAt_sup'_eq_atRiskCount_iff_censorCountAt_eq_zero (X : ι → ℝ) (D : ι → Bool) :
    eventCountAt X D (Finset.univ.sup' Finset.univ_nonempty X) =
        atRiskCount X (Finset.univ.sup' Finset.univ_nonempty X) ↔
      censorCountAt X D (Finset.univ.sup' Finset.univ_nonempty X) = 0 := by
  have h := atRiskCount_sup'_eq_add_eventCountAt_censorCountAt X D
  omega

private lemma kaplanMeier_sup'_eq_censorCountAt_div (X : ι → ℝ) (D : ι → Bool) :
    kaplanMeier X D (Finset.univ.sup' Finset.univ_nonempty X) =
      (censorCountAt X D (Finset.univ.sup' Finset.univ_nonempty X) : ℝ) /
        ((Fintype.card ι : ℝ) *
          leftLim (censorKaplanMeier X D) (Finset.univ.sup' Finset.univ_nonempty X)) := by
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty X
  change kaplanMeier X D M =
    (censorCountAt X D M : ℝ) / ((Fintype.card ι : ℝ) * leftLim (censorKaplanMeier X D) M)
  have hYpos : (atRiskCount X M : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (atRiskCount_sup'_pos X).ne'
  have hcard_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hKpos : leftLim (censorKaplanMeier X D) M ≠ 0 :=
    (leftLim_censorKaplanMeier_pos_of_le_sup' X D le_rfl).ne'
  have hsum : (atRiskCount X M : ℝ) =
      (eventCountAt X D M : ℝ) + (censorCountAt X D M : ℝ) := by
    exact_mod_cast atRiskCount_sup'_eq_add_eventCountAt_censorCountAt X D
  rw [kaplanMeier_eq_leftLim_mul X D M,
    leftLim_kaplanMeier_eq_atRiskCount_div_leftLim_censorKaplanMeier X D le_rfl]
  have hfac : 1 - (eventCountAt X D M : ℝ) / (atRiskCount X M : ℝ) =
      (censorCountAt X D M : ℝ) / (atRiskCount X M : ℝ) := by
    field_simp
    linarith
  rw [hfac]
  dsimp only [M] at hYpos hKpos ⊢
  field_simp

/-- Fundamental weight conservation identity relating the total IPCW failure weight sum and the
censoring count at the sample maximum `sup' X`. -/
theorem sum_ipcw_weights_add_last_censor_eq_one (X : ι → ℝ) (D : ι → Bool)
    (hX : ∀ i, 0 < X i) :
    (Fintype.card ι : ℝ)⁻¹ *
        ∑ i : ι, (if D i = true then (leftLim (censorKaplanMeier X D) (X i))⁻¹ else 0) +
      (censorCountAt X D (Finset.univ.sup' Finset.univ_nonempty X) : ℝ) /
        ((Fintype.card ι : ℝ) *
          leftLim (censorKaplanMeier X D) (Finset.univ.sup' Finset.univ_nonempty X)) = 1 := by
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty X
  have hbig := kaplanMeier_eq_one_sub_total_ipcw_add_ipcwSurvival X D hX M
  rw [ipcwSurvival_eq_zero_of_sup'_le X D le_rfl, add_zero,
    kaplanMeier_sup'_eq_censorCountAt_div X D] at hbig
  linarith

/-- The total IPCW failure-weight sum equals `1` iff no censoring occurs at `sup' X`. -/
theorem sum_ipcw_weights_eq_one_iff_censorCountAt_eq_zero (X : ι → ℝ) (D : ι → Bool)
    (hX : ∀ i, 0 < X i) :
    ((Fintype.card ι : ℝ)⁻¹ *
        ∑ i : ι, (if D i = true then (leftLim (censorKaplanMeier X D) (X i))⁻¹ else 0) = 1) ↔
      censorCountAt X D (Finset.univ.sup' Finset.univ_nonempty X) = 0 := by
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty X
  have hkey := sum_ipcw_weights_add_last_censor_eq_one X D hX
  have hdenom : (Fintype.card ι : ℝ) * leftLim (censorKaplanMeier X D) M ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (leftLim_censorKaplanMeier_pos_of_le_sup' X D le_rfl).ne'
  constructor
  · intro h1
    have hdiv0 : (censorCountAt X D M : ℝ) / ((Fintype.card ι : ℝ) *
        leftLim (censorKaplanMeier X D) M) = 0 := by
      dsimp only [M]
      linarith
    exact Nat.cast_eq_zero.mp ((div_eq_zero_iff.mp hdiv0).resolve_right hdenom)
  · intro hc0
    have hdiv0 : (censorCountAt X D M : ℝ) / ((Fintype.card ι : ℝ) *
        leftLim (censorKaplanMeier X D) M) = 0 := by
      rw [show censorCountAt X D M = 0 from hc0, Nat.cast_zero, zero_div]
    dsimp only [M] at hdiv0
    linarith

/-- The total IPCW failure-weight sum equals `1` iff every observation at the sample maximum
`sup' X` is an uncensored event. -/
theorem sum_ipcw_weights_eq_one_iff (X : ι → ℝ) (D : ι → Bool) (hX : ∀ i, 0 < X i) :
    ((Fintype.card ι : ℝ)⁻¹ *
        ∑ i : ι, (if D i = true then (leftLim (censorKaplanMeier X D) (X i))⁻¹ else 0) = 1) ↔
      eventCountAt X D (Finset.univ.sup' Finset.univ_nonempty X) =
        atRiskCount X (Finset.univ.sup' Finset.univ_nonempty X) :=
  (sum_ipcw_weights_eq_one_iff_censorCountAt_eq_zero X D hX).trans
    (eventCountAt_sup'_eq_atRiskCount_iff_censorCountAt_eq_zero X D).symm

/-- Direct IPCW survival equals `1 - ipcwCdf` for all `t ≥ 0` iff no censoring occurs at `sup' X`.
-/
theorem ipcwSurvival_eq_one_sub_ipcwCdf_iff_censorCountAt_eq_zero (X : ι → ℝ) (D : ι → Bool)
    (hX : ∀ i, 0 < X i) :
    (∀ t ≥ 0, ipcwSurvival X D t = 1 - ipcwCdf X D t) ↔
      censorCountAt X D (Finset.univ.sup' Finset.univ_nonempty X) = 0 := by
  rw [← sum_ipcw_weights_eq_one_iff_censorCountAt_eq_zero X D hX]
  constructor
  · intro h
    have h0 := h 0 le_rfl
    have hbig := kaplanMeier_eq_one_sub_total_ipcw_add_ipcwSurvival X D hX 0
    have hkm := kaplanMeier_eq_one_sub_ipcwCdf X D hX 0
    linarith
  · intro h1 t _
    have hbig := kaplanMeier_eq_one_sub_total_ipcw_add_ipcwSurvival X D hX t
    have hkm := kaplanMeier_eq_one_sub_ipcwCdf X D hX t
    linarith

/-- Direct IPCW survival equals `1 - ipcwCdf` for all `t ≥ 0` iff every observation at the sample
maximum `sup' X` is an uncensored event. -/
theorem ipcwSurvival_eq_one_sub_ipcwCdf_iff (X : ι → ℝ) (D : ι → Bool) (hX : ∀ i, 0 < X i) :
    (∀ t ≥ 0, ipcwSurvival X D t = 1 - ipcwCdf X D t) ↔
      eventCountAt X D (Finset.univ.sup' Finset.univ_nonempty X) =
        atRiskCount X (Finset.univ.sup' Finset.univ_nonempty X) :=
  (ipcwSurvival_eq_one_sub_ipcwCdf_iff_censorCountAt_eq_zero X D hX).trans
    (eventCountAt_sup'_eq_atRiskCount_iff_censorCountAt_eq_zero X D).symm

/-- When every observation at `sup' X` is an uncensored event, `kaplanMeier X D t = 0` for all
`t ≥ sup' X`. -/
theorem kaplanMeier_eq_zero_of_eventCountAt_sup'_eq_atRiskCount {X : ι → ℝ} {D : ι → Bool}
    (heq : eventCountAt X D (Finset.univ.sup' Finset.univ_nonempty X) =
      atRiskCount X (Finset.univ.sup' Finset.univ_nonempty X))
    {t : ℝ} (ht : Finset.univ.sup' Finset.univ_nonempty X ≤ t) :
    kaplanMeier X D t = 0 := by
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty X
  have hYpos := atRiskCount_sup'_pos X
  have hM : M ∈ eventTimeFinset X D :=
    mem_eventTimeFinset_iff_one_le_eventCountAt.mpr (by dsimp only [M]; omega)
  refine le_antisymm (le_of_not_gt fun hpos ↦ ?_) (kaplanMeier_nonneg X D t)
  have hlt := kaplanMeier_pos_iff.mp hpos M hM ht
  dsimp only [M] at heq hlt
  omega

/-- When every observation at `sup' X` is an uncensored event, `ipcwSurvival X D t` equals
`kaplanMeier X D t` for `t < sup' X` and `0` for `t ≥ sup' X`. -/
theorem ipcwSurvival_eq_kaplanMeier_ite_of_eventCountAt_sup'_eq_atRiskCount {X : ι → ℝ}
    {D : ι → Bool} (hX : ∀ i, 0 < X i)
    (heq : eventCountAt X D (Finset.univ.sup' Finset.univ_nonempty X) =
      atRiskCount X (Finset.univ.sup' Finset.univ_nonempty X))
    {t : ℝ} (ht : 0 ≤ t) :
    ipcwSurvival X D t =
      if t < Finset.univ.sup' Finset.univ_nonempty X then kaplanMeier X D t else 0 := by
  split_ifs with hlt
  · exact ((ipcwSurvival_eq_one_sub_ipcwCdf_iff X D hX).mpr heq t ht).trans
      (kaplanMeier_eq_one_sub_ipcwCdf X D hX t).symm
  · exact ipcwSurvival_eq_zero_of_sup'_le X D (not_lt.mp hlt)

/-- When every observation at `sup' X` is an uncensored event, `0 < censorKaplanMeier X D t` for
all `t ≥ sup' X` (in fact, for all `t : ℝ`). -/
theorem censorKaplanMeier_pos_of_eventCountAt_sup'_eq_atRiskCount {X : ι → ℝ} {D : ι → Bool}
    (heq : eventCountAt X D (Finset.univ.sup' Finset.univ_nonempty X) =
      atRiskCount X (Finset.univ.sup' Finset.univ_nonempty X))
    (t : ℝ) : 0 < censorKaplanMeier X D t :=
  censorKaplanMeier_pos_of_censorCountAt_sup'_eq_zero
    ((eventCountAt_sup'_eq_atRiskCount_iff_censorCountAt_eq_zero X D).mp heq) t

/-- When censoring occurs at `sup' X` (`eventCountAt X D (sup' X) < atRiskCount X (sup' X)`), the
product-limit estimator remains strictly positive at `sup' X`. -/
theorem kaplanMeier_sup'_pos_of_eventCountAt_sup'_lt_atRiskCount {X : ι → ℝ} {D : ι → Bool}
    (hlt : eventCountAt X D (Finset.univ.sup' Finset.univ_nonempty X) <
      atRiskCount X (Finset.univ.sup' Finset.univ_nonempty X)) :
    0 < kaplanMeier X D (Finset.univ.sup' Finset.univ_nonempty X) := by
  rw [kaplanMeier_pos_iff]
  intro u _ huM
  rcases huM.eq_or_lt with rfl | hu_lt
  · exact hlt
  · obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty X
    have hp : 0 < atRiskPlusCount X u := by
      rw [atRiskPlusCount_def]
      exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj ▸ hu_lt⟩⟩
    have hsum := atRiskCount_eq_add_eventCountAt_censorCountAt X D u
    omega

/-- Separation at `t = sup' X` when censoring occurs at `sup' X`:
`ipcwSurvival X D (sup' X) = 0 < kaplanMeier X D (sup' X) = 1 - ipcwCdf X D (sup' X)`. -/
theorem ipcwSurvival_sup'_lt_kaplanMeier_of_eventCountAt_sup'_lt_atRiskCount {X : ι → ℝ}
    {D : ι → Bool} (hX : ∀ i, 0 < X i)
    (hlt : eventCountAt X D (Finset.univ.sup' Finset.univ_nonempty X) <
      atRiskCount X (Finset.univ.sup' Finset.univ_nonempty X)) :
    ipcwSurvival X D (Finset.univ.sup' Finset.univ_nonempty X) = 0 ∧
      ipcwSurvival X D (Finset.univ.sup' Finset.univ_nonempty X) <
        kaplanMeier X D (Finset.univ.sup' Finset.univ_nonempty X) ∧
      kaplanMeier X D (Finset.univ.sup' Finset.univ_nonempty X) =
        1 - ipcwCdf X D (Finset.univ.sup' Finset.univ_nonempty X) := by
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty X
  have h0 : ipcwSurvival X D M = 0 := ipcwSurvival_eq_zero_of_sup'_le X D le_rfl
  have hpos : 0 < kaplanMeier X D M := kaplanMeier_sup'_pos_of_eventCountAt_sup'_lt_atRiskCount hlt
  have heq : kaplanMeier X D M = 1 - ipcwCdf X D M := kaplanMeier_eq_one_sub_ipcwCdf X D hX M
  exact ⟨h0, h0 ▸ hpos, heq⟩

end PropositionFour

/-! ### Supplementary Appendix: Oakes jump-decomposition proof of IPCW CDF equivalence -/

section OakesAlternativeProof

variable {ι : Type*} [Fintype ι]

/-- Jump of `t ↦ atRiskPlusCount X t / card` at `u`:
`atRiskCount X u / card - atRiskPlusCount X u / card =`
`(eventCountAt X D u + censorCountAt X D u) / card`. -/
theorem atRiskPlusCount_div_card_jump (X : ι → ℝ) (D : ι → Bool) (u : ℝ) :
    ((atRiskCount X u : ℝ) / (Fintype.card ι : ℝ)) -
        ((atRiskPlusCount X u : ℝ) / (Fintype.card ι : ℝ)) =
      ((eventCountAt X D u : ℝ) + (censorCountAt X D u : ℝ)) / (Fintype.card ι : ℝ) := by
  have h : (atRiskCount X u : ℝ) =
      (atRiskPlusCount X u : ℝ) + (eventCountAt X D u : ℝ) + (censorCountAt X D u : ℝ) := by
    exact_mod_cast atRiskCount_eq_add_eventCountAt_censorCountAt X D u
  rw [← sub_div, h]
  ring_nf

/-- Product jump decomposition identity at `u`:
`leftLim S u * leftLim K u - S u * K u =`
`(leftLim S u - S u) * K u + leftLim S u * (leftLim K u - K u)`. -/
theorem oakes_product_jump (X : ι → ℝ) (D : ι → Bool) (u : ℝ) :
    leftLim (kaplanMeier X D) u * leftLim (censorKaplanMeier X D) u -
        kaplanMeier X D u * censorKaplanMeier X D u =
      (leftLim (kaplanMeier X D) u - kaplanMeier X D u) * censorKaplanMeier X D u +
        leftLim (kaplanMeier X D) u *
          (leftLim (censorKaplanMeier X D) u - censorKaplanMeier X D u) := by
  ring

/-- Oakes jump identity on `u < sup' X`, derived by equating `atRiskPlusCount_div_card_jump` and
`oakes_product_jump` via Gill's product identities. -/
theorem oakes_km_jump_eq_of_lt_sup' [Nonempty ι] (X : ι → ℝ) (D : ι → Bool) {u : ℝ}
    (hu : u < Finset.univ.sup' Finset.univ_nonempty X) :
    (Fintype.card ι : ℝ) * (leftLim (kaplanMeier X D) u - kaplanMeier X D u) *
        leftLim (censorKaplanMeier X D) u =
      (eventCountAt X D u : ℝ) := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty X
  have hp_pos : (0 : ℝ) < (atRiskPlusCount X u : ℝ) := by
    rw [atRiskPlusCount_def, Nat.cast_pos]
    exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj ▸ hu⟩⟩
  have hYdag_eq : (censorAtRiskCount X D u : ℝ) =
      (atRiskPlusCount X u : ℝ) + (censorCountAt X D u : ℝ) := by
    exact_mod_cast censorAtRiskCount_eq_add_censorCountAt X D u
  have hYdag_pos : (0 : ℝ) < (censorAtRiskCount X D u : ℝ) := by
    have hc_nn : (0 : ℝ) ≤ (censorCountAt X D u : ℝ) := Nat.cast_nonneg _
    linarith
  have hY_eq : (atRiskCount X u : ℝ) =
      (censorAtRiskCount X D u : ℝ) + (eventCountAt X D u : ℝ) := by
    have h := censorAtRiskCount_cast_eq_sub_eventCountAt X D u
    linarith
  have hcard_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hgill1 := atRiskCount_div_card_eq_leftLim_kaplanMeier_mul_censorKaplanMeier X D u
  have hgill2 := atRiskPlusCount_div_card_eq_kaplanMeier_mul_censorKaplanMeier X D u
  have hj1 := atRiskPlusCount_div_card_jump X D u
  have hj2 := oakes_product_jump X D u
  have hKjump := censorKaplanMeier_eq_leftLim_mul X D u
  have hmain : (leftLim (kaplanMeier X D) u - kaplanMeier X D u) * censorKaplanMeier X D u +
      leftLim (kaplanMeier X D) u *
        (leftLim (censorKaplanMeier X D) u - censorKaplanMeier X D u) =
      ((eventCountAt X D u : ℝ) + (censorCountAt X D u : ℝ)) / (Fintype.card ι : ℝ) := by
    rw [← hj2, ← hj1, hgill1, hgill2]
  have hsub : leftLim (censorKaplanMeier X D) u - censorKaplanMeier X D u =
      leftLim (censorKaplanMeier X D) u *
        ((censorCountAt X D u : ℝ) / (censorAtRiskCount X D u : ℝ)) := by
    rw [hKjump]
    ring
  have hK_fac : censorKaplanMeier X D u =
      leftLim (censorKaplanMeier X D) u *
        ((atRiskPlusCount X u : ℝ) / (censorAtRiskCount X D u : ℝ)) := by
    rw [hKjump]
    congr 1
    field_simp [hYdag_pos.ne']
    linarith
  have hclear : (Fintype.card ι : ℝ) * (leftLim (kaplanMeier X D) u - kaplanMeier X D u) *
      leftLim (censorKaplanMeier X D) u * (atRiskPlusCount X u : ℝ) =
      (eventCountAt X D u : ℝ) * (atRiskPlusCount X u : ℝ) := by
    have h1 : (Fintype.card ι : ℝ) *
        ((leftLim (kaplanMeier X D) u - kaplanMeier X D u) * censorKaplanMeier X D u +
          leftLim (kaplanMeier X D) u *
            (leftLim (censorKaplanMeier X D) u - censorKaplanMeier X D u)) =
        (eventCountAt X D u : ℝ) + (censorCountAt X D u : ℝ) := by
      rw [hmain]
      field_simp
    rw [hsub, hK_fac] at h1
    have h2 : (Fintype.card ι : ℝ) * (leftLim (kaplanMeier X D) u - kaplanMeier X D u) *
          leftLim (censorKaplanMeier X D) u * (atRiskPlusCount X u : ℝ) +
        ((Fintype.card ι : ℝ) * leftLim (kaplanMeier X D) u *
          leftLim (censorKaplanMeier X D) u) * (censorCountAt X D u : ℝ) =
        ((eventCountAt X D u : ℝ) + (censorCountAt X D u : ℝ)) *
          (censorAtRiskCount X D u : ℝ) := by
      calc (Fintype.card ι : ℝ) * (leftLim (kaplanMeier X D) u - kaplanMeier X D u) *
            leftLim (censorKaplanMeier X D) u * (atRiskPlusCount X u : ℝ) +
          ((Fintype.card ι : ℝ) * leftLim (kaplanMeier X D) u *
            leftLim (censorKaplanMeier X D) u) * (censorCountAt X D u : ℝ)
          = (Fintype.card ι : ℝ) *
              ((leftLim (kaplanMeier X D) u - kaplanMeier X D u) *
                  (leftLim (censorKaplanMeier X D) u *
                    ((atRiskPlusCount X u : ℝ) / (censorAtRiskCount X D u : ℝ))) +
                leftLim (kaplanMeier X D) u *
                  (leftLim (censorKaplanMeier X D) u *
                    ((censorCountAt X D u : ℝ) / (censorAtRiskCount X D u : ℝ)))) *
              (censorAtRiskCount X D u : ℝ) := by
            field_simp [hYdag_pos.ne']
        _ = ((eventCountAt X D u : ℝ) + (censorCountAt X D u : ℝ)) *
              (censorAtRiskCount X D u : ℝ) := by
            rw [h1]
    have hgill_mul : (Fintype.card ι : ℝ) * leftLim (kaplanMeier X D) u *
        leftLim (censorKaplanMeier X D) u = (atRiskCount X u : ℝ) := by
      have hg := congrArg (· * (Fintype.card ι : ℝ)) hgill1
      rw [div_mul_cancel₀ _ hcard_ne] at hg
      linarith [hg]
    rw [hgill_mul] at h2
    have hprod_eq : ((eventCountAt X D u : ℝ) + (censorCountAt X D u : ℝ)) *
          (censorAtRiskCount X D u : ℝ) -
        (atRiskCount X u : ℝ) * (censorCountAt X D u : ℝ) =
        (eventCountAt X D u : ℝ) * (atRiskPlusCount X u : ℝ) := by
      rw [hY_eq, hYdag_eq]
      ring
    linarith [h2, hprod_eq]
  exact mul_right_cancel₀ hp_pos.ne' hclear

/-- Oakes jump identity extended to all `u ≤ sup' X`:
`(Fintype.card ι : ℝ) * (leftLim (kaplanMeier X D) u - kaplanMeier X D u) *`
`leftLim (censorKaplanMeier X D) u = eventCountAt X D u`. -/
theorem oakes_km_jump_eq [Nonempty ι] (X : ι → ℝ) (D : ι → Bool) {u : ℝ}
    (hu : u ≤ Finset.univ.sup' Finset.univ_nonempty X) :
    (Fintype.card ι : ℝ) * (leftLim (kaplanMeier X D) u - kaplanMeier X D u) *
        leftLim (censorKaplanMeier X D) u =
      (eventCountAt X D u : ℝ) := by
  rcases hu.lt_or_eq with hlt | rfl
  · exact oakes_km_jump_eq_of_lt_sup' X D hlt
  · let M : ℝ := Finset.univ.sup' Finset.univ_nonempty X
    change (Fintype.card ι : ℝ) * (leftLim (kaplanMeier X D) M - kaplanMeier X D M) *
        leftLim (censorKaplanMeier X D) M = (eventCountAt X D M : ℝ)
    have hYpos : (atRiskCount X M : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (atRiskCount_sup'_pos X).ne'
    have hcard_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hgill := atRiskCount_div_card_eq_leftLim_kaplanMeier_mul_censorKaplanMeier X D M
    have hgill_mul : (Fintype.card ι : ℝ) * leftLim (kaplanMeier X D) M *
        leftLim (censorKaplanMeier X D) M = (atRiskCount X M : ℝ) := by
      have hg := congrArg (· * (Fintype.card ι : ℝ)) hgill
      rw [div_mul_cancel₀ _ hcard_ne] at hg
      linarith [hg]
    have hSjump : leftLim (kaplanMeier X D) M - kaplanMeier X D M =
        leftLim (kaplanMeier X D) M * ((eventCountAt X D M : ℝ) / (atRiskCount X M : ℝ)) := by
      rw [kaplanMeier_eq_leftLim_mul X D M]
      ring
    calc (Fintype.card ι : ℝ) * (leftLim (kaplanMeier X D) M - kaplanMeier X D M) *
          leftLim (censorKaplanMeier X D) M
        = ((Fintype.card ι : ℝ) * leftLim (kaplanMeier X D) M *
            leftLim (censorKaplanMeier X D) M) *
            ((eventCountAt X D M : ℝ) / (atRiskCount X M : ℝ)) := by
          rw [hSjump]; ring
      _ = (atRiskCount X M : ℝ) * ((eventCountAt X D M : ℝ) / (atRiskCount X M : ℝ)) := by
          rw [hgill_mul]
      _ = (eventCountAt X D M : ℝ) := mul_div_cancel₀ _ hYpos

/-- Any strictly positive downward jump of `kaplanMeier X D` at `u` requires
`0 < eventCountAt X D u`. -/
theorem eventCountAt_pos_of_kaplanMeier_jump_pos {X : ι → ℝ} {D : ι → Bool} {u : ℝ}
    (hjump : 0 < leftLim (kaplanMeier X D) u - kaplanMeier X D u) :
    0 < eventCountAt X D u := by
  by_contra hnot
  have hev0 : eventCountAt X D u = 0 := Nat.eq_zero_of_not_pos hnot
  have heq := kaplanMeier_eq_leftLim_mul X D u
  rw [hev0, Nat.cast_zero, zero_div, sub_zero, mul_one] at heq
  linarith

/-- Under `censorCountAt X D u = 0`, the Oakes product jump formula simplifies to
`(leftLim S u - S u) * leftLim K u`. -/
theorem oakes_product_jump_of_censorCountAt_eq_zero (X : ι → ℝ) (D : ι → Bool) {u : ℝ}
    (hc : censorCountAt X D u = 0) :
    leftLim (kaplanMeier X D) u * leftLim (censorKaplanMeier X D) u -
        kaplanMeier X D u * censorKaplanMeier X D u =
      (leftLim (kaplanMeier X D) u - kaplanMeier X D u) * leftLim (censorKaplanMeier X D) u := by
  have hKeq : censorKaplanMeier X D u = leftLim (censorKaplanMeier X D) u := by
    have h := censorKaplanMeier_eq_leftLim_mul X D u
    rw [hc, Nat.cast_zero, zero_div, sub_zero, mul_one] at h
    exact h
  rw [oakes_product_jump, hKeq, sub_self, mul_zero, add_zero]

/-- Simplified Oakes jump proof under the no-common-discontinuities condition
`∀ v, eventCountAt X D v = 0 ∨ censorCountAt X D v = 0` at a jump point
`0 < leftLim (kaplanMeier X D) u - kaplanMeier X D u`. -/
theorem oakes_km_jump_eq_of_no_common_discontinuities [Nonempty ι] (X : ι → ℝ) (D : ι → Bool)
    {u : ℝ} (hjump : 0 < leftLim (kaplanMeier X D) u - kaplanMeier X D u)
    (hncd : ∀ v, eventCountAt X D v = 0 ∨ censorCountAt X D v = 0) :
    censorCountAt X D u = 0 ∧
      (Fintype.card ι : ℝ) * (leftLim (kaplanMeier X D) u - kaplanMeier X D u) *
          leftLim (censorKaplanMeier X D) u =
        (eventCountAt X D u : ℝ) := by
  have hev_pos : 0 < eventCountAt X D u := eventCountAt_pos_of_kaplanMeier_jump_pos hjump
  have hc0 : censorCountAt X D u = 0 := (hncd u).resolve_left hev_pos.ne'
  refine ⟨hc0, ?_⟩
  have hcard_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hgill1 := atRiskCount_div_card_eq_leftLim_kaplanMeier_mul_censorKaplanMeier X D u
  have hgill2 := atRiskPlusCount_div_card_eq_kaplanMeier_mul_censorKaplanMeier X D u
  have hj1 := atRiskPlusCount_div_card_jump X D u
  have hj2 := oakes_product_jump_of_censorCountAt_eq_zero X D hc0
  rw [hc0, Nat.cast_zero, add_zero] at hj1
  have heq : (leftLim (kaplanMeier X D) u - kaplanMeier X D u) * leftLim (censorKaplanMeier X D) u =
      (eventCountAt X D u : ℝ) / (Fintype.card ι : ℝ) := by
    rw [← hj2, ← hj1, hgill1, hgill2]
  have hmul := congrArg ((Fintype.card ι : ℝ) * ·) heq
  rw [mul_div_cancel₀ _ hcard_ne] at hmul
  linarith [hmul]

/-- Alternative jump-sum derivation of `plCdf X D t = ipcwCdf X D t` for all real `t` using
Oakes's jump identity `oakes_km_jump_eq` and finite-product telescoping. -/
theorem plCdf_eq_ipcwCdf_via_oakes [Nonempty ι] (X : ι → ℝ) (D : ι → Bool) (hX : ∀ i, 0 < X i)
    (t : ℝ) : plCdf X D t = ipcwCdf X D t := by
  let S : Finset ℝ := eventTimeFinset X D
  have hS_pos : ∀ u ∈ S, 0 < u := fun u hu ↦ by
    obtain ⟨i, _, rfl⟩ := mem_eventTimeFinset_iff.mp hu
    exact hX i
  have hfilt : S.filter (fun u ↦ 0 < u ∧ u ≤ t) = S.filter (· ≤ t) :=
    filter_Ioc_zero_eventTimeFinset D hX t
  have hkm_eq : kaplanMeier X D t =
      ∏ u ∈ S.filter (fun u ↦ 0 < u ∧ u ≤ t),
        (1 - (eventCountAt X D u : ℝ) / (atRiskCount X u : ℝ)) := by
    rw [kaplanMeier_def, hfilt]
  have htele := prod_filter_Ioc_sub_eq_one_sub_sum S
    (fun u ↦ (eventCountAt X D u : ℝ) / (atRiskCount X u : ℝ)) 0 t
  rw [← hkm_eq] at htele
  have hjump_sum : 1 - kaplanMeier X D t =
      ∑ u ∈ S.filter (· ≤ t), (leftLim (kaplanMeier X D) u - kaplanMeier X D u) := by
    have h1 : 1 - kaplanMeier X D t =
        ∑ u ∈ S.filter (fun u ↦ 0 < u ∧ u ≤ t),
          (∏ y ∈ S.filter (fun y ↦ 0 < y ∧ y < u),
              (1 - (eventCountAt X D y : ℝ) / (atRiskCount X y : ℝ))) *
            ((eventCountAt X D u : ℝ) / (atRiskCount X u : ℝ)) := by
      linarith
    rw [h1, hfilt]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hfilt_lt : S.filter (fun y ↦ 0 < y ∧ y < u) = S.filter (· < u) := by
      ext y
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨hy, _, hyu⟩ ↦ ⟨hy, hyu⟩, fun ⟨hy, hyu⟩ ↦ ⟨hy, hS_pos y hy, hyu⟩⟩
    rw [hfilt_lt, ← leftLim_kaplanMeier X D u, kaplanMeier_eq_leftLim_mul X D u]
    ring
  rw [plCdf_def, hjump_sum, ipcwCdf_def,
    sum_ite_event_le_eq_sum_eventCountAt X D t fun u ↦ (leftLim (censorKaplanMeier X D) u)⁻¹,
    Finset.mul_sum]
  dsimp only [S]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have huS : u ∈ eventTimeFinset X D := (Finset.mem_filter.mp hu).1
  obtain ⟨i, _, rfl⟩ := mem_eventTimeFinset_iff.mp huS
  have hoakes := oakes_km_jump_eq X D (Finset.le_sup' X (Finset.mem_univ i))
  have hcard_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hKpos : leftLim (censorKaplanMeier X D) (X i) ≠ 0 :=
    (leftLim_censorKaplanMeier_pos_at X D i).ne'
  field_simp
  linarith [hoakes]

end OakesAlternativeProof

/-! ### Supplementary Appendix: Last-failure-time alternative proof of Proposition 4 -/

section MaxEventTimeAlternativeProof

variable {ι : Type*} [Fintype ι]

/-- Largest observed uncensored failure time $X_{(f)}$ when at least one failure occurs. -/
noncomputable def maxEventTime (X : ι → ℝ) (D : ι → Bool) (hfail : ∃ i, D i = true) : ℝ :=
  ((Finset.univ.filter fun i ↦ D i = true).image X).max'
    (by
      obtain ⟨i, hi⟩ := hfail
      exact Finset.image_nonempty.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)

/-- Definitional expansion of `maxEventTime`. -/
theorem maxEventTime_def (X : ι → ℝ) (D : ι → Bool) (hfail : ∃ i, D i = true) :
    maxEventTime X D hfail =
      ((Finset.univ.filter fun i ↦ D i = true).image X).max'
        (by
          obtain ⟨i, hi⟩ := hfail
          exact Finset.image_nonempty.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩) := by
  rfl

/-- Characterization of `maxEventTime` as the maximum of `eventTimeFinset X D`. -/
theorem maxEventTime_eq_max'_eventTimeFinset (X : ι → ℝ) (D : ι → Bool)
    (hfail : ∃ i, D i = true) :
    maxEventTime X D hfail =
      (eventTimeFinset X D).max'
        (by
          obtain ⟨i, hi⟩ := hfail
          exact ⟨X i, mem_eventTimeFinset_iff.mpr ⟨i, hi, rfl⟩⟩) := by
  rw [maxEventTime_def]
  congr 1
  exact (eventTimeFinset_def X D).symm

/-- `maxEventTime X D hfail` belongs to `eventTimeFinset X D`. -/
theorem maxEventTime_mem_eventTimeFinset (X : ι → ℝ) (D : ι → Bool) (hfail : ∃ i, D i = true) :
    maxEventTime X D hfail ∈ eventTimeFinset X D := by
  rw [maxEventTime_eq_max'_eventTimeFinset]
  exact Finset.max'_mem _ _

/-- Every uncensored failure time satisfies `X i ≤ maxEventTime X D hfail`. -/
theorem le_maxEventTime_of_mem {X : ι → ℝ} {D : ι → Bool} (hfail : ∃ i, D i = true)
    {i : ι} (hi : D i = true) : X i ≤ maxEventTime X D hfail := by
  rw [maxEventTime_eq_max'_eventTimeFinset]
  exact Finset.le_max' _ _ (mem_eventTimeFinset_iff.mpr ⟨i, hi, rfl⟩)

/-- The last failure time satisfies $X_{(f)} \le X_{(m)}$. -/
theorem maxEventTime_le_sup' [Nonempty ι] (X : ι → ℝ) (D : ι → Bool) (hfail : ∃ i, D i = true) :
    maxEventTime X D hfail ≤ Finset.univ.sup' Finset.univ_nonempty X := by
  obtain ⟨i, _, hi⟩ := mem_eventTimeFinset_iff.mp (maxEventTime_mem_eventTimeFinset X D hfail)
  rw [← hi]
  exact Finset.le_sup' X (Finset.mem_univ i)

/-- At $t = X_{(f)}$, the direct IPCW survival estimator vanishes: `ipcwSurvival X D Xf = 0`. -/
theorem ipcwSurvival_maxEventTime_eq_zero (X : ι → ℝ) (D : ι → Bool) (hfail : ∃ i, D i = true) :
    ipcwSurvival X D (maxEventTime X D hfail) = 0 := by
  rw [ipcwSurvival_def]
  have hsum : (∑ i : ι, if D i = true ∧ maxEventTime X D hfail < X i then
      (leftLim (censorKaplanMeier X D) (X i))⁻¹ else 0) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      have hnot : ¬ (D i = true ∧ maxEventTime X D hfail < X i) := fun h ↦
        h.2.not_ge (le_maxEventTime_of_mem hfail h.1)
      exact ite_eq_right hnot
  rw [hsum, mul_zero]

/-- The product-limit survival estimator is constant on $[X_{(f)}, X_{(m)}]$:
`kaplanMeier X D (maxEventTime X D hfail) = kaplanMeier X D (sup' X)`. -/
theorem kaplanMeier_maxEventTime_eq_kaplanMeier_sup' [Nonempty ι] (X : ι → ℝ) (D : ι → Bool)
    (hfail : ∃ i, D i = true) :
    kaplanMeier X D (maxEventTime X D hfail) =
      kaplanMeier X D (Finset.univ.sup' Finset.univ_nonempty X) := by
  rw [kaplanMeier_def, kaplanMeier_def]
  have hfilt1 :
      (eventTimeFinset X D).filter (· ≤ maxEventTime X D hfail) = eventTimeFinset X D := by
    rw [Finset.filter_eq_self]
    intro u hu
    obtain ⟨i, hi, rfl⟩ := mem_eventTimeFinset_iff.mp hu
    exact le_maxEventTime_of_mem hfail hi
  have hfilt2 : (eventTimeFinset X D).filter
      (· ≤ Finset.univ.sup' Finset.univ_nonempty X) = eventTimeFinset X D := by
    rw [Finset.filter_eq_self]
    intro u hu
    obtain ⟨i, _, rfl⟩ := mem_eventTimeFinset_iff.mp hu
    exact Finset.le_sup' X (Finset.mem_univ i)
  rw [hfilt1, hfilt2]

/-- Characterization of vanishing at the last failure time: `kaplanMeier X D Xf = 0` iff
`Xf = sup' X` and `eventCountAt X D (sup' X) = atRiskCount X (sup' X)`. -/
theorem kaplanMeier_maxEventTime_eq_zero_iff [Nonempty ι] (X : ι → ℝ) (D : ι → Bool)
    (hfail : ∃ i, D i = true) :
    kaplanMeier X D (maxEventTime X D hfail) = 0 ↔
      maxEventTime X D hfail = Finset.univ.sup' Finset.univ_nonempty X ∧
        eventCountAt X D (Finset.univ.sup' Finset.univ_nonempty X) =
          atRiskCount X (Finset.univ.sup' Finset.univ_nonempty X) := by
  let Xf : ℝ := maxEventTime X D hfail
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty X
  constructor
  · intro h0
    have hnot : ¬ (0 < kaplanMeier X D Xf) := fun hpos ↦ hpos.ne' h0
    rw [kaplanMeier_pos_iff] at hnot
    push Not at hnot
    obtain ⟨u, huD, _, hle⟩ := hnot
    have heq_u : eventCountAt X D u = atRiskCount X u :=
      le_antisymm (eventCountAt_le_atRiskCount X D u) hle
    have huM : u ≤ M := by
      obtain ⟨i, _, rfl⟩ := mem_eventTimeFinset_iff.mp huD
      exact Finset.le_sup' X (Finset.mem_univ i)
    have hu_eq_M : u = M := by
      refine le_antisymm huM (le_of_not_gt fun hu_lt ↦ ?_)
      obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty X
      have hp : 0 < atRiskPlusCount X u := by
        rw [atRiskPlusCount_def]
        exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj ▸ hu_lt⟩⟩
      have hsum := atRiskCount_eq_add_eventCountAt_censorCountAt X D u
      omega
    have hXf_le : Xf ≤ M := maxEventTime_le_sup' X D hfail
    have hM_le_Xf : M ≤ Xf := by
      obtain ⟨i, hi, hi_eq⟩ := mem_eventTimeFinset_iff.mp huD
      rw [← hu_eq_M, ← hi_eq]
      exact le_maxEventTime_of_mem hfail hi
    refine ⟨le_antisymm hXf_le hM_le_Xf, ?_⟩
    dsimp only [M] at hu_eq_M
    rw [← hu_eq_M]
    exact heq_u
  · rintro ⟨hXfM, heqM⟩
    refine le_antisymm (le_of_not_gt fun hpos ↦ ?_) (kaplanMeier_nonneg X D Xf)
    have hM_mem : M ∈ eventTimeFinset X D := by
      dsimp only [M]
      rw [← hXfM]
      exact maxEventTime_mem_eventTimeFinset X D hfail
    have hM_le : M ≤ Xf := by
      dsimp only [M, Xf]
      exact hXfM.ge
    have hlt := kaplanMeier_pos_iff.mp hpos M hM_mem hM_le
    dsimp only [M] at heqM hlt
    omega

/-- Alternative last-failure-time derivation of the IPCW weight conservation identity when at
least one uncensored failure occurs. -/
theorem sum_ipcw_weights_add_last_censor_eq_one_via_maxEventTime [Nonempty ι] (X : ι → ℝ)
    (D : ι → Bool) (hX : ∀ i, 0 < X i) (hfail : ∃ i, D i = true) :
    (Fintype.card ι : ℝ)⁻¹ *
        ∑ i : ι, (if D i = true then (leftLim (censorKaplanMeier X D) (X i))⁻¹ else 0) +
      (censorCountAt X D (Finset.univ.sup' Finset.univ_nonempty X) : ℝ) /
        ((Fintype.card ι : ℝ) *
          leftLim (censorKaplanMeier X D) (Finset.univ.sup' Finset.univ_nonempty X)) = 1 := by
  have hbig := kaplanMeier_eq_one_sub_total_ipcw_add_ipcwSurvival X D hX (maxEventTime X D hfail)
  rw [ipcwSurvival_maxEventTime_eq_zero X D hfail, add_zero,
    kaplanMeier_maxEventTime_eq_kaplanMeier_sup' X D hfail,
    kaplanMeier_sup'_eq_censorCountAt_div X D] at hbig
  linarith

/-- Alternative last-failure-time proof of the unit-weight criterion: under `∃ i, D i = true`, the
total IPCW failure-weight sum equals `1` iff every observation at `sup' X` is an uncensored event.
-/
theorem sum_ipcw_weights_eq_one_iff_via_maxEventTime [Nonempty ι] (X : ι → ℝ) (D : ι → Bool)
    (hX : ∀ i, 0 < X i) (hfail : ∃ i, D i = true) :
    ((Fintype.card ι : ℝ)⁻¹ *
        ∑ i : ι, (if D i = true then (leftLim (censorKaplanMeier X D) (X i))⁻¹ else 0) = 1) ↔
      eventCountAt X D (Finset.univ.sup' Finset.univ_nonempty X) =
        atRiskCount X (Finset.univ.sup' Finset.univ_nonempty X) := by
  let Xf : ℝ := maxEventTime X D hfail
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty X
  have hbig := kaplanMeier_eq_one_sub_total_ipcw_add_ipcwSurvival X D hX Xf
  rw [ipcwSurvival_maxEventTime_eq_zero X D hfail, add_zero] at hbig
  have h1 : ((Fintype.card ι : ℝ)⁻¹ *
      ∑ i : ι, (if D i = true then (leftLim (censorKaplanMeier X D) (X i))⁻¹ else 0) = 1) ↔
      kaplanMeier X D Xf = 0 := by
    constructor <;> intro h <;> linarith
  rw [h1, kaplanMeier_maxEventTime_eq_zero_iff X D hfail]
  refine ⟨fun h ↦ h.2, fun heqM ↦ ⟨?_, heqM⟩⟩
  have hYpos := atRiskCount_sup'_pos X
  have hM : M ∈ eventTimeFinset X D :=
    mem_eventTimeFinset_iff_one_le_eventCountAt.mpr (by dsimp only [M]; omega)
  obtain ⟨i, hi, hiM⟩ := mem_eventTimeFinset_iff.mp hM
  refine le_antisymm (maxEventTime_le_sup' X D hfail) ?_
  dsimp only [Xf, M] at hiM ⊢
  rw [← hiM]
  exact le_maxEventTime_of_mem hfail hi

end MaxEventTimeAlternativeProof

end Papers.arxiv_2301_09020
