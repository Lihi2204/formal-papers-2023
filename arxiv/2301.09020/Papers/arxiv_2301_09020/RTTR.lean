module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert L. Strawderman, Benjamin R. Baer,
   "On the Role of Volterra Integral Equations in Self-Consistent, Product-Limit, Inverse
   Probability of Censoring Weighted, and Redistribution-to-the-Right Estimators for the
   Survival Function", arXiv:2301.09020 (v4), https://arxiv.org/abs/2301.09020. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Survival.ProductIntegral
public import Mathlib.Topology.LocallyConstant.Basic
public import Papers.arxiv_2301_09020.Basic
public import Papers.arxiv_2301_09020.Volterra
public import Papers.arxiv_2301_09020.IPCW

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Redistribution-to-the-Right Estimator, IPCW Equivalence, and Tail Bridges

Formalization under standard Lean axioms of the Section 2.3 tail bridge (line 326),
Section 2.4, and the Appendix proof of Proposition 5 in Robert L. Strawderman and
Benjamin R. Baer, *On the Role of Volterra Integral Equations in Self-Consistent, Product-Limit,
Inverse Probability of Censoring Weighted, and Redistribution-to-the-Right Estimators for the
Survival Function* (`arXiv:2301.09020v4`).

## Main declarations

- `Papers.arxiv_2301_09020.ipcwSurvival_eq_selfConsistentSurvival_of_eventCountAt_sup'_eq` and
  `Papers.arxiv_2301_09020.ipcwSurvival_lt_selfConsistentSurvival_of_eventCountAt_sup'_lt`:
  Section 2.3 tail bridge comparing `ipcwSurvival` and `selfConsistentSurvival`.
- `Papers.arxiv_2301_09020.rttrTimes`, `Papers.arxiv_2301_09020.rttrJ`,
  `Papers.arxiv_2301_09020.rttrWeight`, `Papers.arxiv_2301_09020.rttrTerminalWeight`,
  `Papers.arxiv_2301_09020.rttrSurvival`, and `Papers.arxiv_2301_09020.rttrCdf`: Efron's
  iterative redistribute-to-the-right (RTTR) algorithm allowing arbitrary ties, mass conservation,
  closed-form terminal weights (`rttrTerminalWeight_eq`), and structural regularity.
- `Papers.arxiv_2301_09020.rttrJ_eq_inv_card_mul_leftLim_censorKaplanMeier`,
  `Papers.arxiv_2301_09020.rttrJ_eq_leftLim_productIntegral`,
  `Papers.arxiv_2301_09020.rttrJ_eq_no_ties`,
  `Papers.arxiv_2301_09020.rttrSurvival_jump_eq`, and
  `Papers.arxiv_2301_09020.rttrSurvival_jump_eq_of_injective`: explicit IPCW multiplier,
  no-ties rank formula (`\eqref{eq:J-Ef}`), and jump identities (`\eqref{eq:jumpval2}`,
  `\eqref{eq:jumpval}`).
- `Papers.arxiv_2301_09020.stepFun_eq_one_sub_sum_jumps`,
  `Papers.arxiv_2301_09020.stepFun_eq_one_sub_sum_jumps_Ici`,
  `Papers.arxiv_2301_09020.rttrSurvival_eq_one_sub_sum_jumps`, and
  `Papers.arxiv_2301_09020.rttrSurvival_eq_one_sub_sum_jumps_indexed`: repaired step-function
  representation and repaired RTTR jump-sum expansion `\eqref{eq:rttr-gen}`.
- `Papers.arxiv_2301_09020.sum_rttr_jumps_eq_one`,
  `Papers.arxiv_2301_09020.sum_rttr_jumps_eq_one_via_keysum`,
  `Papers.arxiv_2301_09020.rttr_mass_interpretation`, and
  `Papers.arxiv_2301_09020.prop_rttr_ipw_ties`: both proofs of `\eqref{eq:jumpsum}` and
  Proposition 5.

## Source correspondence

Cited from compiled `main.tex` (`arXiv:2301.09020v4`):
- Section 2.3 (line 326): `eventCountAt_sup'_eq_atRiskCount_iff_forall_eq_sup'`,
  `ipcwSurvival_eq_selfConsistentSurvival_of_eventCountAt_sup'_eq`,
  `ipcwSurvival_lt_selfConsistentSurvival_of_eventCountAt_sup'_lt`.
- Section 2.4, `\eqref{eq:jumpval}`–`\eqref{eq:rttr-gen}`:
  `rttrTimes`, `rttrJ`, `rttrWeight`, `rttrTerminalWeight`, `rttrSurvival`, `rttrCdf`,
  `rttrJ_eq_inv_card_mul_leftLim_censorKaplanMeier`, `rttrJ_eq_leftLim_productIntegral`,
  `rttrJ_eq_no_ties`, `rttrSurvival_jump_eq`, `rttrSurvival_jump_eq_of_injective`,
  `stepFun_eq_one_sub_sum_jumps`, `stepFun_eq_one_sub_sum_jumps_Ici`,
  `rttrSurvival_eq_one_sub_sum_jumps`, `rttrSurvival_eq_one_sub_sum_jumps_indexed`,
  `rttr_mass_interpretation`.
- Proposition 5, Appendix proof (`\eqref{eq:jumpsum}`):
  `sum_rttr_jumps_eq_one`, `sum_rttr_jumps_eq_one_via_keysum`, `prop_rttr_ipw_ties`.

## Formalization Notes

Two compiled-source discrepancies in `main.tex`
(`arXiv:2301.09020v4`) are recorded and repaired here:
1. Section 2.4 (lines 372–378): the stated hypotheses on $\widehat{H}$ (right-continuity,
   $\widehat{H} = 1$ on $[0, X_{(1)})$, and $\widehat{H}(t-) - \widehat{H}(t) = 0$ away from
   $\{X_{(1)}, \ldots, X_{(m)}\}$) omit the condition that $\widehat{H}$ is constant on intervals
   disjoint from $\{X_{(1)}, \ldots, X_{(m)}\}$ (`erratum_stepFun_counterexample`); repaired in
   `stepFun_eq_one_sub_sum_jumps` and `stepFun_eq_one_sub_sum_jumps_Ici`.
2. Section 2.4 (`\eqref{eq:rttr-gen}`, lines 385–387): omits the factor $Y(X_{(m)})$ on
   $J_{(m)} I\{r = m\}$ (present in `\eqref{eq:jumpval2}` and the Appendix proof) and writes
   $\Delta N(X_{(k)})$ instead of $\Delta N(X_{(r)})$ (`erratum_rttr_gen_missing_atRiskCount`,
   `erratum_rttr_gen_wrong_index`); repaired in `rttrSurvival_eq_one_sub_sum_jumps` and
   `rttrSurvival_eq_one_sub_sum_jumps_indexed`.
-/

public section

open Filter Function MeasureTheory PaperLib.MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2301_09020

private lemma tendsto_sum_univ {α β : Type*} [Fintype α] {l : Filter β}
    {f : α → β → ℝ} {g : α → ℝ} (hf : ∀ a, Tendsto (f a) l (𝓝 (g a))) :
    Tendsto (fun b ↦ ∑ a : α, f a b) l (𝓝 (∑ a : α, g a)) := by
  classical
  induction (Finset.univ : Finset α) using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (hf a).add ih

private lemma sum_ite_event_filter_eq {ι : Type*} [Fintype ι] (X : ι → ℝ) (D : ι → Bool)
    (P : ℝ → Prop) [DecidablePred P] (g : ℝ → ℝ) :
    (∑ i : ι, if D i = true ∧ P (X i) then g (X i) else 0) =
      ∑ u ∈ (Finset.univ.image X).filter P, (eventCountAt X D u : ℝ) * g u := by
  classical
  let A : Finset ι := Finset.univ.filter fun i ↦ D i = true ∧ P (X i)
  have himg : ∀ i ∈ A, X i ∈ (Finset.univ.image X).filter P := fun i hi ↦
    Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem X (Finset.mem_univ i), (Finset.mem_filter.mp hi).2.2⟩
  rw [show (∑ i : ι, if D i = true ∧ P (X i) then g (X i) else 0) = ∑ i ∈ A, g (X i) from by
    rw [← Finset.sum_filter], ← Finset.sum_fiberwise_of_maps_to himg fun i ↦ g (X i)]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hPu : P u := (Finset.mem_filter.mp hu).2
  have hfib : A.filter (fun i ↦ X i = u) = Finset.univ.filter fun i ↦ X i = u ∧ D i = true := by
    ext i; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨⟨hD, _⟩, hX⟩ ↦ ⟨hX, hD⟩, fun ⟨hX, hD⟩ ↦ ⟨⟨hD, hX.symm ▸ hPu⟩, hX⟩⟩
  rw [Finset.sum_congr rfl (fun i hi ↦ congrArg g (Finset.mem_filter.mp hi).2),
    Finset.sum_const, nsmul_eq_mul, hfib, ← eventCountAt_def]

private lemma image_eq_insert_sup'_filter_lt {ι : Type*} [Fintype ι] [Nonempty ι] (X : ι → ℝ) :
    let M : ℝ := Finset.univ.sup' Finset.univ_nonempty X
    Finset.univ.image X = insert M ((Finset.univ.image X).filter (· < M)) := by
  intro M
  have hM : M ∈ Finset.univ.image X := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty X
    dsimp only [M]; rw [hi]; exact Finset.mem_image_of_mem X (Finset.mem_univ i)
  ext u; simp only [Finset.mem_insert, Finset.mem_filter]
  refine ⟨fun hu ↦ ?_, by rintro (rfl | ⟨hu, _⟩) <;> [exact hM; exact hu]⟩
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
  exact (Finset.le_sup' X (Finset.mem_univ i)).eq_or_lt.imp id fun hlt ↦ ⟨hu, hlt⟩

/-! ### Section 2.3 tail bridge between direct IPCW and self-consistent estimators -/

section TailBridge

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- At the sample maximum `sup' X`, `eventCountAt X D (sup' X) = atRiskCount X (sup' X)` holds iff
every observation attaining `sup' X` is an uncensored failure (`D i = true`). -/
theorem eventCountAt_sup'_eq_atRiskCount_iff_forall_eq_sup' (X : ι → ℝ) (D : ι → Bool) :
    eventCountAt X D (Finset.univ.sup' Finset.univ_nonempty X) =
        atRiskCount X (Finset.univ.sup' Finset.univ_nonempty X) ↔
      ∀ i : ι, X i = Finset.univ.sup' Finset.univ_nonempty X → D i = true := by
  rw [eventCountAt_sup'_eq_atRiskCount_iff_censorCountAt_eq_zero, censorCountAt_def,
    eventCountAt_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  refine ⟨fun h i hi ↦ by
    by_contra hD; exact h (Finset.mem_univ i) ⟨hi, by cases hDi : D i <;> simp_all⟩,
    fun h i _ ⟨hi, hnot⟩ ↦ by rw [h i hi] at hnot; cases hnot⟩

/-- When all observations at the sample maximum `sup' X` are uncensored failures,
`ipcwSurvival X D` agrees with `selfConsistentSurvival X D` for all `t ≥ 0`. -/
theorem ipcwSurvival_eq_selfConsistentSurvival_of_eventCountAt_sup'_eq {X : ι → ℝ}
    (hX : ∀ i, 0 < X i) (D : ι → Bool)
    (heq : eventCountAt X D (Finset.univ.sup' Finset.univ_nonempty X) =
      atRiskCount X (Finset.univ.sup' Finset.univ_nonempty X)) :
    ∀ t : ℝ, 0 ≤ t → ipcwSurvival X D t = selfConsistentSurvival X D t := fun t ht ↦ by
  rw [ipcwSurvival_eq_kaplanMeier_ite_of_eventCountAt_sup'_eq_atRiskCount hX heq ht,
    selfConsistentSurvival_eq_ite_kaplanMeier hX D t]

/-- When censoring occurs at the sample maximum
(`eventCountAt X D (sup' X) < atRiskCount X (sup' X)`), `ipcwSurvival X D t` lies strictly below
`selfConsistentSurvival X D t` by a strictly positive constant gap for all `0 ≤ t < sup' X`, and
both vanish below `kaplanMeier X D t` for `t ≥ sup' X`. -/
theorem ipcwSurvival_lt_selfConsistentSurvival_of_eventCountAt_sup'_lt {X : ι → ℝ}
    (hX : ∀ i, 0 < X i) (D : ι → Bool)
    (hlt : eventCountAt X D (Finset.univ.sup' Finset.univ_nonempty X) <
      atRiskCount X (Finset.univ.sup' Finset.univ_nonempty X)) :
    let M : ℝ := Finset.univ.sup' Finset.univ_nonempty X
    let gap : ℝ := (censorCountAt X D M : ℝ) /
      ((Fintype.card ι : ℝ) * leftLim (censorKaplanMeier X D) M)
    0 < gap ∧
      (∀ t : ℝ, 0 ≤ t → t < M →
        selfConsistentSurvival X D t - ipcwSurvival X D t = gap ∧
          ipcwSurvival X D t < selfConsistentSurvival X D t) ∧
      (∀ t : ℝ, M ≤ t →
        ipcwSurvival X D t = 0 ∧ selfConsistentSurvival X D t = 0 ∧
          selfConsistentSurvival X D t < kaplanMeier X D t) := by
  intro M gap
  have hsum := atRiskCount_sup'_eq_add_eventCountAt_censorCountAt X D
  have hc_pos : (0 : ℝ) < (censorCountAt X D M : ℝ) :=
    Nat.cast_pos.mpr (by dsimp only [M] at hlt ⊢; omega)
  have hgap_pos : 0 < gap := div_pos hc_pos (mul_pos (Nat.cast_pos.mpr Fintype.card_pos)
    (leftLim_censorKaplanMeier_pos_of_le_sup' X D le_rfl))
  have hkey := sum_ipcw_weights_add_last_censor_eq_one X D hX
  refine ⟨hgap_pos, fun t _ htM ↦ ?_, fun t htM ↦ ?_⟩
  · have hSC := selfConsistentSurvival_eq_kaplanMeier_of_lt_sup' hX D htM
    have hbig := kaplanMeier_eq_one_sub_total_ipcw_add_ipcwSurvival X D hX t
    have hdiff : selfConsistentSurvival X D t - ipcwSurvival X D t = gap := by
      dsimp only [gap, M] at hkey ⊢; linarith
    exact ⟨hdiff, by linarith⟩
  · have hkm := kaplanMeier_pos_of_eventCountAt_sup'_lt X D hlt t htM
    exact ⟨ipcwSurvival_eq_zero_of_sup'_le X D htM, hkm.2.2.1, hkm.2.2.2⟩

end TailBridge

/-! ### Iterative RTTR algorithm, mass conservation, and closed-form weights -/

section RTTRAlgorithm

variable {ι : Type*} [Fintype ι]

/-- Sorted list of unique observed times $X_{(1)} < \cdots < X_{(m)}$ (0-indexed in Lean). -/
noncomputable def rttrTimes (X : ι → ℝ) : List ℝ := (Finset.univ.image X).sort

/-- Definitional expansion of `rttrTimes`. -/
theorem rttrTimes_def (X : ι → ℝ) : rttrTimes X = (Finset.univ.image X).sort := by rfl

/-- Length of `rttrTimes X` equals `(Finset.univ.image X).card`. -/
theorem rttrTimes_length (X : ι → ℝ) : (rttrTimes X).length = (Finset.univ.image X).card := by
  rw [rttrTimes_def, Finset.length_sort]

/-- Membership in `rttrTimes X` coincides with membership in `Finset.univ.image X`. -/
@[simp, grind =]
theorem mem_rttrTimes_iff (X : ι → ℝ) {u : ℝ} :
    u ∈ rttrTimes X ↔ u ∈ Finset.univ.image X := by
  rw [rttrTimes_def, Finset.mem_sort]

/-- `rttrTimes X` is strictly increasing. -/
theorem sortedLT_rttrTimes (X : ι → ℝ) : (rttrTimes X).SortedLT := Finset.sortedLT_sort _

/-- Reindexing invariance of `rttrTimes`. -/
@[simp]
theorem rttrTimes_comp_equiv {ι' : Type*} [Fintype ι'] (e : ι' ≃ ι) (X : ι → ℝ) :
    rttrTimes (X ∘ e) = rttrTimes X := by
  rw [rttrTimes_def, rttrTimes_def]; congr 1; ext u
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨e i, hi⟩, fun ⟨j, hj⟩ ↦ ⟨e.symm j, by simpa using hj⟩⟩

private lemma rttrTimes_zero_eq_inf' [Nonempty ι] (X : ι → ℝ) (h0 : 0 < (rttrTimes X).length) :
    (rttrTimes X)[0] = Finset.univ.inf' Finset.univ_nonempty X := by
  have hinf : Finset.univ.inf' Finset.univ_nonempty X =
      (Finset.univ.image X).min' (Finset.image_nonempty.mpr Finset.univ_nonempty) :=
    le_antisymm (Finset.le_min' _ _ _ fun _ hu ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu; exact Finset.inf'_le X (Finset.mem_univ i))
      (Finset.le_inf' _ _ fun i _ ↦
        Finset.min'_le _ _ (Finset.mem_image_of_mem X (Finset.mem_univ i)))
  rw [hinf]; exact Finset.sorted_zero_eq_min' (s := Finset.univ.image X) (h := h0)

private lemma rttrTimes_last_eq_sup' [Nonempty ι] (X : ι → ℝ)
    (hlast : (rttrTimes X).length - 1 < (rttrTimes X).length) :
    (rttrTimes X)[(rttrTimes X).length - 1] = Finset.univ.sup' Finset.univ_nonempty X := by
  have hsup : Finset.univ.sup' Finset.univ_nonempty X =
      (Finset.univ.image X).max' (Finset.image_nonempty.mpr Finset.univ_nonempty) :=
    le_antisymm (Finset.sup'_le _ _ fun i _ ↦
      Finset.le_max' _ _ (Finset.mem_image_of_mem X (Finset.mem_univ i)))
      (Finset.max'_le _ _ _ fun _ hu ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu; exact Finset.le_sup' X (Finset.mem_univ i))
  rw [hsup]; exact Finset.sorted_last_eq_max' (s := Finset.univ.image X) (h := hlast)

private lemma rttrTimes_lt_of_lt_length {X : ι → ℝ} {r s : ℕ}
    (hr : r < (rttrTimes X).length) (hs : s < (rttrTimes X).length) (hrs : r < s) :
    (rttrTimes X)[r]'hr < (rttrTimes X)[s]'hs :=
  (sortedLT_rttrTimes X).strictMono_get (Fin.mk_lt_mk.mpr hrs)

private lemma rttrTimes_le_of_le_length {X : ι → ℝ} {r s : ℕ}
    (hr : r < (rttrTimes X).length) (hs : s < (rttrTimes X).length) (hrs : r ≤ s) :
    (rttrTimes X)[r] ≤ (rttrTimes X)[s] :=
  hrs.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) fun h ↦ (rttrTimes_lt_of_lt_length hr hs h).le

private lemma atRiskPlusCount_rttrTimes_pos {X : ι → ℝ} {r : ℕ}
    (hr : r + 1 < (rttrTimes X).length) :
    0 < atRiskPlusCount X ((rttrTimes X)[r]'(Nat.lt_of_succ_lt hr)) := by
  have hlt := rttrTimes_lt_of_lt_length (Nat.lt_of_succ_lt hr) hr (Nat.lt_succ_self r)
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp ((mem_rttrTimes_iff X).mp (List.getElem_mem hr))
  rw [atRiskPlusCount_def]
  exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj ▸ hlt⟩⟩

private lemma lt_succ_rttrTimes_iff_le {X : ι → ℝ} {r : ℕ}
    (hr : r + 1 < (rttrTimes X).length) {u : ℝ} (hu : u ∈ Finset.univ.image X) :
    u < (rttrTimes X)[r + 1]'hr ↔ u ≤ (rttrTimes X)[r]'(Nat.lt_of_succ_lt hr) := by
  have hr0 := Nat.lt_of_succ_lt hr
  refine ⟨fun hlt ↦ ?_, fun hle ↦
    hle.trans_lt (rttrTimes_lt_of_lt_length hr0 hr (Nat.lt_succ_self r))⟩
  obtain ⟨k, hk, hku⟩ := List.mem_iff_getElem.mp ((mem_rttrTimes_iff X).mpr hu)
  have hkl : k < r + 1 := by
    by_contra hnot
    have hle' := rttrTimes_le_of_le_length hr hk (not_lt.mp hnot)
    rw [hku] at hle'; exact hlt.not_ge hle'
  rw [← hku]; exact rttrTimes_le_of_le_length hk hr0 (Nat.lt_succ_iff.mp hkl)

/-- The RTTR inverse-censoring weight multiplier
$J(t) = n^{-1} \prod_{u \in \mathcal{C} \cap (-\infty, t)} (1 + \Delta C(u) / Y(u+))$. -/
noncomputable def rttrJ (X : ι → ℝ) (D : ι → Bool) (t : ℝ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∏ u ∈ (censorTimeFinset X D).filter (· < t),
    (1 + (censorCountAt X D u : ℝ) / (atRiskPlusCount X u : ℝ))

/-- Definitional expansion of `rttrJ`. -/
theorem rttrJ_def (X : ι → ℝ) (D : ι → Bool) (t : ℝ) :
    rttrJ X D t = (Fintype.card ι : ℝ)⁻¹ * ∏ u ∈ (censorTimeFinset X D).filter (· < t),
      (1 + (censorCountAt X D u : ℝ) / (atRiskPlusCount X u : ℝ)) := by rfl

/-- `rttrJ X D t` is everywhere nonnegative. -/
theorem rttrJ_nonneg (X : ι → ℝ) (D : ι → Bool) (t : ℝ) : 0 ≤ rttrJ X D t := by
  rw [rttrJ_def]; exact mul_nonneg (by positivity) (Finset.prod_nonneg fun u _ ↦ by positivity)

/-- When `[Nonempty ι]`, `rttrJ X D t` is strictly positive for every `t : ℝ`. -/
theorem rttrJ_pos [Nonempty ι] (X : ι → ℝ) (D : ι → Bool) (t : ℝ) : 0 < rttrJ X D t := by
  rw [rttrJ_def]
  exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
    (Finset.prod_pos fun u _ ↦ by positivity)

/-- Reindexing invariance of `rttrJ`. -/
@[simp]
theorem rttrJ_comp_equiv {ι' : Type*} [Fintype ι']
    (e : ι' ≃ ι) (X : ι → ℝ) (D : ι → Bool) (t : ℝ) :
    rttrJ (X ∘ e) (D ∘ e) t = rttrJ X D t := by
  simp [rttrJ_def, Fintype.card_congr e]

private lemma rttrJ_step (X : ι → ℝ) (D : ι → Bool) {r : ℕ}
    (hr : r + 1 < (rttrTimes X).length) :
    rttrJ X D ((rttrTimes X)[r]'(Nat.lt_of_succ_lt hr)) *
        (1 + (censorCountAt X D ((rttrTimes X)[r]'(Nat.lt_of_succ_lt hr)) : ℝ) /
          (atRiskPlusCount X ((rttrTimes X)[r]'(Nat.lt_of_succ_lt hr)) : ℝ)) =
      rttrJ X D ((rttrTimes X)[r + 1]'hr) := by
  let tr : ℝ := (rttrTimes X)[r]'(Nat.lt_of_succ_lt hr)
  let tr1 : ℝ := (rttrTimes X)[r + 1]'hr
  have hfilt : (censorTimeFinset X D).filter (· < tr1) =
      (censorTimeFinset X D).filter (· ≤ tr) := by
    ext u; simp only [Finset.mem_filter]
    refine ⟨fun ⟨huC, hut⟩ ↦ ⟨huC, ?_⟩, fun ⟨huC, hut⟩ ↦ ⟨huC, ?_⟩⟩
    · obtain ⟨j, _, rfl⟩ := mem_censorTimeFinset_iff.mp huC
      exact (lt_succ_rttrTimes_iff_le hr (Finset.mem_image_of_mem X (Finset.mem_univ j))).mp hut
    · obtain ⟨j, _, rfl⟩ := mem_censorTimeFinset_iff.mp huC
      exact (lt_succ_rttrTimes_iff_le hr (Finset.mem_image_of_mem X (Finset.mem_univ j))).mpr hut
  rw [rttrJ_def, rttrJ_def, hfilt]
  by_cases htr : tr ∈ censorTimeFinset X D
  · have hins : (censorTimeFinset X D).filter (· ≤ tr) =
        insert tr ((censorTimeFinset X D).filter (· < tr)) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_insert]
      exact ⟨fun ⟨hu, hle⟩ ↦ hle.eq_or_lt.imp id fun hlt ↦ ⟨hu, hlt⟩,
        by rintro (rfl | ⟨hu, hlt⟩) <;> [exact ⟨htr, le_rfl⟩; exact ⟨hu, hlt.le⟩]⟩
    rw [hins, Finset.prod_insert (by simp : tr ∉ (censorTimeFinset X D).filter (· < tr))]; ring
  · have hle_lt : (censorTimeFinset X D).filter (· ≤ tr) =
        (censorTimeFinset X D).filter (· < tr) := by
      ext u; simp only [Finset.mem_filter]
      exact ⟨fun ⟨hu, hle⟩ ↦ ⟨hu, hle.lt_of_ne fun h ↦ htr (h ▸ hu)⟩,
        fun ⟨hu, hlt⟩ ↦ ⟨hu, hlt.le⟩⟩
    rw [hle_lt, censorCountAt_eq_zero_of_notMem_censorTimeFinset htr, Nat.cast_zero, zero_div,
      add_zero, mul_one]

/-- Efron's iterative redistribute-to-the-right (RTTR) weight sequence `rttrWeight X D r i`:
initialized at `(Fintype.card ι : ℝ)⁻¹` at `r = 0`, at each step `r + 1 < (rttrTimes X).length`
redistributes all mass on censored observations at `t_r = (rttrTimes X)[r]` equally onto subjects
with `t_r < X i`, and remains fixed once `r ≥ (rttrTimes X).length - 1`. -/
noncomputable def rttrWeight (X : ι → ℝ) (D : ι → Bool) : ℕ → ι → ℝ
  | 0, _ => (Fintype.card ι : ℝ)⁻¹
  | r + 1, i =>
    if h : r + 1 < (rttrTimes X).length then
      let tr : ℝ := (rttrTimes X)[r]'(Nat.lt_of_succ_lt h)
      let redist : ℝ := ∑ j : ι, if X j = tr ∧ D j = false then rttrWeight X D r j else 0
      if X i = tr ∧ D i = false then 0
      else if tr < X i then rttrWeight X D r i + redist / (atRiskPlusCount X tr : ℝ)
      else rttrWeight X D r i
    else rttrWeight X D r i

/-- Base step `r = 0` of `rttrWeight`. -/
theorem rttrWeight_zero (X : ι → ℝ) (D : ι → Bool) (i : ι) :
    rttrWeight X D 0 i = (Fintype.card ι : ℝ)⁻¹ := by rfl

/-- Inductive step `r + 1` of `rttrWeight`. -/
theorem rttrWeight_succ (X : ι → ℝ) (D : ι → Bool) (r : ℕ) (i : ι) :
    rttrWeight X D (r + 1) i =
      if h : r + 1 < (rttrTimes X).length then
        let tr : ℝ := (rttrTimes X)[r]'(Nat.lt_of_succ_lt h)
        let redist : ℝ := ∑ j : ι, if X j = tr ∧ D j = false then rttrWeight X D r j else 0
        if X i = tr ∧ D i = false then 0
        else if tr < X i then rttrWeight X D r i + redist / (atRiskPlusCount X tr : ℝ)
        else rttrWeight X D r i
      else rttrWeight X D r i := by rfl

/-- Every intermediate RTTR weight `rttrWeight X D r i` is nonnegative. -/
theorem rttrWeight_nonneg (X : ι → ℝ) (D : ι → Bool) (r : ℕ) (i : ι) :
    0 ≤ rttrWeight X D r i := by
  induction r generalizing i with
  | zero => rw [rttrWeight_zero]; positivity
  | succ r ih =>
    rw [rttrWeight_succ]
    by_cases h : r + 1 < (rttrTimes X).length
    · rw [dite_eq_left h]; dsimp only; split_ifs
      · exact le_rfl
      · exact add_nonneg (ih i) (div_nonneg (Finset.sum_nonneg fun j _ ↦ by
          split_ifs <;> [exact ih j; exact le_rfl]) (Nat.cast_nonneg _))
      · exact ih i
    · rw [dite_eq_right h]; exact ih i

/-- Reindexing invariance of `rttrWeight`. -/
@[simp]
theorem rttrWeight_comp_equiv {ι' : Type*} [Fintype ι']
    (e : ι' ≃ ι) (X : ι → ℝ) (D : ι → Bool) (r : ℕ) (i : ι') :
    rttrWeight (X ∘ e) (D ∘ e) r i = rttrWeight X D r (e i) := by
  induction r generalizing i with
  | zero => rw [rttrWeight_zero, rttrWeight_zero, Fintype.card_congr e]
  | succ r ih =>
    rw [rttrWeight_succ, rttrWeight_succ]
    by_cases h : r + 1 < (rttrTimes X).length
    · have h' : r + 1 < (rttrTimes (X ∘ e)).length := by rwa [rttrTimes_comp_equiv]
      rw [dite_eq_left h', dite_eq_left h]
      have hget : ((rttrTimes (X ∘ e))[r]'(Nat.lt_of_succ_lt h')) =
          ((rttrTimes X)[r]'(Nat.lt_of_succ_lt h)) := by simp_rw [rttrTimes_comp_equiv]
      have hredist : (∑ j : ι', if (X ∘ e) j = (rttrTimes X)[r] ∧ (D ∘ e) j = false then
            rttrWeight (X ∘ e) (D ∘ e) r j else 0) =
          ∑ j : ι, if X j = (rttrTimes X)[r] ∧ D j = false then rttrWeight X D r j else 0 :=
        Fintype.sum_equiv e _ _ fun j ↦ by simp only [Function.comp_apply, ih j]
      dsimp only; rw [hget, atRiskPlusCount_comp_equiv, hredist]
      simp only [Function.comp_apply, ih i]
    · have h' : ¬ r + 1 < (rttrTimes (X ∘ e)).length := by rwa [rttrTimes_comp_equiv]
      rw [dite_eq_right h', dite_eq_right h, ih i]

/-- Once `r ≥ (rttrTimes X).length - 1`, `rttrWeight X D` stays constant. -/
theorem rttrWeight_eq_of_length_sub_le (X : ι → ℝ) (D : ι → Bool) {r : ℕ}
    (hr : (rttrTimes X).length - 1 ≤ r) (i : ι) :
    rttrWeight X D (r + 1) i = rttrWeight X D r i := by
  rw [rttrWeight_succ]; exact dite_eq_right (by omega)

/-- Mass conservation at every iteration step `r` of Efron's RTTR algorithm. -/
theorem sum_rttrWeight_eq_one [Nonempty ι] (X : ι → ℝ) (D : ι → Bool) (r : ℕ) :
    ∑ i : ι, rttrWeight X D r i = 1 := by
  induction r with
  | zero =>
    simp_rw [rttrWeight_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  | succ r ih =>
    by_cases hr : r + 1 < (rttrTimes X).length
    · let tr : ℝ := (rttrTimes X)[r]'(Nat.lt_of_succ_lt hr)
      let redist : ℝ := ∑ j : ι, if X j = tr ∧ D j = false then rttrWeight X D r j else 0
      have hterm : ∀ i : ι, rttrWeight X D (r + 1) i =
          rttrWeight X D r i - (if X i = tr ∧ D i = false then rttrWeight X D r i else 0) +
            (if tr < X i then redist / (atRiskPlusCount X tr : ℝ) else 0) := fun i ↦ by
        rw [rttrWeight_succ, dite_eq_left hr]
        by_cases hc : X i = tr ∧ D i = false
        · have hnot : ¬ tr < X i := hc.1 ▸ lt_irrefl tr; simp [tr, hc]
        · by_cases hlt : tr < X i <;> simp [tr, redist, hc, hlt]
      have hplus_sum : (∑ i : ι, if tr < X i then redist / (atRiskPlusCount X tr : ℝ) else 0) =
          redist := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← atRiskPlusCount_def]
        exact mul_div_cancel₀ redist (Nat.cast_ne_zero.mpr (atRiskPlusCount_rttrTimes_pos hr).ne')
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, hplus_sum]
      change (∑ i : ι, rttrWeight X D r i) - redist + redist = 1; linarith [ih]
    · simp_rw [rttrWeight_succ, dite_eq_right hr]; exact ih

/-- Closed-form invariant for intermediate RTTR weights at step `r < (rttrTimes X).length`. -/
theorem rttrWeight_eq_of_lt_length (X : ι → ℝ) (D : ι → Bool) :
    ∀ r : ℕ, (hr : r < (rttrTimes X).length) → ∀ i : ι,
      rttrWeight X D r i = if X i < (rttrTimes X)[r] then
          if D i then rttrJ X D (X i) else 0 else rttrJ X D (rttrTimes X)[r] := by
  intro r; induction r with
  | zero =>
    intro h0 i
    have hle : (rttrTimes X)[0] ≤ X i := by
      have hne : Nonempty ι := ⟨i⟩; rw [rttrTimes_zero_eq_inf' X h0]
      exact Finset.inf'_le X (Finset.mem_univ i)
    have hfilt : (censorTimeFinset X D).filter (· < (rttrTimes X)[0]) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro u hu hlt
      obtain ⟨j, _, rfl⟩ := mem_censorTimeFinset_iff.mp hu
      have hne : Nonempty ι := ⟨j⟩; rw [rttrTimes_zero_eq_inf' X h0] at hlt
      exact hlt.not_ge (Finset.inf'_le X (Finset.mem_univ j))
    rw [rttrWeight_zero, ite_eq_right (not_lt.mpr hle), rttrJ_def, hfilt, Finset.prod_empty,
      mul_one]
  | succ r ih =>
    intro hr i; have hr0 := Nat.lt_of_succ_lt hr
    let tr : ℝ := (rttrTimes X)[r]'hr0; let tr1 : ℝ := (rttrTimes X)[r + 1]'hr
    have htr_lt : tr < tr1 := rttrTimes_lt_of_lt_length hr0 hr (Nat.lt_succ_self r)
    have hih := ih hr0
    have hredist : (∑ j : ι, if X j = tr ∧ D j = false then rttrWeight X D r j else 0) =
        rttrJ X D tr * (censorCountAt X D tr : ℝ) := by
      have hcongr : (∑ j : ι, if X j = tr ∧ D j = false then rttrWeight X D r j else 0) =
          ∑ j : ι, if X j = tr ∧ D j = false then rttrJ X D tr else 0 :=
        Finset.sum_congr rfl fun j _ ↦ by
          by_cases hj : X j = tr ∧ D j = false
          · have hnot : ¬ X j < (rttrTimes X)[r]'hr0 := by
              dsimp only [tr] at hj; rw [hj.1]; exact lt_irrefl _
            rw [ite_eq_left hj, ite_eq_left hj, hih j, ite_eq_right hnot]
          · rw [ite_eq_right hj, ite_eq_right hj]
      have hcard : (Finset.univ.filter fun j : ι ↦ X j = tr ∧ D j = false).card =
          censorCountAt X D tr := by
        rw [censorCountAt_def, eventCountAt_def]; exact congrArg Finset.card (by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true'])
      rw [hcongr, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard, mul_comm]
    rw [rttrWeight_succ, dite_eq_left hr]
    change (if X i = tr ∧ D i = false then 0
        else if tr < X i then rttrWeight X D r i +
          (∑ j : ι, if X j = tr ∧ D j = false then rttrWeight X D r j else 0) /
            (atRiskPlusCount X tr : ℝ) else rttrWeight X D r i) =
      if X i < tr1 then if D i then rttrJ X D (X i) else 0 else rttrJ X D tr1
    rw [hredist]
    rcases lt_trichotomy (X i) tr with hlt | heq | hgt
    · rw [ite_eq_right (fun h ↦ hlt.ne h.1), ite_eq_right hlt.not_gt,
        ite_eq_left (hlt.trans htr_lt), hih i]
      dsimp only [tr] at hlt ⊢; rw [ite_eq_left hlt]
    · have hlt1 : X i < tr1 := heq ▸ htr_lt
      cases hDi : D i
      · rw [ite_eq_left ⟨heq, rfl⟩, ite_eq_left hlt1]; simp
      · have hne : ¬ (X i = tr ∧ true = false) := by simp
        rw [ite_eq_right hne, ite_eq_right (heq ▸ lt_irrefl tr), ite_eq_left hlt1, hih i]
        dsimp only [tr] at heq ⊢; rw [ite_eq_right (heq ▸ lt_irrefl _), heq]; simp
    · have hnot1 : ¬ X i < tr1 := fun hbad ↦ hgt.not_ge
        ((lt_succ_rttrTimes_iff_le hr (Finset.mem_image_of_mem X (Finset.mem_univ i))).mp hbad)
      rw [ite_eq_right (fun h ↦ hgt.ne' h.1), ite_eq_left hgt, ite_eq_right hnot1, hih i]
      dsimp only [tr, tr1] at hgt ⊢; rw [ite_eq_right hgt.not_gt]
      have hfac : rttrJ X D ((rttrTimes X)[r]'hr0) + rttrJ X D ((rttrTimes X)[r]'hr0) *
            (censorCountAt X D ((rttrTimes X)[r]'hr0) : ℝ) /
              (atRiskPlusCount X ((rttrTimes X)[r]'hr0) : ℝ) =
          rttrJ X D ((rttrTimes X)[r]'hr0) * (1 + (censorCountAt X D ((rttrTimes X)[r]'hr0) : ℝ) /
            (atRiskPlusCount X ((rttrTimes X)[r]'hr0) : ℝ)) := by ring
      rw [hfac]; exact rttrJ_step X D hr

/-- Terminal RTTR weight $w_i^{\mathrm{RTTR}}$ after running `(Finset.univ.image X).card`
redistribution steps. -/
noncomputable def rttrTerminalWeight (X : ι → ℝ) (D : ι → Bool) (i : ι) : ℝ :=
  rttrWeight X D (Finset.univ.image X).card i

/-- Definitional expansion of `rttrTerminalWeight`. -/
theorem rttrTerminalWeight_def (X : ι → ℝ) (D : ι → Bool) (i : ι) :
    rttrTerminalWeight X D i = rttrWeight X D (Finset.univ.image X).card i := by rfl

/-- Every terminal RTTR weight is nonnegative. -/
theorem rttrTerminalWeight_nonneg (X : ι → ℝ) (D : ι → Bool) (i : ι) :
    0 ≤ rttrTerminalWeight X D i := rttrWeight_nonneg X D _ i

/-- Reindexing invariance of `rttrTerminalWeight`. -/
@[simp]
theorem rttrTerminalWeight_comp_equiv {ι' : Type*} [Fintype ι']
    (e : ι' ≃ ι) (X : ι → ℝ) (D : ι → Bool) (i : ι') :
    rttrTerminalWeight (X ∘ e) (D ∘ e) i = rttrTerminalWeight X D (e i) := by
  rw [rttrTerminalWeight_def, rttrTerminalWeight_def, ← rttrTimes_length, ← rttrTimes_length,
    rttrTimes_comp_equiv, rttrWeight_comp_equiv]

/-- Terminal RTTR weights sum to `1`. -/
theorem sum_rttrTerminalWeight_eq_one [Nonempty ι] (X : ι → ℝ) (D : ι → Bool) :
    ∑ i : ι, rttrTerminalWeight X D i = 1 := sum_rttrWeight_eq_one X D _

/-- Closed-form terminal RTTR weight formula:
`rttrTerminalWeight X D i =`
`if X i < sup' X then (if D i then rttrJ X D (X i) else 0) else rttrJ X D (sup' X)`. -/
theorem rttrTerminalWeight_eq [Nonempty ι] (X : ι → ℝ) (D : ι → Bool) (i : ι) :
    rttrTerminalWeight X D i =
      if X i < Finset.univ.sup' Finset.univ_nonempty X then
        if D i then rttrJ X D (X i) else 0
      else rttrJ X D (Finset.univ.sup' Finset.univ_nonempty X) := by
  have hpos : 0 < (rttrTimes X).length := by
    rw [rttrTimes_length, Finset.card_pos]; exact Finset.image_nonempty.mpr Finset.univ_nonempty
  have hlen : (Finset.univ.image X).card = ((rttrTimes X).length - 1) + 1 := by
    rw [rttrTimes_length] at *; omega
  have hsub := Nat.sub_lt hpos zero_lt_one
  rw [rttrTerminalWeight_def, hlen, rttrWeight_eq_of_length_sub_le X D le_rfl i,
    rttrWeight_eq_of_lt_length X D ((rttrTimes X).length - 1) hsub i, rttrTimes_last_eq_sup' X hsub]

/-- The redistribute-to-the-right survival estimator $\widehat{S}_{\mathrm{RTTR}}(t)$ defined as
the tail sum of terminal RTTR weights over $\{i \in \iota : t < X_i\}$. -/
noncomputable def rttrSurvival (X : ι → ℝ) (D : ι → Bool) (t : ℝ) : ℝ :=
  ∑ i : ι, if t < X i then rttrTerminalWeight X D i else 0

/-- Definitional expansion of `rttrSurvival`. -/
theorem rttrSurvival_def (X : ι → ℝ) (D : ι → Bool) (t : ℝ) :
    rttrSurvival X D t = ∑ i : ι, if t < X i then rttrTerminalWeight X D i else 0 := by rfl

/-- The redistribute-to-the-right CDF estimator $\widehat{F}_{\mathrm{RTTR}}(t) =
1 - \widehat{S}_{\mathrm{RTTR}}(t)$. -/
noncomputable def rttrCdf (X : ι → ℝ) (D : ι → Bool) (t : ℝ) : ℝ := 1 - rttrSurvival X D t

/-- Definitional expansion of `rttrCdf`. -/
theorem rttrCdf_def (X : ι → ℝ) (D : ι → Bool) (t : ℝ) :
    rttrCdf X D t = 1 - rttrSurvival X D t := by rfl

/-- `rttrSurvival X D t` is everywhere nonnegative. -/
theorem rttrSurvival_nonneg (X : ι → ℝ) (D : ι → Bool) (t : ℝ) : 0 ≤ rttrSurvival X D t :=
  Finset.sum_nonneg fun i _ ↦ by split_ifs <;> [exact rttrTerminalWeight_nonneg X D i; rfl]

/-- `rttrSurvival X D t` is everywhere bounded above by `1`. -/
theorem rttrSurvival_le_one (X : ι → ℝ) (D : ι → Bool) (t : ℝ) : rttrSurvival X D t ≤ 1 := by
  rw [rttrSurvival_def]; rcases isEmpty_or_nonempty ι with _ | _
  · simp
  · calc ∑ i : ι, (if t < X i then rttrTerminalWeight X D i else 0)
        ≤ ∑ i : ι, rttrTerminalWeight X D i := Finset.sum_le_sum fun i _ ↦ by
          split_ifs <;> [exact le_rfl; exact rttrTerminalWeight_nonneg X D i]
      _ = 1 := sum_rttrTerminalWeight_eq_one X D

/-- `rttrSurvival X D` is antitone on `ℝ`. -/
theorem antitone_rttrSurvival (X : ι → ℝ) (D : ι → Bool) : Antitone (rttrSurvival X D) := by
  intro t₁ t₂ hle; rw [rttrSurvival_def, rttrSurvival_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split_ifs with h₂ h₁ <;> [exact le_rfl; exact absurd (hle.trans_lt h₂) h₁;
    exact rttrTerminalWeight_nonneg X D i; exact le_rfl]

/-- Right-continuity of `rttrSurvival X D` at every `t : ℝ`. -/
theorem rightContinuous_rttrSurvival (X : ι → ℝ) (D : ι → Bool) (t : ℝ) :
    ContinuousWithinAt (rttrSurvival X D) (Set.Ici t) t := by
  rw [ContinuousWithinAt, show rttrSurvival X D =
    fun s ↦ ∑ i : ι, if s < X i then rttrTerminalWeight X D i else 0 from by
      ext s; rw [rttrSurvival_def]]
  refine tendsto_sum_univ fun i ↦ ?_
  by_cases hti : t < X i
  · exact tendsto_const_nhds.congr' <|
      Filter.Eventually.mono (Ico_mem_nhdsGE hti) fun s hs ↦ by simp [hti, hs.2]
  · exact tendsto_const_nhds.congr' <| eventually_nhdsWithin_of_forall fun s (hs : t ≤ s) ↦ by
      simp [hti, not_lt.mpr ((not_lt.mp hti).trans hs)]

/-- Strictly predictable left limit convergence of `rttrSurvival X D` along `𝓝[<] t`. -/
theorem tendsto_rttrSurvival_nhdsLT (X : ι → ℝ) (D : ι → Bool) (t : ℝ) :
    Tendsto (rttrSurvival X D) (𝓝[<] t)
      (𝓝 (∑ i : ι, if t ≤ X i then rttrTerminalWeight X D i else 0)) := by
  rw [show rttrSurvival X D =
    fun s ↦ ∑ i : ι, if s < X i then rttrTerminalWeight X D i else 0 from by
      ext s; rw [rttrSurvival_def]]
  refine tendsto_sum_univ fun i ↦ ?_
  by_cases hti : t ≤ X i
  · exact tendsto_const_nhds.congr' <|
      eventually_nhdsWithin_of_forall fun s (hs : s < t) ↦ by simp [hti, hs.trans_le hti]
  · exact tendsto_const_nhds.congr' <|
      Filter.Eventually.mono (Ioo_mem_nhdsLT (not_le.mp hti)) fun s hs ↦ by
        simp [hti, not_lt.mpr hs.1.le]

/-- Left limit `leftLim (rttrSurvival X D) t` equals the terminal weight sum over `t ≤ X i`. -/
theorem leftLim_rttrSurvival (X : ι → ℝ) (D : ι → Bool) (t : ℝ) :
    leftLim (rttrSurvival X D) t = ∑ i : ι, if t ≤ X i then rttrTerminalWeight X D i else 0 :=
  leftLim_eq_of_tendsto (tendsto_rttrSurvival_nhdsLT X D t)

/-- When `[Nonempty ι]` and `t < X i` for every `i`, `rttrSurvival X D t = 1`. -/
theorem rttrSurvival_eq_one_of_forall_lt [Nonempty ι] {X : ι → ℝ} (D : ι → Bool) {t : ℝ}
    (ht : ∀ i, t < X i) : rttrSurvival X D t = 1 := by
  rw [rttrSurvival_def, show (∑ i : ι, if t < X i then rttrTerminalWeight X D i else 0) =
      ∑ i : ι, rttrTerminalWeight X D i from Finset.sum_congr rfl fun i _ ↦ ite_eq_left (ht i),
    sum_rttrTerminalWeight_eq_one]

/-- When `[Nonempty ι]` and `t < inf' X`, `rttrSurvival X D t = 1`. -/
theorem rttrSurvival_eq_one_of_lt_inf' [Nonempty ι] (X : ι → ℝ) (D : ι → Bool) {t : ℝ}
    (ht : t < Finset.univ.inf' Finset.univ_nonempty X) : rttrSurvival X D t = 1 :=
  rttrSurvival_eq_one_of_forall_lt D fun i ↦ ht.trans_le (Finset.inf'_le X (Finset.mem_univ i))

/-- When `[Nonempty ι]` and `sup' X ≤ t`, `rttrSurvival X D t = 0`. -/
theorem rttrSurvival_eq_zero_of_sup'_le [Nonempty ι] (X : ι → ℝ) (D : ι → Bool) {t : ℝ}
    (ht : Finset.univ.sup' Finset.univ_nonempty X ≤ t) : rttrSurvival X D t = 0 :=
  Finset.sum_eq_zero fun i _ ↦
    ite_eq_right (not_lt.mpr ((Finset.le_sup' X (Finset.mem_univ i)).trans ht))

/-- Reindexing invariance of `rttrSurvival`. -/
@[simp]
theorem rttrSurvival_comp_equiv {ι' : Type*} [Fintype ι']
    (e : ι' ≃ ι) (X : ι → ℝ) (D : ι → Bool) (t : ℝ) :
    rttrSurvival (X ∘ e) (D ∘ e) t = rttrSurvival X D t :=
  Fintype.sum_equiv e _ _ fun i ↦ by
    simp only [Function.comp_apply, rttrTerminalWeight_comp_equiv]

/-- Reindexing invariance of `rttrCdf`. -/
@[simp]
theorem rttrCdf_comp_equiv {ι' : Type*} [Fintype ι']
    (e : ι' ≃ ι) (X : ι → ℝ) (D : ι → Bool) (t : ℝ) :
    rttrCdf (X ∘ e) (D ∘ e) t = rttrCdf X D t := by
  rw [rttrCdf_def, rttrCdf_def, rttrSurvival_comp_equiv]

/-- `rttrCdf X D t` is everywhere nonnegative. -/
theorem rttrCdf_nonneg (X : ι → ℝ) (D : ι → Bool) (t : ℝ) : 0 ≤ rttrCdf X D t :=
  sub_nonneg.mpr (rttrSurvival_le_one X D t)

/-- `rttrCdf X D t` is everywhere bounded above by `1`. -/
theorem rttrCdf_le_one (X : ι → ℝ) (D : ι → Bool) (t : ℝ) : rttrCdf X D t ≤ 1 :=
  sub_le_self 1 (rttrSurvival_nonneg X D t)

/-- `rttrCdf X D` is monotone on `ℝ`. -/
theorem monotone_rttrCdf (X : ι → ℝ) (D : ι → Bool) : Monotone (rttrCdf X D) := fun _ _ hle ↦
  sub_le_sub_left (antitone_rttrSurvival X D hle) 1

end RTTRAlgorithm

/-! ### Explicit multiplier and jump formulas: `\eqref{eq:J}`–`\eqref{eq:jumpval2}` -/

section MultiplierAndJumps

variable {ι : Type*} [Fintype ι]

private lemma atRiskPlusCount_pos_of_lt_sup' [Nonempty ι] (X : ι → ℝ) {u : ℝ}
    (hu : u < Finset.univ.sup' Finset.univ_nonempty X) : 0 < atRiskPlusCount X u := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty X; rw [atRiskPlusCount_def]
  exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj ▸ hu⟩⟩

/-- Explicit IPCW multiplier identity: for every `t ≤ sup' X`,
`rttrJ X D t = ((Fintype.card ι : ℝ) * leftLim (censorKaplanMeier X D) t)⁻¹`. -/
theorem rttrJ_eq_inv_card_mul_leftLim_censorKaplanMeier [Nonempty ι] (X : ι → ℝ) (D : ι → Bool)
    {t : ℝ} (ht : t ≤ Finset.univ.sup' Finset.univ_nonempty X) :
    rttrJ X D t = ((Fintype.card ι : ℝ) * leftLim (censorKaplanMeier X D) t)⁻¹ := by
  rw [rttrJ_def, ← inv_leftLim_censorKaplanMeier_eq_prod X D t
    (fun u _ hut ↦ atRiskPlusCount_pos_of_lt_sup' X (hut.trans_le ht)), mul_inv]

/-- Product-integral representation of `rttrJ`: when `∀ i, 0 < X i`, for every `t : ℝ`,
`rttrJ X D t` equals the left limit of `s ↦ (card)⁻¹ * productIntegral ... 0 s` at `t`. -/
theorem rttrJ_eq_leftLim_productIntegral {X : ι → ℝ} (hX : ∀ i, 0 < X i)
    (D : ι → Bool) (t : ℝ) :
    rttrJ X D t = leftLim (fun s ↦ (Fintype.card ι : ℝ)⁻¹ * productIntegral
      (fun u v ↦ ∫ x in Ioc u v, (atRiskPlusCount X x : ℝ)⁻¹ ∂(censorMeasure X D)) 0 s) t ∧
    rttrJ X D t = (Fintype.card ι : ℝ)⁻¹ * leftLim (fun s ↦ productIntegral
      (fun u v ↦ ∫ x in Ioc u v, (atRiskPlusCount X x : ℝ)⁻¹ ∂(censorMeasure X D)) 0 s) t := by
  have hsupp : censorMeasure X D (Ioc 0 t \ (censorTimeFinset X D : Set ℝ)) = 0 :=
    measure_mono_null (sdiff_subset_sdiff_left (Set.subset_univ _))
      (censorMeasure_sdiff_censorTimeFinset X D)
  have hLL_tend := tendsto_productIntegral_integral_nhdsLT_of_measure_sdiff_eq_zero
    (censorMeasure X D) hsupp (fun x ↦ (atRiskPlusCount X x : ℝ)⁻¹) le_rfl
  have hLL_val := leftLim_productIntegral_integral_of_measure_sdiff_eq_zero
    (censorMeasure X D) hsupp (fun x ↦ (atRiskPlusCount X x : ℝ)⁻¹) le_rfl
  have hfilt : (censorTimeFinset X D).filter (fun u ↦ 0 < u ∧ u < t) =
      (censorTimeFinset X D).filter (· < t) := by
    ext u; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hu, _, hut⟩ ↦ ⟨hu, hut⟩, fun ⟨hu, hut⟩ ↦ by
      obtain ⟨i, _, rfl⟩ := mem_censorTimeFinset_iff.mp hu; exact ⟨hu, hX i, hut⟩⟩
  have hLL : leftLim (fun s ↦ productIntegral
        (fun u v ↦ ∫ x in Ioc u v, (atRiskPlusCount X x : ℝ)⁻¹ ∂(censorMeasure X D)) 0 s) t =
      ∏ u ∈ (censorTimeFinset X D).filter (· < t),
        (1 + (censorCountAt X D u : ℝ) / (atRiskPlusCount X u : ℝ)) := by
    rw [hLL_val, hfilt]
    exact Finset.prod_congr rfl fun u _ ↦ by rw [censorMeasure_real_singleton, inv_mul_eq_div]
  have hmul_ll : leftLim (fun s ↦ (Fintype.card ι : ℝ)⁻¹ * productIntegral
        (fun u v ↦ ∫ x in Ioc u v, (atRiskPlusCount X x : ℝ)⁻¹ ∂(censorMeasure X D)) 0 s) t =
      (Fintype.card ι : ℝ)⁻¹ * leftLim (fun s ↦ productIntegral
        (fun u v ↦ ∫ x in Ioc u v, (atRiskPlusCount X x : ℝ)⁻¹ ∂(censorMeasure X D)) 0 s) t := by
    rw [leftLim_eq_of_tendsto (tendsto_const_nhds.mul hLL_tend), hLL_val]
  rw [rttrJ_def, ← hLL, hmul_ll]; exact ⟨rfl, rfl⟩

private lemma card_filter_eq_of_injective {X : ι → ℝ} (hX_inj : Function.Injective X)
    (P : ι → Bool) (i : ι) :
    (Finset.univ.filter fun j : ι ↦ X j = X i ∧ P j = true).card = if P i then 1 else 0 := by
  cases hPi : P i
  · rw [(show (Finset.univ.filter fun j : ι ↦ X j = X i ∧ P j = true) = ∅ from by
      rw [Finset.filter_eq_empty_iff]
      intro j _ ⟨hX, hPj⟩; rw [hX_inj hX, hPi] at hPj; cases hPj), Finset.card_empty]; rfl
  · rw [(show (Finset.univ.filter fun j : ι ↦ X j = X i ∧ P j = true) = {i} from by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun ⟨hX, _⟩ ↦ hX_inj hX, fun hji ↦ ⟨congrArg X hji, hji ▸ hPi⟩⟩),
      Finset.card_singleton]; rfl

private lemma atRiskPlusCount_eq_sub_of_strictMono {n : ℕ} {e : Fin n ≃ ι} {X : ι → ℝ}
    (hstrict : StrictMono (X ∘ e)) (j : Fin n) :
    atRiskPlusCount X (X (e j)) = n - 1 - j.1 := by
  have h1 : atRiskPlusCount X (X (e j)) = (Finset.univ.filter fun a : Fin n ↦ j.1 < a.1).card := by
    rw [atRiskPlusCount_def]
    exact Finset.card_bij (fun i _ ↦ e.symm i)
      (fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hstrict.lt_iff_lt.mp (by simpa using hi))
      (fun _ _ _ _ h ↦ e.symm.injective h)
      (fun a ha ↦ ⟨e a, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hstrict (by simpa using ha)⟩, e.symm_apply_apply a⟩)
  have hcompl : (Finset.univ.filter fun a : Fin n ↦ a.1 ≤ j.1).card = j.1 + 1 :=
    (Finset.card_bij (fun (a : Fin n) _ ↦ a.1)
      (fun _ ha ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp ha).2))
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ⟨⟨m, Nat.lt_of_lt_of_le (Finset.mem_range.mp hm) (Nat.succ_le_of_lt j.2)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)⟩, rfl⟩)).trans (Finset.card_range _)
  have htot := congrArg Finset.card (show (Finset.univ.filter fun a : Fin n ↦ j.1 < a.1) ∪
      (Finset.univ.filter fun a : Fin n ↦ a.1 ≤ j.1) = Finset.univ from by
    ext a; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact lt_or_ge j.1 a.1)
  rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun a h₁ h₂ ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂; omega),
    Finset.card_univ, Fintype.card_fin, hcompl] at htot; omega

/-- Efron's no-ties multiplier formula: under `Function.Injective X`, expresses `rttrJ X D t`
both as a product over `{j : X j < t}` and, for any order-preserving bijection `e : Fin n ≃ ι`,
as `(n : ℝ)⁻¹ * ∏_{j < k} (1 + 1 / (n - 1 - j))^{1 - D_{(j)}}`. -/
theorem rttrJ_eq_no_ties {X : ι → ℝ} (hX_inj : Function.Injective X) (D : ι → Bool) (t : ℝ) :
    rttrJ X D t = (Fintype.card ι : ℝ)⁻¹ *
      ∏ j ∈ Finset.univ.filter (fun j ↦ X j < t),
        (1 + (if D j then (0 : ℝ) else 1) / (atRiskPlusCount X (X j) : ℝ)) ∧
    ∀ {n : ℕ} (e : Fin n ≃ ι), Monotone (X ∘ e) → ∀ k : Fin n,
      rttrJ X D (X (e k)) = (n : ℝ)⁻¹ *
        ∏ j : Fin n,
          if j.1 < k.1 then
            if D (e j) then 1 else 1 + 1 / ((n : ℝ) - 1 - (j.1 : ℝ))
          else 1 := by
  have hmain : ∀ s : ℝ, rttrJ X D s = (Fintype.card ι : ℝ)⁻¹ *
      ∏ j ∈ Finset.univ.filter (fun j ↦ X j < s),
        (1 + (if D j then (0 : ℝ) else 1) / (atRiskPlusCount X (X j) : ℝ)) := by
    intro s; rw [rttrJ_def]; congr 1
    have hbij : ∏ u ∈ (censorTimeFinset X D).filter (· < s),
          (1 + (censorCountAt X D u : ℝ) / (atRiskPlusCount X u : ℝ)) =
        ∏ j ∈ Finset.univ.filter (fun j ↦ D j = false ∧ X j < s),
          (1 + (if D j then (0 : ℝ) else 1) / (atRiskPlusCount X (X j) : ℝ)) := by
      symm
      refine Finset.prod_bij (fun j _ ↦ X j)
        (fun j hj ↦ Finset.mem_filter.mpr
          ⟨mem_censorTimeFinset_iff.mpr ⟨j, (Finset.mem_filter.mp hj).2.1, rfl⟩,
            (Finset.mem_filter.mp hj).2.2⟩)
        (fun _ _ _ _ h ↦ hX_inj h)
        (fun u hu ↦ by
          obtain ⟨huC, hut⟩ := Finset.mem_filter.mp hu
          obtain ⟨j, hD, rfl⟩ := mem_censorTimeFinset_iff.mp huC
          exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hD, hut⟩, rfl⟩)
        fun j hj ↦ by
          have hD := (Finset.mem_filter.mp hj).2.1
          rw [censorCountAt_def, eventCountAt_def,
            card_filter_eq_of_injective hX_inj (fun x ↦ !D x) j, hD]; simp
    rw [hbij]
    refine Finset.prod_subset
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.2⟩)
      fun j hj hnot ↦ ?_
    have hDt : D j = true := by
      cases hDj : D j
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hDj,
          (Finset.mem_filter.mp hj).2⟩) hnot
      · rfl
    simp [hDt]
  refine ⟨hmain t, fun {n} e he k ↦ ?_⟩
  have hstrict : StrictMono (X ∘ e) := fun a b hab ↦
    lt_of_le_of_ne (he hab.le) fun h ↦ hab.ne (e.injective (hX_inj h))
  rw [hmain (X (e k)), ← Fintype.card_congr e, Fintype.card_fin]; congr 1
  have hprod_e :
      (∏ i ∈ Finset.univ.filter (fun i ↦ X i < X (e k)),
          (1 + (if D i then (0 : ℝ) else 1) / (atRiskPlusCount X (X i) : ℝ))) =
        ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k.1),
          (1 + (if D (e j) then (0 : ℝ) else 1) / ((n : ℝ) - 1 - (j.1 : ℝ))) := by
    symm
    refine Finset.prod_bij (fun j _ ↦ e j)
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hstrict (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ _ h ↦ e.injective h)
      (fun i hi ↦ ⟨e.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hstrict.lt_iff_lt.mp (by simpa using (Finset.mem_filter.mp hi).2)⟩, e.apply_symm_apply i⟩)
      fun j _ ↦ ?_
    rw [atRiskPlusCount_eq_sub_of_strictMono hstrict j, Nat.sub_sub, Nat.cast_sub (by omega),
      Nat.cast_add, Nat.cast_one]; congr 2; ring_nf
  rw [hprod_e, Finset.prod_filter]
  exact Finset.prod_congr rfl fun j _ ↦ by split_ifs <;> simp

/-- Outside `Finset.univ.image X`, `rttrSurvival X D` has zero jump. -/
theorem rttrSurvival_jump_eq_of_notMem (X : ι → ℝ) (D : ι → Bool) {u : ℝ}
    (hu : u ∉ Finset.univ.image X) :
    leftLim (rttrSurvival X D) u - rttrSurvival X D u = 0 := by
  rw [leftLim_rttrSurvival, rttrSurvival_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hne : X i ≠ u := fun h ↦ hu (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h⟩)
  by_cases hlt : u < X i
  · simp [hlt, hlt.le]
  · have hnot : ¬ u ≤ X i := fun hle ↦ hlt (hle.lt_of_ne hne.symm)
    simp [hlt, hnot]

/-- Generalized RTTR jump formula allowing arbitrary ties: for every `u ∈ Finset.univ.image X`,
`leftLim (rttrSurvival X D) u - rttrSurvival X D u` equals `rttrJ X D u * eventCountAt X D u` if
`u < sup' X`, and `rttrJ X D (sup' X) * atRiskCount X (sup' X)` otherwise. -/
theorem rttrSurvival_jump_eq [Nonempty ι] (X : ι → ℝ) (D : ι → Bool) {u : ℝ}
    (hu : u ∈ Finset.univ.image X) :
    leftLim (rttrSurvival X D) u - rttrSurvival X D u =
      if u < Finset.univ.sup' Finset.univ_nonempty X then
        rttrJ X D u * (eventCountAt X D u : ℝ)
      else
        rttrJ X D (Finset.univ.sup' Finset.univ_nonempty X) *
          (atRiskCount X (Finset.univ.sup' Finset.univ_nonempty X) : ℝ) := by
  have hsub : leftLim (rttrSurvival X D) u - rttrSurvival X D u =
      ∑ i : ι, if X i = u then rttrTerminalWeight X D i else 0 := by
    rw [leftLim_rttrSurvival, rttrSurvival_def, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rcases lt_trichotomy (X i) u with hlt | heq | hgt <;>
        [simp [hlt.ne, hlt.not_ge, hlt.not_gt]; simp [heq]; simp [hgt.ne', hgt.le, hgt]]
  rw [hsub]
  by_cases huM : u < Finset.univ.sup' Finset.univ_nonempty X
  · rw [ite_eq_left huM]
    have hcongr : (∑ i : ι, if X i = u then rttrTerminalWeight X D i else 0) =
        ∑ i : ι, if X i = u ∧ D i = true then rttrJ X D u else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by
        by_cases hxi : X i = u
        · rw [ite_eq_left hxi, rttrTerminalWeight_eq, ite_eq_left (hxi.symm ▸ huM)]
          cases D i <;> simp [hxi]
        · simp [hxi]
    rw [hcongr, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← eventCountAt_def, mul_comm]
  · have hu_eq : u = Finset.univ.sup' Finset.univ_nonempty X := by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hu
      exact le_antisymm (hi ▸ Finset.le_sup' X (Finset.mem_univ i)) (not_lt.mp huM)
    rw [ite_eq_right huM, hu_eq]
    have hcongr : (∑ i : ι, if X i = Finset.univ.sup' Finset.univ_nonempty X then
          rttrTerminalWeight X D i else 0) =
        ∑ i : ι, if Finset.univ.sup' Finset.univ_nonempty X ≤ X i then
          rttrJ X D (Finset.univ.sup' Finset.univ_nonempty X) else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by
        have hle := Finset.le_sup' X (Finset.mem_univ i)
        by_cases hxi : X i = Finset.univ.sup' Finset.univ_nonempty X
        · rw [ite_eq_left hxi, rttrTerminalWeight_eq, ite_eq_right (hxi.symm ▸ lt_irrefl _)]
          simp [hxi]
        · simp [hxi, not_le.mpr (hle.lt_of_ne hxi)]
    rw [hcongr, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← atRiskCount_def, mul_comm]

/-- Specialization of `rttrSurvival_jump_eq` when all observed times are pairwise distinct
(`Function.Injective X`). -/
theorem rttrSurvival_jump_eq_of_injective [Nonempty ι] {X : ι → ℝ}
    (hX_inj : Function.Injective X) (D : ι → Bool) (k : ι) :
    leftLim (rttrSurvival X D) (X k) - rttrSurvival X D (X k) =
      if X k < Finset.univ.sup' Finset.univ_nonempty X then
        if D k then rttrJ X D (X k) else 0
      else rttrJ X D (Finset.univ.sup' Finset.univ_nonempty X) := by
  rw [rttrSurvival_jump_eq X D (Finset.mem_image_of_mem X (Finset.mem_univ k))]
  by_cases hlt : X k < Finset.univ.sup' Finset.univ_nonempty X
  · rw [ite_eq_left hlt, ite_eq_left hlt, eventCountAt_def,
      card_filter_eq_of_injective hX_inj D k]; cases D k <;> simp
  · rw [ite_eq_right hlt, ite_eq_right hlt]
    have hkM : X k = Finset.univ.sup' Finset.univ_nonempty X :=
      le_antisymm (Finset.le_sup' X (Finset.mem_univ k)) (not_lt.mp hlt)
    have hY : atRiskCount X (Finset.univ.sup' Finset.univ_nonempty X) = 1 := by
      rw [atRiskCount_def, show (Finset.univ.filter fun i : ι ↦
          Finset.univ.sup' Finset.univ_nonempty X ≤ X i) = {k} from by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun hle ↦ hX_inj
          ((le_antisymm (Finset.le_sup' X (Finset.mem_univ i)) hle).trans hkM.symm),
          fun hik ↦ hik ▸ hkM.ge⟩, Finset.card_singleton]
    rw [hY, Nat.cast_one, mul_one]

end MultiplierAndJumps

/-! ### General step-function representation and repaired `\eqref{eq:rttr-gen}` -/

section StepFunctionAndRepairedRttrGen

private lemma eq_on_Ioc_of_isLocallyConstant_on {S : Finset ℝ} {U : Set ℝ} {H : ℝ → ℝ}
    (hrc : ∀ a ∈ U, ContinuousWithinAt H (Set.Ici a) a)
    (hlc : IsLocallyConstant (fun x : ↥(U \ (S : Set ℝ)) ↦ H x.1))
    {a b : ℝ} (hab : a ≤ b) (hIcc : Set.Icc a b ⊆ U)
    (hdisj : ∀ u ∈ S, ¬ (a < u ∧ u ≤ b)) : H a = H b := by
  rcases hab.eq_or_lt with rfl | hlt
  · rfl
  · have hsub : Set.Ioc a b ⊆ U \ (S : Set ℝ) := fun x hx ↦
      ⟨hIcc ⟨hx.1.le, hx.2⟩, fun hxS ↦ hdisj x hxS hx⟩
    let T : Set ↥(U \ (S : Set ℝ)) := Subtype.val ⁻¹' Set.Ioc a b
    have hT_pre : IsPreconnected T := by
      have himg : Subtype.val '' T = Set.Ioc a b :=
        Subtype.image_preimage_coe _ _ |>.trans (Set.inter_eq_self_of_subset_right hsub)
      exact Topology.IsEmbedding.subtypeVal.isInducing.isPreconnected_image.mp
        (himg ▸ isPreconnected_Ioc)
    have hconst : ∀ x ∈ Set.Ioc a b, H x = H b := fun x hx ↦
      hlc.apply_eq_of_isPreconnected hT_pre (x := ⟨x, hsub hx⟩) (y := ⟨b, hsub ⟨hlt, le_rfl⟩⟩)
        hx ⟨hlt, le_rfl⟩
    exact tendsto_nhds_unique
      ((hrc a (hIcc ⟨le_rfl, hlt.le⟩)).tendsto.mono_left
        (nhdsWithin_mono a Set.Ioi_subset_Ici_self))
      (tendsto_const_nhds.congr' <|
        Filter.Eventually.mono (Ioc_mem_nhdsGT hlt) fun x hx ↦ (hconst x hx).symm)

/-- Core step-function telescoping lemma: if `H` equals `1` strictly below `S` and is constant on
every interval `(a, b]` disjoint from `S`, then
`H t = 1 - ∑ u ∈ S.filter (· ≤ t), (leftLim H u - H u)`. -/
theorem stepFun_eq_one_sub_sum_jumps_of_const_intervals (S : Finset ℝ) (H : ℝ → ℝ)
    (hinit : ∀ t : ℝ, (∀ u ∈ S, t < u) → H t = 1)
    (hconst : ∀ a b : ℝ, a ≤ b → (∀ u ∈ S, ¬ (a < u ∧ u ≤ b)) → H a = H b)
    (t : ℝ) : H t = 1 - ∑ u ∈ S.filter (· ≤ t), (leftLim H u - H u) := by
  have haux : ∀ n : ℕ, ∀ t : ℝ, (S.filter (· ≤ t)).card = n →
      H t = 1 - ∑ u ∈ S.filter (· ≤ t), (leftLim H u - H u) := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro t hcard; let F : Finset ℝ := S.filter (· ≤ t)
      rcases F.eq_empty_or_nonempty with hF | hF
      · rw [show S.filter (· ≤ t) = F from rfl, hF, Finset.sum_empty, sub_zero]
        exact hinit t fun u hu ↦ by
          by_contra hnot; have huF : u ∈ F := Finset.mem_filter.mpr ⟨hu, not_lt.mp hnot⟩
          simp [hF] at huF
      · let m : ℝ := F.max' hF; have hmF := F.max'_mem hF
        have hmt : m ≤ t := (Finset.mem_filter.mp hmF).2
        have hHmHt : H m = H t := hconst m t hmt fun u huS ⟨hmu, hut⟩ ↦
          hmu.not_ge (F.le_max' u (Finset.mem_filter.mpr ⟨huS, hut⟩))
        let L : Finset ℝ := S.filter (· < m)
        rcases L.eq_empty_or_nonempty with hL | hL
        · have hF_sing : F = {m} := by
            ext u; simp only [Finset.mem_singleton]
            refine ⟨fun huF ↦ le_antisymm (F.le_max' u huF) ?_, fun h ↦ h ▸ hmF⟩
            by_contra hnot; have huL : u ∈ L :=
              Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp huF).1, not_le.mp hnot⟩
            simp [hL] at huL
          have htend1 : Tendsto H (𝓝[<] m) (𝓝 1) := tendsto_const_nhds.congr' <|
            eventually_nhdsWithin_of_forall fun s (hs : s < m) ↦ (hinit s fun u huS ↦ by
              by_contra hnot; have huL : u ∈ L :=
                Finset.mem_filter.mpr ⟨huS, (not_lt.mp hnot).trans_lt hs⟩
              simp [hL] at huL).symm
          rw [show S.filter (· ≤ t) = F from rfl, hF_sing, Finset.sum_singleton,
            leftLim_eq_of_tendsto htend1, ← hHmHt]; ring
        · let p : ℝ := L.max' hL; have hpm : p < m := (Finset.mem_filter.mp (L.max'_mem hL)).2
          have htend_p : Tendsto H (𝓝[<] m) (𝓝 (H p)) := tendsto_const_nhds.congr' <|
            Filter.Eventually.mono (Ioo_mem_nhdsLT hpm) fun s ⟨hps, hsm⟩ ↦
              hconst p s hps.le fun u huS ⟨hpu, hus⟩ ↦
                hpu.not_ge (L.le_max' u (Finset.mem_filter.mpr ⟨huS, hus.trans_lt hsm⟩))
          have hF_ins : F = insert m (S.filter (· ≤ p)) := by
            ext u; simp only [Finset.mem_insert]
            refine ⟨fun huF ↦ (F.le_max' u huF).eq_or_lt.imp id fun hum ↦
                Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp huF).1,
                  L.le_max' u (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp huF).1, hum⟩)⟩, ?_⟩
            rintro (rfl | huP)
            · exact hmF
            · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp huP).1,
                (Finset.mem_filter.mp huP).2.trans (hpm.le.trans hmt)⟩
          have hm_not : m ∉ S.filter (· ≤ p) := fun hmP ↦ hpm.not_ge (Finset.mem_filter.mp hmP).2
          have hcard_lt : (S.filter (· ≤ p)).card < n := by
            rw [← hcard, show S.filter (· ≤ t) = F from rfl, hF_ins,
              Finset.card_insert_of_notMem hm_not]; exact Nat.lt_succ_self _
          have hHp := ih _ hcard_lt p rfl
          rw [show S.filter (· ≤ t) = F from rfl, hF_ins, Finset.sum_insert hm_not,
            leftLim_eq_of_tendsto htend_p, ← hHmHt]; linarith
  exact haux (S.filter (· ≤ t)).card t rfl

/-- General step-function representation: any function `H : ℝ → ℝ` that is right-continuous
everywhere, locally constant on `(S : Set ℝ)ᶜ`, and equal to `1` strictly below `S` satisfies
`H t = 1 - ∑ u ∈ S.filter (· ≤ t), (leftLim H u - H u)` for every `t : ℝ`. -/
theorem stepFun_eq_one_sub_sum_jumps (S : Finset ℝ) (H : ℝ → ℝ)
    (hinit : ∀ t : ℝ, (∀ u ∈ S, t < u) → H t = 1)
    (hrc : ∀ t : ℝ, ContinuousWithinAt H (Set.Ici t) t)
    (hlc : IsLocallyConstant (fun x : ↥((S : Set ℝ)ᶜ) ↦ H x.1)) (t : ℝ) :
    H t = 1 - ∑ u ∈ S.filter (· ≤ t), (leftLim H u - H u) :=
  stepFun_eq_one_sub_sum_jumps_of_const_intervals S H hinit
    (fun _ _ hab hdisj ↦ eq_on_Ioc_of_isLocallyConstant_on (fun a _ ↦ hrc a)
      (hlc.comp_continuous (Continuous.subtype_mk continuous_subtype_val fun x ↦ x.2.2))
      hab (Set.subset_univ _) hdisj) t

/-- Half-line `[0, ∞)` version of the step-function representation: when `S` is nonempty with
strictly positive points and `H` is `1` on `[0, min' S)`, right-continuous on `[0, ∞)`, and
locally constant on `[0, ∞) \ S`, the jump-sum formula holds for every `t ≥ 0`. -/
theorem stepFun_eq_one_sub_sum_jumps_Ici {S : Finset ℝ} (hS : S.Nonempty)
    (hS_pos : ∀ u ∈ S, 0 < u) (H : ℝ → ℝ)
    (hinit : ∀ t ∈ Set.Ico 0 (S.min' hS), H t = 1)
    (hrc : ∀ t ≥ 0, ContinuousWithinAt H (Set.Ici t) t)
    (hlc : IsLocallyConstant (fun x : ↥(Set.Ici (0 : ℝ) \ (S : Set ℝ)) ↦ H x.1))
    {t : ℝ} (ht : 0 ≤ t) :
    H t = 1 - ∑ u ∈ S.filter (· ≤ t), (leftLim H u - H u) := by
  let H' : ℝ → ℝ := fun x ↦ if 0 ≤ x then H x else 1
  have hconst_Ici : ∀ a b : ℝ, 0 ≤ a → a ≤ b → (∀ u ∈ S, ¬ (a < u ∧ u ≤ b)) → H a = H b :=
    fun a b ha0 hab hdisj ↦ eq_on_Ioc_of_isLocallyConstant_on (fun x hx ↦ hrc x hx) hlc hab
      (fun _ hx ↦ ha0.trans hx.1) hdisj
  have hmain := stepFun_eq_one_sub_sum_jumps_of_const_intervals S H'
    (fun s hs ↦ by
      by_cases hs0 : 0 ≤ s
      · dsimp only [H']; rw [ite_eq_left hs0]; exact hinit s ⟨hs0, hs _ (S.min'_mem hS)⟩
      · dsimp only [H']; exact ite_eq_right hs0)
    (fun a b hab hdisj ↦ by
      by_cases ha0 : 0 ≤ a
      · dsimp only [H']; rw [ite_eq_left ha0, ite_eq_left (ha0.trans hab)]
        exact hconst_Ici a b ha0 hab hdisj
      · by_cases hb0 : 0 ≤ b
        · have h0b := hconst_Ici 0 b le_rfl hb0 fun u hu ⟨h0u, hub⟩ ↦
            hdisj u hu ⟨(not_le.mp ha0).trans h0u, hub⟩
          have h01 : H 0 = 1 := hinit 0 ⟨le_rfl, hS_pos _ (S.min'_mem hS)⟩
          dsimp only [H']; rw [ite_eq_right ha0, ite_eq_left hb0, ← h0b, h01]
        · dsimp only [H']; rw [ite_eq_right ha0, ite_eq_right hb0]) t
  rw [show H' t = H t from ite_eq_left ht] at hmain; rw [hmain]; congr 1
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hu_pos : 0 < u := hS_pos u (Finset.mem_filter.mp hu).1
  let L : Finset ℝ := S.filter (· < u)
  have hll_u : leftLim H' u = leftLim H u := by
    rcases L.eq_empty_or_nonempty with hL | hL
    · have hconst1 : ∀ s ∈ Set.Ioo 0 u, H s = 1 := fun s ⟨hs0, hsu⟩ ↦ hinit s ⟨hs0.le, by
        by_contra hnot; have hmin_L : S.min' hS ∈ L :=
          Finset.mem_filter.mpr ⟨S.min'_mem hS, (not_lt.mp hnot).trans_lt hsu⟩
        simp [hL] at hmin_L⟩
      exact (leftLim_eq_of_tendsto (tendsto_const_nhds.congr' <|
          Filter.Eventually.mono (Ioo_mem_nhdsLT hu_pos) fun s hs ↦ by
            rw [show H' s = H s from ite_eq_left hs.1.le, hconst1 s hs])).trans
        (leftLim_eq_of_tendsto (tendsto_const_nhds.congr' <|
          Filter.Eventually.mono (Ioo_mem_nhdsLT hu_pos) fun s hs ↦
            (hconst1 s hs).symm)).symm
    · let p : ℝ := L.max' hL; have hpL := L.max'_mem hL
      have hp_pos : 0 < p := hS_pos p (Finset.mem_filter.mp hpL).1
      have hpu : p < u := (Finset.mem_filter.mp hpL).2
      have hconst_p : ∀ s ∈ Set.Ioo p u, H s = H p := fun s ⟨hps, hsu⟩ ↦
        (hconst_Ici p s hp_pos.le hps.le fun v hvS ⟨hpv, hvs⟩ ↦
          hpv.not_ge (L.le_max' v (Finset.mem_filter.mpr ⟨hvS, hvs.trans_lt hsu⟩))).symm
      exact (leftLim_eq_of_tendsto (tendsto_const_nhds.congr' <|
          Filter.Eventually.mono (Ioo_mem_nhdsLT hpu) fun s hs ↦ by
            rw [show H' s = H s from ite_eq_left (hp_pos.trans hs.1).le, hconst_p s hs])).trans
        (leftLim_eq_of_tendsto (tendsto_const_nhds.congr' <|
          Filter.Eventually.mono (Ioo_mem_nhdsLT hpu) fun s hs ↦
            (hconst_p s hs).symm)).symm
  rw [show H' u = H u from ite_eq_left hu_pos.le, hll_u]

/-- `rttrSurvival X D` is locally constant off the finite set of observed times
`Finset.univ.image X`. -/
theorem isLocallyConstant_rttrSurvival_compl {ι : Type*} [Fintype ι] (X : ι → ℝ) (D : ι → Bool) :
    IsLocallyConstant (fun x : ↥((Finset.univ.image X : Set ℝ)ᶜ) ↦ rttrSurvival X D x.1) := by
  rw [IsLocallyConstant.iff_exists_open]; intro x
  let U : Set ℝ := ⋂ i : ι, if x.1 < X i then Set.Iio (X i) else Set.Ioi (X i)
  have hx_mem : x.1 ∈ U := Set.mem_iInter.mpr fun i ↦ by
    by_cases hlt : x.1 < X i
    · rw [ite_eq_left hlt]; exact hlt
    · rw [ite_eq_right hlt]; exact (not_lt.mp hlt).lt_of_ne fun heq ↦
        x.2 (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, heq⟩))
  refine ⟨Subtype.val ⁻¹' U, (isOpen_iInter_of_finite fun i ↦ by
    split_ifs <;> [exact isOpen_Iio; exact isOpen_Ioi]).preimage continuous_subtype_val,
    hx_mem, fun y hy ↦ ?_⟩
  rw [Set.mem_preimage, Set.mem_iInter] at hy; rw [rttrSurvival_def, rttrSurvival_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hyi := hy i
  by_cases hlt : x.1 < X i
  · rw [ite_eq_left hlt] at hyi; simp [hlt, show y.1 < X i from hyi]
  · rw [ite_eq_right hlt] at hyi; simp [hlt, (show X i < y.1 from hyi).not_gt]

/-- Explicit jump-sum expansion of `rttrSurvival X D` over the observed times
`(Finset.univ.image X).filter (· ≤ t)` for all `t : ℝ`. -/
theorem rttrSurvival_eq_one_sub_sum_jumps {ι : Type*} [Fintype ι] [Nonempty ι]
    (X : ι → ℝ) (D : ι → Bool) (t : ℝ) :
    rttrSurvival X D t = 1 - ∑ u ∈ (Finset.univ.image X).filter (· ≤ t),
      if u < Finset.univ.sup' Finset.univ_nonempty X then
        rttrJ X D u * (eventCountAt X D u : ℝ)
      else
        rttrJ X D (Finset.univ.sup' Finset.univ_nonempty X) *
          (atRiskCount X (Finset.univ.sup' Finset.univ_nonempty X) : ℝ) := by
  have hstep := stepFun_eq_one_sub_sum_jumps (Finset.univ.image X) (rttrSurvival X D)
    (fun s hs ↦ rttrSurvival_eq_one_of_forall_lt D fun i ↦
      hs (X i) (Finset.mem_image_of_mem X (Finset.mem_univ i)))
    (rightContinuous_rttrSurvival X D) (isLocallyConstant_rttrSurvival_compl X D) t
  rw [hstep]; congr 1
  exact Finset.sum_congr rfl fun u hu ↦ rttrSurvival_jump_eq X D (Finset.mem_filter.mp hu).1

private lemma card_fin_filter_lt {m k : ℕ} (hk : k ≤ m) :
    (Finset.univ.filter fun r : Fin m ↦ r.1 < k).card = k :=
  (Finset.card_bij (fun (r : Fin m) _ ↦ r.1)
    (fun _ hr ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hr).2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun j hj ↦ ⟨⟨j, (Finset.mem_range.mp hj).trans_le hk⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩, rfl⟩)).trans
    (Finset.card_range _)

/-- Indexed form of the RTTR jump-sum expansion over `r : Fin (rttrTimes X).length` with
cutoff `k = ((Finset.univ.image X).filter (· ≤ t)).card`. -/
theorem rttrSurvival_eq_one_sub_sum_jumps_indexed {ι : Type*} [Fintype ι] [Nonempty ι]
    (X : ι → ℝ) (D : ι → Bool) (t : ℝ) :
    let k : ℕ := ((Finset.univ.image X).filter (· ≤ t)).card
    rttrSurvival X D t = 1 - ∑ r : Fin (rttrTimes X).length,
      if r.1 < k then
        if h : r.1 + 1 < (rttrTimes X).length then
          rttrJ X D ((rttrTimes X)[r.1]'(Nat.lt_of_succ_lt h)) *
            (eventCountAt X D ((rttrTimes X)[r.1]'(Nat.lt_of_succ_lt h)) : ℝ)
        else
          rttrJ X D (Finset.univ.sup' Finset.univ_nonempty X) *
            (atRiskCount X (Finset.univ.sup' Finset.univ_nonempty X) : ℝ)
      else 0 := by
  intro k; rw [rttrSurvival_eq_one_sub_sum_jumps]; congr 1
  let m : ℕ := (rttrTimes X).length
  let A : Finset (Fin m) := Finset.univ.filter fun r ↦ (rttrTimes X)[r.1] ≤ t
  let B : Finset (Fin m) := Finset.univ.filter fun r ↦ r.1 < k
  have hk_le : k ≤ m := by dsimp only [k, m]; rw [rttrTimes_length]; exact Finset.card_filter_le _ _
  have hnodup : (rttrTimes X).Nodup := by rw [rttrTimes_def]; exact Finset.sort_nodup _ _
  have hbij_AF : A.card = ((Finset.univ.image X).filter (· ≤ t)).card :=
    Finset.card_bij (fun (r : Fin m) _ ↦ (rttrTimes X)[r.1])
      (fun r hr ↦ Finset.mem_filter.mpr
        ⟨(mem_rttrTimes_iff X).mp (List.getElem_mem r.2), (Finset.mem_filter.mp hr).2⟩)
      (fun _ _ _ _ heq ↦ List.nodup_iff_injective_getElem.mp hnodup heq)
      fun u hu ↦ by
        obtain ⟨i, hi, hiu⟩ := List.mem_iff_getElem.mp
          ((mem_rttrTimes_iff X).mpr (Finset.mem_filter.mp hu).1)
        exact ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hiu ▸ (Finset.mem_filter.mp hu).2⟩, hiu⟩
  have hAB : A = B := Finset.eq_of_subset_of_card_le (fun r hr ↦ by
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩; by_contra hnot
    let C : Finset (Fin m) := Finset.univ.filter fun s ↦ s.1 < r.1 + 1
    have hle_card := Finset.card_le_card (fun s (hs : s ∈ C) ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (rttrTimes_le_of_le_length s.2 r.2
        (Nat.lt_succ_iff.mp (Finset.mem_filter.mp hs).2)).trans (Finset.mem_filter.mp hr).2⟩)
    rw [card_fin_filter_lt (Nat.succ_le_of_lt r.2), hbij_AF] at hle_card
    change r.1 + 1 ≤ k at hle_card; omega) (by rw [hbij_AF, card_fin_filter_lt hk_le])
  rw [← Finset.sum_filter]; change _ = ∑ r ∈ B, _; rw [← hAB]; symm
  refine Finset.sum_bij (fun (r : Fin m) _ ↦ (rttrTimes X)[r.1])
    (fun r hr ↦ Finset.mem_filter.mpr
      ⟨(mem_rttrTimes_iff X).mp (List.getElem_mem r.2), (Finset.mem_filter.mp hr).2⟩)
    (fun _ _ _ _ heq ↦ List.nodup_iff_injective_getElem.mp hnodup heq)
    (fun u hu ↦ by
      obtain ⟨i, hi, hiu⟩ := List.mem_iff_getElem.mp
        ((mem_rttrTimes_iff X).mpr (Finset.mem_filter.mp hu).1)
      exact ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hiu ▸ (Finset.mem_filter.mp hu).2⟩, hiu⟩)
    fun r _ ↦ ?_
  have hm_pos : 0 < m := by
    dsimp only [m]; rw [rttrTimes_length, Finset.card_pos]
    exact Finset.image_nonempty.mpr Finset.univ_nonempty
  have hlast : m - 1 < m := Nat.sub_lt hm_pos zero_lt_one
  by_cases hsucc : r.1 + 1 < m
  · have hlt_sup : (rttrTimes X)[r.1] < Finset.univ.sup' Finset.univ_nonempty X := by
      rw [← rttrTimes_last_eq_sup' X hlast]; exact rttrTimes_lt_of_lt_length r.2 hlast (by omega)
    rw [dite_eq_left hsucc, ite_eq_left hlt_sup]
  · have heq_last : r.1 = m - 1 := by have hr_lt := r.2; omega
    have heq_sup : (rttrTimes X)[r.1] = Finset.univ.sup' Finset.univ_nonempty X := by
      calc (rttrTimes X)[r.1] = (rttrTimes X)[m - 1]'hlast := by congr 1
        _ = Finset.univ.sup' Finset.univ_nonempty X := rttrTimes_last_eq_sup' X hlast
    rw [dite_eq_right hsucc, ite_eq_right (heq_sup ▸ lt_irrefl _)]

/-- Counterexample showing that right-continuity, equality to `1` on `[0, min' S)`,
nonnegativity of jumps on `S`, and zero jumps off `S` do not force `H` to equal
`1 - ∑ u ∈ S.filter (· ≤ t), (leftLim H u - H u)` without local constancy on `Sᶜ`. -/
theorem erratum_stepFun_counterexample :
    ∃ (S : Finset ℝ) (hS : S.Nonempty) (H : ℝ → ℝ),
      (∀ u ∈ S, 0 < u) ∧ (∀ t, ContinuousWithinAt H (Set.Ici t) t) ∧ Antitone H ∧
      (∀ t, 0 ≤ H t ∧ H t ≤ 1) ∧ (∀ t ∈ Set.Ico 0 (S.min' hS), H t = 1) ∧
      (∀ u ∈ S, 0 ≤ leftLim H u - H u) ∧ (∀ t ∉ S, leftLim H t - H t = 0) ∧
      ∃ t ≥ 0, H t ≠ 1 - ∑ u ∈ S.filter (· ≤ t), (leftLim H u - H u) := by
  let S : Finset ℝ := {1}
  have hS : S.Nonempty := Finset.singleton_nonempty 1
  let H : ℝ → ℝ := fun t ↦ (max 1 t)⁻¹
  have hcont : Continuous H :=
    (continuous_const.max continuous_id).inv₀ fun x ↦ by
      change max 1 x ≠ 0; linarith [le_max_left (1 : ℝ) x]
  have hanti : Antitone H := fun a _ hab ↦
    inv_anti₀ (by linarith [le_max_left (1 : ℝ) a]) (sup_le_sup_left hab 1)
  have hll : ∀ t, leftLim H t = H t := fun t ↦
    leftLim_eq_of_tendsto (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  refine ⟨S, hS, H, fun u hu ↦ (Finset.mem_singleton.mp hu).symm ▸ zero_lt_one,
    fun t ↦ hcont.continuousWithinAt, hanti, fun t ↦ ?_, fun t ht ↦ ?_,
    fun u _ ↦ by rw [hll u, sub_self], fun t _ ↦ by rw [hll t, sub_self], ⟨2, by norm_num, ?_⟩⟩
  · have h1 : (1 : ℝ) ≤ max 1 t := le_max_left 1 t
    exact ⟨inv_nonneg.mpr (zero_le_one.trans h1), inv_le_one_of_one_le₀ h1⟩
  · rw [Finset.min'_singleton] at ht; dsimp only [H]; rw [max_eq_left ht.2.le, inv_one]
  · have hsum : ∑ u ∈ S.filter (· ≤ (2 : ℝ)), (leftLim H u - H u) = 0 :=
      Finset.sum_eq_zero fun u _ ↦ by rw [hll u, sub_self]
    have hH2 : H 2 = 2⁻¹ := by dsimp only [H]; rw [max_eq_right (by norm_num : (1 : ℝ) ≤ 2)]
    rw [hH2, hsum, sub_zero]; norm_num

/-- Counterexample showing that omitting the terminal at-risk multiplicity `atRiskCount X (sup' X)`
on the final term `rttrJ X D (sup' X)` makes the jump-sum formula fail whenever
`atRiskCount X (sup' X) > 1`. -/
theorem erratum_rttr_gen_missing_atRiskCount :
    ∃ (X : Fin 2 → ℝ) (D : Fin 2 → Bool), (∀ i, 0 < X i) ∧
      let m := (rttrTimes X).length
      let k := ((Finset.univ.image X).filter (· ≤ (1 : ℝ))).card
      rttrSurvival X D 1 ≠ 1 - ∑ r : Fin m,
        if r.1 < k then
          if h : r.1 + 1 < m then
            rttrJ X D ((rttrTimes X)[r.1]'(Nat.lt_of_succ_lt h)) *
              (eventCountAt X D ((rttrTimes X)[r.1]'(Nat.lt_of_succ_lt h)) : ℝ)
          else rttrJ X D (Finset.univ.sup' Finset.univ_nonempty X)
        else 0 := by
  let X : Fin 2 → ℝ := fun _ ↦ 1
  let D : Fin 2 → Bool := fun _ ↦ true
  refine ⟨X, D, fun _ ↦ zero_lt_one, ?_⟩
  have himg : Finset.univ.image X = {1} := by
    ext u; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton, X]
    exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨0, h.symm⟩⟩
  have hsup : Finset.univ.sup' Finset.univ_nonempty X = 1 :=
    le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl) (Finset.le_sup' X (Finset.mem_univ 0))
  have hm : (rttrTimes X).length = 1 := by rw [rttrTimes_length, himg, Finset.card_singleton]
  have hk : ((Finset.univ.image X).filter (· ≤ (1 : ℝ))).card = 1 := by
    rw [himg, Finset.filter_eq_self.mpr fun u hu ↦ (Finset.mem_singleton.mp hu).le,
      Finset.card_singleton]
  have hJ1 : rttrJ X D 1 = 1 / 2 := by
    rw [rttrJ_def, Fintype.card_fin, censorTimeFinset_true X, Finset.filter_empty,
      Finset.prod_empty, mul_one]; norm_num
  dsimp only; rw [rttrSurvival_eq_zero_of_sup'_le X D hsup.le, hsup, hJ1]
  have heq : ∀ r : Fin (rttrTimes X).length,
      (if r.1 < ((Finset.univ.image X).filter (· ≤ (1 : ℝ))).card then
        if h : r.1 + 1 < (rttrTimes X).length then
          rttrJ X D ((rttrTimes X)[r.1]'(Nat.lt_of_succ_lt h)) *
            (eventCountAt X D ((rttrTimes X)[r.1]'(Nat.lt_of_succ_lt h)) : ℝ)
        else 1 / 2 else 0) = 1 / 2 := fun r ↦ by
    have h1 : r.1 < ((Finset.univ.image X).filter (· ≤ (1 : ℝ))).card := by omega
    have h2 : ¬ r.1 + 1 < (rttrTimes X).length := by omega
    rw [ite_eq_left h1, dite_eq_right h2]
  simp_rw [heq, Finset.sum_const, Finset.card_fin, hm, one_smul]; norm_num

/-- Counterexample showing that evaluating the event count at the cutoff time instead of the
summation index time makes the jump-sum formula fail even when `m = n = 2`. -/
theorem erratum_rttr_gen_wrong_index :
    ∃ (X : Fin 2 → ℝ) (D : Fin 2 → Bool), (∀ i, 0 < X i) ∧ Function.Injective X ∧
      eventCountAt X D 1 ≠ eventCountAt X D 2 ∧ rttrSurvival X D 1 = 1 / 2 ∧
      1 - rttrJ X D 1 * (eventCountAt X D 2 : ℝ) ≠ rttrSurvival X D 1 := by
  let X : Fin 2 → ℝ := ![1, 2]
  let D : Fin 2 → Bool := ![true, false]
  have hev1 : eventCountAt X D 1 = 1 := by
    rw [eventCountAt_def, show (Finset.univ.filter fun i : Fin 2 ↦ X i = 1 ∧ D i = true) = {0}
      from by ext i; fin_cases i <;> simp [X, D], Finset.card_singleton]
  have hev2 : eventCountAt X D 2 = 0 := by
    rw [eventCountAt_def, show (Finset.univ.filter fun i : Fin 2 ↦ X i = 2 ∧ D i = true) = ∅
      from by ext i; fin_cases i <;> simp [X, D], Finset.card_empty]
  have hsup : Finset.univ.sup' Finset.univ_nonempty X = 2 :=
    le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> simp [X])
      (Finset.le_sup' X (Finset.mem_univ 1))
  have hJ1 : rttrJ X D 1 = 1 / 2 := by
    rw [rttrJ_def, Fintype.card_fin, show (censorTimeFinset X D).filter (· < (1 : ℝ)) = ∅ from by
      rw [Finset.filter_eq_empty_iff]; intro u hu hlt
      obtain ⟨i, hiD, hiu⟩ := mem_censorTimeFinset_iff.mp hu
      have hlt' : X i < 1 := hiu.symm ▸ hlt; fin_cases i <;> simp_all [X, D]; linarith,
      Finset.prod_empty, mul_one]; norm_num
  have hsurv1 : rttrSurvival X D 1 = 1 / 2 := by
    rw [rttrSurvival_def, Fin.sum_univ_two, ite_eq_right (by simp [X] : ¬ (1 : ℝ) < X 0),
      ite_eq_left (by simp [X] : (1 : ℝ) < X 1), zero_add, rttrTerminalWeight_eq,
      ite_eq_right (by rw [hsup]; simp [X] : ¬ X 1 < Finset.univ.sup' Finset.univ_nonempty X),
      hsup, rttrJ_def, Fintype.card_fin]
    have hct : censorTimeFinset X D = {2} := by
      ext u; rw [mem_censorTimeFinset_iff]
      refine ⟨fun ⟨i, hiD, hiu⟩ ↦ by rw [← hiu]; fin_cases i <;> simp_all [X, D],
        fun hu ↦ ⟨1, rfl, by rw [Finset.mem_singleton.mp hu]; simp [X]⟩⟩
    rw [hct, show ({2} : Finset ℝ).filter (· < (2 : ℝ)) = ∅ from by
      rw [Finset.filter_eq_empty_iff]; intro u hu
      rw [Finset.mem_singleton.mp hu]; exact lt_irrefl 2, Finset.prod_empty, mul_one]; norm_num
  refine ⟨X, D, fun i ↦ by fin_cases i <;> simp [X],
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [X],
    by rw [hev1, hev2]; norm_num, hsurv1, ?_⟩
  rw [hev2, hJ1, hsurv1]; norm_num

end StepFunctionAndRepairedRttrGen

/-! ### Mass balance `\eqref{eq:jumpsum}` and Proposition 5 -/

section MassBalanceAndProp5

variable {ι : Type*} [Fintype ι]

/-- Mass balance identity for RTTR jump sizes proved directly from conservation of terminal RTTR
weights `sum_rttrTerminalWeight_eq_one` (without requiring `0 < X i`). -/
theorem sum_rttr_jumps_eq_one [Nonempty ι] (X : ι → ℝ) (D : ι → Bool) :
    (∑ u ∈ (Finset.univ.image X).filter (· < Finset.univ.sup' Finset.univ_nonempty X),
        rttrJ X D u * (eventCountAt X D u : ℝ)) +
      rttrJ X D (Finset.univ.sup' Finset.univ_nonempty X) *
        (atRiskCount X (Finset.univ.sup' Finset.univ_nonempty X) : ℝ) = 1 := by
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty X
  have hrep := rttrSurvival_eq_one_sub_sum_jumps X D M
  have hfilt : (Finset.univ.image X).filter (· ≤ M) = Finset.univ.image X := by
    rw [Finset.filter_eq_self]; intro u hu
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu; exact Finset.le_sup' X (Finset.mem_univ i)
  rw [rttrSurvival_eq_zero_of_sup'_le X D le_rfl, hfilt, image_eq_insert_sup'_filter_lt X,
    Finset.sum_insert (by simp : M ∉ (Finset.univ.image X).filter (· < M))] at hrep
  have hlt_sum : (∑ u ∈ (Finset.univ.image X).filter (· < M),
        if u < M then rttrJ X D u * (eventCountAt X D u : ℝ)
        else rttrJ X D M * (atRiskCount X M : ℝ)) =
      ∑ u ∈ (Finset.univ.image X).filter (· < M), rttrJ X D u * (eventCountAt X D u : ℝ) :=
    Finset.sum_congr rfl fun u hu ↦ ite_eq_left (Finset.mem_filter.mp hu).2
  dsimp only [M] at hrep hlt_sum ⊢; rw [ite_eq_right (lt_irrefl M), hlt_sum] at hrep; linarith

/-- Mass-interpretation identities connecting IPCW event and final censoring sums with RTTR
failure and censoring weights. -/
theorem rttr_mass_interpretation [Nonempty ι] (X : ι → ℝ) (D : ι → Bool) :
    (∑ u ∈ Finset.univ.image X, rttrJ X D u * (eventCountAt X D u : ℝ) =
      (Fintype.card ι : ℝ)⁻¹ *
        ∑ i : ι, if D i = true then (leftLim (censorKaplanMeier X D) (X i))⁻¹ else 0) ∧
    (∑ i : ι, (if D i = true then rttrTerminalWeight X D i else 0) =
      (Fintype.card ι : ℝ)⁻¹ *
        ∑ i : ι, if D i = true then (leftLim (censorKaplanMeier X D) (X i))⁻¹ else 0) ∧
    (rttrJ X D (Finset.univ.sup' Finset.univ_nonempty X) *
        (censorCountAt X D (Finset.univ.sup' Finset.univ_nonempty X) : ℝ) =
      (censorCountAt X D (Finset.univ.sup' Finset.univ_nonempty X) : ℝ) /
        ((Fintype.card ι : ℝ) *
          leftLim (censorKaplanMeier X D) (Finset.univ.sup' Finset.univ_nonempty X))) ∧
    (∑ i : ι, (if D i = false then rttrTerminalWeight X D i else 0) =
      (censorCountAt X D (Finset.univ.sup' Finset.univ_nonempty X) : ℝ) /
        ((Fintype.card ι : ℝ) *
          leftLim (censorKaplanMeier X D) (Finset.univ.sup' Finset.univ_nonempty X))) := by
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty X
  have hfib := sum_ite_event_filter_eq X D (fun _ ↦ True)
    (fun u ↦ (leftLim (censorKaplanMeier X D) u)⁻¹)
  simp only [and_true, Finset.filter_true] at hfib
  have h1 : ∑ u ∈ Finset.univ.image X, rttrJ X D u * (eventCountAt X D u : ℝ) =
      (Fintype.card ι : ℝ)⁻¹ *
        ∑ i : ι, if D i = true then (leftLim (censorKaplanMeier X D) (X i))⁻¹ else 0 := by
    rw [hfib, Finset.mul_sum]; refine Finset.sum_congr rfl fun u hu ↦ ?_
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    rw [rttrJ_eq_inv_card_mul_leftLim_censorKaplanMeier X D (Finset.le_sup' X (Finset.mem_univ i)),
      mul_inv]; ring
  have h2 : (∑ i : ι, if D i = true then rttrTerminalWeight X D i else 0) =
      (Fintype.card ι : ℝ)⁻¹ *
        ∑ i : ι, if D i = true then (leftLim (censorKaplanMeier X D) (X i))⁻¹ else 0 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hDi : D i = true
    · simp only [hDi, ↓reduceIte, rttrTerminalWeight_eq]
      have hval : (if X i < M then rttrJ X D (X i) else rttrJ X D M) = rttrJ X D (X i) := by
        split_ifs with hlt
        · rfl
        · rw [le_antisymm (Finset.le_sup' X (Finset.mem_univ i)) (not_lt.mp hlt)]
      dsimp only [M] at hval; rw [hval, rttrJ_eq_inv_card_mul_leftLim_censorKaplanMeier X D
        (Finset.le_sup' X (Finset.mem_univ i)), mul_inv]
    · simp [hDi]
  have h3 : rttrJ X D M * (censorCountAt X D M : ℝ) =
      (censorCountAt X D M : ℝ) / ((Fintype.card ι : ℝ) * leftLim (censorKaplanMeier X D) M) := by
    rw [rttrJ_eq_inv_card_mul_leftLim_censorKaplanMeier X D le_rfl, inv_mul_eq_div]
  have h4 : (∑ i : ι, if D i = false then rttrTerminalWeight X D i else 0) =
      (censorCountAt X D M : ℝ) / ((Fintype.card ι : ℝ) * leftLim (censorKaplanMeier X D) M) := by
    rw [← h3]
    have hcongr : (∑ i : ι, if D i = false then rttrTerminalWeight X D i else 0) =
        ∑ i : ι, if X i = M ∧ D i = false then rttrJ X D M else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hDi : D i = false
      · rw [ite_eq_left hDi, rttrTerminalWeight_eq]
        by_cases hlt : X i < M
        · have hne : X i ≠ M := hlt.ne
          have hDi_ne : D i ≠ true := by simp [hDi]
          dsimp only [M] at hlt
          rw [ite_eq_left hlt, ite_eq_right hDi_ne, ite_eq_right (fun h ↦ hne h.1)]
        · have hxiM : X i = M := le_antisymm (Finset.le_sup' X (Finset.mem_univ i)) (not_lt.mp hlt)
          dsimp only [M] at hlt; rw [ite_eq_right hlt, ite_eq_left ⟨hxiM, hDi⟩]
      · simp [hDi]
    rw [hcongr, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm,
      censorCountAt_def, eventCountAt_def]
    refine congrArg (fun k : ℕ ↦ rttrJ X D M * (k : ℝ)) (congrArg Finset.card ?_)
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true']
  exact ⟨h1, h2, h3, h4⟩

/-- Alternative verification of the RTTR jump mass balance using
`sum_ipcw_weights_add_last_censor_eq_one` when `∀ i, 0 < X i`. -/
theorem sum_rttr_jumps_eq_one_via_keysum [Nonempty ι] {X : ι → ℝ} (hX : ∀ i, 0 < X i)
    (D : ι → Bool) :
    (∑ u ∈ (Finset.univ.image X).filter (· < Finset.univ.sup' Finset.univ_nonempty X),
        rttrJ X D u * (eventCountAt X D u : ℝ)) +
      rttrJ X D (Finset.univ.sup' Finset.univ_nonempty X) *
        (atRiskCount X (Finset.univ.sup' Finset.univ_nonempty X) : ℝ) = 1 := by
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty X
  have hY : (atRiskCount X M : ℝ) = (eventCountAt X D M : ℝ) + (censorCountAt X D M : ℝ) := by
    exact_mod_cast atRiskCount_sup'_eq_add_eventCountAt_censorCountAt X D
  have hsum_all : (∑ u ∈ (Finset.univ.image X).filter (· < M),
        rttrJ X D u * (eventCountAt X D u : ℝ)) + rttrJ X D M * (eventCountAt X D M : ℝ) =
      ∑ u ∈ Finset.univ.image X, rttrJ X D u * (eventCountAt X D u : ℝ) := by
    rw [add_comm, ← Finset.sum_insert (f := fun u ↦ rttrJ X D u * (eventCountAt X D u : ℝ))
      (by simp : M ∉ (Finset.univ.image X).filter (· < M)), ← image_eq_insert_sup'_filter_lt X]
  obtain ⟨h1, _, h3, _⟩ := rttr_mass_interpretation X D
  calc
    (∑ u ∈ (Finset.univ.image X).filter (· < M), rttrJ X D u * (eventCountAt X D u : ℝ)) +
        rttrJ X D M * (atRiskCount X M : ℝ)
        = ((∑ u ∈ (Finset.univ.image X).filter (· < M), rttrJ X D u * (eventCountAt X D u : ℝ)) +
            rttrJ X D M * (eventCountAt X D M : ℝ)) +
          rttrJ X D M * (censorCountAt X D M : ℝ) := by rw [hY]; ring
    _ = (∑ u ∈ Finset.univ.image X, rttrJ X D u * (eventCountAt X D u : ℝ)) +
          rttrJ X D M * (censorCountAt X D M : ℝ) := by rw [hsum_all]
    _ = 1 := by
        dsimp only [M] at h1 h3 ⊢; rw [h1, h3]
        exact sum_ipcw_weights_add_last_censor_eq_one X D hX

/-- Representation of `rttrSurvival X D t` as `if t < sup' X then 1 - ipcwCdf X D t else 0`. -/
theorem rttrSurvival_eq_ite_one_sub_ipcwCdf [Nonempty ι] (X : ι → ℝ) (D : ι → Bool) (t : ℝ) :
    rttrSurvival X D t =
      if t < Finset.univ.sup' Finset.univ_nonempty X then 1 - ipcwCdf X D t else 0 := by
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty X
  by_cases ht : t < M
  · rw [ite_eq_left ht, rttrSurvival_eq_one_sub_sum_jumps]
    have hcongr : (∑ u ∈ (Finset.univ.image X).filter (· ≤ t),
          if u < M then rttrJ X D u * (eventCountAt X D u : ℝ)
          else rttrJ X D M * (atRiskCount X M : ℝ)) =
        ∑ u ∈ (Finset.univ.image X).filter (· ≤ t), rttrJ X D u * (eventCountAt X D u : ℝ) :=
      Finset.sum_congr rfl fun u hu ↦ ite_eq_left ((Finset.mem_filter.mp hu).2.trans_lt ht)
    have hfib := sum_ite_event_filter_eq X D (· ≤ t)
      (fun u ↦ (leftLim (censorKaplanMeier X D) u)⁻¹)
    have hipcw : (∑ u ∈ (Finset.univ.image X).filter (· ≤ t),
          rttrJ X D u * (eventCountAt X D u : ℝ)) = ipcwCdf X D t := by
      rw [ipcwCdf_def, hfib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [rttrJ_eq_inv_card_mul_leftLim_censorKaplanMeier X D
        ((Finset.mem_filter.mp hu).2.trans ht.le), mul_inv]; ring
    dsimp only [M] at hcongr ⊢; rw [hcongr, hipcw]
  · rw [ite_eq_right ht]; exact rttrSurvival_eq_zero_of_sup'_le X D (not_lt.mp ht)

/-- Equivalence of RTTR, self-consistent, and IPCW survival estimators allowing arbitrary ties,
for strictly positive observations:
1. `rttrSurvival X D t = selfConsistentSurvival X D t` for all `t : ℝ`;
2. for `t < sup' X`, `rttrCdf X D t = ipcwCdf X D t` and
   `rttrSurvival X D t = 1 - total_ipcw + ipcwSurvival X D t`;
3. when all observations at `sup' X` are failures
   (`eventCountAt X D (sup' X) = atRiskCount X (sup' X)`), `rttrCdf X D t = ipcwCdf X D t` and
   `rttrSurvival X D t = ipcwSurvival X D t` for all `t ≥ 0`. -/
theorem prop_rttr_ipw_ties [Nonempty ι] {X : ι → ℝ} (hX : ∀ i, 0 < X i) (D : ι → Bool) :
    (∀ t : ℝ, rttrSurvival X D t = selfConsistentSurvival X D t) ∧
    (∀ t : ℝ, t < Finset.univ.sup' Finset.univ_nonempty X →
      rttrCdf X D t = ipcwCdf X D t ∧
      rttrSurvival X D t =
        1 - (Fintype.card ι : ℝ)⁻¹ *
            ∑ i : ι, (if D i = true then (leftLim (censorKaplanMeier X D) (X i))⁻¹ else 0) +
          ipcwSurvival X D t) ∧
    (eventCountAt X D (Finset.univ.sup' Finset.univ_nonempty X) =
        atRiskCount X (Finset.univ.sup' Finset.univ_nonempty X) →
      ∀ t : ℝ, 0 ≤ t →
        rttrCdf X D t = ipcwCdf X D t ∧ rttrSurvival X D t = ipcwSurvival X D t) := by
  have hSC : ∀ t : ℝ, rttrSurvival X D t = selfConsistentSurvival X D t := fun t ↦ by
    rw [rttrSurvival_eq_ite_one_sub_ipcwCdf, selfConsistentSurvival_eq_ite_kaplanMeier hX D t]
    split_ifs <;> [exact (kaplanMeier_eq_one_sub_ipcwCdf X D hX t).symm; rfl]
  refine ⟨hSC, fun t htM ↦ ?_, fun heq t ht0 ↦ ?_⟩
  · have hsurv : rttrSurvival X D t = 1 - ipcwCdf X D t := by
      rw [rttrSurvival_eq_ite_one_sub_ipcwCdf, ite_eq_left htM]
    have hcdf : rttrCdf X D t = ipcwCdf X D t := by rw [rttrCdf_def, hsurv]; ring
    exact ⟨hcdf, (hsurv.trans (kaplanMeier_eq_one_sub_ipcwCdf X D hX t).symm).trans
      (kaplanMeier_eq_one_sub_total_ipcw_add_ipcwSurvival X D hX t)⟩
  · have hsurv := (hSC t).trans
      (ipcwSurvival_eq_selfConsistentSurvival_of_eventCountAt_sup'_eq hX D heq t ht0).symm
    have hipcw := (ipcwSurvival_eq_one_sub_ipcwCdf_iff X D hX).mpr heq t ht0
    exact ⟨by rw [rttrCdf_def, hsurv, hipcw]; ring, hsurv⟩

end MassBalanceAndProp5

end Papers.arxiv_2301_09020
