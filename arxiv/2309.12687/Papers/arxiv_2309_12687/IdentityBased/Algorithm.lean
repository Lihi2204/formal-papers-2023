module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meera Pai, Nikhil Karamchandani,
   Jayakrishnan Nair, "Fixed confidence community mode estimation", arXiv:2309.12687v1,
   https://arxiv.org/abs/2309.12687. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12687.IdentityBased.Relaxation
public import Papers.arxiv_2309_12687.Identityless.Basic

import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Identity-Based Community Mode Estimation (`IB-CME`) and Repaired Soundness

This module defines both the literal identity-based algorithm from Section 4 (`alg:identitybased`)
using `paperIdY` (rooted at `paperGammaZero`) and the unshifted stopping threshold
`β(t, δ / 2) = log (2 * (K - 1) / δ)` (`ibcmeStop`, `ibcmeEst`, `ibcmeAlg`) and the repaired
variant (`ibcmeRepairedStop`, `ibcmeRepairedEst`, `ibcmeRepairedAlg`) that adds the
all-communities-observed guard `∀ j, 1 ≤ distinctCountAt j t y` and threshold shift
`β(t, δ / 2) + K` matching the boundary-corrected bound `idWStat_ge_idYab_sub`.

## Main declarations

- `ibcmeTrigger`, `ibcmeStepEst`, `ibcmeStop`, `ibcmeEst`, `ibcmeAlg`: literal `IB-CME`
  algorithm (`alg:identitybased`).
- `ibcmeRepairedTrigger`, `ibcmeRepairedStop`, `ibcmeRepairedEst`, `ibcmeRepairedAlg`: repaired
  `IB-CME` algorithm with all-communities-observed guard and `+ K` threshold shift.
- `ibcmeStop_le_ibcmeRepairedStop`: sample-path stopping-time dominance of the unshifted rule.
- `identityBasedMeasure_map_fst`: law of the projected community sequence `(x_t)` under
  `identityBasedMeasure d.sizes` equals `identitylessMeasure d`.
- `thm_correctness_identitybased_repaired`: unconditional `δ`-PC soundness of `ibcmeRepairedAlg`
  for all `2 ≤ K`, `1 ≤ α`, `∀ i ≥ 1, 0 < θ i`, and `0 < δ`.

## Source correspondence

From `revised_identity.tex` and
`revised_appendix_identitybased.tex` (`arXiv:2309.12687v1`):

- `\label{eq:Yabt_stopping_rule}`, `\label{alg:identitybased}`: `ibcmeStop`, `ibcmeEst`,
  `ibcmeAlg` (literal) and `ibcmeRepairedStop`, `ibcmeRepairedEst`, `ibcmeRepairedAlg` (repaired).
- `\label{thm:correctness_identitybased}`: `thm_correctness_identitybased_repaired`.
-/

@[expose] public section

namespace Papers.arxiv_2309_12687

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

section Definitions

/-- Literal stopping predicate for `IB-CME` (`\label{alg:identitybased}`): triggers at epoch `t`
when either the NI-ME condition `nimeBeta K (δ / 2) < nimeZ hK t (fun s ↦ (y s).1)` holds or
`∑ j, S_j(t) + obsCard S(t) < t`, `0 < truncAvgNum α θ S(t) t` (guarding `Real.log 0 = 0` when
`S_α(t) = ∅` or `priorD = 0`, where mathematically `log 0 = -∞`), and
`nimeBeta K (δ / 2) < paperIdY hK α θ t y`. -/
noncomputable def ibcmeTrigger {K : ℕ} [NeZero K] (hK : 2 ≤ K) (α : ℕ) (θ : PMF ℕ) (δ : ℝ)
    (t : ℕ) (y : ℕ → Fin K × Bool) : Bool := by
  classical
  exact decide (nimeBeta K (δ / 2) < nimeZ hK t (fun s ↦ (y s).1)) ||
    decide ((∑ j : Fin K, distinctCountAt j t y) +
        obsCard (fun j ↦ distinctCountAt j t y) < t ∧
      0 < truncAvgNum α θ (fun j ↦ distinctCountAt j t y) t ∧
      nimeBeta K (δ / 2) < paperIdY hK α θ t y)

theorem ibcmeTrigger_eq_true_iff {K : ℕ} [NeZero K] (hK : 2 ≤ K) (α : ℕ) (θ : PMF ℕ) (δ : ℝ)
    (t : ℕ) (y : ℕ → Fin K × Bool) :
    ibcmeTrigger hK α θ δ t y = true ↔
      nimeBeta K (δ / 2) < nimeZ hK t (fun s ↦ (y s).1) ∨
        ((∑ j : Fin K, distinctCountAt j t y) +
            obsCard (fun j ↦ distinctCountAt j t y) < t ∧
          0 < truncAvgNum α θ (fun j ↦ distinctCountAt j t y) t ∧
          nimeBeta K (δ / 2) < paperIdY hK α θ t y) := by
  classical
  simp [ibcmeTrigger]

/-- Repaired stopping predicate for `IB-CME`: requires all communities to be observed in the
`Y`-branch (`∀ j, 1 ≤ distinctCountAt j t y`), collision margin `∑ j, S_j(t) + K < t`, and the
shifted threshold `nimeBeta K (δ / 2) + K < idY hK α θ t y`. -/
noncomputable def ibcmeRepairedTrigger {K : ℕ} [NeZero K] (hK : 2 ≤ K) (α : ℕ) (θ : PMF ℕ)
    (δ : ℝ) (t : ℕ) (y : ℕ → Fin K × Bool) : Bool := by
  classical
  exact decide (nimeBeta K (δ / 2) < nimeZ hK t (fun s ↦ (y s).1)) ||
    decide ((∀ j : Fin K, 1 ≤ distinctCountAt j t y) ∧
      (∑ j : Fin K, distinctCountAt j t y) + K < t ∧
      nimeBeta K (δ / 2) + (K : ℝ) < idY hK α θ t y)

theorem ibcmeRepairedTrigger_eq_true_iff {K : ℕ} [NeZero K] (hK : 2 ≤ K) (α : ℕ) (θ : PMF ℕ)
    (δ : ℝ) (t : ℕ) (y : ℕ → Fin K × Bool) :
    ibcmeRepairedTrigger hK α θ δ t y = true ↔
      nimeBeta K (δ / 2) < nimeZ hK t (fun s ↦ (y s).1) ∨
        ((∀ j : Fin K, 1 ≤ distinctCountAt j t y) ∧
          (∑ j : Fin K, distinctCountAt j t y) + K < t ∧
          nimeBeta K (δ / 2) + (K : ℝ) < idY hK α θ t y) := by
  classical
  simp [ibcmeRepairedTrigger]

theorem ibcmeTrigger_of_repairedTrigger {K : ℕ} [NeZero K] (hK : 2 ≤ K) {α : ℕ} (hα : 1 ≤ α)
    {θ : PMF ℕ} {t : ℕ} {y : ℕ → Fin K × Bool}
    (hθ : ∀ j : Fin K, 0 < θ (distinctCountAt j t y)) (δ : ℝ)
    (h : ibcmeRepairedTrigger hK α θ δ t y = true) :
    ibcmeTrigger hK α θ δ t y = true := by
  rw [ibcmeRepairedTrigger_eq_true_iff] at h
  rw [ibcmeTrigger_eq_true_iff]
  rcases h with hz | ⟨hS, ht, hy⟩
  · exact Or.inl hz
  · refine Or.inr ⟨?_, ?_, ?_⟩
    · rwa [obsCard_eq_of_pos fun j ↦ hS j]
    · exact truncAvgNum_pos hα hS hθ ⟨0, hS 0⟩ t
    · rw [paperIdY_eq_idY hK α θ hS]
      have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
      linarith

/-- Estimator chosen at epoch `t` when stopping (`empMode` if NI-ME fires, else `distinctMode`). -/
noncomputable def ibcmeStepEst {K : ℕ} [NeZero K] (hK : 2 ≤ K) (δ : ℝ) (t : ℕ)
    (y : ℕ → Fin K × Bool) : Fin K := by
  classical
  exact if nimeBeta K (δ / 2) < nimeZ hK t (fun s ↦ (y s).1) then
    empMode t (fun s ↦ (y s).1)
  else distinctMode t y

theorem ibcmeStepEst_def {K : ℕ} [NeZero K] (hK : 2 ≤ K) (δ : ℝ) (t : ℕ)
    (y : ℕ → Fin K × Bool) :
    ibcmeStepEst hK δ t y = by
      classical
      exact if nimeBeta K (δ / 2) < nimeZ hK t (fun s ↦ (y s).1) then
        empMode t (fun s ↦ (y s).1)
      else distinctMode t y := rfl

private def idPrefixProj {K : ℕ} (t : ℕ) (y : ℕ → Fin K × Bool) : Fin t → Fin K × Bool :=
  fun s ↦ y s.1

private def extendIdPrefix {K : ℕ} [NeZero K] (t : ℕ) (w : Fin t → Fin K × Bool) :
    ℕ → Fin K × Bool :=
  fun s ↦ if hs : s < t then w ⟨s, hs⟩ else (0, false)

private lemma idPrefixProj_extendIdPrefix {K : ℕ} [NeZero K] (t : ℕ) (w : Fin t → Fin K × Bool) :
    idPrefixProj t (extendIdPrefix t w) = w := by
  ext s <;> simp [idPrefixProj, extendIdPrefix, s.2]

private lemma distinctCountAt_fun_eq_of_prefix_eq {K : ℕ} {t : ℕ} {y y' : ℕ → Fin K × Bool}
    (h : ∀ s < t, y s = y' s) :
    (fun j ↦ distinctCountAt j t y) = (fun j ↦ distinctCountAt j t y') := by
  ext j
  simp only [distinctCountAt_def]
  congr 1
  ext s
  simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
  exact fun hs ↦ by rw [h s hs]

private lemma distinctMode_eq_of_prefix_eq {K : ℕ} [NeZero K] {t : ℕ} {y y' : ℕ → Fin K × Bool}
    (h : ∀ s < t, y s = y' s) : distinctMode t y = distinctMode t y' := by
  change finMaxOn (fun j ↦ distinctCountAt j t y) Finset.univ Finset.univ_nonempty =
    finMaxOn (fun j ↦ distinctCountAt j t y') Finset.univ Finset.univ_nonempty
  rw [distinctCountAt_fun_eq_of_prefix_eq h]

private lemma distinctRunnerUp_eq_of_prefix_eq {K : ℕ} [NeZero K] (hK : 2 ≤ K) {t : ℕ}
    {y y' : ℕ → Fin K × Bool} (h : ∀ s < t, y s = y' s) :
    distinctRunnerUp hK t y = distinctRunnerUp hK t y' := by
  have hc := distinctCountAt_fun_eq_of_prefix_eq h
  have hm := distinctMode_eq_of_prefix_eq h
  change finMaxOn (fun j ↦ distinctCountAt j t y) (Finset.univ.erase (distinctMode t y)) _ =
    finMaxOn (fun j ↦ distinctCountAt j t y') (Finset.univ.erase (distinctMode t y')) _
  simp_rw [hc, hm]

private lemma nimeZ_fst_eq_of_prefix_eq {K : ℕ} [NeZero K] (hK : 2 ≤ K) {t : ℕ}
    {y y' : ℕ → Fin K × Bool} (h : ∀ s < t, y s = y' s) :
    nimeZ hK t (fun s ↦ (y s).1) = nimeZ hK t (fun s ↦ (y' s).1) := by
  have hc : (fun i ↦ countAt i t (fun s ↦ (y s).1)) =
      (fun i ↦ countAt i t (fun s ↦ (y' s).1)) := by
    ext i; simp only [countAt_def]; congr 1; ext s
    simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
    exact fun hs ↦ by rw [h s hs]
  have hf : ∀ i, empFreq i t (fun s ↦ (y s).1) = empFreq i t (fun s ↦ (y' s).1) := fun i ↦ by
    simp only [empFreq_def, congrFun hc i]
  have hm : empMode t (fun s ↦ (y s).1) = empMode t (fun s ↦ (y' s).1) := by
    change finMaxOn (fun i ↦ countAt i t (fun s ↦ (y s).1)) Finset.univ Finset.univ_nonempty =
      finMaxOn (fun i ↦ countAt i t (fun s ↦ (y' s).1)) Finset.univ Finset.univ_nonempty
    rw [hc]
  have hr : empRunnerUp hK t (fun s ↦ (y s).1) = empRunnerUp hK t (fun s ↦ (y' s).1) := by
    change finMaxOn (fun i ↦ countAt i t (fun s ↦ (y s).1))
        (Finset.univ.erase (empMode t (fun s ↦ (y s).1))) _ =
      finMaxOn (fun i ↦ countAt i t (fun s ↦ (y' s).1))
        (Finset.univ.erase (empMode t (fun s ↦ (y' s).1))) _
    simp_rw [hc, hm]
  simp only [nimeZ_def, nimeZFormula_def, hm, hr, congrFun hc, hf]

private lemma empMode_fst_eq_of_prefix_eq {K : ℕ} [NeZero K] {t : ℕ}
    {y y' : ℕ → Fin K × Bool} (h : ∀ s < t, y s = y' s) :
    empMode t (fun s ↦ (y s).1) = empMode t (fun s ↦ (y' s).1) := by
  have hc : (fun i ↦ countAt i t (fun s ↦ (y s).1)) =
      (fun i ↦ countAt i t (fun s ↦ (y' s).1)) := by
    ext i; simp only [countAt_def]; congr 1; ext s
    simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
    exact fun hs ↦ by rw [h s hs]
  change finMaxOn (fun i ↦ countAt i t (fun s ↦ (y s).1)) Finset.univ Finset.univ_nonempty =
    finMaxOn (fun i ↦ countAt i t (fun s ↦ (y' s).1)) Finset.univ Finset.univ_nonempty
  rw [hc]

private lemma idY_eq_of_prefix_eq {K : ℕ} [NeZero K] (hK : 2 ≤ K) (α : ℕ) (θ : PMF ℕ) {t : ℕ}
    {y y' : ℕ → Fin K × Bool} (h : ∀ s < t, y s = y' s) :
    idY hK α θ t y = idY hK α θ t y' := by
  have hc := distinctCountAt_fun_eq_of_prefix_eq h
  have hm := distinctMode_eq_of_prefix_eq h
  have hr := distinctRunnerUp_eq_of_prefix_eq hK h
  simp only [idY_def, hc, hm, hr]

private lemma paperIdY_eq_of_prefix_eq {K : ℕ} [NeZero K] (hK : 2 ≤ K) (α : ℕ) (θ : PMF ℕ)
    {t : ℕ} {y y' : ℕ → Fin K × Bool} (h : ∀ s < t, y s = y' s) :
    paperIdY hK α θ t y = paperIdY hK α θ t y' := by
  have hc := distinctCountAt_fun_eq_of_prefix_eq h
  have hm := distinctMode_eq_of_prefix_eq h
  have hr := distinctRunnerUp_eq_of_prefix_eq hK h
  simp only [paperIdY_def, hc, hm, hr]

private lemma ibcmeTrigger_eq_of_prefix_eq {K : ℕ} [NeZero K] (hK : 2 ≤ K) (α : ℕ) (θ : PMF ℕ)
    (δ : ℝ) {t : ℕ} {y y' : ℕ → Fin K × Bool} (h : ∀ s < t, y s = y' s) :
    ibcmeTrigger hK α θ δ t y = ibcmeTrigger hK α θ δ t y' := by
  have hz := nimeZ_fst_eq_of_prefix_eq hK h
  have hc := distinctCountAt_fun_eq_of_prefix_eq h
  have hy := paperIdY_eq_of_prefix_eq hK α θ h
  have hS : ∀ j, distinctCountAt j t y = distinctCountAt j t y' := congrFun hc
  classical
  simp only [ibcmeTrigger, hz, hy, hS]

private lemma ibcmeRepairedTrigger_eq_of_prefix_eq {K : ℕ} [NeZero K] (hK : 2 ≤ K) (α : ℕ)
    (θ : PMF ℕ) (δ : ℝ) {t : ℕ} {y y' : ℕ → Fin K × Bool} (h : ∀ s < t, y s = y' s) :
    ibcmeRepairedTrigger hK α θ δ t y = ibcmeRepairedTrigger hK α θ δ t y' := by
  have hz := nimeZ_fst_eq_of_prefix_eq hK h
  have hc := distinctCountAt_fun_eq_of_prefix_eq h
  have hy := idY_eq_of_prefix_eq hK α θ h
  have hS : ∀ j, distinctCountAt j t y = distinctCountAt j t y' := congrFun hc
  classical
  simp only [ibcmeRepairedTrigger, hz, hy, hS]

private lemma ibcmeStepEst_eq_of_prefix_eq {K : ℕ} [NeZero K] (hK : 2 ≤ K) (δ : ℝ) {t : ℕ}
    {y y' : ℕ → Fin K × Bool} (h : ∀ s < t, y s = y' s) :
    ibcmeStepEst hK δ t y = ibcmeStepEst hK δ t y' := by
  have hz := nimeZ_fst_eq_of_prefix_eq hK h
  have he := empMode_fst_eq_of_prefix_eq h
  have hd := distinctMode_eq_of_prefix_eq h
  classical
  simp only [ibcmeStepEst, hz, he, hd]

private lemma measurable_idPrefixProj {K : ℕ} (t : ℕ) :
    Measurable[idFiltration K t] (idPrefixProj t) := by
  rw [@measurable_pi_iff _ _ _ (idFiltration K t), idFiltration_def]
  exact fun s ↦ ProbabilityTheory.measurable_prefixFiltration_of_lt _ _ s.2

private lemma measurable_of_idPrefix_eq {K : ℕ} [NeZero K] {β : Type*} [MeasurableSpace β]
    {t : ℕ} {g : (ℕ → Fin K × Bool) → β}
    (hg : ∀ y y', (∀ s < t, y s = y' s) → g y = g y') :
    Measurable[idFiltration K t] g := by
  rw [show g = (fun w : Fin t → Fin K × Bool ↦ g (extendIdPrefix t w)) ∘ idPrefixProj t from
    funext fun y ↦ hg y (extendIdPrefix t (idPrefixProj t y)) fun s hs ↦ by
      simp [extendIdPrefix, hs, idPrefixProj]]
  exact (measurable_of_countable _).comp (measurable_idPrefixProj t)

/-- Literal `IB-CME` stopping time (`\label{alg:identitybased}`). -/
noncomputable def ibcmeStop {K : ℕ} [NeZero K] (hK : 2 ≤ K) (α : ℕ) (θ : PMF ℕ) (δ : ℝ) :
    (ℕ → Fin K × Bool) → WithTop ℕ :=
  MeasureTheory.hittingAfter (ibcmeTrigger hK α θ δ) {true} 1

theorem ibcmeStop_def {K : ℕ} [NeZero K] (hK : 2 ≤ K) (α : ℕ) (θ : PMF ℕ) (δ : ℝ) :
    ibcmeStop hK α θ δ = MeasureTheory.hittingAfter (ibcmeTrigger hK α θ δ) {true} 1 := rfl

theorem one_le_ibcmeStop {K : ℕ} [NeZero K] (hK : 2 ≤ K) (α : ℕ) (θ : PMF ℕ) (δ : ℝ)
    (y : ℕ → Fin K × Bool) : (1 : WithTop ℕ) ≤ ibcmeStop hK α θ δ y :=
  MeasureTheory.le_hittingAfter y

theorem isStoppingTime_ibcmeStop {K : ℕ} [NeZero K] (hK : 2 ≤ K) (α : ℕ) (θ : PMF ℕ) (δ : ℝ) :
    IsStoppingTime (idFiltration K) (ibcmeStop hK α θ δ) :=
  MeasureTheory.Adapted.isStoppingTime_hittingAfter
    (fun _ ↦ measurable_of_idPrefix_eq fun _ _ h ↦ ibcmeTrigger_eq_of_prefix_eq hK α θ δ h)
    (MeasurableSet.singleton true)

/-- Literal `IB-CME` stopped mode estimator (`\label{alg:identitybased}`). -/
noncomputable def ibcmeEst {K : ℕ} [NeZero K] (hK : 2 ≤ K) (α : ℕ) (θ : PMF ℕ) (δ : ℝ)
    (y : ℕ → Fin K × Bool) : Fin K :=
  MeasureTheory.stoppedValue (ibcmeStepEst hK δ) (ibcmeStop hK α θ δ) y

theorem ibcmeEst_def {K : ℕ} [NeZero K] (hK : 2 ≤ K) (α : ℕ) (θ : PMF ℕ) (δ : ℝ)
    (y : ℕ → Fin K × Bool) :
    ibcmeEst hK α θ δ y =
      MeasureTheory.stoppedValue (ibcmeStepEst hK δ) (ibcmeStop hK α θ δ) y := rfl

private lemma ibcmeStop_untopA_eq {K : ℕ} [NeZero K] {hK : 2 ≤ K} {α : ℕ} {θ : PMF ℕ} {δ : ℝ}
    {t : ℕ} {y : ℕ → Fin K × Bool} (ht : ibcmeStop hK α θ δ y = t) :
    (ibcmeStop hK α θ δ y).untopA = t := by
  rw [WithTop.untopA_eq_untop (by simp [ht]), WithTop.untop_eq_iff]; exact ht

theorem ibcmeEst_eq_of_ibcmeStop_eq {K : ℕ} [NeZero K] (hK : 2 ≤ K) {α : ℕ} {θ : PMF ℕ}
    {δ : ℝ} {t : ℕ} {y : ℕ → Fin K × Bool} (ht : ibcmeStop hK α θ δ y = t) :
    ibcmeEst hK α θ δ y = ibcmeStepEst hK δ t y := by
  rw [ibcmeEst_def, MeasureTheory.stoppedValue, ibcmeStop_untopA_eq ht]

private lemma measurable_stoppedEst {K : ℕ} [NeZero K] (hK : 2 ≤ K) (δ : ℝ)
    {τ : (ℕ → Fin K × Bool) → WithTop ℕ} (hτ : IsStoppingTime (idFiltration K) τ) :
    Measurable[hτ.measurableSpace] (MeasureTheory.stoppedValue (ibcmeStepEst hK δ) τ) := by
  have hest : ∀ t : ℕ, Measurable[idFiltration K t] (ibcmeStepEst hK δ t) :=
    fun t ↦ measurable_of_idPrefix_eq fun _ _ h ↦ ibcmeStepEst_eq_of_prefix_eq hK δ h
  let g := MeasureTheory.stoppedValue (ibcmeStepEst hK δ) τ
  intro s _; rw [hτ.measurableSet]
  have hle : ∀ i : ℕ, MeasurableSet[idFiltration K i] (g ⁻¹' s ∩ {y | τ y ≤ i}) := fun i ↦ by
    rw [show g ⁻¹' s ∩ {y | τ y ≤ i} = ⋃ t ≤ i, ibcmeStepEst hK δ t ⁻¹' s ∩ {y | τ y = t} by
      ext y; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iUnion,
        exists_prop]
      refine ⟨fun ⟨hs, hle⟩ ↦ ?_, fun ⟨t, hti, hs, ht⟩ ↦ ?_⟩
      · lift τ y to ℕ using ne_top_of_le_ne_top (ENat.natCast_ne_top i) hle with t ht
        have hun : (τ y).untopA = t := by
          rw [WithTop.untopA_eq_untop (by simp [← ht]), WithTop.untop_eq_iff]; exact ht.symm
        exact ⟨t, by simpa using hle, by simpa [g, MeasureTheory.stoppedValue, hun] using hs,
          by simp⟩
      · have hun : (τ y).untopA = t := by
          rw [WithTop.untopA_eq_untop (by simp [ht]), WithTop.untop_eq_iff]; exact ht
        exact ⟨by simpa [g, MeasureTheory.stoppedValue, hun] using hs, ht ▸ Nat.cast_le.mpr hti⟩]
    exact MeasurableSet.iUnion fun t ↦ MeasurableSet.iUnion fun hti ↦
      (idFiltration K).mono hti _
        (((hest t) MeasurableSet.of_discrete).inter (hτ.measurableSet_eq t))
  refine ⟨?_, hle⟩
  let n0 : ℕ := (⊤ : WithTop ℕ).untopA
  rw [show g ⁻¹' s = (⋃ i : ℕ, g ⁻¹' s ∩ {y | τ y ≤ i}) ∪
      (ibcmeStepEst hK δ n0 ⁻¹' s ∩ {y | τ y = ⊤}) by
    ext y; simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_ofPred_eq, g, MeasureTheory.stoppedValue]
    refine ⟨fun hs ↦ ?_, ?_⟩
    · by_cases htop : τ y = ⊤
      · exact Or.inr ⟨by simpa [htop, n0] using hs, htop⟩
      · lift τ y to ℕ using htop with t ht; exact Or.inl ⟨t, hs, by simp⟩
    · rintro (⟨i, hs, _⟩ | ⟨hs, ht⟩)
      · exact hs
      · simpa [ht, n0] using hs]
  exact (MeasurableSet.iUnion fun i ↦ le_iSup (idFiltration K) i _ (hle i)).union
    ((le_iSup (idFiltration K) n0 _ ((hest n0) MeasurableSet.of_discrete)).inter
      hτ.measurableSet_eq_top')

theorem measurable_ibcmeEst {K : ℕ} [NeZero K] (hK : 2 ≤ K) (α : ℕ) (θ : PMF ℕ) (δ : ℝ) :
    Measurable[(isStoppingTime_ibcmeStop hK α θ δ).measurableSpace] (ibcmeEst hK α θ δ) :=
  measurable_stoppedEst hK δ (isStoppingTime_ibcmeStop hK α θ δ)

/-- Literal `IB-CME` algorithm (`alg:identitybased`) packaged as an `IdentityBasedAlg K`. -/
noncomputable def ibcmeAlg {K : ℕ} [NeZero K] (hK : 2 ≤ K) (α : ℕ) (θ : PMF ℕ) (δ : ℝ) :
    IdentityBasedAlg K where
  stop := ibcmeStop hK α θ δ
  isStoppingTime := isStoppingTime_ibcmeStop hK α θ δ
  est := ibcmeEst hK α θ δ
  est_measurable := measurable_ibcmeEst hK α θ δ

@[simp] theorem ibcmeAlg_stop {K : ℕ} [NeZero K] (hK : 2 ≤ K) (α : ℕ) (θ : PMF ℕ) (δ : ℝ) :
    (ibcmeAlg hK α θ δ).stop = ibcmeStop hK α θ δ := rfl

@[simp] theorem ibcmeAlg_est {K : ℕ} [NeZero K] (hK : 2 ≤ K) (α : ℕ) (θ : PMF ℕ) (δ : ℝ) :
    (ibcmeAlg hK α θ δ).est = ibcmeEst hK α θ δ := rfl

/-- Repaired `IB-CME` stopping time with all communities observed and `+ K` threshold shift. -/
noncomputable def ibcmeRepairedStop {K : ℕ} [NeZero K] (hK : 2 ≤ K) (α : ℕ) (θ : PMF ℕ)
    (δ : ℝ) : (ℕ → Fin K × Bool) → WithTop ℕ :=
  MeasureTheory.hittingAfter (ibcmeRepairedTrigger hK α θ δ) {true} 1

theorem ibcmeRepairedStop_def {K : ℕ} [NeZero K] (hK : 2 ≤ K) (α : ℕ) (θ : PMF ℕ) (δ : ℝ) :
    ibcmeRepairedStop hK α θ δ =
      MeasureTheory.hittingAfter (ibcmeRepairedTrigger hK α θ δ) {true} 1 := rfl

theorem one_le_ibcmeRepairedStop {K : ℕ} [NeZero K] (hK : 2 ≤ K) (α : ℕ) (θ : PMF ℕ) (δ : ℝ)
    (y : ℕ → Fin K × Bool) : (1 : WithTop ℕ) ≤ ibcmeRepairedStop hK α θ δ y :=
  MeasureTheory.le_hittingAfter y

theorem isStoppingTime_ibcmeRepairedStop {K : ℕ} [NeZero K] (hK : 2 ≤ K) (α : ℕ) (θ : PMF ℕ)
    (δ : ℝ) : IsStoppingTime (idFiltration K) (ibcmeRepairedStop hK α θ δ) :=
  MeasureTheory.Adapted.isStoppingTime_hittingAfter
    (fun _ ↦ measurable_of_idPrefix_eq fun _ _ h ↦ ibcmeRepairedTrigger_eq_of_prefix_eq hK α θ δ h)
    (MeasurableSet.singleton true)

/-- Repaired `IB-CME` stopped mode estimator. -/
noncomputable def ibcmeRepairedEst {K : ℕ} [NeZero K] (hK : 2 ≤ K) (α : ℕ) (θ : PMF ℕ) (δ : ℝ)
    (y : ℕ → Fin K × Bool) : Fin K :=
  MeasureTheory.stoppedValue (ibcmeStepEst hK δ) (ibcmeRepairedStop hK α θ δ) y

theorem ibcmeRepairedEst_def {K : ℕ} [NeZero K] (hK : 2 ≤ K) (α : ℕ) (θ : PMF ℕ) (δ : ℝ)
    (y : ℕ → Fin K × Bool) :
    ibcmeRepairedEst hK α θ δ y =
      MeasureTheory.stoppedValue (ibcmeStepEst hK δ) (ibcmeRepairedStop hK α θ δ) y := rfl

private lemma ibcmeRepairedStop_untopA_eq {K : ℕ} [NeZero K] {hK : 2 ≤ K} {α : ℕ} {θ : PMF ℕ}
    {δ : ℝ} {t : ℕ} {y : ℕ → Fin K × Bool} (ht : ibcmeRepairedStop hK α θ δ y = t) :
    (ibcmeRepairedStop hK α θ δ y).untopA = t := by
  rw [WithTop.untopA_eq_untop (by simp [ht]), WithTop.untop_eq_iff]; exact ht

theorem ibcmeRepairedEst_eq_of_stop_eq {K : ℕ} [NeZero K] (hK : 2 ≤ K) {α : ℕ} {θ : PMF ℕ}
    {δ : ℝ} {t : ℕ} {y : ℕ → Fin K × Bool} (ht : ibcmeRepairedStop hK α θ δ y = t) :
    ibcmeRepairedEst hK α θ δ y = ibcmeStepEst hK δ t y := by
  rw [ibcmeRepairedEst_def, MeasureTheory.stoppedValue, ibcmeRepairedStop_untopA_eq ht]

theorem measurable_ibcmeRepairedEst {K : ℕ} [NeZero K] (hK : 2 ≤ K) (α : ℕ) (θ : PMF ℕ)
    (δ : ℝ) :
    Measurable[(isStoppingTime_ibcmeRepairedStop hK α θ δ).measurableSpace]
      (ibcmeRepairedEst hK α θ δ) :=
  measurable_stoppedEst hK δ (isStoppingTime_ibcmeRepairedStop hK α θ δ)

/-- Repaired `IB-CME` algorithm packaged as an `IdentityBasedAlg K`. -/
noncomputable def ibcmeRepairedAlg {K : ℕ} [NeZero K] (hK : 2 ≤ K) (α : ℕ) (θ : PMF ℕ) (δ : ℝ) :
    IdentityBasedAlg K where
  stop := ibcmeRepairedStop hK α θ δ
  isStoppingTime := isStoppingTime_ibcmeRepairedStop hK α θ δ
  est := ibcmeRepairedEst hK α θ δ
  est_measurable := measurable_ibcmeRepairedEst hK α θ δ

@[simp] theorem ibcmeRepairedAlg_stop {K : ℕ} [NeZero K] (hK : 2 ≤ K) (α : ℕ) (θ : PMF ℕ)
    (δ : ℝ) : (ibcmeRepairedAlg hK α θ δ).stop = ibcmeRepairedStop hK α θ δ := rfl

@[simp] theorem ibcmeRepairedAlg_est {K : ℕ} [NeZero K] (hK : 2 ≤ K) (α : ℕ) (θ : PMF ℕ)
    (δ : ℝ) : (ibcmeRepairedAlg hK α θ δ).est = ibcmeRepairedEst hK α θ δ := rfl

/-- Sample-path dominance: for `1 ≤ α` and `θ` positive on `ℕ_+`, the literal unshifted stopping
time never exceeds the repaired one. -/
theorem ibcmeStop_le_ibcmeRepairedStop {K : ℕ} [NeZero K] (hK : 2 ≤ K) {α : ℕ} (hα : 1 ≤ α)
    {θ : PMF ℕ} (hθ : ∀ i : ℕ, 1 ≤ i → 0 < θ i) (δ : ℝ) (y : ℕ → Fin K × Bool) :
    ibcmeStop hK α θ δ y ≤ ibcmeRepairedStop hK α θ δ y := by
  rcases eq_or_ne (ibcmeRepairedStop hK α θ δ y) ⊤ with htop | hne
  · simp [htop]
  · lift ibcmeRepairedStop hK α θ δ y to ℕ using hne with t ht
    have hne' : ibcmeRepairedStop hK α θ δ y ≠ ⊤ := by simp [← ht]
    have h1 : 1 ≤ t := Nat.cast_le.mp (ht.symm ▸ one_le_ibcmeRepairedStop hK α θ δ y)
    have hmem : ibcmeRepairedTrigger hK α θ δ t y = true := by
      have hm := MeasureTheory.hittingAfter_mem_set_of_ne_top
        (u := ibcmeRepairedTrigger hK α θ δ) (s := {true}) (n := 1) hne'
      have hun : (ibcmeRepairedStop hK α θ δ y).untopA = t :=
        ibcmeRepairedStop_untopA_eq ht.symm
      rw [← ibcmeRepairedStop_def, hun, Set.mem_singleton_iff] at hm
      exact hm
    have htrig : ibcmeTrigger hK α θ δ t y = true := by
      rcases (ibcmeRepairedTrigger_eq_true_iff hK α θ δ t y).mp hmem with hz | ⟨hS, ht', hy⟩
      · exact (ibcmeTrigger_eq_true_iff hK α θ δ t y).mpr (Or.inl hz)
      · exact ibcmeTrigger_of_repairedTrigger hK hα (fun j ↦ hθ _ (hS j)) δ hmem
    rw [ibcmeStop_def]
    exact MeasureTheory.hittingAfter_le_of_mem h1
      (by simp [htrig] : ibcmeTrigger hK α θ δ t y ∈ ({true} : Set Bool))

end Definitions

section MarginalAndSoundness

private lemma card_filter_comm_eq {K : ℕ} (d : Fin K → ℕ) (j : Fin K) :
    (Finset.univ.filter (fun m : PopMember d ↦ m.comm = j)).card = d j := by
  refine (Finset.card_bij
    (fun (m : PopMember d) (hm : m ∈ Finset.univ.filter (fun m : PopMember d ↦ m.comm = j)) ↦
      Fin.cast (congrArg d (Finset.mem_filter.mp hm).2) m.idx)
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_).trans (by simp)
  · intro m₁ hm₁ m₂ hm₂ heq
    have h₁ : m₁.comm = j := (Finset.mem_filter.mp hm₁).2
    have h₂ : m₂.comm = j := (Finset.mem_filter.mp hm₂).2
    have hidx : m₁.idx.1 = m₂.idx.1 := congrArg Fin.val heq
    cases m₁ with | mk c₁ i₁ =>
      cases m₂ with | mk c₂ i₂ =>
        dsimp at h₁ h₂ hidx; subst h₁; subst h₂
        exact PopMember.ext rfl (heq_of_eq (Fin.ext hidx))
  · intro k _
    exact ⟨⟨j, k⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩

/-- Pushing `identityBasedMeasure d.sizes` forward along the community-label projection
`y ↦ fun s ↦ (y s).1` recovers the i.i.d. `identitylessMeasure d`. -/
theorem identityBasedMeasure_map_fst {K : ℕ} [NeZero K] (d : CommunityPartition K) :
    (identityBasedMeasure d.sizes).map (fun (y : ℕ → Fin K × Bool) (s : ℕ) ↦ (y s).1) =
      identitylessMeasure d := by
  have hmeas_obs : Measurable (obsFromMember d.sizes) := measurable_obsFromMember d.sizes
  have hmeas_fst : Measurable (fun (y : ℕ → Fin K × Bool) (s : ℕ) ↦ (y s).1) :=
    Measurable.of_eval fun s ↦ measurable_fst.comp (measurable_pi_apply s)
  have hcomp : (fun (y : ℕ → Fin K × Bool) (s : ℕ) ↦ (y s).1) ∘ obsFromMember d.sizes =
      fun ω s ↦ (ω s).comm := rfl
  have : Nonempty (PopMember d.sizes) := ⟨⟨0, ⟨0, d.pos 0⟩⟩⟩
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set (PopMember d.sizes))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hsingle : (uniformOn (Set.univ : Set (PopMember d.sizes))).map (fun m ↦ m.comm) =
      TauCeti.Probability.categoricalMeasure d.popSimplex := by
    refine Measure.ext_of_singleton fun j ↦ ?_
    have hmeas_comm : Measurable (fun m : PopMember d.sizes ↦ m.comm) := measurable_of_countable _
    have hpre : (fun m : PopMember d.sizes ↦ m.comm) ⁻¹' {j} =
        ((Finset.univ.filter (fun m : PopMember d.sizes ↦ m.comm = j) :
          Finset (PopMember d.sizes)) : Set (PopMember d.sizes)) := by
      ext m; simp
    rw [Measure.map_apply hmeas_comm (MeasurableSet.singleton j), hpre, ← Finset.coe_univ,
      uniformOn_apply_finset, Finset.univ_inter, card_filter_comm_eq, Finset.card_univ,
      card_popMember, TauCeti.Probability.categoricalMeasure_singleton,
      ← ENNReal.ofReal_coe_nnreal, CommunityPartition.popSimplex_weights,
      CommunityPartition.prob_def, CommunityPartition.totalSize_def, Nat.cast_sum]
    have hNpos : (0 : ℝ) < ((∑ i : Fin K, d.sizes i : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (by simpa [CommunityPartition.totalSize_def] using d.totalSize_pos)
    symm
    rw [ENNReal.ofReal_div_of_pos hNpos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
      Nat.cast_sum]
  rw [identityBasedMeasure_def, Measure.map_map hmeas_fst hmeas_obs, hcomp, idFullMeasure_def,
    Measure.infinitePi_map_pi _ (fun _ ↦ measurable_of_countable _),
    hsingle, identitylessMeasure_def]

private lemma measure_of_idPrefix_decomp {K : ℕ} [NeZero K] (μ : Measure (ℕ → Fin K × Bool))
    {t : ℕ} {A : Set (ℕ → Fin K × Bool)} (hA : MeasurableSet[idFiltration K t] A)
    [DecidablePred fun w : Fin t → Fin K × Bool ↦ extendIdPrefix t w ∈ A] :
    μ A = ∑ w ∈ Finset.univ.filter (fun w : Fin t → Fin K × Bool ↦ extendIdPrefix t w ∈ A),
      μ {y | idPrefixProj t y = w} := by
  have hle : idFiltration K t ≤ MeasurableSpace.comap (idPrefixProj t) inferInstance := by
    rw [idFiltration_def, ProbabilityTheory.prefixFiltration_def]
    refine iSup₂_le fun k hk ↦ ?_
    rw [show (fun y : ℕ → Fin K × Bool ↦ y k) = (fun w : Fin t → Fin K × Bool ↦ w ⟨k, hk⟩) ∘
      idPrefixProj t from rfl, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_of_countable _).comap_le
  have hdecomp : A = ⋃ w ∈ Finset.univ.filter (fun w : Fin t → Fin K × Bool ↦
      extendIdPrefix t w ∈ A), {y | idPrefixProj t y = w} := by
    obtain ⟨S, -, rfl⟩ := hle A hA; ext y; simp [idPrefixProj_extendIdPrefix]
  conv_lhs => rw [hdecomp]
  exact measure_biUnion_finset
    (fun _ _ _ _ hxy ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hxy (h1.symm.trans h2)) fun w _ ↦
    ((measurable_idPrefixProj t).mono ((idFiltration K).le t) le_rfl) (MeasurableSet.singleton w)

private lemma yBranch_prefix_error_bound {K : ℕ} [NeZero K] (hK : 2 ≤ K) {α : ℕ} (hα : 1 ≤ α)
    {θ : PMF ℕ} (hθ : ∀ i : ℕ, 1 ≤ i → 0 < θ i) {δ : ℝ} (hδ : 0 < δ)
    (d : CommunityPartition K) {b : Fin K} (hbd : b ≠ d.mode) {t : ℕ}
    (w : Fin t → Fin K × Bool)
    (hS : ∀ j : Fin K, 1 ≤ distinctCountAt j t (extendIdPrefix t w))
    (ht : ∑ j : Fin K, distinctCountAt j t (extendIdPrefix t w) + K < t)
    (hm_est : distinctMode t (extendIdPrefix t w) = b)
    (hy_gt : nimeBeta K (δ / 2) + (K : ℝ) < idY hK α θ t (extendIdPrefix t w)) :
    ENNReal.ofReal (idLikelihood d.sizes w) ≤
      ENNReal.ofReal (δ / (2 * ((K : ℝ) - 1))) *
        ∑' d' : Fin K → ℕ, ENNReal.ofReal (idLikelihood d' w * priorD θ d') := by
  have hKm1_pos : (0 : ℝ) < (K : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < K))
  have hc_nn : 0 ≤ δ / (2 * ((K : ℝ) - 1)) := div_nonneg hδ.le (by positivity)
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun d' ↦ mul_nonneg (idLikelihood_nonneg d' w) (priorD_nonneg θ d'))
    (summable_idLikelihood_mul_priorD θ w), ← idExpectedLikelihood_def,
    ← ENNReal.ofReal_mul hc_nn]
  refine ENNReal.ofReal_le_ofReal ?_
  by_cases hlik0 : idLikelihood d.sizes w = 0
  · rw [hlik0]
    exact mul_nonneg hc_nn (idExpectedLikelihood_nonneg θ w)
  · have hlik_pos : 0 < idLikelihood d.sizes w :=
      lt_of_le_of_ne (idLikelihood_nonneg d.sizes w) (Ne.symm hlik0)
    have hrep := repNum_pos_of_idLikelihood_pos hlik_pos
    have hSw : ∀ j : Fin K, prefixDistinctTotal w j = distinctCountAt j t (extendIdPrefix t w) :=
      fun j ↦ by
        have h1 := prefixDistinctTotal_eq_distinctCountAt (t := t) (extendIdPrefix t w) j
        rwa [show (fun s : Fin t ↦ extendIdPrefix t w s.1) = w from
          funext fun s ↦ by simp [extendIdPrefix, s.2]] at h1
    have hS' : ∀ j : Fin K, 1 ≤ prefixDistinctTotal w j := fun j ↦ by rw [hSw j]; exact hS j
    have ht' : ∑ j : Fin K, prefixDistinctTotal w j + K < t := by
      simp_rw [hSw]; exact ht
    have hθS : ∀ j : Fin K, 0 < θ (prefixDistinctTotal w j) := fun j ↦ hθ _ (hS' j)
    have hY_le_Yab : idY hK α θ t (extendIdPrefix t w) ≤
        idYab α θ (prefixDistinctTotal w) b d.mode t := by
      have h1 := idY_le_idYab_of_distinctMode_eq hK α θ hS ht hm_est hbd
      have hfn : (fun j ↦ distinctCountAt j t (extendIdPrefix t w)) = prefixDistinctTotal w :=
        funext fun j ↦ (hSw j).symm
      rwa [hfn] at h1
    have hW_gt : nimeBeta K (δ / 2) < idWStat θ b d.mode w :=
      lt_of_lt_of_le (by linarith) ((sub_le_sub_right hY_le_Yab (K : ℝ)).trans
        (idWStat_ge_idYab_sub hK hα hbd hrep hS' hθS ht'))
    have hN_S : 0 < ∑ i : Fin K, prefixDistinctTotal w i :=
      Finset.sum_pos (fun j _ ↦ Nat.pos_of_ne_zero (by have := hS' j; omega))
        ⟨b, Finset.mem_univ b⟩
    have hlikS : 0 < idLikelihood (prefixDistinctTotal w) w := by
      rw [idLikelihood_eq_repNum_mul]
      exact mul_pos hrep (idLikelihoodNumNoRep_pos (fun _ ↦ le_rfl) hN_S)
    have hE_pos : 0 < idExpectedLikelihood θ w :=
      idExpectedLikelihood_pos hlikS (priorD_pos_of_pos hθ hS')
    have hM_pos : 0 < idMaxAltLikelihood b d.mode w :=
      idMaxAltLikelihood_pos_of_repNum_pos b d.mode hrep
    have hexp_lt : ((K : ℝ) - 1) / (δ / 2) <
        idExpectedLikelihood θ w / idMaxAltLikelihood b d.mode w := by
      rw [idWStat_def] at hW_gt
      rw [← exp_nimeBeta hK (half_pos hδ), ← Real.exp_log (div_pos hE_pos hM_pos)]
      exact Real.exp_lt_exp.mpr hW_gt
    have hM_le : idMaxAltLikelihood b d.mode w ≤
        (δ / (2 * ((K : ℝ) - 1))) * idExpectedLikelihood θ w := by
      have h1 := mul_lt_mul_of_pos_left ((lt_div_iff₀ hM_pos).mp hexp_lt)
        (div_pos hδ (mul_pos zero_lt_two hKm1_pos))
      have h2 : (δ / (2 * ((K : ℝ) - 1))) * (((K : ℝ) - 1) / (δ / 2)) = 1 := by
        field_simp [hKm1_pos.ne', hδ.ne']
      rw [← mul_assoc, h2, one_mul] at h1
      exact h1.le
    exact (le_idMaxAltLikelihood d.pos (d.mode_strict b hbd).le).trans hM_le

/-- **Soundness of repaired `IB-CME` (`thm:correctness_identitybased`)**: for `2 ≤ K`, `1 ≤ α`,
prior `θ` supported on `ℕ_+` (`∀ i ≥ 1, 0 < θ i`), and `0 < δ`, `ibcmeRepairedAlg` is `δ`-PC. -/
theorem thm_correctness_identitybased_repaired {K : ℕ} [NeZero K] (hK : 2 ≤ K)
    {α : ℕ} (hα : 1 ≤ α) {θ : PMF ℕ} (hθ : ∀ i : ℕ, 1 ≤ i → 0 < θ i)
    {δ : ℝ} (hδ : 0 < δ) :
    IsDeltaPCIdentityBased K (ibcmeRepairedAlg hK α θ δ) δ := by
  classical
  intro d
  rw [ibcmeRepairedAlg_stop, ibcmeRepairedAlg_est]
  let xProj : (ℕ → Fin K × Bool) → (ℕ → Fin K) := fun y s ↦ (y s).1
  have hmeas_xProj : Measurable xProj :=
    Measurable.of_eval fun s ↦ measurable_fst.comp (measurable_pi_apply s)
  let ENime : Set (ℕ → Fin K × Bool) :=
    xProj ⁻¹' {ω | nimeStop hK (δ / 2) ω ≠ ⊤ ∧ nimeEst hK (δ / 2) ω ≠ d.mode}
  let E_Y : Fin K → ℕ → Set (ℕ → Fin K × Bool) := fun b t ↦
    {y | ibcmeRepairedStop hK α θ δ y = t ∧
      ¬ (nimeBeta K (δ / 2) < nimeZ hK t (xProj y)) ∧ distinctMode t y = b}
  have hcov : {y | ibcmeRepairedStop hK α θ δ y ≠ ⊤ ∧ ibcmeRepairedEst hK α θ δ y ≠ d.mode} ⊆
      ENime ∪ ⋃ b ∈ Finset.univ.erase d.mode, ⋃ t : ℕ, E_Y b t := by
    intro y ⟨hne, hest⟩
    lift ibcmeRepairedStop hK α θ δ y to ℕ using hne with t ht
    by_cases hz : nimeBeta K (δ / 2) < nimeZ hK t (xProj y)
    · refine Or.inl ?_
      have h1 : 1 ≤ t := Nat.cast_le.mp (ht.symm ▸ one_le_ibcmeRepairedStop hK α θ δ y)
      have hmin : ∀ m ∈ Set.Ico 1 t, ¬ (nimeBeta K (δ / 2) < nimeZ hK m (xProj y)) := by
        intro m hm hzm
        have htr : ibcmeRepairedTrigger hK α θ δ m y = true :=
          (ibcmeRepairedTrigger_eq_true_iff hK α θ δ m y).mpr (Or.inl hzm)
        have hle := MeasureTheory.hittingAfter_le_of_mem hm.1
          (by simp [htr] : ibcmeRepairedTrigger hK α θ δ m y ∈ ({true} : Set Bool))
        change ibcmeRepairedStop hK α θ δ y ≤ m at hle
        rw [← ht] at hle
        exact absurd (Nat.cast_le.mp hle) (not_le_of_gt hm.2)
      have hnime_t : nimeStop hK (δ / 2) (xProj y) = t := by
        rw [nimeStop_def]
        refine le_antisymm (MeasureTheory.hittingAfter_le_of_mem h1 hz) ?_
        exact not_lt.mp fun hlt ↦
          let ⟨m, hm, hzm⟩ := MeasureTheory.hittingAfter_lt_iff.mp hlt
          hmin m hm hzm
      have hest_eq : nimeEst hK (δ / 2) (xProj y) = empMode t (xProj y) :=
        nimeEst_eq_empMode_of_nimeStop_eq hK hnime_t
      have hib_eq : ibcmeRepairedEst hK α θ δ y = empMode t (xProj y) := by
        rw [ibcmeRepairedEst_eq_of_stop_eq hK ht.symm, ibcmeStepEst_def]
        simp [xProj, hz]
      exact ⟨by simp [hnime_t], by rwa [hest_eq, ← hib_eq]⟩
    · refine Or.inr ?_
      have hib_eq : ibcmeRepairedEst hK α θ δ y = distinctMode t y := by
        rw [ibcmeRepairedEst_eq_of_stop_eq hK ht.symm, ibcmeStepEst_def]
        simp [xProj, hz]
      have hne_d : distinctMode t y ≠ d.mode := by rwa [← hib_eq]
      exact Set.mem_biUnion (Finset.mem_erase.mpr ⟨hne_d, Finset.mem_univ _⟩)
        (Set.mem_iUnion.mpr ⟨t, ht.symm, hz, rfl⟩)
  have hENime_le : identityBasedMeasure d.sizes ENime ≤ ENNReal.ofReal (δ / 2) := by
    have hnime := thm_correctness_identityless hK (half_pos hδ) d
    rw [nimeAlg_stop, nimeAlg_est] at hnime
    have hmap : identityBasedMeasure d.sizes ENime =
        identitylessMeasure d {ω | nimeStop hK (δ / 2) ω ≠ ⊤ ∧ nimeEst hK (δ / 2) ω ≠ d.mode} := by
      have hm_set : MeasurableSet {ω | nimeStop hK (δ / 2) ω ≠ ⊤ ∧
          nimeEst hK (δ / 2) ω ≠ d.mode} := by
        have hst := isStoppingTime_nimeStop hK (δ / 2)
        have hm1 : MeasurableSet {ω | nimeStop hK (δ / 2) ω ≠ ⊤} :=
          (iSup_le (fun t ↦ (sampleFiltration K).le t) _
            (hst.measurableSet_eq_top')).compl
        have hm2 : MeasurableSet {ω | nimeEst hK (δ / 2) ω ≠ d.mode} := by
          have hmest : Measurable (nimeEst hK (δ / 2)) :=
            (measurable_nimeEst hK (δ / 2)).mono hst.measurableSpace_le le_rfl
          exact (hmest (MeasurableSet.singleton d.mode)).compl
        exact hm1.inter hm2
      rw [← Measure.map_apply hmeas_xProj hm_set, identityBasedMeasure_map_fst]
    rw [hmap, ← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def]
    exact ENNReal.ofReal_le_ofReal hnime
  have hE_meas : ∀ b t, MeasurableSet[idFiltration K t] (E_Y b t) := fun b t ↦ by
    have hm1 : MeasurableSet[idFiltration K t] {y | ibcmeRepairedStop hK α θ δ y = t} :=
      (isStoppingTime_ibcmeRepairedStop hK α θ δ).measurableSet_eq t
    have hm2 : MeasurableSet[idFiltration K t]
        {y | ¬ (nimeBeta K (δ / 2) < nimeZ hK t (xProj y))} :=
      (measurable_of_idPrefix_eq fun _ _ h ↦ nimeZ_fst_eq_of_prefix_eq hK h)
        measurableSet_Ioi.compl
    have hm3 : MeasurableSet[idFiltration K t] {y | distinctMode t y = b} :=
      (measurable_of_idPrefix_eq fun _ _ h ↦ distinctMode_eq_of_prefix_eq h)
        (MeasurableSet.singleton b)
    exact hm1.inter (hm2.inter hm3)
  have hE_disj : ∀ b, Pairwise (fun t₁ t₂ ↦ Disjoint (E_Y b t₁) (E_Y b t₂)) :=
    fun _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (Nat.cast_inj.mp (h1.1.symm.trans h2.1))
  have hKm1_pos : (0 : ℝ) < (K : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < K))
  have hbranch : ∀ b ∈ Finset.univ.erase d.mode,
      identityBasedMeasure d.sizes (⋃ t : ℕ, E_Y b t) ≤
        ENNReal.ofReal (δ / (2 * ((K : ℝ) - 1))) := fun b hb ↦ by
    have hbd : b ≠ d.mode := (Finset.mem_erase.mp hb).1
    let C_Y (t : ℕ) : Finset (Fin t → Fin K × Bool) :=
      Finset.univ.filter fun w ↦ extendIdPrefix t w ∈ E_Y b t
    have hd_pos : ∃ j : Fin K, 0 < d.sizes j := ⟨⟨0, by omega⟩, d.pos _⟩
    have hsum_d' : ∀ d' : Fin K → ℕ,
        (∑' t : ℕ, ∑ w ∈ C_Y t, ENNReal.ofReal (idLikelihood d' w)) ≤ 1 := fun d' ↦ by
      by_cases hd' : ∃ j : Fin K, 0 < d' j
      · have hprob := isProbabilityMeasure_identityBasedMeasure d' hd'
        have hstep : ∀ t : ℕ, ∑ w ∈ C_Y t, ENNReal.ofReal (idLikelihood d' w) =
            identityBasedMeasure d' (E_Y b t) := fun t ↦ by
          rw [measure_of_idPrefix_decomp (identityBasedMeasure d') (hE_meas b t)]
          exact Finset.sum_congr rfl fun w _ ↦
            (identityBasedMeasure_prefix_singleton d' hd' t w).symm
        simp_rw [hstep]
        rw [← measure_iUnion (hE_disj b) fun t ↦ (idFiltration K).le t _ (hE_meas b t)]
        exact prob_le_one
      · push Not at hd'
        have hd'0 : ∀ j, d' j = 0 := fun j ↦ Nat.eq_zero_of_le_zero (hd' j)
        have hzero : ∀ (t : ℕ) (w : Fin t → Fin K × Bool), w ∈ C_Y t →
            idLikelihood d' w = 0 := fun t w hw ↦ by
          have hy := (Finset.mem_filter.mp hw).2
          have ht1 : 1 ≤ t := by
            exact_mod_cast (by
              rw [← hy.1]; exact one_le_ibcmeRepairedStop hK α θ δ _ : (1 : WithTop ℕ) ≤ t)
          have hN0 : ∑ i : Fin K, d' i = 0 := Finset.sum_eq_zero fun j _ ↦ hd'0 j
          rw [idLikelihood_eq_natLikelihoodNum_div, hN0, Nat.cast_zero, zero_pow (by omega),
            div_zero]
        have hzero_sum : ∀ t : ℕ, ∑ w ∈ C_Y t, ENNReal.ofReal (idLikelihood d' w) = 0 := fun t ↦
          Finset.sum_eq_zero fun w hw ↦ by rw [hzero t w hw, ENNReal.ofReal_zero]
        simp_rw [hzero_sum, tsum_zero]; exact zero_le_one
    calc identityBasedMeasure d.sizes (⋃ t : ℕ, E_Y b t)
        = ∑' t : ℕ, identityBasedMeasure d.sizes (E_Y b t) :=
          measure_iUnion (hE_disj b) fun t ↦ (idFiltration K).le t _ (hE_meas b t)
      _ = ∑' t : ℕ, ∑ w ∈ C_Y t, ENNReal.ofReal (idLikelihood d.sizes w) :=
          tsum_congr fun t ↦ by
            rw [measure_of_idPrefix_decomp (identityBasedMeasure d.sizes) (hE_meas b t)]
            exact Finset.sum_congr rfl fun w _ ↦
              identityBasedMeasure_prefix_singleton d.sizes hd_pos t w
      _ ≤ ∑' t : ℕ, ∑ w ∈ C_Y t, (ENNReal.ofReal (δ / (2 * ((K : ℝ) - 1))) *
            ∑' d' : Fin K → ℕ, ENNReal.ofReal (idLikelihood d' w * priorD θ d')) :=
          tsum_le_tsum fun t ↦ Finset.sum_le_sum fun w hw ↦ by
            have hy := (Finset.mem_filter.mp hw).2
            have hm := MeasureTheory.hittingAfter_mem_set_of_ne_top
              (u := ibcmeRepairedTrigger hK α θ δ) (s := {true}) (n := 1)
              (by simp [hy.1] : ibcmeRepairedStop hK α θ δ (extendIdPrefix t w) ≠ ⊤)
            have hun : (ibcmeRepairedStop hK α θ δ (extendIdPrefix t w)).untopA = t :=
              ibcmeRepairedStop_untopA_eq hy.1
            rw [← ibcmeRepairedStop_def, hun, Set.mem_singleton_iff,
              ibcmeRepairedTrigger_eq_true_iff] at hm
            rcases hm.resolve_left hy.2.1 with ⟨hSw, htw, hyw⟩
            exact yBranch_prefix_error_bound hK hα hθ hδ d hbd w hSw htw hy.2.2 hyw
      _ = ENNReal.ofReal (δ / (2 * ((K : ℝ) - 1))) *
            ∑' t : ℕ, ∑ w ∈ C_Y t,
              ∑' d' : Fin K → ℕ, ENNReal.ofReal (idLikelihood d' w * priorD θ d') := by
          simp_rw [← Finset.mul_sum, ENNReal.tsum_mul_left]
      _ = ENNReal.ofReal (δ / (2 * ((K : ℝ) - 1))) *
            ∑' d' : Fin K → ℕ, ∑' t : ℕ, ∑ w ∈ C_Y t,
              ENNReal.ofReal (idLikelihood d' w * priorD θ d') := by
          congr 1
          have hfin : ∀ t : ℕ, ∑ w ∈ C_Y t,
                ∑' d' : Fin K → ℕ, ENNReal.ofReal (idLikelihood d' w * priorD θ d') =
              ∑' d' : Fin K → ℕ, ∑ w ∈ C_Y t, ENNReal.ofReal (idLikelihood d' w * priorD θ d') :=
            fun t ↦ (Summable.tsum_finsetSum (fun _ _ ↦ CompleteLattice.summable)).symm
          simp_rw [hfin]
          exact tsum_comm
      _ ≤ ENNReal.ofReal (δ / (2 * ((K : ℝ) - 1))) *
            ∑' d' : Fin K → ℕ, ENNReal.ofReal (priorD θ d') := by
          refine mul_le_mul_right (tsum_le_tsum fun d' ↦ ?_) _
          have hfac : ∀ t : ℕ, ∑ w ∈ C_Y t, ENNReal.ofReal (idLikelihood d' w * priorD θ d') =
              ENNReal.ofReal (priorD θ d') * ∑ w ∈ C_Y t, ENNReal.ofReal (idLikelihood d' w) :=
            fun t ↦ by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun w _ ↦ by
                rw [mul_comm, ENNReal.ofReal_mul (priorD_nonneg θ d')]
          simp_rw [hfac, ENNReal.tsum_mul_left]
          exact mul_le_of_le_one_right' (hsum_d' d')
      _ = ENNReal.ofReal (δ / (2 * ((K : ℝ) - 1))) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (priorD_nonneg θ) (summable_priorD K θ),
            tsum_priorD_eq_one, ENNReal.ofReal_one, mul_one]
  have hY_total : identityBasedMeasure d.sizes
        (⋃ b ∈ Finset.univ.erase d.mode, ⋃ t : ℕ, E_Y b t) ≤ ENNReal.ofReal (δ / 2) := by
    calc identityBasedMeasure d.sizes (⋃ b ∈ Finset.univ.erase d.mode, ⋃ t : ℕ, E_Y b t)
        ≤ ∑ b ∈ Finset.univ.erase d.mode, identityBasedMeasure d.sizes (⋃ t : ℕ, E_Y b t) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ _b ∈ Finset.univ.erase d.mode, ENNReal.ofReal (δ / (2 * ((K : ℝ) - 1))) :=
          Finset.sum_le_sum hbranch
      _ = ENNReal.ofReal (δ / 2) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin,
            nsmul_eq_mul, ← ENNReal.ofReal_natCast (K - 1),
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_sub (by omega : 1 ≤ K),
            Nat.cast_one]
          congr 1; field_simp [hKm1_pos.ne']
  have htotal : identityBasedMeasure d.sizes
        {y | ibcmeRepairedStop hK α θ δ y ≠ ⊤ ∧ ibcmeRepairedEst hK α θ δ y ≠ d.mode} ≤
      ENNReal.ofReal δ := by
    calc identityBasedMeasure d.sizes _
        ≤ identityBasedMeasure d.sizes
            (ENime ∪ ⋃ b ∈ Finset.univ.erase d.mode, ⋃ t : ℕ, E_Y b t) :=
          measure_mono hcov
      _ ≤ identityBasedMeasure d.sizes ENime +
            identityBasedMeasure d.sizes (⋃ b ∈ Finset.univ.erase d.mode, ⋃ t : ℕ, E_Y b t) :=
          measure_union_le _ _
      _ ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := add_le_add hENime_le hY_total
      _ = ENNReal.ofReal δ := by
          rw [← ENNReal.ofReal_add (half_pos hδ).le (half_pos hδ).le, add_halves]
  rw [measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top htotal).trans_eq (ENNReal.toReal_ofReal hδ.le)

end MarginalAndSoundness

end Papers.arxiv_2309_12687
