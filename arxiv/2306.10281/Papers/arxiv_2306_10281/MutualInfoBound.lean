module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diptarka Chakraborty, Sourav Chakraborty,
   Gunjan Kumar, Kuldeep S. Meel, "Approximate Model Counting: Is SAT Oracle More Powerful than
   NP Oracle?", arXiv:2306.10281, https://arxiv.org/abs/2306.10281, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2023.129. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2306_10281.LevelTraceSpace
public import Papers.arxiv_2306_10281.MutualInfoStepBounds

import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mutual Information Bounds for Semi-Oblivious Model Counters

This module formalizes under standard Lean axioms Part 3 of Lemma 3.6 and Lemma 3.5 of
Section 3.3 of *Approximate Model Counting: Is SAT Oracle More Powerful than NP Oracle?*
(`arXiv:2306.10281v1`), while publicly re-exporting `LevelTraceSpace` and
`MutualInfoStepBounds`.

## Main declarations

- `Papers.arxiv_2306_10281.fiber_mutualInfo_le_of_forall_regimeInd_false`: Lemma 3.6, Part 3,
  bounding $I(X; Z_i \mid W = w)$ when $y_j = \mathrm{false}$ for all $j \le i$.
- `Papers.arxiv_2306_10281.mutualInfo_augTraceRV_le`,
  `mutualInfo_configTupleRV_le`: Lemma 3.5 for `augTraceRV` and `configTupleRV`, together with the
  re-exported declarations from `LevelTraceSpace` and `MutualInfoStepBounds`.

## Source correspondence

Formalizes Section 3.3 (`mainfile.tex`, lines 664--702 and 773--907) of Diptarka Chakraborty,
Sourav Chakraborty, Gunjan Kumar, and Kuldeep S. Meel, *Approximate Model Counting: Is SAT Oracle
More Powerful than NP Oracle?* (`arXiv:2306.10281v1`).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2306_10281

/-! ### 1. Stepwise Conditional Mutual Information Bound (Lemma 3.6, Part 3) -/

section Lemma36Part3

private noncomputable def auxStepConfigPMF {n q : ℕ} (D : DetSemiObliviousCounter n q)
    (i : Fin q) (c_prev : (t : Fin i.val) → StepConfig t.val) : PMF (StepConfig i.val) :=
  let R_sel := selectedRootSet c_prev (D.policy.KChoice i c_prev)
  let u_tot := D.policy.unseenTotalCard i c_prev
  let k := D.policy.kChoice i c_prev
  if h0 : u_tot = 0 then
    let r0 : ℕ := R_sel.card + 1
    let f : StepConfig i.val → ℝ≥0∞ := fun z ↦ match z with
      | .bot => (r0 : ℝ≥0∞)⁻¹ | .seen j => if j ∈ R_sel then (r0 : ℝ≥0∞)⁻¹ else 0
      | .unseenAtom _ => 0
    PMF.ofFintype f (by
      classical
      rw [sum_stepConfig f]
      simp only [f, Finset.sum_const_zero, add_zero, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      calc (r0 : ℝ≥0∞)⁻¹ + (R_sel.card : ℝ≥0∞) * (r0 : ℝ≥0∞)⁻¹
          = (r0 : ℝ≥0∞) * (r0 : ℝ≥0∞)⁻¹ := by dsimp [r0]; push_cast; ring
        _ = 1 := ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
            (ENNReal.natCast_ne_top _))
  else
    let r : ℕ := R_sel.card + 2
    let f : StepConfig i.val → ℝ≥0∞ := fun z ↦ match z with
      | .bot => (r : ℝ≥0∞)⁻¹ | .seen j => if j ∈ R_sel then (r : ℝ≥0∞)⁻¹ else 0
      | .unseenAtom b => (r : ℝ≥0∞)⁻¹ * (k b : ℝ≥0∞) * (u_tot : ℝ≥0∞)⁻¹
    PMF.ofFintype f (by
      classical
      have hk_sum : (∑ b : Fin i.val → Bool,
            (r : ℝ≥0∞)⁻¹ * (k b : ℝ≥0∞) * (u_tot : ℝ≥0∞)⁻¹) = (r : ℝ≥0∞)⁻¹ := by
        simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
        have heq : (∑ b : Fin i.val → Bool, (k b : ℝ≥0∞)) = (u_tot : ℝ≥0∞) := by
          exact_mod_cast (D.policy.unseenTotalCard_def i c_prev).symm
        rw [heq, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr h0)
          (ENNReal.natCast_ne_top _), mul_one]
      rw [sum_stepConfig f]; simp only [f]
      rw [hk_sum, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul]
      calc (r : ℝ≥0∞)⁻¹ + (R_sel.card : ℝ≥0∞) * (r : ℝ≥0∞)⁻¹ + (r : ℝ≥0∞)⁻¹
          = (r : ℝ≥0∞) * (r : ℝ≥0∞)⁻¹ := by dsimp [r]; push_cast; ring
        _ = 1 := ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (by omega))
            (ENNReal.natCast_ne_top _))

private lemma auxStepConfigPMF_apply_bot {n q : ℕ} (D : DetSemiObliviousCounter n q)
    (i : Fin q) (c_prev : (t : Fin i.val) → StepConfig t.val) :
    auxStepConfigPMF D i c_prev .bot =
      if D.policy.unseenTotalCard i c_prev = 0 then
        (((selectedRootSet c_prev (D.policy.KChoice i c_prev)).card + 1 : ℕ) : ℝ≥0∞)⁻¹
      else
        (((selectedRootSet c_prev (D.policy.KChoice i c_prev)).card + 2 : ℕ) : ℝ≥0∞)⁻¹ := by
  dsimp only [auxStepConfigPMF]; split_ifs <;> simp [PMF.ofFintype_apply]

private lemma auxStepConfigPMF_apply_seen {n q : ℕ} (D : DetSemiObliviousCounter n q)
    (i : Fin q) (c_prev : (t : Fin i.val) → StepConfig t.val) (j : Fin i.val)
    (hj : j ∈ selectedRootSet c_prev (D.policy.KChoice i c_prev)) :
    auxStepConfigPMF D i c_prev (.seen j) =
      if D.policy.unseenTotalCard i c_prev = 0 then
        (((selectedRootSet c_prev (D.policy.KChoice i c_prev)).card + 1 : ℕ) : ℝ≥0∞)⁻¹
      else
        (((selectedRootSet c_prev (D.policy.KChoice i c_prev)).card + 2 : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  dsimp only [auxStepConfigPMF]; split_ifs <;>
    simp only [PMF.ofFintype_apply] <;> exact ite_eq_left hj

private lemma auxStepConfigPMF_apply_unseenAtom {n q : ℕ} (D : DetSemiObliviousCounter n q)
    (i : Fin q) (c_prev : (t : Fin i.val) → StepConfig t.val)
    (hu0 : D.policy.unseenTotalCard i c_prev ≠ 0) (b : Fin i.val → Bool) :
    auxStepConfigPMF D i c_prev (.unseenAtom b) =
      (((selectedRootSet c_prev (D.policy.KChoice i c_prev)).card + 2 : ℕ) : ℝ≥0∞)⁻¹ *
        (D.policy.kChoice i c_prev b : ℝ≥0∞) * (D.policy.unseenTotalCard i c_prev : ℝ≥0∞)⁻¹ := by
  dsimp only [auxStepConfigPMF]; rw [dite_eq_right hu0, PMF.ofFintype_apply]

private lemma stepUnseenSet_disjoint_seenSet {n q : ℕ} (D : DetSemiObliviousCounter n q)
    (φ : BooleanCircuit.Formula (Fin n)) (i : Fin q) (tr₀ : StepTrace n i.val)
    (htr₀ : D.runTracePrefix φ i.val (Nat.le_of_lt i.isLt) tr₀ ≠ 0) :
    D.stepUnseenSet i tr₀ ∈
      candidateUnseenFamily tr₀.1 tr₀.2 (D.policy.kChoice i (configPrefix tr₀)) := by
  have hinv := D.runTracePrefix_support_invariant φ i.val (Nat.le_of_lt i.isLt) tr₀ htr₀
  rw [DetSemiObliviousCounter.stepUnseenSet_def]
  exact unseenQuerySet_mem_candidateUnseenFamily (D.perm i) fun b ↦ by
    rw [hinv.2.2.2 b]; exact D.policy.kChoice_le i (configPrefix tr₀) b

private lemma stepConfigDist_support_seen {n q : ℕ} (D : DetSemiObliviousCounter n q)
    (φ : BooleanCircuit.Formula (Fin n)) (i : Fin q) (tr₀ : StepTrace n i.val)
    (htr₀ : D.runTracePrefix φ i.val (Nat.le_of_lt i.isLt) tr₀ ≠ 0) (j : Fin i.val) :
    stepConfigDist D φ i tr₀ (.seen j) ≠ 0 →
      j ∈ selectedRootSet (configPrefix tr₀) (D.policy.KChoice i (configPrefix tr₀)) := by
  intro hne; rw [stepConfigDist_apply] at hne
  have hex : ∃ a : Option (Fin n → Bool), stepConfigOfSample tr₀.1 tr₀.2 a = .seen j ∧
      satSampleOracle φ (formulaOfSet (D.stepQuerySet i tr₀)) a ≠ 0 := by
    by_contra hall; push Not at hall; apply hne; rw [Finset.sum_filter]
    exact Finset.sum_eq_zero fun a _ ↦ by
      by_cases heq : stepConfigOfSample tr₀.1 tr₀.2 a = .seen j
      · rw [ite_eq_left heq, hall a heq]
      · exact ite_eq_right heq
  obtain ⟨a, ha_eq, ha_pos⟩ := hex
  cases a with
  | none => simp at ha_eq
  | some x =>
    rw [satSampleOracle_apply_some, sol_inf, sol_formulaOfSet] at ha_pos
    have hxA : x ∈ D.stepQuerySet i tr₀ := by
      by_contra hnot; exact ha_pos (ite_eq_right fun h ↦ hnot (Finset.mem_inter.mp h).2)
    have hinv := D.runTracePrefix_support_invariant φ i.val (Nat.le_of_lt i.isLt) tr₀ htr₀
    have hx_seen : x ∈ seenSet tr₀.2 := by
      by_contra hnotS; rw [stepConfigOfSample_some_of_notMem tr₀.1 tr₀.2 hnotS] at ha_eq
      cases ha_eq
    have hxO : x ∈ D.stepSelectedSet i tr₀ := by
      rw [DetSemiObliviousCounter.stepQuerySet_def, Finset.mem_union] at hxA
      exact hxA.resolve_right fun hxU ↦ Finset.disjoint_left.mp
        (mem_candidateUnseenFamily_iff.mp (stepUnseenSet_disjoint_seenSet D φ i tr₀ htr₀)).1
        hxU hx_seen
    obtain ⟨m, hmK, hxm⟩ := mem_selectedSeenSet_iff.mp
      (DetSemiObliviousCounter.stepSelectedSet_def D i tr₀ ▸ hxO)
    obtain ⟨j₀, hj₀_eq, hj₀_min, hsc⟩ := stepConfigOfSample_some_of_mem tr₀.1 tr₀.2 hx_seen
    rw [hsc, StepConfig.seen.injEq] at ha_eq; subst ha_eq
    obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.mp (by rw [ne_eq, hinv.2.1 m, hxm]; simp)
    have hroot_props := hinv.2.2.1 m r hr
    have hr_eq : r = j₀ := by
      rcases lt_trichotomy r j₀ with hlt | heq | hgt
      · exact absurd (hxm.symm.trans hroot_props.2.1.symm) (hj₀_min r hlt).symm
      · exact heq
      · exact absurd ((hj₀_eq.trans hxm.symm).trans hroot_props.2.1.symm)
          (hroot_props.2.2.2 j₀ hgt)
    subst hr_eq; exact mem_selectedRootSet_iff.mpr ⟨m, hmK, hr⟩

private lemma stepConfigDist_unseenAtom_card {n q : ℕ} (D : DetSemiObliviousCounter n q)
    (φ : BooleanCircuit.Formula (Fin n)) (i : Fin q) (tr₀ : StepTrace n i.val)
    (htr₀ : D.runTracePrefix φ i.val (Nat.le_of_lt i.isLt) tr₀ ≠ 0) (b : Fin i.val → Bool) :
    stepConfigDist D φ i tr₀ (.unseenAtom b) =
      if (D.stepQuerySet i tr₀ ∩ sol φ).Nonempty then
        (((D.stepUnseenSet i tr₀ ∩ atom tr₀.1 b) ∩ sol φ).card : ℝ≥0∞) *
          ((D.stepQuerySet i tr₀ ∩ sol φ).card : ℝ≥0∞)⁻¹
      else 0 := by
  classical
  have hU_disj :=
    (mem_candidateUnseenFamily_iff.mp (stepUnseenSet_disjoint_seenSet D φ i tr₀ htr₀)).1
  have hO_sub : D.stepSelectedSet i tr₀ ⊆ seenSet tr₀.2 :=
    DetSemiObliviousCounter.stepSelectedSet_def D i tr₀ ▸ selectedSeenSet_subset_seenSet _ _
  have hsol_eq : sol (φ.inf (formulaOfSet (D.stepQuerySet i tr₀))) =
      D.stepQuerySet i tr₀ ∩ sol φ := by rw [sol_inf, sol_formulaOfSet, Finset.inter_comm]
  rw [stepConfigDist_apply]; split_ifs with hne
  · have hfilt : (Finset.univ.filter fun a : Option (Fin n → Bool) ↦
        stepConfigOfSample tr₀.1 tr₀.2 a = .unseenAtom b ∧
          satSampleOracle φ (formulaOfSet (D.stepQuerySet i tr₀)) a ≠ 0) =
        ((D.stepUnseenSet i tr₀ ∩ atom tr₀.1 b) ∩ sol φ).image some := by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      cases a with
      | none => exact ⟨fun h ↦ by simp at h, fun ⟨_, _, ha⟩ ↦ by simp at ha⟩
      | some x =>
        rw [satSampleOracle_apply_some, hsol_eq]; constructor
        · rintro ⟨hsc, hxpos⟩
          have hx_mem : x ∈ D.stepQuerySet i tr₀ ∩ sol φ := by
            by_contra hnot; exact hxpos (ite_eq_right hnot)
          have hx_notS : x ∉ seenSet tr₀.2 := fun hxS ↦ by
            obtain ⟨_, _, _, hsc'⟩ := stepConfigOfSample_some_of_mem tr₀.1 tr₀.2 hxS
            rw [hsc'] at hsc; cases hsc
          have hx_U : x ∈ D.stepUnseenSet i tr₀ := by
            obtain ⟨hxA, _⟩ := Finset.mem_inter.mp hx_mem
            rw [DetSemiObliviousCounter.stepQuerySet_def, Finset.mem_union] at hxA
            exact hxA.resolve_left fun hxO ↦ hx_notS (hO_sub hxO)
          rw [stepConfigOfSample_some_of_notMem tr₀.1 tr₀.2 hx_notS,
            StepConfig.unseenAtom.injEq] at hsc
          exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hx_U, mem_atom_iff.mpr fun j ↦ by
            simpa using congr_fun hsc j⟩, (Finset.mem_inter.mp hx_mem).2⟩, rfl⟩
        · rintro ⟨x', hx', hxx'⟩; obtain rfl : x' = x := Option.some_injective _ hxx'
          have h1 := Finset.mem_inter.mp hx'; have h2 := Finset.mem_inter.mp h1.1
          have hx_notS := Finset.disjoint_left.mp hU_disj h2.1
          have hx_A : x' ∈ D.stepQuerySet i tr₀ ∩ sol φ := Finset.mem_inter.mpr
            ⟨DetSemiObliviousCounter.stepQuerySet_def D i tr₀ ▸ Finset.mem_union_right _ h2.1, h1.2⟩
          refine ⟨by rw [stepConfigOfSample_some_of_notMem tr₀.1 tr₀.2 hx_notS]
                     exact congrArg StepConfig.unseenAtom (funext fun j ↦ mem_atom_iff.mp h2.2 j),
            by rw [ite_eq_left hx_A, ENNReal.inv_ne_zero]; exact ENNReal.natCast_ne_top _⟩
    have hsum_sub : (∑ a : Option (Fin n → Bool) with stepConfigOfSample tr₀.1 tr₀.2 a =
          .unseenAtom b, satSampleOracle φ (formulaOfSet (D.stepQuerySet i tr₀)) a) =
        ∑ a ∈ (Finset.univ.filter fun a : Option (Fin n → Bool) ↦
          stepConfigOfSample tr₀.1 tr₀.2 a = .unseenAtom b ∧
            satSampleOracle φ (formulaOfSet (D.stepQuerySet i tr₀)) a ≠ 0),
          satSampleOracle φ (formulaOfSet (D.stepQuerySet i tr₀)) a := by
      rw [Finset.sum_filter, Finset.sum_filter]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases h1 : stepConfigOfSample tr₀.1 tr₀.2 a = .unseenAtom b
      · by_cases h2 : satSampleOracle φ (formulaOfSet (D.stepQuerySet i tr₀)) a ≠ 0
        · rw [ite_eq_left h1, ite_eq_left ⟨h1, h2⟩]
        · rw [ite_eq_left h1, ite_eq_right (fun h ↦ h2 h.2), not_ne_iff.mp h2]
      · simp [h1]
    rw [hsum_sub, hfilt, Finset.sum_image (fun _ _ _ _ h ↦ Option.some_injective _ h)]
    have hval : ∀ x ∈ (D.stepUnseenSet i tr₀ ∩ atom tr₀.1 b) ∩ sol φ,
        satSampleOracle φ (formulaOfSet (D.stepQuerySet i tr₀)) (some x) =
          ((D.stepQuerySet i tr₀ ∩ sol φ).card : ℝ≥0∞)⁻¹ := fun x hx ↦ by
      rw [satSampleOracle_apply_some, hsol_eq]
      exact ite_eq_left (Finset.mem_inter.mpr ⟨DetSemiObliviousCounter.stepQuerySet_def D i tr₀ ▸
        Finset.mem_union_right _ (Finset.mem_inter.mp (Finset.mem_inter.mp hx).1).1,
        (Finset.mem_inter.mp hx).2⟩)
    rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
  · refine Finset.sum_eq_zero fun a ha ↦ ?_; rw [Finset.mem_filter] at ha
    cases a with
    | none => simp at ha
    | some x =>
      rw [satSampleOracle_apply_some, hsol_eq, Finset.not_nonempty_iff_eq_empty.mp hne]
      exact ite_eq_right (Finset.notMem_empty x)

private lemma kl_term_le_log_three_add_two {q : ℕ} {pz qz : ℝ} (hp0 : 0 < pz) (hq0 : 0 < qz)
    (hratio : pz / qz ≤ 3 * ((q : ℝ) + 2)) :
    pz * Real.log (pz / qz) ≤ pz * Real.log (3 * ((q : ℝ) + 2)) :=
  mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hp0 hq0) hratio) hp0.le

private lemma kl_bot_seen_ratio_le {m q : ℕ} {p : PMF (StepConfig m)} {z : StepConfig m}
    {r : ℕ} {Qz : ℝ} (hQz : ((r : ℕ) : ℝ)⁻¹ ≤ Qz) (hr_pos : 0 < r) (hr_le : r ≤ q + 2) :
    (p z).toReal / Qz ≤ 3 * ((q : ℝ) + 2) := by
  have hp1 : (p z).toReal ≤ 1 :=
    (ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one p z)).trans_eq ENNReal.toReal_one
  have hinv_pos : (0 : ℝ) < (r : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hr_pos)
  calc (p z).toReal / Qz ≤ 1 / (r : ℝ)⁻¹ := div_le_div₀ (by positivity) hp1 hinv_pos hQz
    _ = r := by field_simp
    _ ≤ (q : ℝ) + 2 := by exact_mod_cast hr_le
    _ ≤ 3 * ((q : ℝ) + 2) := by linarith

private lemma stepConfigDist_klDiv_le_of_zero_unseen {n q : ℕ} (D : DetSemiObliviousCounter n q)
    (φ : BooleanCircuit.Formula (Fin n)) (i : Fin q) (tr₀ : StepTrace n i.val)
    (htr₀ : D.runTracePrefix φ i.val (Nat.le_of_lt i.isLt) tr₀ ≠ 0)
    (hp0 : ∀ b : Fin i.val → Bool, stepConfigDist D φ i tr₀ (.unseenAtom b) = 0) :
    klDiv (stepConfigDist D φ i tr₀).toMeasure (auxStepConfigPMF D i (configPrefix tr₀)).toMeasure ≤
      ENNReal.ofReal (Real.log (3 * ((q : ℝ) + 2))) := by
  set c_prev := configPrefix tr₀
  set Q := auxStepConfigPMF D i c_prev
  set p := stepConfigDist D φ i tr₀
  set R_sel := selectedRootSet c_prev (D.policy.KChoice i c_prev)
  have hr_le : R_sel.card + 2 ≤ q + 2 :=
    Nat.add_le_add_right ((card_selectedRootSet_le _ _).trans (Nat.le_of_lt i.isLt)) 2
  have hsum1 : ∑ z : StepConfig i.val, (p z).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun z _ ↦ PMF.apply_ne_top p z),
      (tsum_fintype _).symm.trans p.tsum_coe, ENNReal.toReal_one]
  have hsupp : p.support ⊆ Q.support := fun z hz ↦ by
    rw [PMF.mem_support_iff] at hz ⊢
    cases z with
    | bot =>
      rw [auxStepConfigPMF_apply_bot]; split_ifs <;>
        exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
    | seen j =>
      rw [auxStepConfigPMF_apply_seen D i c_prev j
        (stepConfigDist_support_seen D φ i tr₀ htr₀ j hz)]
      split_ifs <;> exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
    | unseenAtom b => exact absurd (hp0 b) hz
  refine klDiv_pmf_le_ofReal_of_sum_le hsupp ?_
  have hterm_le : ∀ z : StepConfig i.val,
      (p z).toReal * Real.log ((p z).toReal / (Q z).toReal) ≤
        (p z).toReal * Real.log (3 * ((q : ℝ) + 2)) := fun z ↦ by
    by_cases hpz : p z = 0
    · simp [hpz]
    · have hQz_ge : ((q + 2 : ℕ) : ℝ)⁻¹ ≤ (Q z).toReal := by
        have hr0_le : R_sel.card + 1 ≤ q + 2 := by omega
        cases z with
        | bot =>
          rw [auxStepConfigPMF_apply_bot]; split_ifs <;>
            rw [ENNReal.toReal_inv, ENNReal.toReal_natCast] <;>
            exact inv_anti₀ (by positivity) (by exact_mod_cast ‹_›)
        | seen j =>
          rw [auxStepConfigPMF_apply_seen D i c_prev j
            (stepConfigDist_support_seen D φ i tr₀ htr₀ j hpz)]
          split_ifs <;> rw [ENNReal.toReal_inv, ENNReal.toReal_natCast] <;>
            exact inv_anti₀ (by positivity) (by exact_mod_cast ‹_›)
        | unseenAtom b => exact absurd (hp0 b) hpz
      exact kl_term_le_log_three_add_two (ENNReal.toReal_pos hpz (PMF.apply_ne_top p z))
        (lt_of_lt_of_le (by positivity) hQz_ge)
        (kl_bot_seen_ratio_le (q := q) (r := q + 2) hQz_ge (Nat.succ_pos _) le_rfl)
  calc ∑ z : StepConfig i.val, (p z).toReal * Real.log ((p z).toReal / (Q z).toReal)
      ≤ ∑ z : StepConfig i.val, (p z).toReal * Real.log (3 * ((q : ℝ) + 2)) :=
        Finset.sum_le_sum fun z _ ↦ hterm_le z
    _ = Real.log (3 * ((q : ℝ) + 2)) := by rw [← Finset.sum_mul, hsum1, one_mul]

private lemma bad_atom_kl_term_le {n q r k_b u_tot ℓ : ℕ} (hn : 16 ≤ n) (hr0 : 0 < r)
    (hr_le : r ≤ q + 2) (hkb_pos : 0 < k_b) (hu_pos : 0 < u_tot) {p_b q_b : ℝ} (hp_pos : 0 < p_b)
    (hp_le_div : p_b ≤ 4 * (Real.log (n : ℝ)) ^ (5 : ℕ) / ((u_tot : ℝ) / (2 : ℝ) ^ ℓ))
    (hq_eq : q_b = (r : ℝ)⁻¹ * (k_b : ℝ) * (u_tot : ℝ)⁻¹)
    (hk_lb : ((n : ℝ) ^ ((Real.log (n : ℝ)) ^ (4 : ℕ)))⁻¹ ≤ (k_b : ℝ) / (2 : ℝ) ^ ℓ)
    (hu_lb : (n : ℝ) ^ ((Real.log (n : ℝ)) ^ (4 : ℕ)) < (u_tot : ℝ) / (2 : ℝ) ^ ℓ) :
    p_b * Real.log (p_b / q_b) ≤
      (2 : ℝ) ^ q * 64 * (Real.log (n : ℝ)) ^ (10 : ℕ) /
        (n : ℝ) ^ ((Real.log (n : ℝ)) ^ (3 : ℕ)) := by
  set L : ℝ := Real.log (n : ℝ)
  set M : ℝ := (n : ℝ) ^ (L ^ (4 : ℕ))
  set M3 : ℝ := (n : ℝ) ^ (L ^ (3 : ℕ))
  have hL1 := one_lt_log_of_sixteen_le hn
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hM_pos : 0 < M := Real.rpow_pos_of_pos hn_pos _
  have hM3_pos : 0 < M3 := Real.rpow_pos_of_pos hn_pos _
  have h2l_pos : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr0
  have hk_pos : (0 : ℝ) < k_b := Nat.cast_pos.mpr hkb_pos
  have hu_rpos : (0 : ℝ) < u_tot := Nat.cast_pos.mpr hu_pos
  have hqb_pos : 0 < q_b := by rw [hq_eq]; positivity
  have hp_le_M : p_b ≤ 4 * L ^ (5 : ℕ) / M :=
    hp_le_div.trans (div_le_div_of_nonneg_left (by positivity) hM_pos hu_lb.le)
  have hq_lb : ((q : ℝ) + 2)⁻¹ * M⁻¹ / ((u_tot : ℝ) / (2 : ℝ) ^ ℓ) ≤ q_b := by
    have hr_inv : ((q : ℝ) + 2)⁻¹ ≤ (r : ℝ)⁻¹ := inv_anti₀ hr_pos (by exact_mod_cast hr_le)
    have hkb_ge : M⁻¹ * (2 : ℝ) ^ ℓ ≤ (k_b : ℝ) := (le_div_iff₀ h2l_pos).mp hk_lb
    calc ((q : ℝ) + 2)⁻¹ * M⁻¹ / ((u_tot : ℝ) / (2 : ℝ) ^ ℓ)
        = ((q : ℝ) + 2)⁻¹ * (M⁻¹ * (2 : ℝ) ^ ℓ) * (u_tot : ℝ)⁻¹ := by
          rw [div_eq_mul_inv, inv_div]; ring
      _ ≤ (r : ℝ)⁻¹ * (k_b : ℝ) * (u_tot : ℝ)⁻¹ := by gcongr
      _ = q_b := hq_eq.symm
  have hratio_le : p_b / q_b ≤ 4 * ((q : ℝ) + 2) * L ^ (5 : ℕ) * M := by
    calc p_b / q_b ≤ (4 * L ^ (5 : ℕ) / ((u_tot : ℝ) / (2 : ℝ) ^ ℓ)) /
          (((q : ℝ) + 2)⁻¹ * M⁻¹ / ((u_tot : ℝ) / (2 : ℝ) ^ ℓ)) :=
          div_le_div₀ (by positivity) hp_le_div (by positivity) hq_lb
      _ = 4 * ((q : ℝ) + 2) * L ^ (5 : ℕ) * M := by field_simp
  have hlog_ratio_le : Real.log (p_b / q_b) ≤ 4 * L ^ (5 : ℕ) * (2 : ℝ) ^ q := by
    have hlog_mono := Real.log_le_log (div_pos hp_pos hqb_pos) hratio_le
    rw [Real.log_mul (by positivity) hM_pos.ne', Real.log_mul (by positivity) (pow_ne_zero 5
      (by linarith)), Real.log_mul (by norm_num) (by positivity), Real.log_pow,
      Real.log_rpow hn_pos] at hlog_mono
    have hlog4 : Real.log 4 ≤ L ^ (5 : ℕ) :=
      (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 4 ≤ n))).trans
        (le_self_pow₀ hL1.le (by omega))
    have hlogq : Real.log ((q : ℝ) + 2) ≤ (2 : ℝ) ^ q := by
      have h1 : Real.log ((q : ℝ) + 2) ≤ (q : ℝ) + 1 := by
        linarith [Real.log_lt_sub_one_of_pos (by positivity : (0 : ℝ) < (q : ℝ) + 2) (by linarith)]
      have hq2 : q + 1 ≤ 2 ^ q := Nat.rec (by norm_num) (fun m _ ↦ by
        have := Nat.one_le_pow m 2 (by norm_num); omega) q
      exact h1.trans (by exact_mod_cast hq2)
    have h5logL := five_mul_log_log_lt_log_pow_five hn
    have h1_le_2q : (1 : ℝ) ≤ (2 : ℝ) ^ q := one_le_pow₀ (by norm_num)
    have h1_le_L5 : (1 : ℝ) ≤ L ^ (5 : ℕ) := one_le_pow₀ hL1.le
    have hL5_le : L ^ (5 : ℕ) ≤ L ^ (5 : ℕ) * (2 : ℝ) ^ q := by nlinarith
    have h2q_le : (2 : ℝ) ^ q ≤ L ^ (5 : ℕ) * (2 : ℝ) ^ q := by nlinarith
    push_cast at hlog_mono; linarith
  have hM3_le_M : M3 ≤ M := Real.rpow_le_rpow_of_exponent_le hn1
    (by calc L ^ (3 : ℕ) = L ^ (3 : ℕ) * 1 := (mul_one _).symm
      _ ≤ L ^ (3 : ℕ) * L := mul_le_mul_of_nonneg_left hL1.le (by positivity)
      _ = L ^ (4 : ℕ) := by ring)
  have h16 : (2 : ℝ) ^ q * 16 * L ^ (10 : ℕ) ≤ (2 : ℝ) ^ q * 64 * L ^ (10 : ℕ) := by
    have : 0 ≤ (2 : ℝ) ^ q * L ^ (10 : ℕ) := by positivity
    linarith
  calc p_b * Real.log (p_b / q_b)
      ≤ (4 * L ^ (5 : ℕ) / M) * (4 * L ^ (5 : ℕ) * (2 : ℝ) ^ q) := by
        by_cases hneg : Real.log (p_b / q_b) ≤ 0
        · exact (mul_nonpos_of_nonneg_of_nonpos hp_pos.le hneg).trans (by positivity)
        · exact mul_le_mul hp_le_M hlog_ratio_le (not_le.mp hneg).le (by positivity)
    _ = (2 : ℝ) ^ q * 16 * L ^ (10 : ℕ) / M := by ring
    _ ≤ (2 : ℝ) ^ q * 64 * L ^ (10 : ℕ) / M3 :=
        (div_le_div_of_nonneg_left (by positivity) hM3_pos hM3_le_M).trans
          (div_le_div_of_nonneg_right h16 hM3_pos.le)

private lemma stepConfigDist_klDiv_le {n q : ℕ} (hn : 16 ≤ n) (D : DetSemiObliviousCounter n q)
    (φ : BooleanCircuit.Formula (Fin n)) (ℓ : ℕ) (hconc : D.SatisfiesTraceConc ℓ φ)
    (i : Fin q) (tr₀ : StepTrace n i.val)
    (htr₀ : D.runTracePrefix φ i.val (Nat.le_of_lt i.isLt) tr₀ ≠ 0)
    (hy0 : concRegimeIndicator n ℓ (D.policy.unseenTotalCard i (configPrefix tr₀)) = false) :
    klDiv (stepConfigDist D φ i tr₀).toMeasure (auxStepConfigPMF D i (configPrefix tr₀)).toMeasure ≤
      ENNReal.ofReal (Real.log (3 * ((q : ℝ) + 2)) +
        (2 : ℝ) ^ (2 * q) * 64 * (Real.log (n : ℝ)) ^ (10 : ℕ) /
          (n : ℝ) ^ ((Real.log (n : ℝ)) ^ (3 : ℕ))) := by
  classical
  set c_prev := configPrefix tr₀
  set Q := auxStepConfigPMF D i c_prev
  set p := stepConfigDist D φ i tr₀
  set R_sel := selectedRootSet c_prev (D.policy.KChoice i c_prev)
  set u_tot := D.policy.unseenTotalCard i c_prev
  set k := D.policy.kChoice i c_prev
  have hU_mem := stepUnseenSet_disjoint_seenSet D φ i tr₀ htr₀
  have hU_card : (D.stepUnseenSet i tr₀).card = u_tot := by
    rw [DetSemiObliviousCounter.stepUnseenSet_def,
      show u_tot = ∑ b : Fin i.val → Bool, k b from D.policy.unseenTotalCard_def i c_prev]
    exact card_of_mem_candidateUnseenFamily
      (DetSemiObliviousCounter.stepUnseenSet_def D i tr₀ ▸ hU_mem)
  have hU_atom_card : ∀ b : Fin i.val → Bool, (D.stepUnseenSet i tr₀ ∩ atom tr₀.1 b).card = k b :=
    fun b ↦ DetSemiObliviousCounter.stepUnseenSet_def D i tr₀ ▸
      (mem_candidateUnseenFamily_iff.mp hU_mem).2 b
  have hconc' := (DetSemiObliviousCounter.satisfiesTraceConc_def D ℓ φ ▸ hconc) i tr₀ htr₀
  have hr_le : R_sel.card + 2 ≤ q + 2 :=
    Nat.add_le_add_right ((card_selectedRootSet_le _ _).trans (Nat.le_of_lt i.isLt)) 2
  have hlog3q_nn : 0 ≤ Real.log (3 * ((q : ℝ) + 2)) := Real.log_nonneg (by linarith)
  have htail_nn : 0 ≤ (2 : ℝ) ^ (2 * q) * 64 * (Real.log (n : ℝ)) ^ (10 : ℕ) /
      (n : ℝ) ^ ((Real.log (n : ℝ)) ^ (3 : ℕ)) := by
    have := (one_lt_log_of_sixteen_le hn).le; positivity
  have hzero_case : (∀ b : Fin i.val → Bool, p (.unseenAtom b) = 0) →
      klDiv p.toMeasure Q.toMeasure ≤ ENNReal.ofReal (Real.log (3 * ((q : ℝ) + 2)) +
        (2 : ℝ) ^ (2 * q) * 64 * (Real.log (n : ℝ)) ^ (10 : ℕ) /
          (n : ℝ) ^ ((Real.log (n : ℝ)) ^ (3 : ℕ))) := fun hp0 ↦
    (stepConfigDist_klDiv_le_of_zero_unseen D φ i tr₀ htr₀ hp0).trans
      (ENNReal.ofReal_le_ofReal (by linarith))
  have hsum1 : ∑ z : StepConfig i.val, (p z).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun z _ ↦ PMF.apply_ne_top p z),
      (tsum_fintype _).symm.trans p.tsum_coe, ENNReal.toReal_one]
  by_cases hu0 : u_tot = 0
  · refine hzero_case fun b ↦ ?_
    have hU_empty : D.stepUnseenSet i tr₀ = ∅ := Finset.card_eq_zero.mp (hU_card.trans hu0)
    rw [stepConfigDist_unseenAtom_card D φ i tr₀ htr₀ b]; split_ifs <;> simp [hU_empty]
  · have hy_out : (u_tot : ℝ) / (2 : ℝ) ^ ℓ < ((n : ℝ) ^ ((Real.log (n : ℝ)) ^ (4 : ℕ)))⁻¹ ∨
        (n : ℝ) ^ ((Real.log (n : ℝ)) ^ (4 : ℕ)) < (u_tot : ℝ) / (2 : ℝ) ^ ℓ := by
      have hf : ¬ (((n : ℝ) ^ ((Real.log (n : ℝ)) ^ (4 : ℕ)))⁻¹ ≤ (u_tot : ℝ) / (2 : ℝ) ^ ℓ ∧
          (u_tot : ℝ) / (2 : ℝ) ^ ℓ ≤ (n : ℝ) ^ ((Real.log (n : ℝ)) ^ (4 : ℕ))) := fun h ↦ by
        rw [concRegimeIndicator_eq_true_iff.mpr h] at hy0; exact Bool.noConfusion hy0
      rwa [not_and_or, not_le, not_le] at hf
    have hU_exp : expectedCount (D.stepUnseenSet i tr₀) ℓ = (u_tot : ℝ) / (2 : ℝ) ^ ℓ := by
      rw [expectedCount_def, hU_card]
    rcases hy_out with hsmall | hlarge
    · refine hzero_case fun b ↦ ?_
      have hU_sol0 := (satisfiesSetConc_def φ ℓ (D.stepUnseenSet i tr₀) ▸ hconc'.1).1
        (hU_exp ▸ hsmall)
      have h0 : ((D.stepUnseenSet i tr₀ ∩ atom tr₀.1 b) ∩ sol φ).card = 0 :=
        Nat.eq_zero_of_le_zero (hU_sol0 ▸ Finset.card_le_card
          (Finset.inter_subset_inter_right Finset.inter_subset_left))
      rw [stepConfigDist_unseenAtom_card D φ i tr₀ htr₀ b, h0]; split_ifs <;> simp
    · have hU_sol_lb : (1 / 2 : ℝ) * ((u_tot : ℝ) / (2 : ℝ) ^ ℓ) ≤
          ((D.stepUnseenSet i tr₀ ∩ sol φ).card : ℝ) :=
        hU_exp ▸ ((satisfiesSetConc_def φ ℓ (D.stepUnseenSet i tr₀) ▸ hconc'.1).2.1
          (hU_exp ▸ ((log_pow_five_lt_rpow_log_pow_four hn).trans hlarge).le)).1
      have hA_sol_ge_U : ((D.stepUnseenSet i tr₀ ∩ sol φ).card : ℝ) ≤
          ((D.stepQuerySet i tr₀ ∩ sol φ).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card
        (Finset.inter_subset_inter_right (DetSemiObliviousCounter.stepQuerySet_def D i tr₀ ▸
          Finset.subset_union_right)))
      have hden_pos : 0 < (1 / 2 : ℝ) * ((u_tot : ℝ) / (2 : ℝ) ^ ℓ) :=
        mul_pos (by norm_num) (lt_trans (Real.rpow_pos_of_pos (by positivity) _) hlarge)
      have hA_sol_ne : (D.stepQuerySet i tr₀ ∩ sol φ).Nonempty := Finset.card_pos.mp
        (by exact_mod_cast (by linarith : (0 : ℝ) < ((D.stepQuerySet i tr₀ ∩ sol φ).card : ℝ)))
      have hkb_zero_imp : ∀ b : Fin i.val → Bool, k b = 0 → p (.unseenAtom b) = 0 := fun b hkb ↦ by
        rw [stepConfigDist_unseenAtom_card D φ i tr₀ htr₀ b, ite_eq_left hA_sol_ne]
        simp [Finset.card_eq_zero.mp ((hU_atom_card b).trans hkb)]
      have hsupp : p.support ⊆ Q.support := fun z hz ↦ by
        rw [PMF.mem_support_iff] at hz ⊢
        cases z with
        | bot =>
          rw [auxStepConfigPMF_apply_bot, ite_eq_right hu0]
          exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
        | seen j =>
          rw [auxStepConfigPMF_apply_seen D i c_prev j
            (stepConfigDist_support_seen D φ i tr₀ htr₀ j hz), ite_eq_right hu0]
          exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
        | unseenAtom b =>
          rw [auxStepConfigPMF_apply_unseenAtom D i c_prev hu0 b]
          exact mul_ne_zero (mul_ne_zero (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
            (Nat.cast_ne_zero.mpr fun h0 ↦ hz (hkb_zero_imp b h0)))
            (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
      refine klDiv_pmf_le_ofReal_of_sum_le hsupp ?_
      have hQ_unseen_eq : ∀ b : Fin i.val → Bool, (Q (.unseenAtom b)).toReal =
          (((R_sel.card + 2 : ℕ) : ℝ)⁻¹ * (k b : ℝ) * (u_tot : ℝ)⁻¹) := fun b ↦ by
        rw [show Q (.unseenAtom b) = auxStepConfigPMF D i c_prev (.unseenAtom b) from rfl,
          auxStepConfigPMF_apply_unseenAtom D i c_prev hu0 b, ENNReal.toReal_mul,
          ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_natCast,
          ENNReal.toReal_natCast]; rfl
      have hp_unseen_ub_div : ∀ b : Fin i.val → Bool, (p (.unseenAtom b)).toReal ≤
          2 * (((D.stepUnseenSet i tr₀ ∩ atom tr₀.1 b) ∩ sol φ).card : ℝ) /
            ((u_tot : ℝ) / (2 : ℝ) ^ ℓ) := fun b ↦ by
        rw [show p (.unseenAtom b) = stepConfigDist D φ i tr₀ (.unseenAtom b) from rfl,
          stepConfigDist_unseenAtom_card D φ i tr₀ htr₀ b, ite_eq_left hA_sol_ne,
          ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
        calc (((D.stepUnseenSet i tr₀ ∩ atom tr₀.1 b) ∩ sol φ).card : ℝ) *
              (((D.stepQuerySet i tr₀ ∩ sol φ).card : ℝ))⁻¹
            = (((D.stepUnseenSet i tr₀ ∩ atom tr₀.1 b) ∩ sol φ).card : ℝ) /
                ((D.stepQuerySet i tr₀ ∩ sol φ).card : ℝ) := (div_eq_mul_inv _ _).symm
          _ ≤ (((D.stepUnseenSet i tr₀ ∩ atom tr₀.1 b) ∩ sol φ).card : ℝ) /
                ((1 / 2 : ℝ) * ((u_tot : ℝ) / (2 : ℝ) ^ ℓ)) :=
              div_le_div_of_nonneg_left (by positivity) hden_pos (le_trans hU_sol_lb hA_sol_ge_U)
          _ = 2 * (((D.stepUnseenSet i tr₀ ∩ atom tr₀.1 b) ∩ sol φ).card : ℝ) /
                ((u_tot : ℝ) / (2 : ℝ) ^ ℓ) := by ring
      let isGood : StepConfig i.val → Prop := fun z ↦ match z with
        | .bot => True | .seen _ => True
        | .unseenAtom b => (Real.log (n : ℝ)) ^ (5 : ℕ) ≤ (k b : ℝ) / (2 : ℝ) ^ ℓ
      have hgood_bound : ∀ z : StepConfig i.val, isGood z →
          (p z).toReal * Real.log ((p z).toReal / (Q z).toReal) ≤
            (p z).toReal * Real.log (3 * ((q : ℝ) + 2)) := fun z hz_good ↦ by
        by_cases hpz : p z = 0
        · simp [hpz]
        · have hratio : (p z).toReal / (Q z).toReal ≤ 3 * ((q : ℝ) + 2) := by
            cases z with
            | bot =>
              exact kl_bot_seen_ratio_le (q := q) (r := R_sel.card + 2) (by
                change (((R_sel.card + 2 : ℕ) : ℝ)⁻¹) ≤ (auxStepConfigPMF D i c_prev .bot).toReal
                rw [auxStepConfigPMF_apply_bot, ite_eq_right hu0, ENNReal.toReal_inv,
                  ENNReal.toReal_natCast]) (Nat.succ_pos _) hr_le
            | seen j =>
              exact kl_bot_seen_ratio_le (q := q) (r := R_sel.card + 2) (by
                change (((R_sel.card + 2 : ℕ) : ℝ)⁻¹) ≤
                  (auxStepConfigPMF D i c_prev (.seen j)).toReal
                rw [auxStepConfigPMF_apply_seen D i c_prev j
                    (stepConfigDist_support_seen D φ i tr₀ htr₀ j hpz),
                  ite_eq_right hu0, ENNReal.toReal_inv, ENNReal.toReal_natCast]) (Nat.succ_pos _)
                hr_le
            | unseenAtom b =>
              dsimp only [isGood] at hz_good
              have hkb_pos : (0 : ℝ) < (k b : ℝ) :=
                Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h0 ↦ hpz (hkb_zero_imp b h0))
              have hu_pos : (0 : ℝ) < (u_tot : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hu0)
              have h2l_pos : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
              have hcb := ((satisfiesSetConc_def φ ℓ _ ▸ hconc'.2 b).2.1
                (by rwa [expectedCount_def, hU_atom_card b])).2
              rw [expectedCount_def, hU_atom_card b] at hcb
              have hp_le3 : (p (.unseenAtom b)).toReal ≤ 3 * ((k b : ℝ) / (u_tot : ℝ)) :=
                (hp_unseen_ub_div b).trans <| (div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hcb (by norm_num)) (by positivity)).trans_eq
                  (by field_simp)
              rw [hQ_unseen_eq b]
              have hr_real : ((R_sel.card + 2 : ℕ) : ℝ) ≤ (q : ℝ) + 2 := by exact_mod_cast hr_le
              calc (p (.unseenAtom b)).toReal /
                    (((R_sel.card + 2 : ℕ) : ℝ)⁻¹ * (k b : ℝ) * (u_tot : ℝ)⁻¹)
                  ≤ (3 * ((k b : ℝ) / (u_tot : ℝ))) /
                      (((R_sel.card + 2 : ℕ) : ℝ)⁻¹ * (k b : ℝ) * (u_tot : ℝ)⁻¹) := by gcongr
                _ = 3 * ((R_sel.card + 2 : ℕ) : ℝ) := by field_simp
                _ ≤ 3 * ((q : ℝ) + 2) := by linarith
          exact kl_term_le_log_three_add_two (ENNReal.toReal_pos hpz (PMF.apply_ne_top p z))
            (ENNReal.toReal_pos ((PMF.mem_support_iff Q z).mp
              (hsupp ((PMF.mem_support_iff p z).mpr hpz))) (PMF.apply_ne_top Q z)) hratio
      have hbad_bound : ∀ b : Fin i.val → Bool, ¬ isGood (.unseenAtom b) →
          (p (.unseenAtom b)).toReal *
              Real.log ((p (.unseenAtom b)).toReal / (Q (.unseenAtom b)).toReal) ≤
            (2 : ℝ) ^ q * 64 * (Real.log (n : ℝ)) ^ (10 : ℕ) /
              (n : ℝ) ^ ((Real.log (n : ℝ)) ^ (3 : ℕ)) := fun b hnot ↦ by
        dsimp only [isGood] at hnot; rw [not_le] at hnot
        have hLnn : 0 ≤ Real.log (n : ℝ) := (one_lt_log_of_sixteen_le hn).le.trans' zero_le_one
        by_cases hlt_low : (k b : ℝ) / (2 : ℝ) ^ ℓ < ((n : ℝ) ^ ((Real.log (n : ℝ)) ^ (4 : ℕ)))⁻¹
        · have hcb := (satisfiesSetConc_def φ ℓ _ ▸ hconc'.2 b).1
            (by rwa [expectedCount_def, hU_atom_card b])
          have h0 : p (.unseenAtom b) = 0 := by
            rw [show p (.unseenAtom b) = stepConfigDist D φ i tr₀ (.unseenAtom b) from rfl,
              stepConfigDist_unseenAtom_card D φ i tr₀ htr₀ b, ite_eq_left hA_sol_ne, hcb]; simp
          simp only [h0, ENNReal.toReal_zero, zero_mul]; positivity
        · push Not at hlt_low
          by_cases hpz : p (.unseenAtom b) = 0
          · simp only [hpz, ENNReal.toReal_zero, zero_mul]; positivity
          · have hcb3 := (satisfiesSetConc_def φ ℓ _ ▸ hconc'.2 b).2.2
              (by rw [expectedCount_def, hU_atom_card b]; exact hnot.le)
            have hp_div : (p (.unseenAtom b)).toReal ≤
                4 * (Real.log (n : ℝ)) ^ (5 : ℕ) / ((u_tot : ℝ) / (2 : ℝ) ^ ℓ) :=
              (hp_unseen_ub_div b).trans <| (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hcb3 (by norm_num)) (by positivity)).trans_eq (by ring)
            exact bad_atom_kl_term_le hn (Nat.succ_pos _) hr_le
              (Nat.pos_of_ne_zero fun h0 ↦ hpz (hkb_zero_imp b h0)) (Nat.pos_of_ne_zero hu0)
              (ENNReal.toReal_pos hpz (PMF.apply_ne_top p _)) hp_div (hQ_unseen_eq b)
              hlt_low hlarge
      let T : ℝ := (2 : ℝ) ^ q * 64 * (Real.log (n : ℝ)) ^ (10 : ℕ) /
        (n : ℝ) ^ ((Real.log (n : ℝ)) ^ (3 : ℕ))
      let tailFn : StepConfig i.val → ℝ := fun z ↦ match z with
        | .bot => 0 | .seen _ => 0 | .unseenAtom b => if isGood (.unseenAtom b) then 0 else T
      have hterm_all : ∀ z : StepConfig i.val,
          (p z).toReal * Real.log ((p z).toReal / (Q z).toReal) ≤
            (p z).toReal * Real.log (3 * ((q : ℝ) + 2)) + tailFn z := fun z ↦ by
        cases z with
        | bot => exact (hgood_bound .bot trivial).trans_eq (add_zero _).symm
        | seen j => exact (hgood_bound (.seen j) trivial).trans_eq (add_zero _).symm
        | unseenAtom b =>
          dsimp only [tailFn]; by_cases hg : isGood (.unseenAtom b)
          · rw [ite_eq_left hg, add_zero]; exact hgood_bound (.unseenAtom b) hg
          · rw [ite_eq_right hg]
            have h1 : 0 ≤ (p (.unseenAtom b)).toReal * Real.log (3 * ((q : ℝ) + 2)) :=
              mul_nonneg ENNReal.toReal_nonneg hlog3q_nn
            linarith [hbad_bound b hg]
      have hsum_bad : (∑ z : StepConfig i.val, tailFn z) ≤
          (2 : ℝ) ^ (2 * q) * 64 * (Real.log (n : ℝ)) ^ (10 : ℕ) /
            (n : ℝ) ^ ((Real.log (n : ℝ)) ^ (3 : ℕ)) := by
        rw [sum_stepConfig tailFn]; simp only [tailFn, Finset.sum_const_zero, zero_add]
        have hT_nn : 0 ≤ T := by have := (one_lt_log_of_sixteen_le hn).le; positivity
        calc (∑ b : Fin i.val → Bool, if isGood (.unseenAtom b) then (0 : ℝ) else T)
            ≤ ∑ _b : Fin i.val → Bool, T := Finset.sum_le_sum fun b _ ↦ by
              split_ifs <;> [exact hT_nn; exact le_rfl]
          _ = (2 : ℝ) ^ i.val * T := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
                Fintype.card_bool, nsmul_eq_mul]; push_cast; rfl
          _ ≤ (2 : ℝ) ^ q * T := mul_le_mul_of_nonneg_right
              (pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt i.isLt)) hT_nn
          _ = (2 : ℝ) ^ (2 * q) * 64 * (Real.log (n : ℝ)) ^ (10 : ℕ) /
                (n : ℝ) ^ ((Real.log (n : ℝ)) ^ (3 : ℕ)) := by
              dsimp only [T]; rw [two_mul, pow_add]; ring
      calc ∑ z : StepConfig i.val, (p z).toReal * Real.log ((p z).toReal / (Q z).toReal)
          ≤ ∑ z : StepConfig i.val, ((p z).toReal * Real.log (3 * ((q : ℝ) + 2)) + tailFn z) :=
            Finset.sum_le_sum fun z _ ↦ hterm_all z
        _ = (∑ z : StepConfig i.val, (p z).toReal) * Real.log (3 * ((q : ℝ) + 2)) +
              ∑ z : StepConfig i.val, tailFn z := by rw [Finset.sum_add_distrib, ← Finset.sum_mul]
        _ ≤ Real.log (3 * ((q : ℝ) + 2)) + (2 : ℝ) ^ (2 * q) * 64 *
              (Real.log (n : ℝ)) ^ (10 : ℕ) / (n : ℝ) ^ ((Real.log (n : ℝ)) ^ (3 : ℕ)) := by
            rw [hsum1, one_mul]; exact add_le_add le_rfl hsum_bad

/-- **Lemma 3.6, Part 3**: conditioned on a non-null fiber
$w = (\mathrm{false}, (y_0, z_0), \dots, (y_{i-1}, z_{i-1}))$ where $y_j = \mathrm{false}$ for all
$j \le i$,
$$I(X; Z_i \mid W = w) \le \log(3(q + 2)) + \frac{2^{2q} \cdot 64 (\log n)^{10}}{n^{(\log n)^3}}.$$
-/
theorem fiber_mutualInfo_le_of_forall_regimeInd_false {n q : ℕ} (hn : 16 ≤ n)
    {L : Finset ℕ} (hL : L.Nonempty) (D : DetSemiObliviousCounter n q)
    {φ : ℕ → BooleanCircuit.Formula (Fin n)}
    (hconc : ∀ ℓ ∈ L, D.SatisfiesTraceConc ℓ (φ ℓ)) (i : Fin q)
    (w : Bool × ((t : Fin i.val) → Bool × StepConfig t.val))
    (hw : ((levelTracePMF L hL D φ).toMeasure.map
        fun ω ↦ (regimeIndRV n D i ω, augPrefixRV n D i ω)) {w} ≠ 0)
    (hfalse : w.1 = false ∧ ∀ t : Fin i.val, (w.2 t).1 = false) :
    let P := (levelTracePMF L hL D φ).toMeasure
    let W := fun ω : ↥L × StepTrace n q ↦ (regimeIndRV n D i ω, augPrefixRV n D i ω)
    let ρ_w := fiberJointMeasure levelRV (stepConfigRV i) W P
      measurable_levelRV.aemeasurable (measurable_stepConfigRV i).aemeasurable
      ((measurable_regimeIndRV n D i).prodMk (measurable_augPrefixRV n D i)).aemeasurable w hw
    (mutualInfo ρ_w).toReal ≤
      Real.log (3 * ((q : ℝ) + 2)) +
        (2 : ℝ) ^ (2 * q) * 64 * (Real.log (n : ℝ)) ^ (10 : ℕ) /
          (n : ℝ) ^ ((Real.log (n : ℝ)) ^ (3 : ℕ)) := by
  classical
  let ρ_w := stepFiberJoint hL D φ i w hw
  have : IsProbabilityMeasure ρ_w := instIsProbStepFiberJoint hL D φ i w hw
  dsimp only; rw [← stepFiberJoint_def hL D φ i w hw]
  let c_prev : (t : Fin i.val) → StepConfig t.val := fun t ↦ (w.2 t).2
  have hB0 : 0 ≤ Real.log (3 * ((q : ℝ) + 2)) + (2 : ℝ) ^ (2 * q) * 64 *
      (Real.log (n : ℝ)) ^ (10 : ℕ) / (n : ℝ) ^ ((Real.log (n : ℝ)) ^ (3 : ℕ)) := by
    have h1 := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 3 * ((q : ℝ) + 2))
    have h2 := (one_lt_log_of_sixteen_le hn).le; positivity
  refine mutualInfo_toReal_le_of_forall_klDiv_le ρ_w (auxStepConfigPMF D i c_prev) hB0 fun ℓ hℓ ↦ ?_
  let S := @Finset.filter (StepTrace n i.val)
    (fun tr₀ ↦ prefixMatchesFiber L D i ℓ w tr₀ ∧
      D.runTracePrefix (φ ℓ.val) i.val (Nat.le_of_lt i.isLt) tr₀ ≠ 0)
    (Classical.decPred _) Finset.univ
  let α : StepTrace n i.val → ℝ≥0∞ :=
    fun tr₀ ↦ D.runTracePrefix (φ ℓ.val) i.val (Nat.le_of_lt i.isLt) tr₀
  let M : ℝ≥0∞ := ∑ tr₀ ∈ S, α tr₀
  obtain ⟨hM0, hMtop, hmix⟩ := condFiberPMF_toMeasure_eq_sum_stepConfigDist hL D φ i w hw ℓ hℓ
  rw [hmix]
  have hwt_sum : ∑ tr₀ ∈ S, α tr₀ * M⁻¹ = 1 := by
    rw [← Finset.sum_mul]; exact ENNReal.mul_inv_cancel hM0 hMtop
  refine klDiv_mix_le_of_forall_le S (fun tr₀ ↦ α tr₀ * M⁻¹) hwt_sum
    (fun tr₀ ↦ (stepConfigDist D (φ ℓ.val) i tr₀).toMeasure) (auxStepConfigPMF D i c_prev).toMeasure
    fun tr₀ htr₀ _ ↦ ?_
  have hmem := (@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ tr₀).mp htr₀
  have hc_eq : configPrefix tr₀ = c_prev := prefixMatchesFiber_configPrefix_eq hmem.2.1
  have hy0 :
      concRegimeIndicator n ℓ.val (D.policy.unseenTotalCard i (configPrefix tr₀)) = false := by
    rw [hc_eq, prefixMatchesFiber_regimeInd_eq hmem.2.1, hfalse.1]
  have hkl :=
    stepConfigDist_klDiv_le hn D (φ ℓ.val) ℓ.val (hconc ℓ.val ℓ.2) i tr₀ hmem.2.2 hy0
  rwa [hc_eq] at hkl

end Lemma36Part3

/-! ### 2. Overall Mutual Information Bound (Lemma 3.5) -/

section Lemma35

/-- **Lemma 3.5**: for $n \ge 16$ and a deterministic
semi-oblivious $q$-query counter `D` satisfying `SatisfiesTraceConc` at every level $\ell \in L$,
$$I(X; (Y_0, Z_0), \dots, (Y_{q-1}, Z_{q-1})) \le q \left(6 \log\log n + 6 + \log 2 +
\log(3(q + 2)) + \frac{2^{2q} \cdot 64 (\log n)^{10}}{n^{(\log n)^3}}\right).$$ -/
theorem mutualInfo_augTraceRV_le {n q : ℕ} (hn : 16 ≤ n) {L : Finset ℕ} (hL : L.Nonempty)
    (D : DetSemiObliviousCounter n q) {φ : ℕ → BooleanCircuit.Formula (Fin n)}
    (hconc : ∀ ℓ ∈ L, D.SatisfiesTraceConc ℓ (φ ℓ)) :
    let P := (levelTracePMF L hL D φ).toMeasure
    (mutualInfoRV levelRV (augTraceRV n D) P).toReal ≤
      (q : ℝ) * (6 * Real.log (Real.log (n : ℝ)) + 6 + Real.log 2 +
        Real.log (3 * ((q : ℝ) + 2)) +
        (2 : ℝ) ^ (2 * q) * 64 * (Real.log (n : ℝ)) ^ (10 : ℕ) /
          (n : ℝ) ^ ((Real.log (n : ℝ)) ^ (3 : ℕ))) := by
  classical
  intro P
  have hchain := mutualInfoRV_chainRule_fin (U := levelRV (n := n) (q := q) (L := L))
    (W := fun i ω ↦ augTraceRV n D ω i) (P := P) measurable_levelRV.aemeasurable fun i ↦
      (measurable_of_levelTrace _).aemeasurable
  rw [show (fun ω i ↦ augTraceRV (L := L) n D ω i) = augTraceRV n D from rfl] at hchain
  rw [hchain]
  set B1 : ℝ := 6 * Real.log (Real.log (n : ℝ)) + 6
  set B3 : ℝ := Real.log (3 * ((q : ℝ) + 2)) + (2 : ℝ) ^ (2 * q) * 64 *
    (Real.log (n : ℝ)) ^ (10 : ℕ) / (n : ℝ) ^ ((Real.log (n : ℝ)) ^ (3 : ℕ))
  have hB1_nn : 0 ≤ B1 := by have := (Real.log_pos (one_lt_log_of_sixteen_le hn)).le; positivity
  have hB3_nn : 0 ≤ B3 := by
    have h1 := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 3 * ((q : ℝ) + 2))
    have h2 := (one_lt_log_of_sixteen_le hn).le; positivity
  have hstep : ∀ i : Fin q,
      condMutualInfoRVReal levelRV (fun ω ↦ augTraceRV (L := L) n D ω i)
        (fun ω (t : Fin i.val) ↦ augTraceRV n D ω ⟨t.val, lt_trans t.isLt i.isLt⟩) P ≤
      B1 + Real.log 2 + B3 := fun i ↦ by
    have hpair := condMutualInfoRVReal_pair_eq_add
      (U := levelRV (n := n) (q := q) (L := L)) (V₁ := regimeIndRV n D i)
      (V₂ := stepConfigRV i) (W := augPrefixRV n D i) (P := P)
      measurable_levelRV.aemeasurable (measurable_regimeIndRV n D i).aemeasurable
      (measurable_stepConfigRV i).aemeasurable (measurable_augPrefixRV n D i).aemeasurable
    rw [show (fun ω (t : Fin i.val) ↦ augTraceRV (L := L) n D ω
          ⟨t.val, lt_trans t.isLt i.isLt⟩) = augPrefixRV n D i from
          funext fun ω ↦ funext fun t ↦ (augPrefixRV_apply n D i ω t).symm,
      show (fun ω ↦ augTraceRV (L := L) n D ω i) =
          fun ω ↦ (regimeIndRV n D i ω, stepConfigRV i ω) from
          funext fun ω ↦ augTraceRV_apply n D ω i,
      hpair]
    have hpart2 := condMutualInfo_regimeInd_le hL D φ i
    let W : ↥L × StepTrace n q → Bool × ((t : Fin i.val) → Bool × StepConfig t.val) :=
      fun ω ↦ (regimeIndRV n D i ω, augPrefixRV n D i ω)
    have hW_meas : Measurable W :=
      (measurable_regimeIndRV n D i).prodMk (measurable_augPrefixRV n D i)
    let e2 : (StepConfig i.val × (Bool × ((t : Fin i.val) → Bool × StepConfig t.val))) ≃ᵐ
        (StepConfig i.val × (((t : Fin i.val) → Bool × StepConfig t.val) × Bool)) :=
      (MeasurableEquiv.refl _).prodCongr MeasurableEquiv.prodComm
    have heq_cond : condMutualInfoRVReal levelRV (stepConfigRV i)
        (fun ω ↦ (augPrefixRV n D i ω, regimeIndRV n D i ω)) P =
        condMutualInfoRVReal levelRV (stepConfigRV i) W P := by
      rw [condMutualInfoRVReal_eq_cond_sub measurable_levelRV.aemeasurable
        (measurable_stepConfigRV i).aemeasurable
        ((measurable_augPrefixRV n D i).prodMk (measurable_regimeIndRV n D i)).aemeasurable,
        condMutualInfoRVReal_eq_cond_sub measurable_levelRV.aemeasurable
        (measurable_stepConfigRV i).aemeasurable hW_meas.aemeasurable]
      have hce1 : condEntropyRVReal levelRV
          (fun ω ↦ (augPrefixRV n D i ω, regimeIndRV n D i ω)) P =
          condEntropyRVReal levelRV W P := by
        change condEntropyRVReal levelRV (MeasurableEquiv.prodComm ∘ W) P = _
        exact condEntropyRVReal_comp_equiv_right MeasurableEquiv.prodComm
          measurable_levelRV.aemeasurable hW_meas.aemeasurable
      have hce2 : condEntropyRVReal levelRV
          (fun ω ↦ (stepConfigRV i ω, (augPrefixRV n D i ω, regimeIndRV n D i ω))) P =
          condEntropyRVReal levelRV (fun ω ↦ (stepConfigRV i ω, W ω)) P := by
        change condEntropyRVReal levelRV (e2 ∘ fun ω ↦ (stepConfigRV i ω, W ω)) P = _
        exact condEntropyRVReal_comp_equiv_right e2 measurable_levelRV.aemeasurable
          ((measurable_stepConfigRV i).aemeasurable.prodMk hW_meas.aemeasurable)
      rw [hce1, hce2]
    have hpart13 : condMutualInfoRVReal levelRV (stepConfigRV i)
        (fun ω ↦ (augPrefixRV n D i ω, regimeIndRV n D i ω)) P ≤ B1 + B3 := by
      rw [heq_cond]
      refine condMutualInfoRVReal_le_of_forall_fiber_le measurable_levelRV.aemeasurable
        (measurable_stepConfigRV i).aemeasurable hW_meas.aemeasurable (add_nonneg hB1_nn hB3_nn)
        fun w hw ↦ ?_
      by_cases htrue : w.1 = true ∨ ∃ t : Fin i.val, (w.2 t).1 = true
      · exact (fiber_mutualInfo_le_of_exists_regimeInd_true hn hL D i w hw htrue).trans
          (le_add_of_nonneg_right hB3_nn)
      · push Not at htrue
        exact (fiber_mutualInfo_le_of_forall_regimeInd_false hn hL D hconc i w hw
          ⟨Bool.eq_false_iff.mpr htrue.1, fun t ↦ Bool.eq_false_iff.mpr (htrue.2 t)⟩).trans
          (le_add_of_nonneg_left hB1_nn)
    linarith
  calc ∑ i : Fin q,
        condMutualInfoRVReal levelRV (fun ω ↦ augTraceRV (L := L) n D ω i)
          (fun ω (t : Fin i.val) ↦ augTraceRV n D ω ⟨t.val, lt_trans t.isLt i.isLt⟩) P
      ≤ ∑ _i : Fin q, (B1 + Real.log 2 + B3) := Finset.sum_le_sum fun i _ ↦ hstep i
    _ = (q : ℝ) * (B1 + Real.log 2 + B3) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = (q : ℝ) * (6 * Real.log (Real.log (n : ℝ)) + 6 + Real.log 2 +
          Real.log (3 * ((q : ℝ) + 2)) +
          (2 : ℝ) ^ (2 * q) * 64 * (Real.log (n : ℝ)) ^ (10 : ℕ) /
            (n : ℝ) ^ ((Real.log (n : ℝ)) ^ (3 : ℕ))) := by dsimp only [B1, B3]; ring

/-- **Lemma 3.5** (configuration-tuple form, `\label{lem:bound-mutual-inf-overall}` +
`\label{eq:data3}`):
$$I(X; Z_0, \dots, Z_{q-1}) \le q \left(6 \log\log n + 6 + \log 2 +
\log(3(q + 2)) + \frac{2^{2q} \cdot 64 (\log n)^{10}}{n^{(\log n)^3}}\right).$$ -/
theorem mutualInfo_configTupleRV_le {n q : ℕ} (hn : 16 ≤ n) {L : Finset ℕ} (hL : L.Nonempty)
    (D : DetSemiObliviousCounter n q) {φ : ℕ → BooleanCircuit.Formula (Fin n)}
    (hconc : ∀ ℓ ∈ L, D.SatisfiesTraceConc ℓ (φ ℓ)) :
    let P := (levelTracePMF L hL D φ).toMeasure
    (mutualInfoRV levelRV configTupleRV P).toReal ≤
      (q : ℝ) * (6 * Real.log (Real.log (n : ℝ)) + 6 + Real.log 2 +
        Real.log (3 * ((q : ℝ) + 2)) +
        (2 : ℝ) ^ (2 * q) * 64 * (Real.log (n : ℝ)) ^ (10 : ℕ) /
          (n : ℝ) ^ ((Real.log (n : ℝ)) ^ (3 : ℕ))) :=
  (mutualInfoRV_configTupleRV_le_augTraceRV hL D φ).trans (mutualInfo_augTraceRV_le hn hL D hconc)

end Lemma35

end Papers.arxiv_2306_10281

end
