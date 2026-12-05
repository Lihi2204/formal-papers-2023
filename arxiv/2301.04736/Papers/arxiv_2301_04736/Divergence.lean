module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiajie Zheng, "Twisted recurrence for
   dynamical systems with exponential decay of correlations", arXiv:2301.04736,
   https://arxiv.org/abs/2301.04736. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.EReal.Basic
public import Papers.arxiv_2301_04736.Defs

import PaperLib.Probability.BorelCantelli.FatouSet
import PaperLib.Probability.Independence.BorelCantelli
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Real
import Papers.arxiv_2301_04736.Convergence

/-!
# Divergence Case for Twisted Recurrence with Exponential Decay of Correlations

Formalization of Section 4 (the divergence case) of Jiajie Zheng's paper
*"Twisted recurrence for dynamical systems with exponential decay of correlations"*
(`arXiv:2301.04736`), on the unit interval `I := Set.Icc (0 : ℝ) 1` under standard Lean axioms.

## Main declarations

- **Pairwise correlation bound**: `exists_measureReal_twistedRecurrenceEvent_inter_le`.
- **Chung–Erdős union inequality**: `chungErdos_union_le`.
- **Full-measure divergence theorem**: `measure_twistedRecurrenceSet_eq_one_of_lipschitz_monotone`.

## Source correspondence

- `main.tex`:
  - Section 4 (`lemma6` and unnumbered Chung–Erdős lemma):
    `exists_measureReal_twistedRecurrenceEvent_inter_le`, `chungErdos_union_le`.
  - Section 2 (`lemm1`, divergence part) & Section 4 (proof of `thm2` for monotone Lipschitz
    twists): `measure_twistedRecurrenceSet_eq_one_of_lipschitz_monotone`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2301_04736

/-! ### Pairwise Quasi-Independence Estimate for Twisted Recurrence Events -/

section PairwiseEstimate

private def dyadicPart (ℓ : ℕ) (h : Fin ℓ) : Set I :=
  if (h : ℕ) + 1 < ℓ then {x : I | (h : ℝ) / ℓ ≤ x ∧ (x : ℝ) < ((h : ℝ) + 1) / ℓ}
  else {x : I | (h : ℝ) / ℓ ≤ x ∧ (x : ℝ) ≤ 1}

private noncomputable def dyadicMidpoint {ℓ : ℕ} (hℓ : 0 < ℓ) (h : Fin ℓ) : I :=
  ⟨((h : ℝ) + 1 / 2) / ℓ, by positivity, by
    have hℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ
    refine div_le_one_of_le₀ ?_ hℓ_pos.le
    have hlt : ((h : ℕ) + 1 : ℝ) ≤ ℓ := by exact_mod_cast h.isLt
    linarith⟩

private lemma measurableSet_dyadicPart (ℓ : ℕ) (h : Fin ℓ) :
    MeasurableSet (dyadicPart ℓ h) := by
  dsimp only [dyadicPart]
  split_ifs
  · exact measurableSet_Ico.preimage measurable_subtype_coe
  · exact measurableSet_Icc.preimage measurable_subtype_coe

private lemma ordConnected_dyadicPart (ℓ : ℕ) (h : Fin ℓ) :
    (dyadicPart ℓ h).OrdConnected := by
  refine ⟨fun a ha b hb x hx ↦ ?_⟩
  dsimp only [dyadicPart] at ha hb ⊢
  have hax : (a : ℝ) ≤ x := hx.1
  have hxb : (x : ℝ) ≤ b := hx.2
  split_ifs at ha hb ⊢
  · exact ⟨ha.1.trans hax, hxb.trans_lt hb.2⟩
  · exact ⟨ha.1.trans hax, hxb.trans hb.2⟩

private lemma pairwiseDisjoint_dyadicPart (ℓ : ℕ) :
    Pairwise (fun h₁ h₂ : Fin ℓ ↦ Disjoint (dyadicPart ℓ h₁) (dyadicPart ℓ h₂)) := by
  intro h₁ h₂ hne
  rw [Set.disjoint_left]
  intro y hy₁ hy₂
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
  · have h1 : (h₁ : ℕ) + 1 < ℓ := lt_of_le_of_lt hlt h₂.isLt
    dsimp only [dyadicPart] at hy₁ hy₂
    have hy₁_lt : (y : ℝ) < ((h₁ : ℝ) + 1) / ℓ := by
      split_ifs at hy₁
      exact hy₁.2
    have hy₂_ge : ((h₂ : ℕ) : ℝ) / ℓ ≤ y := by
      split_ifs at hy₂ <;> exact hy₂.1
    have hℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) h₁.isLt)
    have hmid : (((h₁ : ℕ) : ℝ) + 1) / ℓ ≤ (h₂ : ℝ) / ℓ := by
      gcongr
      exact_mod_cast (Nat.succ_le_of_lt hlt)
    linarith [hy₁_lt, hy₂_ge, hmid]
  · have h2 : (h₂ : ℕ) + 1 < ℓ := lt_of_le_of_lt hlt h₁.isLt
    dsimp only [dyadicPart] at hy₁ hy₂
    have hy₂_lt : (y : ℝ) < ((h₂ : ℝ) + 1) / ℓ := by
      split_ifs at hy₂
      exact hy₂.2
    have hy₁_ge : ((h₁ : ℕ) : ℝ) / ℓ ≤ y := by
      split_ifs at hy₁ <;> exact hy₁.1
    have hℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) h₁.isLt)
    have hmid : (((h₂ : ℕ) : ℝ) + 1) / ℓ ≤ (h₁ : ℝ) / ℓ := by
      gcongr
      exact_mod_cast (Nat.succ_le_of_lt hlt)
    linarith [hy₂_lt, hy₁_ge, hmid]

private lemma exists_mem_dyadicPart {ℓ : ℕ} (hℓ : 0 < ℓ) (x : I) :
    ∃ h : Fin ℓ, x ∈ dyadicPart ℓ h := by
  have hℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ
  by_cases hx1 : (x : ℝ) = 1
  · refine ⟨⟨ℓ - 1, Nat.sub_lt hℓ zero_lt_one⟩, ?_⟩
    dsimp only [dyadicPart]
    split_ifs with hlt
    · exfalso
      change (ℓ - 1 : ℕ) + 1 < ℓ at hlt
      omega
    · refine ⟨?_, by linarith⟩
      rw [hx1, div_le_one hℓ_pos]
      exact_mod_cast Nat.sub_le ℓ 1
  · have hx_lt : (x : ℝ) < 1 := lt_of_le_of_ne x.2.2 hx1
    let idx : ℕ := Nat.floor ((x : ℝ) * ℓ)
    have hxℓ_nonneg : 0 ≤ (x : ℝ) * ℓ := mul_nonneg x.2.1 hℓ_pos.le
    have hidx_lt : idx < ℓ := by
      exact_mod_cast (Nat.floor_le hxℓ_nonneg).trans_lt
        ((mul_lt_mul_of_pos_right hx_lt hℓ_pos).trans_eq (one_mul _))
    refine ⟨⟨idx, hidx_lt⟩, ?_⟩
    dsimp only [dyadicPart]
    have hlo : (idx : ℝ) / ℓ ≤ x := (div_le_iff₀ hℓ_pos).mpr (Nat.floor_le hxℓ_nonneg)
    have hhi : (x : ℝ) < ((idx : ℝ) + 1) / ℓ :=
      (lt_div_iff₀ hℓ_pos).mpr (Nat.lt_floor_add_one ((x : ℝ) * ℓ))
    split_ifs
    · exact ⟨hlo, hhi⟩
    · exact ⟨hlo, x.2.2⟩

private lemma sum_measureReal_dyadicPart {μ : Measure I} [IsProbabilityMeasure μ] {ℓ : ℕ}
    (hℓ : 0 < ℓ) :
    ∑ h : Fin ℓ, μ.real (dyadicPart ℓ h) = 1 := by
  have hunion : (⋃ h ∈ (Finset.univ : Finset (Fin ℓ)), dyadicPart ℓ h) = Set.univ := by
    simpa using Set.iUnion_eq_univ_iff.mpr (exists_mem_dyadicPart hℓ)
  have hsum_enn : ∑ h : Fin ℓ, μ (dyadicPart ℓ h) = 1 := by
    rw [← measure_biUnion_finset (fun h₁ _ h₂ _ hne ↦ pairwiseDisjoint_dyadicPart ℓ hne)
      (fun h _ ↦ measurableSet_dyadicPart ℓ h), hunion, measure_univ]
  calc
    ∑ h : Fin ℓ, μ.real (dyadicPart ℓ h) = ∑ h : Fin ℓ, (μ (dyadicPart ℓ h)).toReal := rfl
    _ = (∑ h : Fin ℓ, μ (dyadicPart ℓ h)).toReal :=
        (ENNReal.toReal_sum fun h _ ↦ measure_ne_top μ (dyadicPart ℓ h)).symm
    _ = (1 : ℝ≥0∞).toReal := by rw [hsum_enn]
    _ = 1 := ENNReal.toReal_one

private lemma dist_dyadicMidpoint_le {ℓ : ℕ} (hℓ : 0 < ℓ) (h : Fin ℓ) {x : I}
    (hx : x ∈ dyadicPart ℓ h) :
    dist x (dyadicMidpoint hℓ h) ≤ 1 / (2 * (ℓ : ℝ)) := by
  have hℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ
  dsimp only [dyadicPart] at hx
  have hx_lo : (h : ℝ) / ℓ ≤ x := by split_ifs at hx <;> exact hx.1
  have hx_hi : (x : ℝ) ≤ ((h : ℝ) + 1) / ℓ := by
    split_ifs at hx with hlt
    · exact hx.2.le
    · have hlast : (h : ℕ) + 1 = ℓ := by omega
      have hcast : ((h : ℝ) + 1) / ℓ = 1 := by
        rw [show (h : ℝ) + 1 = ((h : ℕ) + 1 : ℕ) by push_cast; ring, hlast,
          div_self hℓ_pos.ne']
      rw [hcast]
      exact hx.2
  rw [Subtype.dist_eq, Real.dist_eq, dyadicMidpoint]
  change |(x : ℝ) - ((h : ℝ) + 1 / 2) / ℓ| ≤ 1 / (2 * (ℓ : ℝ))
  have h1 : (h : ℝ) / ℓ = ((h : ℝ) + 1 / 2) / ℓ - 1 / (2 * (ℓ : ℝ)) := by
    field_simp
    ring
  have h2 : ((h : ℝ) + 1) / ℓ = ((h : ℝ) + 1 / 2) / ℓ + 1 / (2 * (ℓ : ℝ)) := by
    field_simp
    ring
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma ball_targetRadius_subset_of_mem_dyadicPart {μ : Measure I} [IsProbabilityMeasure μ]
    (hμ : HasBallRadiusProperty μ) {m : ℝ} (hm : m ∈ Set.Ioo 0 1) {L : ℝ≥0} {f : I → I}
    (hf_lip : LipschitzWith L f) {ℓ : ℕ} (hℓ : 0 < ℓ) (h : Fin ℓ) {x : I}
    (hx : x ∈ dyadicPart ℓ h) :
    Metric.ball (f x) (targetRadius μ m (f x)) ⊆
      Metric.ball (f (dyadicMidpoint hℓ h))
        (targetRadius μ m (f (dyadicMidpoint hℓ h)) + ((L : ℝ) + 1) / ℓ) := by
  intro w hw
  rw [Metric.mem_ball] at hw ⊢
  have hℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ
  have hdist_x : dist x (dyadicMidpoint hℓ h) ≤ 1 / (2 * (ℓ : ℝ)) :=
    dist_dyadicMidpoint_le hℓ h hx
  have hdist_fx : dist (f x) (f (dyadicMidpoint hℓ h)) ≤ (L : ℝ) / (2 * (ℓ : ℝ)) := by
    calc
      dist (f x) (f (dyadicMidpoint hℓ h))
          ≤ (L : ℝ) * dist x (dyadicMidpoint hℓ h) := hf_lip.dist_le_mul _ _
      _ ≤ (L : ℝ) * (1 / (2 * (ℓ : ℝ))) :=
          mul_le_mul_of_nonneg_left hdist_x L.coe_nonneg
      _ = (L : ℝ) / (2 * (ℓ : ℝ)) := by ring
  have hrad_diff :
      |targetRadius μ m (f x) - targetRadius μ m (f (dyadicMidpoint hℓ h))| ≤
        dist (f x) (f (dyadicMidpoint hℓ h)) := by
    simpa [Real.dist_eq] using
      (lipschitzWith_targetRadius hμ hm).dist_le_mul (f x) (f (dyadicMidpoint hℓ h))
  have hrad_le :
      targetRadius μ m (f x) ≤
        targetRadius μ m (f (dyadicMidpoint hℓ h)) + (L : ℝ) / (2 * (ℓ : ℝ)) := by
    linarith [(abs_le.mp hrad_diff).2, hdist_fx]
  have htri : dist w (f (dyadicMidpoint hℓ h)) ≤
      dist w (f x) + dist (f x) (f (dyadicMidpoint hℓ h)) := dist_triangle _ _ _
  have hstrict : (L : ℝ) / (2 * (ℓ : ℝ)) + (L : ℝ) / (2 * (ℓ : ℝ)) < ((L : ℝ) + 1) / ℓ := by
    have hsum : (L : ℝ) / (2 * (ℓ : ℝ)) + (L : ℝ) / (2 * (ℓ : ℝ)) = (L : ℝ) / ℓ := by
      field_simp
      ring
    rw [hsum]
    exact div_lt_div_of_pos_right (by linarith) hℓ_pos
  linarith

private lemma measureReal_ball_targetRadius_add_le {μ : Measure I} [IsProbabilityMeasure μ]
    {s c : ℝ} (hs : 0 < s) (hc : 0 < c)
    (hμ_bound : ∀ x ∈ μ.support, ∀ r ∈ Set.Ioc (0 : ℝ) 1,
      μ (Metric.ball x r) ≤ ENNReal.ofReal (c * r ^ s))
    (hμ_ball : HasBallRadiusProperty μ) {m : ℝ} (hm : m ∈ Set.Ioo 0 1) (z : I)
    {ε : ℝ} (hε : 0 < ε) :
    μ.real (Metric.ball z (targetRadius μ m z + ε)) ≤ m + 2 * c * ε ^ s := by
  have hle := IsUpperAhlforsRegular.measure_ball_add_le hs hc hμ_bound z
    (r := targetRadius μ m z) hε
  rw [measure_ball_targetRadius hμ_ball hm z] at hle
  have hreal : (μ (Metric.ball z (targetRadius μ m z + ε))).toReal ≤
      (ENNReal.ofReal m + ENNReal.ofReal (2 * c * ε ^ s)).toReal :=
    ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩) hle
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hm.1.le,
    ENNReal.toReal_ofReal (by positivity)] at hreal
  exact hreal

private lemma measureReal_twistedRecurrenceEvent_inter_le_of_pos {μ : Measure I}
    [IsProbabilityMeasure μ] {T : I → I} (hT : MeasurePreserving T μ μ)
    {p : ℕ → ℝ} (hp : HasL1BVCorrelationDecay μ T p) {s c : ℝ} (hs : 0 < s) (hc : 0 < c)
    (hμ_bound : ∀ x ∈ μ.support, ∀ r ∈ Set.Ioc (0 : ℝ) 1,
      μ (Metric.ball x r) ≤ ENNReal.ofReal (c * r ^ s))
    (hμ_ball : HasBallRadiusProperty μ) {M : ℕ → ℝ} (hM : ∀ n, M n ∈ Set.Ioo 0 1)
    {L : ℝ≥0} {f : I → I} (hf_lip : LipschitzWith L f) (n m : ℕ) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    μ.real (twistedRecurrenceEvent T μ M f n ∩ twistedRecurrenceEvent T μ M f (n + m)) ≤
      (M (n + m) + 2 * c * (((L : ℝ) + 1) / ℓ) ^ s) *
        (M n + 2 * c * (((L : ℝ) + 1) / ℓ) ^ s + 3 * p m) * (1 + 3 * (ℓ : ℝ) * p n) := by
  have hℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ
  let ε : ℝ := ((L : ℝ) + 1) / ℓ
  have hε : 0 < ε := by positivity
  let B₁ : Fin ℓ → Set I := fun h ↦
    Metric.ball (f (dyadicMidpoint hℓ h)) (targetRadius μ (M n) (f (dyadicMidpoint hℓ h)) + ε)
  let B₂ : Fin ℓ → Set I := fun h ↦
    Metric.ball (f (dyadicMidpoint hℓ h))
      (targetRadius μ (M (n + m)) (f (dyadicMidpoint hℓ h)) + ε)
  let E : Fin ℓ → Set I := fun h ↦ B₁ h ∩ T^[m] ⁻¹' B₂ h
  have hcover :
      twistedRecurrenceEvent T μ M f n ∩ twistedRecurrenceEvent T μ M f (n + m) ⊆
        ⋃ h : Fin ℓ, (dyadicPart ℓ h ∩ T^[n] ⁻¹' E h) := by
    intro x hx
    obtain ⟨h, hxh⟩ := exists_mem_dyadicPart hℓ x
    refine Set.mem_iUnion.mpr ⟨h, hxh, ?_, ?_⟩
    · exact ball_targetRadius_subset_of_mem_dyadicPart hμ_ball (hM n) hf_lip hℓ h hxh hx.1
    · have hnm : T^[n + m] x = T^[m] (T^[n] x) := by
        rw [add_comm n m, Function.iterate_add_apply]
      rw [Set.mem_preimage, ← hnm]
      exact ball_targetRadius_subset_of_mem_dyadicPart hμ_ball (hM (n + m)) hf_lip hℓ h hxh hx.2
  have hsubadd :
      μ.real (twistedRecurrenceEvent T μ M f n ∩ twistedRecurrenceEvent T μ M f (n + m)) ≤
        ∑ h : Fin ℓ, μ.real (dyadicPart ℓ h ∩ T^[n] ⁻¹' E h) := by
    calc
      μ.real (twistedRecurrenceEvent T μ M f n ∩ twistedRecurrenceEvent T μ M f (n + m))
          ≤ μ.real (⋃ h : Fin ℓ, (dyadicPart ℓ h ∩ T^[n] ⁻¹' E h)) :=
            measureReal_mono hcover (measure_ne_top μ _)
      _ = (μ (⋃ h : Fin ℓ, (dyadicPart ℓ h ∩ T^[n] ⁻¹' E h))).toReal := rfl
      _ ≤ (∑ h : Fin ℓ, μ (dyadicPart ℓ h ∩ T^[n] ⁻¹' E h)).toReal :=
          ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun h _ ↦ measure_ne_top μ _)
            (measure_iUnion_fintype_le _ _)
      _ = ∑ h : Fin ℓ, μ.real (dyadicPart ℓ h ∩ T^[n] ⁻¹' E h) :=
          ENNReal.toReal_sum fun h _ ↦ measure_ne_top μ _
  have hterm : ∀ h : Fin ℓ,
      μ.real (dyadicPart ℓ h ∩ T^[n] ⁻¹' E h) ≤
        (M (n + m) + 2 * c * ε ^ s) * (M n + 2 * c * ε ^ s + 3 * p m) *
          (μ.real (dyadicPart ℓ h) + 3 * p n) := by
    intro h
    have hB₁_meas : MeasurableSet (B₁ h) := Metric.isOpen_ball.measurableSet
    have hB₂_meas : MeasurableSet (B₂ h) := Metric.isOpen_ball.measurableSet
    have hE_meas : MeasurableSet (E h) :=
      hB₁_meas.inter (hB₂_meas.preimage (hT.measurable.iterate m))
    have hJ_meas : MeasurableSet (dyadicPart ℓ h) := measurableSet_dyadicPart ℓ h
    have hdec_n := hp n ((E h).indicator (1 : I → ℝ)) ((dyadicPart ℓ h).indicator (1 : I → ℝ))
      ((integrable_indicator_iff hE_meas).2 integrableOn_const)
      (bvNorm_indicator_ordConnected_le_three (ordConnected_dyadicPart ℓ h)).1
    have hprod_ind :
        (fun x ↦ (E h).indicator (1 : I → ℝ) (T^[n] x) *
            (dyadicPart ℓ h).indicator (1 : I → ℝ) x) =
          (dyadicPart ℓ h ∩ T^[n] ⁻¹' E h).indicator (1 : I → ℝ) := by
      ext x
      by_cases hx1 : T^[n] x ∈ E h <;> by_cases hx2 : x ∈ dyadicPart ℓ h <;>
        simp [hx1, hx2]
    have habs_ind : (fun x ↦ |(E h).indicator (1 : I → ℝ) x|) = (E h).indicator (1 : I → ℝ) := by
      ext x
      by_cases hx : x ∈ E h <;> simp [hx]
    have hpre_meas : MeasurableSet (dyadicPart ℓ h ∩ T^[n] ⁻¹' E h) :=
      hJ_meas.inter (hE_meas.preimage (hT.measurable.iterate n))
    rw [hprod_ind, integral_indicator_one hpre_meas, integral_indicator_one hE_meas,
      integral_indicator_one hJ_meas, habs_ind, integral_indicator_one hE_meas] at hdec_n
    have hbv_J : bvNorm ((dyadicPart ℓ h).indicator (1 : I → ℝ)) ≤ 3 :=
      (bvNorm_indicator_ordConnected_le_three (ordConnected_dyadicPart ℓ h)).2
    have hpn_nn : 0 ≤ p n := hp.nonneg n
    have hE_nn : 0 ≤ μ.real (E h) := measureReal_nonneg
    have hstep_n :
        μ.real (dyadicPart ℓ h ∩ T^[n] ⁻¹' E h) ≤
          μ.real (E h) * (μ.real (dyadicPart ℓ h) + 3 * p n) := by
      have h1 : |μ.real (dyadicPart ℓ h ∩ T^[n] ⁻¹' E h) - μ.real (E h) * μ.real (dyadicPart ℓ h)| ≤
          3 * μ.real (E h) * p n := by
        calc
          |μ.real (dyadicPart ℓ h ∩ T^[n] ⁻¹' E h) - μ.real (E h) * μ.real (dyadicPart ℓ h)|
              ≤ μ.real (E h) * bvNorm ((dyadicPart ℓ h).indicator (1 : I → ℝ)) * p n := hdec_n
          _ ≤ μ.real (E h) * 3 * p n := by gcongr
          _ = 3 * μ.real (E h) * p n := by ring
      linarith [(abs_le.mp h1).2]
    have hdec_m := measureReal_preimage_iterate_inter_le_of_hasL1BVCorrelationDecay hT hp hB₂_meas
      (f (dyadicMidpoint hℓ h)) (targetRadius μ (M n) (f (dyadicMidpoint hℓ h)) + ε) m
    have hE_comm : T^[m] ⁻¹' B₂ h ∩ B₁ h = E h := Set.inter_comm _ _
    rw [hE_comm] at hdec_m
    have hstep_m : μ.real (E h) ≤ μ.real (B₂ h) * (μ.real (B₁ h) + 3 * p m) := by
      linarith [(abs_le.mp hdec_m).2]
    have hB₁_le : μ.real (B₁ h) ≤ M n + 2 * c * ε ^ s :=
      measureReal_ball_targetRadius_add_le hs hc hμ_bound hμ_ball (hM n) _ hε
    have hB₂_le : μ.real (B₂ h) ≤ M (n + m) + 2 * c * ε ^ s :=
      measureReal_ball_targetRadius_add_le hs hc hμ_bound hμ_ball (hM (n + m)) _ hε
    have hB₁_nn : 0 ≤ μ.real (B₁ h) + 3 * p m := by
      have := hp.nonneg m
      have := (measureReal_nonneg : 0 ≤ μ.real (B₁ h))
      linarith
    have hE_bound :
        μ.real (E h) ≤ (M (n + m) + 2 * c * ε ^ s) * (M n + 2 * c * ε ^ s + 3 * p m) := by
      calc
        μ.real (E h) ≤ μ.real (B₂ h) * (μ.real (B₁ h) + 3 * p m) := hstep_m
        _ ≤ (M (n + m) + 2 * c * ε ^ s) * (M n + 2 * c * ε ^ s + 3 * p m) := by
            gcongr
            exact (add_pos (hM (n + m)).1 (by positivity)).le
    have hJ_nn : 0 ≤ μ.real (dyadicPart ℓ h) + 3 * p n := by
      have := (measureReal_nonneg : 0 ≤ μ.real (dyadicPart ℓ h))
      linarith
    exact hstep_n.trans (mul_le_mul_of_nonneg_right hE_bound hJ_nn)
  calc
    μ.real (twistedRecurrenceEvent T μ M f n ∩ twistedRecurrenceEvent T μ M f (n + m))
        ≤ ∑ h : Fin ℓ, μ.real (dyadicPart ℓ h ∩ T^[n] ⁻¹' E h) := hsubadd
    _ ≤ ∑ h : Fin ℓ,
          (M (n + m) + 2 * c * ε ^ s) * (M n + 2 * c * ε ^ s + 3 * p m) *
            (μ.real (dyadicPart ℓ h) + 3 * p n) := Finset.sum_le_sum fun h _ ↦ hterm h
    _ = (M (n + m) + 2 * c * ε ^ s) * (M n + 2 * c * ε ^ s + 3 * p m) *
          (∑ h : Fin ℓ, (μ.real (dyadicPart ℓ h) + 3 * p n)) := by
          rw [← Finset.mul_sum]
    _ = (M (n + m) + 2 * c * ε ^ s) * (M n + 2 * c * ε ^ s + 3 * p m) *
          (1 + 3 * (ℓ : ℝ) * p n) := by
          rw [Finset.sum_add_distrib, sum_measureReal_dyadicPart hℓ, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring

private lemma exists_pos_forall_le_of_tendsto_zero {p : ℕ → ℝ} (hp_nn : ∀ k, 0 ≤ p k)
    (hp_tend : Filter.Tendsto p Filter.atTop (𝓝 0)) :
    ∃ P > 0, ∀ k : ℕ, p k ≤ P := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hp_tend.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨1 + ∑ k ∈ Finset.range N₀, p k, ?_, fun k ↦ ?_⟩
  · have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N₀, p k := Finset.sum_nonneg fun k _ ↦ hp_nn k
    linarith
  · by_cases hk : k < N₀
    · have hsingle : p k ≤ ∑ j ∈ Finset.range N₀, p j :=
        Finset.single_le_sum (fun j _ ↦ hp_nn j) (Finset.mem_range.mpr hk)
      linarith
    · have hle1 : p k ≤ 1 := (hN₀ k (not_lt.mp hk)).le
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.range N₀, p j := Finset.sum_nonneg fun j _ ↦ hp_nn j
      linarith

/-- Pairwise correlation bound for twisted recurrence events under `L¹`-against-`BV` correlation
decay and upper Ahlfors regularity. -/
theorem exists_measureReal_twistedRecurrenceEvent_inter_le {μ : Measure I} [IsProbabilityMeasure μ]
    {T : I → I} (hT : MeasurePreserving T μ μ) {p : ℕ → ℝ} (hp : HasL1BVCorrelationDecay μ T p)
    (hp_tend : Filter.Tendsto p Filter.atTop (𝓝 0)) {s : ℝ} (hμ_reg : IsUpperAhlforsRegular μ s)
    {M : ℕ → ℝ} (hM : ∀ n, M n ∈ Set.Ioo 0 1) {L : ℝ≥0} {f : I → I}
    (hf_lip : LipschitzWith L f) :
    ∃ K₁ > 0, ∃ K₂ > 0, ∃ K₃ > 0, ∀ n m : ℕ,
      μ.real (twistedRecurrenceEvent T μ M f n ∩ twistedRecurrenceEvent T μ M f (n + m)) ≤
        M n * M (n + m) * (1 + K₁ * Real.sqrt (p n)) +
          K₂ * (M n * p n ^ (s / 2) + M (n + m) * (p n ^ (s / 2) + p m)) +
          K₃ * p n ^ s := by
  rcases hμ_reg with ⟨hs, c, hc, hμ_bound⟩
  have hns : NullSingletonClass μ := IsUpperAhlforsRegular.nullSingletonClass ⟨hs, c, hc, hμ_bound⟩
  have hμ_ball : HasBallRadiusProperty μ := NullSingletonClass.hasBallRadiusProperty
  obtain ⟨P, hP_pos, hP_le⟩ := exists_pos_forall_le_of_tendsto_zero hp.nonneg hp_tend
  let K₁ : ℝ := 3 * ((L : ℝ) + 1 + 2 * Real.sqrt P)
  let A₁ : ℝ := 1 + K₁ * Real.sqrt P
  let A₂ : ℝ := 1 + 3 * ((L : ℝ) + 1 + 2 * P)
  let K₂ : ℝ := max (A₁ * (2 * c + 3 + 6 * c)) (3 * A₂)
  let K₃ : ℝ := max (A₁ * (4 * c ^ 2)) (A₂ * (4 * c + 4 * c ^ 2 * P ^ s + 6 * c * P))
  have hK₁_pos : 0 < K₁ := by
    have : 0 ≤ Real.sqrt P := Real.sqrt_nonneg P
    have : (0 : ℝ) ≤ L := L.coe_nonneg
    dsimp [K₁]
    linarith
  have hA₁_gt : 1 < A₁ := by
    have : 0 < Real.sqrt P := Real.sqrt_pos.mpr hP_pos
    dsimp [A₁]
    nlinarith
  have hA₂_gt : 1 < A₂ := by
    have : (0 : ℝ) ≤ L := L.coe_nonneg
    dsimp [A₂]
    linarith
  have hK₂_pos : 0 < K₂ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hK₃_pos : 0 < K₃ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨K₁, hK₁_pos, K₂, hK₂_pos, K₃, hK₃_pos, fun n m ↦ ?_⟩
  have hMn_nn : 0 ≤ M n := (hM n).1.le
  have hMn_le : M n ≤ 1 := (hM n).2.le
  have hMnm_nn : 0 ≤ M (n + m) := (hM (n + m)).1.le
  have hMnm_le : M (n + m) ≤ 1 := (hM (n + m)).2.le
  have hpn_nn : 0 ≤ p n := hp.nonneg n
  have hpm_nn : 0 ≤ p m := hp.nonneg m
  rcases eq_or_lt_of_le hpn_nn with hpn0 | hpn_pos
  · have hpn_eq : p n = 0 := hpn0.symm
    have htend_div : Tendsto (fun ℓ : ℕ ↦ ((L : ℝ) + 1) / ℓ) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hrpow_cont : Continuous (fun r : ℝ ↦ r ^ s) := Real.continuous_rpow_const hs.le
    have htend_rpow : Tendsto (fun ℓ : ℕ ↦ (((L : ℝ) + 1) / ℓ) ^ s) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) ^ s = 0 := Real.zero_rpow hs.ne'
      rw [← h0]
      exact (hrpow_cont.continuousAt.tendsto).comp htend_div
    have htend_rhs :
        Tendsto (fun ℓ : ℕ ↦
            (M (n + m) + 2 * c * (((L : ℝ) + 1) / ℓ) ^ s) *
              (M n + 2 * c * (((L : ℝ) + 1) / ℓ) ^ s + 3 * p m)) atTop
          (𝓝 (M (n + m) * (M n + 3 * p m))) := by
      have h1 : Tendsto (fun ℓ : ℕ ↦ M (n + m) + 2 * c * (((L : ℝ) + 1) / ℓ) ^ s) atTop
          (𝓝 (M (n + m))) := by
        simpa [mul_zero, add_zero] using
          tendsto_const_nhds.add (tendsto_const_nhds.mul htend_rpow)
      have h2 : Tendsto (fun ℓ : ℕ ↦ M n + 2 * c * (((L : ℝ) + 1) / ℓ) ^ s + 3 * p m) atTop
          (𝓝 (M n + 3 * p m)) := by
        simpa [mul_zero, add_zero] using
          (tendsto_const_nhds.add (tendsto_const_nhds.mul htend_rpow)).add tendsto_const_nhds
      exact h1.mul h2
    have hbound_0 :
        μ.real (twistedRecurrenceEvent T μ M f n ∩ twistedRecurrenceEvent T μ M f (n + m)) ≤
          M (n + m) * (M n + 3 * p m) := by
      refine ge_of_tendsto htend_rhs (eventually_atTop.mpr ⟨1, fun ℓ hℓ ↦ ?_⟩)
      have h := measureReal_twistedRecurrenceEvent_inter_le_of_pos hT hp hs hc hμ_bound hμ_ball
        hM hf_lip n m hℓ
      simpa [hpn_eq] using h
    have h3_le_K₂ : 3 ≤ K₂ := by linarith [le_max_right (A₁ * (2 * c + 3 + 6 * c)) (3 * A₂)]
    have hrhs_eq :
        M n * M (n + m) * (1 + K₁ * Real.sqrt (p n)) +
            K₂ * (M n * p n ^ (s / 2) + M (n + m) * (p n ^ (s / 2) + p m)) +
            K₃ * p n ^ s =
          M (n + m) * M n + K₂ * M (n + m) * p m := by
      rw [hpn_eq, Real.sqrt_zero, Real.zero_rpow (by positivity), Real.zero_rpow hs.ne']
      ring
    rw [hrhs_eq]
    calc
      μ.real (twistedRecurrenceEvent T μ M f n ∩ twistedRecurrenceEvent T μ M f (n + m))
          ≤ M (n + m) * (M n + 3 * p m) := hbound_0
      _ = M (n + m) * M n + 3 * M (n + m) * p m := by ring
      _ ≤ M (n + m) * M n + K₂ * M (n + m) * p m := by
          gcongr
  · rcases le_or_gt (p n ^ (s / 2)) (M (n + m)) with hcase | hcase
    · let r₀ : ℝ := Real.sqrt (p n)
      have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr hpn_pos
      let x₀ : ℝ := ((L : ℝ) + 1) / r₀
      have hx₀_nn : 0 ≤ x₀ := by positivity
      let ℓ : ℕ := Nat.ceil x₀ + 1
      have hℓ_pos : 0 < ℓ := Nat.succ_pos _
      have hℓ_gt : x₀ < (ℓ : ℝ) := by
        have h1 : x₀ ≤ (Nat.ceil x₀ : ℝ) := Nat.le_ceil x₀
        have h2 : (ℓ : ℝ) = (Nat.ceil x₀ : ℝ) + 1 := by push_cast [ℓ]; rfl
        linarith
      have hℓ_ub : (ℓ : ℝ) ≤ x₀ + 2 := by
        have h1 : (Nat.ceil x₀ : ℝ) < x₀ + 1 := Nat.ceil_lt_add_one hx₀_nn
        have h2 : (ℓ : ℝ) = (Nat.ceil x₀ : ℝ) + 1 := by push_cast [ℓ]; rfl
        linarith
      let ε : ℝ := ((L : ℝ) + 1) / ℓ
      have hε_nn : 0 ≤ ε := by positivity
      have hε_lt : ε < r₀ := by
        have hℓ_real_pos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ_pos
        rw [div_lt_iff₀ hℓ_real_pos]
        have hmul := (div_lt_iff₀ hr₀_pos).mp hℓ_gt
        linarith [mul_comm r₀ (ℓ : ℝ)]
      have hε_rpow : ε ^ s ≤ p n ^ (s / 2) := by
        have h1 : ε ^ s ≤ r₀ ^ s := Real.rpow_le_rpow hε_nn hε_lt.le hs.le
        have h2 : r₀ ^ s = p n ^ (s / 2) := by
          dsimp [r₀]
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hpn_nn]
          congr 1
          ring
        exact h1.trans_eq h2
      have h3ℓp : 3 * (ℓ : ℝ) * p n ≤ K₁ * r₀ := by
        have hpn_sq : p n = r₀ * r₀ := (Real.mul_self_sqrt hpn_nn).symm
        have hr₀_le_P : r₀ ≤ Real.sqrt P := Real.sqrt_le_sqrt (hP_le n)
        calc
          3 * (ℓ : ℝ) * p n ≤ 3 * (x₀ + 2) * p n := by gcongr
          _ = 3 * (((L : ℝ) + 1) / r₀ * (r₀ * r₀) + 2 * (r₀ * r₀)) := by rw [← hpn_sq]; ring
          _ = 3 * ((L : ℝ) + 1 + 2 * r₀) * r₀ := by field_simp [hr₀_pos.ne']
          _ ≤ 3 * ((L : ℝ) + 1 + 2 * Real.sqrt P) * r₀ := by gcongr
          _ = K₁ * r₀ := rfl
      have hF_le : 1 + 3 * (ℓ : ℝ) * p n ≤ A₁ := by
        have hr₀_le_P : r₀ ≤ Real.sqrt P := Real.sqrt_le_sqrt (hP_le n)
        have hK₁_nn : 0 ≤ K₁ := hK₁_pos.le
        calc
          1 + 3 * (ℓ : ℝ) * p n ≤ 1 + K₁ * r₀ := by linarith
          _ ≤ 1 + K₁ * Real.sqrt P := by gcongr
          _ = A₁ := rfl
      have hF_nn : 0 ≤ 1 + 3 * (ℓ : ℝ) * p n := by positivity
      have hmain := measureReal_twistedRecurrenceEvent_inter_le_of_pos hT hp hs hc hμ_bound
        hμ_ball hM hf_lip n m hℓ_pos
      have hpow2 : p n ^ (s / 2) * p n ^ (s / 2) = p n ^ s := by
        rw [← Real.rpow_add hpn_pos]
        congr 1
        ring
      let u : ℝ := p n ^ (s / 2)
      have hu_nn : 0 ≤ u := Real.rpow_nonneg hpn_nn _
      have hprod_le :
          (M (n + m) + 2 * c * ε ^ s) * (M n + 2 * c * ε ^ s + 3 * p m) ≤
            M n * M (n + m) + 2 * c * (M n * u) + (2 * c + 3 + 6 * c) * (M (n + m) * (u + p m)) +
              4 * c ^ 2 * p n ^ s := by
        have hsub1 :
            (M (n + m) + 2 * c * ε ^ s) * (M n + 2 * c * ε ^ s + 3 * p m) ≤
              (M (n + m) + 2 * c * u) * (M n + 2 * c * u + 3 * p m) := by
          gcongr
        have hcross : 6 * c * u * p m ≤ 6 * c * M (n + m) * p m := by
          have : u ≤ M (n + m) := hcase
          gcongr
        have hexp :
            (M (n + m) + 2 * c * u) * (M n + 2 * c * u + 3 * p m) =
              M n * M (n + m) + 2 * c * (M n * u) + 2 * c * M (n + m) * u +
                3 * M (n + m) * p m + 6 * c * u * p m + 4 * c ^ 2 * (u * u) := by ring
        rw [hexp, show u * u = p n ^ s from hpow2] at hsub1
        have hlin : 2 * c * M (n + m) * u + 3 * M (n + m) * p m + 6 * c * M (n + m) * p m ≤
            (2 * c + 3 + 6 * c) * (M (n + m) * (u + p m)) := by
          have h1 : 2 * c * M (n + m) * u + (3 + 6 * c) * M (n + m) * p m ≤
              (2 * c + 3 + 6 * c) * M (n + m) * u + (2 * c + 3 + 6 * c) * M (n + m) * p m := by
            gcongr <;> linarith [hc.le]
          linarith
        linarith
      have hK₂_A₁ : A₁ * (2 * c + 3 + 6 * c) ≤ K₂ := le_max_left _ _
      have hK₃_A₁ : A₁ * (4 * c ^ 2) ≤ K₃ := le_max_left _ _
      have hpns_nn : 0 ≤ p n ^ s := Real.rpow_nonneg hpn_nn _
      have hrem_nn : 0 ≤ 2 * c * (M n * u) +
          (2 * c + 3 + 6 * c) * (M (n + m) * (u + p m)) + 4 * c ^ 2 * p n ^ s :=
        add_nonneg (add_nonneg (by positivity) (by positivity)) (mul_nonneg (by positivity) hpns_nn)
      have hmid_step :
          (2 * c * (M n * u) + (2 * c + 3 + 6 * c) * (M (n + m) * (u + p m)) +
              4 * c ^ 2 * p n ^ s) * A₁ ≤
            A₁ * (2 * c + 3 + 6 * c) * (M n * u + M (n + m) * (u + p m)) +
              A₁ * (4 * c ^ 2) * p n ^ s := by
        have hA₁_nn : 0 ≤ A₁ := by linarith only [hA₁_gt]
        have hle_mid : 2 * c * (M n * u) ≤ (2 * c + 3 + 6 * c) * (M n * u) := by
          have h1 : 2 * c ≤ 2 * c + 3 + 6 * c := by linarith only [hc]
          exact mul_le_mul_of_nonneg_right h1 (mul_nonneg hMn_nn hu_nn)
        nlinarith only [hle_mid, hA₁_nn]
      calc
        μ.real (twistedRecurrenceEvent T μ M f n ∩ twistedRecurrenceEvent T μ M f (n + m))
            ≤ (M (n + m) + 2 * c * ε ^ s) * (M n + 2 * c * ε ^ s + 3 * p m) *
                (1 + 3 * (ℓ : ℝ) * p n) := hmain
        _ ≤ (M n * M (n + m) + 2 * c * (M n * u) +
                (2 * c + 3 + 6 * c) * (M (n + m) * (u + p m)) + 4 * c ^ 2 * p n ^ s) *
              (1 + 3 * (ℓ : ℝ) * p n) := mul_le_mul_of_nonneg_right hprod_le hF_nn
        _ = M n * M (n + m) * (1 + 3 * (ℓ : ℝ) * p n) +
              (2 * c * (M n * u) + (2 * c + 3 + 6 * c) * (M (n + m) * (u + p m)) +
                4 * c ^ 2 * p n ^ s) * (1 + 3 * (ℓ : ℝ) * p n) := by ring
        _ ≤ M n * M (n + m) * (1 + K₁ * r₀) +
              (2 * c * (M n * u) + (2 * c + 3 + 6 * c) * (M (n + m) * (u + p m)) +
                4 * c ^ 2 * p n ^ s) * A₁ := by
              refine add_le_add ?_ ?_
              · exact mul_le_mul_of_nonneg_left (by linarith only [h3ℓp])
                  (mul_nonneg hMn_nn hMnm_nn)
              · exact mul_le_mul_of_nonneg_left hF_le hrem_nn
        _ ≤ M n * M (n + m) * (1 + K₁ * r₀) +
              (A₁ * (2 * c + 3 + 6 * c) * (M n * u + M (n + m) * (u + p m)) +
                A₁ * (4 * c ^ 2) * p n ^ s) := add_le_add le_rfl hmid_step
        _ ≤ M n * M (n + m) * (1 + K₁ * Real.sqrt (p n)) +
              K₂ * (M n * p n ^ (s / 2) + M (n + m) * (p n ^ (s / 2) + p m)) +
              K₃ * p n ^ s := by
              have hmu_nn : 0 ≤ M n * u + M (n + m) * (u + p m) :=
                add_nonneg (mul_nonneg hMn_nn hu_nn)
                  (mul_nonneg hMnm_nn (add_nonneg hu_nn hpm_nn))
              have h1 : A₁ * (2 * c + 3 + 6 * c) * (M n * u + M (n + m) * (u + p m)) ≤
                  K₂ * (M n * u + M (n + m) * (u + p m)) :=
                mul_le_mul_of_nonneg_right hK₂_A₁ hmu_nn
              have h2 : A₁ * (4 * c ^ 2) * p n ^ s ≤ K₃ * p n ^ s :=
                mul_le_mul_of_nonneg_right hK₃_A₁ hpns_nn
              change M n * M (n + m) * (1 + K₁ * Real.sqrt (p n)) +
                  (A₁ * (2 * c + 3 + 6 * c) * (M n * u + M (n + m) * (u + p m)) +
                    A₁ * (4 * c ^ 2) * p n ^ s) ≤
                M n * M (n + m) * (1 + K₁ * Real.sqrt (p n)) +
                  K₂ * (M n * u + M (n + m) * (u + p m)) + K₃ * p n ^ s
              linarith only [h1, h2]
    · let x₀ : ℝ := ((L : ℝ) + 1) / p n
      have hx₀_nn : 0 ≤ x₀ := by positivity
      let ℓ : ℕ := Nat.ceil x₀ + 1
      have hℓ_pos : 0 < ℓ := Nat.succ_pos _
      have hℓ_gt : x₀ < (ℓ : ℝ) := by
        have h1 : x₀ ≤ (Nat.ceil x₀ : ℝ) := Nat.le_ceil x₀
        have h2 : (ℓ : ℝ) = (Nat.ceil x₀ : ℝ) + 1 := by push_cast [ℓ]; rfl
        linarith
      have hℓ_ub : (ℓ : ℝ) ≤ x₀ + 2 := by
        have h1 : (Nat.ceil x₀ : ℝ) < x₀ + 1 := Nat.ceil_lt_add_one hx₀_nn
        have h2 : (ℓ : ℝ) = (Nat.ceil x₀ : ℝ) + 1 := by push_cast [ℓ]; rfl
        linarith
      let ε : ℝ := ((L : ℝ) + 1) / ℓ
      have hε_nn : 0 ≤ ε := by positivity
      have hε_lt : ε < p n := by
        have hℓ_real_pos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ_pos
        rw [div_lt_iff₀ hℓ_real_pos]
        have hmul := (div_lt_iff₀ hpn_pos).mp hℓ_gt
        linarith [mul_comm (p n) (ℓ : ℝ)]
      have hε_rpow : ε ^ s ≤ p n ^ s := Real.rpow_le_rpow hε_nn hε_lt.le hs.le
      have h3ℓp : 3 * (ℓ : ℝ) * p n ≤ A₂ := by
        have h1 : 3 * (ℓ : ℝ) * p n ≤ 3 * (x₀ + 2) * p n := by gcongr
        have h2 : 3 * (x₀ + 2) * p n = 3 * ((L : ℝ) + 1 + 2 * p n) := by
          dsimp [x₀]
          field_simp [hpn_pos.ne']
        have h3 : 3 * ((L : ℝ) + 1 + 2 * p n) ≤ 3 * ((L : ℝ) + 1 + 2 * P) := by
          gcongr
          exact hP_le n
        dsimp [A₂]
        linarith
      have hF_le : 1 + 3 * (ℓ : ℝ) * p n ≤ A₂ := by
        have h1 : 3 * (x₀ + 2) * p n = 3 * ((L : ℝ) + 1 + 2 * p n) := by
          dsimp [x₀]
          field_simp [hpn_pos.ne']
        have h2 : 3 * (ℓ : ℝ) * p n ≤ 3 * ((L : ℝ) + 1 + 2 * P) := by
          have := hP_le n
          calc
            3 * (ℓ : ℝ) * p n ≤ 3 * (x₀ + 2) * p n := by gcongr
            _ = 3 * ((L : ℝ) + 1 + 2 * p n) := h1
            _ ≤ 3 * ((L : ℝ) + 1 + 2 * P) := by gcongr
        dsimp [A₂]
        linarith
      have hF_nn : 0 ≤ 1 + 3 * (ℓ : ℝ) * p n := by positivity
      have hmain := measureReal_twistedRecurrenceEvent_inter_le_of_pos hT hp hs hc hμ_bound
        hμ_ball hM hf_lip n m hℓ_pos
      have hpns_nn : 0 ≤ p n ^ s := Real.rpow_nonneg hpn_nn _
      have hpns_le_P : p n ^ s ≤ P ^ s := Real.rpow_le_rpow hpn_nn (hP_le n) hs.le
      have hprod_le :
          (M (n + m) + 2 * c * ε ^ s) * (M n + 2 * c * ε ^ s + 3 * p m) ≤
            M n * M (n + m) + 3 * M (n + m) * p m +
              (4 * c + 4 * c ^ 2 * P ^ s + 6 * c * P) * p n ^ s := by
        have h1 :
            (M (n + m) + 2 * c * ε ^ s) * (M n + 2 * c * ε ^ s + 3 * p m) ≤
              (M (n + m) + 2 * c * p n ^ s) * (M n + 2 * c * p n ^ s + 3 * p m) := by
          gcongr
        have h2 : 2 * c * M (n + m) * p n ^ s ≤ 2 * c * p n ^ s := by
          have h2a := mul_le_mul_of_nonneg_left hMnm_le (by positivity : 0 ≤ 2 * c)
          simpa using mul_le_mul_of_nonneg_right h2a hpns_nn
        have h3 : 2 * c * M n * p n ^ s ≤ 2 * c * p n ^ s := by
          have h3a := mul_le_mul_of_nonneg_left hMn_le (by positivity : 0 ≤ 2 * c)
          simpa using mul_le_mul_of_nonneg_right h3a hpns_nn
        have h4 : 4 * c ^ 2 * (p n ^ s * p n ^ s) ≤ 4 * c ^ 2 * P ^ s * p n ^ s := by
          have h4a := mul_le_mul_of_nonneg_right hpns_le_P
            (mul_nonneg (by positivity : 0 ≤ 4 * c ^ 2) hpns_nn)
          linarith only [h4a]
        have h5 : 6 * c * p n ^ s * p m ≤ 6 * c * P * p n ^ s := by
          have h5a := mul_le_mul_of_nonneg_left (hP_le m)
            (mul_nonneg (by positivity : 0 ≤ 6 * c) hpns_nn)
          linarith only [h5a]
        have hexp :
            (M (n + m) + 2 * c * p n ^ s) * (M n + 2 * c * p n ^ s + 3 * p m) =
              M n * M (n + m) + 3 * M (n + m) * p m +
                2 * c * M (n + m) * p n ^ s + 2 * c * M n * p n ^ s +
                4 * c ^ 2 * (p n ^ s * p n ^ s) + 6 * c * p n ^ s * p m := by ring
        linarith only [h1, h2, h3, h4, h5, hexp]
      have hfirst :
          M n * M (n + m) * (1 + 3 * (ℓ : ℝ) * p n) ≤
            M n * M (n + m) * (1 + K₁ * Real.sqrt (p n)) + A₂ * (M n * p n ^ (s / 2)) := by
        have hnonneg_sqrt : 0 ≤ M n * M (n + m) * (K₁ * Real.sqrt (p n)) := by positivity
        have h3ℓp_part :
            M n * M (n + m) * (3 * (ℓ : ℝ) * p n) ≤ A₂ * (M n * p n ^ (s / 2)) := by
          have h1 : M n * M (n + m) ≤ M n * p n ^ (s / 2) :=
            mul_le_mul_of_nonneg_left hcase.le hMn_nn
          have h2 : M n * M (n + m) * (3 * (ℓ : ℝ) * p n) ≤
              M n * p n ^ (s / 2) * A₂ := mul_le_mul h1 h3ℓp (by positivity) (by positivity)
          linarith
        linarith
      have hA₂_le_K₂ : A₂ ≤ K₂ :=
        le_trans (by linarith [hA₂_gt]) (le_max_right _ _)
      have h3A₂_le_K₂ : 3 * A₂ ≤ K₂ := le_max_right _ _
      have hK₃_A₂ : A₂ * (4 * c + 4 * c ^ 2 * P ^ s + 6 * c * P) ≤ K₃ := le_max_right _ _
      calc
        μ.real (twistedRecurrenceEvent T μ M f n ∩ twistedRecurrenceEvent T μ M f (n + m))
            ≤ (M (n + m) + 2 * c * ε ^ s) * (M n + 2 * c * ε ^ s + 3 * p m) *
                (1 + 3 * (ℓ : ℝ) * p n) := hmain
        _ ≤ (M n * M (n + m) + 3 * M (n + m) * p m +
                (4 * c + 4 * c ^ 2 * P ^ s + 6 * c * P) * p n ^ s) *
              (1 + 3 * (ℓ : ℝ) * p n) := mul_le_mul_of_nonneg_right hprod_le hF_nn
        _ = M n * M (n + m) * (1 + 3 * (ℓ : ℝ) * p n) +
              (3 * M (n + m) * p m + (4 * c + 4 * c ^ 2 * P ^ s + 6 * c * P) * p n ^ s) *
                (1 + 3 * (ℓ : ℝ) * p n) := by ring
        _ ≤ (M n * M (n + m) * (1 + K₁ * Real.sqrt (p n)) + A₂ * (M n * p n ^ (s / 2))) +
              (3 * M (n + m) * p m + (4 * c + 4 * c ^ 2 * P ^ s + 6 * c * P) * p n ^ s) * A₂ := by
              gcongr
        _ ≤ M n * M (n + m) * (1 + K₁ * Real.sqrt (p n)) +
              K₂ * (M n * p n ^ (s / 2) + M (n + m) * (p n ^ (s / 2) + p m)) +
              K₃ * p n ^ s := by
              have hMnm_u_nn : 0 ≤ K₂ * (M (n + m) * p n ^ (s / 2)) :=
                mul_nonneg hK₂_pos.le (mul_nonneg hMnm_nn (Real.rpow_nonneg hpn_nn _))
              have h1 : A₂ * (M n * p n ^ (s / 2)) ≤ K₂ * (M n * p n ^ (s / 2)) :=
                mul_le_mul_of_nonneg_right hA₂_le_K₂ (mul_nonneg hMn_nn (Real.rpow_nonneg hpn_nn _))
              have h2 : 3 * M (n + m) * p m * A₂ ≤ K₂ * (M (n + m) * p m) := by
                have := mul_le_mul_of_nonneg_right h3A₂_le_K₂ (mul_nonneg hMnm_nn hpm_nn)
                linarith
              have h3 : (4 * c + 4 * c ^ 2 * P ^ s + 6 * c * P) * p n ^ s * A₂ ≤ K₃ * p n ^ s := by
                have := mul_le_mul_of_nonneg_right hK₃_A₂ hpns_nn
                linarith
              linarith

end PairwiseEstimate

/-! ### Divergence Theorem for Monotone Lipschitz Twists -/

section Divergence

private lemma isPiecewiseLipschitz_of_lipschitzWith {L : ℝ≥0} {f : I → I}
    (hf : LipschitzWith L f) : IsPiecewiseLipschitz f := by
  refine ⟨{Set.univ}, Set.countable_singleton _, Set.pairwiseDisjoint_singleton _ _,
    Set.sUnion_singleton _, fun s hs ↦ ?_⟩
  rw [Set.mem_singleton_iff.mp hs]
  exact ⟨Set.ordConnected_univ, L, lipschitzOnWith_univ.mpr hf⟩

private lemma rpow_geom_sum_Ico_le {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (a b : ℕ) :
    ∑ k ∈ Finset.Ico a b, r ^ k ≤ r ^ a / (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  rcases le_or_gt a b with hab | hab
  · rw [Finset.sum_Ico_eq_sum_range]
    have hmul : ∑ x ∈ Finset.range (b - a), r ^ (a + x) =
        r ^ a * ∑ x ∈ Finset.range (b - a), r ^ x := by
      simp_rw [pow_add, Finset.mul_sum]
    rw [hmul, geom_sum_eq hr1.ne]
    have hpow_nn : 0 ≤ r ^ (b - a) := pow_nonneg hr0.le _
    have hfrac : (r ^ (b - a) - 1) / (r - 1) ≤ 1 / (1 - r) := by
      rw [show (r ^ (b - a) - 1) / (r - 1) = (1 - r ^ (b - a)) / (1 - r) by
        rw [← neg_div_neg_eq, neg_sub, neg_sub]]
      exact div_le_div_of_nonneg_right (by linarith) h1r.le
    calc
      r ^ a * ((r ^ (b - a) - 1) / (r - 1)) ≤ r ^ a * (1 / (1 - r)) :=
        mul_le_mul_of_nonneg_left hfrac (pow_nonneg hr0.le _)
      _ = r ^ a / (1 - r) := by ring
  · have hemp : Finset.Ico a b = ∅ := Finset.Ico_eq_empty hab.not_gt
    rw [hemp, Finset.sum_empty]
    exact div_nonneg (pow_nonneg hr0.le _) h1r.le

private lemma sum_range_pow_sub_le {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (j : ℕ) :
    ∑ k ∈ Finset.range j, γ ^ (j - k) ≤ γ / (1 - γ) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have heq : ∑ k ∈ Finset.range j, γ ^ (j - k) = ∑ i ∈ Finset.range j, γ ^ (i + 1) := by
    have h1 := Finset.sum_range_reflect (fun i ↦ γ ^ (i + 1)) j
    rw [← h1]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < j := Finset.mem_range.mp hk
    congr 1
    omega
  rw [heq]
  have hmul : ∑ i ∈ Finset.range j, γ ^ (i + 1) = γ * ∑ i ∈ Finset.range j, γ ^ i := by
    simp_rw [pow_succ', Finset.mul_sum]
  rw [hmul, geom_sum_eq hγ1.ne]
  have hpow_nn : 0 ≤ γ ^ j := pow_nonneg hγ0.le _
  have hfrac : (γ ^ j - 1) / (γ - 1) ≤ 1 / (1 - γ) := by
    rw [show (γ ^ j - 1) / (γ - 1) = (1 - γ ^ j) / (1 - γ) by
      rw [← neg_div_neg_eq, neg_sub, neg_sub]]
    exact div_le_div_of_nonneg_right (by linarith) h1γ.le
  calc
    γ * ((γ ^ j - 1) / (γ - 1)) ≤ γ * (1 / (1 - γ)) :=
      mul_le_mul_of_nonneg_left hfrac hγ0.le
    _ = γ / (1 - γ) := by ring

private lemma sum_sum_symm_eq (S : Finset ℕ) (g : ℕ → ℕ → ℝ) (hsymm : ∀ j k, g j k = g k j) :
    ∑ j ∈ S, ∑ k ∈ S, g j k =
      (∑ j ∈ S, g j j) + 2 * ∑ j ∈ S, ∑ k ∈ S, (if k < j then g k j else 0) := by
  have hsplit : ∀ j k : ℕ,
      g j k = (if j = k then g j j else 0) + (if k < j then g k j else 0) +
        (if j < k then g j k else 0) := by
    intro j k
    rcases lt_trichotomy k j with hkj | rfl | hjk
    · have hne : j ≠ k := hkj.ne'
      have hnot : ¬ j < k := hkj.not_gt
      simp [hne, hkj, hnot, hsymm j k]
    · simp
    · have hne : j ≠ k := hjk.ne
      have hnot : ¬ k < j := hjk.not_gt
      simp [hne, hnot, hjk]
  have h1 :
      ∑ j ∈ S, ∑ k ∈ S, g j k =
        (∑ j ∈ S, ∑ k ∈ S, if j = k then g j j else 0) +
          (∑ j ∈ S, ∑ k ∈ S, if k < j then g k j else 0) +
          (∑ j ∈ S, ∑ k ∈ S, if j < k then g j k else 0) := by
    calc
      ∑ j ∈ S, ∑ k ∈ S, g j k
          = ∑ j ∈ S, ∑ k ∈ S,
              ((if j = k then g j j else 0) + (if k < j then g k j else 0) +
                (if j < k then g j k else 0)) := by
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ hsplit j k
      _ = (∑ j ∈ S, ((∑ k ∈ S, if j = k then g j j else 0) +
              (∑ k ∈ S, if k < j then g k j else 0))) +
            (∑ j ∈ S, ∑ k ∈ S, if j < k then g j k else 0) := by
            simp_rw [Finset.sum_add_distrib]
      _ = _ := by simp_rw [Finset.sum_add_distrib]
  have hdiag : (∑ j ∈ S, ∑ k ∈ S, if j = k then g j j else 0) = ∑ j ∈ S, g j j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp [hj]
  have hswap : (∑ j ∈ S, ∑ k ∈ S, if j < k then g j k else 0) =
      ∑ j ∈ S, ∑ k ∈ S, if k < j then g k j else 0 := by
    rw [Finset.sum_comm]
  rw [h1, hdiag, hswap]
  ring

private lemma two_mul_sum_lt_mul_le_sq (S : Finset ℕ) {u : ℕ → ℝ} (hu : ∀ j, 0 ≤ u j) :
    2 * ∑ j ∈ S, ∑ k ∈ S, (if k < j then u k * u j else 0) ≤ (∑ j ∈ S, u j) ^ 2 := by
  have hsymm := sum_sum_symm_eq S (fun j k ↦ u j * u k) (fun j k ↦ mul_comm _ _)
  have hsq : (∑ j ∈ S, u j) ^ 2 = ∑ j ∈ S, ∑ k ∈ S, u j * u k := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
  have hdiag_nn : 0 ≤ ∑ j ∈ S, u j * u j :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hu j) (hu j)
  linarith

private lemma rpow_half_le_of_ge_floor {γ s : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hs : 0 < s)
    {N k : ℕ} (hN : 1 ≤ N)
    (hk : ⌊2 / (s * (-Real.log γ)) * Real.log N⌋₊ ≤ k) :
    γ ^ ((k : ℝ) * (s / 2)) ≤ γ ^ (-(s / 2)) * (N : ℝ)⁻¹ ∧
      γ ^ ((k : ℝ) / 2) ≤ γ ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ (-(1 / s)) := by
  have hlog_neg : Real.log γ < 0 := Real.log_neg hγ0 hγ1
  have hlog_ne : Real.log γ ≠ 0 := hlog_neg.ne
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let q : ℝ := 2 / (s * (-Real.log γ))
  have hfloor_lt : q * Real.log N < (⌊q * Real.log N⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hk_real : q * Real.log N - 1 ≤ k := by
    have hle : (⌊q * Real.log N⌋₊ : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have h1 : γ ^ ((k : ℝ) * (s / 2)) ≤ γ ^ (-(s / 2)) * (N : ℝ)⁻¹ := by
    have hexp_le : q * Real.log N * (s / 2) - s / 2 ≤ (k : ℝ) * (s / 2) := by
      have : 0 < s / 2 := half_pos hs
      nlinarith
    have hle1 : γ ^ ((k : ℝ) * (s / 2)) ≤ γ ^ (q * Real.log N * (s / 2) - s / 2) :=
      Real.rpow_le_rpow_of_exponent_ge hγ0 hγ1.le hexp_le
    have hsplit : γ ^ (q * Real.log N * (s / 2) - s / 2) =
        γ ^ (-(s / 2)) * γ ^ (q * Real.log N * (s / 2)) := by
      rw [sub_eq_add_neg, Real.rpow_add hγ0, mul_comm]
    have hpow_N : γ ^ (q * Real.log N * (s / 2)) = (N : ℝ)⁻¹ := by
      rw [Real.rpow_def_of_pos hγ0]
      have harg : Real.log γ * (q * Real.log N * (s / 2)) = -Real.log N := by
        dsimp [q]
        field_simp [hs.ne', hlog_ne]
      rw [harg, Real.exp_neg, Real.exp_log hN_pos]
    rw [hsplit, hpow_N] at hle1
    exact hle1
  have h2 : γ ^ ((k : ℝ) / 2) ≤ γ ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ (-(1 / s)) := by
    have hexp_le : q * Real.log N / 2 - 1 / 2 ≤ (k : ℝ) / 2 := by linarith
    have hle1 : γ ^ ((k : ℝ) / 2) ≤ γ ^ (q * Real.log N / 2 - 1 / 2) :=
      Real.rpow_le_rpow_of_exponent_ge hγ0 hγ1.le hexp_le
    have hsplit : γ ^ (q * Real.log N / 2 - 1 / 2) =
        γ ^ (-(1 / 2 : ℝ)) * γ ^ (q * Real.log N / 2) := by
      rw [sub_eq_add_neg, Real.rpow_add hγ0, mul_comm]
    have hpow_N : γ ^ (q * Real.log N / 2) = (N : ℝ) ^ (-(1 / s)) := by
      rw [Real.rpow_def_of_pos hγ0, Real.rpow_def_of_pos hN_pos]
      congr 1
      dsimp [q]
      field_simp [hs.ne', hlog_ne]
    rw [hsplit, hpow_N] at hle1
    exact hle1
  exact ⟨h1, h2⟩

/-- Finite Chung–Erdős inequality in union-denominator form: for measurable sets
`A : Fin n → Set Ω` on a probability space `(Ω, μ)`,
`(∑ j, μ.real (A j)) ^ 2 / (∑ j, ∑ k, μ.real (A j ∪ A k)) ≤ μ.real (⋃ j, A j)`. -/
theorem chungErdos_union_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (n : ℕ) (A : Fin n → Set Ω) (hA : ∀ j, MeasurableSet (A j)) :
    (∑ j : Fin n, μ.real (A j)) ^ 2 / (∑ j : Fin n, ∑ k : Fin n, μ.real (A j ∪ A k)) ≤
      μ.real (⋃ j : Fin n, A j) := by
  have hpos_or := eq_or_lt_of_le (Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦
    Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦ (measureReal_nonneg : 0 ≤ μ.real (A j ∪ A k)))
  rcases hpos_or with hden0 | hden_pos
  · rw [← hden0, div_zero]
    exact measureReal_nonneg
  · rw [div_le_iff₀ hden_pos]
    have hce := ProbabilityTheory.sq_sum_measureReal_le_measureReal_biUnion_mul
      μ Finset.univ A (fun j _ ↦ hA j)
    have hunion : (⋃ j ∈ (Finset.univ : Finset (Fin n)), A j) = ⋃ j : Fin n, A j := by
      simp
    have hinter_le : ∑ j : Fin n, ∑ k : Fin n, μ.real (A j ∩ A k) ≤
        ∑ j : Fin n, ∑ k : Fin n, μ.real (A j ∪ A k) :=
      Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦
        measureReal_mono (Set.inter_subset_left.trans Set.subset_union_left) (measure_ne_top μ _)
    rw [hunion] at hce
    exact hce.trans (mul_le_mul_of_nonneg_left hinter_le measureReal_nonneg)

/-- Divergence part of the monotone Lipschitz reduction: under exponential `L¹`-against-`BV`
correlation decay, upper Ahlfors regularity, and the logarithmic-tail divergence hypothesis, the
twisted recurrence set `twistedRecurrenceSet T μ M f` has `μ`-measure `1`. -/
theorem measure_twistedRecurrenceSet_eq_one_of_lipschitz_monotone {μ : Measure I}
    [IsProbabilityMeasure μ] {T : I → I} (hT : MeasurePreserving T μ μ)
    {C γ : ℝ} (hC : 0 < C) (hγ : γ ∈ Set.Ioo 0 1)
    (hp : HasL1BVCorrelationDecay μ T (fun n ↦ C * γ ^ n))
    {s : ℝ} (hμ_reg : IsUpperAhlforsRegular μ s)
    {M : ℕ → ℝ} (hM : ∀ n, M n ∈ Set.Ioo 0 1)
    {L : ℝ≥0} {f : I → I} (hf_lip : LipschitzWith L f)
    (hf_mono : Monotone f ∨ Antitone f)
    (hdiv : ∀ q > 0,
      Filter.limsup (fun N : ℕ ↦
          ((∑ n ∈ Finset.Icc ⌊q * Real.log N⌋₊ N, M n : ℝ) : EReal))
        Filter.atTop = ⊤) :
    μ (twistedRecurrenceSet T μ M f) = 1 := by
  have hs : 0 < s := hμ_reg.1
  have hns : NullSingletonClass μ := hμ_reg.nullSingletonClass
  have hμ_ball : HasBallRadiusProperty μ := NullSingletonClass.hasBallRadiusProperty
  have hp_tend : Tendsto (fun n : ℕ ↦ C * γ ^ n) atTop (𝓝 0) := by
    simpa [mul_zero] using
      tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hγ.1.le hγ.2)
  obtain ⟨K₁, hK₁_pos, K₂, hK₂_pos, K₃, hK₃_pos, hpair⟩ :=
    exists_measureReal_twistedRecurrenceEvent_inter_le hT hp hp_tend hμ_reg hM hf_lip
  have hlog_neg : Real.log γ < 0 := Real.log_neg hγ.1 hγ.2
  let q : ℝ := 2 / (s * (-Real.log γ))
  have hq_pos : 0 < q := by
    have : 0 < -Real.log γ := neg_pos.mpr hlog_neg
    positivity
  let a : ℕ → ℕ := fun N ↦ ⌊q * Real.log N⌋₊
  let I_N : ℕ → Finset ℕ := fun N ↦ Finset.Icc (a N) N
  let R : ℕ → Set I := twistedRecurrenceEvent T μ M f
  let U : ℕ → Set I := fun N ↦ ⋃ j ∈ I_N N, R j
  have hf_pwl : IsPiecewiseLipschitz f := isPiecewiseLipschitz_of_lipschitzWith hf_lip
  have hR_meas : ∀ j : ℕ, MeasurableSet (R j) := fun j ↦
    measurableSet_twistedRecurrenceEvent hT.measurable hf_pwl hμ_ball (hM j)
  have hU_meas : ∀ N : ℕ, MeasurableSet (U N) := fun N ↦
    Finset.measurableSet_biUnion (I_N N) fun j _ ↦ hR_meas j
  have ha_tend : Tendsto a atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    have htend_log : Tendsto (fun N : ℕ ↦ Real.log N) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (htend_log.eventually_ge_atTop ((b : ℝ) / q))
    refine ⟨N₀, fun N hN ↦ Nat.le_floor ?_⟩
    have h1 := hN₀ N hN
    exact (div_le_iff₀' hq_pos).mp h1
  have hlim_sub : Filter.limsup U atTop ⊆ twistedRecurrenceSet T μ M f := by
    intro x hx
    rw [twistedRecurrenceSet_def, Filter.mem_limsup_iff_frequently_mem, Filter.frequently_atTop]
    rw [Filter.mem_limsup_iff_frequently_mem, Filter.frequently_atTop] at hx
    intro K
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (ha_tend.eventually_ge_atTop K)
    obtain ⟨N, hN_ge, hxU⟩ := hx N₀
    rcases Set.mem_iUnion₂.mp hxU with ⟨j, hjI, hxj⟩
    exact ⟨j, (hN₀ N hN_ge).trans (Finset.mem_Icc.mp hjI).1, hxj⟩
  let S_N : ℕ → ℝ := fun N ↦ ∑ j ∈ I_N N, μ.real (R j)
  let σ_N : ℕ → ℝ := fun N ↦ ∑ j ∈ I_N N, M j
  let c₁ : ℝ := 3 * C / (1 - γ)
  have hc₁_pos : 0 < c₁ := div_pos (by positivity) (sub_pos.mpr hγ.2)
  have hS_bounds : ∀ N : ℕ, σ_N N - c₁ ≤ S_N N ∧ S_N N ≤ σ_N N + c₁ := by
    intro N
    have hdiff : |S_N N - σ_N N| ≤ c₁ := by
      dsimp only [S_N, σ_N]
      rw [← Finset.sum_sub_distrib]
      calc
        |∑ j ∈ I_N N, (μ.real (R j) - M j)|
            ≤ ∑ j ∈ I_N N, |μ.real (R j) - M j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ I_N N, 3 * (C * γ ^ j) := Finset.sum_le_sum fun j _ ↦
            abs_measureReal_twistedRecurrenceEvent_sub_le hT hp hμ_ball hf_lip.continuous
              hf_mono (hM j)
        _ ≤ ∑ j ∈ Finset.range (N + 1), 3 * (C * γ ^ j) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ ↦ by
              exact mul_nonneg (by positivity) (mul_nonneg hC.le (pow_nonneg hγ.1.le _))
            intro j hj
            exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2)
        _ = 3 * C * ∑ j ∈ Finset.range (N + 1), γ ^ j := by
            simp_rw [← mul_assoc, ← Finset.mul_sum]
        _ ≤ 3 * C * (1 / (1 - γ)) := by
            gcongr
            have h1 := rpow_geom_sum_Ico_le hγ.1 hγ.2 0 (N + 1)
            simpa [Nat.Ico_zero_eq_range] using h1
        _ = c₁ := by dsimp [c₁]; ring
    have hab := abs_le.mp hdiff
    exact ⟨by linarith, by linarith⟩
  let r₀ : ℝ := γ ^ (s / 2)
  have hr₀_pos : 0 < r₀ := Real.rpow_pos_of_pos hγ.1 _
  have hr₀_lt : r₀ < 1 := Real.rpow_lt_one hγ.1.le hγ.2 (half_pos hs)
  let c₂ : ℝ := 2 * γ ^ (-(s / 2)) / (1 - r₀)
  have hc₂_pos : 0 < c₂ := by
    have : 0 < γ ^ (-(s / 2)) := Real.rpow_pos_of_pos hγ.1 _
    have : 0 < 1 - r₀ := sub_pos.mpr hr₀_lt
    positivity
  let c₃ : ℝ := γ / (1 - γ)
  have hc₃_pos : 0 < c₃ := div_pos hγ.1 (sub_pos.mpr hγ.2)
  let c_err : ℝ := 2 * (2 * K₂ * C ^ (s / 2) + K₃ * C ^ s) * c₂
  let c₄ : ℝ := 1 + 2 * K₂ * C * c₃
  let c₅ : ℝ := c₁ + c_err
  let ε₁ : ℕ → ℝ := fun N ↦ K₁ * Real.sqrt C * γ ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ (-(1 / s))
  have hc_err_pos : 0 < c_err := by
    have : 0 < C ^ (s / 2) := Real.rpow_pos_of_pos hC _
    have : 0 < C ^ s := Real.rpow_pos_of_pos hC _
    positivity
  have hc₄_pos : 0 < c₄ := by positivity
  have hc₅_pos : 0 < c₅ := by positivity
  have hC_bound : ∀ {N : ℕ}, 1 ≤ N →
      ∑ j ∈ I_N N, ∑ k ∈ I_N N, μ.real (R j ∩ R k) ≤
        (1 + ε₁ N) * σ_N N ^ 2 + c₄ * σ_N N + c₅ := by
    intro N hN
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hsymm := sum_sum_symm_eq (I_N N) (fun j k ↦ μ.real (R j ∩ R k))
      (fun j k ↦ by rw [Set.inter_comm])
    simp_rw [Set.inter_self] at hsymm
    have hgeom_sum :
        ∑ j ∈ I_N N, ∑ k ∈ I_N N, (if k < j then r₀ ^ k else 0) ≤ c₂ := by
      have hinner : ∀ j ∈ I_N N,
          (∑ k ∈ I_N N, if k < j then r₀ ^ k else 0) ≤ r₀ ^ (a N) / (1 - r₀) := by
        intro j _
        calc
          (∑ k ∈ I_N N, if k < j then r₀ ^ k else 0)
              = ∑ k ∈ (I_N N).filter (· < j), r₀ ^ k := by
                rw [← Finset.sum_filter]
          _ ≤ ∑ k ∈ Finset.Ico (a N) j, r₀ ^ k := by
                refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ ↦ pow_nonneg hr₀_pos.le _
                intro k hk
                rw [Finset.mem_filter, Finset.mem_Icc] at hk
                exact Finset.mem_Ico.mpr ⟨hk.1.1, hk.2⟩
          _ ≤ r₀ ^ (a N) / (1 - r₀) := rpow_geom_sum_Ico_le hr₀_pos hr₀_lt (a N) j
      have hrpow_a : r₀ ^ (a N) ≤ γ ^ (-(s / 2)) * (N : ℝ)⁻¹ := by
        have ha_eq : r₀ ^ (a N) = γ ^ ((a N : ℝ) * (s / 2)) := by
          dsimp [r₀]
          rw [← Real.rpow_natCast, ← Real.rpow_mul hγ.1.le]
          congr 1
          ring
        rw [ha_eq]
        exact (rpow_half_le_of_ge_floor hγ.1 hγ.2 hs hN le_rfl).1
      have hcard : ((I_N N).card : ℝ) ≤ (N : ℝ) + 1 := by
        have hsub : I_N N ⊆ Finset.Icc 0 N := Finset.Icc_subset_Icc_left (Nat.zero_le _)
        have hle : (I_N N).card ≤ N + 1 := by
          simpa [Nat.card_Icc] using Finset.card_le_card hsub
        exact_mod_cast hle
      have hN1_le : ((N : ℝ) + 1) * (N : ℝ)⁻¹ ≤ 2 := by
        have hinv : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hN)
        have : ((N : ℝ) + 1) * (N : ℝ)⁻¹ = 1 + (N : ℝ)⁻¹ := by
          field_simp [hN_pos.ne']
        linarith
      calc
        ∑ j ∈ I_N N, ∑ k ∈ I_N N, (if k < j then r₀ ^ k else 0)
            ≤ ∑ _j ∈ I_N N, (r₀ ^ (a N) / (1 - r₀)) := Finset.sum_le_sum hinner
        _ = (I_N N).card * (r₀ ^ (a N) / (1 - r₀)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((N : ℝ) + 1) * ((γ ^ (-(s / 2)) * (N : ℝ)⁻¹) / (1 - r₀)) := by
            have h1 : 0 ≤ r₀ ^ (a N) / (1 - r₀) :=
              div_nonneg (pow_nonneg hr₀_pos.le _) (sub_pos.mpr hr₀_lt).le
            exact mul_le_mul hcard
              (div_le_div_of_nonneg_right hrpow_a (sub_pos.mpr hr₀_lt).le)
              h1 (by positivity)
        _ = ((N : ℝ) + 1) * (N : ℝ)⁻¹ * (γ ^ (-(s / 2)) / (1 - r₀)) := by ring
        _ ≤ 2 * (γ ^ (-(s / 2)) / (1 - r₀)) := by
            gcongr
            exact div_nonneg (Real.rpow_pos_of_pos hγ.1 _).le (sub_pos.mpr hr₀_lt).le
        _ = c₂ := by dsimp [c₂]; ring
    have hthird_sum :
        ∑ j ∈ I_N N, ∑ k ∈ I_N N, (if k < j then M j * (C * γ ^ (j - k)) else 0) ≤
          C * c₃ * σ_N N := by
      have hinner : ∀ j ∈ I_N N,
          (∑ k ∈ I_N N, if k < j then M j * (C * γ ^ (j - k)) else 0) ≤ M j * (C * c₃) := by
        intro j _
        have hM_nn : 0 ≤ M j := (hM j).1.le
        have hsplit_ite : ∀ k : ℕ,
            (if k < j then M j * (C * γ ^ (j - k)) else 0) =
              M j * C * (if k < j then γ ^ (j - k) else 0) := fun k ↦ by
          split_ifs <;> ring
        calc
          (∑ k ∈ I_N N, if k < j then M j * (C * γ ^ (j - k)) else 0)
              = M j * C * ∑ k ∈ I_N N, (if k < j then γ ^ (j - k) else 0) := by
                simp_rw [hsplit_ite, ← Finset.mul_sum]
          _ = M j * C * ∑ k ∈ (I_N N).filter (· < j), γ ^ (j - k) := by
                rw [← Finset.sum_filter]
          _ ≤ M j * C * ∑ k ∈ Finset.range j, γ ^ (j - k) := by
                refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
                  (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
                  (fun _ _ _ ↦ pow_nonneg hγ.1.le _)) (mul_nonneg hM_nn hC.le)
          _ ≤ M j * C * c₃ := by
                exact mul_le_mul_of_nonneg_left (sum_range_pow_sub_le hγ.1 hγ.2 j)
                  (mul_nonneg hM_nn hC.le)
          _ = M j * (C * c₃) := by ring
      calc
        ∑ j ∈ I_N N, ∑ k ∈ I_N N, (if k < j then M j * (C * γ ^ (j - k)) else 0)
            ≤ ∑ j ∈ I_N N, M j * (C * c₃) := Finset.sum_le_sum hinner
        _ = C * c₃ * σ_N N := by rw [← Finset.sum_mul]; dsimp [σ_N]; ring
    have hpair_term : ∀ j ∈ I_N N, ∀ k ∈ I_N N,
        (if k < j then μ.real (R k ∩ R j) else 0) ≤
          (if k < j then (1 + ε₁ N) * (M k * M j) else 0) +
            (2 * K₂ * C ^ (s / 2) + K₃ * C ^ s) * (if k < j then r₀ ^ k else 0) +
            K₂ * (if k < j then M j * (C * γ ^ (j - k)) else 0) := by
      intro j _ k hk
      by_cases hkj : k < j
      · simp only [hkj, ↓reduceIte]
        have hkm : k + (j - k) = j := Nat.add_sub_cancel' hkj.le
        have h6 := hpair k (j - k)
        rw [hkm] at h6
        have hk_floor : a N ≤ k := (Finset.mem_Icc.mp hk).1
        have hrpow := rpow_half_le_of_ge_floor hγ.1 hγ.2 hs hN hk_floor
        have hsqrt_le : K₁ * Real.sqrt (C * γ ^ k) ≤ ε₁ N := by
          have hsq : Real.sqrt (C * γ ^ k) = Real.sqrt C * γ ^ ((k : ℝ) / 2) := by
            rw [Real.sqrt_mul hC.le, Real.sqrt_eq_rpow (γ ^ k), ← Real.rpow_natCast γ k,
              ← Real.rpow_mul hγ.1.le, mul_one_div]
          rw [hsq]
          dsimp [ε₁]
          exact (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hrpow.2 (Real.sqrt_nonneg _)) hK₁_pos.le).trans_eq
            (by ring)
        have hrpow_s2 : (C * γ ^ k) ^ (s / 2) = C ^ (s / 2) * r₀ ^ k := by
          rw [Real.mul_rpow hC.le (pow_nonneg hγ.1.le _)]
          dsimp [r₀]
          rw [← Real.rpow_natCast γ k, ← Real.rpow_natCast (γ ^ (s / 2)) k,
            ← Real.rpow_mul hγ.1.le, ← Real.rpow_mul hγ.1.le, mul_comm (k : ℝ) (s / 2)]
        have hrpow_s : (C * γ ^ k) ^ s ≤ C ^ s * r₀ ^ k := by
          rw [Real.mul_rpow hC.le (pow_nonneg hγ.1.le _)]
          have hγk_nn : 0 ≤ γ ^ k := pow_nonneg hγ.1.le _
          have hγk_le1 : γ ^ k ≤ 1 := pow_le_one₀ hγ.1.le hγ.2.le
          have hle_exp : (γ ^ k) ^ s ≤ (γ ^ k) ^ (s / 2) := by
            rcases eq_or_lt_of_le hγk_nn with h0 | hpos
            · rw [← h0, Real.zero_rpow hs.ne', Real.zero_rpow (half_pos hs).ne']
            · exact Real.rpow_le_rpow_of_exponent_ge hpos hγk_le1 (by linarith)
          have hr₀_eq : (γ ^ k) ^ (s / 2) = r₀ ^ k := by
            dsimp [r₀]
            rw [← Real.rpow_natCast γ k, ← Real.rpow_natCast (γ ^ (s / 2)) k,
              ← Real.rpow_mul hγ.1.le, ← Real.rpow_mul hγ.1.le, mul_comm (k : ℝ) (s / 2)]
          rw [hr₀_eq] at hle_exp
          exact mul_le_mul_of_nonneg_left hle_exp (Real.rpow_nonneg hC.le _)
        have hMk_nn : 0 ≤ M k := (hM k).1.le
        have hMk_le : M k ≤ 1 := (hM k).2.le
        have hMj_nn : 0 ≤ M j := (hM j).1.le
        have hMj_le : M j ≤ 1 := (hM j).2.le
        have h1 : M k * M j * (1 + K₁ * Real.sqrt (C * γ ^ k)) ≤ (1 + ε₁ N) * (M k * M j) := by
          have : 0 ≤ M k * M j := mul_nonneg hMk_nn hMj_nn
          nlinarith only [hsqrt_le, this]
        have h2 : K₂ * (M k * (C * γ ^ k) ^ (s / 2) + M j * (C * γ ^ k) ^ (s / 2)) ≤
            2 * K₂ * C ^ (s / 2) * r₀ ^ k := by
          rw [hrpow_s2]
          have hcs_nn : 0 ≤ C ^ (s / 2) * r₀ ^ k :=
            mul_nonneg (Real.rpow_nonneg hC.le _) (pow_nonneg hr₀_pos.le _)
          have hMk_u : M k * (C ^ (s / 2) * r₀ ^ k) ≤ C ^ (s / 2) * r₀ ^ k := by
            simpa using mul_le_mul_of_nonneg_right hMk_le hcs_nn
          have hMj_u : M j * (C ^ (s / 2) * r₀ ^ k) ≤ C ^ (s / 2) * r₀ ^ k := by
            simpa using mul_le_mul_of_nonneg_right hMj_le hcs_nn
          nlinarith only [hMk_u, hMj_u, hK₂_pos]
        have h3 : K₃ * (C * γ ^ k) ^ s ≤ K₃ * C ^ s * r₀ ^ k :=
          (mul_le_mul_of_nonneg_left hrpow_s hK₃_pos.le).trans_eq (by ring)
        linarith only [h6, h1, h2, h3]
      · simp [hkj]
    have hdouble_lt :
        ∑ j ∈ I_N N, ∑ k ∈ I_N N, (if k < j then μ.real (R k ∩ R j) else 0) ≤
          (1 + ε₁ N) * ∑ j ∈ I_N N, ∑ k ∈ I_N N, (if k < j then M k * M j else 0) +
            (2 * K₂ * C ^ (s / 2) + K₃ * C ^ s) *
              (∑ j ∈ I_N N, ∑ k ∈ I_N N, (if k < j then r₀ ^ k else 0)) +
            K₂ * (∑ j ∈ I_N N, ∑ k ∈ I_N N, (if k < j then M j * (C * γ ^ (j - k)) else 0)) := by
      have hsplit1 : ∀ j k : ℕ,
          (if k < j then (1 + ε₁ N) * (M k * M j) else 0) =
            (1 + ε₁ N) * (if k < j then M k * M j else 0) := fun j k ↦ by
        split_ifs <;> ring
      calc
        ∑ j ∈ I_N N, ∑ k ∈ I_N N, (if k < j then μ.real (R k ∩ R j) else 0)
            ≤ ∑ j ∈ I_N N, ∑ k ∈ I_N N,
                ((if k < j then (1 + ε₁ N) * (M k * M j) else 0) +
                  (2 * K₂ * C ^ (s / 2) + K₃ * C ^ s) * (if k < j then r₀ ^ k else 0) +
                  K₂ * (if k < j then M j * (C * γ ^ (j - k)) else 0)) :=
              Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun k hk ↦ hpair_term j hj k hk
        _ = (∑ j ∈ I_N N, ∑ k ∈ I_N N, (1 + ε₁ N) * (if k < j then M k * M j else 0)) +
              (∑ j ∈ I_N N, ∑ k ∈ I_N N,
                (2 * K₂ * C ^ (s / 2) + K₃ * C ^ s) * (if k < j then r₀ ^ k else 0)) +
              (∑ j ∈ I_N N, ∑ k ∈ I_N N,
                K₂ * (if k < j then M j * (C * γ ^ (j - k)) else 0)) := by
              simp_rw [hsplit1, Finset.sum_add_distrib]
        _ = _ := by
              simp_rw [← Finset.mul_sum]
    have hsq :
        2 * ∑ j ∈ I_N N, ∑ k ∈ I_N N, (if k < j then M k * M j else 0) ≤ σ_N N ^ 2 :=
      two_mul_sum_lt_mul_le_sq (I_N N) fun j ↦ (hM j).1.le
    have hε₁_nn : 0 ≤ 1 + ε₁ N := by
      have h1 : 0 ≤ ε₁ N :=
        mul_nonneg (mul_nonneg (mul_nonneg hK₁_pos.le (Real.sqrt_nonneg _))
          (Real.rpow_nonneg hγ.1.le _)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      linarith only [h1]
    have h1_step : 2 * ∑ j ∈ I_N N, ∑ k ∈ I_N N, (if k < j then μ.real (R k ∩ R j) else 0) ≤
        (1 + ε₁ N) * σ_N N ^ 2 + c_err + 2 * K₂ * C * c₃ * σ_N N := by
      have hA : (1 + ε₁ N) *
          (2 * ∑ j ∈ I_N N, ∑ k ∈ I_N N, (if k < j then M k * M j else 0)) ≤
            (1 + ε₁ N) * σ_N N ^ 2 := mul_le_mul_of_nonneg_left hsq hε₁_nn
      have hB : 2 * ((2 * K₂ * C ^ (s / 2) + K₃ * C ^ s) *
            ∑ j ∈ I_N N, ∑ k ∈ I_N N, (if k < j then r₀ ^ k else 0)) ≤ c_err := by
        have hpos_coeff : 0 ≤ 2 * K₂ * C ^ (s / 2) + K₃ * C ^ s :=
          add_nonneg (mul_nonneg (mul_nonneg (by positivity) hK₂_pos.le) (Real.rpow_nonneg hC.le _))
            (mul_nonneg hK₃_pos.le (Real.rpow_nonneg hC.le _))
        dsimp [c_err]
        nlinarith only [hgeom_sum, hpos_coeff]
      have hC_term : 2 * (K₂ *
            ∑ j ∈ I_N N, ∑ k ∈ I_N N, (if k < j then M j * (C * γ ^ (j - k)) else 0)) ≤
              2 * K₂ * C * c₃ * σ_N N := by
        nlinarith only [hthird_sum, hK₂_pos]
      linarith only [hdouble_lt, hA, hB, hC_term]
    have hS_ub := (hS_bounds N).2
    change ∑ j ∈ I_N N, ∑ k ∈ I_N N, μ.real (R j ∩ R k) ≤
        (1 + ε₁ N) * σ_N N ^ 2 + (1 + 2 * K₂ * C * c₃) * σ_N N + (c₁ + c_err)
    change ∑ j ∈ I_N N, ∑ k ∈ I_N N, μ.real (R j ∩ R k) =
        S_N N + 2 * ∑ j ∈ I_N N, ∑ k ∈ I_N N, (if k < j then μ.real (R k ∩ R j) else 0) at hsymm
    linarith only [hsymm, h1_step, hS_ub]
  have hε₁_tend : Tendsto ε₁ atTop (𝓝 0) := by
    have hpow : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-(1 / s))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (one_div_pos.mpr hs)).comp tendsto_natCast_atTop_atTop
    simpa [ε₁, mul_zero] using tendsto_const_nhds.mul hpow
  suffices hforall : ∀ t < (1 : ℝ), t ≤ μ.real (Filter.limsup U atTop) by
    have h1_le : (1 : ℝ) ≤ μ.real (Filter.limsup U atTop) := by
      by_contra! hlt
      linarith [hforall ((1 + μ.real (Filter.limsup U atTop)) / 2) (by linarith)]
    have hreal_eq : μ.real (twistedRecurrenceSet T μ M f) = 1 :=
      le_antisymm measureReal_le_one (h1_le.trans (measureReal_mono hlim_sub (measure_ne_top μ _)))
    rw [← ofReal_measureReal (h := measure_ne_top μ _), hreal_eq, ENNReal.ofReal_one]
  intro t ht
  rcases le_or_gt t 0 with ht0 | ht_pos
  · exact ht0.trans measureReal_nonneg
  · let δ : ℝ := (1 - t) / (2 * t)
    have hδ_pos : 0 < δ := div_pos (sub_pos.mpr ht) (by positivity)
    have hθ : t * (1 + δ) = (1 + t) / 2 := by
      dsimp [δ]
      field_simp [ht_pos.ne']
      ring
    let a₀ : ℝ := (1 - t) / 2
    have ha₀_pos : 0 < a₀ := by dsimp [a₀]; linarith only [ht]
    have ha₀_eq : 1 - t * (1 + δ) = a₀ := by dsimp [a₀]; linarith only [hθ]
    let B : ℝ := max (c₁ + 1) ((2 * c₁ + t * c₄ + t * c₅ + 1) / a₀ + 1)
    have hB_c₁ : c₁ + 1 ≤ B := le_max_left _ _
    have hB_quad : (2 * c₁ + t * c₄ + t * c₅ + 1) / a₀ + 1 ≤ B := le_max_right _ _
    have hB_ge_one : 1 ≤ B := le_trans (by linarith only [hc₁_pos]) hB_c₁
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hε₁_tend.eventually_le_const hδ_pos)
    let N₀ : ℕ := max N₁ 1
    have hfreq_B : ∃ᶠ N in atTop, B ≤ σ_N N := by
      by_contra hnot
      rw [Filter.not_frequently] at hnot
      have hle_ereal : Filter.limsup (fun N : ℕ ↦ (σ_N N : EReal)) atTop ≤ (B : EReal) := by
        have hbd : IsBoundedUnder (· ≥ ·) atTop (fun N : ℕ ↦ (σ_N N : EReal)) :=
          isBoundedUnder_of ⟨⊥, fun _ ↦ bot_le⟩
        refine limsup_le_of_le hbd.isCobounded_le ?_
        filter_upwards [hnot] with N hN
        exact EReal.coe_le_coe_iff.mpr (le_of_not_ge hN)
      have hdiv_q := hdiv q hq_pos
      change Filter.limsup (fun N : ℕ ↦ (σ_N N : EReal)) atTop = ⊤ at hdiv_q
      rw [hdiv_q] at hle_ereal
      exact (EReal.coe_lt_top B).not_ge hle_ereal
    have hfreq_t : ∃ᶠ N in atTop, t ≤ μ.real (U N) := by
      refine (hfreq_B.and_eventually (eventually_ge_atTop N₀)).mono fun N ⟨hBN, hNN₀⟩ ↦ ?_
      have hN_ge_1 : 1 ≤ N := le_trans (le_max_right _ _) hNN₀
      have hN_ge_N₁ : N₁ ≤ N := le_trans (le_max_left _ _) hNN₀
      have hε₁_le : ε₁ N ≤ δ := hN₁ N hN_ge_N₁
      have hσ_ge1 : 1 ≤ σ_N N := hB_ge_one.trans hBN
      have hσ_gt_c₁ : 0 < σ_N N - c₁ := by linarith only [hB_c₁, hBN]
      have hS_pos : 0 < S_N N := lt_of_lt_of_le hσ_gt_c₁ (hS_bounds N).1
      have hchung := ProbabilityTheory.div_le_measureReal_biUnion_of_sum_pos μ (I_N N) R
        (fun j _ ↦ hR_meas j) hS_pos
      change (S_N N) ^ 2 / (∑ j ∈ I_N N, ∑ k ∈ I_N N, μ.real (R j ∩ R k)) ≤ μ.real (U N)
        at hchung
      have hdiag_le : S_N N ≤ ∑ j ∈ I_N N, ∑ k ∈ I_N N, μ.real (R j ∩ R k) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hsingle : μ.real (R j ∩ R j) ≤ ∑ k ∈ I_N N, μ.real (R j ∩ R k) :=
          Finset.single_le_sum (f := fun k ↦ μ.real (R j ∩ R k))
            (fun _ _ ↦ measureReal_nonneg) hj
        rwa [Set.inter_self] at hsingle
      have hCN_pos : 0 < ∑ j ∈ I_N N, ∑ k ∈ I_N N, μ.real (R j ∩ R k) :=
        lt_of_lt_of_le hS_pos hdiag_le
      have hCN_le :
          ∑ j ∈ I_N N, ∑ k ∈ I_N N, μ.real (R j ∩ R k) ≤
            (1 + δ) * σ_N N ^ 2 + c₄ * σ_N N + c₅ := by
        have h1 := hC_bound hN_ge_1
        have hsq_nn : 0 ≤ σ_N N ^ 2 := sq_nonneg _
        have hmul : ε₁ N * σ_N N ^ 2 ≤ δ * σ_N N ^ 2 := mul_le_mul_of_nonneg_right hε₁_le hsq_nn
        linarith only [h1, hmul]
      have hS_sq : (σ_N N - c₁) ^ 2 ≤ (S_N N) ^ 2 := by
        have h1 : σ_N N - c₁ ≤ S_N N := (hS_bounds N).1
        have h2 : 0 ≤ σ_N N - c₁ := hσ_gt_c₁.le
        nlinarith only [h1, h2]
      have hpoly : t * ((1 + δ) * σ_N N ^ 2 + c₄ * σ_N N + c₅) ≤ (σ_N N - c₁) ^ 2 := by
        have hσ_pos : 0 < σ_N N := lt_of_lt_of_le zero_lt_one hσ_ge1
        have ha₀_mul : 2 * c₁ + t * c₄ + t * c₅ + 1 ≤ a₀ * σ_N N := by
          have h1 : (2 * c₁ + t * c₄ + t * c₅ + 1) / a₀ ≤ σ_N N := by linarith only [hB_quad, hBN]
          exact ((div_le_iff₀ ha₀_pos).mp h1).trans_eq (mul_comm _ _)
        have hc₅_le : t * c₅ ≤ t * c₅ * σ_N N := by
          have h1 : 0 ≤ t * c₅ := mul_nonneg ht_pos.le hc₅_pos.le
          exact le_mul_of_one_le_right h1 hσ_ge1
        have hdiff :
            (σ_N N - c₁) ^ 2 - t * ((1 + δ) * σ_N N ^ 2 + c₄ * σ_N N + c₅) =
              a₀ * σ_N N ^ 2 - (2 * c₁ + t * c₄) * σ_N N + (c₁ ^ 2 - t * c₅) := by
          rw [← ha₀_eq]
          ring
        have hquad_ge : (2 * c₁ + t * c₄ + t * c₅ + 1) * σ_N N ≤ a₀ * σ_N N ^ 2 := by
          have h1 := mul_le_mul_of_nonneg_right ha₀_mul hσ_pos.le
          linarith only [h1, show a₀ * σ_N N * σ_N N = a₀ * σ_N N ^ 2 by ring]
        have hnonneg : 0 ≤ a₀ * σ_N N ^ 2 - (2 * c₁ + t * c₄) * σ_N N + (c₁ ^ 2 - t * c₅) := by
          have hc₁_sq : 0 ≤ c₁ ^ 2 := sq_nonneg c₁
          linarith only [hquad_ge, hc₅_le, hc₁_sq, hσ_pos]
        linarith only [hdiff, hnonneg]
      have hfrac : t ≤ (S_N N) ^ 2 / (∑ j ∈ I_N N, ∑ k ∈ I_N N, μ.real (R j ∩ R k)) := by
        rw [le_div_iff₀ hCN_pos]
        exact (mul_le_mul_of_nonneg_left hCN_le ht_pos.le).trans (hpoly.trans hS_sq)
      exact hfrac.trans hchung
    exact ProbabilityTheory.le_measureReal_limsup_of_frequently_le
      (fun N ↦ (hU_meas N).nullMeasurableSet) hfreq_t

end Divergence

end Papers.arxiv_2301_04736
