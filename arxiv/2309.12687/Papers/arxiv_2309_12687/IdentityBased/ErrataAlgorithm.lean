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

public import Papers.arxiv_2309_12687.IdentityBased.ErrataAlgorithmSetup

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Counterexample to Unshifted Identity-Based Soundness (`\label{thm:correctness_identitybased}`)

This module completes the counterexample on canonical model objects refuting the literal unshifted
`δ`-PC claim `\label{thm:correctness_identitybased}` for `ibcmeAlg` in `revised_identity.tex`
(`arXiv:2309.12687v1`), building on `thetaAlg`, `algPartition`, and `idFullMeasure_goodTraj_gt`
from `ErrataAlgorithmSetup.lean`.

## Main declarations

- `erratum_thm_correctness_identitybased`: refutation of literal `δ`-PC soundness for `ibcmeAlg`
  under all standing model assumptions (`K = 90`, `α = 1`, `ℕ_+`-supported `thetaAlg`,
  `δ = 10⁻¹⁹`, ordered `algPartition`).

## Source correspondence

From `revised_identity.tex` and
`revised_appendix_identitybased.tex` (`arXiv:2309.12687v1`): `\label{alg:identitybased}` and
`\label{thm:correctness_identitybased}`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2309_12687

section PathwiseCounts

private lemma distinctCountAt_le_sizes (ω : ℕ → PopMember algSizes) (t : ℕ) (j : Fin 90) :
    distinctCountAt j t (obsFromMember algSizes ω) ≤ algSizes j := by
  rw [distinctCountAt_def]
  let A : Finset ℕ := (Finset.range t).filter fun s ↦ obsFromMember algSizes ω s = (j, true)
  let f : ℕ → ℕ := fun s ↦ (ω s).idx.1
  have hmaps : Set.MapsTo f (A : Set ℕ) (Finset.range (algSizes j) : Set ℕ) := by
    intro s hs
    have hs' := Finset.mem_filter.mp (Finset.mem_coe.mp hs)
    rw [obsFromMember_def, Prod.ext_iff] at hs'
    have hcomm : (ω s).comm = j := hs'.2.1
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (hcomm ▸ (ω s).idx.2))
  have hinj : Set.InjOn f (A : Set ℕ) := by
    intro s₁ hs₁ s₂ hs₂ hfeq
    have h1 := Finset.mem_filter.mp (Finset.mem_coe.mp hs₁)
    have h2 := Finset.mem_filter.mp (Finset.mem_coe.mp hs₂)
    rw [obsFromMember_def, Prod.ext_iff, decide_eq_true_eq] at h1 h2
    have hmeq : ω s₁ = ω s₂ := by
      cases hm1 : ω s₁ with | mk c₁ i₁ =>
        cases hm2 : ω s₂ with | mk c₂ i₂ =>
          have hc1 : c₁ = j := by simpa [hm1] using h1.2.1
          have hc2 : c₂ = j := by simpa [hm2] using h2.2.1
          have hi : i₁.1 = i₂.1 := by
            dsimp only [f] at hfeq
            rw [hm1, hm2] at hfeq
            exact hfeq
          subst hc1; subst hc2
          exact PopMember.ext rfl (heq_of_eq (Fin.ext hi))
    rcases lt_trichotomy s₁ s₂ with h | rfl | h
    · exact absurd hmeq (h2.2.2 s₁ h)
    · rfl
    · exact absurd hmeq.symm (h1.2.2 s₂ h)
  exact (Finset.card_le_card_of_injOn f hmaps hinj).trans_eq (Finset.card_range _)

private lemma distinctCountAt_zero_eq_one {ω : ℕ → PopMember algSizes} (hω : ω ∈ goodTraj)
    {s : ℕ} (hs1 : 1 ≤ s) (hs640 : s ≤ 640) :
    distinctCountAt 0 s (obsFromMember algSizes ω) = 1 := by
  rcases mem_goodTraj.mp hω with ⟨h0, h1, h639, hbad, _, _⟩
  rw [distinctCountAt_def]
  have hsub : (Finset.range s).filter
      (fun r ↦ obsFromMember algSizes ω r = (0, true)) = {0} := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, obsFromMember_def, Prod.ext_iff,
      decide_eq_true_eq, Finset.mem_singleton]
    refine ⟨fun ⟨hrs, hcomm, hnew⟩ ↦ ?_, fun hr ↦ ?_⟩
    · by_contra hr0
      by_cases hr1 : r = 1
      · subst hr1; rw [h1, m10_comm] at hcomm; revert hcomm; decide
      · by_cases hr639 : r = 639
        · subst hr639; rw [h639, m89_comm] at hcomm; revert hcomm; decide
        · have hrm : r ∈ I_mid := by rw [I_mid_def]; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          have hreq : ω r = m00 := mem_badASet_comm_zero_eq (hbad r hrm) hcomm
          exact hnew 0 (by omega) (h0.trans hreq.symm)
    · subst hr; exact ⟨hs1, by rw [h0, m00_comm], fun q hq ↦ absurd hq (Nat.not_lt_zero q)⟩
  rw [hsub, Finset.card_singleton]

private lemma distinctCountAt_one_ge_one {ω : ℕ → PopMember algSizes} (hω : ω ∈ goodTraj)
    {s : ℕ} (hs2 : 2 ≤ s) :
    1 ≤ distinctCountAt 1 s (obsFromMember algSizes ω) := by
  rcases mem_goodTraj.mp hω with ⟨h0, h1, _⟩
  rw [distinctCountAt_def]
  refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs2, ?_⟩⟩
  rw [obsFromMember_def, Prod.ext_iff, decide_eq_true_eq]
  refine ⟨by rw [h1, m10_comm], fun q hq ↦ ?_⟩
  have hq0 : q = 0 := by omega
  subst hq0; rw [h0, h1]; exact m00_ne_m10

private lemma distinctCountAt_89_eq_zero {ω : ℕ → PopMember algSizes} (hω : ω ∈ goodTraj)
    {s : ℕ} (hs : s ≤ 639) :
    distinctCountAt 89 s (obsFromMember algSizes ω) = 0 := by
  rcases mem_goodTraj.mp hω with ⟨h0, h1, _, hbad, _, _⟩
  rw [distinctCountAt_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro r hr
  have hrs : r < 639 := lt_of_lt_of_le (Finset.mem_range.mp hr) hs
  rw [obsFromMember_def, Prod.ext_iff]
  rintro ⟨hcomm, _⟩
  by_cases hr0 : r = 0
  · subst hr0; simp [h0] at hcomm
  · by_cases hr1 : r = 1
    · subst hr1; simp [h1] at hcomm
    · have hrm : r ∈ I_mid := by rw [I_mid_def]; exact Finset.mem_Ico.mpr ⟨by omega, hrs⟩
      exact mem_badASet_comm_ne_89 (hbad r hrm) hcomm

private lemma distinctCountAt_le_two_of_goodTraj {ω : ℕ → PopMember algSizes} (hω : ω ∈ goodTraj)
    {s : ℕ} (hs1 : 1 ≤ s) (hs640 : s ≤ 640) (j : Fin 90) :
    distinctCountAt j s (obsFromMember algSizes ω) ≤ if j = 1 then 2 else 1 := by
  by_cases hj0 : j = 0
  · subst hj0
    rw [distinctCountAt_zero_eq_one hω hs1 hs640]
    simp
  · by_cases hj1 : j = 1
    · subst hj1
      simpa [algSizes_one] using distinctCountAt_le_sizes ω s 1
    · rw [ite_eq_right hj1]
      simpa [algSizes_eq_one hj0 hj1] using distinctCountAt_le_sizes ω s j

private lemma distinctCountAt_640_eq {ω : ℕ → PopMember algSizes} (hω : ω ∈ goodTraj) (j : Fin 90) :
    distinctCountAt j 640 (obsFromMember algSizes ω) = if j = 1 then 2 else 1 := by
  rcases mem_goodTraj.mp hω with ⟨h0, h1, h639, hbad, hmust, _⟩
  by_cases hj0 : j = 0
  · subst hj0
    rw [distinctCountAt_zero_eq_one hω (by decide) le_rfl]
    simp
  · by_cases hj1 : j = 1
    · subst hj1
      have hle : distinctCountAt 1 640 (obsFromMember algSizes ω) ≤ 2 := by
        simpa [algSizes_one] using distinctCountAt_le_sizes ω 640 1
      obtain ⟨r₀, hr₀_mid, hr₀_eq⟩ := hmust m11 m11_mem_mustHitSet
      let hits := I_mid.filter fun r ↦ ω r = m11
      have hhits_ne : hits.Nonempty := ⟨r₀, Finset.mem_filter.mpr ⟨hr₀_mid, hr₀_eq⟩⟩
      let r₁ := hits.min' hhits_ne
      have hr₁_mem := Finset.mem_filter.mp (Finset.min'_mem hits hhits_ne)
      have hr₁_ico : r₁ ∈ Finset.Ico 2 639 := I_mid_def ▸ hr₁_mem.1
      have hr₁_eq : ω r₁ = m11 := hr₁_mem.2
      have h1_mem : 1 ∈ (Finset.range 640).filter
          (fun s ↦ obsFromMember algSizes ω s = (1, true)) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by decide), ?_⟩
        rw [obsFromMember_def, Prod.ext_iff, decide_eq_true_eq]
        refine ⟨by rw [h1, m10_comm], fun q hq ↦ ?_⟩
        have hq0 : q = 0 := by omega
        subst hq0; rw [h0, h1]; exact m00_ne_m10
      have hr₁_obs : r₁ ∈ (Finset.range 640).filter
          (fun s ↦ obsFromMember algSizes ω s = (1, true)) := by
        have hr₁_ge : 2 ≤ r₁ := (Finset.mem_Ico.mp hr₁_ico).1
        have hr₁_lt : r₁ < 639 := (Finset.mem_Ico.mp hr₁_ico).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
        rw [obsFromMember_def, Prod.ext_iff, decide_eq_true_eq]
        refine ⟨by rw [hr₁_eq, m11_comm], fun q hq ↦ ?_⟩
        rw [hr₁_eq]
        by_cases hq0 : q = 0
        · subst hq0; rw [h0]; exact m11_ne_m00.symm
        · by_cases hq1 : q = 1
          · subst hq1; rw [h1]; exact m11_ne_m10.symm
          · intro hqm
            have hq_mid : q ∈ I_mid := by
              rw [I_mid_def]; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
            have hq_mem : q ∈ hits := Finset.mem_filter.mpr ⟨hq_mid, hqm⟩
            exact absurd (Finset.min'_le hits q hq_mem) (not_le_of_gt hq)
      have hge2 : 2 ≤ distinctCountAt 1 640 (obsFromMember algSizes ω) := by
        rw [distinctCountAt_def]
        have hne : (1 : ℕ) ≠ r₁ := by have := (Finset.mem_Ico.mp hr₁_ico).1; omega
        have hsub : ({1, r₁} : Finset ℕ) ⊆ (Finset.range 640).filter
            (fun s ↦ obsFromMember algSizes ω s = (1, true)) := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx1
          · exact h1_mem
          · rw [Finset.mem_singleton.mp hx1]; exact hr₁_obs
        calc 2 = ({1, r₁} : Finset ℕ).card := (Finset.card_pair hne).symm
          _ ≤ _ := Finset.card_le_card hsub
      simp only [↓reduceIte]
      omega
    · have hj_size : algSizes j = 1 := algSizes_eq_one hj0 hj1
      have hle : distinctCountAt j 640 (obsFromMember algSizes ω) ≤ 1 := by
        simpa [hj_size] using distinctCountAt_le_sizes ω 640 j
      rw [ite_eq_right hj1]
      by_cases hj89 : j = 89
      · subst hj89
        have h639_mem : 639 ∈ (Finset.range 640).filter
            (fun s ↦ obsFromMember algSizes ω s = (89, true)) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by decide), ?_⟩
          rw [obsFromMember_def, Prod.ext_iff, decide_eq_true_eq]
          refine ⟨by rw [h639, m89_comm], fun q hq ↦ ?_⟩
          rw [h639]
          by_cases hq0 : q = 0
          · subst hq0; rw [h0]; exact m00_ne_m89
          · by_cases hq1 : q = 1
            · subst hq1; rw [h1]; exact m10_ne_m89
            · intro hqm
              have hc : (ω q).comm = 89 := (congrArg PopMember.comm hqm).trans m89_comm
              have hqm_mid : q ∈ I_mid := by
                rw [I_mid_def]; exact Finset.mem_Ico.mpr ⟨by omega, hq⟩
              exact mem_badASet_comm_ne_89 (hbad q hqm_mid) hc
        have hge1 : 1 ≤ distinctCountAt 89 640 (obsFromMember algSizes ω) :=
          Finset.card_pos.mpr ⟨639, h639_mem⟩
        omega
      · let mj : PopMember algSizes := ⟨j, ⟨0, by omega⟩⟩
        have hmj_mem : mj ∈ mustHitSet := by
          rw [mem_mustHitSet, mem_badASet]
          refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
          · intro h; exact hj0 ((congrArg PopMember.comm h).trans m01_comm)
          · intro h; exact hj0 ((congrArg PopMember.comm h).trans m02_comm)
          · intro h; exact hj89 ((congrArg PopMember.comm h).trans m89_comm)
          · intro h; exact hj0 ((congrArg PopMember.comm h).trans m00_comm)
          · intro h; exact hj1 ((congrArg PopMember.comm h).trans m10_comm)
        obtain ⟨r₀, hr₀_mid, hr₀_eq⟩ := hmust mj hmj_mem
        let hits := I_mid.filter fun r ↦ ω r = mj
        have hhits_ne : hits.Nonempty := ⟨r₀, Finset.mem_filter.mpr ⟨hr₀_mid, hr₀_eq⟩⟩
        let r₁ := hits.min' hhits_ne
        have hr₁_mem := Finset.mem_filter.mp (Finset.min'_mem hits hhits_ne)
        have hr₁_ico : r₁ ∈ Finset.Ico 2 639 := I_mid_def ▸ hr₁_mem.1
        have hr₁_obs : r₁ ∈ (Finset.range 640).filter
            (fun s ↦ obsFromMember algSizes ω s = (j, true)) := by
          have hr₁_lt : r₁ < 639 := (Finset.mem_Ico.mp hr₁_ico).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
          rw [obsFromMember_def, Prod.ext_iff, decide_eq_true_eq]
          refine ⟨by rw [hr₁_mem.2], fun q hq ↦ ?_⟩
          rw [hr₁_mem.2]
          by_cases hq0 : q = 0
          · subst hq0; rw [h0]; intro hqm
            exact hj0 ((congrArg PopMember.comm hqm).symm.trans m00_comm)
          · by_cases hq1 : q = 1
            · subst hq1; rw [h1]; intro hqm
              exact hj1 ((congrArg PopMember.comm hqm).symm.trans m10_comm)
            · intro hqm
              have hqm_mid : q ∈ I_mid := by
                rw [I_mid_def]; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
              exact absurd (Finset.min'_le hits q (Finset.mem_filter.mpr ⟨hqm_mid, hqm⟩))
                (not_le_of_gt hq)
        have hge1 : 1 ≤ distinctCountAt j 640 (obsFromMember algSizes ω) :=
          Finset.card_pos.mpr ⟨r₁, hr₁_obs⟩
        omega

private lemma distinctMode_640_eq_one {ω : ℕ → PopMember algSizes} (hω : ω ∈ goodTraj) :
    distinctMode 640 (obsFromMember algSizes ω) = 1 := by
  by_contra hne
  have hspec := distinctMode_spec 640 (obsFromMember algSizes ω) 1
  rw [distinctCountAt_640_eq hω, distinctCountAt_640_eq hω, ite_eq_right hne] at hspec
  simp at hspec

private lemma nimeZ_lt_nimeBeta_of_goodTraj {ω : ℕ → PopMember algSizes} (hω : ω ∈ goodTraj)
    {s : ℕ} (hs1 : 1 ≤ s) (hs640 : s ≤ 640) :
    nimeZ (by decide : 2 ≤ 90) s (fun r ↦ (obsFromMember algSizes ω r).1) <
      nimeBeta 90 ((1 / 10 ^ 19 : ℝ) / 2) := by
  have hle1 := nimeZ_le_countAt_mul_log_two (by decide : 2 ≤ 90) hs1
    (fun r ↦ (obsFromMember algSizes ω r).1)
  have hcnt : (countAt (empMode s fun r ↦ (obsFromMember algSizes ω r).1) s
      (fun r ↦ (obsFromMember algSizes ω r).1) : ℝ) ≤ 70 := by
    exact_mod_cast countAt_le_70_of_goodTraj hω hs640 _
  have hle2 : (countAt (empMode s fun r ↦ (obsFromMember algSizes ω r).1) s
      (fun r ↦ (obsFromMember algSizes ω r).1) : ℝ) * Real.log 2 ≤ (70 : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_right hcnt (Real.log_pos one_lt_two).le
  exact (hle1.trans hle2).trans_lt seventy_mul_log_two_lt_nimeBeta

end PathwiseCounts

section AnalyticHelpers

private lemma log_two_gt : (693147 / 1000000 : ℝ) < Real.log 2 :=
  lt_trans (by norm_num) Real.log_two_gt_d9

private lemma log_two_lt : Real.log 2 < (693148 / 1000000 : ℝ) :=
  lt_trans Real.log_two_lt_d9 (by norm_num)

private lemma one_sub_inv_le_log {x : ℝ} (hx : 0 < x) : 1 - 1 / x ≤ Real.log x := by
  have h := Real.log_le_sub_one_of_pos (one_div_pos.mpr hx)
  rw [one_div, Real.log_inv] at h
  rw [one_div]
  linarith

private lemma truncAvgNum_one {K : ℕ} (θ : PMF ℕ) {S : Fin K → ℕ} (hS : ∀ j, 1 ≤ S j) (t : ℕ) :
    truncAvgNum 1 θ S t = idLikelihoodNumNoRep S S t * priorD θ S := by
  have hsupp : truncSupport 1 S = {S} := by
    ext d'
    simp only [mem_truncSupport, one_mul, Finset.mem_singleton]
    exact ⟨fun h ↦ funext fun j ↦ le_antisymm (h j).2.2 (h j).2.1,
      fun h j ↦ by subst h; exact ⟨hS j, le_rfl, le_rfl⟩⟩
  rw [truncAvgNum_def, hsupp, Finset.sum_singleton]

private lemma integral_log_sub_eq {s d' : ℝ} :
    ∫ v in (-1 : ℝ)..s, Real.log (d' - v) =
      (d' + 1) * Real.log (d' + 1) - (d' - s) * Real.log (d' - s) - (s + 1) := by
  rw [intervalIntegral.integral_comp_sub_left Real.log d', integral_log, sub_neg_eq_add]
  ring

private lemma integral_log_sub_mono {s x y : ℝ} (hs : -1 ≤ s) (hx : s < x) (hxy : x ≤ y) :
    ∫ v in (-1 : ℝ)..s, Real.log (x - v) ≤ ∫ v in (-1 : ℝ)..s, Real.log (y - v) := by
  have hint : ∀ z : ℝ, s < z → IntervalIntegrable (fun v ↦ Real.log (z - v)) volume (-1) s :=
    fun z hsz ↦ ContinuousOn.intervalIntegrable (by
      rw [Set.uIcc_of_le hs]
      exact ContinuousOn.log (continuous_const.sub continuous_id).continuousOn fun v hv ↦ by
        linarith [hv.2])
  exact intervalIntegral.integral_mono_on hs (hint x hx) (hint y (lt_of_lt_of_le hx hxy))
    fun v hv ↦ Real.log_le_log (by linarith [hv.2]) (by linarith)

end AnalyticHelpers

section AtStop640

private lemma g1_at_640_formula {S : Fin 90 → ℕ} {a b : Fin 90} (hab : a ≠ b)
    (hS : ∀ j : Fin 90, S j = if j = 1 then 2 else 1) (ha : a = 1) (γ : ℝ) :
    g1Fun S a b γ = Real.log (1 / γ) *
      (((88 : ℝ) + γ * 88) / (1 - γ) + (3 + 2 * γ ^ 2 + rFun 2 1 γ) / (1 - γ ^ 2)) := by
  have hSpos : ∀ j : Fin 90, 0 < S j := fun j ↦ by rw [hS j]; split_ifs <;> omega
  have hobs : obsSet S = Finset.univ := obsSet_eq_univ_of_pos hSpos
  have hSa : S a = 2 := by rw [ha, hS 1]; simp
  have hSb : S b = 1 := by
    rw [hS b, ite_eq_right (fun h ↦ hab (ha.trans h.symm))]
  have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  have hU_card : (((Finset.univ.erase a).erase b).card : ℝ) = 88 := by
    rw [Finset.card_erase_of_mem hb_mem, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ, Fintype.card_fin]
    norm_num
  have hU_sum : ∑ j ∈ (Finset.univ.erase a).erase b, (S j : ℝ) = 88 := by
    have hc : ∑ j ∈ (Finset.univ.erase a).erase b, (S j : ℝ) =
        ∑ _j ∈ (Finset.univ.erase a).erase b, (1 : ℝ) :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hja : j ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        rw [hS j, ite_eq_right (ha ▸ hja), Nat.cast_one]
    rw [hc, Finset.sum_const, nsmul_eq_mul, mul_one, hU_card]
  rw [g1Fun_def, hobs, hU_sum, hU_card, hSa, hSb]
  norm_num

private lemma sum_eq_91_of_S640 {S : Fin 90 → ℕ}
    (hS : ∀ j : Fin 90, S j = if j = 1 then 2 else 1) : ∑ j : Fin 90, S j = 91 := by
  rw [Finset.sum_congr rfl fun j _ ↦ hS j,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : Fin 90))]
  simp only [↓reduceIte]
  have hrest : ∑ j ∈ Finset.univ.erase (1 : Fin 90), (if j = 1 then 2 else 1) = 89 := by
    have hc : ∑ j ∈ Finset.univ.erase (1 : Fin 90), (if j = 1 then 2 else 1) =
        ∑ _j ∈ Finset.univ.erase (1 : Fin 90), (1 : ℕ) :=
      Finset.sum_congr rfl fun j hj ↦ by rw [ite_eq_right (Finset.mem_erase.mp hj).1]
    rw [hc, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  omega

private lemma gammaZero_640_bounds {S : Fin 90 → ℕ} {a b : Fin 90} (hab : a ≠ b)
    (hS : ∀ j : Fin 90, S j = if j = 1 then 2 else 1) (ha : a = 1) :
    (1 / 1250 : ℝ) < gammaZero S a b 640 ∧ gammaZero S a b 640 < (1 / 1000 : ℝ) := by
  have hSpos : ∀ j : Fin 90, 1 ≤ S j := fun j ↦ by rw [hS j]; split_ifs <;> omega
  have hsum : ∑ j : Fin 90, S j = 91 := sum_eq_91_of_S640 hS
  have hcoll : ∑ j : Fin 90, S j + 90 < 640 := by omega
  obtain ⟨hγ_mem, hγ_eq⟩ := gammaZero_spec (by decide : 2 ≤ 90) hSpos hab hcoll
  push_cast at hγ_eq
  have hanti := lemma_g_gamma hSpos a b
  have hlo : (640 : ℝ) < g1Fun S a b (1 / 1250) := by
    rw [g1_at_640_formula hab hS ha]
    have hr1 : (1 : ℝ) ≤ rFun 2 1 (1 / 1250) := by
      rw [rFun_def]; exact Real.le_sqrt_of_sq_le (by norm_num)
    have hlog1250 : (711 / 100 : ℝ) < Real.log (1 / (1 / 1250 : ℝ)) := by
      have h1250 : 1 / (1 / 1250 : ℝ) = (2 : ℝ) ^ 10 * (1250 / 1024 : ℝ) := by norm_num
      rw [h1250, Real.log_mul (by positivity) (by positivity), Real.log_pow]
      have hfrac := one_sub_inv_le_log (by norm_num : (0 : ℝ) < 1250 / 1024)
      push_cast
      linarith only [hfrac, log_two_gt]
    have hbr : (92 : ℝ) < ((88 : ℝ) + (1 / 1250) * 88) / (1 - 1 / 1250) +
        (3 + 2 * (1 / 1250 : ℝ) ^ 2 + rFun 2 1 (1 / 1250)) / (1 - (1 / 1250 : ℝ) ^ 2) := by
      have h1 : (3 + 2 * (1 / 1250 : ℝ) ^ 2 + 1) / (1 - (1 / 1250 : ℝ) ^ 2) ≤
          (3 + 2 * (1 / 1250 : ℝ) ^ 2 + rFun 2 1 (1 / 1250)) / (1 - (1 / 1250 : ℝ) ^ 2) :=
        div_le_div_of_nonneg_right (by linarith only [hr1]) (by norm_num)
      linarith only [h1]
    nlinarith only [hlog1250, hbr]
  have hhi : g1Fun S a b (1 / 1000) < (640 : ℝ) := by
    rw [g1_at_640_formula hab hS ha]
    have hr_ub : rFun 2 1 (1 / 1000) ≤ 1000012 / 1000000 := by
      rw [rFun_def]; exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hlog1000 : Real.log (1 / (1 / 1000 : ℝ)) < 693148 / 100000 := by
      have h1 : Real.log (1 / (1 / 1000 : ℝ)) < Real.log ((2 : ℝ) ^ 10) :=
        Real.log_lt_log (by norm_num) (by norm_num)
      rw [Real.log_pow] at h1
      push_cast at h1
      linarith only [h1, log_two_lt]
    have hbr : ((88 : ℝ) + (1 / 1000) * 88) / (1 - 1 / 1000) +
        (3 + 2 * (1 / 1000 : ℝ) ^ 2 + rFun 2 1 (1 / 1000)) / (1 - (1 / 1000 : ℝ) ^ 2) <
          9218 / 100 := by
      have h1 : (3 + 2 * (1 / 1000 : ℝ) ^ 2 + rFun 2 1 (1 / 1000)) / (1 - (1 / 1000 : ℝ) ^ 2) ≤
          (3 + 2 * (1 / 1000 : ℝ) ^ 2 + 1000012 / 1000000) / (1 - (1 / 1000 : ℝ) ^ 2) :=
        div_le_div_of_nonneg_right (by linarith only [hr_ub]) (by norm_num)
      linarith only [h1]
    have hlog_nn : 0 ≤ Real.log (1 / (1 / 1000 : ℝ)) := (Real.log_pos (by norm_num)).le
    have hbr_nn : 0 ≤ ((88 : ℝ) + (1 / 1000) * 88) / (1 - 1 / 1000) +
        (3 + 2 * (1 / 1000 : ℝ) ^ 2 + rFun 2 1 (1 / 1000)) / (1 - (1 / 1000 : ℝ) ^ 2) := by
      have hrp : 0 ≤ rFun 2 1 (1 / 1000) := Real.sqrt_nonneg _
      positivity
    nlinarith only [hlog1000, hbr, hlog_nn, hbr_nn]
  refine ⟨?_, ?_⟩
  · by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq] at hγ_eq; linarith only [hγ_eq, hlo]
    · have hgt := hanti hγ_mem ⟨by norm_num, by norm_num⟩ hlt
      linarith only [hgt, hγ_eq, hlo]
  · by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [← heq] at hγ_eq; linarith only [hγ_eq, hhi]
    · have hgt := hanti ⟨by norm_num, by norm_num⟩ hγ_mem hlt
      linarith only [hgt, hγ_eq, hhi]

private lemma idY_gt_nimeBeta_at_640 {ω : ℕ → PopMember algSizes} (hω : ω ∈ goodTraj) :
    nimeBeta 90 ((1 / 10 ^ 19 : ℝ) / 2) <
      idY (by decide : 2 ≤ 90) 1 thetaAlg 640 (obsFromMember algSizes ω) := by
  set y := obsFromMember algSizes ω
  set S : Fin 90 → ℕ := fun j ↦ distinctCountAt j 640 y
  set a := distinctMode 640 y
  set b := distinctRunnerUp (by decide : 2 ≤ 90) 640 y
  have hS : ∀ j : Fin 90, S j = if j = 1 then 2 else 1 := distinctCountAt_640_eq hω
  have ha : a = 1 := distinctMode_640_eq_one hω
  have hab : a ≠ b := (distinctRunnerUp_ne (by decide : 2 ≤ 90) 640 y).symm
  have hSa : S a = 2 := by rw [ha, hS 1]; simp
  have hSb : S b = 1 := by rw [hS b, ite_eq_right (fun h ↦ hab (ha.trans h.symm))]
  have hSpos : ∀ j : Fin 90, 0 < S j := fun j ↦ by rw [hS j]; split_ifs <;> omega
  have hobs : obsSet S = Finset.univ := obsSet_eq_univ_of_pos hSpos
  have hsumS : ∑ j : Fin 90, S j = 91 := sum_eq_91_of_S640 hS
  set γ₀ := gammaZero S a b 640
  obtain ⟨hγ_lo, hγ_hi⟩ := gammaZero_640_bounds hab hS ha
  have hγ_mem : γ₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith only [hγ_lo], by linarith only [hγ_hi]⟩
  have hbeta_ub : nimeBeta 90 ((1 / 10 ^ 19 : ℝ) / 2) < 4922 / 100 := by
    have hb : nimeBeta 90 ((1 / 10 ^ 19 : ℝ) / 2) = Real.log (178 * 10 ^ 19) := by
      rw [nimeBeta_def]
      push_cast
      rw [show ((90 : ℝ) - 1) / ((1 / 10 ^ 19 : ℝ) / 2) = 178 * 10 ^ 19 by norm_num]
    have hlt : Real.log (178 * 10 ^ 19) < Real.log ((2 : ℝ) ^ 71) :=
      Real.log_lt_log (by positivity) (by norm_num)
    rw [Real.log_pow] at hlt
    push_cast at hlt
    rw [hb]
    calc Real.log (178 * 10 ^ 19) < 71 * Real.log 2 := hlt
      _ < 71 * (693148 / 1000000) := by gcongr; exact log_two_lt
      _ < 4922 / 100 := by norm_num
  -- Lower bound on `log (truncAvgNum 1 thetaAlg S 640)`
  have hlog_trunc_lb : Real.log 2 - 640 * Real.log 91 - 67 / 10 <
      Real.log (truncAvgNum 1 thetaAlg S 640) := by
    rw [truncAvgNum_one thetaAlg hSpos]
    have hno_eq : idLikelihoodNumNoRep S S 640 = 2 / (91 : ℝ) ^ 640 := by
      rw [idLikelihoodNumNoRep_def, hsumS]
      have hnum : ∏ j : Fin 90, ∏ l ∈ Finset.range (S j), ((S j : ℝ) - (l : ℝ)) = 2 := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (1 : Fin 90)), hS 1]
        simp only [↓reduceIte, Nat.cast_ofNat]
        have h1 : ∏ l ∈ Finset.range 2, ((2 : ℝ) - (l : ℝ)) = 2 := by
          rw [Finset.prod_range_succ, Finset.prod_range_one]; norm_num
        have hrest : ∏ j ∈ Finset.univ.erase (1 : Fin 90),
            ∏ l ∈ Finset.range (S j), ((S j : ℝ) - (l : ℝ)) = 1 :=
          Finset.prod_eq_one fun j hj ↦ by
            rw [hS j, ite_eq_right (Finset.mem_erase.mp hj).1, Finset.prod_range_one]
            norm_num
        rw [h1, hrest, mul_one]
      rw [hnum]
      push_cast
      rfl
    have hpr_eq : priorD thetaAlg S = (thetaAlg 2).toReal * ((thetaAlg 1).toReal) ^ 89 := by
      rw [priorD_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (1 : Fin 90)), hS 1]
      simp only [↓reduceIte]
      have hrest : ∏ j ∈ Finset.univ.erase (1 : Fin 90), (thetaAlg (S j)).toReal =
          ((thetaAlg 1).toReal) ^ 89 := by
        have hcongr : ∏ j ∈ Finset.univ.erase (1 : Fin 90), (thetaAlg (S j)).toReal =
            ∏ _j ∈ Finset.univ.erase (1 : Fin 90), (thetaAlg 1).toReal :=
          Finset.prod_congr rfl fun j hj ↦ by rw [hS j, ite_eq_right (Finset.mem_erase.mp hj).1]
        rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_fin]
      rw [hrest]
    have ht1 : (98 / 100 : ℝ) < (thetaAlg 1).toReal := by
      rw [thetaAlg_one_toReal]; norm_num
    have ht2 : (98 / 10000 : ℝ) < (thetaAlg 2).toReal := by
      rw [thetaAlg_two_toReal]; norm_num
    have hpr_lb : (1 / 100 : ℝ) * (98 / 100 : ℝ) ^ 90 < priorD thetaAlg S := by
      rw [hpr_eq]
      have hpow : (98 / 100 : ℝ) ^ 89 < ((thetaAlg 1).toReal) ^ 89 :=
        pow_lt_pow_left₀ ht1 (by positivity) (by norm_num)
      have hmul : (98 / 10000 : ℝ) * (98 / 100 : ℝ) ^ 89 <
          (thetaAlg 2).toReal * ((thetaAlg 1).toReal) ^ 89 :=
        mul_lt_mul'' ht2 hpow (by positivity) (by positivity)
      have heq : (1 / 100 : ℝ) * (98 / 100 : ℝ) ^ 90 = (98 / 10000 : ℝ) * (98 / 100 : ℝ) ^ 89 := by
        rw [pow_succ']; ring
      linarith only [hmul, heq]
    have hlog_pr : -(67 / 10 : ℝ) < Real.log (priorD thetaAlg S) := by
      have h1 : Real.log ((1 / 100 : ℝ) * (98 / 100 : ℝ) ^ 90) < Real.log (priorD thetaAlg S) :=
        Real.log_lt_log (by positivity) hpr_lb
      rw [Real.log_mul (by positivity) (by positivity), one_div, Real.log_inv, Real.log_pow] at h1
      have hlog100 : Real.log 100 < 7 * Real.log 2 := by
        have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 100) (by norm_num : (100 : ℝ) < 2 ^ 7)
        rw [Real.log_pow] at h
        push_cast at h
        exact h
      have hlog98 : -(1 / 49 : ℝ) ≤ Real.log (98 / 100 : ℝ) := by
        have h := one_sub_inv_le_log (by norm_num : (0 : ℝ) < 98 / 100)
        linarith only [h]
      push_cast at h1
      linarith only [h1, hlog100, hlog98, log_two_lt]
    rw [hno_eq, Real.log_mul (by positivity) (lt_trans (by positivity) hpr_lb).ne',
      Real.log_div (by positivity) (by positivity), Real.log_pow]
    push_cast
    linarith only [hlog_pr]
  -- Bounds on `dOpt S a b γ₀`
  have hdab_gt : (2 : ℝ) < dOpt S a b γ₀ a := by
    simpa [hSa] using dOpt_gt_S S a b hγ_mem a
  have hdab_lt : dOpt S a b γ₀ a < 20001 / 10000 := by
    rw [dOpt_eq_of_eq S a b γ₀ (Or.inl rfl), hSa, hSb]
    push_cast
    have hγ2 : γ₀ ^ 2 < (1 / 1000 : ℝ) ^ 2 := by nlinarith only [hγ_mem.1, hγ_hi]
    have hr_ub : rFun 2 1 γ₀ ≤ 1000012 / 1000000 := by
      rw [rFun_def]
      refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
      linarith only [hγ2]
    have h1γ2 : 2 * (1 - (1 / 1000 : ℝ) ^ 2) < 2 * (1 - γ₀ ^ 2) := by linarith only [hγ2]
    have hnum : (2 : ℝ) + 1 + 2 * γ₀ ^ 2 + rFun 2 1 γ₀ <
        3 + 2 * (1 / 1000 : ℝ) ^ 2 + 1000012 / 1000000 := by linarith only [hγ2, hr_ub]
    have hden_pos : 0 < 2 * (1 - γ₀ ^ 2) := by nlinarith only [hγ_mem.1, hγ_mem.2]
    calc ((2 : ℝ) + 1 + 2 * γ₀ ^ 2 + rFun 2 1 γ₀) / (2 * (1 - γ₀ ^ 2))
        < (3 + 2 * (1 / 1000 : ℝ) ^ 2 + 1000012 / 1000000) / (2 * (1 - γ₀ ^ 2)) :=
          div_lt_div_of_pos_right hnum hden_pos
      _ < (3 + 2 * (1 / 1000 : ℝ) ^ 2 + 1000012 / 1000000) / (2 * (1 - (1 / 1000 : ℝ) ^ 2)) :=
          div_lt_div_of_pos_left (by norm_num) (by norm_num) h1γ2
      _ < 20001 / 10000 := by norm_num
  have hdoth_gt : ∀ j : Fin 90, j ≠ a → j ≠ b → (1251 / 1249 : ℝ) < dOpt S a b γ₀ j := by
    intro j hja hjb
    rw [dOpt_eq_of_ne S a b γ₀ hja hjb, hS j, ite_eq_right (ha ▸ hja), Nat.cast_one]
    rw [div_lt_div_iff₀ (by norm_num) (sub_pos.mpr hγ_mem.2)]
    linarith only [hγ_lo]
  have hdoth_lt : ∀ j : Fin 90, j ≠ a → j ≠ b → dOpt S a b γ₀ j < (1001 / 999 : ℝ) := by
    intro j hja hjb
    rw [dOpt_eq_of_ne S a b γ₀ hja hjb, hS j, ite_eq_right (ha ▸ hja), Nat.cast_one]
    rw [div_lt_div_iff₀ (sub_pos.mpr hγ_mem.2) (by norm_num)]
    linarith only [hγ_hi]
  have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  have hU_card : ((Finset.univ.erase a).erase b).card = 88 := by
    rw [Finset.card_erase_of_mem hb_mem, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ, Fintype.card_fin]
  have hsum_dOpt_gt : (9214 / 100 : ℝ) < ∑ i : Fin 90, dOpt S a b γ₀ i := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a),
      ← Finset.add_sum_erase (Finset.univ.erase a) _ hb_mem]
    have hdb_eq : dOpt S a b γ₀ b = dOpt S a b γ₀ a := (dOpt_eq_comm S a b γ₀).symm
    have hrest_gt : 88 * (1251 / 1249 : ℝ) ≤
        ∑ j ∈ (Finset.univ.erase a).erase b, dOpt S a b γ₀ j := by
      calc 88 * (1251 / 1249 : ℝ)
          = ∑ _j ∈ (Finset.univ.erase a).erase b, (1251 / 1249 : ℝ) := by
            rw [Finset.sum_const, hU_card, nsmul_eq_mul]; norm_num
        _ ≤ ∑ j ∈ (Finset.univ.erase a).erase b, dOpt S a b γ₀ j :=
            Finset.sum_le_sum fun j hj ↦ (hdoth_gt j
              (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Finset.mem_erase.mp hj).1).le
    linarith only [hdab_gt, hdb_eq, hrest_gt]
  -- Upper bounds on the three integral terms in `paperFt`
  have hlog_30001 : Real.log (30001 / 10000 : ℝ) < 114 / 100 := by
    have heq : (30001 / 10000 : ℝ) = (2 : ℝ) ^ 2 * (30001 / 40000 : ℝ) := by norm_num
    rw [heq, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have hle := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 30001 / 40000)
    push_cast
    linarith only [hle, log_two_lt]
  have hint_a : ∫ v in (-1 : ℝ)..(S a : ℝ), Real.log (dOpt S a b γ₀ a - v) ≤ 43 / 100 := by
    rw [hSa]; push_cast
    refine (integral_log_sub_mono (by norm_num) hdab_gt hdab_lt.le).trans ?_
    rw [integral_log_sub_eq]
    have h1 : (20001 / 10000 : ℝ) + 1 = 30001 / 10000 := by norm_num
    have h2 : (20001 / 10000 : ℝ) - 2 = 1 / 10000 := by norm_num
    rw [h1, h2, one_div, Real.log_inv]
    have hlog10000 : Real.log 10000 < 14 * Real.log 2 := by
      have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 10000) (by norm_num : (10000 : ℝ) < 2 ^ 14)
      rw [Real.log_pow] at h; push_cast at h; exact h
    linarith only [hlog_30001, hlog10000, log_two_lt]
  have hint_b : ∫ v in (-1 : ℝ)..(S b : ℝ), Real.log (dOpt S a b γ₀ b - v) ≤ 143 / 100 := by
    rw [hSb, (dOpt_eq_comm S a b γ₀).symm]; push_cast
    refine (integral_log_sub_mono (by norm_num) (by linarith only [hdab_gt]) hdab_lt.le).trans ?_
    rw [integral_log_sub_eq]
    have h1 : (20001 / 10000 : ℝ) + 1 = 30001 / 10000 := by norm_num
    have h2 : (20001 / 10000 : ℝ) - 1 = 10001 / 10000 := by norm_num
    rw [h1, h2]
    have hpos_log : 0 ≤ Real.log (10001 / 10000 : ℝ) := Real.log_nonneg (by norm_num)
    linarith only [hlog_30001, hpos_log]
  have hint_oth : ∀ j ∈ (Finset.univ.erase a).erase b,
      ∫ v in (-1 : ℝ)..(S j : ℝ), Real.log (dOpt S a b γ₀ j - v) ≤ -(59 / 100 : ℝ) := fun j hj ↦ by
    have hja : j ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    have hjb : j ≠ b := (Finset.mem_erase.mp hj).1
    have hSj : S j = 1 := by rw [hS j, ite_eq_right (ha ▸ hja)]
    rw [hSj]; push_cast
    refine (integral_log_sub_mono (by norm_num) (by linarith only [hdoth_gt j hja hjb])
      (hdoth_lt j hja hjb).le).trans ?_
    rw [integral_log_sub_eq]
    have h1 : (1001 / 999 : ℝ) + 1 = 2 * (1000 / 999 : ℝ) := by norm_num
    have h2 : (1001 / 999 : ℝ) - 1 = (999 / 2 : ℝ)⁻¹ := by norm_num
    rw [h1, h2, Real.log_mul (by norm_num) (by norm_num), Real.log_inv]
    have hlog_1000 : Real.log (1000 / 999 : ℝ) ≤ 1 / 999 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1000 / 999)
      linarith only [h]
    have hlog_499 : Real.log (999 / 2 : ℝ) < 9 * Real.log 2 := by
      have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 999 / 2)
        (by norm_num : (999 / 2 : ℝ) < 2 ^ 9)
      rw [Real.log_pow] at h; push_cast at h; exact h
    linarith only [hlog_1000, hlog_499, log_two_lt]
  have hint_sum_le : ∑ j ∈ obsSet S, ∫ v in (-1 : ℝ)..(S j : ℝ), Real.log (dOpt S a b γ₀ j - v) ≤
      43 / 100 + 143 / 100 - 88 * (59 / 100) := by
    rw [hobs, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a),
      ← Finset.add_sum_erase (Finset.univ.erase a) _ hb_mem]
    have hrest : ∑ j ∈ (Finset.univ.erase a).erase b,
        ∫ v in (-1 : ℝ)..(S j : ℝ), Real.log (dOpt S a b γ₀ j - v) ≤ -(88 * (59 / 100) : ℝ) := by
      calc ∑ j ∈ (Finset.univ.erase a).erase b,
            ∫ v in (-1 : ℝ)..(S j : ℝ), Real.log (dOpt S a b γ₀ j - v)
          ≤ ∑ _j ∈ (Finset.univ.erase a).erase b, (-(59 / 100 : ℝ)) :=
            Finset.sum_le_sum hint_oth
        _ = -(88 * (59 / 100) : ℝ) := by rw [Finset.sum_const, hU_card, nsmul_eq_mul]; norm_num
    linarith only [hint_a, hint_b, hrest]
  -- Combine `log (truncAvgNum)` and `-paperFt`
  have hlog_ratio :
      (791 / 100 : ℝ) < 640 * (Real.log (∑ i : Fin 90, dOpt S a b γ₀ i) - Real.log 91) := by
    have hsum_pos : 0 < ∑ i : Fin 90, dOpt S a b γ₀ i := lt_trans (by norm_num) hsum_dOpt_gt
    rw [← Real.log_div hsum_pos.ne' (by norm_num : (91 : ℝ) ≠ 0)]
    have hdiv_gt : (9214 / 9100 : ℝ) < (∑ i : Fin 90, dOpt S a b γ₀ i) / 91 := by
      have h := div_lt_div_of_pos_right hsum_dOpt_gt (by norm_num : (0 : ℝ) < 91)
      linarith only [h]
    have hlog_gt : (1 - 9100 / 9214 : ℝ) < Real.log ((∑ i : Fin 90, dOpt S a b γ₀ i) / 91) := by
      have h1 := one_sub_inv_le_log (by norm_num : (0 : ℝ) < 9214 / 9100)
      have h2 := Real.log_lt_log (by norm_num) hdiv_gt
      have hinv : 1 - 1 / (9214 / 9100 : ℝ) = 1 - 9100 / 9214 := by norm_num
      linarith only [h1, h2, hinv]
    linarith only [hlog_gt]
  have hidY_eq : idY (by decide : 2 ≤ 90) 1 thetaAlg 640 y =
      Real.log (truncAvgNum 1 thetaAlg S 640) - paperFt S 640 (dOpt S a b γ₀) := by
    rw [idY_def, idYab_def, ite_eq_left (by omega : S b ≤ S a)]
  rw [hidY_eq, paperFt_def]
  push_cast
  linarith only [hbeta_ub, hlog_trunc_lb, hint_sum_le, hlog_ratio, log_two_gt]

end AtStop640

section MainCounterexample

private lemma ibcmeStop_and_est_on_goodTraj {ω : ℕ → PopMember algSizes} (hω : ω ∈ goodTraj) :
    ibcmeStop (by decide : 2 ≤ 90) 1 thetaAlg (1 / 10 ^ 19) (obsFromMember algSizes ω) = 640 ∧
      ibcmeEst (by decide : 2 ≤ 90) 1 thetaAlg (1 / 10 ^ 19) (obsFromMember algSizes ω) = 1 := by
  set y := obsFromMember algSizes ω
  have htrig640 : ibcmeTrigger (by decide : 2 ≤ 90) 1 thetaAlg (1 / 10 ^ 19) 640 y = true := by
    rw [ibcmeTrigger_eq_true_iff]
    have hS : ∀ j : Fin 90, distinctCountAt j 640 y = if j = 1 then 2 else 1 :=
      distinctCountAt_640_eq hω
    have hS1 : ∀ j : Fin 90, 1 ≤ distinctCountAt j 640 y := fun j ↦ by
      rw [hS j]; split_ifs <;> omega
    refine Or.inr ⟨?_, truncAvgNum_pos le_rfl hS1 (fun j ↦ thetaAlg_pos (hS1 j)) ⟨0, hS1 0⟩ 640,
      by rw [paperIdY_eq_idY (by decide : 2 ≤ 90) 1 thetaAlg hS1]; exact idY_gt_nimeBeta_at_640 hω⟩
    have hobs : obsCard (fun j ↦ distinctCountAt j 640 y) = 90 :=
      obsCard_eq_of_pos fun j ↦ hS1 j
    have hsum : ∑ j : Fin 90, distinctCountAt j 640 y = 91 := sum_eq_91_of_S640 hS
    omega
  have hnot_before : ∀ s ∈ Set.Ico 1 640,
      ibcmeTrigger (by decide : 2 ≤ 90) 1 thetaAlg (1 / 10 ^ 19) s y ≠ true := by
    intro s hs htr
    have hs1 : 1 ≤ s := hs.1
    have hs639 : s ≤ 639 := Nat.lt_succ_iff.mp hs.2
    rw [ibcmeTrigger_eq_true_iff] at htr
    rcases htr with hz | ⟨_, htrunc, _⟩
    · exact not_lt.mpr (nimeZ_lt_nimeBeta_of_goodTraj hω hs1 (by omega)).le hz
    · rw [truncAvgNum_eq_zero_of_eq_zero 1 thetaAlg (distinctCountAt_89_eq_zero hω hs639) s]
        at htrunc
      exact lt_irrefl 0 htrunc
  have hstop : ibcmeStop (by decide : 2 ≤ 90) 1 thetaAlg (1 / 10 ^ 19) y = 640 := by
    rw [ibcmeStop_def]
    refine le_antisymm
      (MeasureTheory.hittingAfter_le_of_mem (by decide) (Set.mem_singleton_iff.mpr htrig640)) ?_
    exact not_lt.mp fun hlt ↦
      let ⟨s, hs, htr⟩ := MeasureTheory.hittingAfter_lt_iff.mp hlt
      hnot_before s hs htr
  have hest : ibcmeEst (by decide : 2 ≤ 90) 1 thetaAlg (1 / 10 ^ 19) y = 1 := by
    rw [ibcmeEst_eq_of_ibcmeStop_eq (by decide : 2 ≤ 90) hstop, ibcmeStepEst_def]
    have hnotZ : ¬ (nimeBeta 90 ((1 / 10 ^ 19 : ℝ) / 2) <
        nimeZ (by decide : 2 ≤ 90) 640 (fun r ↦ (y r).1)) :=
      not_lt.mpr (nimeZ_lt_nimeBeta_of_goodTraj hω (by decide) le_rfl).le
    classical
    rw [ite_eq_right hnotZ]
    exact distinctMode_640_eq_one hω
  exact ⟨hstop, hest⟩

/-- **Counterexample to literal unshifted soundness (`\label{thm:correctness_identitybased}`):**
There exist `K = 90 ≥ 2`, `α = 1 ≥ 1`, a prior `θ = thetaAlg` supported strictly on `ℕ_+`
(`θ 0 = 0` and `∀ n ≥ 1, 0 < θ n`), confidence parameter `δ = 1 / 10 ^ 19 ∈ (0, 1)`, and a
non-degenerate ordered community partition `d = algPartition` (`[3, 2, 1, ..., 1]`,
`totalSize = 93`) for which the literal unshifted algorithm `ibcmeAlg` (`\label{alg:identitybased}`)
has misidentification probability strictly exceeding `δ`, hence is not `δ`-PC. -/
theorem erratum_thm_correctness_identitybased :
    ∃ (K : ℕ) (_ : NeZero K) (hK : 2 ≤ K) (α : ℕ) (_ : 1 ≤ α) (θ : PMF ℕ)
      (_ : θ 0 = 0) (_ : ∀ n : ℕ, 1 ≤ n → 0 < θ n) (δ : ℝ) (_ : δ ∈ Set.Ioo (0 : ℝ) 1)
      (d : CommunityPartition K),
      IsOrdered d ∧ ¬ IsDeltaPCIdentityBased K (ibcmeAlg hK α θ δ) δ := by
  refine ⟨90, inferInstance, by decide, 1, le_rfl, thetaAlg, thetaAlg_zero,
    fun _ hn ↦ thetaAlg_pos hn, 1 / 10 ^ 19, ⟨by norm_num, by norm_num⟩, algPartition,
    algPartition_ordered, ?_⟩
  intro hpc
  have hle := hpc algPartition
  rw [ibcmeAlg_stop, ibcmeAlg_est, algPartition_sizes, algPartition_mode] at hle
  let errSet : Set (ℕ → Fin 90 × Bool) :=
    {y | ibcmeStop (by decide : 2 ≤ 90) 1 thetaAlg (1 / 10 ^ 19) y ≠ ⊤ ∧
      ibcmeEst (by decide : 2 ≤ 90) 1 thetaAlg (1 / 10 ^ 19) y ≠ 0}
  have hmeas_err : MeasurableSet errSet := by
    have hst := isStoppingTime_ibcmeStop (by decide : 2 ≤ 90) 1 thetaAlg (1 / 10 ^ 19)
    have hm1 : MeasurableSet
        {y | ibcmeStop (by decide : 2 ≤ 90) 1 thetaAlg (1 / 10 ^ 19) y ≠ ⊤} :=
      (iSup_le (fun t ↦ (idFiltration 90).le t) _ hst.measurableSet_eq_top').compl
    have hm2 : MeasurableSet
        {y | ibcmeEst (by decide : 2 ≤ 90) 1 thetaAlg (1 / 10 ^ 19) y ≠ 0} := by
      have hmest : Measurable (ibcmeEst (by decide : 2 ≤ 90) 1 thetaAlg (1 / 10 ^ 19)) :=
        (measurable_ibcmeEst (by decide : 2 ≤ 90) 1 thetaAlg (1 / 10 ^ 19)).mono
          hst.measurableSpace_le le_rfl
      exact (hmest (MeasurableSet.singleton (0 : Fin 90))).compl
    exact hm1.inter hm2
  have hsub : goodTraj ⊆ obsFromMember algSizes ⁻¹' errSet := by
    intro ω hω
    obtain ⟨hstop, hest⟩ := ibcmeStop_and_est_on_goodTraj hω
    exact ⟨by rw [hstop]; simp, by rw [hest]; decide⟩
  have hmeas_gt : ENNReal.ofReal (1 / 10 ^ 19 : ℝ) < identityBasedMeasure algSizes errSet := by
    rw [identityBasedMeasure_def, Measure.map_apply (measurable_obsFromMember algSizes) hmeas_err]
    exact lt_of_lt_of_le idFullMeasure_goodTraj_gt (measure_mono hsub)
  have hprob : IsProbabilityMeasure (identityBasedMeasure algSizes) :=
    isProbabilityMeasure_identityBasedMeasure algSizes ⟨0, by rw [algSizes_zero]; omega⟩
  have hreal_gt : (1 / 10 ^ 19 : ℝ) < (identityBasedMeasure algSizes).real errSet := by
    rw [measureReal_def]
    have h1 := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (measure_ne_top _ _)).mpr hmeas_gt
    rwa [ENNReal.toReal_ofReal (by norm_num)] at h1
  exact not_lt.mpr hle hreal_gt

end MainCounterexample

end Papers.arxiv_2309_12687
