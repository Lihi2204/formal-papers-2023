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

public import Papers.arxiv_2309_12687.IdentityBased.Algorithm
public import Papers.arxiv_2309_12687.LowerBounds.Common

import PaperLib.Probability.CoveringHittingTimes.MeanHitting
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.UniformOn

/-!
# Asymptotic Optimality of Identity-Based Community Mode Estimation (`IB-CME`)

This module formalizes Section 4.3 (`thm:optimality_identitybased`) and Appendix B of
Pai–Karamchandani–Nair (`arXiv:2309.12687v1`), establishing almost-sure finiteness, almost-sure
asymptotic sample-complexity optimality (`eq:asymp_op_1_wi`), finite expected stopping time, and
expected sample-complexity optimality (`eq:asymp_op_2_wi`) for both the repaired stopping rule
(`ibcmeRepairedAlg`) and the literal algorithm (`ibcmeAlg`).

## Main declarations

- `idRate`, `idRate_def`, `idRate_pos`: asymptotic information rate
  `Real.log ((N - d₁ + d₀) / N)`.
- `allSeenEventuallyEvent`, `allSeenEventuallyEvent_ae`: event `\mathcal{E}_1` that every
  community's distinct sample count reaches `d.sizes j` for all sufficiently large times, proved
  to have probability `1`.
- `idY_ge_of_distinctCountAt_eq`: uniform linear lower bound `t * idRate hK d - C₀ ≤ idY hK α θ t y`
  on paths where `S(t) = d` for `t` past a fixed explicit threshold `T₁`.
- `ibcmeRepairedStop_ae_finite`, `ibcmeRepairedStop_lintegral_ne_top`: almost-sure finiteness and
  finite expected stopping time via an exponential tail bound on `P(τ > T)` summing to `N ^ 2`.
- `thm_optimality_identitybased_repaired`, `thm_optimality_identitybased`: full
  `thm:optimality_identitybased` guarantees (`eq:asymp_op_1_wi` and `eq:asymp_op_2_wi`) for both
  `ibcmeRepairedAlg` and `ibcmeAlg`.

## Source correspondence

From `revised_identity.tex` and
`revised_appendix_identitybased.tex` (`arXiv:2309.12687v1`):

- Appendix Lemma (`\mathcal{E}_1` has probability `1`): `allSeenEventuallyEvent_ae`.
- `\label{thm:optimality_identitybased}`: `thm_optimality_identitybased_repaired`,
  `thm_optimality_identitybased`.
- `\label{eq:asymp_op_1_wi}`: `ibcmeRepairedStop_optimality_ae`, `ibcmeStop_optimality_ae`.
- `\label{eq:asymp_op_2_wi}`: `ibcmeRepairedStop_optimality_exp`, `ibcmeStop_optimality_exp`.
-/

@[expose] public section

namespace Papers.arxiv_2309_12687

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

section RateAndEvent

/-- Asymptotic identity-based information rate `log ((N - d₁ + d₀) / N)` for `2 ≤ K`. -/
noncomputable def idRate {K : ℕ} (hK : 2 ≤ K) (d : CommunityPartition K) : ℝ :=
  Real.log (((d.totalSize - d.sizes ⟨1, by omega⟩ + d.sizes ⟨0, by omega⟩ : ℕ) : ℝ) /
    (d.totalSize : ℝ))

theorem idRate_def {K : ℕ} (hK : 2 ≤ K) (d : CommunityPartition K) :
    idRate hK d = Real.log
      (((d.totalSize - d.sizes ⟨1, by omega⟩ + d.sizes ⟨0, by omega⟩ : ℕ) : ℝ) /
        (d.totalSize : ℝ)) := rfl

theorem idRate_pos {K : ℕ} (hK : 2 ≤ K) {d : CommunityPartition K} (hd : IsOrdered d) :
    0 < idRate hK d := by
  have : NeZero K := ⟨by omega⟩
  have hN_pos : 0 < (d.totalSize : ℝ) := Nat.cast_pos.mpr d.totalSize_pos
  have hlt1 : d.sizes ⟨1, by omega⟩ < d.sizes ⟨0, by omega⟩ := hd.sizes_one_lt_zero hK
  have hltN : d.sizes ⟨1, by omega⟩ < d.totalSize := d.sizes_lt_totalSize hK _
  have hnat : d.totalSize < d.totalSize - d.sizes ⟨1, by omega⟩ + d.sizes ⟨0, by omega⟩ := by omega
  exact Real.log_pos ((one_lt_div hN_pos).mpr (Nat.cast_lt.mpr hnat))

private lemma card_filter_comm_eq' {K : ℕ} (d : Fin K → ℕ) (j : Fin K) :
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

private lemma distinctCountAt_obsFromMember_eq {K : ℕ} (d : Fin K → ℕ) (ω : ℕ → PopMember d)
    (t : ℕ) (j : Fin K) :
    distinctCountAt j t (obsFromMember d ω) =
      (Finset.univ.filter (fun m : PopMember d ↦ m.comm = j ∧ ∃ s < t, ω s = m)).card := by
  rw [distinctCountAt_def]
  refine Finset.card_bij (fun s _ ↦ ω s) (fun s hs ↦ ?_) (fun s₁ hs₁ s₂ hs₂ heq ↦ ?_) ?_
  · simp only [Finset.mem_filter, Finset.mem_range, obsFromMember_def, Prod.ext_iff,
      decide_eq_true_eq] at hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.2.1, ⟨s, hs.1, rfl⟩⟩
  · simp only [Finset.mem_filter, Finset.mem_range, obsFromMember_def, Prod.ext_iff,
      decide_eq_true_eq] at hs₁ hs₂
    rcases lt_trichotomy s₁ s₂ with h | rfl | h
    · exact absurd heq (hs₂.2.2 s₁ h)
    · rfl
    · exact absurd heq.symm (hs₁.2.2 s₂ h)
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    let A := (Finset.range t).filter fun s ↦ ω s = m
    have hA : A.Nonempty := by
      obtain ⟨s, hs, hsm⟩ := hm.2
      exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs, hsm⟩⟩
    let s₀ := A.min' hA
    have hs₀ := Finset.mem_filter.mp (Finset.min'_mem A hA)
    refine ⟨s₀, Finset.mem_filter.mpr ⟨hs₀.1, ?_⟩, hs₀.2⟩
    rw [obsFromMember_def, Prod.ext_iff, decide_eq_true_eq]
    refine ⟨by rw [hs₀.2, hm.1], fun r hr hreq ↦ ?_⟩
    have hrA : r ∈ A := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (lt_trans hr (Finset.mem_range.mp hs₀.1)), hreq.trans hs₀.2⟩
    exact absurd (Finset.min'_le A r hrA) (not_le_of_gt hr)

private lemma distinctCountAt_obsFromMember_eq_of_forall {K : ℕ} (d : CommunityPartition K)
    {t : ℕ} {ω : ℕ → PopMember d.sizes} (hω : ∀ m : PopMember d.sizes, ∃ s < t, ω s = m)
    (j : Fin K) :
    distinctCountAt j t (obsFromMember d.sizes ω) = d.sizes j := by
  rw [distinctCountAt_obsFromMember_eq]
  have hfilt : (Finset.univ.filter fun m : PopMember d.sizes ↦
      m.comm = j ∧ ∃ s < t, ω s = m) =
      Finset.univ.filter fun m : PopMember d.sizes ↦ m.comm = j := by
    ext m; simp [hω m]
  rw [hfilt]
  exact card_filter_comm_eq' d.sizes j

private lemma idFullMeasure_avoid_member {K : ℕ} (d : CommunityPartition K)
    (m : PopMember d.sizes) (t : ℕ) :
    idFullMeasure d.sizes {ω : ℕ → PopMember d.sizes | ∀ s < t, ω s ≠ m} =
      (((d.totalSize - 1 : ℕ) : ℝ≥0∞) / (d.totalSize : ℝ≥0∞)) ^ t := by
  have hpi : {ω : ℕ → PopMember d.sizes | ∀ s < t, ω s ≠ m} =
      Set.pi (Finset.range t : Set ℕ) (fun _ ↦ {m}ᶜ) := by
    ext ω; simp [Set.mem_pi]
  have : Nonempty (PopMember d.sizes) := ⟨m⟩
  have hprob : IsProbabilityMeasure (uniformOn (Set.univ : Set (PopMember d.sizes))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hsingle : uniformOn (Set.univ : Set (PopMember d.sizes)) ({m}ᶜ) =
      ((d.totalSize - 1 : ℕ) : ℝ≥0∞) / (d.totalSize : ℝ≥0∞) := by
    have hcomp : ({m}ᶜ : Set (PopMember d.sizes)) =
        ((Finset.univ.erase m : Finset (PopMember d.sizes)) : Set (PopMember d.sizes)) := by
      ext x; simp
    rw [hcomp, ← Finset.coe_univ, uniformOn_apply_finset, Finset.univ_inter,
      Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_univ, card_popMember,
      CommunityPartition.totalSize_def]
  rw [idFullMeasure_def, hpi, Measure.infinitePi_pi _ fun _ _ ↦ (MeasurableSet.singleton m).compl,
    Finset.prod_congr rfl fun _ _ ↦ hsingle, Finset.prod_const, Finset.card_range]

private lemma measurableSet_distinctCountAt_eq {K : ℕ} (d : CommunityPartition K) (t : ℕ) :
    MeasurableSet {y : ℕ → Fin K × Bool | ∀ j : Fin K, distinctCountAt j t y = d.sizes j} := by
  have hm : ∀ j : Fin K, Measurable (distinctCountAt j t) :=
    fun j ↦ (measurable_distinctCountAt j t).mono ((idFiltration K).le t) le_rfl
  have hset : {y : ℕ → Fin K × Bool | ∀ j : Fin K, distinctCountAt j t y = d.sizes j} =
      ⋂ j : Fin K, (distinctCountAt j t) ⁻¹' {d.sizes j} := by
    ext y; simp
  rw [hset]
  exact MeasurableSet.iInter fun j ↦ (hm j) (MeasurableSet.singleton (d.sizes j))

private lemma measure_not_allSeen_le {K : ℕ} (d : CommunityPartition K) (t : ℕ) :
    identityBasedMeasure d.sizes
        {y : ℕ → Fin K × Bool | ¬ ∀ j : Fin K, distinctCountAt j t y = d.sizes j} ≤
      (d.totalSize : ℝ≥0∞) * (((d.totalSize - 1 : ℕ) : ℝ≥0∞) / (d.totalSize : ℝ≥0∞)) ^ t := by
  have hmeas : MeasurableSet
      {y : ℕ → Fin K × Bool | ¬ ∀ j : Fin K, distinctCountAt j t y = d.sizes j} :=
    (measurableSet_distinctCountAt_eq d t).compl
  have hpre_sub : obsFromMember d.sizes ⁻¹'
      {y : ℕ → Fin K × Bool | ¬ ∀ j : Fin K, distinctCountAt j t y = d.sizes j} ⊆
      ⋃ m : PopMember d.sizes, {ω : ℕ → PopMember d.sizes | ∀ s < t, ω s ≠ m} := by
    intro ω hω
    by_contra hno
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_forall, not_ne_iff,
      exists_prop] at hno
    exact hω fun j ↦ distinctCountAt_obsFromMember_eq_of_forall d hno j
  rw [identityBasedMeasure_def, Measure.map_apply (measurable_obsFromMember d.sizes) hmeas]
  calc idFullMeasure d.sizes (obsFromMember d.sizes ⁻¹' _)
      ≤ idFullMeasure d.sizes (⋃ m : PopMember d.sizes, {ω | ∀ s < t, ω s ≠ m}) :=
        measure_mono hpre_sub
    _ ≤ ∑ m : PopMember d.sizes, idFullMeasure d.sizes {ω | ∀ s < t, ω s ≠ m} :=
        measure_iUnion_fintype_le _ _
    _ = (d.totalSize : ℝ≥0∞) * (((d.totalSize - 1 : ℕ) : ℝ≥0∞) / (d.totalSize : ℝ≥0∞)) ^ t := by
        simp_rw [idFullMeasure_avoid_member d _ t, Finset.sum_const, Finset.card_univ,
          card_popMember, CommunityPartition.totalSize_def, nsmul_eq_mul]

/-- Event `\mathcal{E}_1` that every community's distinct sample count `S_j(t)` equals `d_j` for
all sufficiently large `t`. -/
def allSeenEventuallyEvent {K : ℕ} (d : CommunityPartition K) : Set (ℕ → Fin K × Bool) :=
  ⋃ t₀ : ℕ, ⋂ t ≥ t₀, {y : ℕ → Fin K × Bool | ∀ j : Fin K, distinctCountAt j t y = d.sizes j}

theorem allSeenEventuallyEvent_def {K : ℕ} (d : CommunityPartition K) :
    allSeenEventuallyEvent d = ⋃ t₀ : ℕ, ⋂ t ≥ t₀,
      {y : ℕ → Fin K × Bool | ∀ j : Fin K, distinctCountAt j t y = d.sizes j} := rfl

private lemma stepRatio_lt_one {K : ℕ} (hK : 2 ≤ K) (d : CommunityPartition K) :
    ((d.totalSize - 1 : ℕ) : ℝ≥0∞) / (d.totalSize : ℝ≥0∞) < 1 := by
  have : NeZero K := ⟨by omega⟩
  have h2N : 2 ≤ d.totalSize := by
    have := d.sizes_lt_totalSize hK ⟨0, by omega⟩
    have := d.pos ⟨0, by omega⟩
    omega
  rw [ENNReal.div_lt_iff (Or.inl (Nat.cast_ne_zero.mpr (by omega)))
    (Or.inl (ENNReal.natCast_ne_top _)), one_mul]
  exact Nat.cast_lt.mpr (by omega)

/-- Appendix Lemma: under `identityBasedMeasure d.sizes`, `\mathcal{E}_1` holds almost surely. -/
theorem allSeenEventuallyEvent_ae {K : ℕ} (hK : 2 ≤ K) (d : CommunityPartition K) :
    ∀ᵐ y ∂identityBasedMeasure d.sizes, y ∈ allSeenEventuallyEvent d := by
  classical
  have : NeZero K := ⟨by omega⟩
  have hmeas : MeasurableSet (allSeenEventuallyEvent d) :=
    MeasurableSet.iUnion fun t₀ ↦ MeasurableSet.iInter fun t ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_distinctCountAt_eq d t
  have hpre_sub : obsFromMember d.sizes ⁻¹' (allSeenEventuallyEvent d)ᶜ ⊆
      ⋃ m : PopMember d.sizes, ⋂ t : ℕ, {ω : ℕ → PopMember d.sizes | ∀ s < t, ω s ≠ m} := by
    intro ω hω
    by_contra hno
    simp only [Set.mem_iUnion, Set.mem_iInter, Set.mem_ofPred_eq, not_exists, not_forall,
      not_ne_iff, exists_prop] at hno
    have hhit : ∀ m : PopMember d.sizes, ∃ t_m : ℕ, ∃ s < t_m, ω s = m := fun m ↦ hno m
    let t₀ : ℕ := Finset.univ.sup fun m : PopMember d.sizes ↦ (hhit m).choose
    apply hω
    rw [allSeenEventuallyEvent_def, Set.mem_iUnion]
    refine ⟨t₀, Set.mem_iInter₂.mpr fun t ht j ↦ ?_⟩
    refine distinctCountAt_obsFromMember_eq_of_forall d (fun m ↦ ?_) j
    obtain ⟨s, hsm, hwm⟩ := (hhit m).choose_spec
    exact ⟨s, lt_of_lt_of_le hsm ((Finset.le_sup (Finset.mem_univ m)).trans ht), hwm⟩
  have hratio_lt := stepRatio_lt_one hK d
  have hzero_m : ∀ m : PopMember d.sizes,
      idFullMeasure d.sizes (⋂ t : ℕ, {ω : ℕ → PopMember d.sizes | ∀ s < t, ω s ≠ m}) = 0 :=
    fun m ↦ by
      refine le_antisymm ?_ zero_le
      refine ge_of_tendsto (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hratio_lt) ?_
      refine Eventually.of_forall fun t ↦ ?_
      exact (measure_mono (Set.iInter_subset _ t)).trans_eq (idFullMeasure_avoid_member d m t)
  have hnull : identityBasedMeasure d.sizes (allSeenEventuallyEvent d)ᶜ = 0 := by
    rw [identityBasedMeasure_def, Measure.map_apply (measurable_obsFromMember d.sizes) hmeas.compl]
    refine le_antisymm ?_ zero_le
    calc idFullMeasure d.sizes (obsFromMember d.sizes ⁻¹' (allSeenEventuallyEvent d)ᶜ)
        ≤ idFullMeasure d.sizes (⋃ m : PopMember d.sizes, ⋂ t : ℕ,
            {ω : ℕ → PopMember d.sizes | ∀ s < t, ω s ≠ m}) := measure_mono hpre_sub
      _ ≤ ∑ m : PopMember d.sizes,
            idFullMeasure d.sizes (⋂ t : ℕ, {ω : ℕ → PopMember d.sizes | ∀ s < t, ω s ≠ m}) :=
          measure_iUnion_fintype_le _ _
      _ = 0 := Finset.sum_eq_zero fun m _ ↦ hzero_m m
  exact ae_iff.mpr hnull

end RateAndEvent

section DeterministicLowerBound

private lemma distinctMode_eq_zero_of_eq {K : ℕ} [NeZero K] (hK : 2 ≤ K)
    {d : CommunityPartition K} (hd : IsOrdered d) {t : ℕ} {y : ℕ → Fin K × Bool}
    (hc : ∀ j : Fin K, distinctCountAt j t y = d.sizes j) :
    distinctMode t y = ⟨0, by omega⟩ := by
  by_contra hne
  have hm0 : (⟨0, by omega⟩ : Fin K) = d.mode := hd.mode_eq.symm
  have hlt : d.sizes (distinctMode t y) < d.sizes ⟨0, by omega⟩ :=
    hm0 ▸ d.mode_strict (distinctMode t y) (fun h ↦ hne (h.trans hm0.symm))
  have hle : distinctCountAt ⟨0, by omega⟩ t y ≤ distinctCountAt (distinctMode t y) t y :=
    distinctMode_spec t y ⟨0, by omega⟩
  rw [hc, hc] at hle
  omega

private lemma sizes_distinctRunnerUp_eq_one {K : ℕ} [NeZero K] (hK : 2 ≤ K)
    {d : CommunityPartition K} (hd : IsOrdered d) {t : ℕ} {y : ℕ → Fin K × Bool}
    (hc : ∀ j : Fin K, distinctCountAt j t y = d.sizes j) :
    d.sizes (distinctRunnerUp hK t y) = d.sizes ⟨1, by omega⟩ := by
  have hm := distinctMode_eq_zero_of_eq hK hd hc
  have hne0 : (distinctRunnerUp hK t y).val ≠ 0 := by
    intro hv
    exact distinctRunnerUp_ne hK t y (hm.symm ▸ Fin.ext hv)
  have h1 : d.sizes (distinctRunnerUp hK t y) ≤ d.sizes ⟨1, by omega⟩ := hd.sizes_le_one hK hne0
  have hne1 : (⟨1, by omega⟩ : Fin K) ≠ distinctMode t y := by
    rw [hm]; simp [Fin.ext_iff]
  have h2 := distinctRunnerUp_spec hK t y hne1
  rw [hc, hc] at h2
  omega

private lemma g1Fun_congr_right {K : ℕ} {S : Fin K → ℕ} (hS : ∀ j, 1 ≤ S j)
    {a b b' : Fin K} (hab : a ≠ b) (hab' : a ≠ b') (hbb' : S b = S b') (γ : ℝ) :
    g1Fun S a b γ = g1Fun S a b' γ := by
  have hobs : obsSet S = Finset.univ := obsSet_eq_univ_of_pos fun j ↦ hS j
  let U := (Finset.univ.erase a).erase b
  let U' := (Finset.univ.erase a).erase b'
  have hsum_eq : ∑ j ∈ U, (S j : ℝ) = ∑ j ∈ U', (S j : ℝ) := by
    have h1 : (S a : ℝ) + (S b : ℝ) + ∑ j ∈ U, (S j : ℝ) = ∑ j : Fin K, (S j : ℝ) := by
      have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
      rw [add_assoc, Finset.add_sum_erase (Finset.univ.erase a) (fun j ↦ (S j : ℝ)) hb,
        Finset.add_sum_erase Finset.univ (fun j ↦ (S j : ℝ)) (Finset.mem_univ a)]
    have h2 : (S a : ℝ) + (S b' : ℝ) + ∑ j ∈ U', (S j : ℝ) = ∑ j : Fin K, (S j : ℝ) := by
      have hb' : b' ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab'.symm, Finset.mem_univ b'⟩
      rw [add_assoc, Finset.add_sum_erase (Finset.univ.erase a) (fun j ↦ (S j : ℝ)) hb',
        Finset.add_sum_erase Finset.univ (fun j ↦ (S j : ℝ)) (Finset.mem_univ a)]
    linarith [show (S b : ℝ) = S b' from congrArg Nat.cast hbb']
  have hcard_eq : U.card = U'.card := by
    have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
    have hb' : b' ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab'.symm, Finset.mem_univ b'⟩
    simp [U, U', Finset.card_erase_of_mem hb, Finset.card_erase_of_mem hb']
  simp only [g1Fun_def, hobs]
  change Real.log (1 / γ) * (((∑ j ∈ U, (S j : ℝ)) + γ * (U.card : ℝ)) / (1 - γ) +
      ((S a : ℝ) + (S b : ℝ) + 2 * γ ^ 2 + rFun (S a) (S b) γ) / (1 - γ ^ 2)) =
    Real.log (1 / γ) * (((∑ j ∈ U', (S j : ℝ)) + γ * (U'.card : ℝ)) / (1 - γ) +
      ((S a : ℝ) + (S b' : ℝ) + 2 * γ ^ 2 + rFun (S a) (S b') γ) / (1 - γ ^ 2))
  rw [hsum_eq, hcard_eq, hbb']

private lemma gammaZero_le_half_of_g1Fun_le {K : ℕ} (hK : 2 ≤ K) {S : Fin K → ℕ}
    (hS : ∀ j, 1 ≤ S j) {a b : Fin K} (hab : a ≠ b) {t : ℕ}
    (ht : ∑ j : Fin K, S j + K < t) (hg : g1Fun S a b (1 / 2) ≤ (t : ℝ)) :
    gammaZero S a b t ≤ 1 / 2 := by
  obtain ⟨hγ₀, hroot⟩ := gammaZero_spec hK hS hab ht
  by_contra hlt
  push Not at hlt
  have hanti := lemma_g_gamma hS a b (show (1 / 2 : ℝ) ∈ Set.Ioo 0 1 by norm_num) hγ₀ hlt
  linarith

private lemma dOpt_le_two_mul_add_two {K : ℕ} {S : Fin K → ℕ} {a b : Fin K} (hab : a ≠ b)
    {γ : ℝ} (hγ0 : 0 < γ) (hγh : γ ≤ 1 / 2) (j : Fin K) :
    dOpt S a b γ j ≤ 2 * (∑ i : Fin K, (S i : ℝ)) + 2 := by
  set N : ℝ := ∑ i : Fin K, (S i : ℝ)
  have hS_le_N : ∀ i : Fin K, (S i : ℝ) ≤ N := fun i ↦
    Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ i)
  have hSab_le : (S a : ℝ) + (S b : ℝ) ≤ N := by
    have h := Finset.add_sum_erase Finset.univ (fun i ↦ (S i : ℝ)) (Finset.mem_univ a)
    have hb : (S b : ℝ) ≤ ∑ i ∈ Finset.univ.erase a, (S i : ℝ) :=
      Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _)
        (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)
    linarith
  have hN_nn : 0 ≤ N := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  by_cases hj : j = a ∨ j = b
  · rw [dOpt_eq_of_eq S a b γ hj]
    have h4γ : 4 * γ ^ 2 ≤ 1 := by nlinarith
    have hprod_nn : 0 ≤ 1 + (S a : ℝ) + (S b : ℝ) + (S a : ℝ) * (S b : ℝ) := by positivity
    have hrad_sq : ((S a : ℝ) - (S b : ℝ)) ^ 2 +
        4 * γ ^ 2 * (1 + (S a : ℝ) + (S b : ℝ) + (S a : ℝ) * (S b : ℝ)) ≤
        ((S a : ℝ) + (S b : ℝ) + 2) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right h4γ hprod_nn
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (S a)) (Nat.cast_nonneg (α := ℝ) (S b)),
        Nat.cast_nonneg (α := ℝ) (S a), Nat.cast_nonneg (α := ℝ) (S b)]
    have hr_le : rFun (S a) (S b) γ ≤ (S a : ℝ) + (S b : ℝ) + 2 := by
      rw [rFun_def]
      exact (Real.sqrt_le_iff.mpr ⟨by positivity, hrad_sq⟩)
    have hden_ge : (3 / 2 : ℝ) ≤ 2 * (1 - γ ^ 2) := by nlinarith
    have hnum_le : (S a : ℝ) + (S b : ℝ) + 2 * γ ^ 2 + rFun (S a) (S b) γ ≤
        2 * N + 5 / 2 := by linarith [show 2 * γ ^ 2 ≤ 1 / 2 by nlinarith]
    calc ((S a : ℝ) + (S b : ℝ) + 2 * γ ^ 2 + rFun (S a) (S b) γ) / (2 * (1 - γ ^ 2))
        ≤ (2 * N + 5 / 2) / (3 / 2) :=
          div_le_div₀ (by positivity) hnum_le (by norm_num) hden_ge
      _ ≤ 2 * N + 2 := by linarith
  · push Not at hj
    rw [dOpt_eq_of_ne S a b γ hj.1 hj.2]
    have hden : (1 / 2 : ℝ) ≤ 1 - γ := by linarith
    have hnum : (S j : ℝ) + γ ≤ N + 1 / 2 := by linarith [hS_le_N j]
    calc ((S j : ℝ) + γ) / (1 - γ)
        ≤ (N + 1 / 2) / (1 / 2) :=
          div_le_div₀ (by positivity) hnum (by norm_num) hden
      _ ≤ 2 * N + 2 := by linarith

private lemma idY_ge_of_distinctCountAt_eq {K : ℕ} [NeZero K] (hK : 2 ≤ K) (α : ℕ)
    (hα : 1 ≤ α) {θ : PMF ℕ} {d : CommunityPartition K} (hd : IsOrdered d)
    (hθ : ∀ j : Fin K, 0 < θ (d.sizes j)) :
    ∃ (T₁ : ℕ) (C₀ : ℝ), d.totalSize + K + 1 ≤ T₁ ∧ ∀ (t : ℕ) (y : ℕ → Fin K × Bool),
      T₁ ≤ t → (∀ j : Fin K, distinctCountAt j t y = d.sizes j) →
      (t : ℝ) * idRate hK d - C₀ ≤ idY hK α θ t y := by
  let b₁ : Fin K := ⟨1, by omega⟩
  let T₁ : ℕ := max (d.totalSize + K + 1)
    (Nat.ceil (g1Fun d.sizes ⟨0, by omega⟩ b₁ (1 / 2)) + 1)
  let C₀ : ℝ :=
    ((d.totalSize : ℝ) + (K : ℝ)) * Real.log (2 * (d.totalSize : ℝ) + 3) -
      Real.log (priorD θ d.sizes)
  refine ⟨T₁, C₀, le_max_left _ _, fun t y ht hc ↦ ?_⟩
  have hS : ∀ j : Fin K, 1 ≤ d.sizes j := fun j ↦ d.pos j
  have ht_gt : ∑ j : Fin K, d.sizes j + K < t := by
    have := le_trans (le_max_left _ _) ht
    rw [← CommunityPartition.totalSize_def]
    omega
  have hm : distinctMode t y = ⟨0, by omega⟩ := distinctMode_eq_zero_of_eq hK hd hc
  let b := distinctRunnerUp hK t y
  have h0b : (⟨0, by omega⟩ : Fin K) ≠ b := (hm ▸ distinctRunnerUp_ne hK t y).symm
  have h0b1 : (⟨0, by omega⟩ : Fin K) ≠ b₁ := by simp [b₁, Fin.ext_iff]
  have hSb : d.sizes b = d.sizes b₁ := sizes_distinctRunnerUp_eq_one hK hd hc
  have hg1_eq : g1Fun d.sizes ⟨0, by omega⟩ b (1 / 2) =
      g1Fun d.sizes ⟨0, by omega⟩ b₁ (1 / 2) :=
    g1Fun_congr_right hS h0b h0b1 hSb (1 / 2)
  have hg_le : g1Fun d.sizes ⟨0, by omega⟩ b (1 / 2) ≤ (t : ℝ) := by
    rw [hg1_eq]
    have h1 : g1Fun d.sizes ⟨0, by omega⟩ b₁ (1 / 2) ≤
        ((Nat.ceil (g1Fun d.sizes ⟨0, by omega⟩ b₁ (1 / 2)) : ℕ) : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil (g1Fun d.sizes ⟨0, by omega⟩ b₁ (1 / 2)) ≤ t :=
      le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) ht)
    exact h1.trans (Nat.cast_le.mpr h2)
  set γ₀ := gammaZero d.sizes ⟨0, by omega⟩ b t
  obtain ⟨hγ₀_mem, _⟩ := gammaZero_spec hK hS h0b ht_gt
  have hγ₀_le : γ₀ ≤ 1 / 2 := gammaZero_le_half_of_g1Fun_le hK hS h0b ht_gt hg_le
  have hobs : obsSet d.sizes = Finset.univ := obsSet_eq_univ_of_pos fun j ↦ hS j
  have hc_fun : (fun j ↦ distinctCountAt j t y) = d.sizes := funext hc
  have hSb_le_0 : d.sizes b ≤ d.sizes ⟨0, by omega⟩ := by
    rw [hSb]; exact (hd.sizes_one_lt_zero hK).le
  have hidY_eq : idY hK α θ t y =
      Real.log (truncAvgNum α θ d.sizes t) -
        ((∑ j : Fin K, ∫ v in (-1 : ℝ)..(d.sizes j : ℝ),
            Real.log (dOpt d.sizes ⟨0, by omega⟩ b γ₀ j - v)) -
          (t : ℝ) * Real.log (∑ i : Fin K, dOpt d.sizes ⟨0, by omega⟩ b γ₀ i)) := by
    rw [idY_def, hc_fun, hm, idYab_def]
    split_ifs
    · rw [paperFt_def, hobs]
    · exact absurd hSb_le_0 ‹_›
  have hlog_trunc : Real.log (priorD θ d.sizes) - (t : ℝ) * Real.log (d.totalSize : ℝ) ≤
      Real.log (truncAvgNum α θ d.sizes t) := by
    have hprod_ge : (1 : ℝ) ≤ ∏ j : Fin K, ∏ l ∈ Finset.range (d.sizes j),
        ((d.sizes j : ℝ) - (l : ℝ)) :=
      Finset.prod_induction _ (fun x : ℝ ↦ 1 ≤ x) (fun _ _ _ _ ↦ by nlinarith) le_rfl
        fun j _ ↦ Finset.prod_induction _ (fun x : ℝ ↦ 1 ≤ x)
          (fun _ _ _ _ ↦ by nlinarith) le_rfl fun l hl ↦ by
            have hlt : l < d.sizes j := Finset.mem_range.mp hl
            have hle : (l : ℝ) + 1 ≤ d.sizes j := by exact_mod_cast hlt
            linarith
    have hN_pos : 0 < (d.totalSize : ℝ) := Nat.cast_pos.mpr d.totalSize_pos
    have hpow_pos : 0 < (d.totalSize : ℝ) ^ t := pow_pos hN_pos t
    have hno_ge : 1 / (d.totalSize : ℝ) ^ t ≤ idLikelihoodNumNoRep d.sizes d.sizes t := by
      rw [idLikelihoodNumNoRep_def, ← CommunityPartition.totalSize_def]
      exact div_le_div_of_nonneg_right hprod_ge hpow_pos.le
    have hpr_pos : 0 < priorD θ d.sizes := priorD_pos hθ
    have hlb_pos : 0 < priorD θ d.sizes / (d.totalSize : ℝ) ^ t := div_pos hpr_pos hpow_pos
    have htrunc_ge : priorD θ d.sizes / (d.totalSize : ℝ) ^ t ≤ truncAvgNum α θ d.sizes t := by
      calc priorD θ d.sizes / (d.totalSize : ℝ) ^ t
          = (1 / (d.totalSize : ℝ) ^ t) * priorD θ d.sizes := by ring
        _ ≤ idLikelihoodNumNoRep d.sizes d.sizes t * priorD θ d.sizes :=
            mul_le_mul_of_nonneg_right hno_ge hpr_pos.le
        _ ≤ truncAvgNum α θ d.sizes t := truncAvgNum_ge_self hα θ d.pos t
    have hlog_eq : Real.log (priorD θ d.sizes / (d.totalSize : ℝ) ^ t) =
        Real.log (priorD θ d.sizes) - (t : ℝ) * Real.log (d.totalSize : ℝ) := by
      rw [Real.log_div hpr_pos.ne' hpow_pos.ne', Real.log_pow]
    exact hlog_eq ▸ Real.log_le_log hlb_pos htrunc_ge
  have hint_ub : ∑ j : Fin K, ∫ v in (-1 : ℝ)..(d.sizes j : ℝ),
        Real.log (dOpt d.sizes ⟨0, by omega⟩ b γ₀ j - v) ≤
      ((d.totalSize : ℝ) + (K : ℝ)) * Real.log (2 * (d.totalSize : ℝ) + 3) := by
    have hd_ub : ∀ j : Fin K, dOpt d.sizes ⟨0, by omega⟩ b γ₀ j ≤ 2 * (d.totalSize : ℝ) + 2 :=
      fun j ↦ by
        have h1 := dOpt_le_two_mul_add_two (S := d.sizes) h0b hγ₀_mem.1 hγ₀_le j
        rwa [← Nat.cast_sum, ← CommunityPartition.totalSize_def] at h1
    have hterm : ∀ j : Fin K, ∫ v in (-1 : ℝ)..(d.sizes j : ℝ),
          Real.log (dOpt d.sizes ⟨0, by omega⟩ b γ₀ j - v) ≤
        ((d.sizes j : ℝ) + 1) * Real.log (2 * (d.totalSize : ℝ) + 3) := fun j ↦ by
      have hj_gt : (d.sizes j : ℝ) < dOpt d.sizes ⟨0, by omega⟩ b γ₀ j :=
        dOpt_gt_S d.sizes ⟨0, by omega⟩ b hγ₀_mem j
      have hab_le : (-1 : ℝ) ≤ (d.sizes j : ℝ) := by
        linarith [Nat.cast_nonneg (α := ℝ) (d.sizes j)]
      have hint1 : IntervalIntegrable
          (fun v : ℝ ↦ Real.log (dOpt d.sizes ⟨0, by omega⟩ b γ₀ j - v)) volume
          (-1) (d.sizes j : ℝ) := ContinuousOn.intervalIntegrable (by
        rw [Set.uIcc_of_le hab_le]
        exact ContinuousOn.log (continuous_const.sub continuous_id).continuousOn fun v hv ↦ by
          linarith [hj_gt, hv.2])
      have hmono : (∫ v in (-1 : ℝ)..(d.sizes j : ℝ),
            Real.log (dOpt d.sizes ⟨0, by omega⟩ b γ₀ j - v)) ≤
          ∫ _ in (-1 : ℝ)..(d.sizes j : ℝ), Real.log (2 * (d.totalSize : ℝ) + 3) :=
        intervalIntegral.integral_mono_on hab_le hint1 intervalIntegrable_const fun v hv ↦
          Real.log_le_log (by linarith [hj_gt, hv.2]) (by linarith [hv.1, hd_ub j])
      simpa [intervalIntegral.integral_const, smul_eq_mul, sub_neg_eq_add, add_comm (1 : ℝ)]
        using hmono
    calc ∑ j : Fin K, ∫ v in (-1 : ℝ)..(d.sizes j : ℝ),
          Real.log (dOpt d.sizes ⟨0, by omega⟩ b γ₀ j - v)
        ≤ ∑ j : Fin K, ((d.sizes j : ℝ) + 1) * Real.log (2 * (d.totalSize : ℝ) + 3) :=
          Finset.sum_le_sum fun j _ ↦ hterm j
      _ = ((d.totalSize : ℝ) + (K : ℝ)) * Real.log (2 * (d.totalSize : ℝ) + 3) := by
          rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_one, ← Nat.cast_sum,
            ← CommunityPartition.totalSize_def]
  have hsum_dOpt : ((d.totalSize - d.sizes b₁ + d.sizes ⟨0, by omega⟩ : ℕ) : ℝ) ≤
      ∑ i : Fin K, dOpt d.sizes ⟨0, by omega⟩ b γ₀ i := by
    have hd_gt : ∀ j : Fin K, (d.sizes j : ℝ) < dOpt d.sizes ⟨0, by omega⟩ b γ₀ j :=
      dOpt_gt_S d.sizes ⟨0, by omega⟩ b hγ₀_mem
    have h0b_eq : dOpt d.sizes ⟨0, by omega⟩ b γ₀ ⟨0, by omega⟩ =
        dOpt d.sizes ⟨0, by omega⟩ b γ₀ b :=
      dOpt_eq_comm d.sizes ⟨0, by omega⟩ b γ₀
    have hsum_gt : (d.sizes ⟨0, by omega⟩ : ℝ) + (d.sizes ⟨0, by omega⟩ : ℝ) +
        ∑ i ∈ (Finset.univ.erase ⟨0, by omega⟩).erase b, (d.sizes i : ℝ) ≤
        dOpt d.sizes ⟨0, by omega⟩ b γ₀ ⟨0, by omega⟩ +
          dOpt d.sizes ⟨0, by omega⟩ b γ₀ b +
          ∑ i ∈ (Finset.univ.erase ⟨0, by omega⟩).erase b,
            dOpt d.sizes ⟨0, by omega⟩ b γ₀ i := by
      refine add_le_add (add_le_add (hd_gt ⟨0, by omega⟩).le
        (h0b_eq ▸ (hd_gt ⟨0, by omega⟩).le)) ?_
      exact Finset.sum_le_sum fun i _ ↦ (hd_gt i).le
    have hsplit_nat : (d.sizes ⟨0, by omega⟩ : ℝ) + (d.sizes b : ℝ) +
        ∑ i ∈ (Finset.univ.erase ⟨0, by omega⟩).erase b, (d.sizes i : ℝ) =
        (d.totalSize : ℝ) := by
      have hb_mem : b ∈ Finset.univ.erase ⟨0, by omega⟩ :=
        Finset.mem_erase.mpr ⟨h0b.symm, Finset.mem_univ b⟩
      rw [add_assoc, Finset.add_sum_erase (Finset.univ.erase ⟨0, by omega⟩)
          (fun i ↦ (d.sizes i : ℝ)) hb_mem,
        Finset.add_sum_erase Finset.univ (fun i ↦ (d.sizes i : ℝ)) (Finset.mem_univ _),
        ← Nat.cast_sum, ← CommunityPartition.totalSize_def]
    have hsplit_opt : dOpt d.sizes ⟨0, by omega⟩ b γ₀ ⟨0, by omega⟩ +
        dOpt d.sizes ⟨0, by omega⟩ b γ₀ b +
        ∑ i ∈ (Finset.univ.erase ⟨0, by omega⟩).erase b,
          dOpt d.sizes ⟨0, by omega⟩ b γ₀ i =
        ∑ i : Fin K, dOpt d.sizes ⟨0, by omega⟩ b γ₀ i := by
      have hb_mem : b ∈ Finset.univ.erase ⟨0, by omega⟩ :=
        Finset.mem_erase.mpr ⟨h0b.symm, Finset.mem_univ b⟩
      rw [add_assoc, Finset.add_sum_erase (Finset.univ.erase ⟨0, by omega⟩)
          (fun i ↦ dOpt d.sizes ⟨0, by omega⟩ b γ₀ i) hb_mem,
        Finset.add_sum_erase Finset.univ
          (fun i ↦ dOpt d.sizes ⟨0, by omega⟩ b γ₀ i) (Finset.mem_univ _)]
    have hltN : d.sizes b₁ ≤ d.totalSize := (d.sizes_lt_totalSize hK b₁).le
    rw [Nat.cast_add, Nat.cast_sub hltN]
    rw [hsplit_opt] at hsum_gt
    linarith [show (d.sizes b : ℝ) = d.sizes b₁ from congrArg Nat.cast hSb]
  have hN10_pos : 0 < ((d.totalSize - d.sizes b₁ + d.sizes ⟨0, by omega⟩ : ℕ) : ℝ) := by
    have hltN := d.sizes_lt_totalSize hK b₁
    exact Nat.cast_pos.mpr (by omega)
  have hN_pos : 0 < (d.totalSize : ℝ) := Nat.cast_pos.mpr d.totalSize_pos
  have hlog_sum : Real.log ((d.totalSize - d.sizes b₁ + d.sizes ⟨0, by omega⟩ : ℕ) : ℝ) ≤
      Real.log (∑ i : Fin K, dOpt d.sizes ⟨0, by omega⟩ b γ₀ i) :=
    Real.log_le_log hN10_pos hsum_dOpt
  have hrate_eq : idRate hK d =
      Real.log ((d.totalSize - d.sizes b₁ + d.sizes ⟨0, by omega⟩ : ℕ) : ℝ) -
        Real.log (d.totalSize : ℝ) := by
    rw [idRate_def, Real.log_div hN10_pos.ne' hN_pos.ne']
  have hmul_log : (t : ℝ) * Real.log ((d.totalSize - d.sizes b₁ + d.sizes ⟨0, by omega⟩ : ℕ) : ℝ) ≤
      (t : ℝ) * Real.log (∑ i : Fin K, dOpt d.sizes ⟨0, by omega⟩ b γ₀ i) :=
    mul_le_mul_of_nonneg_left hlog_sum (Nat.cast_nonneg t)
  rw [hidY_eq, hrate_eq]
  dsimp only [C₀]
  linarith

end DeterministicLowerBound

section AsymptoticOptimality

private lemma limsup_le_inv_idRate_of_bound {K : ℕ} (hK : 2 ≤ K) {d : CommunityPartition K}
    (hd : IsOrdered d) {u : ℝ → ℝ} (hu_nonneg : ∀ δ ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ u δ)
    (hu_bd : ∃ A : ℝ, ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
      u δ ≤ (A + Real.log (1 / δ) / idRate hK d) / Real.log (1 / δ)) :
    Filter.limsup u (𝓝[>] 0) ≤ (idRate hK d)⁻¹ := by
  have hr_pos : 0 < idRate hK d := idRate_pos hK hd
  have hIoo : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  have hcobdd : IsCoboundedUnder (· ≤ ·) (𝓝[>] 0) u :=
    isCoboundedUnder_le_of_eventually_le (𝓝[>] 0) (hIoo.mono hu_nonneg)
  have hlog_top : Tendsto (fun δ : ℝ ↦ Real.log (1 / δ)) (𝓝[>] 0) atTop := by
    simp only [one_div]; exact Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  obtain ⟨A, hA⟩ := hu_bd
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have htend : ∀ᶠ δ : ℝ in 𝓝[>] 0, A / Real.log (1 / δ) ≤ ε :=
    (tendsto_const_nhds.div_atTop hlog_top) (Iic_mem_nhds hε)
  refine Filter.limsup_le_of_le hcobdd ?_
  filter_upwards [hIoo, htend] with δ hδ hA_bd
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_one_div hδ.1 hδ.2)
  have heq : (A + Real.log (1 / δ) / idRate hK d) / Real.log (1 / δ) =
      A / Real.log (1 / δ) + (idRate hK d)⁻¹ := by
    field_simp [hlog_pos.ne', hr_pos.ne']
  linarith [hA δ hδ]

private lemma isBoundedUnder_id_of_bound {K : ℕ} (hK : 2 ≤ K) {d : CommunityPartition K}
    (hd : IsOrdered d) {u : ℝ → ℝ}
    (hu_bd : ∃ A : ℝ, ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
      u δ ≤ (A + Real.log (1 / δ) / idRate hK d) / Real.log (1 / δ)) :
    Filter.IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ)) u := by
  have hr_pos : 0 < idRate hK d := idRate_pos hK hd
  obtain ⟨A, hA⟩ := hu_bd
  refine ⟨max 0 A / Real.log 2 + (idRate hK d)⁻¹, Filter.eventually_map.mpr <|
    Filter.eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)) ?_⟩
  intro δ hδ
  have hδ1 : δ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hδ.1, hδ.2.trans (by norm_num)⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_ge : Real.log 2 ≤ Real.log (1 / δ) :=
    Real.log_le_log two_pos (by rw [le_div_iff₀ hδ.1]; linarith [hδ.2])
  have hlog_pos : 0 < Real.log (1 / δ) := lt_of_lt_of_le hlog2 hlog_ge
  have heq : (A + Real.log (1 / δ) / idRate hK d) / Real.log (1 / δ) =
      A / Real.log (1 / δ) + (idRate hK d)⁻¹ := by
    field_simp [hlog_pos.ne', hr_pos.ne']
  have h2 : A / Real.log (1 / δ) ≤ max 0 A / Real.log 2 :=
    (div_le_div_of_nonneg_right (le_max_right 0 A) hlog_pos.le).trans
      (div_le_div_of_nonneg_left (le_max_left 0 A) hlog2 hlog_ge)
  linarith [hA δ hδ1]

private lemma nat_floor_log_bound {K : ℕ} (hK : 2 ≤ K) (T₀ : ℕ) {C₀ r δ : ℝ} (hr : 0 < r)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    ((max T₀ (Nat.floor (max 0 (nimeBeta K (δ / 2) + (K : ℝ) + C₀) / r) + 1) : ℕ) : ℝ) ≤
      ((T₀ : ℝ) + 1 +
        (max 0 (Real.log (2 * ((K : ℝ) - 1)) + (K : ℝ) + C₀)) / r) +
        Real.log (1 / δ) / r := by
  have hKm1 : 0 < (K : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < K))
  have hbeta_eq : nimeBeta K (δ / 2) =
      Real.log (2 * ((K : ℝ) - 1)) + Real.log (1 / δ) := by
    rw [nimeBeta_def, show ((K : ℝ) - 1) / (δ / 2) = (2 * ((K : ℝ) - 1)) * (1 / δ) by ring,
      Real.log_mul (by positivity) (one_div_pos.mpr hδ.1).ne']
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_one_div hδ.1 hδ.2)
  have hfl : (Nat.floor (max 0 (nimeBeta K (δ / 2) + (K : ℝ) + C₀) / r) : ℝ) ≤
      max 0 (nimeBeta K (δ / 2) + (K : ℝ) + C₀) / r := Nat.floor_le (by positivity)
  have hnum : max 0 (nimeBeta K (δ / 2) + (K : ℝ) + C₀) ≤
      max 0 (Real.log (2 * ((K : ℝ) - 1)) + (K : ℝ) + C₀) + Real.log (1 / δ) := by
    rw [hbeta_eq]
    exact max_le (add_nonneg (le_max_left _ _) hlog_pos.le)
      (by linarith [le_max_right (0 : ℝ) (Real.log (2 * ((K : ℝ) - 1)) + (K : ℝ) + C₀)])
  have hdiv : max 0 (nimeBeta K (δ / 2) + (K : ℝ) + C₀) / r ≤
      max 0 (Real.log (2 * ((K : ℝ) - 1)) + (K : ℝ) + C₀) / r + Real.log (1 / δ) / r := by
    rw [← add_div]; exact div_le_div_of_nonneg_right hnum hr.le
  have hle_nat : max T₀ (Nat.floor (max 0 (nimeBeta K (δ / 2) + (K : ℝ) + C₀) / r) + 1) ≤
      T₀ + (Nat.floor (max 0 (nimeBeta K (δ / 2) + (K : ℝ) + C₀) / r) + 1) :=
    max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  have hcast : ((max T₀ (Nat.floor (max 0 (nimeBeta K (δ / 2) + (K : ℝ) + C₀) / r) + 1) : ℕ) :
      ℝ) ≤ (T₀ : ℝ) + ((Nat.floor (max 0 (nimeBeta K (δ / 2) + (K : ℝ) + C₀) / r) : ℝ) + 1) := by
    exact_mod_cast hle_nat
  linarith

private lemma ibcmeRepairedStop_le_of_threshold {K : ℕ} [NeZero K] (hK : 2 ≤ K) {α : ℕ}
    {θ : PMF ℕ} {d : CommunityPartition K} (hd : IsOrdered d) {T₁ t : ℕ} {C₀ : ℝ}
    (hT₁ : d.totalSize + K + 1 ≤ T₁) (hC : T₁ ≤ t)
    (hY : ∀ (s : ℕ) (y : ℕ → Fin K × Bool), T₁ ≤ s →
      (∀ j : Fin K, distinctCountAt j s y = d.sizes j) →
      (s : ℝ) * idRate hK d - C₀ ≤ idY hK α θ s y)
    {δ : ℝ} (ht_gt : (nimeBeta K (δ / 2) + (K : ℝ) + C₀) / idRate hK d < (t : ℝ))
    {y : ℕ → Fin K × Bool} (hy : ∀ j : Fin K, distinctCountAt j t y = d.sizes j) :
    ibcmeRepairedStop hK α θ δ y ≤ (t : WithTop ℕ) := by
  have hr_pos : 0 < idRate hK d := idRate_pos hK hd
  have h1t : 1 ≤ t := le_trans (by omega : 1 ≤ d.totalSize + K + 1) (hT₁.trans hC)
  have hS_pos : ∀ j : Fin K, 1 ≤ distinctCountAt j t y := fun j ↦ by rw [hy j]; exact d.pos j
  have ht_col : ∑ j : Fin K, distinctCountAt j t y + K < t := by
    have hsum : ∑ j : Fin K, distinctCountAt j t y = d.totalSize := by
      simp_rw [hy]; exact (CommunityPartition.totalSize_def d).symm
    omega
  have hmul_gt : nimeBeta K (δ / 2) + (K : ℝ) + C₀ < (t : ℝ) * idRate hK d :=
    (div_lt_iff₀ hr_pos).mp ht_gt
  have hy_gt : nimeBeta K (δ / 2) + (K : ℝ) < idY hK α θ t y := by
    linarith [hY t y hC hy]
  have htrig : ibcmeRepairedTrigger hK α θ δ t y = true :=
    (ibcmeRepairedTrigger_eq_true_iff hK α θ δ t y).mpr (Or.inr ⟨hS_pos, ht_col, hy_gt⟩)
  rw [ibcmeRepairedStop_def]
  exact MeasureTheory.hittingAfter_le_of_mem h1t
    (by simp [htrig] : ibcmeRepairedTrigger hK α θ δ t y ∈ ({true} : Set Bool))

private lemma ibcmeRepairedStop_le_of_mem_allSeen {K : ℕ} [NeZero K] (hK : 2 ≤ K) {α : ℕ}
    (hα : 1 ≤ α) {θ : PMF ℕ} {d : CommunityPartition K} (hd : IsOrdered d)
    (hθ : ∀ j : Fin K, 0 < θ (d.sizes j)) {y : ℕ → Fin K × Bool}
    (hy : y ∈ allSeenEventuallyEvent d) :
    ∃ (T₀ : ℕ) (C₀ : ℝ), ∀ δ : ℝ,
      ibcmeRepairedStop hK α θ δ y ≤
        ((max T₀ (Nat.floor (max 0 (nimeBeta K (δ / 2) + (K : ℝ) + C₀) / idRate hK d) + 1) :
          ℕ) : WithTop ℕ) := by
  obtain ⟨T₁, C₀, hT₁, hY⟩ := idY_ge_of_distinctCountAt_eq hK α hα hd hθ
  rw [allSeenEventuallyEvent_def, Set.mem_iUnion] at hy
  obtain ⟨t₀, ht₀⟩ := hy
  refine ⟨max T₁ t₀, C₀, fun δ ↦ ?_⟩
  let r := idRate hK d
  have hr_pos : 0 < r := idRate_pos hK hd
  let t := max (max T₁ t₀) (Nat.floor (max 0 (nimeBeta K (δ / 2) + (K : ℝ) + C₀) / r) + 1)
  have ht_ge1 : T₁ ≤ t := le_trans (le_max_left _ _) (le_max_left _ _)
  have ht_ge0 : t₀ ≤ t := le_trans (le_max_right _ _) (le_max_left _ _)
  have hfl : (nimeBeta K (δ / 2) + (K : ℝ) + C₀) / r < (t : ℝ) := by
    have h1 := div_le_div_of_nonneg_right (le_max_right 0 (nimeBeta K (δ / 2) + (K : ℝ) + C₀))
      hr_pos.le
    have h2 : max 0 (nimeBeta K (δ / 2) + (K : ℝ) + C₀) / r <
        ((Nat.floor (max 0 (nimeBeta K (δ / 2) + (K : ℝ) + C₀) / r) + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one _
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 (Nat.cast_le.mpr (le_max_right _ _)))
  exact ibcmeRepairedStop_le_of_threshold hK hd hT₁ ht_ge1 hY hfl
    (Set.mem_iInter₂.mp ht₀ t ht_ge0)

/-- Almost-sure finiteness of `ibcmeRepairedStop hK α θ δ` under `identityBasedMeasure d.sizes`. -/
theorem ibcmeRepairedStop_ae_finite {K : ℕ} [NeZero K] (hK : 2 ≤ K) {α : ℕ} (hα : 1 ≤ α)
    {θ : PMF ℕ} {d : CommunityPartition K} (hd : IsOrdered d)
    (hθ : ∀ j : Fin K, 0 < θ (d.sizes j)) (δ : ℝ) :
    ∀ᵐ y ∂identityBasedMeasure d.sizes, ibcmeRepairedStop hK α θ δ y ≠ ⊤ := by
  filter_upwards [allSeenEventuallyEvent_ae hK d] with y hy
  obtain ⟨_, _, hle⟩ := ibcmeRepairedStop_le_of_mem_allSeen hK hα hd hθ hy
  exact ENat.toENNReal_ne_top.mp (ne_top_of_le_ne_top (ENNReal.natCast_ne_top _)
    (ENat.toENNReal_le_natCast.mpr (hle δ)))

/-- Almost-sure finiteness of `ibcmeStop hK α θ δ` under `identityBasedMeasure d.sizes`. -/
theorem ibcmeStop_ae_finite {K : ℕ} [NeZero K] (hK : 2 ≤ K) {α : ℕ} (hα : 1 ≤ α)
    {θ : PMF ℕ} (hθ : ∀ i : ℕ, 1 ≤ i → 0 < θ i) {d : CommunityPartition K} (hd : IsOrdered d)
    (δ : ℝ) :
    ∀ᵐ y ∂identityBasedMeasure d.sizes, ibcmeStop hK α θ δ y ≠ ⊤ := by
  have hθd : ∀ j : Fin K, 0 < θ (d.sizes j) := fun j ↦ hθ (d.sizes j) (d.pos j)
  filter_upwards [ibcmeRepairedStop_ae_finite hK hα hd hθd δ] with y hy
  exact ne_top_of_le_ne_top hy (ibcmeStop_le_ibcmeRepairedStop hK hα hθ δ y)

/-- Almost-sure asymptotic sample-complexity optimality (`eq:asymp_op_1_wi`) for
`ibcmeRepairedStop`. -/
theorem ibcmeRepairedStop_optimality_ae {K : ℕ} [NeZero K] (hK : 2 ≤ K) {α : ℕ} (hα : 1 ≤ α)
    {θ : PMF ℕ} {d : CommunityPartition K} (hd : IsOrdered d)
    (hθ : ∀ j : Fin K, 0 < θ (d.sizes j)) :
    ∀ᵐ y ∂identityBasedMeasure d.sizes,
      (∀ δ ∈ Set.Ioo (0 : ℝ) 1, ibcmeRepairedStop hK α θ δ y ≠ ⊤) ∧
      Filter.limsup (fun δ : ℝ ↦
        (ENat.toENNReal (ibcmeRepairedStop hK α θ δ y)).toReal / Real.log (1 / δ)) (𝓝[>] 0) ≤
        (idRate hK d)⁻¹ := by
  have hr_pos : 0 < idRate hK d := idRate_pos hK hd
  filter_upwards [allSeenEventuallyEvent_ae hK d] with y hy
  obtain ⟨T₀, C₀, hle⟩ := ibcmeRepairedStop_le_of_mem_allSeen hK hα hd hθ hy
  refine ⟨fun δ _ ↦ ENat.toENNReal_ne_top.mp (ne_top_of_le_ne_top (ENNReal.natCast_ne_top _)
    (ENat.toENNReal_le_natCast.mpr (hle δ))), ?_⟩
  refine limsup_le_inv_idRate_of_bound hK hd
    (fun δ hδ ↦ div_nonneg ENNReal.toReal_nonneg (Real.log_pos (one_lt_one_div hδ.1 hδ.2)).le)
    ⟨(T₀ : ℝ) + 1 + max 0 (Real.log (2 * ((K : ℝ) - 1)) + (K : ℝ) + C₀) / idRate hK d,
      fun δ hδ ↦ ?_⟩
  have hstop_le : (ENat.toENNReal (ibcmeRepairedStop hK α θ δ y)).toReal ≤
      ((max T₀ (Nat.floor (max 0 (nimeBeta K (δ / 2) + (K : ℝ) + C₀) / idRate hK d) + 1) :
        ℕ) : ℝ) :=
    (ENNReal.toReal_mono (ENNReal.natCast_ne_top _)
      (ENat.toENNReal_le_natCast.mpr (hle δ))).trans_eq (ENNReal.toReal_natCast _)
  exact div_le_div_of_nonneg_right (hstop_le.trans (nat_floor_log_bound hK T₀ hr_pos hδ))
    (Real.log_pos (one_lt_one_div hδ.1 hδ.2)).le

/-- Almost-sure asymptotic sample-complexity optimality (`eq:asymp_op_1_wi`) for `ibcmeStop`. -/
theorem ibcmeStop_optimality_ae {K : ℕ} [NeZero K] (hK : 2 ≤ K) {α : ℕ} (hα : 1 ≤ α)
    {θ : PMF ℕ} (hθ : ∀ i : ℕ, 1 ≤ i → 0 < θ i) {d : CommunityPartition K} (hd : IsOrdered d) :
    ∀ᵐ y ∂identityBasedMeasure d.sizes,
      (∀ δ ∈ Set.Ioo (0 : ℝ) 1, ibcmeStop hK α θ δ y ≠ ⊤) ∧
      Filter.limsup (fun δ : ℝ ↦
        (ENat.toENNReal (ibcmeStop hK α θ δ y)).toReal / Real.log (1 / δ)) (𝓝[>] 0) ≤
        (idRate hK d)⁻¹ := by
  have hr_pos : 0 < idRate hK d := idRate_pos hK hd
  have hθd : ∀ j : Fin K, 0 < θ (d.sizes j) := fun j ↦ hθ (d.sizes j) (d.pos j)
  filter_upwards [allSeenEventuallyEvent_ae hK d] with y hy
  obtain ⟨T₀, C₀, hle⟩ := ibcmeRepairedStop_le_of_mem_allSeen hK hα hd hθd hy
  have hle' : ∀ δ : ℝ, ibcmeStop hK α θ δ y ≤
      ((max T₀ (Nat.floor (max 0 (nimeBeta K (δ / 2) + (K : ℝ) + C₀) / idRate hK d) + 1) :
        ℕ) : WithTop ℕ) :=
    fun δ ↦ (ibcmeStop_le_ibcmeRepairedStop hK hα hθ δ y).trans (hle δ)
  refine ⟨fun δ _ ↦ ENat.toENNReal_ne_top.mp (ne_top_of_le_ne_top (ENNReal.natCast_ne_top _)
    (ENat.toENNReal_le_natCast.mpr (hle' δ))), ?_⟩
  refine limsup_le_inv_idRate_of_bound hK hd
    (fun δ hδ ↦ div_nonneg ENNReal.toReal_nonneg (Real.log_pos (one_lt_one_div hδ.1 hδ.2)).le)
    ⟨(T₀ : ℝ) + 1 + max 0 (Real.log (2 * ((K : ℝ) - 1)) + (K : ℝ) + C₀) / idRate hK d,
      fun δ hδ ↦ ?_⟩
  have hstop_le : (ENat.toENNReal (ibcmeStop hK α θ δ y)).toReal ≤
      ((max T₀ (Nat.floor (max 0 (nimeBeta K (δ / 2) + (K : ℝ) + C₀) / idRate hK d) + 1) :
        ℕ) : ℝ) :=
    (ENNReal.toReal_mono (ENNReal.natCast_ne_top _)
      (ENat.toENNReal_le_natCast.mpr (hle' δ))).trans_eq (ENNReal.toReal_natCast _)
  exact div_le_div_of_nonneg_right (hstop_le.trans (nat_floor_log_bound hK T₀ hr_pos hδ))
    (Real.log_pos (one_lt_one_div hδ.1 hδ.2)).le

private lemma lintegral_ibcmeRepairedStop_le {K : ℕ} [NeZero K] (hK : 2 ≤ K) {α : ℕ}
    (hα : 1 ≤ α) {θ : PMF ℕ} {d : CommunityPartition K} (hd : IsOrdered d)
    (hθ : ∀ j : Fin K, 0 < θ (d.sizes j)) :
    ∃ (T₁ : ℕ) (C₀ : ℝ), ∀ δ : ℝ,
      ∫⁻ y, ENat.toENNReal (ibcmeRepairedStop hK α θ δ y) ∂identityBasedMeasure d.sizes ≤
        ((max T₁ (Nat.floor (max 0 (nimeBeta K (δ / 2) + (K : ℝ) + C₀) / idRate hK d) + 1) :
          ℕ) : ℝ≥0∞) + ((d.totalSize ^ 2 : ℕ) : ℝ≥0∞) := by
  obtain ⟨T₁, C₀, hT₁, hY⟩ := idY_ge_of_distinctCountAt_eq hK α hα hd hθ
  refine ⟨T₁, C₀, fun δ ↦ ?_⟩
  let P := identityBasedMeasure d.sizes
  let r := idRate hK d
  have hr_pos : 0 < r := idRate_pos hK hd
  let Tcut : ℕ := max T₁ (Nat.floor (max 0 (nimeBeta K (δ / 2) + (K : ℝ) + C₀) / r) + 1)
  have hcake : ∫⁻ y, ENat.toENNReal (ibcmeRepairedStop hK α θ δ y) ∂P =
      ∑' T : ℕ, P {y | (T : WithTop ℕ) < ibcmeRepairedStop hK α θ δ y} :=
    MeasureTheory.lintegral_toENNReal_eq_tsum_measure_gt P
      (isStoppingTime_ibcmeRepairedStop hK α θ δ).measurable'
  have hsplit : ∑' T : ℕ, P {y | (T : WithTop ℕ) < ibcmeRepairedStop hK α θ δ y} =
      (∑ T ∈ Finset.range Tcut, P {y | (T : WithTop ℕ) < ibcmeRepairedStop hK α θ δ y}) +
        ∑' k : ℕ, P {y | ((Tcut + k : ℕ) : WithTop ℕ) < ibcmeRepairedStop hK α θ δ y} := by
    simpa only [Nat.add_comm] using (CompleteLattice.summable.sum_add_tsum_nat_add' (k := Tcut)
      (f := fun T : ℕ ↦ P {y | (T : WithTop ℕ) < ibcmeRepairedStop hK α θ δ y})).symm
  have hd_pos : ∃ j : Fin K, 0 < d.sizes j := ⟨⟨0, by omega⟩, d.pos _⟩
  have hprob := isProbabilityMeasure_identityBasedMeasure d.sizes hd_pos
  have hhead : ∑ T ∈ Finset.range Tcut, P {y | (T : WithTop ℕ) < ibcmeRepairedStop hK α θ δ y} ≤
      (Tcut : ℝ≥0∞) := (Finset.sum_le_sum fun _ _ ↦ prob_le_one).trans_eq (by simp)
  let r_enn : ℝ≥0∞ := ((d.totalSize - 1 : ℕ) : ℝ≥0∞) / (d.totalSize : ℝ≥0∞)
  have h2N : 2 ≤ d.totalSize := by
    have := d.sizes_lt_totalSize hK ⟨0, by omega⟩
    have := d.pos ⟨0, by omega⟩
    omega
  have hr_le : r_enn ≤ 1 := (stepRatio_lt_one hK d).le
  have htail_k : ∀ k : ℕ,
      P {y | ((Tcut + k : ℕ) : WithTop ℕ) < ibcmeRepairedStop hK α θ δ y} ≤
        (d.totalSize : ℝ≥0∞) * r_enn ^ k := fun k ↦ by
    have hfl : (nimeBeta K (δ / 2) + (K : ℝ) + C₀) / r < ((Tcut + k : ℕ) : ℝ) := by
      have h1 := div_le_div_of_nonneg_right (le_max_right 0 (nimeBeta K (δ / 2) + (K : ℝ) + C₀))
        hr_pos.le
      have h2 : max 0 (nimeBeta K (δ / 2) + (K : ℝ) + C₀) / r <
          ((Nat.floor (max 0 (nimeBeta K (δ / 2) + (K : ℝ) + C₀) / r) + 1 : ℕ) : ℝ) := by
        push_cast; exact Nat.lt_floor_add_one _
      exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2
        (Nat.cast_le.mpr (le_trans (le_max_right _ _) (Nat.le_add_right _ _))))
    have hsub : {y : ℕ → Fin K × Bool |
          ((Tcut + k : ℕ) : WithTop ℕ) < ibcmeRepairedStop hK α θ δ y} ⊆
        {y : ℕ → Fin K × Bool | ¬ ∀ j : Fin K, distinctCountAt j (Tcut + k) y = d.sizes j} := by
      intro y hy_lt hy_eq
      have hle := ibcmeRepairedStop_le_of_threshold hK hd hT₁
        (le_trans (le_max_left _ _) (Nat.le_add_right _ _)) hY hfl hy_eq
      exact not_lt_of_ge hle (Set.mem_ofPred_eq.mp hy_lt)
    have hm1 := (measure_mono hsub).trans (measure_not_allSeen_le d (Tcut + k))
    refine hm1.trans (mul_le_mul_of_nonneg_left ?_ zero_le)
    change r_enn ^ (Tcut + k) ≤ r_enn ^ k
    rw [pow_add]
    exact mul_le_of_le_one_left zero_le (pow_le_one' hr_le Tcut)
  have hinv_eq : (1 - r_enn)⁻¹ = (d.totalSize : ℝ≥0∞) := by
    have hN0 : (d.totalSize : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hNtop : (d.totalSize : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hsum1 : ((d.totalSize - 1 : ℕ) : ℝ≥0∞) / (d.totalSize : ℝ≥0∞) +
        (d.totalSize : ℝ≥0∞)⁻¹ = 1 := by
      rw [div_eq_mul_inv]
      conv_lhs => rhs; rw [← one_mul ((d.totalSize : ℝ≥0∞)⁻¹)]
      rw [← add_mul]
      conv_lhs =>
        rw [← Nat.cast_one (R := ℝ≥0∞), ← Nat.cast_add,
          Nat.sub_add_cancel (by omega : 1 ≤ d.totalSize)]
      rw [ENNReal.mul_inv_cancel hN0 hNtop]
    have hsub : (1 : ℝ≥0∞) - r_enn = (d.totalSize : ℝ≥0∞)⁻¹ :=
      ENNReal.sub_eq_of_eq_add_rev (by simp [r_enn, hN0, hNtop, ENNReal.div_eq_top]) hsum1.symm
    rw [hsub, inv_inv]
  have htail : ∑' k : ℕ, P {y | ((Tcut + k : ℕ) : WithTop ℕ) < ibcmeRepairedStop hK α θ δ y} ≤
      ((d.totalSize ^ 2 : ℕ) : ℝ≥0∞) := by
    calc ∑' k : ℕ, P {y | ((Tcut + k : ℕ) : WithTop ℕ) < ibcmeRepairedStop hK α θ δ y}
        ≤ ∑' k : ℕ, (d.totalSize : ℝ≥0∞) * r_enn ^ k := tsum_le_tsum htail_k
      _ = (d.totalSize : ℝ≥0∞) * ∑' k : ℕ, r_enn ^ k := ENNReal.tsum_mul_left
      _ = (d.totalSize : ℝ≥0∞) * (1 - r_enn)⁻¹ := by rw [ENNReal.tsum_geometric]
      _ = ((d.totalSize ^ 2 : ℕ) : ℝ≥0∞) := by rw [hinv_eq, sq, Nat.cast_mul]
  change ∫⁻ y, ENat.toENNReal (ibcmeRepairedStop hK α θ δ y) ∂P ≤
    (Tcut : ℝ≥0∞) + ((d.totalSize ^ 2 : ℕ) : ℝ≥0∞)
  rw [hcake, hsplit]
  exact add_le_add hhead htail

/-- Under `identityBasedMeasure d.sizes`, `ibcmeRepairedStop hK α θ δ` has finite expectation. -/
theorem ibcmeRepairedStop_lintegral_ne_top {K : ℕ} [NeZero K] (hK : 2 ≤ K) {α : ℕ} (hα : 1 ≤ α)
    {θ : PMF ℕ} {d : CommunityPartition K} (hd : IsOrdered d)
    (hθ : ∀ j : Fin K, 0 < θ (d.sizes j)) (δ : ℝ) :
    ∫⁻ y, ENat.toENNReal (ibcmeRepairedStop hK α θ δ y) ∂identityBasedMeasure d.sizes ≠ ⊤ := by
  obtain ⟨_, _, hle⟩ := lintegral_ibcmeRepairedStop_le hK hα hd hθ
  exact ne_top_of_le_ne_top
    (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top _, ENNReal.natCast_ne_top _⟩) (hle δ)

/-- Under `identityBasedMeasure d.sizes`, `ibcmeStop hK α θ δ` has finite expectation. -/
theorem ibcmeStop_lintegral_ne_top {K : ℕ} [NeZero K] (hK : 2 ≤ K) {α : ℕ} (hα : 1 ≤ α)
    {θ : PMF ℕ} (hθ : ∀ i : ℕ, 1 ≤ i → 0 < θ i) {d : CommunityPartition K} (hd : IsOrdered d)
    (δ : ℝ) :
    ∫⁻ y, ENat.toENNReal (ibcmeStop hK α θ δ y) ∂identityBasedMeasure d.sizes ≠ ⊤ := by
  have hθd : ∀ j : Fin K, 0 < θ (d.sizes j) := fun j ↦ hθ (d.sizes j) (d.pos j)
  refine ne_top_of_le_ne_top (ibcmeRepairedStop_lintegral_ne_top hK hα hd hθd δ) ?_
  exact lintegral_mono fun y ↦ ENat.toENNReal_mono (ibcmeStop_le_ibcmeRepairedStop hK hα hθ δ y)

/-- Expected sample-complexity optimality (`eq:asymp_op_2_wi`) for `ibcmeRepairedStop`. -/
theorem ibcmeRepairedStop_optimality_exp {K : ℕ} [NeZero K] (hK : 2 ≤ K) {α : ℕ} (hα : 1 ≤ α)
    {θ : PMF ℕ} {d : CommunityPartition K} (hd : IsOrdered d)
    (hθ : ∀ j : Fin K, 0 < θ (d.sizes j)) :
    Filter.limsup (fun δ : ℝ ↦
      (∫⁻ y, ENat.toENNReal (ibcmeRepairedStop hK α θ δ y)
          ∂identityBasedMeasure d.sizes).toReal /
        Real.log (1 / δ)) (𝓝[>] 0) ≤ (idRate hK d)⁻¹ := by
  have hr_pos : 0 < idRate hK d := idRate_pos hK hd
  obtain ⟨T₁, C₀, hle⟩ := lintegral_ibcmeRepairedStop_le hK hα hd hθ
  refine limsup_le_inv_idRate_of_bound hK hd
    (fun δ hδ ↦ div_nonneg ENNReal.toReal_nonneg (Real.log_pos (one_lt_one_div hδ.1 hδ.2)).le)
    ⟨(T₁ : ℝ) + 1 + max 0 (Real.log (2 * ((K : ℝ) - 1)) + (K : ℝ) + C₀) / idRate hK d +
        ((d.totalSize ^ 2 : ℕ) : ℝ), fun δ hδ ↦ ?_⟩
  let M : ℕ := max T₁ (Nat.floor (max 0 (nimeBeta K (δ / 2) + (K : ℝ) + C₀) / idRate hK d) + 1)
  have htoReal : (∫⁻ y, ENat.toENNReal (ibcmeRepairedStop hK α θ δ y)
        ∂identityBasedMeasure d.sizes).toReal ≤
      (M : ℝ) + ((d.totalSize ^ 2 : ℕ) : ℝ) := by
    refine (ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top M, ENNReal.natCast_ne_top _⟩)
      (hle δ)).trans_eq ?_
    rw [ENNReal.toReal_add (ENNReal.natCast_ne_top M) (ENNReal.natCast_ne_top _),
      ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  have hfl : (M : ℝ) ≤ (T₁ : ℝ) + 1 +
      max 0 (Real.log (2 * ((K : ℝ) - 1)) + (K : ℝ) + C₀) / idRate hK d +
      Real.log (1 / δ) / idRate hK d :=
    nat_floor_log_bound hK T₁ (C₀ := C₀) hr_pos hδ
  exact div_le_div_of_nonneg_right (by linarith) (Real.log_pos (one_lt_one_div hδ.1 hδ.2)).le

/-- Expected sample-complexity optimality (`eq:asymp_op_2_wi`) for `ibcmeStop`. -/
theorem ibcmeStop_optimality_exp {K : ℕ} [NeZero K] (hK : 2 ≤ K) {α : ℕ} (hα : 1 ≤ α)
    {θ : PMF ℕ} (hθ : ∀ i : ℕ, 1 ≤ i → 0 < θ i) {d : CommunityPartition K} (hd : IsOrdered d) :
    Filter.limsup (fun δ : ℝ ↦
      (∫⁻ y, ENat.toENNReal (ibcmeStop hK α θ δ y)
          ∂identityBasedMeasure d.sizes).toReal /
        Real.log (1 / δ)) (𝓝[>] 0) ≤ (idRate hK d)⁻¹ := by
  have hθd : ∀ j : Fin K, 0 < θ (d.sizes j) := fun j ↦ hθ (d.sizes j) (d.pos j)
  refine (Filter.limsup_le_limsup ?_ ?_ ?_).trans
    (ibcmeRepairedStop_optimality_exp hK hα hd hθd)
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
    have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_one_div hδ.1 hδ.2)
    refine div_le_div_of_nonneg_right (ENNReal.toReal_mono
      (ibcmeRepairedStop_lintegral_ne_top hK hα hd hθd δ)
      (lintegral_mono fun y ↦ ENat.toENNReal_mono
        (ibcmeStop_le_ibcmeRepairedStop hK hα hθ δ y))) hlog_pos.le
  · exact isCoboundedUnder_le_of_eventually_le (𝓝[>] 0)
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun δ hδ ↦
        div_nonneg ENNReal.toReal_nonneg (Real.log_pos (one_lt_one_div hδ.1 hδ.2)).le)
  · have hr_pos : 0 < idRate hK d := idRate_pos hK hd
    obtain ⟨T₁, C₀, hle⟩ := lintegral_ibcmeRepairedStop_le hK hα hd hθd
    refine isBoundedUnder_id_of_bound hK hd
      ⟨(T₁ : ℝ) + 1 + max 0 (Real.log (2 * ((K : ℝ) - 1)) + (K : ℝ) + C₀) / idRate hK d +
          ((d.totalSize ^ 2 : ℕ) : ℝ), fun δ hδ ↦ ?_⟩
    let M : ℕ := max T₁
      (Nat.floor (max 0 (nimeBeta K (δ / 2) + (K : ℝ) + C₀) / idRate hK d) + 1)
    have htoReal : (∫⁻ y, ENat.toENNReal (ibcmeRepairedStop hK α θ δ y)
          ∂identityBasedMeasure d.sizes).toReal ≤
        (M : ℝ) + ((d.totalSize ^ 2 : ℕ) : ℝ) := by
      refine (ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top M, ENNReal.natCast_ne_top _⟩)
        (hle δ)).trans_eq ?_
      rw [ENNReal.toReal_add (ENNReal.natCast_ne_top M) (ENNReal.natCast_ne_top _),
        ENNReal.toReal_natCast, ENNReal.toReal_natCast]
    have hfl : (M : ℝ) ≤ (T₁ : ℝ) + 1 +
        max 0 (Real.log (2 * ((K : ℝ) - 1)) + (K : ℝ) + C₀) / idRate hK d +
        Real.log (1 / δ) / idRate hK d :=
      nat_floor_log_bound hK T₁ (C₀ := C₀) hr_pos hδ
    exact div_le_div_of_nonneg_right (by linarith) (Real.log_pos (one_lt_one_div hδ.1 hδ.2)).le

/-- **Asymptotic optimality of repaired `IB-CME` (`thm:optimality_identitybased`)**:
for `2 ≤ K`, `1 ≤ α`, prior `θ` supported on `ℕ_+` (`∀ i ≥ 1, 0 < θ i`), and ordered `d`:
1. `ibcmeRepairedAlg` stops in finite time almost surely for every `δ ∈ (0, 1)`.
2. Almost surely, `(∀ δ ∈ (0, 1), τ_δ ≠ ⊤)` and
   `limsup_{δ → 0+} τ_δ / log (1 / δ) ≤ (log ((N - d₁ + d₀) / N))⁻¹` (`eq:asymp_op_1_wi`).
3. In expectation,
   `limsup_{δ → 0+} E[τ_δ] / log (1 / δ) ≤ (log ((N - d₁ + d₀) / N))⁻¹` (`eq:asymp_op_2_wi`). -/
theorem thm_optimality_identitybased_repaired {K : ℕ} [NeZero K] (hK : 2 ≤ K) {α : ℕ}
    (hα : 1 ≤ α) {θ : PMF ℕ} (hθ : ∀ i : ℕ, 1 ≤ i → 0 < θ i)
    {d : CommunityPartition K} (hd : IsOrdered d) :
    (∀ δ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ᵐ y ∂identityBasedMeasure d.sizes, (ibcmeRepairedAlg hK α θ δ).stop y ≠ ⊤) ∧
    (∀ᵐ y ∂identityBasedMeasure d.sizes,
      (∀ δ ∈ Set.Ioo (0 : ℝ) 1, (ibcmeRepairedAlg hK α θ δ).stop y ≠ ⊤) ∧
      Filter.limsup (fun δ : ℝ ↦
        (ENat.toENNReal ((ibcmeRepairedAlg hK α θ δ).stop y)).toReal / Real.log (1 / δ))
        (𝓝[>] 0) ≤
        (Real.log (((d.totalSize - d.sizes ⟨1, by omega⟩ + d.sizes ⟨0, by omega⟩ : ℕ) : ℝ) /
          (d.totalSize : ℝ)))⁻¹) ∧
    Filter.limsup (fun δ : ℝ ↦
      (∫⁻ y, ENat.toENNReal ((ibcmeRepairedAlg hK α θ δ).stop y)
          ∂identityBasedMeasure d.sizes).toReal /
        Real.log (1 / δ)) (𝓝[>] 0) ≤
      (Real.log (((d.totalSize - d.sizes ⟨1, by omega⟩ + d.sizes ⟨0, by omega⟩ : ℕ) : ℝ) /
        (d.totalSize : ℝ)))⁻¹ := by
  have hθd : ∀ j : Fin K, 0 < θ (d.sizes j) := fun j ↦ hθ (d.sizes j) (d.pos j)
  simpa only [ibcmeRepairedAlg_stop, idRate_def] using
    ⟨fun δ _ ↦ ibcmeRepairedStop_ae_finite hK hα hd hθd δ,
     ibcmeRepairedStop_optimality_ae hK hα hd hθd,
     ibcmeRepairedStop_optimality_exp hK hα hd hθd⟩

/-- **Asymptotic optimality of literal `IB-CME` (`thm:optimality_identitybased`)**:
for `2 ≤ K`, `1 ≤ α`, prior `θ` supported on `ℕ_+` (`∀ i ≥ 1, 0 < θ i`), and ordered `d`,
the literal `IB-CME` stopping time (`alg:identitybased`) satisfies almost-sure finiteness,
`eq:asymp_op_1_wi`, and `eq:asymp_op_2_wi`. -/
theorem thm_optimality_identitybased {K : ℕ} [NeZero K] (hK : 2 ≤ K) {α : ℕ} (hα : 1 ≤ α)
    {θ : PMF ℕ} (hθ : ∀ i : ℕ, 1 ≤ i → 0 < θ i)
    {d : CommunityPartition K} (hd : IsOrdered d) :
    (∀ δ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ᵐ y ∂identityBasedMeasure d.sizes, (ibcmeAlg hK α θ δ).stop y ≠ ⊤) ∧
    (∀ᵐ y ∂identityBasedMeasure d.sizes,
      (∀ δ ∈ Set.Ioo (0 : ℝ) 1, (ibcmeAlg hK α θ δ).stop y ≠ ⊤) ∧
      Filter.limsup (fun δ : ℝ ↦
        (ENat.toENNReal ((ibcmeAlg hK α θ δ).stop y)).toReal / Real.log (1 / δ))
        (𝓝[>] 0) ≤
        (Real.log (((d.totalSize - d.sizes ⟨1, by omega⟩ + d.sizes ⟨0, by omega⟩ : ℕ) : ℝ) /
          (d.totalSize : ℝ)))⁻¹) ∧
    Filter.limsup (fun δ : ℝ ↦
      (∫⁻ y, ENat.toENNReal ((ibcmeAlg hK α θ δ).stop y)
          ∂identityBasedMeasure d.sizes).toReal /
        Real.log (1 / δ)) (𝓝[>] 0) ≤
      (Real.log (((d.totalSize - d.sizes ⟨1, by omega⟩ + d.sizes ⟨0, by omega⟩ : ℕ) : ℝ) /
        (d.totalSize : ℝ)))⁻¹ := by
  simpa only [ibcmeAlg_stop, idRate_def] using
    ⟨fun δ _ ↦ ibcmeStop_ae_finite hK hα hθ hd δ,
     ibcmeStop_optimality_ae hK hα hθ hd,
     ibcmeStop_optimality_exp hK hα hθ hd⟩

end AsymptoticOptimality

end Papers.arxiv_2309_12687
