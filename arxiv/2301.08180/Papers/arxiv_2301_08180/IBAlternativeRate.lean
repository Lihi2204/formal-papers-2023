module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wolfgang König and Charles Kwofie,
"The throughput in multi-channel (slotted) ALOHA: large deviations and analysis of bad events",
arXiv:2301.08180 (v1), https://arxiv.org/abs/2301.08180.
Original paper copyright (c) 2023 Wolfgang König and Charles Kwofie, licensed under Creative
Commons Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by or affiliation with the original authors or copyright holders is implied.
See Papers/arxiv_2301_08180/README.md. -/

public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2301_08180.Defs

import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Alternative Cramér Rate Function for Protocol `(L, IB)`

Finite-`N` conditional count decomposition, truncated-Poisson conditional measures, Cramér and
parameter-free Legendre rate functions, and Cramér change-of-variables shift identities for
slotted ALOHA under local access `(L)` and interference-based success `(IB)`.

## Main declarations

- **Finite-`N` conditional decomposition (`\eqref{d1}`)**:
  `alohaLocalIBMeasure_count_eq_choose_mul_restrict`,
  `alohaLocalIBMeasure_count_eq_choose_mul`.
- **Truncated Poisson Cramér & Legendre rate functions (`\eqref{ratefctalternate}`)**:
  `alohaCondPoissonLower`, `alohaCondPoissonUpper`, `alohaCramerRateIBLower`,
  `alohaCramerRateIBUpper`, `alohaRateIBLower`, `alohaRateIBUpper`, `IsFeasibleAlohaIB`,
  `alohaRateLIBAlt`, `alohaCramerRateIBLower_shift_eq`, `alohaCramerRateIBUpper_shift_eq`,
  `alohaRateLIBAlt_eq_cramer`, `alohaRateLIBAlt_eq_cramer_r_eq_zero`,
  `alohaRateLIBAlt_eq_cramer_r_eq_one`.

## Source correspondence

- `main.tex`, Remark 1.6 (`\label{rem-altratefct}`, lines 391–394)
  and Section 2.3 (`\label{sec-ProofThm1}`, `\eqref{d1}`, `\eqref{ratefctalternate}`,
  lines 635–674).

## Formalization Notes

None. -/

public section
noncomputable section
open Filter InformationTheory MeasureTheory ProbabilityTheory Set Topology TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory
namespace Papers.arxiv_2301_08180

/-! ### 1. Finite-`N` conditional decomposition -/

section FiniteDecomposition

private lemma map_slotAttempts_alohaLocalIBMeasure (b p : ℝ) (N : ℕ) :
    (alohaLocalIBMeasure b p N).map
      (fun ω : AlohaLocalIBConfig b N ↦ fun j : Fin N ↦ alohaLocalIBSlotAttempts ω j) =
      Measure.pi fun _ : Fin N ↦ binomial (alohaParticipants b N) (alohaLocalSlotProb p N) := by
  let f : (Fin (alohaParticipants b N) → Bool) → ℕ :=
    fun ωj ↦ (Finset.univ.filter fun i ↦ ωj i = true).card
  rw [alohaLocalIBMeasure_def]
  simp_rw [alohaLocalIBSlotAttempts_def]
  rw [Measure.pi_map_pi fun _ ↦ (measurable_of_countable f).aemeasurable]
  congr 1; funext j
  exact (hasLaw_card_filter_true_pi_alohaBoolBernoulli
    (alohaParticipants b N) (alohaLocalSlotProb p N)).map_eq

private lemma pi_singleton_factor (β : Measure ℕ) [SigmaFinite β] (N : ℕ) (S : Finset (Fin N))
    (y : Fin N → ℕ) :
    (Measure.pi fun _ : Fin N ↦ β) {y} =
      (Measure.pi fun _ : S ↦ β) {fun j : S ↦ y j.1} *
      (Measure.pi fun _ : (Sᶜ : Finset (Fin N)) ↦ β) {fun j : (Sᶜ : Finset (Fin N)) ↦ y j.1} := by
  rw [Measure.pi_singleton, Measure.pi_singleton, Measure.pi_singleton,
    ← Finset.prod_mul_prod_compl S (fun j : Fin N ↦ β {y j}),
    ← Finset.prod_coe_sort S (fun j : Fin N ↦ β {y j}),
    ← Finset.prod_coe_sort Sᶜ (fun j : Fin N ↦ β {y j})]

private lemma pi_set_factor_compl (β : Measure ℕ) [IsProbabilityMeasure β] (N : ℕ)
    (S : Finset (Fin N)) (A : (S → ℕ) → Prop) (B : ((Sᶜ : Finset (Fin N)) → ℕ) → Prop) :
    (Measure.pi fun _ : Fin N ↦ β)
      {x : Fin N → ℕ | A (fun j : S ↦ x j.1) ∧ B (fun j : (Sᶜ : Finset (Fin N)) ↦ x j.1)} =
      (Measure.pi fun _ : S ↦ β) {u | A u} *
      (Measure.pi fun _ : (Sᶜ : Finset (Fin N)) ↦ β) {v | B v} := by
  classical
  let e : (Fin N → ℕ) ≃ (S → ℕ) × ((Sᶜ : Finset (Fin N)) → ℕ) :=
    { toFun := fun x ↦ (fun j : S ↦ x j.1, fun j : (Sᶜ : Finset (Fin N)) ↦ x j.1)
      invFun := fun uv j ↦ if hj : j ∈ S then uv.1 ⟨j, hj⟩ else uv.2 ⟨j, Finset.mem_compl.mpr hj⟩
      left_inv := fun x ↦ by ext j; by_cases hj : j ∈ S <;> simp [hj]
      right_inv := fun uv ↦ by
        ext k; · simp [k.2]
        · have hk : k.1 ∉ S := Finset.mem_compl.mp k.2; simp [hk] }
  have he : ∀ (u : S → ℕ) (v : (Sᶜ : Finset (Fin N)) → ℕ),
      (Measure.pi fun _ : Fin N ↦ β) {e.symm (u, v)} =
        (Measure.pi fun _ : S ↦ β) {u} * (Measure.pi fun _ : (Sᶜ : Finset (Fin N)) ↦ β) {v} := by
    intro u v; rw [pi_singleton_factor β N S (e.symm (u, v))]
    congr 1; · congr 2; ext k; simp [e, k.2]
    · congr 2; ext k; have hk : k.1 ∉ S := Finset.mem_compl.mp k.2; simp [e, hk]
  have hmap : ((Measure.pi fun _ : Fin N ↦ β).map e) =
      (Measure.pi fun _ : S ↦ β).prod (Measure.pi fun _ : (Sᶜ : Finset (Fin N)) ↦ β) := by
    refine Measure.ext_of_singleton fun uv : (S → ℕ) × ((Sᶜ : Finset (Fin N)) → ℕ) ↦ ?_
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton uv),
      ← Set.singleton_prod_singleton, Measure.prod_prod, Set.singleton_prod_singleton]
    have hpre : e ⁻¹' {uv} = {e.symm uv} := by ext x; simp [e.eq_symm_apply]
    rw [hpre, he uv.1 uv.2]
  have hset : {x : Fin N → ℕ | A (fun j : S ↦ x j.1) ∧ B (fun j : (Sᶜ : Finset (Fin N)) ↦ x j.1)} =
      e ⁻¹' ({u | A u} ×ˢ {v | B v}) := by ext x; simp [e]
  rw [hset, ← Measure.map_apply (measurable_of_countable _)
    (({u | A u}).to_countable.measurableSet.prod ({v | B v}).to_countable.measurableSet),
    hmap, Measure.prod_prod]

private lemma pi_reindex_eq {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (e : ι₁ ≃ ι₂)
    (β : Measure ℕ) [SigmaFinite β] (P : (ι₂ → ℕ) → Prop) :
    (Measure.pi fun _ : ι₁ ↦ β) {u : ι₁ → ℕ | P (u ∘ e.symm)} =
      (Measure.pi fun _ : ι₂ ↦ β) {v : ι₂ → ℕ | P v} := by
  let φ : (ι₁ → ℕ) ≃ (ι₂ → ℕ) := Equiv.piCongrLeft' (fun _ ↦ ℕ) e
  have hmap : (Measure.pi fun _ : ι₁ ↦ β).map φ = Measure.pi fun _ : ι₂ ↦ β := by
    refine Measure.ext_of_singleton fun v : ι₂ → ℕ ↦ ?_
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton v)]
    have hpre : φ ⁻¹' {v} = {φ.symm v} := by ext u; simp [φ.eq_symm_apply]
    rw [hpre, Measure.pi_singleton, Measure.pi_singleton]
    simpa [φ] using e.prod_comp fun j ↦ β {v j}
  have hset : {u : ι₁ → ℕ | P (u ∘ e.symm)} = φ ⁻¹' {v : ι₂ → ℕ | P v} := rfl
  rw [hset, ← Measure.map_apply (measurable_of_countable _) ({v | P v}).to_countable.measurableSet,
    hmap]

private lemma pi_restrict_univ_pi {ι : Type*} [Fintype ι] (β : Measure ℕ) [SigmaFinite β]
    (S : Set ℕ) :
    (Measure.pi fun _ : ι ↦ β).restrict (Set.pi Set.univ fun _ : ι ↦ S) =
      Measure.pi fun _ : ι ↦ β.restrict S := by
  refine Measure.ext_of_singleton fun x : ι → ℕ ↦ ?_
  rw [Measure.restrict_apply (measurableSet_singleton x), Measure.pi_singleton]
  by_cases hx : x ∈ Set.pi Set.univ fun _ : ι ↦ S
  · rw [Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr hx), Measure.pi_singleton]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Measure.restrict_apply (measurableSet_singleton (x i)),
      Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr (hx i trivial))]
  · rw [Set.singleton_inter_eq_empty.mpr hx, measure_empty]
    simp only [Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hx
    obtain ⟨i, hi⟩ := hx
    refine (Finset.prod_eq_zero (Finset.mem_univ i) ?_).symm
    rw [Measure.restrict_apply (measurableSet_singleton (x i)),
      Set.singleton_inter_eq_empty.mpr hi, measure_empty]

private lemma pi_restrict_pred_eq (β : Measure ℕ) [IsProbabilityMeasure β]
    (P : ℕ → Prop) (m t : ℕ) :
    (Measure.pi fun _ : Fin m ↦ β).real {x : Fin m → ℕ | (∀ j, P (x j)) ∧ ∑ j, x j = t} =
      β.real {k | P k} ^ m *
        (Measure.pi fun _ : Fin m ↦ β[|{k | P k}]).real {x : Fin m → ℕ | ∑ j, x j = t} := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · by_cases ht : t = 0
    · simp [Measure.real, ht]
    · have hemp : {x : Fin 0 → ℕ | (∀ j, P (x j)) ∧ ∑ j, x j = t} = ∅ := by
        ext x; simp [Ne.symm ht]
      have hemp' : {x : Fin 0 → ℕ | ∑ j, x j = t} = ∅ := by ext x; simp [Ne.symm ht]
      rw [hemp, hemp']; simp [Measure.real]
  by_cases h0 : β {k | P k} = 0
  · have hlhs :
        (Measure.pi fun _ : Fin m ↦ β) {x : Fin m → ℕ | (∀ j, P (x j)) ∧ ∑ j, x j = t} = 0 := by
      refine measure_mono_null (t := Set.pi Set.univ fun _ : Fin m ↦ {k | P k})
        (fun x hx j _ ↦ hx.1 j) ?_
      rw [Measure.pi_pi, Finset.prod_eq_zero (Finset.mem_univ ⟨0, hm⟩) h0]
    simp [Measure.real, hlhs, h0, ne_of_gt hm]
  have hcond : β.restrict {k | P k} = (β {k | P k}) • β[|{k | P k}] := by
    rw [ProbabilityTheory.cond, ← smul_assoc, smul_eq_mul,
      ENNReal.mul_inv_cancel h0 (measure_ne_top β _), one_smul]
  have _ : IsFiniteMeasure ((β {k | P k}) • β[|{k | P k}]) := by rw [← hcond]; infer_instance
  have hpi_meas :
      (Measure.pi fun _ : Fin m ↦ β) {x : Fin m → ℕ | (∀ j, P (x j)) ∧ ∑ j, x j = t} =
        (β {k | P k}) ^ m *
          (Measure.pi fun _ : Fin m ↦ β[|{k | P k}]) {x : Fin m → ℕ | ∑ j, x j = t} := by
    have hset : {x : Fin m → ℕ | (∀ j, P (x j)) ∧ ∑ j, x j = t} =
        {x : Fin m → ℕ | ∑ j, x j = t} ∩ (Set.pi Set.univ fun _ : Fin m ↦ {k | P k}) := by
      ext x; simp [and_comm]
    rw [hset, ← Measure.restrict_apply ({x : Fin m → ℕ | ∑ j, x j = t}).to_countable.measurableSet,
      pi_restrict_univ_pi β _, hcond]
    have hsmul : (Measure.pi fun _ : Fin m ↦ (β {k | P k}) • β[|{k | P k}]) =
        ((β {k | P k}) ^ m) • (Measure.pi fun _ : Fin m ↦ β[|{k | P k}]) := by
      refine Measure.ext_of_singleton fun x : Fin m → ℕ ↦ ?_
      rw [smul_apply, Measure.pi_singleton, Measure.pi_singleton]
      simp only [smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
    rw [hsmul, smul_apply, smul_eq_mul]
  rw [Measure.real, Measure.real, Measure.real, hpi_meas, ENNReal.toReal_mul, ENNReal.toReal_pow]

/-- First-stage combinatorial decomposition of `(A_N = a, S_N = s, R_N = r)` under `(L, IB)`:
summing over the `r`-element subset of successful slots yields `binom(N, r)` times the product of
the restricted slot-attempt probabilities on `[r]` and `[N - r]`. -/
theorem alohaLocalIBMeasure_count_eq_choose_mul_restrict (b p : ℝ) (κ N a s r : ℕ)
    (hr : r ≤ N) (hs : s ≤ a) :
    (alohaLocalIBMeasure b p N).real {ω | alohaLocalIBAttempts ω = a ∧
      alohaLocalIBDelivered κ ω = s ∧ alohaLocalIBSuccessSlots κ ω = r} =
      (N.choose r : ℝ) *
        (Measure.pi fun _ : Fin r ↦
          binomial (alohaParticipants b N) (alohaLocalSlotProb p N)).real
          {x : Fin r → ℕ | (∀ j, x j ≤ κ) ∧ ∑ j, x j = s} *
        (Measure.pi fun _ : Fin (N - r) ↦
          binomial (alohaParticipants b N) (alohaLocalSlotProb p N)).real
          {x : Fin (N - r) → ℕ | (∀ j, κ < x j) ∧ ∑ j, x j = a - s} := by
  have _ := hr
  let β := binomial (alohaParticipants b N) (alohaLocalSlotProb p N)
  let πN := Measure.pi fun _ : Fin N ↦ β
  let E : Finset (Fin N) → Set (Fin N → ℕ) := fun S ↦
    {x | (∀ j ∈ S, x j ≤ κ) ∧ (∀ j ∈ Sᶜ, κ < x j) ∧ ∑ j ∈ S, x j = s ∧ ∑ j ∈ Sᶜ, x j = a - s}
  have hpre : {ω : AlohaLocalIBConfig b N | alohaLocalIBAttempts ω = a ∧
      alohaLocalIBDelivered κ ω = s ∧ alohaLocalIBSuccessSlots κ ω = r} =
      (fun ω : AlohaLocalIBConfig b N ↦ fun j : Fin N ↦ alohaLocalIBSlotAttempts ω j) ⁻¹'
        (⋃ S ∈ (Finset.univ : Finset (Fin N)).powersetCard r, E S) := by
    ext ω
    rw [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_iUnion, alohaLocalIBAttempts_def,
      alohaLocalIBDelivered_def, alohaLocalIBSuccessSlots_def]
    simp_rw [alohaLocalIBSlotDelivered_def, alohaLocalIBSlotSuccess_def]
    simp only [Set.mem_iUnion, exists_prop, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      E, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨ha, hdel, hsucc⟩
      have hScard : (Finset.univ.filter fun j : Fin N ↦ alohaLocalIBSlotAttempts ω j ≤ κ).card =
          r := by rw [Finset.card_filter]; exact hsucc
      have hSsum : (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ alohaLocalIBSlotAttempts ω j ≤ κ),
          alohaLocalIBSlotAttempts ω j) = s := by rw [Finset.sum_filter]; exact hdel
      have hScsum : (∑ j ∈ (Finset.univ.filter
          (fun j : Fin N ↦ alohaLocalIBSlotAttempts ω j ≤ κ))ᶜ,
          alohaLocalIBSlotAttempts ω j) = a - s := by
        have htot := Finset.sum_add_sum_compl
          (Finset.univ.filter fun j : Fin N ↦ alohaLocalIBSlotAttempts ω j ≤ κ)
          (fun j : Fin N ↦ alohaLocalIBSlotAttempts ω j)
        omega
      refine ⟨Finset.univ.filter fun j : Fin N ↦ alohaLocalIBSlotAttempts ω j ≤ κ,
        hScard, fun j hj ↦ (Finset.mem_filter.mp hj).2, fun j hj ↦ ?_, hSsum, hScsum⟩
      exact Nat.lt_of_not_le fun hle ↦
        Finset.mem_compl.mp hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hle⟩)
    · rintro ⟨S, hScard, hle, hgt, hSsum, hScsum⟩
      have hfilter : (Finset.univ.filter fun j : Fin N ↦ alohaLocalIBSlotAttempts ω j ≤ κ) = S := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ by_contra fun hn ↦ not_le.mpr (hgt j (Finset.mem_compl.mpr hn)) h, hle j⟩
      have htot := Finset.sum_add_sum_compl S (fun j : Fin N ↦ alohaLocalIBSlotAttempts ω j)
      exact ⟨by omega, by rw [← Finset.sum_filter, hfilter]; exact hSsum,
        by rw [← Finset.card_filter, hfilter]; exact hScard⟩
  have hdisj : Set.PairwiseDisjoint
      (↑((Finset.univ : Finset (Fin N)).powersetCard r) : Set (Finset (Fin N))) E := by
    intro S₁ _ S₂ _ hne; rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂; apply hne; ext j; simp only [E, Set.mem_ofPred_eq] at hx₁ hx₂
    exact ⟨fun hj ↦ by_contra fun hn ↦
        not_le.mpr (hx₂.2.1 j (Finset.mem_compl.mpr hn)) (hx₁.1 j hj),
      fun hj ↦ by_contra fun hn ↦
        not_le.mpr (hx₁.2.1 j (Finset.mem_compl.mpr hn)) (hx₂.1 j hj)⟩
  have hterm : ∀ S ∈ (Finset.univ : Finset (Fin N)).powersetCard r,
      πN.real (E S) =
        (Measure.pi fun _ : Fin r ↦ β).real {x : Fin r → ℕ | (∀ j, x j ≤ κ) ∧ ∑ j, x j = s} *
        (Measure.pi fun _ : Fin (N - r) ↦ β).real
          {x : Fin (N - r) → ℕ | (∀ j, κ < x j) ∧ ∑ j, x j = a - s} := by
    intro S hS
    have hScard : S.card = r := (Finset.mem_powersetCard.mp hS).2
    have hSccard : Sᶜ.card = N - r := by simp [Finset.card_compl, hScard]
    have hES : E S = {x : Fin N → ℕ |
        ((∀ j : S, x j.1 ≤ κ) ∧ ∑ j : S, x j.1 = s) ∧
        ((∀ j : (Sᶜ : Finset (Fin N)), κ < x j.1) ∧
          ∑ j : (Sᶜ : Finset (Fin N)), x j.1 = a - s)} := by
      ext x; simp only [E, Set.mem_ofPred_eq, Subtype.forall, Finset.sum_coe_sort]; tauto
    dsimp only [πN]
    rw [Measure.real, hES,
      pi_set_factor_compl β N S (fun u ↦ (∀ j, u j ≤ κ) ∧ ∑ j, u j = s)
        (fun v ↦ (∀ j, κ < v j) ∧ ∑ j, v j = a - s),
      ENNReal.toReal_mul]
    congr 1
    · let e₁ : S ≃ Fin r := S.equivFinOfCardEq hScard
      have heq₁ : {u : S → ℕ | (∀ j, u j ≤ κ) ∧ ∑ j, u j = s} =
          {u : S → ℕ | (∀ j, (u ∘ e₁.symm) j ≤ κ) ∧ ∑ j, (u ∘ e₁.symm) j = s} := by
        ext u; simp only [Set.mem_ofPred_eq, Function.comp_apply]
        exact and_congr ⟨fun h j ↦ h (e₁.symm j), fun h j ↦ by simpa using h (e₁ j)⟩
          (by rw [← e₁.symm.sum_comp u])
      rw [heq₁, pi_reindex_eq e₁ β (fun v : Fin r → ℕ ↦ (∀ j, v j ≤ κ) ∧ ∑ j, v j = s)]; rfl
    · let e₂ : (Sᶜ : Finset (Fin N)) ≃ Fin (N - r) := Sᶜ.equivFinOfCardEq hSccard
      have heq₂ : {v : (Sᶜ : Finset (Fin N)) → ℕ | (∀ j, κ < v j) ∧ ∑ j, v j = a - s} =
          {v : (Sᶜ : Finset (Fin N)) → ℕ |
            (∀ j, κ < (v ∘ e₂.symm) j) ∧ ∑ j, (v ∘ e₂.symm) j = a - s} := by
        ext v; simp only [Set.mem_ofPred_eq, Function.comp_apply]
        exact and_congr ⟨fun h j ↦ h (e₂.symm j), fun h j ↦ by simpa using h (e₂ j)⟩
          (by rw [← e₂.symm.sum_comp v])
      rw [heq₂,
        pi_reindex_eq e₂ β (fun v : Fin (N - r) → ℕ ↦ (∀ j, κ < v j) ∧ ∑ j, v j = a - s)]; rfl
  rw [hpre, Measure.real,
    ← Measure.map_apply (measurable_of_countable _)
      (⋃ S ∈ (Finset.univ : Finset (Fin N)).powersetCard r, E S).to_countable.measurableSet,
    map_slotAttempts_alohaLocalIBMeasure]
  change (πN (⋃ S ∈ (Finset.univ : Finset (Fin N)).powersetCard r, E S)).toReal = _
  rw [measure_biUnion_finset hdisj (fun _ _ ↦ (E _).to_countable.measurableSet),
    ENNReal.toReal_sum (fun S _ ↦ measure_ne_top πN (E S))]
  change (∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard r, πN.real (E S)) = _
  rw [Finset.sum_congr rfl fun S hS ↦ hterm S hS, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-- Conditional product decomposition of `(A_N = a, S_N = s, R_N = r)` under `(L, IB)` into
truncation probabilities and conditional-sum laws on `[r]` and `[N - r]`. -/
theorem alohaLocalIBMeasure_count_eq_choose_mul (b p : ℝ) (κ N a s r : ℕ)
    (hr : r ≤ N) (hs : s ≤ a) :
    (alohaLocalIBMeasure b p N).real {ω | alohaLocalIBAttempts ω = a ∧
      alohaLocalIBDelivered κ ω = s ∧ alohaLocalIBSuccessSlots κ ω = r} =
      (N.choose r : ℝ) *
        (binomial (alohaParticipants b N) (alohaLocalSlotProb p N)).real {k | k ≤ κ} ^ r *
        (binomial (alohaParticipants b N) (alohaLocalSlotProb p N)).real {k | κ < k} ^ (N - r) *
        (Measure.pi fun _ : Fin r ↦
          (binomial (alohaParticipants b N) (alohaLocalSlotProb p N))[|{k | k ≤ κ}]).real
          {x : Fin r → ℕ | ∑ j, x j = s} *
        (Measure.pi fun _ : Fin (N - r) ↦
          (binomial (alohaParticipants b N) (alohaLocalSlotProb p N))[|{k | κ < k}]).real
          {x : Fin (N - r) → ℕ | ∑ j, x j = a - s} := by
  rw [alohaLocalIBMeasure_count_eq_choose_mul_restrict b p κ N a s r hr hs,
    pi_restrict_pred_eq _ (· ≤ κ), pi_restrict_pred_eq _ (κ < ·)]; ring

end FiniteDecomposition

/-! ### 2. Truncated Poisson cumulant, Legendre transforms, and Cramér shift -/

section TruncatedPoissonLegendre

/-- Poisson distribution `Poi(b p)` conditioned on `{k : ℕ | k ≤ κ}`. -/
def alohaCondPoissonLower (b p : ℝ) (κ : ℕ) : Measure ℕ :=
  (poissonMeasure (Real.toNNReal (b * p)))[|Set.Iic κ]

theorem alohaCondPoissonLower_def {b p : ℝ} {κ : ℕ} :
    alohaCondPoissonLower b p κ = (poissonMeasure (Real.toNNReal (b * p)))[|Set.Iic κ] := (rfl)

/-- Poisson distribution `Poi(b p)` conditioned on `{k : ℕ | κ < k}`. -/
def alohaCondPoissonUpper (b p : ℝ) (κ : ℕ) : Measure ℕ :=
  (poissonMeasure (Real.toNNReal (b * p)))[|Set.Ioi κ]

theorem alohaCondPoissonUpper_def {b p : ℝ} {κ : ℕ} :
    alohaCondPoissonUpper b p κ = (poissonMeasure (Real.toNNReal (b * p)))[|Set.Ioi κ] := (rfl)

/-- Cramér Legendre rate function `J_{\le \kappa}(x)` of `Poi(b p)` conditioned on `k ≤ κ`. -/
def alohaCramerRateIBLower (b p : ℝ) (κ : ℕ) (x : ℝ) : ℝ≥0∞ :=
  sSup ((fun y : ℝ ↦ ENNReal.ofReal
    (x * y - Real.log (∫ k : ℕ, Real.exp (y * (k : ℝ)) ∂alohaCondPoissonLower b p κ))) ''
    Set.univ)

theorem alohaCramerRateIBLower_def {b p : ℝ} {κ : ℕ} {x : ℝ} :
    alohaCramerRateIBLower b p κ x =
      sSup ((fun y : ℝ ↦ ENNReal.ofReal
        (x * y - Real.log (∫ k : ℕ, Real.exp (y * (k : ℝ)) ∂alohaCondPoissonLower b p κ))) ''
        Set.univ) := (rfl)

/-- Cramér Legendre rate function `J_{> \kappa}(x)` of `Poi(b p)` conditioned on `κ < k`. -/
def alohaCramerRateIBUpper (b p : ℝ) (κ : ℕ) (x : ℝ) : ℝ≥0∞ :=
  sSup ((fun y : ℝ ↦ ENNReal.ofReal
    (x * y - Real.log (∫ k : ℕ, Real.exp (y * (k : ℝ)) ∂alohaCondPoissonUpper b p κ))) ''
    Set.univ)

theorem alohaCramerRateIBUpper_def {b p : ℝ} {κ : ℕ} {x : ℝ} :
    alohaCramerRateIBUpper b p κ x =
      sSup ((fun y : ℝ ↦ ENNReal.ofReal
        (x * y - Real.log (∫ k : ℕ, Real.exp (y * (k : ℝ)) ∂alohaCondPoissonUpper b p κ))) ''
        Set.univ) := (rfl)

/-- Parameter-free truncated Legendre rate function `I_{\le \kappa}(x)` on `[0, κ]`. -/
def alohaRateIBLower (κ : ℕ) (x : ℝ) : EReal :=
  sSup ((fun z : ℝ ↦ ((x * z - Real.log
    (∑ i ∈ Finset.Iic κ, Real.exp (z * (i : ℝ)) / (i.factorial : ℝ)) : ℝ) : EReal)) '' Set.univ)

theorem alohaRateIBLower_def {κ : ℕ} {x : ℝ} :
    alohaRateIBLower κ x =
      sSup ((fun z : ℝ ↦ ((x * z - Real.log
        (∑ i ∈ Finset.Iic κ, Real.exp (z * (i : ℝ)) / (i.factorial : ℝ)) : ℝ) : EReal)) ''
        Set.univ) := (rfl)

/-- Parameter-free upper-tail Legendre rate function `I_{> \kappa}(x)` on `[κ + 1, ∞)`. -/
def alohaRateIBUpper (κ : ℕ) (x : ℝ) : EReal :=
  sSup ((fun z : ℝ ↦ ((x * z - Real.log
    (∑' i : {i : ℕ // κ < i},
      Real.exp (z * (i.1 : ℝ)) / (i.1.factorial : ℝ)) : ℝ) : EReal)) '' Set.univ)

theorem alohaRateIBUpper_def {κ : ℕ} {x : ℝ} :
    alohaRateIBUpper κ x =
      sSup ((fun z : ℝ ↦ ((x * z - Real.log
        (∑' i : {i : ℕ // κ < i},
          Real.exp (z * (i.1 : ℝ)) / (i.1.factorial : ℝ)) : ℝ) : EReal)) '' Set.univ) := (rfl)

/-- Feasibility predicate for triples `(a, s, r)` in Scenario `(IB)`. -/
def IsFeasibleAlohaIB (κ : ℕ) (x : ℝ × ℝ × ℝ) : Prop :=
  0 ≤ x.2.2 ∧ x.2.2 ≤ 1 ∧ 0 ≤ x.2.1 ∧ x.2.1 ≤ (κ : ℝ) * x.2.2 ∧
    ((κ : ℝ) + 1) * (1 - x.2.2) ≤ x.1 - x.2.1 ∧ (x.2.2 = 1 → x.1 = x.2.1)

theorem isFeasibleAlohaIB_def {κ : ℕ} {x : ℝ × ℝ × ℝ} :
    IsFeasibleAlohaIB κ x =
      (0 ≤ x.2.2 ∧ x.2.2 ≤ 1 ∧ 0 ≤ x.2.1 ∧ x.2.1 ≤ (κ : ℝ) * x.2.2 ∧
        ((κ : ℝ) + 1) * (1 - x.2.2) ≤ x.1 - x.2.1 ∧ (x.2.2 = 1 → x.1 = x.2.1)) := (rfl)

@[simp, grind =] theorem isFeasibleAlohaIB_iff {κ : ℕ} {x : ℝ × ℝ × ℝ} :
    IsFeasibleAlohaIB κ x ↔
      0 ≤ x.2.2 ∧ x.2.2 ≤ 1 ∧ 0 ≤ x.2.1 ∧ x.2.1 ≤ (κ : ℝ) * x.2.2 ∧
        ((κ : ℝ) + 1) * (1 - x.2.2) ≤ x.1 - x.2.1 ∧ (x.2.2 = 1 → x.1 = x.2.1) := Iff.rfl

/-- Decidability of `IsFeasibleAlohaIB`. -/
instance instDecidableIsFeasibleAlohaIB (κ : ℕ) (x : ℝ × ℝ × ℝ) :
    Decidable (IsFeasibleAlohaIB κ x) := by
  rw [isFeasibleAlohaIB_def]; infer_instance

/-- Alternative Cramér–Legendre rate function `\widetilde{I}_{L,IB}(a, s, r)` for `(L, IB)`. -/
def alohaRateLIBAlt (b p : ℝ) (κ : ℕ) (x : ℝ × ℝ × ℝ) : ℝ≥0∞ :=
  if ¬ IsFeasibleAlohaIB κ x then ∞
  else if x.2.2 = 0 then
    ENNReal.ofReal ((alohaRateIBUpper κ x.1).toReal + (b * p - x.1 * Real.log (b * p)))
  else if x.2.2 = 1 then
    ENNReal.ofReal ((alohaRateIBLower κ x.2.1).toReal + (b * p - x.1 * Real.log (b * p)))
  else
    ENNReal.ofReal (x.2.2 * (alohaRateIBLower κ (x.2.1 / x.2.2)).toReal +
      (1 - x.2.2) * (alohaRateIBUpper κ ((x.1 - x.2.1) / (1 - x.2.2))).toReal +
      (b * p - x.1 * Real.log (b * p) + x.2.2 * Real.log x.2.2 +
        (1 - x.2.2) * Real.log (1 - x.2.2)))

theorem alohaRateLIBAlt_def {b p : ℝ} {κ : ℕ} {x : ℝ × ℝ × ℝ} :
    alohaRateLIBAlt b p κ x =
      if ¬ IsFeasibleAlohaIB κ x then ∞
      else if x.2.2 = 0 then
        ENNReal.ofReal ((alohaRateIBUpper κ x.1).toReal + (b * p - x.1 * Real.log (b * p)))
      else if x.2.2 = 1 then
        ENNReal.ofReal ((alohaRateIBLower κ x.2.1).toReal + (b * p - x.1 * Real.log (b * p)))
      else
        ENNReal.ofReal (x.2.2 * (alohaRateIBLower κ (x.2.1 / x.2.2)).toReal +
          (1 - x.2.2) * (alohaRateIBUpper κ ((x.1 - x.2.1) / (1 - x.2.2))).toReal +
          (b * p - x.1 * Real.log (b * p) + x.2.2 * Real.log x.2.2 +
            (1 - x.2.2) * Real.log (1 - x.2.2))) := (rfl)

/-- Closed-form evaluation of `alohaRateLIBAlt` on the interior `(0 < r < 1)` feasible region. -/
theorem alohaRateLIBAlt_of_mem_interior {b p : ℝ} {κ : ℕ} {x : ℝ × ℝ × ℝ}
    (hr₀ : 0 < x.2.2) (hr₁ : x.2.2 < 1) (hs₀ : 0 ≤ x.2.1)
    (hsκ : x.2.1 ≤ (κ : ℝ) * x.2.2) (ha : ((κ : ℝ) + 1) * (1 - x.2.2) ≤ x.1 - x.2.1) :
    alohaRateLIBAlt b p κ x =
      ENNReal.ofReal (x.2.2 * (alohaRateIBLower κ (x.2.1 / x.2.2)).toReal +
        (1 - x.2.2) * (alohaRateIBUpper κ ((x.1 - x.2.1) / (1 - x.2.2))).toReal +
        (b * p - x.1 * Real.log (b * p) + x.2.2 * Real.log x.2.2 +
          (1 - x.2.2) * Real.log (1 - x.2.2))) := by
  have hfeas : IsFeasibleAlohaIB κ x :=
    ⟨hr₀.le, hr₁.le, hs₀, hsκ, ha, fun h1 ↦ absurd h1 hr₁.ne⟩
  rw [alohaRateLIBAlt_def, ite_eq_right_iff.mpr (fun h ↦ absurd hfeas h),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hr₀.ne'),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hr₁.ne)]

theorem alohaRateLIBAlt_of_not_feasible {b p : ℝ} {κ : ℕ} {x : ℝ × ℝ × ℝ}
    (hx : ¬ IsFeasibleAlohaIB κ x) : alohaRateLIBAlt b p κ x = ∞ := by
  rw [alohaRateLIBAlt_def, ite_eq_left_iff.mpr (fun h ↦ absurd hx h)]

@[simp, grind =] theorem alohaRateLIBAlt_of_r_eq_zero {b p a : ℝ} {κ : ℕ}
    (ha : (κ : ℝ) + 1 ≤ a) :
    alohaRateLIBAlt b p κ (a, 0, 0) =
      ENNReal.ofReal ((alohaRateIBUpper κ a).toReal + (b * p - a * Real.log (b * p))) := by
  have hfeas : IsFeasibleAlohaIB κ (a, 0, 0) :=
    ⟨le_rfl, zero_le_one, le_rfl, by simp, by simpa using ha, fun h ↦ absurd h zero_ne_one⟩
  rw [alohaRateLIBAlt_def, ite_eq_right_iff.mpr (fun h ↦ absurd hfeas h),
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

@[simp, grind =] theorem alohaRateLIBAlt_of_r_eq_one {b p s : ℝ} {κ : ℕ}
    (hs₀ : 0 ≤ s) (hsκ : s ≤ (κ : ℝ)) :
    alohaRateLIBAlt b p κ (s, s, 1) =
      ENNReal.ofReal ((alohaRateIBLower κ s).toReal + (b * p - s * Real.log (b * p))) := by
  have hfeas : IsFeasibleAlohaIB κ (s, s, 1) :=
    ⟨zero_le_one, le_rfl, hs₀, by simpa using hsκ, by simp, fun _ ↦ rfl⟩
  rw [alohaRateLIBAlt_def, ite_eq_right_iff.mpr (fun h ↦ absurd hfeas h),
    ite_eq_right_iff.mpr (fun h ↦ absurd h one_ne_zero),
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

private lemma summable_exp_mul_div_factorial (z : ℝ) :
    Summable fun k : ℕ ↦ Real.exp (z * (k : ℝ)) / (k.factorial : ℝ) := by
  have h : (fun k : ℕ ↦ Real.exp (z * (k : ℝ)) / (k.factorial : ℝ)) =
      fun k : ℕ ↦ (Real.exp z) ^ k / (k.factorial : ℝ) := by
    ext k; rw [← Real.exp_nat_mul, mul_comm]
  rw [h]; exact Real.summable_pow_div_factorial (Real.exp z)

private lemma summable_exp_mul_div_factorial_Ioi (κ : ℕ) (z : ℝ) :
    Summable fun i : {i : ℕ // κ < i} ↦ Real.exp (z * (i.1 : ℝ)) / (i.1.factorial : ℝ) :=
  (summable_exp_mul_div_factorial z).subtype _

private lemma sum_exp_mul_div_factorial_Iic_pos (κ : ℕ) (z : ℝ) :
    0 < ∑ i ∈ Finset.Iic κ, Real.exp (z * (i : ℝ)) / (i.factorial : ℝ) :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < Real.exp (z * (0 : ℕ)) / ((0 : ℕ).factorial : ℝ))
    (Finset.single_le_sum (f := fun i : ℕ ↦ Real.exp (z * (i : ℝ)) / (i.factorial : ℝ))
      (fun _ _ ↦ div_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _))
      (Finset.mem_Iic.mpr (Nat.zero_le κ)))

private lemma tsum_exp_mul_div_factorial_Ioi_pos (κ : ℕ) (z : ℝ) :
    0 < ∑' i : {i : ℕ // κ < i}, Real.exp (z * (i.1 : ℝ)) / (i.1.factorial : ℝ) :=
  lt_of_lt_of_le (div_pos (Real.exp_pos _) (Nat.cast_pos.mpr (Nat.factorial_pos _)))
    ((summable_exp_mul_div_factorial_Ioi κ z).le_tsum ⟨κ + 1, Nat.lt_succ_self κ⟩
      fun _ _ ↦ div_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _))

private lemma cond_real_singleton_of_mem {μ : Measure ℕ} {S : Set ℕ} {k : ℕ}
    (hk : k ∈ S) : (μ[|S]).real {k} = μ.real {k} / μ.real S := by
  rw [Measure.real, Measure.real, Measure.real, ProbabilityTheory.cond, smul_apply,
    Measure.restrict_apply (measurableSet_singleton k),
    Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr hk), smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_inv, inv_mul_eq_div]

private lemma cond_real_singleton_of_notMem {μ : Measure ℕ} {S : Set ℕ} {k : ℕ} (hk : k ∉ S) :
    (μ[|S]).real {k} = 0 := by
  rw [Measure.real, ProbabilityTheory.cond, smul_apply,
    Measure.restrict_apply (measurableSet_singleton k),
    Set.singleton_inter_eq_empty.mpr hk]; simp

private lemma nat_sum_measureReal_singleton (μ : Measure ℕ) [IsFiniteMeasure μ] (s : Finset ℕ) :
    (∑ i ∈ s, μ.real {i}) = μ.real (↑s) := by
  simp only [Measure.real]
  rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top μ _), ← sum_measure_singleton]

private lemma poissonMeasure_real_Iic_pos {α : ℝ} (hα : 0 ≤ α) (κ : ℕ) :
    0 < (poissonMeasure (Real.toNNReal α)).real (Set.Iic κ) := by
  rw [← Finset.coe_Iic, ← nat_sum_measureReal_singleton]
  have h0 : 0 < (poissonMeasure (Real.toNNReal α)).real {0} := by
    rw [poissonMeasure_real_singleton, Real.coe_toNNReal _ hα]; positivity
  exact h0.trans_le (Finset.single_le_sum
    (f := fun i : ℕ ↦ (poissonMeasure (Real.toNNReal α)).real {i})
    (fun _ _ ↦ measureReal_nonneg) (Finset.mem_Iic.mpr (Nat.zero_le κ)))

private lemma poissonMeasure_real_Ioi_pos {α : ℝ} (hα : 0 < α) (κ : ℕ) :
    0 < (poissonMeasure (Real.toNNReal α)).real (Set.Ioi κ) := by
  have hpos : 0 < (poissonMeasure (Real.toNNReal α)).real {κ + 1} := by
    rw [poissonMeasure_real_singleton, Real.coe_toNNReal _ hα.le]; positivity
  exact hpos.trans_le (measureReal_mono (Set.singleton_subset_iff.mpr (Nat.lt_succ_self κ)))

/-- For `0 < b` and `0 < p`, `alohaCondPoissonLower b p κ` is a probability measure. -/
theorem isProbabilityMeasure_alohaCondPoissonLower {b p : ℝ} (hb : 0 < b) (hp : 0 < p) (κ : ℕ) :
    IsProbabilityMeasure (alohaCondPoissonLower b p κ) :=
  ProbabilityTheory.cond_isProbabilityMeasure fun h0 ↦ by
    have hZ0 : (poissonMeasure (Real.toNNReal (b * p))).real (Set.Iic κ) = 0 := by
      simp [Measure.real, h0]
    linarith [poissonMeasure_real_Iic_pos (mul_pos hb hp).le κ]

/-- For `0 < b` and `0 < p`, `alohaCondPoissonUpper b p κ` is a probability measure. -/
theorem isProbabilityMeasure_alohaCondPoissonUpper {b p : ℝ} (hb : 0 < b) (hp : 0 < p) (κ : ℕ) :
    IsProbabilityMeasure (alohaCondPoissonUpper b p κ) :=
  ProbabilityTheory.cond_isProbabilityMeasure fun h0 ↦ by
    have hZ0 : (poissonMeasure (Real.toNNReal (b * p))).real (Set.Ioi κ) = 0 := by
      simp [Measure.real, h0]
    linarith [poissonMeasure_real_Ioi_pos (mul_pos hb hp) κ]

private lemma integral_exp_mul_of_nonneg (μ : Measure ℕ) [IsFiniteMeasure μ] {y : ℝ}
    (hsum : Summable fun k : ℕ ↦ Real.exp (y * (k : ℝ)) * μ.real {k}) :
    ∫ k : ℕ, Real.exp (y * (k : ℝ)) ∂μ = ∑' k : ℕ, Real.exp (y * (k : ℝ)) * μ.real {k} := by
  have hnonneg : ∀ k : ℕ, 0 ≤ Real.exp (y * (k : ℝ)) := fun k ↦ (Real.exp_pos _).le
  have hlint : ∫⁻ k : ℕ, ENNReal.ofReal (Real.exp (y * (k : ℝ))) ∂μ =
      ENNReal.ofReal (∑' k : ℕ, Real.exp (y * (k : ℝ)) * μ.real {k}) := by
    rw [lintegral_countable']
    have heq : (fun k : ℕ ↦ ENNReal.ofReal (Real.exp (y * (k : ℝ))) * μ {k}) =
        fun k : ℕ ↦ ENNReal.ofReal (Real.exp (y * (k : ℝ)) * μ.real {k}) := by
      ext k; rw [ENNReal.ofReal_mul (hnonneg k), Measure.real,
        ENNReal.ofReal_toReal (measure_ne_top μ {k})]
    rw [heq, ENNReal.ofReal_tsum_of_nonneg
      (fun k ↦ mul_nonneg (hnonneg k) measureReal_nonneg) hsum]
  have hint : Integrable (fun k : ℕ ↦ Real.exp (y * (k : ℝ))) μ := by
    refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
    simp only [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _), hlint]
    exact ENNReal.ofReal_lt_top
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnonneg) hint.aestronglyMeasurable, hlint,
    ENNReal.toReal_ofReal (tsum_nonneg fun k ↦ mul_nonneg (hnonneg k) measureReal_nonneg)]

/-- Singleton probabilities under `alohaCondPoissonLower b p κ`. -/
theorem alohaCondPoissonLower_real_singleton (b p : ℝ) (κ k : ℕ) :
    (alohaCondPoissonLower b p κ).real {k} =
      if k ≤ κ then
        (poissonMeasure (Real.toNNReal (b * p))).real {k} /
          (poissonMeasure (Real.toNNReal (b * p))).real (Set.Iic κ)
      else 0 := by
  rw [alohaCondPoissonLower_def]
  by_cases hk : k ≤ κ
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h), cond_real_singleton_of_mem hk]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk), cond_real_singleton_of_notMem hk]

/-- Singleton probabilities under `alohaCondPoissonUpper b p κ`. -/
theorem alohaCondPoissonUpper_real_singleton (b p : ℝ) (κ k : ℕ) :
    (alohaCondPoissonUpper b p κ).real {k} =
      if κ < k then
        (poissonMeasure (Real.toNNReal (b * p))).real {k} /
          (poissonMeasure (Real.toNNReal (b * p))).real (Set.Ioi κ)
      else 0 := by
  rw [alohaCondPoissonUpper_def]
  by_cases hk : κ < k
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h), cond_real_singleton_of_mem hk]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk), cond_real_singleton_of_notMem hk]

/-- Moment generating function of `alohaCondPoissonLower b p κ` at shifted parameter
`z - log (b * p)`. -/
theorem integral_exp_alohaCondPoissonLower {b p : ℝ} (hb : 0 < b) (hp : 0 < p)
    (κ : ℕ) (z : ℝ) :
    ∫ k : ℕ, Real.exp ((z - Real.log (b * p)) * (k : ℝ)) ∂alohaCondPoissonLower b p κ =
      Real.exp (-(b * p)) / (poissonMeasure (Real.toNNReal (b * p))).real (Set.Iic κ) *
        ∑ i ∈ Finset.Iic κ, Real.exp (z * (i : ℝ)) / (i.factorial : ℝ) := by
  have hα : 0 < b * p := mul_pos hb hp
  have _ : IsProbabilityMeasure (alohaCondPoissonLower b p κ) :=
    isProbabilityMeasure_alohaCondPoissonLower hb hp κ
  have hterm : ∀ k : ℕ,
      Real.exp ((z - Real.log (b * p)) * (k : ℝ)) * (alohaCondPoissonLower b p κ).real {k} =
        if k ∈ Finset.Iic κ then
          Real.exp (-(b * p)) / (poissonMeasure (Real.toNNReal (b * p))).real (Set.Iic κ) *
            (Real.exp (z * (k : ℝ)) / (k.factorial : ℝ))
        else 0 := fun k ↦ by
    rw [alohaCondPoissonLower_real_singleton]
    by_cases hk : k ≤ κ
    · have hk' : k ∈ Finset.Iic κ := Finset.mem_Iic.mpr hk
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h), ite_eq_left_iff.mpr (fun h ↦ absurd hk' h),
        poissonMeasure_real_singleton, Real.coe_toNNReal _ hα.le, sub_mul, Real.exp_sub,
        mul_comm (Real.log (b * p)), Real.exp_nat_mul, Real.exp_log hα]
      have hpow : (b * p) ^ k ≠ 0 := pow_ne_zero k hα.ne'; field_simp
    · have hk' : k ∉ Finset.Iic κ := fun h ↦ hk (Finset.mem_Iic.mp h)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hk'), mul_zero]
  have hsum : Summable fun k : ℕ ↦
      Real.exp ((z - Real.log (b * p)) * (k : ℝ)) * (alohaCondPoissonLower b p κ).real {k} := by
    simp_rw [hterm]
    exact summable_of_ne_finset_zero (s := Finset.Iic κ) fun k hk ↦
      ite_eq_right_iff.mpr (fun h ↦ absurd h hk)
  rw [integral_exp_mul_of_nonneg _ hsum]; simp_rw [hterm]
  rw [tsum_eq_sum (s := Finset.Iic κ) fun k hk ↦ ite_eq_right_iff.mpr (fun h ↦ absurd h hk),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun k hk ↦ ite_eq_left_iff.mpr (fun h ↦ absurd hk h)

/-- Moment generating function of `alohaCondPoissonUpper b p κ` at shifted parameter
`z - log (b * p)`. -/
theorem integral_exp_alohaCondPoissonUpper {b p : ℝ} (hb : 0 < b) (hp : 0 < p)
    (κ : ℕ) (z : ℝ) :
    ∫ k : ℕ, Real.exp ((z - Real.log (b * p)) * (k : ℝ)) ∂alohaCondPoissonUpper b p κ =
      Real.exp (-(b * p)) / (poissonMeasure (Real.toNNReal (b * p))).real (Set.Ioi κ) *
        ∑' i : {i : ℕ // κ < i}, Real.exp (z * (i.1 : ℝ)) / (i.1.factorial : ℝ) := by
  have hα : 0 < b * p := mul_pos hb hp
  have _ : IsProbabilityMeasure (alohaCondPoissonUpper b p κ) :=
    isProbabilityMeasure_alohaCondPoissonUpper hb hp κ
  let Z := (poissonMeasure (Real.toNNReal (b * p))).real (Set.Ioi κ)
  have hterm : ∀ k : ℕ,
      Real.exp ((z - Real.log (b * p)) * (k : ℝ)) * (alohaCondPoissonUpper b p κ).real {k} =
        {k : ℕ | κ < k}.indicator
          (fun k : ℕ ↦ Real.exp (-(b * p)) / Z * (Real.exp (z * (k : ℝ)) / (k.factorial : ℝ)))
          k := by
    intro k; rw [alohaCondPoissonUpper_real_singleton]
    by_cases hk : κ < k
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h), Set.indicator_of_mem hk,
        poissonMeasure_real_singleton, Real.coe_toNNReal _ hα.le, sub_mul, Real.exp_sub,
        mul_comm (Real.log (b * p)), Real.exp_nat_mul, Real.exp_log hα]
      have hpow : (b * p) ^ k ≠ 0 := pow_ne_zero k hα.ne'; dsimp only [Z]; field_simp
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk), Set.indicator_of_notMem hk, mul_zero]
  have hsum : Summable fun k : ℕ ↦
      Real.exp ((z - Real.log (b * p)) * (k : ℝ)) * (alohaCondPoissonUpper b p κ).real {k} := by
    simp_rw [hterm]
    exact summable_subtype_iff_indicator.mp ((summable_exp_mul_div_factorial_Ioi κ z).mul_left _)
  rw [integral_exp_mul_of_nonneg _ hsum]; simp_rw [hterm]
  rw [← tsum_subtype_eq_of_support_subset (s := {k : ℕ | κ < k})
    (fun k hk ↦ by_contra fun hnk ↦ by simp [hnk] at hk)]
  have hind : ∀ i : {k : ℕ // κ < k}, {k : ℕ | κ < k}.indicator (fun k : ℕ ↦
      Real.exp (-(b * p)) / Z * (Real.exp (z * (k : ℝ)) / (k.factorial : ℝ))) i.1 =
      Real.exp (-(b * p)) / Z * (Real.exp (z * (i.1 : ℝ)) / (i.1.factorial : ℝ)) :=
    fun i ↦ Set.indicator_of_mem i.2 _
  calc ∑' i : {k : ℕ // κ < k}, {k : ℕ | κ < k}.indicator (fun k : ℕ ↦
        Real.exp (-(b * p)) / Z * (Real.exp (z * (k : ℝ)) / (k.factorial : ℝ))) i.1
      = ∑' i : {k : ℕ // κ < k},
          Real.exp (-(b * p)) / Z * (Real.exp (z * (i.1 : ℝ)) / (i.1.factorial : ℝ)) :=
        tsum_congr hind
    _ = Real.exp (-(b * p)) / Z *
          ∑' i : {i : ℕ // κ < i}, Real.exp (z * (i.1 : ℝ)) / (i.1.factorial : ℝ) :=
        tsum_mul_left

private lemma cramer_lower_pointwise_shift {b p : ℝ} (hb : 0 < b) (hp : 0 < p) (κ : ℕ) (x z : ℝ) :
    x * (z - Real.log (b * p)) -
      Real.log (∫ k : ℕ, Real.exp ((z - Real.log (b * p)) * (k : ℝ))
        ∂alohaCondPoissonLower b p κ) =
      b * p - x * Real.log (b * p) +
        Real.log ((poissonMeasure (Real.toNNReal (b * p))).real (Set.Iic κ)) +
        (x * z - Real.log (∑ i ∈ Finset.Iic κ, Real.exp (z * (i : ℝ)) / (i.factorial : ℝ))) := by
  have hα : 0 < b * p := mul_pos hb hp
  have hZ := poissonMeasure_real_Iic_pos hα.le κ
  have hS := sum_exp_mul_div_factorial_Iic_pos κ z
  rw [integral_exp_alohaCondPoissonLower hb hp κ z,
    Real.log_mul (div_ne_zero (Real.exp_pos _).ne' hZ.ne') hS.ne',
    Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]; ring

private lemma cramer_upper_pointwise_shift {b p : ℝ} (hb : 0 < b) (hp : 0 < p) (κ : ℕ) (x z : ℝ) :
    x * (z - Real.log (b * p)) -
      Real.log (∫ k : ℕ, Real.exp ((z - Real.log (b * p)) * (k : ℝ))
        ∂alohaCondPoissonUpper b p κ) =
      b * p - x * Real.log (b * p) +
        Real.log ((poissonMeasure (Real.toNNReal (b * p))).real (Set.Ioi κ)) +
        (x * z -
          Real.log (∑' i : {i : ℕ // κ < i}, Real.exp (z * (i.1 : ℝ)) / (i.1.factorial : ℝ))) := by
  have hα : 0 < b * p := mul_pos hb hp
  have hZ := poissonMeasure_real_Ioi_pos hα κ
  have hS := tsum_exp_mul_div_factorial_Ioi_pos κ z
  rw [integral_exp_alohaCondPoissonUpper hb hp κ z,
    Real.log_mul (div_ne_zero (Real.exp_pos _).ne' hZ.ne') hS.ne',
    Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]; ring

private lemma sSup_cramer_shift_eq (shift c : ℝ) (g f : ℝ → ℝ)
    (hshift : ∀ y : ℝ, g y = c + f (y + shift))
    (hf0 : 0 ≤ c + f shift) (hbdd : BddAbove (f '' Set.univ)) :
    sSup ((fun y ↦ ENNReal.ofReal (g y)) '' Set.univ) =
      ENNReal.ofReal (c + sSup (f '' Set.univ)) := by
  obtain ⟨M, hM⟩ := hbdd
  have hcf_bdd : BddAbove ((fun z ↦ c + f z) '' Set.univ) :=
    ⟨c + M, by rintro _ ⟨z, _, rfl⟩; linarith [hM ⟨z, trivial, rfl⟩]⟩
  have himg : ((fun y ↦ ENNReal.ofReal (g y)) '' Set.univ) =
      ((fun z ↦ ENNReal.ofReal (c + f z)) '' Set.univ) := by
    ext w; simp only [Set.mem_image, Set.mem_univ, true_and]
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨y + shift, by rw [← hy, hshift y]⟩,
      fun ⟨z, hz⟩ ↦ ⟨z - shift, by rw [← hz, hshift (z - shift), sub_add_cancel]⟩⟩
  have hsup_eq : sSup ((fun z ↦ c + f z) '' Set.univ) = c + sSup (f '' Set.univ) := by
    refine le_antisymm (csSup_le ⟨c + f shift, shift, trivial, rfl⟩ ?_) ?_
    · rintro _ ⟨z, _, rfl⟩; linarith [le_csSup ⟨M, hM⟩ ⟨z, trivial, rfl⟩]
    · rw [add_comm, ← le_sub_iff_add_le]
      refine csSup_le ⟨f shift, shift, trivial, rfl⟩ ?_; rintro _ ⟨z, _, rfl⟩
      rw [le_sub_iff_add_le, add_comm]; exact le_csSup hcf_bdd ⟨z, trivial, rfl⟩
  have hnonneg : 0 ≤ c + sSup (f '' Set.univ) := by
    linarith [le_csSup ⟨M, hM⟩ ⟨shift, trivial, rfl⟩]
  have hne_top : sSup ((fun z ↦ ENNReal.ofReal (c + f z)) '' Set.univ) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := c + M)) (sSup_le ?_)
    rintro _ ⟨z, _, rfl⟩; exact ENNReal.ofReal_le_ofReal (by linarith [hM ⟨z, trivial, rfl⟩])
  rw [himg]
  refine le_antisymm (sSup_le ?_) ?_
  · rintro _ ⟨z, _, rfl⟩
    exact ENNReal.ofReal_le_ofReal (by linarith [le_csSup ⟨M, hM⟩ ⟨z, trivial, rfl⟩])
  · rw [← ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hne_top, ENNReal.toReal_ofReal hnonneg,
      ← hsup_eq]
    refine csSup_le ⟨c + f shift, shift, trivial, rfl⟩ ?_; rintro _ ⟨z, _, rfl⟩
    by_cases hfz : 0 ≤ c + f z
    · dsimp only; rw [← ENNReal.toReal_ofReal hfz]
      exact ENNReal.toReal_mono hne_top (le_sSup ⟨z, trivial, rfl⟩)
    · push Not at hfz; exact hfz.le.trans ENNReal.toReal_nonneg

private lemma ereal_sSup_toReal_eq {f : ℝ → ℝ} (hbdd : BddAbove (f '' Set.univ)) :
    (sSup ((fun z : ℝ ↦ (f z : EReal)) '' Set.univ)).toReal = sSup (f '' Set.univ) := by
  obtain ⟨M, hM⟩ := hbdd
  set S := sSup ((fun z : ℝ ↦ (f z : EReal)) '' Set.univ)
  have hS : (S.toReal : EReal) = S := EReal.coe_toReal
    (ne_top_of_le_ne_top (EReal.coe_ne_top M)
      (sSup_le fun _ ⟨z, _, hz⟩ ↦ hz ▸ EReal.coe_le_coe_iff.mpr (hM ⟨z, trivial, rfl⟩)))
    (ne_bot_of_le_ne_bot (EReal.coe_ne_bot (f 0)) (le_sSup ⟨0, trivial, rfl⟩))
  refine le_antisymm ?_ ?_
  · rw [← EReal.coe_le_coe_iff, hS]
    exact sSup_le fun _ ⟨z, _, hz⟩ ↦
      hz ▸ EReal.coe_le_coe_iff.mpr (le_csSup ⟨M, hM⟩ ⟨z, trivial, rfl⟩)
  · refine csSup_le ⟨f 0, 0, trivial, rfl⟩ ?_; rintro _ ⟨z, _, rfl⟩
    rw [← EReal.coe_le_coe_iff, hS]; exact le_sSup ⟨z, trivial, rfl⟩

private lemma rateIBLower_le_log_factorial (κ : ℕ) {x : ℝ} (hx₀ : 0 ≤ x) (hxκ : x ≤ (κ : ℝ))
    (z : ℝ) :
    x * z - Real.log (∑ i ∈ Finset.Iic κ, Real.exp (z * (i : ℝ)) / (i.factorial : ℝ)) ≤
      Real.log (κ.factorial : ℝ) := by
  have hlog := Real.log_le_log
    (div_pos (Real.exp_pos (z * (κ : ℝ))) (Nat.cast_pos.mpr (Nat.factorial_pos κ)))
    (Finset.single_le_sum (f := fun i : ℕ ↦ Real.exp (z * (i : ℝ)) / (i.factorial : ℝ))
      (fun _ _ ↦ div_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _))
      (Finset.mem_Iic.mpr (le_rfl : κ ≤ κ)))
  rw [Real.log_div (Real.exp_pos _).ne' (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero κ)),
    Real.log_exp] at hlog
  by_cases hz : 0 ≤ z
  · linarith [mul_le_mul_of_nonneg_right hxκ hz]
  · push Not at hz
    have h1 : (1 : ℝ) ≤ ∑ i ∈ Finset.Iic κ, Real.exp (z * (i : ℝ)) / (i.factorial : ℝ) := by
      simpa using Finset.single_le_sum
        (f := fun i : ℕ ↦ Real.exp (z * (i : ℝ)) / (i.factorial : ℝ))
        (fun _ _ ↦ div_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _))
        (Finset.mem_Iic.mpr (Nat.zero_le κ))
    have hlog1 := Real.log_nonneg h1
    have hxz := mul_nonpos_of_nonneg_of_nonpos hx₀ hz.le
    have hfac : 0 ≤ Real.log (κ.factorial : ℝ) :=
      Real.log_nonneg (Nat.one_le_cast.mpr (Nat.succ_le_of_lt (Nat.factorial_pos κ)))
    linarith

private lemma bddAbove_rateIBLower (κ : ℕ) {x : ℝ} (hx₀ : 0 ≤ x) (hxκ : x ≤ (κ : ℝ)) :
    BddAbove ((fun z : ℝ ↦ x * z -
      Real.log (∑ i ∈ Finset.Iic κ, Real.exp (z * (i : ℝ)) / (i.factorial : ℝ))) '' Set.univ) :=
  ⟨Real.log (κ.factorial : ℝ), fun _ ⟨z, _, hz⟩ ↦ hz ▸ rateIBLower_le_log_factorial κ hx₀ hxκ z⟩

private lemma bddAbove_rateIBUpper (κ : ℕ) {x : ℝ} (hx : (κ : ℝ) + 1 ≤ x) :
    BddAbove ((fun z : ℝ ↦ x * z -
      Real.log (∑' i : {i : ℕ // κ < i},
        Real.exp (z * (i.1 : ℝ)) / (i.1.factorial : ℝ))) '' Set.univ) := by
  have hx0 : 0 ≤ x := by linarith [Nat.cast_nonneg (α := ℝ) κ]
  let m := ⌊x⌋₊ + 1
  have hm_gt : x < (m : ℝ) := by dsimp only [m]; push_cast; exact Nat.lt_floor_add_one x
  have hm_κ : κ < m := by
    have : (κ : ℝ) + 1 < (m : ℝ) := lt_of_le_of_lt hx hm_gt
    exact_mod_cast (by linarith : (κ : ℝ) < (m : ℝ))
  refine ⟨max (Real.log ((κ + 1).factorial : ℝ)) (Real.log (m.factorial : ℝ)), ?_⟩
  rintro _ ⟨z, _, rfl⟩
  by_cases hz0 : z ≤ 0
  · have hlog := Real.log_le_log
      (div_pos (Real.exp_pos _) (Nat.cast_pos.mpr (Nat.factorial_pos (κ + 1))))
      ((summable_exp_mul_div_factorial_Ioi κ z).le_tsum ⟨κ + 1, Nat.lt_succ_self κ⟩
        fun _ _ ↦ div_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _))
    rw [Real.log_div (Real.exp_pos _).ne' (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (κ + 1))),
      Real.log_exp, Nat.cast_add, Nat.cast_one] at hlog
    have hxz : x * z ≤ ((κ : ℝ) + 1) * z := mul_le_mul_of_nonpos_right hx hz0
    dsimp only
    linarith [le_max_left (Real.log ((κ + 1).factorial : ℝ)) (Real.log (m.factorial : ℝ))]
  · push Not at hz0
    have hlog := Real.log_le_log
      (div_pos (Real.exp_pos _) (Nat.cast_pos.mpr (Nat.factorial_pos m)))
      ((summable_exp_mul_div_factorial_Ioi κ z).le_tsum ⟨m, hm_κ⟩
        fun _ _ ↦ div_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _))
    rw [Real.log_div (Real.exp_pos _).ne' (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)),
      Real.log_exp] at hlog
    have hxz : x * z ≤ (m : ℝ) * z := mul_le_mul_of_nonneg_right hm_gt.le hz0.le
    dsimp only
    linarith [le_max_right (Real.log ((κ + 1).factorial : ℝ)) (Real.log (m.factorial : ℝ))]

/-- Exact shift relation expressing `alohaCramerRateIBLower` on `[0, κ]` in terms of
`alohaRateIBLower`. -/
theorem alohaCramerRateIBLower_eq_ofReal_shift {b p : ℝ} (hb : 0 < b) (hp : 0 < p) (κ : ℕ)
    {x : ℝ} (hx₀ : 0 ≤ x) (hxκ : x ≤ (κ : ℝ)) :
    alohaCramerRateIBLower b p κ x =
      ENNReal.ofReal (b * p - x * Real.log (b * p) +
        Real.log ((poissonMeasure (Real.toNNReal (b * p))).real (Set.Iic κ)) +
        (alohaRateIBLower κ x).toReal) := by
  have _ : IsProbabilityMeasure (alohaCondPoissonLower b p κ) :=
    isProbabilityMeasure_alohaCondPoissonLower hb hp κ
  let c := b * p - x * Real.log (b * p) +
    Real.log ((poissonMeasure (Real.toNNReal (b * p))).real (Set.Iic κ))
  let f : ℝ → ℝ := fun z ↦
    x * z - Real.log (∑ i ∈ Finset.Iic κ, Real.exp (z * (i : ℝ)) / (i.factorial : ℝ))
  have hfbdd := bddAbove_rateIBLower κ hx₀ hxκ
  rw [alohaCramerRateIBLower_def, sSup_cramer_shift_eq (Real.log (b * p)) c _ f
    (fun y ↦ by
      have h := cramer_lower_pointwise_shift hb hp κ x (y + Real.log (b * p))
      simp only [add_sub_cancel_right] at h; dsimp only [c, f]; linarith)
    (by
      have h := cramer_lower_pointwise_shift hb hp κ x (Real.log (b * p))
      simp only [sub_self, zero_mul, Real.exp_zero, integral_const, probReal_univ, smul_eq_mul,
        mul_one, Real.log_one, sub_zero] at h
      dsimp only [c, f]; linarith) hfbdd,
    alohaRateIBLower_def, ereal_sSup_toReal_eq hfbdd]

/-- Exact shift relation expressing `alohaCramerRateIBUpper` on `[κ + 1, ∞)` in terms of
`alohaRateIBUpper`. -/
theorem alohaCramerRateIBUpper_eq_ofReal_shift {b p : ℝ} (hb : 0 < b) (hp : 0 < p) (κ : ℕ)
    {x : ℝ} (hx : (κ : ℝ) + 1 ≤ x) :
    alohaCramerRateIBUpper b p κ x =
      ENNReal.ofReal (b * p - x * Real.log (b * p) +
        Real.log ((poissonMeasure (Real.toNNReal (b * p))).real (Set.Ioi κ)) +
        (alohaRateIBUpper κ x).toReal) := by
  have _ : IsProbabilityMeasure (alohaCondPoissonUpper b p κ) :=
    isProbabilityMeasure_alohaCondPoissonUpper hb hp κ
  let c := b * p - x * Real.log (b * p) +
    Real.log ((poissonMeasure (Real.toNNReal (b * p))).real (Set.Ioi κ))
  let f : ℝ → ℝ := fun z ↦
    x * z - Real.log (∑' i : {i : ℕ // κ < i}, Real.exp (z * (i.1 : ℝ)) / (i.1.factorial : ℝ))
  have hfbdd := bddAbove_rateIBUpper κ hx
  rw [alohaCramerRateIBUpper_def, sSup_cramer_shift_eq (Real.log (b * p)) c _ f
    (fun y ↦ by
      have h := cramer_upper_pointwise_shift hb hp κ x (y + Real.log (b * p))
      simp only [add_sub_cancel_right] at h; dsimp only [c, f]; linarith)
    (by
      have h := cramer_upper_pointwise_shift hb hp κ x (Real.log (b * p))
      simp only [sub_self, zero_mul, Real.exp_zero, integral_const, probReal_univ, smul_eq_mul,
        mul_one, Real.log_one, sub_zero] at h
      dsimp only [c, f]; linarith) hfbdd,
    alohaRateIBUpper_def, ereal_sSup_toReal_eq hfbdd]

private lemma alohaCramerRateIBLower_toReal_eq {b p : ℝ} (hb : 0 < b) (hp : 0 < p) (κ : ℕ)
    {x : ℝ} (hx₀ : 0 ≤ x) (hxκ : x ≤ (κ : ℝ)) :
    (alohaCramerRateIBLower b p κ x).toReal = b * p - x * Real.log (b * p) +
      Real.log ((poissonMeasure (Real.toNNReal (b * p))).real (Set.Iic κ)) +
      (alohaRateIBLower κ x).toReal := by
  have _ : IsProbabilityMeasure (alohaCondPoissonLower b p κ) :=
    isProbabilityMeasure_alohaCondPoissonLower hb hp κ
  have hfbdd := bddAbove_rateIBLower κ hx₀ hxκ
  have hpt := cramer_lower_pointwise_shift hb hp κ x (Real.log (b * p))
  simp only [sub_self, zero_mul, Real.exp_zero, integral_const, probReal_univ, smul_eq_mul,
    mul_one, Real.log_one, sub_zero] at hpt
  have hle := le_csSup hfbdd ⟨Real.log (b * p), trivial, rfl⟩
  dsimp only at hle
  rw [alohaCramerRateIBLower_eq_ofReal_shift hb hp κ hx₀ hxκ, ENNReal.toReal_ofReal]
  rw [alohaRateIBLower_def, ereal_sSup_toReal_eq hfbdd]; linarith

private lemma alohaCramerRateIBUpper_toReal_eq {b p : ℝ} (hb : 0 < b) (hp : 0 < p) (κ : ℕ)
    {x : ℝ} (hx : (κ : ℝ) + 1 ≤ x) :
    (alohaCramerRateIBUpper b p κ x).toReal = b * p - x * Real.log (b * p) +
      Real.log ((poissonMeasure (Real.toNNReal (b * p))).real (Set.Ioi κ)) +
      (alohaRateIBUpper κ x).toReal := by
  have _ : IsProbabilityMeasure (alohaCondPoissonUpper b p κ) :=
    isProbabilityMeasure_alohaCondPoissonUpper hb hp κ
  have hfbdd := bddAbove_rateIBUpper κ hx
  have hpt := cramer_upper_pointwise_shift hb hp κ x (Real.log (b * p))
  simp only [sub_self, zero_mul, Real.exp_zero, integral_const, probReal_univ, smul_eq_mul,
    mul_one, Real.log_one, sub_zero] at hpt
  have hle := le_csSup hfbdd ⟨Real.log (b * p), trivial, rfl⟩
  dsimp only at hle
  rw [alohaCramerRateIBUpper_eq_ofReal_shift hb hp κ hx, ENNReal.toReal_ofReal]
  rw [alohaRateIBUpper_def, ereal_sSup_toReal_eq hfbdd]; linarith

/-- Cramér-to-truncated-Poisson change-of-variables identity in `ℝ` for the lower interval:
`r * J_{≤ κ}(s / r) - r * log Poi_{b p}([0, κ]) = r * b * p - s * log(b p) + r * I_{≤ κ}(s / r)`. -/
theorem alohaCramerRateIBLower_shift_eq {b p : ℝ} (hb : 0 < b) (hp : 0 < p) (κ : ℕ)
    {r s : ℝ} (hr : 0 < r) (hs₀ : 0 ≤ s) (hsκ : s ≤ (κ : ℝ) * r) :
    r * (alohaCramerRateIBLower b p κ (s / r)).toReal -
      r * Real.log ((poissonMeasure (Real.toNNReal (b * p))).real (Set.Iic κ)) =
      r * b * p - s * Real.log (b * p) + r * (alohaRateIBLower κ (s / r)).toReal := by
  rw [alohaCramerRateIBLower_toReal_eq hb hp κ (div_nonneg hs₀ hr.le) ((div_le_iff₀ hr).mpr hsκ)]
  have hsr : r * (s / r) = s := mul_div_cancel₀ s hr.ne'
  calc r * (b * p - (s / r) * Real.log (b * p) +
        Real.log ((poissonMeasure (Real.toNNReal (b * p))).real (Set.Iic κ)) +
        (alohaRateIBLower κ (s / r)).toReal) -
        r * Real.log ((poissonMeasure (Real.toNNReal (b * p))).real (Set.Iic κ))
      = r * b * p - (r * (s / r)) * Real.log (b * p) +
          r * (alohaRateIBLower κ (s / r)).toReal := by ring
    _ = r * b * p - s * Real.log (b * p) + r * (alohaRateIBLower κ (s / r)).toReal := by rw [hsr]

/-- Cramér-to-truncated-Poisson change-of-variables identity for the upper tail:
`(1 - r) * J_{> κ}((a - s) / (1 - r)) - (1 - r) * log Poi_{b p}((κ, ∞)) =
  (1 - r) * b * p - (a - s) * log(b p) + (1 - r) * I_{> κ}((a - s) / (1 - r))`. -/
theorem alohaCramerRateIBUpper_shift_eq {b p : ℝ} (hb : 0 < b) (hp : 0 < p) (κ : ℕ)
    {a s r : ℝ} (hr : r < 1) (ha : ((κ : ℝ) + 1) * (1 - r) ≤ a - s) :
    (1 - r) * (alohaCramerRateIBUpper b p κ ((a - s) / (1 - r))).toReal -
      (1 - r) * Real.log ((poissonMeasure (Real.toNNReal (b * p))).real (Set.Ioi κ)) =
      (1 - r) * b * p - (a - s) * Real.log (b * p) +
        (1 - r) * (alohaRateIBUpper κ ((a - s) / (1 - r))).toReal := by
  have hu : 0 < 1 - r := sub_pos.mpr hr
  rw [alohaCramerRateIBUpper_toReal_eq hb hp κ ((le_div_iff₀ hu).mpr ha)]
  have has : (1 - r) * ((a - s) / (1 - r)) = a - s := mul_div_cancel₀ (a - s) hu.ne'
  calc (1 - r) * (b * p - ((a - s) / (1 - r)) * Real.log (b * p) +
        Real.log ((poissonMeasure (Real.toNNReal (b * p))).real (Set.Ioi κ)) +
        (alohaRateIBUpper κ ((a - s) / (1 - r))).toReal) -
        (1 - r) * Real.log ((poissonMeasure (Real.toNNReal (b * p))).real (Set.Ioi κ))
      = (1 - r) * b * p - ((1 - r) * ((a - s) / (1 - r))) * Real.log (b * p) +
          (1 - r) * (alohaRateIBUpper κ ((a - s) / (1 - r))).toReal := by ring
    _ = (1 - r) * b * p - (a - s) * Real.log (b * p) +
          (1 - r) * (alohaRateIBUpper κ ((a - s) / (1 - r))).toReal := by rw [has]

/-- Equivalence between the Cramér form and `alohaRateLIBAlt` on the interior `(0 < r < 1)`
feasible domain. -/
theorem alohaRateLIBAlt_eq_cramer {b p : ℝ} (hb : 0 < b) (hp : 0 < p) (κ : ℕ)
    {a s r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) (hs₀ : 0 ≤ s) (hsκ : s ≤ (κ : ℝ) * r)
    (ha : ((κ : ℝ) + 1) * (1 - r) ≤ a - s) :
    alohaRateLIBAlt b p κ (a, s, r) =
      ENNReal.ofReal (r * Real.log r + (1 - r) * Real.log (1 - r) +
        r * (alohaCramerRateIBLower b p κ (s / r)).toReal -
        r * Real.log ((poissonMeasure (Real.toNNReal (b * p))).real (Set.Iic κ)) +
        (1 - r) * (alohaCramerRateIBUpper b p κ ((a - s) / (1 - r))).toReal -
        (1 - r) * Real.log ((poissonMeasure (Real.toNNReal (b * p))).real (Set.Ioi κ))) := by
  rw [alohaRateLIBAlt_of_mem_interior hr₀ hr₁ hs₀ hsκ ha]; congr 1
  linarith [alohaCramerRateIBLower_shift_eq hb hp κ hr₀ hs₀ hsκ,
    alohaCramerRateIBUpper_shift_eq hb hp κ hr₁ ha]

/-- Equivalence between the Cramér form and `alohaRateLIBAlt` at the boundary `r = 0, s = 0`. -/
theorem alohaRateLIBAlt_eq_cramer_r_eq_zero {b p a : ℝ} (hb : 0 < b) (hp : 0 < p) (κ : ℕ)
    (ha : (κ : ℝ) + 1 ≤ a) :
    alohaRateLIBAlt b p κ (a, 0, 0) =
      ENNReal.ofReal ((alohaCramerRateIBUpper b p κ a).toReal -
        Real.log ((poissonMeasure (Real.toNNReal (b * p))).real (Set.Ioi κ))) := by
  rw [alohaRateLIBAlt_of_r_eq_zero ha, alohaCramerRateIBUpper_toReal_eq hb hp κ ha]
  congr 1; ring

/-- Equivalence between the Cramér form and `alohaRateLIBAlt` at the boundary `r = 1, a = s`. -/
theorem alohaRateLIBAlt_eq_cramer_r_eq_one {b p s : ℝ} (hb : 0 < b) (hp : 0 < p) (κ : ℕ)
    (hs₀ : 0 ≤ s) (hsκ : s ≤ (κ : ℝ)) :
    alohaRateLIBAlt b p κ (s, s, 1) =
      ENNReal.ofReal ((alohaCramerRateIBLower b p κ s).toReal -
        Real.log ((poissonMeasure (Real.toNNReal (b * p))).real (Set.Iic κ))) := by
  rw [alohaRateLIBAlt_of_r_eq_one hs₀ hsκ, alohaCramerRateIBLower_toReal_eq hb hp κ hs₀ hsκ]
  congr 1; ring

end TruncatedPoissonLegendre

end Papers.arxiv_2301_08180
