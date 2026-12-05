module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shubhanshu Shekhar, Ziyu Xu, Zachary C. Lipton, Pierre J. Liang, and Aaditya Ramdas,
"Risk-limiting Financial Audits via Weighted Sampling without Replacement", arXiv:2305.06884 (v1),
https://arxiv.org/abs/2305.06884. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2305_06884.SamplingStrategies

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Tactic.FinCases

/-!
# Sequential Sampling Without Replacement: Conditional Law and Importance-Weighted Draws

This module formalizes the filtered sequential sampling-without-replacement (WoR) model of
Section 2 of `arXiv:2305.06884v1`:

- **Remaining transaction set and sequential WoR law**: `remainingIndices I t ω` for
  `\mathcal{N}_t = [N] \setminus \{I_1, \dots, I_{t-1}\}`, and the conditional-law predicate
  `IsSequentialWoRSampling ℱ P I q` requiring adapted indices `I_t`, predictable sampling
  distributions `q_t ∈ Δ^{\mathcal{N}_t}`, and conditional draw probabilities
  `P[1_{I_t = i} | ℱ_{t-1}] = q_t(i)` almost surely.
- **Almost-sure distinctness and non-zero weights**: derived consequences
  `IsSequentialWoRSampling.ae_mem_remainingIndices`, `ae_pairwise_ne`, and `ae_q_ne_zero`, plus
  the general conditional-expectation formula `condExp_apply_index_eq` for predictable maps
  `g(I_t)`.
- **Unconditional integrability and conditional expectations of importance-weighted draws**:
  `worObs` (`Z_t`), `worRemMean` (`μ_t(m)`), `worStepEst` (`\widehat{m}_t`), the key identity
  `worObs_sub_worRemMean` (`Z_t - μ_t(m) = \widehat{m}_t - m`), `worRemMean_mStar_eq_stepTrueMean`,
  unconditional integrability (`integrable_worObs`, `integrable_worStepEst`), and unbiasedness
  (`condExp_worObs_eq`, `condExp_worStepEst_eq`).

## Main declarations

- `Papers.arxiv_2305_06884.remainingIndices`,
  `Papers.arxiv_2305_06884.IsSequentialWoRSampling`,
  `Papers.arxiv_2305_06884.IsSequentialWoRSampling.ae_mem_remainingIndices`,
  `Papers.arxiv_2305_06884.IsSequentialWoRSampling.ae_pairwise_ne`,
  `Papers.arxiv_2305_06884.IsSequentialWoRSampling.ae_q_ne_zero`,
  `Papers.arxiv_2305_06884.condExp_apply_index_eq`.
- `Papers.arxiv_2305_06884.worObs`, `Papers.arxiv_2305_06884.worRemMean`,
  `Papers.arxiv_2305_06884.worStepEst`, `Papers.arxiv_2305_06884.worObs_sub_worRemMean`,
  `Papers.arxiv_2305_06884.worRemMean_mStar_eq_stepTrueMean`,
  `Papers.arxiv_2305_06884.integrable_worObs`,
  `Papers.arxiv_2305_06884.condExp_worObs_eq`,
  `Papers.arxiv_2305_06884.integrable_worStepEst`,
  `Papers.arxiv_2305_06884.condExp_worStepEst_eq`.

## Source correspondence

From `tex/main_arxiv.tex` and `tex/appendix.tex`:

- Section 1 (lines 83–105) & `\label{def:sampling-strategy}` (Section 2, lines 219–229):
  `remainingIndices`, `IsSequentialWoRSampling`, `worObs`, `worRemMean`, `worStepEst`,
  `worObs_sub_worRemMean`, `condExp_worObs_eq`, `condExp_worStepEst_eq`.

## Formalization Notes

None in this module.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2305_06884

noncomputable section

/-! ### 1. Remaining transaction sets and sequential WoR conditional law -/

/-- Remaining unaudited transaction indices `\mathcal{N}_t = [N] \setminus \{I_1, \dots, I_{t-1}\}`
just prior to step `t` (for 1-based step index `t`). -/
def remainingIndices {N : ℕ} {Ω : Type*} (I : ℕ → Ω → Fin N) (t : ℕ) (ω : Ω) :
    Finset (Fin N) :=
  Finset.univ \ (Finset.Ico 1 t).image (fun j ↦ I j ω)

/-- Definitional equality for `remainingIndices`. -/
@[grind =]
lemma remainingIndices_def {N : ℕ} {Ω : Type*} (I : ℕ → Ω → Fin N) (t : ℕ) (ω : Ω) :
    remainingIndices I t ω = Finset.univ \ (Finset.Ico 1 t).image (fun j ↦ I j ω) :=
  rfl

@[simp, grind =]
lemma remainingIndices_one {N : ℕ} {Ω : Type*} (I : ℕ → Ω → Fin N) (ω : Ω) :
    remainingIndices I 1 ω = Finset.univ := by
  simp [remainingIndices]

/-- Membership characterization for `remainingIndices`: `i` remains unaudited before step `t` iff
it differs from `I j ω` for all `1 ≤ j < t`. -/
theorem mem_remainingIndices_iff {N : ℕ} {Ω : Type*} {I : ℕ → Ω → Fin N} {t : ℕ} {ω : Ω}
    {i : Fin N} :
    i ∈ remainingIndices I t ω ↔ ∀ j ∈ Finset.Ico 1 t, I j ω ≠ i := by
  simp [remainingIndices]

/-- One-step deletion recurrence for `remainingIndices` at `1 ≤ t`. -/
theorem remainingIndices_succ {N : ℕ} {Ω : Type*} (I : ℕ → Ω → Fin N) {t : ℕ} (ht : 1 ≤ t)
    (ω : Ω) :
    remainingIndices I (t + 1) ω = remainingIndices I t ω \ {I t ω} := by
  ext i
  simp only [mem_remainingIndices_iff, Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_Ico]
  constructor
  · intro h
    exact ⟨fun j hj ↦ h j ⟨hj.1, hj.2.trans_le (Nat.le_succ t)⟩,
      (h t ⟨ht, Nat.lt_succ_self t⟩).symm⟩
  · rintro ⟨h1, h2⟩ j ⟨hj1, hj2⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj2 with hjlt | rfl
    · exact h1 j ⟨hj1, hjlt⟩
    · exact Ne.symm h2

/-- If `I j ω ∈ remainingIndices I j ω` for all `1 ≤ j < t`, then the sampled indices
`{I j ω | j ∈ Finset.Ico 1 t}` are pairwise distinct. -/
theorem pairwise_ne_of_mem_remainingIndices {N : ℕ} {Ω : Type*} {I : ℕ → Ω → Fin N} {t : ℕ}
    {ω : Ω} (hrem : ∀ j ∈ Finset.Ico 1 t, I j ω ∈ remainingIndices I j ω)
    {j₁ j₂ : ℕ} (hj₁ : j₁ ∈ Finset.Ico 1 t) (hj₂ : j₂ ∈ Finset.Ico 1 t) (hne : j₁ ≠ j₂) :
    I j₁ ω ≠ I j₂ ω := by
  rcases hne.lt_or_gt with hlt | hlt
  · exact (mem_remainingIndices_iff.mp (hrem j₂ hj₂)) j₁
      (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hj₁).1, hlt⟩)
  · exact ((mem_remainingIndices_iff.mp (hrem j₁ hj₁)) j₂
      (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hj₂).1, hlt⟩)).symm

/-- Sequential adaptive sampling-without-replacement (WoR) specification on a filtered space
`(Ω, ℱ, P)` over horizon `N`: for every `t ∈ Finset.Icc 1 N`,
1. `I t` is `ℱ t`-measurable;
2. `q t · i` is `ℱ (t - 1)`-strongly measurable (`predictable`) for every `i : Fin N`;
3. `q t ω` is a probability distribution supported on `remainingIndices I t ω`;
4. the conditional law of `I t` given `ℱ (t - 1)` is `q t`:
   `P[{ω | I t ω = i}.indicator 1 | ℱ (t - 1)] =ᵐ[P] fun ω ↦ q t ω i`. -/
def IsSequentialWoRSampling {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (P : Measure Ω) (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) : Prop :=
  ∀ t ∈ Finset.Icc 1 N,
    Measurable[ℱ t] (I t) ∧
      (∀ i : Fin N, StronglyMeasurable[ℱ (t - 1)] (fun ω ↦ q t ω i)) ∧
      (∀ ω, IsRemainingDist (remainingIndices I t ω) (q t ω)) ∧
      (∀ i : Fin N, P[{ω | I t ω = i}.indicator (fun _ ↦ (1 : ℝ)) | ℱ (t - 1)] =ᵐ[P]
        fun ω ↦ q t ω i)

section WoRConsequences

variable {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
  {I : ℕ → Ω → Fin N} {q : ℕ → Ω → Fin N → ℝ}

private lemma measurableSet_notMem_remainingIndices
    (hWoR : IsSequentialWoRSampling ℱ P I q) {t : ℕ} (ht : t ∈ Finset.Icc 1 N) (i : Fin N) :
    MeasurableSet[ℱ (t - 1)] {ω | i ∉ remainingIndices I t ω} := by
  have hIco : {ω | i ∉ remainingIndices I t ω} =
      ⋃ j ∈ Finset.Ico 1 t, {ω | I j ω = i} := by
    ext ω
    simp [mem_remainingIndices_iff, and_assoc]
  rw [hIco]
  refine Finset.measurableSet_biUnion _ fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
  have hjt : j ≤ t - 1 := Nat.le_pred_of_lt (Finset.mem_Ico.mp hj).2
  have hjN : j ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hj1, hjt.trans ((Nat.sub_le t 1).trans
    (Finset.mem_Icc.mp ht).2)⟩
  exact ℱ.mono hjt _ ((hWoR j hjN).1 (MeasurableSet.singleton i))

/-- Under `IsSequentialWoRSampling`, at each step `t ∈ Finset.Icc 1 N`, the sampled index `I t ω`
belongs to `remainingIndices I t ω` almost surely. -/
theorem IsSequentialWoRSampling.ae_mem_remainingIndices [IsProbabilityMeasure P]
    (hWoR : IsSequentialWoRSampling ℱ P I q) {t : ℕ} (ht : t ∈ Finset.Icc 1 N) :
    ∀ᵐ ω ∂P, I t ω ∈ remainingIndices I t ω := by
  have h_each (i : Fin N) : P.real {ω | I t ω = i ∧ i ∉ remainingIndices I t ω} = 0 := by
    let A : Set Ω := {ω | i ∉ remainingIndices I t ω}
    have hAm : MeasurableSet[ℱ (t - 1)] A := measurableSet_notMem_remainingIndices hWoR ht i
    have hAmΩ : MeasurableSet A := ℱ.le (t - 1) _ hAm
    let indI : Ω → ℝ := {ω | I t ω = i}.indicator (fun _ ↦ 1)
    have hIm : MeasurableSet {ω | I t ω = i} :=
      ℱ.le t _ ((hWoR t ht).1 (MeasurableSet.singleton i))
    have hindI_m : Measurable indI := measurable_const.indicator hIm
    have hindI_int : Integrable indI P :=
      Integrable.of_bound hindI_m.aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ by
        by_cases h : I t ω = i <;> simp [indI, h])
    have hint_eq : P.real ({ω | I t ω = i} ∩ A) = ∫ ω in A, indI ω ∂P := by
      have hind_eq : A.indicator indI =
          ({ω | I t ω = i} ∩ A).indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω
        by_cases h1 : I t ω = i <;> by_cases h2 : ω ∈ A <;> simp [indI, h1, h2]
      rw [← integral_indicator hAmΩ, hind_eq,
        integral_indicator (hIm.inter hAmΩ), setIntegral_const, smul_eq_mul, mul_one]
    have hzero_rhs : ∫ ω in A, q t ω i ∂P = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun ω hω ↦
        ((hWoR t ht).2.2.1 ω).eq_zero_of_notMem hω
    have hce_eq : ∫ ω in A, indI ω ∂P = ∫ ω in A, q t ω i ∂P := by
      rw [← setIntegral_condExp (ℱ.le (t - 1)) hindI_int hAm]
      refine setIntegral_congr_ae hAmΩ ?_
      filter_upwards [(hWoR t ht).2.2.2 i] with ω hω _ using hω
    exact hint_eq.trans (hce_eq.trans hzero_rhs)
  have hnull (i : Fin N) : ∀ᵐ ω ∂P, ¬ (I t ω = i ∧ i ∉ remainingIndices I t ω) := by
    rw [eventually_iff]
    have hr := h_each i
    rw [measureReal_eq_zero_iff] at hr
    exact mem_ae_iff.mpr (by simpa [Set.compl_ofPred] using hr)
  filter_upwards [ae_all_iff.mpr hnull] with ω hω
  by_contra hnot
  exact hω (I t ω) ⟨rfl, hnot⟩

/-- Under `IsSequentialWoRSampling`, all sampled indices `I t` for `t ∈ Finset.Icc 1 N` are
pairwise distinct almost surely. -/
theorem IsSequentialWoRSampling.ae_pairwise_ne [IsProbabilityMeasure P]
    (hWoR : IsSequentialWoRSampling ℱ P I q) :
    ∀ᵐ ω ∂P, ∀ j₁ ∈ Finset.Icc 1 N, ∀ j₂ ∈ Finset.Icc 1 N, j₁ ≠ j₂ → I j₁ ω ≠ I j₂ ω := by
  have hall : ∀ᵐ ω ∂P, ∀ t ∈ Finset.Icc 1 N, I t ω ∈ remainingIndices I t ω := by
    filter_upwards [ae_all_iff.mpr fun t : Finset.Icc 1 N ↦
      hWoR.ae_mem_remainingIndices t.2] with ω hω t ht
    exact hω ⟨t, ht⟩
  filter_upwards [hall] with ω hω j₁ hj₁ j₂ hj₂ hne
  have hj_max : ∀ j ∈ Finset.Ico 1 (N + 1), I j ω ∈ remainingIndices I j ω := fun j hj ↦
    hω j (Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hj).1,
      Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2⟩)
  exact pairwise_ne_of_mem_remainingIndices hj_max
    (Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp hj₁).1, Nat.lt_succ_of_le (Finset.mem_Icc.mp hj₁).2⟩)
    (Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp hj₂).1, Nat.lt_succ_of_le (Finset.mem_Icc.mp hj₂).2⟩)
    hne

/-- Under `IsSequentialWoRSampling`, `q t ω (I t ω) ≠ 0` almost surely at every step
`t ∈ Finset.Icc 1 N`. -/
theorem IsSequentialWoRSampling.ae_q_ne_zero [IsProbabilityMeasure P]
    (hWoR : IsSequentialWoRSampling ℱ P I q) {t : ℕ} (ht : t ∈ Finset.Icc 1 N) :
    ∀ᵐ ω ∂P, q t ω (I t ω) ≠ 0 := by
  have h_each (i : Fin N) : P.real {ω | I t ω = i ∧ q t ω i = 0} = 0 := by
    let B : Set Ω := {ω | q t ω i = 0}
    have hBm : MeasurableSet[ℱ (t - 1)] B :=
      ((hWoR t ht).2.1 i).measurable (MeasurableSet.singleton 0)
    have hBmΩ : MeasurableSet B := ℱ.le (t - 1) _ hBm
    let indI : Ω → ℝ := {ω | I t ω = i}.indicator (fun _ ↦ 1)
    have hIm : MeasurableSet {ω | I t ω = i} :=
      ℱ.le t _ ((hWoR t ht).1 (MeasurableSet.singleton i))
    have hindI_m : Measurable indI := measurable_const.indicator hIm
    have hindI_int : Integrable indI P :=
      Integrable.of_bound hindI_m.aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ by
        by_cases h : I t ω = i <;> simp [indI, h])
    have hint_eq : P.real ({ω | I t ω = i} ∩ B) = ∫ ω in B, indI ω ∂P := by
      have hind_eq : B.indicator indI =
          ({ω | I t ω = i} ∩ B).indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω
        by_cases h1 : I t ω = i <;> by_cases h2 : ω ∈ B <;> simp [indI, h1, h2]
      rw [← integral_indicator hBmΩ, hind_eq,
        integral_indicator (hIm.inter hBmΩ), setIntegral_const, smul_eq_mul, mul_one]
    have hzero_rhs : ∫ ω in B, q t ω i ∂P = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun _ hω ↦ hω
    have hce_eq : ∫ ω in B, indI ω ∂P = ∫ ω in B, q t ω i ∂P := by
      rw [← setIntegral_condExp (ℱ.le (t - 1)) hindI_int hBm]
      refine setIntegral_congr_ae hBmΩ ?_
      filter_upwards [(hWoR t ht).2.2.2 i] with ω hω _ using hω
    exact hint_eq.trans (hce_eq.trans hzero_rhs)
  have hnull (i : Fin N) : ∀ᵐ ω ∂P, ¬ (I t ω = i ∧ q t ω i = 0) := by
    rw [eventually_iff]
    have hr := h_each i
    rw [measureReal_eq_zero_iff] at hr
    exact mem_ae_iff.mpr (by simpa [Set.compl_ofPred] using hr)
  filter_upwards [ae_all_iff.mpr hnull] with ω hω
  by_contra hq0
  exact hω (I t ω) ⟨rfl, hq0⟩

/-- **General conditional expectation formula for predictable index maps**: under
`IsSequentialWoRSampling`, for any family `g : Fin N → Ω → ℝ` such that each `g i` is
`ℱ (t - 1)`-strongly measurable and `P`-integrable,
`P[fun ω ↦ g (I t ω) ω | ℱ (t - 1)] =ᵐ[P] fun ω ↦ ∑ i : Fin N, q t ω i * g i ω`. -/
theorem condExp_apply_index_eq [IsProbabilityMeasure P]
    (hWoR : IsSequentialWoRSampling ℱ P I q) {t : ℕ} (ht : t ∈ Finset.Icc 1 N)
    {g : Fin N → Ω → ℝ} (hg_m : ∀ i, StronglyMeasurable[ℱ (t - 1)] (g i))
    (hg_int : ∀ i, Integrable (g i) P) :
    P[fun ω ↦ g (I t ω) ω | ℱ (t - 1)] =ᵐ[P] fun ω ↦ ∑ i : Fin N, q t ω i * g i ω := by
  let term : Fin N → Ω → ℝ := fun i ω ↦ {ω' | I t ω' = i}.indicator (fun _ ↦ 1) ω * g i ω
  have hsum_eq : (fun ω ↦ g (I t ω) ω) = ∑ i : Fin N, term i := by
    ext ω
    rw [Finset.sum_apply, Finset.sum_eq_single (I t ω)]
    · simp [term]
    · intro j _ hji
      simp [term, hji.symm]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have hterm_int (i : Fin N) : Integrable (term i) P := by
    refine (hg_int i).norm.mono' ?_ (Eventually.of_forall fun ω ↦ ?_)
    · have hind_m : StronglyMeasurable ({ω' | I t ω' = i}.indicator (fun _ ↦ (1 : ℝ))) :=
        stronglyMeasurable_const.indicator (ℱ.le t _ ((hWoR t ht).1 (MeasurableSet.singleton i)))
      exact (hind_m.mul ((hg_m i).mono (ℱ.le (t - 1)))).aestronglyMeasurable
    · by_cases h : I t ω = i <;> simp [term, h]
  have hce_sum : P[∑ i : Fin N, term i | ℱ (t - 1)] =ᵐ[P]
      ∑ i : Fin N, P[term i | ℱ (t - 1)] :=
    condExp_finsetSum (fun i _ ↦ hterm_int i) (ℱ (t - 1))
  have hce_term (i : Fin N) : P[term i | ℱ (t - 1)] =ᵐ[P] fun ω ↦ q t ω i * g i ω := by
    have hind_int : Integrable ({ω' | I t ω' = i}.indicator (fun _ ↦ (1 : ℝ))) P :=
      Integrable.of_bound
        (stronglyMeasurable_const.indicator
          (ℱ.le t _ ((hWoR t ht).1 (MeasurableSet.singleton i)))).aestronglyMeasurable
        1 (Eventually.of_forall fun ω ↦ by by_cases h : I t ω = i <;> simp [h])
    have hpull := condExp_mul_of_stronglyMeasurable_right (hg_m i) (hterm_int i) hind_int
    filter_upwards [hpull, (hWoR t ht).2.2.2 i] with ω hp hq
    have hp' : P[term i | ℱ (t - 1)] ω =
        P[{ω' | I t ω' = i}.indicator (fun _ ↦ (1 : ℝ)) | ℱ (t - 1)] ω * g i ω := hp
    rw [hp', hq]
  rw [hsum_eq]
  filter_upwards [hce_sum, ae_all_iff.mpr hce_term] with ω hs ht'
  rw [hs, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ ht' i

end WoRConsequences

/-! ### 2. Importance-weighted observation `Z_t`, remaining mean `μ_t(m)`, and `\widehat{m}_t` -/

/-- The importance-weighted observation `Z_t = f(I_t) * π(I_t) / q_t(I_t)` at step `t`. -/
def worObs {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  stepObs pop.weight pop.f (q t ω) (I t ω)

/-- Definitional equality for `worObs`. -/
@[grind =]
lemma worObs_def {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (t : ℕ) (ω : Ω) :
    worObs pop I q t ω = stepObs pop.weight pop.f (q t ω) (I t ω) :=
  rfl

/-- The remaining misstated fraction `μ_t(m) = m - ∑ j ∈ [1, t), π(I_j) f(I_j)` at step `t`. -/
def worRemMean {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (t : ℕ) (ω : Ω) (m : ℝ) : ℝ :=
  m - ∑ j ∈ Finset.Ico 1 t, pop.weight (I j ω) * pop.f (I j ω)

/-- Definitional equality for `worRemMean`. -/
@[grind =]
lemma worRemMean_def {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (t : ℕ) (ω : Ω) (m : ℝ) :
    worRemMean pop I t ω m = m - ∑ j ∈ Finset.Ico 1 t, pop.weight (I j ω) * pop.f (I j ω) :=
  rfl

/-- The cumulative step estimator `\widehat{m}_t = Z_t + ∑ j ∈ [1, t), π(I_j) f(I_j)` from
Appendix D. -/
def worStepEst {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  worObs pop I q t ω + ∑ j ∈ Finset.Ico 1 t, pop.weight (I j ω) * pop.f (I j ω)

/-- Definitional equality for `worStepEst`. -/
@[grind =]
lemma worStepEst_def {N : ℕ} {Ω : Type*} (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (t : ℕ) (ω : Ω) :
    worStepEst pop I q t ω =
      worObs pop I q t ω + ∑ j ∈ Finset.Ico 1 t, pop.weight (I j ω) * pop.f (I j ω) :=
  rfl

/-- Key algebraic identity linking betting payoffs to the fixed target `m`:
`Z_t - μ_t(m) = \widehat{m}_t - m`. -/
@[simp, grind =]
theorem worObs_sub_worRemMean {N : ℕ} {Ω : Type*} (pop : AuditPopulation N)
    (I : ℕ → Ω → Fin N) (q : ℕ → Ω → Fin N → ℝ) (t : ℕ) (ω : Ω) (m : ℝ) :
    worObs pop I q t ω - worRemMean pop I t ω m = worStepEst pop I q t ω - m := by
  rw [worRemMean_def, worStepEst_def]
  ring

/-- When `{I_1(ω), ..., I_{t-1}(ω)}` are pairwise distinct, `worRemMean pop I t ω pop.mStar` equals
`stepTrueMean (remainingIndices I t ω) pop.weight pop.f`. -/
theorem worRemMean_mStar_eq_stepTrueMean {N : ℕ} {Ω : Type*} (pop : AuditPopulation N)
    (I : ℕ → Ω → Fin N) {t : ℕ} {ω : Ω}
    (hinj : ∀ j₁ ∈ Finset.Ico 1 t, ∀ j₂ ∈ Finset.Ico 1 t, j₁ ≠ j₂ → I j₁ ω ≠ I j₂ ω) :
    worRemMean pop I t ω pop.mStar = stepTrueMean (remainingIndices I t ω) pop.weight pop.f := by
  rw [worRemMean_def, AuditPopulation.mStar_def, trueMisstatedFrac_def, stepTrueMean_def]
  have hsplit : ∑ i : Fin N, pop.weight i * pop.f i =
      (∑ i ∈ remainingIndices I t ω, pop.weight i * pop.f i) +
        ∑ i ∈ (Finset.Ico 1 t).image (fun j ↦ I j ω), pop.weight i * pop.f i := by
    rw [remainingIndices_def]
    exact (Finset.sum_sdiff (Finset.subset_univ
      ((Finset.Ico 1 t).image (fun j ↦ I j ω)))).symm
  have himg : ∑ i ∈ (Finset.Ico 1 t).image (fun j ↦ I j ω), pop.weight i * pop.f i =
      ∑ j ∈ Finset.Ico 1 t, pop.weight (I j ω) * pop.f (I j ω) :=
    Finset.sum_image fun j₁ hj₁ j₂ hj₂ heq ↦ by_contra fun hne ↦ hinj j₁ hj₁ j₂ hj₂ hne heq
  linarith

section StepProcessProperties

variable {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
  {pop : AuditPopulation N} {I : ℕ → Ω → Fin N} {q : ℕ → Ω → Fin N → ℝ}

/-- Whenever `[NeZero N]`, `worObs pop I q t ω ≥ 0`. -/
theorem worObs_nonneg [NeZero N] (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (t : ℕ) (hq_nonneg : ∀ ω i, 0 ≤ q t ω i) (ω : Ω) :
    0 ≤ worObs pop I q t ω :=
  stepObs_nonneg (txWeight_nonneg pop.m_pos _) (pop.f_mem _).1 (hq_nonneg ω _)

private lemma worObs_eq_sum_indicator (pop : AuditPopulation N) (I : ℕ → Ω → Fin N)
    (q : ℕ → Ω → Fin N → ℝ) (t : ℕ) :
    worObs pop I q t = fun ω ↦ ∑ i : Fin N,
      {ω' | I t ω' = i}.indicator (fun _ ↦ 1) ω * ((pop.f i * pop.weight i) / q t ω i) := by
  ext ω
  rw [worObs_def, stepObs_def, Finset.sum_eq_single (I t ω)]
  · rw [Set.indicator_of_mem rfl, one_mul]
    ring
  · intro j _ hji
    simp [hji.symm]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Under `IsSequentialWoRSampling`, `worObs pop I q t` is `ℱ t`-strongly measurable for
`t ∈ Finset.Icc 1 N`. -/
theorem worObs_stronglyMeasurable (hWoR : IsSequentialWoRSampling ℱ P I q)
    {t : ℕ} (ht : t ∈ Finset.Icc 1 N) :
    StronglyMeasurable[ℱ t] (worObs pop I q t) := by
  rw [worObs_eq_sum_indicator]
  refine Finset.stronglyMeasurable_fun_sum _ fun i _ ↦ ?_
  have h1 : StronglyMeasurable[ℱ t] ({ω' | I t ω' = i}.indicator (fun _ ↦ (1 : ℝ))) :=
    stronglyMeasurable_const.indicator ((hWoR t ht).1 (MeasurableSet.singleton i))
  have hq : StronglyMeasurable[ℱ t] (fun ω ↦ q t ω i) :=
    ((hWoR t ht).2.1 i).mono (ℱ.mono (Nat.sub_le t 1))
  exact h1.mul (stronglyMeasurable_const.div hq)

/-- Under `IsSequentialWoRSampling`, `worRemMean pop I t · m` is `ℱ (t - 1)`-strongly measurable
for `t ∈ Finset.Icc 1 N`. -/
theorem worRemMean_stronglyMeasurable (hWoR : IsSequentialWoRSampling ℱ P I q)
    {t : ℕ} (ht : t ∈ Finset.Icc 1 N) (m : ℝ) :
    StronglyMeasurable[ℱ (t - 1)] (fun ω ↦ worRemMean pop I t ω m) := by
  refine stronglyMeasurable_const.sub (Finset.stronglyMeasurable_fun_sum _ fun j hj ↦ ?_)
  have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
  have hjt : j ≤ t - 1 := Nat.le_pred_of_lt (Finset.mem_Ico.mp hj).2
  have hjN : j ∈ Finset.Icc 1 N :=
    Finset.mem_Icc.mpr ⟨hj1, hjt.trans ((Nat.sub_le t 1).trans (Finset.mem_Icc.mp ht).2)⟩
  have hIj : Measurable[ℱ (t - 1)] (I j) := (hWoR j hjN).1.mono (ℱ.mono hjt) le_rfl
  exact Measurable.stronglyMeasurable
    (Measurable.comp (measurable_of_finite (fun x : Fin N ↦ pop.weight x * pop.f x)) hIj)

/-- Under `IsSequentialWoRSampling`, `worStepEst pop I q t` is `ℱ t`-strongly measurable for
`t ∈ Finset.Icc 1 N`. -/
theorem worStepEst_stronglyMeasurable (hWoR : IsSequentialWoRSampling ℱ P I q)
    {t : ℕ} (ht : t ∈ Finset.Icc 1 N) :
    StronglyMeasurable[ℱ t] (worStepEst pop I q t) := by
  have heq : worStepEst pop I q t =
      fun ω ↦ worObs pop I q t ω - worRemMean pop I t ω 0 := by
    ext ω
    rw [worObs_sub_worRemMean, sub_zero]
  rw [heq]
  exact (worObs_stronglyMeasurable hWoR ht).sub
    ((worRemMean_stronglyMeasurable hWoR ht 0).mono (ℱ.mono (Nat.sub_le t 1)))

private lemma integrable_term_div_of_condExp [IsProbabilityMeasure P]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {I_step : Ω → Fin N}
    (hI : @Measurable Ω (Fin N) mΩ (Fin.instMeasurableSpace N) I_step)
    (i : Fin N) {q_step : Ω → ℝ} (hq_m : StronglyMeasurable[m] q_step)
    (hq_nn : ∀ ω, 0 ≤ q_step ω)
    (hce : P[{ω | I_step ω = i}.indicator (fun _ ↦ (1 : ℝ)) | m] =ᵐ[P] q_step)
    {c : ℝ} (hc : 0 ≤ c) :
    Integrable (fun ω ↦ {ω' | I_step ω' = i}.indicator (fun _ ↦ (1 : ℝ)) ω * (c / q_step ω)) P ∧
      (∀ s : Set Ω, MeasurableSet[m] s →
        ∫ ω in s, {ω' | I_step ω' = i}.indicator (fun _ ↦ (1 : ℝ)) ω * (c / q_step ω) ∂P =
          ∫ ω in s, (if q_step ω = 0 then 0 else c) ∂P) := by
  let F : Ω → ℝ := fun ω ↦ {ω' | I_step ω' = i}.indicator (fun _ ↦ (1 : ℝ)) ω * (c / q_step ω)
  have hI_meas : MeasurableSet[mΩ] {ω | I_step ω = i} := hI (MeasurableSet.singleton i)
  have hind_m : StronglyMeasurable[mΩ] ({ω | I_step ω = i}.indicator (fun _ ↦ (1 : ℝ))) :=
    stronglyMeasurable_const.indicator hI_meas
  have hF_m : StronglyMeasurable[mΩ] F :=
    hind_m.mul (stronglyMeasurable_const.div (hq_m.mono hm))
  have hF_nn : ∀ ω, 0 ≤ F ω := fun ω ↦ by
    refine mul_nonneg ?_ (div_nonneg hc (hq_nn ω))
    by_cases h : I_step ω = i <;> simp [h]
  let A : ℕ → Set Ω := fun n ↦ {ω | (1 : ℝ) / ((n : ℝ) + 1) ≤ q_step ω}
  have hAm (n : ℕ) : MeasurableSet[m] (A n) := measurableSet_le measurable_const hq_m.measurable
  have hind_int : Integrable ({ω | I_step ω = i}.indicator (fun _ ↦ (1 : ℝ))) P :=
    Integrable.of_bound hind_m.aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ by
      by_cases h : I_step ω = i <;> simp [h])
  have htrunc_int (n : ℕ) (s : Set Ω) (hs : MeasurableSet[m] s) :
      Integrable ((s ∩ A n).indicator F) P ∧
        ∫ ω, (s ∩ A n).indicator F ω ∂P = ∫ ω in s ∩ A n, c ∂P := by
    let g : Ω → ℝ := (s ∩ A n).indicator (fun ω ↦ c / q_step ω)
    have hgm : StronglyMeasurable[m] g :=
      (stronglyMeasurable_const.div hq_m).indicator (hs.inter (hAm n))
    have hgb : ∀ ω, ‖g ω‖ ≤ c * ((n : ℝ) + 1) := fun ω ↦ by
      by_cases hω : ω ∈ s ∩ A n
      · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        have hqpos : 0 < q_step ω := hpos.trans_le hω.2
        have hinv : (q_step ω)⁻¹ ≤ (n : ℝ) + 1 := by
          simpa using one_div_le_one_div_of_le hpos hω.2
        simp only [g, Set.indicator_of_mem hω, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg hc hqpos.le)]
        calc c / q_step ω = c * (q_step ω)⁻¹ := div_eq_mul_inv _ _
          _ ≤ c * ((n : ℝ) + 1) := mul_le_mul_of_nonneg_left hinv hc
      · simp only [g, Set.indicator_of_notMem hω, norm_zero]
        positivity
    have hprod_int :
        Integrable (fun ω ↦ g ω * {ω' | I_step ω' = i}.indicator (fun _ ↦ (1 : ℝ)) ω) P :=
      hind_int.bdd_mul (hgm.mono hm).aestronglyMeasurable (Eventually.of_forall hgb)
    have heq_ind : (s ∩ A n).indicator F =
        fun ω ↦ g ω * {ω' | I_step ω' = i}.indicator (fun _ ↦ (1 : ℝ)) ω := by
      ext ω
      by_cases hω : ω ∈ s ∩ A n
      · simp [F, g, hω, mul_comm]
      · simp [F, g, hω]
    refine ⟨heq_ind ▸ hprod_int, ?_⟩
    rw [heq_ind, ← integral_condExp hm]
    have hpull := condExp_mul_of_stronglyMeasurable_left hgm hprod_int hind_int
    have hrhs :
        (fun ω ↦
          P[fun ω' ↦ g ω' * {ω'' | I_step ω'' = i}.indicator (fun _ ↦ (1 : ℝ)) ω' | m] ω) =ᵐ[P]
          (s ∩ A n).indicator (fun _ ↦ c) := by
      filter_upwards [hpull, hce] with ω hp hc_eq
      have hp' :
          P[fun ω' ↦ g ω' * {ω'' | I_step ω'' = i}.indicator (fun _ ↦ (1 : ℝ)) ω' | m] ω =
            g ω * P[{ω' | I_step ω' = i}.indicator (fun _ ↦ (1 : ℝ)) | m] ω := hp
      rw [hp', hc_eq]
      by_cases hω : ω ∈ s ∩ A n
      · have hpos : (0 : ℝ) < q_step ω := lt_of_lt_of_le (by positivity) hω.2
        simp [g, hω, div_mul_cancel₀ _ hpos.ne']
      · simp [g, hω]
    rw [integral_congr_ae hrhs, integral_indicator (hm _ (hs.inter (hAm n)))]
  have hsup_lint {s : Set Ω} (hs : MeasurableSet[m] s) :
      ∫⁻ ω, ENNReal.ofReal (s.indicator F ω) ∂P =
        ∫⁻ ω, ENNReal.ofReal (s.indicator (fun ω' ↦ if q_step ω' = 0 then 0 else c) ω) ∂P := by
    have hpt1 : ∀ ω, ENNReal.ofReal (s.indicator F ω) =
        ⨆ n : ℕ, ENNReal.ofReal ((s ∩ A n).indicator F ω) := by
      intro ω
      by_cases hωs : ω ∈ s
      · by_cases hq0 : q_step ω = 0
        · simp [F, hωs, hq0, show ∀ n, ω ∉ s ∩ A n from fun n h ↦ by
            have : (0 : ℝ) < q_step ω := lt_of_lt_of_le (by positivity) h.2
            linarith]
        · have hqpos : 0 < q_step ω := lt_of_le_of_ne (hq_nn ω) (Ne.symm hq0)
          obtain ⟨n₀, hn₀⟩ := exists_nat_one_div_lt hqpos
          have hmem₀ : ω ∈ s ∩ A n₀ := ⟨hωs, hn₀.le⟩
          refine le_antisymm ?_ (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal ?_)
          · rw [Set.indicator_of_mem hωs, ← Set.indicator_of_mem hmem₀ F]
            exact le_iSup (fun n : ℕ ↦ ENNReal.ofReal ((s ∩ A n).indicator F ω)) n₀
          · by_cases hωn : ω ∈ s ∩ A n
            · simp [hωs, hωn]
            · simp [hωn, hωs, hF_nn ω]
      · simp [hωs]
    have hpt2 : ∀ ω, ENNReal.ofReal (s.indicator (fun ω' ↦ if q_step ω' = 0 then 0 else c) ω) =
        ⨆ n : ℕ, ENNReal.ofReal ((s ∩ A n).indicator (fun _ ↦ c) ω) := by
      intro ω
      by_cases hωs : ω ∈ s
      · by_cases hq0 : q_step ω = 0
        · simp [hωs, hq0, show ∀ n, ω ∉ s ∩ A n from fun n h ↦ by
            have : (0 : ℝ) < q_step ω := lt_of_lt_of_le (by positivity) h.2
            linarith]
        · have hqpos : 0 < q_step ω := lt_of_le_of_ne (hq_nn ω) (Ne.symm hq0)
          obtain ⟨n₀, hn₀⟩ := exists_nat_one_div_lt hqpos
          have hmem₀ : ω ∈ s ∩ A n₀ := ⟨hωs, hn₀.le⟩
          refine le_antisymm ?_ (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal ?_)
          · refine le_trans (le_of_eq (congrArg ENNReal.ofReal (by simp [hωs, hmem₀, hq0])))
              (le_iSup (fun n : ℕ ↦ ENNReal.ofReal ((s ∩ A n).indicator (fun _ ↦ c) ω)) n₀)
          · by_cases hωn : ω ∈ s ∩ A n
            · simp [hωs, hωn, hq0]
            · simp [hωn, hωs, hq0, hc]
      · simp [hωs]
    have hmeas1 (n : ℕ) :
        @Measurable Ω ENNReal mΩ _ (fun ω ↦ ENNReal.ofReal ((s ∩ A n).indicator F ω)) :=
      (hF_m.indicator (hm _ (hs.inter (hAm n)))).measurable.ennreal_ofReal
    have hmono1 : Monotone fun (n : ℕ) ω ↦ ENNReal.ofReal ((s ∩ A n).indicator F ω) := by
      intro n₁ n₂ hle ω
      refine ENNReal.ofReal_le_ofReal ?_
      have hsub : s ∩ A n₁ ⊆ s ∩ A n₂ := fun x hx ↦ ⟨hx.1, le_trans (by
        have hle' : (n₁ : ℝ) + 1 ≤ (n₂ : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hle
        exact one_div_le_one_div_of_le (by positivity) hle') hx.2⟩
      by_cases hx : ω ∈ s ∩ A n₁
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hsub hx)]
      · rw [Set.indicator_of_notMem hx]
        exact Set.indicator_nonneg (fun _ _ ↦ hF_nn _) ω
    have hmeas2 (n : ℕ) :
        @Measurable Ω ENNReal mΩ _
          (fun ω ↦ ENNReal.ofReal ((s ∩ A n).indicator (fun _ ↦ c) ω)) :=
      (stronglyMeasurable_const.indicator (hm _ (hs.inter (hAm n)))).measurable.ennreal_ofReal
    have hmono2 : Monotone fun (n : ℕ) ω ↦
        ENNReal.ofReal ((s ∩ A n).indicator (fun _ ↦ c) ω) := by
      intro n₁ n₂ hle ω
      refine ENNReal.ofReal_le_ofReal ?_
      have hsub : s ∩ A n₁ ⊆ s ∩ A n₂ := fun x hx ↦ ⟨hx.1, le_trans (by
        have hle' : (n₁ : ℝ) + 1 ≤ (n₂ : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hle
        exact one_div_le_one_div_of_le (by positivity) hle') hx.2⟩
      by_cases hx : ω ∈ s ∩ A n₁
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hsub hx)]
      · rw [Set.indicator_of_notMem hx]
        exact Set.indicator_nonneg (fun _ _ ↦ hc) ω
    rw [show (fun ω ↦ ENNReal.ofReal (s.indicator F ω)) = _ from funext hpt1,
      show (fun ω ↦ ENNReal.ofReal (s.indicator (fun ω' ↦ if q_step ω' = 0 then 0 else c) ω)) = _
        from funext hpt2,
      lintegral_iSup hmeas1 hmono1, lintegral_iSup hmeas2 hmono2]
    congr 1 with n
    obtain ⟨hint, heq⟩ := htrunc_int n s hs
    have hnn_rhs : 0 ≤ᵐ[P] (s ∩ A n).indicator (fun _ ↦ c) :=
      Eventually.of_forall fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ hc) ω
    rw [← ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ hF_nn _) ω),
      ← ofReal_integral_eq_lintegral_ofReal
        ((integrable_const c).indicator (hm _ (hs.inter (hAm n)))) hnn_rhs,
      heq, integral_indicator (hm _ (hs.inter (hAm n)))]
  have hF_int : Integrable F P := by
    refine ⟨hF_m.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hF_nn)).mpr ?_⟩
    have hl := hsup_lint MeasurableSet.univ
    simp only [Set.indicator_univ] at hl
    rw [hl]
    have hle : ∫⁻ ω, ENNReal.ofReal (if q_step ω = 0 then 0 else c) ∂P ≤
        ∫⁻ _ω, ENNReal.ofReal c ∂P := lintegral_mono fun ω ↦ by
      refine ENNReal.ofReal_le_ofReal ?_
      split_ifs <;> linarith
    refine hle.trans_lt ?_
    simp [ENNReal.ofReal_lt_top]
  refine ⟨hF_int, fun s hs ↦ ?_⟩
  have hrhs_int : Integrable (fun ω ↦ if q_step ω = 0 then 0 else c) P := by
    have hne : MeasurableSet[mΩ] {ω | q_step ω ≠ 0} :=
      (hm _ (hq_m.measurable (MeasurableSet.singleton 0))).compl
    have heq : (fun ω ↦ if q_step ω = 0 then (0 : ℝ) else c) =
        {ω | q_step ω ≠ 0}.indicator (fun _ ↦ c) := by
      ext ω
      by_cases h : q_step ω = 0 <;> simp [h]
    rw [heq]
    exact (integrable_const c).indicator hne
  have hl := congrArg ENNReal.toReal (hsup_lint hs)
  have hF_ind_nn : 0 ≤ᵐ[P] s.indicator F :=
    Eventually.of_forall fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ hF_nn _) ω
  have hr_ind_nn : 0 ≤ᵐ[P] s.indicator (fun ω ↦ if q_step ω = 0 then 0 else c) :=
    Eventually.of_forall fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ by split_ifs <;> linarith) ω
  rw [← ofReal_integral_eq_lintegral_ofReal (hF_int.indicator (hm s hs)) hF_ind_nn,
    ← ofReal_integral_eq_lintegral_ofReal (hrhs_int.indicator (hm s hs)) hr_ind_nn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hF_ind_nn),
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hr_ind_nn),
    integral_indicator (hm s hs), integral_indicator (hm s hs)] at hl
  exact hl

/-- Under `IsSequentialWoRSampling`, `worObs pop I q t` is unconditionally `P`-integrable for all
`t ∈ Finset.Icc 1 N`. -/
theorem integrable_worObs [IsProbabilityMeasure P] [NeZero N]
    (hWoR : IsSequentialWoRSampling ℱ P I q) {t : ℕ} (ht : t ∈ Finset.Icc 1 N) :
    Integrable (worObs pop I q t) P := by
  rw [worObs_eq_sum_indicator]
  refine integrable_finsetSum _ fun i _ ↦ ?_
  have hc : 0 ≤ pop.f i * pop.weight i := mul_nonneg (pop.f_mem i).1 (txWeight_nonneg pop.m_pos i)
  have hIm : @Measurable Ω (Fin N) mΩ (Fin.instMeasurableSpace N) (I t) :=
    fun _ hs ↦ ℱ.le t _ ((hWoR t ht).1 hs)
  exact (integrable_term_div_of_condExp (ℱ.le (t - 1)) hIm i ((hWoR t ht).2.1 i)
    (fun ω ↦ ((hWoR t ht).2.2.1 ω).nonneg i) ((hWoR t ht).2.2.2 i) hc).1

/-- Under `IsSequentialWoRSampling`, `worStepEst pop I q t` is unconditionally `P`-integrable for
all `t ∈ Finset.Icc 1 N`. -/
theorem integrable_worStepEst [IsProbabilityMeasure P] [NeZero N]
    (hWoR : IsSequentialWoRSampling ℱ P I q) {t : ℕ} (ht : t ∈ Finset.Icc 1 N) :
    Integrable (worStepEst pop I q t) P := by
  refine (integrable_worObs hWoR ht).add (integrable_finsetSum _ fun j hj ↦ ?_)
  have hjN : j ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hj).1,
    (Finset.mem_Ico.mp hj).2.le.trans (Finset.mem_Icc.mp ht).2⟩
  have hIj : Measurable (I j) := fun _ hs ↦ ℱ.le j _ ((hWoR j hjN).1 hs)
  have hm : StronglyMeasurable fun ω ↦ pop.weight (I j ω) * pop.f (I j ω) :=
    ((measurable_of_finite (fun x : Fin N ↦ pop.weight x * pop.f x)).comp hIj).stronglyMeasurable
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (pop.isWeightDist.nonneg _) (pop.f_mem _).1)]
  calc pop.weight (I j ω) * pop.f (I j ω)
      ≤ 1 * 1 := mul_le_mul (pop.isWeightDist.le_one _) (pop.f_mem _).2
          (pop.f_mem _).1 zero_le_one
    _ = 1 := one_mul 1

/-- **Conditional expectation of `worObs`**: under `IsSequentialWoRSampling` and the support
condition `pop.weight i * pop.f i ≠ 0 → q t ω i ≠ 0` on `remainingIndices I t ω`,
`P[worObs pop I q t | ℱ (t - 1)] =ᵐ[P] fun ω ↦ worRemMean pop I t ω pop.mStar`. -/
theorem condExp_worObs_eq [IsProbabilityMeasure P] [NeZero N]
    (hWoR : IsSequentialWoRSampling ℱ P I q) {t : ℕ} (ht : t ∈ Finset.Icc 1 N)
    (hsupp : ∀ᵐ ω ∂P, ∀ i ∈ remainingIndices I t ω, pop.weight i * pop.f i ≠ 0 → q t ω i ≠ 0) :
    P[worObs pop I q t | ℱ (t - 1)] =ᵐ[P] fun ω ↦ worRemMean pop I t ω pop.mStar := by
  let term : Fin N → Ω → ℝ := fun i ω ↦
    {ω' | I t ω' = i}.indicator (fun _ ↦ 1) ω * ((pop.f i * pop.weight i) / q t ω i)
  have heq : worObs pop I q t = ∑ i : Fin N, term i := by
    rw [worObs_eq_sum_indicator]
    ext ω
    simp [term]
  have hIm : @Measurable Ω (Fin N) mΩ (Fin.instMeasurableSpace N) (I t) :=
    fun _ hs ↦ ℱ.le t _ ((hWoR t ht).1 hs)
  have hterm_prop (i : Fin N) :
      Integrable (term i) P ∧
        P[term i | ℱ (t - 1)] =ᵐ[P] fun ω ↦ if q t ω i = 0 then 0 else pop.f i * pop.weight i := by
    have hc : 0 ≤ pop.f i * pop.weight i := mul_nonneg (pop.f_mem i).1 (txWeight_nonneg pop.m_pos i)
    obtain ⟨hint, hset⟩ := integrable_term_div_of_condExp (ℱ.le (t - 1)) hIm i
      ((hWoR t ht).2.1 i) (fun ω ↦ ((hWoR t ht).2.2.1 ω).nonneg i) ((hWoR t ht).2.2.2 i) hc
    refine ⟨hint, (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le (t - 1)) hint
      (fun s _ _ ↦ (Integrable.of_bound ?_ (pop.f i * pop.weight i)
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs]
          split_ifs
          · simpa using hc
          · rw [abs_of_nonneg hc])).integrableOn)
      (fun s hs _ ↦ (hset s hs).symm) ?_).symm⟩
    · have h0 : MeasurableSet[ℱ (t - 1)] {ω | q t ω i = 0} :=
        ((hWoR t ht).2.1 i).measurable (MeasurableSet.singleton 0)
      exact ((Measurable.stronglyMeasurable
        (measurable_const.piecewise h0 measurable_const)).mono (ℱ.le (t - 1))).aestronglyMeasurable
    · have h0 : MeasurableSet[ℱ (t - 1)] {ω | q t ω i = 0} :=
        ((hWoR t ht).2.1 i).measurable (MeasurableSet.singleton 0)
      exact (Measurable.stronglyMeasurable
        (measurable_const.piecewise h0 measurable_const)).aestronglyMeasurable
  have hce_sum : P[worObs pop I q t | ℱ (t - 1)] =ᵐ[P] ∑ i : Fin N, P[term i | ℱ (t - 1)] := by
    rw [heq]
    exact condExp_finsetSum (fun i _ ↦ (hterm_prop i).1) (ℱ (t - 1))
  filter_upwards [hce_sum, ae_all_iff.mpr (fun i ↦ (hterm_prop i).2),
    hsupp, hWoR.ae_pairwise_ne] with ω hs hterms hsuppω hpw
  rw [hs, Finset.sum_apply]
  have hinj : ∀ j₁ ∈ Finset.Ico 1 t, ∀ j₂ ∈ Finset.Ico 1 t, j₁ ≠ j₂ → I j₁ ω ≠ I j₂ ω := by
    intro j₁ hj₁ j₂ hj₂ hne
    have hjt : t ≤ N := (Finset.mem_Icc.mp ht).2
    exact hpw j₁ (Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hj₁).1,
      (Finset.mem_Ico.mp hj₁).2.le.trans hjt⟩)
      j₂ (Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hj₂).1,
      (Finset.mem_Ico.mp hj₂).2.le.trans hjt⟩) hne
  rw [worRemMean_mStar_eq_stepTrueMean pop I hinj, stepTrueMean_def]
  calc ∑ i : Fin N, P[term i | ℱ (t - 1)] ω
      = ∑ i : Fin N, if q t ω i = 0 then 0 else pop.f i * pop.weight i :=
        Finset.sum_congr rfl fun i _ ↦ hterms i
    _ = ∑ i : Fin N, if i ∈ remainingIndices I t ω then pop.weight i * pop.f i else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : i ∈ remainingIndices I t ω
        · simp only [hi, ↓reduceIte]
          split_ifs with hq0
          · by_contra hne
            have hmul_ne : pop.weight i * pop.f i ≠ 0 := fun h ↦ hne h.symm
            exact absurd hq0 (hsuppω i hi hmul_ne)
          · exact mul_comm _ _
        · have hq0 : q t ω i = 0 := ((hWoR t ht).2.2.1 ω).eq_zero_of_notMem hi
          simp [hi, hq0]
    _ = ∑ i ∈ remainingIndices I t ω, pop.weight i * pop.f i := by
        rw [← Finset.sum_filter]
        congr 1
        ext i
        simp

/-- **Unbiasedness of `worStepEst`**: under `IsSequentialWoRSampling` and the support
condition, `P[worStepEst pop I q t | ℱ (t - 1)] =ᵐ[P] fun _ ↦ pop.mStar`. -/
theorem condExp_worStepEst_eq [IsProbabilityMeasure P] [NeZero N]
    (hWoR : IsSequentialWoRSampling ℱ P I q) {t : ℕ} (ht : t ∈ Finset.Icc 1 N)
    (hsupp : ∀ᵐ ω ∂P, ∀ i ∈ remainingIndices I t ω, pop.weight i * pop.f i ≠ 0 → q t ω i ≠ 0) :
    P[worStepEst pop I q t | ℱ (t - 1)] =ᵐ[P] fun _ ↦ pop.mStar := by
  let prev : Ω → ℝ := fun ω ↦ ∑ j ∈ Finset.Ico 1 t, pop.weight (I j ω) * pop.f (I j ω)
  have hprev_m : StronglyMeasurable[ℱ (t - 1)] prev := by
    have heq : prev = fun ω ↦ 0 - worRemMean pop I t ω 0 := by
      ext ω
      simp [prev, worRemMean_def]
    rw [heq]
    exact stronglyMeasurable_const.sub (worRemMean_stronglyMeasurable hWoR ht 0)
  have hprev_int : Integrable prev P := by
    refine integrable_finsetSum _ fun j hj ↦ ?_
    have hjN : j ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hj).1,
      (Finset.mem_Ico.mp hj).2.le.trans (Finset.mem_Icc.mp ht).2⟩
    have hIj : Measurable (I j) := fun _ hs ↦ ℱ.le j _ ((hWoR j hjN).1 hs)
    refine Integrable.of_bound
      ((measurable_of_finite (fun x : Fin N ↦ pop.weight x * pop.f x)).comp
        hIj).stronglyMeasurable.aestronglyMeasurable
      1 (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (pop.isWeightDist.nonneg _) (pop.f_mem _).1)]
    exact (mul_le_mul (pop.isWeightDist.le_one _) (pop.f_mem _).2 (pop.f_mem _).1
      zero_le_one).trans_eq (one_mul 1)
  have hsplit : worStepEst pop I q t = worObs pop I q t + prev := by
    ext ω
    rfl
  rw [hsplit]
  have hadd := condExp_add (integrable_worObs (pop := pop) hWoR ht) hprev_int (ℱ (t - 1))
  have hself : P[prev | ℱ (t - 1)] = prev :=
    condExp_of_stronglyMeasurable (ℱ.le (t - 1)) hprev_m hprev_int
  filter_upwards [hadd, condExp_worObs_eq hWoR ht hsupp] with ω ha ho
  have ha' : P[worObs pop I q t + prev | ℱ (t - 1)] ω =
      P[worObs pop I q t | ℱ (t - 1)] ω + P[prev | ℱ (t - 1)] ω := ha
  rw [ha', ho, hself]
  dsimp only [prev, worRemMean_def]
  ring

end StepProcessProperties

end

end Papers.arxiv_2305_06884
