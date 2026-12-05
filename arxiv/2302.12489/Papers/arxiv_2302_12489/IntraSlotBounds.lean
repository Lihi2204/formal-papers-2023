module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chirag Ramesh Srivatsa, Chandra R. Murthy,
   "Channel State Information Based User Censoring in Irregular Repetition Slotted Aloha",
   arXiv:2302.12489 (v1), https://arxiv.org/abs/2302.12489. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_12489.IntraSlotSIC

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

/-!
# Single-User Formula, Monotonicity, Decay Bounds, and Theorem 1 Analysis

Formalization in Lean under standard Lean axioms of the single-user intra-slot decoding probability
`\theta_1`, high-threshold saturation, slot-degree antitonicity, geometric decay bounds in the
slot degree `r`, above-threshold monotonicity reversal for multi-user slots (`r \ge 2`), and
formal counterexamples to the unadjusted closed-form formula in Theorem 1 of `arXiv:2302.12489v1`.

## Main declarations

* `Papers.«arxiv-2302.12489».intraSlotDecodingProb_one`,
  `Papers.«arxiv-2302.12489».intraSlotDecodingProb_one_eq_repairedThetaFormula`,
  `Papers.«arxiv-2302.12489».intraSlotDecodingProb_one_mono`,
  `Papers.«arxiv-2302.12489».intraSlotDecodingProb_one_eq_one_of_le`,
  `Papers.«arxiv-2302.12489».repairedThetaFormula_zero`: closed-form single-user decoding
  probability `\theta_1`, monotonicity and unit saturation in `\nu`, and the uncensored `\nu = 0`
  specialization.
* `Papers.«arxiv-2302.12489».intraSlotDecodingProb_antitone`,
  `Papers.«arxiv-2302.12489».intraSlotDecodingProb_le_geom`,
  `Papers.«arxiv-2302.12489».intraSlotDecodingProb_antitone_nu_above`,
  `Papers.«arxiv-2302.12489».multiUserTheta_strictly_decreases_above_threshold`:
  degree antitonicity of `\theta_r`, geometric bound `r (1+\gamma_{\mathrm{th}})^{-(r-1)}`,
  and strict decrease of multi-user capture probability (`r \ge 2`) for
  `\nu \ge \rho_0^{-1}\gamma_{\mathrm{th}}`.
* `Papers.«arxiv-2302.12489».paperThetaFormula_two_eq`,
  `Papers.«arxiv-2302.12489».paperThetaFormula_lt_intraSlotDecodingProb`,
  `Papers.«arxiv-2302.12489».erratum_thm_thetar_counterexample`: exact factor-of-2 discrepancy at
  `r = 2`, general strict undercounting of `paperThetaFormula` for `2 \le r`, and an explicit
  compiling counterexample at `(r, \rho_0, \gamma_{\mathrm{th}}, \nu) = (2, 1, 1, 0)`.

## Source correspondence

From `UserCSISelfCensoringIRSAArxiv.tex`
(`arXiv:2302.12489v1`):

* Section III, Theorem 1 (Eq. (7)), Remark (line 291), and Section III-A (line 337):
  `intraSlotDecodingProb_one`, `intraSlotDecodingProb_one_mono`,
  `intraSlotDecodingProb_one_eq_one_of_le`, `repairedThetaFormula_zero`,
  `intraSlotDecodingProb_antitone`, `intraSlotDecodingProb_le_geom`.

## Formalization notes

In Theorem 1 and Appendix A of `arXiv:2302.12489v1`, omitting the ordered chain multiplicity
`(r - 1)! / (r - k)!` yields `paperThetaFormula r \rho_0 \gamma_{\mathrm{th}} \nu <`
`intraSlotDecodingProb r \rho_0 \gamma_{\mathrm{th}} \nu`
for every `2 \le r`, `0 < \rho_0`, `1 \le \gamma_{\mathrm{th}}`, and
`0 \le \nu \le \rho_0^{-1}\gamma_{\mathrm{th}}` (`erratum_thm_thetar_counterexample`). Moreover,
for `2 \le r` and `1 < \gamma_{\mathrm{th}}`, `\theta_r(\nu)` strictly decreases as `\nu` increases
above `\rho_0^{-1}\gamma_{\mathrm{th}}` (`multiUserTheta_strictly_decreases_above_threshold`), so
multi-user capture probabilities are not invariant under increasing `\nu` at fixed active load.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal BigOperators

namespace Papers.arxiv_2302_12489

/-! ### Single-user slot (`r = 1`) and uncensored specialization -/

/-- Closed-form single-user intra-slot decoding probability `\theta_1` for `0 < \rho_0` and
`0 \le \nu`: `\theta_1` equals `\exp(\nu - \rho_0^{-1}\gamma_{\mathrm{th}})` when
`\nu \le \rho_0^{-1}\gamma_{\mathrm{th}}`, and `1` otherwise. -/
theorem intraSlotDecodingProb_one {ρ₀ : ℝ} (hρ : 0 < ρ₀) (γ_th : ℝ) {ν : ℝ} (hν : 0 ≤ ν) :
    intraSlotDecodingProb 1 ρ₀ γ_th ν =
      if ν ≤ ρ₀⁻¹ * γ_th then Real.exp (ν - ρ₀⁻¹ * γ_th) else 1 := by
  have hprob : IsProbabilityMeasure (truncExpMeasure ν) :=
    isProbabilityMeasure_truncExpMeasure ν
  let ev : (Fin 1 → ℝ) → ℝ := fun h ↦ h ⟨0, Nat.zero_lt_one⟩
  have hmp : MeasurePreserving ev
      (Measure.pi fun _ : Fin 1 ↦ truncExpMeasure ν) (truncExpMeasure ν) :=
    MeasureTheory.measurePreserving_eval (fun _ : Fin 1 ↦ truncExpMeasure ν) ⟨0, Nat.zero_lt_one⟩
  have hsinr : ∀ h' : Fin 1 → ℝ,
      intraSlotSINR ρ₀ h' Finset.univ ⟨0, Nat.zero_lt_one⟩ =
        h' ⟨0, Nat.zero_lt_one⟩ / ρ₀⁻¹ := by
    intro h'
    have herase : (Finset.univ : Finset (Fin 1)).erase ⟨0, Nat.zero_lt_one⟩ = ∅ := by
      ext i; fin_cases i; simp
    rw [intraSlotSINR_def, herase, Finset.sum_empty, add_zero]
  have hpre : {h : Fin 1 → ℝ | ∃ hr : 0 < 1, ⟨0, hr⟩ ∈ intraSlotDecodedSet ρ₀ γ_th h} =
      ev ⁻¹' Set.Ici (ρ₀⁻¹ * γ_th) := by
    ext h
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ici, ev, intraSlotDecodedSet_def,
      Function.iterate_one, Finset.mem_sdiff, Finset.mem_univ, true_and, intraSlotStep_def,
      Finset.mem_filter, not_not, hsinr h, le_div_iff₀ (inv_pos.mpr hρ), mul_comm]
    exact ⟨fun ⟨_, hle⟩ ↦ hle, fun hle ↦ ⟨Nat.zero_lt_one, hle⟩⟩
  rw [intraSlotDecodingProb_def, hpre, measureReal_def,
    hmp.measure_preimage measurableSet_Ici.nullMeasurableSet, ← measureReal_def,
    truncExpMeasure_Ici hν (ρ₀⁻¹ * γ_th)]
  split_ifs with h1 h2 h2
  · have heq : ν = ρ₀⁻¹ * γ_th := le_antisymm h2 h1
    simp [heq]
  · rfl
  · rfl
  · exact False.elim (h1 (le_of_not_ge h2))

/-- For `0 < \rho_0` and `0 \le \nu \le \rho_0^{-1}\gamma_{\mathrm{th}}`, `intraSlotDecodingProb 1`
agrees with `repairedThetaFormula 1`. -/
theorem intraSlotDecodingProb_one_eq_repairedThetaFormula {ρ₀ : ℝ} (hρ : 0 < ρ₀) (γ_th : ℝ)
    {ν : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ ρ₀⁻¹ * γ_th) :
    intraSlotDecodingProb 1 ρ₀ γ_th ν = repairedThetaFormula 1 ρ₀ γ_th ν := by
  rw [intraSlotDecodingProb_one hρ γ_th hν0, ite_eq_left hν1, repairedThetaFormula_def]
  simp [thetaBar_def]

/-- The single-user intra-slot decoding probability `\theta_1(\nu)` is monotone nondecreasing in
`0 \le \nu`. -/
theorem intraSlotDecodingProb_one_mono {ρ₀ : ℝ} (hρ : 0 < ρ₀) (γ_th : ℝ)
    {ν₁ ν₂ : ℝ} (hν₁ : 0 ≤ ν₁) (hν : ν₁ ≤ ν₂) :
    intraSlotDecodingProb 1 ρ₀ γ_th ν₁ ≤ intraSlotDecodingProb 1 ρ₀ γ_th ν₂ := by
  rw [intraSlotDecodingProb_one hρ γ_th hν₁, intraSlotDecodingProb_one hρ γ_th (hν₁.trans hν)]
  split_ifs with h1 h2 h2
  · exact Real.exp_le_exp.mpr (by linarith)
  · exact Real.exp_le_one_iff.mpr (by linarith)
  · exact False.elim (h1 (hν.trans h2))
  · exact le_rfl

/-- Above the single-user channel threshold `\rho_0^{-1}\gamma_{\mathrm{th}} \le \nu`, the
single-user intra-slot decoding probability `\theta_1(\nu)` equals `1`. -/
theorem intraSlotDecodingProb_one_eq_one_of_le {ρ₀ : ℝ} (hρ : 0 < ρ₀) {γ_th ν : ℝ}
    (hν : 0 ≤ ν) (hle : ρ₀⁻¹ * γ_th ≤ ν) :
    intraSlotDecodingProb 1 ρ₀ γ_th ν = 1 := by
  rw [intraSlotDecodingProb_one hρ γ_th hν]
  split_ifs with h1
  · have heq : ν = ρ₀⁻¹ * γ_th := le_antisymm h1 hle
    simp [heq]
  · rfl

/-- Uncensored (`\nu = 0`) specialization of `repairedThetaFormula`. -/
theorem repairedThetaFormula_zero (r : ℕ) (ρ₀ γ_th : ℝ) :
    repairedThetaFormula r ρ₀ γ_th 0 =
      ∑ k ∈ Finset.Icc 1 r,
        ((Nat.factorial (r - 1) : ℝ) / (Nat.factorial (r - k) : ℝ)) *
          Real.exp (-ρ₀⁻¹ * (thetaBar γ_th k - 1)) /
          (thetaBar γ_th k) ^ ((r : ℝ) - ((k : ℝ) + 1) / 2) := by
  rw [repairedThetaFormula_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp

/-! ### Measurability and slot-degree antitonicity -/

private lemma ae_nonneg_pi_truncExp {r : ℕ} {ν : ℝ} (hν : 0 ≤ ν) :
    ∀ᵐ h : Fin r → ℝ ∂(Measure.pi fun _ : Fin r ↦ truncExpMeasure ν),
      ∀ i : Fin r, 0 ≤ h i := by
  have hprob : IsProbabilityMeasure (truncExpMeasure ν) :=
    isProbabilityMeasure_truncExpMeasure ν
  rw [ae_all_iff]
  intro i
  have hcoord : ∀ᵐ x ∂(truncExpMeasure ν), 0 ≤ x := by
    have h1 := truncExpMeasure_Ici hν 0
    rw [ite_eq_left hν, measureReal_def] at h1
    have hmeas1 : truncExpMeasure ν (Set.Ici 0) = 1 := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), h1, ENNReal.ofReal_one]
    have hnull : truncExpMeasure ν {a : ℝ | ¬ (0 ≤ a)} = 0 := by
      have heq : {a : ℝ | ¬ (0 ≤ a)} = (Set.Ici 0)ᶜ := by ext; simp
      rw [heq, measure_compl measurableSet_Ici (measure_ne_top _ _), measure_univ, hmeas1,
        tsub_self]
    exact ae_iff.mpr hnull
  exact (MeasureTheory.measurePreserving_eval
    (fun _ : Fin r ↦ truncExpMeasure ν) i).quasiMeasurePreserving.ae hcoord

private lemma ae_nonneg_pi_exp {r : ℕ} :
    ∀ᵐ e : Fin r → ℝ ∂(Measure.pi fun _ : Fin r ↦ ProbabilityTheory.expMeasure 1),
      ∀ i : Fin r, 0 ≤ e i := by
  have hprob : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  rw [ae_all_iff]
  intro i
  exact (MeasureTheory.measurePreserving_eval
    (fun _ : Fin r ↦ ProbabilityTheory.expMeasure 1) i).quasiMeasurePreserving.ae
    ((TauCeti.Probability.ae_pos_expMeasure 1).mono fun _ h ↦ h.le)

private lemma measure_inter_of_ae {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (A B : Set α) (hB : ∀ᵐ x ∂μ, x ∈ B) :
    μ (A ∩ B) = μ A := by
  refine le_antisymm (measure_mono Set.inter_subset_left) ?_
  have hsub : A ⊆ (A ∩ B) ∪ Bᶜ := by
    intro x hx
    by_cases hxB : x ∈ B
    · exact Or.inl ⟨hx, hxB⟩
    · exact Or.inr hxB
  have hnull : μ Bᶜ = 0 := ae_iff.mp hB
  calc
    μ A ≤ μ ((A ∩ B) ∪ Bᶜ) := measure_mono hsub
    _ ≤ μ (A ∩ B) + μ Bᶜ := measure_union_le _ _
    _ = μ (A ∩ B) := by rw [hnull, add_zero]

private lemma measurable_intraSlotSINR {r : ℕ} (ρ₀ : ℝ) (S : Finset (Fin r)) (m : Fin r) :
    Measurable (fun h : Fin r → ℝ ↦ intraSlotSINR ρ₀ h S m) := by
  simp_rw [intraSlotSINR_def]
  exact (measurable_pi_apply m).div
    (measurable_const.add (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i))

private lemma measurableSet_intraSlotStep_eq {r : ℕ} (ρ₀ γ_th : ℝ) (U T : Finset (Fin r)) :
    MeasurableSet {h : Fin r → ℝ | intraSlotStep ρ₀ γ_th h U = T} := by
  have heq : {h : Fin r → ℝ | intraSlotStep ρ₀ γ_th h U = T} =
      ⋂ m : Fin r,
        if m ∈ T then {h : Fin r → ℝ | m ∈ U ∧ ¬ (γ_th ≤ intraSlotSINR ρ₀ h U m)}
        else {h : Fin r → ℝ | ¬ (m ∈ U ∧ ¬ (γ_th ≤ intraSlotSINR ρ₀ h U m))} := by
    ext h
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.ext_iff, intraSlotStep_def,
      Finset.mem_filter]
    refine forall_congr' fun m ↦ ?_
    split_ifs with hmT
    · simp [hmT]
    · simp [hmT]
  rw [heq]
  refine MeasurableSet.iInter fun m ↦ ?_
  have hmeas_m : MeasurableSet {h : Fin r → ℝ | m ∈ U ∧ ¬ (γ_th ≤ intraSlotSINR ρ₀ h U m)} := by
    by_cases hmU : m ∈ U
    · simp only [hmU, true_and]
      exact (measurableSet_le measurable_const (measurable_intraSlotSINR ρ₀ U m)).compl
    · simp [hmU]
  split_ifs
  · exact hmeas_m
  · exact hmeas_m.compl

private lemma measurableSet_iterate_intraSlotStep_eq {r : ℕ} (ρ₀ γ_th : ℝ) :
    ∀ (n : ℕ) (S T : Finset (Fin r)),
      MeasurableSet {h : Fin r → ℝ | (intraSlotStep ρ₀ γ_th h)^[n] S = T}
  | 0, S, T => by
    by_cases hST : S = T <;> simp [hST]
  | n + 1, S, T => by
    have heq : {h : Fin r → ℝ | (intraSlotStep ρ₀ γ_th h)^[n + 1] S = T} =
        ⋃ U : Finset (Fin r),
          {h : Fin r → ℝ | (intraSlotStep ρ₀ γ_th h)^[n] S = U} ∩
            {h : Fin r → ℝ | intraSlotStep ρ₀ γ_th h U = T} := by
      ext h
      simp only [Function.iterate_succ_apply', Set.mem_ofPred_eq, Set.mem_iUnion,
        Set.mem_inter_iff]
      exact ⟨fun hT ↦ ⟨_, rfl, hT⟩, fun ⟨U, hU, hT⟩ ↦ hU ▸ hT⟩
    rw [heq]
    exact MeasurableSet.iUnion fun U ↦
      (measurableSet_iterate_intraSlotStep_eq ρ₀ γ_th n S U).inter
        (measurableSet_intraSlotStep_eq ρ₀ γ_th U T)

private lemma measurableSet_mem_intraSlotDecodedSet {r : ℕ} (ρ₀ γ_th : ℝ) (m₀ : Fin r) :
    MeasurableSet {h : Fin r → ℝ | m₀ ∈ intraSlotDecodedSet ρ₀ γ_th h} := by
  have heq : {h : Fin r → ℝ | m₀ ∈ intraSlotDecodedSet ρ₀ γ_th h} =
      ⋃ T ∈ (Finset.univ.filter fun T : Finset (Fin r) ↦ m₀ ∉ T),
        {h : Fin r → ℝ | (intraSlotStep ρ₀ γ_th h)^[r] Finset.univ = T} := by
    ext h
    simp only [Set.mem_ofPred_eq, intraSlotDecodedSet_def, Finset.mem_sdiff, Finset.mem_univ,
      true_and, Set.mem_iUnion, Finset.mem_filter, exists_prop]
    exact ⟨fun hm₀ ↦ ⟨_, hm₀, rfl⟩, fun ⟨T, hm₀, hT⟩ ↦ hT ▸ hm₀⟩
  rw [heq]
  exact Finset.measurableSet_biUnion _ fun T _ ↦
    measurableSet_iterate_intraSlotStep_eq ρ₀ γ_th r Finset.univ T

private lemma decodedSet_dropLast {r : ℕ} (hr : 0 < r) {ρ₀ γ_th : ℝ}
    (hρ : 0 < ρ₀) (hγ : 1 ≤ γ_th) {h : Fin (r + 1) → ℝ} (hh : ∀ i, 0 ≤ h i)
    (h0 : ⟨0, Nat.succ_pos r⟩ ∈ intraSlotDecodedSet ρ₀ γ_th h) :
    ⟨0, hr⟩ ∈ intraSlotDecodedSet ρ₀ γ_th (fun i : Fin r ↦ h i.castSucc) := by
  let h' : Fin r → ℝ := fun i ↦ h i.castSucc
  have hh' : ∀ i : Fin r, 0 ≤ h' i := fun i ↦ hh i.castSucc
  obtain ⟨k, hk, u, huk, hu⟩ := exists_chain_of_mem_decodedSet hρ hγ hh h0
  rw [isDecodingChain_def] at hu
  by_cases hlast : ∃ j₀ : Fin (k + 1), u j₀ = Fin.last r
  · obtain ⟨j₀, hj₀⟩ := hlast
    have hj₀_ne : j₀ ≠ ⟨k, Nat.lt_succ_self k⟩ := by
      rintro rfl
      have hval := congrArg Fin.val (hj₀.symm.trans huk)
      simp at hval
      omega
    rcases k with _ | k'
    · exact False.elim (hj₀_ne (Fin.ext (Fin.val_eq_zero j₀)))
    have hj₀_lt : j₀.val < k' + 1 := by
      have hle := Nat.le_of_lt_succ j₀.isLt
      have hne : j₀.val ≠ k' + 1 := fun heq ↦ hj₀_ne (Fin.ext heq)
      omega
    have hk'_lt : k' < r := by omega
    have hnot_last : ∀ j : Fin (k' + 1), u (j₀.succAbove j) ≠ Fin.last r := by
      intro j heq
      exact Fin.succAbove_ne j₀ j (u.injective (heq.trans hj₀.symm))
    let u' : Fin (k' + 1) ↪ Fin r :=
      { toFun := fun j ↦
          ⟨(u (j₀.succAbove j)).val, by
            have hlt := (u (j₀.succAbove j)).isLt
            have hne : (u (j₀.succAbove j)).val ≠ r := fun heq ↦ hnot_last j (Fin.ext heq)
            omega⟩
        inj' := fun a b hab ↦
          Fin.succAbove_right_injective (u.injective (Fin.ext (Fin.mk.inj hab))) }
    have hu'_cast : ∀ j : Fin (k' + 1), (u' j).castSucc = u (j₀.succAbove j) :=
      fun j ↦ Fin.ext rfl
    have hu'_last : u' ⟨k', Nat.lt_succ_self k'⟩ = ⟨0, hr⟩ := by
      have hlt_cast : j₀ < (⟨k', Nat.lt_succ_self k'⟩ : Fin (k' + 1)).succ :=
        Fin.lt_def.mpr hj₀_lt
      have hsucc_eq : j₀.succAbove ⟨k', Nat.lt_succ_self k'⟩ =
          (⟨k', Nat.lt_succ_self k'⟩ : Fin (k' + 1)).succ :=
        Fin.succAbove_of_lt_succ j₀ ⟨k', Nat.lt_succ_self k'⟩ hlt_cast
      have hval : (u' ⟨k', Nat.lt_succ_self k'⟩).val = 0 :=
        congrArg Fin.val ((congrArg u hsucc_eq).trans huk)
      exact Fin.ext hval
    rw [← hu'_last]
    refine mem_decodedSet_of_isDecodingChain hρ hγ hh' (by omega) u' ?_
    rw [isDecodingChain_def]
    intro j
    let j' : Fin (k' + 2) := j₀.succAbove j
    have hsub :
        (Finset.univ \ (Finset.univ.filter (· ≤ j)).image u').image Fin.castSucc ⊆
          Finset.univ \ (Finset.univ.filter (· ≤ j')).image u := by
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, Finset.mem_filter,
        true_and, not_exists, not_and] at hi ⊢
      intro b hbj' hbu
      have hbj₀ : b ≠ j₀ := by
        rintro rfl
        rw [hj₀] at hbu
        have hlt := i.isLt
        have hval' := congrArg Fin.val hbu
        simp at hval'
        omega
      obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hbj₀
      have haj : a ≤ j := (Fin.strictMono_succAbove j₀).le_iff_le.mp hbj'
      have hua : u' a = i := Fin.castSucc_injective r ((hu'_cast a).trans hbu)
      exact hi a haj hua
    have hsum :
        ∑ i ∈ Finset.univ \ (Finset.univ.filter (· ≤ j)).image u', h' i ≤
          ∑ x ∈ Finset.univ \ (Finset.univ.filter (· ≤ j')).image u, h x := by
      have himg :
          ∑ i ∈ Finset.univ \ (Finset.univ.filter (· ≤ j)).image u', h' i =
            ∑ x ∈ (Finset.univ \ (Finset.univ.filter (· ≤ j)).image u').image Fin.castSucc,
              h x := by
        rw [Finset.sum_image]
        intro a _ b _ hab
        exact Fin.castSucc_injective r hab
      rw [himg]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ ↦ hh x)
    have hchain := hu j'
    have hval_eq : h' (u' j) = h (u j') := congrArg h (hu'_cast j)
    have hadd : ρ₀⁻¹ + ∑ i ∈ Finset.univ \ (Finset.univ.filter (· ≤ j)).image u', h' i ≤
        ρ₀⁻¹ + ∑ x ∈ Finset.univ \ (Finset.univ.filter (· ≤ j')).image u, h x :=
      add_le_add le_rfl hsum
    rw [hval_eq]
    exact (mul_le_mul_of_nonneg_left hadd (by linarith)).trans hchain
  · push Not at hlast
    have hlt_r : ∀ j : Fin (k + 1), (u j).val < r := by
      intro j
      have hle := Nat.le_of_lt_succ (u j).isLt
      have hne : (u j).val ≠ r := fun heq ↦ hlast j (Fin.ext heq)
      omega
    let u' : Fin (k + 1) ↪ Fin r :=
      { toFun := fun j ↦ ⟨(u j).val, hlt_r j⟩
        inj' := fun a b hab ↦ u.injective (Fin.ext (Fin.mk.inj hab)) }
    have hk_le : k + 1 ≤ r := by
      simpa using Fintype.card_le_of_embedding u'
    have hu'_last : u' ⟨k, Nat.lt_succ_self k⟩ = ⟨0, hr⟩ := by
      have hval : (u' ⟨k, Nat.lt_succ_self k⟩).val = 0 := congrArg Fin.val huk
      exact Fin.ext hval
    rw [← hu'_last]
    refine mem_decodedSet_of_isDecodingChain hρ hγ hh' hk_le u' ?_
    rw [isDecodingChain_def]
    intro j
    have hsub :
        (Finset.univ \ (Finset.univ.filter (· ≤ j)).image u').image Fin.castSucc ⊆
          Finset.univ \ (Finset.univ.filter (· ≤ j)).image u := by
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, Finset.mem_filter,
        true_and, not_exists, not_and] at hi ⊢
      intro a haj hau
      have hua : u' a = i := by
        apply Fin.castSucc_injective r
        have heq : (u' a).castSucc = u a := Fin.ext rfl
        rw [heq, hau]
      exact hi a haj hua
    have hsum :
        ∑ i ∈ Finset.univ \ (Finset.univ.filter (· ≤ j)).image u', h' i ≤
          ∑ x ∈ Finset.univ \ (Finset.univ.filter (· ≤ j)).image u, h x := by
      have himg :
          ∑ i ∈ Finset.univ \ (Finset.univ.filter (· ≤ j)).image u', h' i =
            ∑ x ∈ (Finset.univ \ (Finset.univ.filter (· ≤ j)).image u').image Fin.castSucc,
              h x := by
        rw [Finset.sum_image]
        intro a _ b _ hab
        exact Fin.castSucc_injective r hab
      rw [himg]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ ↦ hh x)
    have hchain := hu j
    have hval_eq : h' (u' j) = h (u j) := congrArg h (Fin.ext rfl)
    have hadd : ρ₀⁻¹ + ∑ i ∈ Finset.univ \ (Finset.univ.filter (· ≤ j)).image u', h' i ≤
        ρ₀⁻¹ + ∑ x ∈ Finset.univ \ (Finset.univ.filter (· ≤ j)).image u, h x :=
      add_le_add le_rfl hsum
    rw [hval_eq]
    exact (mul_le_mul_of_nonneg_left hadd (by linarith)).trans hchain

private lemma intraSlotDecodingProb_succ_le {r : ℕ} (hr : 0 < r) {ρ₀ γ_th ν : ℝ}
    (hρ : 0 < ρ₀) (hγ : 1 ≤ γ_th) (hν : 0 ≤ ν) :
    intraSlotDecodingProb (r + 1) ρ₀ γ_th ν ≤ intraSlotDecodingProb r ρ₀ γ_th ν := by
  have hprob : IsProbabilityMeasure (truncExpMeasure ν) :=
    isProbabilityMeasure_truncExpMeasure ν
  let μπ1 := Measure.pi fun _ : Fin (r + 1) ↦ truncExpMeasure ν
  let μπ := Measure.pi fun _ : Fin r ↦ truncExpMeasure ν
  let drop : (Fin (r + 1) → ℝ) → (Fin r → ℝ) := fun h i ↦ h i.castSucc
  have hdrop_mp : MeasurePreserving drop μπ1 μπ := by
    let eLast := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) ↦ ℝ) (Fin.last r)
    have h1 : MeasurePreserving eLast μπ1 ((truncExpMeasure ν).prod μπ) :=
      MeasureTheory.measurePreserving_piFinSuccAbove
        (fun _ : Fin (r + 1) ↦ truncExpMeasure ν) (Fin.last r)
    have h2 : MeasurePreserving Prod.snd ((truncExpMeasure ν).prod μπ) μπ :=
      MeasureTheory.measurePreserving_snd
    have heq : Prod.snd ∘ eLast = drop := by
      funext h i
      change (eLast h).2 i = h i.castSucc
      simp [eLast, MeasurableEquiv.piFinSuccAbove, Fin.init_def]
    simpa [heq] using h2.comp h1
  let A : Set (Fin r → ℝ) := {h' | ⟨0, hr⟩ ∈ intraSlotDecodedSet ρ₀ γ_th h'}
  have hA_meas : MeasurableSet A :=
    measurableSet_mem_intraSlotDecodedSet ρ₀ γ_th ⟨0, hr⟩
  have hsub :
      {h : Fin (r + 1) → ℝ | ∃ hr' : 0 < r + 1, ⟨0, hr'⟩ ∈ intraSlotDecodedSet ρ₀ γ_th h} ∩
        {h : Fin (r + 1) → ℝ | ∀ i, 0 ≤ h i} ⊆ drop ⁻¹' A := by
    rintro h ⟨⟨_, h0⟩, hh⟩
    exact decodedSet_dropLast hr hρ hγ hh h0
  have hmeas_inter :
      μπ1.real {h : Fin (r + 1) → ℝ | ∃ hr' : 0 < r + 1,
          ⟨0, hr'⟩ ∈ intraSlotDecodedSet ρ₀ γ_th h} =
        μπ1.real ({h : Fin (r + 1) → ℝ | ∃ hr' : 0 < r + 1,
          ⟨0, hr'⟩ ∈ intraSlotDecodedSet ρ₀ γ_th h} ∩
          {h : Fin (r + 1) → ℝ | ∀ i, 0 ≤ h i}) := by
    rw [measureReal_def, measureReal_def]
    congr 1
    exact (measure_inter_of_ae μπ1 _ _ (ae_nonneg_pi_truncExp hν)).symm
  have hr_eq :
      {h' : Fin r → ℝ | ∃ hr' : 0 < r, ⟨0, hr'⟩ ∈ intraSlotDecodedSet ρ₀ γ_th h'} = A := by
    ext h'
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hr, h⟩⟩
  rw [intraSlotDecodingProb_def, intraSlotDecodingProb_def, hr_eq, hmeas_inter, measureReal_def,
    measureReal_def, ← hdrop_mp.measure_preimage hA_meas.nullMeasurableSet]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)

/-- Slot-degree antitonicity: for `1 \le r_1 \le r_2`, `0 < \rho_0`, `1 \le \gamma_{\mathrm{th}}`,
and `0 \le \nu`, the intra-slot decoding probability `\theta_{r_2}(\nu) \le \theta_{r_1}(\nu)`. -/
theorem intraSlotDecodingProb_antitone {ρ₀ γ_th ν : ℝ} (hρ : 0 < ρ₀) (hγ : 1 ≤ γ_th)
    (hν : 0 ≤ ν) {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (hr : r₁ ≤ r₂) :
    intraSlotDecodingProb r₂ ρ₀ γ_th ν ≤ intraSlotDecodingProb r₁ ρ₀ γ_th ν := by
  induction r₂, hr using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    exact (intraSlotDecodingProb_succ_le (hr₁.trans hk) hρ hγ hν).trans ih

/-! ### High-threshold monotonicity reversal and geometric decay bound -/

/-- Above the single-user threshold `\rho_0^{-1}\gamma_{\mathrm{th}} \le \nu_1 \le \nu_2`,
`intraSlotDecodingProb r \rho_0 \gamma_{\mathrm{th}} \nu` is antitone in `\nu`. -/
theorem intraSlotDecodingProb_antitone_nu_above {r : ℕ} (hr : 1 ≤ r) {ρ₀ γ_th ν₁ ν₂ : ℝ}
    (hρ : 0 < ρ₀) (hγ : 1 ≤ γ_th) (hν₁ : ρ₀⁻¹ * γ_th ≤ ν₁) (hν : ν₁ ≤ ν₂) :
    intraSlotDecodingProb r ρ₀ γ_th ν₂ ≤ intraSlotDecodingProb r ρ₀ γ_th ν₁ := by
  have hprob : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  have h01 : 0 ≤ ν₁ := (mul_nonneg (inv_nonneg.mpr hρ.le) (by linarith)).trans hν₁
  have h02 : 0 ≤ ν₂ := h01.trans hν
  let μ := Measure.pi fun _ : Fin r ↦ ProbabilityTheory.expMeasure 1
  have hpi : ∀ ν : ℝ, 0 ≤ ν →
      (Measure.pi fun _ : Fin r ↦ truncExpMeasure ν) = μ.map (fun e i ↦ ν + e i) := by
    intro ν hν0
    simp_rw [truncExpMeasure_eq_map_add hν0]
    exact (Measure.pi_map_pi fun _ : Fin r ↦ by fun_prop).symm
  let E : Set (Fin r → ℝ) := {h | ⟨0, hr⟩ ∈ intraSlotDecodedSet ρ₀ γ_th h}
  have hE_meas : MeasurableSet E := measurableSet_mem_intraSlotDecodedSet ρ₀ γ_th ⟨0, hr⟩
  let P : Set (Fin r → ℝ) := {e : Fin r → ℝ | ∀ i : Fin r, 0 ≤ e i}
  have hprob_eq : ∀ ν : ℝ, 0 ≤ ν →
      intraSlotDecodingProb r ρ₀ γ_th ν =
        μ.real ((fun (e : Fin r → ℝ) (i : Fin r) ↦ ν + e i) ⁻¹' E ∩ P) := by
    intro ν hν0
    have hE' : {h : Fin r → ℝ | ∃ hr' : 0 < r, ⟨0, hr'⟩ ∈ intraSlotDecodedSet ρ₀ γ_th h} = E := by
      ext h; exact ⟨fun ⟨_, h'⟩ ↦ h', fun h' ↦ ⟨hr, h'⟩⟩
    have hmap_meas : Measurable (fun (e : Fin r → ℝ) (i : Fin r) ↦ ν + e i) :=
      measurable_pi_iff.mpr fun i ↦ by fun_prop
    rw [intraSlotDecodingProb_def, hE', measureReal_def, hpi ν hν0,
      Measure.map_apply hmap_meas hE_meas, ← measure_inter_of_ae μ _ P (@ae_nonneg_pi_exp r),
      ← measureReal_def]
  have hsub :
      (fun (e : Fin r → ℝ) (i : Fin r) ↦ ν₂ + e i) ⁻¹' E ∩ P ⊆
        (fun (e : Fin r → ℝ) (i : Fin r) ↦ ν₁ + e i) ⁻¹' E ∩ P := by
    rintro e ⟨he2, he0⟩
    refine ⟨?_, he0⟩
    have hh2 : ∀ i : Fin r, 0 ≤ ν₂ + e i := fun i ↦ add_nonneg h02 (he0 i)
    have hh1 : ∀ i : Fin r, 0 ≤ ν₁ + e i := fun i ↦ add_nonneg h01 (he0 i)
    obtain ⟨k, hk, u, huk, hu⟩ := exists_chain_of_mem_decodedSet hρ hγ hh2 he2
    change ⟨0, hr⟩ ∈ intraSlotDecodedSet ρ₀ γ_th (fun i ↦ ν₁ + e i)
    rw [← huk]
    refine mem_decodedSet_of_isDecodingChain hρ hγ hh1 hk u ?_
    rw [isDecodingChain_def] at hu ⊢
    intro j
    let S := Finset.univ \ (Finset.univ.filter (· ≤ j)).image u
    have hchain := hu j
    have hsum1 : ∑ i ∈ S, (ν₁ + e i) = (S.card : ℝ) * ν₁ + ∑ i ∈ S, e i := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have hsum2 : ∑ i ∈ S, (ν₂ + e i) = (S.card : ℝ) * ν₂ + ∑ i ∈ S, e i := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    change γ_th * (ρ₀⁻¹ + ∑ i ∈ S, (ν₁ + e i)) ≤ ν₁ + e (u j)
    change γ_th * (ρ₀⁻¹ + ∑ i ∈ S, (ν₂ + e i)) ≤ ν₂ + e (u j) at hchain
    rw [hsum1]
    rw [hsum2] at hchain
    rcases Nat.eq_zero_or_pos S.card with hcard0 | hcard_pos
    · have hS0 : S = ∅ := Finset.card_eq_zero.mp hcard0
      have hcard_r : (S.card : ℝ) = 0 := by simp [hcard0]
      have hsum0 : ∑ i ∈ S, e i = 0 := by rw [hS0, Finset.sum_empty]
      rw [hcard_r, zero_mul, hsum0, add_zero] at hchain ⊢
      have h1 : γ_th * ρ₀⁻¹ ≤ ν₁ := by linarith
      linarith [he0 (u j)]
    · have hcard_ge : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hcard_pos
      have hcoeff : 0 ≤ (S.card : ℝ) * γ_th - 1 := by nlinarith
      nlinarith
  rw [hprob_eq ν₂ h02, hprob_eq ν₁ h01, measureReal_def, measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)

private lemma expMeasure_one_Ioo_pos {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    0 < (ProbabilityTheory.expMeasure 1) (Set.Ioo a b) := by
  have hsub : Set.Ioi a ⊆ Set.Ioo a b ∪ Set.Ici b := by
    intro x hx
    rcases lt_or_ge x b with hxb | hbx
    · exact Or.inl ⟨hx, hxb⟩
    · exact Or.inr hbx
  have hnull : NullSingletonClass (ProbabilityTheory.expMeasure 1) :=
    TauCeti.Probability.nullSingletonClass_expMeasure 1
  have hIci_b : (ProbabilityTheory.expMeasure 1) (Set.Ici b) =
      (ProbabilityTheory.expMeasure 1) (Set.Ioi b) := by
    refine le_antisymm ?_ (measure_mono Set.Ioi_subset_Ici_self)
    have hsub_b : Set.Ici b ⊆ ({b} : Set ℝ) ∪ Set.Ioi b := by
      intro x hx
      rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr hlt
    calc
      (ProbabilityTheory.expMeasure 1) (Set.Ici b)
        ≤ (ProbabilityTheory.expMeasure 1) (({b} : Set ℝ) ∪ Set.Ioi b) := measure_mono hsub_b
      _ ≤ (ProbabilityTheory.expMeasure 1) {b} +
            (ProbabilityTheory.expMeasure 1) (Set.Ioi b) := measure_union_le _ _
      _ = (ProbabilityTheory.expMeasure 1) (Set.Ioi b) := by
          rw [measure_singleton b, zero_add]
  have hle : (ProbabilityTheory.expMeasure 1) (Set.Ioi a) ≤
      (ProbabilityTheory.expMeasure 1) (Set.Ioo a b) +
        (ProbabilityTheory.expMeasure 1) (Set.Ici b) :=
    (measure_mono hsub).trans (measure_union_le _ _)
  rw [hIci_b, TauCeti.Probability.measure_Ioi_expMeasure one_pos a,
    TauCeti.Probability.measure_Ioi_expMeasure one_pos b,
    ite_eq_left ha, ite_eq_left (ha.trans hab.le)] at hle
  by_contra hnot
  have hzero : (ProbabilityTheory.expMeasure 1) (Set.Ioo a b) = 0 :=
    nonpos_iff_eq_zero.mp (not_lt.mp hnot)
  rw [hzero, zero_add, ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le, Real.exp_le_exp] at hle
  linarith

/-- Strict decrease of multi-user capture probability above `\rho_0^{-1}\gamma_{\mathrm{th}}`:
for `2 \le r`, `0 < \rho_0`, `1 < \gamma_{\mathrm{th}}`, and
`\rho_0^{-1}\gamma_{\mathrm{th}} \le \nu_1 < \nu_2`,
`intraSlotDecodingProb r \rho_0 \gamma_{\mathrm{th}} \nu_2 <`
`intraSlotDecodingProb r \rho_0 \gamma_{\mathrm{th}} \nu_1`. -/
theorem multiUserTheta_strictly_decreases_above_threshold {r : ℕ} (hr : 2 ≤ r)
    {ρ₀ γ_th ν₁ ν₂ : ℝ} (hρ : 0 < ρ₀) (hγ : 1 < γ_th)
    (hν₁ : ρ₀⁻¹ * γ_th ≤ ν₁) (hν : ν₁ < ν₂) :
    intraSlotDecodingProb r ρ₀ γ_th ν₂ < intraSlotDecodingProb r ρ₀ γ_th ν₁ := by
  have hr0 : 0 < r := by omega
  have hprob : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  have h01 : 0 ≤ ν₁ := (mul_nonneg (inv_nonneg.mpr hρ.le) (by linarith)).trans hν₁
  have h02 : 0 ≤ ν₂ := h01.trans hν.le
  let μ := Measure.pi fun _ : Fin r ↦ ProbabilityTheory.expMeasure 1
  have hpi : ∀ ν : ℝ, 0 ≤ ν →
      (Measure.pi fun _ : Fin r ↦ truncExpMeasure ν) = μ.map (fun e i ↦ ν + e i) := by
    intro ν hν0
    simp_rw [truncExpMeasure_eq_map_add hν0]
    exact (Measure.pi_map_pi fun _ : Fin r ↦ by fun_prop).symm
  let E : Set (Fin r → ℝ) := {h | ⟨0, hr0⟩ ∈ intraSlotDecodedSet ρ₀ γ_th h}
  have hE_meas : MeasurableSet E := measurableSet_mem_intraSlotDecodedSet ρ₀ γ_th ⟨0, hr0⟩
  let P : Set (Fin r → ℝ) := {e | ∀ i : Fin r, 0 ≤ e i}
  let A₁ : Set (Fin r → ℝ) := (fun e i ↦ ν₁ + e i) ⁻¹' E ∩ P
  let A₂ : Set (Fin r → ℝ) := (fun e i ↦ ν₂ + e i) ⁻¹' E ∩ P
  have hA_meas : ∀ ν : ℝ,
      MeasurableSet ((fun (e : Fin r → ℝ) (i : Fin r) ↦ ν + e i) ⁻¹' E ∩ P) := by
    intro ν
    have hmap_meas : Measurable (fun (e : Fin r → ℝ) (i : Fin r) ↦ ν + e i) :=
      measurable_pi_iff.mpr fun i ↦ by fun_prop
    have hP_meas : MeasurableSet P := by
      have heqP : P = ⋂ i : Fin r, {e : Fin r → ℝ | (0 : ℝ) ≤ e i} := by ext e; simp [P]
      rw [heqP]
      exact MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const (measurable_pi_apply i)
    exact (hE_meas.preimage hmap_meas).inter hP_meas
  have hprob_eq : ∀ ν : ℝ, 0 ≤ ν →
      intraSlotDecodingProb r ρ₀ γ_th ν =
        μ.real ((fun e i ↦ ν + e i) ⁻¹' E ∩ P) := by
    intro ν hν0
    have hE' : {h : Fin r → ℝ | ∃ hr' : 0 < r, ⟨0, hr'⟩ ∈ intraSlotDecodedSet ρ₀ γ_th h} = E := by
      ext h; exact ⟨fun ⟨_, h'⟩ ↦ h', fun h' ↦ ⟨hr0, h'⟩⟩
    have hmap_meas : Measurable (fun (e : Fin r → ℝ) (i : Fin r) ↦ ν + e i) :=
      measurable_pi_iff.mpr fun i ↦ by fun_prop
    rw [intraSlotDecodingProb_def, hE', measureReal_def, hpi ν hν0,
      Measure.map_apply hmap_meas hE_meas, ← measure_inter_of_ae μ _ P (@ae_nonneg_pi_exp r),
      ← measureReal_def]
  have hsub12 : A₂ ⊆ A₁ := by
    rintro e ⟨he2, he0⟩
    refine ⟨?_, he0⟩
    have hh2 : ∀ i : Fin r, 0 ≤ ν₂ + e i := fun i ↦ add_nonneg h02 (he0 i)
    have hh1 : ∀ i : Fin r, 0 ≤ ν₁ + e i := fun i ↦ add_nonneg h01 (he0 i)
    obtain ⟨k, hk, u, huk, hu⟩ := exists_chain_of_mem_decodedSet hρ hγ.le hh2 he2
    change ⟨0, hr0⟩ ∈ intraSlotDecodedSet ρ₀ γ_th (fun i ↦ ν₁ + e i)
    rw [← huk]
    refine mem_decodedSet_of_isDecodingChain hρ hγ.le hh1 hk u ?_
    rw [isDecodingChain_def] at hu ⊢
    intro j
    let S := Finset.univ \ (Finset.univ.filter (· ≤ j)).image u
    have hchain := hu j
    have hsum1 : ∑ i ∈ S, (ν₁ + e i) = (S.card : ℝ) * ν₁ + ∑ i ∈ S, e i := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have hsum2 : ∑ i ∈ S, (ν₂ + e i) = (S.card : ℝ) * ν₂ + ∑ i ∈ S, e i := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    change γ_th * (ρ₀⁻¹ + ∑ i ∈ S, (ν₁ + e i)) ≤ ν₁ + e (u j)
    change γ_th * (ρ₀⁻¹ + ∑ i ∈ S, (ν₂ + e i)) ≤ ν₂ + e (u j) at hchain
    rw [hsum1]
    rw [hsum2] at hchain
    rcases Nat.eq_zero_or_pos S.card with hcard0 | hcard_pos
    · have hS0 : S = ∅ := Finset.card_eq_zero.mp hcard0
      have hcard_r : (S.card : ℝ) = 0 := by simp [hcard0]
      have hsum0 : ∑ i ∈ S, e i = 0 := by rw [hS0, Finset.sum_empty]
      rw [hcard_r, zero_mul, hsum0, add_zero] at hchain ⊢
      have h1 : γ_th * ρ₀⁻¹ ≤ ν₁ := by linarith
      linarith [he0 (u j)]
    · have hcard_ge : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hcard_pos
      have hcoeff : 0 ≤ (S.card : ℝ) * γ_th - 1 := by nlinarith
      nlinarith
  let c₁ : ℝ := γ_th * ρ₀⁻¹ + (((r - 1 : ℕ) : ℝ) * γ_th - 1) * ν₁
  let c₂ : ℝ := γ_th * ρ₀⁻¹ + (((r - 1 : ℕ) : ℝ) * γ_th - 1) * ν₂
  have hr1_ge : (1 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ r - 1)
  have hslope_pos : 0 < ((r - 1 : ℕ) : ℝ) * γ_th - 1 := by nlinarith
  have hc₁_pos : 0 < c₁ := by
    have h1 : 0 < γ_th * ρ₀⁻¹ := mul_pos (by linarith) (inv_pos.mpr hρ)
    have h2 : 0 ≤ (((r - 1 : ℕ) : ℝ) * γ_th - 1) * ν₁ := mul_nonneg hslope_pos.le h01
    linarith
  have hc₁₂ : c₁ < c₂ := by
    dsimp only [c₁, c₂]
    linarith [mul_lt_mul_of_pos_left hν hslope_pos]
  let δ : ℝ := (c₂ - c₁) / (4 * (r : ℝ) * γ_th)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr0
  have hden_pos : 0 < 4 * (r : ℝ) * γ_th := by positivity
  have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hc₁₂) hden_pos
  have hden_gt : 1 < 4 * (r : ℝ) * γ_th := by
    have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    nlinarith
  have hδ_lt_c₂ : δ < c₂ := by
    have h1 : δ < c₂ - c₁ := (div_lt_self (sub_pos.mpr hc₁₂) hden_gt)
    linarith
  let box : Fin r → Set ℝ := fun i ↦
    if i = ⟨0, hr0⟩ then Set.Ioo ((c₁ + c₂) / 2) c₂ else Set.Ioo 0 δ
  let B : Set (Fin r → ℝ) := Set.pi Set.univ box
  have hB_sub : B ⊆ A₁ \ A₂ := by
    intro e heB
    simp only [B, Set.mem_pi, Set.mem_univ, forall_true_left, box] at heB
    have he0_Ioo : e ⟨0, hr0⟩ ∈ Set.Ioo ((c₁ + c₂) / 2) c₂ := by
      simpa using heB ⟨0, hr0⟩
    have hei_Ioo : ∀ i : Fin r, i ≠ ⟨0, hr0⟩ → e i ∈ Set.Ioo 0 δ := by
      intro i hi
      simpa [hi] using heB i
    have heP : e ∈ P := by
      intro i
      by_cases hi : i = ⟨0, hr0⟩
      · subst hi
        linarith [he0_Ioo.1]
      · exact (hei_Ioo i hi).1.le
    refine ⟨⟨?_, heP⟩, ?_⟩
    · have hh1 : ∀ i : Fin r, 0 ≤ ν₁ + e i := fun i ↦ add_nonneg h01 (heP i)
      let u : Fin 1 ↪ Fin r :=
        { toFun := fun _ ↦ ⟨0, hr0⟩
          inj' := fun a b _ ↦ Fin.ext (by omega) }
      have hu0 : u ⟨0, Nat.zero_lt_one⟩ = ⟨0, hr0⟩ := rfl
      change ⟨0, hr0⟩ ∈ intraSlotDecodedSet ρ₀ γ_th (fun i ↦ ν₁ + e i)
      rw [← hu0]
      refine mem_decodedSet_of_isDecodingChain hρ hγ.le hh1 hr0 u ?_
      rw [isDecodingChain_def]
      intro j
      have hj : j = 0 := Fin.ext (Fin.val_eq_zero j)
      subst hj
      have hsdiff :
          Finset.univ \ (Finset.univ.filter (· ≤ (0 : Fin 1))).image u =
            Finset.univ.erase ⟨0, hr0⟩ := by
        ext i
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, Finset.mem_filter,
          true_and, not_exists, not_and, Finset.mem_erase, u]
        exact ⟨fun h ↦ ⟨fun heq ↦ h 0 (le_refl _) heq.symm, trivial⟩,
          fun ⟨hne, _⟩ _ _ ha ↦ hne ha.symm⟩
      have hcard_er : (Finset.univ.erase (⟨0, hr0⟩ : Fin r)).card = r - 1 := by
        have hmem : (⟨0, hr0⟩ : Fin r) ∈ (Finset.univ : Finset (Fin r)) := Finset.mem_univ _
        rw [Finset.card_erase_of_mem hmem, Finset.card_fin]
      rw [hsdiff, Finset.sum_add_distrib, Finset.sum_const, hcard_er, nsmul_eq_mul]
      have hsum_e : ∑ i ∈ Finset.univ.erase (⟨0, hr0⟩ : Fin r), e i ≤ ((r - 1 : ℕ) : ℝ) * δ := by
        calc
          ∑ i ∈ Finset.univ.erase (⟨0, hr0⟩ : Fin r), e i
            ≤ ∑ _i ∈ Finset.univ.erase (⟨0, hr0⟩ : Fin r), δ := by
                refine Finset.sum_le_sum fun i hi ↦ ?_
                exact (hei_Ioo i (Finset.mem_erase.mp hi).1).2.le
          _ = ((r - 1 : ℕ) : ℝ) * δ := by rw [Finset.sum_const, hcard_er, nsmul_eq_mul]
      have hmul_δ : γ_th * (((r - 1 : ℕ) : ℝ) * δ) ≤ (c₂ - c₁) / 4 := by
        have h1 : ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.sub_le r 1
        have h2 : γ_th * (((r - 1 : ℕ) : ℝ) * δ) ≤ γ_th * ((r : ℝ) * δ) := by
          gcongr
        have h3 : γ_th * ((r : ℝ) * δ) = (c₂ - c₁) / 4 := by
          dsimp only [δ]
          field_simp [hden_pos.ne']
        linarith
      have hmul_e : γ_th * ∑ i ∈ Finset.univ.erase ⟨0, hr0⟩, e i ≤ γ_th * (((r - 1 : ℕ) : ℝ) * δ) :=
        mul_le_mul_of_nonneg_left hsum_e (by linarith)
      have hgoal : γ_th * (ρ₀⁻¹ + (((r - 1 : ℕ) : ℝ) * ν₁ +
          ∑ i ∈ Finset.univ.erase ⟨0, hr0⟩, e i)) ≤ ν₁ + (c₁ + c₂) / 2 := by
        calc
          γ_th * (ρ₀⁻¹ + (((r - 1 : ℕ) : ℝ) * ν₁ + ∑ i ∈ Finset.univ.erase ⟨0, hr0⟩, e i))
            = ν₁ + c₁ + γ_th * ∑ i ∈ Finset.univ.erase ⟨0, hr0⟩, e i := by
                dsimp only [c₁]
                ring
          _ ≤ ν₁ + c₁ + γ_th * (((r - 1 : ℕ) : ℝ) * δ) := by linarith
          _ ≤ ν₁ + c₁ + (c₂ - c₁) / 4 := by linarith
          _ ≤ ν₁ + (c₁ + c₂) / 2 := by linarith
      have hu_eq : u 0 = ⟨0, hr0⟩ := rfl
      rw [hu_eq]
      exact hgoal.trans (by linarith [he0_Ioo.1])
    · rintro ⟨he2, _⟩
      have hfix : ∀ S : Finset (Fin r),
          intraSlotStep ρ₀ γ_th (fun i ↦ ν₂ + e i) Finset.univ = Finset.univ := by
        intro _
        rw [intraSlotStep_def, Finset.filter_eq_self]
        intro m _
        rw [intraSlotSINR_def]
        have hden_pos' : 0 < ρ₀⁻¹ + ∑ i ∈ Finset.univ.erase m, (ν₂ + e i) :=
          add_pos_of_pos_of_nonneg (inv_pos.mpr hρ)
            (Finset.sum_nonneg fun i _ ↦ add_nonneg h02 (heP i))
        rw [le_div_iff₀ hden_pos']
        have hcard_m : (Finset.univ.erase m).card = r - 1 := by
          simp [Finset.card_erase_of_mem (Finset.mem_univ m)]
        have hsum_ge : ((r - 1 : ℕ) : ℝ) * ν₂ ≤ ∑ i ∈ Finset.univ.erase m, (ν₂ + e i) := by
          calc
            ((r - 1 : ℕ) : ℝ) * ν₂ = ∑ _i ∈ Finset.univ.erase m, ν₂ := by
              rw [Finset.sum_const, hcard_m, nsmul_eq_mul]
            _ ≤ ∑ i ∈ Finset.univ.erase m, (ν₂ + e i) :=
              Finset.sum_le_sum fun i _ ↦ le_add_of_nonneg_right (heP i)
        have hge_c2 : ν₂ + c₂ ≤ γ_th * (ρ₀⁻¹ + ∑ i ∈ Finset.univ.erase m, (ν₂ + e i)) := by
          have hmul : γ_th * (((r - 1 : ℕ) : ℝ) * ν₂) ≤
              γ_th * ∑ i ∈ Finset.univ.erase m, (ν₂ + e i) :=
            mul_le_mul_of_nonneg_left hsum_ge (by linarith)
          dsimp only [c₂]
          linarith
        have hem_lt : e m < c₂ := by
          by_cases hm : m = ⟨0, hr0⟩
          · subst hm
            exact he0_Ioo.2
          · exact (hei_Ioo m hm).2.trans hδ_lt_c₂
        linarith
      have hiter : ∀ n : ℕ,
          (intraSlotStep ρ₀ γ_th (fun i ↦ ν₂ + e i))^[n] Finset.univ = Finset.univ := by
        intro n
        induction n with
        | zero => rfl
        | succ k ih => rw [Function.iterate_succ_apply', ih, hfix Finset.univ]
      change ⟨0, hr0⟩ ∈ intraSlotDecodedSet ρ₀ γ_th (fun i ↦ ν₂ + e i) at he2
      rw [intraSlotDecodedSet_def, hiter r, Finset.sdiff_self] at he2
      exact Finset.notMem_empty _ he2
  have hB_pos : 0 < μ B := by
    dsimp only [B, μ]
    rw [Measure.pi_pi (fun _ : Fin r ↦ ProbabilityTheory.expMeasure 1) box, pos_iff_ne_zero]
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
    dsimp only [box]
    split_ifs
    · exact (expMeasure_one_Ioo_pos (by linarith) (by linarith)).ne'
    · exact (expMeasure_one_Ioo_pos le_rfl hδ_pos).ne'
  have hlt_meas : μ A₂ < μ A₁ := by
    have hdisj : Disjoint A₂ B := by
      rw [Set.disjoint_left]
      intro e heA2 heB
      exact (hB_sub heB).2 heA2
    have hunion : A₂ ∪ B ⊆ A₁ := Set.union_subset hsub12 (hB_sub.trans Set.sdiff_subset)
    have hA2_ne_top : μ A₂ ≠ ⊤ := measure_ne_top μ A₂
    calc
      μ A₂ < μ A₂ + μ B := ENNReal.lt_add_right hA2_ne_top hB_pos.ne'
      _ = μ (A₂ ∪ B) := (measure_union hdisj (MeasurableSet.univ_pi fun i ↦ by
            dsimp only [box]
            split_ifs <;> exact measurableSet_Ioo)).symm
      _ ≤ μ A₁ := measure_mono hunion
  rw [hprob_eq ν₂ h02, hprob_eq ν₁ h01, measureReal_def, measureReal_def]
  exact ENNReal.toReal_strict_mono (measure_ne_top μ A₁) hlt_meas

private lemma factorial_div_le_pow_two (r : ℕ) :
    ∀ k : ℕ, 1 ≤ k → k ≤ r →
      (Nat.factorial (r - 1) : ℝ) / (Nat.factorial (r - k) : ℝ) ≤
        (2 : ℝ) ^ ((r : ℝ) * (k : ℝ) - (k : ℝ) * ((k : ℝ) + 1) / 2 - ((r : ℝ) - 1))
  | 0, hk1, _ => False.elim (by omega)
  | 1, _, _ => by
    have hne : (Nat.factorial (r - 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hexp : (r : ℝ) * ((1 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + 1) / 2 -
        ((r : ℝ) - 1) = 0 := by
      norm_num
    rw [div_self hne, hexp, Real.rpow_zero]
  | k + 2, _, hkr => by
    have hk1_le : k + 1 ≤ r := by omega
    have ih := factorial_div_le_pow_two r (k + 1) (by omega) hk1_le
    have hfac_eq : Nat.factorial (r - (k + 1)) =
        (r - (k + 1)) * Nat.factorial (r - (k + 2)) := by
      have hsucc : r - (k + 1) = (r - (k + 2)) + 1 := by omega
      rw [hsucc, Nat.factorial_succ]
    have hstep_nat : r - (k + 1) ≤ 2 ^ (r - (k + 2)) := by
      have hsucc : r - (k + 1) = (r - (k + 2)) + 1 := by omega
      rw [hsucc]
      exact Nat.lt_pow_self one_lt_two
    have hstep_real : ((r - (k + 1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((r - (k + 2) : ℕ) : ℝ) := by
      have h1 : ((r - (k + 1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (r - (k + 2)) := by exact_mod_cast hstep_nat
      rwa [← Real.rpow_natCast (2 : ℝ) (r - (k + 2))] at h1
    have hne1 : (Nat.factorial (r - (k + 1)) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne2 : (Nat.factorial (r - (k + 2)) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne3 : ((r - (k + 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdiv_eq : (Nat.factorial (r - 1) : ℝ) / (Nat.factorial (r - (k + 2)) : ℝ) =
        ((Nat.factorial (r - 1) : ℝ) / (Nat.factorial (r - (k + 1)) : ℝ)) *
          ((r - (k + 1) : ℕ) : ℝ) := by
      rw [hfac_eq, Nat.cast_mul]
      field_simp [hne1, hne2, hne3]
    have hexp_eq :
        ((r : ℝ) * ((k + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1) / 2 -
            ((r : ℝ) - 1)) + ((r - (k + 2) : ℕ) : ℝ) =
          (r : ℝ) * ((k + 2 : ℕ) : ℝ) - ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) + 1) / 2 -
            ((r : ℝ) - 1) := by
      have hcast : ((r - (k + 2) : ℕ) : ℝ) = (r : ℝ) - ((k : ℝ) + 2) := by
        have h1 : (r - (k + 2)) + (k + 2) = r := by omega
        have h2 := congrArg (Nat.cast : ℕ → ℝ) h1
        push_cast at h2
        linarith
      rw [hcast]
      push_cast
      ring
    calc
      (Nat.factorial (r - 1) : ℝ) / (Nat.factorial (r - (k + 2)) : ℝ)
        = ((Nat.factorial (r - 1) : ℝ) / (Nat.factorial (r - (k + 1)) : ℝ)) *
            ((r - (k + 1) : ℕ) : ℝ) := hdiv_eq
      _ ≤ (2 : ℝ) ^ ((r : ℝ) * ((k + 1 : ℕ) : ℝ) -
              ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1) / 2 - ((r : ℝ) - 1)) *
            (2 : ℝ) ^ ((r - (k + 2) : ℕ) : ℝ) :=
          mul_le_mul ih hstep_real (Nat.cast_nonneg _) (Real.rpow_pos_of_pos zero_lt_two _).le
      _ = (2 : ℝ) ^ ((r : ℝ) * ((k + 2 : ℕ) : ℝ) -
              ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) + 1) / 2 - ((r : ℝ) - 1)) := by
          rw [← Real.rpow_add zero_lt_two, hexp_eq]

private lemma repairedThetaFormula_le_geom {r : ℕ} (hr : 1 ≤ r) {ρ₀ γ_th ν : ℝ}
    (hρ : 0 < ρ₀) (hγ : 1 ≤ γ_th) (hν0 : 0 ≤ ν) (hν1 : ν ≤ ρ₀⁻¹ * γ_th) :
    repairedThetaFormula r ρ₀ γ_th ν ≤ (r : ℝ) * (1 + γ_th)⁻¹ ^ (r - 1) := by
  rw [repairedThetaFormula_def]
  have hterm : ∀ k ∈ Finset.Icc 1 r,
      ((Nat.factorial (r - 1) : ℝ) / (Nat.factorial (r - k) : ℝ)) *
        Real.exp ((r : ℝ) * ν - ((r - k : ℕ) : ℝ) * ν * thetaBar γ_th k -
          ρ₀⁻¹ * (thetaBar γ_th k - 1)) /
        (thetaBar γ_th k) ^ ((r : ℝ) - ((k : ℝ) + 1) / 2) ≤ (1 + γ_th)⁻¹ ^ (r - 1) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hbern : 1 + (k : ℝ) * γ_th ≤ (1 + γ_th) ^ k :=
      one_add_mul_le_pow (by linarith) k
    have hexp_le_zero :
        (r : ℝ) * ν - ((r - k : ℕ) : ℝ) * ν * thetaBar γ_th k -
          ρ₀⁻¹ * (thetaBar γ_th k - 1) ≤ 0 := by
      rw [thetaBar_def]
      have h1 : 0 ≤ ρ₀⁻¹ * ((1 + γ_th) ^ k - 1) :=
        mul_nonneg (inv_nonneg.mpr hρ.le) (by nlinarith [hk.1])
      rcases eq_or_lt_of_le hk.2 with hkr | hkr
      · subst hkr
        simp only [Nat.sub_self, Nat.cast_zero, zero_mul, sub_zero]
        have h2 : (k : ℝ) * ν ≤ (k : ℝ) * (ρ₀⁻¹ * γ_th) :=
          mul_le_mul_of_nonneg_left hν1 (Nat.cast_nonneg k)
        have h3 : ρ₀⁻¹ * ((k : ℝ) * γ_th) ≤ ρ₀⁻¹ * ((1 + γ_th) ^ k - 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hρ.le)
        linarith
      · have hrk_ge : (1 : ℝ) ≤ ((r - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ r - k)
        have hcast : ((r - k : ℕ) : ℝ) = (r : ℝ) - (k : ℝ) := by
          have hsub : (r - k) + k = r := by omega
          have hsub' := congrArg (Nat.cast : ℕ → ℝ) hsub
          push_cast at hsub'
          linarith
        have hnu_term : (r : ℝ) - ((r - k : ℕ) : ℝ) * (1 + γ_th) ^ k ≤ 0 := by
          have hmul : ((r - k : ℕ) : ℝ) * (1 + (k : ℝ) * γ_th) ≤
              ((r - k : ℕ) : ℝ) * (1 + γ_th) ^ k :=
            mul_le_mul_of_nonneg_left hbern (Nat.cast_nonneg _)
          have hcalc : (r : ℝ) - ((r - k : ℕ) : ℝ) * (1 + (k : ℝ) * γ_th) =
              (k : ℝ) * (1 - ((r - k : ℕ) : ℝ) * γ_th) := by
            rw [hcast]
            ring
          have h1m : 1 - ((r - k : ℕ) : ℝ) * γ_th ≤ 0 := by nlinarith
          have hkm : (k : ℝ) * (1 - ((r - k : ℕ) : ℝ) * γ_th) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) h1m
          linarith
        have hnu_le : (r : ℝ) * ν - ((r - k : ℕ) : ℝ) * ν * (1 + γ_th) ^ k ≤ 0 := by
          have hfac : (r : ℝ) * ν - ((r - k : ℕ) : ℝ) * ν * (1 + γ_th) ^ k =
              ν * ((r : ℝ) - ((r - k : ℕ) : ℝ) * (1 + γ_th) ^ k) := by ring
          rw [hfac]
          exact mul_nonpos_of_nonneg_of_nonpos hν0 hnu_term
        linarith
    have hexp_le_one :
        Real.exp ((r : ℝ) * ν - ((r - k : ℕ) : ℝ) * ν * thetaBar γ_th k -
          ρ₀⁻¹ * (thetaBar γ_th k - 1)) ≤ 1 :=
      Real.exp_le_one_iff.mpr hexp_le_zero
    have hfac_le :
        (Nat.factorial (r - 1) : ℝ) / (Nat.factorial (r - k) : ℝ) ≤
          (1 + γ_th) ^ ((r : ℝ) * (k : ℝ) - (k : ℝ) * ((k : ℝ) + 1) / 2 - ((r : ℝ) - 1)) := by
      have h2 := factorial_div_le_pow_two r k hk.1 hk.2
      have hexp_nn : 0 ≤ (r : ℝ) * (k : ℝ) - (k : ℝ) * ((k : ℝ) + 1) / 2 - ((r : ℝ) - 1) := by
        rcases eq_or_lt_of_le hk.1 with rfl | hk1_lt
        · norm_num
        · have hk2_ge : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1_lt
          have hkr_le : (k : ℝ) ≤ (r : ℝ) := by exact_mod_cast hk.2
          have hk1_nn : (0 : ℝ) ≤ (k : ℝ) - 1 := by linarith
          have h2rk_nn : (0 : ℝ) ≤ 2 * (r : ℝ) - (k : ℝ) - 2 := by linarith
          have hprod : 0 ≤ ((k : ℝ) - 1) * (2 * (r : ℝ) - (k : ℝ) - 2) / 2 := by positivity
          linarith
      exact h2.trans (Real.rpow_le_rpow (by norm_num) (by linarith) hexp_nn)
    have hden_pos : 0 < (thetaBar γ_th k) ^ ((r : ℝ) - ((k : ℝ) + 1) / 2) := by
      rw [thetaBar_def]
      exact Real.rpow_pos_of_pos (pow_pos (by linarith) k) _
    have hden_eq :
        (thetaBar γ_th k) ^ ((r : ℝ) - ((k : ℝ) + 1) / 2) =
          (1 + γ_th) ^ ((r : ℝ) * (k : ℝ) - (k : ℝ) * ((k : ℝ) + 1) / 2) := by
      rw [thetaBar_def, ← Real.rpow_natCast (1 + γ_th) k, ← Real.rpow_mul (by linarith)]
      congr 1
      ring
    have hnum_le :
        ((Nat.factorial (r - 1) : ℝ) / (Nat.factorial (r - k) : ℝ)) *
          Real.exp ((r : ℝ) * ν - ((r - k : ℕ) : ℝ) * ν * thetaBar γ_th k -
            ρ₀⁻¹ * (thetaBar γ_th k - 1)) ≤
          (1 + γ_th) ^ ((r : ℝ) * (k : ℝ) - (k : ℝ) * ((k : ℝ) + 1) / 2 - ((r : ℝ) - 1)) := by
      have hfac_nn : 0 ≤ (Nat.factorial (r - 1) : ℝ) / (Nat.factorial (r - k) : ℝ) := by positivity
      calc
        ((Nat.factorial (r - 1) : ℝ) / (Nat.factorial (r - k) : ℝ)) *
            Real.exp ((r : ℝ) * ν - ((r - k : ℕ) : ℝ) * ν * thetaBar γ_th k -
              ρ₀⁻¹ * (thetaBar γ_th k - 1))
          ≤ ((Nat.factorial (r - 1) : ℝ) / (Nat.factorial (r - k) : ℝ)) * 1 :=
              mul_le_mul_of_nonneg_left hexp_le_one hfac_nn
        _ = (Nat.factorial (r - 1) : ℝ) / (Nat.factorial (r - k) : ℝ) := mul_one _
        _ ≤ (1 + γ_th) ^ ((r : ℝ) * (k : ℝ) - (k : ℝ) * ((k : ℝ) + 1) / 2 - ((r : ℝ) - 1)) :=
              hfac_le
    calc
      ((Nat.factorial (r - 1) : ℝ) / (Nat.factorial (r - k) : ℝ)) *
          Real.exp ((r : ℝ) * ν - ((r - k : ℕ) : ℝ) * ν * thetaBar γ_th k -
            ρ₀⁻¹ * (thetaBar γ_th k - 1)) /
          (thetaBar γ_th k) ^ ((r : ℝ) - ((k : ℝ) + 1) / 2)
        ≤ (1 + γ_th) ^ ((r : ℝ) * (k : ℝ) - (k : ℝ) * ((k : ℝ) + 1) / 2 - ((r : ℝ) - 1)) /
            (1 + γ_th) ^ ((r : ℝ) * (k : ℝ) - (k : ℝ) * ((k : ℝ) + 1) / 2) := by
              rw [← hden_eq]
              exact div_le_div_of_nonneg_right hnum_le hden_pos.le
      _ = (1 + γ_th) ^ (-(((r - 1 : ℕ) : ℝ))) := by
          rw [← Real.rpow_sub (by linarith)]
          congr 1
          have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
            have h1 : (r - 1) + 1 = r := by omega
            have h2 := congrArg (Nat.cast : ℕ → ℝ) h1
            push_cast at h2
            linarith
          rw [hcast]
          ring
      _ = (1 + γ_th)⁻¹ ^ (r - 1) := by
          rw [Real.rpow_neg (by linarith), Real.rpow_natCast, inv_pow]
  calc
    ∑ k ∈ Finset.Icc 1 r,
        ((Nat.factorial (r - 1) : ℝ) / (Nat.factorial (r - k) : ℝ)) *
          Real.exp ((r : ℝ) * ν - ((r - k : ℕ) : ℝ) * ν * thetaBar γ_th k -
            ρ₀⁻¹ * (thetaBar γ_th k - 1)) /
          (thetaBar γ_th k) ^ ((r : ℝ) - ((k : ℝ) + 1) / 2)
      ≤ ∑ _k ∈ Finset.Icc 1 r, (1 + γ_th)⁻¹ ^ (r - 1) := Finset.sum_le_sum hterm
    _ = (r : ℝ) * (1 + γ_th)⁻¹ ^ (r - 1) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]

/-- Geometric decay upper bound on intra-slot decoding probability: for all `1 \le r`,
`0 < \rho_0`, `1 \le \gamma_{\mathrm{th}}`, and `0 \le \nu`,
`intraSlotDecodingProb r \rho_0 \gamma_{\mathrm{th}} \nu` is at most
`r * (1 + \gamma_{\mathrm{th}})^{-(r - 1)}`. -/
theorem intraSlotDecodingProb_le_geom {r : ℕ} (hr : 1 ≤ r) {ρ₀ γ_th ν : ℝ}
    (hρ : 0 < ρ₀) (hγ : 1 ≤ γ_th) (hν : 0 ≤ ν) :
    intraSlotDecodingProb r ρ₀ γ_th ν ≤ (r : ℝ) * (1 + γ_th)⁻¹ ^ (r - 1) := by
  by_cases hν1 : ν ≤ ρ₀⁻¹ * γ_th
  · rw [intraSlotDecodingProb_eq_repairedThetaFormula hr hρ hγ hν hν1]
    exact repairedThetaFormula_le_geom hr hρ hγ hν hν1
  · have hgt : ρ₀⁻¹ * γ_th ≤ ν := (not_le.mp hν1).le
    have h0' : 0 ≤ ρ₀⁻¹ * γ_th := mul_nonneg (inv_nonneg.mpr hρ.le) (by linarith)
    calc
      intraSlotDecodingProb r ρ₀ γ_th ν
        ≤ intraSlotDecodingProb r ρ₀ γ_th (ρ₀⁻¹ * γ_th) :=
            intraSlotDecodingProb_antitone_nu_above hr hρ hγ le_rfl hgt
      _ = repairedThetaFormula r ρ₀ γ_th (ρ₀⁻¹ * γ_th) :=
            intraSlotDecodingProb_eq_repairedThetaFormula hr hρ hγ h0' le_rfl
      _ ≤ (r : ℝ) * (1 + γ_th)⁻¹ ^ (r - 1) :=
            repairedThetaFormula_le_geom hr hρ hγ h0' le_rfl

/-! ### Theorem 1 multiplicity discrepancy and counterexamples -/

/-- At `r = 2`, the unadjusted formula `paperThetaFormula` equals exactly half of
`repairedThetaFormula`. -/
theorem paperThetaFormula_two_eq (ρ₀ γ_th ν : ℝ) :
    paperThetaFormula 2 ρ₀ γ_th ν = (1 / 2) * repairedThetaFormula 2 ρ₀ γ_th ν := by
  rw [paperThetaFormula_def, repairedThetaFormula_def]
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by norm_num), Finset.sum_pair (by norm_num)]
  norm_num
  ring

/-- For every multi-user slot degree `2 \le r`, `0 < \rho_0`, `1 \le \gamma_{\mathrm{th}}`, and
`0 \le \nu \le \rho_0^{-1}\gamma_{\mathrm{th}}`, the unadjusted formula `paperThetaFormula` strictly
undercounts `intraSlotDecodingProb`. -/
theorem paperThetaFormula_lt_intraSlotDecodingProb {r : ℕ} (hr : 2 ≤ r) {ρ₀ γ_th ν : ℝ}
    (hρ : 0 < ρ₀) (hγ : 1 ≤ γ_th) (hν0 : 0 ≤ ν) (hν1 : ν ≤ ρ₀⁻¹ * γ_th) :
    paperThetaFormula r ρ₀ γ_th ν < intraSlotDecodingProb r ρ₀ γ_th ν := by
  have hr1 : 1 ≤ r := by omega
  rw [intraSlotDecodingProb_eq_repairedThetaFormula hr1 hρ hγ hν0 hν1,
    paperThetaFormula_def, repairedThetaFormula_def]
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
  have hq_pos : ∀ k : ℕ, 0 <
      Real.exp ((r : ℝ) * ν - ((r - k : ℕ) : ℝ) * ν * thetaBar γ_th k -
        ρ₀⁻¹ * (thetaBar γ_th k - 1)) /
        (thetaBar γ_th k) ^ ((r : ℝ) - ((k : ℝ) + 1) / 2) := by
    intro k
    have hden : 0 < (thetaBar γ_th k) ^ ((r : ℝ) - ((k : ℝ) + 1) / 2) := by
      rw [thetaBar_def]
      exact Real.rpow_pos_of_pos (pow_pos (by linarith) k) _
    exact div_pos (Real.exp_pos _) hden
  have hle : ∀ k ∈ Finset.Icc 1 r,
      Real.exp ((r : ℝ) * ν - ((r - k : ℕ) : ℝ) * ν * thetaBar γ_th k -
        ρ₀⁻¹ * (thetaBar γ_th k - 1)) /
        ((r : ℝ) * (thetaBar γ_th k) ^ ((r : ℝ) - ((k : ℝ) + 1) / 2)) ≤
      ((Nat.factorial (r - 1) : ℝ) / (Nat.factorial (r - k) : ℝ)) *
        Real.exp ((r : ℝ) * ν - ((r - k : ℕ) : ℝ) * ν * thetaBar γ_th k -
          ρ₀⁻¹ * (thetaBar γ_th k - 1)) /
        (thetaBar γ_th k) ^ ((r : ℝ) - ((k : ℝ) + 1) / 2) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hcoeff : (1 : ℝ) / (r : ℝ) ≤
        (Nat.factorial (r - 1) : ℝ) / (Nat.factorial (r - k) : ℝ) := by
      have hinv : (1 : ℝ) / (r : ℝ) ≤ 1 := by
        rw [div_le_one hr_pos]
        exact_mod_cast hr1
      have hfac_le : (Nat.factorial (r - k) : ℝ) ≤ (Nat.factorial (r - 1) : ℝ) := by
        exact_mod_cast Nat.factorial_le (by omega : r - k ≤ r - 1)
      have hfac_pos : (0 : ℝ) < (Nat.factorial (r - k) : ℝ) :=
        Nat.cast_pos.mpr (Nat.factorial_pos _)
      exact hinv.trans ((one_le_div hfac_pos).mpr hfac_le)
    have h1 :
        Real.exp ((r : ℝ) * ν - ((r - k : ℕ) : ℝ) * ν * thetaBar γ_th k -
          ρ₀⁻¹ * (thetaBar γ_th k - 1)) /
          ((r : ℝ) * (thetaBar γ_th k) ^ ((r : ℝ) - ((k : ℝ) + 1) / 2)) =
        ((1 : ℝ) / (r : ℝ)) *
          (Real.exp ((r : ℝ) * ν - ((r - k : ℕ) : ℝ) * ν * thetaBar γ_th k -
            ρ₀⁻¹ * (thetaBar γ_th k - 1)) /
            (thetaBar γ_th k) ^ ((r : ℝ) - ((k : ℝ) + 1) / 2)) := by
      ring
    have h2 :
        ((Nat.factorial (r - 1) : ℝ) / (Nat.factorial (r - k) : ℝ)) *
          Real.exp ((r : ℝ) * ν - ((r - k : ℕ) : ℝ) * ν * thetaBar γ_th k -
            ρ₀⁻¹ * (thetaBar γ_th k - 1)) /
          (thetaBar γ_th k) ^ ((r : ℝ) - ((k : ℝ) + 1) / 2) =
        ((Nat.factorial (r - 1) : ℝ) / (Nat.factorial (r - k) : ℝ)) *
          (Real.exp ((r : ℝ) * ν - ((r - k : ℕ) : ℝ) * ν * thetaBar γ_th k -
            ρ₀⁻¹ * (thetaBar γ_th k - 1)) /
            (thetaBar γ_th k) ^ ((r : ℝ) - ((k : ℝ) + 1) / 2)) := by
      ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_right hcoeff (hq_pos k).le
  have hlt1 :
      Real.exp ((r : ℝ) * ν - ((r - 1 : ℕ) : ℝ) * ν * thetaBar γ_th 1 -
        ρ₀⁻¹ * (thetaBar γ_th 1 - 1)) /
        ((r : ℝ) * (thetaBar γ_th 1) ^ ((r : ℝ) - ((1 : ℝ) + 1) / 2)) <
      ((Nat.factorial (r - 1) : ℝ) / (Nat.factorial (r - 1) : ℝ)) *
        Real.exp ((r : ℝ) * ν - ((r - 1 : ℕ) : ℝ) * ν * thetaBar γ_th 1 -
          ρ₀⁻¹ * (thetaBar γ_th 1 - 1)) /
        (thetaBar γ_th 1) ^ ((r : ℝ) - ((1 : ℝ) + 1) / 2) := by
    have hcoeff1 : (1 : ℝ) / (r : ℝ) <
        (Nat.factorial (r - 1) : ℝ) / (Nat.factorial (r - 1) : ℝ) := by
      have hne : (Nat.factorial (r - 1) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [div_self hne, one_div, inv_lt_one_iff₀]
      right
      exact_mod_cast hr
    have h1 :
        Real.exp ((r : ℝ) * ν - ((r - 1 : ℕ) : ℝ) * ν * thetaBar γ_th 1 -
          ρ₀⁻¹ * (thetaBar γ_th 1 - 1)) /
          ((r : ℝ) * (thetaBar γ_th 1) ^ ((r : ℝ) - ((1 : ℝ) + 1) / 2)) =
        ((1 : ℝ) / (r : ℝ)) *
          (Real.exp ((r : ℝ) * ν - ((r - 1 : ℕ) : ℝ) * ν * thetaBar γ_th 1 -
            ρ₀⁻¹ * (thetaBar γ_th 1 - 1)) /
            (thetaBar γ_th 1) ^ ((r : ℝ) - ((1 : ℝ) + 1) / 2)) := by
      ring
    have h2 :
        ((Nat.factorial (r - 1) : ℝ) / (Nat.factorial (r - 1) : ℝ)) *
          Real.exp ((r : ℝ) * ν - ((r - 1 : ℕ) : ℝ) * ν * thetaBar γ_th 1 -
            ρ₀⁻¹ * (thetaBar γ_th 1 - 1)) /
          (thetaBar γ_th 1) ^ ((r : ℝ) - ((1 : ℝ) + 1) / 2) =
        ((Nat.factorial (r - 1) : ℝ) / (Nat.factorial (r - 1) : ℝ)) *
          (Real.exp ((r : ℝ) * ν - ((r - 1 : ℕ) : ℝ) * ν * thetaBar γ_th 1 -
            ρ₀⁻¹ * (thetaBar γ_th 1 - 1)) /
            (thetaBar γ_th 1) ^ ((r : ℝ) - ((1 : ℝ) + 1) / 2)) := by
      ring
    rw [h1, h2]
    have hq1 := hq_pos 1
    push_cast at hq1
    exact mul_lt_mul_of_pos_right hcoeff1 hq1
  refine Finset.sum_lt_sum hle ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hr1⟩, ?_⟩
  simpa using hlt1

/-- Concrete separation witness at `(r, \rho_0, \gamma_{\mathrm{th}}, \nu) = (2, 1, 1, 0)`:
`paperThetaFormula 2 1 1 0` is strictly smaller than `intraSlotDecodingProb 2 1 1 0`. -/
theorem erratum_thm_thetar_counterexample :
    paperThetaFormula 2 1 1 0 < intraSlotDecodingProb 2 1 1 0 ∧
      paperThetaFormula 2 1 1 0 ≠ intraSlotDecodingProb 2 1 1 0 := by
  have hlt : paperThetaFormula 2 1 1 0 < intraSlotDecodingProb 2 1 1 0 :=
    paperThetaFormula_lt_intraSlotDecodingProb le_rfl one_pos le_rfl le_rfl (by norm_num)
  exact ⟨hlt, hlt.ne⟩

end Papers.arxiv_2302_12489
