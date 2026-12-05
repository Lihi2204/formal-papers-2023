module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meng-Che Chang, Matthieu R. Bloch, "Covert
   Online Decision Making: From Sequential Hypothesis Testing to Stochastic Bandits",
   arXiv:2311.12176 (v1), https://arxiv.org/abs/2311.12176. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_12176.BlochDivergence
public import Papers.arxiv_2311_12176.LikelihoodRatioMartingale
public import Papers.arxiv_2311_12176.ModelConstraints
public import Papers.arxiv_2311_12176.SequentialDivergence
public import Papers.arxiv_2311_12176.SequentialTestingRate

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Probability.Process.StoppedValue

/-!
# Covert Active Sequential Hypothesis Testing Converse (Theorem 2, Lemmas 2–3)

This module formalizes the converse bound of Section 4.1, Section 7, and Appendices B–C of
Chang–Bloch (`arXiv:2311.12176v1`) for `(P1)` covert active sequential hypothesis testing under
ML-guided control policies `IsMLControlPolicy` and standard Lean axioms:

* `Papers.«arxiv-2311.12176».llr_lower_bound_of_lt_exponentP1`: stopped log-likelihood-ratio
  lower bound `(792)` derived via `trajLaw_stopped_change_of_measure_le`.
* `Papers.«arxiv-2311.12176».klDrift`: expected active-arm one-step KL drift.
* `Papers.«arxiv-2311.12176».lem2_stopTime_ge`: Lemma 2 stopping-time lower bound `(800)`
  (`Appendix B`) without unproved polynomial-decay assumptions on action probabilities, together
  with the uniform `Ω(n^{-1/2})` active-arm action probability lower bound `(815)`.
* `Papers.«arxiv-2311.12176».lem3_actionProb_le`: Lemma 3 `O(n^{-1/2})` active-arm upper bound
  (`Appendix C`).
* `Papers.«arxiv-2311.12176».thm_main_result2` and
  `Papers.«arxiv-2311.12176».thm_main_result2_fintype`: Theorem 2 converse upper bound
  `exponentP1 π ν q ≤ √(2η) * p1OptValue ν q`.

## Source correspondence

* `\label{sec:prof_thm2}` (`(766)–(908)`): `llr_lower_bound_of_lt_exponentP1`, `thm_main_result2`.
* `\label{lem:2}` (`(797)–(804)`, `Appendix B`): `lem2_stopTime_ge`.
* `\label{lem:3}` (`(867)–(870)`, `Appendix C`): `lem3_actionProb_le`.
* `\label{thm:main_result2}` (`(352)–(358)`): `thm_main_result2`, `thm_main_result2_fintype`.
-/

public section

open Filter Finset Function InformationTheory MeasurableSpace MeasureTheory Preorder
  ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2311_12176

section LLRConverse

variable {K : ℕ} {Θ 𝒴 𝒵 : Type*} [Fintype Θ] [Nonempty Θ]
  [MeasurableSpace 𝒴] [MeasurableSpace 𝒵] [MeasurableSpace Θ]

private lemma eventually_errProbP1_le_of_lt_exponentP1
    (π : ℕ → Policy K 𝒴 Θ) (ν : Θ → Fin (K + 1) → Measure 𝒴)
    (q : Θ → Fin (K + 1) → Measure 𝒵)
    [∀ θ x, IsProbabilityMeasure (ν θ x)] [∀ θ x, IsProbabilityMeasure (q θ x)]
    {γ : ℝ} (hγ : (γ : EReal) < exponentP1 π ν q) :
    ∃ ξ : ℝ, γ < ξ ∧ ∀ᶠ n : ℕ in atTop,
      errProbP1 π ν q n ≤ Real.exp (-ξ * Real.sqrt n) := by
  have hex : ∃ ξ : ℝ, γ < ξ ∧ (ξ : EReal) < exponentP1 π ν q := by
    cases h : exponentP1 π ν q with
    | top => exact ⟨γ + 1, by linarith, EReal.coe_lt_top _⟩
    | bot => exfalso; rw [h] at hγ; exact not_lt_bot hγ
    | coe e =>
      have hlt : γ < e := EReal.coe_lt_coe_iff.mp (h ▸ hγ)
      exact ⟨(γ + e) / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
  obtain ⟨ξ, hξ_gt, hξ_lt⟩ := hex
  have hev := Filter.eventually_lt_of_lt_liminf hξ_lt (by isBoundedDefault)
  refine ⟨ξ, hξ_gt, ?_⟩
  filter_upwards [hev, eventually_ge_atTop (1 : ℕ)] with n hn hn1
  by_cases h0 : errProbP1 π ν q n = 0
  · rw [h0]; exact (Real.exp_pos _).le
  · have hlt_r : (ξ : ℝ) < -Real.log (errProbP1 π ν q n) / Real.sqrt n := by
      have hn' : (ξ : EReal) <
          if errProbP1 π ν q n = 0 then (⊤ : EReal)
          else ((-Real.log (errProbP1 π ν q n) / Real.sqrt n : ℝ) : EReal) := hn
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0, EReal.coe_lt_coe_iff] at hn'
      exact hn'
    have hpos : 0 < errProbP1 π ν q n :=
      lt_of_le_of_ne (errProbP1_nonneg π ν q n) (Ne.symm h0)
    have hsq_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn1)
    have hlog : Real.log (errProbP1 π ν q n) ≤ -ξ * Real.sqrt n := by
      have hmul := (lt_div_iff₀ hsq_pos).mp hlt_r
      linarith
    exact (Real.log_le_iff_le_exp hpos).mp hlog

/-- Stopped log-likelihood-ratio lower bound `(792)`: if `γ < exponentP1 π ν q` with `0 < γ` and
`∀ θ₁ θ₂ x, klDiv (ν θ₁ x) (ν θ₂ x) ≠ ∞`, then for every `κ < 1` and `θ ≠ θ'`,
`P_{θ, π}(τ < ∞ ∧ pathLLR ν θ θ' stopIdx ≥ κ * γ * √n) → 1`. -/
theorem llr_lower_bound_of_lt_exponentP1
    [MeasurableSingletonClass Θ]
    (π : ℕ → Policy K 𝒴 Θ) (ν : Θ → Fin (K + 1) → Measure 𝒴)
    (q : Θ → Fin (K + 1) → Measure 𝒵)
    [∀ θ x, IsProbabilityMeasure (ν θ x)] [∀ θ x, IsProbabilityMeasure (q θ x)]
    (hkl_fin : ∀ θ₁ θ₂ x, klDiv (ν θ₁ x) (ν θ₂ x) ≠ ∞)
    {γ : ℝ} (hγ_pos : 0 < γ) (hγ_lt : (γ : EReal) < exponentP1 π ν q)
    {κ : ℝ} (hκ_lt : κ < 1)
    (θ θ' : Θ) (hθ' : θ' ≠ θ) :
    Tendsto (fun n : ℕ ↦ (trajLaw (π n) (ν θ) (q θ)).real
      {ω | ∃ r : ℕ, (π n).stopIdx ω = (r : WithTop ℕ) ∧
        κ * γ * Real.sqrt n ≤ pathLLR ν θ θ' r (aliceHist r ω)}) atTop (𝓝 1) := by
  classical
  have hac : ∀ θ₁ θ₂ x, ν θ₁ x ≪ ν θ₂ x :=
    fun θ₁ θ₂ x ↦ (klDiv_ne_top_iff.mp (hkl_fin θ₁ θ₂ x)).1
  obtain ⟨ξ, hξ_gt, hev_err⟩ := eventually_errProbP1_le_of_lt_exponentP1 π ν q hγ_lt
  have hlam_lt : κ * γ < ξ := lt_trans (mul_lt_of_lt_one_left hγ_pos hκ_lt) hξ_gt
  have hev_bound : ∀ᶠ n : ℕ in atTop,
      1 - Real.exp (-ξ * Real.sqrt n) - Real.exp ((κ * γ - ξ) * Real.sqrt n) ≤
        (trajLaw (π n) (ν θ) (q θ)).real
          {ω | ∃ r : ℕ, (π n).stopIdx ω = (r : WithTop ℕ) ∧
            κ * γ * Real.sqrt n ≤ pathLLR ν θ θ' r (aliceHist r ω)} := by
    filter_upwards [hev_err] with n herr
    let μ := trajLaw (π n) (ν θ) (q θ)
    let μ' := trajLaw (π n) (ν θ') (q θ')
    let E_good : Set (ℕ → StepCoord K 𝒴 𝒵) :=
      {ω | ∃ r : ℕ, (π n).stopIdx ω = (r : WithTop ℕ) ∧
        (π n).decision r (aliceHist r ω) = θ}
    let E_hi : Set (ℕ → StepCoord K 𝒴 𝒵) :=
      {ω | ∃ r : ℕ, (π n).stopIdx ω = (r : WithTop ℕ) ∧
        (π n).decision r (aliceHist r ω) = θ ∧
        κ * γ * Real.sqrt n ≤ pathLLR ν θ θ' r (aliceHist r ω)}
    let E_lo : Set (ℕ → StepCoord K 𝒴 𝒵) :=
      {ω | ∃ r : ℕ, (π n).stopIdx ω = (r : WithTop ℕ) ∧
        (π n).decision r (aliceHist r ω) = θ ∧
        pathLLR ν θ θ' r (aliceHist r ω) ≤ κ * γ * Real.sqrt n}
    have hE_good_meas : MeasurableSet E_good := by
      have heq : E_good = ⋃ r : ℕ,
          {ω | (π n).stopIdx ω = (r : WithTop ℕ)} ∩
            ((fun ω ↦ (π n).decision r (aliceHist r ω)) ⁻¹' {θ}) := by
        ext ω; simp [E_good]
      rw [heq]
      exact MeasurableSet.iUnion fun r ↦
        (((π n).isStoppingTime_stopIdx.measurable' (measurableSet_singleton _)).inter
          (((π n).decision_measurable r).comp (measurable_aliceHist r)
            (measurableSet_singleton θ)))
    have hE_good_compl : E_goodᶜ ⊆
        {ω | (π n).stopIdx ω = ⊤ ∨ (π n).terminalDecision ω ≠ θ} := by
      intro ω hω
      rw [Set.mem_compl_iff] at hω
      cases hidx : (π n).stopIdx ω with
      | top => exact Or.inl hidx
      | coe r =>
        refine Or.inr fun hdec ↦ hω ⟨r, hidx, ?_⟩
        rw [Policy.terminalDecision_def, stoppedValue_of_eq hidx] at hdec
        exact hdec
    have h_good_ge : 1 - Real.exp (-ξ * Real.sqrt n) ≤ μ.real E_good := by
      have hc : μ.real E_goodᶜ ≤ errProbP1 π ν q n := by
        refine (measureReal_mono hE_good_compl).trans ?_
        rw [errProbP1_def]
        exact Finset.le_sup' (fun t : Θ ↦ (trajLaw (π n) (ν t) (q t)).real
          {ω | (π n).stopIdx ω = ⊤ ∨ (π n).terminalDecision ω ≠ t}) (Finset.mem_univ θ)
      rw [measureReal_compl hE_good_meas, probReal_univ] at hc
      linarith
    have h_sub_union : E_good ⊆ E_hi ∪ E_lo := by
      rintro ω ⟨r, hr, hdec⟩
      rcases le_total (κ * γ * Real.sqrt n) (pathLLR ν θ θ' r (aliceHist r ω)) with h | h
      · exact Or.inl ⟨r, hr, hdec, h⟩
      · exact Or.inr ⟨r, hr, hdec, h⟩
    have h_union_bd : μ.real E_good ≤ μ.real E_hi + μ.real E_lo :=
      (measureReal_mono h_sub_union).trans (measureReal_union_le E_hi E_lo)
    let P_stop : (r : ℕ) → (Iic r → Fin (K + 1) × 𝒴) → Prop := fun r h ↦
      (π n).decision r h = θ ∧ pathLLR ν θ θ' r h ≤ κ * γ * Real.sqrt n
    have hPm : ∀ r, MeasurableSet {h | P_stop r h} := fun r ↦
      ((π n).decision_measurable r (measurableSet_singleton θ)).inter
        (measurableSet_le (measurable_pathLLR ν θ θ' r) measurable_const)
    have hcom := trajLaw_stopped_change_of_measure_le (π n) ν q θ θ' (hac θ θ')
      (γ := -(κ * γ * Real.sqrt n)) P_stop hPm fun r h hp ↦ by
        simpa [neg_neg] using hp.2
    have hElo_eq : E_lo =
        {ω | ∃ r : ℕ, (π n).stopIdx ω = (r : WithTop ℕ) ∧ P_stop r (aliceHist r ω)} := rfl
    have hElo_alt_sub :
        {ω : ℕ → StepCoord K 𝒴 𝒵 |
            ∃ r : ℕ, (π n).stopIdx ω = (r : WithTop ℕ) ∧ P_stop r (aliceHist r ω)} ⊆
          {ω | (π n).stopIdx ω = ⊤ ∨ (π n).terminalDecision ω ≠ θ'} := by
      rintro ω ⟨r, hr, hdec, _⟩
      refine Or.inr fun hdec' ↦ hθ' ?_
      rw [Policy.terminalDecision_def, stoppedValue_of_eq hr] at hdec'
      exact hdec'.symm.trans hdec
    have hElo_le : μ.real E_lo ≤ Real.exp ((κ * γ - ξ) * Real.sqrt n) := by
      rw [hElo_eq]
      have h_mu'_bd : μ'.real
          {ω | ∃ r : ℕ, (π n).stopIdx ω = (r : WithTop ℕ) ∧ P_stop r (aliceHist r ω)} ≤
            Real.exp (-ξ * Real.sqrt n) := by
        refine (measureReal_mono hElo_alt_sub).trans ?_
        refine le_trans ?_ herr
        rw [errProbP1_def]
        exact Finset.le_sup' (fun t : Θ ↦ (trajLaw (π n) (ν t) (q t)).real
          {ω | (π n).stopIdx ω = ⊤ ∨ (π n).terminalDecision ω ≠ t}) (Finset.mem_univ θ')
      calc μ.real {ω | ∃ r : ℕ, (π n).stopIdx ω = (r : WithTop ℕ) ∧ P_stop r (aliceHist r ω)}
          ≤ Real.exp (-(-(κ * γ * Real.sqrt n))) * μ'.real
              {ω | ∃ r : ℕ, (π n).stopIdx ω = (r : WithTop ℕ) ∧ P_stop r (aliceHist r ω)} := hcom
        _ ≤ Real.exp (κ * γ * Real.sqrt n) * Real.exp (-ξ * Real.sqrt n) := by
            rw [neg_neg]
            exact mul_le_mul_of_nonneg_left h_mu'_bd (Real.exp_nonneg _)
        _ = Real.exp ((κ * γ - ξ) * Real.sqrt n) := by
            rw [← Real.exp_add]; congr 1; ring
    have hEhi_sub : E_hi ⊆ {ω | ∃ r : ℕ, (π n).stopIdx ω = (r : WithTop ℕ) ∧
        κ * γ * Real.sqrt n ≤ pathLLR ν θ θ' r (aliceHist r ω)} :=
      fun _ ⟨r, hr, _, hllr⟩ ↦ ⟨r, hr, hllr⟩
    have hEhi_le := measureReal_mono (μ := μ) hEhi_sub
    linarith
  have htend1 : Tendsto (fun n : ℕ ↦ Real.exp (-ξ * Real.sqrt n)) atTop (𝓝 0) := by
    have hξ_pos : 0 < ξ := hγ_pos.trans hξ_gt
    refine Real.tendsto_exp_atBot.comp ?_
    have heq : (fun n : ℕ ↦ -ξ * Real.sqrt n) = fun n : ℕ ↦ -(ξ * Real.sqrt n) := by
      ext n; ring
    rw [heq]
    exact tendsto_neg_atTop_atBot.comp
      ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hξ_pos)
  have htend2 : Tendsto (fun n : ℕ ↦ Real.exp ((κ * γ - ξ) * Real.sqrt n)) atTop (𝓝 0) := by
    have hneg : 0 < ξ - κ * γ := sub_pos.mpr hlam_lt
    refine Real.tendsto_exp_atBot.comp ?_
    have hmul : Tendsto (fun n : ℕ ↦ (ξ - κ * γ) * Real.sqrt n) atTop atTop :=
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hneg
    have heq : (fun n : ℕ ↦ (κ * γ - ξ) * Real.sqrt n) =
        fun n : ℕ ↦ -((ξ - κ * γ) * Real.sqrt n) := by
      ext n; ring
    rw [heq]
    exact tendsto_neg_atTop_atBot.comp hmul
  have hlo_tend : Tendsto (fun n : ℕ ↦
      1 - Real.exp (-ξ * Real.sqrt n) - Real.exp ((κ * γ - ξ) * Real.sqrt n)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.sub htend1).sub htend2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_tend tendsto_const_nhds hev_bound
    (Eventually.of_forall fun _ ↦ measureReal_le_one)

end LLRConverse

section KLDrift

variable {K : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]

/-- Expected active-arm one-step KL drift `∑ x ≠ 0, P{x} * D(ν₀ x ‖ ν₁ x)` under action
distribution `P`. -/
@[expose] noncomputable def klDrift (P : Measure (Fin (K + 1)))
    (ν₀ ν₁ : Fin (K + 1) → Measure 𝒴) : ℝ :=
  ∑ x ∈ Finset.univ.filter (· ≠ 0), P.real {x} * (klDiv (ν₀ x) (ν₁ x)).toReal

lemma klDrift_def (P : Measure (Fin (K + 1))) (ν₀ ν₁ : Fin (K + 1) → Measure 𝒴) :
    klDrift P ν₀ ν₁ =
      ∑ x ∈ Finset.univ.filter (· ≠ 0), P.real {x} * (klDiv (ν₀ x) (ν₁ x)).toReal :=
  rfl

lemma klDrift_nonneg (P : Measure (Fin (K + 1))) (ν₀ ν₁ : Fin (K + 1) → Measure 𝒴) :
    0 ≤ klDrift P ν₀ ν₁ :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg measureReal_nonneg ENNReal.toReal_nonneg

private lemma klDrift_eq_sum_univ_of_null_eq_zero (P : Measure (Fin (K + 1)))
    (ν₀ ν₁ : Fin (K + 1) → Measure 𝒴) (h0 : klDiv (ν₀ 0) (ν₁ 0) = 0) :
    klDrift P ν₀ ν₁ = ∑ x : Fin (K + 1), P.real {x} * (klDiv (ν₀ x) (ν₁ x)).toReal := by
  rw [klDrift_def, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ≠ (0 : Fin (K + 1)))]
  have hzero : ∑ x ∈ Finset.univ.filter (fun x : Fin (K + 1) ↦ ¬ x ≠ 0),
      P.real {x} * (klDiv (ν₀ x) (ν₁ x)).toReal = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    obtain rfl : x = 0 := not_ne_iff.mp (Finset.mem_filter.mp hx).2
    simp [h0]
  linarith

private lemma actionSum_le_mul_klDrift (P : Measure (Fin (K + 1)))
    (ν₀ ν₁ : Fin (K + 1) → Measure 𝒴) {d_min : ℝ}
    (hmin : ∀ x ≠ 0, d_min ≤ (klDiv (ν₀ x) (ν₁ x)).toReal) :
    d_min * ∑ x ∈ Finset.univ.filter (· ≠ 0), P.real {x} ≤ klDrift P ν₀ ν₁ := by
  rw [klDrift_def, Finset.mul_sum]
  exact Finset.sum_le_sum fun x hx ↦
    (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left (hmin x (Finset.mem_filter.mp hx).2)
      measureReal_nonneg)

private lemma klDrift_le_mul_actionSum (P : Measure (Fin (K + 1)))
    (ν₀ ν₁ : Fin (K + 1) → Measure 𝒴) {d_max : ℝ}
    (hmax : ∀ x ≠ 0, (klDiv (ν₀ x) (ν₁ x)).toReal ≤ d_max) :
    klDrift P ν₀ ν₁ ≤ d_max * ∑ x ∈ Finset.univ.filter (· ≠ 0), P.real {x} := by
  rw [klDrift_def, Finset.mul_sum]
  exact Finset.sum_le_sum fun x hx ↦
    (mul_le_mul_of_nonneg_left (hmax x (Finset.mem_filter.mp hx).2) measureReal_nonneg).trans_eq
      (mul_comm _ _)

private lemma klDrift_le_ratio_mul_klDrift (P : Measure (Fin (K + 1)))
    (ν₀ ν₁ ν₂ : Fin (K + 1) → Measure 𝒴) {d_min d_max : ℝ} (hd_pos : 0 < d_min)
    (hd_max : 0 ≤ d_max)
    (hmax : ∀ x ≠ 0, (klDiv (ν₀ x) (ν₁ x)).toReal ≤ d_max)
    (hmin : ∀ x ≠ 0, d_min ≤ (klDiv (ν₀ x) (ν₂ x)).toReal) :
    klDrift P ν₀ ν₁ ≤ (d_max / d_min) * klDrift P ν₀ ν₂ := by
  have h1 := klDrift_le_mul_actionSum P ν₀ ν₁ hmax
  have h2 := actionSum_le_mul_klDrift P ν₀ ν₂ hmin
  calc klDrift P ν₀ ν₁ ≤ d_max * ∑ x ∈ Finset.univ.filter (· ≠ 0), P.real {x} := h1
    _ = (d_max / d_min) * (d_min * ∑ x ∈ Finset.univ.filter (· ≠ 0), P.real {x}) := by
        field_simp [hd_pos.ne']
    _ ≤ (d_max / d_min) * klDrift P ν₀ ν₂ :=
        mul_le_mul_of_nonneg_left h2 (div_nonneg hd_max hd_pos.le)

end KLDrift

section Lemma2AndLowerBound

variable {K : ℕ} {Θ 𝒴 𝒵 : Type*} [Fintype Θ] [Nonempty Θ]
  [MeasurableSpace 𝒴] [MeasurableSpace 𝒵] [MeasurableSpace Θ]

omit [Fintype Θ] [Nonempty Θ] [MeasurableSpace 𝒴] [MeasurableSpace 𝒵] [MeasurableSpace Θ] in
private lemma aliceHist_restrict_eq {k t : ℕ} (hkt : k ≤ t)
    (ω : ℕ → StepCoord K 𝒴 𝒵) :
    aliceHist k ω = restrictPrefix hkt (aliceHist t ω) := by
  funext ⟨i, _⟩; rfl

omit [Fintype Θ] [Nonempty Θ] in
private lemma stepLLR_zero_eq_of_klDiv_null_zero
    (π : Policy K 𝒴 Θ) (ν : Θ → Fin (K + 1) → Measure 𝒴)
    (q : Θ → Fin (K + 1) → Measure 𝒵)
    [∀ θ x, IsProbabilityMeasure (ν θ x)] [∀ θ x, IsProbabilityMeasure (q θ x)]
    (θ θ' : Θ) (hkl_null : klDiv (ν θ 0) (ν θ' 0) = 0) :
    ∀ᵐ ω ∂(trajLaw π (ν θ) (q θ)), ∀ i : ℕ, (ω i).1 = 0 →
      stepLLR ν θ θ' ((ω i).1, (ω i).2.1) = 0 := by
  have h0_eq : ν θ 0 = ν θ' 0 := klDiv_eq_zero_iff.mp hkl_null
  have hae : ∀ x : Fin (K + 1), ∀ᵐ y ∂(ν θ x), x = 0 → llr (ν θ x) (ν θ' x) y = 0 := fun x ↦ by
    by_cases hx : x = 0
    · subst hx; rw [h0_eq]
      exact (llr_self (ν θ' 0)).mono fun _ hy _ ↦ hy
    · exact ae_of_all _ fun _ h ↦ absurd h hx
  filter_upwards [trajLaw_ae_step_y π (ν θ) (q θ)
    (fun x y ↦ x = 0 → llr (ν θ x) (ν θ' x) y = 0)
    (fun x ↦ by
      by_cases hx : x = 0
      · simp only [hx, true_implies]
        exact measurableSet_eq_fun (measurable_llr _ _) measurable_const
      · simp [hx])
    hae] with ω hω i hi
  exact hω i hi

private noncomputable def estepPref (π₀ : Policy K 𝒴 Θ) (ν : Θ → Fin (K + 1) → Measure 𝒴)
    (θ θ'' : Θ) (k : ℕ) (h : Iic k → Fin (K + 1) × 𝒴) : ℝ :=
  ∑ x : Fin (K + 1), (π₀.effectiveCtrl k h).real {x} * (klDiv (ν θ x) (ν θ'' x)).toReal

omit [Fintype Θ] [Nonempty Θ] [MeasurableSpace 𝒵] in
private lemma measurable_estepPref (π₀ : Policy K 𝒴 Θ) (ν : Θ → Fin (K + 1) → Measure 𝒴)
    (θ θ'' : Θ) (k : ℕ) : Measurable (estepPref π₀ ν θ θ'' k) :=
  Finset.measurable_sum _ fun x _ ↦
    ((Kernel.measurable_coe (π₀.effectiveCtrl k)
      (measurableSet_singleton x)).ennreal_toReal).mul_const _

private noncomputable def cumEstepPref (π₀ : Policy K 𝒴 Θ) (ν : Θ → Fin (K + 1) → Measure 𝒴)
    (θ θ'' : Θ) (m t : ℕ) (hm : m ≤ t + 1) (h : Iic t → Fin (K + 1) × 𝒴) : ℝ :=
  ∑ j : Fin m, estepPref π₀ ν θ θ'' j.1
    (restrictPrefix (Nat.lt_succ_iff.mp (j.2.trans_le hm)) h)

omit [Fintype Θ] [Nonempty Θ] [MeasurableSpace 𝒵] in
private lemma measurable_cumEstepPref (π₀ : Policy K 𝒴 Θ) (ν : Θ → Fin (K + 1) → Measure 𝒴)
    (θ θ'' : Θ) {m t : ℕ} (hm : m ≤ t + 1) :
    Measurable (cumEstepPref π₀ ν θ θ'' m t hm) :=
  Finset.measurable_sum _ fun j _ ↦
    (measurable_estepPref π₀ ν θ θ'' j.1).comp
      (measurable_frestrictLe₂ (X := fun _ : ℕ ↦ Fin (K + 1) × 𝒴)
        (Nat.lt_succ_iff.mp (j.2.trans_le hm)))

omit [Fintype Θ] [Nonempty Θ] [MeasurableSpace 𝒵] in
private lemma cumEstepPref_aliceHist (π₀ : Policy K 𝒴 Θ) (ν : Θ → Fin (K + 1) → Measure 𝒴)
    (θ θ'' : Θ) {m t : ℕ} (hm : m ≤ t + 1) (ω : ℕ → StepCoord K 𝒴 𝒵) :
    cumEstepPref π₀ ν θ θ'' m t hm (aliceHist t ω) =
      ∑ j ∈ Finset.range m, estepPref π₀ ν θ θ'' j (aliceHist j ω) := by
  dsimp only [cumEstepPref]
  rw [← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [← aliceHist_restrict_eq (Nat.lt_succ_iff.mp (j.2.trans_le hm)) ω]

omit [Fintype Θ] [Nonempty Θ] in
private lemma trajLaw_real_couple_le_stopIdx (π : Policy K 𝒴 Θ) (ν : Fin (K + 1) → Measure 𝒴)
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (ν x)]
    [∀ x, IsProbabilityMeasure (q x)] {t : ℕ} {P : (Iic t → StepCoord K 𝒴 𝒵) → Prop}
    (hPm : MeasurableSet {h | P h}) :
    (trajLaw π ν q).real {ω | (t : WithTop ℕ) ≤ π.stopIdx ω ∧ P (frestrictLe t ω)} =
      (trajLaw π.dummyPolicy ν q).real
        {ω | (t : WithTop ℕ) ≤ π.stopIdx ω ∧ P (frestrictLe t ω)} := by
  let B : Set (Iic t → StepCoord K 𝒴 𝒵) := {h | π.notStoppedBefore t h ∧ P h}
  have hBm : MeasurableSet B := (π.measurableSet_notStoppedBefore t).inter hPm
  have hpre : {ω : ℕ → StepCoord K 𝒴 𝒵 |
      (t : WithTop ℕ) ≤ π.stopIdx ω ∧ P (frestrictLe t ω)} = frestrictLe t ⁻¹' B := by
    ext ω; simp [B, ← π.notStoppedBefore_frestrictLe_iff t ω]
  rw [hpre, Measure.real_def, Measure.real_def,
    trajLaw_eq_dummyPolicy_of_le_stopIdx π ν q hBm (fun _ hh ↦ hh.1)]

private noncomputable def truncStopBound (ρ γ : ℝ) (n : ℕ) (d : ℝ) : ℕ :=
  if d = 0 then n else min n (Nat.floor (ρ * γ * Real.sqrt n / d))

private lemma lem2_stopTime_ge_trunc [MeasurableSingletonClass Θ]
    (hK : 1 ≤ K)
    (π : ℕ → Policy K 𝒴 Θ) (ν : Θ → Fin (K + 1) → Measure 𝒴)
    (q : Θ → Fin (K + 1) → Measure 𝒵)
    [∀ θ x, IsProbabilityMeasure (ν θ x)] [∀ θ x, IsProbabilityMeasure (q θ x)]
    (P_X : ℕ → Θ → Measure (Fin (K + 1))) [∀ n θ, IsProbabilityMeasure (P_X n θ)]
    (hML : ∀ n, IsMLControlPolicy (π n) ν (P_X n))
    (hkl_fin : ∀ θ₁ θ₂ x, klDiv (ν θ₁ x) (ν θ₂ x) ≠ ∞)
    (hkl_pos : ∀ θ₁ θ₂, θ₁ ≠ θ₂ → ∀ x ≠ 0, 0 < klDiv (ν θ₁ x) (ν θ₂ x))
    (hkl_null : ∀ θ₁ θ₂, klDiv (ν θ₁ 0) (ν θ₂ 0) = 0)
    {M : ℝ} (hM_pos : 0 < M)
    (hM_bdd : ∀ θ₁ θ₂ x, ∀ᵐ y ∂(ν θ₁ x), |llr (ν θ₁ x) (ν θ₂ x) y| ≤ M)
    {γ : ℝ} (hγ_pos : 0 < γ) (hγ_lt : (γ : EReal) < exponentP1 π ν q)
    {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_lt : ρ < 1)
    (θ θ' : Θ) (hθ' : θ' ≠ θ) :
    Tendsto (fun n : ℕ ↦ (trajLaw (π n) (ν θ) (q θ)).real
      {ω | (π n).stopIdx ω <
        ((truncStopBound ρ γ n (klDrift (P_X n θ) (ν θ) (ν θ')) : ℕ) : WithTop ℕ)})
      atTop (𝓝 0) := by
  classical
  have hac : ∀ θ₁ θ₂ x, ν θ₁ x ≪ ν θ₂ x :=
    fun θ₁ θ₂ x ↦ (klDiv_ne_top_iff.mp (hkl_fin θ₁ θ₂ x)).1
  let nonNullActs : Finset (Fin (K + 1)) := Finset.univ.filter (· ≠ 0)
  have hact_ne : nonNullActs.Nonempty := ⟨⟨1, by omega⟩, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by simp [Fin.ext_iff]⟩⟩
  let alt : Finset Θ := Finset.univ.filter (· ≠ θ)
  have halt : alt.Nonempty := ⟨θ', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hθ'⟩⟩
  let pairs := alt ×ˢ nonNullActs
  let d_min : ℝ := pairs.inf' (halt.product hact_ne) fun p ↦ (klDiv (ν θ p.2) (ν p.1 p.2)).toReal
  let d_max : ℝ := pairs.sup' (halt.product hact_ne) fun p ↦ (klDiv (ν θ p.2) (ν p.1 p.2)).toReal
  have hd_pos : 0 < d_min := (Finset.lt_inf'_iff _).mpr fun p hp ↦
    ENNReal.toReal_pos (hkl_pos θ p.1 (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2.symm
      p.2 (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2).ne' (hkl_fin θ p.1 p.2)
  have hd_max_nn : 0 ≤ d_max :=
    hd_pos.le.trans ((Finset.inf'_le (s := pairs)
      (fun p ↦ (klDiv (ν θ p.2) (ν p.1 p.2)).toReal) (halt.product hact_ne).choose_spec).trans
      (Finset.le_sup' (s := pairs)
        (fun p ↦ (klDiv (ν θ p.2) (ν p.1 p.2)).toReal) (halt.product hact_ne).choose_spec))
  have hkl_min : ∀ θ'' ≠ θ, ∀ x ≠ 0, d_min ≤ (klDiv (ν θ x) (ν θ'' x)).toReal :=
    fun θ'' hθ'' x hx ↦ Finset.inf'_le (b := (θ'', x))
      (fun p : Θ × Fin (K + 1) ↦ (klDiv (ν θ p.2) (ν p.1 p.2)).toReal)
      (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hθ''⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩)
  have hkl_max : ∀ θ'' ≠ θ, ∀ x ≠ 0, (klDiv (ν θ x) (ν θ'' x)).toReal ≤ d_max :=
    fun θ'' hθ'' x hx ↦ Finset.le_sup' (b := (θ'', x))
      (fun p : Θ × Fin (K + 1) ↦ (klDiv (ν θ p.2) (ν p.1 p.2)).toReal)
      (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hθ''⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩)
  have hkl0_int : ∀ θ'' : Θ, ∀ x : Fin (K + 1),
      (klDiv (ν θ x) (ν θ'' x)).toReal = ∫ y, llr (ν θ x) (ν θ'' x) y ∂(ν θ x) :=
    fun θ'' x ↦ (toReal_klDiv_eq_integral_llr_and_le (hkl_fin θ θ'' x) (hM_bdd θ θ'' x)).2.1
  let κ : ℝ := (1 + ρ) / 2
  have hκ_lt : κ < 1 := by dsimp [κ]; linarith
  have hκρ_pos : 0 < κ - ρ := by dsimp [κ]; linarith
  have hllr_lim := llr_lower_bound_of_lt_exponentP1 π ν q hkl_fin hγ_pos hγ_lt hκ_lt θ θ' hθ'
  have hlam_ex : ∀ θ'' : Θ, ∃ lam : ℝ, 0 < lam ∧ ∀ (π₀ : Policy K 𝒴 Θ) (D Γ : ℝ) (r : ℕ),
      0 ≤ D → (trajLaw π₀ (ν θ) (q θ)).real {ω | pathLLR ν θ θ'' r (aliceHist r ω) ≤ Γ ∧
        D ≤ ∑ k ∈ Finset.range r, ∑ x : Fin (K + 1),
          (π₀.effectiveCtrl k (aliceHist k ω)).real {x} * (klDiv (ν θ x) (ν θ'' x)).toReal} ≤
        Real.exp (lam * (M + Γ) - (lam / 2) * D) := fun θ'' ↦
    pathLLR_le_and_cumDrift_ge_prob_le ν q θ θ'' (hkl_fin θ θ'') hM_pos (hM_bdd θ θ'')
  choose lam hlam_pos hlam_bd using hlam_ex
  obtain ⟨C_var, hC_pos, hC_le⟩ :=
    integrable_llr_sq_le_mul_klDiv (ν θ) (ν' := ν θ') (hkl_fin θ θ') hM_pos (hM_bdd θ θ')
  let C_rat : ℝ := d_max / d_min
  let C_bad : ℝ := (alt.card : ℝ) * C_rat
  let lam_min : ℝ := alt.inf' halt lam
  let lam_max : ℝ := alt.sup' halt lam
  have hlam_min_pos : 0 < lam_min := (Finset.lt_inf'_iff _).mpr fun θ'' _ ↦ hlam_pos θ''
  let δ_fr : ℝ := (κ - ρ) * γ / 2
  let c_fr : ℝ := δ_fr ^ 2 / (2 * (C_var * (ρ * γ + 1) + 2 * M * δ_fr / 3))
  have hc_fr_pos : 0 < c_fr := by positivity
  have h1_m_lim : Tendsto (fun n : ℕ ↦ 1 - (trajLaw (π n) (ν θ) (q θ)).real
      {ω | ∃ r : ℕ, (π n).stopIdx ω = (r : WithTop ℕ) ∧
        κ * γ * Real.sqrt n ≤ pathLLR ν θ θ' r (aliceHist r ω)}) atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hllr_lim
  have hbad_lim : Tendsto (fun n : ℕ ↦ (alt.card : ℝ) * (n : ℝ) *
      Real.exp (lam_max * M - (lam_min / 2) * (n : ℝ) ^ (1 / 4 : ℝ))) atTop (𝓝 0) := by
    have heq : (fun n : ℕ ↦ (alt.card : ℝ) * (n : ℝ) *
        Real.exp (lam_max * M - (lam_min / 2) * (n : ℝ) ^ (1 / 4 : ℝ))) =
        fun n : ℕ ↦ ((alt.card : ℝ) * Real.exp (lam_max * M)) *
          ((n : ℝ) ^ (1 : ℝ) * Real.exp (-(lam_min / 2) * (n : ℝ) ^ (1 / 4 : ℝ))) := by
      ext n; rw [Real.rpow_one, sub_eq_add_neg, Real.exp_add, neg_mul]; ring
    rw [heq]
    simpa using (tendsto_rpow_mul_exp_neg_rpow (γ := 1) (c := lam_min / 2)
      (ε := 1 / 4) (by positivity) (by norm_num)).const_mul _
  have hfr_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.exp (-c_fr * Real.sqrt n)) atTop (𝓝 0) :=
    (tendsto_rpow_mul_exp_neg_rpow (γ := 1) hc_fr_pos (by norm_num : (0 : ℝ) < 1 / 2)).congr' (by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n _
      rw [Real.rpow_one, ← Real.sqrt_eq_rpow])
  have hgap_ev : ∀ᶠ n : ℕ in atTop,
      C_bad * ((n : ℝ) ^ (1 / 4 : ℝ) + d_max) + M ≤ ((κ - ρ) * γ / 2) * Real.sqrt n ∧
        C_bad * ((n : ℝ) ^ (1 / 4 : ℝ) + d_max) ≤ Real.sqrt n := by
    have hrpow_div : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt n) atTop (𝓝 0) := by
      have heq : (fun n : ℕ ↦ ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹) =ᶠ[atTop]
          fun n : ℕ ↦ (n : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt n := by
        filter_upwards [eventually_ge_atTop (1 : ℕ)] with n _
        have hn_pos : (0 : ℝ) < n := by positivity
        rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hn_pos, ← Real.rpow_neg hn_pos.le]
        congr 1; norm_num
      exact (tendsto_inv_atTop_zero.comp
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
          tendsto_natCast_atTop_atTop)).congr' heq
    let eps := min 1 ((κ - ρ) * γ / 2)
    have heps_pos : 0 < eps := lt_min one_pos (by positivity)
    have h1 := hrpow_div.eventually (gt_mem_nhds (by positivity : 0 < eps / (2 * (C_bad + 1))))
    have h2 := (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
      ((C_bad * d_max + M) / (eps / 2))
    filter_upwards [eventually_ge_atTop (1 : ℕ), h1, h2] with n hn hrp hsq
    have hsq_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by positivity)
    have hC_bad_nn : 0 ≤ C_bad := mul_nonneg (Nat.cast_nonneg _) (div_nonneg hd_max_nn hd_pos.le)
    have hrp1 : C_bad * (n : ℝ) ^ (1 / 4 : ℝ) ≤ (eps / 2) * Real.sqrt n := by
      have hdiv : (n : ℝ) ^ (1 / 4 : ℝ) < (eps / (2 * (C_bad + 1))) * Real.sqrt n :=
        (div_lt_iff₀ hsq_pos).mp hrp
      have hrp_nn : 0 ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg n) _
      nlinarith [show (C_bad + 1) * (eps / (2 * (C_bad + 1))) = eps / 2 by
        field_simp [show C_bad + 1 ≠ 0 by linarith]]
    have hcdm : C_bad * d_max + M ≤ (eps / 2) * Real.sqrt n :=
      ((div_le_iff₀ (half_pos heps_pos)).mp hsq).trans_eq (by dsimp [Function.comp_apply]; ring)
    have he1 : eps * Real.sqrt n ≤ ((κ - ρ) * γ / 2) * Real.sqrt n :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hsq_pos.le
    have he2 : eps * Real.sqrt n ≤ Real.sqrt n :=
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hsq_pos.le).trans_eq (one_mul _)
    exact ⟨by linarith, by linarith [hM_pos]⟩
  let g_ub : ℕ → ℝ := fun n ↦
    (1 - (trajLaw (π n) (ν θ) (q θ)).real {ω | ∃ r : ℕ, (π n).stopIdx ω = (r : WithTop ℕ) ∧
      κ * γ * Real.sqrt n ≤ pathLLR ν θ θ' r (aliceHist r ω)}) +
    (alt.card : ℝ) * (n : ℝ) *
      Real.exp (lam_max * M - (lam_min / 2) * (n : ℝ) ^ (1 / 4 : ℝ)) +
    (n : ℝ) * Real.exp (-c_fr * Real.sqrt n)
  have hg_lim : Tendsto g_ub atTop (𝓝 0) := by
    simpa [g_ub] using (h1_m_lim.add hbad_lim).add hfr_lim
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hg_lim
  filter_upwards [eventually_ge_atTop (1 : ℕ), hgap_ev] with n hn ⟨hgap1, hgap2⟩
  let m_n : ℕ := truncStopBound ρ γ n (klDrift (P_X n θ) (ν θ) (ν θ'))
  have hm_le_n : m_n ≤ n := by
    dsimp only [m_n, truncStopBound]; split_ifs <;> [exact le_rfl; exact min_le_left _ _]
  let μ := trajLaw (π n) (ν θ) (q θ)
  let μ_dum := trajLaw (π n).dummyPolicy (ν θ) (q θ)
  let Estep : Θ → ℕ → (ℕ → StepCoord K 𝒴 𝒵) → ℝ := fun θ'' k ω ↦
    estepPref (π n).dummyPolicy ν θ θ'' k (aliceHist k ω)
  have hEstep_nn : ∀ θ'' k ω, 0 ≤ Estep θ'' k ω := fun _ _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg measureReal_nonneg ENNReal.toReal_nonneg
  have hEstep_eq_klDrift : ∀ θ'' k ω,
      Estep θ'' k ω = klDrift (P_X n (mlEst ν k (aliceHist k ω))) (ν θ) (ν θ'') :=
    fun θ'' k ω ↦ by
      dsimp only [Estep, estepPref]
      rw [Policy.effectiveCtrl_dummyPolicy, (IsMLControlPolicy_def _ _ _).mp (hML n) k _,
        klDrift_eq_sum_univ_of_null_eq_zero _ _ _ (hkl_null θ θ'')]
  have hEstep_le_dmax : ∀ θ'' k ω, θ'' ≠ θ → Estep θ'' k ω ≤ d_max := fun θ'' k ω hθ'' ↦ by
    rw [hEstep_eq_klDrift θ'' k ω]
    have hsum1 : ∑ x ∈ Finset.univ.filter (· ≠ (0 : Fin (K + 1))),
        (P_X n (mlEst ν k (aliceHist k ω))).real {x} ≤ 1 := by
      have hu : ∑ x : Fin (K + 1), (P_X n (mlEst ν k (aliceHist k ω))).real {x} = 1 := by
        rw [← measureReal_biUnion_finset (s := Finset.univ)
            (f := fun x : Fin (K + 1) ↦ ({x} : Set (Fin (K + 1))))
            (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
            (fun x _ ↦ measurableSet_singleton x),
          show (⋃ x ∈ Finset.univ, ({x} : Set (Fin (K + 1)))) = Set.univ from by ext x; simp,
          probReal_univ]
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ ↦ measureReal_nonneg).trans_eq hu
    exact (klDrift_le_mul_actionSum _ _ _ (hkl_max θ'' hθ'')).trans
      (mul_le_of_le_one_right hd_max_nn hsum1)
  let cumBound : ℝ := ρ * γ * Real.sqrt n + C_bad * ((n : ℝ) ^ (1 / 4 : ℝ) + d_max)
  have hcumBound_nn : 0 ≤ cumBound :=
    add_nonneg (by positivity) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (div_nonneg hd_max_nn hd_pos.le)) (add_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        hd_max_nn))
  let okPrefix : (k : ℕ) → (Iic k → Fin (K + 1) × 𝒴) → Prop := fun k h ↦
    cumEstepPref (π n).dummyPolicy ν θ θ' (k + 1) k le_rfl h ≤ cumBound
  have hok_meas : ∀ k, MeasurableSet {h | okPrefix k h} := fun k ↦
    measurableSet_le (measurable_cumEstepPref (π n).dummyPolicy ν θ θ' le_rfl) measurable_const
  let gate : (k : ℕ) → (Iic k → Fin (K + 1) × 𝒴) → ℝ := fun k h ↦ if okPrefix k h then 1 else 0
  have hgate_meas : ∀ k, Measurable (gate k) := fun k ↦
    Measurable.ite (hok_meas k) measurable_const measurable_const
  have hgate_bdd : ∀ k h, 0 ≤ gate k h ∧ gate k h ≤ 1 := fun k h ↦ by
    dsimp only [gate]; split_ifs <;> norm_num
  let E_llr : Set (ℕ → StepCoord K 𝒴 𝒵) :=
    {ω | ∃ r : ℕ, (π n).stopIdx ω = (r : WithTop ℕ) ∧
      κ * γ * Real.sqrt n ≤ pathLLR ν θ θ' r (aliceHist r ω)}
  let E_lt : Set (ℕ → StepCoord K 𝒴 𝒵) := {ω | (π n).stopIdx ω < (m_n : WithTop ℕ)}
  have hE_llr_meas : MeasurableSet E_llr := by
    rw [show E_llr = ⋃ r : ℕ, {ω | (π n).stopIdx ω = (r : WithTop ℕ)} ∩
        ((fun ω ↦ pathLLR ν θ θ' r (aliceHist r ω)) ⁻¹' Set.Ici (κ * γ * Real.sqrt n)) from by
      ext ω; simp [E_llr]]
    exact MeasurableSet.iUnion fun r ↦
      ((π n).isStoppingTime_stopIdx.measurable' (measurableSet_singleton _)).inter
        (((measurable_pathLLR ν θ θ' r).comp (measurable_aliceHist r)) measurableSet_Ici)
  let E_join : Set (ℕ → StepCoord K 𝒴 𝒵) :=
    {ω | ∃ t < m_n, (π n).stopIdx ω = (t : WithTop ℕ) ∧
      κ * γ * Real.sqrt n ≤ pathLLR ν θ θ' t (aliceHist t ω)}
  have hE_lt_bd : μ.real E_lt ≤ (1 - μ.real E_llr) + μ.real E_join := by
    have hE_sub : E_lt ⊆ E_llrᶜ ∪ E_join := fun ω hlt ↦ by
      by_cases hllr : ω ∈ E_llr
      · obtain ⟨r, hr, hge⟩ := hllr
        change (π n).stopIdx ω < (m_n : WithTop ℕ) at hlt; rw [hr, Nat.cast_lt] at hlt
        exact Or.inr ⟨r, hlt, hr, hge⟩
      · exact Or.inl hllr
    exact (measureReal_mono hE_sub).trans ((measureReal_union_le _ _).trans_eq (by
      rw [measureReal_compl hE_llr_meas, probReal_univ]))
  let E_bad_at : Θ → ℕ → Set (ℕ → StepCoord K 𝒴 𝒵) := fun θ'' k ↦
    {ω | pathLLR ν θ θ'' k (aliceHist k ω) ≤ 0 ∧
      (n : ℝ) ^ (1 / 4 : ℝ) ≤ ∑ j ∈ Finset.range k, Estep θ'' j ω}
  let E_bad_le : Set (ℕ → StepCoord K 𝒴 𝒵) :=
    ⋃ θ'' ∈ alt, ⋃ k ∈ Finset.range n,
      {ω | (k : WithTop ℕ) ≤ (π n).stopIdx ω ∧ ω ∈ E_bad_at θ'' k}
  have hEbad_le_bd : μ.real E_bad_le ≤ (alt.card : ℝ) * (n : ℝ) *
      Real.exp (lam_max * M - (lam_min / 2) * (n : ℝ) ^ (1 / 4 : ℝ)) := by
    have h1_real : μ.real E_bad_le ≤ ∑ θ'' ∈ alt, ∑ k ∈ Finset.range n,
        μ.real {ω | (k : WithTop ℕ) ≤ (π n).stopIdx ω ∧ ω ∈ E_bad_at θ'' k} :=
      (measureReal_biUnion_finset_le alt _).trans (Finset.sum_le_sum fun _ _ ↦
        measureReal_biUnion_finset_le (Finset.range n) _)
    have h2 : ∀ θ'' ∈ alt, ∀ k ∈ Finset.range n,
        μ.real {ω | (k : WithTop ℕ) ≤ (π n).stopIdx ω ∧ ω ∈ E_bad_at θ'' k} ≤
          Real.exp (lam_max * M - (lam_min / 2) * (n : ℝ) ^ (1 / 4 : ℝ)) := fun θ'' hθ'' k _ ↦ by
      let P_k (h : Iic k → StepCoord K 𝒴 𝒵) : Prop :=
        pathLLR ν θ θ'' k (alicePrefix k h) ≤ 0 ∧ (n : ℝ) ^ (1 / 4 : ℝ) ≤
          cumEstepPref (π n).dummyPolicy ν θ θ'' k k (Nat.le_succ k) (alicePrefix k h)
      have hPm : MeasurableSet {h | P_k h} :=
        (measurableSet_le ((measurable_pathLLR ν θ θ'' k).comp (measurable_alicePrefix k))
          measurable_const).inter
          (measurableSet_le measurable_const ((measurable_cumEstepPref (π n).dummyPolicy ν θ θ''
            (Nat.le_succ k)).comp (measurable_alicePrefix k)))
      have heq : {ω : ℕ → StepCoord K 𝒴 𝒵 | (k : WithTop ℕ) ≤ (π n).stopIdx ω ∧
          ω ∈ E_bad_at θ'' k} = {ω | (k : WithTop ℕ) ≤ (π n).stopIdx ω ∧
          P_k (frestrictLe k ω)} := by
        ext ω; simp only [Set.mem_ofPred_eq, E_bad_at, P_k, Estep]
        rw [show alicePrefix k (frestrictLe k ω) = aliceHist k ω from rfl,
          cumEstepPref_aliceHist]
      rw [heq, trajLaw_real_couple_le_stopIdx (π n) (ν θ) (q θ) hPm]
      have hsub_lam : {ω : ℕ → StepCoord K 𝒴 𝒵 |
            (k : WithTop ℕ) ≤ (π n).stopIdx ω ∧ P_k (frestrictLe k ω)} ⊆
          {ω | pathLLR ν θ θ'' k (aliceHist k ω) ≤ 0 ∧
            (n : ℝ) ^ (1 / 4 : ℝ) ≤ ∑ j ∈ Finset.range k, ∑ x : Fin (K + 1),
              ((π n).dummyPolicy.effectiveCtrl j (aliceHist j ω)).real {x} *
                (klDiv (ν θ x) (ν θ'' x)).toReal} := fun ω hω ↦ by
        have hP := hω.2; dsimp only [P_k] at hP
        rwa [show alicePrefix k (frestrictLe k ω) = aliceHist k ω from rfl,
          cumEstepPref_aliceHist] at hP
      have hlam_inst := hlam_bd θ'' (π n).dummyPolicy ((n : ℝ) ^ (1 / 4 : ℝ)) 0 k (by positivity)
      simp only [add_zero] at hlam_inst
      refine (measureReal_mono hsub_lam).trans (hlam_inst.trans (Real.exp_le_exp.mpr ?_))
      have hlam_min_le : lam_min ≤ lam θ'' := Finset.inf'_le lam hθ''
      have hlam_le_max : lam θ'' ≤ lam_max := Finset.le_sup' lam hθ''
      nlinarith [hM_pos, Real.rpow_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) (1 / 4 : ℝ)]
    refine h1_real.trans ((Finset.sum_le_sum fun θ'' hθ'' ↦
      Finset.sum_le_sum fun k hk ↦ h2 θ'' hθ'' k hk).trans ?_)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]; rfl
  let E_bad_before : ℕ → Set (ℕ → StepCoord K 𝒴 𝒵) := fun t ↦
    ⋃ θ'' ∈ alt, ⋃ k ∈ Finset.range t, E_bad_at θ'' k
  have h_not_bad_before_implies_ok : ∀ t < m_n, ∀ᵐ ω ∂μ_dum,
      ω ∉ E_bad_before t → ∀ k < t, okPrefix k (aliceHist k ω) := fun t ht ↦ by
    filter_upwards [trajLaw_ae_mlEst_eq_imp_pathLLR_nonpos (π n).dummyPolicy ν q hac θ] with
      ω hml hnot_bad k hk
    dsimp only [okPrefix]; rw [cumEstepPref_aliceHist]
    let S_good := (Finset.range (k + 1)).filter fun j ↦ mlEst ν j (aliceHist j ω) = θ
    let S_alt (θ'' : Θ) := (Finset.range (k + 1)).filter fun j ↦ mlEst ν j (aliceHist j ω) = θ''
    have hsplit : ∑ j ∈ Finset.range (k + 1), Estep θ' j ω =
        ∑ j ∈ S_good, Estep θ' j ω + ∑ θ'' ∈ alt, ∑ j ∈ S_alt θ'', Estep θ' j ω := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (k + 1))
        (fun j ↦ mlEst ν j (aliceHist j ω) = θ)]
      congr 1
      have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.range (k + 1)).filter
        (fun j ↦ mlEst ν j (aliceHist j ω) ≠ θ)) (t := alt)
        (g := fun j ↦ mlEst ν j (aliceHist j ω)) (f := fun j ↦ Estep θ' j ω)
        (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
      rw [← hfib]
      refine Finset.sum_congr rfl fun θ'' hθ'' ↦ Finset.sum_congr (by
        ext j; simp only [Finset.mem_filter, Finset.mem_range, S_alt]
        exact ⟨fun ⟨⟨hj1, _⟩, hj2⟩ ↦ ⟨hj1, hj2⟩,
          fun ⟨hj1, hj2⟩ ↦ ⟨⟨hj1, hj2.symm ▸ (Finset.mem_filter.mp hθ'').2⟩, hj2⟩⟩) fun _ _ ↦ rfl
    have hS_good_le : ∑ j ∈ S_good, Estep θ' j ω ≤ ρ * γ * Real.sqrt n := by
      rw [Finset.sum_congr rfl fun j hj ↦ by
          rw [hEstep_eq_klDrift θ' j ω, (Finset.mem_filter.mp hj).2],
        Finset.sum_const, nsmul_eq_mul]
      rcases eq_or_ne (klDrift (P_X n θ) (ν θ) (ν θ')) 0 with h0 | hpos
      · rw [h0, mul_zero]; positivity
      · have hdpos : 0 < klDrift (P_X n θ) (ν θ) (ν θ') :=
          lt_of_le_of_ne (klDrift_nonneg _ _ _) (Ne.symm hpos)
        have hm_eq : m_n ≤ Nat.floor (ρ * γ * Real.sqrt n / klDrift (P_X n θ) (ν θ) (ν θ')) := by
          dsimp only [m_n, truncStopBound]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpos]; exact min_le_right _ _
        have hcard_le : (S_good.card : ℝ) ≤
            ρ * γ * Real.sqrt n / klDrift (P_X n θ) (ν θ) (ν θ') := by
          have hk1 : S_good.card ≤ k + 1 :=
            (Finset.card_filter_le _ _).trans_eq (Finset.card_range (k + 1))
          have hk_le := hk1.trans ((Nat.succ_le_of_lt (hk.trans ht)).trans hm_eq)
          exact (Nat.cast_le.mpr hk_le).trans (Nat.floor_le (by positivity))
        simpa [div_mul_cancel₀ _ hpos] using mul_le_mul_of_nonneg_right hcard_le hdpos.le
    have hS_alt_le : ∀ θ'' ∈ alt, ∑ j ∈ S_alt θ'', Estep θ' j ω ≤
        C_rat * ((n : ℝ) ^ (1 / 4 : ℝ) + d_max) := fun θ'' hθ'' ↦ by
      have hθ''_ne : θ'' ≠ θ := (Finset.mem_filter.mp hθ'').2
      by_cases hne_s : (S_alt θ'').Nonempty
      · let k_max := (S_alt θ'').max' hne_s
        have hk_mem := Finset.max'_mem (S_alt θ'') hne_s
        have hk_lt_t : k_max < t := by
          have := Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1; omega
        have hk_ml : mlEst ν k_max (aliceHist k_max ω) = θ'' := (Finset.mem_filter.mp hk_mem).2
        have hrest_le : ∑ j ∈ (S_alt θ'').erase k_max, Estep θ' j ω ≤
            C_rat * (n : ℝ) ^ (1 / 4 : ℝ) := by
          have hterm_le : ∀ j ∈ (S_alt θ'').erase k_max, Estep θ' j ω ≤ C_rat * Estep θ'' j ω :=
            fun j hj ↦ by
              rw [hEstep_eq_klDrift θ' j ω, hEstep_eq_klDrift θ'' j ω,
                (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2]
              exact klDrift_le_ratio_mul_klDrift (P_X n θ'') (ν θ) (ν θ') (ν θ'')
                hd_pos hd_max_nn (hkl_max θ' hθ') (hkl_min θ'' hθ''_ne)
          have hsum_est : ∑ j ∈ (S_alt θ'').erase k_max, Estep θ'' j ω ≤
              ∑ m ∈ Finset.range k_max, Estep θ'' m ω :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ Finset.mem_range.mpr <|
              lt_of_le_of_ne (Finset.le_max' _ j (Finset.mem_of_mem_erase hj))
                (Finset.mem_erase.mp hj).1) fun m _ _ ↦ hEstep_nn θ'' m ω
          have hlt_pow : ∑ m ∈ Finset.range k_max, Estep θ'' m ω < (n : ℝ) ^ (1 / 4 : ℝ) := by
            by_contra! hge
            exact hnot_bad (Set.mem_biUnion hθ'' (Set.mem_biUnion (Finset.mem_range.mpr hk_lt_t)
              ⟨hml k_max θ θ'' hk_ml, hge⟩))
          calc ∑ j ∈ (S_alt θ'').erase k_max, Estep θ' j ω
              ≤ C_rat * ∑ j ∈ (S_alt θ'').erase k_max, Estep θ'' j ω := by
                rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm_le
            _ ≤ C_rat * (n : ℝ) ^ (1 / 4 : ℝ) :=
                mul_le_mul_of_nonneg_left (hsum_est.trans hlt_pow.le)
                  (div_nonneg hd_max_nn hd_pos.le)
        have hlast_le : Estep θ' k_max ω ≤ C_rat * d_max := by
          rw [hEstep_eq_klDrift θ' k_max ω, hk_ml]
          have hle1 := klDrift_le_ratio_mul_klDrift (P_X n θ'') (ν θ) (ν θ') (ν θ'')
            hd_pos hd_max_nn (hkl_max θ' hθ') (hkl_min θ'' hθ''_ne)
          have hle2 : klDrift (P_X n θ'') (ν θ) (ν θ'') ≤ d_max := by
            have := hEstep_le_dmax θ'' k_max ω hθ''_ne
            rwa [hEstep_eq_klDrift θ'' k_max ω, hk_ml] at this
          exact hle1.trans (mul_le_mul_of_nonneg_left hle2 (div_nonneg hd_max_nn hd_pos.le))
        rw [← Finset.sum_erase_add _ _ hk_mem]; linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne_s, Finset.sum_empty]
        exact mul_nonneg (div_nonneg hd_max_nn hd_pos.le)
          (add_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hd_max_nn)
    have halt_sum_le : ∑ θ'' ∈ alt, ∑ j ∈ S_alt θ'', Estep θ' j ω ≤
        C_bad * ((n : ℝ) ^ (1 / 4 : ℝ) + d_max) :=
      (Finset.sum_le_sum hS_alt_le).trans_eq (by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc])
    linarith
  have hS_t_bd : ∀ t < m_n, μ_dum.real {ω | ω ∉ E_bad_before t ∧
      κ * γ * Real.sqrt n ≤ pathLLR ν θ θ' t (aliceHist t ω)} ≤
      Real.exp (-c_fr * Real.sqrt n) := fun t ht ↦ by
    let g_step : Fin (K + 1) × 𝒴 → ℝ := fun s ↦ -stepLLR ν θ θ' s
    have hg_meas : Measurable g_step := (measurable_stepLLR ν θ θ').neg
    have hg_bdd : ∀ x : Fin (K + 1), ∀ᵐ y ∂(ν θ x), |g_step (x, y)| ≤ M := fun x ↦
      (hM_bdd θ θ' x).mono fun _ hy ↦ by dsimp only [g_step]; rw [stepLLR_def, abs_neg]; exact hy
    have hL_ae := trajLaw_ae_step_y (π n).dummyPolicy (ν θ) (q θ)
      (fun x y ↦ |llr (ν θ x) (ν θ' x) y| ≤ M)
      (fun x ↦ measurableSet_le (continuous_abs.measurable.comp (measurable_llr _ _))
        measurable_const) (hM_bdd θ θ')
    let v_fr : ℝ := C_var * (ρ * γ + 1) * Real.sqrt n
    let δ_n : ℝ := δ_fr * Real.sqrt n
    have hqv_bd : ∀ ω : ℕ → StepCoord K 𝒴 𝒵,
        (∑ k ∈ Finset.range t, gate k (aliceHist k ω) *
          ∑ x : Fin (K + 1), ((π n).dummyPolicy.effectiveCtrl k (aliceHist k ω)).real {x} *
            ∫ y, g_step (x, y) ^ 2 ∂(ν θ x)) ≤ v_fr := fun ω ↦ by
      have h1 : (∑ k ∈ Finset.range t, gate k (aliceHist k ω) *
          ∑ x : Fin (K + 1), ((π n).dummyPolicy.effectiveCtrl k (aliceHist k ω)).real {x} *
            ∫ y, g_step (x, y) ^ 2 ∂(ν θ x)) ≤
          C_var * ∑ k ∈ Finset.range t, gate k (aliceHist k ω) * Estep θ' k ω := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
        have hterm : (∑ x : Fin (K + 1), ((π n).dummyPolicy.effectiveCtrl k
            (aliceHist k ω)).real {x} * ∫ y, g_step (x, y) ^ 2 ∂(ν θ x)) ≤
            C_var * Estep θ' k ω := by
          dsimp only [Estep, estepPref]; rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun x _ ↦ ?_
          rw [show (fun y ↦ g_step (x, y) ^ 2) = fun y ↦ llr (ν θ x) (ν θ' x) y ^ 2 from by
            ext y; simp [g_step, stepLLR_def]]
          exact (mul_le_mul_of_nonneg_left (hC_le x) measureReal_nonneg).trans_eq (by ring)
        exact (mul_le_mul_of_nonneg_left hterm (hgate_bdd k _).1).trans_eq (by ring)
      have hsum_gate_le : ∑ k ∈ Finset.range t, gate k (aliceHist k ω) * Estep θ' k ω ≤
          cumBound := by
        let S_ok : Finset ℕ := (Finset.range t).filter fun k ↦ okPrefix k (aliceHist k ω)
        by_cases hne_ok : S_ok.Nonempty
        · have hok_max := (Finset.mem_filter.mp (Finset.max'_mem S_ok hne_ok)).2
          dsimp only [okPrefix] at hok_max; rw [cumEstepPref_aliceHist] at hok_max
          have hgate_eq : ∑ k ∈ Finset.range t, gate k (aliceHist k ω) * Estep θ' k ω =
              ∑ k ∈ S_ok, Estep θ' k ω := by
            rw [← Finset.sum_filter_add_sum_filter_not (Finset.range t)
              (fun k ↦ okPrefix k (aliceHist k ω))]
            have h1' : ∑ k ∈ S_ok, gate k (aliceHist k ω) * Estep θ' k ω =
                ∑ k ∈ S_ok, Estep θ' k ω := Finset.sum_congr rfl fun k hk ↦ by
              have hok' : okPrefix k (aliceHist k ω) := (Finset.mem_filter.mp hk).2
              dsimp only [gate]; simp [hok']
            have h2' : ∑ k ∈ (Finset.range t).filter (fun k ↦ ¬ okPrefix k (aliceHist k ω)),
                gate k (aliceHist k ω) * Estep θ' k ω = 0 := Finset.sum_eq_zero fun k hk ↦ by
              have hnok' : ¬ okPrefix k (aliceHist k ω) := (Finset.mem_filter.mp hk).2
              dsimp only [gate]; simp [hnok']
            rw [h1', h2', add_zero]
          rw [hgate_eq]
          exact (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ Finset.mem_range.mpr
            (Nat.lt_succ_of_le (Finset.le_max' _ k hk))) fun m _ _ ↦ hEstep_nn θ' m ω).trans
            hok_max
        · have hzero : ∑ k ∈ Finset.range t, gate k (aliceHist k ω) * Estep θ' k ω = 0 :=
            Finset.sum_eq_zero fun k hk ↦ by
              have hnot : ¬ okPrefix k (aliceHist k ω) := fun hok ↦
                hne_ok ⟨k, Finset.mem_filter.mpr ⟨hk, hok⟩⟩
              dsimp only [gate]; simp [hnot]
          rwa [hzero]
      have hcum_le_r : cumBound ≤ (ρ * γ + 1) * Real.sqrt n := by dsimp only [cumBound]; linarith
      exact h1.trans ((mul_le_mul_of_nonneg_left (hsum_gate_le.trans hcum_le_r)
        hC_pos.le).trans_eq (by dsimp [v_fr]; ring))
    have hS_cond : ∀ᵐ ω ∂μ_dum, ω ∈ {ω | ω ∉ E_bad_before t ∧
        κ * γ * Real.sqrt n ≤ pathLLR ν θ θ' t (aliceHist t ω)} →
        δ_n ≤ ∑ k ∈ Finset.range t, gate k (aliceHist k ω) *
          ((∑ x : Fin (K + 1), ((π n).dummyPolicy.effectiveCtrl k (aliceHist k ω)).real {x} *
            ∫ y, g_step (x, y) ∂(ν θ x)) - g_step ((ω (k + 1)).1, (ω (k + 1)).2.1)) := by
      filter_upwards [hL_ae, h_not_bad_before_implies_ok t ht] with ω hL hok ⟨hnot_bad, hllr⟩
      have hL0 : stepLLR ν θ θ' ((ω 0).1, (ω 0).2.1) ≤ M := (abs_le.mp (hL 0)).2
      have hsum_eq : (∑ k ∈ Finset.range t, gate k (aliceHist k ω) *
          ((∑ x : Fin (K + 1), ((π n).dummyPolicy.effectiveCtrl k (aliceHist k ω)).real {x} *
            ∫ y, g_step (x, y) ∂(ν θ x)) - g_step ((ω (k + 1)).1, (ω (k + 1)).2.1))) =
          (∑ k ∈ Finset.range t, stepLLR ν θ θ' ((ω (k + 1)).1, (ω (k + 1)).2.1)) -
            ∑ k ∈ Finset.range t, Estep θ' k ω := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hok' : okPrefix k (aliceHist k ω) := hok hnot_bad k (Finset.mem_range.mp hk)
        have hgate1 : gate k (aliceHist k ω) = 1 := by dsimp only [gate]; simp [hok']
        have hint_eq : ∑ x : Fin (K + 1),
            ((π n).dummyPolicy.effectiveCtrl k (aliceHist k ω)).real {x} *
              ∫ y, g_step (x, y) ∂(ν θ x) = -Estep θ' k ω := by
          dsimp only [Estep, estepPref, g_step]; rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          simp_rw [stepLLR_def]; rw [integral_neg, ← hkl0_int θ' x]; ring
        dsimp only [g_step] at hint_eq ⊢; rw [hgate1, one_mul, hint_eq]; ring
      have hcum_le : ∑ k ∈ Finset.range t, Estep θ' k ω ≤ cumBound := by
        rcases eq_or_ne t 0 with rfl | ht0
        · simpa using hcumBound_nn
        · have hok_last := hok hnot_bad (t - 1) (Nat.sub_lt (Nat.pos_of_ne_zero ht0) Nat.one_pos)
          dsimp only [okPrefix] at hok_last
          rwa [cumEstepPref_aliceHist, Nat.sub_add_cancel (Nat.succ_le_of_lt
            (Nat.pos_of_ne_zero ht0))] at hok_last
      have hpath := pathLLR_eq_step_add_sum ν θ θ' t ω ▸ hllr
      rw [hsum_eq]; dsimp only [δ_n, δ_fr, cumBound] at hgap1 ⊢; linarith
    have hfr := gatedStep_freedman_ge_le (π n).dummyPolicy (ν θ) (q θ) g_step hg_meas hM_pos.le
      hg_bdd gate hgate_meas hgate_bdd t (by dsimp [δ_n, δ_fr]; positivity)
      (by dsimp [v_fr]; positivity) hqv_bd hS_cond
    refine hfr.trans (Real.exp_le_exp.mpr ?_)
    have hsq_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by positivity)
    have hn_eq : (n : ℝ) = Real.sqrt n * Real.sqrt n :=
      (Real.mul_self_sqrt (by positivity)).symm
    dsimp only [δ_n, v_fr, c_fr]
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n),
      show δ_fr ^ 2 * (n : ℝ) = δ_fr ^ 2 * (Real.sqrt n * Real.sqrt n) from by rw [← hn_eq]]
    exact le_of_eq (by field_simp [hsq_pos.ne'])
  let B_clean : ℕ → Set (ℕ → StepCoord K 𝒴 𝒵) := fun t ↦
    {ω | (t : WithTop ℕ) ≤ (π n).stopIdx ω ∧ ω ∉ E_bad_before t ∧
      κ * γ * Real.sqrt n ≤ pathLLR ν θ θ' t (aliceHist t ω)}
  have hEjoin_sub2 : E_join ⊆ E_bad_le ∪ ⋃ t ∈ Finset.range m_n, B_clean t := by
    rintro ω ⟨t, ht_lt, hst, hllr⟩
    by_cases hbad : ω ∈ E_bad_before t
    · simp only [E_bad_before, Set.mem_iUnion, exists_prop] at hbad
      obtain ⟨θ'', hθ'', k, hk_lt, hbadk⟩ := hbad
      have hk_lt_t : k < t := Finset.mem_range.mp hk_lt
      exact Or.inl (Set.mem_biUnion hθ'' (Set.mem_biUnion
        (Finset.mem_range.mpr (hk_lt_t.trans (ht_lt.trans_le hm_le_n)))
        ⟨hst ▸ WithTop.coe_le_coe.mpr hk_lt_t.le, hbadk⟩))
    · exact Or.inr (Set.mem_biUnion (Finset.mem_range.mpr ht_lt) ⟨le_of_eq hst.symm, hbad, hllr⟩)
  have hB_clean_couple : ∀ t : ℕ, μ.real (B_clean t) = μ_dum.real (B_clean t) := fun t ↦ by
    let P_t (h : Iic t → StepCoord K 𝒴 𝒵) : Prop :=
      (¬ ∃ θ'' ∈ alt, ∃ k ∈ Finset.range t, ∃ hkt : k ≤ t,
        pathLLR ν θ θ'' k (restrictPrefix hkt (alicePrefix t h)) ≤ 0 ∧
        (n : ℝ) ^ (1 / 4 : ℝ) ≤ cumEstepPref (π n).dummyPolicy ν θ θ'' k t
          (hkt.trans (Nat.le_succ t)) (alicePrefix t h)) ∧
      κ * γ * Real.sqrt n ≤ pathLLR ν θ θ' t (alicePrefix t h)
    have hPm : MeasurableSet {h | P_t h} := by
      have hm_bad : MeasurableSet {h : Iic t → StepCoord K 𝒴 𝒵 |
          ∃ θ'' ∈ alt, ∃ k ∈ Finset.range t, ∃ hkt : k ≤ t,
            pathLLR ν θ θ'' k (restrictPrefix hkt (alicePrefix t h)) ≤ 0 ∧
            (n : ℝ) ^ (1 / 4 : ℝ) ≤ cumEstepPref (π n).dummyPolicy ν θ θ'' k t
              (hkt.trans (Nat.le_succ t)) (alicePrefix t h)} := by
        have heq : {h : Iic t → StepCoord K 𝒴 𝒵 |
            ∃ θ'' ∈ alt, ∃ k ∈ Finset.range t, ∃ hkt : k ≤ t,
              pathLLR ν θ θ'' k (restrictPrefix hkt (alicePrefix t h)) ≤ 0 ∧
              (n : ℝ) ^ (1 / 4 : ℝ) ≤ cumEstepPref (π n).dummyPolicy ν θ θ'' k t
                (hkt.trans (Nat.le_succ t)) (alicePrefix t h)} =
            ⋃ θ'' ∈ alt, ⋃ k ∈ Finset.range t, if hkt : k ≤ t then
              {h | pathLLR ν θ θ'' k (restrictPrefix hkt (alicePrefix t h)) ≤ 0 ∧
                (n : ℝ) ^ (1 / 4 : ℝ) ≤ cumEstepPref (π n).dummyPolicy ν θ θ'' k t
                  (hkt.trans (Nat.le_succ t)) (alicePrefix t h)} else ∅ := by
          ext h; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
          refine ⟨fun ⟨θ'', hθ'', k, hk, hkt, hp, hs⟩ ↦
              ⟨θ'', hθ'', k, hk, by simp only [hkt, ↓reduceDIte]; exact ⟨hp, hs⟩⟩,
            fun ⟨θ'', hθ'', k, hk, hmem⟩ ↦ ?_⟩
          have hkt : k ≤ t := (Finset.mem_range.mp hk).le
          simp only [hkt, ↓reduceDIte] at hmem; exact ⟨θ'', hθ'', k, hk, hkt, hmem⟩
        rw [heq]
        refine MeasurableSet.biUnion alt.countable_toSet fun θ'' _ ↦
          MeasurableSet.biUnion (Finset.range t).countable_toSet fun k _ ↦ ?_
        split_ifs with hkt
        · exact (measurableSet_le ((measurable_pathLLR ν θ θ'' k).comp
            ((measurable_frestrictLe₂ hkt).comp (measurable_alicePrefix t)))
            measurable_const).inter
            (measurableSet_le measurable_const ((measurable_cumEstepPref (π n).dummyPolicy ν θ θ''
              (hkt.trans (Nat.le_succ t))).comp (measurable_alicePrefix t)))
        · exact MeasurableSet.empty
      exact hm_bad.compl.inter (((measurable_pathLLR ν θ θ' t).comp (measurable_alicePrefix t))
        measurableSet_Ici)
    have heq : B_clean t = {ω | (t : WithTop ℕ) ≤ (π n).stopIdx ω ∧ P_t (frestrictLe t ω)} := by
      ext ω
      simp only [B_clean, P_t, Set.mem_ofPred_eq, E_bad_before, E_bad_at, Set.mem_iUnion,
        exists_prop]
      refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ not_congr ?_
      rw [show alicePrefix t (frestrictLe t ω) = aliceHist t ω from rfl]
      constructor
      · rintro ⟨θ'', hθ'', k, hk, hp, hs⟩
        have hkt : k ≤ t := (Finset.mem_range.mp hk).le
        exact ⟨θ'', hθ'', k, hk, hkt, by rwa [← aliceHist_restrict_eq hkt ω],
          by rwa [cumEstepPref_aliceHist]⟩
      · rintro ⟨θ'', hθ'', k, hk, hkt, hp, hs⟩
        exact ⟨θ'', hθ'', k, hk, by rwa [← aliceHist_restrict_eq hkt ω] at hp,
          by rwa [cumEstepPref_aliceHist] at hs⟩
    rw [heq]; exact trajLaw_real_couple_le_stopIdx (π n) (ν θ) (q θ) hPm
  have hEjoin_bd : μ.real E_join ≤
      (alt.card : ℝ) * (n : ℝ) *
        Real.exp (lam_max * M - (lam_min / 2) * (n : ℝ) ^ (1 / 4 : ℝ)) +
      (n : ℝ) * Real.exp (-c_fr * Real.sqrt n) := by
    have hsum_B : μ.real (⋃ t ∈ Finset.range m_n, B_clean t) ≤
        (n : ℝ) * Real.exp (-c_fr * Real.sqrt n) := by
      calc μ.real (⋃ t ∈ Finset.range m_n, B_clean t)
          ≤ ∑ t ∈ Finset.range m_n, μ.real (B_clean t) := measureReal_biUnion_finset_le _ _
        _ = ∑ t ∈ Finset.range m_n, μ_dum.real (B_clean t) :=
            Finset.sum_congr rfl fun t _ ↦ hB_clean_couple t
        _ ≤ ∑ _t ∈ Finset.range m_n, Real.exp (-c_fr * Real.sqrt n) :=
            Finset.sum_le_sum fun t ht ↦ by
              have hmono : μ_dum.real (B_clean t) ≤ μ_dum.real {ω | ω ∉ E_bad_before t ∧
                  κ * γ * Real.sqrt n ≤ pathLLR ν θ θ' t (aliceHist t ω)} :=
                measureReal_mono fun _ hω ↦ ⟨hω.2.1, hω.2.2⟩
              exact hmono.trans (hS_t_bd t (Finset.mem_range.mp ht))
        _ = (m_n : ℝ) * Real.exp (-c_fr * Real.sqrt n) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (n : ℝ) * Real.exp (-c_fr * Real.sqrt n) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm_le_n) (Real.exp_nonneg _)
    exact (measureReal_mono hEjoin_sub2).trans ((measureReal_union_le _ _).trans
      (add_le_add hEbad_le_bd hsum_B))
  dsimp only [g_ub]; linarith [hE_lt_bd]

/-- **Lemma 2 (stopping-time lower bound, `(800)`, Appendix B)**: under `IsMLControlPolicy` and
`timeBudgetOk`, for every `0 < ρ < 1`, `θ ≠ θ'`:
1. eventually `0 < klDrift (P_X n θ) (ν θ) (ν θ')` and
   `ρ * γ * √n / klDrift (P_X n θ) (ν θ) (ν θ') ≤ n`;
2. `P_{θ, π}(stopIdx < ⌊ρ γ √n / klDrift (P_X n θ) (ν θ) (ν θ')⌋) → 0`. -/
theorem lem2_stopTime_ge [MeasurableSingletonClass Θ]
    (hK : 1 ≤ K)
    (π : ℕ → Policy K 𝒴 Θ) (ν : Θ → Fin (K + 1) → Measure 𝒴)
    (q : Θ → Fin (K + 1) → Measure 𝒵)
    [∀ θ x, IsProbabilityMeasure (ν θ x)] [∀ θ x, IsProbabilityMeasure (q θ x)]
    (P_X : ℕ → Θ → Measure (Fin (K + 1))) [∀ n θ, IsProbabilityMeasure (P_X n θ)]
    (hML : ∀ n, IsMLControlPolicy (π n) ν (P_X n))
    (htime : timeBudgetOk π ν q)
    (hkl_fin : ∀ θ₁ θ₂ x, klDiv (ν θ₁ x) (ν θ₂ x) ≠ ∞)
    (hkl_pos : ∀ θ₁ θ₂, θ₁ ≠ θ₂ → ∀ x ≠ 0, 0 < klDiv (ν θ₁ x) (ν θ₂ x))
    (hkl_null : ∀ θ₁ θ₂, klDiv (ν θ₁ 0) (ν θ₂ 0) = 0)
    {M : ℝ} (hM_pos : 0 < M)
    (hM_bdd : ∀ θ₁ θ₂ x, ∀ᵐ y ∂(ν θ₁ x), |llr (ν θ₁ x) (ν θ₂ x) y| ≤ M)
    {γ : ℝ} (hγ_pos : 0 < γ) (hγ_lt : (γ : EReal) < exponentP1 π ν q)
    {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_lt : ρ < 1)
    (θ θ' : Θ) (hθ' : θ' ≠ θ) :
    (∀ᶠ n : ℕ in atTop, 0 < klDrift (P_X n θ) (ν θ) (ν θ') ∧
      ρ * γ * Real.sqrt n / klDrift (P_X n θ) (ν θ) (ν θ') ≤ (n : ℝ)) ∧
    Tendsto (fun n : ℕ ↦ (trajLaw (π n) (ν θ) (q θ)).real
      {ω | (π n).stopIdx ω <
        ((Nat.floor (ρ * γ * Real.sqrt n / klDrift (P_X n θ) (ν θ) (ν θ')) : ℕ) :
          WithTop ℕ)})
      atTop (𝓝 0) := by
  let ρ' : ℝ := (1 + ρ) / 2
  have hρ'_pos : 0 < ρ' := by dsimp [ρ']; linarith
  have hρ'_lt : ρ' < 1 := by dsimp [ρ']; linarith
  have htr := lem2_stopTime_ge_trunc hK π ν q P_X hML hkl_fin hkl_pos hkl_null hM_pos hM_bdd
    hγ_pos hγ_lt hρ'_pos hρ'_lt θ θ' hθ'
  have h1 := htr.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  have h2 := (htime θ).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  have hev_bd : ∀ᶠ n : ℕ in atTop,
      0 < klDrift (P_X n θ) (ν θ) (ν θ') ∧
        ρ * γ * Real.sqrt n / klDrift (P_X n θ) (ν θ) (ν θ') ≤ (n : ℝ) := by
    have hratio : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 1) := by
      have hadd : Tendsto (fun n : ℕ ↦ (1 : ℝ) + ((n : ℝ))⁻¹) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      rw [add_zero] at hadd
      refine hadd.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]
    have hlt_ratio : (1 : ℝ) < ρ' / ρ := by rw [one_lt_div hρ_pos]; dsimp [ρ']; linarith
    have h3 : ∀ᶠ n : ℕ in atTop, ((n : ℝ) + 1) / (n : ℝ) ≤ ρ' / ρ :=
      hratio.eventually_le_const hlt_ratio
    filter_upwards [eventually_ge_atTop (1 : ℕ), h1, h2, h3] with n hn hb1 hb2 hb3
    let d := klDrift (P_X n θ) (ν θ) (ν θ')
    have hcompl : {ω : ℕ → StepCoord K 𝒴 𝒵 | (π n).stopIdx ω < (n : WithTop ℕ)}ᶜ =
        {ω | (n : WithTop ℕ) < (π n).stopTime ω} := by
      ext ω; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, (π n).stopTime_gt_iff]
    have hm_stop : MeasurableSet
        {ω : ℕ → StepCoord K 𝒴 𝒵 | (π n).stopIdx ω < (n : WithTop ℕ)} := by
      have heq : {ω : ℕ → StepCoord K 𝒴 𝒵 | (π n).stopIdx ω < (n : WithTop ℕ)} =
          {ω | (π n).stopIdx ω ≤ ((n - 1 : ℕ) : WithTop ℕ)} := by
        ext ω; simp only [Set.mem_ofPred_eq]
        cases (π n).stopIdx ω with
        | top => simp
        | coe r =>
          change (r : WithTop ℕ) < (n : WithTop ℕ) ↔ (r : WithTop ℕ) ≤ ((n - 1 : ℕ) : WithTop ℕ)
          rw [Nat.cast_lt, Nat.cast_le]; omega
      rw [heq]; exact (Filtration.piLE.le (n - 1)) _ ((π n).isStoppingTime_stopIdx (n - 1))
    have hlt_n_ge : 3 / 4 < (trajLaw (π n) (ν θ) (q θ)).real
        {ω | (π n).stopIdx ω < (n : WithTop ℕ)} := by
      have hsum : (trajLaw (π n) (ν θ) (q θ)).real
          {ω | (π n).stopIdx ω < (n : WithTop ℕ)} +
          (trajLaw (π n) (ν θ) (q θ)).real {ω | (n : WithTop ℕ) < (π n).stopTime ω} = 1 := by
        rw [← hcompl, measureReal_compl hm_stop, probReal_univ]; ring
      linarith
    have htr_lt : truncStopBound ρ' γ n d < n := by
      by_contra! hge
      have hle : truncStopBound ρ' γ n d = n := le_antisymm (by
        dsimp only [truncStopBound]; split_ifs <;> [exact le_rfl; exact min_le_left _ _]) hge
      rw [hle] at hb1; linarith
    have hd_ne : d ≠ 0 := fun hd0 ↦ by
      have : truncStopBound ρ' γ n d = n := by simp [truncStopBound, hd0]
      omega
    have hd_pos : 0 < d := lt_of_le_of_ne (klDrift_nonneg _ _ _) (Ne.symm hd_ne)
    have hfl_lt : Nat.floor (ρ' * γ * Real.sqrt n / d) < n := by
      have hmn_eq : truncStopBound ρ' γ n d = min n (Nat.floor (ρ' * γ * Real.sqrt n / d)) := by
        simp [truncStopBound, hd_ne]
      rw [hmn_eq] at htr_lt
      exact (min_lt_iff.mp htr_lt).resolve_left (lt_irrefl n)
    have hdiv_lt : ρ' * γ * Real.sqrt n / d < (n : ℝ) + 1 :=
      (Nat.lt_of_floor_lt (by simpa [Nat.floor_natCast] using hfl_lt)).trans (lt_add_one _)
    have hn_pos : (0 : ℝ) < n := by positivity
    have hstep2 : (ρ / ρ') * ((n : ℝ) + 1) ≤ (n : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hb3 hn_pos.le
      rw [div_mul_cancel₀ _ hn_pos.ne'] at hmul
      have hmul2 := mul_le_mul_of_nonneg_left hmul (div_pos hρ_pos hρ'_pos).le
      rw [← mul_assoc, show (ρ / ρ') * (ρ' / ρ) = 1 from by
        field_simp [hρ_pos.ne', hρ'_pos.ne'], one_mul] at hmul2
      exact hmul2
    refine ⟨hd_pos, ?_⟩
    exact ((show ρ * γ * Real.sqrt n / d = (ρ / ρ') * (ρ' * γ * Real.sqrt n / d) by
      field_simp [hρ'_pos.ne']).trans_le (mul_le_mul_of_nonneg_left hdiv_lt.le
      (div_nonneg hρ_pos.le hρ'_pos.le))).trans hstep2
  refine ⟨hev_bd, (lem2_stopTime_ge_trunc hK π ν q P_X hML hkl_fin hkl_pos hkl_null hM_pos hM_bdd
    hγ_pos hγ_lt hρ_pos hρ_lt θ θ' hθ').congr' ?_⟩
  filter_upwards [hev_bd] with n ⟨hd_pos, hn_ge⟩
  have heq : truncStopBound ρ γ n (klDrift (P_X n θ) (ν θ) (ν θ')) =
      Nat.floor (ρ * γ * Real.sqrt n / klDrift (P_X n θ) (ν θ) (ν θ')) := by
    dsimp only [truncStopBound]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hd_pos.ne', min_eq_right (Nat.floor_le_of_le hn_ge)]
  simp only [heq]

/-- Lower bound `(815)` on total active-arm action probability: under `IsMLControlPolicy` and
`timeBudgetOk` with `0 < γ < exponentP1 π ν q`,
`∃ c_lo > 0, ∀ᶠ n, ∀ θ, c_lo / √n ≤ ∑ x ≠ 0, P_X n θ {x}`. -/
theorem actionProb_ge_of_lt_exponentP1 [MeasurableSingletonClass Θ]
    (hK : 1 ≤ K) (hΘ : 2 ≤ Fintype.card Θ)
    (π : ℕ → Policy K 𝒴 Θ) (ν : Θ → Fin (K + 1) → Measure 𝒴)
    (q : Θ → Fin (K + 1) → Measure 𝒵)
    [∀ θ x, IsProbabilityMeasure (ν θ x)] [∀ θ x, IsProbabilityMeasure (q θ x)]
    (P_X : ℕ → Θ → Measure (Fin (K + 1))) [∀ n θ, IsProbabilityMeasure (P_X n θ)]
    (hML : ∀ n, IsMLControlPolicy (π n) ν (P_X n))
    (htime : timeBudgetOk π ν q)
    (hkl_fin : ∀ θ₁ θ₂ x, klDiv (ν θ₁ x) (ν θ₂ x) ≠ ∞)
    (hkl_pos : ∀ θ₁ θ₂, θ₁ ≠ θ₂ → ∀ x ≠ 0, 0 < klDiv (ν θ₁ x) (ν θ₂ x))
    (hkl_null : ∀ θ₁ θ₂, klDiv (ν θ₁ 0) (ν θ₂ 0) = 0)
    {M : ℝ} (hM_pos : 0 < M)
    (hM_bdd : ∀ θ₁ θ₂ x, ∀ᵐ y ∂(ν θ₁ x), |llr (ν θ₁ x) (ν θ₂ x) y| ≤ M)
    {γ : ℝ} (hγ_pos : 0 < γ) (hγ_lt : (γ : EReal) < exponentP1 π ν q) :
    ∃ c_lo : ℝ, 0 < c_lo ∧ ∀ᶠ n : ℕ in atTop, ∀ θ : Θ,
      c_lo / Real.sqrt n ≤ ∑ x ∈ Finset.univ.filter (· ≠ 0), (P_X n θ).real {x} := by
  classical
  let nonNullActs : Finset (Fin (K + 1)) := Finset.univ.filter (· ≠ 0)
  let d_max : ℝ := Finset.univ.sup' Finset.univ_nonempty fun θ₁ : Θ ↦
    Finset.univ.sup' Finset.univ_nonempty fun θ₂ : Θ ↦
      Finset.univ.sup' Finset.univ_nonempty fun x : Fin (K + 1) ↦ (klDiv (ν θ₁ x) (ν θ₂ x)).toReal
  have hd_le : ∀ θ₁ θ₂ x, (klDiv (ν θ₁ x) (ν θ₂ x)).toReal ≤ d_max := fun θ₁ θ₂ x ↦
    (Finset.le_sup' (fun x' ↦ (klDiv (ν θ₁ x') (ν θ₂ x')).toReal) (Finset.mem_univ x)).trans
      ((Finset.le_sup' (fun θ₂' ↦ Finset.univ.sup' Finset.univ_nonempty
        fun x' ↦ (klDiv (ν θ₁ x') (ν θ₂' x')).toReal) (Finset.mem_univ θ₂)).trans
        (Finset.le_sup' (fun θ₁' ↦ Finset.univ.sup' Finset.univ_nonempty
          fun θ₂' ↦ Finset.univ.sup' Finset.univ_nonempty
            fun x' ↦ (klDiv (ν θ₁' x') (ν θ₂' x')).toReal) (Finset.mem_univ θ₁)))
  have hθ_alt : ∀ θ : Θ, ∃ θ' : Θ, θ' ≠ θ := fun θ ↦
    ⟨(alt_nonempty hΘ θ).choose, (Finset.mem_filter.mp (alt_nonempty hΘ θ).choose_spec).2⟩
  choose θ_alt hθ_alt_ne using hθ_alt
  let θ₀ := Classical.arbitrary Θ
  let x₀ : Fin (K + 1) := ⟨1, by omega⟩
  have hd_pos : 0 < d_max :=
    lt_of_lt_of_le (ENNReal.toReal_pos (hkl_pos θ₀ (θ_alt θ₀) (hθ_alt_ne θ₀).symm x₀
      (by simp [x₀, Fin.ext_iff])).ne' (hkl_fin θ₀ (θ_alt θ₀) x₀)) (hd_le θ₀ (θ_alt θ₀) x₀)
  have hev_all : ∀ᶠ n : ℕ in atTop, ∀ θ : Θ,
      (1 / 2 : ℝ) * γ * Real.sqrt n / klDrift (P_X n θ) (ν θ) (ν (θ_alt θ)) ≤ (n : ℝ) ∧
        0 < klDrift (P_X n θ) (ν θ) (ν (θ_alt θ)) := by
    rw [eventually_all]; intro θ
    have hlem := (lem2_stopTime_ge hK π ν q P_X hML htime hkl_fin hkl_pos hkl_null hM_pos hM_bdd
      hγ_pos hγ_lt (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      θ (θ_alt θ) (hθ_alt_ne θ)).1
    filter_upwards [hlem] with n hn; exact ⟨hn.2, hn.1⟩
  refine ⟨γ / (2 * d_max), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), hev_all] with n hn h_all θ
  obtain ⟨hle_n, hkd_pos⟩ := h_all θ
  have hn_pos : (0 : ℝ) < n := by positivity
  have hsq_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hle_drift : (1 / 2 : ℝ) * γ / Real.sqrt n ≤ klDrift (P_X n θ) (ν θ) (ν (θ_alt θ)) := by
    have h1 := (div_le_iff₀ hkd_pos).mp hle_n
    rw [div_le_iff₀ hsq_pos]
    calc (1 / 2 : ℝ) * γ = ((1 / 2 : ℝ) * γ * Real.sqrt n) / Real.sqrt n := by
          field_simp [hsq_pos.ne']
      _ ≤ (n * klDrift (P_X n θ) (ν θ) (ν (θ_alt θ))) / Real.sqrt n :=
          div_le_div_of_nonneg_right h1 hsq_pos.le
      _ = klDrift (P_X n θ) (ν θ) (ν (θ_alt θ)) * Real.sqrt n := by
          have hn_eq : (n : ℝ) = Real.sqrt n * Real.sqrt n :=
            (Real.mul_self_sqrt hn_pos.le).symm
          calc ((n : ℝ) * klDrift (P_X n θ) (ν θ) (ν (θ_alt θ))) / Real.sqrt n
              = (Real.sqrt n * Real.sqrt n * klDrift (P_X n θ) (ν θ) (ν (θ_alt θ))) /
                  Real.sqrt n := by rw [← hn_eq]
            _ = klDrift (P_X n θ) (ν θ) (ν (θ_alt θ)) * Real.sqrt n := by
                  field_simp [hsq_pos.ne']
  have hdrift_le : klDrift (P_X n θ) (ν θ) (ν (θ_alt θ)) ≤
      d_max * ∑ x ∈ nonNullActs, (P_X n θ).real {x} :=
    klDrift_le_mul_actionSum _ _ _ fun x _ ↦ hd_le θ (θ_alt θ) x
  have hfin2 := hle_drift.trans hdrift_le
  calc γ / (2 * d_max) / Real.sqrt n
      = ((1 / 2 : ℝ) * γ / Real.sqrt n) / d_max := by field_simp [hd_pos.ne', hsq_pos.ne']
    _ ≤ (d_max * ∑ x ∈ nonNullActs, (P_X n θ).real {x}) / d_max :=
        div_le_div_of_nonneg_right hfin2 hd_pos.le
    _ = ∑ x ∈ nonNullActs, (P_X n θ).real {x} := by field_simp [hd_pos.ne']

end Lemma2AndLowerBound

end Papers.arxiv_2311_12176
