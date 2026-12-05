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

public import Papers.arxiv_2311_12176.SequentialTestingPolicy

import Mathlib.Analysis.SpecialFunctions.Exp
import TauCeti.Probability.Process.StoppedValue

/-!
# Achievability for Covert Sequential Hypothesis Testing (P1)

This module formalizes the error probability upper bound, achievability rate proof, Theorem 1,
and Tables 1–2 instantiation of Section 6 of Chang–Bloch (`arXiv:2311.12176v1`) under standard
Lean axioms:

* `Papers.«arxiv-2311.12176».glrPolicy_errProbP1_le`: error probability upper bound `(739)–(740)`.
* `Papers.«arxiv-2311.12176».isAchievableP1_of_lt`: achievability of every exponent strictly below
  `√(2η) * p1OptValue ν q`.
* `Papers.«arxiv-2311.12176».thm_main_result1`,
  `Papers.«arxiv-2311.12176».thm_main_result1_fintype`, and
  `Papers.«arxiv-2311.12176».bernoulliTable1_table2_thm1`: Theorem 1 `(291)` and Tables 1–2.

## Source correspondence

* `\label{sec:prof_thm1}` (`(739)–(753)`): `glrPolicy_errProbP1_le`, `isAchievableP1_of_lt`.
* `\label{thm:main_result1}` (`(291)`): `thm_main_result1`, `thm_main_result1_fintype`,
  `bernoulliTable1_table2_thm1`.
-/

public section

open Filter Finset Function InformationTheory MeasurableSpace MeasureTheory Preorder
  ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2311_12176

section GLRPolicyAchievability

variable {K : ℕ} {Θ 𝒴 𝒵 : Type*} [MeasurableSpace 𝒴] [MeasurableSpace 𝒵]
/-- Error probability upper bound `(739)–(740)` for `glrPolicy`, including `P(stopIdx = ⊤) = 0`
at every horizon `n ≥ 1`. -/
theorem glrPolicy_errProbP1_le [Fintype Θ] [Nonempty Θ] [MeasurableSpace Θ]
    (hK : 1 ≤ K) (hΘ : 2 ≤ Fintype.card Θ)
    (ν : Θ → Fin (K + 1) → Measure 𝒴) (q : Θ → Fin (K + 1) → Measure 𝒵)
    [∀ θ x, IsProbabilityMeasure (ν θ x)] [∀ θ x, IsProbabilityMeasure (q θ x)]
    (hkl_fin : ∀ θ₁ θ₂ x, klDiv (ν θ₁ x) (ν θ₂ x) ≠ ∞)
    (hdist : ∀ θ₁ θ₂ : Θ, θ₁ ≠ θ₂ → ∃ x ≠ 0, 0 < klDiv (ν θ₁ x) (ν θ₂ x))
    {M : ℝ} (hM_pos : 0 < M)
    (hM_bdd : ∀ θ₁ θ₂ x, ∀ᵐ y ∂(ν θ₁ x), |llr (ν θ₁ x) (ν θ₂ x) y| ≤ M)
    (hχ : ∀ θ x, x ≠ 0 → chiSqDiv (q θ x) (q θ 0) ≠ ∞)
    (hno : ∀ θ, ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w (q θ) = q θ 0)
    (w : Θ → Fin (K + 1) → ℝ≥0) (hw : ∀ θ, IsNonNullWeights (w θ))
    (hw_pos : ∀ θ x, x ≠ 0 → 0 < w θ x) {η₀ ζ₁ : ℝ} (hη₀ : 0 < η₀)
    (hζ_lt : ∀ θ₀ θ' : Θ, θ' ≠ θ₀ → ζ₁ < klMixRate ν θ₀ θ' (w θ₀)) {n : ℕ} (hn : 1 ≤ n) :
    errProbP1 (glrPolicy ν q w hw η₀ ζ₁) ν q n ≤
      (Fintype.card Θ : ℝ) * Real.exp (-Finset.univ.inf' Finset.univ_nonempty fun θ : Θ ↦
        (by classical exact (Finset.univ.filter (· ≠ θ)).inf' (alt_nonempty hΘ θ) fun θ' ↦
          glrThreshold ν q w η₀ ζ₁ n θ' θ)) := by
  classical
  obtain ⟨c_lo, _, _, hc_lo, _, _, _, hα_bd, _⟩ := glrAlpha_bounds hK q hχ hno w hw hη₀
  let πn := glrPolicy ν q w hw η₀ ζ₁ n
  have hac : ∀ θ₁ θ₂ x, ν θ₁ x ≪ ν θ₂ x :=
    fun θ₁ θ₂ x ↦ (klDiv_ne_top_iff.mp (hkl_fin θ₁ θ₂ x)).1
  have hΓ_pos : ∀ θ₀ θ' : Θ, θ' ≠ θ₀ → 0 < glrThreshold ν q w η₀ ζ₁ n θ₀ θ' :=
    fun θ₀ θ' hne ↦ by
      have hα_pos : 0 < (glrAlpha q w η₀ n θ₀ : ℝ) :=
        lt_of_lt_of_le (by positivity) (hα_bd n θ₀ hn).1
      rw [glrThreshold_def]
      exact mul_pos (mul_pos (by exact_mod_cast hn) hα_pos) (sub_pos.mpr (hζ_lt θ₀ θ' hne))
  let Γ_min := Finset.univ.inf' Finset.univ_nonempty fun θ : Θ ↦
    (Finset.univ.filter (· ≠ θ)).inf' (alt_nonempty hΘ θ) fun θ' ↦
      glrThreshold ν q w η₀ ζ₁ n θ' θ
  have hΓ_min_le : ∀ θ θ' : Θ, θ' ≠ θ → Γ_min ≤ glrThreshold ν q w η₀ ζ₁ n θ' θ :=
    fun θ θ' hne ↦ (Finset.inf'_le (fun t ↦ (Finset.univ.filter (· ≠ t)).inf'
      (alt_nonempty hΘ t) fun t' ↦ glrThreshold ν q w η₀ ζ₁ n t' t)
        (Finset.mem_univ θ)).trans (Finset.inf'_le _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ θ', hne⟩))
  rw [errProbP1_def, Finset.sup'_le_iff]; intro θ _
  let alt := Finset.univ.filter (fun θ' ↦ θ' ≠ θ)
  have htop0 : (trajLaw πn (ν θ) (q θ)).real {ω | πn.stopIdx ω = ⊤} = 0 := by
    let kl_min := (Finset.univ ×ˢ alt).inf' (Finset.univ_nonempty.product (alt_nonempty hΘ θ))
      fun p ↦ klMixRate ν θ p.2 (w p.1)
    have hkl_pos : 0 < kl_min := glr_pair_klMixRate_pos hkl_fin hdist hw_pos θ
      (alt_nonempty hΘ θ) fun _ h ↦ (Finset.mem_filter.mp h).2
    let step_c := (c_lo / Real.sqrt n) * kl_min
    have hstep_c_pos : 0 < step_c := by positivity
    have hmart : ∀ θ' ∈ alt, ∃ lam : ℝ, 0 < lam ∧ ∀ r : ℕ,
        (trajLaw πn.dummyPolicy (ν θ) (q θ)).real
          {ω | pathLLR ν θ θ' r (aliceHist r ω) < glrThreshold ν q w η₀ ζ₁ n θ θ'} ≤
        Real.exp (lam * (M + glrThreshold ν q w η₀ ζ₁ n θ θ') - (lam / 2) * (r * step_c)) :=
      fun θ' hθ' ↦ by
      obtain ⟨lam, hlam, hbd⟩ := pathLLR_le_and_cumDrift_ge_prob_le (Dec := Θ) ν q θ θ'
        (hkl_fin θ θ') hM_pos (hM_bdd θ θ')
      refine ⟨lam, hlam, fun r ↦ (measureReal_mono ?_ (measure_ne_top _ _)).trans
        (hbd πn.dummyPolicy (r * step_c) (glrThreshold ν q w η₀ ζ₁ n θ θ') r (by positivity))⟩
      intro ω hω; refine ⟨hω.le, ?_⟩
      calc (r : ℝ) * step_c = ∑ _k ∈ Finset.range r, step_c := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ k ∈ Finset.range r, ∑ x : Fin (K + 1),
              (πn.dummyPolicy.effectiveCtrl k (aliceHist k ω)).real {x} *
                (klDiv (ν θ x) (ν θ' x)).toReal := Finset.sum_le_sum fun k _ ↦ by
            rw [Policy.effectiveCtrl_dummyPolicy, (IsMLControlPolicy_def _ _ _).mp
              (glrPolicy_isMLControlPolicy ν q w hw η₀ ζ₁ n)]
            let θ_hat := mlEst ν k (aliceHist k ω)
            have hk_le := glrArmDist_klDrift_ge q ν w η₀ n θ θ_hat θ' hkl_pos.le
              (hα_bd n θ_hat hn).1 (Finset.inf'_le (s := Finset.univ ×ˢ alt) (b := (θ_hat, θ'))
                (fun p : Θ × Θ ↦ klMixRate ν θ p.2 (w p.1))
                (Finset.mem_product.mpr ⟨Finset.mem_univ _, hθ'⟩))
            refine hk_le.trans ?_
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x ↦ x ≠ 0)]
            exact le_add_of_le_of_nonneg le_rfl
              (Finset.sum_nonneg fun _ _ ↦ mul_nonneg measureReal_nonneg ENNReal.toReal_nonneg)
    choose lam hlam_pos hmart_bd using fun θ' (hθ' : θ' ∈ alt) ↦ hmart θ' hθ'
    have hlim_top : Tendsto (fun r : ℕ ↦ ∑ θ' : alt,
        Real.exp (lam θ'.1 θ'.2 * (M + glrThreshold ν q w η₀ ζ₁ n θ θ'.1) -
          (lam θ'.1 θ'.2 / 2) * ((r : ℝ) * step_c))) atTop (𝓝 0) := by
      have h0 : ∑ _θ' : alt, (0 : ℝ) = 0 := by simp
      rw [← h0]
      refine tendsto_finsetSum Finset.univ fun θ' _ ↦ Real.tendsto_exp_atBot.comp ?_
      exact (Tendsto.atBot_add (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg
        (neg_neg_iff_pos.mpr (mul_pos (half_pos (hlam_pos θ'.1 θ'.2)) hstep_c_pos)))
        (tendsto_const_nhds (x := lam θ'.1 θ'.2 *
          (M + glrThreshold ν q w η₀ ζ₁ n θ θ'.1)))).congr fun r ↦ by ring
    refine le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hlim_top fun r ↦ ?_)
      measureReal_nonneg
    let B_r : Set (Iic r → StepCoord K 𝒴 𝒵) := {h | πn.hasStopped r (alicePrefix r h) = false}
    have hB_meas : MeasurableSet B_r :=
      ((πn.measurable_hasStopped r).comp (measurable_alicePrefix r)) (measurableSet_singleton false)
    have htop_sub : {ω : ℕ → StepCoord K 𝒴 𝒵 | πn.stopIdx ω = ⊤} ⊆ frestrictLe r ⁻¹' B_r :=
      fun ω hω ↦ by
      change πn.hasStopped r (aliceHist r ω) = false
      rw [Bool.eq_false_iff, ne_eq, ← πn.stopIdx_le_iff_hasStopped, hω]; simp
    have hstop_sub : frestrictLe r ⁻¹' B_r ⊆
        ⋃ θ' ∈ alt, {ω | pathLLR ν θ θ' r (aliceHist r ω) < glrThreshold ν q w η₀ ζ₁ n θ θ'} :=
      fun ω hω ↦ by
      obtain ⟨θ', hθ'ne, hlt⟩ := (glrPolicy_stopRule_false_iff _ _ _ _ _ _ _ _ _).mp
        (stopRule_false_of_hasStopped_false πn hω) θ
      exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ θ', hθ'ne⟩) hlt
    calc (trajLaw πn (ν θ) (q θ)).real {ω | πn.stopIdx ω = ⊤}
        ≤ (trajLaw πn (ν θ) (q θ)).real (frestrictLe r ⁻¹' B_r) :=
          measureReal_mono htop_sub (measure_ne_top _ _)
      _ = (trajLaw πn.dummyPolicy (ν θ) (q θ)).real (frestrictLe r ⁻¹' B_r) := by
          rw [Measure.real_def, trajLaw_eq_dummyPolicy_of_le_stopIdx πn (ν θ) (q θ) hB_meas
            (hasStopped_false_subset_notStoppedBefore πn r), ← Measure.real_def]
      _ ≤ ∑ θ' ∈ alt, (trajLaw πn.dummyPolicy (ν θ) (q θ)).real
            {ω | pathLLR ν θ θ' r (aliceHist r ω) < glrThreshold ν q w η₀ ζ₁ n θ θ'} :=
          (measureReal_mono hstop_sub (measure_ne_top _ _)).trans
            (measureReal_biUnion_finset_le alt _)
      _ ≤ ∑ θ' ∈ alt.attach, Real.exp (lam θ'.1 θ'.2 * (M + glrThreshold ν q w η₀ ζ₁ n θ θ'.1) -
            (lam θ'.1 θ'.2 / 2) * ((r : ℝ) * step_c)) := by
          rw [← Finset.sum_attach alt]; exact Finset.sum_le_sum fun θ' _ ↦ hmart_bd θ'.1 θ'.2 r
      _ = ∑ θ' : alt, _ := (Finset.sum_coe_sort_eq_attach alt _).symm
  have hneg_ae : ∀ᵐ ω ∂(trajLaw πn (ν θ) (q θ)), ∀ (θ' : Θ) (r : ℕ),
      pathLLR ν θ θ' r (aliceHist r ω) = -pathLLR ν θ' θ r (aliceHist r ω) := by
    have hP_meas : ∀ x, MeasurableSet {y | ∀ θ' : Θ, -llr (ν θ x) (ν θ' x) y =
        llr (ν θ' x) (ν θ x) y} := fun x ↦ by
      rw [show {y | ∀ θ' : Θ, -llr (ν θ x) (ν θ' x) y = llr (ν θ' x) (ν θ x) y} =
          ⋂ θ' : Θ, {y | -llr (ν θ x) (ν θ' x) y = llr (ν θ' x) (ν θ x) y} from by ext y; simp]
      exact MeasurableSet.iInter fun θ' ↦
        measurableSet_eq_fun (measurable_llr _ _).neg (measurable_llr _ _)
    have hP_ae : ∀ x, ∀ᵐ y ∂(ν θ x), ∀ θ' : Θ, -llr (ν θ x) (ν θ' x) y =
        llr (ν θ' x) (ν θ x) y := fun x ↦ ae_all_iff.mpr fun θ' ↦ MeasureTheory.neg_llr (hac θ θ' x)
    filter_upwards [trajLaw_ae_step_y πn (ν θ) (q θ) _ hP_meas hP_ae] with ω hω θ' r
    simp only [pathLLR_def, stepLLR_def, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ neg_eq_iff_eq_neg.mp (hω i.1 θ')
  let E_err (θ' : Θ) : Set (ℕ → StepCoord K 𝒴 𝒵) :=
    {ω | ∃ r : ℕ, πn.stopIdx ω = (r : WithTop ℕ) ∧
      pathLLR ν θ θ' r (aliceHist r ω) ≤ -glrThreshold ν q w η₀ ζ₁ n θ' θ}
  have hdec_ae : ∀ᵐ ω ∂(trajLaw πn (ν θ) (q θ)),
      (πn.stopIdx ω ≠ ⊤ ∧ πn.terminalDecision ω ≠ θ) → ω ∈ ⋃ θ' ∈ alt, E_err θ' := by
    filter_upwards [hneg_ae, trajLaw_ae_mlEst_eq_imp_pathLLR_nonpos πn ν q hac θ] with
      ω hneg hml ⟨htop, hdec⟩
    cases hidx : πn.stopIdx ω with
    | top => exact absurd hidx htop
    | coe r =>
      have hst : πn.stopRule r (aliceHist r ω) = true := by
        have hle : πn.stopIdx ω ≤ (r : WithTop ℕ) := hidx.le
        rw [πn.stopIdx_le_iff] at hle; obtain ⟨k, hk, hst_k⟩ := hle
        rcases lt_or_eq_of_le hk with hlt | rfl
        · exfalso
          have hk_le : πn.stopIdx ω ≤ (k : WithTop ℕ) :=
            πn.stopIdx_le_iff.mpr ⟨k, le_rfl, hst_k⟩
          rw [hidx] at hk_le
          exact (Nat.not_le_of_gt hlt) (WithTop.coe_le_coe.mp hk_le)
        · exact hst_k
      obtain ⟨θ₀, hθ₀⟩ := (glrPolicy_stopRule_true_iff _ _ _ _ _ _ _ _ _).mp hst
      have hml_eq : mlEst ν r (aliceHist r ω) = πn.terminalDecision ω := by
        rw [Policy.terminalDecision_def, stoppedValue_of_eq hidx, glrPolicy_decision]
      have hθ₀_eq : θ₀ = πn.terminalDecision ω := by
        by_contra hne
        have hpos := hΓ_pos θ₀ (πn.terminalDecision ω) (Ne.symm hne)
        have hge := hθ₀ (πn.terminalDecision ω) (Ne.symm hne)
        have hle0 := hml r θ₀ (πn.terminalDecision ω) hml_eq; linarith
      subst hθ₀_eq
      refine Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdec⟩) ⟨r, hidx, ?_⟩
      rw [hneg (πn.terminalDecision ω) r, neg_le_neg_iff]; exact hθ₀ θ (Ne.symm hdec)
  have hmain_ae : (trajLaw πn (ν θ) (q θ)).real
      {ω | πn.stopIdx ω = ⊤ ∨ πn.terminalDecision ω ≠ θ} ≤
      (trajLaw πn (ν θ) (q θ)).real {ω | πn.stopIdx ω = ⊤} +
        (trajLaw πn (ν θ) (q θ)).real (⋃ θ' ∈ alt, E_err θ') := by
    have hae_sub : {ω | πn.stopIdx ω = ⊤ ∨ πn.terminalDecision ω ≠ θ} ≤ᵐ[trajLaw πn (ν θ) (q θ)]
        ({ω | πn.stopIdx ω = ⊤} ∪ ⋃ θ' ∈ alt, E_err θ' : Set _) :=
      hdec_ae.mono fun ω hω hmem ↦ by
        rcases hmem with h | h
        · exact Or.inl h
        · by_cases htop : πn.stopIdx ω = ⊤
          · exact Or.inl htop
          · exact Or.inr (hω ⟨htop, h⟩)
    rw [Measure.real_def, Measure.real_def, Measure.real_def,
      ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
      ((measure_mono_ae hae_sub).trans (measure_union_le _ _))
  have hEerr_le : ∀ θ' ∈ alt, (trajLaw πn (ν θ) (q θ)).real (E_err θ') ≤
      Real.exp (-Γ_min) := fun θ' hθ' ↦ by
    let P_stop : (r : ℕ) → (Iic r → Fin (K + 1) × 𝒴) → Prop :=
      fun r h ↦ pathLLR ν θ θ' r h ≤ -glrThreshold ν q w η₀ ζ₁ n θ' θ
    have hPm : ∀ r, MeasurableSet {h | P_stop r h} := fun r ↦
      measurableSet_le (measurable_pathLLR ν θ θ' r) measurable_const
    have hcom := trajLaw_stopped_change_of_measure_le πn ν q θ θ' (hac θ θ')
      (γ := glrThreshold ν q w η₀ ζ₁ n θ' θ) P_stop hPm fun _ _ hp ↦ hp
    exact (hcom.trans (mul_le_of_le_one_right (Real.exp_nonneg _) measureReal_le_one)).trans
      (Real.exp_le_exp.mpr (neg_le_neg (hΓ_min_le θ θ' (Finset.mem_filter.mp hθ').2)))
  calc (trajLaw πn (ν θ) (q θ)).real {ω | πn.stopIdx ω = ⊤ ∨ πn.terminalDecision ω ≠ θ}
      ≤ 0 + (trajLaw πn (ν θ) (q θ)).real (⋃ θ' ∈ alt, E_err θ') := by linarith [hmain_ae, htop0]
    _ ≤ ∑ θ' ∈ alt, (trajLaw πn (ν θ) (q θ)).real (E_err θ') := by
        rw [zero_add]; exact measureReal_biUnion_finset_le alt E_err
    _ ≤ ∑ _θ' ∈ alt, Real.exp (-Γ_min) := Finset.sum_le_sum hEerr_le
    _ = (alt.card : ℝ) * Real.exp (-Γ_min) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Fintype.card Θ : ℝ) * Real.exp (-Γ_min) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_filter_le _ _))
          (Real.exp_nonneg _)

/-- Every real `r < √(2η) * p1OptValue ν q` is achievable in `(P1)` (`(745)–(753)`). -/
theorem isAchievableP1_of_lt [Fintype Θ] [Nonempty Θ] [MeasurableSpace Θ]
    (hK : 1 ≤ K) (hΘ : 2 ≤ Fintype.card Θ)
    (ν : Θ → Fin (K + 1) → Measure 𝒴) (q : Θ → Fin (K + 1) → Measure 𝒵)
    [∀ θ x, IsProbabilityMeasure (ν θ x)] [∀ θ x, IsProbabilityMeasure (q θ x)]
    (hkl_fin : ∀ θ₁ θ₂ x, klDiv (ν θ₁ x) (ν θ₂ x) ≠ ∞)
    (hkl_null : ∀ θ₁ θ₂, klDiv (ν θ₁ 0) (ν θ₂ 0) = 0)
    (hdist : ∀ θ₁ θ₂ : Θ, θ₁ ≠ θ₂ → ∃ x ≠ 0, 0 < klDiv (ν θ₁ x) (ν θ₂ x))
    {M : ℝ} (hM_pos : 0 < M)
    (hM_bdd : ∀ θ₁ θ₂ x, ∀ᵐ y ∂(ν θ₁ x), |llr (ν θ₁ x) (ν θ₂ x) y| ≤ M)
    (hχ : ∀ θ x, x ≠ 0 → chiSqDiv (q θ x) (q θ 0) ≠ ∞)
    (hno : ∀ θ, ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w (q θ) = q θ 0)
    {η r : ℝ} (hη : 0 < η) (hr : r < Real.sqrt (2 * η) * p1OptValue ν q) :
    IsAchievableP1 ν q η r := by
  classical
  have hopt_pos : 0 < p1OptValue ν q := p1OptValue_pos hK hΘ ν q hkl_fin hdist hχ hno
  by_cases hr_neg : r < 0
  · obtain ⟨w, hw, hw_pos, _⟩ := exists_glr_weights_ge hK hΘ ν q hχ hno
      (δ := p1OptValue ν q / 2) (half_pos hopt_pos)
    let kl_min := Finset.univ.inf' Finset.univ_nonempty fun θ : Θ ↦
      (Finset.univ.filter (· ≠ θ)).inf' (alt_nonempty hΘ θ) fun θ' ↦ klMixRate ν θ θ' (w θ)
    have hkl_pos : 0 < kl_min := (Finset.lt_inf'_iff _).mpr fun θ _ ↦
      (Finset.lt_inf'_iff _).mpr fun θ' hθ' ↦
        klMixRate_pos_of_dist hkl_fin hdist (hw_pos θ) (Finset.mem_filter.mp hθ').2.symm
    let π := glrPolicy ν q w hw (η / 2) (kl_min / 2)
    refine ⟨π, ⟨glrPolicy_timeBudgetOk hK hΘ ν q hkl_fin hkl_null hdist hM_pos hM_bdd hχ hno
        w hw hw_pos (half_pos hη) (half_pos hkl_pos), glrPolicy_covertnessP1 hK hΘ ν q hkl_fin
        hdist hM_pos hM_bdd hχ hno w hw hw_pos (half_pos hη) (by linarith) _⟩, ?_⟩
    exact (EReal.coe_lt_coe_iff.mpr hr_neg).trans_le (exponentP1_nonneg π ν q)
  · have hr_nn : 0 ≤ r := not_lt.mp hr_neg
    let r' := (r + Real.sqrt (2 * η) * p1OptValue ν q) / 2
    have hr_lt : r < r' := by dsimp [r']; linarith
    have hr'_pos : 0 < r' := lt_of_le_of_lt hr_nn hr_lt
    have hlim_c : Tendsto (fun η₀ : ℝ ↦ Real.sqrt (2 * η₀) * p1OptValue ν q)
        (𝓝 η) (𝓝 (Real.sqrt (2 * η) * p1OptValue ν q)) :=
      ((Real.continuous_sqrt.comp (continuous_const.mul continuous_id)).mul
        continuous_const).continuousAt.tendsto
    obtain ⟨ε₀, hε₀, hmem_nhds⟩ := Metric.tendsto_nhds_nhds.mp hlim_c
      (Real.sqrt (2 * η) * p1OptValue ν q - r') (by dsimp [r']; linarith)
    let η₀ := max (η / 2) (η - ε₀ / 2)
    have hη₀_pos : 0 < η₀ := lt_max_of_lt_left (half_pos hη)
    have hη₀_le : η₀ ≤ η := max_le (by linarith) (by linarith)
    have hη₀_gt : r' < Real.sqrt (2 * η₀) * p1OptValue ν q := by
      have hdist_le : dist η₀ η < ε₀ := by
        rw [Real.dist_eq, abs_sub_lt_iff]
        constructor <;> [linarith [hη₀_le, hε₀]; linarith [le_max_right (η / 2) (η - ε₀ / 2)]]
      have hd := hmem_nhds hdist_le; rw [Real.dist_eq, abs_sub_lt_iff] at hd; linarith
    have hsn₀_pos : 0 < Real.sqrt (2 * η₀) := Real.sqrt_pos.mpr (by linarith)
    let δ := (Real.sqrt (2 * η₀) * p1OptValue ν q - r') / (2 * Real.sqrt (2 * η₀))
    have hδ_pos : 0 < δ := by dsimp [δ]; exact div_pos (sub_pos.mpr hη₀_gt) (by positivity)
    obtain ⟨w, hw, hw_pos, hw_ge⟩ := exists_glr_weights_ge hK hΘ ν q hχ hno (δ := δ) hδ_pos
    choose c_lo _ c_χ hc_lo _ hc_χ_pos hc_χ_le _ hα_eq using
      glrAlpha_bounds hK q hχ hno w hw hη₀_pos
    let kl_min := Finset.univ.inf' Finset.univ_nonempty fun θ : Θ ↦
      (Finset.univ.filter (· ≠ θ)).inf' (alt_nonempty hΘ θ) fun θ' ↦ klMixRate ν θ θ' (w θ)
    have hkl_pos : 0 < kl_min := (Finset.lt_inf'_iff _).mpr fun θ _ ↦
      (Finset.lt_inf'_iff _).mpr fun θ' hθ' ↦
        klMixRate_pos_of_dist hkl_fin hdist (hw_pos θ) (Finset.mem_filter.mp hθ').2.symm
    let ζ₁ := min (kl_min / 2)
      ((Real.sqrt (2 * η₀) * p1OptValue ν q - r') / 4 * Real.sqrt c_χ / Real.sqrt (2 * η₀))
    have hζ₁_pos : 0 < ζ₁ := lt_min (half_pos hkl_pos)
      (div_pos (mul_pos (div_pos (sub_pos.mpr hη₀_gt) (by norm_num))
        (Real.sqrt_pos.mpr hc_χ_pos)) hsn₀_pos)
    have hζ_lt : ∀ θ₀ θ' : Θ, θ' ≠ θ₀ → ζ₁ < klMixRate ν θ₀ θ' (w θ₀) := fun θ₀ θ' hne ↦ by
      have h1 : kl_min ≤ klMixRate ν θ₀ θ' (w θ₀) :=
        (Finset.inf'_le (fun t ↦ (Finset.univ.filter (· ≠ t)).inf' (alt_nonempty hΘ t)
          fun t' ↦ klMixRate ν t t' (w t)) (Finset.mem_univ θ₀)).trans
            (Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ θ', hne⟩))
      linarith [min_le_left (kl_min / 2) ((Real.sqrt (2 * η₀) * p1OptValue ν q - r') / 4 *
        Real.sqrt c_χ / Real.sqrt (2 * η₀))]
    let π := glrPolicy ν q w hw η₀ ζ₁
    refine ⟨π, ⟨glrPolicy_timeBudgetOk hK hΘ ν q hkl_fin hkl_null hdist hM_pos hM_bdd hχ hno
        w hw hw_pos hη₀_pos hζ₁_pos, glrPolicy_covertnessP1 hK hΘ ν q hkl_fin hdist hM_pos
        hM_bdd hχ hno w hw hw_pos hη₀_pos hη₀_le ζ₁⟩, ?_⟩
    let c_target : ℝ := (r + r') / 2
    refine lt_of_lt_of_le (b := (c_target : EReal))
      (EReal.coe_lt_coe_iff.mpr (by dsimp [c_target]; linarith))
      (Filter.le_liminf_of_le (by isBoundedDefault) ?_)
    have hlog_ev := (tendsto_const_div_sqrt (Real.log (Fintype.card Θ : ℝ))).eventually_le_const
      (by linarith : (0 : ℝ) < (r' - r) / 2)
    filter_upwards [eventually_ge_atTop (1 : ℕ), hα_eq, hlog_ev] with n hn hαn hlogn
    have hn_pos : (0 : ℝ) < n := by positivity
    have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    split_ifs with h0
    · exact le_top
    · rw [EReal.coe_le_coe_iff]
      have herr_pos : 0 < errProbP1 π ν q n :=
        lt_of_le_of_ne (errProbP1_nonneg π ν q n) (Ne.symm h0)
      have herr_le := glrPolicy_errProbP1_le hK hΘ ν q hkl_fin hdist hM_pos hM_bdd hχ hno w hw
        hw_pos hη₀_pos hζ_lt hn
      let Γ_min := Finset.univ.inf' Finset.univ_nonempty fun θ : Θ ↦
        (Finset.univ.filter (· ≠ θ)).inf' (alt_nonempty hΘ θ) fun θ' ↦
          glrThreshold ν q w η₀ ζ₁ n θ' θ
      have hlog_le : -Real.log (errProbP1 π ν q n) ≥ Γ_min - Real.log (Fintype.card Θ : ℝ) := by
        have hpos_rhs : 0 < (Fintype.card Θ : ℝ) * Real.exp (-Γ_min) :=
          mul_pos (Nat.cast_pos.mpr (by omega)) (Real.exp_pos _)
        have hl := Real.log_le_log herr_pos herr_le
        rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at hl; linarith
      have hΓ_ge : Γ_min / Real.sqrt n ≥ r' := by
        rw [ge_iff_le, le_div_iff₀ hsn_pos, Finset.le_inf'_iff]; intro θ _
        rw [Finset.le_inf'_iff]; intro θ' hθ'
        rw [← le_div_iff₀ hsn_pos]
        have hne : θ' ≠ θ := (Finset.mem_filter.mp hθ').2
        have hχ_fin : chiSqDiv (nonNullMix (w θ') (q θ')) (q θ' 0) ≠ ∞ :=
          chiSqDiv_nonNullMix_ne_top (hχ θ') (w θ')
        have hχ_pos : 0 < (chiSqDiv (nonNullMix (w θ') (q θ')) (q θ' 0)).toReal :=
          lt_of_lt_of_le hc_χ_pos (hc_χ_le θ')
        have hpr_ge : p1OptValue ν q - δ ≤ klMixRate ν θ' θ (w θ') /
            Real.sqrt (chiSqDiv (nonNullMix (w θ') (q θ')) (q θ' 0)).toReal := by
          rw [← pairRatio_of_ne_top ν q θ' (w θ') θ hχ_fin]
          exact (hw_ge θ').trans (thetaWeightVal_le_pairRatio ν q θ' (w θ') hne.symm)
        have hrat_eq (c : ℝ) : (n : ℝ) * (Real.sqrt (2 * η₀) / (Real.sqrt n *
            Real.sqrt (chiSqDiv (nonNullMix (w θ') (q θ')) (q θ' 0)).toReal)) * c /
            Real.sqrt n = Real.sqrt (2 * η₀) * c /
              Real.sqrt (chiSqDiv (nonNullMix (w θ') (q θ')) (q θ' 0)).toReal := by
          field_simp [hn_pos.ne', hsn_pos.ne', (Real.sqrt_pos.mpr hχ_pos).ne']
          rw [Real.sq_sqrt hn_pos.le]
        have h1 : Real.sqrt (2 * η₀) * (p1OptValue ν q - δ) ≤
            (n : ℝ) * (glrAlpha q w η₀ n θ' : ℝ) * klMixRate ν θ' θ (w θ') / Real.sqrt n := by
          rw [hαn θ', hrat_eq, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hpr_ge hsn₀_pos.le
        have h2 : (n : ℝ) * (glrAlpha q w η₀ n θ' : ℝ) * ζ₁ / Real.sqrt n ≤
            (Real.sqrt (2 * η₀) * p1OptValue ν q - r') / 4 := by
          rw [hαn θ', hrat_eq, div_le_iff₀ (Real.sqrt_pos.mpr hχ_pos)]
          have hζ_mul : Real.sqrt (2 * η₀) * ζ₁ ≤
              (Real.sqrt (2 * η₀) * p1OptValue ν q - r') / 4 * Real.sqrt c_χ :=
            ((mul_le_mul_of_nonneg_left (min_le_right _ _) hsn₀_pos.le).trans_eq
              (by field_simp [hsn₀_pos.ne']))
          exact hζ_mul.trans (mul_le_mul_of_nonneg_left
            (Real.sqrt_le_sqrt (hc_χ_le θ')) (by positivity))
        rw [glrThreshold_def, mul_sub, sub_div]
        have hδ_eq : Real.sqrt (2 * η₀) * δ =
            (Real.sqrt (2 * η₀) * p1OptValue ν q - r') / 2 := by
          dsimp [δ]; field_simp [hsn₀_pos.ne']
        linarith
      have hdiv_ge : -Real.log (errProbP1 π ν q n) / Real.sqrt n ≥
          Γ_min / Real.sqrt n - Real.log (Fintype.card Θ : ℝ) / Real.sqrt n := by
        rw [← sub_div]; exact div_le_div_of_nonneg_right hlog_le hsn_pos.le
      dsimp [c_target]; linarith

/-- **Theorem 1 (achievability, `(291)`)**: `√(2η) * p1OptValue ν q ≤ optExponentP1 ν q η`. -/
theorem thm_main_result1 [Fintype Θ] [Nonempty Θ] [MeasurableSpace Θ]
    (hK : 1 ≤ K) (hΘ : 2 ≤ Fintype.card Θ)
    (ν : Θ → Fin (K + 1) → Measure 𝒴) (q : Θ → Fin (K + 1) → Measure 𝒵)
    [∀ θ x, IsProbabilityMeasure (ν θ x)] [∀ θ x, IsProbabilityMeasure (q θ x)]
    (hkl_fin : ∀ θ₁ θ₂ x, klDiv (ν θ₁ x) (ν θ₂ x) ≠ ∞)
    (hkl_null : ∀ θ₁ θ₂, klDiv (ν θ₁ 0) (ν θ₂ 0) = 0)
    (hdist : ∀ θ₁ θ₂ : Θ, θ₁ ≠ θ₂ → ∃ x ≠ 0, 0 < klDiv (ν θ₁ x) (ν θ₂ x))
    {M : ℝ} (hM_pos : 0 < M)
    (hM_bdd : ∀ θ₁ θ₂ x, ∀ᵐ y ∂(ν θ₁ x), |llr (ν θ₁ x) (ν θ₂ x) y| ≤ M)
    (hχ : ∀ θ x, x ≠ 0 → chiSqDiv (q θ x) (q θ 0) ≠ ∞)
    (hno : ∀ θ, ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w (q θ) = q θ 0)
    {η : ℝ} (hη : 0 < η) :
    ((Real.sqrt (2 * η) * p1OptValue ν q : ℝ) : EReal) ≤ optExponentP1 ν q η := by
  rw [← EReal.ge_of_forall_gt_iff_ge]; intro r hr
  have hr' : r < Real.sqrt (2 * η) * p1OptValue ν q := EReal.coe_lt_coe_iff.mp hr
  obtain ⟨π, hπ_adm, hπ_gt⟩ := isAchievableP1_of_lt hK hΘ ν q hkl_fin hkl_null hdist
    hM_pos hM_bdd hχ hno hη hr'
  exact hπ_gt.le.trans (by rw [optExponentP1_def]; exact le_iSup₂_of_le π hπ_adm le_rfl)

/-- **Theorem 1 (finite observation alphabet)**: drops the explicit LLR bound `M` using
`exists_llr_bound_of_fintype`. -/
theorem thm_main_result1_fintype [Fintype Θ] [Nonempty Θ] [MeasurableSpace Θ] [Finite 𝒴]
    (hK : 1 ≤ K) (hΘ : 2 ≤ Fintype.card Θ)
    (ν : Θ → Fin (K + 1) → Measure 𝒴) (q : Θ → Fin (K + 1) → Measure 𝒵)
    [∀ θ x, IsProbabilityMeasure (ν θ x)] [∀ θ x, IsProbabilityMeasure (q θ x)]
    (hkl_fin : ∀ θ₁ θ₂ x, klDiv (ν θ₁ x) (ν θ₂ x) ≠ ∞)
    (hkl_null : ∀ θ₁ θ₂, klDiv (ν θ₁ 0) (ν θ₂ 0) = 0)
    (hdist : ∀ θ₁ θ₂ : Θ, θ₁ ≠ θ₂ → ∃ x ≠ 0, 0 < klDiv (ν θ₁ x) (ν θ₂ x))
    (hχ : ∀ θ x, x ≠ 0 → chiSqDiv (q θ x) (q θ 0) ≠ ∞)
    (hno : ∀ θ, ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w (q θ) = q θ 0)
    {η : ℝ} (hη : 0 < η) :
    ((Real.sqrt (2 * η) * p1OptValue ν q : ℝ) : EReal) ≤ optExponentP1 ν q η := by
  obtain ⟨M, hM_pos, hM_bdd⟩ := exists_llr_bound_of_fintype ν hkl_fin
  exact thm_main_result1 hK hΘ ν q hkl_fin hkl_null hdist hM_pos hM_bdd hχ hno hη

private lemma binaryKL_pos_of_val_ne {p q : unitInterval} (h : (p : ℝ) ≠ (q : ℝ)) :
    0 < klDiv (bernoulliMeasure true false p) (bernoulliMeasure true false q) := by
  rw [← binaryKL_def, pos_iff_ne_zero, ne_eq, binaryKL_eq_zero_iff]
  exact fun heq ↦ h (congrArg Subtype.val heq)

/-- **Tables 1–2 instantiation of Theorem 1**: for `0 < q₀ < 3 / 5` and `0 < η`,
`bernoulliTable1` and `bernoulliTable2 q₀` satisfy all Theorem 1 hypotheses with strictly positive
optimal rate `p1OptValue`. -/
theorem bernoulliTable1_table2_thm1 (q₀ : unitInterval) (hq₀_pos : 0 < (q₀ : ℝ))
    (hq₀_lt : (q₀ : ℝ) < 3 / 5) {η : ℝ} (hη : 0 < η) :
    0 < p1OptValue bernoulliTable1 (bernoulliTable2 q₀) ∧
      ((Real.sqrt (2 * η) * p1OptValue bernoulliTable1 (bernoulliTable2 q₀) : ℝ) : EReal) ≤
        optExponentP1 bernoulliTable1 (bernoulliTable2 q₀) η := by
  have hq₀_lt1 : (q₀ : ℝ) < 1 := hq₀_lt.trans (by norm_num)
  have hfin3 : ∀ t : Fin 3, t = 0 ∨ t = 1 ∨ t = 2 := by decide
  have hkl_fin : ∀ θ₁ θ₂ x : Fin 3,
      klDiv (bernoulliTable1 θ₁ x) (bernoulliTable1 θ₂ x) ≠ ∞ := by
    have hbt1_ne : ∀ θ x : Fin 3, x ≠ 0 →
        ∃ p : unitInterval, 0 < (p : ℝ) ∧ (p : ℝ) < 1 ∧
          bernoulliTable1 θ x = bernoulliMeasure true false p := by
      intro θ x hx
      rcases hfin3 θ with rfl | rfl | rfl <;> rcases hfin3 x with rfl | rfl | rfl
      · exact absurd rfl hx
      · exact ⟨_, by norm_num, by norm_num, bernoulliTable1_0_1⟩
      · exact ⟨_, by norm_num, by norm_num, bernoulliTable1_0_2⟩
      · exact absurd rfl hx
      · exact ⟨_, by norm_num, by norm_num, bernoulliTable1_1_1⟩
      · exact ⟨_, by norm_num, by norm_num, bernoulliTable1_1_2⟩
      · exact absurd rfl hx
      · exact ⟨_, by norm_num, by norm_num, bernoulliTable1_2_1⟩
      · exact ⟨_, by norm_num, by norm_num, bernoulliTable1_2_2⟩
    intro θ₁ θ₂ x
    rcases eq_or_ne x 0 with rfl | hx
    · exact (bernoulliTable1_null_klDiv θ₁ θ₂).symm ▸ ENNReal.zero_ne_top
    · obtain ⟨p₁, _, _, hp₁⟩ := hbt1_ne θ₁ x hx
      obtain ⟨p₂, hp₂0, hp₂1, hp₂⟩ := hbt1_ne θ₂ x hx
      rw [hp₁, hp₂, ← binaryKL_def]
      exact binaryKL_ne_top_of_pos_of_lt_one p₁ hp₂0 hp₂1
  have hdist : ∀ θ₁ θ₂ : Fin 3, θ₁ ≠ θ₂ →
      ∃ x ≠ 0, 0 < klDiv (bernoulliTable1 θ₁ x) (bernoulliTable1 θ₂ x) := by
    intro θ₁ θ₂ hne; fin_cases θ₁ <;> fin_cases θ₂
    · exact absurd rfl hne
    · exact ⟨2, by decide, binaryKL_pos_of_val_ne (by norm_num)⟩
    · exact ⟨1, by decide, binaryKL_pos_of_val_ne (by norm_num)⟩
    · exact ⟨2, by decide, binaryKL_pos_of_val_ne (by norm_num)⟩
    · exact absurd rfl hne
    · exact ⟨1, by decide, binaryKL_pos_of_val_ne (by norm_num)⟩
    · exact ⟨1, by decide, binaryKL_pos_of_val_ne (by norm_num)⟩
    · exact ⟨1, by decide, binaryKL_pos_of_val_ne (by norm_num)⟩
    · exact absurd rfl hne
  have hχ : ∀ θ x : Fin 3, x ≠ 0 →
      chiSqDiv (bernoulliTable2 q₀ θ x) (bernoulliTable2 q₀ θ 0) ≠ ∞ := by
    intro θ x hx
    rw [bernoulliTable2_apply_0]
    rcases hfin3 x with rfl | rfl | rfl
    · exact absurd rfl hx
    · rw [bernoulliTable2_apply_1, chiSqDiv_bernoulliMeasure_of_pos_of_lt_one _ hq₀_pos hq₀_lt1]
      exact ENNReal.ofReal_ne_top
    · rw [bernoulliTable2_apply_2, chiSqDiv_bernoulliMeasure_of_pos_of_lt_one _ hq₀_pos hq₀_lt1]
      exact ENNReal.ofReal_ne_top
  have hno : ∀ θ : Fin 3, ¬ ∃ w : Fin 3 → ℝ≥0,
      IsNonNullWeights w ∧ nonNullMix w (bernoulliTable2 q₀ θ) = bernoulliTable2 q₀ θ 0 := by
    rintro θ ⟨w, hw, heq⟩
    refine bernoulliTable2_no_mixture_eq q₀ hq₀_lt θ ⟨fun i ↦ w i.succ, ?_, ?_⟩
    · rw [Fin.sum_univ_two]
      have hs := hw.2; rw [Fin.sum_univ_three, hw.1, zero_add] at hs; exact hs
    · rw [nonNullMix_def, Fin.sum_univ_three, hw.1, zero_smul, zero_add] at heq; exact heq
  exact ⟨p1OptValue_pos (by decide) (by decide) bernoulliTable1 (bernoulliTable2 q₀)
      hkl_fin hdist hχ hno,
    thm_main_result1_fintype (by decide) (by decide) bernoulliTable1 (bernoulliTable2 q₀)
      hkl_fin bernoulliTable1_null_klDiv hdist hχ hno hη⟩

end GLRPolicyAchievability

end Papers.arxiv_2311_12176
