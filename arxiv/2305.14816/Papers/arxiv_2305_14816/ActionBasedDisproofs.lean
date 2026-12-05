module

public import Papers.arxiv_2305_14816.ActionBased

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Case 1 Disproofs of Literal `lem:action` and `thm:action` (`action.tex`, `proof_action.tex`)

Formalizes Case 1 counterexamples for `arXiv:2305.14816v2` (*Provable Offline Preference-Based
Reinforcement Learning*) demonstrating why literal `lem:action` (`proof_action.tex:4–10`) and
literal `thm:action` (`action.tex:111–118`, `proof_action.tex:30,56`) require repairs:
1. `lem_action_literal_false`: at `H = 1, N = 1, N_{𝒢_{A_0}}(1) = 1`, the literal `log(H * N / δ)`
   good event has probability `0` at `δ = 1` and for some `δ ∈ (0, 1)` for every `c > 0`.
2. `thm_action_literal_missing_rmax_false`: rescaling `rStar ↦ M * rStar`, `Φ_M(x) = σ(x / M)`
   causes suboptimality `M → ∞` while the bound omitting `rMax` stays constant.
3. `thm_action_literal_beta_collapse_false`: the literal `(2 / β) ^ ((β - 2) / (β + 2))` factor
   vanishes as `β → ∞` on a fixed unit hard-margin instance with suboptimality `1`.
4. `thm_action_literal_tie_false`: omitting the unique reachable-optimal hypothesis `hUniq` allows a
   stage-`0` tie with `C_act = 0` to incur suboptimality `1` with probability `1`.
5. `thm_action_literal_half_interval_false`: bounding `deriv Φ ≥ cMin` only on `[-bMax, bMax]`
   rather than `[-2 * bMax, 2 * bMax]` allows identical preference models with positive loss.

All disproofs use standard Lean axioms only. See `ActionBased.lean` for the repaired theorems.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2305_14816

universe u v

/-! ### 1. Shared Counterexample Helpers -/

section ActionDisproofHelpers

private def unifBool : PMF Bool :=
  PMF.ofFintype (fun _ ↦ (1 / 2 : ℝ≥0∞)) (by rw [Fintype.sum_bool]; exact ENNReal.add_halves 1)

private lemma unifBool_apply (b : Bool) : unifBool b = 1 / 2 := rfl

private def unifFin2 : PMF (Fin 2) :=
  PMF.ofFintype (fun _ ↦ (1 / 2 : ℝ≥0∞)) (by rw [Fin.sum_univ_two]; exact ENNReal.add_halves 1)

private lemma unifFin2_apply (x : Fin 2) : unifFin2 x = 1 / 2 := rfl

private lemma ceDisproof_sigmoid_mem (x : ℝ) : Real.sigmoid x ∈ Set.Icc (0 : ℝ) 1 :=
  Set.mem_Icc.mpr ⟨Real.sigmoid_nonneg x, Real.sigmoid_le_one x⟩

private lemma deriv_sigmoid_ge_on_Icc (B : ℝ) {x : ℝ} (hx : x ∈ Set.Icc (-B) B) :
    Real.sigmoid (-B) ^ 2 ≤ deriv Real.sigmoid x := by
  rw [Real.deriv_sigmoid]
  have h1 : Real.sigmoid (-B) ≤ Real.sigmoid x := Real.sigmoid_monotone hx.1
  have h2 : Real.sigmoid (-B) ≤ 1 - Real.sigmoid x := by
    linarith [Real.sigmoid_neg B, Real.sigmoid_monotone hx.2]
  nlinarith [Real.sigmoid_pos (-B)]

private lemma deriv_sigmoid_ge_on_two {x : ℝ} (hx : x ∈ Set.Icc (-(2 : ℝ)) 2) :
    (1 / 81 : ℝ) ≤ deriv Real.sigmoid x := by
  have h1 : Real.exp 1 < (28 / 10 : ℝ) := Real.exp_one_lt_d9.trans (by norm_num)
  have h2 : Real.exp (2 : ℝ) < 8 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
  have hgt : (1 / 9 : ℝ) < Real.sigmoid (-(2 : ℝ)) := by
    rw [Real.sigmoid_def, neg_neg, inv_eq_one_div, lt_div_iff₀ (by positivity)]; linarith
  exact (by nlinarith : (1 / 81 : ℝ) ≤ Real.sigmoid (-(2 : ℝ)) ^ 2).trans
    (deriv_sigmoid_ge_on_Icc 2 hx)

end ActionDisproofHelpers

/-! ### 2. Literal `lem:action` Disproof (`proof_action.tex`) -/

section LemActionDisproof

private def ceActA0 : Bool → Bool → ℝ := fun _ _ ↦ 0
private def ceActA1 : Bool → Bool → ℝ := fun _ a ↦ if a then (1 / 4 : ℝ) else 0
private def ceActA2 : Bool → Bool → ℝ := fun _ a ↦ if a then 0 else (1 / 4 : ℝ)
private def ceActClass : Set (Bool → Bool → ℝ) := {ceActA0, ceActA1, ceActA2}

private lemma ceAct_sigmoid_neg_quarter : (1 / 4 : ℝ) < Real.sigmoid (-(1 / 4 : ℝ)) := by
  have h := (Real.exp_le_exp.mpr (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_lt Real.exp_one_lt_d9
  rw [Real.sigmoid_def, neg_neg, inv_eq_one_div, lt_div_iff₀ (by positivity)]; linarith

private lemma ceAct_half_lt_sigmoid_quarter : (1 / 2 : ℝ) < Real.sigmoid (1 / 4 : ℝ) := by
  linarith [Real.sigmoid_strictMono (by norm_num : (0 : ℝ) < 1 / 4), Real.sigmoid_zero]

private lemma ceAct_bracketing_one (hΦ : ∀ x : ℝ, Real.sigmoid x ∈ Set.Icc (0 : ℝ) 1) :
    condBracketingNumber (advPrefClass Real.sigmoid hΦ ceActClass) (1 / (1 : ℝ)) = 1 := by
  let b : ((Bool × Bool × Bool) → Bool → ℝ) × ((Bool × Bool × Bool) → Bool → ℝ) :=
    (fun _ _ ↦ 1 / 4, fun _ _ ↦ 3 / 4)
  have hcov : IsCondBracketingCover
      (advPrefClass Real.sigmoid hΦ ceActClass) (1 / (1 : ℝ)) {b} := by
    rw [isCondBracketingCover_iff]
    refine ⟨fun b' hb' ↦ ?_, fun p hp ↦ ⟨b, Finset.mem_singleton_self b, fun x y ↦ ?_⟩⟩
    · rw [Finset.mem_singleton.mp hb', isL1CondBracket_iff]
      exact ⟨fun _ _ ↦ by dsimp [b]; norm_num, fun _ ↦ by simp [b]; norm_num⟩
    · rcases (mem_advPrefClass_iff _ _ _ _).mp hp with ⟨Ah, hAh, rfl⟩
      have hbd : ∀ s a, Ah s a ∈ Set.Icc (0 : ℝ) (1 / 4) := fun s a ↦ by
        rcases hAh with rfl | rfl | rfl <;> dsimp [ceActA0, ceActA1, ceActA2] <;>
          [norm_num; (split_ifs <;> norm_num); (split_ifs <;> norm_num)]
      have hlo := ceAct_sigmoid_neg_quarter.le.trans (Real.sigmoid_monotone
        (by linarith [(hbd x.1 x.2.2).1, (hbd x.1 x.2.1).2] :
          -(1 / 4 : ℝ) ≤ Ah x.1 x.2.2 - Ah x.1 x.2.1))
      have hhi := (Real.sigmoid_monotone (by linarith [(hbd x.1 x.2.2).2, (hbd x.1 x.2.1).1] :
        Ah x.1 x.2.2 - Ah x.1 x.2.1 ≤ 1 / 4)).trans
        (show Real.sigmoid (1 / 4 : ℝ) ≤ 3 / 4 by
          linarith [ceAct_sigmoid_neg_quarter, Real.sigmoid_neg (1 / 4 : ℝ)])
      rw [actionPrefTriplePMF_apply]
      cases y <;> simp only [actionPrefPMF_false_toReal, actionPrefPMF_true_toReal] <;>
        dsimp [b] <;> exact ⟨by linarith, by linarith⟩
  exact le_antisymm (by simpa using condBracketingNumber_le_card hcov)
    (one_le_condBracketingNumber_of_nonempty (ε := 1 / (1 : ℝ))
      ⟨actionPrefTriplePMF Real.sigmoid hΦ ceActA0,
        (mem_advPrefClass_iff _ _ _ _).mpr ⟨ceActA0, Or.inl rfl, rfl⟩⟩)

private lemma ceAct_good_empty (hΦ : ∀ x : ℝ, Real.sigmoid x ∈ Set.Icc (0 : ℝ) 1)
    {b : ℝ} (hb : b < (2 * Real.sigmoid (1 / 4) - 1) ^ 2)
    (E : Set (ActionDataset Bool Bool 1 1))
    (hsub : ∀ D ∈ E, ∀ AhHat, IsAdvMLE Real.sigmoid hΦ ceActClass (D 0) AhHat →
      ∑ s : Bool, (PMF.pure false s).toReal * ∑ a₀ : Bool, (PMF.pure false a₀).toReal *
        ∑ a₁ : Bool, (PMF.pure true a₁).toReal *
          (∑ b' : Bool, |(actionPrefPMF Real.sigmoid hΦ AhHat s a₀ a₁ b').toReal -
            (actionPrefPMF Real.sigmoid hΦ ceActA0 s a₀ a₁ b').toReal|) ^ 2 ≤ b) :
    (actionDatasetMeasure 1 1 (fun _ ↦ PMF.pure false) (fun _ _ ↦ PMF.pure false)
      (fun _ _ ↦ PMF.pure true) Real.sigmoid hΦ (fun _ ↦ ceActA0)).real E = 0 := by
  let S₀ : Set ((Bool × Bool × Bool) × Bool) := {z | z.1 ≠ (false, false, true)}
  have hc0 := actionDatasetMeasure_coord_null (H := 1) (N := 1) (fun _ ↦ PMF.pure false)
    (fun _ _ ↦ PMF.pure false) (fun _ _ ↦ PMF.pure true) Real.sigmoid hΦ
    (fun _ ↦ ceActA0) 0 0 S₀ (Set.to_countable S₀).measurableSet fun z hz ↦ by
      rw [actionStepSamplePMF_apply]; rcases z with ⟨⟨s, a₀, a₁⟩, b'⟩
      cases s <;> cases a₀ <;> cases a₁ <;> simp_all [S₀]
  have hdisj : ∀ D, (D 0 0).1 = (false, false, true) → D ∉ E := fun D hg hDE ↦ by
    let AhHat : Bool → Bool → ℝ := if (D 0 0).2 then ceActA1 else ceActA2
    have hp : (D 0 0).1.1 = false ∧ (D 0 0).1.2.1 = false ∧ (D 0 0).1.2.2 = true :=
      ⟨congrArg Prod.fst hg, congrArg (Prod.fst ∘ Prod.snd) hg, congrArg (Prod.snd ∘ Prod.snd) hg⟩
    have hval : ∀ Ah ∈ ceActClass, (actionPrefPMF Real.sigmoid hΦ Ah
        (D 0 0).1.1 (D 0 0).1.2.1 (D 0 0).1.2.2 (D 0 0).2).toReal ≤ Real.sigmoid (1 / 4) := by
      intro Ah hAh; rw [hp.1, hp.2.1, hp.2.2]
      rcases hAh with rfl | rfl | rfl <;> cases (D 0 0).2 <;>
        simp [ceActA0, ceActA1, ceActA2, Real.sigmoid_zero, Real.sigmoid_neg] <;>
        linarith [ceAct_half_lt_sigmoid_quarter]
    have hhat : (actionPrefPMF Real.sigmoid hΦ AhHat (D 0 0).1.1 (D 0 0).1.2.1
        (D 0 0).1.2.2 (D 0 0).2).toReal = Real.sigmoid (1 / 4) := by
      rw [hp.1, hp.2.1, hp.2.2]; cases h : (D 0 0).2 <;> simp [AhHat, h, ceActA1, ceActA2,
        Real.sigmoid_neg]
    have hmle : IsAdvMLE Real.sigmoid hΦ ceActClass (D 0) AhHat := by
      rw [isAdvMLE_iff]
      refine ⟨by cases h : (D 0 0).2 <;> simp [AhHat, h, ceActClass], fun Ah hAh ↦ ?_⟩
      have hph : ∀ n : Fin 1, 0 < (actionPrefPMF Real.sigmoid hΦ AhHat
          (D 0 n).1.1 (D 0 n).1.2.1 (D 0 n).1.2.2 (D 0 n).2).toReal := fun n ↦ by
        rw [Subsingleton.elim n 0, hhat]; exact Real.sigmoid_pos _
      by_cases hpos : ∀ n : Fin 1, 0 < (actionPrefPMF Real.sigmoid hΦ Ah
          (D 0 n).1.1 (D 0 n).1.2.1 (D 0 n).1.2.2 (D 0 n).2).toReal
      · rw [advLogLik_eq_coe hpos, advLogLik_eq_coe hph, WithBot.coe_le_coe]
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hhat]
        exact Real.log_le_log (by simpa using hpos 0) (hval Ah hAh)
      · rw [advLogLik_eq_bot hpos]; exact bot_le
    have htv := hsub D hDE AhHat hmle
    simp only [Fintype.sum_bool, PMF.pure_apply, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      ENNReal.toReal_zero, ENNReal.toReal_one, zero_mul, one_mul, zero_add, add_zero,
      actionPrefPMF_true_toReal, actionPrefPMF_false_toReal] at htv
    have hsum : |(Real.sigmoid (AhHat false true - AhHat false false)) -
          Real.sigmoid (ceActA0 false true - ceActA0 false false)| +
        |(1 - Real.sigmoid (AhHat false true - AhHat false false)) -
          (1 - Real.sigmoid (ceActA0 false true - ceActA0 false false))| =
        2 * Real.sigmoid (1 / 4) - 1 := by
      cases h : (D 0 0).2 <;> simp only [AhHat, h, ↓reduceIte, Bool.false_eq_true, ceActA1,
        ceActA2, ceActA0, sub_zero, zero_sub, sub_self, Real.sigmoid_zero, Real.sigmoid_neg] <;>
        [rw [abs_of_nonpos (by linarith [ceAct_half_lt_sigmoid_quarter]),
          abs_of_nonneg (by linarith [ceAct_half_lt_sigmoid_quarter])];
         rw [abs_of_nonneg (by linarith [ceAct_half_lt_sigmoid_quarter]),
          abs_of_nonpos (by linarith [ceAct_half_lt_sigmoid_quarter])]] <;> ring
    rw [hsum] at htv; linarith
  rw [Measure.real, le_antisymm ((measure_mono (show E ⊆ {D | D 0 0 ∈ S₀} from fun D hDE hg ↦
    hdisj D hg hDE)).trans_eq hc0) bot_le, ENNReal.toReal_zero]

/-- **Disproof of the literal action-based MLE bracketing lemma** (`proof_action.tex`,
`lem:action`): at `H = 1, N = 1, N_{𝒢_{A_0}}(1) = 1`, the literal `c * log(H * N_{𝒢_A}(1/N) / δ)`
good event has probability `0` at `δ = 1` for every `c > 0`, and for every `c > 0` there exists
`δ ∈ (0, 1)` where the good event has probability `0 < 1 - δ`. -/
theorem lem_action_literal_false :
    ∃ (μ : Fin 1 → PMF Bool) (μ₀ μ₁ : Fin 1 → Bool → PMF Bool)
      (𝒢Ah : Fin 1 → Set (Bool → Bool → ℝ)) (AStar : ℕ → Bool → Bool → ℝ),
      let hΦ : ∀ x : ℝ, Real.sigmoid x ∈ Set.Icc (0 : ℝ) 1 :=
        fun x ↦ ⟨Real.sigmoid_nonneg x, Real.sigmoid_le_one x⟩
      (∀ h : Fin 1, AStar h.1 ∈ 𝒢Ah h) ∧
      (∀ h : Fin 1,
        condBracketingNumber (advPrefClass Real.sigmoid hΦ (𝒢Ah h)) (1 / (1 : ℝ)) = 1) ∧
      (∀ c : ℝ, 0 < c →
        let E₁ : Set (ActionDataset Bool Bool 1 1) := {D | ∀ (h : Fin 1) AhHat,
          IsAdvMLE Real.sigmoid hΦ (𝒢Ah h) (D h) AhHat →
          ∑ s : Bool, (μ h s).toReal * ∑ a₀ : Bool, (μ₀ h s a₀).toReal * ∑ a₁ : Bool,
            (μ₁ h s a₁).toReal * (∑ b : Bool,
              |(actionPrefPMF Real.sigmoid hΦ AhHat s a₀ a₁ b).toReal -
                (actionPrefPMF Real.sigmoid hΦ (AStar h.1) s a₀ a₁ b).toReal|) ^ 2 ≤ c *
            Real.log ((1 : ℝ) * ((condBracketingNumber (advPrefClass Real.sigmoid hΦ (𝒢Ah h))
              (1 / (1 : ℝ))).toNat : ℝ) / 1) / 1}
        (actionDatasetMeasure 1 1 μ μ₀ μ₁ Real.sigmoid hΦ AStar).real E₁ = 0 ∧
        ¬ ∃ E : Set (ActionDataset Bool Bool 1 1), MeasurableSet E ∧
          0 < (actionDatasetMeasure 1 1 μ μ₀ μ₁ Real.sigmoid hΦ AStar).real E ∧ E ⊆ E₁) ∧
      (∀ c : ℝ, 0 < c → ∃ δ ∈ Set.Ioo (0 : ℝ) 1,
        let Eδ : Set (ActionDataset Bool Bool 1 1) := {D | ∀ (h : Fin 1) AhHat,
          IsAdvMLE Real.sigmoid hΦ (𝒢Ah h) (D h) AhHat →
          ∑ s : Bool, (μ h s).toReal * ∑ a₀ : Bool, (μ₀ h s a₀).toReal * ∑ a₁ : Bool,
            (μ₁ h s a₁).toReal * (∑ b : Bool,
              |(actionPrefPMF Real.sigmoid hΦ AhHat s a₀ a₁ b).toReal -
                (actionPrefPMF Real.sigmoid hΦ (AStar h.1) s a₀ a₁ b).toReal|) ^ 2 ≤ c *
            Real.log ((1 : ℝ) * ((condBracketingNumber (advPrefClass Real.sigmoid hΦ (𝒢Ah h))
              (1 / (1 : ℝ))).toNat : ℝ) / δ) / 1}
        (actionDatasetMeasure 1 1 μ μ₀ μ₁ Real.sigmoid hΦ AStar).real Eδ = 0 ∧ 0 < 1 - δ ∧
        ¬ ∃ E : Set (ActionDataset Bool Bool 1 1), MeasurableSet E ∧
          1 - δ ≤ (actionDatasetMeasure 1 1 μ μ₀ μ₁ Real.sigmoid hΦ AStar).real E ∧ E ⊆ Eδ) := by
  have hgap : (0 : ℝ) < (2 * Real.sigmoid (1 / 4) - 1) ^ 2 :=
    sq_pos_of_pos (by linarith [ceAct_half_lt_sigmoid_quarter])
  refine ⟨fun _ ↦ PMF.pure false, fun _ _ ↦ PMF.pure false, fun _ _ ↦ PMF.pure true,
    fun _ ↦ ceActClass, fun _ ↦ ceActA0, fun _ ↦ Or.inl rfl, fun _ ↦ ceAct_bracketing_one _,
    ?_, ?_⟩
  · intro c _ E₁
    have hcb : condBracketingNumber (advPrefClass Real.sigmoid ceDisproof_sigmoid_mem ceActClass)
        (1 / (1 : ℝ)) = 1 := ceAct_bracketing_one _
    have hz := ceAct_good_empty _ hgap E₁ fun D hDE AhHat hmle ↦ by
      have hle := hDE 0 AhHat hmle; dsimp only at hle; erw [hcb] at hle; simpa using hle
    exact ⟨hz, fun ⟨E, _, hpos, hsub⟩ ↦ by
      have hzE := ceAct_good_empty (fun x ↦ ⟨Real.sigmoid_nonneg x, Real.sigmoid_le_one x⟩) hgap
        E fun D hDE AhHat hmle ↦ by
          have hle := hsub hDE 0 AhHat hmle; dsimp only at hle; erw [hcb] at hle; simpa using hle
      linarith⟩
  · intro c hc
    let t := min (1 / 2 : ℝ) ((2 * Real.sigmoid (1 / 4) - 1) ^ 2 / (2 * c))
    let δ := Real.exp (-t)
    have hδ_lt : δ < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (lt_min (by norm_num)
      (div_pos hgap (by linarith))))
    refine ⟨δ, ⟨Real.exp_pos _, hδ_lt⟩, ?_⟩; intro Eδ
    have hct : c * t ≤ (2 * Real.sigmoid (1 / 4) - 1) ^ 2 / 2 :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hc.le).trans_eq (by field_simp [hc.ne'])
    have hcb : condBracketingNumber (advPrefClass Real.sigmoid ceDisproof_sigmoid_mem ceActClass)
        (1 / (1 : ℝ)) = 1 := ceAct_bracketing_one _
    have hz := ceAct_good_empty _ (b := c * t) (by linarith) Eδ fun D hDE AhHat hmle ↦ by
      have hle := hDE 0 AhHat hmle; dsimp only at hle; erw [hcb] at hle; simpa [δ] using hle
    exact ⟨hz, sub_pos.mpr hδ_lt, fun ⟨E, _, _, hsub⟩ ↦ by
      have hzE := ceAct_good_empty (fun x ↦ ⟨Real.sigmoid_nonneg x, Real.sigmoid_le_one x⟩)
        (b := c * t) (by linarith) E fun D hDE AhHat hmle ↦ by
          have hle := hsub hDE 0 AhHat hmle; dsimp only at hle; erw [hcb] at hle
          simpa [δ] using hle
      linarith⟩

end LemActionDisproof

/-! ### 3. Missing `rMax` and Collapsing `(2 / β)` Counterexamples -/

section ScaleAndBetaDisproofs

private def ceScalePStar : FhTransition Bool Bool := ⟨PMF.pure false, fun _ _ _ ↦ PMF.pure false⟩
private def ceScaleR (M : ℝ) : ℕ → Bool → Bool → ℝ := fun _ _ a ↦ if a then M else 0
private def ceScalePhi (M : ℝ) : ℝ → ℝ := fun x ↦ Real.sigmoid (x / M)
private lemma ceScalePhi_mem (M : ℝ) (x : ℝ) : ceScalePhi M x ∈ Set.Icc (0 : ℝ) 1 :=
  Set.mem_Icc.mpr ⟨Real.sigmoid_nonneg _, Real.sigmoid_le_one _⟩
private def ceScaleABad (M : ℝ) : Bool → Bool → ℝ := fun _ a ↦ if a then -M else 0
private def ceScaleClass (M : ℝ) : Set (Bool → Bool → ℝ) :=
  {fhOptAdv 1 ceScalePStar (ceScaleR M) 0, ceScaleABad M}
private def ceScaleMu : Fin 1 → PMF Bool := fun _ ↦ PMF.pure false
private def ceScaleMu0 : Fin 1 → Bool → PMF Bool := fun _ _ ↦ PMF.pure true
private def ceScaleMu1 : Fin 1 → Bool → PMF Bool := fun _ _ ↦ unifBool

private lemma ceScale_opt {M : ℝ} (hM : 0 < M) (s a : Bool) :
    (fhOptQ 1 ceScalePStar (ceScaleR M) 0 s a = if a then M else 0) ∧
    (fhOptV 1 ceScalePStar (ceScaleR M) 0 s = M) ∧
    (fhOptPolicy 1 ceScalePStar (ceScaleR M) 0 s = true) ∧
    (fhOptAdv 1 ceScalePStar (ceScaleR M) 0 s a = if a then 0 else -M) := by
  have hQ : ∀ b : Bool, fhOptQ 1 ceScalePStar (ceScaleR M) 0 s b = if b then M else 0 := fun b ↦ by
    rw [fhOptQ_eq]; simp [ceScaleR]
  have hV : fhOptV 1 ceScalePStar (ceScaleR M) 0 s = M := by
    rw [fhOptV_step 1 _ _ (by decide)]
    exact le_antisymm (Finset.sup'_le _ _ fun b _ ↦ by rw [hQ]; cases b <;> simp [hM.le])
      ((hQ true).symm.trans_le (Finset.le_sup' (fun b : Bool ↦ fhOptQ 1 ceScalePStar (ceScaleR M)
        0 s b) (Finset.mem_univ true)))
  have hP : fhOptPolicy 1 ceScalePStar (ceScaleR M) 0 s = true := by
    have h := fhOptQ_fhOptPolicy_eq_fhOptV 1 ceScalePStar (ceScaleR M) (by decide : 0 < 1) s
    rw [hQ, hV] at h; cases hpol : fhOptPolicy 1 ceScalePStar (ceScaleR M) 0 s <;> [simp_all; rfl]
  refine ⟨hQ a, hV, hP, ?_⟩; rw [fhOptAdv_apply, hQ a, hV]; cases a <;> simp

private lemma ceScale_bracketing (M : ℝ) :
    (∀ _h : Fin 1, condBracketingNumber (advPrefClass (ceScalePhi M) (ceScalePhi_mem M)
      (ceScaleClass M)) (1 / (1 : ℝ)) ≠ ⊤) ∧
    0 < (Finset.univ.sup fun _ : Fin 1 ↦ (condBracketingNumber (advPrefClass (ceScalePhi M)
      (ceScalePhi_mem M) (ceScaleClass M)) (1 / (1 : ℝ))).toNat) ∧
    ((Finset.univ.sup fun _ : Fin 1 ↦ (condBracketingNumber (advPrefClass (ceScalePhi M)
      (ceScalePhi_mem M) (ceScaleClass M)) (1 / (1 : ℝ))).toNat : ℕ) : ℝ) ≤ 2 := by
  have hcb : condBracketingNumber (advPrefClass (ceScalePhi M) (ceScalePhi_mem M)
      (ceScaleClass M)) (1 / (1 : ℝ)) ≤ 2 := action_bracketing_pair_le_two _ _ _ _ (by norm_num)
  have hfin : condBracketingNumber (advPrefClass (ceScalePhi M) (ceScalePhi_mem M)
      (ceScaleClass M)) (1 / (1 : ℝ)) ≠ ⊤ :=
    ne_top_of_le_ne_top (by decide : (2 : ℕ∞) ≠ ⊤) hcb
  exact ⟨fun _ ↦ hfin, by simpa using action_ng_pos_of_mem _ _ hfin (Or.inl rfl),
    by simpa using ENat.toNat_le_of_le_natCast hcb⟩

private lemma ceScale_conc {M : ℝ} (hM : 0 < M) :
    actionConc 1 ceScalePStar (fhOptPolicy 1 ceScalePStar (ceScaleR M))
      (fhOptAdv 1 ceScalePStar (ceScaleR M)) (fun _ ↦ ceScaleClass M)
      ceScaleMu ceScaleMu0 ceScaleMu1 = 1 := by
  rw [actionConc_def]
  have hvis0 := fhStateVisitationPMF_zero (H := 1) ceScalePStar
    (fhOptPolicy 1 ceScalePStar (ceScaleR M)).toHistoryPolicy (by decide)
  have hp : ∀ s : Bool, fhOptPolicy 1 ceScalePStar (ceScaleR M) 0 s = true :=
    fun s ↦ (ceScale_opt hM s true).2.2.1
  have ha : ∀ s a : Bool, fhOptAdv 1 ceScalePStar (ceScaleR M) 0 s a = if a then 0 else -M :=
    fun s a ↦ (ceScale_opt hM s a).2.2.2
  have hnd (Ah : Bool → Bool → ℝ) :
      ∑ s : Bool, (fhStateVisitationPMF 1 ceScalePStar
        (fhOptPolicy 1 ceScalePStar (ceScaleR M)).toHistoryPolicy 0 s).toReal *
          ((1 / (Fintype.card Bool : ℝ)) * ∑ a₁ : Bool,
            actionAdvLoss (fhOptAdv 1 ceScalePStar (ceScaleR M) 0) Ah s
              (fhOptPolicy 1 ceScalePStar (ceScaleR M) 0 s) a₁) =
        ∑ s : Bool, (ceScaleMu 0 s).toReal * ∑ a₀ : Bool, (ceScaleMu0 0 s a₀).toReal *
          ∑ a₁ : Bool, (ceScaleMu1 0 s a₁).toReal *
            actionAdvLoss (fhOptAdv 1 ceScalePStar (ceScaleR M) 0) Ah s a₀ a₁ := by
    erw [hvis0]; simp_rw [hp]
    simp [ceScalePStar, ceScaleMu, ceScaleMu0, ceScaleMu1, unifBool_apply]
  refine le_antisymm (iSup₂_le fun h Ah ↦ ?_)
    (le_iSup₂_of_le (0 : Fin 1) ⟨ceScaleABad M, Or.inr rfl⟩ ?_)
  · rw [Fin.eq_zero h, Fin.val_zero, hnd Ah.1]; exact ENNReal.div_le_of_le_mul' (by rw [mul_one])
  · rw [Fin.val_zero, hnd (ceScaleABad M)]
    have hval : ∑ s : Bool, (ceScaleMu 0 s).toReal * ∑ a₀ : Bool, (ceScaleMu0 0 s a₀).toReal *
        ∑ a₁ : Bool, (ceScaleMu1 0 s a₁).toReal *
          actionAdvLoss (fhOptAdv 1 ceScalePStar (ceScaleR M) 0) (ceScaleABad M) s a₀ a₁ =
        2 * M ^ 2 := by
      simp_rw [actionAdvLoss_apply, ha]
      simp [ceScaleMu, ceScaleMu0, ceScaleMu1, unifBool_apply, ceScaleABad]; ring
    rw [hval, ENNReal.div_self (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top]

private lemma ceScale_props {M : ℝ} (hM : 0 < M) :
    (∀ τ : Fin 1 → Bool × Bool,
      0 ≤ fhAdditiveReward 1 (ceScaleR M) τ ∧ fhAdditiveReward 1 (ceScaleR M) τ ≤ M) ∧
    (∀ h : Fin 1, ∀ s : Bool, 0 < (fhStateVisitationPMF 1 ceScalePStar
        (fhOptPolicy 1 ceScalePStar (ceScaleR M)).toHistoryPolicy h s).toReal →
      ∀ a ≠ fhOptPolicy 1 ceScalePStar (ceScaleR M) h.1 s,
        fhOptQ 1 ceScalePStar (ceScaleR M) h.1 s a < fhOptV 1 ceScalePStar (ceScaleR M) h.1 s) ∧
    HasHardMargin 1 ceScalePStar (fhOptPolicy 1 ceScalePStar (ceScaleR M))
      (fhOptQ 1 ceScalePStar (ceScaleR M)) M ∧
    (∀ _h : Fin 1, ∀ Ah ∈ ceScaleClass M, ∀ s a, |Ah s a| ≤ M) ∧
    Differentiable ℝ (ceScalePhi M) ∧
    (∀ x ∈ Set.Icc (-(2 * M)) (2 * M), 1 / (81 * M) ≤ deriv (ceScalePhi M) x) := by
  refine ⟨fun τ ↦ ?_, fun h s _ a ha ↦ ?_, ?_, fun _ Ah hAh s a ↦ ?_, fun x ↦ ?_, fun x hx ↦ ?_⟩
  · simp only [fhAdditiveReward_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, ceScaleR]; split_ifs <;> exact ⟨by linarith, by linarith⟩
  · rw [Fin.eq_zero h, Fin.val_zero, (ceScale_opt hM s true).2.2.1] at ha
    rw [Fin.eq_zero h, Fin.val_zero]
    cases a <;> simp_all [(ceScale_opt hM s _).1, (ceScale_opt hM s true).2.1]
  · rw [hasHardMargin_iff]; intro h s a _ hpos
    rw [Fin.eq_zero h, Fin.val_zero, (ceScale_opt hM s true).2.2.1,
      (ceScale_opt hM s _).1, (ceScale_opt hM s _).1] at hpos ⊢
    cases a <;> simp_all [abs_of_pos hM]
  · rcases hAh with rfl | rfl <;> [rw [(ceScale_opt hM s a).2.2.2]; dsimp [ceScaleABad]] <;>
      cases a <;> simp [abs_of_pos hM, hM.le]
  · exact ((Real.hasDerivAt_sigmoid (x / M)).comp x
      ((hasDerivAt_id x).div_const M)).differentiableAt
  · have hd := ((Real.hasDerivAt_sigmoid (x / M)).comp x
      ((hasDerivAt_id x).div_const M)).congr_deriv (by rw [div_eq_mul_inv])
    change HasDerivAt (ceScalePhi M) _ x at hd; rw [hd.deriv]
    have hds := deriv_sigmoid_ge_on_two (x := x / M)
      ⟨(le_div_iff₀ hM).mpr (by linarith [hx.1]), (div_le_iff₀ hM).mpr (by linarith [hx.2])⟩
    rw [Real.deriv_sigmoid] at hds
    exact (show 1 / (81 * M) = (1 / 81) * (1 / M) by ring).trans_le
      (mul_le_mul_of_nonneg_right hds (one_div_nonneg.mpr hM.le))

private lemma ceScale_bad_subopt {M : ℝ} (hM : 0 < M) {E : Set (ActionDataset Bool Bool 1 1)}
    (hE : 1 - (1 / 4 : ℝ) ≤ (actionDatasetMeasure 1 1 ceScaleMu ceScaleMu0 ceScaleMu1
      (ceScalePhi M) (ceScalePhi_mem M) (fhOptQ 1 ceScalePStar (ceScaleR M))).real E) :
    ∃ D ∈ E, ∃ (AhHat : Fin 1 → Bool → Bool → ℝ) (hpi : FhDetMarkovPolicy Bool Bool),
      (∀ h : Fin 1,
        IsAdvMLE (ceScalePhi M) (ceScalePhi_mem M) (ceScaleClass M) (D h) (AhHat h)) ∧
      IsGreedyAdvPolicy AhHat hpi ∧
      fhTrajValue 1 (fhAdditiveReward 1 (ceScaleR M)) ceScalePStar
          (fhOptPolicy 1 ceScalePStar (ceScaleR M)).toHistoryPolicy -
        fhTrajValue 1 (fhAdditiveReward 1 (ceScaleR M)) ceScalePStar hpi.toHistoryPolicy = M := by
  let P := actionDatasetMeasure 1 1 ceScaleMu ceScaleMu0 ceScaleMu1
    (ceScalePhi M) (ceScalePhi_mem M) (fhOptQ 1 ceScalePStar (ceScaleR M))
  let S₁ : Set ((Bool × Bool × Bool) × Bool) := {z | z.1 = (false, true, true)}
  let B : Set (ActionDataset Bool Bool 1 1) := {D | (D 0 0).1 = (false, true, true)}
  have hS₁m : MeasurableSet S₁ := (Set.to_countable S₁).measurableSet
  have hm : Measurable (fun D : ActionDataset Bool Bool 1 1 ↦ D 0 0) :=
    (measurable_pi_apply 0).comp (measurable_pi_apply 0)
  have hBm : MeasurableSet B := hS₁m.preimage hm
  have hPB : P B = (1 / 2 : ℝ≥0∞) := by
    rw [show B = (fun D : ActionDataset Bool Bool 1 1 ↦ D 0 0) ⁻¹' S₁ from rfl,
      ← Measure.map_apply hm hS₁m, show P = actionDatasetMeasure 1 1 ceScaleMu ceScaleMu0
        ceScaleMu1 (ceScalePhi M) (ceScalePhi_mem M) (fhOptQ 1 ceScalePStar (ceScaleR M))
        from rfl, actionDatasetMeasure_map_coord, Fin.val_zero,
      (actionStepSamplePMF (ceScaleMu 0) (ceScaleMu0 0) (ceScaleMu1 0) (ceScalePhi M)
        (ceScalePhi_mem M) (fhOptQ 1 ceScalePStar (ceScaleR M) 0)).toMeasure_apply hS₁m,
      tsum_fintype, Fintype.sum_prod_type]
    simp only [Set.indicator_apply, S₁, Set.mem_ofPred_eq]
    rw [Finset.sum_eq_single (false, true, true) (fun _ _ ht ↦ by simp [ht]) (by simp)]
    simp only [↓reduceIte, actionStepSamplePMF_apply, ceScaleMu, ceScaleMu0, ceScaleMu1,
      PMF.pure_apply_self, unifBool_apply, mul_one, one_mul, Fintype.sum_bool, ← mul_add]
    have h1 := (actionPrefPMF (ceScalePhi M) (ceScalePhi_mem M)
      (fhOptQ 1 ceScalePStar (ceScaleR M) 0) false true true).tsum_coe
    rw [tsum_fintype, Fintype.sum_bool] at h1; rw [h1, mul_one]
  have hBc : P.real Bᶜ = 1 / 2 := by
    rw [Measure.real, measure_compl hBm (measure_ne_top P B), measure_univ, hPB]; norm_num
  obtain ⟨D, hDE, hDB⟩ : ∃ D ∈ E, D ∈ B := by
    by_contra hall; push Not at hall
    linarith [(measureReal_mono (show E ⊆ Bᶜ from hall) (measure_ne_top P Bᶜ)).trans_eq hBc]
  let AhHat : Fin 1 → Bool → Bool → ℝ := fun _ ↦ ceScaleABad M
  let hpi : FhDetMarkovPolicy Bool Bool := fun _ _ ↦ false
  have hmle : ∀ h : Fin 1,
      IsAdvMLE (ceScalePhi M) (ceScalePhi_mem M) (ceScaleClass M) (D h) (AhHat h) := fun h ↦ by
    rw [Fin.eq_zero h, isAdvMLE_iff]; refine ⟨Or.inr rfl, fun Ah _ ↦ ?_⟩
    have h0 : ∀ A₀, actionPrefPMF (ceScalePhi M) (ceScalePhi_mem M) A₀ (D 0 0).1.1
        (D 0 0).1.2.1 (D 0 0).1.2.2 (D 0 0).2 =
        bernoulliReal (ceScalePhi M 0) (ceScalePhi_mem M 0) (D 0 0).2 := fun A₀ ↦ by
      rw [hDB, actionPrefPMF_def]; simp [sub_self]
    have hp : ∀ A₀ (n : Fin 1), 0 < (actionPrefPMF (ceScalePhi M) (ceScalePhi_mem M) A₀
        (D 0 n).1.1 (D 0 n).1.2.1 (D 0 n).1.2.2 (D 0 n).2).toReal := fun A₀ n ↦ by
      rw [Subsingleton.elim n 0, h0 A₀]
      cases (D 0 0).2 <;> simp [ceScalePhi, Real.sigmoid_zero]; norm_num
    rw [advLogLik_eq_coe (hp Ah), advLogLik_eq_coe (hp (AhHat 0))]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, h0]; exact le_rfl
  have hval_star : fhTrajValue 1 (fhAdditiveReward 1 (ceScaleR M)) ceScalePStar
      (fhOptPolicy 1 ceScalePStar (ceScaleR M)).toHistoryPolicy = M := by
    rw [FhDetMarkovPolicy.toHistoryPolicy_def, fhTrajValue_additive_eq,
      Finset.sum_eq_single false (fun _ _ hs ↦ by simp [ceScalePStar, hs]) (by simp),
      show ceScalePStar.init = PMF.pure false from rfl, PMF.pure_apply_self,
      ENNReal.toReal_one, one_mul, fhMarkovV_fhOptPolicy_eq, (ceScale_opt hM false true).2.1]
  have hval_pi : fhTrajValue 1 (fhAdditiveReward 1 (ceScaleR M)) ceScalePStar
      hpi.toHistoryPolicy = 0 := by
    rw [FhDetMarkovPolicy.toHistoryPolicy_def, fhTrajValue_additive_eq,
      Finset.sum_eq_single false (fun _ _ hs ↦ by simp [ceScalePStar, hs]) (by simp),
      fhMarkovV_eq_sum_fhMarkovQ 1 _ _ _ (by decide),
      Finset.sum_eq_single false (fun _ _ ha ↦ by simp [hpi, ha]) (by simp)]
    simp [ceScalePStar, fhMarkovQ_eq, ceScaleR, hpi]
  exact ⟨D, hDE, AhHat, hpi, hmle, (isGreedyAdvPolicy_iff _ _).mpr fun _ _ a ↦ by
    dsimp [AhHat, hpi, ceScaleABad]; cases a <;> simp [hM.le], by linarith⟩

/-- **Case 1 disproof of omitted `rMax` factor in literal `thm:action`** (`action.tex:115`):
for every candidate constant `c > 0`, rescaling rewards by `M` (`rStar ↦ M * rStar`,
`Φ_M(x) = σ(x / M)`) preserves `N_{𝒢_A} ≤ 2`, `C_act = 1`, `α₀ = M`, `κ_A = 81 * M`, and all
standing assumptions including `hUniq` and `[-2 * bMax, 2 * bMax]`, so the bound without `rMax`
stays bounded in `M` while suboptimality equals `M`. -/
theorem thm_action_literal_missing_rmax_false :
    ∀ c : ℝ, 0 < c →
    ∃ (μ : Fin 1 → PMF Bool) (μ₀ μ₁ : Fin 1 → Bool → PMF Bool)
      (PStar : FhTransition Bool Bool) (rStep : ℕ → Bool → Bool → ℝ)
      (Φ : ℝ → ℝ) (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1)
      (𝒢Ah : Fin 1 → Set (Bool → Bool → ℝ)) (rMax bMax cMin α₀ β δ : ℝ),
      0 < rMax ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 < α₀ ∧ 0 < β ∧ 0 < cMin ∧
      (∀ τ : Fin 1 → Bool × Bool,
        0 ≤ fhAdditiveReward 1 rStep τ ∧ fhAdditiveReward 1 rStep τ ≤ rMax) ∧
      (∀ h : Fin 1, ∀ s : Bool, 0 < (fhStateVisitationPMF 1 PStar
          (fhOptPolicy 1 PStar rStep).toHistoryPolicy h s).toReal →
        ∀ a ≠ fhOptPolicy 1 PStar rStep h.1 s,
          fhOptQ 1 PStar rStep h.1 s a < fhOptV 1 PStar rStep h.1 s) ∧
      HasSoftMargin 1 PStar (fhOptPolicy 1 PStar rStep) (fhOptQ 1 PStar rStep) α₀ β ∧
      (∀ h : Fin 1, fhOptAdv 1 PStar rStep h.1 ∈ 𝒢Ah h) ∧
      (∀ h : Fin 1, ∀ Ah ∈ 𝒢Ah h, ∀ s a, |Ah s a| ≤ bMax) ∧
      Differentiable ℝ Φ ∧
      (∀ x ∈ Set.Icc (-(2 * bMax)) (2 * bMax), cMin ≤ deriv Φ x) ∧
      actionConc 1 PStar (fhOptPolicy 1 PStar rStep)
        (fhOptAdv 1 PStar rStep) 𝒢Ah μ μ₀ μ₁ ≠ ⊤ ∧
      (∀ h : Fin 1, condBracketingNumber (advPrefClass Φ hΦ (𝒢Ah h)) (1 / (1 : ℝ)) ≠ ⊤) ∧
      let N_A := Finset.univ.sup fun h : Fin 1 ↦
        (condBracketingNumber (advPrefClass Φ hΦ (𝒢Ah h)) (1 / (1 : ℝ))).toNat
      let C_act := (actionConc 1 PStar (fhOptPolicy 1 PStar rStep)
        (fhOptAdv 1 PStar rStep) 𝒢Ah μ μ₀ μ₁).toReal
      let rhsNoRMax := c * (1 : ℝ) * (Fintype.card Bool : ℝ) *
        ((2 / β) ^ (β / (β + 2)) * (1 + β / 2)) * (1 / α₀) ^ (2 * β / (β + 2)) *
        (4 * (1 / cMin) ^ 2 * C_act *
          Real.log (Real.exp 1 * (1 : ℝ) * (N_A : ℝ) / δ) / (1 : ℝ)) ^ (β / (β + 2))
      ¬ ∃ E : Set (ActionDataset Bool Bool 1 1), MeasurableSet E ∧
        1 - δ ≤ (actionDatasetMeasure 1 1 μ μ₀ μ₁ Φ hΦ (fhOptQ 1 PStar rStep)).real E ∧
        ∀ D ∈ E, ∀ (AhHat : Fin 1 → Bool → Bool → ℝ) (hpi : FhDetMarkovPolicy Bool Bool),
          (∀ h : Fin 1, IsAdvMLE Φ hΦ (𝒢Ah h) (D h) (AhHat h)) →
          IsGreedyAdvPolicy AhHat hpi →
          fhTrajValue 1 (fhAdditiveReward 1 rStep) PStar
              (fhOptPolicy 1 PStar rStep).toHistoryPolicy -
            fhTrajValue 1 (fhAdditiveReward 1 rStep) PStar hpi.toHistoryPolicy ≤ rhsNoRMax := by
  intro c hc
  let M : ℝ := 648 * c * Real.sqrt (Real.log (8 * Real.exp 1)) + 1
  have hlog_pos : 0 < Real.log (8 * Real.exp 1) := Real.log_pos
    (by linarith [Real.exp_pos 1, Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)])
  have hM : 0 < M := by positivity
  obtain ⟨hr, hu, hh, hb, hd, hdv⟩ := ceScale_props hM
  obtain ⟨hfin, hNA_pos, hNA_le⟩ := ceScale_bracketing M
  have hc1 := ceScale_conc hM
  refine ⟨ceScaleMu, ceScaleMu0, ceScaleMu1, ceScalePStar, ceScaleR M, ceScalePhi M,
    ceScalePhi_mem M, fun _ ↦ ceScaleClass M, M, M, 1 / (81 * M), M, 2, 1 / 4,
    hM, by norm_num, by norm_num, hM, by norm_num, by positivity, hr, hu,
    hasSoftMargin_of_hasHardMargin 1 _ _ _ hM (by norm_num) hh,
    fun h ↦ by rw [Fin.eq_zero h, Fin.val_zero]; exact Or.inl rfl,
    hb, hd, hdv, by rw [hc1]; simp, hfin, fun ⟨E, _, hE, hbd⟩ ↦ ?_⟩
  let N_A := Finset.univ.sup fun h : Fin 1 ↦
    (condBracketingNumber (advPrefClass (ceScalePhi M) (ceScalePhi_mem M)
      (ceScaleClass M)) (1 / (1 : ℝ))).toNat
  let C_act := (actionConc 1 ceScalePStar (fhOptPolicy 1 ceScalePStar (ceScaleR M))
    (fhOptAdv 1 ceScalePStar (ceScaleR M)) (fun _ ↦ ceScaleClass M)
    ceScaleMu ceScaleMu0 ceScaleMu1).toReal
  let rhsNoRMax := c * (1 : ℝ) * (Fintype.card Bool : ℝ) *
    ((2 / (2 : ℝ)) ^ ((2 : ℝ) / (2 + 2)) * (1 + (2 : ℝ) / 2)) *
    (1 / M) ^ (2 * (2 : ℝ) / (2 + 2)) * (4 * (1 / (1 / (81 * M))) ^ 2 * C_act *
      Real.log (Real.exp 1 * (1 : ℝ) * (N_A : ℝ) / (1 / 4)) / (1 : ℝ)) ^ ((2 : ℝ) / (2 + 2))
  obtain ⟨D, hDE, AhHat, hpi, hmle, hgreedy, hsub⟩ := ceScale_bad_subopt hM hE
  have hle : M ≤ rhsNoRMax := hsub.symm.trans_le (hbd D hDE AhHat hpi hmle hgreedy)
  have hCA : C_act = 1 := by dsimp [C_act]; rw [hc1]; simp
  have hNA1 : (1 : ℝ) ≤ N_A := Nat.one_le_cast.mpr hNA_pos; have hNA2 : (N_A : ℝ) ≤ 2 := hNA_le
  have hrhs_le : rhsNoRMax ≤ 648 * c * Real.sqrt (Real.log (8 * Real.exp 1)) := by
    dsimp [rhsNoRMax]; rw [hCA]; norm_num; rw [← Real.sqrt_eq_rpow]
    have hlog_le : Real.log (Real.exp 1 * (N_A : ℝ) / (1 / 4)) ≤ Real.log (8 * Real.exp 1) :=
      Real.log_le_log (by positivity) (by nlinarith [Real.exp_pos 1, hNA2])
    calc c * 2 * 2 * M⁻¹ * Real.sqrt (4 * (81 * M) ^ 2 *
          Real.log (Real.exp 1 * (N_A : ℝ) / (1 / 4)))
        ≤ c * 2 * 2 * M⁻¹ * Real.sqrt ((2 * (81 * M)) ^ 2 * Real.log (8 * Real.exp 1)) := by
          rw [show 4 * (81 * M) ^ 2 = (2 * (81 * M)) ^ 2 by ring]; gcongr
      _ = 648 * c * Real.sqrt (Real.log (8 * Real.exp 1)) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
          field_simp [hM.ne']; ring
  linarith

/-- **Case 1 disproof of `(2 / β) ^ ((β - 2) / (β + 2))` collapse in literal `thm:action`**
(`action.tex:115`, `proof_action.tex:56`): even on a fixed unit-scale `H = 1, N = 1, δ = 1/4`
instance with `rMax = bMax = α₀ = C_act = 1` and `Φ = Real.sigmoid`, `HasHardMargin` gives
`HasSoftMargin` for every `β > 0`, so sending `β → ∞` forces the literal
`(2 / β) ^ ((β - 2) / (β + 2))` prefactor to `0` while suboptimality stays `1`. -/
theorem thm_action_literal_beta_collapse_false :
    ∀ c : ℝ, 0 < c →
    ∃ (μ : Fin 1 → PMF Bool) (μ₀ μ₁ : Fin 1 → Bool → PMF Bool)
      (PStar : FhTransition Bool Bool) (rStep : ℕ → Bool → Bool → ℝ)
      (Φ : ℝ → ℝ) (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1)
      (𝒢Ah : Fin 1 → Set (Bool → Bool → ℝ)) (rMax bMax cMin α₀ β δ : ℝ),
      0 < rMax ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 < α₀ ∧ 0 < β ∧ 0 < cMin ∧
      (∀ τ : Fin 1 → Bool × Bool,
        0 ≤ fhAdditiveReward 1 rStep τ ∧ fhAdditiveReward 1 rStep τ ≤ rMax) ∧
      (∀ h : Fin 1, ∀ s : Bool, 0 < (fhStateVisitationPMF 1 PStar
          (fhOptPolicy 1 PStar rStep).toHistoryPolicy h s).toReal →
        ∀ a ≠ fhOptPolicy 1 PStar rStep h.1 s,
          fhOptQ 1 PStar rStep h.1 s a < fhOptV 1 PStar rStep h.1 s) ∧
      HasSoftMargin 1 PStar (fhOptPolicy 1 PStar rStep) (fhOptQ 1 PStar rStep) α₀ β ∧
      (∀ h : Fin 1, fhOptAdv 1 PStar rStep h.1 ∈ 𝒢Ah h) ∧
      (∀ h : Fin 1, ∀ Ah ∈ 𝒢Ah h, ∀ s a, |Ah s a| ≤ bMax) ∧
      Differentiable ℝ Φ ∧
      (∀ x ∈ Set.Icc (-(2 * bMax)) (2 * bMax), cMin ≤ deriv Φ x) ∧
      actionConc 1 PStar (fhOptPolicy 1 PStar rStep)
        (fhOptAdv 1 PStar rStep) 𝒢Ah μ μ₀ μ₁ ≠ ⊤ ∧
      (∀ h : Fin 1, condBracketingNumber (advPrefClass Φ hΦ (𝒢Ah h)) (1 / (1 : ℝ)) ≠ ⊤) ∧
      let N_A := Finset.univ.sup fun h : Fin 1 ↦
        (condBracketingNumber (advPrefClass Φ hΦ (𝒢Ah h)) (1 / (1 : ℝ))).toNat
      let C_act := (actionConc 1 PStar (fhOptPolicy 1 PStar rStep)
        (fhOptAdv 1 PStar rStep) 𝒢Ah μ μ₀ μ₁).toReal
      let rhsLit := c * rMax * (1 : ℝ) * (Fintype.card Bool : ℝ) *
        (2 / β) ^ ((β - 2) / (β + 2)) * (1 / α₀) ^ (2 * β / (β + 2)) *
        (4 * (1 / cMin) ^ 2 * C_act *
          Real.log (Real.exp 1 * (1 : ℝ) * (N_A : ℝ) / δ) / (1 : ℝ)) ^ (β / (β + 2))
      ¬ ∃ E : Set (ActionDataset Bool Bool 1 1), MeasurableSet E ∧
        1 - δ ≤ (actionDatasetMeasure 1 1 μ μ₀ μ₁ Φ hΦ (fhOptQ 1 PStar rStep)).real E ∧
        ∀ D ∈ E, ∀ (AhHat : Fin 1 → Bool → Bool → ℝ) (hpi : FhDetMarkovPolicy Bool Bool),
          (∀ h : Fin 1, IsAdvMLE Φ hΦ (𝒢Ah h) (D h) (AhHat h)) →
          IsGreedyAdvPolicy AhHat hpi →
          fhTrajValue 1 (fhAdditiveReward 1 rStep) PStar
              (fhOptPolicy 1 PStar rStep).toHistoryPolicy -
            fhTrajValue 1 (fhAdditiveReward 1 rStep) PStar hpi.toHistoryPolicy ≤ rhsLit := by
  intro c hc
  let K₀ : ℝ := 4 * (81 : ℝ) ^ 2 * Real.log (8 * Real.exp 1)
  have hlog1 : 1 ≤ Real.log (8 * Real.exp 1) := (Real.log_exp 1).symm.trans_le
    (Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_pos 1]))
  have hK₀ : 1 ≤ K₀ := by dsimp [K₀]; nlinarith
  let β : ℝ := max 6 (2 * (2 * c * K₀ + 1) ^ 2 + 1)
  have hβ6 : 6 ≤ β := le_max_left _ _; have hβ_pos : 0 < β := by linarith
  obtain ⟨hr, hu, hh, hb, hd, hdv⟩ := ceScale_props one_pos
  obtain ⟨hfin, hNA_pos, hNA_le⟩ := ceScale_bracketing 1
  have hc1 := ceScale_conc one_pos
  refine ⟨ceScaleMu, ceScaleMu0, ceScaleMu1, ceScalePStar, ceScaleR 1, ceScalePhi 1,
    ceScalePhi_mem 1, fun _ ↦ ceScaleClass 1, 1, 1, 1 / 81, 1, β, 1 / 4,
    one_pos, by norm_num, by norm_num, one_pos, hβ_pos, by norm_num, hr, hu,
    hasSoftMargin_of_hasHardMargin 1 _ _ _ one_pos hβ_pos hh,
    fun h ↦ by rw [Fin.eq_zero h, Fin.val_zero]; exact Or.inl rfl, hb, hd,
    fun x hx ↦ (by norm_num : (1 / 81 : ℝ) = 1 / (81 * 1)).trans_le (hdv x (by simpa using hx)),
    by rw [hc1]; simp, hfin, fun ⟨E, _, hE, hbd⟩ ↦ ?_⟩
  let N_A := Finset.univ.sup fun h : Fin 1 ↦
    (condBracketingNumber (advPrefClass (ceScalePhi 1) (ceScalePhi_mem 1)
      (ceScaleClass 1)) (1 / (1 : ℝ))).toNat
  let C_act := (actionConc 1 ceScalePStar (fhOptPolicy 1 ceScalePStar (ceScaleR 1))
    (fhOptAdv 1 ceScalePStar (ceScaleR 1)) (fun _ ↦ ceScaleClass 1)
    ceScaleMu ceScaleMu0 ceScaleMu1).toReal
  let rhsLit := c * 1 * (1 : ℝ) * (Fintype.card Bool : ℝ) *
    (2 / β) ^ ((β - 2) / (β + 2)) * (1 / (1 : ℝ)) ^ (2 * β / (β + 2)) *
    (4 * (1 / (1 / 81 : ℝ)) ^ 2 * C_act *
      Real.log (Real.exp 1 * (1 : ℝ) * (N_A : ℝ) / (1 / 4)) / (1 : ℝ)) ^ (β / (β + 2))
  obtain ⟨D, hDE, AhHat, hpi, hmle, hgreedy, hsub⟩ := ceScale_bad_subopt one_pos hE
  have hle : 1 ≤ rhsLit := hsub.symm.trans_le (hbd D hDE AhHat hpi hmle hgreedy)
  have hCA : C_act = 1 := by dsimp [C_act]; rw [hc1]; simp
  have hNA1 : (1 : ℝ) ≤ N_A := Nat.one_le_cast.mpr hNA_pos; have hNA2 : (N_A : ℝ) ≤ 2 := hNA_le
  have hrpow1 : (2 / β) ^ ((β - 2) / (β + 2)) ≤ Real.sqrt (2 / β) := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_ge (by positivity)
      ((div_le_one hβ_pos).mpr (by linarith)) (by rw [le_div_iff₀ (by linarith)]; linarith)
  have hlog_nn : 0 ≤ 4 * (81 : ℝ) ^ 2 * Real.log (Real.exp 1 * 1 * (N_A : ℝ) / (1 / 4)) :=
    mul_nonneg (by positivity) (Real.log_nonneg (by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1 / 4)]
      nlinarith [Real.exp_pos 1, Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]))
  have hrpow2 : (4 * (81 : ℝ) ^ 2 * Real.log (Real.exp 1 * 1 * (N_A : ℝ) / (1 / 4))) ^
      (β / (β + 2)) ≤ K₀ := (Real.rpow_le_rpow hlog_nn (mul_le_mul_of_nonneg_left
        (Real.log_le_log (by positivity) (by nlinarith [Real.exp_pos 1, hNA2])) (by positivity))
        (by positivity)).trans ((Real.rpow_le_rpow_of_exponent_le hK₀
          ((div_le_one (by linarith)).mpr (by linarith))).trans_eq (Real.rpow_one K₀))
  have hsqrt_lt : Real.sqrt (2 / β) < 1 / (2 * c * K₀) := by
    rw [Real.sqrt_lt' (by positivity), div_pow, one_pow, div_lt_div_iff₀ hβ_pos (by positivity)]
    have hβ_gt := lt_of_lt_of_le (lt_add_one _) (le_max_right 6 (2 * (2 * c * K₀ + 1) ^ 2 + 1))
    nlinarith [mul_pos hc (by linarith : 0 < K₀)]
  have hr_eq : rhsLit = 2 * c * (2 / β) ^ ((β - 2) / (β + 2)) *
      (4 * (81 : ℝ) ^ 2 * Real.log (Real.exp 1 * 1 * (N_A : ℝ) / (1 / 4))) ^ (β / (β + 2)) := by
    dsimp [rhsLit]; rw [hCA]; simp only [mul_one, div_one, Real.one_rpow, one_div, inv_inv]; ring
  have hrhs_lt : rhsLit < 1 := by
    rw [hr_eq]; calc _ ≤ 2 * c * Real.sqrt (2 / β) * K₀ := by gcongr
      _ < 2 * c * (1 / (2 * c * K₀)) * K₀ := by gcongr
      _ = 1 := by field_simp [hc.ne', (by linarith : K₀ ≠ 0)]
  linarith

end ScaleAndBetaDisproofs

/-! ### 3. Tie-Breaking and Half-Interval Counterexamples -/

section TieAndIntervalDisproofs

private def ceTiePStar : FhTransition (Fin 2) (Fin 2) := ⟨PMF.pure 0, fun _ _ a ↦ PMF.pure a⟩
private def ceTieR : ℕ → Fin 2 → Fin 2 → ℝ := fun t _ a ↦ if t = 1 ∧ a = 0 then 1 else 0

private lemma ceTie_opt (s a : Fin 2) :
    (fhOptQ 2 ceTiePStar ceTieR 1 s a = if a = 0 then 1 else 0) ∧
    fhOptV 2 ceTiePStar ceTieR 1 s = 1 ∧ fhOptPolicy 2 ceTiePStar ceTieR 1 s = 0 ∧
    fhOptQ 2 ceTiePStar ceTieR 0 s a = 1 ∧ fhOptV 2 ceTiePStar ceTieR 0 s = 1 := by
  have hQ1 (s' b : Fin 2) : fhOptQ 2 ceTiePStar ceTieR 1 s' b = if b = 0 then 1 else 0 := by
    rw [fhOptQ_eq]; simp [ceTieR]
  have hV1 (s' : Fin 2) : fhOptV 2 ceTiePStar ceTieR 1 s' = 1 := by
    rw [fhOptV_step 2 _ _ (by decide)]
    exact le_antisymm (Finset.sup'_le _ _ fun b _ ↦ by rw [hQ1]; split_ifs <;> norm_num)
      ((hQ1 s' 0).symm.trans_le (Finset.le_sup' (fun b : Fin 2 ↦ fhOptQ 2 ceTiePStar ceTieR 1 s' b)
        (Finset.mem_univ 0)))
  have hP1 : fhOptPolicy 2 ceTiePStar ceTieR 1 s = 0 := by
    have h := fhOptQ_fhOptPolicy_eq_fhOptV 2 ceTiePStar ceTieR (by decide : 1 < 2) s
    rw [hQ1, hV1] at h; split_ifs at h with h0 <;> [exact h0; norm_num at h]
  have hQ0 (b : Fin 2) : fhOptQ 2 ceTiePStar ceTieR 0 s b = 1 := by
    have hst : ceTiePStar.step 0 s b = PMF.pure b := rfl
    rw [fhOptQ_eq, Finset.sum_eq_single b (fun _ _ hs' ↦ by simp [hst, hs']) (by simp)]
    simp [hst, ceTieR, hV1 b]
  have hV0 : fhOptV 2 ceTiePStar ceTieR 0 s = 1 := by
    rw [fhOptV_step 2 _ _ (by decide)]
    exact le_antisymm (Finset.sup'_le _ _ fun b _ ↦ by rw [hQ0])
      ((hQ0 0).symm.trans_le (Finset.le_sup' (fun b : Fin 2 ↦ fhOptQ 2 ceTiePStar ceTieR 0 s b)
        (Finset.mem_univ 0)))
  exact ⟨hQ1 s a, hV1 s, hP1, hQ0 a, hV0⟩

/-- **Case 1 disproof of omitted unique-optimal hypothesis `hUniq` in literal `thm:action`**
(`proof_action.tex:30`): at `H = 2, S = Fin 2, A = Fin 2`, without `hUniq`, an `h = 0` tie
between two actions causes a greedy policy for an empirical MLE to incur suboptimality `1` with
probability `1` for every `N ≥ 1` and `δ ∈ (0, 1)`, even when `C_act = 0`. -/
theorem thm_action_literal_tie_false :
    ∀ (N : ℕ), 0 < N → ∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ (c β : ℝ), 0 < c → 0 < β →
    ∃ (μ : Fin 2 → PMF (Fin 2)) (μ₀ μ₁ : Fin 2 → Fin 2 → PMF (Fin 2))
      (PStar : FhTransition (Fin 2) (Fin 2)) (rStep : ℕ → Fin 2 → Fin 2 → ℝ)
      (𝒢Ah : Fin 2 → Set (Fin 2 → Fin 2 → ℝ)) (rMax bMax cMin α₀ : ℝ),
      let hΦ : ∀ x : ℝ, Real.sigmoid x ∈ Set.Icc (0 : ℝ) 1 :=
        fun x ↦ Set.mem_Icc.mpr ⟨Real.sigmoid_nonneg x, Real.sigmoid_le_one x⟩
      0 < rMax ∧ 0 < cMin ∧ 0 < α₀ ∧
      (∀ τ : Fin 2 → Fin 2 × Fin 2,
        0 ≤ fhAdditiveReward 2 rStep τ ∧ fhAdditiveReward 2 rStep τ ≤ rMax) ∧
      HasSoftMargin 2 PStar (fhOptPolicy 2 PStar rStep) (fhOptQ 2 PStar rStep) α₀ β ∧
      (∀ h : Fin 2, fhOptAdv 2 PStar rStep h.1 ∈ 𝒢Ah h) ∧
      (∀ h : Fin 2, ∀ Ah ∈ 𝒢Ah h, ∀ s a, |Ah s a| ≤ bMax) ∧
      Differentiable ℝ Real.sigmoid ∧
      (∀ x ∈ Set.Icc (-(2 * bMax)) (2 * bMax), cMin ≤ deriv Real.sigmoid x) ∧
      actionConc 2 PStar (fhOptPolicy 2 PStar rStep) (fhOptAdv 2 PStar rStep) 𝒢Ah μ μ₀ μ₁ ≠ ⊤ ∧
      (∀ h : Fin 2,
        condBracketingNumber (advPrefClass Real.sigmoid hΦ (𝒢Ah h)) (1 / (N : ℝ)) ≠ ⊤) ∧
      let N_A := Finset.univ.sup fun h : Fin 2 ↦
        (condBracketingNumber (advPrefClass Real.sigmoid hΦ (𝒢Ah h)) (1 / (N : ℝ))).toNat
      let C_act := (actionConc 2 PStar (fhOptPolicy 2 PStar rStep)
        (fhOptAdv 2 PStar rStep) 𝒢Ah μ μ₀ μ₁).toReal
      let rhs := c * rMax * (2 : ℝ) * (Fintype.card (Fin 2) : ℝ) *
        ((2 / β) ^ (β / (β + 2)) * (1 + β / 2)) * (1 / α₀) ^ (2 * β / (β + 2)) *
        (4 * (1 / cMin) ^ 2 * C_act *
          Real.log (Real.exp 1 * (2 : ℝ) * (N_A : ℝ) / δ) / (N : ℝ)) ^ (β / (β + 2))
      ¬ ∃ E : Set (ActionDataset (Fin 2) (Fin 2) 2 N), MeasurableSet E ∧
        1 - δ ≤ (actionDatasetMeasure 2 N μ μ₀ μ₁ Real.sigmoid hΦ
          (fhOptQ 2 PStar rStep)).real E ∧
        ∀ D ∈ E, ∀ (AhHat : Fin 2 → Fin 2 → Fin 2 → ℝ)
          (hpi : FhDetMarkovPolicy (Fin 2) (Fin 2)),
          (∀ h : Fin 2, IsAdvMLE Real.sigmoid hΦ (𝒢Ah h) (D h) (AhHat h)) →
          IsGreedyAdvPolicy AhHat hpi →
          fhTrajValue 2 (fhAdditiveReward 2 rStep) PStar
              (fhOptPolicy 2 PStar rStep).toHistoryPolicy -
            fhTrajValue 2 (fhAdditiveReward 2 rStep) PStar hpi.toHistoryPolicy ≤ rhs := by
  intro N _ δ hδ c β _ hβ
  let πStar := fhOptPolicy 2 ceTiePStar ceTieR
  let c₀ : Fin 2 := πStar 0 0; let sOther : Fin 2 := if c₀ = 0 then 1 else 0
  have hsOther_ne : sOther ≠ c₀ := by
    dsimp [sOther]; split_ifs with h <;> [rw [h]; exact Ne.symm h]; decide
  let μ : Fin 2 → PMF (Fin 2) := fun h ↦ if h = 0 then PMF.pure 0 else PMF.pure c₀
  let μ₀ : Fin 2 → Fin 2 → PMF (Fin 2) := fun h s ↦ PMF.pure (πStar h.1 s)
  let μ₁ : Fin 2 → Fin 2 → PMF (Fin 2) := fun _ _ ↦ unifFin2
  let ABad : Fin 2 → Fin 2 → ℝ :=
    fun s a ↦ if s = c₀ then fhOptAdv 2 ceTiePStar ceTieR 1 c₀ a else 0
  let 𝒢Ah : Fin 2 → Set (Fin 2 → Fin 2 → ℝ) := fun h ↦
    if h = 0 then {fhOptAdv 2 ceTiePStar ceTieR 0} else {fhOptAdv 2 ceTiePStar ceTieR 1, ABad}
  have hrb : ∀ τ : Fin 2 → Fin 2 × Fin 2,
      0 ≤ fhAdditiveReward 2 ceTieR τ ∧ fhAdditiveReward 2 ceTieR τ ≤ 1 := fun τ ↦ by
    simp only [fhAdditiveReward_apply, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, ceTieR,
      zero_ne_one, false_and, ↓reduceIte, zero_add]; split_ifs <;> norm_num
  have hhard : HasHardMargin 2 ceTiePStar πStar (fhOptQ 2 ceTiePStar ceTieR) 1 := by
    rw [hasHardMargin_iff]; intro h s a _ hpos; rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · simp [(ceTie_opt s _).2.2.2.1] at hpos
    · rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;>
        simp [πStar, (ceTie_opt s 0).2.2.1, (ceTie_opt s _).1] at hpos ⊢
  have hvis1 : fhStateVisitationPMF 2 ceTiePStar πStar.toHistoryPolicy 1 = PMF.pure c₀ := by
    have hv0 : fhVisitationPMF 2 ceTiePStar πStar.toHistoryPolicy ⟨0, by decide⟩ =
        PMF.pure (0, c₀) := by
      rw [FhDetMarkovPolicy.toHistoryPolicy_def, fhVisitationPMF_markov,
        fhStateVisitationPMF_zero (H := 2) ceTiePStar _ (by decide)]
      simp [ceTiePStar, c₀, PMF.pure_map]
    change fhStateVisitationPMF 2 ceTiePStar πStar.toHistoryPolicy ⟨1, by decide⟩ = PMF.pure c₀
    rw [fhStateVisitationPMF_succ ceTiePStar πStar.toHistoryPolicy (by decide), hv0, PMF.pure_bind]
    rfl
  have hC0 : actionConc 2 ceTiePStar πStar (fhOptAdv 2 ceTiePStar ceTieR) 𝒢Ah μ μ₀ μ₁ = 0 := by
    rw [actionConc_def]; refine le_antisymm (iSup₂_le fun h Ah ↦ ?_) bot_le
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · have hp := Ah.2; simp only [𝒢Ah, ↓reduceIte, Set.mem_singleton_iff] at hp; simp [hp]
    · have hcol : ∀ a : Fin 2, Ah.1 c₀ a = fhOptAdv 2 ceTiePStar ceTieR 1 c₀ a := fun a ↦ by
        have hp := Ah.2
        simp only [𝒢Ah, Fin.reduceEq, ↓reduceIte, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
        rcases hp with h1 | h2 <;> [rw [h1]; (rw [h2]; simp [ABad])]
      have hnum0 : ∑ s : Fin 2,
          (fhStateVisitationPMF 2 ceTiePStar πStar.toHistoryPolicy 1 s).toReal *
            ((1 / (Fintype.card (Fin 2) : ℝ)) * ∑ a₁ : Fin 2,
              actionAdvLoss (fhOptAdv 2 ceTiePStar ceTieR 1) Ah.1 s (πStar 1 s) a₁) = 0 := by
        rw [hvis1, Finset.sum_eq_single c₀ (fun _ _ hs ↦ by simp [hs]) (by simp)]
        simp [actionAdvLoss_apply, hcol]
      rw [Fin.val_one, hnum0]; simp
  have hfin : ∀ h : Fin 2, condBracketingNumber
      (advPrefClass Real.sigmoid ceDisproof_sigmoid_mem (𝒢Ah h)) (1 / (N : ℝ)) ≠ ⊤ := fun h ↦ by
    refine ne_top_of_le_ne_top (by decide : (2 : ℕ∞) ≠ ⊤) ?_
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · refine (condBracketingNumber_mono ?_).trans
        (action_bracketing_pair_le_two Real.sigmoid ceDisproof_sigmoid_mem
          (fhOptAdv 2 ceTiePStar ceTieR 0) (fhOptAdv 2 ceTiePStar ceTieR 0) (by positivity))
      rw [advPrefClass_def, advPrefClass_def]; rintro _ ⟨x, hx, rfl⟩
      simp only [𝒢Ah, ↓reduceIte, Set.mem_singleton_iff] at hx; rw [hx]; exact ⟨_, Or.inl rfl, rfl⟩
    · simpa [𝒢Ah] using action_bracketing_pair_le_two Real.sigmoid ceDisproof_sigmoid_mem
        (fhOptAdv 2 ceTiePStar ceTieR 1) ABad (by positivity)
  have hbd_a : ∀ h : Fin 2, ∀ Ah ∈ 𝒢Ah h, ∀ s a, |Ah s a| ≤ 1 := fun h Ah hAh s a ↦ by
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · simp only [𝒢Ah, ↓reduceIte, Set.mem_singleton_iff] at hAh
      subst hAh; simp [fhOptAdv_apply, (ceTie_opt s _).2.2.2.1, (ceTie_opt s 0).2.2.2.2]
    · simp only [𝒢Ah, Fin.reduceEq, ↓reduceIte, Set.mem_insert_iff, Set.mem_singleton_iff] at hAh
      rcases hAh with rfl | rfl <;> [skip; dsimp [ABad]] <;>
        rw [fhOptAdv_apply, (ceTie_opt _ _).1, (ceTie_opt _ 0).2.1] <;> split_ifs <;> norm_num
  refine ⟨μ, μ₀, μ₁, ceTiePStar, ceTieR, 𝒢Ah, 1, 1, 1 / 81, 1, one_pos, by norm_num, one_pos, hrb,
    hasSoftMargin_of_hasHardMargin 2 _ _ _ one_pos hβ hhard,
    fun h ↦ by rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl <;> simp [𝒢Ah], hbd_a,
    fun x ↦ (Real.hasDerivAt_sigmoid x).differentiableAt,
    fun x hx ↦ deriv_sigmoid_ge_on_two (by simpa using hx), by rw [hC0]; simp, hfin,
    fun ⟨E, _, hE, hbd⟩ ↦ ?_⟩
  let N_A := Finset.univ.sup fun h : Fin 2 ↦
    (condBracketingNumber (advPrefClass Real.sigmoid ceDisproof_sigmoid_mem (𝒢Ah h))
      (1 / (N : ℝ))).toNat
  let C_act := (actionConc 2 ceTiePStar (fhOptPolicy 2 ceTiePStar ceTieR)
    (fhOptAdv 2 ceTiePStar ceTieR) 𝒢Ah μ μ₀ μ₁).toReal
  let rhs := c * 1 * (2 : ℝ) * (Fintype.card (Fin 2) : ℝ) *
    ((2 / β) ^ (β / (β + 2)) * (1 + β / 2)) * (1 / (1 : ℝ)) ^ (2 * β / (β + 2)) *
    (4 * (1 / (1 / 81 : ℝ)) ^ 2 * C_act *
      Real.log (Real.exp 1 * (2 : ℝ) * (N_A : ℝ) / δ) / (N : ℝ)) ^ (β / (β + 2))
  let P := actionDatasetMeasure 2 N μ μ₀ μ₁ Real.sigmoid ceDisproof_sigmoid_mem
    (fhOptQ 2 ceTiePStar ceTieR)
  let G : Set (ActionDataset (Fin 2) (Fin 2) 2 N) := {D | ∀ n : Fin N, (D 1 n).1.1 = c₀}
  have hGc : P Gᶜ = 0 := by
    rw [show Gᶜ = ⋃ n : Fin N, {D | (D 1 n).1.1 ≠ c₀} by ext D; simp [G]]
    exact le_antisymm ((measure_iUnion_le _).trans (le_of_eq (tsum_eq_zero_iff.mpr fun n ↦
      actionDatasetMeasure_pure_state_null μ μ₀ μ₁ Real.sigmoid ceDisproof_sigmoid_mem
        (fhOptQ 2 ceTiePStar ceTieR) 1 n (by simp [μ])))) bot_le
  obtain ⟨D, hDE, hDG⟩ : ∃ D ∈ E, D ∈ G := by
    by_contra hall; push Not at hall
    have h0 : P.real Gᶜ = 0 := by simp [Measure.real, hGc]
    linarith [(measureReal_mono (show E ⊆ Gᶜ from hall) (measure_ne_top P Gᶜ)).trans_eq h0, hδ.2]
  let AhHat : Fin 2 → Fin 2 → Fin 2 → ℝ := fun h ↦
    if h = 0 then fhOptAdv 2 ceTiePStar ceTieR 0 else ABad
  let hpi : FhDetMarkovPolicy (Fin 2) (Fin 2) := fun h s ↦
    if h = 0 then sOther else if s = sOther then 1 else 0
  have hmle : ∀ h : Fin 2, IsAdvMLE Real.sigmoid ceDisproof_sigmoid_mem (𝒢Ah h) (D h) (AhHat h) :=
    fun h ↦ by
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · rw [isAdvMLE_iff]; refine ⟨by simp [AhHat, 𝒢Ah], fun Ah hAh ↦ ?_⟩
      simp only [𝒢Ah, ↓reduceIte, Set.mem_singleton_iff] at hAh; simp [AhHat, hAh]
    · rw [isAdvMLE_iff]; refine ⟨by simp [AhHat, 𝒢Ah], fun Ah hAh ↦ ?_⟩
      have hpos : ∀ (A₀ : Fin 2 → Fin 2 → ℝ) (n : Fin N), 0 < (actionPrefPMF Real.sigmoid
          ceDisproof_sigmoid_mem A₀ (D 1 n).1.1 (D 1 n).1.2.1 (D 1 n).1.2.2 (D 1 n).2).toReal :=
        fun A₀ n ↦ by cases (D 1 n).2 <;> simp [Real.sigmoid_pos, Real.sigmoid_lt_one]
      have hlik_eq : advLogLik Real.sigmoid ceDisproof_sigmoid_mem ABad (D 1) =
          advLogLik Real.sigmoid ceDisproof_sigmoid_mem (fhOptAdv 2 ceTiePStar ceTieR 1) (D 1) := by
        rw [advLogLik_eq_coe (hpos ABad), advLogLik_eq_coe (hpos _)]
        congr 1; exact Finset.sum_congr rfl fun n _ ↦ by simp [actionPrefPMF_def, hDG n, ABad]
      simp only [𝒢Ah, Fin.reduceEq, ↓reduceIte, Set.mem_insert_iff, Set.mem_singleton_iff] at hAh
      rcases hAh with rfl | rfl <;> [simp [AhHat, hlik_eq]; simp [AhHat]]
  have hgreedy : IsGreedyAdvPolicy AhHat hpi := by
    rw [isGreedyAdvPolicy_iff]; intro h s a; rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · simp [AhHat, fhOptAdv_apply, (ceTie_opt s _).2.2.2.1, (ceTie_opt s 0).2.2.2.2]
    · simp only [Fin.reduceEq, ↓reduceIte, AhHat, hpi, ABad]; by_cases hs : s = c₀
      · subst hs; simp [hsOther_ne.symm, fhOptAdv_apply, (ceTie_opt _ _).1, (ceTie_opt _ 0).2.1]
        split_ifs <;> norm_num
      · simp [hs]
  have hval_star :
      fhTrajValue 2 (fhAdditiveReward 2 ceTieR) ceTiePStar πStar.toHistoryPolicy = 1 := by
    rw [FhDetMarkovPolicy.toHistoryPolicy_def, fhTrajValue_additive_eq,
      Finset.sum_eq_single 0 (fun _ _ hs ↦ by simp [ceTiePStar, hs]) (by simp),
      show ceTiePStar.init = PMF.pure 0 from rfl, PMF.pure_apply_self, ENNReal.toReal_one,
      one_mul, fhMarkovV_fhOptPolicy_eq, (ceTie_opt 0 0).2.2.2.2]
  have hval_pi : fhTrajValue 2 (fhAdditiveReward 2 ceTieR) ceTiePStar hpi.toHistoryPolicy = 0 := by
    have hv1 : fhMarkovV 2 ceTiePStar ceTieR hpi.toMarkovPolicy 1 sOther = 0 := by
      rw [fhMarkovV_eq_sum_fhMarkovQ 2 _ _ _ (by decide),
        Finset.sum_eq_single 1 (fun _ _ ha ↦ by simp [hpi, ha]) (by simp)]
      simp [hpi, fhMarkovQ_eq, ceTieR]
    rw [FhDetMarkovPolicy.toHistoryPolicy_def, fhTrajValue_additive_eq,
      Finset.sum_eq_single 0 (fun _ _ hs ↦ by simp [ceTiePStar, hs]) (by simp),
      show ceTiePStar.init = PMF.pure 0 from rfl, PMF.pure_apply_self, ENNReal.toReal_one,
      one_mul, fhMarkovV_eq_sum_fhMarkovQ 2 _ _ _ (by decide),
      Finset.sum_eq_single sOther (fun _ _ ha ↦ by simp [hpi, ha]) (by simp),
      FhDetMarkovPolicy.toMarkovPolicy_apply, show hpi 0 0 = sOther from rfl, PMF.pure_apply_self,
      ENNReal.toReal_one, one_mul, fhMarkovQ_eq, show ceTiePStar.step 0 0 sOther =
        PMF.pure sOther from rfl, Finset.sum_eq_single sOther (fun _ _ hs ↦ by simp [hs]) (by simp)]
    simp [ceTieR, hv1]
  have hrhs0 : rhs = 0 := by
    dsimp [rhs]; rw [show C_act = 0 by dsimp [C_act]; rw [hC0]; simp]
    rw [mul_zero, zero_mul, zero_div, Real.zero_rpow (div_pos hβ (by linarith)).ne', mul_zero]
  have hbd' := hbd D hDE AhHat hpi hmle hgreedy
  change _ ≤ rhs at hbd'
  linarith

private lemma hasDerivAt_if_le {f₁ f₂ d₁ d₂ : ℝ → ℝ} {a : ℝ}
    (hf₁ : ∀ x, HasDerivAt f₁ (d₁ x) x) (hf₂ : ∀ x, HasDerivAt f₂ (d₂ x) x)
    (hval : f₁ a = f₂ a) (hd : d₁ a = d₂ a) (x : ℝ) :
    HasDerivAt (fun t ↦ if t ≤ a then f₁ t else f₂ t) (if x ≤ a then d₁ x else d₂ x) x := by
  rcases lt_trichotomy x a with hx | rfl | hx
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx.le h]
    exact (hf₁ x).congr_of_eventuallyEq (by
      filter_upwards [Iio_mem_nhds hx] with y hy; exact ite_eq_left_iff.mpr fun h ↦ absurd hy.le h)
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
    have hL : HasDerivWithinAt (fun t ↦ if t ≤ x then f₁ t else f₂ t) (d₁ x) (Set.Iic x) x :=
      (hf₁ x).hasDerivWithinAt.congr (fun y hy ↦ ite_eq_left_iff.mpr fun h ↦ absurd hy h)
        (ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h)
    have hR : HasDerivWithinAt (fun t ↦ if t ≤ x then f₁ t else f₂ t) (d₁ x) (Set.Ici x) x :=
      hasDerivWithinAt_Ioi_iff_Ici.mp (((hd ▸ hf₂ x).hasDerivWithinAt).congr
        (fun y hy ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hy))
        (by rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, hval]))
    simpa [Set.Iic_union_Ici] using hL.union hR
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx)]
    exact (hf₂ x).congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hy))

private def ceHalfMid (x : ℝ) : ℝ :=
  if x ≤ 3 / 2 then (3 / 8 : ℝ) - (3 / 10 : ℝ) * (3 / 2 - x) ^ 2 else (3 / 8 : ℝ)
private def ceHalfG (x : ℝ) : ℝ := if x ≤ 1 then (3 / 10 : ℝ) * x else ceHalfMid x
private def ceHalfPhi (x : ℝ) : ℝ := 1 / 2 + if x ≤ 0 then -ceHalfG (-x) else ceHalfG x
private def ceHalfGDeriv (x : ℝ) : ℝ :=
  if x ≤ 1 then (3 / 10 : ℝ) else if x ≤ 3 / 2 then (3 / 5 : ℝ) * (3 / 2 - x) else 0

private lemma ceHalfG_hasDerivAt (x : ℝ) : HasDerivAt ceHalfG (ceHalfGDeriv x) x := by
  have hm : ∀ t, HasDerivAt ceHalfMid
      (if t ≤ 3 / 2 then (3 / 5 : ℝ) * (3 / 2 - t) else 0) t := fun t ↦ by
    have hp : ∀ u : ℝ, HasDerivAt (fun y ↦ (3 / 8 : ℝ) - (3 / 10 : ℝ) * (3 / 2 - y) ^ 2)
        ((3 / 5 : ℝ) * (3 / 2 - u)) u := fun u ↦ by
      have h1 : HasDerivAt (fun y : ℝ ↦ (3 / 2 : ℝ) - y) (-1) u := by
        simpa using (hasDerivAt_id u).const_sub (3 / 2 : ℝ)
      exact (((h1.pow 2).const_mul (3 / 10 : ℝ)).const_sub (3 / 8 : ℝ)).congr_deriv (by ring)
    exact hasDerivAt_if_le hp (fun u ↦ hasDerivAt_const u _) (by norm_num) (by norm_num) t
  exact hasDerivAt_if_le (f₁ := fun u : ℝ ↦ (3 / 10 : ℝ) * u) (d₁ := fun _ ↦ (3 / 10 : ℝ))
    (fun u ↦ by simpa using (hasDerivAt_id u).const_mul (3 / 10 : ℝ))
    hm (by simp [ceHalfMid]; norm_num) (by norm_num) x

private lemma ceHalfPhi_mem_18 (x : ℝ) : ceHalfPhi x ∈ Set.Icc (1 / 8 : ℝ) (7 / 8) := by
  have hg : ∀ u, 0 ≤ u → ceHalfG u ∈ Set.Icc (0 : ℝ) (3 / 8) := fun u hu ↦ by
    dsimp [ceHalfG, ceHalfMid]; split_ifs with h1 h2
    · exact ⟨by linarith, by linarith⟩
    · have : (3 / 2 - u) ^ 2 ≤ 1 / 4 := by nlinarith
      exact ⟨by linarith, by linarith [sq_nonneg (3 / 2 - u)]⟩
    · exact ⟨by norm_num, by norm_num⟩
  dsimp [ceHalfPhi]; split_ifs with hx
  · obtain ⟨h1, h2⟩ := hg (-x) (by linarith); exact ⟨by linarith, by linarith⟩
  · obtain ⟨h1, h2⟩ := hg x (by linarith); exact ⟨by linarith, by linarith⟩

private lemma ceHalfPhi_props :
    (∀ x, ceHalfPhi x ∈ Set.Icc (0 : ℝ) 1) ∧ Differentiable ℝ ceHalfPhi ∧ Monotone ceHalfPhi ∧
    (∀ x ∈ Set.Icc (-1 : ℝ) 1, (3 / 10 : ℝ) ≤ deriv ceHalfPhi x) := by
  have hd : ∀ x, HasDerivAt ceHalfPhi
      (if x ≤ 0 then ceHalfGDeriv (-x) else ceHalfGDeriv x) x := fun x ↦ by
    have hneg : ∀ t, HasDerivAt (fun u ↦ -ceHalfG (-u)) (ceHalfGDeriv (-t)) t := fun t ↦
      (((ceHalfG_hasDerivAt (-t)).comp t (hasDerivAt_id t).neg).neg).congr_deriv (by ring)
    exact ((hasDerivAt_const x (1 / 2 : ℝ)).add (hasDerivAt_if_le hneg ceHalfG_hasDerivAt
      (by simp [ceHalfG]) (by simp [ceHalfGDeriv]) x)).congr_deriv (by ring)
  have hdiff : Differentiable ℝ ceHalfPhi := fun x ↦ (hd x).differentiableAt
  have hmono : Monotone ceHalfPhi := monotone_of_deriv_nonneg hdiff fun x ↦ by
    rw [(hd x).deriv]; have hg_nn : ∀ u, 0 ≤ u → 0 ≤ ceHalfGDeriv u := fun u hu ↦ by
      dsimp [ceHalfGDeriv]; split_ifs <;> linarith
    split_ifs <;> [exact hg_nn (-x) (by linarith); exact hg_nn x (by linarith)]
  refine ⟨fun x ↦ Set.mem_Icc.mpr ⟨by linarith [(ceHalfPhi_mem_18 x).1],
      by linarith [(ceHalfPhi_mem_18 x).2]⟩, hdiff, hmono, fun x hx ↦ ?_⟩
  rw [(hd x).deriv]; split_ifs
  · simp [ceHalfGDeriv, show -x ≤ 1 by linarith [hx.1]]
  · simp [ceHalfGDeriv, hx.2]

/-- **Case 1 disproof of half-interval `[-bMax, bMax]` derivative hypothesis**
(`action.tex:117`): even for a smooth `C^1` monotone link function `Φ` satisfying `deriv Φ ≥ 3/10`
on `[-bMax, bMax]` (`bMax = 1`), two advantage functions bounded by `bMax` can induce identical
preference models (`P_{A₁} = P_{A₂}`), zero TV error, and equal log-likelihood on every dataset,
while incurring positive squared advantage loss `1/4`. -/
theorem thm_action_literal_half_interval_false :
    ∃ (Φ : ℝ → ℝ) (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) (μh : PMF Bool) (μ₀h μ₁h : Bool → PMF Bool)
      (A₁ A₂ : Bool → Bool → ℝ) (𝒢Ah : Set (Bool → Bool → ℝ)) (bMax cMin : ℝ),
      0 < bMax ∧ 0 < cMin ∧ Differentiable ℝ Φ ∧ Monotone Φ ∧
      (∀ x ∈ Set.Icc (-bMax) bMax, cMin ≤ deriv Φ x) ∧
      A₁ ∈ 𝒢Ah ∧ A₂ ∈ 𝒢Ah ∧ (∀ Ah ∈ 𝒢Ah, ∀ s a, |Ah s a| ≤ bMax) ∧
      actionPrefPMF Φ hΦ A₁ = actionPrefPMF Φ hΦ A₂ ∧
      (∀ {N : ℕ} (Dh : Fin N → (Bool × Bool × Bool) × Bool), IsAdvMLE Φ hΦ 𝒢Ah Dh A₂) ∧
      (∑ s : Bool, (μh s).toReal * ∑ a₀ : Bool, (μ₀h s a₀).toReal *
        ∑ a₁ : Bool, (μ₁h s a₁).toReal *
          (∑ b : Bool, |(actionPrefPMF Φ hΦ A₂ s a₀ a₁ b).toReal -
            (actionPrefPMF Φ hΦ A₁ s a₀ a₁ b).toReal|) ^ 2 = 0) ∧
      (0 < ∑ s : Bool, (μh s).toReal * ∑ a₀ : Bool, (μ₀h s a₀).toReal *
        ∑ a₁ : Bool, (μ₁h s a₁).toReal * actionAdvLoss A₁ A₂ s a₀ a₁) ∧
      ¬ ∃ κ : ℝ, ∑ s : Bool, (μh s).toReal * ∑ a₀ : Bool, (μ₀h s a₀).toReal *
        ∑ a₁ : Bool, (μ₁h s a₁).toReal * actionAdvLoss A₁ A₂ s a₀ a₁ ≤
        (κ ^ 2 / 4) * ∑ s : Bool, (μh s).toReal * ∑ a₀ : Bool, (μ₀h s a₀).toReal *
          ∑ a₁ : Bool, (μ₁h s a₁).toReal *
            (∑ b : Bool, |(actionPrefPMF Φ hΦ A₂ s a₀ a₁ b).toReal -
              (actionPrefPMF Φ hΦ A₁ s a₀ a₁ b).toReal|) ^ 2 := by
  let A₁ : Bool → Bool → ℝ := fun _ a ↦ if a then 1 else -1
  let A₂ : Bool → Bool → ℝ := fun _ a ↦ if a then 1 else -(1 / 2 : ℝ)
  let 𝒢Ah : Set (Bool → Bool → ℝ) := {A₁, A₂}
  obtain ⟨hmem, hdiff, hmono, hderiv⟩ := ceHalfPhi_props
  have hPeq : actionPrefPMF ceHalfPhi hmem A₁ = actionPrefPMF ceHalfPhi hmem A₂ := by
    funext s a₀ a₁; rw [actionPrefPMF_def, actionPrefPMF_def]; congr 1
    cases a₀ <;> cases a₁ <;> simp [A₁, A₂, ceHalfPhi, ceHalfG, ceHalfMid] <;> norm_num
  have hmle : ∀ {N : ℕ} (Dh : Fin N → (Bool × Bool × Bool) × Bool),
      IsAdvMLE ceHalfPhi hmem 𝒢Ah Dh A₂ := fun {N} Dh ↦ by
    rw [isAdvMLE_iff]; refine ⟨Or.inr rfl, fun Ah hAh ↦ ?_⟩
    have hphi : ∀ s a₀ a₁, ceHalfPhi (A₁ s a₁ - A₁ s a₀) = ceHalfPhi (A₂ s a₁ - A₂ s a₀) :=
      fun s a₀ a₁ ↦ by simpa using congrArg (fun f ↦ (f s a₀ a₁ true).toReal) hPeq
    have hp : ∀ A₀, ∀ n : Fin N, 0 < (actionPrefPMF ceHalfPhi hmem A₀
        (Dh n).1.1 (Dh n).1.2.1 (Dh n).1.2.2 (Dh n).2).toReal := fun A₀ n ↦ by
      have hm := ceHalfPhi_mem_18 (A₀ (Dh n).1.1 (Dh n).1.2.2 - A₀ (Dh n).1.1 (Dh n).1.2.1)
      cases (Dh n).2 <;> simp only [actionPrefPMF_false_toReal, actionPrefPMF_true_toReal] <;>
        linarith [hm.1, hm.2]
    have hlog_eq : advLogLik ceHalfPhi hmem A₁ Dh = advLogLik ceHalfPhi hmem A₂ Dh := by
      rw [advLogLik_eq_coe (hp A₁), advLogLik_eq_coe (hp A₂)]
      congr 1; exact Finset.sum_congr rfl fun n _ ↦ by cases (Dh n).2 <;> simp [hphi]
    rcases hAh with rfl | rfl <;> [exact le_of_eq hlog_eq; exact le_rfl]
  refine ⟨ceHalfPhi, hmem, PMF.pure false, fun _ ↦ PMF.pure false, fun _ ↦ PMF.pure true,
    A₁, A₂, 𝒢Ah, 1, 3 / 10, one_pos, by norm_num, hdiff, hmono, hderiv, Or.inl rfl, Or.inr rfl,
    fun Ah hAh s a ↦ ?_, hPeq, fun {N} Dh ↦ hmle Dh, ?_, ?_, ?_⟩
  · rcases hAh with rfl | rfl <;> [dsimp [A₁]; dsimp [A₂]] <;> cases a <;> norm_num
  · simp [hPeq]
  · simp [A₁, A₂, actionAdvLoss_apply]; norm_num
  · rintro ⟨κ, hκ⟩; simp [hPeq, A₁, A₂, actionAdvLoss_apply] at hκ; norm_num at hκ

end TieAndIntervalDisproofs

end Papers.arxiv_2305_14816

end
end
