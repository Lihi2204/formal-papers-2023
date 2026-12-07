module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gen Li, Yuling Yan, Yuxin Chen, Jianqing
   Fan, "Minimax-Optimal Reward-Agnostic Exploration in Reinforcement Learning",
   arXiv:2304.07278v2, https://arxiv.org/abs/2304.07278v2, DOI:
   https://doi.org/10.1287/moor.2024.0538. Original paper copyright (c) 2023–2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_07278.OccupancyDecomposition

import Papers.arxiv_2304_07278.CategoricalConcentration
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Stage 1.1 High-Probability Occupancy Concentration (Lemma 4)

Formalization of Lemma 4 (`lemma:occupancy`, `eq:d-error`, `eq:e-sum-zeta`) from
`analysis.tex` under standard Lean axioms:

1. **Base-case initial-state concentration (`k = 0`)**: Bernstein concentration for
   `initEmpStateDist` and propagated error bound on `initPropErr`.
2. **Sequential prefix inductive invariant (`k ≤ H`)**: joint inductive control of visit-count
   deviations `N_j(s, a)` and post-threshold transition fluctuations `betaStepTerm`, yielding the
   uniform multiplicative-additive occupancy guarantee `eq:d-error` and total low-visit error
   sum bound `2|S||A|/K + 13|S||A|Hξ/N`.
3. **Explicit and existential Lemma 4 (`lemma_occupancy_explicit`, `lemma_occupancy`)**:
   high-probability Stage 1.1 guarantees including `2|S||A|/K + 13|S||A|Hξ/N ≤ √(|S||A|/(HK))`
   and an active `[Nontrivial]` non-vacuity witness on `Fin 2`.

## Source correspondence

- `analysis.tex`: Lemma 4, Section 6.3 (ll. 446–949).

## Formalization Notes

None (the base step retains `initPropErr` within the `(1 / 2) * d` and `ξ / (8 * N)` budget).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2304_07278

/-! ### 1. Elementary log/AM-GM inequalities and `PMF` probability helpers -/

section Helpers

private lemma sqrt_four_mul_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    √(4 * a * b) ≤ a + b := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [sq_nonneg (a - b)]

private lemma sqrt_add_le_add_sqrt_occ {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    √(a + b) ≤ √a + √b := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b, Real.sq_sqrt ha, Real.sq_sqrt hb]

private lemma log_two_lt_log_HSA_div {H SCard ACard : ℕ} {δ : ℝ}
    (hHSA : 2 ≤ H * SCard * ACard) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Real.log 2 < Real.log ((H * SCard * ACard : ℝ) / δ) := by
  have hHSA_r : (2 : ℝ) ≤ (H * SCard * ACard : ℝ) := by exact_mod_cast hHSA
  exact Real.log_lt_log zero_lt_two (by rw [lt_div_iff₀ hδ0]; nlinarith)

private lemma log_budget_bounds {H SCard ACard : ℕ} {δ : ℝ}
    (hH : 1 ≤ H) (hS : 1 ≤ SCard) (hA : 1 ≤ ACard)
    (hHSA : 2 ≤ H * SCard * ACard) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let L₀ : ℝ := Real.log ((H * SCard * ACard : ℝ) / δ)
    (0.69 : ℝ) < L₀ ∧
      0 ≤ Real.log (4 * ((H : ℝ) + 1) * SCard * ACard / δ) ∧
      Real.log (4 * ((H : ℝ) + 1) * SCard * ACard / δ) ≤ 4 * L₀ ∧
      0 ≤ Real.log (8 * ((H : ℝ) + 1) * SCard * ACard / δ) ∧
      Real.log (8 * ((H : ℝ) + 1) * SCard * ACard / δ) ≤ 5 * L₀ ∧
      0 ≤ Real.log (8 * ((H : ℝ) + 1) * H * SCard * ACard *
        ((ACard : ℝ) ^ (H * SCard)) / δ) ∧
      Real.log (8 * ((H : ℝ) + 1) * H * SCard * ACard *
        ((ACard : ℝ) ^ (H * SCard)) / δ) ≤ 7 * (H : ℝ) * (SCard : ℝ) * L₀ := by
  intro L₀
  have hH1 : (1 : ℝ) ≤ H := Nat.one_le_cast.mpr hH
  have hS1 : (1 : ℝ) ≤ SCard := Nat.one_le_cast.mpr hS
  have hA1 : (1 : ℝ) ≤ ACard := Nat.one_le_cast.mpr hA
  have hL2_lt : Real.log 2 < L₀ := log_two_lt_log_HSA_div hHSA hδ0 hδ1
  have hL0_69 : (0.69 : ℝ) < L₀ :=
    (by linarith [Real.log_two_gt_d9] : (0.69 : ℝ) < Real.log 2).trans hL2_lt
  set M : ℝ := (H * SCard * ACard : ℝ) / δ
  have hM2 : 2 < M := by
    have hHSA_r : (2 : ℝ) ≤ (H * SCard * ACard : ℝ) := by exact_mod_cast hHSA
    dsimp only [M]; rw [lt_div_iff₀ hδ0]; nlinarith
  have hM_pos : 0 < M := by linarith
  have hM_eq : (H : ℝ) * (SCard : ℝ) * (ACard : ℝ) / δ = M := by simp [M]
  have hHp1 : (H : ℝ) + 1 ≤ 2 * (H : ℝ) := by linarith
  have ht0_le_M : 4 * ((H : ℝ) + 1) * SCard * ACard / δ ≤ 2 ^ 3 * M := by
    calc 4 * ((H : ℝ) + 1) * SCard * ACard / δ
        ≤ 4 * (2 * (H : ℝ)) * SCard * ACard / δ := by gcongr
      _ = 2 ^ 3 * M := by simp [M]; ring
  have htV_le_M : 8 * ((H : ℝ) + 1) * SCard * ACard / δ ≤ 2 ^ 4 * M := by
    calc 8 * ((H : ℝ) + 1) * SCard * ACard / δ
        ≤ 8 * (2 * (H : ℝ)) * SCard * ACard / δ := by gcongr
      _ = 2 ^ 4 * M := by simp [M]; ring
  have ht0_gt1 : 1 < 4 * ((H : ℝ) + 1) * SCard * ACard / δ := by
    have hM_lt : M < 4 * ((H : ℝ) + 1) * SCard * ACard / δ := by
      rw [← hM_eq]
      refine div_lt_div_of_pos_right ?_ hδ0
      have hH_lt : (H : ℝ) < 4 * ((H : ℝ) + 1) := by linarith
      have hSA_pos : (0 : ℝ) < (SCard : ℝ) * (ACard : ℝ) := by positivity
      calc (H : ℝ) * SCard * ACard = (H : ℝ) * (SCard * ACard) := by ring
        _ < 4 * ((H : ℝ) + 1) * (SCard * ACard) := mul_lt_mul_of_pos_right hH_lt hSA_pos
        _ = 4 * ((H : ℝ) + 1) * SCard * ACard := by ring
    linarith
  have htV_gt1 : 1 < 8 * ((H : ℝ) + 1) * SCard * ACard / δ := by
    have h48 : 4 * ((H : ℝ) + 1) * SCard * ACard / δ ≤
        8 * ((H : ℝ) + 1) * SCard * ACard / δ := by gcongr; norm_num
    linarith
  have ht0_ub : Real.log (4 * ((H : ℝ) + 1) * SCard * ACard / δ) ≤ 4 * L₀ := by
    have h1 := Real.log_le_log (by positivity) ht0_le_M
    rw [Real.log_mul (by positivity) hM_pos.ne', Real.log_pow] at h1
    change Real.log (4 * ((H : ℝ) + 1) * SCard * ACard / δ) ≤ _
    norm_num at h1; linarith
  have htV_ub : Real.log (8 * ((H : ℝ) + 1) * SCard * ACard / δ) ≤ 5 * L₀ := by
    have h1 := Real.log_le_log (by positivity) htV_le_M
    rw [Real.log_mul (by positivity) hM_pos.ne', Real.log_pow] at h1
    norm_num at h1; linarith
  have hH_le_M : (H : ℝ) ≤ M := by
    rw [← hM_eq, le_div_iff₀ hδ0]
    have hSA : 1 ≤ (SCard : ℝ) * (ACard : ℝ) := one_le_mul_of_one_le_of_one_le hS1 hA1
    nlinarith
  have hA_le_M : (ACard : ℝ) ≤ M := by
    rw [← hM_eq, le_div_iff₀ hδ0]
    have hHS : 1 ≤ (H : ℝ) * (SCard : ℝ) := one_le_mul_of_one_le_of_one_le hH1 hS1
    nlinarith
  have htB_gt1 : 1 < 8 * ((H : ℝ) + 1) * H * SCard * ACard *
      ((ACard : ℝ) ^ (H * SCard)) / δ := by
    have hpow1 : 1 ≤ (ACard : ℝ) ^ (H * SCard) := one_le_pow₀ hA1
    have hcmp : 8 * ((H : ℝ) + 1) * SCard * ACard / δ ≤
        8 * ((H : ℝ) + 1) * H * SCard * ACard * ((ACard : ℝ) ^ (H * SCard)) / δ := by
      refine div_le_div_of_nonneg_right ?_ hδ0.le
      calc 8 * ((H : ℝ) + 1) * SCard * ACard
          = 8 * ((H : ℝ) + 1) * SCard * ACard * (1 * 1) := by ring
        _ ≤ 8 * ((H : ℝ) + 1) * SCard * ACard * ((H : ℝ) * ((ACard : ℝ) ^ (H * SCard))) := by
            gcongr
        _ = 8 * ((H : ℝ) + 1) * H * SCard * ACard * ((ACard : ℝ) ^ (H * SCard)) := by ring
    linarith
  have htB_le_M : 8 * ((H : ℝ) + 1) * H * SCard * ACard * ((ACard : ℝ) ^ (H * SCard)) / δ ≤
      M ^ (7 * H * SCard) := by
    have h16 : (16 : ℝ) ≤ M ^ 4 := by
      calc (16 : ℝ) = 2 ^ 4 := by norm_num
        _ ≤ M ^ 4 := pow_le_pow_left₀ zero_le_two hM2.le 4
    have hpowA : (ACard : ℝ) ^ (H * SCard) ≤ M ^ (H * SCard) :=
      pow_le_pow_left₀ (by positivity) hA_le_M _
    have hstep1 : 8 * ((H : ℝ) + 1) * H * SCard * ACard * ((ACard : ℝ) ^ (H * SCard)) / δ ≤
        M ^ (H * SCard + 6) := by
      calc 8 * ((H : ℝ) + 1) * H * SCard * ACard * ((ACard : ℝ) ^ (H * SCard)) / δ
          ≤ 16 * (H : ℝ) * (H * SCard * ACard / δ) * ((ACard : ℝ) ^ (H * SCard)) := by
            rw [show 16 * (H : ℝ) * (H * SCard * ACard / δ) * ((ACard : ℝ) ^ (H * SCard)) =
                (8 * (2 * (H : ℝ)) * H * SCard * ACard * ((ACard : ℝ) ^ (H * SCard))) / δ by
                ring]
            gcongr
        _ ≤ M ^ 4 * M * M * M ^ (H * SCard) := by gcongr
        _ = M ^ (H * SCard + 6) := by ring
    have hexp : H * SCard + 6 ≤ 7 * H * SCard := by
      have hpos : 1 ≤ H * SCard := Nat.mul_pos hH hS
      calc H * SCard + 6 ≤ H * SCard + 6 * (H * SCard) := by omega
        _ = 7 * H * SCard := by ring
    exact hstep1.trans (pow_le_pow_right₀ (by linarith) hexp)
  have htB_ub : Real.log (8 * ((H : ℝ) + 1) * H * SCard * ACard *
      ((ACard : ℝ) ^ (H * SCard)) / δ) ≤ 7 * (H : ℝ) * (SCard : ℝ) * L₀ := by
    have h1 := Real.log_le_log (by positivity) htB_le_M
    rw [Real.log_pow] at h1
    refine h1.trans_eq ?_; push_cast; ring
  exact ⟨hL0_69, (Real.log_pos ht0_gt1).le, ht0_ub, (Real.log_pos htV_gt1).le, htV_ub,
    (Real.log_pos htB_gt1).le, htB_ub⟩

private lemma measurableSet_of_finite {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (s : Set α) : MeasurableSet s :=
  s.toFinite.measurableSet

private lemma measurable_of_finite {α β : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] (f : α → β) : Measurable f :=
  fun s _ ↦ (f ⁻¹' s).toFinite.measurableSet

private lemma pmf_map_measureReal_apply {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (p : PMF α) (f : α → β) (hf : Measurable f) {s : Set β} (hs : MeasurableSet s) :
    ((p.map f).toMeasure).real s = (p.toMeasure).real (f ⁻¹' s) := by
  rw [← PMF.toMeasure_map f p hf, measureReal_def, Measure.map_apply hf hs, measureReal_def]

private lemma pmf_bind_map_bad_le {α β γ : Type*}
    [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Finite β] [MeasurableSpace β] [MeasurableSingletonClass β]
    [Finite γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (μ : PMF α) (k : α → PMF β) (g : α → β → γ)
    {GoodA : α → Prop} {GoodC : γ → Prop} {δ₁ δ₂ : ℝ} (hδ₂ : 0 ≤ δ₂)
    (hA : (μ.toMeasure).real {a | ¬ GoodA a} ≤ δ₁)
    (hB : ∀ a, GoodA a → ((k a).toMeasure).real {b | ¬ GoodC (g a b)} ≤ δ₂) :
    ((μ.bind fun a ↦ (k a).map (g a)).toMeasure).real {c | ¬ GoodC c} ≤ δ₁ + δ₂ := by
  have hcomp : (μ.bind fun a ↦ (k a).map (g a)) =
      (μ.bind fun a ↦ (k a).map (a, ·)).map (fun ab ↦ g ab.1 ab.2) := by
    rw [PMF.map_bind]; refine congr_arg _ (funext fun a ↦ ?_)
    rw [PMF.map_comp]; rfl
  rw [hcomp, pmf_map_measureReal_apply _ _ (measurable_of_finite _) (measurableSet_of_finite _)]
  have hsub : (fun ab : α × β ↦ g ab.1 ab.2) ⁻¹' {c | ¬ GoodC c} ⊆
      {ab : α × β | ¬ (GoodA ab.1 ∧ GoodC (g ab.1 ab.2))} := by
    intro ab hab hgood
    exact hab hgood.2
  have hpair := pmf_bind_pair_bad_le μ k (GoodA := GoodA) (GoodB := fun a b ↦ GoodC (g a b))
    hδ₂ hA hB
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans hpair

private lemma pmfPi_eval_indep_and_integral {N : ℕ} {β : Type*}
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (q : Fin N → PMF β) (f : Fin N → β → ℝ) :
    let μ := (pmfPi q).toMeasure
    IsProbabilityMeasure μ ∧
      iIndepFun (fun n y ↦ f n (y n)) μ ∧
      (∀ n : Fin N, AEMeasurable (fun y ↦ f n (y n)) μ) ∧
      (∀ n : Fin N, μ[fun y ↦ f n (y n)] = ∑ b : β, (q n b).toReal * f n b) := by
  intro μ
  have hprob : IsProbabilityMeasure μ := PMF.toMeasure.isProbabilityMeasure (pmfPi q)
  have hμ_eq : μ = Measure.pi fun n ↦ (q n).toMeasure := pmfPi_toMeasure_eq q
  have hindep : iIndepFun (fun n y ↦ f n (y n)) μ := by
    rw [hμ_eq]
    exact iIndepFun_pi fun n ↦ (measurable_of_finite (f n)).aemeasurable
  have hmeas : ∀ n : Fin N, AEMeasurable (fun y ↦ f n (y n)) μ := fun n ↦
    ((measurable_of_finite (f n)).comp (measurable_pi_apply n)).aemeasurable
  have hint : ∀ n : Fin N, μ[fun y ↦ f n (y n)] = ∑ b : β, (q n b).toReal * f n b := fun n ↦ by
    have hX : Measurable (fun y : Fin N → β ↦ y n) := measurable_pi_apply n
    have hmap : μ.map (fun y : Fin N → β ↦ y n) = (q n).toMeasure := by
      rw [hμ_eq]; exact (measurePreserving_eval (fun i ↦ (q i).toMeasure) n).map_eq
    have hp : ∀ b : β, μ.real {y | y n = b} = (q n b).toReal := fun b ↦
      measureReal_eq_pmf_toReal_of_map_eq hX hmap b
    simpa [weightMean_def] using prob_weightMean_eq_integral hX hp (f n)
  exact ⟨hprob, hindep, hmeas, hint⟩

end Helpers

/-! ### 2. Base case (`k = 0`) and prefix inductive invariant -/

section PrefixInvariant

private def GoodInit {N : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (ρ : PMF S) (ξ : ℝ) (s₀ : Fin N → S) : Prop :=
  ∀ sInit : S, |initEmpStateDist s₀ sInit - (ρ sInit).toReal| ≤
    (1 / 4 : ℝ) * (ρ sInit).toReal + (1 / 32 : ℝ) * ξ / ((Fintype.card S : ℝ) * (N : ℝ))

private def GoodRound {H N : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] [Nonempty A]
    (P : Fin H → S → A → PMF S) (ρ : PMF S) (K : ℕ) (ξ : ℝ)
    (data : StageOneOneData H N S A) (j : Fin H) (hjH : j.val < H - 1) : Prop :=
  (∀ s_j : S, ∀ a_j : A,
    ((visitCount (data.2 ⟨j.val, hjH⟩).1 (data.2 ⟨j.val, hjH⟩).2.1 s_j a_j : ℝ) ≤ ξ →
      stageOneOneEmpMeanOcc K ξ data j s_j a_j ≤ (6.5 : ℝ) * ξ / (N : ℝ)) ∧
    (ξ < (visitCount (data.2 ⟨j.val, hjH⟩).1 (data.2 ⟨j.val, hjH⟩).2.1 s_j a_j : ℝ) →
      (1 / 8 : ℝ) * ((N : ℝ) * stageOneOneEmpMeanOcc K ξ data j s_j a_j + 1) ≤
        (visitCount (data.2 ⟨j.val, hjH⟩).1 (data.2 ⟨j.val, hjH⟩).2.1 s_j a_j : ℝ))) ∧
  (∀ (h : Fin H), j.val < h.val → ∀ (π : Fin H → S → A) (s : S) (a : A),
    |betaStepTerm P ξ data π j h s a| ≤
      (1 / (4 * (H : ℝ))) * detOcc P ρ π h s a + (3 / (32 * (H : ℝ))) * ξ / (N : ℝ))

private def GoodPrefix {H N : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] [Nonempty A]
    (P : Fin H → S → A → PMF S) (ρ : PMF S) (K : ℕ) (ξ : ℝ)
    (sFill : S) (aFill : A) (k : ℕ) (τ : StageOneOnePrefix N S A k) : Prop :=
  GoodInit ρ ξ τ.1 ∧
    ∀ (j : Fin H) (hjH : j.val < H - 1), j.val < k →
      GoodRound P ρ K ξ (extendPrefixData (H := H) τ sFill aFill) j hjH

private lemma abs_initPropErr_le_of_goodInit {H N : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] (P : Fin H → S → A → PMF S) (ρ : PMF S)
    {ξ : ℝ} (hξ : 0 ≤ ξ) (hS : 1 ≤ Fintype.card S) (hN : 1 ≤ N)
    {s₀ : Fin N → S} (hinit : GoodInit ρ ξ s₀)
    (π : Fin H → S → A) (h : Fin H) (s : S) (a : A) :
    |initPropErr P ρ s₀ π h s a| ≤ (1 / 4 : ℝ) * detOcc P ρ π h s a + ξ / (32 * (N : ℝ)) := by
  have hSpos : (0 : ℝ) < (Fintype.card S : ℝ) := Nat.cast_pos.mpr hS
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hβ : 0 ≤ (1 / 32 : ℝ) * ξ / ((Fintype.card S : ℝ) * (N : ℝ)) := by positivity
  have hbd := abs_initPropErr_le_of_init_bound P ρ s₀ π h s a (α := 1 / 4)
    (β := (1 / 32 : ℝ) * ξ / ((Fintype.card S : ℝ) * (N : ℝ))) hβ hinit
  refine hbd.trans_eq ?_
  field_simp [hSpos.ne', hNpos.ne']

private lemma goodPrefix_implies_dError {H K N : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] [Nonempty S] [Nonempty A]
    (hK : 1 ≤ K) (hH : 1 ≤ H) (hN : 1 ≤ N) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (P : Fin H → S → A → PMF S) (ρ : PMF S) (sFill : S) (aFill : A)
    {k : ℕ} (τ : StageOneOnePrefix N S A k)
    (hgood : GoodPrefix P ρ K ξ sFill aFill k τ) :
    let data := extendPrefixData (H := H) τ sFill aFill
    ∀ (h : Fin H), h.val ≤ k → ∀ (π : Fin H → S → A),
      (∀ (s : S) (a : A),
        (1 / 2 : ℝ) * stageOneOneEmpOcc ξ data π h s a - ξ / (4 * (N : ℝ)) ≤
          detOcc P ρ π h s a ∧
        detOcc P ρ π h s a ≤ 2 * stageOneOneEmpOcc ξ data π h s a +
          2 * stageOneOneLowVisitErr P ξ data π h s a + ξ / (4 * (N : ℝ))) ∧
      ∑ s : S, ∑ a : A, stageOneOneLowVisitErr P ξ data π h s a ≤
        2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) / (K : ℝ) +
          13 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (H : ℝ) * ξ / (N : ℝ) := by
  intro data h hh π
  have hS : 1 ≤ Fintype.card S := Fintype.card_pos
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  refine ⟨fun s a ↦ ?_, ?_⟩
  · have hinit := abs_initPropErr_le_of_goodInit P ρ hξ hS hN hgood.1 π h s a
    have hdet_nn : 0 ≤ detOcc P ρ π h s a := by rw [detOcc_def]; exact occ_nonneg P ρ _ h s a
    have hbeta : |stageOneOneBetaErr P ξ data π h s a| ≤
        (1 / 4 : ℝ) * detOcc P ρ π h s a + (3 / 32 : ℝ) * (ξ / (N : ℝ)) := by
      let flt := Finset.univ.filter (fun j : Fin H ↦ j.val < h.val)
      have hcard : (flt.card : ℝ) ≤ (H : ℝ) := by
        exact_mod_cast (Finset.card_filter_le (Finset.univ : Finset (Fin H)) _).trans_eq
          (Fintype.card_fin H)
      rw [stageOneOneBetaErr_apply]
      calc |∑ j ∈ flt, betaStepTerm P ξ data π j h s a|
          ≤ ∑ j ∈ flt, |betaStepTerm P ξ data π j h s a| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ flt, ((1 / (4 * (H : ℝ))) * detOcc P ρ π h s a +
              (3 / (32 * (H : ℝ))) * ξ / (N : ℝ)) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hjh : j.val < h.val := (Finset.mem_filter.mp hj).2
            have hjH : j.val < H - 1 := Nat.lt_of_lt_of_le hjh (Nat.le_sub_one_of_lt h.isLt)
            exact (hgood.2 j hjH (lt_of_lt_of_le hjh hh)).2 h hjh π s a
        _ = (flt.card : ℝ) * ((1 / (4 * (H : ℝ))) * detOcc P ρ π h s a +
              (3 / (32 * (H : ℝ))) * ξ / (N : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (H : ℝ) * ((1 / (4 * (H : ℝ))) * detOcc P ρ π h s a +
              (3 / (32 * (H : ℝ))) * ξ / (N : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = (1 / 4 : ℝ) * detOcc P ρ π h s a + (3 / 32 : ℝ) * (ξ / (N : ℝ)) := by
            field_simp [hHpos.ne', hNpos.ne']
    have hcomb : |initPropErr P ρ data.1 π h s a + stageOneOneBetaErr P ξ data π h s a| ≤
        (1 / 2 : ℝ) * detOcc P ρ π h s a + ξ / (8 * (N : ℝ)) := by
      have h1 : |initPropErr P ρ data.1 π h s a + stageOneOneBetaErr P ξ data π h s a| ≤
          |initPropErr P ρ data.1 π h s a| + |stageOneOneBetaErr P ξ data π h s a| :=
        abs_add_le _ _
      have heq : ξ / (32 * (N : ℝ)) + (3 / 32 : ℝ) * (ξ / (N : ℝ)) = ξ / (8 * (N : ℝ)) := by
        ring
      have hinit' : |initPropErr P ρ data.1 π h s a| ≤
          (1 / 4 : ℝ) * detOcc P ρ π h s a + ξ / (32 * (N : ℝ)) := by
        simpa [data] using hinit
      linarith
    have htele := stageOneOneEmpOcc_sub_detOcc_eq P ρ hξ data π h s a
    have he_nn := stageOneOneLowVisitErr_nonneg P ξ data π h s a
    have hdhat_nn := stageOneOneEmpOcc_nonneg ξ data π h s a
    have hξN_nn : 0 ≤ ξ / (N : ℝ) := div_nonneg hξ hNpos.le
    obtain ⟨hle1, hle2⟩ := abs_le.mp hcomb
    rw [show ξ / (8 * (N : ℝ)) = (1 / 8 : ℝ) * (ξ / (N : ℝ)) by ring] at hle1 hle2
    rw [show ξ / (4 * (N : ℝ)) = (1 / 4 : ℝ) * (ξ / (N : ℝ)) by ring]
    constructor <;> linarith
  · refine sum_stageOneOneLowVisitErr_le hK hH hN hξ P data π h fun j hjH hj s_j a_j hle ↦ ?_
    exact ((hgood.2 j hjH (lt_of_lt_of_le hj hh)).1 s_j a_j).1 hle

private lemma base_goodInit_prob_le {H N : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (P : Fin H → S → A → PMF S) (ρ : PMF S) {ξ δ c_xi : ℝ}
    (hc_xi : 200000 ≤ c_xi) (hH : 1 ≤ H) (hN : 1 ≤ N)
    (hHSA : 2 ≤ H * Fintype.card S * Fintype.card A) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hξ : ξ = c_xi * (H : ℝ) ^ 3 * (Fintype.card S : ℝ) ^ 3 * (Fintype.card A : ℝ) ^ 3 *
      Real.log ((H * Fintype.card S * Fintype.card A : ℝ) / δ))
    (sFill : S) (aFill : A) (h0 : 0 ≤ H - 1) :
    ((stageOneOnePrefixPMF P ρ 1 N ξ 0 h0).toMeasure).real
      {τ | ¬ GoodPrefix P ρ 1 ξ sFill aFill 0 τ} ≤ δ / (2 * ((H : ℝ) + 1)) := by
  have hS : 1 ≤ Fintype.card S := Nat.pos_of_ne_zero fun h0' ↦ by simp [h0'] at hHSA
  have hA : 1 ≤ Fintype.card A := Nat.pos_of_ne_zero fun h0' ↦ by simp [h0'] at hHSA
  have hHpos : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have hSpos : (0 : ℝ) < Fintype.card S := Nat.cast_pos.mpr hS
  have hApos : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr hA
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hA1 : (1 : ℝ) ≤ Fintype.card A := Nat.one_le_cast.mpr hA
  have hS1 : (1 : ℝ) ≤ Fintype.card S := Nat.one_le_cast.mpr hS
  have hH1 : (1 : ℝ) ≤ H := Nat.one_le_cast.mpr hH
  obtain ⟨_, ht0_nn, ht0_ub, _, _, _, _⟩ :=
    log_budget_bounds hH hS hA hHSA hδ0 hδ1
  set L₀ : ℝ := Real.log ((H * Fintype.card S * Fintype.card A : ℝ) / δ)
  set t₀ : ℝ := Real.log (4 * ((H : ℝ) + 1) * Fintype.card S * Fintype.card A / δ)
  rw [stageOneOnePrefixPMF_zero, pmf_map_measureReal_apply _ _
    (measurable_of_finite _) (measurableSet_of_finite _)]
  have hpre_eq : (fun s₀ : Fin N → S ↦ (s₀, Fin.elim0)) ⁻¹'
      {τ | ¬ GoodPrefix P ρ 1 ξ sFill aFill 0 τ} = {s₀ | ¬ GoodInit ρ ξ s₀} := by
    ext s₀
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, GoodPrefix, Nat.not_lt_zero,
      IsEmpty.forall_iff, implies_true, and_true]
  rw [hpre_eq]
  let μ₀ := (pmfPi fun _ : Fin N ↦ ρ).toMeasure
  let BadS : S → Set (Fin N → S) := fun sInit ↦
    {s₀ | √(2 * (N : ℝ) * (ρ sInit).toReal * t₀) + (2 / 3 : ℝ) * t₀ <
      |(∑ n : Fin N, if s₀ n = sInit then (1 : ℝ) else 0) - (N : ℝ) * (ρ sInit).toReal|}
  have hcover : {s₀ | ¬ GoodInit ρ ξ s₀} ⊆ ⋃ sInit ∈ (Finset.univ : Finset S), BadS sInit := by
    intro s₀ hs₀
    simp only [Set.mem_ofPred_eq, GoodInit, not_forall, not_le] at hs₀
    obtain ⟨sInit, hsInit⟩ := hs₀
    refine Set.mem_biUnion (Finset.mem_univ sInit) ?_
    simp only [BadS, Set.mem_ofPred_eq]
    by_contra! hle
    have hdiv : |initEmpStateDist s₀ sInit - (ρ sInit).toReal| ≤
        √(2 * (ρ sInit).toReal * (t₀ / (N : ℝ))) + (2 / 3 : ℝ) * (t₀ / (N : ℝ)) := by
      have heq_sub : initEmpStateDist s₀ sInit - (ρ sInit).toReal =
          ((∑ n : Fin N, if s₀ n = sInit then (1 : ℝ) else 0) -
            (N : ℝ) * (ρ sInit).toReal) / (N : ℝ) := by
        rw [initEmpStateDist_eq_sum_ite]
        field_simp [hNpos.ne']
      have hdiv_le : |((∑ n : Fin N, if s₀ n = sInit then (1 : ℝ) else 0) -
            (N : ℝ) * (ρ sInit).toReal)| / (N : ℝ) ≤
          (√(2 * (N : ℝ) * (ρ sInit).toReal * t₀) + (2 / 3 : ℝ) * t₀) / (N : ℝ) :=
        div_le_div_of_nonneg_right hle hNpos.le
      have hsqrt_div : √(2 * (N : ℝ) * (ρ sInit).toReal * t₀) / (N : ℝ) =
          √(2 * (ρ sInit).toReal * (t₀ / (N : ℝ))) := by
        calc √(2 * (N : ℝ) * (ρ sInit).toReal * t₀) / (N : ℝ)
            = √(2 * (N : ℝ) * (ρ sInit).toReal * t₀) / √((N : ℝ) ^ 2) := by
              rw [Real.sqrt_sq hNpos.le]
          _ = √(2 * (N : ℝ) * (ρ sInit).toReal * t₀ / (N : ℝ) ^ 2) := by
              rw [← Real.sqrt_div (by positivity)]
          _ = √(2 * (ρ sInit).toReal * (t₀ / (N : ℝ))) := by
              congr 1; field_simp [hNpos.ne']
      rw [heq_sub, abs_div, abs_of_pos hNpos]
      calc |∑ n : Fin N, (if s₀ n = sInit then (1 : ℝ) else 0) - (N : ℝ) * (ρ sInit).toReal| /
              (N : ℝ)
          ≤ (√(2 * (N : ℝ) * (ρ sInit).toReal * t₀) + (2 / 3 : ℝ) * t₀) / (N : ℝ) := by
            simpa only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul] using hdiv_le
        _ = √(2 * (ρ sInit).toReal * (t₀ / (N : ℝ))) + (2 / 3 : ℝ) * (t₀ / (N : ℝ)) := by
            rw [add_div, hsqrt_div]; ring
    have hamgm : √(2 * (ρ sInit).toReal * (t₀ / (N : ℝ))) ≤
        (1 / 4 : ℝ) * (ρ sInit).toReal + 2 * (t₀ / (N : ℝ)) := by
      have heq : 2 * (ρ sInit).toReal * (t₀ / (N : ℝ)) =
          4 * ((1 / 4 : ℝ) * (ρ sInit).toReal) * (2 * (t₀ / (N : ℝ))) := by ring
      rw [heq]
      exact sqrt_four_mul_le (by positivity) (by positivity)
    have hL0_nn : 0 ≤ L₀ := by linarith
    have hξ_lb : (11 : ℝ) * L₀ / (N : ℝ) ≤
        (1 / 32 : ℝ) * ξ / ((Fintype.card S : ℝ) * (N : ℝ)) := by
      have hSA3 : 1 ≤ (H : ℝ) ^ 3 * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) ^ 3 :=
        one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hH1) (one_le_pow₀ hS1))
          (one_le_pow₀ hA1)
      have hnum : (352 : ℝ) * L₀ ≤ c_xi * (H : ℝ) ^ 3 * (Fintype.card S : ℝ) ^ 2 *
          (Fintype.card A : ℝ) ^ 3 * L₀ := by
        nlinarith [mul_le_mul_of_nonneg_right hSA3 (by positivity : 0 ≤ c_xi * L₀)]
      have heq : (1 / 32 : ℝ) * ξ / ((Fintype.card S : ℝ) * (N : ℝ)) =
          (c_xi * (H : ℝ) ^ 3 * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) ^ 3 * L₀) /
            (32 * (N : ℝ)) := by
        rw [hξ]; dsimp only [L₀]; field_simp [hSpos.ne', hNpos.ne']
      rw [heq, div_le_div_iff₀ hNpos (by positivity)]
      nlinarith
    have htail : (8 / 3 : ℝ) * (t₀ / (N : ℝ)) ≤ (11 : ℝ) * L₀ / (N : ℝ) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) hNpos.le
    linarith
  have hsingle : ∀ sInit ∈ (Finset.univ : Finset S),
      μ₀.real (BadS sInit) ≤ 2 * Real.exp (-t₀) := fun sInit _ ↦ by
    obtain ⟨_, hindep, hmeas, hint⟩ := pmfPi_eval_indep_and_integral
      (fun _ : Fin N ↦ ρ) (fun _ s ↦ if s = sInit then (1 : ℝ) else 0)
    have hmem : ∀ n : Fin N, ∀ᵐ s₀ ∂μ₀,
        0 ≤ (if s₀ n = sInit then (1 : ℝ) else 0) ∧
          (if s₀ n = sInit then (1 : ℝ) else 0) ≤ 1 := fun n ↦
      ae_of_all _ fun s₀ ↦ by split_ifs <;> norm_num
    have hq : ∀ n : Fin N, μ₀[fun s₀ ↦ if s₀ n = sInit then (1 : ℝ) else 0] =
        (ρ sInit).toReal := fun n ↦ by
      rw [hint n, Finset.sum_eq_single sInit]
      · simp
      · intro s _ hs; simp [hs]
      · simp
    exact iIndepFun.measureReal_abs_sum_sub_mean_gt_le hindep hmeas hmem hq ht0_nn
  have hexp : 2 * Real.exp (-t₀) =
      δ / (2 * ((H : ℝ) + 1) * Fintype.card S * Fintype.card A) := by
    dsimp only [t₀]
    rw [Real.exp_neg, Real.exp_log (by positivity)]
    field_simp [hSpos.ne', hApos.ne']; ring
  calc μ₀.real {s₀ | ¬ GoodInit ρ ξ s₀}
      ≤ μ₀.real (⋃ sInit ∈ (Finset.univ : Finset S), BadS sInit) :=
        measureReal_mono hcover (measure_ne_top _ _)
    _ ≤ ∑ sInit ∈ (Finset.univ : Finset S), μ₀.real (BadS sInit) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _sInit ∈ (Finset.univ : Finset S), (2 * Real.exp (-t₀)) :=
        Finset.sum_le_sum hsingle
    _ = (Fintype.card S : ℝ) * (2 * Real.exp (-t₀)) := by simp [Finset.sum_const, nsmul_eq_mul]
    _ = (δ / (2 * ((H : ℝ) + 1))) / (Fintype.card A : ℝ) := by
        rw [hexp]; field_simp [hSpos.ne', hApos.ne']
    _ ≤ δ / (2 * ((H : ℝ) + 1)) :=
        div_le_self (by positivity) hA1

end PrefixInvariant

/-! ### 3. Inductive step `k → k + 1` via `pmf_bind_map_bad_le` -/

section InductiveStep

private lemma visit_good_of_bernstein {H N : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] [Nonempty A]
    (P : Fin H → S → A → PMF S) (ρ : PMF S) (K : ℕ) {ξ δ c_xi : ℝ}
    (hc_xi : 200000 ≤ c_xi) (hH : 1 ≤ H) (hN : 1 ≤ N)
    (hHSA : 2 ≤ H * Fintype.card S * Fintype.card A) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hξ : ξ = c_xi * (H : ℝ) ^ 3 * (Fintype.card S : ℝ) ^ 3 * (Fintype.card A : ℝ) ^ 3 *
      Real.log ((H * Fintype.card S * Fintype.card A : ℝ) / δ))
    (data : StageOneOneData H N S A) (j : Fin H) (s_j : S) (a_j : A)
    (sVec : Fin N → S) (aVec : Fin N → A)
    (hmean_lb : (1 / 2 : ℝ) * stageOneOneEmpMeanOcc K ξ data j s_j a_j - ξ / (4 * (N : ℝ)) ≤
      (mixStepStateActionPMF P ρ (stageOneOneExplorePolicy K ξ data j) j (s_j, a_j)).toReal)
    (hconc : |(visitCount sVec aVec s_j a_j : ℝ) -
        (N : ℝ) * (mixStepStateActionPMF P ρ (stageOneOneExplorePolicy K ξ data j)
          j (s_j, a_j)).toReal| ≤
      √(2 * (N : ℝ) * (mixStepStateActionPMF P ρ (stageOneOneExplorePolicy K ξ data j)
          j (s_j, a_j)).toReal *
          Real.log (8 * ((H : ℝ) + 1) * Fintype.card S * Fintype.card A / δ)) +
        (2 / 3 : ℝ) * Real.log (8 * ((H : ℝ) + 1) * Fintype.card S * Fintype.card A / δ)) :
    ((visitCount sVec aVec s_j a_j : ℝ) ≤ ξ →
      stageOneOneEmpMeanOcc K ξ data j s_j a_j ≤ (6.5 : ℝ) * ξ / (N : ℝ)) ∧
    (ξ < (visitCount sVec aVec s_j a_j : ℝ) →
      (1 / 8 : ℝ) * ((N : ℝ) * stageOneOneEmpMeanOcc K ξ data j s_j a_j + 1) ≤
        (visitCount sVec aVec s_j a_j : ℝ)) := by
  have hS : 1 ≤ Fintype.card S := Nat.pos_of_ne_zero fun h0' ↦ by simp [h0'] at hHSA
  have hA : 1 ≤ Fintype.card A := Nat.pos_of_ne_zero fun h0' ↦ by simp [h0'] at hHSA
  have hH1 : (1 : ℝ) ≤ H := Nat.one_le_cast.mpr hH
  have hS1 : (1 : ℝ) ≤ Fintype.card S := Nat.one_le_cast.mpr hS
  have hA1 : (1 : ℝ) ≤ Fintype.card A := Nat.one_le_cast.mpr hA
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  obtain ⟨hL0_69, _, _, _, htV_ub, _, _⟩ := log_budget_bounds hH hS hA hHSA hδ0 hδ1
  set L₀ : ℝ := Real.log ((H * Fintype.card S * Fintype.card A : ℝ) / δ)
  set tV : ℝ := Real.log (8 * ((H : ℝ) + 1) * Fintype.card S * Fintype.card A / δ)
  set q : ℝ :=
    (mixStepStateActionPMF P ρ (stageOneOneExplorePolicy K ξ data j) j (s_j, a_j)).toReal
  set m : ℝ := stageOneOneEmpMeanOcc K ξ data j s_j a_j
  set cnt : ℝ := (visitCount sVec aVec s_j a_j : ℝ)
  have hq_nn : 0 ≤ q := ENNReal.toReal_nonneg
  have hL0_nn : 0 ≤ L₀ := by linarith
  have hHSA3 : 1 ≤ (H : ℝ) ^ 3 * (Fintype.card S : ℝ) ^ 3 * (Fintype.card A : ℝ) ^ 3 :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hH1) (one_le_pow₀ hS1)) (one_le_pow₀ hA1)
  have hξ_ge : c_xi * L₀ ≤ ξ := by
    rw [hξ]; dsimp only [L₀]
    nlinarith [mul_le_mul_of_nonneg_right hHSA3 (by positivity : 0 ≤ c_xi * L₀)]
  have htV_xi : (60 : ℝ) * tV ≤ ξ := by
    have h300 : (300 : ℝ) * L₀ ≤ ξ :=
      (mul_le_mul_of_nonneg_right (by linarith) hL0_nn).trans hξ_ge
    linarith
  have h_Nqm : (1 / 2 : ℝ) * (N : ℝ) * m - ξ / 4 ≤ (N : ℝ) * q := by
    have h1 := mul_le_mul_of_nonneg_left hmean_lb hNpos.le
    calc (1 / 2 : ℝ) * (N : ℝ) * m - ξ / 4
        = (N : ℝ) * ((1 / 2 : ℝ) * m - ξ / (4 * (N : ℝ))) := by field_simp [hNpos.ne']
      _ ≤ (N : ℝ) * q := h1
  obtain ⟨hlo_conc, hhi_conc⟩ := abs_le.mp hconc
  constructor
  · intro hle
    have hamgm : √(2 * (N : ℝ) * q * tV) ≤ (1 / 2 : ℝ) * ((N : ℝ) * q) + tV := by
      have heq : 2 * (N : ℝ) * q * tV = 4 * ((1 / 2 : ℝ) * ((N : ℝ) * q)) * tV := by ring
      rw [heq]
      exact sqrt_four_mul_le (by positivity) (by linarith)
    have hNq_ub : (N : ℝ) * q ≤ 2 * ξ + (10 / 3 : ℝ) * tV := by linarith
    have hNm_ub : (N : ℝ) * m ≤ (6.5 : ℝ) * ξ := by linarith
    rw [le_div_iff₀ hNpos]
    linarith
  · intro hgt
    have hamgm : √(2 * (N : ℝ) * q * tV) ≤ (1 / 4 : ℝ) * ((N : ℝ) * q) + 2 * tV := by
      have heq : 2 * (N : ℝ) * q * tV = 4 * ((1 / 4 : ℝ) * ((N : ℝ) * q)) * (2 * tV) := by ring
      rw [heq]; exact sqrt_four_mul_le (by positivity) (by linarith)
    have hNq_lb : (3 / 4 : ℝ) * ξ ≤ (N : ℝ) * q := by linarith
    have hhalf_amgm : √(2 * (N : ℝ) * q * tV) ≤ (1 / 2 : ℝ) * ((N : ℝ) * q) + tV := by
      have heq : 2 * (N : ℝ) * q * tV = 4 * ((1 / 2 : ℝ) * ((N : ℝ) * q)) * tV := by ring
      rw [heq]; exact sqrt_four_mul_le (by positivity) (by linarith)
    have hxi_one : (1 : ℝ) ≤ (1 / 4 : ℝ) * ξ := by
      have hmin : (200000 : ℝ) * 0.69 ≤ ξ :=
        (mul_le_mul hc_xi hL0_69.le (by norm_num) (by linarith)).trans hξ_ge
      linarith
    linarith

private lemma beta_bound_of_bernstein {H N : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    {ξ δ c_xi : ℝ} (hc_xi : 200000 ≤ c_xi) (hH : 1 ≤ H)
    (hHSA : 2 ≤ H * Fintype.card S * Fintype.card A) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hξ : ξ = c_xi * (H : ℝ) ^ 3 * (Fintype.card S : ℝ) ^ 3 * (Fintype.card A : ℝ) ^ 3 *
      Real.log ((H * Fintype.card S * Fintype.card A : ℝ) / δ))
    {d : ℝ} (hd : 0 ≤ d) (hN : 1 ≤ N) :
    let tB : ℝ := Real.log (8 * ((H : ℝ) + 1) * H * Fintype.card S * Fintype.card A *
      ((Fintype.card A : ℝ) ^ (H * Fintype.card S)) / δ)
    let b : ℝ := 16 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) / (N : ℝ)
    let v : ℝ := b * (2 * d + (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * ξ / (2 * (N : ℝ)))
    √(2 * v * tB) + (2 / 3 : ℝ) * b * tB ≤
      (1 / (4 * (H : ℝ))) * d + (3 / (32 * (H : ℝ))) * ξ / (N : ℝ) := by
  intro tB b v
  have hS : 1 ≤ Fintype.card S := Nat.pos_of_ne_zero fun h0' ↦ by simp [h0'] at hHSA
  have hA : 1 ≤ Fintype.card A := Nat.pos_of_ne_zero fun h0' ↦ by simp [h0'] at hHSA
  have hH1 : (1 : ℝ) ≤ H := Nat.one_le_cast.mpr hH
  have hS1 : (1 : ℝ) ≤ Fintype.card S := Nat.one_le_cast.mpr hS
  have hA1 : (1 : ℝ) ≤ Fintype.card A := Nat.one_le_cast.mpr hA
  have hHpos : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  obtain ⟨hL0_69, _, _, _, _, htB_nn, htB_ub⟩ := log_budget_bounds hH hS hA hHSA hδ0 hδ1
  set L₀ : ℝ := Real.log ((H * Fintype.card S * Fintype.card A : ℝ) / δ)
  set Sr : ℝ := (Fintype.card S : ℝ)
  set Ar : ℝ := (Fintype.card A : ℝ)
  set Hr : ℝ := (H : ℝ)
  have hL0_nn : 0 ≤ L₀ := by linarith
  have hξ_nn : 0 ≤ ξ := by rw [hξ]; positivity
  have h2vt_split : 2 * v * tB =
      (64 * Sr * Ar * tB / (N : ℝ)) * d + (16 * Sr ^ 2 * Ar ^ 2 * tB * ξ / (N : ℝ) ^ 2) := by
    dsimp only [v, b]; ring
  have hsqrt_split : √(2 * v * tB) ≤
      √(64 * Sr * Ar * tB / (N : ℝ) * d) +
        √(16 * Sr ^ 2 * Ar ^ 2 * tB * ξ / (N : ℝ) ^ 2) := by
    rw [h2vt_split, show (64 * Sr * Ar * tB / (N : ℝ)) * d =
      64 * Sr * Ar * tB / (N : ℝ) * d by ring]
    exact sqrt_add_le_add_sqrt_occ (by positivity) (by positivity)
  have hamgm_d : √(64 * Sr * Ar * tB / (N : ℝ) * d) ≤
      (1 / (4 * Hr)) * d + 64 * Hr * Sr * Ar * tB / (N : ℝ) := by
    have heq : 64 * Sr * Ar * tB / (N : ℝ) * d =
        4 * ((1 / (4 * Hr)) * d) * (64 * Hr * Sr * Ar * tB / (N : ℝ)) := by
      field_simp [hHpos.ne', hNpos.ne']
    rw [heq]; exact sqrt_four_mul_le (by positivity) (by positivity)
  have hamgm_xi : √(16 * Sr ^ 2 * Ar ^ 2 * tB * ξ / (N : ℝ) ^ 2) ≤
      (1 / (32 * Hr)) * ξ / (N : ℝ) + 128 * Hr * Sr ^ 2 * Ar ^ 2 * tB / (N : ℝ) := by
    have heq : 16 * Sr ^ 2 * Ar ^ 2 * tB * ξ / (N : ℝ) ^ 2 =
        4 * ((1 / (32 * Hr)) * ξ / (N : ℝ)) * (128 * Hr * Sr ^ 2 * Ar ^ 2 * tB / (N : ℝ)) := by
      field_simp [hHpos.ne', hNpos.ne']; ring
    rw [heq]; exact sqrt_four_mul_le (by positivity) (by positivity)
  have hH_mono : Hr ^ 2 * Sr ^ 3 * Ar ^ 2 ≤ Hr ^ 3 * Sr ^ 3 * Ar ^ 3 :=
    mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hH1 (by norm_num)) (by positivity))
      (pow_le_pow_right₀ hA1 (by norm_num)) (by positivity) (by positivity)
  have hS2A2_mono : Hr ^ 2 * Sr ^ 3 * Ar ^ 2 * L₀ ≤ ξ / c_xi := by
    have hξ_div : ξ / c_xi = Hr ^ 3 * Sr ^ 3 * Ar ^ 3 * L₀ := by
      rw [hξ]; dsimp only [L₀, Hr, Sr, Ar]; field_simp [(by linarith : c_xi ≠ 0)]
    rw [hξ_div]
    exact mul_le_mul_of_nonneg_right hH_mono hL0_nn
  have htB_scaled : Hr * Sr * Ar * tB ≤ 7 * (ξ / c_xi) := by
    have h1 : Hr * Sr * Ar * tB ≤ Hr * Sr * Ar * (7 * Hr * Sr * L₀) :=
      mul_le_mul_of_nonneg_left htB_ub (by positivity)
    have heq : Hr * Sr * Ar * (7 * Hr * Sr * L₀) = 7 * (Hr ^ 2 * Sr ^ 2 * Ar * L₀) := by ring
    have h2 : Hr ^ 2 * Sr ^ 2 * Ar ≤ Hr ^ 2 * Sr ^ 3 * Ar ^ 2 := by
      have : Sr ^ 2 ≤ Sr ^ 3 := pow_le_pow_right₀ hS1 (by norm_num)
      have : Ar ≤ Ar ^ 2 := by nlinarith
      gcongr
    calc Hr * Sr * Ar * tB ≤ 7 * (Hr ^ 2 * Sr ^ 2 * Ar * L₀) := h1.trans_eq heq
      _ ≤ 7 * (Hr ^ 2 * Sr ^ 3 * Ar ^ 2 * L₀) := by gcongr
      _ ≤ 7 * (ξ / c_xi) := by gcongr
  have hrem_b : (2 / 3 : ℝ) * b * tB ≤ (1 / (64 * Hr)) * ξ / (N : ℝ) := by
    have h1 : (2 / 3 : ℝ) * (16 * Sr * Ar) * tB ≤ 11 * Sr * Ar * tB := by
      have : 0 ≤ Sr * Ar * tB := by positivity
      linarith
    have h2 : 11 * Hr * (Sr * Ar * tB) ≤ 77 * (ξ / c_xi) := by
      have heq : 11 * Hr * (Sr * Ar * tB) = 11 * (Hr * Sr * Ar * tB) := by ring
      linarith only [htB_scaled, heq]
    have hdiv : ξ / c_xi ≤ ξ / 200000 := div_le_div_of_nonneg_left hξ_nn (by norm_num) hc_xi
    have h3 : 77 * (ξ / c_xi) ≤ (1 / 64 : ℝ) * ξ := by
      linarith only [hdiv, hξ_nn]
    have hnum : (2 / 3 : ℝ) * (16 * Sr * Ar) * tB ≤ (1 / (64 * Hr)) * ξ := by
      rw [show (1 / (64 * Hr)) * ξ = ξ / (64 * Hr) by ring, le_div_iff₀ (by positivity)]
      calc ((2 / 3 : ℝ) * (16 * Sr * Ar) * tB) * (64 * Hr)
          = 64 * ((2 / 3 : ℝ) * (16 * Sr * Ar) * tB * Hr) := by ring
        _ ≤ 64 * (11 * Sr * Ar * tB * Hr) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hHpos.le) (by norm_num)
        _ = 64 * (11 * Hr * (Sr * Ar * tB)) := by ring
        _ ≤ 64 * (77 * (ξ / c_xi)) := mul_le_mul_of_nonneg_left h2 (by norm_num)
        _ ≤ 64 * ((1 / 64 : ℝ) * ξ) := mul_le_mul_of_nonneg_left h3 (by norm_num)
        _ = ξ := by ring
    calc (2 / 3 : ℝ) * b * tB = ((2 / 3 : ℝ) * (16 * Sr * Ar) * tB) / (N : ℝ) := by
          dsimp only [b]; ring
      _ ≤ ((1 / (64 * Hr)) * ξ) / (N : ℝ) := div_le_div_of_nonneg_right hnum hNpos.le
      _ = (1 / (64 * Hr)) * ξ / (N : ℝ) := by ring
  have hξ_div : ξ / c_xi = Hr ^ 3 * Sr ^ 3 * Ar ^ 3 * L₀ := by
    rw [hξ]; dsimp only [L₀, Hr, Sr, Ar]; field_simp [(by linarith only [hc_xi] : c_xi ≠ 0)]
  have hdiv : ξ / c_xi ≤ ξ / 200000 := div_le_div_of_nonneg_left hξ_nn (by norm_num) hc_xi
  have hrem_d : 64 * Hr * Sr * Ar * tB / (N : ℝ) ≤ (1 / (64 * Hr)) * ξ / (N : ℝ) := by
    have h3 : Hr ^ 2 * Sr * Ar * tB ≤ 7 * (ξ / c_xi) := by
      have h1' : Hr ^ 2 * Sr * Ar * tB ≤ Hr ^ 2 * Sr * Ar * (7 * Hr * Sr * L₀) :=
        mul_le_mul_of_nonneg_left htB_ub (by positivity)
      have heq : Hr ^ 2 * Sr * Ar * (7 * Hr * Sr * L₀) = 7 * (Hr ^ 3 * Sr ^ 2 * Ar * L₀) := by
        ring
      have hpow : Hr ^ 3 * Sr ^ 2 * Ar ≤ Hr ^ 3 * Sr ^ 3 * Ar ^ 3 := by
        have hS23 : Sr ^ 2 ≤ Sr ^ 3 := pow_le_pow_right₀ hS1 (by norm_num)
        have hA13 : Ar ≤ Ar ^ 3 := by
          simpa only [pow_one] using pow_le_pow_right₀ hA1 (show 1 ≤ 3 by norm_num)
        gcongr
      calc Hr ^ 2 * Sr * Ar * tB ≤ 7 * (Hr ^ 3 * Sr ^ 2 * Ar * L₀) := h1'.trans_eq heq
        _ ≤ 7 * (Hr ^ 3 * Sr ^ 3 * Ar ^ 3 * L₀) := by gcongr
        _ = 7 * (ξ / c_xi) := by rw [hξ_div]
    have h4 : 64 * Hr * Sr * Ar * tB ≤ (1 / (64 * Hr)) * ξ := by
      rw [show (1 / (64 * Hr)) * ξ = ξ / (64 * Hr) by ring, le_div_iff₀ (by positivity)]
      calc (64 * Hr * Sr * Ar * tB) * (64 * Hr) = 4096 * (Hr ^ 2 * Sr * Ar * tB) := by ring
        _ ≤ 4096 * (7 * (ξ / c_xi)) := mul_le_mul_of_nonneg_left h3 (by norm_num)
        _ ≤ 4096 * (7 * (ξ / 200000)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiv (by norm_num)) (by norm_num)
        _ ≤ ξ := by linarith only [hξ_nn]
    calc 64 * Hr * Sr * Ar * tB / (N : ℝ)
        ≤ ((1 / (64 * Hr)) * ξ) / (N : ℝ) := div_le_div_of_nonneg_right h4 hNpos.le
      _ = (1 / (64 * Hr)) * ξ / (N : ℝ) := by ring
  have hrem_xi : 128 * Hr * Sr ^ 2 * Ar ^ 2 * tB / (N : ℝ) ≤ (1 / (32 * Hr)) * ξ / (N : ℝ) := by
    have h1 : Hr ^ 2 * Sr ^ 2 * Ar ^ 2 * tB ≤ 7 * (ξ / c_xi) := by
      have h1' : Hr ^ 2 * Sr ^ 2 * Ar ^ 2 * tB ≤ Hr ^ 2 * Sr ^ 2 * Ar ^ 2 * (7 * Hr * Sr * L₀) :=
        mul_le_mul_of_nonneg_left htB_ub (by positivity)
      have heq : Hr ^ 2 * Sr ^ 2 * Ar ^ 2 * (7 * Hr * Sr * L₀) =
          7 * (Hr ^ 3 * Sr ^ 3 * Ar ^ 2 * L₀) := by ring
      have hpow : Hr ^ 3 * Sr ^ 3 * Ar ^ 2 ≤ Hr ^ 3 * Sr ^ 3 * Ar ^ 3 := by
        have hA23 : Ar ^ 2 ≤ Ar ^ 3 := pow_le_pow_right₀ hA1 (by norm_num)
        gcongr
      calc Hr ^ 2 * Sr ^ 2 * Ar ^ 2 * tB ≤ 7 * (Hr ^ 3 * Sr ^ 3 * Ar ^ 2 * L₀) := h1'.trans_eq heq
        _ ≤ 7 * (Hr ^ 3 * Sr ^ 3 * Ar ^ 3 * L₀) := by gcongr
        _ = 7 * (ξ / c_xi) := by rw [hξ_div]
    have h2 : 128 * Hr * Sr ^ 2 * Ar ^ 2 * tB ≤ (1 / (32 * Hr)) * ξ := by
      rw [show (1 / (32 * Hr)) * ξ = ξ / (32 * Hr) by ring, le_div_iff₀ (by positivity)]
      calc (128 * Hr * Sr ^ 2 * Ar ^ 2 * tB) * (32 * Hr) =
            4096 * (Hr ^ 2 * Sr ^ 2 * Ar ^ 2 * tB) := by ring
        _ ≤ 4096 * (7 * (ξ / c_xi)) := mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ ≤ 4096 * (7 * (ξ / 200000)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiv (by norm_num)) (by norm_num)
        _ ≤ ξ := by linarith only [hξ_nn]
    calc 128 * Hr * Sr ^ 2 * Ar ^ 2 * tB / (N : ℝ)
        ≤ ((1 / (32 * Hr)) * ξ) / (N : ℝ) := div_le_div_of_nonneg_right h2 hNpos.le
      _ = (1 / (32 * Hr)) * ξ / (N : ℝ) := by ring
  have hsum_coef : (1 / (64 * Hr)) * ξ / (N : ℝ) + (1 / (64 * Hr)) * ξ / (N : ℝ) +
      (1 / (32 * Hr)) * ξ / (N : ℝ) + (1 / (32 * Hr)) * ξ / (N : ℝ) =
      (3 / (32 * Hr)) * ξ / (N : ℝ) := by ring
  linarith only [hsqrt_split, hamgm_d, hamgm_xi, hrem_b, hrem_d, hrem_xi, hsum_coef]

private lemma step_goodPrefix_prob_le {H K N : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (P : Fin H → S → A → PMF S) (ρ : PMF S) {ξ δ c_xi : ℝ}
    (hc_xi : 200000 ≤ c_xi) (hH : 1 ≤ H) (hK : 1 ≤ K) (hN : 1 ≤ N) (hNKH : N ≤ K * H)
    (hHSA : 2 ≤ H * Fintype.card S * Fintype.card A) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hξ : ξ = c_xi * (H : ℝ) ^ 3 * (Fintype.card S : ℝ) ^ 3 * (Fintype.card A : ℝ) ^ 3 *
      Real.log ((H * Fintype.card S * Fintype.card A : ℝ) / δ))
    (sFill : S) (aFill : A) (k : ℕ) (hk1 : k + 1 ≤ H - 1)
    (hk_prob : ((stageOneOnePrefixPMF P ρ K N ξ k (Nat.le_of_succ_le hk1)).toMeasure).real
      {τ | ¬ GoodPrefix P ρ K ξ sFill aFill k τ} ≤
      ((k : ℝ) + 1) * (δ / (2 * ((H : ℝ) + 1)))) :
    ((stageOneOnePrefixPMF P ρ K N ξ (k + 1) hk1).toMeasure).real
      {τ | ¬ GoodPrefix P ρ K ξ sFill aFill (k + 1) τ} ≤
      ((k + 1 : ℝ) + 1) * (δ / (2 * ((H : ℝ) + 1))) := by
  have hS : 1 ≤ Fintype.card S := Nat.pos_of_ne_zero fun h0' ↦ by simp [h0'] at hHSA
  have hA : 1 ≤ Fintype.card A := Nat.pos_of_ne_zero fun h0' ↦ by simp [h0'] at hHSA
  let _ : Nonempty S := Fintype.card_pos_iff.mp hS
  have hSpos : (0 : ℝ) < Fintype.card S := Nat.cast_pos.mpr hS
  have hApos : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr hA
  have hHpos : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  obtain ⟨hL0_69, _, _, htV_nn, _, htB_nn, _⟩ := log_budget_bounds hH hS hA hHSA hδ0 hδ1
  have hL0_nn : 0 ≤ Real.log ((H * Fintype.card S * Fintype.card A : ℝ) / δ) := by linarith
  have hξ_nn : 0 ≤ ξ := by
    rw [hξ]
    exact mul_nonneg (by positivity) hL0_nn
  have hkH : k < H := Nat.lt_of_lt_of_le hk1 (Nat.sub_le H 1)
  let j : Fin H := ⟨k, hkH⟩
  have hjH : j.val < H - 1 := hk1
  have hμ_eq (τ : StageOneOnePrefix N S A k) :
      algSubroutineStepDP K (initEmpStateDist τ.1) (prefixPKernel ξ τ.2)
        (prefixPKernel_nonneg ξ τ.2) (sum_prefixPKernel_le_one_all ξ τ.2) j =
        stageOneOneExplorePolicy K ξ (extendPrefixData (H := H) τ sFill aFill) j := by
    rw [stageOneOneExplorePolicy_def, extendPrefixData_fst]
    refine algSubroutineStepDP_congr_lt K (initEmpStateDist τ.1) fun i hi ↦ ?_
    have hik : i.val < k := hi
    have hiH : i.val < H - 1 := Nat.lt_of_lt_of_le hik (Nat.le_of_succ_le hk1)
    rw [prefixPKernel_lt ξ τ.2 hik,
      stageOneOnePKernel_extendPrefixData_lt ξ τ sFill aFill hiH hik]
  have hstep :
      stageOneOnePrefixPMF P ρ K N ξ (k + 1) hk1 =
        (stageOneOnePrefixPMF P ρ K N ξ k (Nat.le_of_succ_le hk1)).bind (fun τ ↦
          let data := extendPrefixData (H := H) τ sFill aFill
          ((pmfPi fun _ : Fin N ↦
              mixStepStateActionPMF P ρ (stageOneOneExplorePolicy K ξ data j) j).bind
            fun saVec ↦
            (pmfPi fun s ↦ pmfPi fun a ↦ pmfPi fun _ : Fin N ↦ P j s a).map fun Z ↦
              (fun n ↦ (saVec n).1, fun n ↦ (saVec n).2, Z)).map
            fun r : StageOneRound S A N ↦ (τ.1, Fin.snoc τ.2 r)) := by
    rw [stageOneOnePrefixPMF_succ]
    refine congr_arg _ (funext fun τ ↦ ?_)
    dsimp only; rw [hμ_eq τ]
  rw [hstep]
  refine (pmf_bind_map_bad_le (stageOneOnePrefixPMF P ρ K N ξ k (Nat.le_of_succ_le hk1)) _
    (fun τ r ↦ (τ.1, Fin.snoc τ.2 r)) (GoodA := GoodPrefix P ρ K ξ sFill aFill k)
    (GoodC := GoodPrefix P ρ K ξ sFill aFill (k + 1))
    (δ₂ := δ / (2 * ((H : ℝ) + 1))) (by positivity) hk_prob fun τ hτ ↦ ?_).trans_eq
    (by ring)
  let data := extendPrefixData (H := H) τ sFill aFill
  let μ_k := stageOneOneExplorePolicy K ξ data j
  let GoodSA (saVec : Fin N → S × A) : Prop :=
    ∀ s_j : S, ∀ a_j : A,
      ((visitCount (fun n ↦ (saVec n).1) (fun n ↦ (saVec n).2) s_j a_j : ℝ) ≤ ξ →
        stageOneOneEmpMeanOcc K ξ data j s_j a_j ≤ (6.5 : ℝ) * ξ / (N : ℝ)) ∧
      (ξ < (visitCount (fun n ↦ (saVec n).1) (fun n ↦ (saVec n).2) s_j a_j : ℝ) →
        (1 / 8 : ℝ) * ((N : ℝ) * stageOneOneEmpMeanOcc K ξ data j s_j a_j + 1) ≤
          (visitCount (fun n ↦ (saVec n).1) (fun n ↦ (saVec n).2) s_j a_j : ℝ))
  have h2a : ((pmfPi fun _ : Fin N ↦ mixStepStateActionPMF P ρ μ_k j).toMeasure).real
      {saVec | ¬ GoodSA saVec} ≤ δ / (4 * ((H : ℝ) + 1)) := by
    set tV : ℝ := Real.log (8 * ((H : ℝ) + 1) * Fintype.card S * Fintype.card A / δ)
    let μV := (pmfPi fun _ : Fin N ↦ mixStepStateActionPMF P ρ μ_k j).toMeasure
    let BadV : S × A → Set (Fin N → S × A) := fun sa ↦
      {saVec | √(2 * (N : ℝ) * (mixStepStateActionPMF P ρ μ_k j sa).toReal * tV) +
          (2 / 3 : ℝ) * tV <
        |(visitCount (fun n ↦ (saVec n).1) (fun n ↦ (saVec n).2) sa.1 sa.2 : ℝ) -
          (N : ℝ) * (mixStepStateActionPMF P ρ μ_k j sa).toReal|}
    have hcover : {saVec | ¬ GoodSA saVec} ⊆
        ⋃ sa ∈ (Finset.univ : Finset (S × A)), BadV sa := by
      intro saVec hsaVec
      simp only [Set.mem_ofPred_eq, GoodSA, not_forall] at hsaVec
      obtain ⟨s_j, a_j, hfail⟩ := hsaVec
      refine Set.mem_biUnion (Finset.mem_univ (s_j, a_j)) ?_
      simp only [BadV, Set.mem_ofPred_eq]
      by_contra! hle
      have hd_ih := goodPrefix_implies_dError hK hH hN hξ_nn P ρ sFill aFill τ hτ j le_rfl
      have hmean_lb : (1 / 2 : ℝ) * stageOneOneEmpMeanOcc K ξ data j s_j a_j - ξ / (4 * (N : ℝ)) ≤
          (mixStepStateActionPMF P ρ μ_k j (s_j, a_j)).toReal := by
        rw [mixStepStateActionPMF_apply_toReal]
        calc (1 / 2 : ℝ) * stageOneOneEmpMeanOcc K ξ data j s_j a_j - ξ / (4 * (N : ℝ))
            = ∑ π : Fin H → S → A, (μ_k π).toReal *
                ((1 / 2 : ℝ) * stageOneOneEmpOcc ξ data π j s_j a_j - ξ / (4 * (N : ℝ))) := by
              rw [stageOneOneEmpMeanOcc_apply]; dsimp only [μ_k]
              simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
                PMF.sum_toReal_eq_one, one_mul, mul_left_comm, ← Finset.mul_sum]
          _ ≤ ∑ π : Fin H → S → A, (μ_k π).toReal * detOcc P ρ π j s_j a_j :=
              Finset.sum_le_sum fun π _ ↦
                mul_le_mul_of_nonneg_left ((hd_ih π).1 s_j a_j).1 ENNReal.toReal_nonneg
      exact hfail (visit_good_of_bernstein P ρ K hc_xi hH hN hHSA hδ0 hδ1 hξ data j s_j a_j
        _ _ hmean_lb hle)
    have hsingle : ∀ sa ∈ (Finset.univ : Finset (S × A)),
        μV.real (BadV sa) ≤ 2 * Real.exp (-tV) := fun sa _ ↦ by
      obtain ⟨_, hindep, hmeas, hint⟩ := pmfPi_eval_indep_and_integral
        (fun _ : Fin N ↦ mixStepStateActionPMF P ρ μ_k j)
        (fun _ x ↦ if x = sa then (1 : ℝ) else 0)
      have hmem : ∀ n : Fin N, ∀ᵐ saVec ∂μV,
          0 ≤ (if saVec n = sa then (1 : ℝ) else 0) ∧
            (if saVec n = sa then (1 : ℝ) else 0) ≤ 1 := fun n ↦
        ae_of_all _ fun saVec ↦ by split_ifs <;> norm_num
      have hq : ∀ n : Fin N, μV[fun saVec ↦ if saVec n = sa then (1 : ℝ) else 0] =
          (mixStepStateActionPMF P ρ μ_k j sa).toReal := fun n ↦ by
        rw [hint n, Finset.sum_eq_single sa]
        · simp
        · intro x _ hx; simp [hx]
        · simp
      have hvc : ∀ saVec : Fin N → S × A,
          (visitCount (fun n ↦ (saVec n).1) (fun n ↦ (saVec n).2) sa.1 sa.2 : ℝ) =
            ∑ n : Fin N, if saVec n = sa then (1 : ℝ) else 0 := fun saVec ↦ by
        rw [visitCount_eq_sum_ite, Nat.cast_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        have heq : (saVec n).1 = sa.1 ∧ (saVec n).2 = sa.2 ↔ saVec n = sa := Prod.ext_iff.symm
        simp_rw [heq]; split_ifs <;> simp
      have hbd := iIndepFun.measureReal_abs_sum_sub_mean_gt_le hindep hmeas hmem hq htV_nn
      simpa only [BadV, hvc] using hbd
    have hexp : 2 * Real.exp (-tV) =
        δ / (4 * ((H : ℝ) + 1) * Fintype.card S * Fintype.card A) := by
      dsimp only [tV]; rw [Real.exp_neg, Real.exp_log (by positivity)]
      field_simp [hSpos.ne', hApos.ne']; ring
    calc μV.real {saVec | ¬ GoodSA saVec}
        ≤ μV.real (⋃ sa ∈ (Finset.univ : Finset (S × A)), BadV sa) :=
          measureReal_mono hcover (measure_ne_top _ _)
      _ ≤ ∑ sa ∈ (Finset.univ : Finset (S × A)), μV.real (BadV sa) :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _sa ∈ (Finset.univ : Finset (S × A)), (2 * Real.exp (-tV)) :=
          Finset.sum_le_sum hsingle
      _ = (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (2 * Real.exp (-tV)) := by
          simp [Finset.sum_const, nsmul_eq_mul, Fintype.card_prod]
      _ = δ / (4 * ((H : ℝ) + 1)) := by
          rw [hexp]; field_simp [hSpos.ne', hApos.ne']
  have h2b : ∀ saVec : Fin N → S × A, GoodSA saVec →
      ((pmfPi fun s ↦ pmfPi fun a ↦ pmfPi fun _ : Fin N ↦ P j s a).toMeasure).real
        {Z | ¬ GoodPrefix P ρ K ξ sFill aFill (k + 1)
          (τ.1, Fin.snoc τ.2 (fun n ↦ (saVec n).1, fun n ↦ (saVec n).2, Z))} ≤
        δ / (4 * ((H : ℝ) + 1)) := by
    intro saVec hsaVec
    set sVec : Fin N → S := fun n ↦ (saVec n).1
    set aVec : Fin N → A := fun n ↦ (saVec n).2
    let data0 := extendPrefixData (H := H)
      (τ.1, Fin.snoc τ.2 (sVec, aVec, fun _ _ _ ↦ sFill)) sFill aFill
    have hpre0 : prefixRoundEq data0 data k := by
      rw [prefixRoundEq_iff]
      refine ⟨by rw [extendPrefixData_fst, extendPrefixData_fst], fun i hi ↦ ?_⟩
      rw [extendPrefixData_snd_lt _ _ _ hi, extendPrefixData_snd_lt _ _ _ (Nat.lt_succ_of_lt hi)]
      have heq : (⟨i.val, Nat.lt_succ_of_lt hi⟩ : Fin (k + 1)) = (⟨i.val, hi⟩ : Fin k).castSucc :=
        Fin.ext rfl
      rw [heq]; dsimp only; rw [Fin.snoc_castSucc]
    have hdata0_j : data0.2 ⟨j.val, hjH⟩ = (sVec, aVec, fun _ _ _ ↦ sFill) := by
      rw [extendPrefixData_snd_lt _ _ _ (i := ⟨j.val, hjH⟩) (Nat.lt_succ_self k)]
      have heq : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = Fin.last k := Fin.ext rfl
      rw [heq]; dsimp only; rw [Fin.snoc_last]
    have hpre_Z (Z : S → A → Fin N → S) :
        let data' := extendPrefixData (H := H) (τ.1, Fin.snoc τ.2 (sVec, aVec, Z)) sFill aFill
        prefixRoundEq data' data k ∧ prefixRoundEq data' data0 k ∧
          data'.2 ⟨j.val, hjH⟩ = (sVec, aVec, Z) := by
      intro data'
      have h1 : prefixRoundEq data' data k := by
        rw [prefixRoundEq_iff]
        refine ⟨by rw [extendPrefixData_fst, extendPrefixData_fst], fun i hi ↦ ?_⟩
        rw [extendPrefixData_snd_lt _ _ _ hi,
          extendPrefixData_snd_lt _ _ _ (Nat.lt_succ_of_lt hi)]
        have heq : (⟨i.val, Nat.lt_succ_of_lt hi⟩ : Fin (k + 1)) =
            (⟨i.val, hi⟩ : Fin k).castSucc := Fin.ext rfl
        rw [heq]; dsimp only; rw [Fin.snoc_castSucc]
      have h2 : prefixRoundEq data' data0 k := by
        rw [prefixRoundEq_iff] at h1 hpre0 ⊢
        exact ⟨h1.1.trans hpre0.1.symm, fun i hi ↦ (h1.2 i hi).trans (hpre0.2 i hi).symm⟩
      have h3 : data'.2 ⟨j.val, hjH⟩ = (sVec, aVec, Z) := by
        rw [extendPrefixData_snd_lt _ _ _ (i := ⟨j.val, hjH⟩) (Nat.lt_succ_self k)]
        have heq : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = Fin.last k := Fin.ext rfl
        rw [heq]; dsimp only; rw [Fin.snoc_last]
      exact ⟨h1, h2, h3⟩
    have hvisit0 : ∀ s_j a_j,
        ξ < (visitCount (data0.2 ⟨j.val, hjH⟩).1 (data0.2 ⟨j.val, hjH⟩).2.1 s_j a_j : ℝ) →
        (1 / 8 : ℝ) * ((N : ℝ) * stageOneOneEmpMeanOcc K ξ data0 j s_j a_j + 1) ≤
          (visitCount (data0.2 ⟨j.val, hjH⟩).1 (data0.2 ⟨j.val, hjH⟩).2.1 s_j a_j : ℝ) := by
      intro s_j a_j hgt
      have hm_eq : stageOneOneEmpMeanOcc K ξ data0 j = stageOneOneEmpMeanOcc K ξ data j :=
        stageOneOneEmpMeanOcc_congr K ξ hpre0
      rw [hm_eq]
      rw [hdata0_j] at hgt ⊢
      exact (hsaVec s_j a_j).2 hgt
    have hd_ih := goodPrefix_implies_dError hK hH hN hξ_nn P ρ sFill aFill τ hτ j le_rfl
    have hocc0 : ∀ π s_j a_j, stageOneOneEmpOcc ξ data0 π j s_j a_j ≤
        2 * detOcc P ρ π j s_j a_j + ξ / (2 * (N : ℝ)) := by
      intro π s_j a_j
      have hbound : (1 / 2 : ℝ) * stageOneOneEmpOcc ξ data π j s_j a_j - ξ / (4 * (N : ℝ)) ≤
          detOcc P ρ π j s_j a_j := ((hd_ih π).1 s_j a_j).1
      have hdiv : 2 * (ξ / (4 * (N : ℝ))) = ξ / (2 * (N : ℝ)) := by field_simp; ring
      rw [stageOneOneEmpOcc_congr ξ π hpre0]
      linarith only [hbound, hdiv]
    set tB : ℝ := Real.log (8 * ((H : ℝ) + 1) * H * Fintype.card S * Fintype.card A *
      ((Fintype.card A : ℝ) ^ (H * Fintype.card S)) / δ)
    let W : (S → A → Fin N → S) → (Fin N → S) := fun Z n ↦ Z (sVec n) (aVec n) n
    let μZ := (pmfPi fun s ↦ pmfPi fun a ↦ pmfPi fun _ : Fin N ↦ P j s a).toMeasure
    let μW := (pmfPi fun n : Fin N ↦ P j (sVec n) (aVec n)).toMeasure
    let BadTuple : Fin H × (Fin H → S → A) × S × A → Set (S → A → Fin N → S) :=
      fun x ↦ {Z | (1 / (4 * (H : ℝ))) * detOcc P ρ x.2.1 x.1 x.2.2.1 x.2.2.2 +
          (3 / (32 * (H : ℝ))) * ξ / (N : ℝ) <
        |betaStepTerm P ξ (extendPrefixData (H := H) (τ.1, Fin.snoc τ.2 (sVec, aVec, Z))
          sFill aFill) x.2.1 j x.1 x.2.2.1 x.2.2.2|}
    have hcover : {Z | ¬ GoodPrefix P ρ K ξ sFill aFill (k + 1)
          (τ.1, Fin.snoc τ.2 (sVec, aVec, Z))} ⊆
        ⋃ x ∈ (Finset.univ : Finset (Fin H × (Fin H → S → A) × S × A)), BadTuple x := by
      intro Z hZ
      by_contra hnot
      refine hZ ⟨hτ.1, fun i hiH hi ↦ ?_⟩
      obtain ⟨h1, _, h3⟩ := hpre_Z Z
      let data' := extendPrefixData (H := H) (τ.1, Fin.snoc τ.2 (sVec, aVec, Z)) sFill aFill
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hik | hik
      · have hij : i.val < k := hik
        have hgi := hτ.2 i hiH hij
        refine ⟨fun s_i a_i ↦ ?_, fun h hij_lt π s a ↦ ?_⟩
        · have heq_mean : stageOneOneEmpMeanOcc K ξ data' i = stageOneOneEmpMeanOcc K ξ data i :=
            stageOneOneEmpMeanOcc_congr K ξ (prefixRoundEq_mono hij.le h1)
          have heq_r : data'.2 ⟨i.val, hiH⟩ = data.2 ⟨i.val, hiH⟩ :=
            ((prefixRoundEq_iff _ _ _).mp h1).2 ⟨i.val, hiH⟩ hij
          rw [heq_mean, heq_r]; exact hgi.1 s_i a_i
        · have heq_b : betaStepTerm P ξ data' π i h s a = betaStepTerm P ξ data π i h s a :=
            betaStepTerm_congr P ξ π (prefixRoundEq_mono hij h1) s a
          rw [heq_b]; exact hgi.2 h hij_lt π s a
      · have hij : i = j := Fin.ext hik
        subst hij
        refine ⟨fun s_j a_j ↦ ?_, fun h _ π s a ↦ ?_⟩
        · have heq_mean : stageOneOneEmpMeanOcc K ξ data' j = stageOneOneEmpMeanOcc K ξ data j :=
            stageOneOneEmpMeanOcc_congr K ξ h1
          rw [heq_mean, h3]; exact hsaVec s_j a_j
        · by_contra! hgt
          exact hnot (Set.mem_biUnion (Finset.mem_univ (h, π, s, a)) hgt)
    have hsingle : ∀ x ∈ (Finset.univ : Finset (Fin H × (Fin H → S → A) × S × A)),
        μZ.real (BadTuple x) ≤ 2 * Real.exp (-tB) := fun ⟨h, π, s, a⟩ _ ↦ by
      have hsummand_eq (Z : S → A → Fin N → S) :
          betaStepTerm P ξ (extendPrefixData (H := H) (τ.1, Fin.snoc τ.2 (sVec, aVec, Z))
            sFill aFill) π j h s a =
            ∑ n : Fin N, betaStepSummand P ξ data0 π j h s a n (W Z n) := by
        let data' := extendPrefixData (H := H) (τ.1, Fin.snoc τ.2 (sVec, aVec, Z)) sFill aFill
        obtain ⟨_, h2, h3⟩ := hpre_Z Z
        rw [betaStepTerm_eq_sum_betaStepSummand P ξ data' π hjH]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [h3]; dsimp only
        have hocc_eq : stageOneOneEmpOcc ξ data' π j = stageOneOneEmpOcc ξ data0 π j :=
          stageOneOneEmpOcc_congr ξ π h2
        by_cases hjh : j.val < h.val
        · simp only [betaStepSummand_apply, dite_eq_left hjh, hdata0_j, hocc_eq]
          rw [show data'.2 ⟨j.val, hjH⟩ = (sVec, aVec, Z) from h3]
        · simp only [betaStepSummand_apply, dite_eq_right hjh]
      let BadW : Set (Fin N → S) :=
        {y | (1 / (4 * (H : ℝ))) * detOcc P ρ π h s a + (3 / (32 * (H : ℝ))) * ξ / (N : ℝ) <
          |∑ n : Fin N, betaStepSummand P ξ data0 π j h s a n (y n)|}
      have hpre_W : BadTuple (h, π, s, a) = W ⁻¹' BadW := by
        ext Z; simp only [BadTuple, BadW, Set.mem_preimage, Set.mem_ofPred_eq, hsummand_eq Z]
      have hmap_W : μZ.real (W ⁻¹' BadW) = μW.real BadW := by
        have hpmf :
            (pmfPi fun s ↦ pmfPi fun a ↦ pmfPi fun _ : Fin N ↦ P j s a).map W =
              pmfPi fun n : Fin N ↦ P j (sVec n) (aVec n) :=
          pmfPi_map_eval_pair (fun s a ↦ P j s a) saVec
        rw [← pmf_map_measureReal_apply _ W (measurable_of_finite _) (measurableSet_of_finite _),
          hpmf]
      rw [hpre_W, hmap_W]
      let X : Fin N → (Fin N → S) → ℝ := fun n y ↦ betaStepSummand P ξ data0 π j h s a n (y n)
      obtain ⟨_, hindep, hmeas, hint⟩ := pmfPi_eval_indep_and_integral
        (fun n : Fin N ↦ P j (sVec n) (aVec n))
        (fun n sNext ↦ betaStepSummand P ξ data0 π j h s a n sNext)
      have hsVec0 : (data0.2 ⟨j.val, hjH⟩).1 = sVec := congr_arg Prod.fst hdata0_j
      have haVec0 : (data0.2 ⟨j.val, hjH⟩).2.1 = aVec := congr_arg (fun r ↦ r.2.1) hdata0_j
      have hmean : ∀ n ∈ (Finset.univ : Finset (Fin N)), μW[X n] = 0 := fun n _ ↦ by
        rw [hint n, ← hsVec0, ← haVec0]
        exact sum_P_mul_betaStepSummand_eq_zero P ξ data0 π hjH h s a n
      let b : ℝ := 16 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) / (N : ℝ)
      let v : ℝ := b * (2 * detOcc P ρ π h s a +
        (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * ξ / (2 * (N : ℝ)))
      have hb : ∀ n ∈ (Finset.univ : Finset (Fin N)), ∀ᵐ y ∂μW, |X n y| ≤ b := fun n _ ↦
        ae_of_all _ fun y ↦ abs_betaStepSummand_le hK hH hN hNKH hξ_nn P data0 π hjH h s a n
          (y n) hvisit0
      have hv : ∑ n ∈ (Finset.univ : Finset (Fin N)), ∫ y, X n y ^ 2 ∂μW ≤ v := by
        have hsq_int (n : Fin N) : ∫ y, X n y ^ 2 ∂μW =
            ∑ sNext : S, (P j (sVec n) (aVec n) sNext).toReal *
              (betaStepSummand P ξ data0 π j h s a n sNext) ^ 2 := by
          exact (pmfPi_eval_indep_and_integral (fun n : Fin N ↦ P j (sVec n) (aVec n))
            (fun n sNext ↦ (betaStepSummand P ξ data0 π j h s a n sNext) ^ 2)).2.2.2 n
        simp_rw [hsq_int, ← hsVec0, ← haVec0]
        exact sum_P_mul_betaStepSummand_sq_le hK hH hN hNKH hξ_nn P ρ data0 π hjH h s a
          hvisit0 (hocc0 π)
      have hdet_nn : 0 ≤ detOcc P ρ π h s a := by rw [detOcc_def]; exact occ_nonneg P ρ _ h s a
      have hbern := iIndepFun.measureReal_abs_sum_gt_bernstein_le hindep (s := Finset.univ)
        (b := b) (v := v) (t := tB) (fun n _ ↦ hmeas n) hmean hb (by positivity) hv
        (by positivity) htB_nn
      have hthr := beta_bound_of_bernstein hc_xi hH hHSA hδ0 hδ1 hξ hdet_nn hN
      have hsub : BadW ⊆ {y | √(2 * v * tB) + (2 / 3 : ℝ) * b * tB < |∑ n : Fin N, X n y|} :=
        fun y hy ↦ by
        simp only [BadW, Set.mem_ofPred_eq] at hy ⊢
        exact hthr.trans_lt hy
      exact (measureReal_mono hsub (measure_ne_top _ _)).trans hbern
    have hexp : 2 * Real.exp (-tB) = δ / (4 * ((H : ℝ) + 1) * H * Fintype.card S *
        Fintype.card A * ((Fintype.card A : ℝ) ^ (H * Fintype.card S))) := by
      dsimp only [tB]; rw [Real.exp_neg, Real.exp_log (by positivity)]
      have hpowA_pos : (0 : ℝ) < (Fintype.card A : ℝ) ^ (H * Fintype.card S) := by positivity
      field_simp [hHpos.ne', hSpos.ne', hApos.ne', hpowA_pos.ne']; ring
    have hcard_univ : (Fintype.card (Fin H × (Fin H → S → A) × S × A) : ℝ) =
        (H : ℝ) * Fintype.card S * Fintype.card A *
          ((Fintype.card A : ℝ) ^ (H * Fintype.card S)) := by
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← pow_mul,
        Nat.cast_mul, Nat.cast_pow]
      rw [mul_comm (Fintype.card S) H]; ring
    calc μZ.real {Z | ¬ GoodPrefix P ρ K ξ sFill aFill (k + 1)
            (τ.1, Fin.snoc τ.2 (sVec, aVec, Z))}
        ≤ μZ.real (⋃ x ∈ (Finset.univ : Finset (Fin H × (Fin H → S → A) × S × A)),
            BadTuple x) := measureReal_mono hcover (measure_ne_top _ _)
      _ ≤ ∑ x ∈ (Finset.univ : Finset (Fin H × (Fin H → S → A) × S × A)),
            μZ.real (BadTuple x) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _x ∈ (Finset.univ : Finset (Fin H × (Fin H → S → A) × S × A)),
            (2 * Real.exp (-tB)) := Finset.sum_le_sum hsingle
      _ = (Fintype.card (Fin H × (Fin H → S → A) × S × A) : ℝ) * (2 * Real.exp (-tB)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = δ / (4 * ((H : ℝ) + 1)) := by
          rw [hcard_univ, hexp]
          have hpowA_pos : (0 : ℝ) < (Fintype.card A : ℝ) ^ (H * Fintype.card S) := by positivity
          field_simp [hHpos.ne', hSpos.ne', hApos.ne', hpowA_pos.ne']
  exact (pmf_bind_map_bad_le
    (pmfPi fun _ : Fin N ↦ mixStepStateActionPMF P ρ μ_k j)
    (fun _ ↦ pmfPi fun s ↦ pmfPi fun a ↦ pmfPi fun _ : Fin N ↦ P j s a)
    (fun saVec Z ↦ (fun n ↦ (saVec n).1, fun n ↦ (saVec n).2, Z))
    (GoodA := GoodSA)
    (GoodC := fun r ↦ GoodPrefix P ρ K ξ sFill aFill (k + 1) (τ.1, Fin.snoc τ.2 r))
    (by positivity) h2a h2b).trans_eq (by
      have : (H : ℝ) + 1 ≠ 0 := by positivity
      field_simp; ring)

end InductiveStep

/-! ### 4. Main Lemma 4 theorems and non-vacuity witness -/

section MainTheorems

/-- Explicit high-probability Stage 1.1 occupancy estimation guarantee (`lemma:occupancy`,
`eq:d-error`, `eq:e-sum-zeta`) for `200000 ≤ c_xi`, `1 ≤ H`, `1 ≤ K`, `1 ≤ N`, `N ≤ K * H`,
and `0 < δ < 1`. -/
theorem lemma_occupancy_explicit {H K N : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (P : Fin H → S → A → PMF S) (ρ : PMF S) {ξ δ c_xi : ℝ}
    (hc_xi : 200000 ≤ c_xi) (hH : 1 ≤ H) (hK : 1 ≤ K) (hN : 1 ≤ N) (hNKH : N ≤ K * H)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hξ : ξ = c_xi * (H : ℝ) ^ 3 * (Fintype.card S : ℝ) ^ 3 * (Fintype.card A : ℝ) ^ 3 *
      Real.log ((H * Fintype.card S * Fintype.card A : ℝ) / δ)) :
    ((stageOneOnePMF P ρ K N ξ).toMeasure).real {data | ¬ (
      (∀ (h : Fin H) (π : Fin H → S → A) (s : S) (a : A),
        (1 / 2 : ℝ) * stageOneOneEmpOcc ξ data π h s a - ξ / (4 * (N : ℝ)) ≤
          detOcc P ρ π h s a ∧
        detOcc P ρ π h s a ≤
          2 * stageOneOneEmpOcc ξ data π h s a +
            2 * stageOneOneLowVisitErr P ξ data π h s a + ξ / (4 * (N : ℝ))) ∧
      (∀ (h : Fin H) (π : Fin H → S → A),
        ∑ s : S, ∑ a : A, stageOneOneLowVisitErr P ξ data π h s a ≤
          2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) / (K : ℝ) +
            13 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (H : ℝ) * ξ / (N : ℝ)))} ≤ δ := by
  let _ : Nonempty S := by
    by_contra h_empty
    let _ : IsEmpty S := not_nonempty_iff.mp h_empty
    have hts := ρ.tsum_coe
    simp at hts
  have hS : 1 ≤ Fintype.card S := Fintype.card_pos
  have hA : 1 ≤ Fintype.card A := Fintype.card_pos
  by_cases hHSA : 2 ≤ H * Fintype.card S * Fintype.card A
  · obtain ⟨sFill⟩ := (inferInstance : Nonempty S)
    obtain ⟨aFill⟩ := (inferInstance : Nonempty A)
    have hL0 : 0 < Real.log ((H * Fintype.card S * Fintype.card A : ℝ) / δ) :=
      (by linarith [Real.log_two_gt_d9] : 0 < Real.log 2).trans
        (log_two_lt_log_HSA_div hHSA hδ0 hδ1)
    have hξ_nn : 0 ≤ ξ := by rw [hξ]; positivity
    have hind : ∀ (k : ℕ) (hk : k ≤ H - 1),
        ((stageOneOnePrefixPMF P ρ K N ξ k hk).toMeasure).real
          {τ | ¬ GoodPrefix P ρ K ξ sFill aFill k τ} ≤
          ((k : ℝ) + 1) * (δ / (2 * ((H : ℝ) + 1))) := by
      intro k
      induction k with
      | zero =>
        intro h0
        have h0eq : stageOneOnePrefixPMF P ρ K N ξ 0 h0 =
            stageOneOnePrefixPMF P ρ 1 N ξ 0 h0 := by
          rw [stageOneOnePrefixPMF_zero, stageOneOnePrefixPMF_zero]
        have hgood0 : {τ : StageOneOnePrefix N S A 0 | ¬ GoodPrefix P ρ K ξ sFill aFill 0 τ} =
            {τ : StageOneOnePrefix N S A 0 | ¬ GoodPrefix P ρ 1 ξ sFill aFill 0 τ} := by
          ext τ; simp [GoodPrefix]
        rw [h0eq, hgood0]
        simpa using base_goodInit_prob_le P ρ hc_xi hH hN hHSA hδ0 hδ1 hξ sFill aFill h0
      | succ k ih =>
        intro hk1
        have hpush := step_goodPrefix_prob_le P ρ hc_xi hH hK hN hNKH hHSA hδ0 hδ1 hξ sFill aFill
          k hk1 (ih (Nat.le_of_succ_le hk1))
        simpa [Nat.cast_add, Nat.cast_one] using hpush
    have hH_prob : ((stageOneOnePrefixPMF P ρ K N ξ (H - 1) le_rfl).toMeasure).real
        {τ | ¬ GoodPrefix P ρ K ξ sFill aFill (H - 1) τ} ≤
        ((H : ℝ) + 1) * (δ / (2 * ((H : ℝ) + 1))) := by
      refine (hind (H - 1) le_rfl).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      have hle : H - 1 ≤ H := Nat.sub_le H 1
      have hle_r : ((H - 1 : ℕ) : ℝ) ≤ (H : ℝ) := Nat.cast_le.mpr hle
      linarith
    have hhalf : ((H : ℝ) + 1) * (δ / (2 * ((H : ℝ) + 1))) ≤ δ := by
      have hpos : (0 : ℝ) < (H : ℝ) + 1 := by positivity
      calc ((H : ℝ) + 1) * (δ / (2 * ((H : ℝ) + 1))) = δ / 2 := by
            field_simp [hpos.ne']
        _ ≤ δ := half_le_self hδ0.le
    have hext_eq (data : StageOneOneData H N S A) :
        extendPrefixData (H := H) data sFill aFill = data :=
      Prod.ext (extendPrefixData_fst data sFill aFill)
        (funext fun i ↦ extendPrefixData_snd_lt data sFill aFill i.isLt)
    have hsub : {data : StageOneOneData H N S A | ¬ (
        (∀ (h : Fin H) (π : Fin H → S → A) (s : S) (a : A),
          (1 / 2 : ℝ) * stageOneOneEmpOcc ξ data π h s a - ξ / (4 * (N : ℝ)) ≤
            detOcc P ρ π h s a ∧
          detOcc P ρ π h s a ≤
            2 * stageOneOneEmpOcc ξ data π h s a +
              2 * stageOneOneLowVisitErr P ξ data π h s a + ξ / (4 * (N : ℝ))) ∧
        (∀ (h : Fin H) (π : Fin H → S → A),
          ∑ s : S, ∑ a : A, stageOneOneLowVisitErr P ξ data π h s a ≤
            2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) / (K : ℝ) +
              13 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (H : ℝ) * ξ / (N : ℝ)))} ⊆
        {data | ¬ GoodPrefix P ρ K ξ sFill aFill (H - 1) data} := by
      intro data hbad hgood
      apply hbad
      have hdet := goodPrefix_implies_dError hK hH hN hξ_nn P ρ sFill aFill data hgood
      simp_rw [hext_eq data] at hdet
      exact ⟨fun h π s a ↦ (hdet h (Nat.le_sub_one_of_lt h.isLt) π).1 s a,
        fun h π ↦ (hdet h (Nat.le_sub_one_of_lt h.isLt) π).2⟩
    rw [stageOneOnePMF_def]
    exact ((measureReal_mono hsub (measure_ne_top _ _)).trans hH_prob).trans hhalf
  · have hprod1 : H * Fintype.card S * Fintype.card A = 1 := by
      have hpos : 1 ≤ H * Fintype.card S * Fintype.card A :=
        Nat.mul_pos (Nat.mul_pos hH hS) hA
      omega
    have hHS1 : H * Fintype.card S = 1 := Nat.eq_one_of_mul_eq_one_right hprod1
    have hH1 : H = 1 := Nat.eq_one_of_mul_eq_one_right hHS1
    have hS1 : Fintype.card S = 1 := Nat.eq_one_of_mul_eq_one_left hHS1
    have hA1 : Fintype.card A = 1 := Nat.eq_one_of_mul_eq_one_left hprod1
    let _ : Subsingleton S := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    let _ : Subsingleton A := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    have hHpos : (0 : ℝ) < H := Nat.cast_pos.mpr hH
    have hξ_nn : 0 ≤ ξ := by
      rw [hξ, show (H * Fintype.card S * Fintype.card A : ℝ) = 1 by exact_mod_cast hprod1]
      have hlog_nn : 0 ≤ Real.log ((1 : ℝ) / δ) :=
        Real.log_nonneg ((one_le_div hδ0).mpr hδ1.le)
      positivity
    have hempty : {data : StageOneOneData H N S A | ¬ (
        (∀ (h : Fin H) (π : Fin H → S → A) (s : S) (a : A),
          (1 / 2 : ℝ) * stageOneOneEmpOcc ξ data π h s a - ξ / (4 * (N : ℝ)) ≤
            detOcc P ρ π h s a ∧
          detOcc P ρ π h s a ≤
            2 * stageOneOneEmpOcc ξ data π h s a +
              2 * stageOneOneLowVisitErr P ξ data π h s a + ξ / (4 * (N : ℝ))) ∧
        (∀ (h : Fin H) (π : Fin H → S → A),
          ∑ s : S, ∑ a : A, stageOneOneLowVisitErr P ξ data π h s a ≤
            2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) / (K : ℝ) +
              13 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (H : ℝ) * ξ / (N : ℝ)))} = ∅ := by
      ext data
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      have hlow_zero (h : Fin H) (π : Fin H → S → A) (s : S) (a : A) :
          stageOneOneLowVisitErr P ξ data π h s a = 0 := by
        have hh0 : h.val = 0 := by have := h.isLt; omega
        rw [stageOneOneLowVisitErr_def]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        exfalso; have := (Finset.mem_filter.mp hj).2; omega
      have heq_one (h : Fin H) (π : Fin H → S → A) (s : S) (a : A) :
          stageOneOneEmpOcc ξ data π h s a = 1 ∧ detOcc P ρ π h s a = 1 := by
        have hh0 : h.val = 0 := by have := h.isLt; omega
        obtain rfl : h = ⟨0, hH⟩ := Fin.ext hh0
        have hinit : initEmpStateDist data.1 s = 1 := by
          rw [initEmpStateDist_apply]
          have hcnt : (Finset.univ.filter fun n : Fin N ↦ data.1 n = s) = Finset.univ := by
            ext n; simp [Subsingleton.elim (data.1 n) s]
          rw [hcnt, Finset.card_univ, Fintype.card_fin, div_self hNpos.ne']
        have hρ1 : (ρ s).toReal = 1 := by
          have hsum := PMF.sum_toReal_eq_one ρ
          rwa [Fintype.sum_subsingleton _ s] at hsum
        have h0eq : Fin.castSucc (⟨0, hH⟩ : Fin H) = 0 := Fin.ext rfl
        constructor
        · rw [stageOneOneEmpOcc_apply, empOcc_apply,
            ite_eq_left_iff.mpr fun h ↦ absurd (Subsingleton.elim _ _) h,
            h0eq, empStateOcc_zero, hinit]
        · rw [detOcc_apply,
            ite_eq_left_iff.mpr fun h ↦ absurd (Subsingleton.elim _ _) h,
            h0eq, detStateOcc_zero, hρ1]
      refine ⟨fun h π s a ↦ ?_, fun h π ↦ ?_⟩
      · obtain ⟨hemp, hdet⟩ := heq_one h π s a
        rw [hemp, hdet, hlow_zero]
        have hξN : 0 ≤ ξ / (4 * (N : ℝ)) := by positivity
        constructor <;> linarith
      · simp_rw [hlow_zero, Finset.sum_const_zero]
        positivity
    rw [hempty, measureReal_empty]
    exact hδ0.le

/-- Stage 1.1 high-probability occupancy estimation lemma (`lemma:occupancy`, `eq:d-error`,
`eq:e-sum-zeta`): for sufficiently large universal constants `c_xi, C_K, C_N`, outside an event of
probability at most `δ` under `stageOneOnePMF`, the empirical occupancies satisfy both the
multiplicative-additive bounds (`eq:d-error`) and the `√(|S| |A| / (H K))` total low-visit error
bound (`eq:e-sum-zeta`) simultaneously across all steps `h` and deterministic policies `π`. -/
theorem lemma_occupancy :
    ∃ c_xi C_K C_N : ℝ, 16 ≤ c_xi ∧ 0 < C_K ∧ 0 < C_N ∧
      ∀ {H K N : ℕ} {S A : Type*} [Fintype S] [Fintype A]
        [DecidableEq S] [DecidableEq A] [Nonempty A]
        [MeasurableSpace S] [MeasurableSingletonClass S]
        [MeasurableSpace A] [MeasurableSingletonClass A]
        (P : Fin H → S → A → PMF S) (ρ : PMF S) {δ : ℝ},
        1 ≤ H → 1 ≤ K → 1 ≤ N → N ≤ K * H →
        0 < δ → δ < 1 →
        C_K * (H : ℝ) * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) ≤ (K : ℝ) →
        C_N * √((H : ℝ) ^ 9 * (Fintype.card S : ℝ) ^ 7 * (Fintype.card A : ℝ) ^ 7 *
            (K : ℝ)) *
          Real.log ((H * Fintype.card S * Fintype.card A : ℝ) / δ) ≤ (N : ℝ) →
        let ξ := c_xi * (H : ℝ) ^ 3 * (Fintype.card S : ℝ) ^ 3 * (Fintype.card A : ℝ) ^ 3 *
          Real.log ((H * Fintype.card S * Fintype.card A : ℝ) / δ)
        ((stageOneOnePMF P ρ K N ξ).toMeasure).real {data | ¬ (
          (∀ (h : Fin H) (π : Fin H → S → A) (s : S) (a : A),
            0 ≤ stageOneOneLowVisitErr P ξ data π h s a ∧
            (1 / 2 : ℝ) * stageOneOneEmpOcc ξ data π h s a - ξ / (4 * (N : ℝ)) ≤
              detOcc P ρ π h s a ∧
            detOcc P ρ π h s a ≤
              2 * stageOneOneEmpOcc ξ data π h s a +
                2 * stageOneOneLowVisitErr P ξ data π h s a + ξ / (4 * (N : ℝ))) ∧
          (∀ (h : Fin H) (π : Fin H → S → A),
            ∑ s : S, ∑ a : A, stageOneOneLowVisitErr P ξ data π h s a ≤
              2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) / (K : ℝ) +
                13 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (H : ℝ) * ξ / (N : ℝ) ∧
            2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) / (K : ℝ) +
                13 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (H : ℝ) * ξ / (N : ℝ) ≤
              √((Fintype.card S : ℝ) * (Fintype.card A : ℝ) / ((H : ℝ) * (K : ℝ)))))} ≤ δ := by
  refine ⟨200000, 16, 26 * 200000, by norm_num, by norm_num, by norm_num, ?_⟩
  intro H K N S A _ _ _ _ _ _ _ _ _ P ρ δ hH hK hN hNKH hδ0 hδ1 hK_lb hN_lb ξ
  have hS_ne : Nonempty S := by
    by_contra h_empty
    let _ : IsEmpty S := not_nonempty_iff.mp h_empty
    have hts := ρ.tsum_coe
    simp at hts
  have hS : 1 ≤ Fintype.card S := Fintype.card_pos
  have hA : 1 ≤ Fintype.card A := Fintype.card_pos
  have hHpos : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hSpos : (0 : ℝ) < Fintype.card S := Nat.cast_pos.mpr hS
  have hApos : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr hA
  set Sr : ℝ := (Fintype.card S : ℝ); set Ar : ℝ := (Fintype.card A : ℝ)
  set Hr : ℝ := (H : ℝ); set Kr : ℝ := (K : ℝ); set Nr : ℝ := (N : ℝ)
  set L₀ : ℝ := Real.log ((H * Fintype.card S * Fintype.card A : ℝ) / δ)
  have h1 : 2 * Sr * Ar / Kr ≤ (1 / 2 : ℝ) * √(Sr * Ar / (Hr * Kr)) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * Sr * Ar / Kr),
      ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2), ← Real.sqrt_mul (by norm_num)]
    refine Real.sqrt_le_sqrt ?_
    calc (2 * Sr * Ar / Kr) ^ 2 = (4 * (Sr * Ar / (Hr * Kr))) * (Hr * Sr * Ar / Kr) := by
          field_simp [hHpos.ne', hKpos.ne']; ring
      _ ≤ (4 * (Sr * Ar / (Hr * Kr))) * (1 / 16 : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_iff₀ hKpos]; linarith
      _ = (1 / 2 : ℝ) ^ 2 * (Sr * Ar / (Hr * Kr)) := by ring
  have h2 : 13 * Sr * Ar * Hr * ξ / Nr ≤ (1 / 2 : ℝ) * √(Sr * Ar / (Hr * Kr)) := by
    have hprod : 13 * Sr * Ar * Hr * ξ =
        (1 / 2 : ℝ) * (26 * 200000 * √(Hr ^ 9 * Sr ^ 7 * Ar ^ 7 * Kr) * L₀) *
          √(Sr * Ar / (Hr * Kr)) := by
      have hsqrt_prod : √(Hr ^ 9 * Sr ^ 7 * Ar ^ 7 * Kr) * √(Sr * Ar / (Hr * Kr)) =
          Hr ^ 4 * Sr ^ 4 * Ar ^ 4 := by
        rw [← Real.sqrt_mul (by positivity)]
        have heq : (Hr ^ 9 * Sr ^ 7 * Ar ^ 7 * Kr) * (Sr * Ar / (Hr * Kr)) =
            (Hr ^ 4 * Sr ^ 4 * Ar ^ 4) ^ 2 := by
          field_simp [hHpos.ne', hKpos.ne']
        rw [heq, Real.sqrt_sq (by positivity)]
      calc 13 * Sr * Ar * Hr * ξ
          = 13 * 200000 * (Hr ^ 4 * Sr ^ 4 * Ar ^ 4) * L₀ := by
            dsimp only [ξ, L₀, Hr, Sr, Ar]; ring
        _ = 13 * 200000 * (√(Hr ^ 9 * Sr ^ 7 * Ar ^ 7 * Kr) * √(Sr * Ar / (Hr * Kr))) * L₀ := by
            rw [hsqrt_prod]
        _ = (1 / 2 : ℝ) * (26 * 200000 * √(Hr ^ 9 * Sr ^ 7 * Ar ^ 7 * Kr) * L₀) *
              √(Sr * Ar / (Hr * Kr)) := by ring
    rw [div_le_iff₀ hNpos, hprod]
    calc (1 / 2 : ℝ) * (26 * 200000 * √(Hr ^ 9 * Sr ^ 7 * Ar ^ 7 * Kr) * L₀) *
            √(Sr * Ar / (Hr * Kr))
        ≤ (1 / 2 : ℝ) * Nr * √(Sr * Ar / (Hr * Kr)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hN_lb (by norm_num)) (Real.sqrt_nonneg _)
      _ = (1 / 2 : ℝ) * √(Sr * Ar / (Hr * Kr)) * Nr := by ring
  have hE_le : 2 * Sr * Ar / Kr + 13 * Sr * Ar * Hr * ξ / Nr ≤ √(Sr * Ar / (Hr * Kr)) := by
    linarith
  have hexp := lemma_occupancy_explicit P ρ (le_refl 200000) hH hK hN hNKH hδ0 hδ1 rfl
  refine (measureReal_mono (fun data hbad ↦ ?_) (measure_ne_top _ _)).trans hexp
  intro ⟨hd, he⟩
  apply hbad
  exact ⟨fun h π s a ↦ ⟨stageOneOneLowVisitErr_nonneg P ξ data π h s a, hd h π s a⟩,
    fun h π ↦ ⟨he h π, hE_le⟩⟩

/-- Active `[Nontrivial]` non-vacuity witness on `S = Fin 2`, `A = Fin 2`, `H = 2` instantiating
both `lemma_occupancy_explicit` (with non-degenerate `P`, `ρ`) and the full sample-complexity
hypotheses of `lemma_occupancy`. -/
theorem exists_nontrivial_occupancyConcentration_witness :
    ∃ (S A : Type) (_ : Fintype S) (_ : Fintype A) (_ : Nontrivial S) (_ : Nontrivial A)
      (_ : DecidableEq S) (_ : DecidableEq A) (_ : Nonempty A)
      (_ : MeasurableSpace S) (_ : MeasurableSingletonClass S)
      (_ : MeasurableSpace A) (_ : MeasurableSingletonClass A)
      (P : Fin 2 → S → A → PMF S) (ρ : PMF S) (K₁ N₁ : ℕ) (c_xi₁ c_xi₂ C_K C_N : ℝ)
      (K₂ N₂ : ℕ),
      let δ : ℝ := 1 / 2
      let L₀ : ℝ := Real.log ((2 * Fintype.card S * Fintype.card A : ℝ) / δ)
      let ξ₁ : ℝ := c_xi₁ * ((2 : ℕ) : ℝ) ^ 3 * (Fintype.card S : ℝ) ^ 3 *
        (Fintype.card A : ℝ) ^ 3 * L₀
      let ξ₂ : ℝ := c_xi₂ * ((2 : ℕ) : ℝ) ^ 3 * (Fintype.card S : ℝ) ^ 3 *
        (Fintype.card A : ℝ) ^ 3 * L₀
      1 ≤ K₁ ∧ 1 ≤ N₁ ∧ N₁ ≤ K₁ * 2 ∧ 200000 ≤ c_xi₁ ∧
      ((stageOneOnePMF P ρ K₁ N₁ ξ₁).toMeasure).real {data | ¬ (
        (∀ (h : Fin 2) (π : Fin 2 → S → A) (s : S) (a : A),
          (1 / 2 : ℝ) * stageOneOneEmpOcc ξ₁ data π h s a - ξ₁ / (4 * (N₁ : ℝ)) ≤
            detOcc P ρ π h s a ∧
          detOcc P ρ π h s a ≤
            2 * stageOneOneEmpOcc ξ₁ data π h s a +
              2 * stageOneOneLowVisitErr P ξ₁ data π h s a + ξ₁ / (4 * (N₁ : ℝ))) ∧
        (∀ (h : Fin 2) (π : Fin 2 → S → A),
          ∑ s : S, ∑ a : A, stageOneOneLowVisitErr P ξ₁ data π h s a ≤
            2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) / (K₁ : ℝ) +
              13 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * ((2 : ℕ) : ℝ) *
                ξ₁ / (N₁ : ℝ)))} ≤ δ ∧
      16 ≤ c_xi₂ ∧ 0 < C_K ∧ 0 < C_N ∧ 1 ≤ K₂ ∧ 1 ≤ N₂ ∧ N₂ ≤ K₂ * 2 ∧
      C_K * ((2 : ℕ) : ℝ) * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) ≤ (K₂ : ℝ) ∧
      C_N * √(((2 : ℕ) : ℝ) ^ 9 * (Fintype.card S : ℝ) ^ 7 *
        (Fintype.card A : ℝ) ^ 7 * (K₂ : ℝ)) * L₀ ≤ (N₂ : ℝ) ∧
      ((stageOneOnePMF P ρ K₂ N₂ ξ₂).toMeasure).real {data | ¬ (
        (∀ (h : Fin 2) (π : Fin 2 → S → A) (s : S) (a : A),
          0 ≤ stageOneOneLowVisitErr P ξ₂ data π h s a ∧
          (1 / 2 : ℝ) * stageOneOneEmpOcc ξ₂ data π h s a - ξ₂ / (4 * (N₂ : ℝ)) ≤
            detOcc P ρ π h s a ∧
          detOcc P ρ π h s a ≤
            2 * stageOneOneEmpOcc ξ₂ data π h s a +
              2 * stageOneOneLowVisitErr P ξ₂ data π h s a + ξ₂ / (4 * (N₂ : ℝ))) ∧
        (∀ (h : Fin 2) (π : Fin 2 → S → A),
          ∑ s : S, ∑ a : A, stageOneOneLowVisitErr P ξ₂ data π h s a ≤
            2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) / (K₂ : ℝ) +
              13 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * ((2 : ℕ) : ℝ) *
                ξ₂ / (N₂ : ℝ) ∧
          2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) / (K₂ : ℝ) +
              13 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * ((2 : ℕ) : ℝ) *
                ξ₂ / (N₂ : ℝ) ≤
            √((Fintype.card S : ℝ) * (Fintype.card A : ℝ) /
              (((2 : ℕ) : ℝ) * (K₂ : ℝ)))))} ≤ δ := by
  let ρ : PMF (Fin 2) := PMF.ofFintype (fun _ ↦ (1 / 2 : ℝ≥0∞)) (by
    simp only [Fin.sum_univ_two, one_div]; norm_num [ENNReal.inv_two_add_inv_two])
  let P : Fin 2 → Fin 2 → Fin 2 → PMF (Fin 2) := fun _ _ a ↦
    PMF.ofFintype (fun s' ↦ ENNReal.ofReal (if s' = a then 3 / 4 else 1 / 4)) (by
      fin_cases a <;> simp only [Fin.sum_univ_two] <;>
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)] <;> norm_num)
  have hprob1 := lemma_occupancy_explicit (H := 2) (K := 100) (N := 200) (S := Fin 2) (A := Fin 2)
    P ρ (δ := 1 / 2) (c_xi := 200000) (le_refl 200000) (by decide) (by decide) (by decide)
    (by decide) (by norm_num) (by norm_num)
    (ξ := (200000 : ℝ) * ((2 : ℕ) : ℝ) ^ 3 * (Fintype.card (Fin 2) : ℝ) ^ 3 *
      (Fintype.card (Fin 2) : ℝ) ^ 3 *
      Real.log ((2 * Fintype.card (Fin 2) * Fintype.card (Fin 2) : ℝ) / (1 / 2 : ℝ)))
    (by simp [Nat.cast_ofNat])
  obtain ⟨c_xi₂, C_K, C_N, hc16, hCK, hCN, hocc⟩ := lemma_occupancy
  let K₂ : ℕ := Nat.ceil (max (C_K * 8) ((C_N * 2 ^ 14) ^ 2)) + 1
  let N₂ : ℕ := 2 * K₂
  have hK2_pos : 1 ≤ K₂ := by omega
  have hN2_pos : 1 ≤ N₂ := by omega
  have hN2_le : N₂ ≤ K₂ * 2 := by omega
  have hK2_ge : C_K * ((2 : ℕ) : ℝ) * (Fintype.card (Fin 2) : ℝ) *
      (Fintype.card (Fin 2) : ℝ) ≤ (K₂ : ℝ) := by
    have h1 : C_K * 8 ≤ max (C_K * 8) ((C_N * 2 ^ 14) ^ 2) := le_max_left _ _
    have h2 : max (C_K * 8) ((C_N * 2 ^ 14) ^ 2) ≤ (K₂ : ℝ) := by
      dsimp only [K₂]; push_cast
      exact (Nat.le_ceil _).trans (by linarith)
    norm_num; linarith
  have hN2_ge : C_N * √(((2 : ℕ) : ℝ) ^ 9 * (Fintype.card (Fin 2) : ℝ) ^ 7 *
      (Fintype.card (Fin 2) : ℝ) ^ 7 * (K₂ : ℝ)) *
      Real.log ((2 * Fintype.card (Fin 2) * Fintype.card (Fin 2) : ℝ) / (1 / 2 : ℝ)) ≤
      (N₂ : ℝ) := by
    have hlog_le : Real.log ((2 * Fintype.card (Fin 2) * Fintype.card (Fin 2) : ℝ) /
        (1 / 2 : ℝ)) ≤ 4 := by
      have harg : (2 * Fintype.card (Fin 2) * Fintype.card (Fin 2) : ℝ) / (1 / 2 : ℝ) =
          (2 : ℝ) ^ 4 := by norm_num
      rw [harg, Real.log_pow]
      have h2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
      norm_num; linarith
    have hsqrt_le : √(((2 : ℕ) : ℝ) ^ 9 * (Fintype.card (Fin 2) : ℝ) ^ 7 *
        (Fintype.card (Fin 2) : ℝ) ^ 7 * (K₂ : ℝ)) ≤ 2 ^ 12 * √(K₂ : ℝ) := by
      have h1 : ((2 : ℕ) : ℝ) ^ 9 * (Fintype.card (Fin 2) : ℝ) ^ 7 *
          (Fintype.card (Fin 2) : ℝ) ^ 7 * (K₂ : ℝ) ≤ (2 ^ 12) ^ 2 * (K₂ : ℝ) := by
        have hK2_nn : (0 : ℝ) ≤ (K₂ : ℝ) := Nat.cast_nonneg K₂
        norm_num; linarith only [hK2_nn]
      exact (Real.sqrt_le_sqrt h1).trans_eq (by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)])
    have hceil : (C_N * 2 ^ 14) ^ 2 ≤ (K₂ : ℝ) := by
      have h1 : (C_N * 2 ^ 14) ^ 2 ≤ max (C_K * 8) ((C_N * 2 ^ 14) ^ 2) := le_max_right _ _
      dsimp only [K₂]; push_cast
      exact h1.trans ((Nat.le_ceil _).trans (by linarith))
    have hsqrt_K : C_N * 2 ^ 14 ≤ √(K₂ : ℝ) := by
      rw [Real.le_sqrt' (by positivity)]; exact hceil
    have hK_le : (C_N * 2 ^ 14) * √(K₂ : ℝ) ≤ (K₂ : ℝ) := by
      calc (C_N * 2 ^ 14) * √(K₂ : ℝ) ≤ √(K₂ : ℝ) * √(K₂ : ℝ) :=
            mul_le_mul_of_nonneg_right hsqrt_K (Real.sqrt_nonneg _)
        _ = (K₂ : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg K₂)
    calc C_N * √(((2 : ℕ) : ℝ) ^ 9 * (Fintype.card (Fin 2) : ℝ) ^ 7 *
            (Fintype.card (Fin 2) : ℝ) ^ 7 * (K₂ : ℝ)) *
          Real.log ((2 * Fintype.card (Fin 2) * Fintype.card (Fin 2) : ℝ) / (1 / 2 : ℝ))
        ≤ C_N * (2 ^ 12 * √(K₂ : ℝ)) * 4 := by
          gcongr
          exact Real.log_nonneg (by norm_num)
      _ = (C_N * 2 ^ 14) * √(K₂ : ℝ) := by ring
      _ ≤ (K₂ : ℝ) := hK_le
      _ ≤ (N₂ : ℝ) := by dsimp only [N₂]; push_cast; linarith
  have hprob2 := hocc (H := 2) (K := K₂) (N := N₂) (S := Fin 2) (A := Fin 2) P ρ (δ := 1 / 2)
    (by decide) hK2_pos hN2_pos hN2_le (by norm_num) (by norm_num) hK2_ge
    (by simpa only [Nat.cast_ofNat] using hN2_ge)
  refine ⟨Fin 2, Fin 2, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, P, ρ, 100, 200, 200000, c_xi₂, C_K, C_N, K₂, N₂,
    by decide, by decide, by decide, le_rfl, hprob1, hc16, hCK, hCN, hK2_pos, hN2_pos, hN2_le,
    hK2_ge, hN2_ge, ?_⟩
  simpa only [Nat.cast_ofNat] using hprob2

end MainTheorems

end Papers.arxiv_2304_07278
