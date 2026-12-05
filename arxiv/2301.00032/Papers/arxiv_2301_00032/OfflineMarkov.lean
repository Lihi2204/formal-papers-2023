module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aolin Xu, Peng Guan, "Bayesian Learning for
   Dynamic Inference", arXiv:2301.00032 (v1), https://arxiv.org/abs/2301.00032. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_00032.OfflineMDP
public import Papers.arxiv_2301_00032.BellmanDefs
public import Papers.arxiv_2301_00032.Blackwell

/-!
# Optimality of Markov Estimators for Offline Dynamic Inference

This module formalizes the backward Markov-replacement reduction for Bayesian offline learning in
dynamic inference from Section 3.1.3 and Appendices D–F of `arXiv:2301.00032v1` (*Bayesian Learning
for Dynamic Inference*, Aolin Xu and Peng Guan):

* **Lemma 4 (`lm:last_round`)**: replacing the last-round estimator of an arbitrary offline
  estimation strategy by a belief-Markov estimator without increasing reduced or inference loss
  (`exists_markov_last_round_offlineReducedLoss_le`,
  `exists_markov_last_round_offlineInferenceLoss_le`).
* **General Markov-suffix replacement & Lemma 5 (`lm:i-1th_round`)**: replacing round `r`'s
  estimator by a belief-Markov estimator whenever all estimators strictly after round `r` are
  already belief-Markov (`exists_markov_replaceAt_offlineReducedLoss_le`), and the explicit
  two-or-more-round `(i - 1)`-th round specialization
  (`exists_markov_prev_round_offlineReducedLoss_le`,
  `exists_markov_prev_round_offlineInferenceLoss_le`).
* **Theorem 2 (`th:Markov_LDI`)**: every offline-learned estimation strategy is dominated by a
  belief-Markov offline-learned estimation strategy, yielding equality of `sInf` and `iInf` risks
  and exact `IsLeast` attainment equivalences for both `offlineReducedLoss` and
  `offlineInferenceLoss` (`exists_markov_offlineReducedLoss_le`,
  `exists_markov_offlineInferenceLoss_le`, `sInf_markov_offlineReducedLoss_eq`,
  `iInf_markov_offlineReducedLoss_eq`, `isLeast_markov_offlineReducedLoss_iff`,
  `sInf_markov_offlineInferenceLoss_eq`, `iInf_markov_offlineInferenceLoss_eq`,
  `isLeast_markov_offlineInferenceLoss_iff`).

## Source correspondence

* `BL_DI_v1.tex`, Section 3.1.3 (`BL_DI_v1.tex:379-461`), Lemma 4 (`lm:last_round`, lines
  380–385), Lemma 5 (`lm:i-1th_round`, lines 403–408), Theorem 2 (`th:Markov_LDI`, lines
  452–455), Appendix D (`appd:lm:last_round`, lines 958–972), Appendix E (`appd:lm:i-1th_round`,
  lines 974–1014), and Appendix F (`appd:th:Markov_LDI`, lines 1016–1020).
-/

public section

noncomputable section

namespace Papers.arxiv_2301_00032

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

/-! ### Markov tail value function and conditional-expectation rollout -/

section TailValueHelpers

variable {W Z X Y YHat : Type*} [MeasurableSpace W] [MeasurableSpace Z]
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace YHat]

/-- Conditional expected tail loss of a Markov offline strategy evaluated backwards from remaining
horizon `r` (`BL_DI_v1.tex`, Section 3.2). -/
def offlineMarkovTailVal (P_YXW : Kernel (X × W) Y) (ℓ : X × Y × YHat → ℝ) :
    ∀ (r : ℕ), (Fin r → Kernel (X × YHat) X) →
      (Fin (r + 1) → ProbabilityMeasure W × X → YHat) → ProbabilityMeasure W → X → ℝ
  | 0, _, φ_rem, π, x => posteriorExpectedLoss P_YXW ℓ π x (φ_rem 0 (π, x))
  | r + 1, K_rem, φ_rem, π, x =>
      posteriorExpectedLoss P_YXW ℓ π x (φ_rem 0 (π, x)) +
        ∫ x', offlineMarkovTailVal P_YXW ℓ r (Fin.tail K_rem) (Fin.tail φ_rem) π x'
          ∂ K_rem 0 (x, φ_rem 0 (π, x))

lemma measurable_offlineMarkovTailVal (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ) :
    ∀ (r : ℕ) (K_rem : Fin r → Kernel (X × YHat) X) [∀ a, IsMarkovKernel (K_rem a)]
      (φ_rem : Fin (r + 1) → ProbabilityMeasure W × X → YHat),
      (∀ d, Measurable (φ_rem d)) →
      Measurable (fun p : ProbabilityMeasure W × X ↦
        offlineMarkovTailVal P_YXW ℓ r K_rem φ_rem p.1 p.2)
  | 0, _, _, φ_rem, hφ =>
      (measurable_posteriorExpectedLoss P_YXW hℓ).comp
        (measurable_fst.prodMk (measurable_snd.prodMk (hφ 0)))
  | r + 1, K_rem, hK, φ_rem, hφ => by
      have hhead : Measurable (fun p : ProbabilityMeasure W × X ↦
          posteriorExpectedLoss P_YXW ℓ p.1 p.2 (φ_rem 0 p)) :=
        (measurable_posteriorExpectedLoss P_YXW hℓ).comp
          (measurable_fst.prodMk (measurable_snd.prodMk (hφ 0)))
      have _ : ∀ a : Fin r, IsMarkovKernel (Fin.tail K_rem a) := fun a ↦ hK a.succ
      have ih : Measurable (fun p : ProbabilityMeasure W × X ↦
          offlineMarkovTailVal P_YXW ℓ r (Fin.tail K_rem) (Fin.tail φ_rem) p.1 p.2) :=
        measurable_offlineMarkovTailVal P_YXW hℓ r (Fin.tail K_rem) (Fin.tail φ_rem)
          fun d ↦ hφ d.succ
      let κ : Kernel (ProbabilityMeasure W × X) X :=
        (K_rem 0).comap (fun p : ProbabilityMeasure W × X ↦ (p.2, φ_rem 0 p))
          (measurable_snd.prodMk (hφ 0))
      have hF : Measurable (fun q : (ProbabilityMeasure W × X) × X ↦
          offlineMarkovTailVal P_YXW ℓ r (Fin.tail K_rem) (Fin.tail φ_rem) q.1.1 q.2) :=
        ih.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
      exact hhead.add (hF.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable

lemma abs_offlineMarkovTailVal_le (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    {ℓ : X × Y × YHat → ℝ} {M : ℝ} (hM : ∀ q, |ℓ q| ≤ M) (hM0 : 0 ≤ M) :
    ∀ (r : ℕ) (K_rem : Fin r → Kernel (X × YHat) X) [∀ a, IsMarkovKernel (K_rem a)]
      (φ_rem : Fin (r + 1) → ProbabilityMeasure W × X → YHat)
      (π : ProbabilityMeasure W) (x : X),
      |offlineMarkovTailVal P_YXW ℓ r K_rem φ_rem π x| ≤ ((r + 1 : ℕ) : ℝ) * M
  | 0, _, _, φ_rem, π, x => by
      change |posteriorExpectedLoss P_YXW ℓ π x (φ_rem 0 (π, x))| ≤ ((0 + 1 : ℕ) : ℝ) * M
      exact (abs_posteriorExpectedLoss_le P_YXW hM π x (φ_rem 0 (π, x))).trans_eq (by norm_num)
  | r + 1, K_rem, hK, φ_rem, π, x => by
      have _ : ∀ a : Fin r, IsMarkovKernel (Fin.tail K_rem a) := fun a ↦ hK a.succ
      have hhead : |posteriorExpectedLoss P_YXW ℓ π x (φ_rem 0 (π, x))| ≤ M :=
        abs_posteriorExpectedLoss_le P_YXW hM π x (φ_rem 0 (π, x))
      have ih : ∀ x' : X,
          |offlineMarkovTailVal P_YXW ℓ r (Fin.tail K_rem) (Fin.tail φ_rem) π x'| ≤
            ((r + 1 : ℕ) : ℝ) * M :=
        fun x' ↦ abs_offlineMarkovTailVal_le P_YXW hM hM0 r (Fin.tail K_rem) (Fin.tail φ_rem) π x'
      have htail :
          |∫ x', offlineMarkovTailVal P_YXW ℓ r (Fin.tail K_rem) (Fin.tail φ_rem) π x'
              ∂ K_rem 0 (x, φ_rem 0 (π, x))| ≤ ((r + 1 : ℕ) : ℝ) * M := by
        rw [← Real.norm_eq_abs]
        refine (norm_integral_le_of_norm_le_const (C := ((r + 1 : ℕ) : ℝ) * M)
          (Eventually.of_forall fun x' ↦ by rw [Real.norm_eq_abs]; exact ih x')).trans ?_
        simp
      have hsum := (abs_add_le _ _).trans (add_le_add hhead htail)
      refine hsum.trans_eq ?_
      push_cast
      ring

private lemma measurable_offline_roundPosteriorLoss {m n : ℕ}
    (P_W : Measure W) [StandardBorelSpace W] [Nonempty W] [IsProbabilityMeasure P_W]
    (P_ZW : Kernel W (Fin m → Z)) [IsMarkovKernel P_ZW]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ) (j : Fin n) :
    Measurable (fun ω : OfflineSample W Z X Y YHat m n ↦
      posteriorExpectedLoss P_YXW ℓ (offlinePosterior P_W P_ZW (offlineZ ω))
        (offlineX j ω) (offlineYHat j ω)) :=
  (measurable_posteriorExpectedLoss P_YXW hℓ).comp
    (((measurable_offlinePosterior P_W P_ZW).comp measurable_offlineZ).prodMk
      ((measurable_offlineX j).prodMk (measurable_offlineYHat j)))

private lemma integrable_offline_roundPosteriorLoss {m n : ℕ}
    (P_W : Measure W) [StandardBorelSpace W] [Nonempty W] [IsProbabilityMeasure P_W]
    (P_ZW : Kernel W (Fin m → Z)) [IsMarkovKernel P_ZW]
    (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ) (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M)
    (ψ : OfflineStrategy Z X YHat m n)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ a, IsMarkovKernel (K_X a)] (j : Fin n) :
    Integrable (fun ω : OfflineSample W Z X Y YHat m n ↦
      posteriorExpectedLoss P_YXW ℓ (offlinePosterior P_W P_ZW (offlineZ ω))
        (offlineX j ω) (offlineYHat j ω))
      (offlineMeasure P_W P_ZW P_X1 P_YXW ψ K_X) := by
  obtain ⟨M, hM⟩ := hbdd
  refine Integrable.of_bound
    (measurable_offline_roundPosteriorLoss P_W P_ZW P_YXW hℓ j).aestronglyMeasurable M ?_
  exact Eventually.of_forall fun ω ↦ by
    rw [Real.norm_eq_abs]; exact abs_posteriorExpectedLoss_le P_YXW hM _ _ _

private lemma measurable_hist_pair {m : ℕ}
    (P_W : Measure W) [StandardBorelSpace W] [Nonempty W] [IsProbabilityMeasure P_W]
    (P_ZW : Kernel W (Fin m → Z)) [IsMarkovKernel P_ZW] (k : ℕ) :
    Measurable (fun h : (Fin m → Z) × (Fin (k + 1) → X) × (Fin k → YHat) ↦
      (offlinePosterior P_W P_ZW h.1, h.2.1 (Fin.last k))) :=
  ((measurable_offlinePosterior P_W P_ZW).comp measurable_fst).prodMk
    ((measurable_pi_apply (Fin.last k)).comp (measurable_fst.comp measurable_snd))

private lemma ae_eq_roundPosteriorLoss_markov {m n : ℕ}
    (P_W : Measure W) [StandardBorelSpace W] [Nonempty W] [IsProbabilityMeasure P_W]
    (P_ZW : Kernel W (Fin m → Z)) [IsMarkovKernel P_ZW]
    (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ) (ψ : OfflineStrategy Z X YHat m n)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ a, IsMarkovKernel (K_X a)]
    (idx : Fin n) (φ : ProbabilityMeasure W × X → YHat)
    (hφ : ∀ p, ψ.estimator idx p = φ (offlinePosterior P_W P_ZW p.1, p.2.1 (Fin.last idx.1))) :
    (fun ω : OfflineSample W Z X Y YHat m n ↦
        posteriorExpectedLoss P_YXW ℓ (offlinePosterior P_W P_ZW (offlineZ ω))
          (offlineX idx ω) (offlineYHat idx ω)) =ᵐ[
        offlineMeasure P_W P_ZW P_X1 P_YXW ψ K_X]
      fun ω ↦ posteriorExpectedLoss P_YXW ℓ (offlinePosterior P_W P_ZW (offlineZ ω))
        (offlineX idx ω) (φ (offlinePosterior P_W P_ZW (offlineZ ω), offlineX idx ω)) := by
  let Φ : ((Fin m → Z) × (Fin (idx.1 + 1) → X) × (Fin idx.1 → YHat)) × YHat → ℝ :=
    fun q ↦ posteriorExpectedLoss P_YXW ℓ (offlinePosterior P_W P_ZW q.1.1)
      (q.1.2.1 (Fin.last idx.1)) q.2
  have hΦ : Measurable Φ := by
    have hcomp : Φ = (fun p : (ProbabilityMeasure W × X) × YHat ↦
        posteriorExpectedLoss P_YXW ℓ p.1.1 p.1.2 p.2) ∘
        fun q : ((Fin m → Z) × (Fin (idx.1 + 1) → X) × (Fin idx.1 → YHat)) × YHat ↦
          ((offlinePosterior P_W P_ZW q.1.1, q.1.2.1 (Fin.last idx.1)), q.2) := rfl
    rw [hcomp]
    exact ((measurable_posteriorExpectedLoss P_YXW hℓ).comp
        ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).comp
      (((measurable_hist_pair P_W P_ZW idx.1).comp measurable_fst).prodMk measurable_snd)
  filter_upwards [ae_eq_real_of_roundYHat P_W P_ZW P_X1 P_YXW ψ K_X idx hΦ] with ω hω
  have hL : posteriorExpectedLoss P_YXW ℓ (offlinePosterior P_W P_ZW (offlineZ ω))
      (offlineX idx ω) (offlineYHat idx ω) =
      Φ (offlinePreDecisionHist idx ω, offlineYHat idx ω) := by
    simp [Φ]
  rw [hL, hω]
  simp [Φ, hφ]

private lemma integrable_kernel_tailVal {m n : ℕ}
    (P_W : Measure W) [StandardBorelSpace W] [Nonempty W] [IsProbabilityMeasure P_W]
    (P_ZW : Kernel W (Fin m → Z)) [IsMarkovKernel P_ZW]
    (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW] (ψ : OfflineStrategy Z X YHat m n)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ a, IsMarkovKernel (K_X a)]
    (K_step : Kernel (X × YHat) X) [IsMarkovKernel K_step]
    {V : ProbabilityMeasure W → X → ℝ}
    (hV_meas : Measurable (fun p : ProbabilityMeasure W × X ↦ V p.1 p.2))
    {C : ℝ} (hV_bdd : ∀ π x, |V π x| ≤ C)
    {act : OfflineSample W Z X Y YHat m n → YHat} (hact : Measurable act) (idx : Fin n) :
    Integrable (fun ω : OfflineSample W Z X Y YHat m n ↦
      ∫ x', V (offlinePosterior P_W P_ZW (offlineZ ω)) x' ∂ K_step (offlineX idx ω, act ω))
      (offlineMeasure P_W P_ZW P_X1 P_YXW ψ K_X) := by
  let κ : Kernel (OfflineSample W Z X Y YHat m n) X :=
    K_step.comap (fun ω ↦ (offlineX idx ω, act ω)) ((measurable_offlineX idx).prodMk hact)
  have hF : Measurable (fun q : OfflineSample W Z X Y YHat m n × X ↦
      V (offlinePosterior P_W P_ZW (offlineZ q.1)) q.2) :=
    hV_meas.comp (((measurable_offlinePosterior P_W P_ZW).comp
      (measurable_offlineZ.comp measurable_fst)).prodMk measurable_snd)
  refine Integrable.of_bound
    (hF.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable.aestronglyMeasurable
    C (Eventually.of_forall fun ω ↦ ?_)
  refine (norm_integral_le_of_norm_le_const (C := C)
    (Eventually.of_forall fun x' ↦ by rw [Real.norm_eq_abs]; exact hV_bdd _ _)).trans ?_
  simp

private lemma integral_offline_nextObs_eq {m n i : ℕ} (hi : i + 1 < n)
    (P_W : Measure W) [StandardBorelSpace W] [Nonempty W] [IsProbabilityMeasure P_W]
    (P_ZW : Kernel W (Fin m → Z)) [IsMarkovKernel P_ZW]
    (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW] (ψ : OfflineStrategy Z X YHat m n)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ a, IsMarkovKernel (K_X a)]
    {V : ProbabilityMeasure W → X → ℝ}
    (hV_meas : Measurable (fun p : ProbabilityMeasure W × X ↦ V p.1 p.2))
    {C : ℝ} (hV_bdd : ∀ π x, |V π x| ≤ C) :
    ∫ ω, V (offlinePosterior P_W P_ZW (offlineZ ω)) (offlineX ⟨i + 1, hi⟩ ω)
        ∂ offlineMeasure P_W P_ZW P_X1 P_YXW ψ K_X =
      ∫ ω, (∫ x', V (offlinePosterior P_W P_ZW (offlineZ ω)) x'
          ∂ K_X ⟨i, Nat.lt_sub_of_add_lt hi⟩
            (offlineX ⟨i, by omega⟩ ω, offlineYHat ⟨i, by omega⟩ ω))
        ∂ offlineMeasure P_W P_ZW P_X1 P_YXW ψ K_X := by
  let μ := offlineMeasure P_W P_ZW P_X1 P_YXW ψ K_X
  let sa : OfflineSample W Z X Y YHat m n → ProbabilityMeasure W × (X × YHat) :=
    fun ω ↦ (offlinePosterior P_W P_ZW (offlineZ ω),
      (offlineX ⟨i, by omega⟩ ω, offlineYHat ⟨i, by omega⟩ ω))
  have hsa : Measurable sa :=
    ((measurable_offlinePosterior P_W P_ZW).comp measurable_offlineZ).prodMk
      ((measurable_offlineX _).prodMk (measurable_offlineYHat _))
  let κ : Kernel (ProbabilityMeasure W × (X × YHat)) X :=
    (K_X ⟨i, Nat.lt_sub_of_add_lt hi⟩).comap Prod.snd measurable_snd
  have _ : IsProbabilityMeasure (μ.map sa) :=
    (Measure.isProbabilityMeasure_map_iff hsa.aemeasurable).2 inferInstance
  let F : (ProbabilityMeasure W × (X × YHat)) × X → ℝ := fun q ↦ V q.1.1 q.2
  have hF_meas : Measurable F :=
    hV_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hF_int : Integrable F ((μ.map sa) ⊗ₘ κ) :=
    Integrable.of_bound hF_meas.aestronglyMeasurable C
      (Eventually.of_forall fun q ↦ by rw [Real.norm_eq_abs]; exact hV_bdd _ _)
  have hL : ∫ ω, V (offlinePosterior P_W P_ZW (offlineZ ω)) (offlineX ⟨i + 1, hi⟩ ω) ∂ μ =
      ∫ q, F q ∂ ((μ.map sa) ⊗ₘ κ) := by
    rw [compProd_offline_stateAction_nextObs hi P_W P_ZW P_X1 P_YXW ψ K_X,
      integral_map (hsa.prodMk (measurable_offlineX _)).aemeasurable
        hF_meas.aestronglyMeasurable]
  have hκ_int : Measurable (fun p : ProbabilityMeasure W × (X × YHat) ↦
      ∫ x', V p.1 x' ∂ K_X ⟨i, Nat.lt_sub_of_add_lt hi⟩ p.2) :=
    (hF_meas.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable
  rw [hL, Measure.integral_compProd hF_int]
  change ∫ p, (∫ x', V p.1 x' ∂ K_X ⟨i, Nat.lt_sub_of_add_lt hi⟩ p.2) ∂ (μ.map sa) = _
  rw [integral_map hsa.aemeasurable hκ_int.aestronglyMeasurable]

/-- Conditional-expectation rollout formula expressing the tail sum of round posterior losses
in terms of `offlineMarkovTailVal`. -/
theorem integral_offline_tailSum_eq_markovTailVal {m n : ℕ}
    (P_W : Measure W) [StandardBorelSpace W] [Nonempty W] [IsProbabilityMeasure P_W]
    (P_ZW : Kernel W (Fin m → Z)) [IsMarkovKernel P_ZW]
    (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ) (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M)
    (ψ : OfflineStrategy Z X YHat m n)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)] :
    ∀ (r i : ℕ) (hir : i + r < n)
      (K_rem : Fin r → Kernel (X × YHat) X) [∀ a, IsMarkovKernel (K_rem a)]
      (φ_rem : Fin (r + 1) → ProbabilityMeasure W × X → YHat),
      (∀ a : Fin r, K_rem a = K_X ⟨i + a.1, by omega⟩) →
      (∀ d : Fin (r + 1), Measurable (φ_rem d)) →
      (∀ (d : Fin (r + 1)) (j : Fin n), j.1 = i + d.1 →
        ∀ p, ψ.estimator j p = φ_rem d (offlinePosterior P_W P_ZW p.1, p.2.1 (Fin.last j.1))) →
      ∫ ω, (∑ d : Fin (r + 1),
          posteriorExpectedLoss P_YXW ℓ (offlinePosterior P_W P_ZW (offlineZ ω))
            (offlineX ⟨i + d.1, by omega⟩ ω) (offlineYHat ⟨i + d.1, by omega⟩ ω))
        ∂ offlineMeasure P_W P_ZW P_X1 P_YXW ψ K_X =
      ∫ ω, offlineMarkovTailVal P_YXW ℓ r K_rem φ_rem
          (offlinePosterior P_W P_ZW (offlineZ ω)) (offlineX ⟨i, by omega⟩ ω)
        ∂ offlineMeasure P_W P_ZW P_X1 P_YXW ψ K_X
  | 0, i, hir, _, _, φ_rem, _, _, hφ_eq => by
      have hsum : (fun ω : OfflineSample W Z X Y YHat m n ↦ ∑ d : Fin (0 + 1),
          posteriorExpectedLoss P_YXW ℓ (offlinePosterior P_W P_ZW (offlineZ ω))
            (offlineX ⟨i + d.1, by omega⟩ ω) (offlineYHat ⟨i + d.1, by omega⟩ ω)) =
          fun ω ↦ posteriorExpectedLoss P_YXW ℓ (offlinePosterior P_W P_ZW (offlineZ ω))
            (offlineX ⟨i, by omega⟩ ω) (offlineYHat ⟨i, by omega⟩ ω) := by
        funext ω; exact Fin.sum_univ_one (fun d : Fin 1 ↦
          posteriorExpectedLoss P_YXW ℓ (offlinePosterior P_W P_ZW (offlineZ ω))
            (offlineX ⟨i + d.1, by omega⟩ ω) (offlineYHat ⟨i + d.1, by omega⟩ ω))
      rw [hsum]
      exact integral_congr_ae (ae_eq_roundPosteriorLoss_markov P_W P_ZW P_X1 P_YXW hℓ ψ K_X
        ⟨i, by omega⟩ (φ_rem 0) (hφ_eq 0 ⟨i, by omega⟩ rfl))
  | r + 1, i, hir, K_rem, hK_rem, φ_rem, hK_eq, hφ_meas, hφ_eq => by
      let μ := offlineMeasure P_W P_ZW P_X1 P_YXW ψ K_X
      have ⟨M₀, hM₀⟩ := hbdd
      let M := |M₀|
      have hM : ∀ q, |ℓ q| ≤ M := fun q ↦ (hM₀ q).trans (le_abs_self M₀)
      have hM0 : 0 ≤ M := abs_nonneg M₀
      have _ : ∀ a : Fin r, IsMarkovKernel (Fin.tail K_rem a) := fun a ↦ hK_rem a.succ
      let idx : Fin n := ⟨i, by omega⟩
      have hsplit : (fun ω : OfflineSample W Z X Y YHat m n ↦ ∑ d : Fin (r + 2),
          posteriorExpectedLoss P_YXW ℓ (offlinePosterior P_W P_ZW (offlineZ ω))
            (offlineX ⟨i + d.1, by omega⟩ ω) (offlineYHat ⟨i + d.1, by omega⟩ ω)) =
          fun ω ↦
            posteriorExpectedLoss P_YXW ℓ (offlinePosterior P_W P_ZW (offlineZ ω))
              (offlineX idx ω) (offlineYHat idx ω) +
            ∑ d : Fin (r + 1),
              posteriorExpectedLoss P_YXW ℓ (offlinePosterior P_W P_ZW (offlineZ ω))
                (offlineX ⟨(i + 1) + d.1, by omega⟩ ω)
                (offlineYHat ⟨(i + 1) + d.1, by omega⟩ ω) := by
        funext ω
        rw [Fin.sum_univ_succ]
        refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun d _ ↦ ?_)
        rw [show (⟨i + d.succ.1, by omega⟩ : Fin n) = ⟨(i + 1) + d.1, by omega⟩ from
          Fin.ext (by dsimp; omega)]
      have hInt_head := integrable_offline_roundPosteriorLoss P_W P_ZW P_X1 P_YXW hℓ hbdd ψ K_X idx
      have hInt_tail : Integrable (fun ω : OfflineSample W Z X Y YHat m n ↦ ∑ d : Fin (r + 1),
          posteriorExpectedLoss P_YXW ℓ (offlinePosterior P_W P_ZW (offlineZ ω))
            (offlineX ⟨(i + 1) + d.1, by omega⟩ ω)
            (offlineYHat ⟨(i + 1) + d.1, by omega⟩ ω)) μ :=
        integrable_finsetSum _ fun d _ ↦
          integrable_offline_roundPosteriorLoss P_W P_ZW P_X1 P_YXW hℓ hbdd ψ K_X
            ⟨(i + 1) + d.1, by omega⟩
      have hhead_ae := ae_eq_roundPosteriorLoss_markov P_W P_ZW P_X1 P_YXW hℓ ψ K_X
        idx (φ_rem 0) (hφ_eq 0 idx rfl)
      have hih := integral_offline_tailSum_eq_markovTailVal P_W P_ZW P_X1 P_YXW hℓ hbdd ψ K_X
        r (i + 1) (by omega) (Fin.tail K_rem) (Fin.tail φ_rem)
        (fun a ↦ by
          change K_rem a.succ = _
          rw [hK_eq a.succ]
          exact congrArg K_X (Fin.ext (by dsimp; omega)))
        (fun d ↦ hφ_meas d.succ)
        (fun d j hj p ↦ hφ_eq d.succ j (by dsimp at hj ⊢; omega) p)
      let V : ProbabilityMeasure W → X → ℝ :=
        offlineMarkovTailVal P_YXW ℓ r (Fin.tail K_rem) (Fin.tail φ_rem)
      have hV_meas : Measurable (fun p : ProbabilityMeasure W × X ↦ V p.1 p.2) :=
        measurable_offlineMarkovTailVal P_YXW hℓ r (Fin.tail K_rem) (Fin.tail φ_rem)
          (fun d ↦ hφ_meas d.succ)
      have hV_bdd : ∀ π x, |V π x| ≤ ((r + 1 : ℕ) : ℝ) * M :=
        abs_offlineMarkovTailVal_le P_YXW hM hM0 r (Fin.tail K_rem) (Fin.tail φ_rem)
      have hnext := integral_offline_nextObs_eq (by omega : i + 1 < n)
        P_W P_ZW P_X1 P_YXW ψ K_X hV_meas hV_bdd
      have hK0 : K_rem 0 = K_X ⟨i, Nat.lt_sub_of_add_lt (by omega)⟩ := by
        rw [hK_eq 0]; exact congrArg K_X (Fin.ext (by simp))
      have htail_ae : (fun ω : OfflineSample W Z X Y YHat m n ↦
          ∫ x', V (offlinePosterior P_W P_ZW (offlineZ ω)) x'
            ∂ K_X ⟨i, Nat.lt_sub_of_add_lt (by omega)⟩ (offlineX idx ω, offlineYHat idx ω)) =ᵐ[μ]
          fun ω ↦ ∫ x', V (offlinePosterior P_W P_ZW (offlineZ ω)) x'
            ∂ K_rem 0 (offlineX idx ω,
              φ_rem 0 (offlinePosterior P_W P_ZW (offlineZ ω), offlineX idx ω)) := by
        let κ : Kernel
            (((Fin m → Z) × (Fin (idx.1 + 1) → X) × (Fin idx.1 → YHat)) × YHat) X :=
          (K_X ⟨i, Nat.lt_sub_of_add_lt (by omega)⟩).comap
            (fun q ↦ (q.1.2.1 (Fin.last idx.1), q.2))
            (((measurable_pi_apply (Fin.last idx.1)).comp
              (measurable_fst.comp (measurable_snd.comp measurable_fst))).prodMk
              measurable_snd)
        let F :
            (((Fin m → Z) × (Fin (idx.1 + 1) → X) × (Fin idx.1 → YHat)) × YHat) × X → ℝ :=
          fun q ↦ V (offlinePosterior P_W P_ZW q.1.1.1) q.2
        have hF : Measurable F :=
          hV_meas.comp (((measurable_offlinePosterior P_W P_ZW).comp
            (measurable_fst.comp (measurable_fst.comp measurable_fst))).prodMk measurable_snd)
        let Φ : ((Fin m → Z) × (Fin (idx.1 + 1) → X) × (Fin idx.1 → YHat)) × YHat → ℝ :=
          fun q ↦ ∫ x', V (offlinePosterior P_W P_ZW q.1.1) x' ∂ κ q
        have hΦ : Measurable Φ :=
          (hF.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable
        filter_upwards [ae_eq_real_of_roundYHat P_W P_ZW P_X1 P_YXW ψ K_X idx hΦ] with ω hω
        have hL : (∫ x', V (offlinePosterior P_W P_ZW (offlineZ ω)) x'
            ∂ K_X ⟨i, Nat.lt_sub_of_add_lt (by omega)⟩ (offlineX idx ω, offlineYHat idx ω)) =
            Φ (offlinePreDecisionHist idx ω, offlineYHat idx ω) := by
          simp [Φ, κ]
        rw [hL, hω, hK0]
        simp [Φ, κ, hφ_eq 0 idx rfl]
      have hact0 : Measurable (fun ω : OfflineSample W Z X Y YHat m n ↦
          φ_rem 0 (offlinePosterior P_W P_ZW (offlineZ ω), offlineX idx ω)) :=
        (hφ_meas 0).comp
          (((measurable_offlinePosterior P_W P_ZW).comp measurable_offlineZ).prodMk
            (measurable_offlineX idx))
      have hInt_head_m : Integrable (fun ω : OfflineSample W Z X Y YHat m n ↦
          posteriorExpectedLoss P_YXW ℓ (offlinePosterior P_W P_ZW (offlineZ ω)) (offlineX idx ω)
            (φ_rem 0 (offlinePosterior P_W P_ZW (offlineZ ω), offlineX idx ω))) μ :=
        Integrable.of_bound ((measurable_posteriorExpectedLoss P_YXW hℓ).comp
          (((measurable_offlinePosterior P_W P_ZW).comp measurable_offlineZ).prodMk
            ((measurable_offlineX idx).prodMk hact0))).aestronglyMeasurable
          M (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs]; exact abs_posteriorExpectedLoss_le P_YXW hM _ _ _)
      have hInt_tail_m := integrable_kernel_tailVal P_W P_ZW P_X1 P_YXW ψ K_X (K_rem 0)
        hV_meas hV_bdd hact0 idx
      rw [hsplit, integral_add hInt_head hInt_tail, integral_congr_ae hhead_ae, hih, hnext]
      change (∫ ω, posteriorExpectedLoss P_YXW ℓ (offlinePosterior P_W P_ZW (offlineZ ω))
            (offlineX idx ω)
            (φ_rem 0 (offlinePosterior P_W P_ZW (offlineZ ω), offlineX idx ω)) ∂ μ) +
          (∫ ω, ∫ x', V (offlinePosterior P_W P_ZW (offlineZ ω)) x'
            ∂ K_X ⟨i, Nat.lt_sub_of_add_lt (by omega)⟩
              (offlineX idx ω, offlineYHat idx ω) ∂ μ) = _
      rw [integral_congr_ae htail_ae, ← integral_add hInt_head_m hInt_tail_m]
      rfl

end TailValueHelpers

/-! ### Sum decomposition, prefix invariance, and replacement core -/

section ReplacementHelpers

variable {W Z X Y YHat : Type*} [MeasurableSpace W] [MeasurableSpace Z]
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace YHat]

private lemma fin_sum_split_around {n : ℕ} (r : Fin n) (f : Fin n → ℝ) :
    (∑ j : Fin n, f j) =
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < r.1), f j) +
        (f r + ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ r.1 < j.1), f j) := by
  have huniv : (Finset.univ : Finset (Fin n)) =
      Finset.univ.filter (fun j : Fin n ↦ j.1 < r.1) ∪
        Finset.univ.filter (fun j : Fin n ↦ r.1 ≤ j.1) := by
    ext j; simp; omega
  have hdisj : Disjoint (Finset.univ.filter (fun j : Fin n ↦ j.1 < r.1))
      (Finset.univ.filter (fun j : Fin n ↦ r.1 ≤ j.1)) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2; simp at hj1 hj2; omega
  have hge : Finset.univ.filter (fun j : Fin n ↦ r.1 ≤ j.1) =
      insert r (Finset.univ.filter (fun j : Fin n ↦ r.1 < j.1)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  conv_lhs => rw [huniv, Finset.sum_union hdisj, hge, Finset.sum_insert (by simp)]

private lemma fin_sum_filter_gt_eq_tail {n : ℕ} {r : Fin n} (hr : r.1 + 1 < n)
    (f : Fin n → ℝ) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ r.1 < j.1), f j) =
      ∑ d : Fin (n - 1 - (r.1 + 1) + 1), f ⟨(r.1 + 1) + d.1, by omega⟩ := by
  symm
  refine Finset.sum_bij (fun (d : Fin (n - 1 - (r.1 + 1) + 1)) _ ↦
      (⟨(r.1 + 1) + d.1, by omega⟩ : Fin n))
    (fun d _ ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self r.1) (Nat.le_add_right (r.1 + 1) d.1))
    (fun d₁ _ d₂ _ h ↦ Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega))
    (fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨⟨j.1 - (r.1 + 1), by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
    (fun _ _ ↦ rfl)

private lemma integral_offline_prefixSum_eq_of_eq_lt {m n : ℕ}
    (P_W : Measure W) [StandardBorelSpace W] [Nonempty W] [IsProbabilityMeasure P_W]
    (P_ZW : Kernel W (Fin m → Z)) [IsMarkovKernel P_ZW]
    (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ) (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M)
    {ψ₁ ψ₂ : OfflineStrategy Z X YHat m n}
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ a, IsMarkovKernel (K_X a)]
    (r : Fin n) (heq : ∀ k : Fin n, k.1 < r.1 → ψ₁.estimator k = ψ₂.estimator k) :
    ∫ ω, (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < r.1),
        posteriorExpectedLoss P_YXW ℓ (offlinePosterior P_W P_ZW (offlineZ ω))
          (offlineX j ω) (offlineYHat j ω))
      ∂ offlineMeasure P_W P_ZW P_X1 P_YXW ψ₁ K_X =
    ∫ ω, (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < r.1),
        posteriorExpectedLoss P_YXW ℓ (offlinePosterior P_W P_ZW (offlineZ ω))
          (offlineX j ω) (offlineYHat j ω))
      ∂ offlineMeasure P_W P_ZW P_X1 P_YXW ψ₂ K_X := by
  rw [integral_finsetSum _ fun j _ ↦
        integrable_offline_roundPosteriorLoss P_W P_ZW P_X1 P_YXW hℓ hbdd ψ₁ K_X j,
      integral_finsetSum _ fun j _ ↦
        integrable_offline_roundPosteriorLoss P_W P_ZW P_X1 P_YXW hℓ hbdd ψ₂ K_X j]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  let F : (Fin m → Z) × X × YHat → ℝ :=
    fun p ↦ posteriorExpectedLoss P_YXW ℓ (offlinePosterior P_W P_ZW p.1) p.2.1 p.2.2
  have hF : Measurable F :=
    (measurable_posteriorExpectedLoss P_YXW hℓ).comp
      (((measurable_offlinePosterior P_W P_ZW).comp measurable_fst).prodMk measurable_snd)
  have hmap_proj : Measurable (fun ω : OfflineSample W Z X Y YHat m n ↦
      (offlineZ ω, offlineX j ω, offlineYHat j ω)) :=
    measurable_offlineZ.prodMk ((measurable_offlineX j).prodMk (measurable_offlineYHat j))
  have hL : ∀ ψ : OfflineStrategy Z X YHat m n,
      ∫ ω, posteriorExpectedLoss P_YXW ℓ (offlinePosterior P_W P_ZW (offlineZ ω))
          (offlineX j ω) (offlineYHat j ω)
        ∂ offlineMeasure P_W P_ZW P_X1 P_YXW ψ K_X =
        ∫ p, F p ∂ ((offlineMeasure P_W P_ZW P_X1 P_YXW ψ K_X).map
          (fun ω ↦ (offlineZ ω, offlineX j ω, offlineYHat j ω))) := fun ψ ↦ by
    rw [integral_map hmap_proj.aemeasurable hF.aestronglyMeasurable]
  rw [hL ψ₁, hL ψ₂, map_offline_roundTuple_eq_of_eq_lt P_W P_ZW P_X1 P_YXW K_X hj heq]

private lemma offlineReducedLoss_split_around {m n : ℕ}
    (P_W : Measure W) [StandardBorelSpace W] [Nonempty W] [IsProbabilityMeasure P_W]
    (P_ZW : Kernel W (Fin m → Z)) [IsMarkovKernel P_ZW]
    (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ) (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M)
    (ψ : OfflineStrategy Z X YHat m n)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ a, IsMarkovKernel (K_X a)] (r : Fin n) :
    offlineReducedLoss P_W P_ZW P_X1 P_YXW ℓ ψ K_X =
      (∫ ω, (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < r.1),
          posteriorExpectedLoss P_YXW ℓ (offlinePosterior P_W P_ZW (offlineZ ω))
            (offlineX j ω) (offlineYHat j ω))
        ∂ offlineMeasure P_W P_ZW P_X1 P_YXW ψ K_X) +
      (∫ ω, (posteriorExpectedLoss P_YXW ℓ (offlinePosterior P_W P_ZW (offlineZ ω))
            (offlineX r ω) (offlineYHat r ω) +
          ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ r.1 < j.1),
            posteriorExpectedLoss P_YXW ℓ (offlinePosterior P_W P_ZW (offlineZ ω))
              (offlineX j ω) (offlineYHat j ω))
        ∂ offlineMeasure P_W P_ZW P_X1 P_YXW ψ K_X) := by
  rw [offlineReducedLoss_def]
  simp_rw [fin_sum_split_around r]
  refine integral_add ?_ ?_
  · exact integrable_finsetSum _ fun j _ ↦
      integrable_offline_roundPosteriorLoss P_W P_ZW P_X1 P_YXW hℓ hbdd ψ K_X j
  · exact (integrable_offline_roundPosteriorLoss P_W P_ZW P_X1 P_YXW hℓ hbdd ψ K_X r).add
      (integrable_finsetSum _ fun j _ ↦
        integrable_offline_roundPosteriorLoss P_W P_ZW P_X1 P_YXW hℓ hbdd ψ K_X j)

private lemma exists_markov_replaceAt_of_obj {m n : ℕ}
    [StandardBorelSpace YHat] [Nonempty YHat]
    (P_W : Measure W) [StandardBorelSpace W] [Nonempty W] [IsProbabilityMeasure P_W]
    (P_ZW : Kernel W (Fin m → Z)) [IsMarkovKernel P_ZW]
    (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ) (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M)
    (ψ : OfflineStrategy Z X YHat m n)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ a, IsMarkovKernel (K_X a)] (r : Fin n)
    (G : (ProbabilityMeasure W × X) × YHat → ℝ) (hG_meas : Measurable G)
    (hG_bdd : ∃ C : ℝ, ∀ q, |G q| ≤ C)
    (hobj : ∀ ψ₁ : OfflineStrategy Z X YHat m n,
      (∀ j : Fin n, r.1 < j.1 → ψ₁.estimator j = ψ.estimator j) →
      (∫ ω, (posteriorExpectedLoss P_YXW ℓ (offlinePosterior P_W P_ZW (offlineZ ω))
              (offlineX r ω) (offlineYHat r ω) +
            ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ r.1 < j.1),
              posteriorExpectedLoss P_YXW ℓ (offlinePosterior P_W P_ZW (offlineZ ω))
                (offlineX j ω) (offlineYHat j ω))
          ∂ offlineMeasure P_W P_ZW P_X1 P_YXW ψ₁ K_X) =
        ∫ ω, G ((offlinePosterior P_W P_ZW (offlinePreDecisionHist r ω).1,
            (offlinePreDecisionHist r ω).2.1 (Fin.last r.1)),
            ψ₁.estimator r (offlinePreDecisionHist r ω))
          ∂ offlineMeasure P_W P_ZW P_X1 P_YXW ψ₁ K_X) :
    ∃ (φ : ProbabilityMeasure W × X → YHat) (hφ : Measurable φ),
      offlineReducedLoss P_W P_ZW P_X1 P_YXW ℓ
          (ψ.replaceAtMarkov P_W P_ZW r φ hφ) K_X ≤
        offlineReducedLoss P_W P_ZW P_X1 P_YXW ℓ ψ K_X := by
  let f : ((Fin m → Z) × (Fin (r.1 + 1) → X) × (Fin r.1 → YHat)) →
      ProbabilityMeasure W × X :=
    fun h ↦ (offlinePosterior P_W P_ZW h.1, h.2.1 (Fin.last r.1))
  have hf : Measurable f := measurable_hist_pair P_W P_ZW r.1
  obtain ⟨φ, hφ, -, hle⟩ := exists_measurable_comp_expectation_le_of_bdd
    (offlineMeasure P_W P_ZW P_X1 P_YXW ψ K_X) (measurable_offlinePreDecisionHist r) hf
    (ψ.measurable_estimator r) hG_meas hG_bdd
  refine ⟨φ, hφ, ?_⟩
  let ψ' := ψ.replaceAtMarkov P_W P_ZW r φ hφ
  have hpre_eq : ∀ j : Fin n, j.1 < r.1 → ψ'.estimator j = ψ.estimator j :=
    fun j hj ↦ OfflineStrategy.replaceAtMarkov_estimator_ne P_W P_ZW ψ
      (fun h ↦ absurd (congr_arg Fin.val h) (Nat.ne_of_lt hj)) φ hφ
  have hpost_eq : ∀ j : Fin n, r.1 < j.1 → ψ'.estimator j = ψ.estimator j :=
    fun j hj ↦ OfflineStrategy.replaceAtMarkov_estimator_ne P_W P_ZW ψ
      (fun h ↦ absurd (congr_arg Fin.val h) (Nat.ne_of_gt hj)) φ hφ
  have hpref_int := integral_offline_prefixSum_eq_of_eq_lt P_W P_ZW P_X1 P_YXW hℓ hbdd K_X r hpre_eq
  have hmap_hist := map_offlinePreDecisionHist_eq_of_eq_lt P_W P_ZW P_X1 P_YXW K_X r hpre_eq
  have hcomp_eq :
      ∫ ω, G (f (offlinePreDecisionHist r ω), ψ'.estimator r (offlinePreDecisionHist r ω))
          ∂ offlineMeasure P_W P_ZW P_X1 P_YXW ψ' K_X =
        ∫ ω, G (f (offlinePreDecisionHist r ω), φ (f (offlinePreDecisionHist r ω)))
          ∂ offlineMeasure P_W P_ZW P_X1 P_YXW ψ K_X := by
    have hm1 : Measurable (fun h ↦ G (f h, φ (f h))) := hG_meas.comp (hf.prodMk (hφ.comp hf))
    have hψ'_r : (fun ω : OfflineSample W Z X Y YHat m n ↦
        G (f (offlinePreDecisionHist r ω), ψ'.estimator r (offlinePreDecisionHist r ω))) =
        fun ω ↦ G (f (offlinePreDecisionHist r ω), φ (f (offlinePreDecisionHist r ω))) := by
      funext ω; simp [ψ', f]
    rw [hψ'_r, ← integral_map (measurable_offlinePreDecisionHist r).aemeasurable
        hm1.aestronglyMeasurable,
      hmap_hist,
      integral_map (measurable_offlinePreDecisionHist r).aemeasurable hm1.aestronglyMeasurable]
  rw [offlineReducedLoss_split_around P_W P_ZW P_X1 P_YXW hℓ hbdd ψ' K_X r,
    offlineReducedLoss_split_around P_W P_ZW P_X1 P_YXW hℓ hbdd ψ K_X r,
    hpref_int, hobj ψ' hpost_eq, hobj ψ (fun _ _ ↦ rfl), hcomp_eq]
  exact add_le_add le_rfl hle

end ReplacementHelpers

/-! ### Lemmas 4 & 5: Backward Markov replacement in offline dynamic inference -/

section OfflineMarkovReplacement

variable {W Z X Y YHat : Type*} [MeasurableSpace W] [MeasurableSpace Z]
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace YHat]

/-- General Markov-suffix replacement step (`BL_DI_v1.tex`, Section 3.1.3 & Appendices D–E):
given an offline strategy `ψ` whose estimators on all rounds strictly after `r` are already
belief-Markov, replacing round `r`'s estimator by a suitable measurable belief-Markov estimator
`φ : ProbabilityMeasure W × X → YHat` does not increase `offlineReducedLoss`. -/
theorem exists_markov_replaceAt_offlineReducedLoss_le {m n : ℕ}
    [StandardBorelSpace YHat] [Nonempty YHat]
    (P_W : Measure W) [StandardBorelSpace W] [Nonempty W] [IsProbabilityMeasure P_W]
    (P_ZW : Kernel W (Fin m → Z)) [IsMarkovKernel P_ZW]
    (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ) (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M)
    (ψ : OfflineStrategy Z X YHat m n)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ a, IsMarkovKernel (K_X a)]
    (r : Fin n)
    (hsuffix : ∀ j : Fin n, r.1 < j.1 →
      ∃ φ : ProbabilityMeasure W × X → YHat, Measurable φ ∧
        ∀ p, ψ.estimator j p = φ (offlinePosterior P_W P_ZW p.1, p.2.1 (Fin.last j.1))) :
    ∃ (φ : ProbabilityMeasure W × X → YHat) (hφ : Measurable φ),
      offlineReducedLoss P_W P_ZW P_X1 P_YXW ℓ
          (ψ.replaceAtMarkov P_W P_ZW r φ hφ) K_X ≤
        offlineReducedLoss P_W P_ZW P_X1 P_YXW ℓ ψ K_X := by
  have ⟨M₀, hM₀⟩ := hbdd
  let M := |M₀|
  have hM : ∀ q, |ℓ q| ≤ M := fun q ↦ (hM₀ q).trans (le_abs_self M₀)
  have hM0 : 0 ≤ M := abs_nonneg M₀
  by_cases hlast : r.1 + 1 < n
  · let k : ℕ := n - 1 - (r.1 + 1)
    let K_tail : Fin k → Kernel (X × YHat) X := fun a ↦ K_X ⟨(r.1 + 1) + a.1, by omega⟩
    have hK_tail : ∀ a : Fin k, IsMarkovKernel (K_tail a) := fun a ↦ by
      dsimp [K_tail]; infer_instance
    let φ_rem : Fin (k + 1) → ProbabilityMeasure W × X → YHat := fun d ↦
      Classical.choose (hsuffix ⟨(r.1 + 1) + d.1, by omega⟩ (by dsimp; omega))
    have hφ_rem_meas : ∀ d : Fin (k + 1), Measurable (φ_rem d) := fun d ↦
      (Classical.choose_spec
        (hsuffix ⟨(r.1 + 1) + d.1, by omega⟩ (by dsimp; omega))).1
    have hφ_rem_eq : ∀ (d : Fin (k + 1)) (j : Fin n), j.1 = (r.1 + 1) + d.1 →
        ∀ p, ψ.estimator j p = φ_rem d (offlinePosterior P_W P_ZW p.1, p.2.1 (Fin.last j.1)) :=
      fun d ⟨jv, hjn⟩ hj p ↦ by
        dsimp at hj; subst hj
        exact (Classical.choose_spec
          (hsuffix ⟨(r.1 + 1) + d.1, by omega⟩ (by dsimp; omega))).2 p
    let V : ProbabilityMeasure W → X → ℝ := offlineMarkovTailVal P_YXW ℓ k K_tail φ_rem
    have hV_meas : Measurable (fun p : ProbabilityMeasure W × X ↦ V p.1 p.2) :=
      measurable_offlineMarkovTailVal P_YXW hℓ k K_tail φ_rem hφ_rem_meas
    have hV_bdd : ∀ π x, |V π x| ≤ ((k + 1 : ℕ) : ℝ) * M :=
      abs_offlineMarkovTailVal_le P_YXW hM hM0 k K_tail φ_rem
    let G : (ProbabilityMeasure W × X) × YHat → ℝ := fun q ↦
      posteriorExpectedLoss P_YXW ℓ q.1.1 q.1.2 q.2 +
        ∫ x', V q.1.1 x' ∂ K_X ⟨r.1, Nat.lt_sub_of_add_lt hlast⟩ (q.1.2, q.2)
    have hG_meas : Measurable G := by
      have h1 : Measurable (fun q : (ProbabilityMeasure W × X) × YHat ↦
          posteriorExpectedLoss P_YXW ℓ q.1.1 q.1.2 q.2) :=
        (measurable_posteriorExpectedLoss P_YXW hℓ).comp
          ((measurable_fst.comp measurable_fst).prodMk
            ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      let κ : Kernel ((ProbabilityMeasure W × X) × YHat) X :=
        (K_X ⟨r.1, Nat.lt_sub_of_add_lt hlast⟩).comap
          (fun q : (ProbabilityMeasure W × X) × YHat ↦ (q.1.2, q.2))
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
      have hF : Measurable (fun q : ((ProbabilityMeasure W × X) × YHat) × X ↦ V q.1.1.1 q.2) :=
        hV_meas.comp ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
          measurable_snd)
      exact h1.add (hF.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable
    have hG_bdd : ∃ C : ℝ, ∀ q, |G q| ≤ C := by
      refine ⟨M + ((k + 1 : ℕ) : ℝ) * M, fun q ↦ ?_⟩
      have h1 := abs_posteriorExpectedLoss_le P_YXW hM q.1.1 q.1.2 q.2
      have h2 : |∫ x', V q.1.1 x' ∂ K_X ⟨r.1, Nat.lt_sub_of_add_lt hlast⟩ (q.1.2, q.2)| ≤
          ((k + 1 : ℕ) : ℝ) * M := by
        rw [← Real.norm_eq_abs]
        refine (norm_integral_le_of_norm_le_const (C := ((k + 1 : ℕ) : ℝ) * M)
          (Eventually.of_forall fun x' ↦ by rw [Real.norm_eq_abs]; exact hV_bdd _ _)).trans ?_
        simp
      exact (abs_add_le _ _).trans (add_le_add h1 h2)
    refine exists_markov_replaceAt_of_obj P_W P_ZW P_X1 P_YXW hℓ hbdd ψ K_X r G hG_meas hG_bdd
      fun ψ₁ hψ₁ ↦ ?_
    let μ₁ := offlineMeasure P_W P_ZW P_X1 P_YXW ψ₁ K_X
    have hψ₁_tail : ∀ (d : Fin (k + 1)) (j : Fin n), j.1 = (r.1 + 1) + d.1 →
        ∀ p, ψ₁.estimator j p =
          φ_rem d (offlinePosterior P_W P_ZW p.1, p.2.1 (Fin.last j.1)) := fun d j hj p ↦ by
      rw [hψ₁ j (by omega)]
      exact hφ_rem_eq d j hj p
    have hInt_r := integrable_offline_roundPosteriorLoss P_W P_ZW P_X1 P_YXW hℓ hbdd ψ₁ K_X r
    have hInt_sum : Integrable (fun ω : OfflineSample W Z X Y YHat m n ↦
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ r.1 < j.1),
          posteriorExpectedLoss P_YXW ℓ (offlinePosterior P_W P_ZW (offlineZ ω))
            (offlineX j ω) (offlineYHat j ω)) μ₁ :=
      integrable_finsetSum _ fun j _ ↦
        integrable_offline_roundPosteriorLoss P_W P_ZW P_X1 P_YXW hℓ hbdd ψ₁ K_X j
    have htail_eq := integral_offline_tailSum_eq_markovTailVal P_W P_ZW P_X1 P_YXW hℓ hbdd ψ₁ K_X
      k (r.1 + 1) (by omega) K_tail φ_rem (fun _ ↦ rfl) hφ_rem_meas hψ₁_tail
    have hnext := integral_offline_nextObs_eq hlast P_W P_ZW P_X1 P_YXW ψ₁ K_X hV_meas hV_bdd
    have hInt_next := integrable_kernel_tailVal P_W P_ZW P_X1 P_YXW ψ₁ K_X
      (K_X ⟨r.1, Nat.lt_sub_of_add_lt hlast⟩) hV_meas hV_bdd (measurable_offlineYHat r) r
    have hsum_eq : (∫ ω, (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ r.1 < j.1),
          posteriorExpectedLoss P_YXW ℓ (offlinePosterior P_W P_ZW (offlineZ ω))
            (offlineX j ω) (offlineYHat j ω)) ∂ μ₁) =
        ∫ ω, (∫ x', V (offlinePosterior P_W P_ZW (offlineZ ω)) x'
            ∂ K_X ⟨r.1, Nat.lt_sub_of_add_lt hlast⟩ (offlineX r ω, offlineYHat r ω)) ∂ μ₁ := by
      simp_rw [fin_sum_filter_gt_eq_tail hlast]
      exact htail_eq.trans hnext
    rw [integral_add hInt_r hInt_sum, hsum_eq, ← integral_add hInt_r hInt_next]
    let Φ : ((Fin m → Z) × (Fin (r.1 + 1) → X) × (Fin r.1 → YHat)) × YHat → ℝ :=
      fun q ↦ G ((offlinePosterior P_W P_ZW q.1.1, q.1.2.1 (Fin.last r.1)), q.2)
    have hΦ : Measurable Φ :=
      hG_meas.comp (((measurable_hist_pair P_W P_ZW r.1).comp measurable_fst).prodMk measurable_snd)
    refine integral_congr_ae ?_
    filter_upwards [ae_eq_real_of_roundYHat P_W P_ZW P_X1 P_YXW ψ₁ K_X r hΦ] with ω hω
    have hL : posteriorExpectedLoss P_YXW ℓ (offlinePosterior P_W P_ZW (offlineZ ω))
          (offlineX r ω) (offlineYHat r ω) +
        ∫ x', V (offlinePosterior P_W P_ZW (offlineZ ω)) x'
          ∂ K_X ⟨r.1, Nat.lt_sub_of_add_lt hlast⟩ (offlineX r ω, offlineYHat r ω) =
        Φ (offlinePreDecisionHist r ω, offlineYHat r ω) := by
      simp [Φ, G]
    exact hL.trans hω
  · let G : (ProbabilityMeasure W × X) × YHat → ℝ :=
      fun q ↦ posteriorExpectedLoss P_YXW ℓ q.1.1 q.1.2 q.2
    have hG_meas : Measurable G :=
      (measurable_posteriorExpectedLoss P_YXW hℓ).comp
        ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    have hG_bdd : ∃ C : ℝ, ∀ q, |G q| ≤ C :=
      ⟨M, fun q ↦ abs_posteriorExpectedLoss_le P_YXW hM _ _ _⟩
    refine exists_markov_replaceAt_of_obj P_W P_ZW P_X1 P_YXW hℓ hbdd ψ K_X r G hG_meas hG_bdd
      fun ψ₁ _ ↦ ?_
    have hempty : Finset.univ.filter (fun j : Fin n ↦ r.1 < j.1) = ∅ := by
      ext j; simp; omega
    simp only [hempty, Finset.sum_empty, add_zero]
    let Φ : ((Fin m → Z) × (Fin (r.1 + 1) → X) × (Fin r.1 → YHat)) × YHat → ℝ :=
      fun q ↦ G ((offlinePosterior P_W P_ZW q.1.1, q.1.2.1 (Fin.last r.1)), q.2)
    have hΦ : Measurable Φ :=
      hG_meas.comp (((measurable_hist_pair P_W P_ZW r.1).comp measurable_fst).prodMk measurable_snd)
    refine integral_congr_ae ?_
    filter_upwards [ae_eq_real_of_roundYHat P_W P_ZW P_X1 P_YXW ψ₁ K_X r hΦ] with ω hω
    have hL : posteriorExpectedLoss P_YXW ℓ (offlinePosterior P_W P_ZW (offlineZ ω))
        (offlineX r ω) (offlineYHat r ω) = Φ (offlinePreDecisionHist r ω, offlineYHat r ω) := by
      simp [Φ, G]
    exact hL.trans hω

/-- **Lemma 4 (`lm:last_round`, reduced-loss form)**: for any $n \ge 1$ and any offline
estimation strategy $\psi_m^n$, the final estimator $\psi_{m,n}$ can be replaced by a measurable
belief-Markov estimator $\bar\psi_{m,n} : \Delta \times \mathsf{X} \to \widehat{\mathsf{Y}}$
without increasing `offlineReducedLoss`. -/
theorem exists_markov_last_round_offlineReducedLoss_le {m n : ℕ} (hn : 0 < n)
    [StandardBorelSpace YHat] [Nonempty YHat]
    (P_W : Measure W) [StandardBorelSpace W] [Nonempty W] [IsProbabilityMeasure P_W]
    (P_ZW : Kernel W (Fin m → Z)) [IsMarkovKernel P_ZW]
    (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ) (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M)
    (ψ : OfflineStrategy Z X YHat m n)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ a, IsMarkovKernel (K_X a)] :
    ∃ (φ : ProbabilityMeasure W × X → YHat) (hφ : Measurable φ),
      offlineReducedLoss P_W P_ZW P_X1 P_YXW ℓ
          (ψ.replaceAtMarkov P_W P_ZW ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ φ hφ) K_X ≤
        offlineReducedLoss P_W P_ZW P_X1 P_YXW ℓ ψ K_X :=
  exists_markov_replaceAt_offlineReducedLoss_le P_W P_ZW P_X1 P_YXW hℓ hbdd ψ K_X
    ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ fun j hj ↦
      absurd hj (by have := j.isLt; dsimp; omega)

/-- **Lemma 4 (`lm:last_round`, original inference-loss form)**: for any $n \ge 1$ and any offline
estimation strategy $\psi_m^n$, the final estimator $\psi_{m,n}$ can be replaced by a measurable
belief-Markov estimator $\bar\psi_{m,n} : \Delta \times \mathsf{X} \to \widehat{\mathsf{Y}}$
without increasing `offlineInferenceLoss`. -/
theorem exists_markov_last_round_offlineInferenceLoss_le {m n : ℕ} (hn : 0 < n)
    [StandardBorelSpace YHat] [Nonempty YHat]
    (P_W : Measure W) [StandardBorelSpace W] [Nonempty W] [IsProbabilityMeasure P_W]
    (P_ZW : Kernel W (Fin m → Z)) [IsMarkovKernel P_ZW]
    (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ) (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M)
    (ψ : OfflineStrategy Z X YHat m n)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ a, IsMarkovKernel (K_X a)] :
    ∃ (φ : ProbabilityMeasure W × X → YHat) (hφ : Measurable φ),
      offlineInferenceLoss P_W P_ZW P_X1 P_YXW ℓ
          (ψ.replaceAtMarkov P_W P_ZW ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ φ hφ) K_X ≤
        offlineInferenceLoss P_W P_ZW P_X1 P_YXW ℓ ψ K_X := by
  simp_rw [offlineInferenceLoss_eq_offlineReducedLoss_of_bdd P_W P_ZW P_X1 P_YXW hℓ hbdd _ K_X]
  exact exists_markov_last_round_offlineReducedLoss_le hn P_W P_ZW P_X1 P_YXW hℓ hbdd ψ K_X

/-- **Lemma 5 (`lm:i-1th_round`, reduced-loss form)**: for any $i \ge 2$, if the round-$i$
estimator of an $i$-round offline estimation strategy is belief-Markov, then the round-$(i - 1)$
estimator can also be replaced by a measurable belief-Markov estimator without increasing
`offlineReducedLoss`. -/
theorem exists_markov_prev_round_offlineReducedLoss_le {m i : ℕ} (hi : 2 ≤ i)
    [StandardBorelSpace YHat] [Nonempty YHat]
    (P_W : Measure W) [StandardBorelSpace W] [Nonempty W] [IsProbabilityMeasure P_W]
    (P_ZW : Kernel W (Fin m → Z)) [IsMarkovKernel P_ZW]
    (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ) (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M)
    (ψ : OfflineStrategy Z X YHat m i)
    (φ_last : ProbabilityMeasure W × X → YHat) (hφ_last : Measurable φ_last)
    (h_last : ∀ p : (Fin m → Z) × (Fin (i - 1 + 1) → X) × (Fin (i - 1) → YHat),
      ψ.estimator ⟨i - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.succ_pos 1) hi) Nat.zero_lt_one⟩
        p = φ_last (offlinePosterior P_W P_ZW p.1, p.2.1 (Fin.last (i - 1))))
    (K_X : Fin (i - 1) → Kernel (X × YHat) X) [∀ a, IsMarkovKernel (K_X a)] :
    ∃ (φ : ProbabilityMeasure W × X → YHat) (hφ : Measurable φ),
      offlineReducedLoss P_W P_ZW P_X1 P_YXW ℓ
          (ψ.replaceAtMarkov P_W P_ZW
            ⟨i - 2, Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.succ_pos 1) hi) (Nat.succ_pos 1)⟩
            φ hφ) K_X ≤
        offlineReducedLoss P_W P_ZW P_X1 P_YXW ℓ ψ K_X := by
  refine exists_markov_replaceAt_offlineReducedLoss_le P_W P_ZW P_X1 P_YXW hℓ hbdd ψ K_X
    ⟨i - 2, Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.succ_pos 1) hi) (Nat.succ_pos 1)⟩
    fun j hj ↦ ?_
  have hj_eq :
      j = ⟨i - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.succ_pos 1) hi) Nat.zero_lt_one⟩ :=
    Fin.ext (by dsimp at hj ⊢; omega)
  subst hj_eq
  exact ⟨φ_last, hφ_last, h_last⟩

/-- **Lemma 5 (`lm:i-1th_round`, original inference-loss form)**: for any $i \ge 2$, if the
round-$i$ estimator of an $i$-round offline estimation strategy is belief-Markov, then the
round-$(i - 1)$ estimator can also be replaced by a measurable belief-Markov estimator without
increasing `offlineInferenceLoss`. -/
theorem exists_markov_prev_round_offlineInferenceLoss_le {m i : ℕ} (hi : 2 ≤ i)
    [StandardBorelSpace YHat] [Nonempty YHat]
    (P_W : Measure W) [StandardBorelSpace W] [Nonempty W] [IsProbabilityMeasure P_W]
    (P_ZW : Kernel W (Fin m → Z)) [IsMarkovKernel P_ZW]
    (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ) (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M)
    (ψ : OfflineStrategy Z X YHat m i)
    (φ_last : ProbabilityMeasure W × X → YHat) (hφ_last : Measurable φ_last)
    (h_last : ∀ p : (Fin m → Z) × (Fin (i - 1 + 1) → X) × (Fin (i - 1) → YHat),
      ψ.estimator ⟨i - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.succ_pos 1) hi) Nat.zero_lt_one⟩
        p = φ_last (offlinePosterior P_W P_ZW p.1, p.2.1 (Fin.last (i - 1))))
    (K_X : Fin (i - 1) → Kernel (X × YHat) X) [∀ a, IsMarkovKernel (K_X a)] :
    ∃ (φ : ProbabilityMeasure W × X → YHat) (hφ : Measurable φ),
      offlineInferenceLoss P_W P_ZW P_X1 P_YXW ℓ
          (ψ.replaceAtMarkov P_W P_ZW
            ⟨i - 2, Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.succ_pos 1) hi) (Nat.succ_pos 1)⟩
            φ hφ) K_X ≤
        offlineInferenceLoss P_W P_ZW P_X1 P_YXW ℓ ψ K_X := by
  simp_rw [offlineInferenceLoss_eq_offlineReducedLoss_of_bdd P_W P_ZW P_X1 P_YXW hℓ hbdd _ K_X]
  exact exists_markov_prev_round_offlineReducedLoss_le hi P_W P_ZW P_X1 P_YXW hℓ hbdd ψ
    φ_last hφ_last h_last K_X

end OfflineMarkovReplacement

/-! ### Theorem 2: Existence, infimum, and attainment equivalence for Markov offline strategies -/

section OfflineMarkovTheorem2

variable {W Z X Y YHat : Type*} [MeasurableSpace W] [MeasurableSpace Z]
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace YHat]

private lemma bddBelow_offlineReducedLoss_range {m n : ℕ}
    (P_W : Measure W) [StandardBorelSpace W] [Nonempty W] [IsProbabilityMeasure P_W]
    (P_ZW : Kernel W (Fin m → Z)) [IsMarkovKernel P_ZW]
    (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    {ℓ : X × Y × YHat → ℝ} (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ a, IsMarkovKernel (K_X a)] :
    BddBelow (Set.range fun ψ : OfflineStrategy Z X YHat m n ↦
      offlineReducedLoss P_W P_ZW P_X1 P_YXW ℓ ψ K_X) := by
  obtain ⟨M₀, hM₀⟩ := hbdd
  let M := |M₀|
  have hM : ∀ q, |ℓ q| ≤ M := fun q ↦ (hM₀ q).trans (le_abs_self M₀)
  refine ⟨-((n : ℝ) * M), ?_⟩
  rintro _ ⟨ψ, rfl⟩
  dsimp only
  rw [offlineReducedLoss_def]
  have hnorm : ‖∫ ω, (∑ i : Fin n,
      posteriorExpectedLoss P_YXW ℓ (offlinePosterior P_W P_ZW (offlineZ ω))
        (offlineX i ω) (offlineYHat i ω))
      ∂ offlineMeasure P_W P_ZW P_X1 P_YXW ψ K_X‖ ≤ (n : ℝ) * M := by
    refine (norm_integral_le_of_norm_le_const (C := (n : ℝ) * M)
      (Eventually.of_forall fun ω ↦ ?_)).trans ?_
    · rw [Real.norm_eq_abs]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun i _ ↦ abs_posteriorExpectedLoss_le P_YXW hM _ _ _).trans ?_
      simp
    · simp
  rw [Real.norm_eq_abs] at hnorm
  exact neg_le_of_abs_le hnorm

private lemma nonempty_markov_offlineReducedLoss_range {m n : ℕ} [Nonempty YHat]
    (P_W : Measure W) [StandardBorelSpace W] [Nonempty W] [IsProbabilityMeasure P_W]
    (P_ZW : Kernel W (Fin m → Z)) [IsMarkovKernel P_ZW]
    (P_X1 : Measure X) (P_YXW : Kernel (X × W) Y) (ℓ : X × Y × YHat → ℝ)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) :
    (Set.range fun ψ_bar : MarkovOfflineStrategy W X YHat n ↦
      offlineReducedLoss P_W P_ZW P_X1 P_YXW ℓ (ψ_bar.toOfflineStrategy P_W P_ZW) K_X).Nonempty :=
  ⟨_, ⟨fun _ _ ↦ Classical.arbitrary YHat, fun _ ↦ measurable_const⟩, rfl⟩

/-- **Theorem 2 (`th:Markov_LDI`, existence, reduced-loss form)**: for any offline-learned
estimation strategy $\psi_m^n$, there exists a belief-Markov offline-learned estimation strategy
$\bar{\psi}_m^n$ whose `offlineReducedLoss` is at most that of $\psi_m^n$. -/
theorem exists_markov_offlineReducedLoss_le {m n : ℕ}
    [StandardBorelSpace YHat] [Nonempty YHat]
    (P_W : Measure W) [StandardBorelSpace W] [Nonempty W] [IsProbabilityMeasure P_W]
    (P_ZW : Kernel W (Fin m → Z)) [IsMarkovKernel P_ZW]
    (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ) (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M)
    (ψ : OfflineStrategy Z X YHat m n)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ a, IsMarkovKernel (K_X a)] :
    ∃ ψ_bar : MarkovOfflineStrategy W X YHat n,
      offlineReducedLoss P_W P_ZW P_X1 P_YXW ℓ (ψ_bar.toOfflineStrategy P_W P_ZW) K_X ≤
        offlineReducedLoss P_W P_ZW P_X1 P_YXW ℓ ψ K_X := by
  have hstep : ∀ s : ℕ, s ≤ n →
      ∃ ψ_s : OfflineStrategy Z X YHat m n,
        (∀ j : Fin n, n - s ≤ j.1 →
          ∃ φ : ProbabilityMeasure W × X → YHat, Measurable φ ∧
            ∀ p, ψ_s.estimator j p =
              φ (offlinePosterior P_W P_ZW p.1, p.2.1 (Fin.last j.1))) ∧
        offlineReducedLoss P_W P_ZW P_X1 P_YXW ℓ ψ_s K_X ≤
          offlineReducedLoss P_W P_ZW P_X1 P_YXW ℓ ψ K_X := by
    intro s hs
    induction s with
    | zero => exact ⟨ψ, fun j hj ↦ absurd hj (by omega), le_rfl⟩
    | succ s ih =>
        obtain ⟨ψ_prev, hprev_markov, hprev_le⟩ := ih (Nat.le_of_succ_le hs)
        let r : Fin n := ⟨n - (s + 1), by omega⟩
        have hsuffix : ∀ j : Fin n, r.1 < j.1 →
            ∃ φ : ProbabilityMeasure W × X → YHat, Measurable φ ∧
              ∀ p, ψ_prev.estimator j p =
                φ (offlinePosterior P_W P_ZW p.1, p.2.1 (Fin.last j.1)) :=
          fun j hj ↦ hprev_markov j (by dsimp [r] at hj; omega)
        obtain ⟨φ, hφ, hle⟩ := exists_markov_replaceAt_offlineReducedLoss_le
          P_W P_ZW P_X1 P_YXW hℓ hbdd ψ_prev K_X r hsuffix
        refine ⟨ψ_prev.replaceAtMarkov P_W P_ZW r φ hφ, fun j hj ↦ ?_, hle.trans hprev_le⟩
        by_cases hjr : j = r
        · subst hjr
          exact ⟨φ, hφ, fun p ↦ OfflineStrategy.replaceAtMarkov_estimator_self
            P_W P_ZW ψ_prev r φ hφ p⟩
        · have hgt : n - s ≤ j.1 := by
            have hne : j.1 ≠ r.1 := fun h ↦ hjr (Fin.ext h)
            dsimp [r] at hne; omega
          rw [OfflineStrategy.replaceAtMarkov_estimator_ne P_W P_ZW ψ_prev hjr φ hφ]
          exact hprev_markov j hgt
  obtain ⟨ψ_all, hall_markov, hall_le⟩ := hstep n le_rfl
  have h0 : ∀ j : Fin n, ∃ φ : ProbabilityMeasure W × X → YHat, Measurable φ ∧
      ∀ p, ψ_all.estimator j p = φ (offlinePosterior P_W P_ZW p.1, p.2.1 (Fin.last j.1)) :=
    fun j ↦ hall_markov j (by simp)
  let ψ_bar : MarkovOfflineStrategy W X YHat n :=
    ⟨fun j ↦ Classical.choose (h0 j), fun j ↦ (Classical.choose_spec (h0 j)).1⟩
  have heq : ψ_bar.toOfflineStrategy P_W P_ZW = ψ_all := by
    ext j p
    simp only [MarkovOfflineStrategy.toOfflineStrategy_estimator, ψ_bar]
    exact ((Classical.choose_spec (h0 j)).2 p).symm
  exact ⟨ψ_bar, heq.symm ▸ hall_le⟩

/-- **Theorem 2 (`th:Markov_LDI`, existence, original inference-loss form)**: for any
offline-learned estimation strategy $\psi_m^n$, there exists a belief-Markov offline-learned
estimation strategy $\bar{\psi}_m^n$ whose `offlineInferenceLoss` is at most that of
$\psi_m^n$. -/
theorem exists_markov_offlineInferenceLoss_le {m n : ℕ}
    [StandardBorelSpace YHat] [Nonempty YHat]
    (P_W : Measure W) [StandardBorelSpace W] [Nonempty W] [IsProbabilityMeasure P_W]
    (P_ZW : Kernel W (Fin m → Z)) [IsMarkovKernel P_ZW]
    (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ) (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M)
    (ψ : OfflineStrategy Z X YHat m n)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ a, IsMarkovKernel (K_X a)] :
    ∃ ψ_bar : MarkovOfflineStrategy W X YHat n,
      offlineInferenceLoss P_W P_ZW P_X1 P_YXW ℓ (ψ_bar.toOfflineStrategy P_W P_ZW) K_X ≤
        offlineInferenceLoss P_W P_ZW P_X1 P_YXW ℓ ψ K_X := by
  simp_rw [offlineInferenceLoss_eq_offlineReducedLoss_of_bdd P_W P_ZW P_X1 P_YXW hℓ hbdd _ K_X]
  exact exists_markov_offlineReducedLoss_le P_W P_ZW P_X1 P_YXW hℓ hbdd ψ K_X

/-- **Theorem 2 (`th:Markov_LDI`, `sInf` equality, reduced-loss form)**: the infimum of
`offlineReducedLoss` over all `OfflineStrategy` strategies equals the infimum over all
`MarkovOfflineStrategy` strategies. -/
theorem sInf_markov_offlineReducedLoss_eq {m n : ℕ}
    [StandardBorelSpace YHat] [Nonempty YHat]
    (P_W : Measure W) [StandardBorelSpace W] [Nonempty W] [IsProbabilityMeasure P_W]
    (P_ZW : Kernel W (Fin m → Z)) [IsMarkovKernel P_ZW]
    (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ) (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ a, IsMarkovKernel (K_X a)] :
    sInf (Set.range fun ψ : OfflineStrategy Z X YHat m n ↦
        offlineReducedLoss P_W P_ZW P_X1 P_YXW ℓ ψ K_X) =
      sInf (Set.range fun ψ_bar : MarkovOfflineStrategy W X YHat n ↦
        offlineReducedLoss P_W P_ZW P_X1 P_YXW ℓ (ψ_bar.toOfflineStrategy P_W P_ZW) K_X) := by
  have hsub :
      (Set.range fun ψ_bar : MarkovOfflineStrategy W X YHat n ↦
          offlineReducedLoss P_W P_ZW P_X1 P_YXW ℓ (ψ_bar.toOfflineStrategy P_W P_ZW) K_X) ⊆
        Set.range fun ψ : OfflineStrategy Z X YHat m n ↦
          offlineReducedLoss P_W P_ZW P_X1 P_YXW ℓ ψ K_X := by
    rintro r ⟨ψ_bar, rfl⟩
    exact ⟨ψ_bar.toOfflineStrategy P_W P_ZW, rfl⟩
  have hbdd_all := bddBelow_offlineReducedLoss_range (Z := Z) P_W P_ZW P_X1 P_YXW hbdd K_X
  have hne_markov := nonempty_markov_offlineReducedLoss_range P_W P_ZW P_X1 P_YXW ℓ K_X
  have hbdd_markov : BddBelow (Set.range fun ψ_bar : MarkovOfflineStrategy W X YHat n ↦
      offlineReducedLoss P_W P_ZW P_X1 P_YXW ℓ (ψ_bar.toOfflineStrategy P_W P_ZW) K_X) :=
    hbdd_all.mono hsub
  refine le_antisymm (csInf_le_csInf hbdd_all hne_markov hsub) ?_
  refine le_csInf (hne_markov.mono hsub) ?_
  rintro r ⟨ψ, rfl⟩
  obtain ⟨ψ_bar, hle⟩ := exists_markov_offlineReducedLoss_le P_W P_ZW P_X1 P_YXW hℓ hbdd ψ K_X
  exact (csInf_le hbdd_markov ⟨ψ_bar, rfl⟩).trans hle

/-- **Theorem 2 (`th:Markov_LDI`, `iInf` equality, reduced-loss form)**: indexed-infimum
equivalence between all `OfflineStrategy` and `MarkovOfflineStrategy` strategies for
`offlineReducedLoss`. -/
theorem iInf_markov_offlineReducedLoss_eq {m n : ℕ}
    [StandardBorelSpace YHat] [Nonempty YHat]
    (P_W : Measure W) [StandardBorelSpace W] [Nonempty W] [IsProbabilityMeasure P_W]
    (P_ZW : Kernel W (Fin m → Z)) [IsMarkovKernel P_ZW]
    (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ) (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ a, IsMarkovKernel (K_X a)] :
    (⨅ ψ : OfflineStrategy Z X YHat m n,
        offlineReducedLoss P_W P_ZW P_X1 P_YXW ℓ ψ K_X) =
      ⨅ ψ_bar : MarkovOfflineStrategy W X YHat n,
        offlineReducedLoss P_W P_ZW P_X1 P_YXW ℓ (ψ_bar.toOfflineStrategy P_W P_ZW) K_X :=
  sInf_markov_offlineReducedLoss_eq P_W P_ZW P_X1 P_YXW hℓ hbdd K_X

/-- **Theorem 2 (`th:Markov_LDI`, `IsLeast` equivalence, reduced-loss form)**: a real value `v`
is the attained minimum of `offlineReducedLoss` over all `OfflineStrategy` strategies if and
only if `v` is the attained minimum over all `MarkovOfflineStrategy` strategies. -/
theorem isLeast_markov_offlineReducedLoss_iff {m n : ℕ}
    [StandardBorelSpace YHat] [Nonempty YHat]
    (P_W : Measure W) [StandardBorelSpace W] [Nonempty W] [IsProbabilityMeasure P_W]
    (P_ZW : Kernel W (Fin m → Z)) [IsMarkovKernel P_ZW]
    (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ) (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ a, IsMarkovKernel (K_X a)] (v : ℝ) :
    IsLeast (Set.range fun ψ : OfflineStrategy Z X YHat m n ↦
        offlineReducedLoss P_W P_ZW P_X1 P_YXW ℓ ψ K_X) v ↔
      IsLeast (Set.range fun ψ_bar : MarkovOfflineStrategy W X YHat n ↦
        offlineReducedLoss P_W P_ZW P_X1 P_YXW ℓ (ψ_bar.toOfflineStrategy P_W P_ZW) K_X) v := by
  have hsub :
      (Set.range fun ψ_bar : MarkovOfflineStrategy W X YHat n ↦
          offlineReducedLoss P_W P_ZW P_X1 P_YXW ℓ (ψ_bar.toOfflineStrategy P_W P_ZW) K_X) ⊆
        Set.range fun ψ : OfflineStrategy Z X YHat m n ↦
          offlineReducedLoss P_W P_ZW P_X1 P_YXW ℓ ψ K_X := by
    rintro r ⟨ψ_bar, rfl⟩
    exact ⟨ψ_bar.toOfflineStrategy P_W P_ZW, rfl⟩
  constructor
  · rintro ⟨⟨ψ, rfl⟩, hmin⟩
    obtain ⟨ψ_bar, hle⟩ := exists_markov_offlineReducedLoss_le P_W P_ZW P_X1 P_YXW hℓ hbdd ψ K_X
    have heq :
        offlineReducedLoss P_W P_ZW P_X1 P_YXW ℓ (ψ_bar.toOfflineStrategy P_W P_ZW) K_X =
          offlineReducedLoss P_W P_ZW P_X1 P_YXW ℓ ψ K_X :=
      le_antisymm hle (hmin (hsub ⟨ψ_bar, rfl⟩))
    exact ⟨⟨ψ_bar, heq⟩, fun r hr ↦ hmin (hsub hr)⟩
  · rintro ⟨hv_mem, hv_lb⟩
    refine ⟨hsub hv_mem, ?_⟩
    rintro r ⟨ψ, rfl⟩
    obtain ⟨ψ_bar, hle⟩ := exists_markov_offlineReducedLoss_le P_W P_ZW P_X1 P_YXW hℓ hbdd ψ K_X
    exact (hv_lb ⟨ψ_bar, rfl⟩).trans hle

/-- **Theorem 2 (`th:Markov_LDI`, `sInf` equality, original inference-loss form)**: the infimum
of `offlineInferenceLoss` over all `OfflineStrategy` strategies equals the infimum over all
`MarkovOfflineStrategy` strategies. -/
theorem sInf_markov_offlineInferenceLoss_eq {m n : ℕ}
    [StandardBorelSpace YHat] [Nonempty YHat]
    (P_W : Measure W) [StandardBorelSpace W] [Nonempty W] [IsProbabilityMeasure P_W]
    (P_ZW : Kernel W (Fin m → Z)) [IsMarkovKernel P_ZW]
    (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ) (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ a, IsMarkovKernel (K_X a)] :
    sInf (Set.range fun ψ : OfflineStrategy Z X YHat m n ↦
        offlineInferenceLoss P_W P_ZW P_X1 P_YXW ℓ ψ K_X) =
      sInf (Set.range fun ψ_bar : MarkovOfflineStrategy W X YHat n ↦
        offlineInferenceLoss P_W P_ZW P_X1 P_YXW ℓ (ψ_bar.toOfflineStrategy P_W P_ZW) K_X) := by
  simp_rw [offlineInferenceLoss_eq_offlineReducedLoss_of_bdd P_W P_ZW P_X1 P_YXW hℓ hbdd _ K_X]
  exact sInf_markov_offlineReducedLoss_eq P_W P_ZW P_X1 P_YXW hℓ hbdd K_X

/-- **Theorem 2 (`th:Markov_LDI`, `iInf` equality, original inference-loss form)**: indexed-infimum
equivalence between all `OfflineStrategy` and `MarkovOfflineStrategy` strategies for
`offlineInferenceLoss`. -/
theorem iInf_markov_offlineInferenceLoss_eq {m n : ℕ}
    [StandardBorelSpace YHat] [Nonempty YHat]
    (P_W : Measure W) [StandardBorelSpace W] [Nonempty W] [IsProbabilityMeasure P_W]
    (P_ZW : Kernel W (Fin m → Z)) [IsMarkovKernel P_ZW]
    (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ) (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ a, IsMarkovKernel (K_X a)] :
    (⨅ ψ : OfflineStrategy Z X YHat m n,
        offlineInferenceLoss P_W P_ZW P_X1 P_YXW ℓ ψ K_X) =
      ⨅ ψ_bar : MarkovOfflineStrategy W X YHat n,
        offlineInferenceLoss P_W P_ZW P_X1 P_YXW ℓ (ψ_bar.toOfflineStrategy P_W P_ZW) K_X :=
  sInf_markov_offlineInferenceLoss_eq P_W P_ZW P_X1 P_YXW hℓ hbdd K_X

/-- **Theorem 2 (`th:Markov_LDI`, `IsLeast` equivalence, original inference-loss form)**: a real
value `v` is the attained minimum of `offlineInferenceLoss` over all `OfflineStrategy`
strategies if and only if `v` is the attained minimum over all `MarkovOfflineStrategy`
strategies. -/
theorem isLeast_markov_offlineInferenceLoss_iff {m n : ℕ}
    [StandardBorelSpace YHat] [Nonempty YHat]
    (P_W : Measure W) [StandardBorelSpace W] [Nonempty W] [IsProbabilityMeasure P_W]
    (P_ZW : Kernel W (Fin m → Z)) [IsMarkovKernel P_ZW]
    (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ) (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ a, IsMarkovKernel (K_X a)] (v : ℝ) :
    IsLeast (Set.range fun ψ : OfflineStrategy Z X YHat m n ↦
        offlineInferenceLoss P_W P_ZW P_X1 P_YXW ℓ ψ K_X) v ↔
      IsLeast (Set.range fun ψ_bar : MarkovOfflineStrategy W X YHat n ↦
        offlineInferenceLoss P_W P_ZW P_X1 P_YXW ℓ (ψ_bar.toOfflineStrategy P_W P_ZW) K_X) v := by
  simp_rw [offlineInferenceLoss_eq_offlineReducedLoss_of_bdd P_W P_ZW P_X1 P_YXW hℓ hbdd _ K_X]
  exact isLeast_markov_offlineReducedLoss_iff P_W P_ZW P_X1 P_YXW hℓ hbdd K_X v

end OfflineMarkovTheorem2

end Papers.arxiv_2301_00032
