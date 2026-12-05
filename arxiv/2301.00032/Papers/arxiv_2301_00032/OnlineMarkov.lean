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

public import Papers.arxiv_2301_00032.OnlineControlledMarkov
public import Papers.arxiv_2301_00032.Blackwell

/-!
# Bayesian Learning for Dynamic Inference: Optimality of Markov Online Strategies

This module formalizes Section 4.1.3 and Appendices K–M of `arXiv:2301.00032v1`
(*Bayesian Learning for Dynamic Inference*, Aolin Xu and Peng Guan): backward Markov replacement
lemmas (Lemma 9 `lm:last_round_on` and Lemma 10 `lm:i-1th_round_on`) and optimality of
belief-Markov online-learned estimation strategies (Theorem 5, `th:Markov_onLDI`).

## Source correspondence

* `BL_DI_v1.tex`, Section 4.1.3 (`lm:last_round_on`, lines 708–713; `lm:i-1th_round_on`, lines
  731–736; `th:Markov_onLDI`, lines 780–783) and Appendices K–M (lines 1122–1185).

## Formalization notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_00032

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

section TailIntegrabilityHelpers

private lemma integrable_of_meas_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hC x)

private lemma abs_integral_markov_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    |∫ x, f x ∂μ| ≤ C := by
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le_const (C := C) (Eventually.of_forall fun x ↦ by
    rw [Real.norm_eq_abs]; exact hC x)).trans (by simp)

end TailIntegrabilityHelpers

/-! ### Lemmas 9 and 10 (`lm:last_round_on`, `lm:i-1th_round_on`): Backward Markov replacement -/

section Lemmas9And10

variable {W X Y YHat : Type*} [MeasurableSpace W] [MeasurableSpace X]
  [MeasurableSpace Y] [MeasurableSpace YHat]

private lemma measurable_posteriorExpectedLoss_comp {α : Type*} [MeasurableSpace α]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW] {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ)
    {f : α → ProbabilityMeasure W} {g : α → X} {h : α → YHat}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    Measurable fun a ↦ posteriorExpectedLoss P_YXW ℓ (f a) (g a) (h a) :=
  (measurable_posteriorExpectedLoss P_YXW hℓ).comp (hf.prodMk (hg.prodMk hh))

/-- Conditional expected tail loss of a Markov online strategy evaluated backwards from remaining
horizon `k` (`BL_DI_v1.tex`, Section 4.2). -/
def onlineMarkovTailVal (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace Y] (ℓ : X × Y × YHat → ℝ) :
    ∀ (k : ℕ), (Fin k → Kernel (X × YHat) X) →
      (Fin (k + 1) → ProbabilityMeasure W × X → YHat) → ProbabilityMeasure W → X → ℝ
  | 0, _, φ_rem, π, x => posteriorExpectedLoss P_YXW ℓ π x (φ_rem 0 (π, x))
  | k + 1, K_rem, φ_rem, π, x =>
      posteriorExpectedLoss P_YXW ℓ π x (φ_rem 0 (π, x)) +
        ∫ s', onlineMarkovTailVal P_YXW ℓ k (Fin.tail K_rem) (Fin.tail φ_rem) s'.1 s'.2
          ∂ onlineBeliefObsKernel P_YXW (K_rem 0) ((π, x), φ_rem 0 (π, x))

lemma measurable_onlineMarkovTailVal (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace Y]
    {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ) :
    ∀ (k : ℕ) (K_rem : Fin k → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_rem j)]
      (φ_rem : Fin (k + 1) → ProbabilityMeasure W × X → YHat) (_ : ∀ j, Measurable (φ_rem j)),
      Measurable (fun p : ProbabilityMeasure W × X ↦
        onlineMarkovTailVal P_YXW ℓ k K_rem φ_rem p.1 p.2)
  | 0, _, _, φ_rem, hφ => (measurable_posteriorExpectedLoss P_YXW hℓ).comp
      (measurable_fst.prodMk (measurable_snd.prodMk (hφ 0)))
  | k + 1, K_rem, hK, φ_rem, hφ => by
      have _ : ∀ j : Fin k, IsMarkovKernel (Fin.tail K_rem j) := fun j ↦ hK j.succ
      have ih := measurable_onlineMarkovTailVal P_YXW hℓ k (Fin.tail K_rem) (Fin.tail φ_rem)
        fun j ↦ hφ j.succ
      let κ : Kernel (ProbabilityMeasure W × X) (ProbabilityMeasure W × X) :=
        (onlineBeliefObsKernel P_YXW (K_rem 0)).comap (fun p ↦ (p, φ_rem 0 p))
          (measurable_id.prodMk (hφ 0))
      exact ((measurable_posteriorExpectedLoss P_YXW hℓ).comp
        (measurable_fst.prodMk (measurable_snd.prodMk (hφ 0)))).add
        ((ih.comp measurable_snd).stronglyMeasurable.integral_kernel_prod_right'
          (κ := κ)).measurable

lemma abs_onlineMarkovTailVal_le (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace Y]
    {ℓ : X × Y × YHat → ℝ} {M : ℝ} (hM : ∀ q, |ℓ q| ≤ M) (hM0 : 0 ≤ M) :
    ∀ (k : ℕ) (K_rem : Fin k → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_rem j)]
      (φ_rem : Fin (k + 1) → ProbabilityMeasure W × X → YHat) (π : ProbabilityMeasure W) (x : X),
      |onlineMarkovTailVal P_YXW ℓ k K_rem φ_rem π x| ≤ ((k + 1 : ℕ) : ℝ) * M
  | 0, _, _, φ_rem, π, x => by
      dsimp [onlineMarkovTailVal]
      simpa using abs_posteriorExpectedLoss_le P_YXW hM π x (φ_rem 0 (π, x))
  | k + 1, K_rem, hK, φ_rem, π, x => by
      have _ : ∀ j : Fin k, IsMarkovKernel (Fin.tail K_rem j) := fun j ↦ hK j.succ
      dsimp [onlineMarkovTailVal]
      have h0 := abs_posteriorExpectedLoss_le P_YXW hM π x (φ_rem 0 (π, x))
      have h1 : |∫ s', onlineMarkovTailVal P_YXW ℓ k (Fin.tail K_rem) (Fin.tail φ_rem) s'.1 s'.2
          ∂ onlineBeliefObsKernel P_YXW (K_rem 0) ((π, x), φ_rem 0 (π, x))| ≤
          ((k + 1 : ℕ) : ℝ) * M :=
        abs_integral_markov_le fun s' ↦
          abs_onlineMarkovTailVal_le P_YXW hM hM0 k _ _ s'.1 s'.2
      refine ((abs_add_le _ _).trans (add_le_add h0 h1)).trans_eq ?_; push_cast; ring

private lemma integrable_online_roundPosteriorLoss
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace Y] {n : ℕ}
    (P_W : Measure W) [IsProbabilityMeasure P_W] (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW] {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ)
    {M : ℝ} (hM : ∀ q, |ℓ q| ≤ M) (ψ : OnlineStrategy X Y YHat n)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)] (j : Fin n) :
    Integrable (fun ω ↦ posteriorExpectedLoss P_YXW ℓ
        (onlinePi P_W P_YXW j ω) (onlineX j ω) (onlineYHat j ω))
      (onlineMeasure P_W P_X1 P_YXW ψ K_X) :=
  integrable_of_meas_abs_le (measurable_posteriorExpectedLoss_comp P_YXW hℓ
    (measurable_onlinePi P_W P_YXW j) (measurable_onlineX j) (measurable_onlineYHat j))
    fun _ ↦ abs_posteriorExpectedLoss_le P_YXW hM _ _ _

private lemma integral_online_nextState_eq {n i : ℕ} (hi : i + 1 < n)
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace X]
    [StandardBorelSpace Y] [StandardBorelSpace YHat]
    (P_W : Measure W) [IsProbabilityMeasure P_W] (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW] (ψ : OnlineStrategy X Y YHat n)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)]
    {v : ProbabilityMeasure W × X → ℝ} (hv_meas : Measurable v) {C : ℝ} (hv_bdd : ∀ s, |v s| ≤ C) :
    let μ := onlineMeasure P_W P_X1 P_YXW ψ K_X
    (∫ ω, v (onlinePi P_W P_YXW ⟨i + 1, hi⟩ ω, onlineX ⟨i + 1, hi⟩ ω) ∂μ) =
      ∫ ω, ∫ s', v s' ∂ onlineBeliefObsKernel P_YXW (K_X ⟨i, Nat.lt_sub_of_add_lt hi⟩)
        ((onlinePi P_W P_YXW ⟨i, by omega⟩ ω, onlineX ⟨i, by omega⟩ ω),
          ψ.estimator ⟨i, by omega⟩ (onlineRoundCondPrefix ⟨i, by omega⟩ ω)) ∂μ := by
  intro μ
  let sa_i : OnlineSample W X Y YHat n → (ProbabilityMeasure W × X) × YHat := fun ω ↦
    ((onlinePi P_W P_YXW ⟨i, by omega⟩ ω, onlineX ⟨i, by omega⟩ ω), onlineYHat ⟨i, by omega⟩ ω)
  have hsa_meas : Measurable sa_i := by fun_prop
  have hnext_meas : Measurable (fun ω : OnlineSample W X Y YHat n ↦
      (onlinePi P_W P_YXW ⟨i + 1, hi⟩ ω, onlineX ⟨i + 1, hi⟩ ω)) := by fun_prop
  have _ : IsProbabilityMeasure (μ.map sa_i) :=
    (Measure.isProbabilityMeasure_map_iff hsa_meas.aemeasurable).mpr inferInstance
  have hv_cp_int : Integrable (fun p : ((ProbabilityMeasure W × X) × YHat) ×
      (ProbabilityMeasure W × X) ↦ v p.2)
      ((μ.map sa_i) ⊗ₘ onlineBeliefObsKernel P_YXW (K_X ⟨i, Nat.lt_sub_of_add_lt hi⟩)) :=
    integrable_of_meas_abs_le (hv_meas.comp measurable_snd) fun p ↦ hv_bdd p.2
  calc
    (∫ ω, v (onlinePi P_W P_YXW ⟨i + 1, hi⟩ ω, onlineX ⟨i + 1, hi⟩ ω) ∂μ)
      = ∫ p, v p.2 ∂ μ.map (fun ω ↦ (sa_i ω,
          (onlinePi P_W P_YXW ⟨i + 1, hi⟩ ω, onlineX ⟨i + 1, hi⟩ ω))) :=
          (integral_map (hsa_meas.prodMk hnext_meas).aemeasurable
            (hv_meas.comp measurable_snd).aestronglyMeasurable).symm
    _ = ∫ p, v p.2 ∂ ((μ.map sa_i) ⊗ₘ
          onlineBeliefObsKernel P_YXW (K_X ⟨i, Nat.lt_sub_of_add_lt hi⟩)) := by
          rw [compProd_online_stateAction_nextState hi P_W P_X1 P_YXW ψ K_X]
    _ = ∫ sa, (∫ s', v s' ∂ onlineBeliefObsKernel P_YXW
          (K_X ⟨i, Nat.lt_sub_of_add_lt hi⟩) sa) ∂ μ.map sa_i := Measure.integral_compProd hv_cp_int
    _ = ∫ ω, (∫ s', v s' ∂ onlineBeliefObsKernel P_YXW
          (K_X ⟨i, Nat.lt_sub_of_add_lt hi⟩) (sa_i ω)) ∂μ :=
          integral_map hsa_meas.aemeasurable
            ((hv_meas.comp measurable_snd).stronglyMeasurable.integral_kernel_prod_right'
              (κ := onlineBeliefObsKernel P_YXW
                (K_X ⟨i, Nat.lt_sub_of_add_lt hi⟩))).aestronglyMeasurable
    _ = _ := by
          refine integral_congr_ae ?_
          filter_upwards [onlineYHat_ae_eq_estimator P_W P_X1 P_YXW ψ K_X ⟨i, by omega⟩] with ω hω
          dsimp [sa_i]; rw [hω, onlineRoundCondPrefix_def]

/-- Conditional-expectation rollout formula expressing the tail sum of round posterior losses
in terms of `onlineMarkovTailVal`. -/
theorem integral_online_tailSum_eq_markovTailVal
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace X]
    [StandardBorelSpace Y] [StandardBorelSpace YHat] {n : ℕ}
    (P_W : Measure W) [IsProbabilityMeasure P_W] (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW] {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ)
    {M : ℝ} (hM : ∀ q, |ℓ q| ≤ M) (hM0 : 0 ≤ M) (ψ : OnlineStrategy X Y YHat n)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)] :
    ∀ (k i : ℕ) (hik : i + (k + 1) ≤ n) (K_rem : Fin k → Kernel (X × YHat) X)
      [∀ d, IsMarkovKernel (K_rem d)] (φ_rem : Fin (k + 1) → ProbabilityMeasure W × X → YHat)
      (_ : ∀ d : Fin (k + 1), Measurable (φ_rem d))
      (_ : ∀ d : Fin k, K_rem d = K_X ⟨i + d.1, by omega⟩)
      (_ : ∀ (d : Fin (k + 1)) (j : Fin n), j.1 = i + d.1 →
        ∀ p, ψ.estimator j p = φ_rem d (onlineBelief P_W P_YXW j.1 p.1, p.2.2)),
      (∫ ω, (∑ d : Fin (k + 1), posteriorExpectedLoss P_YXW ℓ
          (onlinePi P_W P_YXW ⟨i + d.1, by omega⟩ ω)
          (onlineX ⟨i + d.1, by omega⟩ ω) (onlineYHat ⟨i + d.1, by omega⟩ ω))
        ∂ onlineMeasure P_W P_X1 P_YXW ψ K_X) =
      ∫ ω, onlineMarkovTailVal P_YXW ℓ k K_rem φ_rem
          (onlinePi P_W P_YXW ⟨i, by omega⟩ ω) (onlineX ⟨i, by omega⟩ ω)
        ∂ onlineMeasure P_W P_X1 P_YXW ψ K_X
  | 0, i, hik, _, _, φ_rem, _, _, hmatch => by
      refine integral_congr_ae ?_
      filter_upwards [onlineYHat_ae_eq_estimator P_W P_X1 P_YXW ψ K_X ⟨i, by omega⟩] with ω hω
      rw [Fin.sum_univ_one]
      have hi0 : (⟨i + (0 : Fin 1).1, by omega⟩ : Fin n) = ⟨i, by omega⟩ := Fin.ext (by simp)
      simp only [hi0, onlineMarkovTailVal]; rw [hω, hmatch 0 ⟨i, by omega⟩ (by simp)]
      simp [onlinePi_apply]
  | k + 1, i, hik, K_rem, hK_rem, φ_rem, hφ, hK_eq, hmatch => by
      let μ := onlineMeasure P_W P_X1 P_YXW ψ K_X
      have _ : ∀ d : Fin k, IsMarkovKernel (Fin.tail K_rem d) := fun d ↦ hK_rem d.succ
      have hi_lt : i + 1 < n := by omega
      have ih := integral_online_tailSum_eq_markovTailVal P_W P_X1 P_YXW hℓ hM hM0 ψ K_X
        k (i + 1) (by omega) (Fin.tail K_rem) (Fin.tail φ_rem) (fun d ↦ hφ d.succ)
        (fun d ↦ by
          simp only [Fin.tail, hK_eq d.succ]; exact congrArg K_X (Fin.ext (by dsimp; omega)))
        (fun d j hj p ↦ hmatch d.succ j (by dsimp at hj ⊢; omega) p)
      have hsum : ∀ ω : OnlineSample W X Y YHat n,
          (∑ d : Fin (k + 2), posteriorExpectedLoss P_YXW ℓ
            (onlinePi P_W P_YXW ⟨i + d.1, by omega⟩ ω)
            (onlineX ⟨i + d.1, by omega⟩ ω) (onlineYHat ⟨i + d.1, by omega⟩ ω)) =
          posteriorExpectedLoss P_YXW ℓ (onlinePi P_W P_YXW ⟨i, by omega⟩ ω)
            (onlineX ⟨i, by omega⟩ ω) (onlineYHat ⟨i, by omega⟩ ω) +
            ∑ d : Fin (k + 1), posteriorExpectedLoss P_YXW ℓ
              (onlinePi P_W P_YXW ⟨i + 1 + d.1, by omega⟩ ω)
              (onlineX ⟨i + 1 + d.1, by omega⟩ ω) (onlineYHat ⟨i + 1 + d.1, by omega⟩ ω) :=
        fun ω ↦ by
          rw [Fin.sum_univ_succ]
          refine congrArg₂ (· + ·)
            (by have h0 : (⟨i + (0 : Fin (k + 2)).1, by omega⟩ : Fin n) = ⟨i, by omega⟩ :=
                  Fin.ext (by simp)
                rw [h0])
            (Finset.sum_congr rfl fun d _ ↦ by
              have hd : (⟨i + d.succ.1, by omega⟩ : Fin n) = ⟨i + 1 + d.1, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hd])
      have hsplit : (∫ ω, (∑ d : Fin (k + 2), posteriorExpectedLoss P_YXW ℓ
            (onlinePi P_W P_YXW ⟨i + d.1, by omega⟩ ω)
            (onlineX ⟨i + d.1, by omega⟩ ω) (onlineYHat ⟨i + d.1, by omega⟩ ω)) ∂μ) =
          (∫ ω, posteriorExpectedLoss P_YXW ℓ (onlinePi P_W P_YXW ⟨i, by omega⟩ ω)
              (onlineX ⟨i, by omega⟩ ω) (onlineYHat ⟨i, by omega⟩ ω) ∂μ) +
            ∫ ω, (∑ d : Fin (k + 1), posteriorExpectedLoss P_YXW ℓ
              (onlinePi P_W P_YXW ⟨i + 1 + d.1, by omega⟩ ω)
              (onlineX ⟨i + 1 + d.1, by omega⟩ ω)
              (onlineYHat ⟨i + 1 + d.1, by omega⟩ ω)) ∂μ := by
        simp_rw [hsum]
        exact integral_add (integrable_online_roundPosteriorLoss P_W P_X1 P_YXW hℓ hM ψ K_X _)
          (integrable_finsetSum _ fun d _ ↦
            integrable_online_roundPosteriorLoss P_W P_X1 P_YXW hℓ hM ψ K_X _)
      have h0_eq : (∫ ω, posteriorExpectedLoss P_YXW ℓ (onlinePi P_W P_YXW ⟨i, by omega⟩ ω)
            (onlineX ⟨i, by omega⟩ ω) (onlineYHat ⟨i, by omega⟩ ω) ∂μ) =
          ∫ ω, posteriorExpectedLoss P_YXW ℓ (onlinePi P_W P_YXW ⟨i, by omega⟩ ω)
            (onlineX ⟨i, by omega⟩ ω) (φ_rem 0 (onlinePi P_W P_YXW ⟨i, by omega⟩ ω,
              onlineX ⟨i, by omega⟩ ω)) ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [onlineYHat_ae_eq_estimator P_W P_X1 P_YXW ψ K_X ⟨i, by omega⟩] with ω hω
        rw [hω, hmatch 0 ⟨i, by omega⟩ (by simp)]; simp [onlinePi_apply]
      let v : ProbabilityMeasure W × X → ℝ :=
        fun s ↦ onlineMarkovTailVal P_YXW ℓ k (Fin.tail K_rem) (Fin.tail φ_rem) s.1 s.2
      have hv_meas : Measurable v :=
        measurable_onlineMarkovTailVal P_YXW hℓ k (Fin.tail K_rem) (Fin.tail φ_rem)
          fun d ↦ hφ d.succ
      have hv_bdd : ∀ s, |v s| ≤ ((k + 1 : ℕ) : ℝ) * M := fun s ↦
        abs_onlineMarkovTailVal_le P_YXW hM hM0 k (Fin.tail K_rem) (Fin.tail φ_rem) s.1 s.2
      have hK0_eq : K_rem 0 = K_X ⟨i, Nat.lt_sub_of_add_lt hi_lt⟩ := by simpa using hK_eq 0
      have htail_eq : (∫ ω, v (onlinePi P_W P_YXW ⟨i + 1, hi_lt⟩ ω,
            onlineX ⟨i + 1, hi_lt⟩ ω) ∂μ) =
          ∫ ω, ∫ s', v s' ∂ onlineBeliefObsKernel P_YXW (K_rem 0)
            ((onlinePi P_W P_YXW ⟨i, by omega⟩ ω, onlineX ⟨i, by omega⟩ ω),
              φ_rem 0 (onlinePi P_W P_YXW ⟨i, by omega⟩ ω, onlineX ⟨i, by omega⟩ ω)) ∂μ := by
        rw [integral_online_nextState_eq hi_lt P_W P_X1 P_YXW ψ K_X hv_meas hv_bdd, hK0_eq]
        refine integral_congr_ae (Eventually.of_forall fun ω ↦ congr_arg (fun yhat ↦
          ∫ s', v s' ∂ onlineBeliefObsKernel P_YXW (K_X ⟨i, Nat.lt_sub_of_add_lt hi_lt⟩)
            ((onlinePi P_W P_YXW ⟨i, by omega⟩ ω, onlineX ⟨i, by omega⟩ ω), yhat)) ?_)
        rw [hmatch 0 ⟨i, by omega⟩ (by simp)]
        simp only [onlineRoundCondPrefix_fst, onlineRoundCondPrefix_snd_snd, onlinePi_apply]
      have hφ0_m : Measurable (fun ω : OnlineSample W X Y YHat n ↦
          φ_rem 0 (onlinePi P_W P_YXW ⟨i, by omega⟩ ω, onlineX ⟨i, by omega⟩ ω)) :=
        (hφ 0).comp (by fun_prop)
      have h0_int : Integrable (fun ω ↦ posteriorExpectedLoss P_YXW ℓ
          (onlinePi P_W P_YXW ⟨i, by omega⟩ ω) (onlineX ⟨i, by omega⟩ ω)
          (φ_rem 0 (onlinePi P_W P_YXW ⟨i, by omega⟩ ω, onlineX ⟨i, by omega⟩ ω))) μ :=
        integrable_of_meas_abs_le ((measurable_posteriorExpectedLoss P_YXW hℓ).comp
          ((measurable_onlinePi P_W P_YXW _).prodMk ((measurable_onlineX _).prodMk hφ0_m)))
          fun ω ↦ abs_posteriorExpectedLoss_le P_YXW hM _ _ _
      have hm1 : Measurable (fun ω : OnlineSample W X Y YHat n ↦
          ∫ s', v s' ∂ onlineBeliefObsKernel P_YXW (K_rem 0)
            ((onlinePi P_W P_YXW ⟨i, by omega⟩ ω, onlineX ⟨i, by omega⟩ ω),
              φ_rem 0 (onlinePi P_W P_YXW ⟨i, by omega⟩ ω, onlineX ⟨i, by omega⟩ ω))) :=
        ((hv_meas.comp measurable_snd).stronglyMeasurable.integral_kernel_prod_right'
          (κ := onlineBeliefObsKernel P_YXW (K_rem 0))).measurable.comp
          (((measurable_onlinePi P_W P_YXW _).prodMk (measurable_onlineX _)).prodMk hφ0_m)
      have h1_int : Integrable (fun ω ↦ ∫ s', v s' ∂ onlineBeliefObsKernel P_YXW (K_rem 0)
          ((onlinePi P_W P_YXW ⟨i, by omega⟩ ω, onlineX ⟨i, by omega⟩ ω),
            φ_rem 0 (onlinePi P_W P_YXW ⟨i, by omega⟩ ω, onlineX ⟨i, by omega⟩ ω))) μ :=
        integrable_of_meas_abs_le hm1 fun ω ↦ abs_integral_markov_le fun s' ↦ hv_bdd s'
      rw [hsplit, h0_eq, ih, htail_eq, ← integral_add h0_int h1_int]; rfl

private lemma fin_sum_split_around {n : ℕ} (r : Fin n) (f : Fin n → ℝ) :
    (∑ j : Fin n, f j) =
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < r.1), f j) +
        (f r + ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ r.1 < j.1), f j) := by
  have huniv : (Finset.univ : Finset (Fin n)) =
      Finset.univ.filter (fun j : Fin n ↦ j.1 < r.1) ∪
        Finset.univ.filter (fun j : Fin n ↦ r.1 ≤ j.1) := by ext j; simp; omega
  have hdisj : Disjoint (Finset.univ.filter (fun j : Fin n ↦ j.1 < r.1))
      (Finset.univ.filter (fun j : Fin n ↦ r.1 ≤ j.1)) :=
    Finset.disjoint_left.mpr fun j h1 h2 ↦ by simp at h1 h2; omega
  have hge : Finset.univ.filter (fun j : Fin n ↦ r.1 ≤ j.1) =
      insert r (Finset.univ.filter (fun j : Fin n ↦ r.1 < j.1)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  conv_lhs => rw [huniv, Finset.sum_union hdisj, hge, Finset.sum_insert (by simp)]

private lemma integral_online_prefixSum_eq_of_eq_lt
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace Y] {n : ℕ}
    (P_W : Measure W) [IsProbabilityMeasure P_W] (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW] {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ)
    {M : ℝ} (hM : ∀ q, |ℓ q| ≤ M) (ψ₁ ψ₂ : OnlineStrategy X Y YHat n)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)] (r : Fin n)
    (h : ∀ j : Fin n, j.1 < r.1 → ψ₁.estimator j = ψ₂.estimator j) :
    (∫ ω, (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < r.1), posteriorExpectedLoss P_YXW ℓ
        (onlinePi P_W P_YXW j ω) (onlineX j ω) (onlineYHat j ω))
      ∂ onlineMeasure P_W P_X1 P_YXW ψ₁ K_X) =
    ∫ ω, (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < r.1), posteriorExpectedLoss P_YXW ℓ
        (onlinePi P_W P_YXW j ω) (onlineX j ω) (onlineYHat j ω))
      ∂ onlineMeasure P_W P_X1 P_YXW ψ₂ K_X := by
  rw [integral_finsetSum _ fun j _ ↦
        integrable_online_roundPosteriorLoss P_W P_X1 P_YXW hℓ hM ψ₁ K_X j,
      integral_finsetSum _ fun j _ ↦
        integrable_online_roundPosteriorLoss P_W P_X1 P_YXW hℓ hM ψ₂ K_X j]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  let g : ((Fin j.1 → X × Y) × X × YHat) → ℝ :=
    fun t ↦ posteriorExpectedLoss P_YXW ℓ (onlineBelief P_W P_YXW j.1 t.1) t.2.1 t.2.2
  have hg : Measurable g := measurable_posteriorExpectedLoss_comp P_YXW hℓ
    ((measurable_onlineBelief P_W P_YXW j.1).comp measurable_fst)
    (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)
  let tup : OnlineSample W X Y YHat n → (Fin j.1 → X × Y) × X × YHat :=
    fun ω ↦ (onlineZPrefix j ω, onlineX j ω, onlineYHat j ω)
  have htup : Measurable tup := by fun_prop
  have hmap : ∀ ψ : OnlineStrategy X Y YHat n,
      (∫ ω, posteriorExpectedLoss P_YXW ℓ (onlinePi P_W P_YXW j ω)
          (onlineX j ω) (onlineYHat j ω) ∂ onlineMeasure P_W P_X1 P_YXW ψ K_X) =
        ∫ t, g t ∂ (onlineMeasure P_W P_X1 P_YXW ψ K_X).map tup := fun ψ ↦ by
    simpa only [g, tup, onlinePi_apply] using
      (integral_map htup.aemeasurable hg.aestronglyMeasurable).symm
  rw [hmap ψ₁, hmap ψ₂, map_online_roundTuple_eq_of_eq_lt P_W P_X1 P_YXW ψ₁ ψ₂ K_X hj h]

private lemma onlineReducedLoss_split_around
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace Y] {n : ℕ}
    (P_W : Measure W) [IsProbabilityMeasure P_W] (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW] {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ)
    {M : ℝ} (hM : ∀ q, |ℓ q| ≤ M) (ψ : OnlineStrategy X Y YHat n)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)] (r : Fin n) :
    onlineReducedLoss P_W P_X1 P_YXW ℓ ψ K_X =
      (∫ ω, (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < r.1),
          posteriorExpectedLoss P_YXW ℓ (onlinePi P_W P_YXW j ω) (onlineX j ω) (onlineYHat j ω))
        ∂ onlineMeasure P_W P_X1 P_YXW ψ K_X) +
      (∫ ω, (posteriorExpectedLoss P_YXW ℓ (onlinePi P_W P_YXW r ω)
            (onlineX r ω) (onlineYHat r ω) +
          ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ r.1 < j.1),
            posteriorExpectedLoss P_YXW ℓ (onlinePi P_W P_YXW j ω)
              (onlineX j ω) (onlineYHat j ω))
        ∂ onlineMeasure P_W P_X1 P_YXW ψ K_X) := by
  rw [onlineReducedLoss_def]; simp_rw [fin_sum_split_around r]
  refine integral_add (integrable_finsetSum _ fun j _ ↦
      integrable_online_roundPosteriorLoss P_W P_X1 P_YXW hℓ hM ψ K_X j)
    ((integrable_online_roundPosteriorLoss P_W P_X1 P_YXW hℓ hM ψ K_X r).add
      (integrable_finsetSum _ fun j _ ↦
        integrable_online_roundPosteriorLoss P_W P_X1 P_YXW hℓ hM ψ K_X j))

private lemma exists_markov_replaceAt_of_obj
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace Y]
    [StandardBorelSpace YHat] [Nonempty YHat] {n : ℕ}
    (P_W : Measure W) [IsProbabilityMeasure P_W] (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW] {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ)
    {M : ℝ} (hM : ∀ q, |ℓ q| ≤ M) (ψ : OnlineStrategy X Y YHat n)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)] (r : Fin n)
    (G : (ProbabilityMeasure W × X) × YHat → ℝ) (hG : Measurable G)
    (hGbdd : ∃ C : ℝ, ∀ q, |G q| ≤ C)
    (hobj : ∀ ψ₁ : OnlineStrategy X Y YHat n,
      (∀ j : Fin n, r.1 < j.1 → ψ₁.estimator j = ψ.estimator j) →
      (∫ ω, (posteriorExpectedLoss P_YXW ℓ (onlinePi P_W P_YXW r ω)
            (onlineX r ω) (onlineYHat r ω) +
          ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ r.1 < j.1),
            posteriorExpectedLoss P_YXW ℓ (onlinePi P_W P_YXW j ω)
              (onlineX j ω) (onlineYHat j ω))
        ∂ onlineMeasure P_W P_X1 P_YXW ψ₁ K_X) =
      ∫ ω, G ((onlineBelief P_W P_YXW r.1 (onlineRoundCondPrefix r ω).1,
            (onlineRoundCondPrefix r ω).2.2),
          ψ₁.estimator r (onlineRoundCondPrefix r ω))
        ∂ onlineMeasure P_W P_X1 P_YXW ψ₁ K_X) :
    ∃ (φ : ProbabilityMeasure W × X → YHat) (hφ : Measurable φ),
      onlineReducedLoss P_W P_X1 P_YXW ℓ (ψ.replaceAtMarkov P_W P_YXW r φ hφ) K_X ≤
        onlineReducedLoss P_W P_X1 P_YXW ℓ ψ K_X := by
  let f : ((Fin r.1 → X × Y) × (Fin r.1 → YHat) × X) → ProbabilityMeasure W × X :=
    fun h ↦ (onlineBelief P_W P_YXW r.1 h.1, h.2.2)
  have hf : Measurable f := by fun_prop
  obtain ⟨φ, hφ, _, hle⟩ := exists_measurable_comp_expectation_le_of_bdd
    (onlineMeasure P_W P_X1 P_YXW ψ K_X) (measurable_onlineRoundCondPrefix r) hf
    (ψ.measurable_estimator r) hG hGbdd
  refine ⟨φ, hφ, ?_⟩
  let ψ' := ψ.replaceAtMarkov P_W P_YXW r φ hφ
  have hpre : ∀ j : Fin n, j.1 < r.1 → ψ'.estimator j = ψ.estimator j :=
    fun j hj ↦ OnlineStrategy.replaceAtMarkov_estimator_ne P_W P_YXW ψ (Fin.ne_of_lt hj) φ hφ
  have hpost : ∀ j : Fin n, r.1 < j.1 → ψ'.estimator j = ψ.estimator j :=
    fun j hj ↦ OnlineStrategy.replaceAtMarkov_estimator_ne P_W P_YXW ψ (Fin.ne_of_gt hj) φ hφ
  have hcomp_eq :
      (∫ ω, G (f (onlineRoundCondPrefix r ω), ψ'.estimator r (onlineRoundCondPrefix r ω))
          ∂ onlineMeasure P_W P_X1 P_YXW ψ' K_X) =
        ∫ ω, G (f (onlineRoundCondPrefix r ω), φ (f (onlineRoundCondPrefix r ω)))
          ∂ onlineMeasure P_W P_X1 P_YXW ψ K_X := by
    have hm1 : Measurable (fun h ↦ G (f h, φ (f h))) := hG.comp (hf.prodMk (hφ.comp hf))
    have hψ'_r : (fun ω : OnlineSample W X Y YHat n ↦
        G (f (onlineRoundCondPrefix r ω), ψ'.estimator r (onlineRoundCondPrefix r ω))) =
        fun ω : OnlineSample W X Y YHat n ↦
          G (f (onlineRoundCondPrefix r ω), φ (f (onlineRoundCondPrefix r ω))) := by
      funext ω; simp [ψ', f]
    have hrcp : onlineRoundCondPrefix (W := W) (X := X) (Y := Y) (YHat := YHat) r = fun ω ↦
        (onlineZPrefix r ω, fun j : Fin r.1 ↦ onlineYHat ⟨j.1, Nat.lt_trans j.2 r.2⟩ ω,
          onlineX r ω) :=
      funext fun ω ↦ onlineRoundCondPrefix_def r ω
    rw [hψ'_r, ← integral_map (measurable_onlineRoundCondPrefix r).aemeasurable
        hm1.aestronglyMeasurable,
      hrcp, map_onlineCondPrefix_eq_of_eq_lt P_W P_X1 P_YXW ψ' ψ K_X r hpre, ← hrcp]
    exact integral_map (measurable_onlineRoundCondPrefix r).aemeasurable hm1.aestronglyMeasurable
  rw [onlineReducedLoss_split_around P_W P_X1 P_YXW hℓ hM ψ' K_X r,
    onlineReducedLoss_split_around P_W P_X1 P_YXW hℓ hM ψ K_X r,
    integral_online_prefixSum_eq_of_eq_lt P_W P_X1 P_YXW hℓ hM ψ' ψ K_X r hpre,
    hobj ψ' hpost, hobj ψ fun _ _ ↦ rfl]
  exact add_le_add le_rfl (hcomp_eq ▸ hle)

private lemma exists_markov_at_end_onlineReducedLoss_le
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace Y]
    [StandardBorelSpace YHat] [Nonempty YHat] {n : ℕ}
    (P_W : Measure W) [IsProbabilityMeasure P_W] (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW] {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ)
    (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M) (ψ : OnlineStrategy X Y YHat n)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)]
    (r : Fin n) (hr : ¬ r.1 + 1 < n) :
    ∃ (φ : ProbabilityMeasure W × X → YHat) (hφ : Measurable φ),
      onlineReducedLoss P_W P_X1 P_YXW ℓ (ψ.replaceAtMarkov P_W P_YXW r φ hφ) K_X ≤
        onlineReducedLoss P_W P_X1 P_YXW ℓ ψ K_X := by
  obtain ⟨M₀, hM₀⟩ := hbdd
  let M := |M₀|
  have hM : ∀ q, |ℓ q| ≤ M := fun q ↦ (hM₀ q).trans (le_abs_self M₀)
  let G : (ProbabilityMeasure W × X) × YHat → ℝ :=
    fun q ↦ posteriorExpectedLoss P_YXW ℓ q.1.1 q.1.2 q.2
  have hG : Measurable G := measurable_posteriorExpectedLoss_comp P_YXW hℓ
    (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst) measurable_snd
  refine exists_markov_replaceAt_of_obj P_W P_X1 P_YXW hℓ hM ψ K_X r G hG
    ⟨M, fun q ↦ abs_posteriorExpectedLoss_le P_YXW hM _ _ _⟩ fun ψ₁ _ ↦ ?_
  have hempty : Finset.univ.filter (fun j : Fin n ↦ r.1 < j.1) = ∅ := by ext j; simp; omega
  simp only [hempty, Finset.sum_empty, add_zero]
  refine integral_congr_ae ?_
  filter_upwards [onlineYHat_ae_eq_estimator P_W P_X1 P_YXW ψ₁ K_X r] with ω hω
  rw [hω, ← onlineRoundCondPrefix_def]
  simp [G, onlineRoundCondPrefix_fst, onlineRoundCondPrefix_snd_snd, onlinePi_apply]

/-- **Lemma 9 (`lm:last_round_on`, `BL_DI_v1.tex:708-713`, reduced loss)**: Given any
$(n+1)$-round online-learned estimation strategy `ψ`, there exists a belief-Markov estimator
$\bar{\psi}_{n+1} : \Delta \times \mathsf{X} \to \widehat{\mathsf{Y}}$ whose substitution at the
last round does not increase `onlineReducedLoss`. -/
theorem exists_markov_last_round_onlineReducedLoss_le
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace Y]
    [StandardBorelSpace YHat] [Nonempty YHat] {n : ℕ}
    (P_W : Measure W) [IsProbabilityMeasure P_W] (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW] {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ)
    (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M) (ψ : OnlineStrategy X Y YHat (n + 1))
    (K_X : Fin n → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)] :
    ∃ (φ : ProbabilityMeasure W × X → YHat) (hφ : Measurable φ),
      onlineReducedLoss P_W P_X1 P_YXW ℓ (ψ.replaceAtMarkov P_W P_YXW (Fin.last n) φ hφ) K_X ≤
        onlineReducedLoss P_W P_X1 P_YXW ℓ ψ K_X :=
  exists_markov_at_end_onlineReducedLoss_le P_W P_X1 P_YXW hℓ hbdd ψ K_X (Fin.last n) (by simp)

/-- **Lemma 9 (`lm:last_round_on`, `BL_DI_v1.tex:708-713`, inference loss)**: Given any
$(n+1)$-round online-learned estimation strategy `ψ`, there exists a belief-Markov last-round
estimator $\bar{\psi}_{n+1}$ that does not increase `onlineInferenceLoss`. -/
theorem exists_markov_last_round_onlineInferenceLoss_le
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace Y]
    [StandardBorelSpace YHat] [Nonempty YHat] {n : ℕ}
    (P_W : Measure W) [IsProbabilityMeasure P_W] (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW] {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ)
    (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M) (ψ : OnlineStrategy X Y YHat (n + 1))
    (K_X : Fin n → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)] :
    ∃ (φ : ProbabilityMeasure W × X → YHat) (hφ : Measurable φ),
      onlineInferenceLoss P_W P_X1 P_YXW ℓ (ψ.replaceAtMarkov P_W P_YXW (Fin.last n) φ hφ) K_X ≤
        onlineInferenceLoss P_W P_X1 P_YXW ℓ ψ K_X := by
  simp_rw [onlineInferenceLoss_eq_onlineReducedLoss_of_bdd P_W P_X1 P_YXW hℓ hbdd]
  exact exists_markov_last_round_onlineReducedLoss_le P_W P_X1 P_YXW hℓ hbdd ψ K_X

/-- **General Markov-suffix replacement**: For any round `r : Fin n`, if every round strictly after
`r` already uses a belief-Markov estimator, then round `r` can be replaced by a belief-Markov
estimator without increasing `onlineReducedLoss`. -/
theorem exists_markov_replaceAt_onlineReducedLoss_le
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace X]
    [StandardBorelSpace Y] [StandardBorelSpace YHat] [Nonempty YHat] {n : ℕ}
    (P_W : Measure W) [IsProbabilityMeasure P_W] (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW] {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ)
    (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M) (ψ : OnlineStrategy X Y YHat n)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)] (r : Fin n)
    (hsuffix : ∀ j : Fin n, r.1 < j.1 →
      ∃ φ_j : ProbabilityMeasure W × X → YHat, Measurable φ_j ∧
        ∀ p, ψ.estimator j p = φ_j (onlineBelief P_W P_YXW j.1 p.1, p.2.2)) :
    ∃ (φ : ProbabilityMeasure W × X → YHat) (hφ : Measurable φ),
      onlineReducedLoss P_W P_X1 P_YXW ℓ (ψ.replaceAtMarkov P_W P_YXW r φ hφ) K_X ≤
        onlineReducedLoss P_W P_X1 P_YXW ℓ ψ K_X := by
  by_cases hlt : r.1 + 1 < n
  · obtain ⟨M₀, hM₀⟩ := hbdd
    let M := |M₀|
    have hM : ∀ q, |ℓ q| ≤ M := fun q ↦ (hM₀ q).trans (le_abs_self M₀)
    have hM0 : 0 ≤ M := abs_nonneg M₀
    let k : ℕ := n - 1 - (r.1 + 1)
    let K_tail : Fin k → Kernel (X × YHat) X := fun d ↦ K_X ⟨r.1 + 1 + d.1, by omega⟩
    have _ : ∀ d, IsMarkovKernel (K_tail d) := fun d ↦ by dsimp [K_tail]; infer_instance
    let φ_tail : Fin (k + 1) → ProbabilityMeasure W × X → YHat :=
      fun d ↦ (hsuffix ⟨r.1 + 1 + d.1, by omega⟩ (by dsimp; omega)).choose
    have hφ_tail : ∀ d : Fin (k + 1), Measurable (φ_tail d) :=
      fun d ↦ (hsuffix ⟨r.1 + 1 + d.1, by omega⟩ (by dsimp; omega)).choose_spec.1
    have hmatch_tail : ∀ d : Fin (k + 1),
        ∀ p : (Fin (r.1 + 1 + d.1) → X × Y) × (Fin (r.1 + 1 + d.1) → YHat) × X,
          ψ.estimator ⟨r.1 + 1 + d.1, by omega⟩ p =
            φ_tail d (onlineBelief P_W P_YXW (r.1 + 1 + d.1) p.1, p.2.2) :=
      fun d p ↦ (hsuffix ⟨r.1 + 1 + d.1, by omega⟩ (by dsimp; omega)).choose_spec.2 p
    let K_step := K_X ⟨r.1, Nat.lt_sub_of_add_lt hlt⟩
    let v : ProbabilityMeasure W × X → ℝ :=
      fun s ↦ onlineMarkovTailVal P_YXW ℓ k K_tail φ_tail s.1 s.2
    have hv_meas : Measurable v := measurable_onlineMarkovTailVal P_YXW hℓ k K_tail φ_tail hφ_tail
    have hv_bdd : ∀ s, |v s| ≤ ((k + 1 : ℕ) : ℝ) * M := fun s ↦
      abs_onlineMarkovTailVal_le P_YXW hM hM0 k K_tail φ_tail s.1 s.2
    let G : (ProbabilityMeasure W × X) × YHat → ℝ := fun q ↦
      posteriorExpectedLoss P_YXW ℓ q.1.1 q.1.2 q.2 +
        ∫ s', v s' ∂ onlineBeliefObsKernel P_YXW K_step q
    have hG : Measurable G :=
      (measurable_posteriorExpectedLoss_comp P_YXW hℓ
        (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst)
        measurable_snd).add
        ((hv_meas.comp measurable_snd).stronglyMeasurable.integral_kernel_prod_right'
          (κ := onlineBeliefObsKernel P_YXW K_step)).measurable
    have hGbdd : ∃ C : ℝ, ∀ q, |G q| ≤ C :=
      ⟨M + ((k + 1 : ℕ) : ℝ) * M, fun q ↦ (abs_add_le _ _).trans (add_le_add
        (abs_posteriorExpectedLoss_le P_YXW hM _ _ _) (abs_integral_markov_le fun s' ↦ hv_bdd s'))⟩
    refine exists_markov_replaceAt_of_obj P_W P_X1 P_YXW hℓ hM ψ K_X r G hG hGbdd fun ψ₁ hψ₁ ↦ ?_
    let μ₁ := onlineMeasure P_W P_X1 P_YXW ψ₁ K_X
    have hmatch₁ : ∀ (d : Fin (k + 1)) (j : Fin n), j.1 = r.1 + 1 + d.1 →
        ∀ p, ψ₁.estimator j p = φ_tail d (onlineBelief P_W P_YXW j.1 p.1, p.2.2) := by
      intro d ⟨jv, hjn⟩ hj p; dsimp at hj; subst hj
      rw [hψ₁ ⟨r.1 + 1 + d.1, hjn⟩ (by dsimp; omega)]; exact hmatch_tail d p
    have hfilt_eq : ∀ ω : OnlineSample W X Y YHat n,
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ r.1 < j.1), posteriorExpectedLoss P_YXW ℓ
            (onlinePi P_W P_YXW j ω) (onlineX j ω) (onlineYHat j ω)) =
          ∑ d : Fin (k + 1), posteriorExpectedLoss P_YXW ℓ
            (onlinePi P_W P_YXW ⟨r.1 + 1 + d.1, by omega⟩ ω)
            (onlineX ⟨r.1 + 1 + d.1, by omega⟩ ω)
            (onlineYHat ⟨r.1 + 1 + d.1, by omega⟩ ω) := fun ω ↦ by
      symm
      refine Finset.sum_bij (fun (d : Fin (k + 1)) _ ↦ (⟨r.1 + 1 + d.1, by omega⟩ : Fin n))
        (fun d _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
        (fun d₁ _ d₂ _ h ↦ Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega))
        (fun j hj ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact ⟨⟨j.1 - (r.1 + 1), by dsimp [k]; omega⟩, Finset.mem_univ _,
            Fin.ext (by dsimp; omega)⟩)
        (fun _ _ ↦ rfl)
    have htail_eq := integral_online_tailSum_eq_markovTailVal P_W P_X1 P_YXW hℓ hM hM0 ψ₁ K_X
      k (r.1 + 1) (by omega) K_tail φ_tail hφ_tail (fun _ ↦ rfl) hmatch₁
    have hnext := integral_online_nextState_eq hlt P_W P_X1 P_YXW ψ₁ K_X hv_meas hv_bdd
    have hInt_r := integrable_online_roundPosteriorLoss P_W P_X1 P_YXW hℓ hM ψ₁ K_X r
    have hInt_sum : Integrable (fun ω ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ r.1 < j.1),
        posteriorExpectedLoss P_YXW ℓ (onlinePi P_W P_YXW j ω) (onlineX j ω) (onlineYHat j ω))
        μ₁ :=
      integrable_finsetSum _ fun j _ ↦
        integrable_online_roundPosteriorLoss P_W P_X1 P_YXW hℓ hM ψ₁ K_X j
    have harg_m : Measurable (fun ω : OnlineSample W X Y YHat n ↦
        ((onlineBelief P_W P_YXW r.1 (onlineRoundCondPrefix r ω).1,
            (onlineRoundCondPrefix r ω).2.2),
          ψ₁.estimator r (onlineRoundCondPrefix r ω))) :=
      (by fun_prop : Measurable (fun ω : OnlineSample W X Y YHat n ↦
          (onlineBelief P_W P_YXW r.1 (onlineRoundCondPrefix r ω).1,
            (onlineRoundCondPrefix r ω).2.2))).prodMk
        ((ψ₁.measurable_estimator r).comp (measurable_onlineRoundCondPrefix r))
    have h0_int : Integrable (fun ω ↦ posteriorExpectedLoss P_YXW ℓ
        (onlineBelief P_W P_YXW r.1 (onlineRoundCondPrefix r ω).1) (onlineRoundCondPrefix r ω).2.2
        (ψ₁.estimator r (onlineRoundCondPrefix r ω))) μ₁ :=
      integrable_of_meas_abs_le (measurable_posteriorExpectedLoss_comp P_YXW hℓ
        ((measurable_onlineBelief P_W P_YXW r.1).comp
          (measurable_fst.comp (measurable_onlineRoundCondPrefix r)))
        (measurable_snd.comp (measurable_snd.comp (measurable_onlineRoundCondPrefix r)))
        ((ψ₁.measurable_estimator r).comp (measurable_onlineRoundCondPrefix r)))
        fun ω ↦ abs_posteriorExpectedLoss_le P_YXW hM _ _ _
    have hm1 : Measurable (fun ω : OnlineSample W X Y YHat n ↦
        ∫ s', v s' ∂ onlineBeliefObsKernel P_YXW K_step
          ((onlineBelief P_W P_YXW r.1 (onlineRoundCondPrefix r ω).1,
              (onlineRoundCondPrefix r ω).2.2),
            ψ₁.estimator r (onlineRoundCondPrefix r ω))) :=
      ((hv_meas.comp measurable_snd).stronglyMeasurable.integral_kernel_prod_right'
        (κ := onlineBeliefObsKernel P_YXW K_step)).measurable.comp harg_m
    have h1_int : Integrable (fun ω ↦ ∫ s', v s' ∂ onlineBeliefObsKernel P_YXW K_step
        ((onlineBelief P_W P_YXW r.1 (onlineRoundCondPrefix r ω).1,
            (onlineRoundCondPrefix r ω).2.2),
          ψ₁.estimator r (onlineRoundCondPrefix r ω))) μ₁ :=
      integrable_of_meas_abs_le hm1 fun ω ↦ abs_integral_markov_le fun s' ↦ hv_bdd s'
    have h0_ae : (∫ ω, posteriorExpectedLoss P_YXW ℓ (onlinePi P_W P_YXW r ω)
          (onlineX r ω) (onlineYHat r ω) ∂μ₁) =
        ∫ ω, posteriorExpectedLoss P_YXW ℓ
          (onlineBelief P_W P_YXW r.1 (onlineRoundCondPrefix r ω).1) (onlineRoundCondPrefix r ω).2.2
          (ψ₁.estimator r (onlineRoundCondPrefix r ω)) ∂μ₁ := by
      refine integral_congr_ae ?_
      filter_upwards [onlineYHat_ae_eq_estimator P_W P_X1 P_YXW ψ₁ K_X r] with ω hω
      rw [hω, ← onlineRoundCondPrefix_def]
      simp only [onlineRoundCondPrefix_fst, onlineRoundCondPrefix_snd_snd, onlinePi_apply]
    have h1_ae : (∫ ω, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ r.1 < j.1),
          posteriorExpectedLoss P_YXW ℓ (onlinePi P_W P_YXW j ω) (onlineX j ω)
            (onlineYHat j ω) ∂μ₁) =
        ∫ ω, ∫ s', v s' ∂ onlineBeliefObsKernel P_YXW K_step
          ((onlineBelief P_W P_YXW r.1 (onlineRoundCondPrefix r ω).1,
              (onlineRoundCondPrefix r ω).2.2),
            ψ₁.estimator r (onlineRoundCondPrefix r ω)) ∂μ₁ := by
      simp_rw [hfilt_eq]
      exact htail_eq.trans <| by
        simpa [K_step, onlineRoundCondPrefix_fst, onlineRoundCondPrefix_snd_snd, onlinePi_apply]
          using hnext
    rw [integral_add hInt_r hInt_sum, h0_ae, h1_ae, ← integral_add h0_int h1_int]
  · exact exists_markov_at_end_onlineReducedLoss_le P_W P_X1 P_YXW hℓ hbdd ψ K_X r hlt

/-- **Lemma 10 (`lm:i-1th_round_on`, `BL_DI_v1.tex:731-736`, reduced loss)**: For any $i \ge 2$,
given an $i$-round online-learned strategy whose last estimator is belief-Markov, round $i-1$ can
be replaced by a belief-Markov estimator without increasing `onlineReducedLoss`. -/
theorem exists_markov_prev_round_onlineReducedLoss_le
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace X]
    [StandardBorelSpace Y] [StandardBorelSpace YHat] [Nonempty YHat] {i : ℕ} (hi : 2 ≤ i)
    (P_W : Measure W) [IsProbabilityMeasure P_W] (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW] {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ)
    (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M) (ψ : OnlineStrategy X Y YHat i)
    (K_X : Fin (i - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)]
    (φ_last : ProbabilityMeasure W × X → YHat) (hφ_last : Measurable φ_last)
    (hlast : ∀ p : (Fin (i - 1) → X × Y) × (Fin (i - 1) → YHat) × X,
      ψ.estimator ⟨i - 1, by omega⟩ p = φ_last (onlineBelief P_W P_YXW (i - 1) p.1, p.2.2)) :
    ∃ (φ : ProbabilityMeasure W × X → YHat) (hφ : Measurable φ),
      onlineReducedLoss P_W P_X1 P_YXW ℓ
          (ψ.replaceAtMarkov P_W P_YXW ⟨i - 2, by omega⟩ φ hφ) K_X ≤
        onlineReducedLoss P_W P_X1 P_YXW ℓ ψ K_X := by
  refine exists_markov_replaceAt_onlineReducedLoss_le P_W P_X1 P_YXW hℓ hbdd ψ K_X
    ⟨i - 2, by omega⟩ fun j hj ↦ ?_
  dsimp at hj
  have hj_val : j.1 = i - 1 := by omega
  rcases j with ⟨jv, hji⟩; dsimp at hj_val; subst hj_val; exact ⟨φ_last, hφ_last, hlast⟩

/-- **Lemma 10 (`lm:i-1th_round_on`, `BL_DI_v1.tex:731-736`, inference loss)**: For any $i \ge 2$,
given an $i$-round online-learned strategy whose last estimator is belief-Markov, round $i-1$ can
be replaced by a belief-Markov estimator without increasing `onlineInferenceLoss`. -/
theorem exists_markov_prev_round_onlineInferenceLoss_le
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace X]
    [StandardBorelSpace Y] [StandardBorelSpace YHat] [Nonempty YHat] {i : ℕ} (hi : 2 ≤ i)
    (P_W : Measure W) [IsProbabilityMeasure P_W] (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW] {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ)
    (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M) (ψ : OnlineStrategy X Y YHat i)
    (K_X : Fin (i - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)]
    (φ_last : ProbabilityMeasure W × X → YHat) (hφ_last : Measurable φ_last)
    (hlast : ∀ p : (Fin (i - 1) → X × Y) × (Fin (i - 1) → YHat) × X,
      ψ.estimator ⟨i - 1, by omega⟩ p = φ_last (onlineBelief P_W P_YXW (i - 1) p.1, p.2.2)) :
    ∃ (φ : ProbabilityMeasure W × X → YHat) (hφ : Measurable φ),
      onlineInferenceLoss P_W P_X1 P_YXW ℓ
          (ψ.replaceAtMarkov P_W P_YXW ⟨i - 2, by omega⟩ φ hφ) K_X ≤
        onlineInferenceLoss P_W P_X1 P_YXW ℓ ψ K_X := by
  simp_rw [onlineInferenceLoss_eq_onlineReducedLoss_of_bdd P_W P_X1 P_YXW hℓ hbdd]
  exact exists_markov_prev_round_onlineReducedLoss_le hi P_W P_X1 P_YXW hℓ hbdd ψ K_X
    φ_last hφ_last hlast

end Lemmas9And10

/-! ### Theorem 5 (`th:Markov_onLDI`): Optimality of Markov online-learned strategies -/

section Theorem5MarkovOptimality

variable {W X Y YHat : Type*} [MeasurableSpace W] [MeasurableSpace X]
  [MeasurableSpace Y] [MeasurableSpace YHat]

/-- **Theorem 5 (`th:Markov_onLDI`, `BL_DI_v1.tex:780-783`, reduced loss)**: For every
$n$-round online-learned estimation strategy `ψ`, there exists a belief-Markov strategy
`ψ_bar : MarkovOnlineStrategy W X YHat n` achieving at most the `onlineReducedLoss` of `ψ`. -/
theorem exists_markov_onlineReducedLoss_le
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace X]
    [StandardBorelSpace Y] [StandardBorelSpace YHat] [Nonempty YHat] {n : ℕ}
    (P_W : Measure W) [IsProbabilityMeasure P_W] (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW] {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ)
    (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M) (ψ : OnlineStrategy X Y YHat n)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)] :
    ∃ ψ_bar : MarkovOnlineStrategy W X YHat n,
      onlineReducedLoss P_W P_X1 P_YXW ℓ (ψ_bar.toOnlineStrategy P_W P_YXW) K_X ≤
        onlineReducedLoss P_W P_X1 P_YXW ℓ ψ K_X := by
  have hstep : ∀ k : ℕ, k ≤ n →
      ∃ ψ' : OnlineStrategy X Y YHat n,
        (∀ j : Fin n, n - k ≤ j.1 →
          ∃ φ_j : ProbabilityMeasure W × X → YHat, Measurable φ_j ∧
            ∀ p, ψ'.estimator j p = φ_j (onlineBelief P_W P_YXW j.1 p.1, p.2.2)) ∧
        onlineReducedLoss P_W P_X1 P_YXW ℓ ψ' K_X ≤
          onlineReducedLoss P_W P_X1 P_YXW ℓ ψ K_X := by
    intro k hk
    induction k with
    | zero => exact ⟨ψ, fun j hj ↦ absurd hj (by omega), le_rfl⟩
    | succ m ih =>
        obtain ⟨ψ_m, hmarkov_m, hle_m⟩ := ih (Nat.le_of_succ_le hk)
        let r : Fin n := ⟨n - (m + 1), by omega⟩
        obtain ⟨φ_r, hφ_r, hle_r⟩ := exists_markov_replaceAt_onlineReducedLoss_le P_W P_X1 P_YXW
          hℓ hbdd ψ_m K_X r (fun j hj ↦ hmarkov_m j (by dsimp [r] at hj; omega))
        refine ⟨ψ_m.replaceAtMarkov P_W P_YXW r φ_r hφ_r, fun j hj ↦ ?_, hle_r.trans hle_m⟩
        by_cases hjr : j = r
        · subst hjr; exact ⟨φ_r, hφ_r, fun p ↦ by simp⟩
        · have hj_gt : n - m ≤ j.1 := by
            have hne : j.1 ≠ r.1 := fun heq ↦ hjr (Fin.ext heq); dsimp [r] at hne; omega
          obtain ⟨φ_j, hφ_j, hspec_j⟩ := hmarkov_m j hj_gt
          exact ⟨φ_j, hφ_j, fun p ↦ by
            rw [OnlineStrategy.replaceAtMarkov_estimator_ne P_W P_YXW ψ_m hjr φ_r hφ_r]
            exact hspec_j p⟩
  obtain ⟨ψ_n, hmarkov_n, hle_n⟩ := hstep n le_rfl
  let ψ_bar : MarkovOnlineStrategy W X YHat n :=
    { estimator := fun j ↦ (hmarkov_n j (by simp)).choose
      measurable_estimator := fun j ↦ (hmarkov_n j (by simp)).choose_spec.1 }
  have hto : ψ_bar.toOnlineStrategy P_W P_YXW = ψ_n := by
    ext j p; simp only [MarkovOnlineStrategy.toOnlineStrategy_estimator, ψ_bar]
    exact ((hmarkov_n j (by simp)).choose_spec.2 p).symm
  exact ⟨ψ_bar, hto.symm ▸ hle_n⟩

/-- **Theorem 5 (`th:Markov_onLDI`, `BL_DI_v1.tex:780-783`, inference loss)**: For every
$n$-round online-learned estimation strategy `ψ`, there exists a belief-Markov strategy
`ψ_bar : MarkovOnlineStrategy W X YHat n` achieving at most the `onlineInferenceLoss` of `ψ`. -/
theorem exists_markov_onlineInferenceLoss_le
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace X]
    [StandardBorelSpace Y] [StandardBorelSpace YHat] [Nonempty YHat] {n : ℕ}
    (P_W : Measure W) [IsProbabilityMeasure P_W] (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW] {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ)
    (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M) (ψ : OnlineStrategy X Y YHat n)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)] :
    ∃ ψ_bar : MarkovOnlineStrategy W X YHat n,
      onlineInferenceLoss P_W P_X1 P_YXW ℓ (ψ_bar.toOnlineStrategy P_W P_YXW) K_X ≤
        onlineInferenceLoss P_W P_X1 P_YXW ℓ ψ K_X := by
  simp_rw [onlineInferenceLoss_eq_onlineReducedLoss_of_bdd P_W P_X1 P_YXW hℓ hbdd]
  exact exists_markov_onlineReducedLoss_le P_W P_X1 P_YXW hℓ hbdd ψ K_X

private lemma bddBelow_range_onlineReducedLoss
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace Y] {n : ℕ}
    (P_W : Measure W) [IsProbabilityMeasure P_W] (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW] {ℓ : X × Y × YHat → ℝ}
    (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M) (K_X : Fin (n - 1) → Kernel (X × YHat) X)
    [∀ j, IsMarkovKernel (K_X j)] :
    BddBelow (range fun ψ : OnlineStrategy X Y YHat n ↦
      onlineReducedLoss P_W P_X1 P_YXW ℓ ψ K_X) := by
  obtain ⟨M₀, hM₀⟩ := hbdd
  let M := |M₀|
  have hM : ∀ q, |ℓ q| ≤ M := fun q ↦ (hM₀ q).trans (le_abs_self M₀)
  refine ⟨-((n : ℝ) * M), ?_⟩
  rintro _ ⟨ψ, rfl⟩
  dsimp only; rw [onlineReducedLoss_def]
  exact neg_le_of_abs_le <| abs_integral_markov_le fun ω ↦
    (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun i _ ↦ abs_posteriorExpectedLoss_le P_YXW hM _ _ _).trans (by simp))

private lemma sInf_range_eq_of_dominates {A B : Type*} {g : A → ℝ} {f : B → ℝ}
    (hbdd : BddBelow (range g)) (hne : (range f).Nonempty) (hsub : range f ⊆ range g)
    (hdom : ∀ a, ∃ b, f b ≤ g a) : sInf (range g) = sInf (range f) := by
  refine le_antisymm (csInf_le_csInf hbdd hne hsub) (le_csInf (hne.mono hsub) ?_)
  rintro _ ⟨a, rfl⟩; obtain ⟨b, hle⟩ := hdom a
  exact (csInf_le (hbdd.mono hsub) ⟨b, rfl⟩).trans hle

private lemma isLeast_range_iff_of_dominates {A B : Type*} {g : A → ℝ} {f : B → ℝ}
    (hsub : range f ⊆ range g) (hdom : ∀ a, ∃ b, f b ≤ g a) (v : ℝ) :
    IsLeast (range g) v ↔ IsLeast (range f) v := by
  constructor
  · rintro ⟨⟨a, rfl⟩, hv_lb⟩
    obtain ⟨b, hle⟩ := hdom a
    exact ⟨⟨b, le_antisymm hle (hv_lb (hsub ⟨b, rfl⟩))⟩, fun r hr ↦ hv_lb (hsub hr)⟩
  · rintro ⟨hv_mem, hv_lb⟩
    refine ⟨hsub hv_mem, ?_⟩
    rintro _ ⟨a, rfl⟩; obtain ⟨b, hle⟩ := hdom a; exact (hv_lb ⟨b, rfl⟩).trans hle

/-- **Theorem 5 (`th:Markov_onLDI`, `sInf` form on `onlineReducedLoss`)**. -/
theorem sInf_markov_onlineReducedLoss_eq
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace X]
    [StandardBorelSpace Y] [StandardBorelSpace YHat] [Nonempty YHat] {n : ℕ}
    (P_W : Measure W) [IsProbabilityMeasure P_W] (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW] {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ)
    (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M) (K_X : Fin (n - 1) → Kernel (X × YHat) X)
    [∀ j, IsMarkovKernel (K_X j)] :
    sInf (range fun ψ : OnlineStrategy X Y YHat n ↦
        onlineReducedLoss P_W P_X1 P_YXW ℓ ψ K_X) =
      sInf (range fun ψ_bar : MarkovOnlineStrategy W X YHat n ↦
        onlineReducedLoss P_W P_X1 P_YXW ℓ (ψ_bar.toOnlineStrategy P_W P_YXW) K_X) :=
  sInf_range_eq_of_dominates (bddBelow_range_onlineReducedLoss P_W P_X1 P_YXW hbdd K_X)
    ⟨_, ⟨⟨fun _ _ ↦ Classical.arbitrary YHat, fun _ ↦ measurable_const⟩, rfl⟩⟩
    (by rintro _ ⟨ψ_bar, rfl⟩; exact ⟨ψ_bar.toOnlineStrategy P_W P_YXW, rfl⟩)
    (fun ψ ↦ exists_markov_onlineReducedLoss_le P_W P_X1 P_YXW hℓ hbdd ψ K_X)

/-- **Theorem 5 (`th:Markov_onLDI`, `iInf` form on `onlineReducedLoss`)**. -/
theorem iInf_markov_onlineReducedLoss_eq
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace X]
    [StandardBorelSpace Y] [StandardBorelSpace YHat] [Nonempty YHat] {n : ℕ}
    (P_W : Measure W) [IsProbabilityMeasure P_W] (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW] {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ)
    (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M) (K_X : Fin (n - 1) → Kernel (X × YHat) X)
    [∀ j, IsMarkovKernel (K_X j)] :
    (⨅ ψ : OnlineStrategy X Y YHat n, onlineReducedLoss P_W P_X1 P_YXW ℓ ψ K_X) =
      ⨅ ψ_bar : MarkovOnlineStrategy W X YHat n,
        onlineReducedLoss P_W P_X1 P_YXW ℓ (ψ_bar.toOnlineStrategy P_W P_YXW) K_X :=
  sInf_markov_onlineReducedLoss_eq P_W P_X1 P_YXW hℓ hbdd K_X

/-- **Theorem 5 (`th:Markov_onLDI`, `IsLeast` iff equivalence on `onlineReducedLoss`)**. -/
theorem isLeast_markov_onlineReducedLoss_iff
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace X]
    [StandardBorelSpace Y] [StandardBorelSpace YHat] [Nonempty YHat] {n : ℕ}
    (P_W : Measure W) [IsProbabilityMeasure P_W] (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW] {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ)
    (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M) (K_X : Fin (n - 1) → Kernel (X × YHat) X)
    [∀ j, IsMarkovKernel (K_X j)] (v : ℝ) :
    IsLeast (range fun ψ : OnlineStrategy X Y YHat n ↦
        onlineReducedLoss P_W P_X1 P_YXW ℓ ψ K_X) v ↔
      IsLeast (range fun ψ_bar : MarkovOnlineStrategy W X YHat n ↦
        onlineReducedLoss P_W P_X1 P_YXW ℓ (ψ_bar.toOnlineStrategy P_W P_YXW) K_X) v :=
  isLeast_range_iff_of_dominates
    (by rintro _ ⟨ψ_bar, rfl⟩; exact ⟨ψ_bar.toOnlineStrategy P_W P_YXW, rfl⟩)
    (fun ψ ↦ exists_markov_onlineReducedLoss_le P_W P_X1 P_YXW hℓ hbdd ψ K_X) v

/-- **Theorem 5 (`th:Markov_onLDI`, `sInf` form on `onlineInferenceLoss`)**. -/
theorem sInf_markov_onlineInferenceLoss_eq
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace X]
    [StandardBorelSpace Y] [StandardBorelSpace YHat] [Nonempty YHat] {n : ℕ}
    (P_W : Measure W) [IsProbabilityMeasure P_W] (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW] {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ)
    (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M) (K_X : Fin (n - 1) → Kernel (X × YHat) X)
    [∀ j, IsMarkovKernel (K_X j)] :
    sInf (range fun ψ : OnlineStrategy X Y YHat n ↦
        onlineInferenceLoss P_W P_X1 P_YXW ℓ ψ K_X) =
      sInf (range fun ψ_bar : MarkovOnlineStrategy W X YHat n ↦
        onlineInferenceLoss P_W P_X1 P_YXW ℓ (ψ_bar.toOnlineStrategy P_W P_YXW) K_X) := by
  simp_rw [onlineInferenceLoss_eq_onlineReducedLoss_of_bdd P_W P_X1 P_YXW hℓ hbdd]
  exact sInf_markov_onlineReducedLoss_eq P_W P_X1 P_YXW hℓ hbdd K_X

/-- **Theorem 5 (`th:Markov_onLDI`, `iInf` form on `onlineInferenceLoss`)**. -/
theorem iInf_markov_onlineInferenceLoss_eq
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace X]
    [StandardBorelSpace Y] [StandardBorelSpace YHat] [Nonempty YHat] {n : ℕ}
    (P_W : Measure W) [IsProbabilityMeasure P_W] (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW] {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ)
    (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M) (K_X : Fin (n - 1) → Kernel (X × YHat) X)
    [∀ j, IsMarkovKernel (K_X j)] :
    (⨅ ψ : OnlineStrategy X Y YHat n, onlineInferenceLoss P_W P_X1 P_YXW ℓ ψ K_X) =
      ⨅ ψ_bar : MarkovOnlineStrategy W X YHat n,
        onlineInferenceLoss P_W P_X1 P_YXW ℓ (ψ_bar.toOnlineStrategy P_W P_YXW) K_X :=
  sInf_markov_onlineInferenceLoss_eq P_W P_X1 P_YXW hℓ hbdd K_X

/-- **Theorem 5 (`th:Markov_onLDI`, `IsLeast` iff equivalence on `onlineInferenceLoss`)**. -/
theorem isLeast_markov_onlineInferenceLoss_iff
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace X]
    [StandardBorelSpace Y] [StandardBorelSpace YHat] [Nonempty YHat] {n : ℕ}
    (P_W : Measure W) [IsProbabilityMeasure P_W] (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW] {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ)
    (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M) (K_X : Fin (n - 1) → Kernel (X × YHat) X)
    [∀ j, IsMarkovKernel (K_X j)] (v : ℝ) :
    IsLeast (range fun ψ : OnlineStrategy X Y YHat n ↦
        onlineInferenceLoss P_W P_X1 P_YXW ℓ ψ K_X) v ↔
      IsLeast (range fun ψ_bar : MarkovOnlineStrategy W X YHat n ↦
        onlineInferenceLoss P_W P_X1 P_YXW ℓ (ψ_bar.toOnlineStrategy P_W P_YXW) K_X) v := by
  simp_rw [onlineInferenceLoss_eq_onlineReducedLoss_of_bdd P_W P_X1 P_YXW hℓ hbdd]
  exact isLeast_markov_onlineReducedLoss_iff P_W P_X1 P_YXW hℓ hbdd K_X v

end Theorem5MarkovOptimality

end Papers.arxiv_2301_00032
