module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antesh Upadhyay, Abolfazl Hashemi,
   "Improved Convergence Analysis and SNR Control Strategies for Federated Learning in the
   Presence of Noise", arXiv:2307.07406 (v1), https://arxiv.org/abs/2307.07406, DOI:
   https://doi.org/10.1109/ACCESS.2023.3288613. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2307_07406.Basic
public import Papers.arxiv_2307_07406.FedAvgSystem
public import Papers.arxiv_2307_07406.SamplingMoments

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Finset.Powerset
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.UniformOn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexamples for `Noisy-FedAvg` Statement and Proof-Step Discrepancies

Genuine infinite-product probability models (`MeasureTheory.Measure.infinitePi`) inhabiting
`NoisyFedAvgSystem` under standard Lean axioms, establishing four counterexamples documenting
statement and proof-step discrepancies in `arXiv:2307.07406v1`.

## Main declarations

* `Papers.arxiv_2307_07406.counterexample_alg1_unscaled_uplink_noise`: smooth `NoisyFedAvgSystem`
  refuting both the global convergence uplink bound (`Term I`) and the per-round uplink bound
  (`η² L / (2 r)`) under unscaled uplink aggregation (`c = 1`).
* `Papers.arxiv_2307_07406.counterexample_coro_zero_sigma_omits_init`: deterministic noise-free
  `NoisyFedAvgSystem` (`σ = 0`, `e_max = 0`, `ν_max = 0`, `f(w_0) > 0`) refuting the asymptotic
  `IsBigO` bound when initialization suboptimality is omitted.
* `Papers.arxiv_2307_07406.counterexample_appendix_c_second_moment_claims`: smooth non-convex
  `NoisyFedAvgSystem` (`f_i(w) = 1 + cos w`) refuting both intermediate multi-step second-moment
  inequalities at local horizon `τ = 2` for every uplink scale `c : ℝ`.
* `Papers.arxiv_2307_07406.counterexample_step_563_single_local_step`: single-local-step
  `NoisyFedAvgSystem` (`E = 1`) showing `η (E - 1) / 2 = 0 < η E / 4` while verifying the `-η E / 2`
  one-step descent bound whenever `η L E ≤ 1 / 2`.

## Source correspondence

* Section II and Section III-B: `counterexample_alg1_unscaled_uplink_noise`.
* Section IV:
  `counterexample_coro_zero_sigma_omits_init`.
* Appendix C: `counterexample_appendix_c_second_moment_claims`.
* Section III-B (`root_one_column.tex`, line 563): `counterexample_step_563_single_local_step`.

## Formalization Notes

1. **Uplink scaling (`\label{eq:noise-model-aggregation}` vs. `\label{eq:feb28-1}`,
   `arXiv:2307.07406v1`)**: Algorithm 1 aggregates unscaled `e_k^{(i)}` (`c = 1`), whereas
   Appendix C multiplies `e_k^{(i)}` by `η_k` (`c = η`); both bounds fail at `c = 1`
   (`counterexample_alg1_unscaled_uplink_noise`).
2. **Omitted initialization term (`\label{coro-noisy-fedavg}`,
   `arXiv:2307.07406v1`)**: compressing Theorem 2 into
   `O((E⁻¹ √(r / K)) σ² + (E² √(r K))⁻¹ e² + ν²)` drops `f(w_0) / √(r K)`; at `σ = e = ν = 0` and
   `f(w_0) > 0`, the right-hand side is `0` while the left-hand side stays positive
   (`counterexample_coro_zero_sigma_omits_init`).
3. **Sequential correlation (`\label{eq:feb28-3}`, `arXiv:2307.07406v1`)**:
   `∇f_i(w_{k,1}^{(i)})` correlates positively with step `0`'s stochastic gradient noise
   (`counterexample_appendix_c_second_moment_claims`).
4. **Single-local-step step (`root_one_column.tex`, line 563, `arXiv:2307.07406v1`)**:
   `η (E - 1) / 2 > η E / 4` fails at `E = 1` (`counterexample_step_563_single_local_step`).
-/

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal RealInnerProductSpace

namespace Papers.arxiv_2307_07406

public section

/-! ### Private Rademacher, infinite-product, and smoothness helpers -/

private def rademacher (a : ℝ) (b : Bool) : ℝ := if b then a else -a
private noncomputable abbrev boolUnif : Measure Bool := ProbabilityTheory.uniformOn Set.univ
private lemma measurable_rademacher (a : ℝ) : Measurable (rademacher a) := Measurable.of_discrete
private lemma continuous_rademacher (a : ℝ) : Continuous (rademacher a) :=
  continuous_of_discreteTopology

private lemma norm_rademacher (a : ℝ) (b : Bool) : ‖rademacher a b‖ = |a| := by
  cases b <;> simp [rademacher, Real.norm_eq_abs]

private lemma norm_rademacher_sq (a : ℝ) (b : Bool) : ‖rademacher a b‖ ^ 2 = a ^ 2 := by
  rw [norm_rademacher, sq_abs]

private lemma boolUnif_real_singleton (b : Bool) : boolUnif.real {b} = (1 / 2 : ℝ) := by
  have h1 : boolUnif ({b} : Set Bool) = (1 : ℝ≥0∞) / 2 := by
    rw [ProbabilityTheory.uniformOn_univ, Measure.count_singleton]; norm_num
  rw [measureReal_def, h1]; norm_num

private lemma integral_boolUnif (φ : Bool → ℝ) :
    ∫ b, φ b ∂boolUnif = (φ true + φ false) / 2 := by
  have hlhs : (∫ b, φ b ∂boolUnif) =
      ∫ b, (({true} : Set Bool).indicator (fun _ ↦ φ true) b +
        ({false} : Set Bool).indicator (fun _ ↦ φ false) b) ∂boolUnif :=
    congrArg (fun g ↦ ∫ b, g b ∂boolUnif) (funext fun b ↦ by cases b <;> simp)
  rw [hlhs, integral_add
      ((integrable_const (φ true)).indicator (measurableSet_singleton true))
      ((integrable_const (φ false)).indicator (measurableSet_singleton false)),
    integral_indicator_const (φ true) (measurableSet_singleton true),
    integral_indicator_const (φ false) (measurableSet_singleton false),
    boolUnif_real_singleton true, boolUnif_real_singleton false]
  simp only [smul_eq_mul]; ring

private lemma memLp_two_boolUnif (φ : Bool → ℝ) : MemLp φ 2 boolUnif :=
  (memLp_const (max ‖φ true‖ ‖φ false‖)).mono' continuous_of_discreteTopology.aestronglyMeasurable
    (Filter.Eventually.of_forall fun b ↦ by cases b <;> simp)

private lemma innerSL_real_eq_smulRight (g : ℝ) :
    innerSL ℝ g = (1 : ℝ →L[ℝ] ℝ).smulRight g :=
  ContinuousLinearMap.ext fun v ↦ by simp [mul_comm]

private lemma hasLipschitzGrad_half_sq :
    TauCeti.HasLipschitzGrad 1 (fun w : ℝ ↦ (1 / 2 : ℝ) * w ^ 2) (fun w : ℝ ↦ w) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ by simp⟩
  have hd : HasDerivAt (fun w : ℝ ↦ (1 / 2 : ℝ) * w ^ 2) x x := by
    convert (hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ) using 1; ring
  rw [innerSL_real_eq_smulRight]; exact hd.hasFDerivAt

private lemma hasLipschitzGrad_one_add_cos :
    TauCeti.HasLipschitzGrad 1 (fun w : ℝ ↦ 1 + Real.cos w) (fun w : ℝ ↦ -Real.sin w) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hd : HasDerivAt (fun w : ℝ ↦ 1 + Real.cos w) (-Real.sin x) x := by
      simpa using (Real.hasDerivAt_cos x).const_add 1
    rw [innerSL_real_eq_smulRight]; exact hd.hasFDerivAt
  · rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      show -Real.sin x - -Real.sin y = -(Real.sin x - Real.sin y) by ring, abs_neg]
    exact Real.abs_sin_sub_sin_le x y

/-! ### Private `NoisyFedAvgSystem` builder on `FedSampleSpace` -/

private abbrev FedIdx : Type := Bool × ℕ × ℕ × ℕ
private abbrev batchIdx (k τ : ℕ) (i : Fin 2) : FedIdx := (false, k, τ, i.1)
private abbrev uplinkIdx (k : ℕ) (i : Fin 2) : FedIdx := (true, k, 0, i.1)
private abbrev FedSampleSpace : Type := FedIdx → Bool

private noncomputable def fedProductMeasure : Measure FedSampleSpace :=
  Measure.infinitePi (fun _ : FedIdx ↦ boolUnif)

private instance instIsProbFedProductMeasure : IsProbabilityMeasure fedProductMeasure := by
  dsimp only [fedProductMeasure]; infer_instance

private lemma map_eval_fedProductMeasure (idx : FedIdx) :
    fedProductMeasure.map (fun ω ↦ ω idx) = boolUnif :=
  Measure.infinitePi_map_eval _ idx

private lemma memLp_two_fedRademacher (a : ℝ) (idx : FedIdx) :
    MemLp (fun ω : FedSampleSpace ↦ rademacher a (ω idx)) 2 fedProductMeasure :=
  (memLp_const |a|).mono'
    ((measurable_rademacher a).comp (measurable_pi_apply idx)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ by rw [norm_rademacher])

private lemma integral_fedRademacher (a : ℝ) (idx : FedIdx) :
    ∫ ω, rademacher a (ω idx) ∂fedProductMeasure = 0 := by
  calc ∫ ω, rademacher a (ω idx) ∂fedProductMeasure
      = ∫ b, rademacher a b ∂(fedProductMeasure.map (fun ω ↦ ω idx)) :=
        (integral_map (measurable_pi_apply idx).aemeasurable
          (continuous_rademacher a).stronglyMeasurable.aestronglyMeasurable).symm
    _ = 0 := by rw [map_eval_fedProductMeasure, integral_boolUnif]; simp [rademacher]

private lemma integral_norm_fedRademacher_sq (a : ℝ) (idx : FedIdx) :
    ∫ ω, ‖rademacher a (ω idx)‖ ^ 2 ∂fedProductMeasure = a ^ 2 := by
  simp_rw [norm_rademacher_sq]; rw [integral_const, probReal_univ, one_smul]

private lemma indepFun_ne_fed {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    {i j : FedIdx} (hij : i ≠ j) {φ : Bool → β} {ψ : Bool → γ}
    (hφ : Measurable φ) (hψ : Measurable ψ) :
    IndepFun (fun ω ↦ φ (ω i)) (fun ω ↦ ψ (ω j)) fedProductMeasure := by
  have hind : iIndepFun (fun idx (ω : FedSampleSpace) ↦ ω idx) fedProductMeasure :=
    iIndepFun_infinitePi (P := fun _ : FedIdx ↦ boolUnif) (X := fun _ x ↦ x)
      (fun _ ↦ measurable_id)
  exact (hind.indepFun hij).comp hφ hψ

private def extSet (S : Set FedIdx) [DecidablePred (· ∈ S)] (u : S → Bool) : FedSampleSpace :=
  fun idx ↦ if h : idx ∈ S then u ⟨idx, h⟩ else false

private lemma measurable_extSet (S : Set FedIdx) [DecidablePred (· ∈ S)] :
    Measurable (extSet S) := by
  refine Measurable.of_eval fun idx ↦ ?_
  by_cases h : idx ∈ S
  · simpa [extSet, h] using measurable_pi_apply (⟨idx, h⟩ : S)
  · simp [extSet, h, measurable_const]

private lemma indepFun_of_disjoint_coords {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    (S : Set FedIdx) {Φ : FedSampleSpace → β} {Ψ : FedSampleSpace → γ}
    (hΦ : Measurable Φ) (hΨ : Measurable Ψ)
    (hΦ_eq : ∀ ω₁ ω₂ : FedSampleSpace, (∀ idx ∈ S, ω₁ idx = ω₂ idx) → Φ ω₁ = Φ ω₂)
    (hΨ_eq : ∀ ω₁ ω₂ : FedSampleSpace, (∀ idx ∉ S, ω₁ idx = ω₂ idx) → Ψ ω₁ = Ψ ω₂) :
    IndepFun Φ Ψ fedProductMeasure := by
  classical
  have h1 : Φ = fun ω ↦ Φ (extSet S (fun j ↦ ω j.1)) :=
    funext fun ω ↦ hΦ_eq _ _ fun idx h ↦ by simp [extSet, h]
  have h2 : Ψ = fun ω ↦ Ψ (extSet Sᶜ (fun j ↦ ω j.1)) :=
    funext fun ω ↦ hΨ_eq _ _ fun idx h ↦ by simp [extSet, show idx ∈ Sᶜ from h]
  have hind : iIndepFun (fun idx (ω : FedSampleSpace) ↦ ω idx) fedProductMeasure :=
    iIndepFun_infinitePi (P := fun _ : FedIdx ↦ boolUnif) (X := fun _ x ↦ x)
      (fun _ ↦ measurable_id)
  rw [h1, h2]
  exact (hind.indepFun_set S Sᶜ disjoint_compl_right (fun i ↦ measurable_pi_apply i)).comp
    (hΦ.comp (measurable_extSet S)) (hΨ.comp (measurable_extSet Sᶜ))

private lemma integral_norm_mul_add_sq_of_indepFun (a : ℝ) {X Y : FedSampleSpace → ℝ}
    (hXY : IndepFun X Y fedProductMeasure) (hX : Measurable X) (hY : Measurable Y)
    (hX_L2 : MemLp X 2 fedProductMeasure) (hY_L2 : MemLp Y 2 fedProductMeasure)
    (hY_mean : ∫ ω, Y ω ∂fedProductMeasure = 0) :
    ∫ ω, ‖a * X ω + Y ω‖ ^ 2 ∂fedProductMeasure =
      a ^ 2 * (∫ ω, ‖X ω‖ ^ 2 ∂fedProductMeasure) + ∫ ω, ‖Y ω‖ ^ 2 ∂fedProductMeasure := by
  have haX_L2 : MemLp (fun ω ↦ a * X ω) 2 fedProductMeasure := hX_L2.const_mul a
  have haX_sq : Integrable (fun ω ↦ ‖a * X ω‖ ^ 2) fedProductMeasure :=
    haX_L2.integrable_norm_pow (by norm_num)
  have hY_sq : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) fedProductMeasure :=
    hY_L2.integrable_norm_pow (by norm_num)
  have hcross : Integrable (fun ω ↦ 2 * ⟪a * X ω, Y ω⟫) fedProductMeasure :=
    (memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 haX_L2 hY_L2)).const_mul 2
  have hint12 : Integrable (fun ω ↦ ‖a * X ω‖ ^ 2 + 2 * ⟪a * X ω, Y ω⟫) fedProductMeasure :=
    haX_sq.add hcross
  have horth : ∫ ω, ⟪a * X ω, Y ω⟫ ∂fedProductMeasure = 0 :=
    integral_inner_eq_zero_of_indepFun (hXY.comp (measurable_const_mul a) measurable_id)
      (hX.const_mul a) hY haX_L2 hY_L2 hY_mean
  simp_rw [norm_add_sq_real]
  rw [integral_add hint12 hY_sq, integral_add haX_sq hcross, integral_const_mul, horth,
    mul_zero, add_zero]
  have hpt : (fun ω ↦ ‖a * X ω‖ ^ 2) = fun ω ↦ a ^ 2 * ‖X ω‖ ^ 2 := by
    ext ω; rw [norm_mul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [hpt, integral_const_mul]

private noncomputable def roundDataAt (eScale : ℕ → Fin 2 → ℝ) (s : ℕ)
    (ω : FedSampleSpace) : RoundData 2 Bool ℝ :=
  (Finset.univ, (fun _ ↦ 0), (fun τ i ↦ ω (batchIdx s τ i)),
   (fun i ↦ rademacher (eScale s i) (ω (uplinkIdx s i))))

private lemma measurable_roundDataAt (eScale : ℕ → Fin 2 → ℝ) (s : ℕ) :
    Measurable (roundDataAt eScale s) :=
  measurable_const.prodMk (measurable_const.prodMk
    ((Measurable.of_eval fun τ ↦ Measurable.of_eval fun i ↦
        measurable_pi_apply (batchIdx s τ i)).prodMk
      (Measurable.of_eval fun i ↦
        (measurable_rademacher (eScale s i)).comp (measurable_pi_apply (uplinkIdx s i)))))

private lemma roundDataAt_congr {eScale : ℕ → Fin 2 → ℝ} {s : ℕ}
    {ω₁ ω₂ : FedSampleSpace} (h : ∀ idx : FedIdx, idx.2.1 = s → ω₁ idx = ω₂ idx) :
    roundDataAt eScale s ω₁ = roundDataAt eScale s ω₂ := by
  simp only [roundDataAt, Prod.mk.injEq, true_and]
  exact ⟨funext fun τ ↦ funext fun i ↦ h (batchIdx s τ i) rfl,
    funext fun i ↦ by rw [h (uplinkIdx s i) rfl]⟩

private lemma measurable_priorRounds (eScale : ℕ → Fin 2 → ℝ) (k : ℕ) :
    Measurable (fun (ω : FedSampleSpace) (s : Fin k) ↦ roundDataAt eScale s.1 ω) :=
  Measurable.of_eval fun s : Fin k ↦ measurable_roundDataAt eScale s.1

private lemma priorRounds_congr {eScale : ℕ → Fin 2 → ℝ} {k : ℕ} (S : Set FedIdx)
    (hS : ∀ idx ∈ S, idx.2.1 = k) {ω₁ ω₂ : FedSampleSpace}
    (h : ∀ idx ∉ S, ω₁ idx = ω₂ idx) :
    (fun s : Fin k ↦ roundDataAt eScale s.1 ω₁) =
      fun s : Fin k ↦ roundDataAt eScale s.1 ω₂ :=
  funext fun s ↦ roundDataAt_congr fun idx hidx ↦
    h idx (fun hm ↦ Nat.ne_of_lt s.2 (hidx.symm.trans (hS idx hm)))

private noncomputable abbrev mkRademacherFedAvgSystem {E : ℕ} (hE : 1 ≤ E)
    (f gradF : Fin 2 → ℝ → ℝ) (hSmooth : ∀ i : Fin 2, TauCeti.HasLipschitzGrad 1 (f i) (gradF i))
    (hNonneg : ∀ i : Fin 2, ∀ w : ℝ, 0 ≤ f i w) {σ : ℝ} (hσ : 0 ≤ σ)
    (eScale : ℕ → Fin 2 → ℝ) (w0 : ℝ) : NoisyFedAvgSystem FedSampleSpace Bool ℝ fedProductMeasure :=
  { n := 2, hn := by decide, r := 2, hr1 := by decide, hrn := le_rfl, E := E, hE := hE
    f := f, gradF := gradF, L := 1, hL := zero_lt_one, hSmooth := hSmooth, hNonneg := hNonneg
    gStoch := fun i w b ↦ gradF i w + rademacher σ b
    hgStoch_meas := fun i ↦ (((hSmooth i).continuous_grad.comp continuous_fst).add
      ((continuous_rademacher σ).comp continuous_snd)).stronglyMeasurable
    σ := σ, hσ := hσ, batch := fun k τ i ω ↦ ω (batchIdx k τ i)
    hBatch_meas := fun k τ i ↦ measurable_pi_apply (batchIdx k τ i)
    hgStoch_L2 := fun _ _ _ _ ↦ by rw [map_eval_fedProductMeasure]; exact memLp_two_boolUnif _
    hgStoch_unbiased := fun _ _ _ _ ↦ by
      rw [map_eval_fedProductMeasure, integral_boolUnif]
      simp only [rademacher, ↓reduceIte, Bool.false_eq_true]; ring
    hgStoch_var := fun _ _ _ _ ↦ by
      rw [map_eval_fedProductMeasure]; simp_rw [add_sub_cancel_left, norm_rademacher_sq]
      rw [integral_const, probReal_univ, one_smul]
    S := fun _ _ ↦ Finset.univ, hS_meas := fun _ ↦ measurable_const, hS_card := fun _ _ ↦ by decide
    hS_unif := fun _ B hB ↦ by
      have hBu := Finset.eq_univ_of_card B
        ((Finset.mem_powersetCard.mp hB).2.trans (Fintype.card_fin 2).symm)
      subst hBu; simp [probReal_univ]
    ν := fun _ _ _ ↦ 0, hν_meas := fun _ _ ↦ measurable_const, hν_L2 := fun _ _ ↦ memLp_const 0
    hν_mean := fun _ _ ↦ by simp
    N_sq := fun _ _ ↦ 0, hN_sq := fun _ _ ↦ le_rfl, hν_var := fun _ _ ↦ by simp
    e := fun k i ω ↦ rademacher (eScale k i) (ω (uplinkIdx k i))
    he_meas := fun k i ↦ (measurable_rademacher _).comp (measurable_pi_apply (uplinkIdx k i))
    he_L2 := fun k i ↦ memLp_two_fedRademacher (eScale k i) (uplinkIdx k i)
    he_mean := fun k i ↦ integral_fedRademacher (eScale k i) (uplinkIdx k i)
    U_sq := fun k i ↦ (eScale k i) ^ 2, hU_sq := fun _ _ ↦ sq_nonneg _
    he_var := fun k i ↦ (integral_norm_fedRademacher_sq (eScale k i) (uplinkIdx k i)).le, w0 := w0
    hRound_indep := fun k ↦ indepFun_of_disjoint_coords {idx | idx.2.1 = k}
      (measurable_roundDataAt eScale k) (measurable_priorRounds eScale k)
      (fun _ _ h ↦ roundDataAt_congr fun idx hidx ↦ h idx hidx)
      (fun _ _ h ↦ priorRounds_congr {idx | idx.2.1 = k} (fun _ hidx ↦ hidx) h)
    hν_pairwise := fun _ {_ _} _ ↦ indepFun_const_left _ _
    he_indep := fun k ↦ indepFun_of_disjoint_coords {idx | idx.1 = true ∧ idx.2.1 = k}
      (Measurable.of_eval fun i ↦
        (measurable_rademacher _).comp (measurable_pi_apply (uplinkIdx k i)))
      ((measurable_priorRounds eScale k).prodMk (measurable_const.prodMk
        (measurable_const.prodMk (Measurable.of_eval fun τ ↦ Measurable.of_eval fun i ↦
          measurable_pi_apply (batchIdx k τ i)))))
      (fun _ _ h ↦ funext fun i ↦ by rw [h (uplinkIdx k i) ⟨rfl, rfl⟩])
      (fun _ _ h ↦ by
        simp only [Prod.mk.injEq, true_and]
        exact ⟨priorRounds_congr {idx | idx.1 = true ∧ idx.2.1 = k} (fun _ hm ↦ hm.2) h,
          funext fun τ ↦ funext fun i ↦ h (batchIdx k τ i) (fun ⟨h0, _⟩ ↦ by nomatch h0)⟩)
    he_pairwise := fun k {i j} hij ↦
      indepFun_ne_fed (fun h ↦ hij (Fin.ext (congrArg (fun x ↦ x.2.2.2) h)))
        (measurable_rademacher _) (measurable_rademacher _)
    hS_indep := fun _ ↦ indepFun_const_left Finset.univ _
    hBatch_step_indep := fun k τ ↦
      indepFun_of_disjoint_coords {idx | idx.1 = false ∧ idx.2.1 = k ∧ idx.2.2.1 = τ}
        (Measurable.of_eval fun i ↦ measurable_pi_apply (batchIdx k τ i))
        ((measurable_priorRounds eScale k).prodMk (measurable_const.prodMk
          (Measurable.of_eval fun t : Fin τ ↦ Measurable.of_eval fun i ↦
            measurable_pi_apply (batchIdx k t.1 i))))
        (fun _ _ h ↦ funext fun i ↦ h (batchIdx k τ i) ⟨rfl, rfl, rfl⟩)
        (fun _ _ h ↦ by
          simp only [Prod.mk.injEq, true_and]
          exact ⟨priorRounds_congr {idx | idx.1 = false ∧ idx.2.1 = k ∧ idx.2.2.1 = τ}
              (fun _ hm ↦ hm.2.1) h,
            funext fun t ↦ funext fun i ↦
              h (batchIdx k t.1 i) (fun ⟨_, _, ht⟩ ↦ Nat.ne_of_lt t.2 ht)⟩)
    hBatch_client_indep := fun k τ i ↦ indepFun_of_disjoint_coords {batchIdx k τ i}
      (measurable_pi_apply (batchIdx k τ i))
      ((measurable_priorRounds eScale k).prodMk (measurable_const.prodMk
        ((Measurable.of_eval fun t : Fin τ ↦ Measurable.of_eval fun m ↦
            measurable_pi_apply (batchIdx k t.1 m)).prodMk
          (Measurable.of_eval fun m : {m : Fin 2 // m ≠ i} ↦
            measurable_pi_apply (batchIdx k τ m.1)))))
      (fun _ _ h ↦ h (batchIdx k τ i) rfl)
      (fun _ _ h ↦ by
        simp only [Prod.mk.injEq, true_and]
        refine ⟨priorRounds_congr {batchIdx k τ i} (fun _ heq ↦ congrArg (fun x ↦ x.2.1) heq) h,
          funext fun t ↦ funext fun m ↦
            h (batchIdx k t.1 m) (fun heq ↦ Nat.ne_of_lt t.2 (congrArg (fun x ↦ x.2.2.1) heq)),
          funext fun m ↦
            h (batchIdx k τ m.1) (fun heq ↦ m.2 (Fin.ext (congrArg (fun x ↦ x.2.2.2) heq)))⟩) }

private noncomputable abbrev mkUnitQuadSystem (E : ℕ) (hE : 1 ≤ E)
    (eScale : ℕ → Fin 2 → ℝ) (w0 : ℝ) :
    NoisyFedAvgSystem FedSampleSpace Bool ℝ fedProductMeasure :=
  mkRademacherFedAvgSystem (E := E) hE
    (fun _ w ↦ (1 / 2 : ℝ) * w ^ 2) (fun _ w ↦ w)
    (fun _ ↦ hasLipschitzGrad_half_sq) (fun _ _ ↦ by positivity) (σ := 0) le_rfl eScale w0

private lemma mkUnitQuadSystem_obj (E : ℕ) (hE : 1 ≤ E) (eScale : ℕ → Fin 2 → ℝ) (w0 w : ℝ) :
    (mkUnitQuadSystem E hE eScale w0).obj w = (1 / 2 : ℝ) * w ^ 2 := by
  rw [NoisyFedAvgSystem.obj_apply, Fin.sum_univ_two]
  change (2 : ℝ)⁻¹ * ((1 / 2 : ℝ) * w ^ 2 + (1 / 2 : ℝ) * w ^ 2) = (1 / 2 : ℝ) * w ^ 2; ring

private lemma mkUnitQuadSystem_grad (E : ℕ) (hE : 1 ≤ E) (eScale : ℕ → Fin 2 → ℝ) (w0 w : ℝ) :
    (mkUnitQuadSystem E hE eScale w0).grad w = w := by
  rw [NoisyFedAvgSystem.grad_apply, Fin.sum_univ_two]
  change (2 : ℝ)⁻¹ • (w + w) = w; simp only [smul_eq_mul]; ring

private lemma fedAvgMinRounds_five_two_le_one : fedAvgMinRounds 5 2 ≤ (1 : ℝ) := by
  rw [fedAvgMinRounds_apply]; norm_num

/-! ### Counterexample 1: Unscaled uplink noise (`c = 1`) in `globalIterate` -/

/-- Counterexample demonstrating that under the unscaled uplink aggregation `sys.globalIterate η`
(`c = 1`), both the global convergence bound across `K = 2` rounds with uplink term
`(4 / (γ * E ^ 2 * K * √(r * K))) * ∑_{k < K} U_k²` and the one-step per-round bound at `k = 0`
with uplink term `(η ^ 2 * L / (2 * r)) * U_0²` fail strictly on a genuine `NoisyFedAvgSystem`
(`n = 2`, `r = 2`, `E = 4`, `L = 1`, `f_i(w) = w ^ 2 / 2`, `σ = 0`, `N_sq = 0`, `U_sq = 1`,
`w0 = 0`, `γ = 5`, `K = 2`). -/
theorem counterexample_alg1_unscaled_uplink_noise :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (Ξ : Type) (_ : MeasurableSpace Ξ)
      (μ : Measure Ω) (_ : IsProbabilityMeasure μ) (sys : NoisyFedAvgSystem Ω Ξ ℝ μ),
      let γ : ℝ := 5
      let K : ℕ := 2
      let η : ℝ := fedAvgStepSize γ sys.L sys.E sys.r K
      let ζ : ℝ := zetaParam η sys.L sys.E sys.n sys.r
      let U_round : ℕ → ℝ := sys.uplinkRoundVar
      let N_round : ℕ → ℝ := sys.downlinkRoundVar
      4 < γ ∧ 1 ≤ K ∧ fedAvgMinRounds γ sys.r ≤ (K : ℝ) ∧
      0 < η ∧ η * sys.L * (sys.E : ℝ) ≤ 1 / 2 ∧
      (∀ k i, sys.U_sq k i = U_round k) ∧
      (∀ k i, sys.N_sq k i = N_round k) ∧
      (8 * γ * sys.L * sys.obj sys.w0 / Real.sqrt ((sys.r : ℝ) * (K : ℝ)) +
        (4 / (γ * (sys.E : ℝ) ^ 2 * (K : ℝ) * Real.sqrt ((sys.r : ℝ) * (K : ℝ)))) *
          (∑ k ∈ Finset.range K, U_round k) +
        (4 / (γ * (sys.E : ℝ))) * Real.sqrt ((sys.r : ℝ) / (K : ℝ)) *
          ((1 / (γ * (sys.n : ℝ))) * Real.sqrt ((sys.r : ℝ) / (K : ℝ)) *
            (1 + 2 * (sys.n : ℝ) * (sys.E : ℝ) / 3 + (sys.n : ℝ)) +
            1 / (sys.r : ℝ) +
            ((sys.n : ℝ) - (sys.r : ℝ)) / ((sys.r : ℝ) * ((sys.n : ℝ) - 1))) * sys.σ ^ 2 +
        (4 * sys.L ^ 2 / ((sys.E : ℝ) * (K : ℝ))) *
          (1 + 4 * (sys.E : ℝ) +
            (2 / (γ * (sys.E : ℝ))) * Real.sqrt ((sys.r : ℝ) / (K : ℝ)) *
              (1 + 2 * (sys.E : ℝ) ^ 2 *
                ((3 / (γ * (sys.E : ℝ) ^ 2)) * Real.sqrt ((sys.r : ℝ) / (K : ℝ)) +
                  2 * (2 + (3 / (γ ^ 2 * (sys.E : ℝ) ^ 2)) * ((sys.r : ℝ) / (K : ℝ))) *
                    ((2 / (3 * γ)) * Real.sqrt ((sys.r : ℝ) / (K : ℝ)) +
                      ((sys.n : ℝ) - (sys.r : ℝ)) / ((sys.r : ℝ) * ((sys.n : ℝ) - 1)))))) *
          (∑ k ∈ Finset.range K, N_round k) <
        ∑ k ∈ Finset.range K,
          fedAvgRoundWeight ζ K k * ∫ ω, ‖sys.grad (sys.globalIterate η k ω)‖ ^ 2 ∂μ) ∧
      (∫ ω, sys.obj (sys.globalIterate η 0 ω) ∂μ -
        (η * ((sys.E : ℝ) - 1) / 2) * ∫ ω, ‖sys.grad (sys.globalIterate η 0 ω)‖ ^ 2 ∂μ +
        4 * η ^ 2 * sys.L * (sys.E : ℝ) ^ 2 *
          (((sys.n : ℝ) - (sys.r : ℝ)) / ((sys.r : ℝ) * ((sys.n : ℝ) - 1)) +
            2 * η * sys.L * (sys.E : ℝ) / 3) *
          ((sys.n : ℝ)⁻¹ * ∑ i : Fin sys.n,
            ∫ ω, ‖sys.gradF i (sys.globalIterate η 0 ω)‖ ^ 2 ∂μ) +
        η ^ 2 * sys.L * (sys.E : ℝ) *
          (η * sys.L * (sys.E : ℝ) / (sys.n : ℝ) *
            (1 + 2 * (sys.n : ℝ) * (sys.E : ℝ) / 3 + (sys.n : ℝ)) +
            1 / (sys.r : ℝ) +
            ((sys.n : ℝ) - (sys.r : ℝ)) / ((sys.r : ℝ) * ((sys.n : ℝ) - 1))) * sys.σ ^ 2 +
        (η ^ 2 * sys.L / (2 * (sys.r : ℝ))) * U_round 0 +
        (η * sys.L ^ 2 / 2) *
          (1 + 2 * η * sys.L + 4 * (sys.E : ℝ) *
            (1 + 3 * η ^ 2 * sys.L ^ 2 + 2 * η * sys.L * (sys.E : ℝ) *
              (2 + 3 * η ^ 2 * sys.L ^ 2) *
              (2 * η * sys.L * (sys.E : ℝ) / 3 +
                ((sys.n : ℝ) - (sys.r : ℝ)) / ((sys.r : ℝ) * ((sys.n : ℝ) - 1))))) *
          N_round 0 <
        ∫ ω, sys.obj (sys.globalIterate η 1 ω) ∂μ) := by
  let μ := fedProductMeasure
  let sys := mkUnitQuadSystem 4 (by decide) (fun _ _ ↦ 1) 0
  have hobj_eq : ∀ w : ℝ, sys.obj w = (1 / 2 : ℝ) * w ^ 2 := mkUnitQuadSystem_obj 4 (by decide) _ 0
  have hgrad_eq : ∀ w : ℝ, sys.grad w = w := mkUnitQuadSystem_grad 4 (by decide) _ 0
  refine ⟨FedSampleSpace, inferInstance, Bool, inferInstance, μ, inferInstance, sys, ?_⟩
  intro γ K η ζ U_round N_round
  have hη_val : η = (1 / 20 : ℝ) := by
    change fedAvgStepSize 5 1 4 2 2 = (1 / 20 : ℝ); rw [fedAvgStepSize_apply]; norm_num
  have hζ_val : ζ = (16 / 375 : ℝ) := by
    change zetaParam η 1 4 2 2 = (16 / 375 : ℝ); rw [zetaParam_apply, hη_val]; norm_num
  have hU_round : ∀ k, U_round k = 1 := fun k ↦ by
    dsimp only [U_round]; rw [NoisyFedAvgSystem.uplinkRoundVar_apply, Fin.sum_univ_two]
    change (2 : ℝ)⁻¹ * ((1 : ℝ) ^ 2 + (1 : ℝ) ^ 2) = 1; norm_num
  have hN_round : ∀ k, N_round k = 0 := fun k ↦ by
    dsimp only [N_round]; rw [NoisyFedAvgSystem.downlinkRoundVar_apply, Fin.sum_univ_two]
    change (2 : ℝ)⁻¹ * ((0 : ℝ) + 0) = 0; norm_num
  have hloc_zero : ∀ τ i ω, sys.localIterateOfScale η 1 0 τ i ω = 0 := by
    intro τ; induction τ with
    | zero =>
      intro i ω; rw [NoisyFedAvgSystem.localIterateOfScale_zero,
        NoisyFedAvgSystem.globalIterateOfScale_zero]; exact add_zero 0
    | succ τ ih =>
      intro i ω; rw [NoisyFedAvgSystem.localIterateOfScale_succ, ih i ω,
        NoisyFedAvgSystem.gHatOfScale_def, ih i ω]
      change (0 : ℝ) - η • ((0 : ℝ) + rademacher 0 (ω (batchIdx 0 τ i))) = 0; simp [rademacher]
  have hw1 : ∀ ω, sys.globalIterate η 1 ω = -((2 : ℝ)⁻¹ • ∑ i : Fin 2, sys.e 0 i ω) := fun ω ↦ by
    rw [NoisyFedAvgSystem.globalIterate_apply, NoisyFedAvgSystem.globalIterateOfScale_succ_eq,
      NoisyFedAvgSystem.globalIterateOfScale_zero]
    have hg0 : ∀ τ i, sys.gHatOfScale η 1 0 τ i ω = 0 := fun τ i ↦ by
      rw [NoisyFedAvgSystem.gHatOfScale_def, hloc_zero τ i ω]
      change (0 : ℝ) + rademacher 0 (ω (batchIdx 0 τ i)) = 0; simp [rademacher]
    simp_rw [hg0]
    change (0 : ℝ) - η • ((2 : ℝ)⁻¹ • ∑ _i : Fin 2, ∑ _τ ∈ Finset.range 4, (0 : ℝ)) -
      (1 : ℝ) • ((2 : ℝ)⁻¹ • ∑ i : Fin 2, sys.e 0 i ω) = _; simp
  have he_sq_val : ∀ i : Fin 2, ∫ ω, ‖sys.e 0 i ω‖ ^ 2 ∂μ = 1 := fun i ↦
    (integral_norm_fedRademacher_sq 1 (uplinkIdx 0 i)).trans (by norm_num)
  have hw1_sq_int : ∫ ω, ‖sys.globalIterate η 1 ω‖ ^ 2 ∂μ = (1 / 2 : ℝ) := by
    have hpt : (fun ω ↦ ‖sys.globalIterate η 1 ω‖ ^ 2) =
        fun ω ↦ ‖(sys.n : ℝ)⁻¹ • ∑ i : Fin 2, sys.e 0 i ω‖ ^ 2 := by
      ext ω; rw [hw1, norm_neg]; norm_num
    rw [hpt, integral_avg_norm_sq_eq_of_pairwise_indepFun
      (sys.he_meas 0) (sys.he_L2 0) (sys.he_mean 0) (sys.he_pairwise 0),
      Fin.sum_univ_two, he_sq_val 0, he_sq_val 1]; norm_num
  have hgrad_w0 : ∫ ω, ‖sys.grad (sys.globalIterate η 0 ω)‖ ^ 2 ∂μ = 0 := by
    simp_rw [NoisyFedAvgSystem.globalIterate_apply, NoisyFedAvgSystem.globalIterateOfScale_zero,
      hgrad_eq]; change ∫ _ω : FedSampleSpace, ‖(0 : ℝ)‖ ^ 2 ∂μ = 0; simp
  have hgrad_w1 : ∫ ω, ‖sys.grad (sys.globalIterate η 1 ω)‖ ^ 2 ∂μ = (1 / 2 : ℝ) := by
    simp_rw [hgrad_eq]; exact hw1_sq_int
  have hobj_w0 : ∫ ω, sys.obj (sys.globalIterate η 0 ω) ∂μ = 0 := by
    simp_rw [NoisyFedAvgSystem.globalIterate_apply, NoisyFedAvgSystem.globalIterateOfScale_zero,
      hobj_eq]; change ∫ _ω : FedSampleSpace, (1 / 2 : ℝ) * (0 : ℝ) ^ 2 ∂μ = 0; simp
  have hobj_w1 : ∫ ω, sys.obj (sys.globalIterate η 1 ω) ∂μ = (1 / 4 : ℝ) := by
    have hpt : (fun ω ↦ sys.obj (sys.globalIterate η 1 ω)) =
        fun ω ↦ (1 / 2 : ℝ) * ‖sys.globalIterate η 1 ω‖ ^ 2 := by
      ext ω; rw [hobj_eq, Real.norm_eq_abs, sq_abs]
    rw [hpt, integral_const_mul, hw1_sq_int]; norm_num
  refine ⟨by norm_num, by decide, fedAvgMinRounds_five_two_le_one.trans (by norm_num),
    by rw [hη_val]; norm_num, by rw [hη_val]; change (1 / 20 : ℝ) * 1 * 4 ≤ 1 / 2; norm_num,
    fun k _ ↦ by rw [hU_round k]; change (1 : ℝ) ^ 2 = 1; norm_num,
    fun k _ ↦ (hN_round k).symm, ?_, ?_⟩
  · have hlhs_val : ∑ k ∈ Finset.range K,
        fedAvgRoundWeight ζ K k * ∫ ω, ‖sys.grad (sys.globalIterate η k ω)‖ ^ 2 ∂μ =
          (375 / 1532 : ℝ) := by
      change ∑ k ∈ Finset.range 2,
        fedAvgRoundWeight ζ 2 k * ∫ ω, ‖sys.grad (sys.globalIterate η k ω)‖ ^ 2 ∂μ = _
      rw [Finset.sum_range_succ, Finset.sum_range_one, hgrad_w0, hgrad_w1,
        fedAvgRoundWeight_apply, hζ_val, Finset.sum_range_succ, Finset.sum_range_one]; norm_num
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    rw [hlhs_val]; simp_rw [hU_round, hN_round, hobj_eq]; dsimp only [sys, γ, K]
    norm_num [Finset.sum_range_succ, hsqrt4]
  · have hgrad_i0 : ∀ i : Fin sys.n,
        ∫ ω, ‖sys.gradF i (sys.globalIterate η 0 ω)‖ ^ 2 ∂μ = 0 := fun _ ↦ by
      change ∫ _ω : FedSampleSpace, ‖(0 : ℝ)‖ ^ 2 ∂μ = 0; simp
    simp_rw [hobj_w0, hgrad_w0, hgrad_i0, hU_round 0, hN_round 0, hobj_w1, hη_val]
    dsimp only [sys]; norm_num

/-! ### Counterexample 2: Zero-noise regime (`σ = e_max = ν_max = 0`) omitting initialization -/

/-- Deterministic noise-free counterexample (`n = 2`, `r = 2`, `E = 2`, `L = 1`,
`f_i(w) = w ^ 2 / 2`, `σ = 0`, `N_sq = 0`, `U_sq = 0`, `w0 = 1`, `γ = 5`) on a genuine
`NoisyFedAvgSystem` with `0 < sys.obj sys.w0` and uniform channel-variance bounds `e_max = 0` and
`ν_max = 0`: for every round horizon `K ≥ 1` (which satisfies `fedAvgMinRounds 5 sys.r ≤ K`), the
ergodic squared gradient norm is strictly positive while the noise-only rate function
`(E⁻¹ * √(r / K)) * σ² + (E² * √(r * K))⁻¹ * e_max² + ν_max²` vanishes identically, refuting the
`Asymptotics.IsBigO Filter.atTop` bound without an initialization term. -/
theorem counterexample_coro_zero_sigma_omits_init :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (Ξ : Type) (_ : MeasurableSpace Ξ)
      (μ : Measure Ω) (_ : IsProbabilityMeasure μ) (sys : NoisyFedAvgSystem Ω Ξ ℝ μ),
      let γ : ℝ := 5
      let e_max : ℝ := 0
      let ν_max : ℝ := 0
      sys.n = 2 ∧ sys.r = 2 ∧ sys.E = 2 ∧ sys.L = 1 ∧ 4 < γ ∧ 0 < sys.obj sys.w0 ∧ sys.σ = 0 ∧
      (∀ k, sys.uplinkRoundVar k ≤ e_max ^ 2) ∧ (∀ k, sys.downlinkRoundVar k ≤ ν_max ^ 2) ∧
      (∀ K : ℕ, 1 ≤ K → fedAvgMinRounds γ sys.r ≤ (K : ℝ)) ∧
      (∀ K : ℕ, 1 ≤ K →
        let η := fedAvgStepSize γ sys.L sys.E sys.r K
        let ζ := zetaParam η sys.L sys.E sys.n sys.r
        0 < ∑ k ∈ Finset.range K,
          fedAvgRoundWeight ζ K k * ∫ ω, ‖sys.grad (sys.globalIterateOfScale η η k ω)‖ ^ 2 ∂μ) ∧
      ¬ Asymptotics.IsBigO Filter.atTop
        (fun K : ℕ ↦ ∑ k ∈ Finset.range K,
          fedAvgRoundWeight
            (zetaParam (fedAvgStepSize 5 sys.L sys.E sys.r K) sys.L sys.E sys.n sys.r) K k *
            ∫ ω, ‖sys.grad (sys.globalIterateOfScale (fedAvgStepSize 5 sys.L sys.E sys.r K)
              (fedAvgStepSize 5 sys.L sys.E sys.r K) k ω)‖ ^ 2 ∂μ)
        (fun K : ℕ ↦ ((sys.E : ℝ)⁻¹ * Real.sqrt ((sys.r : ℝ) / (K : ℝ))) * sys.σ ^ 2 +
          (((sys.E : ℝ) ^ 2 * Real.sqrt ((sys.r : ℝ) * (K : ℝ)))⁻¹) * e_max ^ 2 + ν_max ^ 2) := by
  let μ := fedProductMeasure
  let sys := mkUnitQuadSystem 2 (by decide) (fun _ _ ↦ 0) 1
  have hgrad_eq : ∀ w : ℝ, sys.grad w = w := mkUnitQuadSystem_grad 2 (by decide) _ 1
  refine ⟨FedSampleSpace, inferInstance, Bool, inferInstance, μ, inferInstance, sys, ?_⟩
  intro γ e_max ν_max
  have hobj0 : 0 < sys.obj sys.w0 := by
    rw [mkUnitQuadSystem_obj]; change 0 < (1 / 2 : ℝ) * (1 : ℝ) ^ 2; norm_num
  have hU_le : ∀ k, sys.uplinkRoundVar k ≤ e_max ^ 2 := fun _ ↦ by
    rw [NoisyFedAvgSystem.uplinkRoundVar_apply, Fin.sum_univ_two]
    change (2 : ℝ)⁻¹ * ((0 : ℝ) ^ 2 + (0 : ℝ) ^ 2) ≤ (0 : ℝ) ^ 2; norm_num
  have hN_le : ∀ k, sys.downlinkRoundVar k ≤ ν_max ^ 2 := fun _ ↦ by
    rw [NoisyFedAvgSystem.downlinkRoundVar_apply, Fin.sum_univ_two]
    change (2 : ℝ)⁻¹ * ((0 : ℝ) + 0) ≤ (0 : ℝ) ^ 2; norm_num
  have hmin : ∀ K : ℕ, 1 ≤ K → fedAvgMinRounds γ sys.r ≤ (K : ℝ) := fun K hK ↦
    fedAvgMinRounds_five_two_le_one.trans (Nat.one_le_cast.mpr hK)
  have hpos : ∀ K : ℕ, 1 ≤ K →
      0 < ∑ k ∈ Finset.range K,
        fedAvgRoundWeight
          (zetaParam (fedAvgStepSize γ sys.L sys.E sys.r K) sys.L sys.E sys.n sys.r) K k *
          ∫ ω, ‖sys.grad (sys.globalIterateOfScale (fedAvgStepSize γ sys.L sys.E sys.r K)
            (fedAvgStepSize γ sys.L sys.E sys.r K) k ω)‖ ^ 2 ∂μ := by
    intro K hK
    let η := fedAvgStepSize γ sys.L sys.E sys.r K
    let ζ := zetaParam η sys.L sys.E sys.n sys.r
    have h1ζ_pos : 0 < 1 + ζ := by
      linarith [zetaParam_fedAvgStepSize_pos (γ := 5) (by norm_num) sys.hL sys.hE sys.hn
        sys.hr1 sys.hrn hK]
    have hden_pos : 0 < ∑ j ∈ Finset.range K, (1 + ζ) ^ j :=
      Finset.sum_pos (fun j _ ↦ pow_pos h1ζ_pos j) ⟨0, Finset.mem_range.mpr hK⟩
    have hw_nn : ∀ k, 0 ≤ fedAvgRoundWeight ζ K k := fun k ↦ by
      rw [fedAvgRoundWeight_apply]; exact div_nonneg (pow_nonneg h1ζ_pos.le _) hden_pos.le
    have hw0_pos : 0 < fedAvgRoundWeight ζ K 0 := by
      rw [fedAvgRoundWeight_apply]; exact div_pos (pow_pos h1ζ_pos _) hden_pos
    have hgrad0 : ∫ ω, ‖sys.grad (sys.globalIterateOfScale η η 0 ω)‖ ^ 2 ∂μ = 1 := by
      simp_rw [NoisyFedAvgSystem.globalIterateOfScale_zero, hgrad_eq]
      change ∫ _ω : FedSampleSpace, ‖(1 : ℝ)‖ ^ 2 ∂μ = 1
      rw [integral_const, probReal_univ, one_smul]; norm_num
    have hterm0_pos : 0 < fedAvgRoundWeight ζ K 0 *
        ∫ ω, ‖sys.grad (sys.globalIterateOfScale η η 0 ω)‖ ^ 2 ∂μ := by
      rw [hgrad0, mul_one]; exact hw0_pos
    have hterm_nn : ∀ k ∈ Finset.range K, 0 ≤ fedAvgRoundWeight ζ K k *
        ∫ ω, ‖sys.grad (sys.globalIterateOfScale η η k ω)‖ ^ 2 ∂μ :=
      fun k _ ↦ mul_nonneg (hw_nn k) (integral_nonneg fun _ ↦ sq_nonneg _)
    exact hterm0_pos.trans_le (Finset.single_le_sum hterm_nn (Finset.mem_range.mpr hK))
  refine ⟨rfl, rfl, rfl, rfl, by norm_num, hobj0, rfl, hU_le, hN_le, hmin, hpos, fun hBigO ↦ ?_⟩
  rcases Asymptotics.isBigO_iff.mp hBigO with ⟨c, hc⟩
  rcases Filter.eventually_atTop.mp hc with ⟨N, hN⟩
  have hbd := hN (max N 1) (le_max_left N 1)
  have hrhs0 : ((sys.E : ℝ)⁻¹ * Real.sqrt ((sys.r : ℝ) / ((max N 1 : ℕ) : ℝ))) * sys.σ ^ 2 +
      (((sys.E : ℝ) ^ 2 * Real.sqrt ((sys.r : ℝ) * ((max N 1 : ℕ) : ℝ)))⁻¹) * e_max ^ 2 +
      ν_max ^ 2 = 0 := by dsimp only [sys, e_max, ν_max]; ring
  have hlhs_pos := hpos (max N 1) (le_max_right N 1)
  rw [hrhs0, norm_zero, mul_zero, Real.norm_of_nonneg hlhs_pos.le] at hbd; linarith

/-! ### Counterexample 3: Sequential correlation in multi-step second-moment inequalities -/

private noncomputable abbrev cosCounterexampleSystem :
    NoisyFedAvgSystem FedSampleSpace Bool ℝ fedProductMeasure :=
  mkRademacherFedAvgSystem (E := 2) (by decide)
    (fun _ w ↦ 1 + Real.cos w) (fun _ w ↦ -Real.sin w)
    (fun _ ↦ hasLipschitzGrad_one_add_cos) (fun _ w ↦ by linarith [Real.neg_one_le_cos w])
    (σ := 1) zero_le_one (fun _ _ ↦ 0) 0

private abbrev cosNoise (t : ℕ) (i : Fin 2) (ω : FedSampleSpace) : ℝ :=
  rademacher 1 (ω (batchIdx 0 t i))

private lemma cos_localIterate_zero (η c : ℝ) (i : Fin 2) (ω : FedSampleSpace) :
    cosCounterexampleSystem.localIterateOfScale η c 0 0 i ω = 0 := by
  rw [NoisyFedAvgSystem.localIterateOfScale_zero, NoisyFedAvgSystem.globalIterateOfScale_zero]
  exact add_zero 0

private lemma cos_gHat_zero (η c : ℝ) (i : Fin 2) (ω : FedSampleSpace) :
    cosCounterexampleSystem.gHatOfScale η c 0 0 i ω = cosNoise 0 i ω := by
  rw [NoisyFedAvgSystem.gHatOfScale_def, cos_localIterate_zero]
  change -Real.sin 0 + cosNoise 0 i ω = cosNoise 0 i ω; simp

private lemma cos_gradF_one (η c : ℝ) (i : Fin 2) (ω : FedSampleSpace) :
    cosCounterexampleSystem.gradF i (cosCounterexampleSystem.localIterateOfScale η c 0 1 i ω) =
      Real.sin η * cosNoise 0 i ω := by
  rw [NoisyFedAvgSystem.localIterateOfScale_succ, cos_localIterate_zero, cos_gHat_zero]
  change -Real.sin ((0 : ℝ) - η • rademacher 1 (ω (batchIdx 0 0 i))) =
    Real.sin η * rademacher 1 (ω (batchIdx 0 0 i))
  cases ω (batchIdx 0 0 i) <;> simp [rademacher, smul_eq_mul, Real.sin_neg]

private lemma cos_gHat_one (η c : ℝ) (i : Fin 2) (ω : FedSampleSpace) :
    cosCounterexampleSystem.gHatOfScale η c 0 1 i ω =
      Real.sin η * cosNoise 0 i ω + cosNoise 1 i ω := by
  rw [NoisyFedAvgSystem.gHatOfScale_def]
  change cosCounterexampleSystem.gradF i
    (cosCounterexampleSystem.localIterateOfScale η c 0 1 i ω) + cosNoise 1 i ω = _
  rw [cos_gradF_one]

private lemma cosCounterexample_single_client_gap (η c : ℝ) (hsin_pos : 0 < Real.sin η)
    (hsin_lt : Real.sin η < 2) (i : Fin 2) :
    (2 : ℝ) * (∑ t ∈ Finset.range 2,
        ∫ ω, ‖cosCounterexampleSystem.gradF i
          (cosCounterexampleSystem.localIterateOfScale η c 0 t i ω)‖ ^ 2 ∂fedProductMeasure) +
        (2 : ℝ) * cosCounterexampleSystem.σ ^ 2 <
      ∫ ω, ‖∑ t ∈ Finset.range 2, cosCounterexampleSystem.gHatOfScale η c 0 t i ω‖ ^ 2
        ∂fedProductMeasure := by
  have hξ_meas (t : ℕ) : Measurable (cosNoise t i) :=
    (measurable_rademacher 1).comp (measurable_pi_apply (batchIdx 0 t i))
  have hξ_L2 (t : ℕ) : MemLp (cosNoise t i) 2 fedProductMeasure :=
    memLp_two_fedRademacher 1 (batchIdx 0 t i)
  have hgrad_sum : ∑ t ∈ Finset.range 2,
        ∫ ω, ‖cosCounterexampleSystem.gradF i
          (cosCounterexampleSystem.localIterateOfScale η c 0 t i ω)‖ ^ 2 ∂fedProductMeasure =
      (Real.sin η) ^ 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : ∫ ω, ‖cosCounterexampleSystem.gradF i
        (cosCounterexampleSystem.localIterateOfScale η c 0 0 i ω)‖ ^ 2 ∂fedProductMeasure = 0 := by
      simp_rw [cos_localIterate_zero]
      change ∫ _ω : FedSampleSpace, ‖-Real.sin 0‖ ^ 2 ∂fedProductMeasure = 0; simp
    have h1 : (fun ω ↦ ‖cosCounterexampleSystem.gradF i
        (cosCounterexampleSystem.localIterateOfScale η c 0 1 i ω)‖ ^ 2) =
        fun _ ↦ (Real.sin η) ^ 2 := funext fun ω ↦ by
      rw [cos_gradF_one, norm_mul, mul_pow, norm_rademacher_sq, Real.norm_eq_abs, sq_abs]; norm_num
    rw [h0, zero_add, h1, integral_const, probReal_univ, one_smul]
  have hgHat_int : ∫ ω, ‖∑ t ∈ Finset.range 2, cosCounterexampleSystem.gHatOfScale η c 0 t i ω‖ ^ 2
        ∂fedProductMeasure = (1 + Real.sin η) ^ 2 + 1 := by
    have hsum_pt : ∀ ω, ∑ t ∈ Finset.range 2, cosCounterexampleSystem.gHatOfScale η c 0 t i ω =
        (1 + Real.sin η) * cosNoise 0 i ω + cosNoise 1 i ω := fun ω ↦ by
      rw [Finset.sum_range_succ, Finset.sum_range_one, cos_gHat_zero, cos_gHat_one]; ring
    simp_rw [hsum_pt]
    rw [integral_norm_mul_add_sq_of_indepFun (1 + Real.sin η)
        (indepFun_ne_fed (fun h ↦ by nomatch congrArg (fun x ↦ x.2.2.1) h)
          (measurable_rademacher 1) (measurable_rademacher 1))
        (hξ_meas 0) (hξ_meas 1) (hξ_L2 0) (hξ_L2 1) (integral_fedRademacher 1 (batchIdx 0 1 i)),
      integral_norm_fedRademacher_sq 1 (batchIdx 0 0 i),
      integral_norm_fedRademacher_sq 1 (batchIdx 0 1 i)]; ring
  rw [hgrad_sum, hgHat_int]
  change (2 : ℝ) * (Real.sin η) ^ 2 + (2 : ℝ) * (1 : ℝ) ^ 2 < (1 + Real.sin η) ^ 2 + 1
  nlinarith

/-- Smooth non-convex counterexample (`f_i(w) = 1 + cos w`, `L = 1`, `n = 2`, `r = 2`, `E = 2`,
`σ = 1`) on a genuine `NoisyFedAvgSystem`: under step size
`η = fedAvgStepSize 5 sys.L sys.E sys.r 2` satisfying `0 < η`, `η * sys.L * sys.E ≤ 1 / 2`, and
`fedAvgMinRounds 5 sys.r ≤ 2`, at round `k = 0` and local horizon `τ = 2 ≤ sys.E`, both the
client-averaged second-moment claim
`∫ ‖∑_{t < τ} uHat_{0,t}‖² ≤ τ ∑_{t < τ} ∫ ‖u_{0,t}‖² + τ σ² / n` and the single-client
second-moment claim
`∫ ‖∑_{t < τ} gHat_{0,t}^{(i)}‖² ≤ τ ∑_{t < τ} ∫ ‖∇f_i(w_{0,t}^{(i)})‖² + τ σ²` fail strictly
for every uplink scale `c : ℝ`. -/
theorem counterexample_appendix_c_second_moment_claims :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (Ξ : Type) (_ : MeasurableSpace Ξ)
      (μ : Measure Ω) (_ : IsProbabilityMeasure μ) (sys : NoisyFedAvgSystem Ω Ξ ℝ μ),
      let η := fedAvgStepSize 5 sys.L sys.E sys.r 2
      0 < η ∧ η * sys.L * (sys.E : ℝ) ≤ 1 / 2 ∧ fedAvgMinRounds 5 sys.r ≤ (2 : ℝ) ∧ 2 ≤ sys.E ∧
      ∀ c : ℝ,
        (2 : ℝ) * (∑ t ∈ Finset.range 2, ∫ ω, ‖sys.uTrueOfScale η c 0 t ω‖ ^ 2 ∂μ) +
            (2 : ℝ) * sys.σ ^ 2 / (sys.n : ℝ) <
          ∫ ω, ‖∑ t ∈ Finset.range 2, sys.uHatOfScale η c 0 t ω‖ ^ 2 ∂μ ∧
        ∀ i : Fin sys.n,
          (2 : ℝ) * (∑ t ∈ Finset.range 2,
              ∫ ω, ‖sys.gradF i (sys.localIterateOfScale η c 0 t i ω)‖ ^ 2 ∂μ) +
              (2 : ℝ) * sys.σ ^ 2 <
            ∫ ω, ‖∑ t ∈ Finset.range 2, sys.gHatOfScale η c 0 t i ω‖ ^ 2 ∂μ := by
  refine ⟨FedSampleSpace, inferInstance, Bool, inferInstance,
    fedProductMeasure, inferInstance, cosCounterexampleSystem, ?_⟩; intro η
  have hη_val : η = (1 / 10 : ℝ) := by
    change fedAvgStepSize 5 1 2 2 2 = (1 / 10 : ℝ); rw [fedAvgStepSize_apply]; norm_num
  have hsin_pos : 0 < Real.sin η := by
    rw [hη_val]; linarith [Real.sin_gt_sub_cube (x := (1 / 10 : ℝ)) (by norm_num)]
  have hsin_lt : Real.sin η < 2 := by
    rw [hη_val]; linarith [Real.sin_lt (x := (1 / 10 : ℝ)) (by norm_num)]
  refine ⟨by rw [hη_val]; norm_num,
    by rw [hη_val]; change (1 / 10 : ℝ) * 1 * (2 : ℝ) ≤ 1 / 2; norm_num,
    fedAvgMinRounds_five_two_le_one.trans (by norm_num), le_rfl,
    fun c ↦ ⟨?_, cosCounterexample_single_client_gap η c hsin_pos hsin_lt⟩⟩
  have hξ_meas (t : ℕ) (i : Fin 2) : Measurable (cosNoise t i) :=
    (measurable_rademacher 1).comp (measurable_pi_apply (batchIdx 0 t i))
  have hξ_L2 (t : ℕ) (i : Fin 2) : MemLp (cosNoise t i) 2 fedProductMeasure :=
    memLp_two_fedRademacher 1 (batchIdx 0 t i)
  have hξ_mean (t : ℕ) (i : Fin 2) : ∫ ω, cosNoise t i ω ∂fedProductMeasure = 0 :=
    integral_fedRademacher 1 (batchIdx 0 t i)
  have hξ_sq_val (t : ℕ) (i : Fin 2) : ∫ ω, ‖cosNoise t i ω‖ ^ 2 ∂fedProductMeasure = 1 :=
    (integral_norm_fedRademacher_sq 1 (batchIdx 0 t i)).trans (by norm_num)
  let s : ℕ → FedSampleSpace → ℝ := fun t ω ↦ (2 : ℝ)⁻¹ • ∑ i : Fin 2, cosNoise t i ω
  have hs_meas (t : ℕ) : Measurable (s t) :=
    (Finset.measurable_sum Finset.univ fun i _ ↦ hξ_meas t i).const_smul (2 : ℝ)⁻¹
  have hs_L2 (t : ℕ) : MemLp (s t) 2 fedProductMeasure := by
    have heq : s t = (2 : ℝ)⁻¹ • (cosNoise t 0 + cosNoise t 1) :=
      funext fun _ ↦ by simp [s, Fin.sum_univ_two]
    rw [heq]; exact ((hξ_L2 t 0).add (hξ_L2 t 1)).const_smul (2 : ℝ)⁻¹
  have hs1_mean : ∫ ω, s 1 ω ∂fedProductMeasure = 0 := by
    have heq : s 1 = fun ω ↦ (2 : ℝ)⁻¹ * (cosNoise 1 0 ω + cosNoise 1 1 ω) :=
      funext fun ω ↦ by simp [s, Fin.sum_univ_two]
    rw [heq, integral_const_mul, integral_add ((hξ_L2 1 0).integrable one_le_two)
      ((hξ_L2 1 1).integrable one_le_two), hξ_mean 1 0, hξ_mean 1 1]; ring
  have hs_sq (t : ℕ) : ∫ ω, ‖s t ω‖ ^ 2 ∂fedProductMeasure = (1 / 2 : ℝ) := by
    have havg := integral_avg_norm_sq_eq_of_pairwise_indepFun (hξ_meas t) (hξ_L2 t) (hξ_mean t)
      (fun {_ _} hij ↦ indepFun_ne_fed (fun h ↦ hij (Fin.ext (congrArg (fun x ↦ x.2.2.2) h)))
        (measurable_rademacher 1) (measurable_rademacher 1))
    rw [Fin.sum_univ_two, hξ_sq_val t 0, hξ_sq_val t 1] at havg
    have hpt2 : (fun ω ↦ ‖s t ω‖ ^ 2) =
        fun ω ↦ ‖((2 : ℕ) : ℝ)⁻¹ • ∑ i : Fin 2, cosNoise t i ω‖ ^ 2 := by ext ω; simp [s]
    rw [hpt2, havg]; norm_num
  have hs01_indep : IndepFun (s 0) (s 1) fedProductMeasure :=
    indepFun_of_disjoint_coords {idx | idx.2.2.1 = 0} (hs_meas 0) (hs_meas 1)
      (fun _ _ h ↦ by
        simp only [s, cosNoise]; congr 1
        exact Finset.sum_congr rfl fun i _ ↦ by rw [h (batchIdx 0 0 i) rfl])
      (fun _ _ h ↦ by
        simp only [s, cosNoise]; congr 1
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [h (batchIdx 0 1 i) (fun h0 ↦ by nomatch h0)])
  have huTrue_sum : ∑ t ∈ Finset.range 2,
        ∫ ω, ‖cosCounterexampleSystem.uTrueOfScale η c 0 t ω‖ ^ 2 ∂fedProductMeasure =
      (Real.sin η) ^ 2 * (1 / 2 : ℝ) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : ∫ ω, ‖cosCounterexampleSystem.uTrueOfScale η c 0 0 ω‖ ^ 2 ∂fedProductMeasure = 0 := by
      have hpt0 : ∀ ω, cosCounterexampleSystem.uTrueOfScale η c 0 0 ω = 0 := fun ω ↦ by
        rw [NoisyFedAvgSystem.uTrueOfScale_def]; simp_rw [cos_localIterate_zero]
        change (2 : ℝ)⁻¹ • ∑ _i : Fin 2, (-Real.sin 0) = 0; simp
      simp [hpt0]
    have h1 : (fun ω ↦ ‖cosCounterexampleSystem.uTrueOfScale η c 0 1 ω‖ ^ 2) =
        fun ω ↦ (Real.sin η) ^ 2 * ‖s 0 ω‖ ^ 2 := by
      ext ω
      have hpt1 : cosCounterexampleSystem.uTrueOfScale η c 0 1 ω = Real.sin η * s 0 ω := by
        rw [NoisyFedAvgSystem.uTrueOfScale_def, Fin.sum_univ_two, cos_gradF_one, cos_gradF_one]
        dsimp only [s]; simp only [Fin.sum_univ_two, smul_eq_mul, Nat.cast_ofNat]; ring
      rw [hpt1, norm_mul, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [h0, zero_add, h1, integral_const_mul, hs_sq 0]
  have huHat_int : ∫ ω, ‖∑ t ∈ Finset.range 2, cosCounterexampleSystem.uHatOfScale η c 0 t ω‖ ^ 2
        ∂fedProductMeasure = (1 + Real.sin η) ^ 2 * (1 / 2 : ℝ) + (1 / 2 : ℝ) := by
    have huHat_sum_pt : ∀ ω, ∑ t ∈ Finset.range 2, cosCounterexampleSystem.uHatOfScale η c 0 t ω =
        (1 + Real.sin η) * s 0 ω + s 1 ω := fun ω ↦ by
      rw [Finset.sum_range_succ, Finset.sum_range_one,
        NoisyFedAvgSystem.uHatOfScale_def, NoisyFedAvgSystem.uHatOfScale_def]
      simp_rw [cos_gHat_zero, cos_gHat_one, Finset.sum_add_distrib, ← Finset.mul_sum]
      change (2 : ℝ)⁻¹ * ∑ i : Fin 2, cosNoise 0 i ω +
          (2 : ℝ)⁻¹ * (Real.sin η * ∑ i : Fin 2, cosNoise 0 i ω + ∑ i : Fin 2, cosNoise 1 i ω) =
        (1 + Real.sin η) * ((2 : ℝ)⁻¹ * ∑ i : Fin 2, cosNoise 0 i ω) +
          (2 : ℝ)⁻¹ * ∑ i : Fin 2, cosNoise 1 i ω; ring
    simp_rw [huHat_sum_pt]
    rw [integral_norm_mul_add_sq_of_indepFun (1 + Real.sin η) hs01_indep (hs_meas 0) (hs_meas 1)
      (hs_L2 0) (hs_L2 1) hs1_mean, hs_sq 0, hs_sq 1]
  rw [huTrue_sum, huHat_int]
  change (2 : ℝ) * ((Real.sin η) ^ 2 * (1 / 2 : ℝ)) + (2 : ℝ) * (1 : ℝ) ^ 2 / (2 : ℝ) <
    (1 + Real.sin η) ^ 2 * (1 / 2 : ℝ) + (1 / 2 : ℝ)
  nlinarith

/-! ### Counterexample 4: Single-local-step (`E = 1`) witness for `(E - 1) / 2` -/

/-- On a genuine single-local-step `NoisyFedAvgSystem` (`E = 1`, `n = 2`, `r = 2`, `L = 1`,
`f_i(w) = w ^ 2 / 2`, `w0 = 1`, `σ = 0`, `ν = 0`, `e = 0`), for every `η > 0`:
1. `(η * (E - 1) / 2) * ∫ ‖∇f(w_0)‖² = 0 < (η * E / 4) * ∫ ‖∇f(w_0)‖²`, showing that the
   comparison `η * (E - 1) / 2 > η * E / 4` fails when `E = 1` (and cannot divide out
   `∫ ‖∇f(w_0)‖²`);
2. whenever `η * L * E ≤ 1 / 2`, the full-descent one-step bound with coefficient `-η * E / 2`
   holds on `globalIterateOfScale η η`. -/
theorem counterexample_step_563_single_local_step :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (Ξ : Type) (_ : MeasurableSpace Ξ)
      (μ : Measure Ω) (_ : IsProbabilityMeasure μ) (sys : NoisyFedAvgSystem Ω Ξ ℝ μ),
      sys.E = 1 ∧
      ∀ η : ℝ, 0 < η →
        ((η * ((sys.E : ℝ) - 1) / 2) *
            ∫ ω, ‖sys.grad (sys.globalIterateOfScale η η 0 ω)‖ ^ 2 ∂μ = 0 ∧
          0 < (η * (sys.E : ℝ) / 4) *
            ∫ ω, ‖sys.grad (sys.globalIterateOfScale η η 0 ω)‖ ^ 2 ∂μ) ∧
        (η * sys.L * (sys.E : ℝ) ≤ 1 / 2 →
          ∫ ω, sys.obj (sys.globalIterateOfScale η η 1 ω) ∂μ ≤
            ∫ ω, sys.obj (sys.globalIterateOfScale η η 0 ω) ∂μ -
              (η * (sys.E : ℝ) / 2) *
                ∫ ω, ‖sys.grad (sys.globalIterateOfScale η η 0 ω)‖ ^ 2 ∂μ) := by
  let sys := mkUnitQuadSystem 1 le_rfl (fun _ _ ↦ 0) 1
  have hobj_eq : ∀ w : ℝ, sys.obj w = (1 / 2 : ℝ) * w ^ 2 := mkUnitQuadSystem_obj 1 le_rfl _ 1
  have hgrad_eq : ∀ w : ℝ, sys.grad w = w := mkUnitQuadSystem_grad 1 le_rfl _ 1
  have hE1 : (sys.E : ℝ) = 1 := by change ((1 : ℕ) : ℝ) = 1; norm_num
  refine ⟨FedSampleSpace, inferInstance, Bool, inferInstance,
    fedProductMeasure, inferInstance, sys, rfl, fun η hη ↦ ?_⟩
  have hgrad0 : ∫ ω, ‖sys.grad (sys.globalIterateOfScale η η 0 ω)‖ ^ 2 ∂fedProductMeasure = 1 := by
    simp_rw [NoisyFedAvgSystem.globalIterateOfScale_zero, hgrad_eq]
    change ∫ _ω : FedSampleSpace, ‖(1 : ℝ)‖ ^ 2 ∂fedProductMeasure = 1
    rw [integral_const, probReal_univ, one_smul]; norm_num
  have hw1 : ∀ ω, sys.globalIterateOfScale η η 1 ω = 1 - η := fun ω ↦ by
    rw [NoisyFedAvgSystem.globalIterateOfScale_succ_eq,
      NoisyFedAvgSystem.globalIterateOfScale_zero]
    have hg0 : ∀ i : Fin 2, sys.gHatOfScale η η 0 0 i ω = 1 := fun i ↦ by
      rw [NoisyFedAvgSystem.gHatOfScale_def, NoisyFedAvgSystem.localIterateOfScale_zero,
        NoisyFedAvgSystem.globalIterateOfScale_zero]
      change ((1 : ℝ) + 0) + rademacher 0 (ω (batchIdx 0 0 i)) = 1; simp [rademacher]
    have he0 : ∀ i : Fin 2, sys.e 0 i ω = 0 := fun i ↦ by
      change rademacher 0 (ω (uplinkIdx 0 i)) = 0; simp [rademacher]
    change (1 : ℝ) - η • ((2 : ℝ)⁻¹ • ∑ i : Fin 2, ∑ τ ∈ Finset.range 1,
        sys.gHatOfScale η η 0 τ i ω) -
      η • ((2 : ℝ)⁻¹ • ∑ i : Fin 2, sys.e 0 i ω) = 1 - η
    simp_rw [Finset.sum_range_one, hg0, he0]; simp only [Fin.sum_univ_two, smul_eq_mul]; ring
  refine ⟨⟨by rw [hgrad0, hE1]; ring, by rw [hgrad0, hE1]; linarith⟩, fun hηLE ↦ ?_⟩
  rw [hgrad0, hE1]; simp_rw [hw1, NoisyFedAvgSystem.globalIterateOfScale_zero, hobj_eq]
  rw [integral_const, integral_const, probReal_univ, one_smul, one_smul]
  change (1 / 2 : ℝ) * (1 - η) ^ 2 ≤ (1 / 2 : ℝ) * (1 : ℝ) ^ 2 - (η * (1 : ℝ) / 2) * 1
  have hη_half : η ≤ 1 / 2 := by
    rw [hE1] at hηLE; change η * 1 * 1 ≤ 1 / 2 at hηLE; linarith
  nlinarith

end

end Papers.arxiv_2307_07406
