module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitri Rothermel, Thomas Schuster,
   "Development of a photothermal measurement model to determine layer thickness of
   multi-layered coating systems with unknown thermal properties", arXiv:2301.10050v1,
   https://arxiv.org/abs/2301.10050. Original paper Copyright (c) 2023 Dimitri Rothermel,
   Thomas Schuster, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties of any kind (Section 5 of CC BY 4.0; legal code:
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Countable.Defs
public import Mathlib.Data.Set.Countable
public import Papers.arxiv_2301_10050.ForwardInverse

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2301_10050.OneTwoLayer

/-!
# All-at-Once Ambiguity and Two-Step Calibration for Multi-Layered Coatings

Formalization of the all-at-once optimization non-uniqueness phenomenon, the sample-batch
partition into calibration and confirmation sets, the two-step thermal-parameter calibration and
layer-thickness confirmation procedure, and the decoupling and interfacial-effusivity
identifiability properties from Section 4.2 of Dimitri Rothermel and Thomas Schuster,
*"Development of a photothermal measurement model to determine layer thickness of multi-layered
coating systems with unknown thermal properties"* (`arXiv:2301.10050v1`), proved under standard
Lean axioms:

1. **All-at-once scaling ambiguity**: `allAtOnce_nonunique_minimizers` proves that every global
   minimizer $(\mathrm{pack}(\alpha^*, e^*), L^*)$ of `allAtOnceMisfit` on
   $\mathbb{R}_+^{2m+3} \times \mathbb{R}_+^{m+1}$ generates an injective, uncountable ray
   $c \mapsto (\mathrm{pack}(c^2 \alpha^*, e^*), c L^*)$ ($c > 0$) of distinct global minimizers.
2. **Sample splitting and two-step calibration**: universe-polymorphic batch projections
   `trainingSamples` and `confirmationSamples`, Step 1 calibration objective `calibrationMisfit`,
   optimality predicate `IsCalibratedParams`, classical minimizer selector `calibratedParams`,
   Step 2 confirmation predicate `IsConfirmedThickness`, and Euclidean $L^2$ confirmation metric
   `confirmationError`.
3. **Decoupling and effusivity identifiability**: `knownThickness_breaks_scaling_ambiguity`,
   concrete single-layer separation `stepOne_breaks_allAtOnce_scaling_ray` showing that Step 1
   strictly penalizes non-unit points along the all-at-once scaling ray, top-anchored and
   air-anchored reflection identifiability `effusivity_injective_of_top_effusivity` and
   `effusivity_uniquely_determined_of_air`, and a five-sample two-layer coating-on-substrate
   dataset witness `twoLayer_calibration_witness`.

## Main declarations

* `Papers.arxiv_2301_10050.allAtOnce_nonunique_minimizers`.
* `Papers.arxiv_2301_10050.trainingSamples`, `Papers.arxiv_2301_10050.confirmationSamples`,
  `Papers.arxiv_2301_10050.calibrationMisfit`, `Papers.arxiv_2301_10050.IsCalibratedParams`,
  `Papers.arxiv_2301_10050.calibratedParams`, `Papers.arxiv_2301_10050.IsConfirmedThickness`,
  `Papers.arxiv_2301_10050.confirmationError`.
* `Papers.arxiv_2301_10050.knownThickness_breaks_scaling_ambiguity`,
  `Papers.arxiv_2301_10050.stepOne_breaks_allAtOnce_scaling_ray`,
  `Papers.arxiv_2301_10050.effusivity_injective_of_top_effusivity`,
  `Papers.arxiv_2301_10050.effusivity_uniquely_determined_of_air`,
  `Papers.arxiv_2301_10050.twoLayer_calibration_witness`.

## Source correspondence

* `thermography_multi_layers_arXiv.tex` (`arXiv:2301.10050v1`):
  - Section 4.2 (`\label{allatonceApproach}`, lines 791–808): `allAtOnce_nonunique_minimizers`,
    `knownThickness_breaks_scaling_ambiguity`, `stepOne_breaks_allAtOnce_scaling_ray`,
    `effusivity_injective_of_top_effusivity`, `effusivity_uniquely_determined_of_air`.
  - Section 4.2 (`\label{error}`, lines 811–839): `trainingSamples`, `confirmationSamples`,
    `calibrationMisfit`, `IsCalibratedParams`, `calibratedParams`,
    `isCalibratedParams_of_attained`, `eq_forwardOp_of_isCalibratedParams_attained`,
    `IsConfirmedThickness`, `isConfirmedThickness_of_attained`,
    `eq_forwardOp_of_isConfirmedThickness_attained`, `confirmationError`,
    `twoLayer_calibration_witness`.

## Formalization Notes

In Section 4.2, the unnumbered display following `\eqref{allatonceApproach}` states invariance of
$\|F_n(p, L) - \varphi_{\mathrm{meas}}\|_2$ under $(p, L) \mapsto (\tilde{c}^2 p, \tilde{c} L)$
for $\tilde{c} > 0$. Because the ambient air effusivity $e_0 > 0$ is fixed outside $p$, rescaling
$e_1 \mapsto \tilde{c}^2 e_1$ alters the front air-coating reflection coefficient $R_0$ when
$\tilde{c} \neq 1$ (reflected here by `effusivity_uniquely_determined_of_air`), whereas the
iso-effusive scaling $(\alpha, e, L) \mapsto (\tilde{c}^2 \alpha, e, \tilde{c} L)$ yields the
exact continuum of global minimizers proved in `allAtOnce_nonunique_minimizers`; see `Errata.lean`.
-/

public section

namespace Papers.arxiv_2301_10050

section AllAtOnceAmbiguity

/-- Non-uniqueness of global minimizers for the all-at-once inverse problem: every global
minimizer $(\mathrm{pack}(\alpha^*, e^*), L^*) \in \mathbb{R}_+^{2m+3} \times \mathbb{R}_+^{m+1}$
of `allAtOnceMisfit` generates an injective, uncountable ray
$c \mapsto (\mathrm{pack}(c^2 \alpha^*, e^*), c L^*)$ ($c > 0$) of distinct global minimizers. -/
theorem allAtOnce_nonunique_minimizers (m q : ℕ) (e₀ : ℝ) (ω : Fin q → ℝ)
    (φ_meas : EuclideanSpace ℝ (Fin q))
    (α_star : Fin (m + 1) → ℝ) (e_star : Fin (m + 2) → ℝ) (L_star : Fin (m + 1) → ℝ)
    (hα : α_star ∈ posOrthant (m + 1)) (he : e_star ∈ posOrthant (m + 2))
    (hL : L_star ∈ posOrthant (m + 1))
    (hmin : ∀ p' ∈ posOrthant (2 * m + 3), ∀ L' ∈ posOrthant (m + 1),
      allAtOnceMisfit m q e₀ ω φ_meas (packThermalParams α_star e_star) L_star ≤
        allAtOnceMisfit m q e₀ ω φ_meas p' L') :
    let ray : ℝ → (Fin (2 * m + 3) → ℝ) × (Fin (m + 1) → ℝ) :=
      fun c ↦ (packThermalParams (c ^ 2 • α_star) e_star, c • L_star)
    (∀ c ∈ Set.Ioi (0 : ℝ),
      (ray c).1 ∈ posOrthant (2 * m + 3) ∧ (ray c).2 ∈ posOrthant (m + 1) ∧
      ∀ p' ∈ posOrthant (2 * m + 3), ∀ L' ∈ posOrthant (m + 1),
        allAtOnceMisfit m q e₀ ω φ_meas (ray c).1 (ray c).2 ≤
          allAtOnceMisfit m q e₀ ω φ_meas p' L') ∧
    Set.InjOn ray (Set.Ioi 0) ∧ Uncountable (ray '' Set.Ioi 0) ∧
    ¬ (ray '' Set.Ioi 0).Countable := by
  intro ray
  have hmem_min : ∀ c ∈ Set.Ioi (0 : ℝ),
      (ray c).1 ∈ posOrthant (2 * m + 3) ∧ (ray c).2 ∈ posOrthant (m + 1) ∧
      ∀ p' ∈ posOrthant (2 * m + 3), ∀ L' ∈ posOrthant (m + 1),
        allAtOnceMisfit m q e₀ ω φ_meas (ray c).1 (ray c).2 ≤
          allAtOnceMisfit m q e₀ ω φ_meas p' L' := by
    intro c hc
    have hc_pos : 0 < c := hc
    refine ⟨mem_posOrthant_packThermalParams_iff.mpr
      ⟨smul_mem_posOrthant hα (sq_pos_of_pos hc_pos), he⟩, smul_mem_posOrthant hL hc_pos,
      fun p' hp' L' hL' ↦ ?_⟩
    dsimp only [ray]
    rw [allAtOnceMisfit_diffusivity_thickness_scaling m q e₀ ω φ_meas α_star e_star L_star hc_pos]
    exact hmin p' hp' L' hL'
  have hinj : Set.InjOn ray (Set.Ioi 0) := by
    intro c₁ _ c₂ _ hpair
    have h0 : c₁ * L_star 0 = c₂ * L_star 0 := by
      simpa [ray, Pi.smul_apply, smul_eq_mul] using congrFun (Prod.ext_iff.mp hpair).2 0
    exact mul_right_cancel₀ (mem_posOrthant.mp hL 0).ne' h0
  have huncount : ¬ (ray '' Set.Ioi 0).Countable := by
    intro hcount
    have hsub_count : Countable (ray '' Set.Ioi 0) := hcount.to_subtype
    let f : Set.Ioi (0 : ℝ) → (ray '' Set.Ioi 0) :=
      fun x ↦ ⟨ray x.1, Set.mem_image_of_mem ray x.2⟩
    have hf_inj : Function.Injective f := fun x y hxy ↦
      Subtype.ext (hinj x.2 y.2 (Subtype.ext_iff.mp hxy))
    have hIoi_sub_count : Countable (Set.Ioi (0 : ℝ)) := hf_inj.countable
    have hle : Cardinal.mk (Set.Ioi (0 : ℝ)) ≤ Cardinal.aleph0 :=
      Cardinal.le_aleph0_iff_set_countable.mpr (Set.to_countable _)
    rw [Cardinal.mk_Ioi_real 0] at hle
    exact not_le_of_gt Cardinal.aleph0_lt_continuum hle
  exact ⟨hmem_min, hinj, not_countable_iff.mp huncount, huncount⟩

end AllAtOnceAmbiguity

section TwoStepCalibration

/-- Training (calibration) sample batch $S_1 = (s_1, \dots, s_{k_1})$ extracting the first $k_1$
entries ($k_1 \le k$) of a $k$-sample dataset. -/
def trainingSamples {α : Type*} (k k₁ : ℕ) (hk₁ : k₁ ≤ k) (samples : Fin k → α) : Fin k₁ → α :=
  fun j ↦ samples (Fin.castLE hk₁ j)

theorem trainingSamples_def {α : Type*} (k k₁ : ℕ) (hk₁ : k₁ ≤ k) (samples : Fin k → α) :
    trainingSamples k k₁ hk₁ samples = fun j ↦ samples (Fin.castLE hk₁ j) := by rfl

@[simp]
theorem trainingSamples_apply {α : Type*} (k k₁ : ℕ) (hk₁ : k₁ ≤ k) (samples : Fin k → α)
    (j : Fin k₁) : trainingSamples k k₁ hk₁ samples j = samples (Fin.castLE hk₁ j) := by rfl

/-- Test (confirmation) sample batch $S_2 = (s_{k_1+1}, \dots, s_k)$ extracting the remaining
$k - k_1 > 0$ entries ($k_1 < k$) of a $k$-sample dataset. -/
def confirmationSamples {α : Type*} (k k₁ : ℕ) (hk₁ : k₁ < k) (samples : Fin k → α) :
    Fin (k - k₁) → α :=
  fun j ↦ samples ⟨k₁ + j.1, by have := hk₁; omega⟩

theorem confirmationSamples_def {α : Type*} (k k₁ : ℕ) (hk₁ : k₁ < k) (samples : Fin k → α) :
    confirmationSamples k k₁ hk₁ samples =
      fun j ↦ samples ⟨k₁ + j.1, by have := hk₁; omega⟩ := by rfl

@[simp]
theorem confirmationSamples_apply {α : Type*} (k k₁ : ℕ) (hk₁ : k₁ < k) (samples : Fin k → α)
    (j : Fin (k - k₁)) :
    confirmationSamples k k₁ hk₁ samples j = samples ⟨k₁ + j.1, by have := hk₁; omega⟩ := by rfl

/-- Calibration least-squares misfit functional over the training batch $S_1$ ($k_1 \le k$):
$p \mapsto \sum_{j=1}^{k_1} \|F_{m+1}(p, L_j) - \varphi_{\tilde{T},\mathrm{meas},j}\|_2^2$. -/
noncomputable def calibrationMisfit (m q k k₁ : ℕ) (hk₁ : k₁ ≤ k) (e₀ : ℝ) (ω : Fin q → ℝ)
    (L_samples : Fin k → (Fin (m + 1) → ℝ)) (φ_samples : Fin k → EuclideanSpace ℝ (Fin q))
    (p : Fin (2 * m + 3) → ℝ) : ℝ :=
  ∑ j : Fin k₁,
    ‖forwardOp m q e₀ p ω (L_samples (Fin.castLE hk₁ j)) - φ_samples (Fin.castLE hk₁ j)‖ ^ 2

theorem calibrationMisfit_def (m q k k₁ : ℕ) (hk₁ : k₁ ≤ k) (e₀ : ℝ) (ω : Fin q → ℝ)
    (L_samples : Fin k → (Fin (m + 1) → ℝ)) (φ_samples : Fin k → EuclideanSpace ℝ (Fin q))
    (p : Fin (2 * m + 3) → ℝ) :
    calibrationMisfit m q k k₁ hk₁ e₀ ω L_samples φ_samples p =
      ∑ j : Fin k₁,
        ‖forwardOp m q e₀ p ω (L_samples (Fin.castLE hk₁ j)) -
          φ_samples (Fin.castLE hk₁ j)‖ ^ 2 := by rfl

/-- Representation of `calibrationMisfit` as the sum of per-sample `leastSquaresMisfit` terms
over `trainingSamples`. -/
theorem calibrationMisfit_eq_sum_trainingSamples (m q k k₁ : ℕ) (hk₁ : k₁ ≤ k) (e₀ : ℝ)
    (ω : Fin q → ℝ) (L_samples : Fin k → (Fin (m + 1) → ℝ))
    (φ_samples : Fin k → EuclideanSpace ℝ (Fin q)) (p : Fin (2 * m + 3) → ℝ) :
    calibrationMisfit m q k k₁ hk₁ e₀ ω L_samples φ_samples p =
      ∑ j : Fin k₁, leastSquaresMisfit m q e₀ p ω
        (trainingSamples k k₁ hk₁ φ_samples j) (trainingSamples k k₁ hk₁ L_samples j) := by
  rw [calibrationMisfit_def]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [leastSquaresMisfit_def]; simp

/-- Non-negativity of `calibrationMisfit`. -/
theorem calibrationMisfit_nonneg (m q k k₁ : ℕ) (hk₁ : k₁ ≤ k) (e₀ : ℝ) (ω : Fin q → ℝ)
    (L_samples : Fin k → (Fin (m + 1) → ℝ)) (φ_samples : Fin k → EuclideanSpace ℝ (Fin q))
    (p : Fin (2 * m + 3) → ℝ) :
    0 ≤ calibrationMisfit m q k k₁ hk₁ e₀ ω L_samples φ_samples p := by
  rw [calibrationMisfit_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Vanishing characterization of `calibrationMisfit` across all training samples. -/
theorem calibrationMisfit_eq_zero_iff (m q k k₁ : ℕ) (hk₁ : k₁ ≤ k) (e₀ : ℝ) (ω : Fin q → ℝ)
    (L_samples : Fin k → (Fin (m + 1) → ℝ)) (φ_samples : Fin k → EuclideanSpace ℝ (Fin q))
    (p : Fin (2 * m + 3) → ℝ) :
    calibrationMisfit m q k k₁ hk₁ e₀ ω L_samples φ_samples p = 0 ↔
      ∀ j : Fin k₁, forwardOp m q e₀ p ω (L_samples (Fin.castLE hk₁ j)) =
        φ_samples (Fin.castLE hk₁ j) := by
  rw [calibrationMisfit_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  refine ⟨fun hj j ↦ sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (hj j (Finset.mem_univ j)))), fun hj j _ ↦ ?_⟩
  rw [hj j, sub_self, norm_zero, sq, mul_zero]

/-- Global optimality predicate characterizing a calibrated thermal parameter vector
$\bar{p} \in \mathbb{R}_+^{2m+3}$ minimizing `calibrationMisfit` over $\mathbb{R}_+^{2m+3}$. -/
def IsCalibratedParams (m q k k₁ : ℕ) (hk₁ : k₁ ≤ k) (e₀ : ℝ) (ω : Fin q → ℝ)
    (L_samples : Fin k → (Fin (m + 1) → ℝ)) (φ_samples : Fin k → EuclideanSpace ℝ (Fin q))
    (p_bar : Fin (2 * m + 3) → ℝ) : Prop :=
  p_bar ∈ posOrthant (2 * m + 3) ∧
    IsMinOn (calibrationMisfit m q k k₁ hk₁ e₀ ω L_samples φ_samples)
      (posOrthant (2 * m + 3)) p_bar

theorem isCalibratedParams_def (m q k k₁ : ℕ) (hk₁ : k₁ ≤ k) (e₀ : ℝ) (ω : Fin q → ℝ)
    (L_samples : Fin k → (Fin (m + 1) → ℝ)) (φ_samples : Fin k → EuclideanSpace ℝ (Fin q))
    (p_bar : Fin (2 * m + 3) → ℝ) :
    IsCalibratedParams m q k k₁ hk₁ e₀ ω L_samples φ_samples p_bar ↔
      p_bar ∈ posOrthant (2 * m + 3) ∧
        IsMinOn (calibrationMisfit m q k k₁ hk₁ e₀ ω L_samples φ_samples)
          (posOrthant (2 * m + 3)) p_bar := by rfl

/-- Calibration operator selecting a global minimizer $\bar{p} \in \mathbb{R}_+^{2m+3}$ of
`calibrationMisfit` over the training batch whenever one exists, and defaulting to the positive
unit parameter vector $(1, \dots, 1) \in \mathbb{R}_+^{2m+3}$ otherwise. -/
noncomputable def calibratedParams (m q k k₁ : ℕ) (hk₁ : k₁ ≤ k) (e₀ : ℝ) (ω : Fin q → ℝ)
    (L_samples : Fin k → (Fin (m + 1) → ℝ))
    (φ_samples : Fin k → EuclideanSpace ℝ (Fin q)) : Fin (2 * m + 3) → ℝ := by
  classical
  exact if h : ∃ p, IsCalibratedParams m q k k₁ hk₁ e₀ ω L_samples φ_samples p
    then h.choose else fun _ ↦ 1

private theorem calibratedParams_eq_ite (m q k k₁ : ℕ) (hk₁ : k₁ ≤ k) (e₀ : ℝ) (ω : Fin q → ℝ)
    (L_samples : Fin k → (Fin (m + 1) → ℝ)) (φ_samples : Fin k → EuclideanSpace ℝ (Fin q)) :
    calibratedParams m q k k₁ hk₁ e₀ ω L_samples φ_samples =
      @dite _ (∃ p, IsCalibratedParams m q k k₁ hk₁ e₀ ω L_samples φ_samples p)
        (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ fun _ ↦ 1) := by rfl

/-- The parameter vector selected by `calibratedParams` always belongs to $\mathbb{R}_+^{2m+3}$. -/
theorem calibratedParams_mem_posOrthant (m q k k₁ : ℕ) (hk₁ : k₁ ≤ k) (e₀ : ℝ) (ω : Fin q → ℝ)
    (L_samples : Fin k → (Fin (m + 1) → ℝ)) (φ_samples : Fin k → EuclideanSpace ℝ (Fin q)) :
    calibratedParams m q k k₁ hk₁ e₀ ω L_samples φ_samples ∈ posOrthant (2 * m + 3) := by
  rw [calibratedParams_eq_ite]; split_ifs with h
  · exact (isCalibratedParams_def m q k k₁ hk₁ e₀ ω L_samples φ_samples h.choose).mp
      h.choose_spec |>.1
  · rw [mem_posOrthant]; exact fun _ ↦ one_pos

/-- Selection specification for `calibratedParams`: whenever a calibrated parameter vector exists
on $\mathbb{R}_+^{2m+3}$, `calibratedParams` returns a global minimizer of `calibrationMisfit`. -/
theorem calibratedParams_spec {m q k k₁ : ℕ} {hk₁ : k₁ ≤ k} {e₀ : ℝ} {ω : Fin q → ℝ}
    {L_samples : Fin k → (Fin (m + 1) → ℝ)} {φ_samples : Fin k → EuclideanSpace ℝ (Fin q)}
    (h : ∃ p, IsCalibratedParams m q k k₁ hk₁ e₀ ω L_samples φ_samples p) :
    IsCalibratedParams m q k k₁ hk₁ e₀ ω L_samples φ_samples
      (calibratedParams m q k k₁ hk₁ e₀ ω L_samples φ_samples) := by
  rw [calibratedParams_eq_ite]; split_ifs; exact h.choose_spec

/-- Exact calibration attainment: any positive thermal parameter vector $p \in \mathbb{R}_+^{2m+3}$
reproducing all training phase measurements achieves zero calibration misfit and is a calibrated
parameter vector. -/
theorem isCalibratedParams_of_attained {m q k k₁ : ℕ} {hk₁ : k₁ ≤ k} {e₀ : ℝ} {ω : Fin q → ℝ}
    {L_samples : Fin k → (Fin (m + 1) → ℝ)} {φ_samples : Fin k → EuclideanSpace ℝ (Fin q)}
    {p : Fin (2 * m + 3) → ℝ} (hp : p ∈ posOrthant (2 * m + 3))
    (hatt : ∀ j : Fin k₁,
      forwardOp m q e₀ p ω (L_samples (Fin.castLE hk₁ j)) = φ_samples (Fin.castLE hk₁ j)) :
    calibrationMisfit m q k k₁ hk₁ e₀ ω L_samples φ_samples p = 0 ∧
      IsCalibratedParams m q k k₁ hk₁ e₀ ω L_samples φ_samples p := by
  have hzero := (calibrationMisfit_eq_zero_iff m q k k₁ hk₁ e₀ ω L_samples φ_samples p).mpr hatt
  refine ⟨hzero, (isCalibratedParams_def m q k k₁ hk₁ e₀ ω L_samples φ_samples p).mpr ⟨hp, ?_⟩⟩
  intro p' _
  change calibrationMisfit m q k k₁ hk₁ e₀ ω L_samples φ_samples p ≤
    calibrationMisfit m q k k₁ hk₁ e₀ ω L_samples φ_samples p'
  rw [hzero]; exact calibrationMisfit_nonneg m q k k₁ hk₁ e₀ ω L_samples φ_samples p'

/-- Training-batch residual vanishing: when noiseless training measurements are generated by
$p_{\mathrm{true}} \in \mathbb{R}_+^{2m+3}$, every calibrated parameter vector $\bar{p}$ achieves
zero calibration misfit and reproduces all training phase measurements. -/
theorem eq_forwardOp_of_isCalibratedParams_attained {m q k k₁ : ℕ} {hk₁ : k₁ ≤ k}
    {e₀ : ℝ} {ω : Fin q → ℝ} {L_samples : Fin k → (Fin (m + 1) → ℝ)}
    {φ_samples : Fin k → EuclideanSpace ℝ (Fin q)} {p_true p_bar : Fin (2 * m + 3) → ℝ}
    (hp_true : p_true ∈ posOrthant (2 * m + 3))
    (hatt : ∀ j : Fin k₁,
      forwardOp m q e₀ p_true ω (L_samples (Fin.castLE hk₁ j)) = φ_samples (Fin.castLE hk₁ j))
    (hp_bar : IsCalibratedParams m q k k₁ hk₁ e₀ ω L_samples φ_samples p_bar) :
    calibrationMisfit m q k k₁ hk₁ e₀ ω L_samples φ_samples p_bar = 0 ∧
      ∀ j : Fin k₁,
        forwardOp m q e₀ p_bar ω (L_samples (Fin.castLE hk₁ j)) = φ_samples (Fin.castLE hk₁ j) := by
  rw [isCalibratedParams_def] at hp_bar
  have hle : calibrationMisfit m q k k₁ hk₁ e₀ ω L_samples φ_samples p_bar ≤
      calibrationMisfit m q k k₁ hk₁ e₀ ω L_samples φ_samples p_true := hp_bar.2 hp_true
  rw [(isCalibratedParams_of_attained hp_true hatt).1] at hle
  have hbar_zero := le_antisymm hle
    (calibrationMisfit_nonneg m q k k₁ hk₁ e₀ ω L_samples φ_samples p_bar)
  exact ⟨hbar_zero,
    (calibrationMisfit_eq_zero_iff m q k k₁ hk₁ e₀ ω L_samples φ_samples p_bar).mp hbar_zero⟩

/-- Predicate characterizing a confirmed coating thickness vector $\bar{L} \in \mathbb{R}_+^{m+1}$
solving the nonlinear least-squares thickness-determination problem at calibrated parameters
$\bar{p}$. -/
def IsConfirmedThickness (m q : ℕ) (e₀ : ℝ) (p_bar : Fin (2 * m + 3) → ℝ)
    (ω : Fin q → ℝ) (φ_meas : EuclideanSpace ℝ (Fin q)) (L_bar : Fin (m + 1) → ℝ) : Prop :=
  IsInverseMinimizer m q e₀ p_bar ω φ_meas L_bar

theorem isConfirmedThickness_def (m q : ℕ) (e₀ : ℝ) (p_bar : Fin (2 * m + 3) → ℝ)
    (ω : Fin q → ℝ) (φ_meas : EuclideanSpace ℝ (Fin q)) (L_bar : Fin (m + 1) → ℝ) :
    IsConfirmedThickness m q e₀ p_bar ω φ_meas L_bar ↔
      IsInverseMinimizer m q e₀ p_bar ω φ_meas L_bar := by rfl

/-- Exact confirmation optimality: any positive thickness vector $L \in \mathbb{R}_+^{m+1}$
reproducing $\varphi_{\tilde{T},\mathrm{meas}} = F_{m+1}(\bar{p}, L)$ is a confirmed thickness
minimizer. -/
theorem isConfirmedThickness_of_attained {m q : ℕ} {e₀ : ℝ} {p_bar : Fin (2 * m + 3) → ℝ}
    {ω : Fin q → ℝ} {φ_meas : EuclideanSpace ℝ (Fin q)} {L : Fin (m + 1) → ℝ}
    (hL : L ∈ posOrthant (m + 1)) (hatt : forwardOp m q e₀ p_bar ω L = φ_meas) :
    IsConfirmedThickness m q e₀ p_bar ω φ_meas L := by
  rw [isConfirmedThickness_def]; exact isInverseMinimizer_of_attained hL hatt

/-- Confirmation residual vanishing: when $\varphi_{\tilde{T},\mathrm{meas}} =
F_{m+1}(\bar{p}, L_{\mathrm{true}})$ for $L_{\mathrm{true}} \in \mathbb{R}_+^{m+1}$, every
confirmed thickness vector $\bar{L}$ achieves zero least-squares misfit and reproduces
$F_{m+1}(\bar{p}, \bar{L}) = \varphi_{\tilde{T},\mathrm{meas}}$. -/
theorem eq_forwardOp_of_isConfirmedThickness_attained {m q : ℕ} {e₀ : ℝ}
    {p_bar : Fin (2 * m + 3) → ℝ} {ω : Fin q → ℝ} {φ_meas : EuclideanSpace ℝ (Fin q)}
    {L_true L_bar : Fin (m + 1) → ℝ}
    (hL_true : L_true ∈ posOrthant (m + 1)) (hatt : forwardOp m q e₀ p_bar ω L_true = φ_meas)
    (hL_bar : IsConfirmedThickness m q e₀ p_bar ω φ_meas L_bar) :
    leastSquaresMisfit m q e₀ p_bar ω φ_meas L_bar = 0 ∧
      forwardOp m q e₀ p_bar ω L_bar = φ_meas := by
  rw [isConfirmedThickness_def] at hL_bar
  exact eq_forwardOp_of_isInverseMinimizer_attained hL_true hatt hL_bar

/-- Confirmation squared Euclidean error $\sum_{j=k_1+1}^k \|\bar{L}_j - L_j\|_2^2$ over the
nonempty confirmation sample set $S_2$ ($k_1 < k$). -/
noncomputable def confirmationError (m k k₁ : ℕ) (hk₁ : k₁ < k)
    (L_samples L_bar : Fin k → (Fin (m + 1) → ℝ)) : ℝ :=
  ∑ j : Fin (k - k₁),
    ‖(WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm (L_bar ⟨k₁ + j.1, by have := hk₁; omega⟩) -
      (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm (L_samples ⟨k₁ + j.1, by have := hk₁; omega⟩)‖ ^ 2

theorem confirmationError_def (m k k₁ : ℕ) (hk₁ : k₁ < k)
    (L_samples L_bar : Fin k → (Fin (m + 1) → ℝ)) :
    confirmationError m k k₁ hk₁ L_samples L_bar =
      ∑ j : Fin (k - k₁),
        ‖(WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm (L_bar ⟨k₁ + j.1, by have := hk₁; omega⟩) -
          (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm
            (L_samples ⟨k₁ + j.1, by have := hk₁; omega⟩)‖ ^ 2 := by rfl

/-- Coordinate sum-of-squares expansion of `confirmationError`. -/
theorem confirmationError_eq_sum (m k k₁ : ℕ) (hk₁ : k₁ < k)
    (L_samples L_bar : Fin k → (Fin (m + 1) → ℝ)) :
    confirmationError m k k₁ hk₁ L_samples L_bar =
      ∑ j : Fin (k - k₁), ∑ i : Fin (m + 1),
        (L_bar ⟨k₁ + j.1, by have := hk₁; omega⟩ i -
          L_samples ⟨k₁ + j.1, by have := hk₁; omega⟩ i) ^ 2 := by
  rw [confirmationError_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [EuclideanSpace.real_norm_sq_eq]; simp [PiLp.sub_apply]

/-- Expression of `confirmationError` directly over `confirmationSamples`. -/
theorem confirmationError_eq_sum_confirmationSamples (m k k₁ : ℕ) (hk₁ : k₁ < k)
    (L_samples L_bar : Fin k → (Fin (m + 1) → ℝ)) :
    confirmationError m k k₁ hk₁ L_samples L_bar =
      ∑ j : Fin (k - k₁),
        ‖(WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm (confirmationSamples k k₁ hk₁ L_bar j) -
          (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm
            (confirmationSamples k k₁ hk₁ L_samples j)‖ ^ 2 := by
  rw [confirmationError_def]; simp

/-- Non-negativity of `confirmationError`. -/
theorem confirmationError_nonneg (m k k₁ : ℕ) (hk₁ : k₁ < k)
    (L_samples L_bar : Fin k → (Fin (m + 1) → ℝ)) :
    0 ≤ confirmationError m k k₁ hk₁ L_samples L_bar := by
  rw [confirmationError_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Vanishing characterization of `confirmationError`: for $k_1 < k$, the confirmation error
vanishes if and only if the reconstructed thicknesses coincide with the true sample thicknesses on
all confirmation samples. -/
theorem confirmationError_eq_zero_iff (m k k₁ : ℕ) (hk₁ : k₁ < k)
    (L_samples L_bar : Fin k → (Fin (m + 1) → ℝ)) :
    confirmationError m k k₁ hk₁ L_samples L_bar = 0 ↔
      ∀ j : Fin (k - k₁),
        L_bar ⟨k₁ + j.1, by have := hk₁; omega⟩ =
          L_samples ⟨k₁ + j.1, by have := hk₁; omega⟩ := by
  rw [confirmationError_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  refine ⟨fun hj j ↦ ?_, fun hj j _ ↦ by rw [hj j, sub_self, norm_zero, sq, mul_zero]⟩
  have hnorm := norm_eq_zero.mp (sq_eq_zero_iff.mp (hj j (Finset.mem_univ j)))
  exact (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm.injective (sub_eq_zero.mp hnorm)

end TwoStepCalibration

section DecouplingAndIdentifiability

/-- Known positive training thicknesses break the iso-effusive scaling ambiguity: for any
$L_{\mathrm{train}} \in \mathbb{R}_+^{m+1}$ and $c \in \mathbb{R}$, $c L_{\mathrm{train}} =
L_{\mathrm{train}}$ implies $c = 1$. -/
theorem knownThickness_breaks_scaling_ambiguity {m : ℕ} {L_train : Fin (m + 1) → ℝ}
    (hL : L_train ∈ posOrthant (m + 1)) {c : ℝ} (hscale : c • L_train = L_train) : c = 1 := by
  have h0 : c * L_train 0 = 1 * L_train 0 := by
    simpa [Pi.smul_apply, smul_eq_mul] using congrFun hscale 0
  exact mul_right_cancel₀ (mem_posOrthant.mp hL 0).ne' h0

/-- Concrete single-layer separation demonstrating how fixing known training thicknesses in
`calibrationMisfit` eliminates the all-at-once scaling ambiguity: at $c = 1 / 2$, the rescaled
pair $(\mathrm{pack}(c^2 \alpha, e), c L_1)$ achieves zero `allAtOnceMisfit`, whereas holding the
known sample thickness $L_1$ fixed gives strictly positive `calibrationMisfit` and excludes
$\mathrm{pack}(c^2 \alpha, e)$ from `IsCalibratedParams`. -/
theorem stepOne_breaks_allAtOnce_scaling_ray :
    let e₀ : ℝ := 1
    let α : Fin 1 → ℝ := ![1]
    let e : Fin 2 → ℝ := ![1, 2]
    let L_samples : Fin 2 → (Fin 1 → ℝ) := fun _ ↦ ![1]
    let ω : Fin 1 → ℝ := ![Real.pi ^ 2 / 8]
    let φ_samples : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      fun j ↦ forwardOp 0 1 e₀ (packThermalParams α e) ω (L_samples j)
    let c : ℝ := 1 / 2
    let hk₁ : 1 ≤ 2 := by decide
    0 < c ∧ c ≠ 1 ∧
      packThermalParams (c ^ 2 • α) e ∈ posOrthant 3 ∧ c • L_samples 0 ∈ posOrthant 1 ∧
      allAtOnceMisfit 0 1 e₀ ω (φ_samples 0)
        (packThermalParams (c ^ 2 • α) e) (c • L_samples 0) = 0 ∧
      0 < calibrationMisfit 0 1 2 1 hk₁ e₀ ω L_samples φ_samples
        (packThermalParams (c ^ 2 • α) e) ∧
      ¬ IsCalibratedParams 0 1 2 1 hk₁ e₀ ω L_samples φ_samples
        (packThermalParams (c ^ 2 • α) e) := by
  intro e₀ α e L_samples ω φ_samples c hk₁
  have hc : 0 < c := by dsimp only [c]; norm_num
  have hc_ne : c ≠ 1 := by dsimp only [c]; norm_num
  have hα : α ∈ posOrthant 1 := by
    rw [mem_posOrthant]; intro i; fin_cases i; dsimp only [α]; norm_num
  have he : e ∈ posOrthant 2 := by
    rw [mem_posOrthant]; intro i; fin_cases i <;> (dsimp only [e]; norm_num)
  have hp_true : packThermalParams α e ∈ posOrthant 3 :=
    mem_posOrthant_packThermalParams_iff.mpr ⟨hα, he⟩
  have hp_scaled : packThermalParams (c ^ 2 • α) e ∈ posOrthant 3 :=
    mem_posOrthant_packThermalParams_iff.mpr ⟨smul_mem_posOrthant hα (sq_pos_of_pos hc), he⟩
  have hL0 : L_samples 0 ∈ posOrthant 1 := by
    rw [mem_posOrthant]; intro i; fin_cases i; dsimp only [L_samples]; norm_num
  have hL_scaled : c • L_samples 0 ∈ posOrthant 1 := smul_mem_posOrthant hL0 hc
  have hall : allAtOnceMisfit 0 1 e₀ ω (φ_samples 0)
      (packThermalParams (c ^ 2 • α) e) (c • L_samples 0) = 0 := by
    rw [allAtOnceMisfit_diffusivity_thickness_scaling 0 1 e₀ ω (φ_samples 0) α e (L_samples 0) hc,
      allAtOnceMisfit_def]
    dsimp only [φ_samples]; rw [sub_self, norm_zero, sq, mul_zero]
  have hφ0_pos : 0 < φ_samples 0 0 := by
    have hφ0 : φ_samples 0 0 = Real.arctan (Real.exp (-(Real.pi / 2)) / 3) :=
      oneLayer_inverseMinimizer_witness.2.2.2.1
    rw [hφ0]; exact Real.arctan_pos.mpr (by positivity)
  have hfwd_scaled :
      forwardOp 0 1 e₀ (packThermalParams (c ^ 2 • α) e) ω (L_samples 0) 0 = 0 := by
    rw [forwardOp_apply, thermalEffusivities_packThermalParams,
      thermalDiffusivities_packThermalParams]
    have hcα : c ^ 2 • α = ![(1 / 4 : ℝ)] := by
      ext i; fin_cases i; dsimp only [c, α]; simp; norm_num
    have hω0 : ω 0 = Real.pi ^ 2 / 8 := by dsimp only [ω]; norm_num
    rw [hcα, hω0]; dsimp only [e₀, e, L_samples]
    rw [oneLayer_phase_eq one_pos one_pos two_pos (by norm_num) one_pos (by positivity)]
    have hμ : diffusionLength (1 / 4) (Real.pi ^ 2 / 8) = 2 / Real.pi := by
      rw [diffusionLength_def]
      have hsq : 2 * (1 / 4 : ℝ) / (Real.pi ^ 2 / 8) = (2 / Real.pi) ^ 2 := by ring
      rw [hsq, Real.sqrt_sq (by positivity)]
    have hx : -2 * (1 : ℝ) / diffusionLength (1 / 4) (Real.pi ^ 2 / 8) = -Real.pi := by
      rw [hμ]; have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'; field_simp
    rw [hx, Real.sin_neg, Real.sin_pi, neg_zero, mul_zero, mul_zero, zero_div, Real.arctan_zero]
  have hcal_pos : 0 < calibrationMisfit 0 1 2 1 hk₁ e₀ ω L_samples φ_samples
      (packThermalParams (c ^ 2 • α) e) := by
    rw [calibrationMisfit_def, Fin.sum_univ_one, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
    have hcast0 : Fin.castLE hk₁ (0 : Fin 1) = 0 := rfl
    rw [hcast0, PiLp.sub_apply, hfwd_scaled, zero_sub, neg_sq]; exact sq_pos_of_pos hφ0_pos
  have hnot_cal : ¬ IsCalibratedParams 0 1 2 1 hk₁ e₀ ω L_samples φ_samples
      (packThermalParams (c ^ 2 • α) e) := by
    intro hcal
    rw [isCalibratedParams_def] at hcal
    have htrue_zero :=
      (isCalibratedParams_of_attained (hk₁ := hk₁) (L_samples := L_samples)
        (φ_samples := φ_samples) hp_true fun _ ↦ rfl).1
    have hle : calibrationMisfit 0 1 2 1 hk₁ e₀ ω L_samples φ_samples
        (packThermalParams (c ^ 2 • α) e) ≤
        calibrationMisfit 0 1 2 1 hk₁ e₀ ω L_samples φ_samples (packThermalParams α e) :=
      hcal.2 hp_true
    linarith
  exact ⟨hc, hc_ne, hp_scaled, hL_scaled, hall, hcal_pos, hnot_cal⟩

private lemma eq_of_reflectionCoeff_eq_left {e₁ e₁' e₀ : ℝ}
    (he₁ : 0 < e₁) (he₁' : 0 < e₁') (he₀ : 0 < e₀)
    (hr : reflectionCoeff e₁ e₀ = reflectionCoeff e₁' e₀) : e₁ = e₁' := by
  rcases lt_trichotomy e₁ e₁' with hlt | rfl | hgt
  · exact absurd hr (reflectionCoeff_strictMono_left he₁ he₀ hlt).ne
  · rfl
  · exact absurd hr.symm (reflectionCoeff_strictMono_left he₁' he₀ hgt).ne

private lemma eq_of_reflectionCoeff_eq_right {e₀ e₁ e₂ : ℝ}
    (he₀ : 0 < e₀) (he₁ : 0 < e₁) (he₂ : 0 < e₂)
    (hr : reflectionCoeff e₀ e₁ = reflectionCoeff e₀ e₂) : e₁ = e₂ := by
  rcases lt_trichotomy e₁ e₂ with hlt | rfl | hgt
  · exact absurd hr (reflectionCoeff_strictAnti_right he₀ he₁ hlt).ne'
  · rfl
  · exact absurd hr.symm (reflectionCoeff_strictAnti_right he₀ he₂ hgt).ne'

/-- Top-anchored interfacial reflection identifiability: if two positive effusivity profiles
$e, e' \in \mathbb{R}_+^{m+2}$ agree on the top-layer effusivity $e_1 = e_1'$ and induce identical
subsurface reflection coefficients $R(e_j, e_{j+1}) = R(e_j', e_{j+1}')$ across all $m + 1$
interfaces, then $e = e'$. -/
theorem effusivity_injective_of_top_effusivity (m : ℕ) {e e' : Fin (m + 2) → ℝ}
    (he : e ∈ posOrthant (m + 2)) (he' : e' ∈ posOrthant (m + 2)) (h0 : e 0 = e' 0)
    (hR : ∀ j : Fin (m + 1),
      reflectionCoeff (e j.castSucc) (e j.succ) = reflectionCoeff (e' j.castSucc) (e' j.succ)) :
    e = e' := by
  have he_pos := mem_posOrthant.mp he
  have he'_pos := mem_posOrthant.mp he'
  have hidx : ∀ (i : ℕ) (hi : i < m + 2), e ⟨i, hi⟩ = e' ⟨i, hi⟩ := by
    intro i
    induction i with
    | zero => intro _; exact h0
    | succ i ih =>
        intro hi
        let j : Fin (m + 1) := ⟨i, Nat.lt_of_succ_lt_succ hi⟩
        have hRj := hR j
        have hcast : e j.castSucc = e' j.castSucc := ih (Nat.lt_of_succ_lt hi)
        rw [hcast] at hRj
        exact eq_of_reflectionCoeff_eq_right (he'_pos j.castSucc) (he_pos j.succ)
          (he'_pos j.succ) hRj
  ext i; exact hidx i.1 i.isLt

/-- Air-anchored interfacial reflection identifiability: for positive ambient air effusivity
$e_0 > 0$, if two positive layer-effusivity profiles $e, e' \in \mathbb{R}_+^{m+2}$ induce
identical reflection coefficients $(R_0, R_1, \dots, R_{m+1})$ including the front air-coating
interface $R_0 = R(e_1, e_0)$, then $e = e'$. -/
theorem effusivity_uniquely_determined_of_air (m : ℕ) {e₀ : ℝ} {e e' : Fin (m + 2) → ℝ}
    (he₀ : 0 < e₀) (he : e ∈ posOrthant (m + 2)) (he' : e' ∈ posOrthant (m + 2))
    (hR₀ : reflectionCoeff (e 0) e₀ = reflectionCoeff (e' 0) e₀)
    (hR : ∀ j : Fin (m + 1),
      reflectionCoeff (e j.castSucc) (e j.succ) = reflectionCoeff (e' j.castSucc) (e' j.succ)) :
    e = e' :=
  effusivity_injective_of_top_effusivity m he he'
    (eq_of_reflectionCoeff_eq_left (mem_posOrthant.mp he 0) (mem_posOrthant.mp he' 0) he₀ hR₀) hR

end DecouplingAndIdentifiability

section Witnesses

/-- Concrete non-vacuity witness on a two-layer coating-on-substrate calibration and confirmation
dataset ($m = 1$, $q = 3$ frequencies, $k = 5$ samples split at $k_1 = 3$ with $1 < k_1 < k$ into
$3$ training samples and $2$ confirmation samples), verifying positive-orthant membership, sample
batch projections, interfacial reflection contrasts, $C^\infty$ smoothness of `forwardOp`, exact
all-at-once scaling degeneracy, calibration optimality of `calibratedParams`, confirmation
optimality, and zero confirmation error. -/
theorem twoLayer_calibration_witness :
    let k : ℕ := 5
    let k₁ : ℕ := 3
    let hk₁ : k₁ < k := by decide
    let e₀ : ℝ := 5
    let α : Fin 2 → ℝ := ![1 / 6250000, 1 / 1000000]
    let e : Fin 3 → ℝ := ![500, 1000, 22000]
    let p : Fin 5 → ℝ := packThermalParams α e
    let ω : Fin 3 → ℝ := ![20, 100, 200]
    let L_samples : Fin k → (Fin 2 → ℝ) :=
      ![![4 / 100000, 5 / 100000], ![5 / 100000, 5 / 100000], ![6 / 100000, 4 / 100000],
        ![5 / 100000, 6 / 100000], ![7 / 100000, 5 / 100000]]
    let φ_samples : Fin k → EuclideanSpace ℝ (Fin 3) :=
      fun j ↦ forwardOp 1 3 e₀ p ω (L_samples j)
    1 < k₁ ∧ k₁ < k ∧ 0 < e₀ ∧ p ∈ posOrthant 5 ∧ (∀ r, 0 < ω r) ∧
      (∀ j, L_samples j ∈ posOrthant 2) ∧
      trainingSamples k k₁ hk₁.le L_samples ⟨0, by decide⟩ = ![4 / 100000, 5 / 100000] ∧
      confirmationSamples k k₁ hk₁ L_samples ⟨0, by decide⟩ = ![5 / 100000, 6 / 100000] ∧
      reflectionCoeff (e 0) e₀ = 99 / 101 ∧ reflectionCoeff (e 0) (e 1) = -1 / 3 ∧
      reflectionCoeff (e 1) (e 2) = -21 / 23 ∧
      ContDiffAt ℝ ⊤ (fun L' : Fin 2 → ℝ ↦ forwardOp 1 3 e₀ p ω L') (L_samples 0) ∧
      allAtOnceMisfit 1 3 e₀ ω (φ_samples 0)
        (packThermalParams ((2 : ℝ) ^ 2 • α) e) ((2 : ℝ) • L_samples 0) = 0 ∧
      (2 : ℝ) • L_samples 0 ≠ L_samples 0 ∧
      IsCalibratedParams 1 3 k k₁ hk₁.le e₀ ω L_samples φ_samples p ∧
      IsCalibratedParams 1 3 k k₁ hk₁.le e₀ ω L_samples φ_samples
        (calibratedParams 1 3 k k₁ hk₁.le e₀ ω L_samples φ_samples) ∧
      calibrationMisfit 1 3 k k₁ hk₁.le e₀ ω L_samples φ_samples p = 0 ∧
      (∀ j : Fin (k - k₁), IsConfirmedThickness 1 3 e₀ p ω
        (confirmationSamples k k₁ hk₁ φ_samples j) (confirmationSamples k k₁ hk₁ L_samples j)) ∧
      confirmationError 1 k k₁ hk₁ L_samples L_samples = 0 := by
  intro k k₁ hk₁ e₀ α e p ω L_samples φ_samples
  have he₀ : 0 < e₀ := by dsimp only [e₀]; norm_num
  have hα : α ∈ posOrthant 2 := by
    rw [mem_posOrthant]; intro i; dsimp only [α]; fin_cases i <;> norm_num
  have he : e ∈ posOrthant 3 := by
    rw [mem_posOrthant]; intro i; dsimp only [e]; fin_cases i <;> norm_num
  have hp : p ∈ posOrthant 5 := mem_posOrthant_packThermalParams_iff.mpr ⟨hα, he⟩
  have hω : ∀ r, 0 < ω r := fun r ↦ by dsimp only [ω]; fin_cases r <;> norm_num
  have hL : ∀ j, L_samples j ∈ posOrthant 2 := fun j ↦ by
    rw [mem_posOrthant]; intro i; dsimp only [L_samples]; fin_cases j <;> fin_cases i <;> norm_num
  have htrain0 :
      trainingSamples k k₁ hk₁.le L_samples ⟨0, by decide⟩ = ![4 / 100000, 5 / 100000] := by
    rw [trainingSamples_apply]; rfl
  have hconf0 :
      confirmationSamples k k₁ hk₁ L_samples ⟨0, by decide⟩ = ![5 / 100000, 6 / 100000] := by
    rw [confirmationSamples_apply]; rfl
  have hR₀ : reflectionCoeff (e 0) e₀ = 99 / 101 := by
    rw [reflectionCoeff_eq_div (mem_posOrthant.mp he 0).ne']; dsimp only [e, e₀]; norm_num
  have hR₁ : reflectionCoeff (e 0) (e 1) = -1 / 3 := by
    rw [reflectionCoeff_eq_div (mem_posOrthant.mp he 0).ne']; dsimp only [e]; norm_num
  have hR₂ : reflectionCoeff (e 1) (e 2) = -21 / 23 := by
    rw [reflectionCoeff_eq_div (mem_posOrthant.mp he 1).ne']; dsimp only [e]; norm_num
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hscale_mis :
      allAtOnceMisfit 1 3 e₀ ω (φ_samples 0)
        (packThermalParams ((2 : ℝ) ^ 2 • α) e) ((2 : ℝ) • L_samples 0) = 0 := by
    rw [allAtOnceMisfit_diffusivity_thickness_scaling
      1 3 e₀ ω (φ_samples 0) α e (L_samples 0) h2, allAtOnceMisfit_def]
    change ‖forwardOp 1 3 e₀ p ω (L_samples 0) - φ_samples 0‖ ^ 2 = 0
    dsimp only [φ_samples]; rw [sub_self, norm_zero, sq, mul_zero]
  have hscale_ne : (2 : ℝ) • L_samples 0 ≠ L_samples 0 := fun heq ↦ by
    have h1 : (2 : ℝ) = 1 := knownThickness_breaks_scaling_ambiguity (hL 0) heq; norm_num at h1
  obtain ⟨hmis_cal, hcal⟩ :=
    isCalibratedParams_of_attained (hk₁ := hk₁.le) (L_samples := L_samples)
      (φ_samples := φ_samples) hp fun _ ↦ rfl
  have hconf : ∀ j : Fin (k - k₁), IsConfirmedThickness 1 3 e₀ p ω
      (confirmationSamples k k₁ hk₁ φ_samples j)
      (confirmationSamples k k₁ hk₁ L_samples j) := fun j ↦ by
    rw [confirmationSamples_apply, confirmationSamples_apply]
    exact isConfirmedThickness_of_attained (hL ⟨k₁ + j.1, by have := hk₁; omega⟩) rfl
  have herr : confirmationError 1 k k₁ hk₁ L_samples L_samples = 0 :=
    (confirmationError_eq_zero_iff 1 k k₁ hk₁ L_samples L_samples).mpr fun _ ↦ rfl
  exact ⟨by decide, hk₁, he₀, hp, hω, hL, htrain0, hconf0, hR₀, hR₁, hR₂,
    forwardOp_contDiffAt 1 3 he₀ hp hω (hL 0), hscale_mis, hscale_ne, hcal,
    calibratedParams_spec ⟨p, hcal⟩, hmis_cal, hconf, herr⟩

end Witnesses

end Papers.arxiv_2301_10050
