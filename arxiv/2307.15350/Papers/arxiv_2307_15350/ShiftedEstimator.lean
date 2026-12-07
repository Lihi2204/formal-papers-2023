module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Philip Kennerberg and Ernst C. Wit, "Optimal worst-risk minimization in structural equation models
with random coefficients", arXiv:2307.15350 (v3), https://arxiv.org/abs/2307.15350. Original paper
copyright (c) 2023 Philip Kennerberg and Ernst C. Wit, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2307_15350.BisectionEstimator

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Papers.arxiv_2307_15350.Counterexamples

/-!
# Shifted Pairwise Lagrange and Bisection Repair (`k = 2`, all `τ ≥ -1/2`)

Formalization of the sharp `τ`-shifted pairwise Lagrange and adaptive grid-bisection repair of
Theorems 1 and 2 for `k = 2` and arbitrary `τ ≥ -1/2` in Kennerberg and Wit (2023), *Optimal
worst-risk minimization in structural equation models with random coefficients*
(`arXiv:2307.15350v3`).

## Main declarations

- **Shifted constructive candidate reduction (`k = 2`, any `τ ≥ -1/2`)**:
  `shiftedConstructiveCandidateSet`, `shiftedConstructiveArgmin`, `shiftedPairFullNullSet`,
  `measurableSet_shiftedPairFullNullSet`, `volume_shiftedPairFullNullSet`,
  `shiftedConstructiveArgmin_eq_worstRiskMinimizersOfParam_of_two`,
  `tendsto_shiftedConstructiveArgmin_of_tendsto_envParam_of_two`,
  `ae_tendsto_shiftedConstructiveEstimator_of_two`,
  `ae_tendsto_semShiftedConstructiveEstimator_of_two`.
- **Shifted adaptive grid-bisection repair (`Algorithm 1` / `Theorem 2`, `k = 2`, any `τ ≥ -1/2`)**:
  `shiftedBisectionCandidateSet`, `shiftedBisectionArgmin`, `shiftedTotalBisectStepCount`,
  `tendsto_adaptiveShiftedBisectionArgmin_of_tendsto_envParam_of_two`,
  `ae_tendsto_shiftedBisectionEstimator_of_two`,
  `ae_tendsto_semShiftedBisectionEstimator_of_two`.
- **Sharp contrast witness (`k = 2, p = 2, τ = 1`)**:
  `exists_regular_shifted_repairs_literal_tau_ne_zero`.

## Source correspondence

From `arXiv_version.tex` (`arXiv:2307.15350v3`):
- Section 4.1 (`Theorem 1`, Eqs. (4.13)–(4.14), lines 503–527) and Section 4.2 (`Algorithm 1`,
  `Theorem 2`, lines 564–595): the literal pairwise Lagrange set `B_int` uses unshifted risks
  `R_{A_i}` and fails for `k = 2, τ ≠ 0` (`Counterexamples.lean`). Applying the pairwise Lagrange
  and adaptive-bisection constructions to the shifted risk parameters
  `shiftedEnvParam τ θ₀ (θ i) = (1 + τ) • θ i - τ • θ₀` recovers the exact finite-candidate
  reduction, `≤ 2 * p * c n` bisection bound, and almost-sure consistency for `k = 2` and all
  `τ ≥ -1/2` outside the Lebesgue-null set `shiftedPairFullNullSet p hp τ θ₀`.
-/

public section

namespace Papers.arxiv_2307_15350

open Filter MeasureTheory Matrix Polynomial ProbabilityTheory
open scoped Topology Function

section ShiftedConstructiveRepair

variable {Ω : Type*} {p k : ℕ}

lemma worstRiskSupOfParam_shifted_zero {τ : ℝ} (hτ : 0 ≤ 1 + τ) (θ₀ : EnvParam p)
    (θ : Fin k → EnvParam p) (hk : 0 < k) (β : Fin p → ℝ) :
    worstRiskSupOfParam 0 θ₀ (fun i ↦ shiftedEnvParam τ θ₀ (θ i)) hk β =
      worstRiskSupOfParam τ θ₀ θ hk β := by
  rw [worstRiskSupOfParam_eq_sup (by norm_num : (0 : ℝ) ≤ 1 + 0), worstRiskSupOfParam_eq_sup hτ]
  simp only [shiftedEnvParam_zero]

lemma worstRiskMinimizersOfParam_shifted_zero {τ : ℝ} (hτ : 0 ≤ 1 + τ) (θ₀ : EnvParam p)
    (θ : Fin k → EnvParam p) (hk : 0 < k) :
    worstRiskMinimizersOfParam 0 θ₀ (fun i ↦ shiftedEnvParam τ θ₀ (θ i)) hk =
      worstRiskMinimizersOfParam τ θ₀ θ hk := by
  have hobj : worstRiskSupOfParam 0 θ₀ (fun i ↦ shiftedEnvParam τ θ₀ (θ i)) hk =
      worstRiskSupOfParam τ θ₀ θ hk :=
    funext fun β ↦ worstRiskSupOfParam_shifted_zero hτ θ₀ θ hk β
  simp only [worstRiskMinimizersOfParam_def, hobj]

/-- Repaired `τ`-shifted constructive search space: applies the pairwise Lagrange intersection
construction to the shifted risks `shiftedEnvParam τ θ₀ (θ i) = (1 + τ) • θ i - τ • θ₀`. -/
noncomputable def shiftedConstructiveCandidateSet (τ : ℝ) (θ₀ : EnvParam p)
    (θ : Fin k → EnvParam p) (hk : 0 < k) : Set (Fin p → ℝ) :=
  constructiveCandidateSet 0 θ₀ (fun i ↦ shiftedEnvParam τ θ₀ (θ i)) hk

lemma shiftedConstructiveCandidateSet_def (τ : ℝ) (θ₀ : EnvParam p) (θ : Fin k → EnvParam p)
    (hk : 0 < k) :
    shiftedConstructiveCandidateSet τ θ₀ θ hk =
      constructiveCandidateSet 0 θ₀ (fun i ↦ shiftedEnvParam τ θ₀ (θ i)) hk := (rfl)

lemma shiftedConstructiveCandidateSet_eq_union (τ : ℝ) (θ₀ : EnvParam p) (θ : Fin k → EnvParam p)
    (hk : 0 < k) :
    shiftedConstructiveCandidateSet τ θ₀ θ hk =
      inflexionSet τ θ₀ θ ∪ intersectionSet (fun i ↦ shiftedEnvParam τ θ₀ (θ i)) := by
  rw [shiftedConstructiveCandidateSet_def,
    constructiveCandidateSet_eq_union (by norm_num : (0 : ℝ) ≤ 1 + 0)]
  congr 1; ext β; simp [inflexionSet_def, inflexionPoint_def]

lemma shiftedConstructiveCandidateSet_zero (θ₀ : EnvParam p) (θ : Fin k → EnvParam p)
    (hk : 0 < k) :
    shiftedConstructiveCandidateSet 0 θ₀ θ hk = constructiveCandidateSet 0 θ₀ θ hk := by
  simp [shiftedConstructiveCandidateSet_def]

/-- Repaired `τ`-shifted constructive argmin set minimizing `worstRiskSupOfParam τ θ₀ θ hk` over
`shiftedConstructiveCandidateSet τ θ₀ θ hk`. -/
noncomputable def shiftedConstructiveArgmin (τ : ℝ) (θ₀ : EnvParam p) (θ : Fin k → EnvParam p)
    (hk : 0 < k) : Set (Fin p → ℝ) :=
  constructiveArgmin 0 θ₀ (fun i ↦ shiftedEnvParam τ θ₀ (θ i)) hk

lemma shiftedConstructiveArgmin_def (τ : ℝ) (θ₀ : EnvParam p) (θ : Fin k → EnvParam p)
    (hk : 0 < k) :
    shiftedConstructiveArgmin τ θ₀ θ hk =
      constructiveArgmin 0 θ₀ (fun i ↦ shiftedEnvParam τ θ₀ (θ i)) hk := (rfl)

lemma shiftedConstructiveArgmin_eq {τ : ℝ} (hτ : 0 ≤ 1 + τ) (θ₀ : EnvParam p)
    (θ : Fin k → EnvParam p) (hk : 0 < k) :
    shiftedConstructiveArgmin τ θ₀ θ hk =
      {β ∈ shiftedConstructiveCandidateSet τ θ₀ θ hk |
        ∀ β' ∈ shiftedConstructiveCandidateSet τ θ₀ θ hk,
          worstRiskSupOfParam τ θ₀ θ hk β ≤ worstRiskSupOfParam τ θ₀ θ hk β'} := by
  simp only [shiftedConstructiveArgmin_def, constructiveArgmin_def,
    shiftedConstructiveCandidateSet_def, worstRiskSupOfParam_shifted_zero hτ]

lemma shiftedConstructiveArgmin_zero (θ₀ : EnvParam p) (θ : Fin k → EnvParam p) (hk : 0 < k) :
    shiftedConstructiveArgmin 0 θ₀ θ hk = constructiveArgmin 0 θ₀ θ hk := by
  simp [shiftedConstructiveArgmin_def]

/-- Exceptional pair-parameter locus for the `τ`-shifted pairwise Lagrange construction at fixed
observational parameter `θ₀`. -/
noncomputable def shiftedPairFullNullSet (p : ℕ) (hp : 0 < p) (τ : ℝ) (θ₀ : EnvParam p) :
    Set (PairParam p) :=
  {φ | pairParamOf (shiftedEnvParam τ θ₀ (pairLeft φ))
      (shiftedEnvParam τ θ₀ (pairRight φ)) ∈ pairFullNullSet p hp}

lemma shiftedPairFullNullSet_def (p : ℕ) (hp : 0 < p) (τ : ℝ) (θ₀ : EnvParam p) :
    shiftedPairFullNullSet p hp τ θ₀ =
      {φ | pairParamOf (shiftedEnvParam τ θ₀ (pairLeft φ))
        (shiftedEnvParam τ θ₀ (pairRight φ)) ∈ pairFullNullSet p hp} := (rfl)

private lemma shiftedPairFullNullSet_eq_preimage (p : ℕ) (hp : 0 < p) (τ : ℝ) (θ₀ : EnvParam p) :
    shiftedPairFullNullSet p hp τ θ₀ =
      ((1 + τ) • ·) ⁻¹' ((fun φ : PairParam p ↦ φ + (-τ • pairParamOf θ₀ θ₀)) ⁻¹'
        pairFullNullSet p hp) := by
  ext φ
  have harg :
      pairParamOf (shiftedEnvParam τ θ₀ (pairLeft φ)) (shiftedEnvParam τ θ₀ (pairRight φ)) =
        (1 + τ) • φ + (-τ • pairParamOf θ₀ θ₀) := by
    ext idx
    rcases idx with idx | idx
    · have hl₁ : pairParamOf (shiftedEnvParam τ θ₀ (pairLeft φ))
          (shiftedEnvParam τ θ₀ (pairRight φ)) (Sum.inl idx) =
          shiftedEnvParam τ θ₀ (pairLeft φ) idx := by
        simpa [pairLeft_def] using congr_fun
          (pairLeft_pairParamOf (shiftedEnvParam τ θ₀ (pairLeft φ))
            (shiftedEnvParam τ θ₀ (pairRight φ))) idx
      have hl₀ : pairParamOf θ₀ θ₀ (Sum.inl idx) = θ₀ idx := by
        simpa [pairLeft_def] using congr_fun (pairLeft_pairParamOf θ₀ θ₀) idx
      rw [hl₁]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hl₀, shiftedEnvParam_def, Pi.sub_apply,
        pairLeft_def, Function.comp_apply]
      ring
    · have hr₁ : pairParamOf (shiftedEnvParam τ θ₀ (pairLeft φ))
          (shiftedEnvParam τ θ₀ (pairRight φ)) (Sum.inr idx) =
          shiftedEnvParam τ θ₀ (pairRight φ) idx := by
        simpa [pairRight_def] using congr_fun
          (pairRight_pairParamOf (shiftedEnvParam τ θ₀ (pairLeft φ))
            (shiftedEnvParam τ θ₀ (pairRight φ))) idx
      have hr₀ : pairParamOf θ₀ θ₀ (Sum.inr idx) = θ₀ idx := by
        simpa [pairRight_def] using congr_fun (pairRight_pairParamOf θ₀ θ₀) idx
      rw [hr₁]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hr₀, shiftedEnvParam_def, Pi.sub_apply,
        pairRight_def, Function.comp_apply]
      ring
  simp only [shiftedPairFullNullSet_def, Set.mem_preimage, Set.mem_ofPred_eq, harg]

theorem measurableSet_shiftedPairFullNullSet (p : ℕ) (hp : 0 < p) (τ : ℝ) (θ₀ : EnvParam p) :
    MeasurableSet (shiftedPairFullNullSet p hp τ θ₀) := by
  rw [shiftedPairFullNullSet_eq_preimage]
  exact ((measurableSet_pairFullNullSet p hp).preimage
    (continuous_id.add continuous_const).measurable).preimage
    (continuous_const_smul _).measurable

/-- For every fixed `θ₀` and `1 + τ ≠ 0` (in particular every `τ ≥ -1/2`), the exceptional locus
`shiftedPairFullNullSet p hp τ θ₀` has Lebesgue measure zero in `PairParam p`. -/
theorem volume_shiftedPairFullNullSet (p : ℕ) (hp : 0 < p) {τ : ℝ} (hτ : 1 + τ ≠ 0)
    (θ₀ : EnvParam p) :
    volume (shiftedPairFullNullSet p hp τ θ₀) = 0 := by
  rw [shiftedPairFullNullSet_eq_preimage, Measure.addHaar_preimage_smul volume hτ,
    measure_preimage_add_right volume (-τ • pairParamOf θ₀ θ₀) (pairFullNullSet p hp),
    volume_pairFullNullSet p hp, mul_zero]

private lemma tendsto_shiftedEnvParam {ι : Type*} {l : Filter ι} (τ : ℝ) {θ₀ θ₁ : EnvParam p}
    {θ₀_n θ₁_n : ι → EnvParam p} (ht₀ : Tendsto θ₀_n l (𝓝 θ₀)) (ht₁ : Tendsto θ₁_n l (𝓝 θ₁)) :
    Tendsto (fun n ↦ shiftedEnvParam τ (θ₀_n n) (θ₁_n n)) l (𝓝 (shiftedEnvParam τ θ₀ θ₁)) := by
  rw [tendsto_pi_nhds]; intro idx
  simp only [shiftedEnvParam_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  exact (tendsto_const_nhds.mul ((tendsto_pi_nhds.mp ht₁) idx)).sub
    (tendsto_const_nhds.mul ((tendsto_pi_nhds.mp ht₀) idx))

/-- **Exact shifted constructive reduction (`k = 2`, any `τ ≥ -1/2`)**: applying the pairwise
Lagrange intersection construction to `shiftedEnvParam τ θ₀ (θ i)` recovers the exact global
worst-risk minimizer set for every `τ` with `0 ≤ 1 + τ`. -/
theorem shiftedConstructiveArgmin_eq_worstRiskMinimizersOfParam_of_two (hp : 0 < p) {τ : ℝ}
    (hτ : 0 ≤ 1 + τ) (θ₀ : EnvParam p) (θ : Fin 2 → EnvParam p)
    (hpd : ∀ i : Fin 2, (symMatrixOf (shiftedEnvParam τ θ₀ (θ i))).PosDef)
    (hreg : IsRegularPairParam hp
      (pairParamOf (shiftedEnvParam τ θ₀ (θ 0)) (shiftedEnvParam τ θ₀ (θ 1)))) :
    shiftedConstructiveArgmin τ θ₀ θ (by omega) =
      worstRiskMinimizersOfParam τ θ₀ θ (by omega) := by
  rw [shiftedConstructiveArgmin_def,
    constructiveArgmin_eq_worstRiskMinimizersOfParam_of_two_zero hp θ₀
      (fun i ↦ shiftedEnvParam τ θ₀ (θ i)) hpd hreg,
    worstRiskMinimizersOfParam_shifted_zero hτ]

/-- **Deterministic shifted constructive consistency (`k = 2`, any `τ ≥ -1/2`)**. -/
theorem tendsto_shiftedConstructiveArgmin_of_tendsto_envParam_of_two {ι : Type*} {l : Filter ι}
    (hp : 0 < p) {τ : ℝ} (hτ : 0 ≤ 1 + τ) {θ₀ : EnvParam p} {θ : Fin 2 → EnvParam p}
    (hpd : ∀ i : Fin 2, (symMatrixOf (shiftedEnvParam τ θ₀ (θ i))).PosDef)
    (hreg : IsRegularPairParam hp
      (pairParamOf (shiftedEnvParam τ θ₀ (θ 0)) (shiftedEnvParam τ θ₀ (θ 1))))
    {β_star : Fin p → ℝ}
    (huniq : IsMinOn (worstRiskSupOfParam τ θ₀ θ (by omega)) Set.univ β_star)
    {θ₀_n : ι → EnvParam p} {θ_n : ι → Fin 2 → EnvParam p}
    (htend₀ : Tendsto θ₀_n l (𝓝 θ₀))
    (htend : ∀ i : Fin 2, Tendsto (fun n ↦ θ_n n i) l (𝓝 (θ i))) :
    (∀ᶠ n in l, shiftedConstructiveArgmin τ (θ₀_n n) (θ_n n) (by omega) =
        worstRiskMinimizersOfParam τ (θ₀_n n) (θ_n n) (by omega)) ∧
      (∀ᶠ n in l, (shiftedConstructiveArgmin τ (θ₀_n n) (θ_n n) (by omega)).Nonempty) ∧
      ∀ ε > 0, ∀ᶠ n in l, ∀ β ∈ shiftedConstructiveArgmin τ (θ₀_n n) (θ_n n) (by omega),
        euclidDist β β_star < ε := by
  have huniq' : IsMinOn
      (worstRiskSupOfParam 0 θ₀ (fun i ↦ shiftedEnvParam τ θ₀ (θ i)) (by omega)) Set.univ β_star :=
    fun β hβ ↦ by simpa only [worstRiskSupOfParam_shifted_zero hτ] using huniq hβ
  obtain ⟨heq, hne, hconv⟩ := tendsto_constructiveArgmin_of_tendsto_envParam_of_two_zero hp hpd hreg
    huniq' htend₀ (fun i ↦ tendsto_shiftedEnvParam τ htend₀ (htend i))
  refine ⟨heq.mono fun n hn ↦ ?_, hne, hconv⟩
  simpa only [shiftedConstructiveArgmin_def, worstRiskMinimizersOfParam_shifted_zero hτ] using hn

/-- **SLLN strong consistency of the shifted constructive estimator (`k = 2`, any `τ ≥ -1/2`)**. -/
theorem ae_tendsto_shiftedConstructiveEstimator_of_two [MeasurableSpace Ω] {μ : Measure Ω}
    (hp : 0 < p) {τ : ℝ} (hτ : 0 ≤ 1 + τ) {Y_samp : Fin 3 → ℕ → Ω → ℝ}
    {X_samp : Fin 3 → ℕ → Ω → Fin p → ℝ}
    (hY : ∀ e, MemLp (Y_samp e 0) 2 μ) (hX : ∀ e j, MemLp (fun ω ↦ X_samp e 0 ω j) 2 μ)
    (hindep : ∀ e, Pairwise ((· ⟂ᵢ[μ] ·) on fun t ω ↦ (Y_samp e t ω, X_samp e t ω)))
    (hident : ∀ e t,
      IdentDistrib (fun ω ↦ (Y_samp e t ω, X_samp e t ω)) (fun ω ↦ (Y_samp e 0 ω, X_samp e 0 ω))
        μ μ)
    (hpd : ∀ i : Fin 2, (symMatrixOf (shiftedEnvParam τ
      (popEnvParam μ (X_samp 0 0) (Y_samp 0 0))
      (popEnvParam μ (X_samp i.succ 0) (Y_samp i.succ 0)))).PosDef)
    (hreg : pairParamOf (popEnvParam μ (X_samp 1 0) (Y_samp 1 0))
      (popEnvParam μ (X_samp 2 0) (Y_samp 2 0)) ∉
      shiftedPairFullNullSet p hp τ (popEnvParam μ (X_samp 0 0) (Y_samp 0 0))) :
    ∃! β_star : Fin p → ℝ,
      IsMinOn (worstRiskSupOfParam τ (popEnvParam μ (X_samp 0 0) (Y_samp 0 0))
        (fun i : Fin 2 ↦ popEnvParam μ (X_samp i.succ 0) (Y_samp i.succ 0)) (by omega))
        Set.univ β_star ∧
      ∀ᵐ ω ∂μ,
        (∀ᶠ n : Fin 3 → ℕ in atTop,
          shiftedConstructiveArgmin τ (empEnvParam (X_samp 0) (Y_samp 0) (n 0) ω)
            (fun i : Fin 2 ↦ empEnvParam (X_samp i.succ) (Y_samp i.succ) (n i.succ) ω)
            (by omega) =
          worstRiskMinimizersOfParam τ (empEnvParam (X_samp 0) (Y_samp 0) (n 0) ω)
            (fun i : Fin 2 ↦ empEnvParam (X_samp i.succ) (Y_samp i.succ) (n i.succ) ω)
            (by omega)) ∧
        (∀ᶠ n : Fin 3 → ℕ in atTop,
          (shiftedConstructiveArgmin τ (empEnvParam (X_samp 0) (Y_samp 0) (n 0) ω)
            (fun i : Fin 2 ↦ empEnvParam (X_samp i.succ) (Y_samp i.succ) (n i.succ) ω)
            (by omega)).Nonempty) ∧
        ∀ ε > 0, ∀ᶠ n : Fin 3 → ℕ in atTop,
          ∀ β ∈ shiftedConstructiveArgmin τ (empEnvParam (X_samp 0) (Y_samp 0) (n 0) ω)
            (fun i : Fin 2 ↦ empEnvParam (X_samp i.succ) (Y_samp i.succ) (n i.succ) ω)
            (by omega),
            euclidDist β β_star < ε := by
  let θ₀ := popEnvParam μ (X_samp 0 0) (Y_samp 0 0)
  let θ : Fin 2 → EnvParam p := fun i ↦ popEnvParam μ (X_samp i.succ 0) (Y_samp i.succ 0)
  obtain ⟨β_star, hβ_min, hβ_uniq⟩ :=
    existsUnique_argmin_worstRiskSupOfParam hτ θ₀ θ (by omega) hpd
  refine ⟨β_star, ⟨hβ_min, ?_⟩, fun β' ⟨hβ', _⟩ ↦ hβ_uniq β' hβ'⟩
  have hreg' : IsRegularPairParam hp
      (pairParamOf (shiftedEnvParam τ θ₀ (θ 0)) (shiftedEnvParam τ θ₀ (θ 1))) := by
    apply isRegularPairParam_of_notMem_pairFullNullSet hp
    dsimp only [θ₀, θ]
    simpa only [shiftedPairFullNullSet_def, Set.mem_ofPred_eq, pairLeft_pairParamOf,
      pairRight_pairParamOf, Fin.succ_zero_eq_one, Fin.succ_one_eq_two] using hreg
  filter_upwards [ae_tendsto_multiEnvParam hY hX hindep hident] with ω hω
  exact tendsto_shiftedConstructiveArgmin_of_tendsto_envParam_of_two hp hτ hpd hreg' hβ_min
    ((tendsto_pi_nhds.mp hω) 0) (fun i ↦ (tendsto_pi_nhds.mp hω) i.succ)

/-- **SEM specialization of the repaired shifted constructive Theorem 1 (`k = 2`, any
`τ ≥ -1/2`)**: outside the Lebesgue-null set `shiftedPairFullNullSet p hp τ θ₀`, the shifted
finite-candidate estimator coincides eventually a.s. with the empirical global minimizer and
converges almost surely to the unique population worst-risk minimizer `β*`. -/
theorem ae_tendsto_semShiftedConstructiveEstimator_of_two [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hp : 0 < p) {τ : ℝ} (hτ : -1 / 2 ≤ τ)
    {B : Ω → Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ} (hB : Measurable B)
    {ε₀ : Ω → Fin (p + 1) → ℝ} {ε_env A_env : Fin 2 → Ω → Fin (p + 1) → ℝ}
    (hε_comp : ∀ i r, MemLp (fun ω ↦ ε_env i ω r) 2 μ)
    (hA_comp : ∀ i r, MemLp (fun ω ↦ A_env i ω r) 2 μ)
    (hlaw : ∀ i, IdentDistrib (fun ω ↦ (B ω, ε_env i ω)) (fun ω ↦ (B ω, ε₀ ω)) μ μ)
    (hce : ∀ i r s, μ[fun ω ↦ ε_env i ω r * A_env i ω s | sigmaMatrix B] =ᵐ[μ] 0)
    (hY₀ : MemLp (semTarget (semSolution B ε₀ 0)) 2 μ)
    (hX₀ : ∀ j, MemLp (fun ω ↦ semCovariate (semSolution B ε₀ 0) ω j) 2 μ)
    (hY_env : ∀ i, MemLp (semTarget (semSolution B (ε_env i) (A_env i))) 2 μ)
    (hX_env : ∀ i j, MemLp (fun ω ↦ semCovariate (semSolution B (ε_env i) (A_env i)) ω j) 2 μ)
    (hdet : ∀ i : Fin 2,
      (covSecondMoment μ (semCovariate (semSolution B (ε_env i) (A_env i))) -
        covSecondMoment μ (semCovariate (semSolution B ε₀ 0))).det ≠ 0)
    {Y_samp : Fin 3 → ℕ → Ω → ℝ} {X_samp : Fin 3 → ℕ → Ω → Fin p → ℝ}
    (hdist₀ : Y_samp 0 0 = semTarget (semSolution B ε₀ 0) ∧
      X_samp 0 0 = semCovariate (semSolution B ε₀ 0))
    (hdist_i : ∀ i : Fin 2, Y_samp i.succ 0 = semTarget (semSolution B (ε_env i) (A_env i)) ∧
      X_samp i.succ 0 = semCovariate (semSolution B (ε_env i) (A_env i)))
    (hindep : ∀ e, Pairwise ((· ⟂ᵢ[μ] ·) on fun t ω ↦ (Y_samp e t ω, X_samp e t ω)))
    (hident : ∀ e t,
      IdentDistrib (fun ω ↦ (Y_samp e t ω, X_samp e t ω)) (fun ω ↦ (Y_samp e 0 ω, X_samp e 0 ω))
        μ μ)
    (hreg : pairParamOf (popEnvParam μ (X_samp 1 0) (Y_samp 1 0))
      (popEnvParam μ (X_samp 2 0) (Y_samp 2 0)) ∉
      shiftedPairFullNullSet p hp τ (popEnvParam μ (X_samp 0 0) (Y_samp 0 0))) :
    ∃! β_star : Fin p → ℝ,
      IsMinOn (worstRiskSup τ
          (predRisk μ (semTarget (semSolution B ε₀ 0)) (semCovariate (semSolution B ε₀ 0)))
          (fun i : Fin 2 ↦ predRisk μ (semTarget (semSolution B (ε_env i) (A_env i)))
            (semCovariate (semSolution B (ε_env i) (A_env i)))) (by omega))
        Set.univ β_star ∧
      ∀ᵐ ω ∂μ,
        (∀ᶠ n : Fin 3 → ℕ in atTop,
          shiftedConstructiveArgmin τ (empEnvParam (X_samp 0) (Y_samp 0) (n 0) ω)
            (fun i : Fin 2 ↦ empEnvParam (X_samp i.succ) (Y_samp i.succ) (n i.succ) ω)
            (by omega) =
          worstRiskMinimizersOfParam τ (empEnvParam (X_samp 0) (Y_samp 0) (n 0) ω)
            (fun i : Fin 2 ↦ empEnvParam (X_samp i.succ) (Y_samp i.succ) (n i.succ) ω)
            (by omega)) ∧
        (∀ᶠ n : Fin 3 → ℕ in atTop,
          (shiftedConstructiveArgmin τ (empEnvParam (X_samp 0) (Y_samp 0) (n 0) ω)
            (fun i : Fin 2 ↦ empEnvParam (X_samp i.succ) (Y_samp i.succ) (n i.succ) ω)
            (by omega)).Nonempty) ∧
        ∀ ε > 0, ∀ᶠ n : Fin 3 → ℕ in atTop,
          ∀ β ∈ shiftedConstructiveArgmin τ (empEnvParam (X_samp 0) (Y_samp 0) (n 0) ω)
            (fun i : Fin 2 ↦ empEnvParam (X_samp i.succ) (Y_samp i.succ) (n i.succ) ω)
            (by omega),
            euclidDist β β_star < ε := by
  have hY : ∀ e, MemLp (Y_samp e 0) 2 μ := fun e ↦ by
    rcases Fin.eq_zero_or_eq_succ e with rfl | ⟨i, rfl⟩
    · rw [hdist₀.1]; exact hY₀
    · rw [(hdist_i i).1]; exact hY_env i
  have hX : ∀ e j, MemLp (fun ω ↦ X_samp e 0 ω j) 2 μ := fun e j ↦ by
    rcases Fin.eq_zero_or_eq_succ e with rfl | ⟨i, rfl⟩
    · rw [hdist₀.2]; exact hX₀ j
    · rw [(hdist_i i).2]; exact hX_env i j
  have hpd : ∀ i : Fin 2, (symMatrixOf (shiftedEnvParam τ
      (popEnvParam μ (X_samp 0 0) (Y_samp 0 0))
      (popEnvParam μ (X_samp i.succ 0) (Y_samp i.succ 0)))).PosDef := fun i ↦ by
    simp only [symMatrixOf_shiftedEnvParam, symMatrixOf_popEnvParam, hdist₀.2, (hdist_i i).2]
    have hpsd := sem_gramDelta_posSemidef hB (hε_comp i) (hA_comp i) hX₀ (hX_env i) (hlaw i)
      (hce i)
    exact sem_one_add_smul_sub_posDef μ _ _ hX₀
      (posDef_of_posSemidef_det_ne_zero hpsd (hdet i)) hτ
  obtain ⟨β_star, ⟨hmin, hae⟩, huniq⟩ :=
    ae_tendsto_shiftedConstructiveEstimator_of_two hp (by linarith) hY hX hindep hident hpd hreg
  have hobj_eq (β : Fin p → ℝ) :
      worstRiskSupOfParam τ (popEnvParam μ (X_samp 0 0) (Y_samp 0 0))
        (fun i : Fin 2 ↦ popEnvParam μ (X_samp i.succ 0) (Y_samp i.succ 0)) (by omega) β =
      worstRiskSup τ
        (predRisk μ (semTarget (semSolution B ε₀ 0)) (semCovariate (semSolution B ε₀ 0)))
        (fun i : Fin 2 ↦ predRisk μ (semTarget (semSolution B (ε_env i) (A_env i)))
          (semCovariate (semSolution B (ε_env i) (A_env i)))) (by omega) β := by
    have h0 : quadFormOfEnvParam (popEnvParam μ (X_samp 0 0) (Y_samp 0 0)) β =
        predRisk μ (semTarget (semSolution B ε₀ 0)) (semCovariate (semSolution B ε₀ 0)) β := by
      rw [hdist₀.1, hdist₀.2, predRisk_eq_quadFormOfEnvParam hY₀ hX₀]
    have hi (i : Fin 2) :
        quadFormOfEnvParam (popEnvParam μ (X_samp i.succ 0) (Y_samp i.succ 0)) β =
          predRisk μ (semTarget (semSolution B (ε_env i) (A_env i)))
            (semCovariate (semSolution B (ε_env i) (A_env i))) β := by
      rw [(hdist_i i).1, (hdist_i i).2, predRisk_eq_quadFormOfEnvParam (hY_env i) (hX_env i)]
    simp only [worstRiskSupOfParam_def, worstRiskSup_def, h0, hi]
  refine ⟨β_star, ⟨fun β hβ ↦ ?_, hae⟩, fun β' ⟨hβ', hae'⟩ ↦ huniq β' ⟨fun β hβ ↦ ?_, hae'⟩⟩
  · change worstRiskSup _ _ _ _ β_star ≤ worstRiskSup _ _ _ _ β
    rw [← hobj_eq β_star, ← hobj_eq β]; exact hmin hβ
  · change worstRiskSupOfParam _ _ _ _ β' ≤ worstRiskSupOfParam _ _ _ _ β
    rw [hobj_eq β', hobj_eq β]; exact hβ' hβ

end ShiftedConstructiveRepair

/-! ### Shifted Algorithm 1 Repair (`k = 2`, all `τ ≥ -1/2`) -/

section ShiftedBisectionRepair

variable {Ω : Type*} {p k : ℕ}

/-- Repaired `τ`-shifted Algorithm 1 candidate set applying pairwise grid-bisection to
`shiftedEnvParam τ θ₀ (θ i) = (1 + τ) • θ i - τ • θ₀`. -/
noncomputable def shiftedBisectionCandidateSet (τ : ℝ) (θ₀ : EnvParam p) (θ : Fin k → EnvParam p)
    (hk : 0 < k) (M : Fin k → Fin k → ℕ) (c : ℕ) : Set (Fin p → ℝ) :=
  bisectionCandidateSet 0 θ₀ (fun i ↦ shiftedEnvParam τ θ₀ (θ i)) hk M c

lemma shiftedBisectionCandidateSet_def (τ : ℝ) (θ₀ : EnvParam p) (θ : Fin k → EnvParam p)
    (hk : 0 < k) (M : Fin k → Fin k → ℕ) (c : ℕ) :
    shiftedBisectionCandidateSet τ θ₀ θ hk M c =
      bisectionCandidateSet 0 θ₀ (fun i ↦ shiftedEnvParam τ θ₀ (θ i)) hk M c := (rfl)

/-- Repaired `τ`-shifted Algorithm 1 argmin set minimizing `worstRiskSupOfParam τ θ₀ θ hk` over
`shiftedBisectionCandidateSet τ θ₀ θ hk M c`. -/
noncomputable def shiftedBisectionArgmin (τ : ℝ) (θ₀ : EnvParam p) (θ : Fin k → EnvParam p)
    (hk : 0 < k) (M : Fin k → Fin k → ℕ) (c : ℕ) : Set (Fin p → ℝ) :=
  bisectionArgmin 0 θ₀ (fun i ↦ shiftedEnvParam τ θ₀ (θ i)) hk M c

lemma shiftedBisectionArgmin_def (τ : ℝ) (θ₀ : EnvParam p) (θ : Fin k → EnvParam p) (hk : 0 < k)
    (M : Fin k → Fin k → ℕ) (c : ℕ) :
    shiftedBisectionArgmin τ θ₀ θ hk M c =
      bisectionArgmin 0 θ₀ (fun i ↦ shiftedEnvParam τ θ₀ (θ i)) hk M c := (rfl)

lemma shiftedBisectionArgmin_eq {τ : ℝ} (hτ : 0 ≤ 1 + τ) (θ₀ : EnvParam p)
    (θ : Fin k → EnvParam p) (hk : 0 < k) (M : Fin k → Fin k → ℕ) (c : ℕ) :
    shiftedBisectionArgmin τ θ₀ θ hk M c =
      {β ∈ shiftedBisectionCandidateSet τ θ₀ θ hk M c |
        ∀ β' ∈ shiftedBisectionCandidateSet τ θ₀ θ hk M c,
          worstRiskSupOfParam τ θ₀ θ hk β ≤ worstRiskSupOfParam τ θ₀ θ hk β'} := by
  simp only [shiftedBisectionArgmin_def, bisectionArgmin_def, shiftedBisectionCandidateSet_def,
    worstRiskSupOfParam_shifted_zero hτ]

/-- Total bisection steps executed by the shifted Algorithm 1 across all pairs `i < j`. -/
noncomputable def shiftedTotalBisectStepCount (τ : ℝ) (θ₀ : EnvParam p) (θ : Fin k → EnvParam p)
    (M : Fin k → Fin k → ℕ) (c : ℕ) : ℕ :=
  totalBisectStepCount (fun i ↦ shiftedEnvParam τ θ₀ (θ i)) M c

lemma shiftedTotalBisectStepCount_def (τ : ℝ) (θ₀ : EnvParam p) (θ : Fin k → EnvParam p)
    (M : Fin k → Fin k → ℕ) (c : ℕ) :
    shiftedTotalBisectStepCount τ θ₀ θ M c =
      totalBisectStepCount (fun i ↦ shiftedEnvParam τ θ₀ (θ i)) M c := (rfl)

/-- **Deterministic shifted adaptive-grid Algorithm 1 consistency (`k = 2`, any `τ ≥ -1/2`)**. -/
theorem tendsto_adaptiveShiftedBisectionArgmin_of_tendsto_envParam_of_two {ι : Type*} {l : Filter ι}
    (hp : 0 < p) {τ : ℝ} (hτ : 0 ≤ 1 + τ) {θ₀ : EnvParam p} {θ : Fin 2 → EnvParam p}
    (hpd : ∀ i : Fin 2, (symMatrixOf (shiftedEnvParam τ θ₀ (θ i))).PosDef)
    (hreg : IsRegularPairParam hp
      (pairParamOf (shiftedEnvParam τ θ₀ (θ 0)) (shiftedEnvParam τ θ₀ (θ 1))))
    {β_star : Fin p → ℝ}
    (huniq : IsMinOn (worstRiskSupOfParam τ θ₀ θ (by omega)) Set.univ β_star)
    {θ₀_n : ι → EnvParam p} {θ_n : ι → Fin 2 → EnvParam p}
    (htend₀ : Tendsto θ₀_n l (𝓝 θ₀))
    (htend : ∀ i : Fin 2, Tendsto (fun n ↦ θ_n n i) l (𝓝 (θ i)))
    {c : ι → ℕ} (hc : Tendsto c l atTop) :
    let M_n : ι → Fin 2 → Fin 2 → ℕ := fun n i j ↦
      adaptiveGridCount (lagrangePolyAt
        (pairParamOf (shiftedEnvParam τ (θ₀_n n) (θ_n n i))
          (shiftedEnvParam τ (θ₀_n n) (θ_n n j))))
    (∀ n, (shiftedBisectionArgmin τ (θ₀_n n) (θ_n n) (by omega) (M_n n) (c n)).Nonempty) ∧
      (∀ᶠ n in l, shiftedTotalBisectStepCount τ (θ₀_n n) (θ_n n) (M_n n) (c n) ≤ 2 * p * c n) ∧
      ∀ ε > 0, ∀ᶠ n in l,
        ∀ β ∈ shiftedBisectionArgmin τ (θ₀_n n) (θ_n n) (by omega) (M_n n) (c n),
          euclidDist β β_star < ε := by
  have huniq' : IsMinOn
      (worstRiskSupOfParam 0 θ₀ (fun i ↦ shiftedEnvParam τ θ₀ (θ i)) (by omega)) Set.univ β_star :=
    fun β hβ ↦ by simpa only [worstRiskSupOfParam_shifted_zero hτ] using huniq hβ
  exact tendsto_adaptiveBisectionArgmin_of_tendsto_envParam_of_two_zero hp hpd hreg huniq' htend₀
    (fun i ↦ tendsto_shiftedEnvParam τ htend₀ (htend i)) hc

/-- **SLLN strong consistency of the shifted Algorithm 1 (`k = 2`, any `τ ≥ -1/2`)**: outside the
Lebesgue-null locus `shiftedPairFullNullSet p hp τ θ₀`, for any `c n → ∞`, `shiftedBisectionArgmin`
is finite and nonempty, uses at most `2 * p * c n` bisection steps eventually a.s., and converges
almost surely to `β*`. -/
theorem ae_tendsto_shiftedBisectionEstimator_of_two [MeasurableSpace Ω] {μ : Measure Ω}
    (hp : 0 < p) {τ : ℝ} (hτ : 0 ≤ 1 + τ) {Y_samp : Fin 3 → ℕ → Ω → ℝ}
    {X_samp : Fin 3 → ℕ → Ω → Fin p → ℝ}
    (hY : ∀ e, MemLp (Y_samp e 0) 2 μ) (hX : ∀ e j, MemLp (fun ω ↦ X_samp e 0 ω j) 2 μ)
    (hindep : ∀ e, Pairwise ((· ⟂ᵢ[μ] ·) on fun t ω ↦ (Y_samp e t ω, X_samp e t ω)))
    (hident : ∀ e t,
      IdentDistrib (fun ω ↦ (Y_samp e t ω, X_samp e t ω)) (fun ω ↦ (Y_samp e 0 ω, X_samp e 0 ω))
        μ μ)
    (hpd : ∀ i : Fin 2, (symMatrixOf (shiftedEnvParam τ
      (popEnvParam μ (X_samp 0 0) (Y_samp 0 0))
      (popEnvParam μ (X_samp i.succ 0) (Y_samp i.succ 0)))).PosDef)
    (hreg : pairParamOf (popEnvParam μ (X_samp 1 0) (Y_samp 1 0))
      (popEnvParam μ (X_samp 2 0) (Y_samp 2 0)) ∉
      shiftedPairFullNullSet p hp τ (popEnvParam μ (X_samp 0 0) (Y_samp 0 0)))
    {c : (Fin 3 → ℕ) → ℕ} (hc : Tendsto c atTop atTop) :
    let empθ₀ := fun n ω ↦ empEnvParam (X_samp 0) (Y_samp 0) (n 0) ω
    let empθ := fun n ω (i : Fin 2) ↦ empEnvParam (X_samp i.succ) (Y_samp i.succ) (n i.succ) ω
    let M_n := fun n ω (i j : Fin 2) ↦
      adaptiveGridCount (lagrangePolyAt
        (pairParamOf (shiftedEnvParam τ (empθ₀ n ω) (empθ n ω i))
          (shiftedEnvParam τ (empθ₀ n ω) (empθ n ω j))))
    ∃! β_star : Fin p → ℝ,
      IsMinOn (worstRiskSupOfParam τ (popEnvParam μ (X_samp 0 0) (Y_samp 0 0))
        (fun i : Fin 2 ↦ popEnvParam μ (X_samp i.succ 0) (Y_samp i.succ 0)) (by omega))
        Set.univ β_star ∧
      ∀ᵐ ω ∂μ,
        (∀ n : Fin 3 → ℕ,
          (shiftedBisectionArgmin τ (empθ₀ n ω) (empθ n ω) (by omega) (M_n n ω) (c n)).Nonempty) ∧
        (∀ᶠ n : Fin 3 → ℕ in atTop,
          shiftedTotalBisectStepCount τ (empθ₀ n ω) (empθ n ω) (M_n n ω) (c n) ≤ 2 * p * c n) ∧
        ∀ ε > 0, ∀ᶠ n : Fin 3 → ℕ in atTop,
          ∀ β ∈ shiftedBisectionArgmin τ (empθ₀ n ω) (empθ n ω) (by omega) (M_n n ω) (c n),
            euclidDist β β_star < ε := by
  intro empθ₀ empθ M_n
  let θ₀ := popEnvParam μ (X_samp 0 0) (Y_samp 0 0)
  let θ : Fin 2 → EnvParam p := fun i ↦ popEnvParam μ (X_samp i.succ 0) (Y_samp i.succ 0)
  obtain ⟨β_star, hβ_min, hβ_uniq⟩ :=
    existsUnique_argmin_worstRiskSupOfParam hτ θ₀ θ (by omega) hpd
  refine ⟨β_star, ⟨hβ_min, ?_⟩, fun β' ⟨hβ', _⟩ ↦ hβ_uniq β' hβ'⟩
  have hreg' : IsRegularPairParam hp
      (pairParamOf (shiftedEnvParam τ θ₀ (θ 0)) (shiftedEnvParam τ θ₀ (θ 1))) := by
    apply isRegularPairParam_of_notMem_pairFullNullSet hp
    dsimp only [θ₀, θ]
    simpa only [shiftedPairFullNullSet_def, Set.mem_ofPred_eq, pairLeft_pairParamOf,
      pairRight_pairParamOf, Fin.succ_zero_eq_one, Fin.succ_one_eq_two] using hreg
  filter_upwards [ae_tendsto_multiEnvParam hY hX hindep hident] with ω hω
  exact tendsto_adaptiveShiftedBisectionArgmin_of_tendsto_envParam_of_two hp hτ hpd hreg' hβ_min
    ((tendsto_pi_nhds.mp hω) 0) (fun i ↦ (tendsto_pi_nhds.mp hω) i.succ) hc

/-- **SEM specialization of the repaired shifted Algorithm 1 (`Theorem 2`, `k = 2`, any
`τ ≥ -1/2`)**: outside `shiftedPairFullNullSet p hp τ θ₀`, for any `c n → ∞`,
`shiftedBisectionArgmin` with adaptive grid mesh is finite and nonempty, uses at most `2 * p * c n`
bisection steps eventually a.s., and converges almost surely to the unique population worst-risk
minimizer `β*`. -/
theorem ae_tendsto_semShiftedBisectionEstimator_of_two [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hp : 0 < p) {τ : ℝ} (hτ : -1 / 2 ≤ τ)
    {B : Ω → Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ} (hB : Measurable B)
    {ε₀ : Ω → Fin (p + 1) → ℝ} {ε_env A_env : Fin 2 → Ω → Fin (p + 1) → ℝ}
    (hε_comp : ∀ i r, MemLp (fun ω ↦ ε_env i ω r) 2 μ)
    (hA_comp : ∀ i r, MemLp (fun ω ↦ A_env i ω r) 2 μ)
    (hlaw : ∀ i, IdentDistrib (fun ω ↦ (B ω, ε_env i ω)) (fun ω ↦ (B ω, ε₀ ω)) μ μ)
    (hce : ∀ i r s, μ[fun ω ↦ ε_env i ω r * A_env i ω s | sigmaMatrix B] =ᵐ[μ] 0)
    (hY₀ : MemLp (semTarget (semSolution B ε₀ 0)) 2 μ)
    (hX₀ : ∀ j, MemLp (fun ω ↦ semCovariate (semSolution B ε₀ 0) ω j) 2 μ)
    (hY_env : ∀ i, MemLp (semTarget (semSolution B (ε_env i) (A_env i))) 2 μ)
    (hX_env : ∀ i j, MemLp (fun ω ↦ semCovariate (semSolution B (ε_env i) (A_env i)) ω j) 2 μ)
    (hdet : ∀ i : Fin 2,
      (covSecondMoment μ (semCovariate (semSolution B (ε_env i) (A_env i))) -
        covSecondMoment μ (semCovariate (semSolution B ε₀ 0))).det ≠ 0)
    {Y_samp : Fin 3 → ℕ → Ω → ℝ} {X_samp : Fin 3 → ℕ → Ω → Fin p → ℝ}
    (hdist₀ : Y_samp 0 0 = semTarget (semSolution B ε₀ 0) ∧
      X_samp 0 0 = semCovariate (semSolution B ε₀ 0))
    (hdist_i : ∀ i : Fin 2, Y_samp i.succ 0 = semTarget (semSolution B (ε_env i) (A_env i)) ∧
      X_samp i.succ 0 = semCovariate (semSolution B (ε_env i) (A_env i)))
    (hindep : ∀ e, Pairwise ((· ⟂ᵢ[μ] ·) on fun t ω ↦ (Y_samp e t ω, X_samp e t ω)))
    (hident : ∀ e t,
      IdentDistrib (fun ω ↦ (Y_samp e t ω, X_samp e t ω)) (fun ω ↦ (Y_samp e 0 ω, X_samp e 0 ω))
        μ μ)
    (hreg : pairParamOf (popEnvParam μ (X_samp 1 0) (Y_samp 1 0))
      (popEnvParam μ (X_samp 2 0) (Y_samp 2 0)) ∉
      shiftedPairFullNullSet p hp τ (popEnvParam μ (X_samp 0 0) (Y_samp 0 0)))
    {c : (Fin 3 → ℕ) → ℕ} (hc : Tendsto c atTop atTop) :
    let empθ₀ := fun n ω ↦ empEnvParam (X_samp 0) (Y_samp 0) (n 0) ω
    let empθ := fun n ω (i : Fin 2) ↦ empEnvParam (X_samp i.succ) (Y_samp i.succ) (n i.succ) ω
    let M_n := fun n ω (i j : Fin 2) ↦
      adaptiveGridCount (lagrangePolyAt
        (pairParamOf (shiftedEnvParam τ (empθ₀ n ω) (empθ n ω i))
          (shiftedEnvParam τ (empθ₀ n ω) (empθ n ω j))))
    ∃! β_star : Fin p → ℝ,
      IsMinOn (worstRiskSup τ
          (predRisk μ (semTarget (semSolution B ε₀ 0)) (semCovariate (semSolution B ε₀ 0)))
          (fun i : Fin 2 ↦ predRisk μ (semTarget (semSolution B (ε_env i) (A_env i)))
            (semCovariate (semSolution B (ε_env i) (A_env i)))) (by omega))
        Set.univ β_star ∧
      ∀ᵐ ω ∂μ,
        (∀ n : Fin 3 → ℕ,
          (shiftedBisectionArgmin τ (empθ₀ n ω) (empθ n ω) (by omega) (M_n n ω) (c n)).Nonempty) ∧
        (∀ᶠ n : Fin 3 → ℕ in atTop,
          shiftedTotalBisectStepCount τ (empθ₀ n ω) (empθ n ω) (M_n n ω) (c n) ≤ 2 * p * c n) ∧
        ∀ ε > 0, ∀ᶠ n : Fin 3 → ℕ in atTop,
          ∀ β ∈ shiftedBisectionArgmin τ (empθ₀ n ω) (empθ n ω) (by omega) (M_n n ω) (c n),
            euclidDist β β_star < ε := by
  intro empθ₀ empθ M_n
  have hY : ∀ e, MemLp (Y_samp e 0) 2 μ := fun e ↦ by
    rcases Fin.eq_zero_or_eq_succ e with rfl | ⟨i, rfl⟩
    · rw [hdist₀.1]; exact hY₀
    · rw [(hdist_i i).1]; exact hY_env i
  have hX : ∀ e j, MemLp (fun ω ↦ X_samp e 0 ω j) 2 μ := fun e j ↦ by
    rcases Fin.eq_zero_or_eq_succ e with rfl | ⟨i, rfl⟩
    · rw [hdist₀.2]; exact hX₀ j
    · rw [(hdist_i i).2]; exact hX_env i j
  have hpd : ∀ i : Fin 2, (symMatrixOf (shiftedEnvParam τ
      (popEnvParam μ (X_samp 0 0) (Y_samp 0 0))
      (popEnvParam μ (X_samp i.succ 0) (Y_samp i.succ 0)))).PosDef := fun i ↦ by
    simp only [symMatrixOf_shiftedEnvParam, symMatrixOf_popEnvParam, hdist₀.2, (hdist_i i).2]
    have hpsd := sem_gramDelta_posSemidef hB (hε_comp i) (hA_comp i) hX₀ (hX_env i) (hlaw i)
      (hce i)
    exact sem_one_add_smul_sub_posDef μ _ _ hX₀
      (posDef_of_posSemidef_det_ne_zero hpsd (hdet i)) hτ
  obtain ⟨β_star, ⟨hmin, hae⟩, huniq⟩ :=
    ae_tendsto_shiftedBisectionEstimator_of_two hp (by linarith) hY hX hindep hident hpd hreg hc
  have hobj_eq (β : Fin p → ℝ) :
      worstRiskSupOfParam τ (popEnvParam μ (X_samp 0 0) (Y_samp 0 0))
        (fun i : Fin 2 ↦ popEnvParam μ (X_samp i.succ 0) (Y_samp i.succ 0)) (by omega) β =
      worstRiskSup τ
        (predRisk μ (semTarget (semSolution B ε₀ 0)) (semCovariate (semSolution B ε₀ 0)))
        (fun i : Fin 2 ↦ predRisk μ (semTarget (semSolution B (ε_env i) (A_env i)))
          (semCovariate (semSolution B (ε_env i) (A_env i)))) (by omega) β := by
    have h0 : quadFormOfEnvParam (popEnvParam μ (X_samp 0 0) (Y_samp 0 0)) β =
        predRisk μ (semTarget (semSolution B ε₀ 0)) (semCovariate (semSolution B ε₀ 0)) β := by
      rw [hdist₀.1, hdist₀.2, predRisk_eq_quadFormOfEnvParam hY₀ hX₀]
    have hi (i : Fin 2) :
        quadFormOfEnvParam (popEnvParam μ (X_samp i.succ 0) (Y_samp i.succ 0)) β =
          predRisk μ (semTarget (semSolution B (ε_env i) (A_env i)))
            (semCovariate (semSolution B (ε_env i) (A_env i))) β := by
      rw [(hdist_i i).1, (hdist_i i).2, predRisk_eq_quadFormOfEnvParam (hY_env i) (hX_env i)]
    simp only [worstRiskSupOfParam_def, worstRiskSup_def, h0, hi]
  refine ⟨β_star, ⟨fun β hβ ↦ ?_, hae⟩, fun β' ⟨hβ', hae'⟩ ↦ huniq β' ⟨fun β hβ ↦ ?_, hae'⟩⟩
  · change worstRiskSup _ _ _ _ β_star ≤ worstRiskSup _ _ _ _ β
    rw [← hobj_eq β_star, ← hobj_eq β]; exact hmin hβ
  · change worstRiskSupOfParam _ _ _ _ β' ≤ worstRiskSupOfParam _ _ _ _ β
    rw [hobj_eq β', hobj_eq β]; exact hβ' hβ

/-- **Sharp contrast and non-vacuity witness (`k = 2, p = 2, τ = 1`)**: inside the open
positive-Lebesgue-measure neighborhood where the paper's literal `constructiveArgmin` fails
everywhere (`open_ball_constructive_thm1_tau_ne_zero_counterexample`), there exist regular parameter
points outside `shiftedPairFullNullSet` where `shiftedConstructiveArgmin` equals the exact
`worstRiskMinimizersOfParam` while the literal `constructiveArgmin` does not. -/
theorem exists_regular_shifted_repairs_literal_tau_ne_zero :
    ∃ (θ₀ : EnvParam 2) (φ : PairParam 2),
      (∀ i : Fin 2, (symMatrixOf (shiftedEnvParam 1 θ₀ (![pairLeft φ, pairRight φ] i))).PosDef) ∧
      φ ∉ shiftedPairFullNullSet 2 (by omega) 1 θ₀ ∧
      constructiveArgmin 1 θ₀ ![pairLeft φ, pairRight φ] (by omega) ≠
        worstRiskMinimizersOfParam 1 θ₀ ![pairLeft φ, pairRight φ] (by omega) ∧
      shiftedConstructiveArgmin 1 θ₀ ![pairLeft φ, pairRight φ] (by omega) =
        worstRiskMinimizersOfParam 1 θ₀ ![pairLeft φ, pairRight φ] (by omega) := by
  obtain ⟨U₀, U_pair, _, _, hθ₀_mem, _, hvol_pos, hall, -⟩ :=
    open_ball_constructive_thm1_tau_ne_zero_counterexample
  have hnull : volume (shiftedPairFullNullSet 2 (by omega) 1 tauNeZeroTheta0) = 0 :=
    volume_shiftedPairFullNullSet 2 (by omega) (by norm_num) tauNeZeroTheta0
  have hex : (U_pair \ shiftedPairFullNullSet 2 (by omega) 1 tauNeZeroTheta0).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    have hle : volume U_pair ≤ 0 := hnull ▸ measure_mono hemp
    exact (lt_of_lt_of_le hvol_pos hle).false
  obtain ⟨φ, hφ_U, hφ_notN⟩ := hex
  obtain ⟨-, hpd, hne⟩ := hall tauNeZeroTheta0 hθ₀_mem φ hφ_U
  have hreg : IsRegularPairParam (by omega : 0 < 2)
      (pairParamOf (shiftedEnvParam 1 tauNeZeroTheta0 (![pairLeft φ, pairRight φ] 0))
        (shiftedEnvParam 1 tauNeZeroTheta0 (![pairLeft φ, pairRight φ] 1))) := by
    apply isRegularPairParam_of_notMem_pairFullNullSet (by omega)
    simpa only [shiftedPairFullNullSet_def, Set.mem_ofPred_eq, Matrix.cons_val_zero,
      Matrix.cons_val_one] using hφ_notN
  refine ⟨tauNeZeroTheta0, φ, hpd, hφ_notN, hne, ?_⟩
  exact shiftedConstructiveArgmin_eq_worstRiskMinimizersOfParam_of_two (by omega) (by norm_num)
    tauNeZeroTheta0 ![pairLeft φ, pairRight φ] hpd hreg

end ShiftedBisectionRepair

end Papers.arxiv_2307_15350
