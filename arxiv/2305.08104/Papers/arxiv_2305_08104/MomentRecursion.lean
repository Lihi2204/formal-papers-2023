module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolò Dal Fabbro, Aritra Mitra, George J.
   Pappas, "Federated TD Learning over Finite-Rate Erasure Channels: Linear Speedup under
   Markovian Sampling", arXiv:2305.08104 (v1), https://arxiv.org/abs/2305.08104v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_08104.ProcessMoments

/-!
# Mean-Square Error Recursion and Coarse Second-Moment Bound for QFedTD

Integrability of squared errors and residuals, the exact mean-square error recursion, the
step-`k` quantization error variance bound, and the coarse
second-moment bound for `QFedTD` (`arXiv:2305.08104v1`).

## Main declarations

- `integrable_δSqAt`, `integrable_norm_aggDirAt_sq`, `integrable_psiAt`, `integrable_δDiffSqAt`.
- `δSqAt_succ_eq`, `integral_inner_steadyFedDirAt_eq`, `qfedTD_recursion_identity`.
- `integral_norm_aggDirQuantErr_sq_le`.
- `integral_norm_aggDirAt_sq_coarse_le`.

## Source correspondence

Corresponds to `ExtendedTechnicalReport.tex` (`arXiv:2305.08104v1`):
- : `qfedTD_recursion_identity`.
- : `integral_norm_aggDirAt_sq_coarse_le`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2305_08104

section RecursionAndCoarseBound

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- Integrability of `δSqAt Φ rμ γ Q θ₀ α θStar k` under `qfedTDMeasure`. -/
theorem integrable_δSqAt {N m : ℕ} (Φ : Matrix S (Fin m) ℝ) (Pμ : Matrix S S ℝ)
    (hP : IsStochasticMatrix Pμ) (rμ : S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (s₀ : S) {Ωq : Type*} [MeasurableSpace Ωq] {μq : Measure Ωq} [IsProbabilityMeasure μq]
    {Q : EuclideanSpace ℝ (Fin m) → Ωq → EuclideanSpace ℝ (Fin m)} {ζ : ℝ}
    (hQ : IsUnbiasedQuantizer μq Q ζ) (θ₀ : EuclideanSpace ℝ (Fin m)) (α : ℝ)
    (θStar : EuclideanSpace ℝ (Fin m)) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    Integrable (δSqAt Φ rμ γ Q θ₀ α θStar k) (qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1) := by
  have hmem : MemLp (fun ω ↦ θStar - qfedTDIterate Φ rμ γ Q θ₀ α k ω) 2
      (qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1) :=
    (memLp_const θStar).sub (memLp_qfedTDIterate Φ Pμ hP rμ hγ₀ hγ₁ s₀ hQ θ₀ α hp0 hp1 k)
  exact hmem.norm.integrable_sq

/-- Integrability of `‖aggDirAt Φ rμ γ Q ω k (θ_k ω)‖ ^ 2` under `qfedTDMeasure`. -/
theorem integrable_norm_aggDirAt_sq {N m : ℕ} {Φ : Matrix S (Fin m) ℝ}
    (hΦ : IsNormalizedFeatures Φ) (Pμ : Matrix S S ℝ) (hP : IsStochasticMatrix Pμ)
    (rμ : S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (s₀ : S) {Ωq : Type*}
    [MeasurableSpace Ωq] {μq : Measure Ωq} [IsProbabilityMeasure μq]
    {Q : EuclideanSpace ℝ (Fin m) → Ωq → EuclideanSpace ℝ (Fin m)} {ζ : ℝ}
    (hQ : IsUnbiasedQuantizer μq Q ζ) (θ₀ : EuclideanSpace ℝ (Fin m)) (α : ℝ)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    Integrable (fun ω ↦ ‖aggDirAt Φ rμ γ Q ω k (qfedTDIterate Φ rμ γ Q θ₀ α k ω)‖ ^ 2)
      (qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1) :=
  (memLp_aggDirAt hΦ Pμ hP rμ hγ₀ hγ₁ s₀ hQ θ₀ α hp0 hp1 k).norm.integrable_sq

/-- Integrability of the residual pairing `psiAt` under `qfedTDMeasure`. -/
theorem integrable_psiAt {N m : ℕ} {Φ : Matrix S (Fin m) ℝ} (hΦ : IsNormalizedFeatures Φ)
    (Pμ : Matrix S S ℝ) (hP : IsStochasticMatrix Pμ) (rμ : S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ ≤ 1) (π : S → ℝ) (s₀ : S) {Ωq : Type*} [MeasurableSpace Ωq] {μq : Measure Ωq}
    [IsProbabilityMeasure μq] {Q : EuclideanSpace ℝ (Fin m) → Ωq → EuclideanSpace ℝ (Fin m)}
    {ζ : ℝ} (hQ : IsUnbiasedQuantizer μq Q ζ) (θ₀ : EuclideanSpace ℝ (Fin m)) (α : ℝ)
    (θStar : EuclideanSpace ℝ (Fin m)) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    Integrable (fun ω ↦ psiAt Φ Pμ rμ γ π Q θ₀ α θStar ω k)
      (qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1) := by
  have hv := memLp_aggDirAt (N := N) hΦ Pμ hP rμ hγ₀ hγ₁ s₀ hQ θ₀ α hp0 hp1 k
  have hg := memLp_steadyFedDirAt (N := N) hΦ Pμ hP rμ hγ₀ hγ₁ π s₀ hQ θ₀ α hp0 hp1 k
  have hθ := (memLp_qfedTDIterate (N := N) Φ Pμ hP rμ hγ₀ hγ₁ s₀ hQ θ₀ α hp0 hp1 k).sub
    (memLp_const θStar)
  exact MemLp.integrable_inner (hv.sub hg) hθ

/-- Integrability of the $\tau$-step iterate displacement `δDiffSqAt` under `qfedTDMeasure`. -/
theorem integrable_δDiffSqAt {N m : ℕ} (Φ : Matrix S (Fin m) ℝ) (Pμ : Matrix S S ℝ)
    (hP : IsStochasticMatrix Pμ) (rμ : S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (s₀ : S) {Ωq : Type*} [MeasurableSpace Ωq] {μq : Measure Ωq} [IsProbabilityMeasure μq]
    {Q : EuclideanSpace ℝ (Fin m) → Ωq → EuclideanSpace ℝ (Fin m)} {ζ : ℝ}
    (hQ : IsUnbiasedQuantizer μq Q ζ) (θ₀ : EuclideanSpace ℝ (Fin m)) (α : ℝ)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k τ : ℕ) :
    Integrable (δDiffSqAt Φ rμ γ Q θ₀ α k τ) (qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1) := by
  have hk := memLp_qfedTDIterate (N := N) Φ Pμ hP rμ hγ₀ hγ₁ s₀ hQ θ₀ α hp0 hp1 k
  have hktau := memLp_qfedTDIterate (N := N) Φ Pμ hP rμ hγ₀ hγ₁ s₀ hQ θ₀ α hp0 hp1 (k - τ)
  exact (hk.sub hktau).norm.integrable_sq

omit [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- Pointwise quadratic expansion of squared error:
$\delta_{k+1}^2 = \delta_k^2 - 2\alpha \langle \theta^* - \theta_k, \mathbf{v}_k \rangle +
\alpha^2 \|\mathbf{v}_k\|^2$. -/
theorem δSqAt_succ_eq {N m : ℕ} {Ωq : Type*} (Φ : Matrix S (Fin m) ℝ) (rμ : S → ℝ) (γ : ℝ)
    (Q : EuclideanSpace ℝ (Fin m) → Ωq → EuclideanSpace ℝ (Fin m))
    (θ₀ : EuclideanSpace ℝ (Fin m)) (α : ℝ) (θStar : EuclideanSpace ℝ (Fin m))
    (k : ℕ) (ω : QFedTDProbSpace N S Ωq) :
    δSqAt Φ rμ γ Q θ₀ α θStar (k + 1) ω =
      δSqAt Φ rμ γ Q θ₀ α θStar k ω -
        2 * α * ⟪θStar - qfedTDIterate Φ rμ γ Q θ₀ α k ω,
          aggDirAt Φ rμ γ Q ω k (qfedTDIterate Φ rμ γ Q θ₀ α k ω)⟫_ℝ +
        α ^ 2 * ‖aggDirAt Φ rμ γ Q ω k (qfedTDIterate Φ rμ γ Q θ₀ α k ω)‖ ^ 2 := by
  rw [δSqAt_def, δSqAt_def, qfedTDIterate_succ]
  have hsub : θStar - (qfedTDIterate Φ rμ γ Q θ₀ α k ω +
      α • aggDirAt Φ rμ γ Q ω k (qfedTDIterate Φ rμ γ Q θ₀ α k ω)) =
    (θStar - qfedTDIterate Φ rμ γ Q θ₀ α k ω) -
      α • aggDirAt Φ rμ γ Q ω k (qfedTDIterate Φ rμ γ Q θ₀ α k ω) := by
    abel
  rw [hsub, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, real_inner_smul_right]
  nlinarith [sq_abs α]

/-- Expected inner product with the erasure-weighted steady-state direction: $\mathbb{E}[\langle
\bar{\mathbf{g}}_N(\theta_k), \theta_k -
\theta^* \rangle] = p\, \mathbb{E}[\langle \bar{\mathbf{g}}(\theta_k), \theta_k -
\theta^* \rangle]$. -/
theorem integral_inner_steadyFedDirAt_eq {N m : ℕ} (hN : 1 ≤ N) {Φ : Matrix S (Fin m) ℝ}
    (hΦ : IsNormalizedFeatures Φ) (Pμ : Matrix S S ℝ) (hP : IsStochasticMatrix Pμ)
    (rμ : S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (π : S → ℝ) (s₀ : S) {Ωq : Type*}
    [MeasurableSpace Ωq] {μq : Measure Ωq} [IsProbabilityMeasure μq]
    {Q : EuclideanSpace ℝ (Fin m) → Ωq → EuclideanSpace ℝ (Fin m)} {ζ : ℝ}
    (hQ : IsUnbiasedQuantizer μq Q ζ) (θ₀ : EuclideanSpace ℝ (Fin m)) (α : ℝ)
    (θStar : EuclideanSpace ℝ (Fin m)) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    ∫ ω, ⟪steadyFedDirAt Φ Pμ rμ γ π Q θ₀ α ω k,
      qfedTDIterate Φ rμ γ Q θ₀ α k ω - θStar⟫_ℝ
      ∂qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1 =
    p * ∫ ω, ⟪steadyTDDir Φ Pμ rμ γ π (qfedTDIterate Φ rμ γ Q θ₀ α k ω),
      qfedTDIterate Φ rμ γ Q θ₀ α k ω - θStar⟫_ℝ
      ∂qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1 := by
  let μ := qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1
  have hN_ne : (N : ℝ) ≠ 0 := by positivity
  let fPre : QFedTDPrefixSpace N S Ωq k → ℝ := fun pre ↦
    let θk := qfedTDPrefixIter Φ rμ γ Q θ₀ α k
      (fun j t ↦ pre.1 j ⟨t.1, Nat.lt_succ_of_lt t.2⟩)
      (fun t ↦ pre.2.1 t)
      (fun t ↦ pre.2.2 t)
    ⟪steadyTDDir Φ Pμ rμ γ π θk, θk - θStar⟫_ℝ
  have hf_eq (ω : QFedTDProbSpace N S Ωq) :
      fPre (qfedTDStepSplit N k ω).1 =
        ⟪steadyTDDir Φ Pμ rμ γ π (qfedTDIterate Φ rμ γ Q θ₀ α k ω),
          qfedTDIterate Φ rμ γ Q θ₀ α k ω - θStar⟫_ℝ := by
    dsimp only [fPre]
    rw [qfedTDStepSplit_def, qfedTDIterate_eq_qfedTDPrefixIter]
  have hf_int_ω : Integrable (fun ω ↦ fPre (qfedTDStepSplit N k ω).1) μ := by
    simp_rw [hf_eq]
    have hs := memLp_steadyTDDir_comp hΦ Pμ rμ hγ₀ hγ₁ π
      (memLp_qfedTDIterate (N := N) Φ Pμ hP rμ hγ₀ hγ₁ s₀ hQ θ₀ α hp0 hp1 k)
    have hd := (memLp_qfedTDIterate (N := N) Φ Pμ hP rμ hγ₀ hγ₁ s₀ hQ θ₀ α hp0 hp1 k).sub
      (memLp_const θStar)
    exact MemLp.integrable_inner hs hd
  have hfPre_int : Integrable fPre (qfedTDPrefixMeasure N Pμ hP s₀ μq p hp0 hp1 k) := by
    have hfst : (fun ω : QFedTDProbSpace N S Ωq ↦ (qfedTDStepSplit N k ω).1) =
        Prod.fst ∘ qfedTDStepSplit N k := rfl
    rw [← qfedTDMeasure_map_stepSplit_fst, hfst]
    refine (integrable_map_measure ?_
      (measurable_fst.comp
        (measurable_qfedTDStepSplit N (S := S) (Ωq := Ωq) k)).aemeasurable).mpr ?_
    · rw [← hfst, qfedTDMeasure_map_stepSplit_fst]
      let rest : QFedTDPrefixSpace N S Ωq k →
          (Fin N → Fin (k + 1) → S) × (Fin k → Fin N → Ωq) × (Fin k → Fin N → Bool) :=
        fun pre ↦ ((fun j t ↦ pre.1 j ⟨t.1, Nat.lt_succ_of_lt t.2⟩),
          (fun t ↦ pre.2.1 t),
          (fun t ↦ pre.2.2 t))
      have hrest : Measurable rest := by
        refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
        · exact Measurable.of_eval fun j ↦ Measurable.of_eval fun t ↦
            (measurable_pi_apply _).comp ((measurable_pi_apply j).comp measurable_fst)
        · exact Measurable.of_eval fun t ↦
            (measurable_pi_apply t).comp (measurable_fst.comp measurable_snd)
        · exact Measurable.of_eval fun t ↦
            (measurable_pi_apply t).comp (measurable_snd.comp measurable_snd)
      have hθ := (measurable_qfedTDPrefixIter Φ rμ γ hQ.measurable_uncurry θ₀ α k).comp hrest
      have hcont : Continuous (steadyTDDir Φ Pμ rμ γ π) := by
        have hfun : steadyTDDir Φ Pμ rμ γ π = fun θ ↦ ∑ s : S, π s • ∑ s' : S,
            Pμ s s' • ((rμ s + γ * ⟪θ, featureRow Φ s'⟫_ℝ - ⟪θ, featureRow Φ s⟫_ℝ) •
              featureRow Φ s) := by
          funext θ
          rw [steadyTDDir_def]
          simp only [tdDir_def]
        rw [hfun]
        fun_prop
      exact (continuous_inner.measurable.comp
        ((hcont.measurable.comp hθ).prodMk (hθ.sub measurable_const))).aestronglyMeasurable
    · exact hf_int_ω
  have hexp :
      (fun ω : QFedTDProbSpace N S Ωq ↦
        ⟪steadyFedDirAt Φ Pμ rμ γ π Q θ₀ α ω k,
          qfedTDIterate Φ rμ γ Q θ₀ α k ω - θStar⟫_ℝ) =
      fun ω ↦ ((N : ℝ)⁻¹) * ∑ i : Fin N,
        erasureIndicator (ω.2.2 k i) * fPre (qfedTDStepSplit N k ω).1 := by
    ext ω
    rw [steadyFedDirAt_def, inner_smul_left, RCLike.conj_to_real, sum_inner]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_left, RCLike.conj_to_real, hf_eq]
  have hterm_int (i : Fin N) :
      Integrable (fun ω ↦ erasureIndicator (ω.2.2 k i) * fPre (qfedTDStepSplit N k ω).1) μ := by
    have hb_meas : Measurable (fun ω : QFedTDProbSpace N S Ωq ↦ erasureIndicator (ω.2.2 k i)) :=
      (measurable_of_countable erasureIndicator).comp
        ((measurable_pi_apply i).comp ((measurable_pi_apply k).comp
          (measurable_snd.comp measurable_snd)))
    refine hf_int_ω.norm.mono'
      (hb_meas.aestronglyMeasurable.mul hf_int_ω.1) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (erasureIndicator_nonneg _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (erasureIndicator_le_one _)
  rw [hexp, integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hterm_int i]
  have heras_sum :
      (∑ i : Fin N, ∫ ω, erasureIndicator (ω.2.2 k i) * fPre (qfedTDStepSplit N k ω).1 ∂μ) =
        ∑ _ : Fin N, p * ∫ ω, fPre (qfedTDStepSplit N k ω).1 ∂μ :=
    Finset.sum_congr rfl fun i _ ↦ integral_erasure_mul_pref_eq (f := fPre) i hfPre_int
  rw [heras_sum]
  simp_rw [hf_eq]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hN_ne]
  rfl

/-- Mean-square error identity:
$\mathbb{E}[\delta_{k+1}^2] = \mathbb{E}[\delta_k^2] - 2\alpha p\,\mathbb{E}[\langle \theta^* -
\theta_k, \bar{\mathbf{g}}(\theta_k) \rangle] + 2\alpha\,\mathbb{E}[\psi_k] +
\alpha^2\,\mathbb{E}[\|\mathbf{v}_k\|^2]$. -/
theorem qfedTD_recursion_identity {N m : ℕ} (hN : 1 ≤ N) {Φ : Matrix S (Fin m) ℝ}
    (hΦ : IsNormalizedFeatures Φ) (Pμ : Matrix S S ℝ) (hP : IsStochasticMatrix Pμ)
    (rμ : S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (π : S → ℝ) (s₀ : S) {Ωq : Type*}
    [MeasurableSpace Ωq] {μq : Measure Ωq} [IsProbabilityMeasure μq]
    {Q : EuclideanSpace ℝ (Fin m) → Ωq → EuclideanSpace ℝ (Fin m)} {ζ : ℝ}
    (hQ : IsUnbiasedQuantizer μq Q ζ) (θ₀ : EuclideanSpace ℝ (Fin m)) (α : ℝ)
    (θStar : EuclideanSpace ℝ (Fin m)) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar (k + 1) ω ∂qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1) =
      (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1) -
        2 * α * p * (∫ ω, ⟪θStar - qfedTDIterate Φ rμ γ Q θ₀ α k ω,
          steadyTDDir Φ Pμ rμ γ π (qfedTDIterate Φ rμ γ Q θ₀ α k ω)⟫_ℝ
          ∂qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1) +
        2 * α * (∫ ω, psiAt Φ Pμ rμ γ π Q θ₀ α θStar ω k
          ∂qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1) +
        α ^ 2 * (∫ ω, ‖aggDirAt Φ rμ γ Q ω k (qfedTDIterate Φ rμ γ Q θ₀ α k ω)‖ ^ 2
          ∂qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1) := by
  let μ := qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1
  have hδk := integrable_δSqAt (N := N) Φ Pμ hP rμ hγ₀ hγ₁ s₀ hQ θ₀ α θStar hp0 hp1 k
  have hv2 := integrable_norm_aggDirAt_sq (N := N) hΦ Pμ hP rμ hγ₀ hγ₁ s₀ hQ θ₀ α hp0 hp1 k
  have hdiff := (memLp_const θStar).sub
    (memLp_qfedTDIterate (N := N) Φ Pμ hP rμ hγ₀ hγ₁ s₀ hQ θ₀ α hp0 hp1 k)
  have hdiff' := (memLp_qfedTDIterate (N := N) Φ Pμ hP rμ hγ₀ hγ₁ s₀ hQ θ₀ α hp0 hp1 k).sub
    (memLp_const θStar)
  have hv := memLp_aggDirAt (N := N) hΦ Pμ hP rμ hγ₀ hγ₁ s₀ hQ θ₀ α hp0 hp1 k
  have hgN := memLp_steadyFedDirAt (N := N) hΦ Pμ hP rμ hγ₀ hγ₁ π s₀ hQ θ₀ α hp0 hp1 k
  have hg := memLp_steadyTDDir_comp hΦ Pμ rμ hγ₀ hγ₁ π
    (memLp_qfedTDIterate (N := N) Φ Pμ hP rμ hγ₀ hγ₁ s₀ hQ θ₀ α hp0 hp1 k)
  have hinner_v : Integrable (fun ω ↦ ⟪θStar - qfedTDIterate Φ rμ γ Q θ₀ α k ω,
      aggDirAt Φ rμ γ Q ω k (qfedTDIterate Φ rμ γ Q θ₀ α k ω)⟫_ℝ) μ :=
    MemLp.integrable_inner hdiff hv
  have hinner_gN : Integrable (fun ω ↦ ⟪steadyFedDirAt Φ Pμ rμ γ π Q θ₀ α ω k,
      qfedTDIterate Φ rμ γ Q θ₀ α k ω - θStar⟫_ℝ) μ :=
    MemLp.integrable_inner hgN hdiff'
  have hstep1 :
      (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar (k + 1) ω ∂μ) =
        (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) -
          2 * α * (∫ ω, ⟪θStar - qfedTDIterate Φ rμ γ Q θ₀ α k ω,
            aggDirAt Φ rμ γ Q ω k (qfedTDIterate Φ rμ γ Q θ₀ α k ω)⟫_ℝ ∂μ) +
          α ^ 2 * (∫ ω, ‖aggDirAt Φ rμ γ Q ω k (qfedTDIterate Φ rμ γ Q θ₀ α k ω)‖ ^ 2 ∂μ) := by
    have hδk' : Integrable (fun ω ↦ δSqAt Φ rμ γ Q θ₀ α θStar k ω) μ := hδk
    have hsub_int : Integrable (fun ω ↦ δSqAt Φ rμ γ Q θ₀ α θStar k ω -
        2 * α * ⟪θStar - qfedTDIterate Φ rμ γ Q θ₀ α k ω,
          aggDirAt Φ rμ γ Q ω k (qfedTDIterate Φ rμ γ Q θ₀ α k ω)⟫_ℝ) μ :=
      hδk'.sub (hinner_v.const_mul (2 * α))
    simp_rw [δSqAt_succ_eq]
    rw [integral_add hsub_int (hv2.const_mul (α ^ 2)),
      integral_sub hδk' (hinner_v.const_mul (2 * α)),
      integral_const_mul, integral_const_mul]
  have hsplit_inner :
      (fun ω : QFedTDProbSpace N S Ωq ↦ ⟪θStar - qfedTDIterate Φ rμ γ Q θ₀ α k ω,
        aggDirAt Φ rμ γ Q ω k (qfedTDIterate Φ rμ γ Q θ₀ α k ω)⟫_ℝ) =
      fun ω ↦ -⟪steadyFedDirAt Φ Pμ rμ γ π Q θ₀ α ω k,
        qfedTDIterate Φ rμ γ Q θ₀ α k ω - θStar⟫_ℝ -
        psiAt Φ Pμ rμ γ π Q θ₀ α θStar ω k := by
    ext ω
    rw [psiAt_def, inner_sub_left, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_comm (aggDirAt Φ rμ γ Q ω k (qfedTDIterate Φ rμ γ Q θ₀ α k ω)) θStar,
      real_inner_comm (aggDirAt Φ rμ γ Q ω k (qfedTDIterate Φ rμ γ Q θ₀ α k ω)) _]
    ring
  have hpsi : Integrable (fun ω ↦ psiAt Φ Pμ rμ γ π Q θ₀ α θStar ω k) μ :=
    integrable_psiAt (N := N) hΦ Pμ hP rμ hγ₀ hγ₁ π s₀ hQ θ₀ α θStar hp0 hp1 k
  have hneg_g :
      (∫ ω, ⟪steadyTDDir Φ Pμ rμ γ π (qfedTDIterate Φ rμ γ Q θ₀ α k ω),
        qfedTDIterate Φ rμ γ Q θ₀ α k ω - θStar⟫_ℝ ∂μ) =
      -(∫ ω, ⟪θStar - qfedTDIterate Φ rμ γ Q θ₀ α k ω,
        steadyTDDir Φ Pμ rμ γ π (qfedTDIterate Φ rμ γ Q θ₀ α k ω)⟫_ℝ ∂μ) := by
    have heq :
        (fun ω : QFedTDProbSpace N S Ωq ↦
          ⟪steadyTDDir Φ Pμ rμ γ π (qfedTDIterate Φ rμ γ Q θ₀ α k ω),
            qfedTDIterate Φ rμ γ Q θ₀ α k ω - θStar⟫_ℝ) =
        fun ω ↦ -⟪θStar - qfedTDIterate Φ rμ γ Q θ₀ α k ω,
          steadyTDDir Φ Pμ rμ γ π (qfedTDIterate Φ rμ γ Q θ₀ α k ω)⟫_ℝ := by
      ext ω
      rw [← neg_sub θStar (qfedTDIterate Φ rμ γ Q θ₀ α k ω), inner_neg_right, real_inner_comm]
    rw [heq, integral_neg]
  have hinner_gN' : Integrable (fun ω ↦ -⟪steadyFedDirAt Φ Pμ rμ γ π Q θ₀ α ω k,
      qfedTDIterate Φ rμ γ Q θ₀ α k ω - θStar⟫_ℝ) μ := hinner_gN.neg
  rw [hstep1, hsplit_inner, integral_sub hinner_gN' hpsi, integral_neg,
    integral_inner_steadyFedDirAt_eq hN hΦ Pμ hP rμ hγ₀ hγ₁ π s₀ hQ θ₀ α θStar hp0 hp1 k, hneg_g]
  ring

/-- Step-`k` quantization error variance bound for `aggDirAt`:
$\mathbb{E}[\|\frac{1}{N} \sum_i b_{i,k} (\mathbf{h}_{i,k}(\theta_k) -
\mathbf{g}_{i,k}(\theta_k))\|^2] \le \frac{\zeta}{N^2} \sum_{i=1}^N \mathbb{E}[b_{i,k}^2
\|\mathbf{g}_{i,k}(\theta_k)\|^2]$. -/
theorem integral_norm_aggDirQuantErr_sq_le {N m : ℕ} {Φ : Matrix S (Fin m) ℝ}
    (hΦ : IsNormalizedFeatures Φ) (Pμ : Matrix S S ℝ) (hP : IsStochasticMatrix Pμ)
    (rμ : S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (s₀ : S) {Ωq : Type*}
    [MeasurableSpace Ωq] {μq : Measure Ωq} [IsProbabilityMeasure μq]
    {Q : EuclideanSpace ℝ (Fin m) → Ωq → EuclideanSpace ℝ (Fin m)} {ζ : ℝ}
    (hQ : IsUnbiasedQuantizer μq Q ζ) (θ₀ : EuclideanSpace ℝ (Fin m)) (α : ℝ)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    (∫ ω, ‖((N : ℝ)⁻¹) • ∑ i : Fin N, erasureIndicator (ω.2.2 k i) •
      (quantTDAt Φ rμ γ Q θ₀ α ω i k - localTDAt Φ rμ γ Q θ₀ α ω i k)‖ ^ 2
      ∂qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1) ≤
    (ζ / (N : ℝ) ^ 2) * ∑ i : Fin N, ∫ ω, erasureIndicator (ω.2.2 k i) ^ 2 *
      ‖localTDAt Φ rμ γ Q θ₀ α ω i k‖ ^ 2 ∂qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1 := by
  let μ := qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1
  let μPre := qfedTDPrefixMeasure N Pμ hP s₀ μq p hp0 hp1 k
  let μQ := agentQuantMeasure N μq
  let μB := agentErasureMeasure N p hp0 hp1
  let gPre : QFedTDPrefixSpace N S Ωq k → Fin N → EuclideanSpace ℝ (Fin m) := fun pre i ↦
    tdDir Φ γ
      (qfedTDPrefixIter Φ rμ γ Q θ₀ α k
        (fun j t ↦ pre.1 j ⟨t.1, Nat.lt_succ_of_lt t.2⟩)
        (fun t ↦ pre.2.1 t)
        (fun t ↦ pre.2.2 t))
      (pre.1 i ⟨k, by omega⟩, rμ (pre.1 i ⟨k, by omega⟩),
        pre.1 i (Fin.last (k + 1)))
  have hg_eq (ω : QFedTDProbSpace N S Ωq) (i : Fin N) :
      localTDAt Φ rμ γ Q θ₀ α ω i k = gPre (qfedTDStepSplit N k ω).1 i := by
    dsimp only [gPre]
    rw [localTDAt_def, obsAt_def, qfedTDIterate_eq_qfedTDPrefixIter, qfedTDStepSplit_def]
    rfl
  have hterm_int (i : Fin N) :
      Integrable (fun ω ↦ erasureIndicator (ω.2.2 k i) ^ 2 *
        ‖localTDAt Φ rμ γ Q θ₀ α ω i k‖ ^ 2) μ := by
    have hloc := (memLp_localTDAt hΦ Pμ hP rμ hγ₀ hγ₁ s₀ hQ θ₀ α hp0 hp1 k i).norm.integrable_sq
    have hb_meas : Measurable (fun ω : QFedTDProbSpace N S Ωq ↦ erasureIndicator (ω.2.2 k i) ^ 2) :=
      ((measurable_of_countable erasureIndicator).comp
        ((measurable_pi_apply i).comp ((measurable_pi_apply k).comp
          (measurable_snd.comp measurable_snd)))).pow_const 2
    refine hloc.mono' (hb_meas.aestronglyMeasurable.mul hloc.1) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
    have hb_le : erasureIndicator (ω.2.2 k i) ^ 2 ≤ 1 := by
      nlinarith [erasureIndicator_nonneg (ω.2.2 k i), erasureIndicator_le_one (ω.2.2 k i)]
    exact mul_le_of_le_one_left (sq_nonneg _) hb_le
  have hg_meas (i : Fin N) : Measurable (fun pre : QFedTDPrefixSpace N S Ωq k ↦ gPre pre i) :=
    measurable_prefixLocalTD Φ rμ γ hQ.measurable_uncurry θ₀ α k i
  have hgPre_memLp (i : Fin N) : MemLp (fun pre ↦ gPre pre i) 2 μPre := by
    have hfst : (fun ω : QFedTDProbSpace N S Ωq ↦ (qfedTDStepSplit N k ω).1) =
        Prod.fst ∘ qfedTDStepSplit N k := rfl
    dsimp only [μPre]
    rw [← qfedTDMeasure_map_stepSplit_fst, hfst]
    refine (memLp_map_measure_iff (by
      rw [← hfst, qfedTDMeasure_map_stepSplit_fst]; exact (hg_meas i).aestronglyMeasurable)
      (measurable_fst.comp (measurable_qfedTDStepSplit N k)).aemeasurable).mpr ?_
    have hfun : (fun pre ↦ gPre pre i) ∘ (Prod.fst ∘ qfedTDStepSplit N k) =
        fun ω ↦ localTDAt Φ rμ γ Q θ₀ α ω i k :=
      funext fun ω ↦ (hg_eq ω i).symm
    rw [hfun]
    exact memLp_localTDAt hΦ Pμ hP rμ hγ₀ hγ₁ s₀ hQ θ₀ α hp0 hp1 k i
  have hIntR : Integrable
      (fun x : QFedTDPrefixSpace N S Ωq k × (Fin N → Ωq) × (Fin N → Bool) ↦
        ζ * ∑ i : Fin N, erasureIndicator (x.2.2 i) ^ 2 * ‖gPre x.1 i‖ ^ 2)
      (μPre.prod (μQ.prod μB)) := by
    have hsum_ω : Integrable (fun ω ↦ ζ * ∑ i : Fin N, erasureIndicator (ω.2.2 k i) ^ 2 *
        ‖gPre (qfedTDStepSplit N k ω).1 i‖ ^ 2) μ := by
      simp_rw [← hg_eq]
      exact (integrable_finsetSum Finset.univ fun i _ ↦ hterm_int i).const_mul ζ
    have hmeas : Measurable
        (fun x : QFedTDPrefixSpace N S Ωq k × (Fin N → Ωq) × (Fin N → Bool) ↦
          ζ * ∑ i : Fin N, erasureIndicator (x.2.2 i) ^ 2 * ‖gPre x.1 i‖ ^ 2) := by
      refine Measurable.const_mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_) ζ
      have hb : Measurable (fun x : QFedTDPrefixSpace N S Ωq k × (Fin N → Ωq) × (Fin N → Bool) ↦
          erasureIndicator (x.2.2 i) ^ 2) :=
        ((measurable_of_countable erasureIndicator).comp
          ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))).pow_const 2
      have hgnorm : Measurable (fun x : QFedTDPrefixSpace N S Ωq k × (Fin N → Ωq) × (Fin N → Bool) ↦
          ‖gPre x.1 i‖ ^ 2) :=
        Measurable.pow_const ((hg_meas i).comp measurable_fst).norm 2
      exact hb.mul hgnorm
    rw [← qfedTDMeasure_map_stepSplit]
    exact (integrable_map_measure hmeas.aestronglyMeasurable
      (measurable_qfedTDStepSplit N (S := S) (Ωq := Ωq) k).aemeasurable).mpr hsum_ω
  have hIntL : Integrable
      (fun x : QFedTDPrefixSpace N S Ωq k × (Fin N → Ωq) × (Fin N → Bool) ↦
        ‖∑ i : Fin N, erasureIndicator (x.2.2 i) • (Q (gPre x.1 i) (x.2.1 i) - gPre x.1 i)‖ ^ 2)
      (μPre.prod (μQ.prod μB)) :=
    (memLp_finsetSum Finset.univ fun i _ ↦
      memLp_stepSplit_quant_sub (Pμ := Pμ) (hP := hP) (s₀ := s₀)
        (hp0 := hp0) (hp1 := hp1) hQ (hg_meas i) (hgPre_memLp i) i).norm.integrable_sq
  have hstep := integral_step_quant_norm_sq_le (Pμ := Pμ) (hP := hP) (s₀ := s₀)
    (hp0 := hp0) (hp1 := hp1) hQ gPre hIntL hIntR
  have hscale :
      (∫ ω, ‖((N : ℝ)⁻¹) • ∑ i : Fin N, erasureIndicator (ω.2.2 k i) •
        (quantTDAt Φ rμ γ Q θ₀ α ω i k - localTDAt Φ rμ γ Q θ₀ α ω i k)‖ ^ 2 ∂μ) =
      ((N : ℝ) ^ 2)⁻¹ * ∫ ω, ‖∑ i : Fin N, erasureIndicator ((qfedTDStepSplit N k ω).2.2 i) •
        (Q (gPre (qfedTDStepSplit N k ω).1 i) ((qfedTDStepSplit N k ω).2.1 i) -
          gPre (qfedTDStepSplit N k ω).1 i)‖ ^ 2 ∂μ := by
    have heq :
        (fun ω : QFedTDProbSpace N S Ωq ↦ ‖((N : ℝ)⁻¹) • ∑ i : Fin N,
          erasureIndicator (ω.2.2 k i) •
            (quantTDAt Φ rμ γ Q θ₀ α ω i k - localTDAt Φ rμ γ Q θ₀ α ω i k)‖ ^ 2) =
        fun ω ↦ ((N : ℝ) ^ 2)⁻¹ * ‖∑ i : Fin N,
          erasureIndicator ((qfedTDStepSplit N k ω).2.2 i) •
            (Q (gPre (qfedTDStepSplit N k ω).1 i) ((qfedTDStepSplit N k ω).2.1 i) -
              gPre (qfedTDStepSplit N k ω).1 i)‖ ^ 2 := by
      ext ω
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow]
      congr 2
      simp only [quantTDAt_def, qfedTDStepSplit_def, hg_eq]
    rw [heq, integral_const_mul]
  rw [hscale]
  calc
    ((N : ℝ) ^ 2)⁻¹ * ∫ ω, ‖∑ i : Fin N, erasureIndicator ((qfedTDStepSplit N k ω).2.2 i) •
        (Q (gPre (qfedTDStepSplit N k ω).1 i) ((qfedTDStepSplit N k ω).2.1 i) -
          gPre (qfedTDStepSplit N k ω).1 i)‖ ^ 2 ∂μ
        ≤ ((N : ℝ) ^ 2)⁻¹ * (ζ * ∫ ω, ∑ i : Fin N, erasureIndicator (ω.2.2 k i) ^ 2 *
            ‖gPre (qfedTDStepSplit N k ω).1 i‖ ^ 2 ∂μ) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
    _ = (ζ / (N : ℝ) ^ 2) * ∑ i : Fin N, ∫ ω, erasureIndicator (ω.2.2 k i) ^ 2 *
          ‖localTDAt Φ rμ γ Q θ₀ α ω i k‖ ^ 2 ∂μ := by
          simp_rw [← hg_eq]
          rw [integral_finsetSum Finset.univ fun i _ ↦ hterm_int i]
          ring

/-- Coarse pre-mixing second-moment bound: for all $k \ge 0$ and
$1 \le N$,
$\mathbb{E}[\|\mathbf{v}_k\|^2] \le 64 p \zeta' \mathbb{E}[\delta_k^2] + 96 p \zeta' \sigma^2$,
where $\zeta' = \max\{1, \zeta\}$ and $\sigma = \max\{1, \bar{r}, \|\theta^*\|\}$. -/
theorem integral_norm_aggDirAt_sq_coarse_le {N m : ℕ} (hN : 1 ≤ N)
    {Φ : Matrix S (Fin m) ℝ} (hΦ : IsNormalizedFeatures Φ) (Pμ : Matrix S S ℝ)
    (hP : IsStochasticMatrix Pμ) (rμ : S → ℝ) {rbar : ℝ} (hr : ∀ s : S, |rμ s| ≤ rbar)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (s₀ : S) {Ωq : Type*} [MeasurableSpace Ωq]
    {μq : Measure Ωq} [IsProbabilityMeasure μq]
    {Q : EuclideanSpace ℝ (Fin m) → Ωq → EuclideanSpace ℝ (Fin m)} {ζ : ℝ}
    (hQ : IsUnbiasedQuantizer μq Q ζ) (θ₀ : EuclideanSpace ℝ (Fin m)) (α : ℝ)
    (θStar : EuclideanSpace ℝ (Fin m)) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    (∫ ω, ‖aggDirAt Φ rμ γ Q ω k (qfedTDIterate Φ rμ γ Q θ₀ α k ω)‖ ^ 2
      ∂qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1) ≤
    64 * p * max 1 ζ * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω
      ∂qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1) +
      96 * p * max 1 ζ * (max 1 (max rbar ‖θStar‖)) ^ 2 := by
  let μ := qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1
  let ζ' : ℝ := max 1 ζ
  let σ : ℝ := max 1 (max rbar ‖θStar‖)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hζ'_ge1 : 1 ≤ ζ' := le_max_left 1 ζ
  have hζ_le : ζ ≤ ζ' := le_max_right 1 ζ
  have hrbar_le_σ : rbar ≤ σ := (le_max_left rbar ‖θStar‖).trans (le_max_right 1 _)
  have hθStar_le_σ : ‖θStar‖ ≤ σ := (le_max_right rbar ‖θStar‖).trans (le_max_right 1 _)
  have hσ_ge1 : 1 ≤ σ := le_max_left 1 _
  have hloc_sq (i : Fin N) (ω : QFedTDProbSpace N S Ωq) :
      ‖localTDAt Φ rμ γ Q θ₀ α ω i k‖ ^ 2 ≤
        16 * δSqAt Φ rμ γ Q θ₀ α θStar k ω + 24 * σ ^ 2 := by
    have htd := norm_tdDir_sq_le hΦ hγ₀ hγ₁ (qfedTDIterate Φ rμ γ Q θ₀ α k ω)
      (o := obsAt rμ ω i k) (hr (ω.1 i k))
    have hθ_sq : ‖qfedTDIterate Φ rμ γ Q θ₀ α k ω‖ ^ 2 ≤
        2 * ‖θStar‖ ^ 2 + 2 * δSqAt Φ rμ γ Q θ₀ α θStar k ω := by
      have heq : qfedTDIterate Φ rμ γ Q θ₀ α k ω =
          θStar - (θStar - qfedTDIterate Φ rμ γ Q θ₀ α k ω) := by abel
      rw [heq]
      exact (norm_sub_sq_le_two_mul θStar (θStar - qfedTDIterate Φ rμ γ Q θ₀ α k ω)).trans_eq
        (by rw [δSqAt_def]; ring)
    have hr_sq : rbar ^ 2 ≤ σ ^ 2 :=
      pow_le_pow_left₀ ((abs_nonneg (rμ s₀)).trans (hr s₀)) hrbar_le_σ 2
    have hs_sq : ‖θStar‖ ^ 2 ≤ σ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hθStar_le_σ 2
    rw [localTDAt_def]
    nlinarith
  have heras_loc (i : Fin N) :
      (∫ ω, erasureIndicator (ω.2.2 k i) ^ 2 * ‖localTDAt Φ rμ γ Q θ₀ α ω i k‖ ^ 2 ∂μ) ≤
        p * (16 * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) + 24 * σ ^ 2) := by
    let fPre : QFedTDPrefixSpace N S Ωq k → ℝ := fun pre ↦
      let θk := qfedTDPrefixIter Φ rμ γ Q θ₀ α k
        (fun j t ↦ pre.1 j ⟨t.1, Nat.lt_succ_of_lt t.2⟩)
        (fun t ↦ pre.2.1 t)
        (fun t ↦ pre.2.2 t)
      16 * ‖θStar - θk‖ ^ 2 + 24 * σ ^ 2
    have hf_eq (ω : QFedTDProbSpace N S Ωq) :
        fPre (qfedTDStepSplit N k ω).1 = 16 * δSqAt Φ rμ γ Q θ₀ α θStar k ω + 24 * σ ^ 2 := by
      dsimp only [fPre]
      rw [δSqAt_def, qfedTDStepSplit_def, qfedTDIterate_eq_qfedTDPrefixIter]
    have hf_int_ω : Integrable (fun ω ↦ fPre (qfedTDStepSplit N k ω).1) μ := by
      simp_rw [hf_eq]
      exact ((integrable_δSqAt Φ Pμ hP rμ hγ₀ hγ₁ s₀ hQ θ₀ α θStar hp0 hp1 k).const_mul 16).add
        (integrable_const _)
    have hfPre_int : Integrable fPre (qfedTDPrefixMeasure N Pμ hP s₀ μq p hp0 hp1 k) := by
      have hfst : (fun ω : QFedTDProbSpace N S Ωq ↦ (qfedTDStepSplit N k ω).1) =
          Prod.fst ∘ qfedTDStepSplit N k := rfl
      rw [← qfedTDMeasure_map_stepSplit_fst, hfst]
      refine (integrable_map_measure ?_
        (measurable_fst.comp
          (measurable_qfedTDStepSplit N (S := S) (Ωq := Ωq) k)).aemeasurable).mpr ?_
      · rw [← hfst, qfedTDMeasure_map_stepSplit_fst]
        let rest : QFedTDPrefixSpace N S Ωq k →
            (Fin N → Fin (k + 1) → S) × (Fin k → Fin N → Ωq) × (Fin k → Fin N → Bool) :=
          fun pre ↦ ((fun j t ↦ pre.1 j ⟨t.1, Nat.lt_succ_of_lt t.2⟩),
            (fun t ↦ pre.2.1 t),
            (fun t ↦ pre.2.2 t))
        have hrest : Measurable rest := by
          refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
          · exact Measurable.of_eval fun j ↦ Measurable.of_eval fun t ↦
              (measurable_pi_apply _).comp ((measurable_pi_apply j).comp measurable_fst)
          · exact Measurable.of_eval fun t ↦
              (measurable_pi_apply t).comp (measurable_fst.comp measurable_snd)
          · exact Measurable.of_eval fun t ↦
              (measurable_pi_apply t).comp (measurable_snd.comp measurable_snd)
        have hθ := (measurable_qfedTDPrefixIter Φ rμ γ hQ.measurable_uncurry θ₀ α k).comp hrest
        exact (((measurable_const.sub hθ).norm.pow_const 2).const_mul 16
          |>.add measurable_const).aestronglyMeasurable
      · exact hf_int_ω
    have hL_int : Integrable (fun ω ↦ erasureIndicator (ω.2.2 k i) ^ 2 *
        ‖localTDAt Φ rμ γ Q θ₀ α ω i k‖ ^ 2) μ := by
      have hloc := (memLp_localTDAt hΦ Pμ hP rμ hγ₀ hγ₁ s₀ hQ θ₀ α hp0 hp1 k i).norm.integrable_sq
      have hb_meas :
          Measurable (fun ω : QFedTDProbSpace N S Ωq ↦ erasureIndicator (ω.2.2 k i) ^ 2) :=
        ((measurable_of_countable erasureIndicator).comp
          ((measurable_pi_apply i).comp ((measurable_pi_apply k).comp
            (measurable_snd.comp measurable_snd)))).pow_const 2
      refine hloc.mono' (hb_meas.aestronglyMeasurable.mul hloc.1) (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
      have hb_le : erasureIndicator (ω.2.2 k i) ^ 2 ≤ 1 := by
        nlinarith [erasureIndicator_nonneg (ω.2.2 k i), erasureIndicator_le_one (ω.2.2 k i)]
      exact mul_le_of_le_one_left (sq_nonneg _) hb_le
    have hR_int : Integrable (fun ω ↦ erasureIndicator (ω.2.2 k i) *
        fPre (qfedTDStepSplit N k ω).1) μ := by
      have hb_meas : Measurable (fun ω : QFedTDProbSpace N S Ωq ↦ erasureIndicator (ω.2.2 k i)) :=
        (measurable_of_countable erasureIndicator).comp
          ((measurable_pi_apply i).comp ((measurable_pi_apply k).comp
            (measurable_snd.comp measurable_snd)))
      refine hf_int_ω.mono' (hb_meas.aestronglyMeasurable.mul hf_int_ω.1) (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (erasureIndicator_nonneg _), hf_eq]
      have hpos : 0 ≤ 16 * δSqAt Φ rμ γ Q θ₀ α θStar k ω + 24 * σ ^ 2 :=
        add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (mul_nonneg (by norm_num) (sq_nonneg _))
      rw [abs_of_nonneg hpos]
      exact mul_le_of_le_one_left hpos (erasureIndicator_le_one _)
    have hmono :
        (∫ ω, erasureIndicator (ω.2.2 k i) ^ 2 * ‖localTDAt Φ rμ γ Q θ₀ α ω i k‖ ^ 2 ∂μ) ≤
          ∫ ω, erasureIndicator (ω.2.2 k i) * fPre (qfedTDStepSplit N k ω).1 ∂μ := by
      refine integral_mono_ae hL_int hR_int (ae_of_all _ fun ω ↦ ?_)
      dsimp only
      rw [erasureIndicator_sq, hf_eq]
      exact mul_le_mul_of_nonneg_left (hloc_sq i ω) (erasureIndicator_nonneg _)
    calc
      (∫ ω, erasureIndicator (ω.2.2 k i) ^ 2 * ‖localTDAt Φ rμ γ Q θ₀ α ω i k‖ ^ 2 ∂μ)
          ≤ ∫ ω, erasureIndicator (ω.2.2 k i) * fPre (qfedTDStepSplit N k ω).1 ∂μ := hmono
      _ = p * ∫ ω, fPre (qfedTDStepSplit N k ω).1 ∂μ :=
          integral_erasure_mul_pref_eq (f := fPre) i hfPre_int
      _ = p * (16 * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) + 24 * σ ^ 2) := by
          simp_rw [hf_eq]
          rw [integral_add
            ((integrable_δSqAt Φ Pμ hP rμ hγ₀ hγ₁ s₀ hQ θ₀ α θStar hp0 hp1 k).const_mul 16)
            (integrable_const _), integral_const_mul, integral_const, probReal_univ, smul_eq_mul,
            one_mul]
  let G_unq : QFedTDProbSpace N S Ωq → EuclideanSpace ℝ (Fin m) := fun ω ↦
    ((N : ℝ)⁻¹) • ∑ i : Fin N, erasureIndicator (ω.2.2 k i) • localTDAt Φ rμ γ Q θ₀ α ω i k
  let G_err : QFedTDProbSpace N S Ωq → EuclideanSpace ℝ (Fin m) := fun ω ↦
    ((N : ℝ)⁻¹) • ∑ i : Fin N, erasureIndicator (ω.2.2 k i) •
      (quantTDAt Φ rμ γ Q θ₀ α ω i k - localTDAt Φ rμ γ Q θ₀ α ω i k)
  have hv_split (ω : QFedTDProbSpace N S Ωq) :
      aggDirAt Φ rμ γ Q ω k (qfedTDIterate Φ rμ γ Q θ₀ α k ω) = G_unq ω + G_err ω := by
    dsimp only [G_unq, G_err]
    rw [aggDirAt_def]
    simp only [quantTDAt_def, localTDAt_def]
    rw [← smul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← smul_add, add_sub_cancel]
  have hG_unq_memLp : MemLp G_unq 2 μ := by
    refine MemLp.const_smul (memLp_finsetSum Finset.univ fun i _ ↦ ?_) ((N : ℝ)⁻¹)
    have hloc := memLp_localTDAt hΦ Pμ hP rμ hγ₀ hγ₁ s₀ hQ θ₀ α hp0 hp1 k i
    have hb_meas : Measurable (fun ω : QFedTDProbSpace N S Ωq ↦ erasureIndicator (ω.2.2 k i)) :=
      (measurable_of_countable erasureIndicator).comp
        ((measurable_pi_apply i).comp ((measurable_pi_apply k).comp
          (measurable_snd.comp measurable_snd)))
    refine hloc.norm.mono' (hb_meas.aestronglyMeasurable.smul hloc.aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (erasureIndicator_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (erasureIndicator_le_one _)
  have hG_err_memLp : MemLp G_err 2 μ := by
    have heq : G_err = fun ω ↦
        aggDirAt Φ rμ γ Q ω k (qfedTDIterate Φ rμ γ Q θ₀ α k ω) - G_unq ω := by
      ext ω
      rw [hv_split, add_sub_cancel_left]
    rw [heq]
    exact (memLp_aggDirAt hΦ Pμ hP rμ hγ₀ hγ₁ s₀ hQ θ₀ α hp0 hp1 k).sub hG_unq_memLp
  have hG_unq_bound :
      (∫ ω, ‖G_unq ω‖ ^ 2 ∂μ) ≤
        p * (16 * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) + 24 * σ ^ 2) := by
    have hpt (ω : QFedTDProbSpace N S Ωq) :
        ‖G_unq ω‖ ^ 2 ≤ ((N : ℝ)⁻¹) * ∑ i : Fin N,
          erasureIndicator (ω.2.2 k i) ^ 2 * ‖localTDAt Φ rμ γ Q θ₀ α ω i k‖ ^ 2 := by
      dsimp [G_unq]
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow]
      have hcs := norm_sum_sq_le_card_mul_sum_norm_sq
        (fun i : Fin N ↦ erasureIndicator (ω.2.2 k i) • localTDAt Φ rμ γ Q θ₀ α ω i k)
      simp only [norm_smul, Real.norm_of_nonneg (erasureIndicator_nonneg _), mul_pow] at hcs
      calc
        ((N : ℝ) ^ 2)⁻¹ * ‖∑ i : Fin N, erasureIndicator (ω.2.2 k i) •
            localTDAt Φ rμ γ Q θ₀ α ω i k‖ ^ 2
            ≤ ((N : ℝ) ^ 2)⁻¹ * ((N : ℝ) * ∑ i : Fin N,
                erasureIndicator (ω.2.2 k i) ^ 2 * ‖localTDAt Φ rμ γ Q θ₀ α ω i k‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = ((N : ℝ)⁻¹) * ∑ i : Fin N, erasureIndicator (ω.2.2 k i) ^ 2 *
              ‖localTDAt Φ rμ γ Q θ₀ α ω i k‖ ^ 2 := by
              field_simp [hN_pos.ne']
    have hterm_int (i : Fin N) :
        Integrable (fun ω ↦ erasureIndicator (ω.2.2 k i) ^ 2 *
          ‖localTDAt Φ rμ γ Q θ₀ α ω i k‖ ^ 2) μ := by
      have hloc := (memLp_localTDAt hΦ Pμ hP rμ hγ₀ hγ₁ s₀ hQ θ₀ α hp0 hp1 k i).norm.integrable_sq
      have hb_meas :
          Measurable (fun ω : QFedTDProbSpace N S Ωq ↦ erasureIndicator (ω.2.2 k i) ^ 2) :=
        ((measurable_of_countable erasureIndicator).comp
          ((measurable_pi_apply i).comp ((measurable_pi_apply k).comp
            (measurable_snd.comp measurable_snd)))).pow_const 2
      refine hloc.mono' (hb_meas.aestronglyMeasurable.mul hloc.1) (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
      have hb_le : erasureIndicator (ω.2.2 k i) ^ 2 ≤ 1 := by
        nlinarith [erasureIndicator_nonneg (ω.2.2 k i), erasureIndicator_le_one (ω.2.2 k i)]
      exact mul_le_of_le_one_left (sq_nonneg _) hb_le
    calc
      (∫ ω, ‖G_unq ω‖ ^ 2 ∂μ)
          ≤ ∫ ω, ((N : ℝ)⁻¹) * ∑ i : Fin N, erasureIndicator (ω.2.2 k i) ^ 2 *
              ‖localTDAt Φ rμ γ Q θ₀ α ω i k‖ ^ 2 ∂μ :=
            integral_mono_ae hG_unq_memLp.norm.integrable_sq
              ((integrable_finsetSum Finset.univ fun i _ ↦ hterm_int i).const_mul _)
              (ae_of_all _ hpt)
      _ = ((N : ℝ)⁻¹) * ∑ i : Fin N, ∫ ω, erasureIndicator (ω.2.2 k i) ^ 2 *
            ‖localTDAt Φ rμ γ Q θ₀ α ω i k‖ ^ 2 ∂μ := by
            rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hterm_int i]
      _ ≤ ((N : ℝ)⁻¹) * ∑ _ : Fin N,
            (p * (16 * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) + 24 * σ ^ 2)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ heras_loc i) (by positivity)
      _ = p * (16 * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) + 24 * σ ^ 2) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hN_pos.ne']
  have hG_err_bound :
      (∫ ω, ‖G_err ω‖ ^ 2 ∂μ) ≤
        ζ * p * (16 * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) + 24 * σ ^ 2) := by
    have hq := integral_norm_aggDirQuantErr_sq_le (N := N) hΦ Pμ hP rμ hγ₀ hγ₁ s₀ hQ θ₀ α hp0 hp1 k
    have hsum_le :
        (∑ i : Fin N, ∫ ω, erasureIndicator (ω.2.2 k i) ^ 2 *
          ‖localTDAt Φ rμ γ Q θ₀ α ω i k‖ ^ 2 ∂μ) ≤
        (N : ℝ) * (p * (16 * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) + 24 * σ ^ 2)) := by
      calc
        (∑ i : Fin N, ∫ ω, erasureIndicator (ω.2.2 k i) ^ 2 *
            ‖localTDAt Φ rμ γ Q θ₀ α ω i k‖ ^ 2 ∂μ)
            ≤ ∑ _ : Fin N,
                (p * (16 * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) + 24 * σ ^ 2)) :=
              Finset.sum_le_sum fun i _ ↦ heras_loc i
        _ = (N : ℝ) * (p * (16 * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) + 24 * σ ^ 2)) := by
              simp [Finset.sum_const, nsmul_eq_mul]
    have hN_div : (ζ / (N : ℝ) ^ 2) * (N : ℝ) ≤ ζ := by
      have h1 : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left h1 hQ.zeta_nonneg
    have hM_nn : 0 ≤ p * (16 * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) + 24 * σ ^ 2) := by
      have hδ_nn : 0 ≤ ∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ :=
        integral_nonneg fun _ ↦ sq_nonneg _
      positivity
    calc
      (∫ ω, ‖G_err ω‖ ^ 2 ∂μ)
          ≤ (ζ / (N : ℝ) ^ 2) * ∑ i : Fin N, ∫ ω, erasureIndicator (ω.2.2 k i) ^ 2 *
              ‖localTDAt Φ rμ γ Q θ₀ α ω i k‖ ^ 2 ∂μ := hq
      _ ≤ (ζ / (N : ℝ) ^ 2) * ((N : ℝ) *
            (p * (16 * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) + 24 * σ ^ 2))) :=
          mul_le_mul_of_nonneg_left hsum_le (div_nonneg hQ.zeta_nonneg (sq_nonneg _))
      _ = ((ζ / (N : ℝ) ^ 2) * (N : ℝ)) *
            (p * (16 * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) + 24 * σ ^ 2)) := by ring
      _ ≤ ζ * (p * (16 * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) + 24 * σ ^ 2)) :=
          mul_le_mul_of_nonneg_right hN_div hM_nn
      _ = ζ * p * (16 * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) + 24 * σ ^ 2) := by ring
  have hv_le :
      (∫ ω, ‖aggDirAt Φ rμ γ Q ω k (qfedTDIterate Φ rμ γ Q θ₀ α k ω)‖ ^ 2 ∂μ) ≤
        2 * (∫ ω, ‖G_unq ω‖ ^ 2 ∂μ) + 2 * (∫ ω, ‖G_err ω‖ ^ 2 ∂μ) := by
    have hpt (ω : QFedTDProbSpace N S Ωq) :
        ‖aggDirAt Φ rμ γ Q ω k (qfedTDIterate Φ rμ γ Q θ₀ α k ω)‖ ^ 2 ≤
          2 * ‖G_unq ω‖ ^ 2 + 2 * ‖G_err ω‖ ^ 2 := by
      rw [hv_split]
      exact (norm_add_sq_le_two_mul (G_unq ω) (G_err ω)).trans_eq (by ring)
    calc
      (∫ ω, ‖aggDirAt Φ rμ γ Q ω k (qfedTDIterate Φ rμ γ Q θ₀ α k ω)‖ ^ 2 ∂μ)
          ≤ ∫ ω, (2 * ‖G_unq ω‖ ^ 2 + 2 * ‖G_err ω‖ ^ 2) ∂μ :=
            integral_mono_ae
              (integrable_norm_aggDirAt_sq hΦ Pμ hP rμ hγ₀ hγ₁ s₀ hQ θ₀ α hp0 hp1 k)
              ((hG_unq_memLp.norm.integrable_sq.const_mul 2).add
                (hG_err_memLp.norm.integrable_sq.const_mul 2))
              (ae_of_all _ hpt)
      _ = 2 * (∫ ω, ‖G_unq ω‖ ^ 2 ∂μ) + 2 * (∫ ω, ‖G_err ω‖ ^ 2 ∂μ) := by
            rw [integral_add (hG_unq_memLp.norm.integrable_sq.const_mul 2)
              (hG_err_memLp.norm.integrable_sq.const_mul 2),
              integral_const_mul, integral_const_mul]
  have hδ_nn : 0 ≤ ∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hM_nn : 0 ≤ p * (16 * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) + 24 * σ ^ 2) := by
    positivity
  calc
    (∫ ω, ‖aggDirAt Φ rμ γ Q ω k (qfedTDIterate Φ rμ γ Q θ₀ α k ω)‖ ^ 2 ∂μ)
        ≤ 2 * (∫ ω, ‖G_unq ω‖ ^ 2 ∂μ) + 2 * (∫ ω, ‖G_err ω‖ ^ 2 ∂μ) := hv_le
    _ ≤ 2 * (p * (16 * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) + 24 * σ ^ 2)) +
          2 * (ζ * p * (16 * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) + 24 * σ ^ 2)) :=
        add_le_add (mul_le_mul_of_nonneg_left hG_unq_bound zero_le_two)
          (mul_le_mul_of_nonneg_left hG_err_bound zero_le_two)
    _ ≤ 2 * (ζ' * p * (16 * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) + 24 * σ ^ 2)) +
          2 * (ζ' * p * (16 * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) + 24 * σ ^ 2)) := by
        have h1 : p * (16 * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) + 24 * σ ^ 2) ≤
            ζ' * (p * (16 * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) + 24 * σ ^ 2)) :=
          le_mul_of_one_le_left hM_nn hζ'_ge1
        have h2 : ζ * (p * (16 * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) + 24 * σ ^ 2)) ≤
            ζ' * (p * (16 * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) + 24 * σ ^ 2)) :=
          mul_le_mul_of_nonneg_right hζ_le hM_nn
        linarith
    _ = 64 * p * ζ' * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) + 96 * p * ζ' * σ ^ 2 := by
        ring

end RecursionAndCoarseBound

end Papers.arxiv_2305_08104
