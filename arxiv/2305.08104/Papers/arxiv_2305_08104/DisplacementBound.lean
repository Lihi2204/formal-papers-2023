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

public import Papers.arxiv_2305_08104.DirectionSecondMoment

/-!
# Multi-Step Iterate Displacement Bound (Lemma 3)

This module formalizes Lemma 3 of Dal Fabbro, Mitra, and Pappas
(*"Federated TD Learning over Finite-Rate Erasure Channels: Linear Speedup under Markovian
Sampling"*, `arXiv:2305.08104v1`), together with the zero-step-size specialization
`qfedTDIterate_stepSize_zero` and the conditioning identity `psiAt_T2_mixing_pairing_eq`:

* `lemma_claim_2`: for $\alpha \le \frac{1}{484\tau\zeta'}$ and
  $k \ge 2\tau$, bounds the expected squared $\tau$-step iterate displacement
  $\mathbb{E}[\delta_{k,\tau}^2] = \mathbb{E}[\|\theta_k - \theta_{k-\tau}\|^2]$ in terms of
  $\mathbb{E}[\delta_k^2]$.
* `psiAt_T2_mixing_pairing_eq`: conditions the delayed residual inner product at step $k$ on
  the filtration up to step $k - \tau$ via the Markov transition kernel.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal RealInnerProductSpace

namespace Papers.arxiv_2305_08104

section DisplacementBound

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]

private lemma growing_affine_recurrence_bound {u : ℕ → ℝ} {a b : ℝ} (ha : 0 ≤ a)
    (hstep : ∀ j, u (j + 1) ≤ a * u j + b) (j : ℕ) :
    u j ≤ a ^ j * u 0 + b * ∑ r ∈ Finset.range j, a ^ r := by
  induction j with
  | zero =>
    simp
  | succ j ih =>
    have hmul := mul_le_mul_of_nonneg_left ih ha
    have hnext := hstep j
    have hid :
        a * (a ^ j * u 0 + b * ∑ r ∈ Finset.range j, a ^ r) + b =
          a ^ (j + 1) * u 0 + b * ∑ r ∈ Finset.range (j + 1), a ^ r := by
      calc
        a * (a ^ j * u 0 + b * ∑ r ∈ Finset.range j, a ^ r) + b
            = a ^ (j + 1) * u 0 + b * 1 + ∑ r ∈ Finset.range j, b * a ^ (r + 1) := by
              rw [mul_add, Finset.mul_sum, Finset.mul_sum]
              have hsum :
                  ∑ r ∈ Finset.range j, a * (b * a ^ r) = ∑ r ∈ Finset.range j, b * a ^ (r + 1) :=
                Finset.sum_congr rfl fun r _ ↦ by rw [pow_succ']; ring
              rw [hsum]
              ring
        _ = a ^ (j + 1) * u 0 + b * (∑ r ∈ Finset.range j, a ^ (r + 1) + a ^ 0) := by
              rw [mul_add, Finset.mul_sum, pow_zero]
              ring
        _ = a ^ (j + 1) * u 0 + b * ∑ r ∈ Finset.range (j + 1), a ^ r := by
              rw [Finset.sum_range_succ']
    exact (hnext.trans (add_le_add hmul le_rfl)).trans_eq hid

omit [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- With zero step size $\alpha = 0$, the `QFedTD` iterate remains constant at $\theta_0$. -/
lemma qfedTDIterate_stepSize_zero {N m : ℕ} (Φ : Matrix S (Fin m) ℝ)
    (rμ : S → ℝ) (γ : ℝ) {Ωq : Type*}
    (Q : EuclideanSpace ℝ (Fin m) → Ωq → EuclideanSpace ℝ (Fin m))
    (θ₀ : EuclideanSpace ℝ (Fin m)) (k : ℕ) (ω : QFedTDProbSpace N S Ωq) :
    qfedTDIterate Φ rμ γ Q θ₀ 0 k ω = θ₀ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [qfedTDIterate_succ, ih, zero_smul, add_zero]

private lemma lemma_claim_2_step {N m : ℕ} (hN : 1 ≤ N) {Φ : Matrix S (Fin m) ℝ}
    (hΦ : IsNormalizedFeatures Φ) (Pμ : Matrix S S ℝ) (hP : IsStochasticMatrix Pμ)
    {rμ : S → ℝ} {rbar : ℝ} (hr : ∀ s, |rμ s| ≤ rbar) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (π : S → ℝ) (s₀ : S) {Ωq : Type*} [MeasurableSpace Ωq] {μq : Measure Ωq}
    [IsProbabilityMeasure μq] {Q : EuclideanSpace ℝ (Fin m) → Ωq → EuclideanSpace ℝ (Fin m)}
    {ζ : ℝ} (hQ : IsUnbiasedQuantizer μq Q ζ) (θ₀ : EuclideanSpace ℝ (Fin m))
    {α : ℝ} (hα₀ : 0 < α) (hα_le_1 : α ≤ 1) (θStar : EuclideanSpace ℝ (Fin m))
    (hθStar : steadyTDDir Φ Pμ rμ γ π θStar = 0) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {q τ ℓ : ℕ} (htau : IsTDMixingTime Φ Pμ rμ γ π τ (α ^ q)) (hℓ : τ ≤ ℓ) :
    (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar (ℓ + 1) ω
      ∂qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1) ≤
      (1 + 121 * α * max 1 ζ) *
        (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar ℓ ω ∂qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1) +
      24 * α * p * (max 1 (max rbar ‖θStar‖)) ^ 2 *
        (10 * max 1 ζ / (N : ℝ) + α ^ (2 * q)) := by
  let μ := qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1
  let ζ' := max 1 ζ
  let σ := max 1 (max rbar ‖θStar‖)
  have hζ'_ge1 : 1 ≤ ζ' := le_max_left 1 ζ
  have hpt (ω : QFedTDProbSpace N S Ωq) :
      δSqAt Φ rμ γ Q θ₀ α θStar (ℓ + 1) ω ≤
        (1 + α) * δSqAt Φ rμ γ Q θ₀ α θStar ℓ ω +
          2 * α * ‖aggDirAt Φ rμ γ Q ω ℓ (qfedTDIterate Φ rμ γ Q θ₀ α ℓ ω)‖ ^ 2 := by
    rw [δSqAt_succ_eq]
    have hcs : -⟪θStar - qfedTDIterate Φ rμ γ Q θ₀ α ℓ ω,
        aggDirAt Φ rμ γ Q ω ℓ (qfedTDIterate Φ rμ γ Q θ₀ α ℓ ω)⟫ ≤
        ‖θStar - qfedTDIterate Φ rμ γ Q θ₀ α ℓ ω‖ *
          ‖aggDirAt Φ rμ γ Q ω ℓ (qfedTDIterate Φ rμ γ Q θ₀ α ℓ ω)‖ := by
      simpa using (abs_real_inner_le_norm
        (θStar - qfedTDIterate Φ rμ γ Q θ₀ α ℓ ω)
        (aggDirAt Φ rμ γ Q ω ℓ (qfedTDIterate Φ rμ γ Q θ₀ α ℓ ω))).trans' (neg_le_abs _)
    have ham := two_mul_le_div_add_mul (η := (1 : ℝ)) zero_lt_one
      (x := ‖θStar - qfedTDIterate Φ rμ γ Q θ₀ α ℓ ω‖)
      (y := ‖aggDirAt Φ rμ γ Q ω ℓ (qfedTDIterate Φ rμ γ Q θ₀ α ℓ ω)‖)
    simp only [div_one, one_mul] at ham
    rw [δSqAt_def]
    set dNorm := ‖θStar - qfedTDIterate Φ rμ γ Q θ₀ α ℓ ω‖
    set gNorm := ‖aggDirAt Φ rμ γ Q ω ℓ (qfedTDIterate Φ rμ γ Q θ₀ α ℓ ω)‖
    have h1 : -2 * α * ⟪θStar - qfedTDIterate Φ rμ γ Q θ₀ α ℓ ω,
        aggDirAt Φ rμ γ Q ω ℓ (qfedTDIterate Φ rμ γ Q θ₀ α ℓ ω)⟫ ≤
        α * (dNorm ^ 2 + gNorm ^ 2) := by
      calc
        -2 * α * ⟪θStar - qfedTDIterate Φ rμ γ Q θ₀ α ℓ ω,
            aggDirAt Φ rμ γ Q ω ℓ (qfedTDIterate Φ rμ γ Q θ₀ α ℓ ω)⟫
            = α * (2 * -⟪θStar - qfedTDIterate Φ rμ γ Q θ₀ α ℓ ω,
                aggDirAt Φ rμ γ Q ω ℓ (qfedTDIterate Φ rμ γ Q θ₀ α ℓ ω)⟫) := by ring
        _ ≤ α * (2 * (dNorm * gNorm)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs (by norm_num)) hα₀.le
        _ = α * (2 * dNorm * gNorm) := by ring
        _ ≤ α * (dNorm ^ 2 + gNorm ^ 2) := mul_le_mul_of_nonneg_left ham hα₀.le
    have h2 : α ^ 2 * gNorm ^ 2 ≤ α * gNorm ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg α]) (sq_nonneg gNorm)
    linarith
  have h1 :
      (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar (ℓ + 1) ω ∂μ) ≤
        (1 + α) * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar ℓ ω ∂μ) +
          2 * α * (∫ ω, ‖aggDirAt Φ rμ γ Q ω ℓ
            (qfedTDIterate Φ rμ γ Q θ₀ α ℓ ω)‖ ^ 2 ∂μ) := by
    have hi1 :=
      (integrable_δSqAt (N := N) Φ Pμ hP rμ hγ₀ hγ₁ s₀ hQ θ₀ α θStar hp0 hp1 ℓ).const_mul
        (1 + α)
    have hi2 :=
      (integrable_norm_aggDirAt_sq (N := N) hΦ Pμ hP rμ hγ₀ hγ₁ s₀ hQ θ₀ α hp0 hp1 ℓ).const_mul
        (2 * α)
    calc
      (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar (ℓ + 1) ω ∂μ)
          ≤ ∫ ω, ((1 + α) * δSqAt Φ rμ γ Q θ₀ α θStar ℓ ω +
              2 * α * ‖aggDirAt Φ rμ γ Q ω ℓ (qfedTDIterate Φ rμ γ Q θ₀ α ℓ ω)‖ ^ 2) ∂μ :=
            integral_mono_ae
              (integrable_δSqAt (N := N) Φ Pμ hP rμ hγ₀ hγ₁ s₀ hQ θ₀ α θStar hp0 hp1 (ℓ + 1))
              (hi1.add hi2) (ae_of_all _ hpt)
      _ = (1 + α) * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar ℓ ω ∂μ) +
            2 * α * (∫ ω, ‖aggDirAt Φ rμ γ Q ω ℓ
              (qfedTDIterate Φ rμ γ Q θ₀ α ℓ ω)‖ ^ 2 ∂μ) := by
            rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul]
  have hcl1 := lemma_claim_1 hN hΦ Pμ hP hr hγ₀ hγ₁ π s₀ hQ θ₀ hα₀.le θStar hθStar hp0 hp1 htau hℓ
  change (∫ ω, ‖aggDirAt Φ rμ γ Q ω ℓ (qfedTDIterate Φ rμ γ Q θ₀ α ℓ ω)‖ ^ 2 ∂μ) ≤
    60 * ζ' * p * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar ℓ ω ∂μ) +
      12 * σ ^ 2 * p * (10 * ζ' / (N : ℝ) + α ^ (2 * q)) at hcl1
  have hδ_nn : 0 ≤ ∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar ℓ ω ∂μ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hc_le : 1 + α + 120 * α * ζ' * p ≤ 1 + 121 * α * ζ' := by
    have hα_le : α ≤ α * ζ' := le_mul_of_one_le_right hα₀.le hζ'_ge1
    have hp_le : 120 * α * ζ' * p ≤ 120 * α * ζ' :=
      mul_le_of_le_one_right (by positivity) hp1
    linarith
  calc
    (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar (ℓ + 1) ω ∂μ)
        ≤ (1 + α) * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar ℓ ω ∂μ) +
            2 * α * (60 * ζ' * p * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar ℓ ω ∂μ) +
              12 * σ ^ 2 * p * (10 * ζ' / (N : ℝ) + α ^ (2 * q))) :=
          h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hcl1 (by positivity)))
    _ = (1 + α + 120 * α * ζ' * p) * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar ℓ ω ∂μ) +
          24 * α * p * σ ^ 2 * (10 * ζ' / (N : ℝ) + α ^ (2 * q)) := by
          ring
    _ ≤ (1 + 121 * α * ζ') * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar ℓ ω ∂μ) +
          24 * α * p * σ ^ 2 * (10 * ζ' / (N : ℝ) + α ^ (2 * q)) :=
          add_le_add (mul_le_mul_of_nonneg_right hc_le hδ_nn) le_rfl

/-- **Lemma 3**: For $\alpha \le \frac{1}{484\tau\zeta'}$ and
$k \ge 2\tau$, the expected squared $\tau$-step iterate displacement satisfies
$$\mathbb{E}[\delta_{k,\tau}^2] \le 480 \alpha^2 \tau^2 p \zeta' \mathbb{E}[\delta_k^2] +
\alpha^2 \tau^2 p \sigma^2 \left(\frac{360 \zeta'}{N} + 4 \alpha^q\right).$$ -/
theorem lemma_claim_2 {N m : ℕ} (hN : 1 ≤ N) {Φ : Matrix S (Fin m) ℝ}
    (hΦ : IsNormalizedFeatures Φ) (Pμ : Matrix S S ℝ) (hP : IsStochasticMatrix Pμ)
    {rμ : S → ℝ} {rbar : ℝ} (hr : ∀ s, |rμ s| ≤ rbar) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (π : S → ℝ) (s₀ : S) {Ωq : Type*} [MeasurableSpace Ωq] {μq : Measure Ωq}
    [IsProbabilityMeasure μq] {Q : EuclideanSpace ℝ (Fin m) → Ωq → EuclideanSpace ℝ (Fin m)}
    {ζ : ℝ} (hQ : IsUnbiasedQuantizer μq Q ζ) (θ₀ : EuclideanSpace ℝ (Fin m))
    {α : ℝ} (hα₀ : 0 ≤ α) (θStar : EuclideanSpace ℝ (Fin m))
    (hθStar : steadyTDDir Φ Pμ rμ γ π θStar = 0) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {q τ k : ℕ} (hq : 2 ≤ q) (hτ : 1 ≤ τ) (htau : IsTDMixingTime Φ Pμ rμ γ π τ (α ^ q))
    (hα : α ≤ 1 / (484 * (τ : ℝ) * max 1 ζ)) (hk : 2 * τ ≤ k) :
    (∫ ω : QFedTDProbSpace N S Ωq, δDiffSqAt Φ rμ γ Q θ₀ α k τ ω
      ∂qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1) ≤
    480 * α ^ 2 * (τ : ℝ) ^ 2 * p * (max 1 ζ) *
      (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1) +
      α ^ 2 * (τ : ℝ) ^ 2 * p * (max 1 (max rbar ‖θStar‖)) ^ 2 *
        (360 * (max 1 ζ) / (N : ℝ) + 4 * α ^ q) := by
  rcases eq_or_lt_of_le hα₀ with rfl | hα_pos
  · have hzero :
        (fun ω : QFedTDProbSpace N S Ωq ↦ δDiffSqAt Φ rμ γ Q θ₀ 0 k τ ω) = fun _ ↦ 0 := by
      ext ω
      rw [δDiffSqAt_def, qfedTDIterate_stepSize_zero, qfedTDIterate_stepSize_zero, sub_self,
        norm_zero, sq]
      ring
    rw [hzero, integral_zero]
    simp
  let μ := qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1
  let ζ' := max 1 ζ
  let σ := max 1 (max rbar ‖θStar‖)
  have hN_pos : (0 : ℝ) < N := by positivity
  have hτ_pos : (0 : ℝ) < τ := by positivity
  have hτ_ge1 : (1 : ℝ) ≤ τ := by exact_mod_cast hτ
  have hζ'_ge1 : 1 ≤ ζ' := le_max_left 1 ζ
  have hσ_ge1 : 1 ≤ σ := le_max_left _ _
  have hατζ_le : α * (τ : ℝ) * ζ' ≤ 1 / 484 := by
    have h1 : α * (484 * (τ : ℝ) * ζ') ≤ 1 := by
      rwa [le_div_iff₀ (by positivity)] at hα
    linarith
  have hα_le_ninth : α ≤ 1 / 9 := by
    have h1 : α * 1 * 1 ≤ α * (τ : ℝ) * ζ' :=
      mul_le_mul (mul_le_mul_of_nonneg_left hτ_ge1 hα₀) hζ'_ge1 (by positivity) (by positivity)
    linarith
  have hα_le_1 : α ≤ 1 := by linarith
  let B : ℝ := 24 * α * p * σ ^ 2 * (10 * ζ' / (N : ℝ) + α ^ (2 * q))
  have hB_nn : 0 ≤ B := by positivity
  let u : ℕ → ℝ := fun j ↦ ∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar (k - τ + j) ω ∂μ
  have hu_step (j : ℕ) : u (j + 1) ≤ (1 + 121 * α * ζ') * u j + B := by
    dsimp [u]
    have heq : k - τ + (j + 1) = (k - τ + j) + 1 := by omega
    rw [heq]
    exact lemma_claim_2_step hN hΦ Pμ hP hr hγ₀ hγ₁ π s₀ hQ θ₀ hα_pos hα_le_1
      θStar hθStar hp0 hp1 htau (by omega)
  have hu_bound {j : ℕ} (hj : j ≤ τ) : u j ≤ 2 * u 0 + 2 * (τ : ℝ) * B := by
    have haff := growing_affine_recurrence_bound (a := 1 + 121 * α * ζ') (b := B)
      (by positivity) hu_step j
    have hr_nn : 0 ≤ 1 + 121 * α * ζ' := by positivity
    have hr_ge1 : 1 ≤ 1 + 121 * α * ζ' := by linarith [show 0 ≤ 121 * α * ζ' by positivity]
    have hpow_le : (1 + 121 * α * ζ') ^ j ≤ 2 :=
      (pow_le_pow_right₀ hr_ge1 hj).trans
        (one_add_pow_le_two (by positivity) (by linarith))
    have hsum_le : (∑ r ∈ Finset.range j, (1 + 121 * α * ζ') ^ r) ≤ 2 * (τ : ℝ) := by
      have hsub : Finset.range j ⊆ Finset.range τ := Finset.range_mono hj
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ pow_nonneg hr_nn _).trans
        (sum_one_add_pow_le_two_mul (by positivity) (by linarith))
    have hu0_nn : 0 ≤ u 0 := integral_nonneg fun _ ↦ sq_nonneg _
    nlinarith
  have hdiff_pt (ω : QFedTDProbSpace N S Ωq) :
      δDiffSqAt Φ rμ γ Q θ₀ α k τ ω ≤
        (τ : ℝ) * α ^ 2 * ∑ j ∈ Finset.range τ,
          ‖aggDirAt Φ rμ γ Q ω (k - τ + j) (qfedTDIterate Φ rμ γ Q θ₀ α (k - τ + j) ω)‖ ^ 2 := by
    have htel :
        qfedTDIterate Φ rμ γ Q θ₀ α k ω - qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω =
          ∑ j ∈ Finset.range τ,
            α • aggDirAt Φ rμ γ Q ω (k - τ + j) (qfedTDIterate Φ rμ γ Q θ₀ α (k - τ + j) ω) := by
      have hsub_sum := Finset.sum_range_sub
        (fun j ↦ qfedTDIterate Φ rμ γ Q θ₀ α (k - τ + j) ω) τ
      have hktau_add : k - τ + τ = k := Nat.sub_add_cancel (by omega)
      rw [hktau_add, Nat.add_zero] at hsub_sum
      rw [← hsub_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have heq : k - τ + (j + 1) = (k - τ + j) + 1 := by omega
      rw [heq, qfedTDIterate_succ, add_sub_cancel_left]
    rw [δDiffSqAt_def, htel]
    have hcs := norm_finset_sum_sq_le_card_mul_sum_norm_sq (Finset.range τ)
      (fun j ↦ α • aggDirAt Φ rμ γ Q ω (k - τ + j) (qfedTDIterate Φ rμ γ Q θ₀ α (k - τ + j) ω))
    simp only [Finset.card_range, norm_smul, Real.norm_of_nonneg hα₀, mul_pow] at hcs
    rw [← Finset.mul_sum] at hcs
    exact hcs.trans_eq (by ring)
  have hdiff_u0 :
      (∫ ω, δDiffSqAt Φ rμ γ Q θ₀ α k τ ω ∂μ) ≤
        120 * α ^ 2 * (τ : ℝ) ^ 2 * p * ζ' * u 0 +
          α ^ 2 * (τ : ℝ) ^ 2 * p * σ ^ 2 * (180 * ζ' / (N : ℝ) + 2 * α ^ q) := by
    have hterm_int (j : ℕ) :
        Integrable (fun ω ↦ ‖aggDirAt Φ rμ γ Q ω (k - τ + j)
          (qfedTDIterate Φ rμ γ Q θ₀ α (k - τ + j) ω)‖ ^ 2) μ :=
      integrable_norm_aggDirAt_sq (N := N) hΦ Pμ hP rμ hγ₀ hγ₁ s₀ hQ θ₀ α hp0 hp1 (k - τ + j)
    have hsum_int :
        Integrable (fun ω ↦ (τ : ℝ) * α ^ 2 * ∑ j ∈ Finset.range τ,
          ‖aggDirAt Φ rμ γ Q ω (k - τ + j)
            (qfedTDIterate Φ rμ γ Q θ₀ α (k - τ + j) ω)‖ ^ 2) μ :=
      (integrable_finsetSum (Finset.range τ) fun j _ ↦ hterm_int j).const_mul _
    have h1 :
        (∫ ω, δDiffSqAt Φ rμ γ Q θ₀ α k τ ω ∂μ) ≤
          (τ : ℝ) * α ^ 2 * ∑ j ∈ Finset.range τ,
            ∫ ω, ‖aggDirAt Φ rμ γ Q ω (k - τ + j)
              (qfedTDIterate Φ rμ γ Q θ₀ α (k - τ + j) ω)‖ ^ 2 ∂μ := by
      calc
        (∫ ω, δDiffSqAt Φ rμ γ Q θ₀ α k τ ω ∂μ)
            ≤ ∫ ω, ((τ : ℝ) * α ^ 2 * ∑ j ∈ Finset.range τ,
                ‖aggDirAt Φ rμ γ Q ω (k - τ + j)
                  (qfedTDIterate Φ rμ γ Q θ₀ α (k - τ + j) ω)‖ ^ 2) ∂μ :=
              integral_mono_ae
                (integrable_δDiffSqAt (N := N) Φ Pμ hP rμ hγ₀ hγ₁ s₀ hQ θ₀ α hp0 hp1 k τ)
                hsum_int (ae_of_all _ hdiff_pt)
        _ = (τ : ℝ) * α ^ 2 * ∑ j ∈ Finset.range τ,
              ∫ ω, ‖aggDirAt Φ rμ γ Q ω (k - τ + j)
                (qfedTDIterate Φ rμ γ Q θ₀ α (k - τ + j) ω)‖ ^ 2 ∂μ := by
              rw [integral_const_mul,
                integral_finsetSum (Finset.range τ) fun j _ ↦ hterm_int j]
    have h2 :
        (∑ j ∈ Finset.range τ,
          ∫ ω, ‖aggDirAt Φ rμ γ Q ω (k - τ + j)
            (qfedTDIterate Φ rμ γ Q θ₀ α (k - τ + j) ω)‖ ^ 2 ∂μ) ≤
        (τ : ℝ) * (60 * ζ' * p * (2 * u 0 + 2 * (τ : ℝ) * B) +
          12 * σ ^ 2 * p * (10 * ζ' / (N : ℝ) + α ^ (2 * q))) := by
      calc
        (∑ j ∈ Finset.range τ,
            ∫ ω, ‖aggDirAt Φ rμ γ Q ω (k - τ + j)
              (qfedTDIterate Φ rμ γ Q θ₀ α (k - τ + j) ω)‖ ^ 2 ∂μ)
            ≤ ∑ _j ∈ Finset.range τ,
                (60 * ζ' * p * (2 * u 0 + 2 * (τ : ℝ) * B) +
                  12 * σ ^ 2 * p * (10 * ζ' / (N : ℝ) + α ^ (2 * q))) := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hj_lt : j < τ := Finset.mem_range.mp hj
              have hcl := lemma_claim_1 hN hΦ Pμ hP hr hγ₀ hγ₁ π s₀ hQ θ₀ hα₀ θStar hθStar
                hp0 hp1 htau (by omega : τ ≤ k - τ + j)
              change (∫ ω, ‖aggDirAt Φ rμ γ Q ω (k - τ + j)
                  (qfedTDIterate Φ rμ γ Q θ₀ α (k - τ + j) ω)‖ ^ 2 ∂μ) ≤
                60 * ζ' * p * u j + 12 * σ ^ 2 * p * (10 * ζ' / (N : ℝ) + α ^ (2 * q)) at hcl
              have hu_j := hu_bound (Nat.le_of_lt hj_lt)
              exact hcl.trans (add_le_add
                (mul_le_mul_of_nonneg_left hu_j (by positivity)) le_rfl)
        _ = (τ : ℝ) * (60 * ζ' * p * (2 * u 0 + 2 * (τ : ℝ) * B) +
              12 * σ ^ 2 * p * (10 * ζ' / (N : ℝ) + α ^ (2 * q))) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hB_exp :
        (τ : ℝ) * α ^ 2 * ((τ : ℝ) * (60 * ζ' * p * (2 * u 0 + 2 * (τ : ℝ) * B) +
          12 * σ ^ 2 * p * (10 * ζ' / (N : ℝ) + α ^ (2 * q)))) =
        120 * α ^ 2 * (τ : ℝ) ^ 2 * p * ζ' * u 0 +
          (120 * α * (τ : ℝ) * ζ' * p + 1 / 2) *
            (24 * α ^ 2 * (τ : ℝ) ^ 2 * p * σ ^ 2 * (10 * ζ' / (N : ℝ) + α ^ (2 * q))) := by
      dsimp [B]
      ring
    have hcoeff_B : 120 * α * (τ : ℝ) * ζ' * p + 1 / 2 ≤ 3 / 4 := by
      nlinarith
    have hα2q : 18 * α ^ (2 * q) ≤ 2 * α ^ q := by
      have hq_sub : 2 * q = q + q := by ring
      rw [hq_sub, pow_add]
      have hαq_le : α ^ q ≤ (1 / 9) ^ 2 :=
        (pow_le_pow_left₀ hα₀ hα_le_ninth q).trans
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) hq)
      nlinarith [pow_nonneg hα₀ q]
    have h3 :
        (120 * α * (τ : ℝ) * ζ' * p + 1 / 2) *
          (24 * α ^ 2 * (τ : ℝ) ^ 2 * p * σ ^ 2 * (10 * ζ' / (N : ℝ) + α ^ (2 * q))) ≤
        α ^ 2 * (τ : ℝ) ^ 2 * p * σ ^ 2 * (180 * ζ' / (N : ℝ) + 2 * α ^ q) := by
      calc
        (120 * α * (τ : ℝ) * ζ' * p + 1 / 2) *
            (24 * α ^ 2 * (τ : ℝ) ^ 2 * p * σ ^ 2 * (10 * ζ' / (N : ℝ) + α ^ (2 * q)))
            ≤ (3 / 4) * (24 * α ^ 2 * (τ : ℝ) ^ 2 * p * σ ^ 2 *
                (10 * ζ' / (N : ℝ) + α ^ (2 * q))) :=
              mul_le_mul_of_nonneg_right hcoeff_B (by positivity)
        _ = α ^ 2 * (τ : ℝ) ^ 2 * p * σ ^ 2 * (180 * ζ' / (N : ℝ) + 18 * α ^ (2 * q)) := by
              ring
        _ ≤ α ^ 2 * (τ : ℝ) ^ 2 * p * σ ^ 2 * (180 * ζ' / (N : ℝ) + 2 * α ^ q) :=
              mul_le_mul_of_nonneg_left (add_le_add le_rfl hα2q) (by positivity)
    calc
      (∫ ω, δDiffSqAt Φ rμ γ Q θ₀ α k τ ω ∂μ)
          ≤ (τ : ℝ) * α ^ 2 * ∑ j ∈ Finset.range τ,
              ∫ ω, ‖aggDirAt Φ rμ γ Q ω (k - τ + j)
                (qfedTDIterate Φ rμ γ Q θ₀ α (k - τ + j) ω)‖ ^ 2 ∂μ := h1
      _ ≤ (τ : ℝ) * α ^ 2 * ((τ : ℝ) * (60 * ζ' * p * (2 * u 0 + 2 * (τ : ℝ) * B) +
            12 * σ ^ 2 * p * (10 * ζ' / (N : ℝ) + α ^ (2 * q)))) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 120 * α ^ 2 * (τ : ℝ) ^ 2 * p * ζ' * u 0 +
            (120 * α * (τ : ℝ) * ζ' * p + 1 / 2) *
              (24 * α ^ 2 * (τ : ℝ) ^ 2 * p * σ ^ 2 * (10 * ζ' / (N : ℝ) + α ^ (2 * q))) :=
          hB_exp
      _ ≤ 120 * α ^ 2 * (τ : ℝ) ^ 2 * p * ζ' * u 0 +
            α ^ 2 * (τ : ℝ) ^ 2 * p * σ ^ 2 * (180 * ζ' / (N : ℝ) + 2 * α ^ q) :=
          add_le_add le_rfl h3
  have hu0_le :
      u 0 ≤ 2 * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) +
        2 * (∫ ω, δDiffSqAt Φ rμ γ Q θ₀ α k τ ω ∂μ) := by
    have hpt (ω : QFedTDProbSpace N S Ωq) :
        δSqAt Φ rμ γ Q θ₀ α θStar (k - τ + 0) ω ≤
          2 * δSqAt Φ rμ γ Q θ₀ α θStar k ω + 2 * δDiffSqAt Φ rμ γ Q θ₀ α k τ ω := by
      rw [Nat.add_zero, δSqAt_def, δSqAt_def, δDiffSqAt_def]
      have hsplit : θStar - qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω =
          (θStar - qfedTDIterate Φ rμ γ Q θ₀ α k ω) +
            (qfedTDIterate Φ rμ γ Q θ₀ α k ω - qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω) := by
        abel
      rw [hsplit]
      exact (norm_add_sq_le_two_mul _ _).trans_eq (by ring)
    have hi1 :=
      (integrable_δSqAt (N := N) Φ Pμ hP rμ hγ₀ hγ₁ s₀ hQ θ₀ α θStar hp0 hp1 k).const_mul 2
    have hi2 :=
      (integrable_δDiffSqAt (N := N) Φ Pμ hP rμ hγ₀ hγ₁ s₀ hQ θ₀ α hp0 hp1 k τ).const_mul 2
    calc
      u 0 ≤ ∫ ω, (2 * δSqAt Φ rμ γ Q θ₀ α θStar k ω +
            2 * δDiffSqAt Φ rμ γ Q θ₀ α k τ ω) ∂μ :=
          integral_mono_ae
            (integrable_δSqAt (N := N) Φ Pμ hP rμ hγ₀ hγ₁ s₀ hQ θ₀ α θStar hp0 hp1 (k - τ + 0))
            (hi1.add hi2) (ae_of_all _ hpt)
      _ = 2 * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) +
            2 * (∫ ω, δDiffSqAt Φ rμ γ Q θ₀ α k τ ω ∂μ) := by
          rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul]
  have hsmall : 240 * α ^ 2 * (τ : ℝ) ^ 2 * p * ζ' ≤ 1 / 2 := by
    have hsq : α ^ 2 * (τ : ℝ) ^ 2 * ζ' ^ 2 ≤ (1 / 484) ^ 2 := by
      nlinarith [show 0 ≤ α * (τ : ℝ) * ζ' by positivity]
    have hζ_sq : ζ' ≤ ζ' ^ 2 := by nlinarith
    have h1 : α ^ 2 * (τ : ℝ) ^ 2 * ζ' ≤ (1 / 484) ^ 2 := by
      nlinarith [sq_nonneg α, sq_nonneg (τ : ℝ)]
    nlinarith [show 0 ≤ α ^ 2 * (τ : ℝ) ^ 2 * ζ' by positivity]
  have hdiff_nn : 0 ≤ ∫ ω, δDiffSqAt Φ rμ γ Q θ₀ α k τ ω ∂μ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hcomb :
      (∫ ω, δDiffSqAt Φ rμ γ Q θ₀ α k τ ω ∂μ) ≤
        240 * α ^ 2 * (τ : ℝ) ^ 2 * p * ζ' * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) +
          (1 / 2) * (∫ ω, δDiffSqAt Φ rμ γ Q θ₀ α k τ ω ∂μ) +
          α ^ 2 * (τ : ℝ) ^ 2 * p * σ ^ 2 * (180 * ζ' / (N : ℝ) + 2 * α ^ q) := by
    set I0 : ℝ := ∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar (k - τ + 0) ω ∂μ
    set Ik : ℝ := ∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ
    set Idiff : ℝ := ∫ ω, δDiffSqAt Φ rμ γ Q θ₀ α k τ ω ∂μ
    set c0 : ℝ := 120 * α ^ 2 * (τ : ℝ) ^ 2 * p * ζ'
    set C0 : ℝ := α ^ 2 * (τ : ℝ) ^ 2 * p * σ ^ 2 * (180 * ζ' / (N : ℝ) + 2 * α ^ q)
    have hdiff_u0' : Idiff ≤ c0 * I0 + C0 := hdiff_u0
    have hu0_le' : I0 ≤ 2 * Ik + 2 * Idiff := hu0_le
    have hmul : c0 * I0 ≤ c0 * (2 * Ik + 2 * Idiff) :=
      mul_le_mul_of_nonneg_left hu0_le' (by dsimp [c0]; positivity)
    have hhalf : 2 * c0 * Idiff ≤ (1 / 2) * Idiff := by
      have hsmall' : 2 * c0 ≤ 1 / 2 := by dsimp [c0]; linarith only [hsmall]
      exact mul_le_mul_of_nonneg_right hsmall' hdiff_nn
    have hlin : Idiff ≤ 2 * c0 * Ik + (1 / 2) * Idiff + C0 := by
      linarith only [hdiff_u0', hmul, hhalf]
    have hlin' :
        Idiff ≤ 240 * α ^ 2 * (τ : ℝ) ^ 2 * p * ζ' * Ik + (1 / 2) * Idiff + C0 := by
      dsimp only [c0] at hlin
      linarith only [hlin]
    simpa only [C0, mul_assoc] using hlin'
  have hhalf_le :
      (1 / 2) * (∫ ω, δDiffSqAt Φ rμ γ Q θ₀ α k τ ω ∂μ) ≤
        240 * α ^ 2 * (τ : ℝ) ^ 2 * p * ζ' * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) +
          α ^ 2 * (τ : ℝ) ^ 2 * p * σ ^ 2 * (180 * ζ' / (N : ℝ) + 2 * α ^ q) := by
    linarith only [hcomb]
  dsimp only [μ, ζ', σ] at hhalf_le
  have h2 :
      (∫ ω, δDiffSqAt Φ rμ γ Q θ₀ α k τ ω ∂qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1) ≤
        2 * (240 * α ^ 2 * (τ : ℝ) ^ 2 * p * max 1 ζ *
          (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1) +
            α ^ 2 * (τ : ℝ) ^ 2 * p * max 1 (max rbar ‖θStar‖) ^ 2 *
              (180 * max 1 ζ / (N : ℝ) + 2 * α ^ q)) := by
    linarith only [hhalf_le]
  exact h2.trans_eq (by ring)

/-- Conditioning identity for the delayed residual inner product at time $k$ given the trajectory
and channel randomness up to time $k - \tau$. -/
lemma psiAt_T2_mixing_pairing_eq {N m : ℕ} {Φ : Matrix S (Fin m) ℝ}
    (hΦ : IsNormalizedFeatures Φ) (Pμ : Matrix S S ℝ) (hP : IsStochasticMatrix Pμ)
    {rμ : S → ℝ} {rbar : ℝ} (hr : ∀ s, |rμ s| ≤ rbar) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (π : S → ℝ) (s₀ : S) {Ωq : Type*} [MeasurableSpace Ωq] {μq : Measure Ωq}
    [IsProbabilityMeasure μq] {Q : EuclideanSpace ℝ (Fin m) → Ωq → EuclideanSpace ℝ (Fin m)}
    {ζ : ℝ} (hQ : IsUnbiasedQuantizer μq Q ζ) (θ₀ : EuclideanSpace ℝ (Fin m)) (α : ℝ)
    (θStar : EuclideanSpace ℝ (Fin m)) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {τ k : ℕ} (hk : τ ≤ k) (i : Fin N) :
    (∫ ω : QFedTDProbSpace N S Ωq,
      ⟪qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω - θStar,
        tdDir Φ γ (qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω) (obsAt rμ ω i k) -
          steadyTDDir Φ Pμ rμ γ π (qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω)⟫
      ∂qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1) =
    ∫ ω : QFedTDProbSpace N S Ωq,
      ⟪qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω - θStar,
        condTDDir Φ Pμ rμ γ τ (ω.1 i (k - τ))
          (qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω) -
        steadyTDDir Φ Pμ rμ γ π (qfedTDIterate Φ rμ γ Q θ₀ α (k - τ) ω)⟫
      ∂qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1 := by
  have : Nonempty S := ⟨s₀⟩
  let d := k - τ
  have hkd : k - d = τ := by omega
  let μ := qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1
  let ν := agentTrajMeasure Pμ hP s₀
  let μRestTraj := Measure.infinitePi fun _ : {l : Fin N // l ≠ i} ↦ ν
  let μChan := (fullQuantMeasure N μq).prod (fullErasureMeasure N p hp0 hp1)
  let splitAll : QFedTDProbSpace N S Ωq →
      (ℕ → S) × (({l : Fin N // l ≠ i} → ℕ → S) ×
        ((ℕ → Fin N → Ωq) × (ℕ → Fin N → Bool))) :=
    fun ω ↦ (ω.1 i, ((fun l ↦ ω.1 l.1), ω.2))
  have hsplit_meas : Measurable splitAll :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((Measurable.of_eval fun l ↦ (measurable_pi_apply l.1).comp measurable_fst).prodMk
        measurable_snd)
  have hmap_split : μ.map splitAll = ν.prod (μRestTraj.prod μChan) := by
    let split_i : (Fin N → ℕ → S) → (ℕ → S) × ({l : Fin N // l ≠ i} → ℕ → S) :=
      fun trajs ↦ (trajs i, fun l ↦ trajs l.1)
    have hsplit_i_meas : Measurable split_i :=
      (measurable_pi_apply i).prodMk (Measurable.of_eval fun l ↦ measurable_pi_apply l.1)
    let eAssoc : ((ℕ → S) × ({l : Fin N // l ≠ i} → ℕ → S)) ×
        ((ℕ → Fin N → Ωq) × (ℕ → Fin N → Bool)) ≃ᵐ
        (ℕ → S) × (({l : Fin N // l ≠ i} → ℕ → S) ×
          ((ℕ → Fin N → Ωq) × (ℕ → Fin N → Bool))) :=
      MeasurableEquiv.prodAssoc
    have hcomp : splitAll = eAssoc ∘ Prod.map split_i id := by
      ext ω <;> rfl
    rw [hcomp, ← Measure.map_map eAssoc.measurable (hsplit_i_meas.prodMap measurable_id)]
    dsimp only [μ, split_i]
    rw [qfedTDMeasure_def, ← Measure.map_prod_map _ _ hsplit_i_meas measurable_id,
      jointTrajMeasure_def, infinitePi_map_eval_ne (fun _ : Fin N ↦ ν) i, Measure.map_id]
    refine Measure.ext_prod fun {s1 s23} hs1 hs23 ↦ ?_
    rw [Measure.map_apply eAssoc.measurable (hs1.prod hs23), Measure.prod_prod]
    let lhsM : Measure (({l : Fin N // l ≠ i} → ℕ → S) ×
        ((ℕ → Fin N → Ωq) × (ℕ → Fin N → Bool))) :=
      (((ν.prod μRestTraj).prod μChan).map eAssoc).restrict (s1 ×ˢ Set.univ) |>.snd
    let rhsM : Measure (({l : Fin N // l ≠ i} → ℕ → S) ×
        ((ℕ → Fin N → Ωq) × (ℕ → Fin N → Bool))) :=
      (ν s1) • (μRestTraj.prod μChan)
    have hlhs : ∀ {u : Set (({l : Fin N // l ≠ i} → ℕ → S) ×
        ((ℕ → Fin N → Ωq) × (ℕ → Fin N → Bool)))}, MeasurableSet u →
        lhsM u = ((ν.prod μRestTraj).prod μChan) (eAssoc ⁻¹' (s1 ×ˢ u)) := by
      intro u hu
      dsimp [lhsM]
      rw [Measure.snd_apply hu, ← Set.univ_prod,
        Measure.restrict_apply (MeasurableSet.univ.prod hu),
        Measure.map_apply eAssoc.measurable ((MeasurableSet.univ.prod hu).inter
          (hs1.prod MeasurableSet.univ)),
        Set.prod_inter_prod, Set.univ_inter, Set.inter_univ]
    have hrhs : ∀ {u : Set (({l : Fin N // l ≠ i} → ℕ → S) ×
        ((ℕ → Fin N → Ωq) × (ℕ → Fin N → Bool)))}, MeasurableSet u →
        rhsM u = ν s1 * (μRestTraj.prod μChan) u := by
      intro u _
      simp [rhsM]
    have heq : lhsM = rhsM := by
      refine Measure.ext_prod fun {s2 s3} hs2 hs3 ↦ ?_
      rw [hlhs (hs2.prod hs3), hrhs (hs2.prod hs3), Measure.prod_prod]
      have hpre : eAssoc ⁻¹' (s1 ×ˢ (s2 ×ˢ s3)) = (s1 ×ˢ s2) ×ˢ s3 := by
        ext ⟨⟨a, b⟩, c⟩
        simp [eAssoc, MeasurableEquiv.prodAssoc, and_assoc]
      rw [hpre, Measure.prod_prod, Measure.prod_prod, mul_assoc]
    simpa [hlhs hs23, hrhs hs23] using congrFun (congrArg DFunLike.coe heq) s23
  let rebuild : (({l : Fin N // l ≠ i} → ℕ → S) ×
      ((ℕ → Fin N → Ωq) × (ℕ → Fin N → Bool))) →
      (Fin (d + 1) → S) → Fin N → Fin (d + 1) → S :=
    fun ctx u j t ↦
      if hji : j = i then u t
      else ctx.1 ⟨j, hji⟩ t.1
  let G_ctx (ctx : ({l : Fin N // l ≠ i} → ℕ → S) ×
      ((ℕ → Fin N → Ωq) × (ℕ → Fin N → Bool)))
      (u : Fin (d + 1) → S) : EuclideanSpace ℝ (Fin m) :=
    qfedTDPrefixIter Φ rμ γ Q θ₀ α d (rebuild ctx u)
      (fun t ↦ ctx.2.1 t.1) (fun t ↦ ctx.2.2 t.1)
  have hG_recover (ω : QFedTDProbSpace N S Ωq) :
      G_ctx (splitAll ω).2 (fun t : Fin (d + 1) ↦ ω.1 i t.1) =
        qfedTDIterate Φ rμ γ Q θ₀ α d ω := by
    rw [qfedTDIterate_eq_qfedTDPrefixIter]
    dsimp [G_ctx, splitAll]
    congr 1
    ext j t
    dsimp [rebuild]
    split_ifs with hji
    · simp [hji]
    · rfl
  let Φ_L : (ℕ → S) × (({l : Fin N // l ≠ i} → ℕ → S) ×
      ((ℕ → Fin N → Ωq) × (ℕ → Fin N → Bool))) → ℝ := fun p ↦
    let u : Fin (d + 1) → S := fun t ↦ p.1 t.1
    ⟪G_ctx p.2 u - θStar,
      tdDir Φ γ (G_ctx p.2 u) (p.1 k, rμ (p.1 k), p.1 (k + 1)) -
        steadyTDDir Φ Pμ rμ γ π (G_ctx p.2 u)⟫
  let Φ_R : (ℕ → S) × (({l : Fin N // l ≠ i} → ℕ → S) ×
      ((ℕ → Fin N → Ωq) × (ℕ → Fin N → Bool))) → ℝ := fun p ↦
    let u : Fin (d + 1) → S := fun t ↦ p.1 t.1
    ⟪G_ctx p.2 u - θStar,
      condTDDir Φ Pμ rμ γ τ (p.1 d) (G_ctx p.2 u) -
        steadyTDDir Φ Pμ rμ γ π (G_ctx p.2 u)⟫
  have hL_eq (ω : QFedTDProbSpace N S Ωq) :
      Φ_L (splitAll ω) =
        ⟪qfedTDIterate Φ rμ γ Q θ₀ α d ω - θStar,
          tdDir Φ γ (qfedTDIterate Φ rμ γ Q θ₀ α d ω) (obsAt rμ ω i k) -
            steadyTDDir Φ Pμ rμ γ π (qfedTDIterate Φ rμ γ Q θ₀ α d ω)⟫ := by
    dsimp only [Φ_L, splitAll]
    rw [obsAt_def, hG_recover]
  have hR_eq (ω : QFedTDProbSpace N S Ωq) :
      Φ_R (splitAll ω) =
        ⟪qfedTDIterate Φ rμ γ Q θ₀ α d ω - θStar,
          condTDDir Φ Pμ rμ γ τ (ω.1 i d) (qfedTDIterate Φ rμ γ Q θ₀ α d ω) -
            steadyTDDir Φ Pμ rμ γ π (qfedTDIterate Φ rμ γ Q θ₀ α d ω)⟫ := by
    dsimp [Φ_R, splitAll]
    rw [hG_recover]
  have hθd_memLp := memLp_qfedTDIterate (N := N) Φ Pμ hP rμ hγ₀ hγ₁ s₀ hQ θ₀ α hp0 hp1 d
  have hL_int_ω : Integrable (fun ω ↦ Φ_L (splitAll ω)) μ := by
    simp_rw [hL_eq]
    have htd : MemLp (fun ω : QFedTDProbSpace N S Ωq ↦
        tdDir Φ γ (qfedTDIterate Φ rμ γ Q θ₀ α d ω) (obsAt rμ ω i k)) 2 μ := by
      have hm : AEStronglyMeasurable (fun ω : QFedTDProbSpace N S Ωq ↦
          tdDir Φ γ (qfedTDIterate Φ rμ γ Q θ₀ α d ω) (obsAt rμ ω i k)) μ := by
        have hstep : Measurable (fun q : EuclideanSpace ℝ (Fin m) × (S × S) ↦
            tdDir Φ γ q.1 (q.2.1, rμ q.2.1, q.2.2)) := by
          refine measurable_from_prod_countable_left fun q ↦ ?_
          have hcont : Continuous (fun θ : EuclideanSpace ℝ (Fin m) ↦
              tdDir Φ γ θ (q.1, rμ q.1, q.2)) := by
            rw [funext fun θ ↦ tdDir_def Φ γ θ _]
            fun_prop
          exact hcont.measurable
        have hobs : Measurable (fun ω : QFedTDProbSpace N S Ωq ↦
            (ω.1 i k, ω.1 i (k + 1))) :=
          ((measurable_pi_apply k).comp ((measurable_pi_apply i).comp measurable_fst)).prodMk
            ((measurable_pi_apply (k + 1)).comp ((measurable_pi_apply i).comp measurable_fst))
        exact (hstep.comp ((measurable_qfedTDIterate Φ rμ γ hQ.measurable_uncurry θ₀ α
          d).prodMk hobs)).aestronglyMeasurable
      refine ((hθd_memLp.norm.const_mul 2).add (memLp_const (2 * rbar))).mono' hm
        (ae_of_all _ fun ω ↦ ?_)
      simp only [Pi.add_apply]
      exact norm_tdDir_le_two hΦ hγ₀ hγ₁ _ (o := obsAt rμ ω i k) (hr (ω.1 i k))
    have hst := memLp_steadyTDDir_comp hΦ Pμ rμ hγ₀ hγ₁ π hθd_memLp
    exact MemLp.integrable_inner (hθd_memLp.sub (memLp_const θStar)) (htd.sub hst)
  have hR_int_ω : Integrable (fun ω ↦ Φ_R (splitAll ω)) μ := by
    simp_rw [hR_eq]
    have hcond : MemLp (fun ω : QFedTDProbSpace N S Ωq ↦
        condTDDir Φ Pμ rμ γ τ (ω.1 i d) (qfedTDIterate Φ rμ γ Q θ₀ α d ω)) 2 μ := by
      have hm : AEStronglyMeasurable (fun ω : QFedTDProbSpace N S Ωq ↦
          condTDDir Φ Pμ rμ γ τ (ω.1 i d) (qfedTDIterate Φ rμ γ Q θ₀ α d ω)) μ := by
        have hstep : Measurable (fun q : EuclideanSpace ℝ (Fin m) × S ↦
            condTDDir Φ Pμ rμ γ τ q.2 q.1) := by
          refine measurable_from_prod_countable_left fun s ↦ ?_
          dsimp only
          have hfun : (fun θ : EuclideanSpace ℝ (Fin m) ↦ condTDDir Φ Pμ rμ γ τ s θ) =
              fun θ ↦ ∑ s₁ : S, (Pμ ^ τ) s s₁ • ∑ s' : S, Pμ s₁ s' •
                tdDir Φ γ θ (s₁, rμ s₁, s') :=
            funext fun θ ↦ condTDDir_def Φ Pμ rμ γ τ s θ
          rw [hfun]
          exact Finset.measurable_sum Finset.univ fun s₁ _ ↦
            (Finset.measurable_sum Finset.univ fun s' _ ↦
              ((measurable_tdDir_eval Φ rμ γ).comp
                (measurable_id.prodMk (measurable_const (a := (s₁, s'))))).const_smul
                (Pμ s₁ s')).const_smul ((Pμ ^ τ) s s₁)
        exact (hstep.comp ((measurable_qfedTDIterate Φ rμ γ hQ.measurable_uncurry θ₀ α
          d).prodMk ((measurable_pi_apply d).comp
            ((measurable_pi_apply i).comp measurable_fst)))).aestronglyMeasurable
      refine ((hθd_memLp.norm.const_mul 2).add (memLp_const rbar)).mono' hm
        (ae_of_all _ fun ω ↦ ?_)
      simp only [Pi.add_apply]
      rw [condTDDir_def]
      calc
        ‖∑ s : S, (Pμ ^ τ) (ω.1 i d) s •
            ∑ s' : S, Pμ s s' • tdDir Φ γ (qfedTDIterate Φ rμ γ Q θ₀ α d ω) (s, rμ s, s')‖
            ≤ ∑ s : S, ‖(Pμ ^ τ) (ω.1 i d) s •
                ∑ s' : S, Pμ s s' • tdDir Φ γ (qfedTDIterate Φ rμ γ Q θ₀ α d ω) (s, rμ s, s')‖ :=
              norm_sum_le _ _
        _ ≤ ∑ s : S, (Pμ ^ τ) (ω.1 i d) s *
              (2 * ‖qfedTDIterate Φ rμ γ Q θ₀ α d ω‖ + rbar) := by
              refine Finset.sum_le_sum fun s _ ↦ ?_
              rw [norm_smul, Real.norm_of_nonneg ((hP.pow τ).nonneg _ _)]
              refine mul_le_mul_of_nonneg_left ?_ ((hP.pow τ).nonneg _ _)
              calc
                ‖∑ s' : S, Pμ s s' •
                    tdDir Φ γ (qfedTDIterate Φ rμ γ Q θ₀ α d ω) (s, rμ s, s')‖
                    ≤ ∑ s' : S, ‖Pμ s s' •
                        tdDir Φ γ (qfedTDIterate Φ rμ γ Q θ₀ α d ω) (s, rμ s, s')‖ :=
                      norm_sum_le _ _
                _ ≤ ∑ s' : S, Pμ s s' * (2 * ‖qfedTDIterate Φ rμ γ Q θ₀ α d ω‖ + rbar) := by
                      refine Finset.sum_le_sum fun s' _ ↦ ?_
                      rw [norm_smul, Real.norm_of_nonneg (hP.nonneg _ _)]
                      exact mul_le_mul_of_nonneg_left
                        (norm_tdDir_le hΦ hγ₀ hγ₁ _ (hr s)) (hP.nonneg _ _)
                _ = 2 * ‖qfedTDIterate Φ rμ γ Q θ₀ α d ω‖ + rbar := by
                      rw [← Finset.sum_mul, hP.row_sum s, one_mul]
        _ = 2 * ‖qfedTDIterate Φ rμ γ Q θ₀ α d ω‖ + rbar := by
              rw [← Finset.sum_mul, (hP.pow τ).row_sum _, one_mul]
    have hst := memLp_steadyTDDir_comp hΦ Pμ rμ hγ₀ hγ₁ π hθd_memLp
    exact MemLp.integrable_inner (hθd_memLp.sub (memLp_const θStar)) (hcond.sub hst)
  have hG_meas : Measurable (fun p : (ℕ → S) × (({l : Fin N // l ≠ i} → ℕ → S) ×
      ((ℕ → Fin N → Ωq) × (ℕ → Fin N → Bool))) ↦
      G_ctx p.2 (fun t : Fin (d + 1) ↦ p.1 t.1)) := by
    let rebuildFull : ((ℕ → S) × (({l : Fin N // l ≠ i} → ℕ → S) ×
        ((ℕ → Fin N → Ωq) × (ℕ → Fin N → Bool)))) →
        (Fin N → Fin (d + 1) → S) × (Fin d → Fin N → Ωq) × (Fin d → Fin N → Bool) :=
      fun p ↦ ((fun j t ↦ if hji : j = i then p.1 t.1 else p.2.1 ⟨j, hji⟩ t.1),
        (fun t ↦ p.2.2.1 t.1), (fun t ↦ p.2.2.2 t.1))
    have hr_meas : Measurable rebuildFull := by
      refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
      · refine Measurable.of_eval fun j ↦ Measurable.of_eval fun t ↦ ?_
        dsimp [rebuildFull]
        split_ifs with hji
        · exact (measurable_pi_apply t.1).comp measurable_fst
        · exact (measurable_pi_apply t.1).comp
            ((measurable_pi_apply (⟨j, hji⟩ : {l : Fin N // l ≠ i})).comp
              (measurable_fst.comp measurable_snd))
      · exact Measurable.of_eval fun t ↦
          (measurable_pi_apply t.1).comp
            (measurable_fst.comp (measurable_snd.comp measurable_snd))
      · exact Measurable.of_eval fun t ↦
          (measurable_pi_apply t.1).comp
            (measurable_snd.comp (measurable_snd.comp measurable_snd))
    exact (measurable_qfedTDPrefixIter Φ rμ γ hQ.measurable_uncurry θ₀ α d).comp hr_meas
  have hΦ_L_meas : Measurable Φ_L := by
    have hstep : Measurable (fun q : EuclideanSpace ℝ (Fin m) × (S × S) ↦
        tdDir Φ γ q.1 (q.2.1, rμ q.2.1, q.2.2) - steadyTDDir Φ Pμ rμ γ π q.1) := by
      refine measurable_from_prod_countable_left fun q ↦ ?_
      dsimp only
      have hfun : (fun θ : EuclideanSpace ℝ (Fin m) ↦
          tdDir Φ γ θ (q.1, rμ q.1, q.2) - steadyTDDir Φ Pμ rμ γ π θ) =
          fun θ ↦ tdDir Φ γ θ (q.1, rμ q.1, q.2) -
            ∑ s : S, π s • ∑ s' : S, Pμ s s' • tdDir Φ γ θ (s, rμ s, s') :=
        funext fun θ ↦ by rw [steadyTDDir_def]
      rw [hfun]
      exact ((measurable_tdDir_eval Φ rμ γ).comp
        (measurable_id.prodMk (measurable_const (a := q)))).sub
        (Finset.measurable_sum Finset.univ fun s _ ↦
          (Finset.measurable_sum Finset.univ fun s' _ ↦
            ((measurable_tdDir_eval Φ rμ γ).comp
              (measurable_id.prodMk (measurable_const (a := (s, s'))))).const_smul
              (Pμ s s')).const_smul (π s))
    have hobs : Measurable (fun p : (ℕ → S) × (({l : Fin N // l ≠ i} → ℕ → S) ×
        ((ℕ → Fin N → Ωq) × (ℕ → Fin N → Bool))) ↦ (p.1 k, p.1 (k + 1))) :=
      ((measurable_pi_apply k).comp measurable_fst).prodMk
        ((measurable_pi_apply (k + 1)).comp measurable_fst)
    exact continuous_inner.measurable.comp
      ((hG_meas.sub measurable_const).prodMk (hstep.comp (hG_meas.prodMk hobs)))
  have hΦ_R_meas : Measurable Φ_R := by
    have hstep : Measurable (fun q : EuclideanSpace ℝ (Fin m) × S ↦
        condTDDir Φ Pμ rμ γ τ q.2 q.1 - steadyTDDir Φ Pμ rμ γ π q.1) := by
      refine measurable_from_prod_countable_left fun s ↦ ?_
      dsimp only
      have hfun : (fun θ : EuclideanSpace ℝ (Fin m) ↦
          condTDDir Φ Pμ rμ γ τ s θ - steadyTDDir Φ Pμ rμ γ π θ) =
          fun θ ↦ (∑ s₁ : S, (Pμ ^ τ) s s₁ • ∑ s' : S, Pμ s₁ s' •
            tdDir Φ γ θ (s₁, rμ s₁, s')) -
            ∑ s₁ : S, π s₁ • ∑ s' : S, Pμ s₁ s' • tdDir Φ γ θ (s₁, rμ s₁, s') :=
        funext fun θ ↦ by rw [condTDDir_def, steadyTDDir_def]
      rw [hfun]
      exact (Finset.measurable_sum Finset.univ fun s₁ _ ↦
        (Finset.measurable_sum Finset.univ fun s' _ ↦
          ((measurable_tdDir_eval Φ rμ γ).comp
            (measurable_id.prodMk (measurable_const (a := (s₁, s'))))).const_smul
            (Pμ s₁ s')).const_smul ((Pμ ^ τ) s s₁)).sub
        (Finset.measurable_sum Finset.univ fun s₁ _ ↦
          (Finset.measurable_sum Finset.univ fun s' _ ↦
            ((measurable_tdDir_eval Φ rμ γ).comp
              (measurable_id.prodMk (measurable_const (a := (s₁, s'))))).const_smul
              (Pμ s₁ s')).const_smul (π s₁))
    exact continuous_inner.measurable.comp
      ((hG_meas.sub measurable_const).prodMk
        (hstep.comp (hG_meas.prodMk ((measurable_pi_apply d).comp measurable_fst))))
  have hΦ_L_int : Integrable Φ_L (ν.prod (μRestTraj.prod μChan)) := by
    rw [← hmap_split]
    exact (integrable_map_measure hΦ_L_meas.aestronglyMeasurable hsplit_meas.aemeasurable).mpr
      hL_int_ω
  have hΦ_R_int : Integrable Φ_R (ν.prod (μRestTraj.prod μChan)) := by
    rw [← hmap_split]
    exact (integrable_map_measure hΦ_R_meas.aestronglyMeasurable hsplit_meas.aemeasurable).mpr
      hR_int_ω
  have hmapL := integral_map (μ := μ) hsplit_meas.aemeasurable
    (by rw [hmap_split]; exact hΦ_L_int.1)
  have hmapR := integral_map (μ := μ) hsplit_meas.aemeasurable
    (by rw [hmap_split]; exact hΦ_R_int.1)
  rw [hmap_split, integral_prod_symm _ hΦ_L_int] at hmapL
  rw [hmap_split, integral_prod_symm _ hΦ_R_int] at hmapR
  have hL_int_eq :
      (∫ ω : QFedTDProbSpace N S Ωq,
        ⟪qfedTDIterate Φ rμ γ Q θ₀ α d ω - θStar,
          tdDir Φ γ (qfedTDIterate Φ rμ γ Q θ₀ α d ω) (obsAt rμ ω i k) -
            steadyTDDir Φ Pμ rμ γ π (qfedTDIterate Φ rμ γ Q θ₀ α d ω)⟫ ∂μ) =
      ∫ ω, Φ_L (splitAll ω) ∂μ :=
    integral_congr_ae (ae_of_all _ fun ω ↦ (hL_eq ω).symm)
  have hR_int_eq :
      (∫ ω : QFedTDProbSpace N S Ωq,
        ⟪qfedTDIterate Φ rμ γ Q θ₀ α d ω - θStar,
          condTDDir Φ Pμ rμ γ τ (ω.1 i d) (qfedTDIterate Φ rμ γ Q θ₀ α d ω) -
            steadyTDDir Φ Pμ rμ γ π (qfedTDIterate Φ rμ γ Q θ₀ α d ω)⟫ ∂μ) =
      ∫ ω, Φ_R (splitAll ω) ∂μ :=
    integral_congr_ae (ae_of_all _ fun ω ↦ (hR_eq ω).symm)
  change (∫ ω, _ ∂μ) = ∫ ω, _ ∂μ
  rw [hL_int_eq, hR_int_eq, ← hmapL, ← hmapR]
  refine integral_congr_ae (ae_of_all _ fun ctx ↦ ?_)
  dsimp [Φ_L, Φ_R]
  have hsub1 :
      (fun traj : ℕ → S ↦
        ⟪G_ctx ctx (fun t ↦ traj t.1) - θStar,
          tdDir Φ γ (G_ctx ctx (fun t ↦ traj t.1)) (traj k, rμ (traj k), traj (k + 1)) -
            steadyTDDir Φ Pμ rμ γ π (G_ctx ctx (fun t ↦ traj t.1))⟫) =
      fun traj ↦
        ⟪G_ctx ctx (fun t ↦ traj t.1) - θStar,
          tdDir Φ γ (G_ctx ctx (fun t ↦ traj t.1)) (traj k, rμ (traj k), traj (k + 1))⟫ -
        ⟪G_ctx ctx (fun t ↦ traj t.1) - θStar,
          steadyTDDir Φ Pμ rμ γ π (G_ctx ctx (fun t ↦ traj t.1))⟫ := by
    ext traj
    rw [inner_sub_right]
  have hsub2 :
      (fun traj : ℕ → S ↦
        ⟪G_ctx ctx (fun t ↦ traj t.1) - θStar,
          condTDDir Φ Pμ rμ γ τ (traj d) (G_ctx ctx (fun t ↦ traj t.1)) -
            steadyTDDir Φ Pμ rμ γ π (G_ctx ctx (fun t ↦ traj t.1))⟫) =
      fun traj ↦
        ⟪G_ctx ctx (fun t ↦ traj t.1) - θStar,
          condTDDir Φ Pμ rμ γ τ (traj d) (G_ctx ctx (fun t ↦ traj t.1))⟫ -
        ⟪G_ctx ctx (fun t ↦ traj t.1) - θStar,
          steadyTDDir Φ Pμ rμ γ π (G_ctx ctx (fun t ↦ traj t.1))⟫ := by
    ext traj
    rw [inner_sub_right]
  have hpref_meas : Measurable (fun traj : ℕ → S ↦ (fun t : Fin (d + 1) ↦ traj t.1)) :=
    Measurable.of_eval fun t : Fin (d + 1) ↦ measurable_pi_apply t.1
  have hint_a : Integrable (fun traj : ℕ → S ↦
      ⟪G_ctx ctx (fun t ↦ traj t.1) - θStar,
        tdDir Φ γ (G_ctx ctx (fun t ↦ traj t.1)) (traj k, rμ (traj k), traj (k + 1))⟫) ν := by
    let B_F : ℝ := ∑ u : Fin (d + 1) → S, ‖G_ctx ctx u - θStar‖
    let B_g : ℝ := 2 * (∑ u : Fin (d + 1) → S, ‖G_ctx ctx u‖) + ∑ s : S, |rμ s|
    have hm_a : AEStronglyMeasurable (fun traj : ℕ → S ↦
        ⟪G_ctx ctx (fun t ↦ traj t.1) - θStar,
          tdDir Φ γ (G_ctx ctx (fun t ↦ traj t.1)) (traj k, rμ (traj k), traj (k + 1))⟫) ν := by
      have hf : Measurable (fun x : (Fin (d + 1) → S) × S × S ↦
          ⟪G_ctx ctx x.1 - θStar, tdDir Φ γ (G_ctx ctx x.1) (x.2.1, rμ x.2.1, x.2.2)⟫) :=
        Measurable.of_discrete
      exact (hf.comp (hpref_meas.prodMk
        ((measurable_pi_apply k).prodMk (measurable_pi_apply (k + 1))))).aestronglyMeasurable
    refine Integrable.of_bound hm_a (B_F * B_g) (ae_of_all _ fun traj ↦ ?_)
    rw [Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans ?_
    have h1 : ‖G_ctx ctx (fun t ↦ traj t.1) - θStar‖ ≤ B_F :=
      Finset.single_le_sum (fun u _ ↦ norm_nonneg (G_ctx ctx u - θStar)) (Finset.mem_univ _)
    have h2 :
        ‖tdDir Φ γ (G_ctx ctx (fun t ↦ traj t.1)) (traj k, rμ (traj k), traj (k + 1))‖ ≤
          B_g := by
      have htd := norm_tdDir_le hΦ hγ₀ hγ₁ (G_ctx ctx (fun t ↦ traj t.1))
        (o := (traj k, rμ (traj k), traj (k + 1))) le_rfl
      have hu : ‖G_ctx ctx (fun t ↦ traj t.1)‖ ≤ ∑ u : Fin (d + 1) → S, ‖G_ctx ctx u‖ :=
        Finset.single_le_sum (fun u _ ↦ norm_nonneg (G_ctx ctx u)) (Finset.mem_univ _)
      have hr1 : |rμ (traj k)| ≤ ∑ s : S, |rμ s| :=
        Finset.single_le_sum (fun s _ ↦ abs_nonneg (rμ s)) (Finset.mem_univ _)
      dsimp [B_g]
      linarith only [htd, hu, hr1]
    exact mul_le_mul h1 h2 (norm_nonneg _)
      (Finset.sum_nonneg fun u _ ↦ norm_nonneg (G_ctx ctx u - θStar))
  have hint_b : Integrable (fun traj : ℕ → S ↦
      ⟪G_ctx ctx (fun t ↦ traj t.1) - θStar,
        condTDDir Φ Pμ rμ γ τ (traj d) (G_ctx ctx (fun t ↦ traj t.1))⟫) ν := by
    let B_F : ℝ := ∑ u : Fin (d + 1) → S, ‖G_ctx ctx u - θStar‖
    let B_c : ℝ := 2 * (∑ u : Fin (d + 1) → S, ‖G_ctx ctx u‖) + ∑ s : S, |rμ s|
    have hm_b : AEStronglyMeasurable (fun traj : ℕ → S ↦
        ⟪G_ctx ctx (fun t ↦ traj t.1) - θStar,
          condTDDir Φ Pμ rμ γ τ (traj d) (G_ctx ctx (fun t ↦ traj t.1))⟫) ν := by
      have hf : Measurable (fun x : (Fin (d + 1) → S) × S ↦
          ⟪G_ctx ctx x.1 - θStar, condTDDir Φ Pμ rμ γ τ x.2 (G_ctx ctx x.1)⟫) :=
        Measurable.of_discrete
      exact (hf.comp (hpref_meas.prodMk (measurable_pi_apply d))).aestronglyMeasurable
    refine Integrable.of_bound hm_b (B_F * B_c) (ae_of_all _ fun traj ↦ ?_)
    rw [Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans ?_
    have h1 : ‖G_ctx ctx (fun t ↦ traj t.1) - θStar‖ ≤ B_F :=
      Finset.single_le_sum (fun u _ ↦ norm_nonneg (G_ctx ctx u - θStar)) (Finset.mem_univ _)
    have h2 : ‖condTDDir Φ Pμ rμ γ τ (traj d) (G_ctx ctx (fun t ↦ traj t.1))‖ ≤ B_c := by
      set θ := G_ctx ctx (fun t ↦ traj t.1)
      have hcond_le : ‖condTDDir Φ Pμ rμ γ τ (traj d) θ‖ ≤
          2 * ‖θ‖ + ∑ s : S, |rμ s| := by
        rw [condTDDir_def]
        calc
          ‖∑ s : S, (Pμ ^ τ) (traj d) s •
              ∑ s' : S, Pμ s s' • tdDir Φ γ θ (s, rμ s, s')‖
              ≤ ∑ s : S, ‖(Pμ ^ τ) (traj d) s •
                  ∑ s' : S, Pμ s s' • tdDir Φ γ θ (s, rμ s, s')‖ := norm_sum_le _ _
          _ ≤ ∑ s : S, (Pμ ^ τ) (traj d) s * (2 * ‖θ‖ + ∑ s₀ : S, |rμ s₀|) := by
                refine Finset.sum_le_sum fun s _ ↦ ?_
                rw [norm_smul, Real.norm_of_nonneg ((hP.pow τ).nonneg _ _)]
                refine mul_le_mul_of_nonneg_left ?_ ((hP.pow τ).nonneg _ _)
                calc
                  ‖∑ s' : S, Pμ s s' • tdDir Φ γ θ (s, rμ s, s')‖
                      ≤ ∑ s' : S, ‖Pμ s s' • tdDir Φ γ θ (s, rμ s, s')‖ := norm_sum_le _ _
                  _ ≤ ∑ s' : S, Pμ s s' * (2 * ‖θ‖ + ∑ s₀ : S, |rμ s₀|) := by
                        refine Finset.sum_le_sum fun s' _ ↦ ?_
                        rw [norm_smul, Real.norm_of_nonneg (hP.nonneg _ _)]
                        refine mul_le_mul_of_nonneg_left ?_ (hP.nonneg _ _)
                        have htd := norm_tdDir_le hΦ hγ₀ hγ₁ θ (o := (s, rμ s, s')) le_rfl
                        have hrs : |rμ s| ≤ ∑ s₀ : S, |rμ s₀| :=
                          Finset.single_le_sum (fun s₀ _ ↦ abs_nonneg (rμ s₀)) (Finset.mem_univ _)
                        linarith only [htd, hrs]
                  _ = 2 * ‖θ‖ + ∑ s₀ : S, |rμ s₀| := by
                        rw [← Finset.sum_mul, hP.row_sum s, one_mul]
          _ = 2 * ‖θ‖ + ∑ s₀ : S, |rμ s₀| := by
                rw [← Finset.sum_mul, (hP.pow τ).row_sum _, one_mul]
      have hu : ‖θ‖ ≤ ∑ u : Fin (d + 1) → S, ‖G_ctx ctx u‖ :=
        Finset.single_le_sum (fun u _ ↦ norm_nonneg (G_ctx ctx u)) (Finset.mem_univ _)
      dsimp [B_c]
      linarith only [hcond_le, hu]
    exact mul_le_mul h1 h2 (norm_nonneg _)
      (Finset.sum_nonneg fun u _ ↦ norm_nonneg (G_ctx ctx u - θStar))
  have hint_c : Integrable (fun traj : ℕ → S ↦
      ⟪G_ctx ctx (fun t ↦ traj t.1) - θStar,
        steadyTDDir Φ Pμ rμ γ π (G_ctx ctx (fun t ↦ traj t.1))⟫) ν := by
    let B_c : ℝ := ∑ u : Fin (d + 1) → S,
      ‖⟪G_ctx ctx u - θStar, steadyTDDir Φ Pμ rμ γ π (G_ctx ctx u)⟫‖
    have hm_c : AEStronglyMeasurable (fun traj : ℕ → S ↦
        ⟪G_ctx ctx (fun t ↦ traj t.1) - θStar,
          steadyTDDir Φ Pμ rμ γ π (G_ctx ctx (fun t ↦ traj t.1))⟫) ν := by
      have hf : Measurable (fun u : Fin (d + 1) → S ↦
          ⟪G_ctx ctx u - θStar, steadyTDDir Φ Pμ rμ γ π (G_ctx ctx u)⟫) :=
        Measurable.of_discrete
      exact (hf.comp hpref_meas).aestronglyMeasurable
    refine Integrable.of_bound hm_c B_c (ae_of_all _ fun traj ↦ ?_)
    exact Finset.single_le_sum
      (fun u _ ↦ norm_nonneg ⟪G_ctx ctx u - θStar, steadyTDDir Φ Pμ rμ γ π (G_ctx ctx u)⟫)
      (Finset.mem_univ _)
  rw [hsub1, hsub2, integral_sub hint_a hint_c, integral_sub hint_b hint_c]
  congr 1
  have hshift := agentTrajMeasure_integral_prefix_shift_tdDir Φ Pμ hP rμ γ s₀
    (d := d) (k := k) (by omega)
    (fun u : Fin (d + 1) → S ↦ G_ctx ctx u - θStar) (G_ctx ctx)
  simpa [hkd] using hshift

end DisplacementBound

end Papers.arxiv_2305_08104
