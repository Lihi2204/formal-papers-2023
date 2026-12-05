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

public import Papers.arxiv_2305_08104.TechnicalLemmas
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Finite-Time Convergence and Linear Speedup of QFedTD

This module formalizes the main theorems of Dal Fabbro, Mitra, and Pappas
(*"Federated TD Learning over Finite-Rate Erasure Channels: Linear Speedup under Markovian
Sampling"*, `arXiv:2305.08104v1`):

* `qfedTD_initial_growth_bound`: bounds the expected squared parameter error after the first
  $2\tau$ burn-in steps, $\mathbb{E}[\delta_{2\tau}^2] \le 2\delta_0^2 + p\sigma^2$.
* `qfedTD_finite_time_bound` & `qfedTD_finite_time_bound_of_irreducible_aperiodic`
  (, Theorem 1): establishes the non-asymptotic mean-square error bound for
  $T \ge 2\tau$ and $\alpha \le \frac{\omega(1-\gamma)}{C_0\tau\zeta'}$ with universal constants
  $C_0 = 6446$, $C_2 = 5162$, $C_3 = 61$, and $C_1 = 4\delta_0^2 + 2p\sigma^2$, both for any
  explicit stationary distribution $\pi$ and directly under Assumption 1 (`Pμ.IsIrreducible` and
  `Pμ.IsAperiodic`) with canonical stationary distribution, fixed point `tdOptimalParam`, and
  mixing time `tdMixingTime`.
* `qfedTD_linear_speedup`, `qfedTD_linear_speedup_of_irreducible_aperiodic`, &
  `qfedTD_mixing_time_log_bound` (, Corollary 1): specializes
  $\alpha = \frac{\log(NT)}{\omega(1-\gamma)pT}$ for
  $T \ge \frac{2 C_0 N \tau \zeta' \log(NT)}{\omega^2(1-\gamma)^2 p}$, establishing the
  $O\!\left(\frac{\zeta'}{p}
  \frac{\max\{\delta_0^2, \sigma^2\}\tau\log(NT)}{\omega^2(1-\gamma)^2 NT}\right)$
  linear speedup with respect to the number of agents $N$ and the logarithmic bound
  $\tau_{\alpha^2} \le 2K\log(\omega(1-\gamma)pT)$.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal RealInnerProductSpace

namespace Papers.arxiv_2305_08104

section MainResults

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- **Burn-in error bound**: For $0 \le \alpha$ satisfying
$\alpha \tau \zeta' \le \frac{1}{1032}$, the expected squared parameter error after $2\tau$
iterations satisfies $\mathbb{E}[\delta_{2\tau}^2] \le 2\delta_0^2 + p\sigma^2$. -/
theorem qfedTD_initial_growth_bound {N m : ℕ} (hN : 1 ≤ N) {Φ : Matrix S (Fin m) ℝ}
    (hΦ : IsNormalizedFeatures Φ) (Pμ : Matrix S S ℝ) (hP : IsStochasticMatrix Pμ)
    {rμ : S → ℝ} {rbar : ℝ} (hr : ∀ s, |rμ s| ≤ rbar) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (s₀ : S) {Ωq : Type*} [MeasurableSpace Ωq] {μq : Measure Ωq} [IsProbabilityMeasure μq]
    {Q : EuclideanSpace ℝ (Fin m) → Ωq → EuclideanSpace ℝ (Fin m)} {ζ : ℝ}
    (hQ : IsUnbiasedQuantizer μq Q ζ) (θ₀ : EuclideanSpace ℝ (Fin m)) {α : ℝ} (hα₀ : 0 ≤ α)
    (θStar : EuclideanSpace ℝ (Fin m)) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (τ : ℕ)
    (hα : α * (τ : ℝ) * max 1 ζ ≤ 1 / 1032) :
    (∫ ω : QFedTDProbSpace N S Ωq, δSqAt Φ rμ γ Q θ₀ α θStar (2 * τ) ω
      ∂qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1) ≤
    2 * ‖θStar - θ₀‖ ^ 2 + p * (max 1 (max rbar ‖θStar‖)) ^ 2 := by
  rcases Nat.eq_zero_or_pos τ with rfl | hτ_pos_nat
  · simp only [Nat.mul_zero]
    simp only [δSqAt_def, qfedTDIterate_zero]
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    nlinarith [sq_nonneg ‖θStar - θ₀‖, show 0 ≤ p * (max 1 (max rbar ‖θStar‖)) ^ 2 by positivity]
  let μ := qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1
  let ζ' := max 1 ζ
  let σ := max 1 (max rbar ‖θStar‖)
  have hζ'_ge1 : 1 ≤ ζ' := le_max_left 1 ζ
  have hσ_ge1 : 1 ≤ σ := le_max_left _ _
  have hτ_ge1 : (1 : ℝ) ≤ τ := by exact_mod_cast hτ_pos_nat
  have hτζ'_ge1 : 1 ≤ (τ : ℝ) * ζ' := by nlinarith
  have hα_le_1 : α ≤ 1 := by nlinarith
  let B₀ : ℝ := 192 * α * p * ζ' * σ ^ 2
  have hB₀_nn : 0 ≤ B₀ := by positivity
  let u : ℕ → ℝ := fun k ↦ ∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ
  have hu_step (k : ℕ) : u (k + 1) ≤ (1 + 129 * α * ζ') * u k + B₀ := by
    have hpt (ω : QFedTDProbSpace N S Ωq) :
        δSqAt Φ rμ γ Q θ₀ α θStar (k + 1) ω ≤
          (1 + α) * δSqAt Φ rμ γ Q θ₀ α θStar k ω +
            2 * α * ‖aggDirAt Φ rμ γ Q ω k (qfedTDIterate Φ rμ γ Q θ₀ α k ω)‖ ^ 2 := by
      rw [δSqAt_succ_eq, δSqAt_def]
      set d := θStar - qfedTDIterate Φ rμ γ Q θ₀ α k ω
      set v := aggDirAt Φ rμ γ Q ω k (qfedTDIterate Φ rμ γ Q θ₀ α k ω)
      have hcs : -⟪d, v⟫ ≤ ‖d‖ * ‖v‖ :=
        (neg_le_abs _).trans (by simpa using abs_real_inner_le_norm d v)
      have ham := two_mul_le_div_add_mul (η := (1 : ℝ)) zero_lt_one (x := ‖d‖) (y := ‖v‖)
      simp only [div_one, one_mul] at ham
      have hα_sq : α ^ 2 ≤ α := by nlinarith [sq_nonneg α]
      have hprod : -2 * α * ⟪d, v⟫ ≤ α * (‖d‖ ^ 2 + ‖v‖ ^ 2) := by
        calc
          -2 * α * ⟪d, v⟫ = α * (2 * -⟪d, v⟫) := by ring
          _ ≤ α * (2 * (‖d‖ * ‖v‖)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs (by norm_num)) hα₀
          _ = α * (2 * ‖d‖ * ‖v‖) := by ring
          _ ≤ α * (‖d‖ ^ 2 + ‖v‖ ^ 2) := mul_le_mul_of_nonneg_left ham hα₀
      have hv_sq : α ^ 2 * ‖v‖ ^ 2 ≤ α * ‖v‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hα_sq (sq_nonneg ‖v‖)
      linarith
    have h1 :
        u (k + 1) ≤ (1 + α) * u k +
          2 * α * (∫ ω, ‖aggDirAt Φ rμ γ Q ω k (qfedTDIterate Φ rμ γ Q θ₀ α k ω)‖ ^ 2 ∂μ) := by
      have hi1 :=
        (integrable_δSqAt (N := N) Φ Pμ hP rμ hγ₀ hγ₁ s₀ hQ θ₀ α θStar hp0 hp1 k).const_mul
          (1 + α)
      have hi2 :=
        (integrable_norm_aggDirAt_sq (N := N) hΦ Pμ hP rμ hγ₀ hγ₁ s₀ hQ θ₀ α hp0 hp1 k).const_mul
          (2 * α)
      calc
        u (k + 1) ≤ ∫ ω, ((1 + α) * δSqAt Φ rμ γ Q θ₀ α θStar k ω +
              2 * α * ‖aggDirAt Φ rμ γ Q ω k (qfedTDIterate Φ rμ γ Q θ₀ α k ω)‖ ^ 2) ∂μ :=
            integral_mono_ae
              (integrable_δSqAt (N := N) Φ Pμ hP rμ hγ₀ hγ₁ s₀ hQ θ₀ α θStar hp0 hp1 (k + 1))
              (hi1.add hi2) (ae_of_all _ hpt)
        _ = (1 + α) * u k +
              2 * α * (∫ ω, ‖aggDirAt Φ rμ γ Q ω k (qfedTDIterate Φ rμ γ Q θ₀ α k ω)‖ ^ 2 ∂μ) := by
            rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul]
    have hcoarse := integral_norm_aggDirAt_sq_coarse_le hN hΦ Pμ hP rμ hr hγ₀ hγ₁
      s₀ hQ θ₀ α θStar hp0 hp1 k
    have huk_nn : 0 ≤ u k := integral_nonneg fun _ ↦ sq_nonneg _
    have hα_le_αζ : α ≤ α * ζ' := by
      simpa using mul_le_mul_of_nonneg_left hζ'_ge1 hα₀
    have hpζ_le : α * p * ζ' ≤ α * ζ' := by
      calc
        α * p * ζ' = (α * ζ') * p := by ring
        _ ≤ (α * ζ') * 1 := mul_le_mul_of_nonneg_left hp1 (by positivity)
        _ = α * ζ' := mul_one _
    have hc_le : 1 + α + 128 * α * p * ζ' ≤ 1 + 129 * α * ζ' := by linarith
    calc
      u (k + 1) ≤ (1 + α) * u k +
            2 * α * (∫ ω, ‖aggDirAt Φ rμ γ Q ω k (qfedTDIterate Φ rμ γ Q θ₀ α k ω)‖ ^ 2 ∂μ) := h1
      _ ≤ (1 + α) * u k + 2 * α * (64 * p * ζ' * u k + 96 * p * ζ' * σ ^ 2) :=
            add_le_add_right (mul_le_mul_of_nonneg_left hcoarse (by positivity : 0 ≤ 2 * α)) _
      _ = (1 + α + 128 * α * p * ζ') * u k + B₀ := by
            dsimp [B₀]
            ring
      _ ≤ (1 + 129 * α * ζ') * u k + B₀ :=
            add_le_add (mul_le_mul_of_nonneg_right hc_le huk_nn) le_rfl
  have haff_ind : ∀ n : ℕ, u n ≤ (1 + 129 * α * ζ') ^ n * u 0 +
      B₀ * ∑ j ∈ Finset.range n, (1 + 129 * α * ζ') ^ j := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        u (n + 1) ≤ (1 + 129 * α * ζ') * u n + B₀ := hu_step n
        _ ≤ (1 + 129 * α * ζ') * ((1 + 129 * α * ζ') ^ n * u 0 +
              B₀ * ∑ j ∈ Finset.range n, (1 + 129 * α * ζ') ^ j) + B₀ :=
            add_le_add (mul_le_mul_of_nonneg_left ih (by positivity)) le_rfl
        _ = (1 + 129 * α * ζ') ^ (n + 1) * u 0 +
              B₀ * ∑ j ∈ Finset.range (n + 1), (1 + 129 * α * ζ') ^ j := by
            rw [Finset.sum_range_succ', pow_zero, pow_succ']
            simp_rw [pow_succ', ← Finset.mul_sum]
            ring
  have haff := haff_ind (2 * τ)
  have hsmall : ((2 * τ : ℕ) : ℝ) * (129 * α * ζ') ≤ 1 / 4 := by
    push_cast
    linarith [show 0 ≤ α * (τ : ℝ) * ζ' by positivity]
  have hpow_le : (1 + 129 * α * ζ') ^ (2 * τ) ≤ 2 :=
    one_add_pow_le_two (by positivity) hsmall
  have hsum_le : (∑ j ∈ Finset.range (2 * τ), (1 + 129 * α * ζ') ^ j) ≤ 2 * ((2 * τ : ℕ) : ℝ) :=
    sum_one_add_pow_le_two_mul (by positivity) hsmall
  have hu0 : u 0 = ‖θStar - θ₀‖ ^ 2 := by
    dsimp only [u]
    simp only [δSqAt_def, qfedTDIterate_zero, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hu0_nn : 0 ≤ u 0 := by
    rw [hu0]
    exact sq_nonneg _
  have hB_le : (2 * ((2 * τ : ℕ) : ℝ)) * B₀ ≤ p * σ ^ 2 := by
    push_cast
    calc
      2 * (2 * (τ : ℝ)) * (192 * α * p * ζ' * σ ^ 2)
          = (768 * (α * (τ : ℝ) * ζ')) * (p * σ ^ 2) := by ring
      _ ≤ 1 * (p * σ ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = p * σ ^ 2 := one_mul _
  calc
    u (2 * τ) ≤ (1 + 129 * α * ζ') ^ (2 * τ) * u 0 +
          B₀ * ∑ j ∈ Finset.range (2 * τ), (1 + 129 * α * ζ') ^ j := haff
    _ ≤ 2 * u 0 + B₀ * (2 * ((2 * τ : ℕ) : ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_right hpow_le hu0_nn)
            (mul_le_mul_of_nonneg_left hsum_le hB₀_nn)
    _ ≤ 2 * ‖θStar - θ₀‖ ^ 2 + p * σ ^ 2 := by
          rw [hu0]
          linarith

private lemma qfedTD_finite_time_one_step {N m : ℕ} [NeZero m] (hN : 1 ≤ N)
    {Φ : Matrix S (Fin m) ℝ} (hΦ : IsNormalizedFeatures Φ) (hΦ_rank : HasFullColumnRank Φ)
    (Pμ : Matrix S S ℝ) (hP : IsStochasticMatrix Pμ) {rμ : S → ℝ} {rbar : ℝ}
    (hr : ∀ s, |rμ s| ≤ rbar) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π : S → ℝ}
    (hπ : IsProbDist π) (hπ_pos : ∀ s, 0 < π s) (hStat : IsStationaryMeasure Pμ π) (s₀ : S)
    {Ωq : Type*} [MeasurableSpace Ωq] {μq : Measure Ωq} [IsProbabilityMeasure μq]
    {Q : EuclideanSpace ℝ (Fin m) → Ωq → EuclideanSpace ℝ (Fin m)} {ζ : ℝ}
    (hQ : IsUnbiasedQuantizer μq Q ζ) (θ₀ : EuclideanSpace ℝ (Fin m)) {α : ℝ} (hα₀ : 0 ≤ α)
    (θStar : EuclideanSpace ℝ (Fin m)) (hθStar : steadyTDDir Φ Pμ rμ γ π θStar = 0)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {τ k : ℕ} (hτ : 1 ≤ τ)
    (htau : IsTDMixingTime Φ Pμ rμ γ π τ (α ^ 2))
    (hα : α ≤ covMinEig Φ π * (1 - γ) / (6446 * (τ : ℝ) * max 1 ζ)) (hk : 2 * τ ≤ k) :
    (∫ x : QFedTDProbSpace N S Ωq, δSqAt Φ rμ γ Q θ₀ α θStar (k + 1) x
      ∂qfedTDMeasure N Pμ hP s₀ μq p hp0.le hp1) ≤
    (1 - α * covMinEig Φ π * (1 - γ) * p) *
      (∫ x : QFedTDProbSpace N S Ωq, δSqAt Φ rμ γ Q θ₀ α θStar k x
        ∂qfedTDMeasure N Pμ hP s₀ μq p hp0.le hp1) +
    (5162 * α ^ 2 * (τ : ℝ) * p * (max 1 (max rbar ‖θStar‖)) ^ 2 * max 1 ζ / (N : ℝ) +
      61 * α ^ 4 * (τ : ℝ) * p * (max 1 (max rbar ‖θStar‖)) ^ 2) := by
  let μ := qfedTDMeasure N Pμ hP s₀ μq p hp0.le hp1
  let ω := covMinEig Φ π
  let ζ' := max 1 ζ
  let σ := max 1 (max rbar ‖θStar‖)
  let ρ : ℝ := 1 - α * ω * (1 - γ) * p
  let V : ℝ := 5162 * α ^ 2 * (τ : ℝ) * p * σ ^ 2 * ζ' / (N : ℝ) +
    61 * α ^ 4 * (τ : ℝ) * p * σ ^ 2
  have hω_pos : 0 < ω := covMinEig_pos hΦ_rank hπ_pos
  have hω_le_1 : ω ≤ 1 := covMinEig_le_one hπ hΦ
  have hγ_pos : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hγ_le_1 : 1 - γ ≤ 1 := by linarith
  have hωγ_pos : 0 < ω * (1 - γ) := mul_pos hω_pos hγ_pos
  have hωγ_le_1 : ω * (1 - γ) ≤ 1 := by nlinarith
  have hτ_ge1 : (1 : ℝ) ≤ τ := by exact_mod_cast hτ
  have hζ'_ge1 : 1 ≤ ζ' := le_max_left 1 ζ
  have hατζ_le : α * (τ : ℝ) * ζ' ≤ ω * (1 - γ) / 6446 := by
    have h1 : α * (6446 * (τ : ℝ) * ζ') ≤ ω * (1 - γ) := by
      rwa [le_div_iff₀ (by positivity)] at hα
    linarith
  have hα_484 : α ≤ 1 / (484 * (τ : ℝ) * ζ') := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hτζ'_ge1 : 1 ≤ (τ : ℝ) * ζ' := by nlinarith
  have hα_le_1 : α ≤ 1 := by nlinarith
  have hα_le_quarter : α * (τ : ℝ) ≤ 1 / 4 := by nlinarith
  have hk_tau : τ ≤ k := by omega
  have hrec := qfedTD_recursion_identity hN hΦ Pμ hP rμ hγ₀ hγ₁.le π s₀ hQ θ₀ α θStar hp0.le hp1 k
  have hbhand :
      ω * (1 - γ) * (∫ x, δSqAt Φ rμ γ Q θ₀ α θStar k x ∂μ) ≤
        ∫ x, ⟪θStar - qfedTDIterate Φ rμ γ Q θ₀ α k x,
          steadyTDDir Φ Pμ rμ γ π (qfedTDIterate Φ rμ γ Q θ₀ α k x)⟫ ∂μ := by
    have hpt (x : QFedTDProbSpace N S Ωq) :
        ω * (1 - γ) * δSqAt Φ rμ γ Q θ₀ α θStar k x ≤
          ⟪θStar - qfedTDIterate Φ rμ γ Q θ₀ α k x,
            steadyTDDir Φ Pμ rμ γ π (qfedTDIterate Φ rμ γ Q θ₀ α k x)⟫ :=
      inner_sub_steadyTDDir_ge hP hπ.nonneg hStat hγ₀ hγ₁.le hθStar
    have hiL :=
      (integrable_δSqAt (N := N) Φ Pμ hP rμ hγ₀ hγ₁.le s₀ hQ θ₀ α θStar hp0.le hp1 k).const_mul
        (ω * (1 - γ))
    have hθk := memLp_qfedTDIterate (N := N) Φ Pμ hP rμ hγ₀ hγ₁.le s₀ hQ θ₀ α hp0.le hp1 k
    have hiR := MemLp.integrable_inner ((memLp_const θStar).sub hθk)
      (memLp_steadyTDDir_comp hΦ Pμ rμ hγ₀ hγ₁.le π hθk)
    calc
      ω * (1 - γ) * (∫ x, δSqAt Φ rμ γ Q θ₀ α θStar k x ∂μ)
          = ∫ x, (ω * (1 - γ) * δSqAt Φ rμ γ Q θ₀ α θStar k x) ∂μ :=
            (integral_const_mul _ _).symm
      _ ≤ ∫ x, ⟪θStar - qfedTDIterate Φ rμ γ Q θ₀ α k x,
            steadyTDDir Φ Pμ rμ γ π (qfedTDIterate Φ rμ γ Q θ₀ α k x)⟫ ∂μ :=
          integral_mono_ae hiL hiR (ae_of_all _ hpt)
  have hcl3 := lemma_claim_3 hN hΦ Pμ hP hr hγ₀ hγ₁.le hπ s₀ hQ θ₀ hα₀ θStar hθStar
    hp0.le hp1 (le_refl 2) hτ htau hα_484 hk
  have hcl1 := lemma_claim_1 hN hΦ Pμ hP hr hγ₀ hγ₁.le π s₀ hQ θ₀ hα₀ θStar hθStar
    hp0.le hp1 htau hk_tau
  have hδ_nn : 0 ≤ ∫ x, δSqAt Φ rμ γ Q θ₀ α θStar k x ∂μ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hc_δ :
      1 - α * p * (2 * (ω * (1 - γ)) - (6382 * (τ : ℝ) + 60) * α * ζ') ≤ ρ := by
    have h1 : (6382 * (τ : ℝ) + 60) * α * ζ' ≤ ω * (1 - γ) := by
      have h2 : 6382 * (τ : ℝ) + 60 ≤ 6446 * (τ : ℝ) := by linarith
      calc
        (6382 * (τ : ℝ) + 60) * α * ζ' = (6382 * (τ : ℝ) + 60) * (α * ζ') := by ring
        _ ≤ (6446 * (τ : ℝ)) * (α * ζ') :=
              mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = 6446 * (α * (τ : ℝ) * ζ') := by ring
        _ ≤ 6446 * (ω * (1 - γ) / 6446) :=
              mul_le_mul_of_nonneg_left hατζ_le (by norm_num)
        _ = ω * (1 - γ) := by ring
    have hmul_le : α * p * (ω * (1 - γ)) ≤
        α * p * (2 * (ω * (1 - γ)) - (6382 * (τ : ℝ) + 60) * α * ζ') :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    dsimp [ρ]
    linarith
  have hc_N : (4922 * (τ : ℝ) + 120) * (α ^ 2 * p * σ ^ 2 * ζ' / (N : ℝ)) ≤
      5162 * α ^ 2 * (τ : ℝ) * p * σ ^ 2 * ζ' / (N : ℝ) := by
    have h1 : 4922 * (τ : ℝ) + 120 ≤ 5162 * (τ : ℝ) := by linarith
    calc
      (4922 * (τ : ℝ) + 120) * (α ^ 2 * p * σ ^ 2 * ζ' / (N : ℝ))
          ≤ (5162 * (τ : ℝ)) * (α ^ 2 * p * σ ^ 2 * ζ' / (N : ℝ)) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 5162 * α ^ 2 * (τ : ℝ) * p * σ ^ 2 * ζ' / (N : ℝ) := by ring
  have hc_q : (60 * (τ : ℝ) + 12 * α ^ 2) * (α ^ 4 * p * σ ^ 2) ≤
      61 * α ^ 4 * (τ : ℝ) * p * σ ^ 2 := by
    have hα_q : α ≤ 1 / 4 := by
      have := mul_le_mul_of_nonneg_left hτ_ge1 hα₀
      linarith
    have hα_sq : α ^ 2 ≤ (1 / 4) ^ 2 := by
      simpa [sq] using mul_le_mul hα_q hα_q hα₀ (by norm_num)
    have h1 : 12 * α ^ 2 ≤ 1 := by linarith
    have h2 : 60 * (τ : ℝ) + 12 * α ^ 2 ≤ 61 * (τ : ℝ) := by linarith
    calc
      (60 * (τ : ℝ) + 12 * α ^ 2) * (α ^ 4 * p * σ ^ 2)
          ≤ (61 * (τ : ℝ)) * (α ^ 4 * p * σ ^ 2) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = 61 * α ^ 4 * (τ : ℝ) * p * σ ^ 2 := by ring
  have hexp :
      (∫ x, δSqAt Φ rμ γ Q θ₀ α θStar k x ∂μ) -
        2 * α * p * (ω * (1 - γ) * (∫ x, δSqAt Φ rμ γ Q θ₀ α θStar k x ∂μ)) +
        2 * α * (α * (τ : ℝ) * p *
          (3191 * ζ' * (∫ x, δSqAt Φ rμ γ Q θ₀ α θStar k x ∂μ) +
            σ ^ 2 * (2461 * ζ' / (N : ℝ) + 30 * α ^ 2))) +
        α ^ 2 * (60 * ζ' * p * (∫ x, δSqAt Φ rμ γ Q θ₀ α θStar k x ∂μ) +
          12 * σ ^ 2 * p * (10 * ζ' / (N : ℝ) + α ^ (2 * 2))) =
      (1 - α * p * (2 * (ω * (1 - γ)) - (6382 * (τ : ℝ) + 60) * α * ζ')) *
        (∫ x, δSqAt Φ rμ γ Q θ₀ α θStar k x ∂μ) +
        (4922 * (τ : ℝ) + 120) * (α ^ 2 * p * σ ^ 2 * ζ' / (N : ℝ)) +
        (60 * (τ : ℝ) + 12 * α ^ 2) * (α ^ 4 * p * σ ^ 2) := by
    ring
  calc
    (∫ x, δSqAt Φ rμ γ Q θ₀ α θStar (k + 1) x ∂μ)
        = (∫ x, δSqAt Φ rμ γ Q θ₀ α θStar k x ∂μ) -
            2 * α * p * (∫ x, ⟪θStar - qfedTDIterate Φ rμ γ Q θ₀ α k x,
              steadyTDDir Φ Pμ rμ γ π (qfedTDIterate Φ rμ γ Q θ₀ α k x)⟫ ∂μ) +
            2 * α * (∫ x, psiAt Φ Pμ rμ γ π Q θ₀ α θStar x k ∂μ) +
            α ^ 2 * (∫ x, ‖aggDirAt Φ rμ γ Q x k
              (qfedTDIterate Φ rμ γ Q θ₀ α k x)‖ ^ 2 ∂μ) := hrec
    _ ≤ (∫ x, δSqAt Φ rμ γ Q θ₀ α θStar k x ∂μ) -
          2 * α * p * (ω * (1 - γ) * (∫ x, δSqAt Φ rμ γ Q θ₀ α θStar k x ∂μ)) +
          2 * α * (α * (τ : ℝ) * p *
            (3191 * ζ' * (∫ x, δSqAt Φ rμ γ Q θ₀ α θStar k x ∂μ) +
              σ ^ 2 * (2461 * ζ' / (N : ℝ) + 30 * α ^ 2))) +
          α ^ 2 * (60 * ζ' * p * (∫ x, δSqAt Φ rμ γ Q θ₀ α θStar k x ∂μ) +
            12 * σ ^ 2 * p * (10 * ζ' / (N : ℝ) + α ^ (2 * 2))) := by
        have h1 := mul_le_mul_of_nonneg_left hbhand (by positivity : 0 ≤ 2 * α * p)
        have h2 := mul_le_mul_of_nonneg_left hcl3 (by positivity : 0 ≤ 2 * α)
        have h3 := mul_le_mul_of_nonneg_left hcl1 (sq_nonneg α)
        linarith
    _ = (1 - α * p * (2 * (ω * (1 - γ)) - (6382 * (τ : ℝ) + 60) * α * ζ')) *
          (∫ x, δSqAt Φ rμ γ Q θ₀ α θStar k x ∂μ) +
          (4922 * (τ : ℝ) + 120) * (α ^ 2 * p * σ ^ 2 * ζ' / (N : ℝ)) +
          (60 * (τ : ℝ) + 12 * α ^ 2) * (α ^ 4 * p * σ ^ 2) := hexp
    _ ≤ ρ * (∫ x, δSqAt Φ rμ γ Q θ₀ α θStar k x ∂μ) + V := by
        dsimp [V]
        have h1 := mul_le_mul_of_nonneg_right hc_δ hδ_nn
        linarith [h1, hc_N, hc_q]

/-- **Theorem 1 (, Main Finite-Time Bound)**:
With universal constants $C_0 = 6446$, $C_2 = 5162$, $C_3 = 61$, and
$C_1 = 4\delta_0^2 + 2p\sigma^2$, whenever $\alpha \le \frac{\omega(1-\gamma)}{C_0\tau\zeta'}$
and $T \ge 2\tau$, the mean-square parameter error satisfies
$$\mathbb{E}[\delta_T^2] \le (1 - \alpha\omega(1-\gamma)p)^T C_1 +
\frac{\tau\sigma^2}{\omega(1-\gamma)}\left(\frac{C_2\alpha\zeta'}{N} + C_3\alpha^3\right).$$ -/
theorem qfedTD_finite_time_bound {N m : ℕ} [NeZero m] (hN : 1 ≤ N) {Φ : Matrix S (Fin m) ℝ}
    (hΦ : IsNormalizedFeatures Φ) (hΦ_rank : HasFullColumnRank Φ) (Pμ : Matrix S S ℝ)
    (hP : IsStochasticMatrix Pμ) {rμ : S → ℝ} {rbar : ℝ} (hr : ∀ s, |rμ s| ≤ rbar)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π : S → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ s, 0 < π s) (hStat : IsStationaryMeasure Pμ π) (s₀ : S)
    {Ωq : Type*} [MeasurableSpace Ωq] {μq : Measure Ωq} [IsProbabilityMeasure μq]
    {Q : EuclideanSpace ℝ (Fin m) → Ωq → EuclideanSpace ℝ (Fin m)} {ζ : ℝ}
    (hQ : IsUnbiasedQuantizer μq Q ζ) (θ₀ : EuclideanSpace ℝ (Fin m)) {α : ℝ} (hα₀ : 0 ≤ α)
    (θStar : EuclideanSpace ℝ (Fin m)) (hθStar : steadyTDDir Φ Pμ rμ γ π θStar = 0)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {τ T : ℕ} (hτ : 1 ≤ τ)
    (htau : IsTDMixingTime Φ Pμ rμ γ π τ (α ^ 2))
    (hα : α ≤ covMinEig Φ π * (1 - γ) / (6446 * (τ : ℝ) * max 1 ζ)) (hT : 2 * τ ≤ T) :
    (∫ ω : QFedTDProbSpace N S Ωq, δSqAt Φ rμ γ Q θ₀ α θStar T ω
      ∂qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1) ≤
    (1 - α * covMinEig Φ π * (1 - γ) * p) ^ T *
      (4 * ‖θStar - θ₀‖ ^ 2 + 2 * p * (max 1 (max rbar ‖θStar‖)) ^ 2) +
    ((τ : ℝ) * (max 1 (max rbar ‖θStar‖)) ^ 2 / (covMinEig Φ π * (1 - γ))) *
      (5162 * α * (max 1 ζ) / (N : ℝ) + 61 * α ^ 3) := by
  let μ := qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1
  let ω := covMinEig Φ π
  let ζ' := max 1 ζ
  let σ := max 1 (max rbar ‖θStar‖)
  let ρ : ℝ := 1 - α * ω * (1 - γ) * p
  let C₁ : ℝ := 4 * ‖θStar - θ₀‖ ^ 2 + 2 * p * σ ^ 2
  have hω_pos : 0 < ω := covMinEig_pos hΦ_rank hπ_pos
  have hω_le_1 : ω ≤ 1 := covMinEig_le_one hπ hΦ
  have hγ_pos : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hγ_le_1 : 1 - γ ≤ 1 := by linarith
  have hωγ_pos : 0 < ω * (1 - γ) := mul_pos hω_pos hγ_pos
  have hωγ_le_1 : ω * (1 - γ) ≤ 1 := by nlinarith
  have hN_pos : (0 : ℝ) < N := by positivity
  have hτ_ge1 : (1 : ℝ) ≤ τ := by exact_mod_cast hτ
  have hζ'_ge1 : 1 ≤ ζ' := le_max_left 1 ζ
  have hσ_ge1 : 1 ≤ σ := le_max_left _ _
  have hατζ_le : α * (τ : ℝ) * ζ' ≤ ω * (1 - γ) / 6446 := by
    have h1 : α * (6446 * (τ : ℝ) * ζ') ≤ ω * (1 - γ) := by
      rwa [le_div_iff₀ (by positivity)] at hα
    linarith
  have hατζ_1032 : α * (τ : ℝ) * ζ' ≤ 1 / 1032 := by linarith
  have hτζ'_ge1 : 1 ≤ (τ : ℝ) * ζ' := by nlinarith
  have hα_le_1 : α ≤ 1 := by nlinarith
  have hα_le_quarter : α * (τ : ℝ) ≤ 1 / 4 := by nlinarith
  have hρ_ge_half_pow : (1 / 2 : ℝ) ≤ ρ ^ (2 * τ) := by
    have h1 : (1 - α) ^ (2 * τ) ≤ ρ ^ (2 * τ) := by
      refine pow_le_pow_left₀ (by linarith) ?_ (2 * τ)
      dsimp [ρ]
      nlinarith [mul_nonneg hωγ_pos.le hp0, show ω * (1 - γ) * p ≤ 1 by nlinarith]
    have hbern := one_sub_pow_ge_one_sub_mul hα_le_1 (2 * τ)
    push_cast at hbern
    linarith
  have hρ_nn : 0 ≤ ρ := by
    dsimp [ρ]
    nlinarith [show ω * (1 - γ) * p ≤ 1 by nlinarith]
  rcases eq_or_lt_of_le hα₀ with rfl | hα_pos
  · have hzero :
        (fun x : QFedTDProbSpace N S Ωq ↦ δSqAt Φ rμ γ Q θ₀ 0 θStar T x) =
          fun _ ↦ ‖θStar - θ₀‖ ^ 2 := by
      ext x
      rw [δSqAt_def, qfedTDIterate_stepSize_zero]
    rw [hzero, integral_const, probReal_univ, smul_eq_mul, one_mul]
    simp only [zero_mul, sub_zero, one_pow, one_mul, mul_zero, zero_div]
    have hC1_ge : ‖θStar - θ₀‖ ^ 2 ≤ C₁ := by
      dsimp [C₁]
      nlinarith [sq_nonneg ‖θStar - θ₀‖, show 0 ≤ 2 * p * σ ^ 2 by positivity]
    linarith
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · have heras_ae (t : ℕ) (i : Fin N) :
        (fun x : QFedTDProbSpace N S Ωq ↦ erasureIndicator (x.2.2 t i)) =ᵐ[μ] 0 := by
      have hint : (∫ x, erasureIndicator (x.2.2 t i) ∂μ) = 0 := by
        let fOne : QFedTDPrefixSpace N S Ωq t → ℝ := fun _ ↦ 1
        have h1 : (fun x : QFedTDProbSpace N S Ωq ↦ erasureIndicator (x.2.2 t i)) =
            fun x ↦ erasureIndicator (x.2.2 t i) * fOne (qfedTDStepSplit N t x).1 := by
          ext x
          simp [fOne]
        rw [h1, integral_erasure_mul_pref_eq (f := fOne) i (integrable_const _)]
        simp [fOne, integral_const, probReal_univ]
      have hmeas : Measurable (fun x : QFedTDProbSpace N S Ωq ↦ erasureIndicator (x.2.2 t i)) :=
        (measurable_of_countable erasureIndicator).comp
          ((measurable_pi_apply i).comp ((measurable_pi_apply t).comp
            (measurable_snd.comp measurable_snd)))
      exact (integral_eq_zero_iff_of_nonneg (fun _ ↦ erasureIndicator_nonneg _)
        (Integrable.of_bound hmeas.aestronglyMeasurable 1
          (ae_of_all _ fun _ ↦ by
            rw [Real.norm_of_nonneg (erasureIndicator_nonneg _)]
            exact erasureIndicator_le_one _))).mp hint
    have hiter_ae (t : ℕ) :
        (fun x : QFedTDProbSpace N S Ωq ↦ qfedTDIterate Φ rμ γ Q θ₀ α t x) =ᵐ[μ] fun _ ↦ θ₀ := by
      induction t with
      | zero => exact ae_of_all _ fun _ ↦ rfl
      | succ t ih =>
        have hall : ∀ᵐ x ∂μ, ∀ i : Fin N, erasureIndicator (x.2.2 t i) = 0 :=
          ae_all_iff.mpr fun i ↦ heras_ae t i
        filter_upwards [ih, hall] with x hx hi
        rw [qfedTDIterate_succ, hx, aggDirAt_def]
        simp [hi]
    have hδ_ae :
        (fun x : QFedTDProbSpace N S Ωq ↦ δSqAt Φ rμ γ Q θ₀ α θStar T x) =ᵐ[μ]
          fun _ ↦ ‖θStar - θ₀‖ ^ 2 := by
      filter_upwards [hiter_ae T] with x hx
      rw [δSqAt_def, hx]
    rw [integral_congr_ae hδ_ae, integral_const, probReal_univ, smul_eq_mul, one_mul]
    simp only [mul_zero, sub_zero, one_pow, one_mul]
    have hvar_nn :
        0 ≤ ((τ : ℝ) * σ ^ 2 / (ω * (1 - γ))) * (5162 * α * ζ' / (N : ℝ) + 61 * α ^ 3) := by
      positivity
    have hC1_ge : ‖θStar - θ₀‖ ^ 2 ≤ 4 * ‖θStar - θ₀‖ ^ 2 := by
      nlinarith [sq_nonneg ‖θStar - θ₀‖]
    linarith
  let V : ℝ := 5162 * α ^ 2 * (τ : ℝ) * p * σ ^ 2 * ζ' / (N : ℝ) +
    61 * α ^ 4 * (τ : ℝ) * p * σ ^ 2
  have hV_nn : 0 ≤ V := by positivity
  let w : ℕ → ℝ := fun j ↦ ∫ x, δSqAt Φ rμ γ Q θ₀ α θStar (2 * τ + j) x ∂μ
  have hw_step (j : ℕ) : w (j + 1) ≤ (1 - α * ω * (1 - γ) * p) * w j + V := by
    dsimp [w]
    have heq : 2 * τ + (j + 1) = (2 * τ + j) + 1 := by omega
    rw [heq]
    exact qfedTD_finite_time_one_step hN hΦ hΦ_rank Pμ hP hr hγ₀ hγ₁ hπ hπ_pos hStat s₀ hQ
      θ₀ hα₀ θStar hθStar hp_pos hp1 hτ htau hα (by omega)
  have hrate_pos : 0 < α * ω * (1 - γ) * p :=
    mul_pos (mul_pos (mul_pos hα_pos hω_pos) hγ_pos) hp_pos
  have hrate_le_one : α * ω * (1 - γ) * p ≤ 1 := by
    dsimp [ρ] at hρ_nn
    linarith
  have haff_raw := affine_recurrence_bound (r := α * ω * (1 - γ) * p) (d := V) (k₀ := 0)
    (k := T - 2 * τ) hrate_pos hrate_le_one hV_nn (fun j _ ↦ hw_step j) (Nat.zero_le _)
  rw [Nat.sub_zero] at haff_raw
  have hw_end : w (T - 2 * τ) = ∫ x, δSqAt Φ rμ γ Q θ₀ α θStar T x ∂μ := by
    dsimp [w]
    congr 1
    ext x
    congr 1
    exact Nat.add_sub_of_le hT
  have hw0 : w 0 ≤ 2 * ‖θStar - θ₀‖ ^ 2 + p * σ ^ 2 :=
    qfedTD_initial_growth_bound hN hΦ Pμ hP hr hγ₀ hγ₁.le s₀ hQ θ₀ hα₀ θStar
      hp0 hp1 τ hατζ_1032
  have hinit_term : ρ ^ (T - 2 * τ) * w 0 ≤ ρ ^ T * C₁ := by
    have hpow_split : ρ ^ T = ρ ^ (T - 2 * τ) * ρ ^ (2 * τ) := by
      rw [← pow_add]
      congr 1
      exact (Nat.sub_add_cancel hT).symm
    calc
      ρ ^ (T - 2 * τ) * w 0 ≤ ρ ^ (T - 2 * τ) * (2 * ‖θStar - θ₀‖ ^ 2 + p * σ ^ 2) :=
            mul_le_mul_of_nonneg_left hw0 (pow_nonneg hρ_nn _)
      _ = ρ ^ (T - 2 * τ) * ((1 / 2 : ℝ) * C₁) := by
            dsimp [C₁]
            ring
      _ ≤ ρ ^ (T - 2 * τ) * (ρ ^ (2 * τ) * C₁) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hρ_ge_half_pow (by dsimp [C₁]; positivity))
              (pow_nonneg hρ_nn _)
      _ = ρ ^ T * C₁ := by
            rw [hpow_split]
            ring
  have hvar_term :
      V / (α * ω * (1 - γ) * p) ≤
        ((τ : ℝ) * σ ^ 2 / (ω * (1 - γ))) * (5162 * α * ζ' / (N : ℝ) + 61 * α ^ 3) := by
    dsimp [V]
    rw [div_le_iff₀ hrate_pos]
    have h1 : 5162 * α ^ 2 * (τ : ℝ) * p * σ ^ 2 * ζ' / (N : ℝ) + 61 * α ^ 4 * (τ : ℝ) * p * σ ^ 2 =
        (τ : ℝ) * σ ^ 2 * (5162 * α * ζ' / (N : ℝ) + 61 * α ^ 3) * α * p := by ring
    rw [h1]
    calc
      (τ : ℝ) * σ ^ 2 * (5162 * α * ζ' / (N : ℝ) + 61 * α ^ 3) * α * p
          = (((τ : ℝ) * σ ^ 2 * (5162 * α * ζ' / (N : ℝ) + 61 * α ^ 3) * α * p) * (ω * (1 - γ))) /
              (ω * (1 - γ)) := (mul_div_cancel_right₀ _ hωγ_pos.ne').symm
      _ = ((τ : ℝ) * σ ^ 2 / (ω * (1 - γ))) * (5162 * α * ζ' / (N : ℝ) + 61 * α ^ 3) *
            (α * ω * (1 - γ) * p) := by ring
      _ ≤ ((τ : ℝ) * σ ^ 2 / (ω * (1 - γ))) * (5162 * α * ζ' / (N : ℝ) + 61 * α ^ 3) *
            (α * ω * (1 - γ) * p) := le_rfl
  rw [← hw_end]
  change w (T - 2 * τ) ≤ ρ ^ T * C₁ +
    ((τ : ℝ) * σ ^ 2 / (ω * (1 - γ))) * (5162 * α * ζ' / (N : ℝ) + 61 * α ^ 3)
  linarith [haff_raw, hinit_term, hvar_term]

/-- **Theorem 1 (, End-to-End Assumption-1 Form)**:
Direct specialization of `qfedTD_finite_time_bound` under Assumption 1 (`Pμ.IsIrreducible` and
`Pμ.IsAperiodic`), instantiating the stationary distribution $\pi$ with
`(hIrr.isUnichain hP).stationary`, the projected Bellman fixed point with
`tdOptimalParam Φ Pμ rμ γ π`, and the mixing time with `tdMixingTime Φ Pμ rμ γ π (α ^ 2)`. -/
theorem qfedTD_finite_time_bound_of_irreducible_aperiodic [Nonempty S] {N m : ℕ} [NeZero m]
    (hN : 1 ≤ N) {Φ : Matrix S (Fin m) ℝ} (hΦ : IsNormalizedFeatures Φ)
    (hΦ_rank : HasFullColumnRank Φ) (Pμ : Matrix S S ℝ) (hP : IsStochasticMatrix Pμ)
    (hIrr : Pμ.IsIrreducible) (hAp : Pμ.IsAperiodic) {rμ : S → ℝ} {rbar : ℝ}
    (hr : ∀ s, |rμ s| ≤ rbar) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s₀ : S)
    {Ωq : Type*} [MeasurableSpace Ωq] {μq : Measure Ωq} [IsProbabilityMeasure μq]
    {Q : EuclideanSpace ℝ (Fin m) → Ωq → EuclideanSpace ℝ (Fin m)} {ζ : ℝ}
    (hQ : IsUnbiasedQuantizer μq Q ζ) (θ₀ : EuclideanSpace ℝ (Fin m)) {α : ℝ} (hα₀ : 0 < α)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {T : ℕ}
    (hα : α ≤ covMinEig Φ (hIrr.isUnichain hP).stationary * (1 - γ) /
      (6446 * (tdMixingTime Φ Pμ rμ γ (hIrr.isUnichain hP).stationary (α ^ 2) : ℝ) * max 1 ζ))
    (hT : 2 * tdMixingTime Φ Pμ rμ γ (hIrr.isUnichain hP).stationary (α ^ 2) ≤ T) :
    (∫ ω : QFedTDProbSpace N S Ωq,
      δSqAt Φ rμ γ Q θ₀ α (tdOptimalParam Φ Pμ rμ γ (hIrr.isUnichain hP).stationary) T ω
      ∂qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1) ≤
    (1 - α * covMinEig Φ (hIrr.isUnichain hP).stationary * (1 - γ) * p) ^ T *
      (4 * ‖tdOptimalParam Φ Pμ rμ γ (hIrr.isUnichain hP).stationary - θ₀‖ ^ 2 +
        2 * p * (max 1 (max rbar
          ‖tdOptimalParam Φ Pμ rμ γ (hIrr.isUnichain hP).stationary‖)) ^ 2) +
    ((tdMixingTime Φ Pμ rμ γ (hIrr.isUnichain hP).stationary (α ^ 2) : ℝ) *
      (max 1 (max rbar
        ‖tdOptimalParam Φ Pμ rμ γ (hIrr.isUnichain hP).stationary‖)) ^ 2 /
      (covMinEig Φ (hIrr.isUnichain hP).stationary * (1 - γ))) *
      (5162 * α * (max 1 ζ) / (N : ℝ) + 61 * α ^ 3) := by
  let hU := hIrr.isUnichain hP
  let π := hU.stationary
  have hπ : IsProbDist π := hU.isProbDist_stationary
  have hπ_pos : ∀ s, 0 < π s := stationaryDist_pos_of_isIrreducible hIrr hP
  have hStat : IsStationaryMeasure Pμ π := hU.isStationaryMeasure_stationary
  have hθStar : steadyTDDir Φ Pμ rμ γ π (tdOptimalParam Φ Pμ rμ γ π) = 0 :=
    steadyTDDir_tdOptimalParam_eq_zero rμ hΦ_rank hP hStat hπ_pos hγ₀ hγ₁
  have htau : IsTDMixingTime Φ Pμ rμ γ π (tdMixingTime Φ Pμ rμ γ π (α ^ 2)) (α ^ 2) :=
    isTDMixingTime_tdMixingTime hΦ hP hIrr hAp hr hγ₀ hγ₁.le hStat hπ (sq_pos_of_pos hα₀)
  exact qfedTD_finite_time_bound hN hΦ hΦ_rank Pμ hP hr hγ₀ hγ₁ hπ hπ_pos hStat s₀ hQ θ₀
    hα₀.le (tdOptimalParam Φ Pμ rμ γ π) hθStar hp0 hp1 htau.1 htau hα hT

omit [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S] in
private lemma qfedTD_linear_speedup_algebra {N τ T : ℕ} (hN : 1 ≤ N) (hτ : 1 ≤ τ)
    (hNT : 3 ≤ N * T) {ω γ ζ' σ d0 M p L α : ℝ} (hω_pos : 0 < ω) (hω_le_1 : ω ≤ 1)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hζ'_ge1 : 1 ≤ ζ') (hσ_ge1 : 1 ≤ σ) (hd0 : 0 ≤ d0)
    (hM_d0 : d0 ≤ M) (hM_σ : σ ^ 2 ≤ M) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hL_eq : L = Real.log ((N : ℝ) * (T : ℝ)))
    (hα_eq : α = L / (ω * (1 - γ) * p * (T : ℝ)))
    (hT : 2 * 6446 * (N : ℝ) * (τ : ℝ) * ζ' * L / (ω ^ 2 * (1 - γ) ^ 2 * p) ≤ (T : ℝ)) :
    0 < α ∧
      α ≤ ω * (1 - γ) / (6446 * (τ : ℝ) * ζ') ∧
      2 * τ ≤ T ∧
      (1 - α * ω * (1 - γ) * p) ^ T * (4 * d0 + 2 * p * σ ^ 2) +
        ((τ : ℝ) * σ ^ 2 / (ω * (1 - γ))) * (5162 * α * ζ' / (N : ℝ) + 61 * α ^ 3) ≤
      5229 * (ζ' / p) * (M * (τ : ℝ) * L / (ω ^ 2 * (1 - γ) ^ 2 * ((N : ℝ) * (T : ℝ)))) := by
  have hγ_pos : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hγ_le_1 : 1 - γ ≤ 1 := by linarith
  have hN_pos : (0 : ℝ) < N := by positivity
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hτ_pos : (0 : ℝ) < τ := by positivity
  have hτ_ge1 : (1 : ℝ) ≤ τ := by exact_mod_cast hτ
  have hNT_ge3 : (3 : ℝ) ≤ (N : ℝ) * (T : ℝ) := by exact_mod_cast hNT
  have hNT_pos : (0 : ℝ) < (N : ℝ) * (T : ℝ) := by linarith
  have hT_pos : (0 : ℝ) < T := by
    by_contra hle
    push Not at hle
    have hTz : (T : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg T)
    rw [hTz, mul_zero] at hNT_ge3
    linarith
  have hM_ge1 : 1 ≤ M := (by nlinarith : 1 ≤ σ ^ 2).trans hM_σ
  have hM_nn : 0 ≤ M := zero_le_one.trans hM_ge1
  have hωγ_pos : 0 < ω * (1 - γ) := mul_pos hω_pos hγ_pos
  have hωγ_le_1 : ω * (1 - γ) ≤ 1 := by nlinarith
  have hωγ_sq_le1 : ω ^ 2 * (1 - γ) ^ 2 ≤ 1 := by
    have hsq : ω ^ 2 * (1 - γ) ^ 2 = (ω * (1 - γ)) ^ 2 := by ring
    nlinarith [sq_nonneg (ω * (1 - γ))]
  have hωγp_le_1 : ω ^ 2 * (1 - γ) ^ 2 * p ≤ 1 := by
    nlinarith [sq_nonneg ω, sq_nonneg (1 - γ)]
  have hNτ_ge1 : 1 ≤ (N : ℝ) * (τ : ℝ) := by
    simpa using mul_le_mul hN_ge1 hτ_ge1 zero_le_one hN_pos.le
  have hτζ_ge1 : 1 ≤ (τ : ℝ) * ζ' := by
    simpa using mul_le_mul hτ_ge1 hζ'_ge1 zero_le_one hτ_pos.le
  have hNτζ_ge1 : 1 ≤ (N : ℝ) * (τ : ℝ) * ζ' := by
    simpa using mul_le_mul hNτ_ge1 hζ'_ge1 zero_le_one (by positivity)
  have hC0_ge1 : 1 ≤ 2 * 6446 * (N : ℝ) * (τ : ℝ) * ζ' := by
    have : (2 * 6446 : ℝ) * 1 ≤ (2 * 6446 : ℝ) * ((N : ℝ) * (τ : ℝ) * ζ') :=
      mul_le_mul_of_nonneg_left hNτζ_ge1 (by norm_num)
    linarith
  have hC0_tau_ge1 : 1 ≤ 2 * 6446 * (τ : ℝ) * ζ' := by
    have : (2 * 6446 : ℝ) * 1 ≤ (2 * 6446 : ℝ) * ((τ : ℝ) * ζ') :=
      mul_le_mul_of_nonneg_left hτζ_ge1 (by norm_num)
    linarith
  have hL_ge1 : 1 ≤ L := by
    rw [hL_eq, Real.le_log_iff_exp_le hNT_pos]
    linarith [Real.exp_one_lt_three]
  have hL_nn : 0 ≤ L := zero_le_one.trans hL_ge1
  have hα_pos : 0 < α := by
    rw [hα_eq]
    positivity
  have hT_mul : 2 * 6446 * (N : ℝ) * (τ : ℝ) * ζ' * L ≤
      ω ^ 2 * (1 - γ) ^ 2 * p * (T : ℝ) := by
    rw [div_le_iff₀ (by positivity)] at hT
    linarith
  have hα_cond : α ≤ ω * (1 - γ) / (6446 * (τ : ℝ) * ζ') := by
    rw [hα_eq, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : 6446 * (τ : ℝ) * ζ' * L ≤ 6446 * (N : ℝ) * (τ : ℝ) * ζ' * L := by
      have : 1 * (6446 * (τ : ℝ) * ζ' * L) ≤ (N : ℝ) * (6446 * (τ : ℝ) * ζ' * L) :=
        mul_le_mul_of_nonneg_right hN_ge1 (by positivity)
      linarith
    calc
      L * (6446 * (τ : ℝ) * ζ') = 6446 * (τ : ℝ) * ζ' * L := by ring
      _ ≤ 6446 * (N : ℝ) * (τ : ℝ) * ζ' * L := h1
      _ ≤ 2 * 6446 * (N : ℝ) * (τ : ℝ) * ζ' * L := by
            linarith [show 0 ≤ (N : ℝ) * (τ : ℝ) * ζ' * L by positivity]
      _ ≤ ω ^ 2 * (1 - γ) ^ 2 * p * (T : ℝ) := hT_mul
      _ = ω * (1 - γ) * (ω * (1 - γ) * p * (T : ℝ)) := by ring
  have hT_ge_2tau : 2 * τ ≤ T := by
    suffices (2 * τ : ℝ) ≤ (T : ℝ) by exact_mod_cast this
    have h1 : 2 * (τ : ℝ) * (ω ^ 2 * (1 - γ) ^ 2 * p) ≤ 2 * (τ : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hωγp_le_1 (by positivity)
    have hprod_ge1 : 1 ≤ (N : ℝ) * ζ' * L := by
      have h1' : 1 * 1 ≤ (N : ℝ) * ζ' := mul_le_mul hN_ge1 hζ'_ge1 zero_le_one hN_pos.le
      have h2' : 1 * 1 ≤ ((N : ℝ) * ζ') * L :=
        mul_le_mul (by linarith) hL_ge1 zero_le_one (by positivity)
      linarith
    have h2 : 2 * (τ : ℝ) ≤ 2 * 6446 * (N : ℝ) * (τ : ℝ) * ζ' * L := by
      have : (2 * (τ : ℝ)) * 1 ≤ (2 * (τ : ℝ)) * (6446 * ((N : ℝ) * ζ' * L)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    have h3 : 2 * (τ : ℝ) * (ω ^ 2 * (1 - γ) ^ 2 * p) ≤
        (T : ℝ) * (ω ^ 2 * (1 - γ) ^ 2 * p) := by linarith
    exact le_of_mul_le_mul_right h3 (by positivity)
  have hrate_eq : α * ω * (1 - γ) * p = L / (T : ℝ) := by
    rw [hα_eq]
    have hsplit : ω * (1 - γ) * p * (T : ℝ) = (T : ℝ) * (ω * (1 - γ) * p) := by ring
    have hmul : L / ((T : ℝ) * (ω * (1 - γ) * p)) * ω * (1 - γ) * p =
        (L / (T : ℝ)) / (ω * (1 - γ) * p) * (ω * (1 - γ) * p) := by
      rw [div_div]
      ring
    rw [hsplit, hmul, div_mul_cancel₀ _ (by positivity)]
  have hrate_le_1 : L / (T : ℝ) ≤ 1 := by
    rw [div_le_one hT_pos]
    have h1 : L ≤ 2 * 6446 * (N : ℝ) * (τ : ℝ) * ζ' * L := by
      have : 1 * L ≤ (2 * 6446 * (N : ℝ) * (τ : ℝ) * ζ') * L :=
        mul_le_mul_of_nonneg_right hC0_ge1 hL_nn
      linarith
    have h2 : ω ^ 2 * (1 - γ) ^ 2 * p * (T : ℝ) ≤ 1 * (T : ℝ) :=
      mul_le_mul_of_nonneg_right hωγp_le_1 hT_pos.le
    linarith
  have hpow_exp : (1 - α * ω * (1 - γ) * p) ^ T ≤ 1 / ((N : ℝ) * (T : ℝ)) := by
    rw [hrate_eq]
    calc
      (1 - L / (T : ℝ)) ^ T ≤ Real.exp (-(L / (T : ℝ)) * (T : ℝ)) :=
            one_sub_pow_le_exp hrate_le_1 T
      _ = Real.exp (-L) := by
            rw [neg_mul, div_mul_cancel₀ _ hT_pos.ne']
      _ = (Real.exp L)⁻¹ := Real.exp_neg L
      _ = ((N : ℝ) * (T : ℝ))⁻¹ := by
            rw [hL_eq, Real.exp_log hNT_pos]
      _ = 1 / ((N : ℝ) * (T : ℝ)) := (one_div _).symm
  let U : ℝ := (ζ' / p) * (M * (τ : ℝ) * L / (ω ^ 2 * (1 - γ) ^ 2 * ((N : ℝ) * (T : ℝ))))
  have hscale_ge1 : 1 ≤ (ζ' / p) * ((τ : ℝ) * L / (ω ^ 2 * (1 - γ) ^ 2)) := by
    have h1 : 1 ≤ ζ' / p := by
      rw [le_div_iff₀ hp0]
      linarith
    have h2 : 1 ≤ (τ : ℝ) * L / (ω ^ 2 * (1 - γ) ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have h1' : 1 * 1 ≤ (τ : ℝ) * L := mul_le_mul hτ_ge1 hL_ge1 zero_le_one hτ_pos.le
      linarith
    have := mul_le_mul h1 h2 zero_le_one (by positivity)
    linarith
  have hT1 : (1 - α * ω * (1 - γ) * p) ^ T * (4 * d0 + 2 * p * σ ^ 2) ≤ 6 * U := by
    have hC1_le : 4 * d0 + 2 * p * σ ^ 2 ≤ 6 * M := by
      have hpσ : 2 * p * σ ^ 2 ≤ 2 * 1 * M := by
        have := mul_le_mul hp1 hM_σ (sq_nonneg σ) zero_le_one
        linarith
      linarith
    calc
      (1 - α * ω * (1 - γ) * p) ^ T * (4 * d0 + 2 * p * σ ^ 2)
          ≤ (1 / ((N : ℝ) * (T : ℝ))) * (6 * M) :=
            mul_le_mul hpow_exp hC1_le (by positivity) (by positivity)
      _ = 6 * (M / ((N : ℝ) * (T : ℝ))) * 1 := by ring
      _ ≤ 6 * (M / ((N : ℝ) * (T : ℝ))) *
            ((ζ' / p) * ((τ : ℝ) * L / (ω ^ 2 * (1 - γ) ^ 2))) :=
          mul_le_mul_of_nonneg_left hscale_ge1 (by positivity)
      _ = 6 * U := by
          dsimp [U]
          simp only [div_eq_mul_inv, mul_inv]
          ring
  have hT2 :
      ((τ : ℝ) * σ ^ 2 / (ω * (1 - γ))) * (5162 * α * ζ' / (N : ℝ)) ≤ 5162 * U := by
    have hden_pos : 0 < ω ^ 2 * (1 - γ) ^ 2 * ((N : ℝ) * (T : ℝ)) := by positivity
    have hnum_le : σ ^ 2 * (τ : ℝ) * L ≤ M * (τ : ℝ) * L :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM_σ hτ_pos.le) hL_nn
    calc
      ((τ : ℝ) * σ ^ 2 / (ω * (1 - γ))) * (5162 * α * ζ' / (N : ℝ))
          = 5162 * (ζ' / p) *
              (σ ^ 2 * (τ : ℝ) * L / (ω ^ 2 * (1 - γ) ^ 2 * ((N : ℝ) * (T : ℝ)))) := by
            rw [hα_eq]
            simp only [div_div, mul_div_assoc', div_mul_eq_mul_div]
            rw [div_eq_div_iff (by positivity) (by positivity)]
            ring
      _ ≤ 5162 * (ζ' / p) *
            (M * (τ : ℝ) * L / (ω ^ 2 * (1 - γ) ^ 2 * ((N : ℝ) * (T : ℝ)))) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum_le hden_pos.le) (by positivity)
      _ = 5162 * U := by
          dsimp [U]
          ring
  have hT3 :
      ((τ : ℝ) * σ ^ 2 / (ω * (1 - γ))) * (61 * α ^ 3) ≤ 61 * U := by
    have hfac1 : (N : ℝ) * L ≤ p * (T : ℝ) := by
      have h1 : (N : ℝ) * L ≤ 2 * 6446 * (N : ℝ) * (τ : ℝ) * ζ' * L := by
        have : 1 * ((N : ℝ) * L) ≤ (2 * 6446 * (τ : ℝ) * ζ') * ((N : ℝ) * L) :=
          mul_le_mul_of_nonneg_right hC0_tau_ge1 (by positivity)
        linarith
      have h2 : ω ^ 2 * (1 - γ) ^ 2 * (p * (T : ℝ)) ≤ 1 * (p * (T : ℝ)) :=
        mul_le_mul_of_nonneg_right hωγ_sq_le1 (by positivity)
      linarith [show ω ^ 2 * (1 - γ) ^ 2 * (p * (T : ℝ)) =
        ω ^ 2 * (1 - γ) ^ 2 * p * (T : ℝ) by ring]
    have hfac2 : L ≤ ω ^ 2 * (1 - γ) ^ 2 * p * (T : ℝ) := by
      have h1 : L ≤ 2 * 6446 * (N : ℝ) * (τ : ℝ) * ζ' * L := by
        have : 1 * L ≤ (2 * 6446 * (N : ℝ) * (τ : ℝ) * ζ') * L :=
          mul_le_mul_of_nonneg_right hC0_ge1 hL_nn
        linarith
      linarith
    have hprod_le : (N : ℝ) * L ^ 2 ≤ (p * (T : ℝ)) * (ω ^ 2 * (1 - γ) ^ 2 * p * (T : ℝ)) := by
      calc
        (N : ℝ) * L ^ 2 = ((N : ℝ) * L) * L := by ring
        _ ≤ (p * (T : ℝ)) * (ω ^ 2 * (1 - γ) ^ 2 * p * (T : ℝ)) :=
            mul_le_mul hfac1 hfac2 hL_nn (by positivity)
    have hdiv_le : (N : ℝ) * L ^ 2 / (ω ^ 2 * (1 - γ) ^ 2 * p ^ 2 * (T : ℝ) ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [show (p * (T : ℝ)) * (ω ^ 2 * (1 - γ) ^ 2 * p * (T : ℝ)) =
        ω ^ 2 * (1 - γ) ^ 2 * p ^ 2 * (T : ℝ) ^ 2 by ring]
    have hden_pos : 0 < ω ^ 2 * (1 - γ) ^ 2 * ((N : ℝ) * (T : ℝ)) := by positivity
    have hnum_le : σ ^ 2 * (τ : ℝ) * L ≤ M * (τ : ℝ) * L :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM_σ hτ_pos.le) hL_nn
    calc
      ((τ : ℝ) * σ ^ 2 / (ω * (1 - γ))) * (61 * α ^ 3)
          = 61 * (1 / p) * (σ ^ 2 * (τ : ℝ) * L / (ω ^ 2 * (1 - γ) ^ 2 * ((N : ℝ) * (T : ℝ)))) *
              ((N : ℝ) * L ^ 2 / (ω ^ 2 * (1 - γ) ^ 2 * p ^ 2 * (T : ℝ) ^ 2)) := by
            rw [hα_eq]
            simp only [div_pow, div_div, mul_div_assoc', div_mul_eq_mul_div]
            rw [div_eq_div_iff (by positivity) (by positivity)]
            ring
      _ ≤ 61 * (ζ' / p) *
            (M * (τ : ℝ) * L / (ω ^ 2 * (1 - γ) ^ 2 * ((N : ℝ) * (T : ℝ)))) * 1 := by
            refine mul_le_mul ?_ hdiv_le (by positivity) (by positivity)
            refine mul_le_mul ?_
              (div_le_div_of_nonneg_right hnum_le hden_pos.le)
              (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right hζ'_ge1 hp0.le) (by norm_num)
      _ = 61 * U := by
            dsimp [U]
            ring
  have hsplit_rhs :
      (1 - α * ω * (1 - γ) * p) ^ T * (4 * d0 + 2 * p * σ ^ 2) +
        ((τ : ℝ) * σ ^ 2 / (ω * (1 - γ))) * (5162 * α * ζ' / (N : ℝ) + 61 * α ^ 3) =
      (1 - α * ω * (1 - γ) * p) ^ T * (4 * d0 + 2 * p * σ ^ 2) +
        ((τ : ℝ) * σ ^ 2 / (ω * (1 - γ))) * (5162 * α * ζ' / (N : ℝ)) +
        ((τ : ℝ) * σ ^ 2 / (ω * (1 - γ))) * (61 * α ^ 3) := by ring
  have hsum :
      (1 - α * ω * (1 - γ) * p) ^ T * (4 * d0 + 2 * p * σ ^ 2) +
        ((τ : ℝ) * σ ^ 2 / (ω * (1 - γ))) * (5162 * α * ζ' / (N : ℝ) + 61 * α ^ 3) ≤
      5229 * U := by
    linarith [hsplit_rhs, hT1, hT2, hT3]
  refine ⟨hα_pos, hα_cond, hT_ge_2tau, ?_⟩
  simpa [U, mul_assoc] using hsum

/-- **Corollary 1 (, Linear Speedup w.r.t. Number of Agents)**:
Choosing $\alpha = \frac{\log(NT)}{\omega(1-\gamma)pT}$ and
$T \ge \frac{2 C_0 N \tau \zeta' \log(NT)}{\omega^2(1-\gamma)^2 p}$ with $C_0 = 6446$ and
$NT \ge 3$ (so $\log(NT) \ge 1$), the mean-square parameter error satisfies
$$\mathbb{E}[\delta_T^2] \le 5229 \left(\frac{\zeta'}{p}\right)
\frac{\max\{\delta_0^2, \sigma^2\}\tau\log(NT)}{\omega^2(1-\gamma)^2 NT}.$$ -/
theorem qfedTD_linear_speedup {N m : ℕ} [NeZero m] (hN : 1 ≤ N) {Φ : Matrix S (Fin m) ℝ}
    (hΦ : IsNormalizedFeatures Φ) (hΦ_rank : HasFullColumnRank Φ) (Pμ : Matrix S S ℝ)
    (hP : IsStochasticMatrix Pμ) {rμ : S → ℝ} {rbar : ℝ} (hr : ∀ s, |rμ s| ≤ rbar)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π : S → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ s, 0 < π s) (hStat : IsStationaryMeasure Pμ π) (s₀ : S)
    {Ωq : Type*} [MeasurableSpace Ωq] {μq : Measure Ωq} [IsProbabilityMeasure μq]
    {Q : EuclideanSpace ℝ (Fin m) → Ωq → EuclideanSpace ℝ (Fin m)} {ζ : ℝ}
    (hQ : IsUnbiasedQuantizer μq Q ζ) (θ₀ : EuclideanSpace ℝ (Fin m))
    (θStar : EuclideanSpace ℝ (Fin m)) (hθStar : steadyTDDir Φ Pμ rμ γ π θStar = 0)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {τ T : ℕ} (hτ : 1 ≤ τ)
    (hNT : 3 ≤ N * T)
    (hT : 2 * 6446 * (N : ℝ) * (τ : ℝ) * max 1 ζ * Real.log ((N : ℝ) * (T : ℝ)) /
      (covMinEig Φ π ^ 2 * (1 - γ) ^ 2 * p) ≤ (T : ℝ))
    (htau : IsTDMixingTime Φ Pμ rμ γ π τ
      ((Real.log ((N : ℝ) * (T : ℝ)) / (covMinEig Φ π * (1 - γ) * p * (T : ℝ))) ^ 2)) :
    (∫ x : QFedTDProbSpace N S Ωq,
      δSqAt Φ rμ γ Q θ₀
        (Real.log ((N : ℝ) * (T : ℝ)) / (covMinEig Φ π * (1 - γ) * p * (T : ℝ)))
        θStar T x
      ∂qfedTDMeasure N Pμ hP s₀ μq p hp0.le hp1) ≤
    5229 * (max 1 ζ / p) *
      (max (‖θStar - θ₀‖ ^ 2) ((max 1 (max rbar ‖θStar‖)) ^ 2) *
        (τ : ℝ) * Real.log ((N : ℝ) * (T : ℝ)) /
        (covMinEig Φ π ^ 2 * (1 - γ) ^ 2 * ((N : ℝ) * (T : ℝ)))) := by
  obtain ⟨hα_pos, hα_cond, hT_ge_2tau, halg⟩ := qfedTD_linear_speedup_algebra hN hτ hNT
    (covMinEig_pos hΦ_rank hπ_pos) (covMinEig_le_one hπ hΦ) hγ₀ hγ₁ (le_max_left 1 ζ)
    (le_max_left _ _) (sq_nonneg _) (le_max_left _ _) (le_max_right _ _) hp0 hp1 rfl rfl hT
  have hmain := qfedTD_finite_time_bound (N := N) hN hΦ hΦ_rank Pμ hP hr hγ₀ hγ₁ hπ hπ_pos hStat
    s₀ hQ θ₀ hα_pos.le θStar hθStar hp0.le hp1 hτ htau hα_cond hT_ge_2tau
  exact hmain.trans halg

/-- **Corollary 1 (, End-to-End Assumption-1 Form)**:
Direct specialization of `qfedTD_linear_speedup` under Assumption 1 (`Pμ.IsIrreducible` and
`Pμ.IsAperiodic`), instantiating the stationary distribution $\pi$ with
`(hIrr.isUnichain hP).stationary`, the projected Bellman fixed point with
`tdOptimalParam Φ Pμ rμ γ π`, and the mixing time with `tdMixingTime Φ Pμ rμ γ π (α ^ 2)`. -/
theorem qfedTD_linear_speedup_of_irreducible_aperiodic [Nonempty S] {N m : ℕ} [NeZero m]
    (hN : 1 ≤ N) {Φ : Matrix S (Fin m) ℝ} (hΦ : IsNormalizedFeatures Φ)
    (hΦ_rank : HasFullColumnRank Φ) (Pμ : Matrix S S ℝ) (hP : IsStochasticMatrix Pμ)
    (hIrr : Pμ.IsIrreducible) (hAp : Pμ.IsAperiodic) {rμ : S → ℝ} {rbar : ℝ}
    (hr : ∀ s, |rμ s| ≤ rbar) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s₀ : S)
    {Ωq : Type*} [MeasurableSpace Ωq] {μq : Measure Ωq} [IsProbabilityMeasure μq]
    {Q : EuclideanSpace ℝ (Fin m) → Ωq → EuclideanSpace ℝ (Fin m)} {ζ : ℝ}
    (hQ : IsUnbiasedQuantizer μq Q ζ) (θ₀ : EuclideanSpace ℝ (Fin m)) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p ≤ 1) {T : ℕ} (hNT : 3 ≤ N * T)
    (hT : 2 * 6446 * (N : ℝ) *
      (tdMixingTime Φ Pμ rμ γ (hIrr.isUnichain hP).stationary
        ((Real.log ((N : ℝ) * (T : ℝ)) /
          (covMinEig Φ (hIrr.isUnichain hP).stationary * (1 - γ) * p * (T : ℝ))) ^ 2) : ℝ) *
      max 1 ζ * Real.log ((N : ℝ) * (T : ℝ)) /
      (covMinEig Φ (hIrr.isUnichain hP).stationary ^ 2 * (1 - γ) ^ 2 * p) ≤ (T : ℝ)) :
    (∫ x : QFedTDProbSpace N S Ωq,
      δSqAt Φ rμ γ Q θ₀
        (Real.log ((N : ℝ) * (T : ℝ)) /
          (covMinEig Φ (hIrr.isUnichain hP).stationary * (1 - γ) * p * (T : ℝ)))
        (tdOptimalParam Φ Pμ rμ γ (hIrr.isUnichain hP).stationary) T x
      ∂qfedTDMeasure N Pμ hP s₀ μq p hp0.le hp1) ≤
    5229 * (max 1 ζ / p) *
      (max (‖tdOptimalParam Φ Pμ rμ γ (hIrr.isUnichain hP).stationary - θ₀‖ ^ 2)
          ((max 1 (max rbar
            ‖tdOptimalParam Φ Pμ rμ γ (hIrr.isUnichain hP).stationary‖)) ^ 2) *
        (tdMixingTime Φ Pμ rμ γ (hIrr.isUnichain hP).stationary
          ((Real.log ((N : ℝ) * (T : ℝ)) /
            (covMinEig Φ (hIrr.isUnichain hP).stationary * (1 - γ) * p * (T : ℝ))) ^ 2) : ℝ) *
        Real.log ((N : ℝ) * (T : ℝ)) /
        (covMinEig Φ (hIrr.isUnichain hP).stationary ^ 2 * (1 - γ) ^ 2 *
          ((N : ℝ) * (T : ℝ)))) := by
  let hU := hIrr.isUnichain hP
  let π := hU.stationary
  have hπ : IsProbDist π := hU.isProbDist_stationary
  have hπ_pos : ∀ s, 0 < π s := stationaryDist_pos_of_isIrreducible hIrr hP
  have hStat : IsStationaryMeasure Pμ π := hU.isStationaryMeasure_stationary
  have hθStar : steadyTDDir Φ Pμ rμ γ π (tdOptimalParam Φ Pμ rμ γ π) = 0 :=
    steadyTDDir_tdOptimalParam_eq_zero rμ hΦ_rank hP hStat hπ_pos hγ₀ hγ₁
  let α : ℝ := Real.log ((N : ℝ) * (T : ℝ)) / (covMinEig Φ π * (1 - γ) * p * (T : ℝ))
  have hNT_gt1 : (1 : ℝ) < (N : ℝ) * (T : ℝ) := by
    have h3 : (3 : ℝ) ≤ (N : ℝ) * (T : ℝ) := by exact_mod_cast hNT
    linarith
  have hlog_pos : 0 < Real.log ((N : ℝ) * (T : ℝ)) := Real.log_pos hNT_gt1
  have hT_pos : (0 : ℝ) < (T : ℝ) := by
    have hT_nat : 0 < T := by nlinarith
    exact_mod_cast hT_nat
  have hω_pos : 0 < covMinEig Φ π := covMinEig_pos hΦ_rank hπ_pos
  have hγ_pos : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hα_pos : 0 < α := by
    dsimp [α]
    positivity
  have htau : IsTDMixingTime Φ Pμ rμ γ π (tdMixingTime Φ Pμ rμ γ π (α ^ 2)) (α ^ 2) :=
    isTDMixingTime_tdMixingTime hΦ hP hIrr hAp hr hγ₀ hγ₁.le hStat hπ (sq_pos_of_pos hα_pos)
  exact qfedTD_linear_speedup hN hΦ hΦ_rank Pμ hP hr hγ₀ hγ₁ hπ hπ_pos hStat s₀ hQ θ₀
    (tdOptimalParam Φ Pμ rμ γ π) hθStar hp0 hp1 htau.1 hNT hT htau

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- **Logarithmic mixing-time bound (, Eq. (32))**:
Under Assumption 1 (`Pμ.IsIrreducible` and `Pμ.IsAperiodic`), there exists a constant $K \ge 1$
independent of $N, T, p, \zeta$ such that for $\alpha = \frac{\log(NT)}{\omega(1-\gamma)pT}$
with $\alpha \le 1 / \sqrt{2}$, $\log(NT) \ge 1$, and $\omega(1-\gamma)pT \ge 1$, the mixing
time $\tau_{\alpha^2}$ satisfies $\tau_{\alpha^2} \le 2 K \log(\omega(1-\gamma)pT)$. -/
theorem qfedTD_mixing_time_log_bound [Nonempty S] {m : ℕ} {Φ : Matrix S (Fin m) ℝ}
    (hΦ : IsNormalizedFeatures Φ) {Pμ : Matrix S S ℝ} (hP : IsStochasticMatrix Pμ)
    (hIrr : Pμ.IsIrreducible) (hAp : Pμ.IsAperiodic) {rμ : S → ℝ} {rbar : ℝ}
    (hr : ∀ s, |rμ s| ≤ rbar) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {π : S → ℝ}
    (hStat : IsStationaryMeasure Pμ π) (hπ_prob : IsProbDist π) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {N T : ℕ} {ω p : ℝ},
      0 < ω → 0 < p →
      1 ≤ Real.log ((N : ℝ) * (T : ℝ)) →
      1 ≤ ω * (1 - γ) * p * (T : ℝ) →
      (Real.log ((N : ℝ) * (T : ℝ)) / (ω * (1 - γ) * p * (T : ℝ))) ^ 2 ≤ 1 / 2 →
      (tdMixingTime Φ Pμ rμ γ π
        ((Real.log ((N : ℝ) * (T : ℝ)) / (ω * (1 - γ) * p * (T : ℝ))) ^ 2) : ℝ) ≤
      2 * K * Real.log (ω * (1 - γ) * p * (T : ℝ)) := by
  obtain ⟨K, hK_ge1, hK⟩ := exists_tdMixingTime_le_mul_log hΦ hP hIrr hAp hr hγ₀ hγ₁ hStat hπ_prob
  refine ⟨K, hK_ge1, fun {N T ω p} hω hp hL_ge1 hD_ge1 hα2_half ↦ ?_⟩
  let L := Real.log ((N : ℝ) * (T : ℝ))
  let D := ω * (1 - γ) * p * (T : ℝ)
  let α := L / D
  have hα_pos : 0 < α := by
    dsimp [α]
    positivity
  have hε_pos : 0 < α ^ 2 := sq_pos_of_pos hα_pos
  have h1 := hK (α ^ 2) hε_pos hα2_half
  have hinv_le : 1 / α ^ 2 ≤ D ^ 2 := by
    have hL_sq : 1 ≤ L ^ 2 := by nlinarith
    have hL_ne : L ≠ 0 := by positivity
    have hD_ne : D ≠ 0 := by positivity
    have hdiv : 1 / α ^ 2 = D ^ 2 / L ^ 2 := by
      dsimp [α]
      field_simp [hL_ne, hD_ne]
    rw [hdiv]
    exact div_le_self (sq_nonneg D) hL_sq
  have hlog_le : Real.log (1 / α ^ 2) ≤ 2 * Real.log D := by
    calc
      Real.log (1 / α ^ 2) ≤ Real.log (D ^ 2) :=
            Real.log_le_log (by positivity) hinv_le
      _ = 2 * Real.log D := by
            rw [Real.log_pow]
            norm_num
  calc
    (tdMixingTime Φ Pμ rμ γ π (α ^ 2) : ℝ)
        ≤ K * Real.log (1 / α ^ 2) := h1
    _ ≤ K * (2 * Real.log D) := mul_le_mul_of_nonneg_left hlog_le (by linarith)
    _ = 2 * K * Real.log D := by ring

end MainResults

end Papers.arxiv_2305_08104
