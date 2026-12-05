module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucy Martinez, Doron Zeilberger, "How many
   Dice Rolls Would It Take to Reach Your Favorite Kind of Number?", arXiv:2302.00143
   (arXiv:2302.00143v1), https://arxiv.org/abs/2302.00143v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.Central
public import PaperLib.Statistics.Dependence.Correlation
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2302_00143.AlmostSureAndMoments
public import Papers.arxiv_2302_00143.GeneratingBridge

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Chebyshev

/-!
# Quantitative Tail Decay, Finite-Order Integrability, and Asymptotics (`arXiv:2302.00143v1`)

Quantitative survival-tail bounds, finite-order `L^p` integrability, and unconditional asymptotic
mean, variance, covariance, higher central moment, skewness, kurtosis, and correlation definitions
for dice-rolling hitting games (`arXiv:2302.00143v1`).

## Main declarations

- **Linear-in-log-or-sqrt lower bounds on `(n + L)`-spaced target counts**:
  - `exists_spaced_targets_prime`, `exists_spaced_targets_distinctPrimeProduct`,
    `exists_spaced_targets_isSquare`: logarithmic / square-root lower bounds on the number of
    `(n + L)`-spaced primes, products of `k ≥ 1` distinct primes, and perfect squares in
    `[init + L, init + K]`.
- **Super-polynomial survival tail decay and moment summability**:
  - `tendsto_pow_mul_roundSurviveProb_prime`,
    `tendsto_pow_mul_roundSurviveProb_distinctPrimeProduct`,
    `tendsto_pow_mul_roundSurviveProb_isSquare`: super-polynomial survival decay
    `((K + 1 : ℝ) ^ p) * roundSurviveProb w init P (K + 1) → 0` as `K → ∞` for all exponents `p`.
  - `summable_pow_mul_roundSurviveProb_of_superPoly`,
    `summable_pow_mul_roundSurviveProb_prime`,
    `summable_pow_mul_roundSurviveProb_distinctPrimeProduct`,
    `summable_pow_mul_roundSurviveProb_isSquare`: summability of `(K + 1)^p * roundSurviveProb`.
- **Finite-order `MemLp` integrability of `exitRoundVal` and `exitLocation`**:
  - `memLp_exitRoundVal_of_summable`, `memLp_exitLocation_of_summable`,
    `memLp_exitRoundVal_prime`, `memLp_exitLocation_prime`,
    `memLp_exitRoundVal_distinctPrimeProduct`, `memLp_exitLocation_distinctPrimeProduct`,
    `memLp_exitRoundVal_isSquare`, `memLp_exitLocation_isSquare`.
- **Unconditional asymptotic quantities**:
  - `exitMeanDuration` ($M_\infty$), `exitMeanLocation` ($L_\infty$), `exitDurationVar`,
    `exitLocationVar`, `exitCov`, `exitDurationSkewness`, `exitLocationSkewness`,
    `exitDurationKurtosis`, `exitLocationKurtosis`, `exitCorr`.

## Source correspondence

- `main.tex` (`arXiv:2302.00143v1`), lines 55–57, 123–125, 140–159,
  285–325, 425–432: finite moments of $T$ and $X_T$, super-polynomial tail decay via elementary
  prime bounds (without invoking the full Prime Number Theorem), and asymptotic constants
  $M_\infty$, $L_\infty$, variances, skewness, kurtosis, covariance, and correlation.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_00143

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal NNReal Topology

section SpacedTargetExtraction

private lemma exists_spaced_subset_exact {P : ℕ → Prop} (S : Finset ℕ) (step : ℕ)
    (hstep : 1 ≤ step) (hSP : ∀ x ∈ S, P x) :
    ∃ (J : ℕ) (m : ℕ → ℕ),
      S.card ≤ J * step ∧
      (∀ j < J, m j ∈ S ∧ P (m j)) ∧
      (∀ j, j + 1 < J → m j + step ≤ m (j + 1)) := by
  classical
  have aux : ∀ k (T : Finset ℕ), T.card ≤ k → (∀ x ∈ T, P x) →
      ∃ (J : ℕ) (m : ℕ → ℕ),
        T.card ≤ J * step ∧
        (∀ j < J, m j ∈ T ∧ P (m j)) ∧
        (∀ j, j + 1 < J → m j + step ≤ m (j + 1)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro T hTcard hTP
      by_cases hTe : T = ∅
      · refine ⟨0, fun _ ↦ 0, by simp [hTe],
          fun _ h ↦ absurd h (Nat.not_lt_zero _), fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
      · have hTne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hTe
        set x₀ := T.min' hTne
        have hx₀ : x₀ ∈ T := Finset.min'_mem T hTne
        let T' := T.filter (fun y ↦ x₀ + step ≤ y)
        have hT'sub : T' ⊆ T := Finset.filter_subset _ _
        have hx₀_not : x₀ ∉ T' := by
          simp only [T', Finset.mem_filter]
          omega
        have hT'_lt : T'.card < T.card :=
          Finset.card_lt_card
            (Finset.ssubset_iff_subset_ne.mpr ⟨hT'sub, fun h ↦ hx₀_not (h ▸ hx₀)⟩)
        obtain ⟨J', m', hcard', hm'_mem, hm'_step⟩ :=
          ih T'.card (lt_of_lt_of_le hT'_lt hTcard) T' le_rfl (fun y hy ↦ hTP y (hT'sub hy))
        let m : ℕ → ℕ := fun j ↦ match j with | 0 => x₀ | j + 1 => m' j
        have hdisj : T = (T.filter (fun y ↦ y < x₀ + step)) ∪ T' := by
          ext y
          simp only [T', Finset.mem_union, Finset.mem_filter]
          by_cases hy : y ∈ T <;> simp [hy, lt_or_ge]
        have hsub_Ico : T.filter (fun y ↦ y < x₀ + step) ⊆ Finset.Ico x₀ (x₀ + step) := by
          intro y hy
          rw [Finset.mem_filter] at hy
          rw [Finset.mem_Ico]
          exact ⟨T.min'_le y hy.1, hy.2⟩
        have hcard_lo : (T.filter (fun y ↦ y < x₀ + step)).card ≤ step := by
          refine (Finset.card_le_card hsub_Ico).trans ?_
          rw [Nat.card_Ico, Nat.add_sub_cancel_left]
        refine ⟨J' + 1, m, ?_, ?_, ?_⟩
        · calc
            T.card = ((T.filter (fun y ↦ y < x₀ + step)) ∪ T').card := by
              conv_lhs => rw [hdisj]
            _ ≤ (T.filter (fun y ↦ y < x₀ + step)).card + T'.card :=
              Finset.card_union_le _ _
            _ ≤ step + J' * step := Nat.add_le_add hcard_lo hcard'
            _ = (J' + 1) * step := by ring
        · intro j hj
          cases j with
          | zero => exact ⟨hx₀, hTP x₀ hx₀⟩
          | succ j =>
            have hmem := hm'_mem j (Nat.succ_lt_succ_iff.mp hj)
            exact ⟨hT'sub hmem.1, hmem.2⟩
        · intro j hj
          cases j with
          | zero =>
            have hJ' : 0 < J' := Nat.succ_lt_succ_iff.mp hj
            have hm0 := hm'_mem 0 hJ'
            exact (Finset.mem_filter.mp hm0.1).2
          | succ j =>
            exact hm'_step j (Nat.succ_lt_succ_iff.mp hj)
  exact aux S.card S le_rfl hSP

private lemma nat_sqrt_div_log_eventually :
    ∀ᶠ K : ℕ in atTop, (K : ℝ) ^ (1 / 2 : ℝ) ≤ (K : ℝ) / Real.log (K : ℝ) := by
  have hr := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).bound
    (show (0 : ℝ) < 1 by norm_num)
  have hev_real : ∀ᶠ x : ℝ in atTop, ‖Real.log x‖ ≤ 1 * ‖x ^ (1 / 2 : ℝ)‖ ∧ 1 < x :=
    hr.and (eventually_gt_atTop 1)
  filter_upwards [(tendsto_natCast_atTop_atTop.eventually hev_real)] with K ⟨hK, hK1⟩
  have hlog_pos : 0 < Real.log (K : ℝ) := Real.log_pos hK1
  have hK_pos : (0 : ℝ) < K := zero_lt_one.trans hK1
  rw [Real.norm_of_nonneg hlog_pos.le,
    Real.norm_of_nonneg (Real.rpow_nonneg hK_pos.le _), one_mul] at hK
  rw [le_div_iff₀ hlog_pos]
  calc
    (K : ℝ) ^ (1 / 2 : ℝ) * Real.log (K : ℝ)
        ≤ (K : ℝ) ^ (1 / 2 : ℝ) * (K : ℝ) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hK (Real.rpow_nonneg hK_pos.le _)
    _ = (K : ℝ) ^ ((1 / 2 : ℝ) + 1 / 2) := (Real.rpow_add hK_pos _ _).symm
    _ = (K : ℝ) := by norm_num

private lemma tendsto_nat_div_log_atTop :
    Tendsto (fun K : ℕ ↦ (K : ℝ) / Real.log (K : ℝ)) atTop atTop := by
  refine tendsto_atTop_mono' atTop nat_sqrt_div_log_eventually ?_
  exact (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop

/-- **Linear-in-`n/log n` lower bound on `(n + L)`-spaced primes in `[init + L, init + K]`.**
Using Mathlib's elementary Chebyshev lower bound `Chebyshev.pi_ge_of_four_le` (no Prime Number
Theorem required), for large `K` there exists an `(n + L)`-spaced strictly increasing family of
primes inside `[init + L, init + K]` whose count grows at least linearly in `(K : ℝ) / Real.log K`.
-/
theorem exists_spaced_targets_prime (init n L : ℕ) :
    ∃ (c : ℝ) (K₀ : ℕ), 0 < c ∧ ∀ K ≥ K₀,
      ∃ (J : ℕ) (m : ℕ → ℕ),
        c * (K : ℝ) / Real.log (K : ℝ) ≤ (J : ℝ) ∧
        (0 < J → init + L ≤ m 0) ∧
        (∀ j, j + 1 < J → m j + n + L ≤ m (j + 1)) ∧
        (∀ j < J, Nat.Prime (m j)) ∧
        (∀ j < J, m j ≤ init + K) := by
  let step : ℕ := n + L + 1
  have hstep : 1 ≤ step := by omega
  let A : ℕ := max 2 (init + L)
  let c : ℝ := Real.log 2 / (2 * (step : ℝ))
  have hc_pos : 0 < c := by positivity
  have hev_large : ∀ᶠ K : ℕ in atTop,
      2 * ((A : ℝ) + 1 + (Nat.primeCounting (A - 1) : ℝ)) ≤
        Real.log 2 * (K : ℝ) / Real.log (K : ℝ) := by
    have hmul : Tendsto (fun K : ℕ ↦ Real.log 2 * ((K : ℝ) / Real.log (K : ℝ))) atTop atTop :=
      Tendsto.const_mul_atTop (Real.log_pos one_lt_two) tendsto_nat_div_log_atTop
    filter_upwards [(tendsto_atTop.mp hmul)
      (2 * ((A : ℝ) + 1 + (Nat.primeCounting (A - 1) : ℝ)))] with K hK
    simpa [mul_div_assoc'] using hK
  rw [eventually_atTop] at hev_large
  obtain ⟨K₁, hK₁⟩ := hev_large
  let K₀ := max K₁ (max 4 A)
  refine ⟨c, K₀, hc_pos, fun K hK ↦ ?_⟩
  have hK_ge1 : K₁ ≤ K := (le_max_left _ _).trans hK
  have hK4 : 4 ≤ K := ((le_max_left 4 A).trans (le_max_right K₁ _)).trans hK
  have hKA : A ≤ K := ((le_max_right 4 A).trans (le_max_right K₁ _)).trans hK
  let S : Finset ℕ := (Finset.Icc A (init + K)).filter Nat.Prime
  have hS_P : ∀ x ∈ S, Nat.Prime x := fun _ hx ↦ (Finset.mem_filter.mp hx).2
  obtain ⟨J, m, hJcard, hm_mem, hm_step⟩ := exists_spaced_subset_exact S step hstep hS_P
  have hpiK : (K : ℝ) * Real.log 2 / Real.log (K : ℝ) ≤ (Nat.primeCounting K : ℝ) :=
    Chebyshev.pi_ge_of_four_le hK4
  have hsub_primes : (Nat.primesLE K \ Nat.primesLE (A - 1)) ⊆ S := by
    intro p hp
    rw [Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE] at hp
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨?_, by omega⟩, hp.1.2⟩
    by_contra hlt
    exact hp.2 ⟨by omega, hp.1.2⟩
  have hS_card_ge : Nat.primeCounting K - Nat.primeCounting (A - 1) ≤ S.card := by
    have h1 : (Nat.primesLE K).card - (Nat.primesLE (A - 1)).card ≤
        (Nat.primesLE K \ Nat.primesLE (A - 1)).card := Finset.le_card_sdiff _ _
    rw [Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting] at h1
    exact h1.trans (Finset.card_le_card hsub_primes)
  have hS_real : (K : ℝ) * Real.log 2 / Real.log (K : ℝ) - (Nat.primeCounting (A - 1) : ℝ) ≤
      (S.card : ℝ) := by
    have hle_real : (Nat.primeCounting K : ℝ) - (Nat.primeCounting (A - 1) : ℝ) ≤
        (S.card : ℝ) := by
      have hcast : ((Nat.primeCounting K - Nat.primeCounting (A - 1) : ℕ) : ℝ) ≤ (S.card : ℝ) := by
        exact_mod_cast hS_card_ge
      by_cases hcmp : Nat.primeCounting (A - 1) ≤ Nat.primeCounting K
      · rwa [Nat.cast_sub hcmp] at hcast
      · have hzero : (Nat.primeCounting K : ℝ) - (Nat.primeCounting (A - 1) : ℝ) ≤ 0 :=
          sub_nonpos.mpr (by exact_mod_cast (not_le.mp hcmp).le)
        exact hzero.trans (Nat.cast_nonneg S.card)
    linarith
  have hhalf : (K : ℝ) * Real.log 2 / (2 * Real.log (K : ℝ)) ≤ (S.card : ℝ) := by
    have hbound := hK₁ K hK_ge1
    have h1 : Real.log 2 * (K : ℝ) / Real.log (K : ℝ) =
        (K : ℝ) * Real.log 2 / Real.log (K : ℝ) := by ring
    rw [h1] at hbound
    have h2 : 0 ≤ (A : ℝ) + 1 := by positivity
    have hdiv2 : (K : ℝ) * Real.log 2 / (2 * Real.log (K : ℝ)) =
        ((K : ℝ) * Real.log 2 / Real.log (K : ℝ)) / 2 := by ring
    linarith
  have hJ_real : (S.card : ℝ) ≤ (J : ℝ) * (step : ℝ) := by exact_mod_cast hJcard
  have hc_le_J : c * (K : ℝ) / Real.log (K : ℝ) ≤ (J : ℝ) := by
    have hstep_pos : (0 : ℝ) < step := by exact_mod_cast hstep
    refine le_of_mul_le_mul_right ?_ hstep_pos
    have hgoal : c * (K : ℝ) / Real.log (K : ℝ) * (step : ℝ) =
        (K : ℝ) * Real.log 2 / (2 * Real.log (K : ℝ)) := by
      dsimp only [c]
      field_simp [hstep_pos.ne']
    rw [hgoal]
    exact hhalf.trans hJ_real
  refine ⟨J, m, hc_le_J, ?_, ?_, ?_, ?_⟩
  · intro hJpos
    have hmem0 := (Finset.mem_filter.mp (hm_mem 0 hJpos).1).1
    rw [Finset.mem_Icc] at hmem0
    exact (le_max_right 2 (init + L)).trans hmem0.1
  · intro j hj
    have hst := hm_step j hj
    dsimp only [step] at hst
    omega
  · intro j hj
    exact (hm_mem j hj).2
  · intro j hj
    exact (Finset.mem_Icc.mp (Finset.mem_filter.mp (hm_mem j hj).1).1).2

private lemma exists_distinctPrimeProduct_pos (r : ℕ) :
    ∃ M : ℕ, 0 < M ∧ IsDistinctPrimeProduct r M := by
  induction r with
  | zero => exact ⟨1, Nat.zero_lt_one, isDistinctPrimeProduct_zero_iff.mpr rfl⟩
  | succ r ih =>
    obtain ⟨M, hM_pos, hM⟩ := ih
    obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (M + 1)
    have hndvd : ¬ p ∣ M := Nat.not_dvd_of_pos_of_lt hM_pos (by omega)
    exact ⟨M * p, Nat.mul_pos hM_pos hp.pos, isDistinctPrimeProduct_mul_prime hM hp hndvd⟩

/-- **Linear-in-`K/log K` lower bound on `(n + L)`-spaced products of `k ≥ 1` distinct primes in
`[init + L, init + K]`.** Obtained by multiplying a fixed `k - 1`-prime squarefree integer `M` by
primes `p` exceeding `M`. -/
theorem exists_spaced_targets_distinctPrimeProduct {k : ℕ} (hk : 1 ≤ k) (init n L : ℕ) :
    ∃ (c : ℝ) (K₀ : ℕ), 0 < c ∧ ∀ K ≥ K₀,
      ∃ (J : ℕ) (m : ℕ → ℕ),
        c * (K : ℝ) / Real.log (K : ℝ) ≤ (J : ℝ) ∧
        (0 < J → init + L ≤ m 0) ∧
        (∀ j, j + 1 < J → m j + n + L ≤ m (j + 1)) ∧
        (∀ j < J, IsDistinctPrimeProduct k (m j)) ∧
        (∀ j < J, m j ≤ init + K) := by
  obtain ⟨M, hM_pos, hM⟩ := exists_distinctPrimeProduct_pos (k - 1)
  have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel hk
  let step : ℕ := n + L + 1
  have hstep : 1 ≤ step := by omega
  let A : ℕ := max (M + 1) (init + L)
  have hev_large : ∀ᶠ K : ℕ in atTop,
      2 * ((Nat.primeCounting A : ℝ) + 1) ≤
        Real.log 2 * ((K / M : ℕ) : ℝ) / Real.log ((K / M : ℕ) : ℝ) := by
    have hdiv_tend : Tendsto (fun K : ℕ ↦ K / M) atTop atTop :=
      tendsto_atTop_atTop.mpr fun B ↦ ⟨B * M, fun K hK ↦ (Nat.le_div_iff_mul_le hM_pos).mpr hK⟩
    have hmul : Tendsto
        (fun K : ℕ ↦ Real.log 2 * (((K / M : ℕ) : ℝ) / Real.log ((K / M : ℕ) : ℝ)))
        atTop atTop :=
      (Tendsto.const_mul_atTop (Real.log_pos one_lt_two) tendsto_nat_div_log_atTop).comp hdiv_tend
    filter_upwards [(tendsto_atTop.mp hmul) (2 * ((Nat.primeCounting A : ℝ) + 1))] with K hK
    simpa [mul_div_assoc'] using hK
  rw [eventually_atTop] at hev_large
  obtain ⟨K₂, hK₂⟩ := hev_large
  let c : ℝ := Real.log 2 / (4 * (M : ℝ) * (step : ℝ))
  have hc_pos : 0 < c := by positivity
  let K₀ := max K₂ (max (8 * M) (M * (A + 1)))
  refine ⟨c, K₀, hc_pos, fun K hK ↦ ?_⟩
  have hK_ge2 : K₂ ≤ K := (le_max_left _ _).trans hK
  have hK_8M : 8 * M ≤ K := ((le_max_left _ _).trans (le_max_right K₂ _)).trans hK
  let K' := K / M
  have hK'_ge4 : 4 ≤ K' := (Nat.le_div_iff_mul_le hM_pos).mpr (by omega)
  have hK'_le_K : K' ≤ K := Nat.div_le_self K M
  have hK'_ge_half : (K : ℝ) / (2 * (M : ℝ)) ≤ (K' : ℝ) := by
    have hM_real : (0 : ℝ) < M := by exact_mod_cast hM_pos
    have hdiv : (K : ℝ) - (M : ℝ) ≤ (M : ℝ) * (K' : ℝ) := by
      have hdm : M * K' + K % M = K := Nat.div_add_mod K M
      have hmod : K % M < M := Nat.mod_lt K hM_pos
      have h1 : K ≤ M * K' + M := by omega
      have h2 : (K : ℝ) ≤ (M : ℝ) * (K' : ℝ) + (M : ℝ) := by exact_mod_cast h1
      linarith
    have hhalf_M : (M : ℝ) ≤ (K : ℝ) / 2 := by
      have h2M : 2 * M ≤ K := by omega
      have h2M' : (2 : ℝ) * M ≤ K := by exact_mod_cast h2M
      linarith
    have hhalf_le : (K : ℝ) / 2 ≤ (M : ℝ) * (K' : ℝ) := by linarith
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * M)]
    linarith
  let P_cand : Finset ℕ := (Finset.Icc (A + 1) K').filter Nat.Prime
  let S : Finset ℕ := P_cand.image (fun p ↦ M * p)
  have hS_P : ∀ x ∈ S, IsDistinctPrimeProduct k x := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
    rw [Finset.mem_filter, Finset.mem_Icc] at hp
    have hndvd : ¬ p ∣ M := Nat.not_dvd_of_pos_of_lt hM_pos (by
      have hMp : M + 1 ≤ A := le_max_left _ _
      omega)
    simpa [hk_eq] using isDistinctPrimeProduct_mul_prime hM hp.2 hndvd
  obtain ⟨J, m, hJcard, hm_mem, hm_step⟩ := exists_spaced_subset_exact S step hstep hS_P
  have hinj : Function.Injective (fun p : ℕ ↦ M * p) :=
    fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left hM_pos h
  have hScard : S.card = P_cand.card := Finset.card_image_of_injective P_cand hinj
  have hsub_p : (Nat.primesLE K' \ Nat.primesLE A) ⊆ P_cand := by
    intro p hp
    rw [Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE] at hp
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨?_, hp.1.1⟩, hp.1.2⟩
    by_contra hle
    exact hp.2 ⟨by omega, hp.1.2⟩
  have hPcard_ge : Nat.primeCounting K' - Nat.primeCounting A ≤ P_cand.card := by
    have h1 : (Nat.primesLE K').card - (Nat.primesLE A).card ≤
        (Nat.primesLE K' \ Nat.primesLE A).card := Finset.le_card_sdiff _ _
    rw [Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting] at h1
    exact h1.trans (Finset.card_le_card hsub_p)
  have hpiK' : (K' : ℝ) * Real.log 2 / Real.log (K' : ℝ) ≤ (Nat.primeCounting K' : ℝ) :=
    Chebyshev.pi_ge_of_four_le hK'_ge4
  have hP_real : (K' : ℝ) * Real.log 2 / (2 * Real.log (K' : ℝ)) ≤ (P_cand.card : ℝ) := by
    have hcast : ((Nat.primeCounting K' - Nat.primeCounting A : ℕ) : ℝ) ≤ (P_cand.card : ℝ) := by
      exact_mod_cast hPcard_ge
    have hle_real : (Nat.primeCounting K' : ℝ) - (Nat.primeCounting A : ℝ) ≤
        (P_cand.card : ℝ) := by
      by_cases hcmp : Nat.primeCounting A ≤ Nat.primeCounting K'
      · rwa [Nat.cast_sub hcmp] at hcast
      · have hz : (Nat.primeCounting K' : ℝ) - (Nat.primeCounting A : ℝ) ≤ 0 :=
          sub_nonpos.mpr (by exact_mod_cast (not_le.mp hcmp).le)
        exact hz.trans (Nat.cast_nonneg P_cand.card)
    have hbound := hK₂ K hK_ge2
    have h1 : Real.log 2 * (K' : ℝ) / Real.log (K' : ℝ) =
        (K' : ℝ) * Real.log 2 / Real.log (K' : ℝ) := by ring
    rw [h1] at hbound
    have hdiv2 : (K' : ℝ) * Real.log 2 / (2 * Real.log (K' : ℝ)) =
        ((K' : ℝ) * Real.log 2 / Real.log (K' : ℝ)) / 2 := by ring
    linarith
  have hlog_le : Real.log (K' : ℝ) ≤ Real.log (K : ℝ) := by
    have hK'_pos : (0 : ℝ) < K' := by exact_mod_cast (show 0 < K' by omega)
    exact Real.log_le_log hK'_pos (by exact_mod_cast hK'_le_K)
  have hlogK'_pos : 0 < Real.log (K' : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < K' by omega))
  have hlower_S : c * (K : ℝ) / Real.log (K : ℝ) * (step : ℝ) ≤ (S.card : ℝ) := by
    have hstep_pos : (0 : ℝ) < step := by exact_mod_cast hstep
    have hM_real : (0 : ℝ) < M := by exact_mod_cast hM_pos
    have hc_eq : c * (K : ℝ) / Real.log (K : ℝ) * (step : ℝ) =
        ((K : ℝ) / (2 * (M : ℝ))) * Real.log 2 / (2 * Real.log (K : ℝ)) := by
      dsimp only [c]
      field_simp [hstep_pos.ne', hM_real.ne']
      ring
    rw [hc_eq, hScard]
    calc
      ((K : ℝ) / (2 * (M : ℝ))) * Real.log 2 / (2 * Real.log (K : ℝ))
          ≤ (K' : ℝ) * Real.log 2 / (2 * Real.log (K : ℝ)) := by gcongr
      _ ≤ (K' : ℝ) * Real.log 2 / (2 * Real.log (K' : ℝ)) := by gcongr
      _ ≤ (P_cand.card : ℝ) := hP_real
  have hJ_real : (S.card : ℝ) ≤ (J : ℝ) * (step : ℝ) := by exact_mod_cast hJcard
  have hc_le_J : c * (K : ℝ) / Real.log (K : ℝ) ≤ (J : ℝ) := by
    have hstep_pos : (0 : ℝ) < step := by exact_mod_cast hstep
    exact le_of_mul_le_mul_right (hlower_S.trans hJ_real) hstep_pos
  refine ⟨J, m, hc_le_J, ?_, ?_, ?_, ?_⟩
  · intro hJpos
    rcases Finset.mem_image.mp (hm_mem 0 hJpos).1 with ⟨p, hp, hmp⟩
    rw [Finset.mem_filter, Finset.mem_Icc] at hp
    have hMp : A + 1 ≤ p := hp.1.1
    have hA_ge : init + L ≤ A := le_max_right _ _
    have h1 : init + L ≤ p := by omega
    have h2 : p ≤ M * p := Nat.le_mul_of_pos_left p hM_pos
    omega
  · intro j hj
    have hst := hm_step j hj
    dsimp only [step] at hst
    omega
  · intro j hj
    exact (hm_mem j hj).2
  · intro j hj
    rcases Finset.mem_image.mp (hm_mem j hj).1 with ⟨p, hp, hmp⟩
    rw [Finset.mem_filter, Finset.mem_Icc] at hp
    have hle : M * p ≤ M * K' := Nat.mul_le_mul_left M hp.1.2
    have hMK : M * K' ≤ K := Nat.mul_div_le K M
    omega

/-- **Square-root lower bound on `(n + L)`-spaced perfect squares in `[init + L, init + K]`.** -/
theorem exists_spaced_targets_isSquare (init n L : ℕ) :
    ∃ (c : ℝ) (K₀ : ℕ), 0 < c ∧ ∀ K ≥ K₀,
      ∃ (J : ℕ) (m : ℕ → ℕ),
        c * Real.sqrt (K : ℝ) ≤ (J : ℝ) ∧
        (0 < J → init + L ≤ m 0) ∧
        (∀ j, j + 1 < J → m j + n + L ≤ m (j + 1)) ∧
        (∀ j < J, IsSquare (m j)) ∧
        (∀ j < J, m j ≤ init + K) := by
  let step : ℕ := n + L + 1
  have hstep : 1 ≤ step := by omega
  let r₀ : ℕ := Nat.sqrt (init + L) + 1
  let c : ℝ := 1 / (2 * (step : ℝ))
  have hc_pos : 0 < c := by positivity
  let K₀ : ℕ := (4 * r₀) ^ 2 + 16
  refine ⟨c, K₀, hc_pos, fun K hK ↦ ?_⟩
  let R : ℕ := Nat.sqrt K
  have hR_ge : 2 * r₀ ≤ R := by
    refine Nat.le_sqrt.mpr ?_
    have hsq1 : (4 * r₀) ^ 2 ≤ K := by omega
    calc
      2 * r₀ * (2 * r₀) = 4 * r₀ * r₀ := by ring
      _ ≤ 16 * r₀ * r₀ := by nlinarith
      _ = (4 * r₀) ^ 2 := by ring
      _ ≤ K := hsq1
  let S : Finset ℕ := (Finset.Icc r₀ R).image (fun r ↦ r * r)
  have hS_P : ∀ x ∈ S, IsSquare x := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
    exact IsSquare.mul_self r
  obtain ⟨J, m, hJcard, hm_mem, hm_step⟩ := exists_spaced_subset_exact S step hstep hS_P
  have hinj : Function.Injective (fun r : ℕ ↦ r * r) := fun _ _ h ↦ Nat.mul_self_inj.mp h
  have hScard : S.card = (Finset.Icc r₀ R).card := Finset.card_image_of_injective _ hinj
  have hIcc_card : (Finset.Icc r₀ R).card = R + 1 - r₀ := Nat.card_Icc r₀ R
  have hsqrt_le : Real.sqrt (K : ℝ) ≤ (R : ℝ) + 1 := by
    have hK_lt : K < (R + 1) * (R + 1) := Nat.lt_succ_sqrt K
    have hK_lt_r : (K : ℝ) < ((R : ℝ) + 1) ^ 2 := by
      have hcast : (K : ℝ) < ((R + 1) * (R + 1) : ℕ) := by exact_mod_cast hK_lt
      push_cast at hcast
      nlinarith
    exact (Real.sqrt_lt' (by positivity)).mpr hK_lt_r |>.le
  have hS_real : Real.sqrt (K : ℝ) / 2 ≤ (S.card : ℝ) := by
    have hR_half : (R + 1 : ℝ) / 2 ≤ ((R + 1 - r₀ : ℕ) : ℝ) := by
      have hle : r₀ ≤ R + 1 := by omega
      have hcast : ((R + 1 - r₀ : ℕ) : ℝ) = (R : ℝ) + 1 - (r₀ : ℝ) := by
        rw [Nat.cast_sub hle]; push_cast; ring
      rw [hcast]
      have h2r : 2 * (r₀ : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge
      linarith
    calc
      Real.sqrt (K : ℝ) / 2 ≤ ((R : ℝ) + 1) / 2 := by linarith
      _ ≤ ((R + 1 - r₀ : ℕ) : ℝ) := hR_half
      _ = (S.card : ℝ) := by rw [hScard, hIcc_card]
  have hJ_real : (S.card : ℝ) ≤ (J : ℝ) * (step : ℝ) := by exact_mod_cast hJcard
  have hc_le_J : c * Real.sqrt (K : ℝ) ≤ (J : ℝ) := by
    have hstep_pos : (0 : ℝ) < step := by exact_mod_cast hstep
    rw [← mul_le_mul_iff_of_pos_right hstep_pos]
    have hc_eq : c * Real.sqrt (K : ℝ) * (step : ℝ) = Real.sqrt (K : ℝ) / 2 := by
      dsimp only [c]
      field_simp [hstep_pos.ne']
    rw [hc_eq]
    exact hS_real.trans hJ_real
  refine ⟨J, m, hc_le_J, ?_, ?_, ?_, ?_⟩
  · intro hJpos
    rcases Finset.mem_image.mp (hm_mem 0 hJpos).1 with ⟨r, hr, hmr⟩
    rw [Finset.mem_Icc] at hr
    have hinit_lt : init + L < r₀ * r₀ := Nat.lt_succ_sqrt (init + L)
    have hr0_le : r₀ * r₀ ≤ r * r := Nat.mul_le_mul hr.1 hr.1
    omega
  · intro j hj
    have hst := hm_step j hj
    dsimp only [step] at hst
    omega
  · intro j hj
    exact (hm_mem j hj).2
  · intro j hj
    rcases Finset.mem_image.mp (hm_mem j hj).1 with ⟨r, hr, hmr⟩
    rw [Finset.mem_Icc] at hr
    have hr_sq : r * r ≤ R * R := Nat.mul_le_mul hr.2 hr.2
    have hR_sq : R * R ≤ K := Nat.sqrt_le K
    omega

end SpacedTargetExtraction

section SuperPolyAndSummable

private lemma tendsto_pow_mul_exp_neg_div_log {p : ℕ} {c : ℝ} (hc : 0 < c) :
    Tendsto (fun K : ℕ ↦ ((K + 1 : ℕ) : ℝ) ^ p * Real.exp (-c * (K : ℝ) / Real.log (K : ℝ)))
      atTop (𝓝 0) := by
  have hev_bound : ∀ᶠ K : ℕ in atTop,
      ((K + 1 : ℕ) : ℝ) ^ p * Real.exp (-c * (K : ℝ) / Real.log (K : ℝ)) ≤
        (2 : ℝ) ^ p * (K : ℝ) ^ p * Real.exp (-c * (K : ℝ) ^ (1 / 2 : ℝ)) := by
    filter_upwards [nat_sqrt_div_log_eventually,
      tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1 : ℝ))] with K hsqrt_le hK1
    have hK_pos : (0 : ℝ) < K := zero_lt_one.trans hK1
    have hexp : Real.exp (-c * (K : ℝ) / Real.log (K : ℝ)) ≤
        Real.exp (-c * (K : ℝ) ^ (1 / 2 : ℝ)) := by
      rw [Real.exp_le_exp, show -c * (K : ℝ) / Real.log (K : ℝ) =
        -c * ((K : ℝ) / Real.log (K : ℝ)) by ring]
      exact mul_le_mul_of_nonpos_left hsqrt_le (by linarith)
    have hpow : ((K + 1 : ℕ) : ℝ) ^ p ≤ (2 : ℝ) ^ p * (K : ℝ) ^ p := by
      have hadd : ((K + 1 : ℕ) : ℝ) ≤ 2 * (K : ℝ) := by push_cast; linarith
      calc
        ((K + 1 : ℕ) : ℝ) ^ p ≤ (2 * (K : ℝ)) ^ p := pow_le_pow_left₀ (by positivity) hadd p
        _ = (2 : ℝ) ^ p * (K : ℝ) ^ p := mul_pow _ _ _
    exact mul_le_mul hpow hexp (Real.exp_pos _).le (by positivity)
  have htend_rhs : Tendsto (fun K : ℕ ↦ (2 : ℝ) ^ p * (K : ℝ) ^ p *
      Real.exp (-c * (K : ℝ) ^ (1 / 2 : ℝ))) atTop (𝓝 0) := by
    have hu : Tendsto (fun K : ℕ ↦ (K : ℝ) ^ (1 / 2 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
    have hbase := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 * (p : ℝ)) c hc).comp hu
    have hlim := hbase.const_mul ((2 : ℝ) ^ p)
    rw [mul_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (0 : ℝ))]
      with K hK_pos
    dsimp only [Function.comp_def]
    have hpow_eq : ((K : ℝ) ^ (1 / 2 : ℝ)) ^ (2 * (p : ℝ)) = (K : ℝ) ^ p := by
      rw [← Real.rpow_mul hK_pos.le]
      have hmul : (1 / 2 : ℝ) * (2 * (p : ℝ)) = (p : ℝ) := by ring
      rw [hmul, Real.rpow_natCast]
    rw [hpow_eq]
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs ?_ hev_bound
  exact Eventually.of_forall fun _ ↦ by positivity

private lemma tendsto_pow_mul_exp_neg_sqrt {p : ℕ} {c : ℝ} (hc : 0 < c) :
    Tendsto (fun K : ℕ ↦ ((K + 1 : ℕ) : ℝ) ^ p * Real.exp (-c * Real.sqrt (K : ℝ)))
      atTop (𝓝 0) := by
  have hev_bound : ∀ᶠ K : ℕ in atTop,
      ((K + 1 : ℕ) : ℝ) ^ p * Real.exp (-c * Real.sqrt (K : ℝ)) ≤
        (2 : ℝ) ^ p * (K : ℝ) ^ p * Real.exp (-c * (K : ℝ) ^ (1 / 2 : ℝ)) := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1 : ℝ))]
      with K hK1
    have hpow : ((K + 1 : ℕ) : ℝ) ^ p ≤ (2 : ℝ) ^ p * (K : ℝ) ^ p := by
      have hadd : ((K + 1 : ℕ) : ℝ) ≤ 2 * (K : ℝ) := by push_cast; linarith
      calc
        ((K + 1 : ℕ) : ℝ) ^ p ≤ (2 * (K : ℝ)) ^ p := pow_le_pow_left₀ (by positivity) hadd p
        _ = (2 : ℝ) ^ p * (K : ℝ) ^ p := mul_pow _ _ _
    rw [Real.sqrt_eq_rpow]
    exact mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
  have htend_rhs : Tendsto (fun K : ℕ ↦ (2 : ℝ) ^ p * (K : ℝ) ^ p *
      Real.exp (-c * (K : ℝ) ^ (1 / 2 : ℝ))) atTop (𝓝 0) := by
    have hu : Tendsto (fun K : ℕ ↦ (K : ℝ) ^ (1 / 2 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
    have hbase := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 * (p : ℝ)) c hc).comp hu
    have hlim := hbase.const_mul ((2 : ℝ) ^ p)
    rw [mul_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (0 : ℝ))]
      with K hK_pos
    dsimp only [Function.comp_def]
    have hpow_eq : ((K : ℝ) ^ (1 / 2 : ℝ)) ^ (2 * (p : ℝ)) = (K : ℝ) ^ p := by
      rw [← Real.rpow_mul hK_pos.le]
      have hmul : (1 / 2 : ℝ) * (2 * (p : ℝ)) = (p : ℝ) := by ring
      rw [hmul, Real.rpow_natCast]
    rw [hpow_eq]
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs ?_ hev_bound
  exact Eventually.of_forall fun _ ↦ by positivity

private lemma roundSurviveProb_le_exp_of_targets {w : PMF ℕ} {n L : ℕ} {δ : ℝ}
    (hw0 : w 0 = 0) (hw_le : ∀ i, w i ≠ 0 → i ≤ n)
    (hL : 1 ≤ L) (hδ_pos : 0 < δ) (hδ_lt : δ < 1)
    (hhit : ∀ (x y : ℕ), x + L ≤ y → δ ≤ (diceWalkLaw w x).real {ω | ∃ k, ω k = y})
    {init K J : ℕ} {P : ℕ → Prop} (m : ℕ → ℕ)
    (hm_init : 0 < J → init + L ≤ m 0)
    (hm_step : ∀ j, j + 1 < J → m j + n + L ≤ m (j + 1))
    (hm_P : ∀ j < J, P (m j))
    (hm_le : ∀ j < J, m j ≤ init + K)
    {b : ℝ} (hb_le : b ≤ (J : ℝ)) :
    roundSurviveProb w init P (K + 1) ≤ Real.exp (-δ * b) := by
  have h1mδ : 1 - δ ≤ Real.exp (-δ) := by
    have h := Real.add_one_le_exp (-δ)
    linarith
  have hpow : (1 - δ) ^ J ≤ Real.exp (-δ * (J : ℝ)) := by
    calc
      (1 - δ) ^ J ≤ (Real.exp (-δ)) ^ J := pow_le_pow_left₀ (by linarith) h1mδ J
      _ = Real.exp ((J : ℝ) * (-δ)) := (Real.exp_nat_mul (-δ) J).symm
      _ = Real.exp (-δ * (J : ℝ)) := by ring_nf
  have hexp_le : Real.exp (-δ * (J : ℝ)) ≤ Real.exp (-δ * b) := by
    rw [Real.exp_le_exp]
    nlinarith
  cases J with
  | zero =>
    have hsurv : roundSurviveProb w init P (K + 1) ≤ 1 := by
      rw [roundSurviveProb_def]
      exact measureReal_mono (Set.subset_univ _) |>.trans_eq probReal_univ
    have hb0 : b ≤ 0 := by simpa using hb_le
    have h1 : 1 ≤ Real.exp (-δ * b) := Real.one_le_exp (by nlinarith)
    exact hsurv.trans h1
  | succ J' =>
    have hJ : 0 < J' + 1 := Nat.succ_pos J'
    have hne : NeZero (J' + 1) := ⟨Nat.succ_ne_zero J'⟩
    let mfin : Fin (J' + 1) → ℕ := fun j ↦ m j.1
    have hbound := roundSurviveProb_le_pow_of_spaced hw0 hw_le hL hδ_lt hhit mfin
      (fun j ↦ hm_P j.1 j.isLt) (hm_init hJ) (fun j hj ↦ hm_step j.1 hj) (fun j ↦ hm_le j.1 j.isLt)
    exact hbound.trans (hpow.trans hexp_le)

/-- **Super-polynomial survival tail decay for hitting primes.** For any aperiodic bounded-step die
and any exponent `p : ℕ`, `((K + 1 : ℝ) ^ p) * roundSurviveProb w init Nat.Prime (K + 1) → 0`. -/
theorem tendsto_pow_mul_roundSurviveProb_prime {w : PMF ℕ} {n : ℕ}
    (hw0 : w 0 = 0) (hw_le : ∀ i, w i ≠ 0 → i ≤ n)
    (hgcd : Nat.setGcd w.support = 1) (init p : ℕ) :
    Tendsto (fun K : ℕ ↦ ((K + 1 : ℕ) : ℝ) ^ p * roundSurviveProb w init Nat.Prime (K + 1))
      atTop (𝓝 0) := by
  obtain ⟨L, δ, hL, hδ_pos, hδ_lt, hhit⟩ := exists_pos_hit_singleton_ge hw0 hw_le hgcd
  obtain ⟨c, K₀, hc_pos, htargets⟩ := exists_spaced_targets_prime init n L
  have hev : ∀ᶠ K : ℕ in atTop,
      ((K + 1 : ℕ) : ℝ) ^ p * roundSurviveProb w init Nat.Prime (K + 1) ≤
        ((K + 1 : ℕ) : ℝ) ^ p * Real.exp (-(δ * c) * (K : ℝ) / Real.log (K : ℝ)) := by
    filter_upwards [eventually_ge_atTop K₀] with K hK
    obtain ⟨J, m, hb, hm0, hm_step, hm_P, hm_le⟩ := htargets K hK
    have hsurv := roundSurviveProb_le_exp_of_targets hw0 hw_le hL hδ_pos hδ_lt hhit m
      hm0 hm_step hm_P hm_le hb
    have hexp_eq : -δ * (c * (K : ℝ) / Real.log (K : ℝ)) =
        -(δ * c) * (K : ℝ) / Real.log (K : ℝ) := by ring
    rw [hexp_eq] at hsurv
    exact mul_le_mul_of_nonneg_left hsurv (by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_pow_mul_exp_neg_div_log (mul_pos hδ_pos hc_pos)) ?_ hev
  refine Eventually.of_forall fun K ↦ ?_
  rw [roundSurviveProb_def]
  exact mul_nonneg (by positivity) measureReal_nonneg

/-- **Super-polynomial survival tail decay for hitting products of `k ≥ 1` distinct primes.** -/
theorem tendsto_pow_mul_roundSurviveProb_distinctPrimeProduct {w : PMF ℕ} {n k : ℕ}
    (hk : 1 ≤ k) (hw0 : w 0 = 0) (hw_le : ∀ i, w i ≠ 0 → i ≤ n)
    (hgcd : Nat.setGcd w.support = 1) (init p : ℕ) :
    Tendsto
      (fun K : ℕ ↦ ((K + 1 : ℕ) : ℝ) ^ p *
        roundSurviveProb w init (IsDistinctPrimeProduct k) (K + 1))
      atTop (𝓝 0) := by
  obtain ⟨L, δ, hL, hδ_pos, hδ_lt, hhit⟩ := exists_pos_hit_singleton_ge hw0 hw_le hgcd
  obtain ⟨c, K₀, hc_pos, htargets⟩ := exists_spaced_targets_distinctPrimeProduct hk init n L
  have hev : ∀ᶠ K : ℕ in atTop,
      ((K + 1 : ℕ) : ℝ) ^ p *
          roundSurviveProb w init (IsDistinctPrimeProduct k) (K + 1) ≤
        ((K + 1 : ℕ) : ℝ) ^ p * Real.exp (-(δ * c) * (K : ℝ) / Real.log (K : ℝ)) := by
    filter_upwards [eventually_ge_atTop K₀] with K hK
    obtain ⟨J, m, hb, hm0, hm_step, hm_P, hm_le⟩ := htargets K hK
    have hsurv := roundSurviveProb_le_exp_of_targets hw0 hw_le hL hδ_pos hδ_lt hhit m
      hm0 hm_step hm_P hm_le hb
    have hexp_eq : -δ * (c * (K : ℝ) / Real.log (K : ℝ)) =
        -(δ * c) * (K : ℝ) / Real.log (K : ℝ) := by ring
    rw [hexp_eq] at hsurv
    exact mul_le_mul_of_nonneg_left hsurv (by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_pow_mul_exp_neg_div_log (mul_pos hδ_pos hc_pos)) ?_ hev
  refine Eventually.of_forall fun K ↦ ?_
  rw [roundSurviveProb_def]
  exact mul_nonneg (by positivity) measureReal_nonneg

/-- **Super-polynomial survival tail decay for hitting perfect squares.** -/
theorem tendsto_pow_mul_roundSurviveProb_isSquare {w : PMF ℕ} {n : ℕ}
    (hw0 : w 0 = 0) (hw_le : ∀ i, w i ≠ 0 → i ≤ n)
    (hgcd : Nat.setGcd w.support = 1) (init p : ℕ) :
    Tendsto (fun K : ℕ ↦ ((K + 1 : ℕ) : ℝ) ^ p * roundSurviveProb w init IsSquare (K + 1))
      atTop (𝓝 0) := by
  obtain ⟨L, δ, hL, hδ_pos, hδ_lt, hhit⟩ := exists_pos_hit_singleton_ge hw0 hw_le hgcd
  obtain ⟨c, K₀, hc_pos, htargets⟩ := exists_spaced_targets_isSquare init n L
  have hev : ∀ᶠ K : ℕ in atTop,
      ((K + 1 : ℕ) : ℝ) ^ p * roundSurviveProb w init IsSquare (K + 1) ≤
        ((K + 1 : ℕ) : ℝ) ^ p * Real.exp (-(δ * c) * Real.sqrt (K : ℝ)) := by
    filter_upwards [eventually_ge_atTop K₀] with K hK
    obtain ⟨J, m, hb, hm0, hm_step, hm_P, hm_le⟩ := htargets K hK
    have hsurv := roundSurviveProb_le_exp_of_targets hw0 hw_le hL hδ_pos hδ_lt hhit m
      hm0 hm_step hm_P hm_le hb
    have hexp_eq : -δ * (c * Real.sqrt (K : ℝ)) = -(δ * c) * Real.sqrt (K : ℝ) := by ring
    rw [hexp_eq] at hsurv
    exact mul_le_mul_of_nonneg_left hsurv (by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_pow_mul_exp_neg_sqrt (mul_pos hδ_pos hc_pos)) ?_ hev
  refine Eventually.of_forall fun K ↦ ?_
  rw [roundSurviveProb_def]
  exact mul_nonneg (by positivity) measureReal_nonneg

/-- Super-polynomial tail decay implies summability of `((K + 1) : ℝ) ^ p * roundSurviveProb`
for every exponent `p : ℕ`. -/
theorem summable_pow_mul_roundSurviveProb_of_superPoly (w : PMF ℕ) (init : ℕ) (P : ℕ → Prop)
    (htend : ∀ q : ℕ,
      Tendsto (fun K : ℕ ↦ ((K + 1 : ℕ) : ℝ) ^ q * roundSurviveProb w init P (K + 1))
        atTop (𝓝 0))
    (p : ℕ) :
    Summable (fun K : ℕ ↦ ((K + 1 : ℕ) : ℝ) ^ p * roundSurviveProb w init P (K + 1)) := by
  have hev := (tendsto_order.mp (htend (p + 2))).2 1 zero_lt_one
  have hp_summ : Summable (fun K : ℕ ↦ (1 : ℝ) / ((K + 1 : ℕ) : ℝ) ^ 2) := by
    have h0 : Summable (fun K : ℕ ↦ (1 : ℝ) / (K : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)
    have hshift := (summable_nat_add_iff 1).mpr h0
    simpa [Nat.cast_add] using hshift
  refine Summable.of_norm_bounded_eventually hp_summ ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hev] with K hK
  have hsurv_nn : 0 ≤ roundSurviveProb w init P (K + 1) := by
    rw [roundSurviveProb_def]; exact measureReal_nonneg
  have hterm_nn : 0 ≤ ((K + 1 : ℕ) : ℝ) ^ p * roundSurviveProb w init P (K + 1) :=
    mul_nonneg (by positivity) hsurv_nn
  rw [Real.norm_of_nonneg hterm_nn]
  have hK1_pos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
  rw [le_div_iff₀ (pow_pos hK1_pos 2)]
  calc
    ((K + 1 : ℕ) : ℝ) ^ p * roundSurviveProb w init P (K + 1) * ((K + 1 : ℕ) : ℝ) ^ 2
        = ((K + 1 : ℕ) : ℝ) ^ (p + 2) * roundSurviveProb w init P (K + 1) := by
          rw [pow_add]; ring
    _ ≤ 1 := hK.le

/-- Summability of `((K + 1) : ℝ) ^ p * roundSurviveProb w init Nat.Prime (K + 1)` for all `p`. -/
theorem summable_pow_mul_roundSurviveProb_prime {w : PMF ℕ} {n : ℕ}
    (hw0 : w 0 = 0) (hw_le : ∀ i, w i ≠ 0 → i ≤ n)
    (hgcd : Nat.setGcd w.support = 1) (init p : ℕ) :
    Summable (fun K : ℕ ↦ ((K + 1 : ℕ) : ℝ) ^ p * roundSurviveProb w init Nat.Prime (K + 1)) :=
  summable_pow_mul_roundSurviveProb_of_superPoly w init Nat.Prime
    (tendsto_pow_mul_roundSurviveProb_prime hw0 hw_le hgcd init) p

/-- Summability of `((K + 1) : ℝ) ^ p * roundSurviveProb w init (IsDistinctPrimeProduct k) (K + 1)`
for all `p` and `k ≥ 1`. -/
theorem summable_pow_mul_roundSurviveProb_distinctPrimeProduct {w : PMF ℕ} {n k : ℕ}
    (hk : 1 ≤ k) (hw0 : w 0 = 0) (hw_le : ∀ i, w i ≠ 0 → i ≤ n)
    (hgcd : Nat.setGcd w.support = 1) (init p : ℕ) :
    Summable (fun K : ℕ ↦ ((K + 1 : ℕ) : ℝ) ^ p *
      roundSurviveProb w init (IsDistinctPrimeProduct k) (K + 1)) :=
  summable_pow_mul_roundSurviveProb_of_superPoly w init (IsDistinctPrimeProduct k)
    (tendsto_pow_mul_roundSurviveProb_distinctPrimeProduct hk hw0 hw_le hgcd init) p

/-- Summability of `((K + 1) : ℝ) ^ p * roundSurviveProb w init IsSquare (K + 1)` for all `p`. -/
theorem summable_pow_mul_roundSurviveProb_isSquare {w : PMF ℕ} {n : ℕ}
    (hw0 : w 0 = 0) (hw_le : ∀ i, w i ≠ 0 → i ≤ n)
    (hgcd : Nat.setGcd w.support = 1) (init p : ℕ) :
    Summable (fun K : ℕ ↦ ((K + 1 : ℕ) : ℝ) ^ p * roundSurviveProb w init IsSquare (K + 1)) :=
  summable_pow_mul_roundSurviveProb_of_superPoly w init IsSquare
    (tendsto_pow_mul_roundSurviveProb_isSquare hw0 hw_le hgcd init) p

end SuperPolyAndSummable

section FiniteOrderIntegrability

private lemma memLp_exitRoundVal_nat_of_summable (w : PMF ℕ) (init : ℕ) (P : ℕ → Prop)
    (hsumm : ∀ q : ℕ,
      Summable (fun K : ℕ ↦ ((K + 1 : ℕ) : ℝ) ^ q * roundSurviveProb w init P (K + 1)))
    (q : ℕ) :
    MemLp (fun ω ↦ (exitRoundVal P ω : ℝ)) (q : ℝ≥0∞) (diceWalkLaw w init) := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ (exitRoundVal P ω : ℝ)) (diceWalkLaw w init) :=
    (measurable_from_top.comp (measurable_exitRoundVal P)).aestronglyMeasurable
  rcases eq_or_ne q 0 with rfl | hq0
  · simp [memLp_zero_iff_aestronglyMeasurable, hmeas]
  have hq_ne_zero : (q : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hq0
  have hq_ne_top : (q : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top q
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hq_ne_zero hq_ne_top hmeas]
  have hsurv_zero : Tendsto (roundSurviveProb w init P) atTop (𝓝 0) := by
    have h0 := (hsumm 0).tendsto_atTop_zero
    have h0' : Tendsto (fun K : ℕ ↦ roundSurviveProb w init P (K + 1)) atTop (𝓝 0) := by
      simpa using h0
    exact (tendsto_add_atTop_iff_nat 1).mp h0'
  have hae_fin : ∀ᵐ ω ∂diceWalkLaw w init, hittingRound P ω ≠ ⊤ :=
    (ae_hittingRound_ne_top_iff_tendsto_roundSurviveProb w init P).mpr hsurv_zero
  let A : ℕ → Set (ℕ → ℕ) := fun k ↦ {ω | hittingRound P ω = ((k + 1 : ℕ) : WithTop ℕ)}
  let ℱ := MeasureTheory.Filtration.piLE (X := fun _ : ℕ ↦ ℕ)
  have hA_meas : ∀ k, MeasurableSet (A k) := fun k ↦
    ℱ.le (k + 1) _ ((isStoppingTime_hittingRound P).measurableSet_eq (k + 1))
  have hA_disj : Pairwise (Function.onFun Disjoint A) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro ω hi hj
    simp only [A, Set.mem_ofPred_eq] at hi hj
    have hcoe : ((i + 1 : ℕ) : WithTop ℕ) = ((j + 1 : ℕ) : WithTop ℕ) := hi.symm.trans hj
    have heq : i + 1 = j + 1 := WithTop.coe_injective hcoe
    exact hij (Nat.succ_injective heq)
  have hae_part : ∀ᵐ ω ∂diceWalkLaw w init, ω ∈ ⋃ k : ℕ, A k := by
    filter_upwards [hae_fin] with ω hfin
    have h1 := one_le_hittingRound P ω
    rcases WithTop.ne_top_iff_exists.mp hfin with ⟨k, hk⟩
    have hk1 : 1 ≤ k := WithTop.coe_le_coe.mp (hk.symm ▸ h1)
    refine Set.mem_iUnion.mpr ⟨k - 1, ?_⟩
    simp only [A, Set.mem_ofPred_eq, Nat.sub_add_cancel hk1]
    exact hk.symm
  have hsplit : ∫⁻ ω, ‖(exitRoundVal P ω : ℝ)‖ₑ ^ (q : ℝ≥0∞).toReal ∂diceWalkLaw w init =
      ∑' k : ℕ, ∫⁻ ω in A k, ‖(exitRoundVal P ω : ℝ)‖ₑ ^ (q : ℝ≥0∞).toReal ∂diceWalkLaw w init := by
    have hres := lintegral_iUnion (μ := diceWalkLaw w init) hA_meas hA_disj
      (f := fun ω ↦ ‖(exitRoundVal P ω : ℝ)‖ₑ ^ (q : ℝ≥0∞).toReal)
    rw [← hres, ← lintegral_indicator (MeasurableSet.iUnion hA_meas)]
    refine lintegral_congr_ae ?_
    filter_upwards [hae_part] with ω hω
    simp [Set.indicator_of_mem hω]
  rw [hsplit]
  have hterm : ∀ k : ℕ,
      (∫⁻ ω in A k, ‖(exitRoundVal P ω : ℝ)‖ₑ ^ (q : ℝ≥0∞).toReal ∂diceWalkLaw w init) =
        ENNReal.ofReal (((k + 1 : ℕ) : ℝ) ^ q *
          (diceWalkLaw w init).real {ω | hittingRound P ω = ((k + 1 : ℕ) : WithTop ℕ)}) := by
    intro k
    have hcongr : Set.EqOn (fun ω ↦ ‖(exitRoundVal P ω : ℝ)‖ₑ ^ (q : ℝ≥0∞).toReal)
        (fun _ ↦ ENNReal.ofReal (((k + 1 : ℕ) : ℝ) ^ q)) (A k) := by
      intro ω hω
      simp only [A, Set.mem_ofPred_eq] at hω
      dsimp only
      rw [exitRoundVal_eq_of_hittingRound_eq hω, ENNReal.toReal_natCast,
        Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Nat.cast_nonneg (k + 1 : ℕ)),
        ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.rpow_natCast]
    rw [setLIntegral_congr_fun (hA_meas k) hcongr, setLIntegral_const,
      ENNReal.ofReal_mul (pow_nonneg (Nat.cast_nonneg _) _),
      measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  simp_rw [hterm]
  have hbound_le : ∀ k : ℕ,
      ((k + 1 : ℕ) : ℝ) ^ q *
          (diceWalkLaw w init).real {ω | hittingRound P ω = ((k + 1 : ℕ) : WithTop ℕ)} ≤
        ((k + 1 : ℕ) : ℝ) ^ q * roundSurviveProb w init P (k + 1) := by
    intro k
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (Nat.cast_nonneg _) _)
    rw [roundSurviveProb_def]
    refine measureReal_mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact hω.symm.le
  have hsumm_hit : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ q *
      (diceWalkLaw w init).real {ω | hittingRound P ω = ((k + 1 : ℕ) : WithTop ℕ)}) :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (by positivity) measureReal_nonneg)
      hbound_le (hsumm q)
  calc
    (∑' k : ℕ, ENNReal.ofReal (((k + 1 : ℕ) : ℝ) ^ q *
        (diceWalkLaw w init).real {ω | hittingRound P ω = ((k + 1 : ℕ) : WithTop ℕ)}))
        = ENNReal.ofReal (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ q *
            (diceWalkLaw w init).real {ω | hittingRound P ω = ((k + 1 : ℕ) : WithTop ℕ)}) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ mul_nonneg (by positivity) measureReal_nonneg)
            hsumm_hit).symm
    _ < ∞ := ENNReal.ofReal_lt_top

/-- **Finite-order `L^p` integrability of `exitRoundVal`.** If `((K + 1) : ℝ) ^ q *
roundSurviveProb w init P (K + 1)` is summable for all `q : ℕ`, then `(exitRoundVal P · : ℝ)` lies
in `L^p(diceWalkLaw w init)` for every finite exponent `p ≠ ⊤`. -/
theorem memLp_exitRoundVal_of_summable (w : PMF ℕ) (init : ℕ) (P : ℕ → Prop)
    (hsumm : ∀ q : ℕ,
      Summable (fun K : ℕ ↦ ((K + 1 : ℕ) : ℝ) ^ q * roundSurviveProb w init P (K + 1)))
    {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun ω ↦ (exitRoundVal P ω : ℝ)) p (diceWalkLaw w init) := by
  obtain ⟨q, hq⟩ := exists_nat_gt (ENNReal.toReal p)
  have hp_le_q : p ≤ (q : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_toReal hp, ← ENNReal.ofReal_natCast q]
    exact ENNReal.ofReal_le_ofReal hq.le
  exact (memLp_exitRoundVal_nat_of_summable w init P hsumm q).mono_exponent hp_le_q

/-- **Finite-order `L^p` integrability of `exitLocation`.** Follows from `exitLocation P ω ≤
init + n * exitRoundVal P ω` a.e. under `diceWalkLaw`. -/
theorem memLp_exitLocation_of_summable {w : PMF ℕ} {n : ℕ}
    (hw0 : w 0 = 0) (hw_le : ∀ i, w i ≠ 0 → i ≤ n) (init : ℕ) (P : ℕ → Prop)
    (hsumm : ∀ q : ℕ,
      Summable (fun K : ℕ ↦ ((K + 1 : ℕ) : ℝ) ^ q * roundSurviveProb w init P (K + 1)))
    {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun ω ↦ (exitLocation P ω : ℝ)) p (diceWalkLaw w init) := by
  have hT := memLp_exitRoundVal_of_summable w init P hsumm hp
  have hconst : MemLp (fun _ : ℕ → ℕ ↦ (init : ℝ)) p (diceWalkLaw w init) := memLp_const _
  have hdom : MemLp (fun ω ↦ (init : ℝ) + (n : ℝ) * (exitRoundVal P ω : ℝ)) p
      (diceWalkLaw w init) := hconst.add (hT.const_mul (n : ℝ))
  have hmeas : AEStronglyMeasurable (fun ω ↦ (exitLocation P ω : ℝ)) (diceWalkLaw w init) :=
    (measurable_from_top.comp (measurable_exitLocation P)).aestronglyMeasurable
  refine hdom.of_le hmeas ?_
  filter_upwards [diceWalkLaw_ae_le_add_mul w init n hw0 hw_le] with ω hω
  have hloc_le : exitLocation P ω ≤ init + n * exitRoundVal P ω := by
    rw [exitLocation_def]
    exact (hω (exitRoundVal P ω)).2
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact_mod_cast hloc_le

/-- `exitRoundVal Nat.Prime` lies in `L^p(diceWalkLaw w init)` for all `p ≠ ∞`. -/
theorem memLp_exitRoundVal_prime {w : PMF ℕ} {n : ℕ}
    (hw0 : w 0 = 0) (hw_le : ∀ i, w i ≠ 0 → i ≤ n)
    (hgcd : Nat.setGcd w.support = 1) (init : ℕ) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun ω ↦ (exitRoundVal Nat.Prime ω : ℝ)) p (diceWalkLaw w init) :=
  memLp_exitRoundVal_of_summable w init Nat.Prime
    (summable_pow_mul_roundSurviveProb_prime hw0 hw_le hgcd init) hp

/-- `exitLocation Nat.Prime` lies in `L^p(diceWalkLaw w init)` for all `p ≠ ∞`. -/
theorem memLp_exitLocation_prime {w : PMF ℕ} {n : ℕ}
    (hw0 : w 0 = 0) (hw_le : ∀ i, w i ≠ 0 → i ≤ n)
    (hgcd : Nat.setGcd w.support = 1) (init : ℕ) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun ω ↦ (exitLocation Nat.Prime ω : ℝ)) p (diceWalkLaw w init) :=
  memLp_exitLocation_of_summable hw0 hw_le init Nat.Prime
    (summable_pow_mul_roundSurviveProb_prime hw0 hw_le hgcd init) hp

/-- `exitRoundVal (IsDistinctPrimeProduct k)` lies in `L^p` for all `p ≠ ∞` and `k ≥ 1`. -/
theorem memLp_exitRoundVal_distinctPrimeProduct {w : PMF ℕ} {n k : ℕ}
    (hk : 1 ≤ k) (hw0 : w 0 = 0) (hw_le : ∀ i, w i ≠ 0 → i ≤ n)
    (hgcd : Nat.setGcd w.support = 1) (init : ℕ) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun ω ↦ (exitRoundVal (IsDistinctPrimeProduct k) ω : ℝ)) p (diceWalkLaw w init) :=
  memLp_exitRoundVal_of_summable w init (IsDistinctPrimeProduct k)
    (summable_pow_mul_roundSurviveProb_distinctPrimeProduct hk hw0 hw_le hgcd init) hp

/-- `exitLocation (IsDistinctPrimeProduct k)` lies in `L^p` for all `p ≠ ∞` and `k ≥ 1`. -/
theorem memLp_exitLocation_distinctPrimeProduct {w : PMF ℕ} {n k : ℕ}
    (hk : 1 ≤ k) (hw0 : w 0 = 0) (hw_le : ∀ i, w i ≠ 0 → i ≤ n)
    (hgcd : Nat.setGcd w.support = 1) (init : ℕ) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun ω ↦ (exitLocation (IsDistinctPrimeProduct k) ω : ℝ)) p (diceWalkLaw w init) :=
  memLp_exitLocation_of_summable hw0 hw_le init (IsDistinctPrimeProduct k)
    (summable_pow_mul_roundSurviveProb_distinctPrimeProduct hk hw0 hw_le hgcd init) hp

/-- `exitRoundVal IsSquare` lies in `L^p` for all `p ≠ ∞`. -/
theorem memLp_exitRoundVal_isSquare {w : PMF ℕ} {n : ℕ}
    (hw0 : w 0 = 0) (hw_le : ∀ i, w i ≠ 0 → i ≤ n)
    (hgcd : Nat.setGcd w.support = 1) (init : ℕ) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun ω ↦ (exitRoundVal IsSquare ω : ℝ)) p (diceWalkLaw w init) :=
  memLp_exitRoundVal_of_summable w init IsSquare
    (summable_pow_mul_roundSurviveProb_isSquare hw0 hw_le hgcd init) hp

/-- `exitLocation IsSquare` lies in `L^p` for all `p ≠ ∞`. -/
theorem memLp_exitLocation_isSquare {w : PMF ℕ} {n : ℕ}
    (hw0 : w 0 = 0) (hw_le : ∀ i, w i ≠ 0 → i ≤ n)
    (hgcd : Nat.setGcd w.support = 1) (init : ℕ) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun ω ↦ (exitLocation IsSquare ω : ℝ)) p (diceWalkLaw w init) :=
  memLp_exitLocation_of_summable hw0 hw_le init IsSquare
    (summable_pow_mul_roundSurviveProb_isSquare hw0 hw_le hgcd init) hp

end FiniteOrderIntegrability

section AsymptoticQuantities

/-- Unconditional expected hitting duration $M_\infty = \mathbb{E}[T]$. -/
def exitMeanDuration (w : PMF ℕ) (init : ℕ) (P : ℕ → Prop) : ℝ :=
  ∫ ω, (exitRoundVal P ω : ℝ) ∂diceWalkLaw w init

/-- Defining equation of `exitMeanDuration`. -/
theorem exitMeanDuration_def (w : PMF ℕ) (init : ℕ) (P : ℕ → Prop) :
    exitMeanDuration w init P = ∫ ω, (exitRoundVal P ω : ℝ) ∂diceWalkLaw w init := rfl

/-- Unconditional expected exiting location $L_\infty = \mathbb{E}[X_T]$. -/
def exitMeanLocation (w : PMF ℕ) (init : ℕ) (P : ℕ → Prop) : ℝ :=
  ∫ ω, (exitLocation P ω : ℝ) ∂diceWalkLaw w init

/-- Defining equation of `exitMeanLocation`. -/
theorem exitMeanLocation_def (w : PMF ℕ) (init : ℕ) (P : ℕ → Prop) :
    exitMeanLocation w init P = ∫ ω, (exitLocation P ω : ℝ) ∂diceWalkLaw w init := rfl

/-- Unconditional variance of hitting duration $\mathrm{Var}(T)$. -/
def exitDurationVar (w : PMF ℕ) (init : ℕ) (P : ℕ → Prop) : ℝ :=
  Var[fun ω ↦ (exitRoundVal P ω : ℝ); diceWalkLaw w init]

/-- Defining equation of `exitDurationVar`. -/
theorem exitDurationVar_def (w : PMF ℕ) (init : ℕ) (P : ℕ → Prop) :
    exitDurationVar w init P = Var[fun ω ↦ (exitRoundVal P ω : ℝ); diceWalkLaw w init] := rfl

/-- Unconditional variance of exiting location $\mathrm{Var}(X_T)$. -/
def exitLocationVar (w : PMF ℕ) (init : ℕ) (P : ℕ → Prop) : ℝ :=
  Var[fun ω ↦ (exitLocation P ω : ℝ); diceWalkLaw w init]

/-- Defining equation of `exitLocationVar`. -/
theorem exitLocationVar_def (w : PMF ℕ) (init : ℕ) (P : ℕ → Prop) :
    exitLocationVar w init P = Var[fun ω ↦ (exitLocation P ω : ℝ); diceWalkLaw w init] := rfl

/-- Unconditional covariance $\mathrm{Cov}(T, X_T)$. -/
def exitCov (w : PMF ℕ) (init : ℕ) (P : ℕ → Prop) : ℝ :=
  cov[fun ω ↦ (exitRoundVal P ω : ℝ), fun ω ↦ (exitLocation P ω : ℝ); diceWalkLaw w init]

/-- Defining equation of `exitCov`. -/
theorem exitCov_def (w : PMF ℕ) (init : ℕ) (P : ℕ → Prop) :
    exitCov w init P =
      cov[fun ω ↦ (exitRoundVal P ω : ℝ), fun ω ↦ (exitLocation P ω : ℝ);
        diceWalkLaw w init] := rfl

/-- Unconditional standardized skewness of hitting duration $\gamma_1(T)$. -/
def exitDurationSkewness (w : PMF ℕ) (init : ℕ) (P : ℕ → Prop) : ℝ :=
  standardizedSkewness (fun ω ↦ (exitRoundVal P ω : ℝ)) (diceWalkLaw w init)

/-- Defining equation of `exitDurationSkewness`. -/
theorem exitDurationSkewness_def (w : PMF ℕ) (init : ℕ) (P : ℕ → Prop) :
    exitDurationSkewness w init P =
      standardizedSkewness (fun ω ↦ (exitRoundVal P ω : ℝ)) (diceWalkLaw w init) := rfl

/-- Unconditional standardized skewness of exiting location $\gamma_1(X_T)$. -/
def exitLocationSkewness (w : PMF ℕ) (init : ℕ) (P : ℕ → Prop) : ℝ :=
  standardizedSkewness (fun ω ↦ (exitLocation P ω : ℝ)) (diceWalkLaw w init)

/-- Defining equation of `exitLocationSkewness`. -/
theorem exitLocationSkewness_def (w : PMF ℕ) (init : ℕ) (P : ℕ → Prop) :
    exitLocationSkewness w init P =
      standardizedSkewness (fun ω ↦ (exitLocation P ω : ℝ)) (diceWalkLaw w init) := rfl

/-- Unconditional Pearson kurtosis of hitting duration $\beta_2(T)$. -/
def exitDurationKurtosis (w : PMF ℕ) (init : ℕ) (P : ℕ → Prop) : ℝ :=
  pearsonKurtosis (fun ω ↦ (exitRoundVal P ω : ℝ)) (diceWalkLaw w init)

/-- Defining equation of `exitDurationKurtosis`. -/
theorem exitDurationKurtosis_def (w : PMF ℕ) (init : ℕ) (P : ℕ → Prop) :
    exitDurationKurtosis w init P =
      pearsonKurtosis (fun ω ↦ (exitRoundVal P ω : ℝ)) (diceWalkLaw w init) := rfl

/-- Unconditional Pearson kurtosis of exiting location $\beta_2(X_T)$. -/
def exitLocationKurtosis (w : PMF ℕ) (init : ℕ) (P : ℕ → Prop) : ℝ :=
  pearsonKurtosis (fun ω ↦ (exitLocation P ω : ℝ)) (diceWalkLaw w init)

/-- Defining equation of `exitLocationKurtosis`. -/
theorem exitLocationKurtosis_def (w : PMF ℕ) (init : ℕ) (P : ℕ → Prop) :
    exitLocationKurtosis w init P =
      pearsonKurtosis (fun ω ↦ (exitLocation P ω : ℝ)) (diceWalkLaw w init) := rfl

/-- Unconditional Pearson correlation $\rho_\infty = \mathrm{Corr}(T, X_T)$. -/
def exitCorr (w : PMF ℕ) (init : ℕ) (P : ℕ → Prop) : ℝ :=
  pearsonCorr (fun ω ↦ (exitRoundVal P ω : ℝ)) (fun ω ↦ (exitLocation P ω : ℝ))
    (diceWalkLaw w init)

/-- Defining equation of `exitCorr`. -/
theorem exitCorr_def (w : PMF ℕ) (init : ℕ) (P : ℕ → Prop) :
    exitCorr w init P =
      pearsonCorr (fun ω ↦ (exitRoundVal P ω : ℝ)) (fun ω ↦ (exitLocation P ω : ℝ))
        (diceWalkLaw w init) := rfl

/-- Skewness--kurtosis inequality for unconditional duration `γ₁(T)^2 + 1 ≤ β₂(T)` whenever
`T ∈ L^4` and `0 < exitDurationVar`. -/
theorem sq_exitDurationSkewness_add_one_le_kurtosis (w : PMF ℕ) (init : ℕ) (P : ℕ → Prop)
    (hL4 : MemLp (fun ω ↦ (exitRoundVal P ω : ℝ)) 4 (diceWalkLaw w init))
    (hv : 0 < exitDurationVar w init P) :
    exitDurationSkewness w init P ^ 2 + 1 ≤ exitDurationKurtosis w init P :=
  sq_standardizedSkewness_add_one_le_pearsonKurtosis hL4 hv

/-- Skewness--kurtosis inequality for unconditional location `γ₁(X_T)^2 + 1 ≤ β₂(X_T)` whenever
`X_T ∈ L^4` and `0 < exitLocationVar`. -/
theorem sq_exitLocationSkewness_add_one_le_kurtosis (w : PMF ℕ) (init : ℕ) (P : ℕ → Prop)
    (hL4 : MemLp (fun ω ↦ (exitLocation P ω : ℝ)) 4 (diceWalkLaw w init))
    (hv : 0 < exitLocationVar w init P) :
    exitLocationSkewness w init P ^ 2 + 1 ≤ exitLocationKurtosis w init P :=
  sq_standardizedSkewness_add_one_le_pearsonKurtosis hL4 hv

/-- Cauchy--Schwarz correlation bound `|exitCorr w init P| ≤ 1` whenever `T, X_T ∈ L^2`. -/
theorem abs_exitCorr_le_one (w : PMF ℕ) (init : ℕ) (P : ℕ → Prop)
    (hT2 : MemLp (fun ω ↦ (exitRoundVal P ω : ℝ)) 2 (diceWalkLaw w init))
    (hL2 : MemLp (fun ω ↦ (exitLocation P ω : ℝ)) 2 (diceWalkLaw w init)) :
    |exitCorr w init P| ≤ 1 :=
  abs_pearsonCorr_le_one hT2 hL2

end AsymptoticQuantities

end

end Papers.arxiv_2302_00143
