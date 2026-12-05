module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Chenzheng Guo, Jing Zhao, Qiao-Li Dong, "A stochastic two-step inertial Bregman proximal
alternating linearized minimization algorithm for nonconvex and nonsmooth problems",
arXiv:2307.05287 (v1), https://arxiv.org/abs/2307.05287. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2307_05287.ConvergenceKL

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Kurdyka–Łojasiewicz Convergence Rates (Theorem 4.2)

Formalization of Theorem 4.2 from Section 4 of Chenzheng Guo, Jing Zhao, and
Qiao-Li Dong, *"A stochastic two-step inertial Bregman proximal alternating linearized minimization
algorithm for nonconvex and nonsmooth problems"* (`arXiv:2307.05287v1`), under standard Lean
axioms:

- **Linear rate (`ϑ ∈ [0, 1/2]`)**: `theorem42_linear_rate` establishes
  `𝔼 ‖z_k - zStar‖ ≤ d₁ * τ ^ k` for some `d₁ > 0` and `τ ∈ [1 - ρ, 1)`.
- **Sublinear rate (`ϑ ∈ (1/2, 1)`)**: `theorem42_sublinear_rate` establishes
  `𝔼 ‖z_k - zStar‖ ≤ d₂ * k ^ (-(1 - ϑ) / (2 * ϑ - 1))` for all `k ≥ 1`.
- **Finite-step objective stationarity (`ϑ = 0`)**: `theorem42_finite_step_zero_le`,
  `theorem42_finite_step_zero`, and `theorem42_finite_step_zero_of_twoSided`.
- **Finite-space corollaries**: unconditional linear and sublinear rate results on finite
  probability spaces (`theorem42_linear_rate_of_fintype`, `theorem42_sublinear_rate_of_fintype`).
-/

public section

open Filter InnerProductSpace MeasureTheory Optimization Set
open scoped ENNReal NNReal Topology RealInnerProductSpace ProbabilityTheory

namespace Papers.arxiv_2307_05287

/-! ### 1. Recurrence Helpers for Linear and Sublinear Rates -/

section RateHelpers

private lemma exists_const_mul_of_ge_bound {f g : ℕ → ℝ} {k₀ M : ℕ} {d₀ : ℝ}
    (hf_nn : ∀ k ≥ k₀, 0 ≤ f k) (hg_pos : ∀ k ≥ k₀, 0 < g k) (hd₀ : 0 ≤ d₀)
    (hge : ∀ k ≥ M, f k ≤ d₀ * g k) : ∃ d > 0, ∀ k ≥ k₀, f k ≤ d * g k := by
  have hterm : ∀ j ∈ Finset.Ico k₀ M, 0 ≤ f j / g j := fun j hj ↦
    div_nonneg (hf_nn j (Finset.mem_Ico.mp hj).1) (hg_pos j (Finset.mem_Ico.mp hj).1).le
  refine ⟨d₀ + 1 + ∑ j ∈ Finset.Ico k₀ M, f j / g j,
    by linarith [Finset.sum_nonneg hterm], fun k hk ↦ ?_⟩
  by_cases hM : k < M
  · exact (div_le_iff₀ (hg_pos k hk)).mp <| by
      linarith [Finset.single_le_sum hterm (Finset.mem_Ico.mpr ⟨hk, hM⟩)]
  · exact (hge k (by omega)).trans <|
      mul_le_mul_of_nonneg_right (by linarith [Finset.sum_nonneg hterm]) (hg_pos k hk).le

/-- Elementary Attouch–Bolte discrete ODE lemma via MVT on `t ↦ t ^ (1 - q)`. -/
private lemma discrete_ode_sublinear_rate {S : ℕ → ℝ} {q C : ℝ} {M : ℕ}
    (hq : 1 < q) (hC : 0 < C) (hM : 1 ≤ M)
    (hS_nn : ∀ m ≥ M, 0 ≤ S m) (hrec : ∀ m ≥ M, (S (m + 1)) ^ q ≤ C * (S m - S (m + 1))) :
    ∃ d > 0, ∀ k ≥ M, S k ≤ d * (k : ℝ) ^ (-1 / (q - 1)) := by
  have hqm1 : 0 < q - 1 := by linarith
  by_cases hzero : ∃ m₀ ≥ M, S m₀ = 0
  · obtain ⟨m₀, hm₀M, hSm₀⟩ := hzero
    have hvanish : ∀ k ≥ m₀, S k = 0 := fun k hk ↦ by
      induction k, hk using Nat.le_induction with
      | base => exact hSm₀
      | succ k hk ih =>
        have h1 := hrec k (hm₀M.trans hk); rw [ih, zero_sub] at h1
        have hnn := hS_nn (k + 1) (hm₀M.trans (hk.trans (Nat.le_succ k)))
        nlinarith [Real.rpow_nonneg hnn q]
    exact exists_const_mul_of_ge_bound (d₀ := 0) hS_nn
      (fun k hk ↦ Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _) le_rfl
      fun k hk ↦ by rw [hvanish k hk, zero_mul]
  · push Not at hzero
    have hS_pos : ∀ m ≥ M, 0 < S m := fun m hm ↦ lt_of_le_of_ne (hS_nn m hm) (Ne.symm (hzero m hm))
    have hS_anti : ∀ m ≥ M, S (m + 1) < S m := fun m hm ↦ by
      nlinarith [hrec m hm, Real.rpow_pos_of_pos (hS_pos (m + 1) (by omega)) q]
    have hS_le_M : ∀ m ≥ M, S m ≤ S M := fun m hm ↦ by
      induction m, hm using Nat.le_induction with
      | base => exact le_rfl | succ m hm ih => exact (hS_anti m hm).le.trans ih
    have h2pos : (0 : ℝ) < 2 := by norm_num
    have h2gt1 : 0 < (2 : ℝ) ^ (q - 1) - 1 := by
      linarith [Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hqm1]
    let μ₀ : ℝ := min ((q - 1) * (2 : ℝ) ^ (-q) / C) (((2 : ℝ) ^ (q - 1) - 1) * (S M) ^ (1 - q))
    have hμ₀_pos : 0 < μ₀ := lt_min (div_pos (mul_pos hqm1 (Real.rpow_pos_of_pos h2pos _)) hC)
      (mul_pos h2gt1 (Real.rpow_pos_of_pos (hS_pos M le_rfl) _))
    have hstep : ∀ m ≥ M, μ₀ ≤ (S (m + 1)) ^ (1 - q) - (S m) ^ (1 - q) := fun m hm ↦ by
      have ha := hS_pos (m + 1) (by omega); have hb := hS_pos m hm; have hab := hS_anti m hm
      by_cases hratio : S m ≤ 2 * S (m + 1)
      · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (1 - q))
          (fun t ↦ (1 - q) * t ^ (-q)) hab
          (fun t ht ↦ (Real.continuousAt_rpow_const t (1 - q)
            (Or.inl (lt_of_lt_of_le ha ht.1).ne')).continuousWithinAt)
          (fun t ht ↦ by simpa only [show (1 - q) - 1 = -q by ring] using
            Real.hasDerivAt_rpow_const (p := 1 - q) (Or.inl (ha.trans ht.1).ne'))
        have hEq : (S (m + 1)) ^ (1 - q) - (S m) ^ (1 - q) =
            (q - 1) * ξ ^ (-q) * (S m - S (m + 1)) := by
          linarith [(eq_div_iff (sub_pos.mpr hab).ne').mp hslope]
        have hSm_ge : (2 : ℝ) ^ (-q) * (S (m + 1)) ^ (-q) ≤ (S m) ^ (-q) := by
          rw [← Real.mul_rpow h2pos.le ha.le]
          exact Real.rpow_le_rpow_of_nonpos hb hratio (by linarith)
        have hdiv : (S (m + 1)) ^ q / C ≤ S m - S (m + 1) :=
          (div_le_iff₀ hC).mpr (by linarith [hrec m hm])
        have hmul := mul_le_mul (mul_le_mul_of_nonneg_left
          (hSm_ge.trans (Real.rpow_le_rpow_of_nonpos (ha.trans hξ.1) hξ.2.le (by linarith)))
          hqm1.le) hdiv (div_nonneg (Real.rpow_nonneg ha.le q) hC.le)
          (mul_nonneg hqm1.le (Real.rpow_nonneg (ha.trans hξ.1).le _))
        have hcancel : (q - 1) * ((2 : ℝ) ^ (-q) * (S (m + 1)) ^ (-q)) * ((S (m + 1)) ^ q / C) =
            (q - 1) * (2 : ℝ) ^ (-q) / C := by
          rw [Real.rpow_neg ha.le]; field_simp [hC.ne', (Real.rpow_pos_of_pos ha q).ne']
        exact (min_le_left _ _).trans (by linarith)
      · push Not at hratio
        have hpow := Real.rpow_le_rpow_of_nonpos ha (by linarith : S (m + 1) ≤ (1 / 2) * S m)
          (by linarith : 1 - q ≤ 0)
        rw [Real.mul_rpow (by norm_num) hb.le, show ((1 / 2 : ℝ)) ^ (1 - q) = (2 : ℝ) ^ (q - 1) by
          rw [one_div, Real.inv_rpow h2pos.le, ← Real.rpow_neg h2pos.le]; congr 1; ring] at hpow
        have hleM := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hb (hS_le_M m hm) (by linarith : 1 - q ≤ 0)) h2gt1.le
        exact (min_le_right _ _).trans (by linarith)
    have htele : ∀ j : ℕ, (S M) ^ (1 - q) + (j : ℝ) * μ₀ ≤ (S (M + j)) ^ (1 - q) := fun j ↦ by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Nat.cast_add, Nat.cast_one, ← Nat.add_assoc]; linarith [hstep (M + j) (by omega)]
    let ν : ℝ := min ((S M) ^ (1 - q) / (M : ℝ)) μ₀
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hν_pos : 0 < ν :=
      lt_min (div_pos (Real.rpow_pos_of_pos (hS_pos M le_rfl) _) hM_pos) hμ₀_pos
    refine ⟨ν ^ (-1 / (q - 1)), Real.rpow_pos_of_pos hν_pos _, fun k hk ↦ ?_⟩
    set j := k - M; have hk_eq : k = M + j := by omega
    have hνk : ν * (k : ℝ) ≤ (S k) ^ (1 - q) := by
      have h3 := htele j; rw [← hk_eq] at h3
      rw [show (k : ℝ) = (M : ℝ) + (j : ℝ) by exact_mod_cast hk_eq, mul_add]
      linarith [(le_div_iff₀ hM_pos).mp (min_le_left _ _ : ν ≤ (S M) ^ (1 - q) / (M : ℝ)),
        mul_le_mul_of_nonneg_right (min_le_right ((S M) ^ (1 - q) / (M : ℝ)) μ₀)
          (Nat.cast_nonneg j)]
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpow := Real.rpow_le_rpow_of_nonpos (mul_pos hν_pos hk_pos) hνk
      (div_neg_of_neg_of_pos (by norm_num : (-1 : ℝ) < 0) hqm1).le
    rwa [← Real.rpow_mul (hS_pos k hk).le,
      show (1 - q) * (-1 / (q - 1)) = 1 by field_simp [hqm1.ne']; ring,
      Real.rpow_one, Real.mul_rpow hν_pos.le hk_pos.le] at hpow

private lemma geometric_decay_of_step {W : ℕ → ℝ} {τ : ℝ} {M : ℕ}
    (hτ_nn : 0 ≤ τ) (hstep : ∀ m ≥ M, W (m + 1) ≤ τ * W m) (j : ℕ) :
    W (M + j) ≤ τ ^ j * W M := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc, pow_succ', mul_assoc]
    exact (hstep (M + j) (by omega)).trans (mul_le_mul_of_nonneg_left ih hτ_nn)

private lemma tsum_shift_eq_add_succ {f : ℕ → ℝ} (hf : Summable f) (m : ℕ) :
    (∑' k, f (m + k)) = f m + ∑' k, f (m + 1 + k) := by
  have hm : Summable (fun k ↦ f (m + k)) :=
    ((summable_nat_add_iff m).mpr hf).congr fun k ↦ by simp only [add_comm k m]
  have h := hm.tsum_eq_zero_add; rw [add_zero] at h
  exact h.trans (congrArg (f m + ·) (tsum_congr fun k ↦ by congr 1; omega))

private lemma le_rpow_of_le_one {x α : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    x ≤ x ^ α := by
  rcases eq_or_lt_of_le hx0 with rfl | hxpos
  · rw [Real.zero_rpow hα0.ne']
  · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hxpos hx1 hα1

end RateHelpers

/-! ### 2. Convergence Rates (Theorem 4.2) -/

section RateTheorems

variable {n : ℕ} {Ex Ey : Type*}
  [NormedAddCommGroup Ex] [InnerProductSpace ℝ Ex] [CompleteSpace Ex]
  [NormedAddCommGroup Ey] [InnerProductSpace ℝ Ey] [CompleteSpace Ey]
  {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {P : StandingAssumptions n Ex Ey} {sched : InertialSchedule}
  {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {L : ℝ} {z : ℕ → Ω → BlockSpace Ex Ey} {estX : ℕ → Ω → Ex} {estY : ℕ → Ω → Ey}
  {s : ℕ} {v : ℕ → Fin s → Ω → ℝ} {V₁ V₂ V_Υ ρ ε : ℝ}
  (hass41 : Assumption41 P z L) (hrun : IsSTiBPALMRun P sched ℱ z estX estY)
  (hvr : IsVarianceReducedEstimator P sched ℱ μ z estX estY s v V₁ V₂ V_Υ ρ)
  (hobj_int : ∀ k, Integrable (fun ω ↦ (P.fullObj (z k ω)).toReal) μ) (hε : 0 < ε)
  (hR_pos : 0 < 10 * (V₁ + V_Υ / ρ) + 4 * L ^ 2 * (sched.γ₁ ^ 2 + sched.γ₂ ^ 2))
  (hθ : L + 2 * sched.α₁ + 2 * sched.α₂ +
    2 * Real.sqrt (10 * (V₁ + V_Υ / ρ) + 4 * L ^ 2 * (sched.γ₁ ^ 2 + sched.γ₂ ^ 2)) + 6 * ε <
    min P.θ₁ P.θ₂)
include hass41 hrun hvr hobj_int hε hR_pos hθ

/-- **Theorem 4.2(i) (`\label{th31}`, linear rate)**: under the expectation KŁ property with
exponent `ϑ ∈ [0, 1/2]`, `𝔼 ‖z_k - zStar‖ ≤ d₁ * τ ^ k` for some `d₁ > 0` and `τ ∈ [1 - ρ, 1)`. -/
theorem theorem42_linear_rate [FiniteDimensional ℝ Ex] [FiniteDimensional ℝ Ey]
    {Φ_star ϑ : ℝ} (hbdd : ∃ R : ℝ, 0 ≤ R ∧ ∀ k ω, ‖z k ω‖ ≤ R)
    (hΦ_lim : Tendsto (fun k ↦ ∫ ω, (P.fullObj (z k ω)).toReal ∂μ) atTop (𝓝 Φ_star))
    (hkl : HasExpectationKLExponent P μ z Φ_star ϑ) (hϑ : ϑ ≤ 1 / 2) :
    ∃ zStar : Ω → BlockSpace Ex Ey, StronglyMeasurable zStar ∧
      (∀ᵐ ω ∂μ, (0 : BlockSpace Ex Ey →L[ℝ] ℝ) ∈
        VariationalAnalysis.limitingSubdiff P.fullObj (zStar ω)) ∧
      ∃ (d₁ τ : ℝ), 0 < d₁ ∧ τ ∈ Set.Ico (1 - ρ) 1 ∧
        ∀ k : ℕ, ∫ ω, ‖z k ω - zStar ω‖ ∂μ ≤ d₁ * τ ^ k := by
  obtain ⟨hΨ_lim, M, hM_pos, hce⟩ :=
    extract_subgrad_and_lyap_lim hass41 hrun hvr hobj_int hε hR_pos hθ hbdd hΦ_lim
  rcases hasExpectationKLExponent_iff.mp (hkl.to_exponent_half hϑ hΦ_lim) with
    ⟨_, m₀, a, Φ_seq, ha, hmono, hΦseq_lim, hΦseq_le, hkl_body⟩
  by_cases hstat : ∃ k₀ ≥ m₀,
      ∫ ω, lyapunovSeq P sched L z s v V₁ V_Υ ρ ε (k₀ + 1) ω ∂μ ≤ Φ_seq (k₀ + 1)
  · obtain ⟨k₀, hk₀, hle₀⟩ := hstat
    obtain ⟨_, _, _, _, _, ⟨zStar, hsm, _, hae_crit, hzero, _⟩⟩ :=
      stationary_case_summary hass41 hrun hvr hobj_int hε hR_pos hθ hbdd hΨ_lim hmono hΦseq_le
        hk₀ hle₀
    let τ : ℝ := max (1 - ρ) (1 / 2)
    have hτ_pos : 0 < τ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    obtain ⟨d₁, hd₁, hbd⟩ := exists_const_mul_of_ge_bound (k₀ := 0) (M := k₀ + 1) (d₀ := 0)
      (fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k _ ↦ pow_pos hτ_pos k) le_rfl
      fun k hk ↦ by rw [hzero k hk, zero_mul]
    exact ⟨zStar, hsm, hae_crit, d₁, τ, hd₁,
      ⟨le_max_left _ _, max_lt (by linarith [hvr.ρ_mem.1]) (by norm_num)⟩,
      fun k ↦ hbd k (Nat.zero_le k)⟩
  · push Not at hstat
    obtain ⟨M₀, a', _, ha'_pos, hsum_d4, _, htail_rpow⟩ :=
      kl_telescoping_case2 hass41 hrun hvr hobj_int hε hR_pos hθ hM_pos
        (integrable_norm_subgradBlock hass41 hrun hvr hbdd) hce hΨ_lim
        (⟨le_rfl, by norm_num⟩ : (1 / 2 : ℝ) ∈ Set.Ico (1 / 2 : ℝ) 1)
        ha hmono hΦseq_lim hkl_body hstat
    obtain ⟨_, _, zStar, hsm, _, hae_crit, hL1_le_T, _⟩ :=
      sum_L1_and_limit_of_summable_d4 hass41 hrun hvr hobj_int hε hR_pos hθ hbdd hsum_d4
    set K₁ := convK1 (subgradBoundConst M L P.η₁ P.η₂ sched.γ₁ sched.γ₂ sched.α₁ sched.α₂ V₂)
      s V_Υ ρ
    set K₃ := convK3 (subgradBoundConst M L P.η₁ P.η₂ sched.γ₁ sched.γ₂ sched.α₁ sched.α₂ V₂)
      s V_Υ ρ (lyapKappa (min P.θ₁ P.θ₂) L sched.α₁ sched.α₂ V₁ V_Υ ρ sched.γ₁ sched.γ₂ ε) ε
      (lyapZ L V₁ V_Υ ρ sched.γ₁ sched.γ₂ ε)
    have hρ_pos := hvr.ρ_mem.1
    have hK₁_pos : 0 < K₁ := convK1_pos (subgradBoundConst_pos hM_pos hass41 hvr) hρ_pos
    have hK₃_pos : 0 < K₃ := convK3_pos (subgradBoundConst_pos hM_pos hass41 hvr) hρ_pos
      (lyapKappa_pos hθ) hε (lyapZ_pos hvr.V₁_nonneg hvr.V_Υ_nonneg hρ_pos hε)
    let cφ : ℝ := K₃ * (a' / (1 - (1 / 2 : ℝ))) * a'; let A₁ : ℝ := 1 + cφ * K₁
    let Bu : ℝ := 2 * Real.sqrt s / (K₁ * ρ) + cφ * (2 * Real.sqrt s / ρ)
    let lam : ℝ := 4 * (Bu + 1) / ρ; let C_T : ℝ := 1 + A₁ + lam * Real.sqrt V_Υ
    have hcφ_pos : 0 < cφ := by dsimp only [cφ]; positivity
    have hA₁_pos : 0 < A₁ := by dsimp only [A₁]; positivity
    have hBu_nn : 0 ≤ Bu := by dsimp only [Bu]; positivity
    have hlam_pos : 0 < lam := by dsimp only [lam]; positivity
    have hCT_pos : 0 < C_T := by dsimp only [C_T]; positivity
    let τ : ℝ := max (max ((A₁ + lam * Real.sqrt V_Υ) / C_T) (1 - ρ / 4)) (1 - ρ)
    have hfrac_lt : (A₁ + lam * Real.sqrt V_Υ) / C_T < 1 :=
      (div_lt_one hCT_pos).mpr (by dsimp only [C_T]; linarith)
    have hτ_pos : 0 < τ := (show 0 < (A₁ + lam * Real.sqrt V_Υ) / C_T by positivity).trans_le
      ((le_max_left _ _).trans (le_max_left _ _))
    let T : ℕ → ℝ := fun m ↦ ∑' k, d4Seq μ z (m + k)
    let W : ℕ → ℝ := fun m ↦ C_T * T m + lam * uSeq μ s v m
    have hT_nn : ∀ m, 0 ≤ T m := fun m ↦ tsum_nonneg fun _ ↦ d4Seq_nonneg ..
    have hW_step : ∀ m ≥ M₀, W (m + 1) ≤ τ * W m := fun m hm ↦ by
      have ht := htail_rpow (m + 1) (by omega)
      rw [Nat.add_sub_cancel, show ((1 : ℝ) - 1 / 2) / (1 / 2 : ℝ) = 1 by norm_num,
        Real.rpow_one, Real.rpow_one] at ht
      have hT_eq : T m = d4Seq μ z m + T (m + 1) := tsum_shift_eq_add_succ hsum_d4 m
      have hW_le : W (m + 1) ≤
          (A₁ + lam * Real.sqrt V_Υ) * T m + (Bu + lam * (1 - ρ / 2)) * uSeq μ s v m := by
        have hlu := mul_le_mul_of_nonneg_left (uSeq_succ_le hvr m) hlam_pos.le
        have hT_bd : T (m + 1) ≤ A₁ * d4Seq μ z m + Bu * uSeq μ s v m := by
          dsimp only [T, A₁, Bu, cφ] at ht ⊢; linarith
        have hdist : (A₁ + lam * Real.sqrt V_Υ) * T m =
            (A₁ + lam * Real.sqrt V_Υ) * d4Seq μ z m +
            (A₁ + lam * Real.sqrt V_Υ) * T (m + 1) := by rw [hT_eq]; ring
        have hmul : lam * ((1 - ρ / 2) * uSeq μ s v m + Real.sqrt V_Υ * d4Seq μ z m) =
            lam * (1 - ρ / 2) * uSeq μ s v m + lam * Real.sqrt V_Υ * d4Seq μ z m := by ring
        dsimp only [W, C_T]; linarith
      have h1 : (A₁ + lam * Real.sqrt V_Υ) * T m ≤ τ * (C_T * T m) := by
        have := mul_le_mul_of_nonneg_right
          ((le_max_left _ _).trans (le_max_left _ _) : (A₁ + lam * Real.sqrt V_Υ) / C_T ≤ τ)
          (mul_nonneg hCT_pos.le (hT_nn m))
        have heq : (A₁ + lam * Real.sqrt V_Υ) / C_T * (C_T * T m) =
            (A₁ + lam * Real.sqrt V_Υ) * T m := by field_simp [hCT_pos.ne']
        linarith
      have h2 : (Bu + lam * (1 - ρ / 2)) * uSeq μ s v m ≤ τ * (lam * uSeq μ s v m) := by
        have hρlam : (ρ / 4) * lam = Bu + 1 := by dsimp only [lam]; field_simp [hρ_pos.ne']
        have := mul_le_mul_of_nonneg_right
          (by linarith : Bu + lam * (1 - ρ / 2) ≤ (1 - ρ / 4) * lam) (uSeq_nonneg μ s v m)
        have := mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans (le_max_left _ _) : 1 - ρ / 4 ≤ τ)
          (mul_nonneg hlam_pos.le (uSeq_nonneg μ s v m))
        linarith [show (1 - ρ / 4) * lam * uSeq μ s v m =
          (1 - ρ / 4) * (lam * uSeq μ s v m) by ring]
      dsimp only [W]; linarith
    obtain ⟨d₁, hd₁, hbd⟩ := exists_const_mul_of_ge_bound (k₀ := 0) (M := M₀)
      (d₀ := W M₀ / (C_T * τ ^ M₀)) (fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun k _ ↦ pow_pos hτ_pos k) (div_nonneg (add_nonneg (mul_nonneg hCT_pos.le (hT_nn M₀))
        (mul_nonneg hlam_pos.le (uSeq_nonneg ..))) (mul_pos hCT_pos (pow_pos hτ_pos M₀)).le)
      fun k hk ↦ by
        have hdec := geometric_decay_of_step hτ_pos.le hW_step (k - M₀)
        rw [Nat.add_sub_cancel' hk] at hdec
        have hTk : T k ≤ W k / C_T := (le_div_iff₀ hCT_pos).mpr (by
          dsimp only [W]; linarith [mul_nonneg hlam_pos.le (uSeq_nonneg μ s v k)])
        have hpow_eq : τ ^ (k - M₀) * W M₀ / C_T = (W M₀ / (C_T * τ ^ M₀)) * τ ^ k := by
          rw [show τ ^ k = τ ^ (k - M₀) * τ ^ M₀ by rw [← pow_add, Nat.sub_add_cancel hk]]
          field_simp [hCT_pos.ne', (pow_pos hτ_pos M₀).ne']
        exact (hL1_le_T k).trans
          (hTk.trans ((div_le_div_of_nonneg_right hdec hCT_pos.le).trans_eq hpow_eq))
    exact ⟨zStar, hsm, hae_crit, d₁, τ, hd₁,
      ⟨le_max_right _ _, max_lt (max_lt hfrac_lt (by linarith)) (by linarith)⟩,
      fun k ↦ hbd k (Nat.zero_le k)⟩

/-- **Theorem 4.2(ii) (`\label{th31}`, sublinear rate)**: under the expectation KŁ property with
exponent `ϑ ∈ (1/2, 1)`, `𝔼 ‖z_k - zStar‖ ≤ d₂ * k ^ (-(1 - ϑ) / (2 * ϑ - 1))` for all `k ≥ 1`. -/
theorem theorem42_sublinear_rate [FiniteDimensional ℝ Ex] [FiniteDimensional ℝ Ey]
    {Φ_star ϑ : ℝ} (hbdd : ∃ R : ℝ, 0 ≤ R ∧ ∀ k ω, ‖z k ω‖ ≤ R)
    (hΦ_lim : Tendsto (fun k ↦ ∫ ω, (P.fullObj (z k ω)).toReal ∂μ) atTop (𝓝 Φ_star))
    (hkl : HasExpectationKLExponent P μ z Φ_star ϑ) (hϑ : 1 / 2 < ϑ) :
    ∃ zStar : Ω → BlockSpace Ex Ey, StronglyMeasurable zStar ∧
      (∀ᵐ ω ∂μ, (0 : BlockSpace Ex Ey →L[ℝ] ℝ) ∈
        VariationalAnalysis.limitingSubdiff P.fullObj (zStar ω)) ∧
      ∃ d₂ : ℝ, 0 < d₂ ∧ ∀ k : ℕ, 1 ≤ k →
        ∫ ω, ‖z k ω - zStar ω‖ ∂μ ≤ d₂ * (k : ℝ) ^ (-(1 - ϑ) / (2 * ϑ - 1)) := by
  obtain ⟨hΨ_lim, M, hM_pos, hce⟩ :=
    extract_subgrad_and_lyap_lim hass41 hrun hvr hobj_int hε hR_pos hθ hbdd hΦ_lim
  rcases hasExpectationKLExponent_iff.mp hkl with
    ⟨hϑI, m₀, a, Φ_seq, ha, hmono, hΦseq_lim, hΦseq_le, hkl_body⟩
  have hϑ_lt1 : ϑ < 1 := hϑI.2
  by_cases hstat : ∃ k₀ ≥ m₀,
      ∫ ω, lyapunovSeq P sched L z s v V₁ V_Υ ρ ε (k₀ + 1) ω ∂μ ≤ Φ_seq (k₀ + 1)
  · obtain ⟨k₀, hk₀, hle₀⟩ := hstat
    obtain ⟨_, _, _, _, _, ⟨zStar, hsm, _, hae_crit, hzero, _⟩⟩ :=
      stationary_case_summary hass41 hrun hvr hobj_int hε hR_pos hθ hbdd hΨ_lim hmono hΦseq_le
        hk₀ hle₀
    obtain ⟨d₂, hd₂, hbd⟩ := exists_const_mul_of_ge_bound (k₀ := 1) (M := k₀ + 1) (d₀ := 0)
      (fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun k hk ↦ Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk) _) le_rfl
      fun k hk ↦ by rw [hzero k hk, zero_mul]
    exact ⟨zStar, hsm, hae_crit, d₂, hd₂, hbd⟩
  · push Not at hstat
    obtain ⟨M₀, a', hM₀_ge, ha'_pos, hsum_d4, _, htail_rpow⟩ :=
      kl_telescoping_case2 hass41 hrun hvr hobj_int hε hR_pos hθ hM_pos
        (integrable_norm_subgradBlock hass41 hrun hvr hbdd) hce hΨ_lim ⟨hϑ.le, hϑ_lt1⟩
        ha hmono hΦseq_lim hkl_body hstat
    obtain ⟨_, _, zStar, hsm, _, hae_crit, hL1_le_T, _⟩ :=
      sum_L1_and_limit_of_summable_d4 hass41 hrun hvr hobj_int hε hR_pos hθ hbdd hsum_d4
    set K₁ := convK1 (subgradBoundConst M L P.η₁ P.η₂ sched.γ₁ sched.γ₂ sched.α₁ sched.α₂ V₂)
      s V_Υ ρ
    set K₃ := convK3 (subgradBoundConst M L P.η₁ P.η₂ sched.γ₁ sched.γ₂ sched.α₁ sched.α₂ V₂)
      s V_Υ ρ (lyapKappa (min P.θ₁ P.θ₂) L sched.α₁ sched.α₂ V₁ V_Υ ρ sched.γ₁ sched.γ₂ ε) ε
      (lyapZ L V₁ V_Υ ρ sched.γ₁ sched.γ₂ ε)
    have hρ_pos := hvr.ρ_mem.1
    have hK₁_pos : 0 < K₁ := convK1_pos (subgradBoundConst_pos hM_pos hass41 hvr) hρ_pos
    have hK₃_pos : 0 < K₃ := convK3_pos (subgradBoundConst_pos hM_pos hass41 hvr) hρ_pos
      (lyapKappa_pos hθ) hε (lyapZ_pos hvr.V₁_nonneg hvr.V_Υ_nonneg hρ_pos hε)
    let T : ℕ → ℝ := fun m ↦ ∑' k, d4Seq μ z (m + k)
    let β : ℝ := 1 / (2 * (1 + Real.sqrt V_Υ)); let S : ℕ → ℝ := fun m ↦ T m + β * uSeq μ s v m
    have hβ_pos : 0 < β := by dsimp only [β]; positivity
    have hβV : β * Real.sqrt V_Υ ≤ 1 / 2 := by
      dsimp only [β]; rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hS_nn : ∀ m, 0 ≤ S m := fun m ↦
      add_nonneg (tsum_nonneg fun _ ↦ d4Seq_nonneg ..) (mul_nonneg hβ_pos.le (uSeq_nonneg ..))
    have hS_lim : Tendsto S atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using (tendsto_tsum_tail_zero hsum_d4).add
        ((tendsto_uSeq_zero hvr
          (lyapunov_summable_diff_sq hass41 hrun hvr hobj_int hε hR_pos hθ).1).const_mul β)
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hS_lim.eventually (Iio_mem_nhds zero_lt_one))
    let M₁ : ℕ := max M₀ N₁; let q : ℝ := ϑ / (1 - ϑ); let α : ℝ := (1 - ϑ) / ϑ
    have hq_gt : 1 < q := (one_lt_div (by linarith)).mpr (by linarith)
    have hα_pos : 0 < α := div_pos (by linarith) (by linarith)
    have hα_le1 : α ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hαq : α * q = 1 := by
      dsimp only [α, q]; field_simp [show ϑ ≠ 0 by linarith, show 1 - ϑ ≠ 0 by linarith]
    let cφ : ℝ := K₃ * (a' / (1 - ϑ)) * a' ^ α
    let D₁ : ℝ := 2 + (2 * Real.sqrt s / (K₁ * ρ)) * (2 / (β * ρ)) +
      β * (2 / (β * ρ) + 2 * Real.sqrt V_Υ)
    let D₂ : ℝ := cφ * (2 * K₁ + 4 * Real.sqrt s / (β * ρ ^ 2)) ^ α
    have hcφ_pos : 0 < cφ := mul_pos (mul_pos hK₃_pos (div_pos ha'_pos (by linarith)))
      (Real.rpow_pos_of_pos ha'_pos α)
    have hD₁_pos : 0 < D₁ := by dsimp only [D₁]; positivity
    have hD₂_nn : 0 ≤ D₂ := by dsimp only [D₂]; positivity
    have hrec : ∀ m ≥ M₁, (S (m + 1)) ^ q ≤ (D₁ + D₂) ^ q * (S m - S (m + 1)) := fun m hm ↦ by
      have hmM₀ : M₀ ≤ m := (le_max_left M₀ N₁).trans hm
      have hmN₁ : N₁ ≤ m := (le_max_right M₀ N₁).trans hm; set Δ := S m - S (m + 1)
      have hT_eq : T m = d4Seq μ z m + T (m + 1) := tsum_shift_eq_add_succ hsum_d4 m
      have hu := uSeq_succ_le hvr m
      have hΔ_ge : (1 / 2) * d4Seq μ z m + (β * ρ / 2) * uSeq μ s v m ≤ Δ := by
        have := mul_le_mul_of_nonneg_left hu hβ_pos.le
        have := mul_le_mul_of_nonneg_right hβV (d4Seq_nonneg μ z m); dsimp only [Δ, S]; linarith
      have hΔ_nn : 0 ≤ Δ := (add_nonneg (mul_nonneg (by norm_num) (d4Seq_nonneg ..))
        (mul_nonneg (by positivity) (uSeq_nonneg ..))).trans hΔ_ge
      have hΔ_le1 : Δ ≤ 1 := by dsimp only [Δ]; linarith [hN₁ m hmN₁, hS_nn (m + 1)]
      have hd4_le : d4Seq μ z m ≤ 2 * Δ := by
        linarith [mul_nonneg (show 0 ≤ β * ρ / 2 by positivity) (uSeq_nonneg μ s v m)]
      have hu_le : uSeq μ s v m ≤ (2 / (β * ρ)) * Δ := by
        have hβρ : 0 < β * ρ := mul_pos hβ_pos hρ_pos
        have := mul_le_mul_of_nonneg_left
          (by linarith [d4Seq_nonneg μ z m] : (β * ρ / 2) * uSeq μ s v m ≤ Δ)
          (div_nonneg zero_le_two hβρ.le)
        have hc : (2 / (β * ρ)) * ((β * ρ / 2) * uSeq μ s v m) = uSeq μ s v m := by
          field_simp [hβρ.ne']
        linarith
      have hu1_le : uSeq μ s v (m + 1) ≤ (2 / (β * ρ) + 2 * Real.sqrt V_Υ) * Δ := by
        have : (1 - ρ / 2) * uSeq μ s v m ≤ uSeq μ s v m := by nlinarith [uSeq_nonneg μ s v m]
        linarith [mul_le_mul_of_nonneg_left hd4_le (Real.sqrt_nonneg V_Υ)]
      have hX_le : K₁ * d4Seq μ z m + (2 * Real.sqrt s / ρ) * uSeq μ s v m ≤
          (2 * K₁ + 4 * Real.sqrt s / (β * ρ ^ 2)) * Δ := by
        have := mul_le_mul_of_nonneg_left hd4_le hK₁_pos.le
        have := mul_le_mul_of_nonneg_left hu_le (by positivity : 0 ≤ 2 * Real.sqrt s / ρ)
        have heq : (2 * Real.sqrt s / ρ) * ((2 / (β * ρ)) * Δ) =
            (4 * Real.sqrt s / (β * ρ ^ 2)) * Δ := by field_simp [hρ_pos.ne', hβ_pos.ne']; ring
        linarith
      have hpow_X : (K₁ * d4Seq μ z m + (2 * Real.sqrt s / ρ) * uSeq μ s v m) ^ α ≤
          (2 * K₁ + 4 * Real.sqrt s / (β * ρ ^ 2)) ^ α * Δ ^ α := by
        rw [← Real.mul_rpow (by positivity) hΔ_nn]
        have := d4Seq_nonneg μ z m; have := uSeq_nonneg μ s v m
        exact Real.rpow_le_rpow (by positivity) hX_le hα_pos.le
      have ht := htail_rpow (m + 1) (by omega); rw [Nat.add_sub_cancel] at ht
      have hS_le : S (m + 1) ≤ (D₁ + D₂) * Δ ^ α := by
        have := mul_le_mul_of_nonneg_left hu_le (by positivity : 0 ≤ 2 * Real.sqrt s / (K₁ * ρ))
        have := mul_le_mul_of_nonneg_left hu1_le hβ_pos.le
        have := mul_le_mul_of_nonneg_left hpow_X hcφ_pos.le
        have := mul_le_mul_of_nonneg_left (le_rpow_of_le_one hΔ_nn hΔ_le1 hα_pos hα_le1) hD₁_pos.le
        dsimp only [S, T, D₁, D₂, cφ, α] at ht ⊢; linarith
      have hpow_q := Real.rpow_le_rpow (hS_nn (m + 1)) hS_le (by linarith : 0 ≤ q)
      rwa [Real.mul_rpow (by positivity) (Real.rpow_nonneg hΔ_nn α), ← Real.rpow_mul hΔ_nn,
        hαq, Real.rpow_one] at hpow_q
    obtain ⟨d, hd_pos, hd_bd⟩ := discrete_ode_sublinear_rate hq_gt
      (Real.rpow_pos_of_pos (by positivity) q) (by dsimp only [M₁]; omega)
      (fun m _ ↦ hS_nn m) hrec
    have hexp_eq : -1 / (q - 1) = -(1 - ϑ) / (2 * ϑ - 1) := by
      dsimp only [q]
      field_simp [show 1 - ϑ ≠ 0 by linarith, show 2 * ϑ - 1 ≠ 0 by linarith]; ring
    obtain ⟨d₂, hd₂, hbd⟩ := exists_const_mul_of_ge_bound (k₀ := 1) (M := M₁) (d₀ := d)
      (g := fun k ↦ (k : ℝ) ^ (-(1 - ϑ) / (2 * ϑ - 1)))
      (fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun k hk ↦ Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk) _) hd_pos.le fun k hk ↦
        (hL1_le_T k).trans ((by dsimp only [S, T]
                                linarith [mul_nonneg hβ_pos.le (uSeq_nonneg μ s v k)] :
          T k ≤ S k).trans (by rw [← hexp_eq]; exact hd_bd k hk))
    exact ⟨zStar, hsm, hae_crit, d₂, hd₂, hbd⟩

/-- **Theorem 4.2(iii) (`\label{th31}`, upper half for `ϑ = 0`)**: under `HasExpectationKLExponent`
with `ϑ = 0`, the expected objective values fall below `Φ_star` after finitely many steps. -/
theorem theorem42_finite_step_zero_le {Φ_star : ℝ}
    (hbdd : ∃ R : ℝ, 0 ≤ R ∧ ∀ k ω, ‖z k ω‖ ≤ R)
    (hkl : HasExpectationKLExponent P μ z Φ_star 0) :
    ∃ m : ℕ, ∀ k ≥ m, ∫ ω, (P.fullObj (z k ω)).toReal ∂μ ≤ Φ_star := by
  rcases hasExpectationKLExponent_iff.mp hkl with
    ⟨_, m₀, a, Φ_seq, ha, _, _, hΦseq_le, hkl_body⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_integral_norm_subgradBlock_zero hass41 hrun hvr hobj_int hε hR_pos hθ hbdd).eventually
      (Iio_mem_nhds (inv_pos.mpr ha)))
  refine ⟨max (m₀ + 1) (N + 1), fun k hk ↦ (by
    by_contra hlt; push Not at hlt
    have hkl_k := hkl_body k (by omega) hlt (subgradBlock P sched z estX estY (k - 1))
      (fun ω ↦ by simpa only [show k - 1 + 1 = k by omega] using
        toDual_subgradBlock_mem_limitingSubdiff hrun (k - 1) ω)
      (integrable_norm_subgradBlock hass41 hrun hvr hbdd (k - 1))
    rw [TauCeti.deriv_lojasiewiczProfile (by norm_num) (sub_pos.mpr hlt), neg_zero,
      Real.rpow_zero, mul_one] at hkl_k
    have hlt1 := mul_lt_mul_of_pos_left (hN (k - 1) (by omega)) ha
    rw [mul_inv_cancel₀ ha.ne'] at hlt1; linarith :
    ∫ ω, (P.fullObj (z k ω)).toReal ∂μ ≤ Φ_seq k).trans (hΦseq_le k (by omega))⟩

/-- **Theorem 4.2(iii) (`\label{th31}`, exact attainment for `ϑ = 0`)**: combining
`theorem42_finite_step_zero_le` with `Φ_star ≤ 𝔼 Φ(z_k)` yields `𝔼 Φ(z_k) = Φ_star`. -/
theorem theorem42_finite_step_zero {Φ_star : ℝ}
    (hbdd : ∃ R : ℝ, 0 ≤ R ∧ ∀ k ω, ‖z k ω‖ ≤ R)
    (hkl : HasExpectationKLExponent P μ z Φ_star 0)
    (hge : ∃ m₁ : ℕ, ∀ k ≥ m₁, Φ_star ≤ ∫ ω, (P.fullObj (z k ω)).toReal ∂μ) :
    ∃ m : ℕ, ∀ k ≥ m, ∫ ω, (P.fullObj (z k ω)).toReal ∂μ = Φ_star := by
  obtain ⟨m₀, hm₀⟩ := theorem42_finite_step_zero_le hass41 hrun hvr hobj_int hε hR_pos hθ hbdd hkl
  obtain ⟨m₁, hm₁⟩ := hge
  exact ⟨max m₀ m₁, fun k hk ↦
    le_antisymm (hm₀ k ((le_max_left m₀ m₁).trans hk)) (hm₁ k ((le_max_right m₀ m₁).trans hk))⟩

/-- **Theorem 4.2(iii) (`\label{th31}`, two-sided `(3.50)` version)**: under the two-sided
non-attainment lower bound `C ≤ 𝔼 ‖subgradBlock ... (k - 1)‖` whenever `𝔼 Φ(z_k) ≠ Φ_star`,
`𝔼 Φ(z_k) = Φ_star` holds after finitely many iterations. -/
theorem theorem42_finite_step_zero_of_twoSided {Φ_star : ℝ}
    (hbdd : ∃ R : ℝ, 0 ≤ R ∧ ∀ k ω, ‖z k ω‖ ≤ R)
    (htwo : ∃ (m₀ : ℕ) (C : ℝ), 0 < C ∧ ∀ k > m₀,
      (∫ ω, (P.fullObj (z k ω)).toReal ∂μ) ≠ Φ_star →
        C ≤ ∫ ω, ‖subgradBlock P sched z estX estY (k - 1) ω‖ ∂μ) :
    ∃ m : ℕ, ∀ k ≥ m, ∫ ω, (P.fullObj (z k ω)).toReal ∂μ = Φ_star := by
  obtain ⟨m₀, C, hC, hbd⟩ := htwo
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_integral_norm_subgradBlock_zero hass41 hrun hvr hobj_int hε hR_pos hθ hbdd).eventually
      (Iio_mem_nhds hC))
  exact ⟨max (m₀ + 1) (N + 1), fun k hk ↦ by
    by_contra hne; linarith [hbd k (by omega) hne, hN (k - 1) (by omega)]⟩

/-! ### 3. Unconditional Finite-Space Corollaries (Theorem 4.2) -/

/-- Unconditional Theorem 4.2(i) (linear rate) on finite probability spaces. -/
theorem theorem42_linear_rate_of_fintype [FiniteDimensional ℝ Ex] [FiniteDimensional ℝ Ey]
    [Finite Ω] [MeasurableSingletonClass Ω] {Φ_star ϑ : ℝ}
    (hbdd : ∃ R : ℝ, 0 ≤ R ∧ ∀ k ω, ‖z k ω‖ ≤ R)
    (hΦ_lim : Tendsto (fun k ↦ ∫ ω, (P.fullObj (z k ω)).toReal ∂μ) atTop (𝓝 Φ_star))
    (hkl : ∀ ω, μ {ω} ≠ 0 → ∀ zStar ∈ PaperLib.Optimization.omegaLimitSet (fun k ↦ z k ω),
      HasKLExponentAt P.fullObj zStar ϑ) (hϑ : ϑ ≤ 1 / 2) :
    ∃ zStar : Ω → BlockSpace Ex Ey, StronglyMeasurable zStar ∧
      (∀ᵐ ω ∂μ, (0 : BlockSpace Ex Ey →L[ℝ] ℝ) ∈
        VariationalAnalysis.limitingSubdiff P.fullObj (zStar ω)) ∧
      ∃ (d₁ τ : ℝ), 0 < d₁ ∧ τ ∈ Set.Ico (1 - ρ) 1 ∧
        ∀ k : ℕ, ∫ ω, ‖z k ω - zStar ω‖ ∂μ ≤ d₁ * τ ^ k :=
  theorem42_linear_rate hass41 hrun hvr hobj_int hε hR_pos hθ hbdd hΦ_lim
    (hasExpectationKLExponent_of_fintype hass41 hrun hvr hobj_int hε hR_pos hθ hbdd hΦ_lim hkl) hϑ

/-- Unconditional Theorem 4.2(ii) (sublinear rate) on finite probability spaces. -/
theorem theorem42_sublinear_rate_of_fintype [FiniteDimensional ℝ Ex] [FiniteDimensional ℝ Ey]
    [Finite Ω] [MeasurableSingletonClass Ω] {Φ_star ϑ : ℝ}
    (hbdd : ∃ R : ℝ, 0 ≤ R ∧ ∀ k ω, ‖z k ω‖ ≤ R)
    (hΦ_lim : Tendsto (fun k ↦ ∫ ω, (P.fullObj (z k ω)).toReal ∂μ) atTop (𝓝 Φ_star))
    (hkl : ∀ ω, μ {ω} ≠ 0 → ∀ zStar ∈ PaperLib.Optimization.omegaLimitSet (fun k ↦ z k ω),
      HasKLExponentAt P.fullObj zStar ϑ) (hϑ : 1 / 2 < ϑ) :
    ∃ zStar : Ω → BlockSpace Ex Ey, StronglyMeasurable zStar ∧
      (∀ᵐ ω ∂μ, (0 : BlockSpace Ex Ey →L[ℝ] ℝ) ∈
        VariationalAnalysis.limitingSubdiff P.fullObj (zStar ω)) ∧
      ∃ d₂ : ℝ, 0 < d₂ ∧ ∀ k : ℕ, 1 ≤ k →
        ∫ ω, ‖z k ω - zStar ω‖ ∂μ ≤ d₂ * (k : ℝ) ^ (-(1 - ϑ) / (2 * ϑ - 1)) :=
  theorem42_sublinear_rate hass41 hrun hvr hobj_int hε hR_pos hθ hbdd hΦ_lim
    (hasExpectationKLExponent_of_fintype hass41 hrun hvr hobj_int hε hR_pos hθ hbdd hΦ_lim hkl) hϑ

end RateTheorems

end Papers.arxiv_2307_05287
