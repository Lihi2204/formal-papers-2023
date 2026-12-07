module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "A Probabilistic
   Model for Data Redundancy in the Feature Domain", arXiv:2309.13657 (v1),
   https://arxiv.org/abs/2309.13657. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13657.ConflictConstraintBounds
public import Papers.arxiv_2309_13657.GoodnessThresholdBound

/-!
# Theorem 1 Lower Bound on Nice Feature Subset Cardinality

This module completes the formalization of Theorem 1 (equations `(2.2)`–`(2.3)`, `main.tex`,
lines 245–253 and 323–344) from Ghurumuruhan Ganesan, *"A Probabilistic Model for Data
Redundancy in the Feature Domain"* (`arXiv:2309.13657v1`), under standard Lean axioms:

1. **Deterministic threshold bridge (equation `(2.10)`)**:
   - `exists_niceFeatureSet_of_threshold`: combining Lemma 2 with
     `badFractionAll_conflictConstraint_le` and
     `isNiceFeatureSet_of_isMutuallyGood_isConstrainedSet` to produce a nice feature set of
     cardinality $L \ge 1$ whenever $(1 - p)^{L - 1} / 4 > 2(L - 1)\tau / m^{1 - \gamma}$.
2. **Closed-form asymptotic threshold & parameter estimates (equations `(2.11)`–`(2.12)`)**:
   - `lowerBoundThreshold`: explicit finite threshold $M_0(\delta_1, \delta_2) \ge 2$ without
     non-constructive choice leakage.
   - `one_sub_rpow_threshold_eq` and `lowerBound_theta_pos`: exact continuous-threshold identity
     $m (1 - p)^R = m^{2\delta} \cdot (4\tau / p)$ and positivity of
     $\theta = 1 - 2\delta + \frac{\log(p / (4\tau))}{\log m}$.
3. **Theorem 1 lower bound (equations `(2.2)`–`(2.3)`) and non-vacuity witness**:
   - `thm_red_free_lower_bound_without_tau_upper`: exact literal display (2.3) with
     $\delta = (1 - \delta_2) / 4$ for all $m \ge M_0(\delta_1, \delta_2)$ and
     $p \in [m^{-\delta_1}, 1)$, using only $\tau \ge 1$.
   - `thm_red_free_lower_bound`, `thm_red_free_lower_bound_of_one_le_maxConflictCard`, and
     `thm_red_free_lower_bound_exists`: full Theorem 1 statements matching (2.2)–(2.3) literally
     (including $\theta > 0$ from $\tau \le m^{\delta_2}$ and $\max_v \#\mathcal{T}(v) \ge 1$).
   - `thm_red_free_nonvacuity_witness`: explicit concrete witness on the canonical Bernoulli
     product space $\Omega = \mathrm{Sym}^2(\mathrm{Fin}\,m) \to \mathbb{N}$ with loop-free
     consistent cyclic conflicts $\mathcal{T}(v) = \{(v + 1) \bmod m,\, (v + m - 1) \bmod m\}$
     verifying joint satisfiability of both (2.1) repaired and literal (2.3) in the strictly
     positive threshold regime $R > 1$.
-/

public section

open MeasureTheory ProbabilityTheory Real Set Finset SimpleGraph
open scoped ProbabilityTheory NNReal ENNReal

namespace Papers.arxiv_2309_13657

/-! ### Section 1: Deterministic Threshold Bridge (equation `(2.10)`) -/

/-- **Deterministic threshold bridge** (equation `(2.10)`, `main.tex`,
lines 323–326): on the good event where `maxConflictCard T ≤ τ * m ^ γ` and
`goodFractionAll (graphGoodness (correlationGraph x)) (L - 1) ≥ (1 - p) ^ (L - 1) / 4`, the
threshold inequality `(2 * (L - 1) * τ) / m ^ (1 - γ) < (1 - p) ^ (L - 1) / 4` implies
`L ≤ maxNiceSetCard x T`. -/
theorem exists_niceFeatureSet_of_threshold {m L : ℕ} {p : unitInterval}
    {x : Sym2 (Fin m) → ℕ} {T : Fin m → Finset (Fin m)} {τ γ : ℝ}
    (hm : 1 ≤ m) (hL : 1 ≤ L) (hT_cons : IsConsistentConflict T)
    (hx01 : ∀ u v : Fin m, u ≠ v → x s(u, v) = 0 ∨ x s(u, v) = 1)
    (hτ : 1 ≤ τ) (hmγ : 1 ≤ (m : ℝ) ^ γ)
    (hmax : (maxConflictCard T : ℝ) ≤ τ * (m : ℝ) ^ γ)
    (hp_low : (1 - (p : ℝ)) ^ (L - 1) / 4 ≤
      goodFractionAll (graphGoodness (correlationGraph x)) (L - 1))
    (hthresh : (2 * ((L - 1 : ℕ) : ℝ) * τ) / (m : ℝ) ^ (1 - γ) <
      (1 - (p : ℝ)) ^ (L - 1) / 4) :
    L ≤ maxNiceSetCard x T := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have hq_le : badFractionAll (conflictConstraint T) ({1} : Set ℕ) (L - 1) ≤
      (2 * ((L - 1 : ℕ) : ℝ) * τ) / (m : ℝ) ^ (1 - γ) :=
    badFractionAll_conflictConstraint_le hm hτ hmγ hmax (L - 1)
  have hpq : badFractionAll (conflictConstraint T) ({1} : Set ℕ) (L - 1) <
      goodFractionAll (graphGoodness (correlationGraph x)) (L - 1) :=
    hq_le.trans_lt (hthresh.trans_le hp_low)
  obtain ⟨D, hD_card, hD_good, hD_con⟩ :=
    exists_mutuallyGood_constrained_of_goodFractionAll_gt
      (isGoodnessFunction_graphGoodness (correlationGraph x))
      (isStepExtensibleConstraint_conflictConstraint hT_cons)
      (isExteriorGoodnessConstraint_conflictConstraint _ _) hL hpq
  have hD_nice : IsNiceFeatureSet x T D :=
    isNiceFeatureSet_of_isMutuallyGood_isConstrainedSet hx01 hD_good hD_con
  exact hD_card ▸ card_le_maxNiceSetCard_of_isNiceFeatureSet hD_nice

/-! ### Section 2: Analytic Threshold & Continuous Parameter Estimates -/

private lemma log_le_rpow_div {x α : ℝ} (hx : 1 ≤ x) (hα : 0 < α) :
    Real.log x ≤ x ^ α / α := by
  have hx_pos : 0 < x := by linarith
  have hxα_pos : 0 < x ^ α := Real.rpow_pos_of_pos hx_pos α
  have hlog : Real.log (x ^ α) ≤ x ^ α - 1 := Real.log_le_sub_one_of_pos hxα_pos
  rw [Real.log_rpow hx_pos] at hlog
  rw [le_div_iff₀ hα]
  linarith

private lemma exp_neg_le_factorial_div_pow {y : ℝ} (hy : 0 < y) (N : ℕ) :
    Real.exp (-y) ≤ (N.factorial : ℝ) / y ^ N := by
  have hsum := Real.sum_le_exp_of_nonneg hy.le (N + 1)
  have hterm : y ^ N / (N.factorial : ℝ) ≤ Real.exp y :=
    (Finset.single_le_sum (fun _ _ ↦ by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_self N))).trans hsum
  have hfact_pos : (0 : ℝ) < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
  have hyN_pos : (0 : ℝ) < y ^ N := pow_pos hy N
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos y) hyN_pos]
  have hmul : y ^ N ≤ Real.exp y * (N.factorial : ℝ) := (div_le_iff₀ hfact_pos).mp hterm
  linarith

private lemma abs_log_one_sub_gt {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    p < |Real.log (1 - p)| := by
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp1
  have hlog_neg : Real.log (1 - p) < 0 := Real.log_neg h1p_pos (by linarith)
  have hlt : Real.log (1 - p) < (1 - p) - 1 := Real.log_lt_sub_one_of_pos h1p_pos (by linarith)
  rw [abs_of_neg hlog_neg]
  linarith

private lemma const_mul_log_le_rpow {m : ℕ} {c a : ℝ} (hc : 0 < c) (ha : 0 < a)
    (hm : (⌈(2 * c / a) ^ (2 / a)⌉₊ + 1 : ℝ) ≤ (m : ℝ)) :
    c * Real.log (m : ℝ) ≤ (m : ℝ) ^ a := by
  have hm1 : (1 : ℝ) < (m : ℝ) := by
    have hceil_pos : (0 : ℝ) < (⌈(2 * c / a) ^ (2 / a)⌉₊ : ℝ) := by
      exact_mod_cast Nat.ceil_pos.mpr (by positivity)
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := zero_lt_one.trans hm1
  have hbase : (2 * c / a) ^ (2 / a) ≤ (m : ℝ) := by
    linarith [Nat.le_ceil ((2 * c / a) ^ (2 / a))]
  have hrpow : 2 * c / a ≤ (m : ℝ) ^ (a / 2) := by
    calc
      2 * c / a = ((2 * c / a) ^ (2 / a)) ^ (a / 2) := by
        rw [← Real.rpow_mul (by positivity), div_mul_div_comm,
          mul_comm (2 : ℝ) a, div_self (by positivity), Real.rpow_one]
      _ ≤ (m : ℝ) ^ (a / 2) := Real.rpow_le_rpow (by positivity) hbase (by positivity)
  calc
    c * Real.log (m : ℝ) ≤ c * ((m : ℝ) ^ (a / 2) / (a / 2)) := by
        gcongr
        exact log_le_rpow_div hm1.le (by positivity)
    _ = (2 * c / a) * (m : ℝ) ^ (a / 2) := by field_simp [ha.ne']
    _ ≤ (m : ℝ) ^ (a / 2) * (m : ℝ) ^ (a / 2) := by gcongr
    _ = (m : ℝ) ^ (a / 2 + a / 2) := (Real.rpow_add hm_pos _ _).symm
    _ = (m : ℝ) ^ a := by ring_nf

/-- Explicit large-`m` threshold `M₀(δ₁, δ₂)` ensuring all deterministic and concentration
estimates in the lower bound hold for `m ≥ M₀(δ₁, δ₂)`. -/
noncomputable def lowerBoundThreshold (δ₁ δ₂ : ℝ) : ℕ :=
  let δ := (1 - δ₂) / 4
  let γ₀ := (3 / 8) * (1 - δ₂)
  let α₁ := 1 - δ₁
  let α₂ := 2 * δ - γ₀
  let ε := 2 * δ - δ₁
  let β := γ₀ - δ
  let N := ⌈(2 + δ + δ₁) / (2 * δ)⌉₊ + 1
  let rem := 1 - 2 * δ - δ₁ - δ₂
  let M₁ := max 2 (⌈(4 / α₁) ^ (2 / α₁)⌉₊ + 1)
  let M₂ := max 2 (⌈(4 / α₂) ^ (2 / α₂)⌉₊ + 1)
  let M₃ := max 2 (⌈(1024 / ε ^ 2) ^ (2 / ε)⌉₊ + 1)
  let M₄ := max 2 (2 * N.factorial * 64 ^ N + 1)
  let M₅ := max 2 (⌈(2 : ℝ) ^ (1 / β)⌉₊ + 1)
  let M₆ := max 2 (⌈Real.exp (Real.log 4 / rem)⌉₊ + 1)
  max M₁ (max M₂ (max M₃ (max M₄ (max M₅ M₆))))

theorem lowerBoundThreshold_def (δ₁ δ₂ : ℝ) :
    lowerBoundThreshold δ₁ δ₂ =
      let δ := (1 - δ₂) / 4
      let γ₀ := (3 / 8) * (1 - δ₂)
      let α₁ := 1 - δ₁
      let α₂ := 2 * δ - γ₀
      let ε := 2 * δ - δ₁
      let β := γ₀ - δ
      let N := ⌈(2 + δ + δ₁) / (2 * δ)⌉₊ + 1
      let rem := 1 - 2 * δ - δ₁ - δ₂
      let M₁ := max 2 (⌈(4 / α₁) ^ (2 / α₁)⌉₊ + 1)
      let M₂ := max 2 (⌈(4 / α₂) ^ (2 / α₂)⌉₊ + 1)
      let M₃ := max 2 (⌈(1024 / ε ^ 2) ^ (2 / ε)⌉₊ + 1)
      let M₄ := max 2 (2 * N.factorial * 64 ^ N + 1)
      let M₅ := max 2 (⌈(2 : ℝ) ^ (1 / β)⌉₊ + 1)
      let M₆ := max 2 (⌈Real.exp (Real.log 4 / rem)⌉₊ + 1)
      max M₁ (max M₂ (max M₃ (max M₄ (max M₅ M₆)))) := by
  rfl

theorem two_le_lowerBoundThreshold (δ₁ δ₂ : ℝ) : 2 ≤ lowerBoundThreshold δ₁ δ₂ := by
  rw [lowerBoundThreshold_def]
  exact le_trans (le_max_left 2 _) (le_max_left _ _)

private lemma lowerBoundThreshold_spec {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    (hsum : 2 * δ₁ + δ₂ < 1) {m : ℕ} (hm : lowerBoundThreshold δ₁ δ₂ ≤ m) :
    let δ := (1 - δ₂) / 4
    let γ₀ := (3 / 8) * (1 - δ₂)
    2 * ((m : ℝ) ^ δ₁ * Real.log (m : ℝ)) ≤ (m : ℝ) ∧
    2 * Real.log (m : ℝ) ≤ (m : ℝ) ^ (2 * δ - γ₀) ∧
    2 * ((m : ℝ) ^ δ₁ * Real.log (m : ℝ)) *
      Real.exp ((m : ℝ) ^ δ₁ * (Real.log (m : ℝ)) ^ 2 - (1 / 32) * (m : ℝ) ^ (2 * δ)) ≤
      1 / (m : ℝ) ^ δ - 1 / (m : ℝ) ^ γ₀ := by
  intro δ γ₀
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hα₁ : 0 < 1 - δ₁ := by linarith
  have hα₂ : 0 < 2 * δ - γ₀ := by dsimp only [δ, γ₀]; linarith
  have hε : 0 < 2 * δ - δ₁ := by dsimp only [δ]; linarith
  have hβ : 0 < γ₀ - δ := by dsimp only [δ, γ₀]; linarith
  let α₁ := 1 - δ₁
  let α₂ := 2 * δ - γ₀
  let ε := 2 * δ - δ₁
  let β := γ₀ - δ
  let N := ⌈(2 + δ + δ₁) / (2 * δ)⌉₊ + 1
  let M₁ := max 2 (⌈(4 / α₁) ^ (2 / α₁)⌉₊ + 1)
  let M₂ := max 2 (⌈(4 / α₂) ^ (2 / α₂)⌉₊ + 1)
  let M₃ := max 2 (⌈(1024 / ε ^ 2) ^ (2 / ε)⌉₊ + 1)
  let M₄ := max 2 (2 * N.factorial * 64 ^ N + 1)
  let M₅ := max 2 (⌈(2 : ℝ) ^ (1 / β)⌉₊ + 1)
  rw [lowerBoundThreshold_def] at hm
  have hm_M₁ : M₁ ≤ m := le_trans (le_max_left _ _) hm
  have hm_M₂ : M₂ ≤ m := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hm)
  have hm_M₃ : M₃ ≤ m :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hm))
  have hm_M₄ : M₄ ≤ m :=
    le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hm)))
  have hm_M₅ : M₅ ≤ m :=
    le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hm))))
  have hm2 : 2 ≤ m := le_trans (le_max_left 2 _) hm_M₁
  have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast hm2
  have hm_pos : (0 : ℝ) < (m : ℝ) := zero_lt_one.trans hm1
  have h2m_le : 2 * ((m : ℝ) ^ δ₁ * Real.log (m : ℝ)) ≤ (m : ℝ) := by
    have hm1_bound : (⌈(2 * 2 / α₁) ^ (2 / α₁)⌉₊ + 1 : ℝ) ≤ (m : ℝ) := by
      have h' : (⌈(4 / α₁) ^ (2 / α₁)⌉₊ + 1 : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast (le_trans (le_max_right 2 _) hm_M₁)
      simpa [show (2 * 2 : ℝ) / α₁ = 4 / α₁ by ring] using h'
    have hlog := const_mul_log_le_rpow (by norm_num : (0 : ℝ) < 2) hα₁ hm1_bound
    calc
      2 * ((m : ℝ) ^ δ₁ * Real.log (m : ℝ)) = (m : ℝ) ^ δ₁ * (2 * Real.log (m : ℝ)) := by ring
      _ ≤ (m : ℝ) ^ δ₁ * (m : ℝ) ^ (1 - δ₁) := by gcongr
      _ = (m : ℝ) ^ (δ₁ + (1 - δ₁)) := (Real.rpow_add hm_pos _ _).symm
      _ = (m : ℝ) := by ring_nf; exact Real.rpow_one _
  have h2log_le : 2 * Real.log (m : ℝ) ≤ (m : ℝ) ^ (2 * δ - γ₀) := by
    have hm2_bound : (⌈(2 * 2 / α₂) ^ (2 / α₂)⌉₊ + 1 : ℝ) ≤ (m : ℝ) := by
      have h' : (⌈(4 / α₂) ^ (2 / α₂)⌉₊ + 1 : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast (le_trans (le_max_right 2 _) hm_M₂)
      simpa [show (2 * 2 : ℝ) / α₂ = 4 / α₂ by ring] using h'
    exact const_mul_log_le_rpow (by norm_num : (0 : ℝ) < 2) hα₂ hm2_bound
  have hexp_arg : (m : ℝ) ^ δ₁ * (Real.log (m : ℝ)) ^ 2 - (1 / 32) * (m : ℝ) ^ (2 * δ) ≤
      -(1 / 64) * (m : ℝ) ^ (2 * δ) := by
    have hm3_bound : (⌈(1024 / ε ^ 2) ^ (2 / ε)⌉₊ + 1 : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (le_trans (le_max_right 2 _) hm_M₃)
    have hbase : (1024 / ε ^ 2) ^ (2 / ε) ≤ (m : ℝ) := by
      linarith [Nat.le_ceil ((1024 / ε ^ 2) ^ (2 / ε))]
    have hrpow : 1024 / ε ^ 2 ≤ (m : ℝ) ^ (ε / 2) := by
      calc
        1024 / ε ^ 2 = ((1024 / ε ^ 2) ^ (2 / ε)) ^ (ε / 2) := by
          rw [← Real.rpow_mul (by positivity), div_mul_div_comm,
            mul_comm (2 : ℝ) ε, div_self (by positivity), Real.rpow_one]
        _ ≤ (m : ℝ) ^ (ε / 2) := Real.rpow_le_rpow (by positivity) hbase (by positivity)
    have hlog_sq : (Real.log (m : ℝ)) ^ 2 ≤ (16 / ε ^ 2) * (m : ℝ) ^ (ε / 2) := by
      have hlog1 : Real.log (m : ℝ) ≤ (4 / ε) * (m : ℝ) ^ (ε / 4) := by
        calc
          Real.log (m : ℝ) ≤ (m : ℝ) ^ (ε / 4) / (ε / 4) := log_le_rpow_div hm1.le (by positivity)
          _ = (4 / ε) * (m : ℝ) ^ (ε / 4) := by field_simp [hε.ne']
      calc
        (Real.log (m : ℝ)) ^ 2 ≤ ((4 / ε) * (m : ℝ) ^ (ε / 4)) ^ 2 := by gcongr
        _ = (16 / ε ^ 2) * ((m : ℝ) ^ (ε / 4) * (m : ℝ) ^ (ε / 4)) := by
            field_simp [hε.ne']; ring
        _ = (16 / ε ^ 2) * (m : ℝ) ^ (ε / 2) := by
            rw [← Real.rpow_add hm_pos]; ring_nf
    have hquad : (m : ℝ) ^ δ₁ * (Real.log (m : ℝ)) ^ 2 ≤ (1 / 64) * (m : ℝ) ^ (2 * δ) := by
      calc
        (m : ℝ) ^ δ₁ * (Real.log (m : ℝ)) ^ 2
          ≤ (m : ℝ) ^ δ₁ * ((16 / ε ^ 2) * (m : ℝ) ^ (ε / 2)) := by gcongr
        _ = (1 / 64) * ((1024 / ε ^ 2) * ((m : ℝ) ^ δ₁ * (m : ℝ) ^ (ε / 2))) := by ring
        _ ≤ (1 / 64) * ((m : ℝ) ^ (ε / 2) * ((m : ℝ) ^ δ₁ * (m : ℝ) ^ (ε / 2))) := by gcongr
        _ = (1 / 64) * (m : ℝ) ^ (ε / 2 + (δ₁ + ε / 2)) := by
            rw [← Real.rpow_add hm_pos, ← Real.rpow_add hm_pos]
        _ = (1 / 64) * (m : ℝ) ^ (2 * δ) := by dsimp only [ε]; ring_nf
    linarith
  have hzeta_le :
      2 * ((m : ℝ) ^ δ₁ * Real.log (m : ℝ)) *
        Real.exp ((m : ℝ) ^ δ₁ * (Real.log (m : ℝ)) ^ 2 - (1 / 32) * (m : ℝ) ^ (2 * δ)) ≤
      (1 / 2) * (1 / (m : ℝ) ^ δ) := by
    have hy_pos : 0 < (1 / 64) * (m : ℝ) ^ (2 * δ) := by positivity
    have hexp_fact :
        Real.exp (-((1 / 64) * (m : ℝ) ^ (2 * δ))) ≤
          (N.factorial : ℝ) * 64 ^ N * (m : ℝ) ^ (-(2 + δ + δ₁)) := by
      have h1 := exp_neg_le_factorial_div_pow hy_pos N
      have hpow_eq : ((1 / 64) * (m : ℝ) ^ (2 * δ)) ^ N =
          (1 / 64 : ℝ) ^ N * (m : ℝ) ^ (2 * δ * (N : ℝ)) := by
        rw [mul_pow, ← Real.rpow_natCast ((m : ℝ) ^ (2 * δ)) N, ← Real.rpow_mul hm_pos.le]
      have hN_ge : 2 + δ + δ₁ ≤ 2 * δ * (N : ℝ) := by
        have hceil : (2 + δ + δ₁) / (2 * δ) ≤ (N : ℝ) := by
          have h := Nat.le_ceil ((2 + δ + δ₁) / (2 * δ))
          dsimp only [N]; push_cast; linarith
        have hmul := (div_le_iff₀ (by positivity : 0 < 2 * δ)).mp hceil
        linarith
      have hrpow_le : (m : ℝ) ^ (2 + δ + δ₁) ≤ (m : ℝ) ^ (2 * δ * (N : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hm1.le hN_ge
      calc
        Real.exp (-((1 / 64) * (m : ℝ) ^ (2 * δ)))
          ≤ (N.factorial : ℝ) / ((1 / 64) * (m : ℝ) ^ (2 * δ)) ^ N := h1
        _ = (N.factorial : ℝ) * 64 ^ N / (m : ℝ) ^ (2 * δ * (N : ℝ)) := by
            rw [hpow_eq]; field_simp; rw [← mul_pow]; norm_num
        _ ≤ (N.factorial : ℝ) * 64 ^ N / (m : ℝ) ^ (2 + δ + δ₁) := by gcongr
        _ = (N.factorial : ℝ) * 64 ^ N * (m : ℝ) ^ (-(2 + δ + δ₁)) := by
            rw [Real.rpow_neg hm_pos.le, div_eq_mul_inv]
    have hm_le_pow : (m : ℝ) ≤ (m : ℝ) ^ (1 + δ₁) := by
      conv_lhs => rw [← Real.rpow_one (m : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hm1.le (by linarith)
    have hM₄_bound : 2 * (N.factorial : ℝ) * 64 ^ N ≤ (m : ℝ) := by
      have h1 : (2 * N.factorial * 64 ^ N + 1 : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast (le_trans (le_max_right 2 _) hm_M₄)
      linarith
    calc
      2 * ((m : ℝ) ^ δ₁ * Real.log (m : ℝ)) *
          Real.exp ((m : ℝ) ^ δ₁ * (Real.log (m : ℝ)) ^ 2 - (1 / 32) * (m : ℝ) ^ (2 * δ))
        ≤ (m : ℝ) ^ (1 + δ₁) * Real.exp (-((1 / 64) * (m : ℝ) ^ (2 * δ))) := by
            refine mul_le_mul (h2m_le.trans hm_le_pow)
              (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by positivity)
      _ ≤ (m : ℝ) ^ (1 + δ₁) * ((N.factorial : ℝ) * 64 ^ N * (m : ℝ) ^ (-(2 + δ + δ₁))) := by
            gcongr
      _ = ((N.factorial : ℝ) * 64 ^ N) * ((m : ℝ) ^ (1 + δ₁) * (m : ℝ) ^ (-(2 + δ + δ₁))) := by
            ring
      _ = ((N.factorial : ℝ) * 64 ^ N) * (m : ℝ) ^ (-(1 + δ)) := by
            rw [← Real.rpow_add hm_pos]; ring_nf
      _ = ((N.factorial : ℝ) * 64 ^ N / (m : ℝ)) * (1 / (m : ℝ) ^ δ) := by
            rw [Real.rpow_neg hm_pos.le, Real.rpow_add hm_pos, Real.rpow_one]; field_simp
      _ ≤ (1 / 2) * (1 / (m : ℝ) ^ δ) :=
            mul_le_mul_of_nonneg_right ((div_le_iff₀ hm_pos).mpr (by linarith)) (by positivity)
  have hmγ₀_le : 1 / (m : ℝ) ^ γ₀ ≤ (1 / 2) * (1 / (m : ℝ) ^ δ) := by
    have h1 : (⌈(2 : ℝ) ^ (1 / β)⌉₊ + 1 : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (le_trans (le_max_right 2 _) hm_M₅)
    have hbase : (2 : ℝ) ^ (1 / β) ≤ (m : ℝ) := by linarith [Nat.le_ceil ((2 : ℝ) ^ (1 / β))]
    have hrpow : (2 : ℝ) ≤ (m : ℝ) ^ β := by
      calc
        (2 : ℝ) = ((2 : ℝ) ^ (1 / β)) ^ β := by
          rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hβ.ne', Real.rpow_one]
        _ ≤ (m : ℝ) ^ β := Real.rpow_le_rpow (by positivity) hbase hβ.le
    have hmul : 2 * (m : ℝ) ^ δ ≤ (m : ℝ) ^ γ₀ := by
      calc
        2 * (m : ℝ) ^ δ ≤ (m : ℝ) ^ β * (m : ℝ) ^ δ := by gcongr
        _ = (m : ℝ) ^ (β + δ) := (Real.rpow_add hm_pos _ _).symm
        _ = (m : ℝ) ^ γ₀ := by dsimp only [β]; ring_nf
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hm_pos γ₀)]
    calc
      1 = 2 * ((1 / 2) * 1) := by ring
      _ ≤ 2 * ((1 / 2) * ((1 / (m : ℝ) ^ δ) * (m : ℝ) ^ δ)) := by
            rw [one_div_mul_cancel (Real.rpow_pos_of_pos hm_pos δ).ne']
      _ = ((1 / 2) * (1 / (m : ℝ) ^ δ)) * (2 * (m : ℝ) ^ δ) := by ring
      _ ≤ ((1 / 2) * (1 / (m : ℝ) ^ δ)) * (m : ℝ) ^ γ₀ := by gcongr
  exact ⟨h2m_le, h2log_le, by linarith⟩

/-- **Parameter estimate `(2.11)` (`main.tex`, lines 333–336)** for the exact
continuous threshold `R = (1 - 2 * δ) * (log m / |log(1 - p)|) - log(4 * τ / p) / |log(1 - p)|`:
`(1 - p) ^ R = (4 * τ / p) * m ^ (-(1 - 2 * δ))` and
`m * (1 - p) ^ R = m ^ (2 * δ) * (4 * τ / p)`. -/
theorem one_sub_rpow_threshold_eq {m : ℕ} {p : unitInterval} {τ δ : ℝ}
    (hm : 1 ≤ m) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hτ : 0 < τ) :
    let R := (1 - 2 * δ) * (Real.log (m : ℝ) / |Real.log (1 - (p : ℝ))|) -
      Real.log (4 * τ / (p : ℝ)) / |Real.log (1 - (p : ℝ))|
    (1 - (p : ℝ)) ^ R = (4 * τ / (p : ℝ)) * (m : ℝ) ^ (-(1 - 2 * δ)) ∧
    (m : ℝ) * (1 - (p : ℝ)) ^ R = (m : ℝ) ^ (2 * δ) * (4 * τ / (p : ℝ)) := by
  intro R
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have h1p_pos : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  have hlog1p_neg : Real.log (1 - (p : ℝ)) < 0 := Real.log_neg h1p_pos (by linarith)
  have habs : |Real.log (1 - (p : ℝ))| = -Real.log (1 - (p : ℝ)) := abs_of_neg hlog1p_neg
  have hdiv_neg : Real.log (1 - (p : ℝ)) / |Real.log (1 - (p : ℝ))| = -1 := by
    rw [habs, div_neg, div_self hlog1p_neg.ne]
  have harg : Real.log (1 - (p : ℝ)) * R =
      Real.log (4 * τ / (p : ℝ)) + -(1 - 2 * δ) * Real.log (m : ℝ) := by
    dsimp only [R]
    calc
      Real.log (1 - (p : ℝ)) *
          ((1 - 2 * δ) * (Real.log (m : ℝ) / |Real.log (1 - (p : ℝ))|) -
            Real.log (4 * τ / (p : ℝ)) / |Real.log (1 - (p : ℝ))|)
        = (1 - 2 * δ) * Real.log (m : ℝ) *
              (Real.log (1 - (p : ℝ)) / |Real.log (1 - (p : ℝ))|) -
            Real.log (4 * τ / (p : ℝ)) *
              (Real.log (1 - (p : ℝ)) / |Real.log (1 - (p : ℝ))|) := by ring
      _ = Real.log (4 * τ / (p : ℝ)) + -(1 - 2 * δ) * Real.log (m : ℝ) := by
            rw [hdiv_neg]; ring
  have hrpow : (1 - (p : ℝ)) ^ R = (4 * τ / (p : ℝ)) * (m : ℝ) ^ (-(1 - 2 * δ)) := by
    rw [Real.rpow_def_of_pos h1p_pos, harg, Real.exp_add,
      Real.exp_log (by positivity), Real.rpow_def_of_pos hm_pos, mul_comm (Real.log (m : ℝ))]
  refine ⟨hrpow, ?_⟩
  calc
    (m : ℝ) * (1 - (p : ℝ)) ^ R
      = ((m : ℝ) ^ (1 : ℝ) * (m : ℝ) ^ (-(1 - 2 * δ))) * (4 * τ / (p : ℝ)) := by
          rw [hrpow, Real.rpow_one]; ring
    _ = (m : ℝ) ^ (1 + -(1 - 2 * δ)) * (4 * τ / (p : ℝ)) := by
          rw [← Real.rpow_add hm_pos]
    _ = (m : ℝ) ^ (2 * δ) * (4 * τ / (p : ℝ)) := by ring_nf

/-- Positivity of the continuous threshold slope `θ = 1 - 2 * δ + log(p / (4 * τ)) / log m`
(`main.tex`, line 332) under `lowerBoundThreshold δ₁ δ₂ ≤ m`, `(m : ℝ) ^ (-δ₁) ≤ p`, and
`τ ≤ (m : ℝ) ^ δ₂`. -/
theorem lowerBound_theta_pos {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (hsum : 2 * δ₁ + δ₂ < 1)
    {m : ℕ} (hm : lowerBoundThreshold δ₁ δ₂ ≤ m) {p : unitInterval}
    (hp_low : (m : ℝ) ^ (-δ₁) ≤ (p : ℝ)) {τ : ℝ} (hτ : 0 < τ) (hτ2 : τ ≤ (m : ℝ) ^ δ₂) :
    let δ := (1 - δ₂) / 4
    0 < 1 - 2 * δ + Real.log ((p : ℝ) / (4 * τ)) / Real.log (m : ℝ) := by
  intro δ
  have hm2 : 2 ≤ m := (two_le_lowerBoundThreshold δ₁ δ₂).trans hm
  have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast hm2
  have hm_pos : (0 : ℝ) < (m : ℝ) := zero_lt_one.trans hm1
  have hlogm : 0 < Real.log (m : ℝ) := Real.log_pos hm1
  have hrem : 0 < 1 - 2 * δ - δ₁ - δ₂ := by dsimp only [δ]; linarith
  have hm_M₆ : max 2 (⌈Real.exp (Real.log 4 / (1 - 2 * δ - δ₁ - δ₂))⌉₊ + 1) ≤ m := by
    rw [lowerBoundThreshold_def] at hm
    exact le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hm))))
  have hgt : Real.exp (Real.log 4 / (1 - 2 * δ - δ₁ - δ₂)) < (m : ℝ) := by
    have h1 : (⌈Real.exp (Real.log 4 / (1 - 2 * δ - δ₁ - δ₂))⌉₊ + 1 : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (le_trans (le_max_right 2 _) hm_M₆)
    linarith [Nat.le_ceil (Real.exp (Real.log 4 / (1 - 2 * δ - δ₁ - δ₂)))]
  have hlog4 : Real.log 4 < (1 - 2 * δ - δ₁ - δ₂) * Real.log (m : ℝ) := by
    have h := Real.log_lt_log (Real.exp_pos _) hgt
    rw [Real.log_exp, div_lt_iff₀ hrem] at h
    linarith
  have hquot_ge : (m : ℝ) ^ (-δ₁ - δ₂) / 4 ≤ (p : ℝ) / (4 * τ) := by
    have h1 : (m : ℝ) ^ (-δ₁ - δ₂) ≤ (p : ℝ) / τ := by
      calc
        (m : ℝ) ^ (-δ₁ - δ₂) = (m : ℝ) ^ (-δ₁) / (m : ℝ) ^ δ₂ := Real.rpow_sub hm_pos _ _
        _ ≤ (p : ℝ) / τ := div_le_div₀ (unitInterval.nonneg p) hp_low hτ hτ2
    calc
      (m : ℝ) ^ (-δ₁ - δ₂) / 4 ≤ ((p : ℝ) / τ) / 4 := div_le_div_of_nonneg_right h1 (by norm_num)
      _ = (p : ℝ) / (4 * τ) := by ring
  have hlog_ge : (-δ₁ - δ₂) * Real.log (m : ℝ) - Real.log 4 ≤
      Real.log ((p : ℝ) / (4 * τ)) := by
    have h := Real.log_le_log (by positivity) hquot_ge
    rw [Real.log_div (Real.rpow_pos_of_pos hm_pos _).ne' (by norm_num), Real.log_rpow hm_pos] at h
    linarith
  have hdiv : -(δ₁ + δ₂) - Real.log 4 / Real.log (m : ℝ) ≤
      Real.log ((p : ℝ) / (4 * τ)) / Real.log (m : ℝ) := by
    rw [le_div_iff₀ hlogm]
    have h4 : Real.log 4 / Real.log (m : ℝ) * Real.log (m : ℝ) = Real.log 4 :=
      div_mul_cancel₀ _ hlogm.ne'
    linarith
  have h4_lt : Real.log 4 / Real.log (m : ℝ) < 1 - 2 * δ - δ₁ - δ₂ :=
    (div_lt_iff₀ hlogm).mpr (by linarith)
  linarith

/-! ### Section 3: Theorem 1 Lower Bound (equations (2.2)–(2.3)) -/

/-- **Generalization of Theorem 1, Part 2** (equation (2.3), `main.tex`, lines 245–251): for
`0 < δ₁`, `0 < δ₂`, `2 * δ₁ + δ₂ < 1`, and `m ≥ lowerBoundThreshold δ₁ δ₂`, whenever
`p ≥ m ^ (-δ₁)` (`p < 1`) and `T_conflict` is consistent with integrable maximum cardinality
`1 ≤ τ := 𝔼[max_v #(T_conflict v)]` (without needing `τ ≤ m ^ δ₂`), setting
`δ = (1 - δ₂) / 4 > 0`, with probability at least `1 - 1 / m ^ δ` we have the exact literal
lower bound (2.3):
`N_m ≥ (1 - 2 * δ) * (log m / |log(1 - p)|) - log(4 * τ / p) / |log(1 - p)|`. -/
theorem thm_red_free_lower_bound_without_tau_upper {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {p : unitInterval} {P : Measure Ω} {X : Sym2 (Fin m) → Ω → ℕ}
    (hX : IsBernoulliEdgeFamily m p P X) (T_conflict : Ω → Fin m → Finset (Fin m))
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (hsum : 2 * δ₁ + δ₂ < 1)
    (hm : lowerBoundThreshold δ₁ δ₂ ≤ m)
    (hp_low : (m : ℝ) ^ (-δ₁) ≤ (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hT_cons : ∀ ω : Ω, IsConsistentConflict (T_conflict ω))
    (hint : Integrable (fun ω ↦ (maxConflictCard (T_conflict ω) : ℝ)) P)
    (hτ1 : 1 ≤ P[fun ω ↦ (maxConflictCard (T_conflict ω) : ℝ)]) :
    let δ := (1 - δ₂) / 4
    let τ := P[fun ω ↦ (maxConflictCard (T_conflict ω) : ℝ)]
    0 < δ ∧
    1 - 1 / (m : ℝ) ^ δ ≤
      P.real {ω | (1 - 2 * δ) * (Real.log (m : ℝ) / |Real.log (1 - (p : ℝ))|) -
        Real.log (4 * τ / (p : ℝ)) / |Real.log (1 - (p : ℝ))| ≤
          (maxNiceSetCard (X · ω) (T_conflict ω) : ℝ)} := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  set δ : ℝ := (1 - δ₂) / 4
  set γ₀ : ℝ := (3 / 8) * (1 - δ₂)
  set τ : ℝ := P[fun ω ↦ (maxConflictCard (T_conflict ω) : ℝ)]
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hγ₀ : 0 < γ₀ := by dsimp only [γ₀]; linarith
  refine ⟨hδ, ?_⟩
  have hm2 : 2 ≤ m := (two_le_lowerBoundThreshold δ₁ δ₂).trans hm
  have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast hm2
  have hm_pos : (0 : ℝ) < (m : ℝ) := zero_lt_one.trans hm1
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (by omega : 0 < m)
  have hlogm : 0 < Real.log (m : ℝ) := Real.log_pos hm1
  have hp_pos : 0 < (p : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hm_pos (-δ₁)) hp_low
  have h1p_pos : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  have h1p_lt1 : 1 - (p : ℝ) < 1 := sub_lt_self 1 hp_pos
  have habs_pos : 0 < |Real.log (1 - (p : ℝ))| :=
    abs_pos.mpr (Real.log_neg h1p_pos (by linarith)).ne
  obtain ⟨h2m_le, h2log_le, htail_bound⟩ := lowerBoundThreshold_spec hδ₁ hδ₂ hsum hm
  set R : ℝ := (1 - 2 * δ) * (Real.log (m : ℝ) / |Real.log (1 - (p : ℝ))|) -
    Real.log (4 * τ / (p : ℝ)) / |Real.log (1 - (p : ℝ))|
  by_cases hR1 : R ≤ 1
  · have huniv_eq :
        {ω | R ≤ (maxNiceSetCard (X · ω) (T_conflict ω) : ℝ)} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have h1_le_N : (1 : ℝ) ≤ (maxNiceSetCard (X · ω) (T_conflict ω) : ℝ) := by
        exact_mod_cast one_le_maxNiceSetCard (X · ω) (T_conflict ω)
      exact hR1.trans h1_le_N
    have hpos_rpow : 0 ≤ 1 / (m : ℝ) ^ δ := by positivity
    rw [huniv_eq]
    have huniv_one : P.real Set.univ = 1 := by simp
    linarith
  · push Not at hR1
    let L : ℕ := ⌈R⌉₊
    let K : ℕ := L - 1
    have hR_le_L : R ≤ (L : ℝ) := Nat.le_ceil R
    have hL2 : 2 ≤ L := by
      have h1L : (1 : ℝ) < (L : ℝ) := hR1.trans_le hR_le_L
      exact Nat.succ_le_of_lt (by exact_mod_cast h1L)
    have hK1 : 1 ≤ K := by omega
    have hKL : K + 1 = L := Nat.sub_add_cancel (by omega : 1 ≤ L)
    have hK_lt_R : (K : ℝ) < R := by
      have hL_lt : (L : ℝ) < R + 1 := Nat.ceil_lt_add_one (by linarith)
      have hcast : (K : ℝ) = (L : ℝ) - 1 := by
        rw [show K = L - 1 from rfl, Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]
      linarith
    have hlog4_pos : 0 < Real.log (4 * τ / (p : ℝ)) := by
      apply Real.log_pos
      rw [one_lt_div hp_pos]
      linarith
    have hR_lt_logp : R < Real.log (m : ℝ) / (p : ℝ) := by
      have habs_gt : (p : ℝ) < |Real.log (1 - (p : ℝ))| := abs_log_one_sub_gt hp_pos hp1
      have h12δ : 1 - 2 * δ < 1 := by linarith
      have hterm1 :
          (1 - 2 * δ) * (Real.log (m : ℝ) / |Real.log (1 - (p : ℝ))|) <
            Real.log (m : ℝ) / |Real.log (1 - (p : ℝ))| := by
        calc
          (1 - 2 * δ) * (Real.log (m : ℝ) / |Real.log (1 - (p : ℝ))|)
            < 1 * (Real.log (m : ℝ) / |Real.log (1 - (p : ℝ))|) :=
                mul_lt_mul_of_pos_right h12δ (div_pos hlogm habs_pos)
          _ = Real.log (m : ℝ) / |Real.log (1 - (p : ℝ))| := one_mul _
      have hterm2 : 0 < Real.log (4 * τ / (p : ℝ)) / |Real.log (1 - (p : ℝ))| :=
        div_pos hlog4_pos habs_pos
      calc
        R < Real.log (m : ℝ) / |Real.log (1 - (p : ℝ))| := by dsimp only [R]; linarith
        _ < Real.log (m : ℝ) / (p : ℝ) := div_lt_div_of_pos_left hlogm hp_pos habs_gt
    have hK_lt_logp : (K : ℝ) < Real.log (m : ℝ) / (p : ℝ) := hK_lt_R.trans hR_lt_logp
    have hK_lt_bound : (K : ℝ) < (m : ℝ) ^ δ₁ * Real.log (m : ℝ) := by
      have hinv : Real.log (m : ℝ) / (p : ℝ) ≤ (m : ℝ) ^ δ₁ * Real.log (m : ℝ) := by
        calc
          Real.log (m : ℝ) / (p : ℝ) ≤ Real.log (m : ℝ) / (m : ℝ) ^ (-δ₁) :=
            div_le_div_of_nonneg_left hlogm.le (Real.rpow_pos_of_pos hm_pos (-δ₁)) hp_low
          _ = (m : ℝ) ^ δ₁ * Real.log (m : ℝ) := by
            rw [Real.rpow_neg hm_pos.le, div_inv_eq_mul, mul_comm]
      exact hK_lt_logp.trans_le hinv
    have h2Km : 2 * K ≤ m := by
      have hcast : ((2 * K : ℕ) : ℝ) ≤ (m : ℝ) := by push_cast; linarith
      exact_mod_cast hcast
    obtain ⟨h_rpow_R, h_m_rpow_R⟩ := one_sub_rpow_threshold_eq (by omega : 1 ≤ m) hp_pos hp1
      (by linarith : 0 < τ) (δ := δ)
    have hpow_R_lt_K : (1 - (p : ℝ)) ^ R < (1 - (p : ℝ)) ^ K := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_lt_rpow_of_exponent_gt h1p_pos h1p_lt1 hK_lt_R
    have hm_rpow_K_gt : (m : ℝ) ^ (2 * δ) < (m : ℝ) * (1 - (p : ℝ)) ^ K := by
      have h4τp : 1 ≤ 4 * τ / (p : ℝ) := by rw [one_le_div hp_pos]; linarith
      have hle : (m : ℝ) ^ (2 * δ) ≤ (m : ℝ) * (1 - (p : ℝ)) ^ R := by
        rw [h_m_rpow_R]
        exact le_mul_of_one_le_right (by positivity) h4τp
      exact hle.trans_lt (mul_lt_mul_of_pos_left hpow_R_lt_K hm_pos)
    have hthresh : (2 * ((L - 1 : ℕ) : ℝ) * τ) / (m : ℝ) ^ (1 - γ₀) <
        (1 - (p : ℝ)) ^ (L - 1) / 4 := by
      change (2 * (K : ℝ) * τ) / (m : ℝ) ^ (1 - γ₀) < (1 - (p : ℝ)) ^ K / 4
      have hm1γ₀_pos : (0 : ℝ) < (m : ℝ) ^ (1 - γ₀) := Real.rpow_pos_of_pos hm_pos (1 - γ₀)
      have hnum_lt : 2 * (K : ℝ) * τ < ((m : ℝ) ^ (2 * δ - γ₀) / (p : ℝ)) * τ := by
        have h1 : 2 * (K : ℝ) < (m : ℝ) ^ (2 * δ - γ₀) / (p : ℝ) := by
          calc
            2 * (K : ℝ) < 2 * (Real.log (m : ℝ) / (p : ℝ)) := by linarith
            _ = (2 * Real.log (m : ℝ)) / (p : ℝ) := by ring
            _ ≤ (m : ℝ) ^ (2 * δ - γ₀) / (p : ℝ) := div_le_div_of_nonneg_right h2log_le hp_pos.le
        exact mul_lt_mul_of_pos_right h1 (by linarith : 0 < τ)
      have hquot_eq : (((m : ℝ) ^ (2 * δ - γ₀) / (p : ℝ)) * τ) / (m : ℝ) ^ (1 - γ₀) =
          (1 - (p : ℝ)) ^ R / 4 := by
        rw [h_rpow_R, Real.rpow_neg hm_pos.le]
        have hsplit : (m : ℝ) ^ (1 - γ₀) = (m : ℝ) ^ (2 * δ - γ₀) * (m : ℝ) ^ (1 - 2 * δ) := by
          rw [← Real.rpow_add hm_pos]; ring_nf
        rw [hsplit]
        have hm2γ_ne : (m : ℝ) ^ (2 * δ - γ₀) ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
        have hm12_ne : (m : ℝ) ^ (1 - 2 * δ) ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
        field_simp [hp_pos.ne', hm2γ_ne, hm12_ne]
      calc
        (2 * (K : ℝ) * τ) / (m : ℝ) ^ (1 - γ₀)
          < (((m : ℝ) ^ (2 * δ - γ₀) / (p : ℝ)) * τ) / (m : ℝ) ^ (1 - γ₀) :=
              div_lt_div_of_pos_right hnum_lt hm1γ₀_pos
        _ = (1 - (p : ℝ)) ^ R / 4 := hquot_eq
        _ < (1 - (p : ℝ)) ^ K / 4 := div_lt_div_of_pos_right hpow_R_lt_K (by norm_num)
    let E_good : Set Ω :=
      eventConflictBounded m T_conflict τ γ₀ ∩
        {ω | (1 - (p : ℝ)) ^ K / 4 ≤
          goodFractionAll (graphGoodness (correlationGraph (X · ω))) K} ∩
        {ω | ∀ u v : Fin m, u ≠ v → X s(u, v) ω = 0 ∨ X s(u, v) ω = 1}
    have hE_sub : E_good ⊆ {ω | R ≤ (maxNiceSetCard (X · ω) (T_conflict ω) : ℝ)} := by
      intro ω ⟨⟨hEτ, hEp⟩, hx01⟩
      rw [mem_eventConflictBounded] at hEτ
      simp only [Set.mem_ofPred_eq] at hEp hx01 ⊢
      have hmγ₀1 : (1 : ℝ) ≤ (m : ℝ) ^ γ₀ := Real.one_le_rpow hm1.le hγ₀.le
      have hL_le_N : (L : ℝ) ≤ (maxNiceSetCard (X · ω) (T_conflict ω) : ℝ) := by
        exact_mod_cast exists_niceFeatureSet_of_threshold (by omega : 1 ≤ m) (by omega : 1 ≤ L)
          (hT_cons ω) hx01 hτ1 hmγ₀1 hEτ hEp hthresh
      exact hR_le_L.trans hL_le_N
    have h_p_fail :
        P.real {ω | goodFractionAll (graphGoodness (correlationGraph (X · ω))) K <
          (1 - (p : ℝ)) ^ K / 4} ≤
        1 / (m : ℝ) ^ δ - 1 / (m : ℝ) ^ γ₀ := by
      have hu := measureReal_goodFractionAll_lt_le hX hK1 h2Km
      have hK_nonneg : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
      have hm_pow_le : (m : ℝ) ^ K ≤ (m : ℝ) ^ ((m : ℝ) ^ δ₁ * Real.log (m : ℝ)) := by
        rw [← Real.rpow_natCast (m : ℝ) K]
        exact Real.rpow_le_rpow_of_exponent_le hm1.le hK_lt_bound.le
      have h_exp_prod :
          (m : ℝ) ^ ((m : ℝ) ^ δ₁ * Real.log (m : ℝ)) *
            Real.exp (-(1 / 32) * (m : ℝ) * (1 - (p : ℝ)) ^ K) ≤
          Real.exp ((m : ℝ) ^ δ₁ * (Real.log (m : ℝ)) ^ 2 - (1 / 32) * (m : ℝ) ^ (2 * δ)) := by
        rw [Real.rpow_def_of_pos hm_pos, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have harg1 : Real.log (m : ℝ) * ((m : ℝ) ^ δ₁ * Real.log (m : ℝ)) =
            (m : ℝ) ^ δ₁ * (Real.log (m : ℝ)) ^ 2 := by ring
        linarith
      calc
        P.real {ω | goodFractionAll (graphGoodness (correlationGraph (X · ω))) K <
            (1 - (p : ℝ)) ^ K / 4}
          ≤ 2 * (K : ℝ) * (m : ℝ) ^ K *
              Real.exp (-(1 / 32) * (m : ℝ) * (1 - (p : ℝ)) ^ K) := hu
        _ ≤ 2 * ((m : ℝ) ^ δ₁ * Real.log (m : ℝ)) *
              ((m : ℝ) ^ ((m : ℝ) ^ δ₁ * Real.log (m : ℝ)) *
                Real.exp (-(1 / 32) * (m : ℝ) * (1 - (p : ℝ)) ^ K)) := by
              have h1 : 2 * (K : ℝ) * (m : ℝ) ^ K ≤
                  2 * ((m : ℝ) ^ δ₁ * Real.log (m : ℝ)) *
                    (m : ℝ) ^ ((m : ℝ) ^ δ₁ * Real.log (m : ℝ)) := by gcongr
              calc
                2 * (K : ℝ) * (m : ℝ) ^ K *
                    Real.exp (-(1 / 32) * (m : ℝ) * (1 - (p : ℝ)) ^ K)
                  = (2 * (K : ℝ) * (m : ℝ) ^ K) *
                      Real.exp (-(1 / 32) * (m : ℝ) * (1 - (p : ℝ)) ^ K) := rfl
                _ ≤ (2 * ((m : ℝ) ^ δ₁ * Real.log (m : ℝ)) *
                      (m : ℝ) ^ ((m : ℝ) ^ δ₁ * Real.log (m : ℝ))) *
                      Real.exp (-(1 / 32) * (m : ℝ) * (1 - (p : ℝ)) ^ K) := by gcongr
                _ = 2 * ((m : ℝ) ^ δ₁ * Real.log (m : ℝ)) *
                      ((m : ℝ) ^ ((m : ℝ) ^ δ₁ * Real.log (m : ℝ)) *
                        Real.exp (-(1 / 32) * (m : ℝ) * (1 - (p : ℝ)) ^ K)) := by ring
        _ ≤ 2 * ((m : ℝ) ^ δ₁ * Real.log (m : ℝ)) *
              Real.exp ((m : ℝ) ^ δ₁ * (Real.log (m : ℝ)) ^ 2 - (1 / 32) * (m : ℝ) ^ (2 * δ)) := by
              gcongr
        _ ≤ 1 / (m : ℝ) ^ δ - 1 / (m : ℝ) ^ γ₀ := htail_bound
    have hcov : (Set.univ : Set Ω) ⊆
        E_good ∪
          {ω | τ * (m : ℝ) ^ γ₀ < (maxConflictCard (T_conflict ω) : ℝ)} ∪
          {ω | goodFractionAll (graphGoodness (correlationGraph (X · ω))) K <
            (1 - (p : ℝ)) ^ K / 4} ∪
          {ω | ¬ ∀ u v : Fin m, u ≠ v → X s(u, v) ω = 0 ∨ X s(u, v) ω = 1} := by
      intro ω _
      simp only [E_good, Set.mem_union, Set.mem_inter_iff, mem_eventConflictBounded,
        Set.mem_ofPred_eq]
      by_cases h1 : (maxConflictCard (T_conflict ω) : ℝ) ≤ τ * (m : ℝ) ^ γ₀
      · by_cases h2 : (1 - (p : ℝ)) ^ K / 4 ≤
            goodFractionAll (graphGoodness (correlationGraph (X · ω))) K
        · by_cases h3 : ∀ u v : Fin m, u ≠ v → X s(u, v) ω = 0 ∨ X s(u, v) ω = 1
          · exact Or.inl (Or.inl (Or.inl ⟨⟨h1, h2⟩, h3⟩))
          · exact Or.inr h3
        · exact Or.inl (Or.inr (lt_of_not_ge h2))
      · exact Or.inl (Or.inl (Or.inr (lt_of_not_ge h1)))
    have hEτ_compl :
        P.real {ω | τ * (m : ℝ) ^ γ₀ < (maxConflictCard (T_conflict ω) : ℝ)} ≤
          1 / (m : ℝ) ^ γ₀ := by
      have hmγ₀_pos : (0 : ℝ) < (m : ℝ) ^ γ₀ := Real.rpow_pos_of_pos hm_pos γ₀
      have hτ_pos : 0 < τ := by linarith
      have h_markov :
          (τ * (m : ℝ) ^ γ₀) *
            P.real {ω | τ * (m : ℝ) ^ γ₀ ≤ (maxConflictCard (T_conflict ω) : ℝ)} ≤ τ :=
        mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun _ ↦ Nat.cast_nonneg _) hint _
      have hmono :
          P.real {ω | τ * (m : ℝ) ^ γ₀ < (maxConflictCard (T_conflict ω) : ℝ)} ≤
            P.real {ω | τ * (m : ℝ) ^ γ₀ ≤ (maxConflictCard (T_conflict ω) : ℝ)} :=
        measureReal_mono fun _ hω ↦ le_of_lt (Set.mem_ofPred_eq.mp hω)
      rw [le_div_iff₀ hmγ₀_pos]
      calc
        P.real {ω | τ * (m : ℝ) ^ γ₀ < (maxConflictCard (T_conflict ω) : ℝ)} * (m : ℝ) ^ γ₀
          ≤ P.real {ω | τ * (m : ℝ) ^ γ₀ ≤ (maxConflictCard (T_conflict ω) : ℝ)} *
              (m : ℝ) ^ γ₀ := by gcongr
        _ = ((τ * (m : ℝ) ^ γ₀) *
              P.real {ω | τ * (m : ℝ) ^ γ₀ ≤ (maxConflictCard (T_conflict ω) : ℝ)}) / τ := by
              field_simp [hτ_pos.ne']
        _ ≤ τ / τ := by gcongr
        _ = 1 := div_self hτ_pos.ne'
    have huniv : (1 : ℝ) ≤
        P.real E_good +
          P.real {ω | τ * (m : ℝ) ^ γ₀ < (maxConflictCard (T_conflict ω) : ℝ)} +
          P.real {ω | goodFractionAll (graphGoodness (correlationGraph (X · ω))) K <
            (1 - (p : ℝ)) ^ K / 4} +
          P.real {ω | ¬ ∀ u v : Fin m, u ≠ v → X s(u, v) ω = 0 ∨ X s(u, v) ω = 1} := by
      calc
        (1 : ℝ) = P.real Set.univ := by simp
        _ ≤ P.real (E_good ∪
              {ω | τ * (m : ℝ) ^ γ₀ < (maxConflictCard (T_conflict ω) : ℝ)} ∪
              {ω | goodFractionAll (graphGoodness (correlationGraph (X · ω))) K <
                (1 - (p : ℝ)) ^ K / 4} ∪
              {ω | ¬ ∀ u v : Fin m, u ≠ v → X s(u, v) ω = 0 ∨ X s(u, v) ω = 1}) :=
            measureReal_mono hcov
        _ ≤ P.real (E_good ∪
              {ω | τ * (m : ℝ) ^ γ₀ < (maxConflictCard (T_conflict ω) : ℝ)} ∪
              {ω | goodFractionAll (graphGoodness (correlationGraph (X · ω))) K <
                (1 - (p : ℝ)) ^ K / 4}) +
              P.real {ω | ¬ ∀ u v : Fin m, u ≠ v → X s(u, v) ω = 0 ∨ X s(u, v) ω = 1} :=
            measureReal_union_le _ _
        _ ≤ P.real (E_good ∪
              {ω | τ * (m : ℝ) ^ γ₀ < (maxConflictCard (T_conflict ω) : ℝ)}) +
              P.real {ω | goodFractionAll (graphGoodness (correlationGraph (X · ω))) K <
                (1 - (p : ℝ)) ^ K / 4} +
              P.real {ω | ¬ ∀ u v : Fin m, u ≠ v → X s(u, v) ω = 0 ∨ X s(u, v) ω = 1} := by
            gcongr; exact measureReal_union_le _ _
        _ ≤ P.real E_good +
              P.real {ω | τ * (m : ℝ) ^ γ₀ < (maxConflictCard (T_conflict ω) : ℝ)} +
              P.real {ω | goodFractionAll (graphGoodness (correlationGraph (X · ω))) K <
                (1 - (p : ℝ)) ^ K / 4} +
              P.real {ω | ¬ ∀ u v : Fin m, u ≠ v → X s(u, v) ω = 0 ∨ X s(u, v) ω = 1} := by
            gcongr; exact measureReal_union_le _ _
    have h01_zero := hX.measureReal_compl_offDiag_zero_or_one
    have hE_good_ge : 1 - 1 / (m : ℝ) ^ δ ≤ P.real E_good := by linarith
    exact hE_good_ge.trans (measureReal_mono hE_sub)

/-- **Theorem 1, Part 2** (equations (2.2)–(2.3), `main.tex`, lines 245–251): for `0 < δ₁`,
`0 < δ₂`, `2 * δ₁ + δ₂ < 1`, and `m ≥ lowerBoundThreshold δ₁ δ₂`, whenever `p ≥ m ^ (-δ₁)`
(`p < 1`) and `T_conflict` is consistent with integrable maximum cardinality
`1 ≤ τ := 𝔼[max_v #(T_conflict v)] ≤ m ^ δ₂`, setting `δ = (1 - δ₂) / 4 > 0`, both
`0 < 1 - 2 * δ + log(p / (4 * τ)) / log m` (`main.tex`, line 332) and the exact literal lower
bound `(2.3)`: `1 - 1 / m ^ δ ≤ P.real {ω | (1 - 2 * δ) * (log m / |log(1 - p)|) -
log(4 * τ / p) / |log(1 - p)| ≤ maxNiceSetCard (X · ω) (T_conflict ω)}` hold. -/
theorem thm_red_free_lower_bound {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {p : unitInterval} {P : Measure Ω} {X : Sym2 (Fin m) → Ω → ℕ}
    (hX : IsBernoulliEdgeFamily m p P X) (T_conflict : Ω → Fin m → Finset (Fin m))
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (hsum : 2 * δ₁ + δ₂ < 1)
    (hm : lowerBoundThreshold δ₁ δ₂ ≤ m)
    (hp_low : (m : ℝ) ^ (-δ₁) ≤ (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hT_cons : ∀ ω : Ω, IsConsistentConflict (T_conflict ω))
    (hint : Integrable (fun ω ↦ (maxConflictCard (T_conflict ω) : ℝ)) P)
    (hτ1 : 1 ≤ P[fun ω ↦ (maxConflictCard (T_conflict ω) : ℝ)])
    (hτ2 : P[fun ω ↦ (maxConflictCard (T_conflict ω) : ℝ)] ≤ (m : ℝ) ^ δ₂) :
    let δ := (1 - δ₂) / 4
    let τ := P[fun ω ↦ (maxConflictCard (T_conflict ω) : ℝ)]
    0 < δ ∧
    0 < 1 - 2 * δ + Real.log ((p : ℝ) / (4 * τ)) / Real.log (m : ℝ) ∧
    1 - 1 / (m : ℝ) ^ δ ≤
      P.real {ω | (1 - 2 * δ) * (Real.log (m : ℝ) / |Real.log (1 - (p : ℝ))|) -
        Real.log (4 * τ / (p : ℝ)) / |Real.log (1 - (p : ℝ))| ≤
          (maxNiceSetCard (X · ω) (T_conflict ω) : ℝ)} := by
  obtain ⟨hδ, hprob⟩ :=
    thm_red_free_lower_bound_without_tau_upper hX T_conflict hδ₁ hδ₂ hsum hm hp_low hp1 hT_cons
      hint hτ1
  have hθ := lowerBound_theta_pos hδ₁ hδ₂ hsum hm hp_low (by linarith) hτ2
  exact ⟨hδ, hθ, hprob⟩

/-- **Theorem 1, Part 2 from pointwise conflict lower bound
`∀ ω, 1 ≤ maxConflictCard (T_conflict ω)`** (`main.tex`, line 245): derives `1 ≤ τ` from the
pointwise bound on `maxConflictCard (T_conflict ω)` and yields both `θ > 0` and literal `(2.3)`. -/
theorem thm_red_free_lower_bound_of_one_le_maxConflictCard {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {p : unitInterval} {P : Measure Ω} {X : Sym2 (Fin m) → Ω → ℕ}
    (hX : IsBernoulliEdgeFamily m p P X) (T_conflict : Ω → Fin m → Finset (Fin m))
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (hsum : 2 * δ₁ + δ₂ < 1)
    (hm : lowerBoundThreshold δ₁ δ₂ ≤ m)
    (hp_low : (m : ℝ) ^ (-δ₁) ≤ (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hT_cons : ∀ ω : Ω, IsConsistentConflict (T_conflict ω))
    (hT_card : ∀ ω : Ω, 1 ≤ maxConflictCard (T_conflict ω))
    (hint : Integrable (fun ω ↦ (maxConflictCard (T_conflict ω) : ℝ)) P)
    (hτ2 : P[fun ω ↦ (maxConflictCard (T_conflict ω) : ℝ)] ≤ (m : ℝ) ^ δ₂) :
    let δ := (1 - δ₂) / 4
    let τ := P[fun ω ↦ (maxConflictCard (T_conflict ω) : ℝ)]
    0 < δ ∧
    0 < 1 - 2 * δ + Real.log ((p : ℝ) / (4 * τ)) / Real.log (m : ℝ) ∧
    1 - 1 / (m : ℝ) ^ δ ≤
      P.real {ω | (1 - 2 * δ) * (Real.log (m : ℝ) / |Real.log (1 - (p : ℝ))|) -
        Real.log (4 * τ / (p : ℝ)) / |Real.log (1 - (p : ℝ))| ≤
          (maxNiceSetCard (X · ω) (T_conflict ω) : ℝ)} := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hτ1 : 1 ≤ P[fun ω ↦ (maxConflictCard (T_conflict ω) : ℝ)] := by
    have hconst : (1 : ℝ) = P[fun _ : Ω ↦ (1 : ℝ)] := by simp
    rw [hconst]
    exact integral_mono (integrable_const (1 : ℝ)) hint fun ω ↦
      show (1 : ℝ) ≤ (maxConflictCard (T_conflict ω) : ℝ) from by exact_mod_cast hT_card ω
  exact thm_red_free_lower_bound hX T_conflict hδ₁ hδ₂ hsum hm hp_low hp1 hT_cons hint hτ1 hτ2

section
universe u

/-- **Existential form of Theorem 1, Part 2 (`main.tex`, lines 245–253, displays `(2.2)`–`(2.3)`)**:
for `0 < δ₁`, `0 < δ₂`, and `2 * δ₁ + δ₂ < 1`, there exists `δ` with `0 < δ < 1 / 2` (independent
of `m`, `p`, `P`, `X`, and `T_conflict`) such that for every `m ≥ lowerBoundThreshold δ₁ δ₂` and
all model hypotheses (`p ≥ m ^ (-δ₁)`, `p < 1`, `1 ≤ maxConflictCard`, `τ ≤ m ^ δ₂`), both the
threshold slope `0 < 1 - 2 * δ + log(p / (4 * τ)) / log m` (`main.tex`, line 332) and the lower
bound `(2.3)` hold. -/
theorem thm_red_free_lower_bound_exists {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    (hsum : 2 * δ₁ + δ₂ < 1) :
    ∃ δ, 0 < δ ∧ δ < 1 / 2 ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {m : ℕ} {p : unitInterval} {P : Measure Ω}
        {X : Sym2 (Fin m) → Ω → ℕ} (T_conflict : Ω → Fin m → Finset (Fin m)),
        IsBernoulliEdgeFamily m p P X →
        lowerBoundThreshold δ₁ δ₂ ≤ m →
        (m : ℝ) ^ (-δ₁) ≤ (p : ℝ) →
        (p : ℝ) < 1 →
        (∀ ω : Ω, IsConsistentConflict (T_conflict ω)) →
        (∀ ω : Ω, 1 ≤ maxConflictCard (T_conflict ω)) →
        Integrable (fun ω ↦ (maxConflictCard (T_conflict ω) : ℝ)) P →
        P[fun ω ↦ (maxConflictCard (T_conflict ω) : ℝ)] ≤ (m : ℝ) ^ δ₂ →
        let τ := P[fun ω ↦ (maxConflictCard (T_conflict ω) : ℝ)]
        let R := (1 - 2 * δ) * (Real.log (m : ℝ) / |Real.log (1 - (p : ℝ))|) -
          Real.log (4 * τ / (p : ℝ)) / |Real.log (1 - (p : ℝ))|
        0 < 1 - 2 * δ + Real.log ((p : ℝ) / (4 * τ)) / Real.log (m : ℝ) ∧
        1 - 1 / (m : ℝ) ^ δ ≤ P.real {ω | R ≤ (maxNiceSetCard (X · ω) (T_conflict ω) : ℝ)} := by
  refine ⟨(1 - δ₂) / 4, by linarith, by linarith, ?_⟩
  intro Ω _ m p P X T_conflict hX hm hp_low hp1 hT_cons hT_card hint hτ2
  exact (thm_red_free_lower_bound_of_one_le_maxConflictCard hX T_conflict hδ₁ hδ₂ hsum hm
    hp_low hp1 hT_cons hT_card hint hτ2).2

end

/-- **Counterexample showing a large-`m` threshold is necessary for `θ > 0` (`main.tex`,
line 332)**: for `m = 2`, `δ₁ = 1 / 4`, `δ₂ = 1 / 4`, `p = 2 ^ (-1 / 4 : ℝ)`, and
`τ = 2 ^ (1 / 4 : ℝ)` (satisfying all standing hypotheses in `(2.2)`), for every `γ > 0` the
proof's slope `θ = 1 - 2 * γ + log(p / (4 * τ)) / log m = 1 - 2 * γ - 5 / 2` is strictly
negative. -/
theorem counterexample_lower_bound_theta_nonpos :
    let m : ℕ := 2
    let δ₁ : ℝ := 1 / 4
    let δ₂ : ℝ := 1 / 4
    let hp_mem : (2 : ℝ) ^ (-1 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(Real.rpow_pos_of_pos (by norm_num) _).le,
        Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)⟩
    let p : unitInterval := ⟨(2 : ℝ) ^ (-1 / 4 : ℝ), hp_mem⟩
    let τ : ℝ := (2 : ℝ) ^ (1 / 4 : ℝ)
    0 < δ₁ ∧ 0 < δ₂ ∧ 2 * δ₁ + δ₂ < 1 ∧
      (m : ℝ) ^ (-δ₁) ≤ (p : ℝ) ∧ (p : ℝ) < 1 ∧ 1 ≤ τ ∧ τ ≤ (m : ℝ) ^ δ₂ ∧
      ∀ γ : ℝ, 0 < γ → 1 - 2 * γ + Real.log ((p : ℝ) / (4 * τ)) / Real.log (m : ℝ) < 0 := by
  intro m δ₁ δ₂ hp_mem p τ
  have hp_lt : (p : ℝ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have h1_le_τ : 1 ≤ τ := Real.one_le_rpow (by norm_num) (by norm_num)
  have hm_neg : (m : ℝ) ^ (-δ₁) ≤ (p : ℝ) := by
    change ((2 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) ≤ (2 : ℝ) ^ (-1 / 4 : ℝ)
    norm_num
  have hτ_le : τ ≤ (m : ℝ) ^ δ₂ := by
    change (2 : ℝ) ^ (1 / 4 : ℝ) ≤ ((2 : ℕ) : ℝ) ^ (1 / 4 : ℝ)
    norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, hm_neg, hp_lt, h1_le_τ, hτ_le, ?_⟩
  intro γ hγ
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hquot : (p : ℝ) / (4 * τ) = (2 : ℝ) ^ (-5 / 2 : ℝ) := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    change (2 : ℝ) ^ (-1 / 4 : ℝ) / (4 * (2 : ℝ) ^ (1 / 4 : ℝ)) = (2 : ℝ) ^ (-5 / 2 : ℝ)
    rw [h4, ← Real.rpow_add (by norm_num), ← Real.rpow_sub (by norm_num)]
    congr 1
    norm_num
  have hlog_quot : Real.log ((p : ℝ) / (4 * τ)) = (-5 / 2 : ℝ) * Real.log (2 : ℝ) := by
    rw [hquot, Real.log_rpow (by norm_num)]
  have hm2 : (m : ℝ) = 2 := by norm_num
  rw [hm2, hlog_quot, mul_div_cancel_right₀ _ hlog2.ne']
  linarith

/-- **Non-vacuity witness for Theorem 1**: on the canonical Bernoulli
product space `Ω = Sym2 (Fin m) → ℕ` with `p = 1 / 2`, `δ₁ = 1 / 4`, `δ₂ = 1 / 4`, and
loop-free consistent cyclic conflict sets `T_conflict ω v = {(v + 1) mod m, (v + m - 1) mod m}`
(of size `2`), all hypotheses of both the upper bound (`thm_red_free_upper_bound_repaired`) and the
exact literal lower bound (`thm_red_free_lower_bound`) are jointly satisfied in the nontrivial
threshold regime `R > 1` for `m = max (lowerBoundThreshold (1 / 4) (1 / 4)) 512`. -/
theorem thm_red_free_nonvacuity_witness :
    let δ₁ : ℝ := 1 / 4
    let δ₂ : ℝ := 1 / 4
    let m : ℕ := max (lowerBoundThreshold δ₁ δ₂) 512
    let p : unitInterval := ⟨1 / 2, by norm_num⟩
    let P : Measure (Sym2 (Fin m) → ℕ) :=
      Measure.pi fun _ : Sym2 (Fin m) ↦ Ber((1 : ℕ), 0, p)
    let X : Sym2 (Fin m) → (Sym2 (Fin m) → ℕ) → ℕ := fun e ω ↦ ω e
    let T_conflict : (Sym2 (Fin m) → ℕ) → Fin m → Finset (Fin m) :=
      fun _ v ↦
        {⟨(v.1 + 1) % m, Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide) (le_max_right _ 512))⟩,
         ⟨(v.1 + (m - 1)) % m,
           Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide) (le_max_right _ 512))⟩}
    let δ : ℝ := (1 - δ₂) / 4
    let τ : ℝ := P[fun ω ↦ (maxConflictCard (T_conflict ω) : ℝ)]
    IsBernoulliEdgeFamily m p P X ∧
      (∀ ω, IsConsistentConflict (T_conflict ω)) ∧
      (∀ ω, IsLoopFreeConflict (T_conflict ω)) ∧
      (∀ ω, 1 ≤ maxConflictCard (T_conflict ω)) ∧
      τ = 2 ∧
      1 < (1 - 2 * δ) * (Real.log (m : ℝ) / |Real.log (1 - (p : ℝ))|) -
        Real.log (4 * τ / (p : ℝ)) / |Real.log (1 - (p : ℝ))| ∧
      1 - 1 / (m : ℝ) ^ (1 : ℝ) ≤
        P.real {ω | (maxNiceSetCard (X · ω) (T_conflict ω) : ℝ) ≤
          1 + (2 + (1 : ℝ)) * (Real.log (m : ℝ) / |Real.log (1 - (p : ℝ))|)} ∧
      1 - 1 / (m : ℝ) ^ δ ≤
        P.real {ω | (1 - 2 * δ) * (Real.log (m : ℝ) / |Real.log (1 - (p : ℝ))|) -
          Real.log (4 * τ / (p : ℝ)) / |Real.log (1 - (p : ℝ))| ≤
            (maxNiceSetCard (X · ω) (T_conflict ω) : ℝ)} := by
  intro δ₁ δ₂ m p P X T_conflict δ τ
  have hδ₁_eq : δ₁ = 1 / 4 := rfl
  have hδ₂_eq : δ₂ = 1 / 4 := rfl
  have hδ_eq : δ = (1 - δ₂) / 4 := rfl
  have hp_eq : (p : ℝ) = 1 / 2 := rfl
  have hδ₁ : 0 < δ₁ := by rw [hδ₁_eq]; norm_num
  have hδ₂ : 0 < δ₂ := by rw [hδ₂_eq]; norm_num
  have hsum : 2 * δ₁ + δ₂ < 1 := by rw [hδ₁_eq, hδ₂_eq]; norm_num
  have hm512 : 512 ≤ m := le_max_right _ 512
  have hm16 : 16 ≤ m := by omega
  have hm2 : 2 ≤ m := by omega
  have hm1 : 1 ≤ m := by omega
  have hX : IsBernoulliEdgeFamily m p P X := isBernoulliEdgeFamily_pi_bernoulliMeasure m p
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm1
  let fwd : Fin m → Fin m := fun v ↦ ⟨(v.1 + 1) % m, Nat.mod_lt _ hm1⟩
  let bwd : Fin m → Fin m := fun v ↦ ⟨(v.1 + (m - 1)) % m, Nat.mod_lt _ hm1⟩
  have hfwd_val : ∀ v : Fin m, (fwd v).1 = if v.1 + 1 < m then v.1 + 1 else 0 := fun v ↦ by
    rcases lt_or_eq_of_le (show v.1 + 1 ≤ m from v.2) with hv | hv
    · simp [fwd, hv, Nat.mod_eq_of_lt hv]
    · simp [fwd, hv]
  have hbwd_val : ∀ v : Fin m, (bwd v).1 = if v.1 = 0 then m - 1 else v.1 - 1 := fun v ↦ by
    rcases Nat.eq_zero_or_pos v.1 with hv | hv
    · simp [bwd, hv, Nat.mod_eq_of_lt (by omega : m - 1 < m)]
    · have hsum_m : v.1 + (m - 1) = (v.1 - 1) + m := by omega
      simp [bwd, hv.ne', hsum_m, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : v.1 - 1 < m)]
  have hpair_ne : ∀ v : Fin m, fwd v ≠ bwd v := fun v h ↦ by
    have hval := congrArg Fin.val h
    rw [hfwd_val, hbwd_val] at hval
    split_ifs at hval <;> omega
  have hfb : ∀ u v : Fin m, u = fwd v ↔ v = bwd u := fun u v ↦ by
    simp only [Fin.ext_iff, hfwd_val, hbwd_val]
    split_ifs <;> omega
  have hT_eq : ∀ ω (v : Fin m), T_conflict ω v = {fwd v, bwd v} := fun _ _ ↦ rfl
  have hmax_eq : ∀ ω, maxConflictCard (T_conflict ω) = 2 := fun ω ↦ by
    rw [maxConflictCard_def]
    refine le_antisymm ?_ ?_
    · exact Finset.sup_le fun v _ ↦ by rw [hT_eq ω v, Finset.card_pair (hpair_ne v)]
    · obtain ⟨v₀⟩ := ‹Nonempty (Fin m)›
      calc
        2 = #({fwd v₀, bwd v₀} : Finset (Fin m)) := (Finset.card_pair (hpair_ne v₀)).symm
        _ = #(T_conflict ω v₀) := by rw [hT_eq ω v₀]
        _ ≤ Finset.univ.sup fun v : Fin m ↦ #(T_conflict ω v) :=
            Finset.le_sup (f := fun v : Fin m ↦ #(T_conflict ω v)) (Finset.mem_univ v₀)
  have hT_cons : ∀ ω, IsConsistentConflict (T_conflict ω) := fun ω ↦ by
    rw [isConsistentConflict_def]
    intro u v
    simp only [hT_eq, Finset.mem_insert, Finset.mem_singleton]
    have h1 := hfb u v
    have h2 := (hfb v u).symm
    tauto
  have hT_loop : ∀ ω, IsLoopFreeConflict (T_conflict ω) := fun ω ↦ by
    rw [isLoopFreeConflict_def]
    intro v
    simp only [hT_eq, Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor <;> intro h <;> have hval := congrArg Fin.val h
    · rw [hfwd_val] at hval; split_ifs at hval <;> omega
    · rw [hbwd_val] at hval; split_ifs at hval <;> omega
  have hT_card : ∀ ω, 1 ≤ maxConflictCard (T_conflict ω) := fun ω ↦ by
    rw [hmax_eq ω]
    decide
  have hint : Integrable (fun ω ↦ (maxConflictCard (T_conflict ω) : ℝ)) P := by
    simp_rw [hmax_eq, Nat.cast_ofNat]
    exact integrable_const 2
  have hτ : τ = 2 := by
    change P[fun ω ↦ (maxConflictCard (T_conflict ω) : ℝ)] = 2
    simp_rw [hmax_eq, Nat.cast_ofNat]
    simp
  have hm_real : (16 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm16
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hp_low : (m : ℝ) ^ (-δ₁) ≤ (p : ℝ) := by
    rw [hδ₁_eq, hp_eq, Real.rpow_neg hm_pos.le,
      inv_le_comm₀ (Real.rpow_pos_of_pos hm_pos _) (by norm_num)]
    norm_num
    calc
      (2 : ℝ) = ((16 : ℝ)) ^ (1 / 4 : ℝ) := by
          rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num)]
          norm_num
      _ ≤ (m : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by norm_num) hm_real (by norm_num)
  have hτ2 : P[fun ω ↦ (maxConflictCard (T_conflict ω) : ℝ)] ≤ (m : ℝ) ^ δ₂ := by
    change τ ≤ (m : ℝ) ^ δ₂
    rw [hτ, hδ₂_eq]
    calc
      (2 : ℝ) = ((16 : ℝ)) ^ (1 / 4 : ℝ) := by
          rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num)]
          norm_num
      _ ≤ (m : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by norm_num) hm_real (by norm_num)
  have hR_gt :
      1 < (1 - 2 * δ) * (Real.log (m : ℝ) / |Real.log (1 - (p : ℝ))|) -
        Real.log (4 * τ / (p : ℝ)) / |Real.log (1 - (p : ℝ))| := by
    have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have h1p : |Real.log (1 - (p : ℝ))| = Real.log 2 := by
      rw [show (1 - (p : ℝ)) = (2 : ℝ)⁻¹ by rw [hp_eq]; norm_num, Real.log_inv, abs_neg,
        abs_of_pos hlog2]
    have h4τp : Real.log (4 * τ / (p : ℝ)) = 4 * Real.log 2 := by
      rw [hτ, show 4 * (2 : ℝ) / (p : ℝ) = (2 : ℝ) ^ (4 : ℕ) by rw [hp_eq]; norm_num,
        Real.log_pow, Nat.cast_ofNat]
    have hm_log : 9 * Real.log 2 ≤ Real.log (m : ℝ) := by
      have h512 : ((2 : ℝ) ^ (9 : ℕ)) ≤ (m : ℝ) := by
        have : (512 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm512
        linarith
      calc
        9 * Real.log 2 = Real.log ((2 : ℝ) ^ (9 : ℕ)) := by rw [Real.log_pow]; norm_num
        _ ≤ Real.log (m : ℝ) := Real.log_le_log (by positivity) h512
    have hdiv9 : 9 ≤ Real.log (m : ℝ) / Real.log 2 := (le_div_iff₀ hlog2).mpr hm_log
    rw [h1p, h4τp, show 4 * Real.log 2 / Real.log 2 = 4 by field_simp [hlog2.ne'],
      hδ_eq, hδ₂_eq]
    linarith
  have hup := thm_red_free_upper_bound_repaired hX T_conflict hm2
    (by rw [hp_eq]; norm_num) (by rw [hp_eq]; norm_num) (by norm_num : (0 : ℝ) < 1)
  have hlow := (thm_red_free_lower_bound_of_one_le_maxConflictCard hX T_conflict hδ₁ hδ₂ hsum
    (le_max_left _ 512) hp_low (by rw [hp_eq]; norm_num) hT_cons hT_card hint hτ2).2.2
  exact ⟨hX, hT_cons, hT_loop, hT_card, hτ, hR_gt, hup, hlow⟩

end Papers.arxiv_2309_13657
