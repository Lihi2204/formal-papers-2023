module
/- Source paper attribution (adapted work): Authors: K. G. Bakshi, S. Sinha.
Title: "On Zero-Sum Two Person Perfect Information Stochastic Games", arXiv:2302.07151 (v1),
https://arxiv.org/abs/2302.07151v1. Copyright © 2023 K. G. Bakshi, S. Sinha. License: Creative
Commons Attribution 4.0 International (CC BY 4.0), https://creativecommons.org/licenses/by/4.0/
(legal code: https://creativecommons.org/licenses/by/4.0/legalcode; Section 5 disclaimer of
warranties, provided "as is" without warranties of any kind). Adaptation notice: AI-generated
Lean 4 formalization adapted and modified from the source preprint; no endorsement is implied. -/

public import Papers.arxiv_2302_07151.MultichainLP

/-!
# Full Two-Regime Hordijk–Kallenberg Multichain LP Optimality

Formalization of average optimality for the full two-regime Hordijk–Kallenberg multichain LP
policy `multichainLPFullPolicy` without positive-weight assumptions on `w`, together with pure
stationary policy extraction avoiding transient-state trapping in `y`.

## Main declarations

* `Papers.arxiv_2302_07151.cesaroGain_eq_optimal_of_isMultichainLPOptimal_full`: Cesàro
  limiting-average gain optimality of `multichainLPFullPolicy w y` among all stationary MDP
  policies without positivity assumptions on `∑ a, w s a`.
* `Papers.arxiv_2302_07151.mdpLimitingAvgPayoff_le_multichainLPFullPolicy`: limiting-average
  payoff optimality of `multichainLPFullPolicy w y` over all behavioral MDP strategies.
* `Papers.arxiv_2302_07151.exists_purePolicy_optimal_of_isMultichainLPOptimal_full`: extraction of
  a pure stationary optimal policy supported in `{a | 0 < w s a}` on recurrent states and
  `{a | 0 < y s a}` with finite-rank transient exit on transient states.

## Formalization notes

Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2302_07151

open Filter Finset Function Matrix ProbabilityTheory
open scoped BigOperators Topology

/-! ### 1. Transient-exit Cesàro limit lemma -/

section TransientCesaro

private lemma isStochasticMatrix_pow_local {S : Type*} [Fintype S] [DecidableEq S]
    {Q : Matrix S S ℝ} (hQ : IsStochasticMatrix Q) :
    ∀ m : ℕ, IsStochasticMatrix (Q ^ m)
  | 0 => by simpa [pow_zero] using isStochasticMatrix_one
  | m + 1 => by
    have ihm := isStochasticMatrix_pow_local hQ m
    rw [isStochasticMatrix_iff]
    refine ⟨fun s u ↦ ?_, fun s ↦ ?_⟩
    · rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun t _ ↦ mul_nonneg (ihm.nonneg s t) (hQ.nonneg t u)
    · simp_rw [pow_succ, Matrix.mul_apply]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hQ.row_sum, mul_one, ihm.row_sum]

private lemma tendsto_cesaroAvg_zero_of_tendsto_zero {f : ℕ → ℝ}
    (hf : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹ * ∑ m ∈ Finset.range (n + 1), f m) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hf (ε / 2) (half_pos hε)
  let B : ℝ := ∑ m ∈ Finset.range K, |f m|
  obtain ⟨M, hM⟩ := exists_nat_gt (B / (ε / 2))
  refine ⟨max K M, fun n hn ↦ ?_⟩
  have hnK : K ≤ n := (le_max_left K M).trans hn
  have hnM : M ≤ n := (le_max_right K M).trans hn
  have hn_pos : (0 : ℝ) < n + 1 := Nat.cast_add_one_pos n
  have hsplit : ∑ m ∈ Finset.range (n + 1), |f m| = B + ∑ m ∈ Finset.Ico K (n + 1), |f m| := by
    rw [← Finset.sum_range_add_sum_Ico (fun m ↦ |f m|) (by omega : K ≤ n + 1)]
  have htail : ∑ m ∈ Finset.Ico K (n + 1), |f m| ≤ (n + 1 : ℝ) * (ε / 2) := by
    have h1 : ∑ m ∈ Finset.Ico K (n + 1), |f m| ≤ ∑ _ ∈ Finset.Ico K (n + 1), (ε / 2) :=
      Finset.sum_le_sum fun m hm ↦ by
        simpa [Real.dist_eq, sub_zero] using (hK m (Finset.mem_Ico.mp hm).1).le
    refine h1.trans ?_
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (n + 1) K) (half_pos hε).le
  have hB_lt : B < (n + 1 : ℝ) * (ε / 2) :=
    (div_lt_iff₀ (half_pos hε)).mp
      (hM.trans (by exact_mod_cast Nat.lt_of_le_of_lt hnM (Nat.lt_succ_self n)))
  have hnorm : |((n + 1 : ℝ)⁻¹ * ∑ m ∈ Finset.range (n + 1), f m) - 0| < ε := by
    rw [sub_zero, abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
    have hle1 : abs (∑ m ∈ Finset.range (n + 1), f m) ≤ B + (n + 1 : ℝ) * (ε / 2) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [hsplit]; linarith [htail]
    have hlt2 : (n + 1 : ℝ)⁻¹ * |∑ m ∈ Finset.range (n + 1), f m| <
        (n + 1 : ℝ)⁻¹ * ((n + 1 : ℝ) * (ε / 2) + (n + 1 : ℝ) * (ε / 2)) :=
      mul_lt_mul_of_pos_left (by linarith [hle1, hB_lt]) (inv_pos.mpr hn_pos)
    refine hlt2.trans_eq ?_
    field_simp [hn_pos.ne']; ring
  simpa [Real.dist_eq] using hnorm

private lemma cesaroLimitMatrix_eq_zero_of_transient {S : Type*} [Fintype S] [DecidableEq S]
    {Q : Matrix S S ℝ} (hQ : IsStochasticMatrix Q) (T : Set S)
    (hclosed : ∀ s ∉ T, ∀ u ∈ T, Q s u = 0)
    (hexit : ∀ U : Finset S, U.Nonempty → (∀ s ∈ U, s ∈ T) → ∃ s ∈ U, ∃ s' ∉ U, 0 < Q s s')
    (s : S) {u : S} (hu : u ∈ T) :
    cesaroLimitMatrix Q s u = 0 := by
  classical
  have : Nonempty S := ⟨s⟩
  have hpow : ∀ m : ℕ, IsStochasticMatrix (Q ^ m) := isStochasticMatrix_pow_local hQ
  have hclosed_pow : ∀ m : ℕ, ∀ v ∉ T, ∀ x ∈ T, (Q ^ m) v x = 0 := by
    intro m; induction m with
    | zero =>
      intro v hv x hx; rw [pow_zero, Matrix.one_apply]
      simp [show v ≠ x from fun h ↦ hv (h ▸ hx)]
    | succ m ih =>
      intro v hv x hx; rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      by_cases ht : t ∈ T
      · rw [ih v hv t ht, zero_mul]
      · rw [hclosed t ht x hx, mul_zero]
  let TF : Finset S := Finset.univ.filter (· ∈ T)
  let R : Finset S := Finset.univ.filter (· ∉ T)
  have hsum_split : ∀ m : ℕ, ∀ v : S,
      (∑ x ∈ TF, (Q ^ m) v x) + ∑ t ∈ R, (Q ^ m) v t = 1 := fun m v ↦ by
    simpa only [TF, R] using
      (Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ T) (fun x ↦ (Q ^ m) v x)).trans
        ((hpow m).row_sum v)
  have hR_mono_succ : ∀ m : ℕ, ∀ v : S,
      ∑ t ∈ R, (Q ^ m) v t ≤ ∑ t ∈ R, (Q ^ (m + 1)) v t := fun m v ↦ by
    simp_rw [pow_succ, Matrix.mul_apply]; rw [Finset.sum_comm]
    have hle : ∑ x ∈ R, (Q ^ m) v x * ∑ t ∈ R, Q x t ≤
        ∑ x : S, (Q ^ m) v x * ∑ t ∈ R, Q x t :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ R) fun x _ _ ↦
        mul_nonneg ((hpow m).nonneg v x) (Finset.sum_nonneg fun t _ ↦ hQ.nonneg x t)
    have hR1 : ∀ x ∈ R, ∑ t ∈ R, Q x t = 1 := fun x hx ↦ by
      have hTF0 : ∑ y ∈ TF, Q x y = 0 := Finset.sum_eq_zero fun y hy ↦
        hclosed x (Finset.mem_filter.mp hx).2 y (Finset.mem_filter.mp hy).2
      have hs1 := hsum_split 1 x; simp only [pow_one] at hs1; linarith
    calc
      ∑ t ∈ R, (Q ^ m) v t = ∑ x ∈ R, (Q ^ m) v x * ∑ t ∈ R, Q x t :=
        Finset.sum_congr rfl fun x hx ↦ by rw [hR1 x hx, mul_one]
      _ ≤ ∑ x : S, (Q ^ m) v x * ∑ t ∈ R, Q x t := hle
      _ = ∑ x : S, ∑ t ∈ R, (Q ^ m) v x * Q x t :=
        Finset.sum_congr rfl fun x _ ↦ Finset.mul_sum _ _ _
  have hR_mono : ∀ v : S, Monotone (fun m : ℕ ↦ ∑ t ∈ R, (Q ^ m) v t) :=
    fun v ↦ monotone_nat_of_le_succ fun m ↦ hR_mono_succ m v
  have hTF_anti : ∀ v : S, Antitone (fun m : ℕ ↦ ∑ x ∈ TF, (Q ^ m) v x) := fun v m n hmn ↦ by
    linarith [hR_mono v hmn, hsum_split m v, hsum_split n v]
  have hexit_all : ∀ v : S, ∃ k : ℕ, ∃ t ∈ R, 0 < (Q ^ k) v t := by
    intro v; by_cases hv : v ∈ T
    · let U : Finset S := Finset.univ.filter (fun x ↦ x ∈ T ∧ ∃ k : ℕ, 0 < (Q ^ k) v x)
      have hvU : v ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv, 0, by simp [pow_zero]⟩
      obtain ⟨x, hxU, s', hs'U, hQx⟩ :=
        hexit U ⟨v, hvU⟩ fun x hx ↦ (Finset.mem_filter.mp hx).2.1
      obtain ⟨_, k, hkx⟩ := (Finset.mem_filter.mp hxU).2
      have hpos : 0 < (Q ^ (k + 1)) v s' := by
        rw [pow_succ, Matrix.mul_apply]
        have hmem : (Q ^ k) v x * Q x s' ≤ ∑ y : S, (Q ^ k) v y * Q y s' :=
          Finset.single_le_sum (f := fun y ↦ (Q ^ k) v y * Q y s')
            (fun y _ ↦ mul_nonneg ((hpow k).nonneg v y) (hQ.nonneg y s')) (Finset.mem_univ x)
        exact lt_of_lt_of_le (mul_pos hkx hQx) hmem
      have hs'_not_T : s' ∉ T :=
        fun hs'T ↦ hs'U (Finset.mem_filter.mpr ⟨Finset.mem_univ s', hs'T, k + 1, hpos⟩)
      exact ⟨k + 1, s', Finset.mem_filter.mpr ⟨Finset.mem_univ s', hs'_not_T⟩, hpos⟩
    · exact ⟨0, v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩, by simp [pow_zero]⟩
  choose k_of t_of htR hqt_pos using hexit_all
  let N : ℕ := Finset.univ.sup k_of + 1
  have hTF_lt_one : ∀ v : S, ∑ x ∈ TF, (Q ^ N) v x < 1 := fun v ↦ by
    have hk_le : k_of v ≤ N := (Finset.le_sup (Finset.mem_univ v)).trans (Nat.le_succ _)
    have hlt_R : 0 < ∑ t ∈ R, (Q ^ (k_of v)) v t :=
      lt_of_lt_of_le (hqt_pos v) (Finset.single_le_sum (f := fun t ↦ (Q ^ (k_of v)) v t)
        (fun t _ ↦ (hpow (k_of v)).nonneg v t) (htR v))
    linarith [hR_mono v hk_le, hsum_split N v]
  let ρ : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun v : S ↦ ∑ x ∈ TF, (Q ^ N) v x)
  have hρ0 : 0 ≤ ρ := (Finset.sum_nonneg fun x _ ↦ (hpow N).nonneg s x).trans
    (Finset.le_sup' (fun v : S ↦ ∑ x ∈ TF, (Q ^ N) v x) (Finset.mem_univ s))
  have hρ1 : ρ < 1 := (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun v _ ↦ hTF_lt_one v
  have hpow_mul_le : ∀ m : ℕ, ∀ v : S, ∑ x ∈ TF, (Q ^ (m * N)) v x ≤ ρ ^ m := by
    intro m; induction m with
    | zero =>
      intro v; rw [zero_mul, pow_zero]
      have hle1 : ∑ x ∈ TF, (Q ^ 0) v x ≤ ∑ x : S, (Q ^ 0) v x :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ TF)
          fun x _ _ ↦ (hpow 0).nonneg v x
      exact hle1.trans_eq ((hpow 0).row_sum v)
    | succ m ih =>
      intro v
      have hmat : Q ^ ((m + 1) * N) = Q ^ (m * N) * Q ^ N := by rw [Nat.succ_mul, pow_add]
      simp_rw [hmat, Matrix.mul_apply]; rw [Finset.sum_comm]
      have hsplit : (∑ y : S, ∑ x ∈ TF, (Q ^ (m * N)) v y * (Q ^ N) y x) =
          ∑ y ∈ TF, (Q ^ (m * N)) v y * ∑ x ∈ TF, (Q ^ N) y x := by
        have h0 : ∀ y ∉ TF, (∑ x ∈ TF, (Q ^ (m * N)) v y * (Q ^ N) y x) = 0 := fun y hy ↦
          Finset.sum_eq_zero fun x hx ↦ by
            have hyT : y ∉ T := fun h ↦ hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h⟩)
            rw [hclosed_pow N y hyT x (Finset.mem_filter.mp hx).2, mul_zero]
        rw [← Finset.sum_subset (Finset.subset_univ TF) fun y _ hy ↦ h0 y hy]
        exact Finset.sum_congr rfl fun y _ ↦ (Finset.mul_sum _ _ _).symm
      rw [hsplit]
      calc
        ∑ y ∈ TF, (Q ^ (m * N)) v y * ∑ x ∈ TF, (Q ^ N) y x
            ≤ ∑ y ∈ TF, (Q ^ (m * N)) v y * ρ :=
              Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left
                (Finset.le_sup' (fun v : S ↦ ∑ x ∈ TF, (Q ^ N) v x) (Finset.mem_univ y))
                ((hpow (m * N)).nonneg v y)
        _ = (∑ y ∈ TF, (Q ^ (m * N)) v y) * ρ := (Finset.sum_mul _ _ _).symm
        _ ≤ ρ ^ m * ρ := mul_le_mul_of_nonneg_right (ih v) hρ0
        _ = ρ ^ (m + 1) := (pow_succ ρ m).symm
  have hQ_le : ∀ n : ℕ, (Q ^ n) s u ≤ ρ ^ (n / N) := fun n ↦ by
    have h1 : (Q ^ n) s u ≤ ∑ x ∈ TF, (Q ^ n) s x :=
      Finset.single_le_sum (f := fun x ↦ (Q ^ n) s x)
        (fun x _ ↦ (hpow n).nonneg s x) (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩)
    exact h1.trans ((hTF_anti s (Nat.div_mul_le_self n N)).trans (hpow_mul_le (n / N) s))
  have htend_pow : Tendsto (fun n : ℕ ↦ (Q ^ n) s u) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).comp
        (Nat.tendsto_div_const_atTop (Nat.succ_ne_zero _)))
      (fun n ↦ (hpow n).nonneg s u) hQ_le
  have htend_avg0 : Tendsto (fun n : ℕ ↦ cesaroAvgMatrix Q n s u) atTop (𝓝 0) := by
    simpa only [cesaroAvgMatrix_apply] using tendsto_cesaroAvg_zero_of_tendsto_zero htend_pow
  exact tendsto_nhds_unique (tendsto_cesaroAvgMatrix_apply hQ s u) htend_avg0

end TransientCesaro

/-! ### 2. Complementary slackness, full LP policy optimality, and pure extraction -/

section FullLPOptimality

universe u
variable {S : Type u} {A : S → Type u}

private lemma sum_mul_flow_eq_full [Fintype S] [∀ s, Fintype (A s)] [DecidableEq S]
    (q : ∀ s, A s → S → ℝ) (z : ∀ s, A s → ℝ) (u : S → ℝ) :
    (∑ s' : S, u s' * ∑ s : S, ∑ a : A s,
        ((if s = s' then (1 : ℝ) else 0) - q s a s') * z s a) =
      ∑ s : S, ∑ a : A s, z s a * (u s - ∑ s' : S, q s a s' * u s') := by
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hterm : ∀ s' : S, u s' * (((if s = s' then (1 : ℝ) else 0) - q s a s') * z s a) =
      (if s = s' then u s' * z s a else 0) - z s a * (q s a s' * u s') :=
    fun s' ↦ by split_ifs <;> ring
  simp_rw [hterm]
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    ← Finset.mul_sum]
  ring

private lemma multichainLP_complementary_slackness [Fintype S] [∀ s, Fintype (A s)] [DecidableEq S]
    {q : ∀ s, A s → S → ℝ} (hq : IsMDPTransitionLaw q) (r : ∀ s, A s → ℝ)
    {β : S → ℝ} (hβ : ∀ s, 0 < β s) {w y : ∀ s, A s → ℝ}
    (hopt : IsMultichainLPOptimal q r β w y) :
    ∃ (dBw : ∀ s, A s) (φStar wMod : S → ℝ),
      φStar = cesaroLimitMatrix (stateDepMDPMatrix q (stateDepPurePolicy dBw)) *ᵥ
        stateDepMDPReward r (stateDepPurePolicy dBw) ∧
      IsBlackwellOptimalPolicy q r (stateDepPurePolicy dBw) ∧
      (∀ s (a : A s), 0 < w s a →
        ∑ s', q s a s' * φStar s' = φStar s ∧
        r s a + ∑ s', q s a s' * wMod s' - wMod s = φStar s) ∧
      (∀ s (a : A s), 0 < y s a → ∑ s', q s a s' * φStar s' = φStar s) := by
  have : ∀ s, Nonempty (A s) := nonempty_actions_of_isMultichainLPFeasible hq hβ hopt.1
  obtain ⟨dBw, hdBw⟩ := exists_pure_isBlackwellOptimalPolicy hq r
  let φStar := cesaroLimitMatrix (stateDepMDPMatrix q (stateDepPurePolicy dBw)) *ᵥ
    stateDepMDPReward r (stateDepPurePolicy dBw)
  have hgb := gain_bias_bellman_of_isBlackwellOptimalPolicy hq hdBw
  obtain ⟨wMod, hwMod, _⟩ := exists_modified_bias_le_of_gain_bias q r
    (fun s a ↦ (hgb s a).1) (fun s a ↦ (hgb s a).2)
  have hobj_le : multichainLPObj r w ≤ ∑ s : S, β s * φStar s :=
    multichainLPObj_le_weighted_gain_of_modified_bias hopt.1 (fun s a ↦ (hgb s a).1) hwMod
  obtain ⟨wd, yd, hfeas_d, hobj_d⟩ :=
    exists_isMultichainLPFeasible_of_stationary hq r hβ (isStateDepPolicy_stateDepPurePolicy dBw)
  have hobj_ge : (∑ s : S, β s * φStar s) ≤ multichainLPObj r w := hobj_d ▸ hopt.2 wd yd hfeas_d
  let W : S → ℝ := fun s ↦ ∑ a : A s, w s a
  have hex : ∀ s' : S, W s' * φStar s' = β s' * φStar s' -
      φStar s' * ∑ s : S, ∑ a : A s, ((if s = s' then (1 : ℝ) else 0) - q s a s') * y s a :=
    fun s' ↦ by linear_combination φStar s' * hopt.1.2.2.2 s'
  have hW_sub_y : (∑ s' : S, W s' * φStar s') = (∑ s' : S, β s' * φStar s') -
      ∑ s : S, ∑ a : A s, y s a * (φStar s - ∑ s', q s a s' * φStar s') := by
    simp_rw [hex, Finset.sum_sub_distrib, sum_mul_flow_eq_full q y φStar]
  have hWφ_ge : multichainLPObj r w ≤ ∑ s : S, W s * φStar s := by
    rw [multichainLPObj_apply]
    have h1 : (∑ s : S, ∑ a : A s, r s a * w s a) ≤
        ∑ s : S, ∑ a : A s, w s a * (φStar s + (wMod s - ∑ s', q s a s' * wMod s')) :=
      Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun a _ ↦ by
        rw [mul_comm (r s a)]
        exact mul_le_mul_of_nonneg_left (by linarith [hwMod s a]) (hopt.1.1 s a)
    have h2 : (∑ s : S, ∑ a : A s, w s a * (φStar s + (wMod s - ∑ s', q s a s' * wMod s'))) =
        ∑ s : S, W s * φStar s := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      have hfl : (∑ s : S, ∑ a : A s, w s a * (wMod s - ∑ s', q s a s' * wMod s')) = 0 := by
        rw [← sum_mul_flow_eq_full q w wMod]
        exact Finset.sum_eq_zero fun s' _ ↦ by rw [hopt.1.2.2.1 s', mul_zero]
      rw [hfl, add_zero]
      exact Finset.sum_congr rfl fun s _ ↦ (Finset.sum_mul _ _ _).symm
    exact h1.trans_eq h2
  have hy_nonneg : 0 ≤ ∑ s : S, ∑ a : A s, y s a * (φStar s - ∑ s', q s a s' * φStar s') :=
    Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun a _ ↦
      mul_nonneg (hopt.1.2.1 s a) (sub_nonneg.mpr (hgb s a).1)
  have hy_sum0 : (∑ s : S, ∑ a : A s, y s a * (φStar s - ∑ s', q s a s' * φStar s')) = 0 := by
    linarith
  have hw_gain_sum0 : (∑ s : S, ∑ a : A s, w s a * (φStar s - ∑ s', q s a s' * φStar s')) = 0 := by
    rw [← sum_mul_flow_eq_full q w φStar]
    exact Finset.sum_eq_zero fun s' _ ↦ by rw [hopt.1.2.2.1 s', mul_zero]
  have hw_bias_sum0 : (∑ s : S, ∑ a : A s,
      w s a * (φStar s - (r s a + ∑ s', q s a s' * wMod s' - wMod s))) = 0 := by
    have hrew : (∑ s : S, ∑ a : A s,
        w s a * (φStar s - (r s a + ∑ s', q s a s' * wMod s' - wMod s))) =
        (∑ s : S, W s * φStar s) - (∑ s : S, ∑ a : A s, r s a * w s a) +
          ∑ s : S, ∑ a : A s, w s a * (wMod s - ∑ s', q s a s' * wMod s') := by
      have hterm : ∀ s : S, ∀ a : A s,
          w s a * (φStar s - (r s a + ∑ s', q s a s' * wMod s' - wMod s)) =
            w s a * φStar s - r s a * w s a + w s a * (wMod s - ∑ s', q s a s' * wMod s') :=
        fun s a ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      congr 1; congr 1; exact Finset.sum_congr rfl fun s _ ↦ (Finset.sum_mul _ _ _).symm
    have hfl : (∑ s : S, ∑ a : A s, w s a * (wMod s - ∑ s', q s a s' * wMod s')) = 0 := by
      rw [← sum_mul_flow_eq_full q w wMod]
      exact Finset.sum_eq_zero fun s' _ ↦ by rw [hopt.1.2.2.1 s', mul_zero]
    rw [hrew, hfl, ← multichainLPObj_apply]; linarith
  refine ⟨dBw, φStar, wMod, rfl, hdBw, fun s a hwa ↦ ⟨?_, ?_⟩, fun s a hya ↦ ?_⟩
  · have hs0 := (Finset.sum_eq_zero_iff_of_nonneg fun t _ ↦ Finset.sum_nonneg fun b _ ↦
      mul_nonneg (hopt.1.1 t b) (sub_nonneg.mpr (hgb t b).1)).mp hw_gain_sum0 s (Finset.mem_univ s)
    have ha0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
      mul_nonneg (hopt.1.1 s b) (sub_nonneg.mpr (hgb s b).1)).mp hs0 a (Finset.mem_univ a)
    linarith [(mul_eq_zero.mp ha0).resolve_left hwa.ne']
  · have hs0 := (Finset.sum_eq_zero_iff_of_nonneg fun t _ ↦ Finset.sum_nonneg fun b _ ↦
      mul_nonneg (hopt.1.1 t b) (sub_nonneg.mpr (hwMod t b))).mp hw_bias_sum0 s (Finset.mem_univ s)
    have ha0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
      mul_nonneg (hopt.1.1 s b) (sub_nonneg.mpr (hwMod s b))).mp hs0 a (Finset.mem_univ a)
    linarith [(mul_eq_zero.mp ha0).resolve_left hwa.ne']
  · have hs0 := (Finset.sum_eq_zero_iff_of_nonneg fun t _ ↦ Finset.sum_nonneg fun b _ ↦
      mul_nonneg (hopt.1.2.1 t b) (sub_nonneg.mpr (hgb t b).1)).mp hy_sum0 s (Finset.mem_univ s)
    have ha0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
      mul_nonneg (hopt.1.2.1 s b) (sub_nonneg.mpr (hgb s b).1)).mp hs0 a (Finset.mem_univ a)
    linarith [(mul_eq_zero.mp ha0).resolve_left hya.ne']

private lemma cesaroGain_eq_blackwell_of_support_and_exit [Fintype S] [∀ s, Fintype (A s)]
    [DecidableEq S] {q : ∀ s, A s → S → ℝ} (hq : IsMDPTransitionLaw q) {r : ∀ s, A s → ℝ}
    {β : S → ℝ} {w y : ∀ s, A s → ℝ} (hfeas : IsMultichainLPFeasible q β w y)
    {φStar wMod : S → ℝ}
    (hw_cs : ∀ s (a : A s), 0 < w s a →
      ∑ s', q s a s' * φStar s' = φStar s ∧ r s a + ∑ s', q s a s' * wMod s' - wMod s = φStar s)
    (hy_cs : ∀ s (a : A s), 0 < y s a → ∑ s', q s a s' * φStar s' = φStar s)
    {f : ∀ s, A s → ℝ} (hf : IsStateDepPolicy f)
    (hf_w : ∀ s (a : A s), 0 < ∑ a', w s a' → 0 < f s a → 0 < w s a)
    (hf_y : ∀ s (a : A s), ∑ a', w s a' = 0 → 0 < f s a → 0 < y s a)
    (hf_exit : ∀ U : Finset S, U.Nonempty → (∀ s ∈ U, ∑ a', w s a' = 0) →
      ∃ s ∈ U, ∃ s' ∉ U, 0 < stateDepMDPMatrix q f s s') :
    cesaroLimitMatrix (stateDepMDPMatrix q f) *ᵥ stateDepMDPReward r f = φStar := by
  let Q := stateDepMDPMatrix q f
  let Qstar := cesaroLimitMatrix Q
  let rf := stateDepMDPReward r f
  have hQ : IsStochasticMatrix Q := isStochasticMatrix_stateDepMDPMatrix hq hf
  let T : Set S := {s : S | ∑ a' : A s, w s a' = 0}
  have hT_closed : ∀ s ∉ T, ∀ u ∈ T, Q s u = 0 := by
    intro s hs u hu
    have hw_u0 : ∑ a' : A u, w u a' = 0 := hu
    have hflow_u := hfeas.2.2.1 u
    have hq_sum0 : (∑ s' : S, ∑ a : A s', q s' a u * w s' a) = 0 := by
      have hsplit : ∀ s' : S, ∑ a : A s', ((if s' = u then (1 : ℝ) else 0) - q s' a u) * w s' a =
          (if s' = u then ∑ a : A u, w u a else 0) - ∑ a : A s', q s' a u * w s' a := fun s' ↦ by
        split_ifs with hsu
        · subst hsu; simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib]
        · simp_rw [zero_sub, neg_mul, Finset.sum_neg_distrib]
      simp_rw [hsplit, Finset.sum_sub_distrib] at hflow_u
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hw_u0, zero_sub,
        neg_eq_zero] at hflow_u
      exact hflow_u
    have hq_s0 : ∀ a : A s, q s a u * w s a = 0 := fun a ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
        mul_nonneg (hq.nonneg s b u) (hfeas.1 s b)).mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun s' _ ↦ Finset.sum_nonneg fun b _ ↦
          mul_nonneg (hq.nonneg s' b u) (hfeas.1 s' b)).mp hq_sum0 s (Finset.mem_univ s))
        a (Finset.mem_univ a)
    have hs_pos : 0 < ∑ a' : A s, w s a' :=
      lt_of_le_of_ne (Finset.sum_nonneg fun a _ ↦ hfeas.1 s a) (Ne.symm hs)
    dsimp only [Q]; rw [stateDepMDPMatrix_apply]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    by_cases hfa : f s a = 0
    · rw [hfa, zero_mul]
    · have hwa_pos : 0 < w s a := hf_w s a hs_pos (lt_of_le_of_ne (hf.nonneg s a) (Ne.symm hfa))
      rw [(mul_eq_zero.mp (hq_s0 a)).resolve_right hwa_pos.ne', mul_zero]
  have hQstar_T0 : ∀ s : S, ∀ u ∈ T, Qstar s u = 0 :=
    fun s u hu ↦ cesaroLimitMatrix_eq_zero_of_transient hQ T hT_closed hf_exit s hu
  have hQφ : Q *ᵥ φStar = φStar := funext fun s ↦ by
    simp only [mulVec, dotProduct, Q, stateDepMDPMatrix_apply]
    calc
      ∑ s' : S, (∑ a : A s, f s a * q s a s') * φStar s'
          = ∑ a : A s, f s a * ∑ s' : S, q s a s' * φStar s' := by
            simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ ↦ ?_; simp_rw [mul_assoc, ← Finset.mul_sum]
      _ = ∑ a : A s, f s a * φStar s := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            by_cases hfa : f s a = 0
            · rw [hfa, zero_mul, zero_mul]
            · have hfa_pos : 0 < f s a := lt_of_le_of_ne (hf.nonneg s a) (Ne.symm hfa)
              by_cases hw : 0 < ∑ a' : A s, w s a'
              · rw [(hw_cs s a (hf_w s a hw hfa_pos)).1]
              · have hw0 : ∑ a' : A s, w s a' = 0 :=
                  le_antisymm (not_lt.mp hw) (Finset.sum_nonneg fun a' _ ↦ hfeas.1 s a')
                rw [hy_cs s a (hf_y s a hw0 hfa_pos)]
      _ = φStar s := by rw [← Finset.sum_mul, hf.sum_eq_one s, one_mul]
  have hQstarφ : Qstar *ᵥ φStar = φStar := cesaroLimitMatrix_mulVec_of_mulVec_eq hQ hQφ
  have hrec_poiss : ∀ u ∉ T, rf u + (Q *ᵥ wMod) u - wMod u = φStar u := by
    intro u hu
    have hu_pos : 0 < ∑ a' : A u, w u a' :=
      lt_of_le_of_ne (Finset.sum_nonneg fun a _ ↦ hfeas.1 u a) (Ne.symm hu)
    have hsum1 : ∑ a : A u, f u a = 1 := hf.sum_eq_one u
    have hlhs : rf u + (Q *ᵥ wMod) u - wMod u =
        ∑ a : A u, f u a * (r u a + ∑ s' : S, q u a s' * wMod s' - wMod u) := by
      simp only [rf, stateDepMDPReward_apply, mulVec, dotProduct, Q, stateDepMDPMatrix_apply]
      have hQ_rw : ∑ s' : S, (∑ a : A u, f u a * q u a s') * wMod s' =
          ∑ a : A u, f u a * ∑ s' : S, q u a s' * wMod s' := by
        simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_; simp_rw [mul_assoc, ← Finset.mul_sum]
      symm
      simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.sum_mul, hsum1, one_mul, hQ_rw]
    rw [hlhs]
    calc
      ∑ a : A u, f u a * (r u a + ∑ s' : S, q u a s' * wMod s' - wMod u)
          = ∑ a : A u, f u a * φStar u := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            by_cases hfa : f u a = 0
            · rw [hfa, zero_mul, zero_mul]
            · rw [(hw_cs u a (hf_w u a hu_pos
                (lt_of_le_of_ne (hf.nonneg u a) (Ne.symm hfa)))).2]
      _ = φStar u := by rw [← Finset.sum_mul, hsum1, one_mul]
  ext s
  have hsum_eq : (Qstar *ᵥ (rf + Q *ᵥ wMod - wMod)) s = (Qstar *ᵥ φStar) s := by
    simp only [mulVec, dotProduct]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases hu : u ∈ T
    · rw [hQstar_T0 s u hu, zero_mul, zero_mul]
    · simp only [Pi.sub_apply, Pi.add_apply, hrec_poiss u hu]
  have hQstar_mul : Qstar *ᵥ (Q *ᵥ wMod) = Qstar *ᵥ wMod := by
    rw [mulVec_mulVec, cesaroLimitMatrix_mul hQ]
  rw [mulVec_sub, mulVec_add, hQstar_mul, hQstarφ] at hsum_eq
  have hlin : (Qstar *ᵥ rf) s + (Qstar *ᵥ wMod) s - (Qstar *ᵥ wMod) s = φStar s := by
    simpa only [Pi.sub_apply, Pi.add_apply] using hsum_eq
  linarith

private lemma exists_transient_exit_step [Fintype S] [∀ s, Fintype (A s)] [DecidableEq S]
    {q : ∀ s, A s → S → ℝ} (hq : IsMDPTransitionLaw q) {β : S → ℝ} (hβ : ∀ s, 0 < β s)
    {w y : ∀ s, A s → ℝ} (hfeas : IsMultichainLPFeasible q β w y) {U : Finset S}
    (hU : U.Nonempty) (hUT : ∀ s ∈ U, ∑ a' : A s, w s a' = 0) :
    ∃ s ∈ U, ∃ a : A s, ∃ s' ∉ U, 0 < y s a ∧ 0 < q s a s' := by
  classical
  have hsum_ex : (∑ s' ∈ U, ((∑ a : A s', w s' a) +
      ∑ s : S, ∑ a : A s, ((if s = s' then (1 : ℝ) else 0) - q s a s') * y s a)) =
      ∑ s' ∈ U, β s' := Finset.sum_congr rfl fun s' _ ↦ hfeas.2.2.2 s'
  rw [Finset.sum_add_distrib, Finset.sum_eq_zero hUT, zero_add] at hsum_ex
  have hswap : (∑ s' ∈ U, ∑ s : S, ∑ a : A s,
      ((if s = s' then (1 : ℝ) else 0) - q s a s') * y s a) =
      ∑ s : S, ∑ a : A s, y s a * ((if s ∈ U then (1 : ℝ) else 0) - ∑ s' ∈ U, q s a s') := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hterm : ∀ s' : S, ((if s = s' then (1 : ℝ) else 0) - q s a s') * y s a =
        (if s = s' then y s a else 0) - y s a * q s a s' := fun s' ↦ by split_ifs <;> ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hite : (∑ s' ∈ U, if s = s' then y s a else 0) = if s ∈ U then y s a else 0 := by
      split_ifs with hs
      · rw [Finset.sum_eq_single s (fun s' _ hne ↦ by split_ifs <;> simp_all)
          (fun hsU ↦ (hsU hs).elim)]; simp
      · exact Finset.sum_eq_zero fun s' hs' ↦ ite_eq_right_iff.mpr fun h ↦ (hs (h ▸ hs')).elim
    rw [hite]; split_ifs <;> ring
  rw [hswap] at hsum_ex
  have hle_U : (∑ s : S, ∑ a : A s, y s a * ((if s ∈ U then (1 : ℝ) else 0) - ∑ s' ∈ U, q s a s'))
      ≤ ∑ s ∈ U, ∑ a : A s, y s a * ∑ s' ∈ Finset.univ \ U, q s a s' := by
    have hterm_le : ∀ s : S, (∑ a : A s,
        y s a * ((if s ∈ U then (1 : ℝ) else 0) - ∑ s' ∈ U, q s a s')) ≤
        if s ∈ U then ∑ a : A s, y s a * ∑ s' ∈ Finset.univ \ U, q s a s' else 0 := fun s ↦ by
      split_ifs with hs
      · refine Finset.sum_le_sum fun a _ ↦ ?_
        have hadd := Finset.sum_sdiff (f := fun s' ↦ q s a s') (Finset.subset_univ U)
        rw [show (1 : ℝ) - ∑ s' ∈ U, q s a s' = ∑ s' ∈ Finset.univ \ U, q s a s' by
          linarith [(hq s a).2]]
      · exact Finset.sum_nonpos fun a _ ↦ mul_nonpos_of_nonneg_of_nonpos (hfeas.2.1 s a)
          (by linarith [Finset.sum_nonneg (s := U) fun s' _ ↦ (hq s a).1 s'])
    refine (Finset.sum_le_sum fun s _ ↦ hterm_le s).trans_eq ?_
    simp only [Finset.sum_ite_mem, Finset.univ_inter]
  have hβ_pos : 0 < ∑ s' ∈ U, β s' := Finset.sum_pos (fun s' _ ↦ hβ s') hU
  have hmul : ∑ s ∈ U, ∑ a : A s, y s a * ∑ s' ∈ Finset.univ \ U, q s a s' =
      ∑ s ∈ U, ∑ a : A s, ∑ s' ∈ Finset.univ \ U, y s a * q s a s' :=
    Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ Finset.mul_sum _ _ _
  have hsum_pos : 0 < ∑ s ∈ U, ∑ a : A s, ∑ s' ∈ Finset.univ \ U, y s a * q s a s' := by linarith
  by_contra hnone; push Not at hnone
  have hle0 : (∑ s ∈ U, ∑ a : A s, ∑ s' ∈ Finset.univ \ U, y s a * q s a s') ≤ 0 := by
    refine Finset.sum_nonpos fun s hs ↦ Finset.sum_nonpos fun a _ ↦
      Finset.sum_nonpos fun s' hs' ↦ ?_
    by_cases hya : y s a = 0
    · rw [hya, zero_mul]
    · exact mul_nonpos_of_nonneg_of_nonpos (hfeas.2.1 s a)
        (hnone s hs a s' (Finset.mem_sdiff.mp hs').2
          (lt_of_le_of_ne (hfeas.2.1 s a) (Ne.symm hya)))
  linarith

private lemma exists_transient_exit_choice [Fintype S] [∀ s, Fintype (A s)] [DecidableEq S]
    {q : ∀ s, A s → S → ℝ} (hq : IsMDPTransitionLaw q) {β : S → ℝ} (hβ : ∀ s, 0 < β s)
    {w y : ∀ s, A s → ℝ} (hfeas : IsMultichainLPFeasible q β w y) (d₀ : ∀ s, A s) :
    let U₀ : Finset S := Finset.univ.filter (fun s ↦ 0 < ∑ a : A s, w s a)
    ∃ (d : ∀ s, A s) (rank : S → ℕ),
      (∀ s ∈ U₀, d s = d₀ s) ∧
      (∀ s ∉ U₀, 0 < y s (d s) ∧
        ∃ s' : S, 0 < q s (d s) s' ∧ (s' ∈ U₀ ∨ rank s' < rank s)) := by
  classical
  let U₀ : Finset S := Finset.univ.filter (fun s ↦ 0 < ∑ a : A s, w s a)
  let Inv (U : Finset S) (d : ∀ s, A s) (rank : S → ℕ) : Prop :=
    (∀ s ∈ U₀, d s = d₀ s) ∧
    ∀ s ∈ U \ U₀, 0 < y s (d s) ∧
      ∃ s' ∈ U, 0 < q s (d s) s' ∧ (s' ∈ U₀ ∨ rank s' < rank s)
  have hstep : ∀ n : ℕ, ∀ (U : Finset S) (d : ∀ s, A s) (rank : S → ℕ),
      (Finset.univ \ U).card = n → U₀ ⊆ U → Inv U d rank →
      ∃ d' rank', Inv Finset.univ d' rank' := by
    intro n; induction n with
    | zero =>
      intro U d rank hcard _ hInv
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hcard
      exact ⟨d, rank, Finset.Subset.antisymm (Finset.subset_univ U) hcard ▸ hInv⟩
    | succ n ih =>
      intro U d rank hcard hsub hInv
      let V : Finset S := Finset.univ \ U
      have hV_ne : V.Nonempty := Finset.card_pos.mp (by rw [hcard]; exact Nat.succ_pos n)
      have hVT : ∀ s ∈ V, ∑ a' : A s, w s a' = 0 := fun s hs ↦ by
        have hsU₀ : s ∉ U₀ := fun h ↦ (Finset.mem_sdiff.mp hs).2 (hsub h)
        have hnot : ¬ (0 < ∑ a' : A s, w s a') := by simpa [U₀] using hsU₀
        exact le_antisymm (not_lt.mp hnot) (Finset.sum_nonneg fun a' _ ↦ hfeas.1 s a')
      obtain ⟨s₀, hs₀V, a₀, s', hs'V, hya₀, hqa₀⟩ :=
        exists_transient_exit_step hq hβ hfeas hV_ne hVT
      have hs₀U : s₀ ∉ U := (Finset.mem_sdiff.mp hs₀V).2
      have hs'U : s' ∈ U := by
        by_contra h; exact hs'V (Finset.mem_sdiff.mpr ⟨Finset.mem_univ s', h⟩)
      let U' : Finset S := insert s₀ U
      let d' : ∀ s, A s := Function.update d s₀ a₀
      let rank' : S → ℕ := Function.update rank s₀ (Finset.univ.sup rank + 1)
      have hcard' : (Finset.univ \ U').card = n := by
        have hsdiff : Finset.univ \ U' = V.erase s₀ := by
          ext x; simp only [U', V, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
            Finset.mem_erase, true_and]; tauto
        rw [hsdiff, Finset.card_erase_of_mem hs₀V, hcard, Nat.add_sub_cancel]
      have hInv' : Inv U' d' rank' := by
        refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩
        · have hne : s ≠ s₀ := fun h ↦ hs₀U (hsub (h ▸ hs))
          dsimp only [d']; rw [Function.update_of_ne hne, hInv.1 s hs]
        · rcases Finset.mem_sdiff.mp hs with ⟨hsU', hsU₀⟩
          rcases Finset.mem_insert.mp hsU' with hss₀ | hsU
          · subst hss₀
            refine ⟨by simp [d', hya₀], s', Finset.mem_insert_of_mem hs'U,
              by simp [d', hqa₀], ?_⟩
            by_cases hs'U₀ : s' ∈ U₀
            · exact Or.inl hs'U₀
            · right; have hs'ne : s' ≠ s := fun h ↦ hs₀U (h ▸ hs'U)
              dsimp only [rank']; rw [Function.update_of_ne hs'ne, Function.update_self]
              exact Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ s'))
          · have hne : s ≠ s₀ := fun h ↦ hs₀U (h ▸ hsU)
            obtain ⟨hy_s, u, huU, hqu, hru⟩ := hInv.2 s (Finset.mem_sdiff.mpr ⟨hsU, hsU₀⟩)
            refine ⟨by simpa [d', hne] using hy_s, u, Finset.mem_insert_of_mem huU,
              by simpa [d', hne] using hqu, ?_⟩
            rcases hru with huU₀ | hlt
            · exact Or.inl huU₀
            · right; have hune : u ≠ s₀ := fun h ↦ hs₀U (h ▸ huU)
              simpa [rank', hne, hune] using hlt
      exact ih U' d' rank' hcard' (hsub.trans (Finset.subset_insert s₀ U)) hInv'
  obtain ⟨d, rank, hdU₀, hd_exit⟩ := hstep (Finset.univ \ U₀).card U₀ d₀ (fun _ ↦ 0) rfl
    (Finset.Subset.rfl) ⟨fun _ _ ↦ rfl, fun s hs ↦ by simp at hs⟩
  exact ⟨d, rank, hdU₀, fun s hs ↦
    let ⟨hy, s', _, hq_pos, hcond⟩ := hd_exit s (Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, hs⟩)
    ⟨hy, s', hq_pos, hcond⟩⟩

/-- **Full two-regime Cesàro gain optimality of LP solutions**: for any optimal multichain LP
solution `(w, y)` with `β > 0`, the induced full Hordijk–Kallenberg stationary policy
`multichainLPFullPolicy w y` achieves the maximal Cesàro limiting-average gain among all
stationary policies at every state, without assuming `∑ a, w s a > 0` everywhere. -/
theorem cesaroGain_eq_optimal_of_isMultichainLPOptimal_full [Fintype S] [∀ s, Fintype (A s)]
    [DecidableEq S] {q : ∀ s, A s → S → ℝ} (hq : IsMDPTransitionLaw q)
    {r : ∀ s, A s → ℝ} {β : S → ℝ} (hβ : ∀ s, 0 < β s) {w y : ∀ s, A s → ℝ}
    (hopt : IsMultichainLPOptimal q r β w y) :
    let fStar := multichainLPFullPolicy w y
    ∀ s (f' : ∀ t, A t → ℝ), IsStateDepPolicy f' →
      (cesaroLimitMatrix (stateDepMDPMatrix q f') *ᵥ stateDepMDPReward r f') s ≤
        (cesaroLimitMatrix (stateDepMDPMatrix q fStar) *ᵥ stateDepMDPReward r fStar) s := by
  intro fStar
  have : ∀ s, Nonempty (A s) := nonempty_actions_of_isMultichainLPFeasible hq hβ hopt.1
  have hfStar : IsStateDepPolicy fStar := isStateDepPolicy_multichainLPFullPolicy hq hβ hopt.1
  obtain ⟨dBw, φStar, wMod, hφStar, hdBw, hw_cs, hy_cs⟩ :=
    multichainLP_complementary_slackness hq r hβ hopt
  have hf_w : ∀ s (a : A s), 0 < ∑ a', w s a' → 0 < fStar s a → 0 < w s a := fun s a hw hfa ↦ by
    dsimp only [fStar] at hfa
    rw [multichainLPFullPolicy_apply, ite_eq_left_iff.mpr (fun h ↦ (h hw).elim)] at hfa
    exact (div_pos_iff_of_pos_right hw).mp hfa
  have hf_y : ∀ s (a : A s), ∑ a', w s a' = 0 → 0 < fStar s a → 0 < y s a := fun s a hw0 hfa ↦ by
    have hnot : ¬ (0 < ∑ a', w s a') := by rw [hw0]; exact lt_irrefl 0
    have hy_pos : 0 < ∑ a', y s a' := sum_y_pos_of_sum_w_eq_zero hq hβ hopt.1 hw0
    dsimp only [fStar] at hfa
    rw [multichainLPFullPolicy_apply, ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim)] at hfa
    exact (div_pos_iff_of_pos_right hy_pos).mp hfa
  have hf_exit : ∀ U : Finset S, U.Nonempty → (∀ s ∈ U, ∑ a', w s a' = 0) →
      ∃ s ∈ U, ∃ s' ∉ U, 0 < stateDepMDPMatrix q fStar s s' := fun U hU hUT ↦ by
    obtain ⟨s, hsU, a, s', hs'U, hya, hqa⟩ := exists_transient_exit_step hq hβ hopt.1 hU hUT
    have hnot : ¬ (0 < ∑ a', w s a') := by rw [hUT s hsU]; exact lt_irrefl 0
    have hfa_pos : 0 < fStar s a := by
      dsimp only [fStar]
      rw [multichainLPFullPolicy_apply, ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim)]
      exact div_pos hya (sum_y_pos_of_sum_w_eq_zero hq hβ hopt.1 (hUT s hsU))
    refine ⟨s, hsU, s', hs'U, ?_⟩
    rw [stateDepMDPMatrix_apply]
    exact lt_of_lt_of_le (mul_pos hfa_pos hqa) (Finset.single_le_sum
      (f := fun b ↦ fStar s b * q s b s')
      (fun b _ ↦ mul_nonneg (hfStar.nonneg s b) (hq.nonneg s b s')) (Finset.mem_univ a))
  have hgain_eq := cesaroGain_eq_blackwell_of_support_and_exit hq hopt.1 hw_cs hy_cs
    hfStar hf_w hf_y hf_exit
  intro s f' hf'
  rw [hgain_eq, hφStar]
  exact cesaroGain_le_of_isBlackwellOptimalPolicy hq hdBw hf' s

/-- **Full behavioral MDP optimality of LP-induced stationary policies**: for any optimal LP
solution `(w, y)` with `β > 0`, the full two-regime stationary policy `multichainLPFullPolicy w y`
achieves the maximal limiting-average payoff `mdpLimitingAvgPayoff` among **all** behavioral MDP
strategies `π` at every initial state `s`. -/
theorem mdpLimitingAvgPayoff_le_multichainLPFullPolicy [Fintype S] [∀ s, Fintype (A s)]
    [DecidableEq S] {q : ∀ s, A s → S → ℝ} (hq : IsMDPTransitionLaw q) {r : ∀ s, A s → ℝ}
    {β : S → ℝ} (hβ : ∀ s, 0 < β s) {w y : ∀ s, A s → ℝ}
    (hopt : IsMultichainLPOptimal q r β w y)
    {π : MDPBehavioralStrategy S A} (hπ : IsMDPBehavioral π) (s : S) :
    mdpLimitingAvgPayoff hq r s hπ ≤
      mdpLimitingAvgPayoff hq r s
        (isMDPBehavioral_of_sg (isSGBehavioral₁_stationary
          (isStateDepPolicy_multichainLPFullPolicy hq hβ hopt.1))) := by
  have : ∀ t, Nonempty (A t) := nonempty_actions_of_isMultichainLPFeasible hq hβ hopt.1
  obtain ⟨d, hd⟩ := exists_pure_isBlackwellOptimalPolicy hq r
  have hlhs := mdpLimitingAvgPayoff_le_blackwellOptimal_cesaro hq r hd hπ s
  have hrhs := mdpLimitingAvgPayoff_stationary_eq_cesaro hq r
    (isStateDepPolicy_multichainLPFullPolicy hq hβ hopt.1) s
  have hmid := cesaroGain_eq_optimal_of_isMultichainLPOptimal_full hq hβ hopt s
    (stateDepPurePolicy d) (isStateDepPolicy_stateDepPurePolicy d)
  linarith

/-- **Full pure stationary policy extraction from LP optimality**: for any optimal multichain LP
solution `(w, y)` with `β > 0`, there exists a pure stationary policy `d : ∀ s, A s` supported in
`{a | 0 < w s a}` when `0 < ∑ a, w s a` and `{a | 0 < y s a}` when `∑ a, w s a = 0` (chosen to
exit transient states without self-trapping in `y`), achieving maximal Cesàro gain among all
stationary policies and maximal limiting-average payoff among all behavioral MDP strategies. -/
theorem exists_purePolicy_optimal_of_isMultichainLPOptimal_full [Fintype S] [∀ s, Fintype (A s)]
    [DecidableEq S] {q : ∀ s, A s → S → ℝ} (hq : IsMDPTransitionLaw q) {r : ∀ s, A s → ℝ}
    {β : S → ℝ} (hβ : ∀ s, 0 < β s) {w y : ∀ s, A s → ℝ}
    (hopt : IsMultichainLPOptimal q r β w y) :
    ∃ d : ∀ s, A s,
      (∀ s, (0 < ∑ a, w s a → 0 < w s (d s)) ∧ (∑ a, w s a = 0 → 0 < y s (d s))) ∧
      (∀ s (f' : ∀ t, A t → ℝ), IsStateDepPolicy f' →
        (cesaroLimitMatrix (stateDepMDPMatrix q f') *ᵥ stateDepMDPReward r f') s ≤
          (cesaroLimitMatrix (stateDepMDPMatrix q (stateDepPurePolicy d)) *ᵥ
            stateDepMDPReward r (stateDepPurePolicy d)) s) ∧
      (∀ s {π : MDPBehavioralStrategy S A} (hπ : IsMDPBehavioral π),
        mdpLimitingAvgPayoff hq r s hπ ≤
          mdpLimitingAvgPayoff hq r s
            (isMDPBehavioral_of_sg (isSGBehavioral₁_stationary
              (isStateDepPolicy_stateDepPurePolicy d)))) := by
  classical
  have : ∀ s, Nonempty (A s) := nonempty_actions_of_isMultichainLPFeasible hq hβ hopt.1
  have hsupp_w : ∀ s : S, ∃ a : A s, 0 < ∑ a', w s a' → 0 < w s a := fun s ↦ by
    by_cases hw : 0 < ∑ a' : A s, w s a'
    · by_contra h; push Not at h
      have hle : (∑ a : A s, w s a) ≤ 0 := Finset.sum_nonpos fun a _ ↦ (h a).2
      linarith
    · exact ⟨Classical.arbitrary (A s), fun hw' ↦ (hw hw').elim⟩
  choose d₀ hd₀ using hsupp_w
  obtain ⟨d, rank, hdU₀, hd_exit⟩ := exists_transient_exit_choice hq hβ hopt.1 d₀
  have hsupp_d : ∀ s : S,
      (0 < ∑ a, w s a → 0 < w s (d s)) ∧ (∑ a, w s a = 0 → 0 < y s (d s)) := fun s ↦
    ⟨fun hw ↦ (hdU₀ s (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hw⟩)) ▸ hd₀ s hw,
     fun hw0 ↦ (hd_exit s (by simp [hw0])).1⟩
  obtain ⟨dBw, φStar, wMod, hφStar, hdBw, hw_cs, hy_cs⟩ :=
    multichainLP_complementary_slackness hq r hβ hopt
  have hf_w : ∀ s (a : A s), 0 < ∑ a', w s a' → 0 < stateDepPurePolicy d s a → 0 < w s a :=
    fun s a hw_pos hfa ↦ by
      by_cases hda : d s = a
      · exact hda ▸ (hsupp_d s).1 hw_pos
      · rw [stateDepPurePolicy_apply_of_ne d s hda] at hfa; exact absurd hfa (lt_irrefl 0)
  have hf_y : ∀ s (a : A s), ∑ a', w s a' = 0 → 0 < stateDepPurePolicy d s a → 0 < y s a :=
    fun s a hw0 hfa ↦ by
      by_cases hda : d s = a
      · exact hda ▸ (hsupp_d s).2 hw0
      · rw [stateDepPurePolicy_apply_of_ne d s hda] at hfa; exact absurd hfa (lt_irrefl 0)
  have hf_exit : ∀ U : Finset S, U.Nonempty → (∀ s ∈ U, ∑ a', w s a' = 0) →
      ∃ s ∈ U, ∃ s' ∉ U, 0 < stateDepMDPMatrix q (stateDepPurePolicy d) s s' := fun U hU hUT ↦ by
    obtain ⟨s, hsU, hmin⟩ := Finset.exists_min_image U rank hU
    obtain ⟨_, s', hqs', hcond⟩ := hd_exit s (by simp [hUT s hsU])
    have hs'U : s' ∉ U := fun hs' ↦ by
      rcases hcond with hs'U₀ | hlt
      · linarith [(Finset.mem_filter.mp hs'U₀).2, hUT s' hs']
      · linarith [hmin s' hs']
    refine ⟨s, hsU, s', hs'U, ?_⟩
    rw [stateDepMDPMatrix_pure, Matrix.of_apply]; exact hqs'
  have hgain_eq := cesaroGain_eq_blackwell_of_support_and_exit hq hopt.1 hw_cs hy_cs
    (isStateDepPolicy_stateDepPurePolicy d) hf_w hf_y hf_exit
  refine ⟨d, hsupp_d, fun s f' hf' ↦ ?_, fun s π hπ ↦ ?_⟩
  · rw [hgain_eq, hφStar]; exact cesaroGain_le_of_isBlackwellOptimalPolicy hq hdBw hf' s
  · rw [mdpLimitingAvgPayoff_stationary_eq_cesaro hq r (isStateDepPolicy_stateDepPurePolicy d) s,
      hgain_eq, hφStar]
    exact mdpLimitingAvgPayoff_le_blackwellOptimal_cesaro hq r hdBw hπ s

end FullLPOptimality

end Papers.arxiv_2302_07151
