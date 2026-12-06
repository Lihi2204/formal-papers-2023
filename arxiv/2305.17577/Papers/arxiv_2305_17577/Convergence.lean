module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Deride, A. Jofré, R. T. Rockafellar,
   "Reaching an equilibrium of prices and holdings of goods through direct buying and selling",
   arXiv:2305.17577, https://arxiv.org/abs/2305.17577v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_17577.TradingBounds

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Sequences

/-!
# Trading Convergence, Boundary Extension, and Bilateral Trading Scheme

Formalizes the remainder of Section 4 (`Theorem 3`, `(4.10)`, and the zero-holding extension
`(4.13)`) and Section 5 Algorithm 1 (`BTS`, `(5.1)`) of J. Deride, A. Jofré, and R. T. Rockafellar,
*"Reaching an equilibrium of prices and holdings of goods through direct buying and selling"*
(`arXiv:2305.17577v1`).

## Main results

- `theorem3_finite_trades_at_fixed_premiums`, `theorem3_no_trade_threshold_gap`,
  `admissibleUtility_strict_midpoint_of_eq`, `theorem3_convergence_to_equilibrium`: finite
  termination at fixed positive premiums, the strict no-trade threshold bound `(4.10)`, and full
  sequence convergence to a unique equilibrium allocation with equal price thresholds.
- `convex_restrictedEssentialOrthant`, `restrictedEssentialOrthant_eq_inter_subspace`,
  `restrictedEssentialOrthant_pos_off_inert`, `IsExtendedUtility`,
  `restrictedEssentialOrthant_no_inert_trade`, `restrictedEssentialOrthant_no_trade_thresholds`,
  `restrictedEssentialOrthant_equilibriumPrices_pos`, `restrictedEssentialOrthant_unblocked_iff`:
  Section 4 boundary extension `(4.13)` permitting permanent zero holdings on inessential goods.
- `btsAveragePrice`, `btsPriceStdDev`, `IsBTSTrajectory`,
  `isBTSTrajectory_isTradingTrajectory`, `isBTSTrajectory_delta_tendsto_zero`,
  `bts_convergence_and_termination`: Section 5 Bilateral Trading Scheme (`Algorithm 1`) and
  asymptotic satisfaction of both stopping criteria.
-/

public section

open scoped BigOperators Topology
open Filter Set

namespace Papers.arxiv_2305_17577

/-! ### 1. Finite Termination, Strict Threshold Gap, and Convergence -/

/-- Along any bilateral trading trajectory at fixed positive premiums from a strictly positive
initial state, only finitely many trades can occur before a permanent no-trade state is reached. -/
theorem theorem3_finite_trades_at_fixed_premiums {m n : ℕ} [DecidableEq (Fin m)]
    [Nonempty (Fin m)]
    {u : Fin m → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hu : ∀ i, IsAdmissibleUtility (u i) Set.univ)
    {x : ℕ → Fin m → EuclideanSpace ℝ (Fin (n + 1))}
    (hx0 : ∀ i, x 0 i ∈ positiveOrthant n)
    {δ : Fin m → Fin (n + 1) → ℝ}
    (hδ : ∀ i j, 0 < δ i j)
    (htraj : IsTradingTrajectory u (fun _ ↦ Set.univ) x (fun _ ↦ δ)) :
    ∃ K : ℕ, ∀ k ≥ K, IsNoTradeState u (x k) δ := by
  have hx0_ess : ∀ i, x 0 i ∈ essentialOrthant Set.univ := fun i ↦
    essentialOrthant_univ n ▸ hx0 i
  obtain ⟨_, _, _, hxC⟩ := trajectory_invariants hu hx0_ess htraj
  obtain ⟨μ, hμ_pos, hbound⟩ := trading_utility_improvement_bound hu (x 0) hx0
  let δmin := Finset.inf' Finset.univ Finset.univ_nonempty
    (fun p : Fin m × Fin (n + 1) ↦ δ p.1 p.2)
  have hδmin_pos : 0 < δmin :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun p _ ↦ hδ p.1 p.2
  have hδmin_le : ∀ i j, δmin ≤ δ i j := fun i j ↦
    Finset.inf'_le (fun p : Fin m × Fin (n + 1) ↦ δ p.1 p.2) (Finset.mem_univ (i, j))
  have hu_bdd : ∀ i, ∃ M_i : ℝ,
      ∀ y ∈ holdingInvariantSet (u i) Set.univ (x 0 i) (totalSupply (x 0)), u i y ≤ M_i := by
    intro i
    obtain ⟨_, _, ⟨U, _, hJU, hC2⟩, _, _, _⟩ := isAdmissibleUtility_iff.1 (hu i)
    have hcont : ContinuousOn (u i)
        (holdingInvariantSet (u i) Set.univ (x 0 i) (totalSupply (x 0))) :=
      (hC2.continuousOn).mono fun y hy ↦ hJU (mem_holdingInvariantSet_iff.1 hy).1
    obtain ⟨ymax, _, hymax⟩ :=
      (isCompact_holdingInvariantSet (hu i) (hx0_ess i) (totalSupply (x 0))).exists_isMaxOn
        ⟨x 0 i, hxC 0 i⟩ hcont
    exact ⟨u i ymax, fun y hy ↦ hymax hy⟩
  choose M hM using hu_bdd
  let W : ℕ → ℝ := fun k ↦ ∑ i : Fin m, u i (x k i)
  have hW_top : ∀ k, W k ≤ ∑ i : Fin m, M i := fun k ↦
    Finset.sum_le_sum fun i _ ↦ hM i (x k i) (hxC k i)
  rw [isTradingTrajectory_def] at htraj
  have hW_step : ∀ k,
      IsNoTradeState u (x k) δ ∨ W k + 2 * (μ * δmin ^ 2) ≤ W (k + 1) := by
    intro k
    rcases htraj.2 k with ⟨i₁, i₂, j, π, havail, hx_eq, _⟩ | ⟨hno, _, _⟩
    · right
      have hne := executeTrade_ne_agents havail (hδ i₁ j) (hδ i₂ j)
      have hb := hbound (x k) δ i₁ i₂ j π (hxC k) hδ havail
      dsimp only at hb
      have hdmin_step : δmin ≤ min (δ i₁ j) (δ i₂ j) :=
        le_min (hδmin_le i₁ j) (hδmin_le i₂ j)
      have hμ_gain1 : μ * δmin ^ 2 ≤ μ * δ i₁ j * min (δ i₁ j) (δ i₂ j) := by
        have h1 : μ * δmin * δmin ≤ μ * δ i₁ j * min (δ i₁ j) (δ i₂ j) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hδmin_le i₁ j) hμ_pos.le)
            hdmin_step hδmin_pos.le (mul_nonneg hμ_pos.le (hδ i₁ j).le)
        linarith [show μ * δmin ^ 2 = μ * δmin * δmin by ring]
      have hμ_gain2 : μ * δmin ^ 2 ≤ μ * δ i₂ j * min (δ i₁ j) (δ i₂ j) := by
        have h1 : μ * δmin * δmin ≤ μ * δ i₂ j * min (δ i₁ j) (δ i₂ j) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hδmin_le i₂ j) hμ_pos.le)
            hdmin_step hδmin_pos.le (mul_nonneg hμ_pos.le (hδ i₂ j).le)
        linarith [show μ * δmin ^ 2 = μ * δmin * δmin by ring]
      have hsum_diff : W (k + 1) - W k =
          (u i₁ (x (k + 1) i₁) - u i₁ (x k i₁)) +
            (u i₂ (x (k + 1) i₂) - u i₂ (x k i₂)) := by
        simp only [W, ← Finset.sum_sub_distrib]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁)]
        congr 1
        have hi2_mem : i₂ ∈ Finset.univ.erase i₁ :=
          Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ i₂⟩
        rw [← Finset.add_sum_erase _ _ hi2_mem]
        have hzero : ∑ i ∈ (Finset.univ.erase i₁).erase i₂,
            (u i (x (k + 1) i) - u i (x k i)) = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have h1 := Finset.mem_erase.1 hi
          have h2 := Finset.mem_erase.1 h1.2
          rw [hx_eq, executeTrade_apply_other _ _ _ h2.1 h1.1, sub_self]
        rw [hzero, add_zero]
      rw [hx_eq] at hsum_diff
      linarith [hb.2.2.1, hb.2.2.2]
    · exact Or.inl hno
  have hpersist : ∀ k, IsNoTradeState u (x k) δ → IsNoTradeState u (x (k + 1)) δ := by
    intro k hno
    rcases htraj.2 k with ⟨i₁, i₂, j, π, havail, _, _⟩ | ⟨_, hx_eq, _⟩
    · rw [isNoTradeState_def] at hno
      exact False.elim (hno i₁ i₂ j π havail)
    · rwa [hx_eq]
  by_contra hno_all
  push Not at hno_all
  have hnot_ever : ∀ k : ℕ, ¬ IsNoTradeState u (x k) δ := by
    intro k hno
    obtain ⟨k', hk'ge, hk'not⟩ := hno_all k
    have hrec : ∀ d : ℕ, IsNoTradeState u (x (k + d)) δ := by
      intro d
      induction d with
      | zero => simpa using hno
      | succ d ih => simpa [Nat.add_assoc] using hpersist (k + d) ih
    have heq : k + (k' - k) = k' := Nat.add_sub_of_le hk'ge
    exact hk'not (heq ▸ hrec (k' - k))
  have hgrow : ∀ k : ℕ, W 0 + (k : ℝ) * (2 * (μ * δmin ^ 2)) ≤ W k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hst := (hW_step k).resolve_left (hnot_ever k)
      push_cast
      linarith
  obtain ⟨N, hN⟩ := exists_nat_gt ((∑ i : Fin m, M i - W 0) / (2 * (μ * δmin ^ 2)))
  have hstep_pos : 0 < 2 * (μ * δmin ^ 2) := by positivity
  have hmul_N := (div_lt_iff₀ hstep_pos).1 hN
  linarith [hgrow N, hW_top N]

private lemma no_trade_threshold_gap_of_pos {m n : ℕ}
    {u : Fin m → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {x : Fin m → EuclideanSpace ℝ (Fin (n + 1))}
    {δ : Fin m → Fin (n + 1) → ℝ}
    (hno : IsNoTradeState u x δ)
    {i₁ i₂ : Fin m} {j : Fin (n + 1)} (hj : j ≠ 0)
    (hx1j : 0 < (x i₁).ofLp j) (hx2j : 0 < (x i₂).ofLp j) :
    |priceThreshold (u i₁) (x i₁) j - priceThreshold (u i₂) (x i₂) j| <
      δ i₁ j + δ i₂ j := by
  rw [isNoTradeState_def] at hno
  have h_one_side : ∀ a b : Fin m, 0 < (x a).ofLp j →
      priceThreshold (u b) (x b) j - priceThreshold (u a) (x a) j < δ a j + δ b j := by
    intro a b hxa_pos
    by_contra hle
    push Not at hle
    let π := (askPrice (u a) (x a) j (δ a j) + bidPrice (u b) (x b) j (δ b j)) / 2
    have hspread : askPrice (u a) (x a) j (δ a j) ≤ bidPrice (u b) (x b) j (δ b j) := by
      simp only [askPrice_def, bidPrice_def]
      linarith
    have hπ_mem : π ∈ Set.Icc (askPrice (u a) (x a) j (δ a j))
        (bidPrice (u b) (x b) j (δ b j)) := by
      simp only [Set.mem_Icc, π]
      constructor <;> linarith
    exact hno a b j π (isTradeAvailable_iff.2 ⟨hj, hxa_pos, hspread, hπ_mem⟩)
  exact abs_lt.2 ⟨by linarith [h_one_side i₁ i₂ hx1j], by linarith [h_one_side i₂ i₁ hx2j]⟩

/-- Under strictly positive holdings, absence of bilateral trades at premiums `δ` implies that
the absolute difference between any two agents' price thresholds for good `j ≠ 0` is strictly less
than the sum of their premiums. -/
theorem theorem3_no_trade_threshold_gap {m n : ℕ}
    {u : Fin m → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {x : Fin m → EuclideanSpace ℝ (Fin (n + 1))}
    (hx : ∀ i, x i ∈ positiveOrthant n)
    {δ : Fin m → Fin (n + 1) → ℝ}
    (hno : IsNoTradeState u x δ)
    (i₁ i₂ : Fin m) {j : Fin (n + 1)} (hj : j ≠ 0) :
    |priceThreshold (u i₁) (x i₁) j - priceThreshold (u i₂) (x i₂) j| <
      δ i₁ j + δ i₂ j :=
  no_trade_threshold_gap_of_pos hno hj
    ((mem_positiveOrthant_iff.1 (hx i₁)) j) ((mem_positiveOrthant_iff.1 (hx i₂)) j)

/-- Strict midpoint concavity along equal-utility pairs for an admissible utility function: if
distinct points in `essentialOrthant J` have equal utility, their midpoint achieves strictly
higher utility. -/
theorem admissibleUtility_strict_midpoint_of_eq {n : ℕ}
    {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {J : Set (Fin (n + 1))}
    (hu : IsAdmissibleUtility u J)
    {x y : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ essentialOrthant J) (hy : y ∈ essentialOrthant J)
    (hne : x ≠ y) (heq : u x = u y) :
    u x < u ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) := by
  obtain ⟨_, hconc, ⟨U, hU, hJU, hC2⟩, _, hnegdef, _⟩ := isAdmissibleUtility_iff.1 hu
  have hconc2 := hconc.2
  let mPt := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
  have hm_ess : mPt ∈ essentialOrthant J :=
    convex_essentialOrthant J hx hy (by norm_num) (by norm_num) (by norm_num)
  have hweak : u x ≤ u mPt := by
    have hc := hconc2 hx hy (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    simp only [smul_eq_mul] at hc
    linarith
  refine lt_of_le_of_ne hweak fun heq_mid ↦ ?_
  set v := y - x
  have hv_ne : v ≠ 0 := sub_ne_zero.2 hne.symm
  have hconst_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1, u (x + t • v) = u x := by
    intro t ht
    have hcomb : x + t • v = (1 - t) • x + t • y := by simp only [v]; module
    have ht_ess : x + t • v ∈ essentialOrthant J := by
      rw [hcomb]
      exact convex_essentialOrthant J hx hy (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
    have hge_t : u x ≤ u (x + t • v) := by
      have hc := hconc2 hx hy (a := 1 - t) (b := t)
        (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
      rw [← hcomb, ← heq] at hc
      simp only [smul_eq_mul] at hc
      linarith
    refine le_antisymm ?_ hge_t
    by_contra hgt_t
    push Not at hgt_t
    have heq_mPt : u x = u mPt := heq_mid
    rcases le_total t (1 / 2 : ℝ) with hle_half | hge_half
    · have h1t : 1 - t ≠ 0 := by linarith
      have hne2 : 2 * (1 - t) ≠ 0 := by linarith
      have hcomb2 : mPt =
          (1 / (2 * (1 - t))) • (x + t • v) + (1 - 1 / (2 * (1 - t))) • y := by
        ext k
        simp only [mPt, v, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [h1t, hne2]
        ring
      have ha0 : 0 < 1 / (2 * (1 - t)) := div_pos zero_lt_one (by linarith)
      have hb0 : 0 ≤ 1 - 1 / (2 * (1 - t)) := by
        rw [sub_nonneg, div_le_one (by linarith)]
        linarith
      have hc := hconc2 ht_ess hy (a := 1 / (2 * (1 - t))) (b := 1 - 1 / (2 * (1 - t)))
        ha0.le hb0 (by ring)
      rw [← hcomb2, ← heq, ← heq_mPt] at hc
      simp only [smul_eq_mul] at hc
      nlinarith
    · have ht0 : t ≠ 0 := by linarith
      have hne2 : 2 * t ≠ 0 := by linarith
      have hcomb2 : mPt =
          (1 - 1 / (2 * t)) • x + (1 / (2 * t)) • (x + t • v) := by
        ext k
        simp only [mPt, v, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [ht0, hne2]
        ring
      have ha0 : 0 ≤ 1 - 1 / (2 * t) := by
        rw [sub_nonneg, div_le_one (by linarith)]
        linarith [ht.2]
      have hb0 : 0 < 1 / (2 * t) := div_pos zero_lt_one (by linarith)
      have hc := hconc2 hx ht_ess (a := 1 - 1 / (2 * t)) (b := 1 / (2 * t))
        ha0 hb0.le (sub_add_cancel 1 _)
      rw [← hcomb2, ← heq_mPt] at hc
      simp only [smul_eq_mul] at hc
      nlinarith
  have hm_pt : x + (1 / 2 : ℝ) • v = mPt := by simp only [mPt, v]; module
  have hm_U : x + (1 / 2 : ℝ) • v ∈ U := hm_pt.symm ▸ hJU hm_ess
  have hev_c : (fun t : ℝ ↦ u (x + t • v)) =ᶠ[𝓝 (1 / 2 : ℝ)] fun _ ↦ u x := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)] with t ht
    exact hconst_seg t (Ioo_subset_Icc_self ht)
  have hd1 := ray_hasDerivAt_section4 hU hC2 hm_U
  rw [hm_pt] at hd1
  have hd1_0 : fderiv ℝ u mPt v = 0 :=
    (hd1.congr_of_eventuallyEq hev_c.symm).unique (hasDerivAt_const (1 / 2 : ℝ) _)
  have hev_d1 : (fun t : ℝ ↦ fderiv ℝ u (x + t • v) v) =ᶠ[𝓝 (1 / 2 : ℝ)] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)] with t ht
    have ht_ess : x + t • v ∈ essentialOrthant J := by
      have hcomb : x + t • v = (1 - t) • x + t • y := by simp only [v]; module
      rw [hcomb]
      exact convex_essentialOrthant J hx hy (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have hloc_c : (fun s : ℝ ↦ u (x + s • v)) =ᶠ[𝓝 t] fun _ ↦ u x := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact hconst_seg s (Ioo_subset_Icc_self hs)
    exact ((ray_hasDerivAt_section4 hU hC2 (hJU ht_ess)).congr_of_eventuallyEq
      hloc_c.symm).unique (hasDerivAt_const t _)
  have hd2 := ray_second_hasDerivAt_section4 hU hC2 hm_U
  rw [hm_pt] at hd2
  have hd2_0 : fderiv ℝ (fderiv ℝ u) mPt v v = 0 :=
    (hd2.congr_of_eventuallyEq hev_d1.symm).unique (hasDerivAt_const (1 / 2 : ℝ) 0)
  exact lt_irrefl _ (hd2_0 ▸ hnegdef mPt hm_ess v hv_ne hd1_0)

/-- Full-sequence convergence of a bilateral trading trajectory starting from strictly positive
holdings when premiums vanish: holdings converge to a unique price-holdings equilibrium with equal
price thresholds, and all individual price thresholds converge to the equilibrium prices. -/
theorem theorem3_convergence_to_equilibrium {m n : ℕ} [DecidableEq (Fin m)]
    [Nonempty (Fin m)]
    {u : Fin m → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hu : ∀ i, IsAdmissibleUtility (u i) Set.univ)
    {x : ℕ → Fin m → EuclideanSpace ℝ (Fin (n + 1))}
    {δ : ℕ → Fin m → Fin (n + 1) → ℝ}
    (hx0 : ∀ i, x 0 i ∈ positiveOrthant n)
    (htraj : IsTradingTrajectory u (fun _ ↦ Set.univ) x δ)
    (hδ_lim : Tendsto δ atTop (𝓝 0)) :
    ∃ xBar : Fin m → EuclideanSpace ℝ (Fin (n + 1)),
      IsPriceHoldingsEquilibrium u (fun _ ↦ Set.univ) xBar (equilibriumPrices u xBar) ∧
      (∀ i : Fin m, ∀ j : Fin (n + 1), j ≠ 0 →
        priceThreshold (u i) (xBar i) j = equilibriumPrices u xBar j) ∧
      Tendsto x atTop (𝓝 xBar) ∧
      ∀ (i : Fin m) (j : Fin (n + 1)), j ≠ 0 →
        Tendsto (fun k ↦ priceThreshold (u i) (x k i) j) atTop
          (𝓝 (equilibriumPrices u xBar j)) := by
  have hx0_ess : ∀ i, x 0 i ∈ essentialOrthant Set.univ := fun i ↦
    essentialOrthant_univ n ▸ hx0 i
  obtain ⟨hx_ess, hsup, hstep_mono, hxC⟩ := trajectory_invariants hu hx0_ess htraj
  let Cprod : Set (Fin m → EuclideanSpace ℝ (Fin (n + 1))) :=
    Set.univ.pi fun i ↦ holdingInvariantSet (u i) Set.univ (x 0 i) (totalSupply (x 0))
  have hCprod_comp : IsCompact Cprod :=
    isCompact_univ_pi fun i ↦
      isCompact_holdingInvariantSet (hu i) (hx0_ess i) (totalSupply (x 0))
  have hx_in_Cprod : ∀ k, x k ∈ Cprod := fun k i _ ↦ hxC k i
  have htraj' := htraj
  rw [isTradingTrajectory_def] at htraj'
  have hfreq_notrade : ∃ᶠ k in atTop, IsNoTradeState u (x k) (δ k) := by
    rw [Filter.frequently_atTop]
    intro N
    by_contra hno_after
    push Not at hno_after
    have hδ_const : ∀ k ≥ N, δ k = δ N := by
      intro k hk
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
      induction d with
      | zero => simp
      | succ d ih =>
        rcases htraj'.2 (N + d) with ⟨_, _, _, _, _, _, hδ_eq⟩ | ⟨hno, _, _⟩
        · rw [← Nat.add_assoc, hδ_eq, ih (Nat.le_add_right N d)]
        · exact False.elim (hno_after (N + d) (Nat.le_add_right N d) hno)
    have hδ_zero : δ N = 0 := by
      have h1 : Tendsto (fun k ↦ δ (k + N)) atTop (𝓝 (δ N)) :=
        tendsto_const_nhds.congr fun k ↦ (hδ_const (k + N) (Nat.le_add_left N k)).symm
      have h2 : Tendsto (fun k ↦ δ (k + N)) atTop (𝓝 0) :=
        hδ_lim.comp (tendsto_add_atTop_nat N)
      exact tendsto_nhds_unique h1 h2
    obtain ⟨i₀⟩ := ‹Nonempty (Fin m)›
    have hpos0 := htraj'.1 N i₀ 0
    rw [hδ_zero] at hpos0
    exact lt_irrefl _ hpos0
  have hthr_cont : ∀ i j,
      ContinuousOn (fun y ↦ priceThreshold (u i) y j)
        (holdingInvariantSet (u i) Set.univ (x 0 i) (totalSupply (x 0))) := fun i j ↦
    priceThreshold_continuousOn_holdingInvariantSet (hu i) (x 0 i) (totalSupply (x 0)) j
  have hu_cont : ∀ i,
      ContinuousOn (u i) (holdingInvariantSet (u i) Set.univ (x 0 i) (totalSupply (x 0))) := by
    intro i
    obtain ⟨_, _, ⟨U, _, hJU, hC2⟩, _, _, _⟩ := isAdmissibleUtility_iff.1 (hu i)
    exact (hC2.continuousOn).mono fun y hy ↦ hJU (mem_holdingInvariantSet_iff.1 hy).1
  have hu_monotone : ∀ i, Monotone (fun k ↦ u i (x k i)) := fun i ↦
    monotone_nat_of_le_succ fun k ↦ hstep_mono k i
  have hu_bddAbove : ∀ i, BddAbove (Set.range fun k ↦ u i (x k i)) := by
    intro i
    obtain ⟨ymax, _, hymax⟩ :=
      (isCompact_holdingInvariantSet (hu i) (hx0_ess i) (totalSupply (x 0))).exists_isMaxOn
        ⟨x 0 i, hxC 0 i⟩ (hu_cont i)
    exact ⟨u i ymax, by rintro _ ⟨k, rfl⟩; exact hymax (hxC k i)⟩
  let uBar : Fin m → ℝ := fun i ↦ ⨆ k, u i (x k i)
  have hu_tendsto : ∀ i, Tendsto (fun k ↦ u i (x k i)) atTop (𝓝 (uBar i)) := fun i ↦
    tendsto_atTop_ciSup (hu_monotone i) (hu_bddAbove i)
  have h_unique_of_pareto : ∀ a b : Fin m → EuclideanSpace ℝ (Fin (n + 1)),
      IsParetoOptimal u (fun _ ↦ Set.univ) a →
      (∀ i, a i ∈ essentialOrthant Set.univ) →
      (∀ i, b i ∈ essentialOrthant Set.univ) →
      (∀ l, totalSupply b l = totalSupply a l) →
      (∀ i, u i (a i) = u i (b i)) →
      b = a := by
    intro a b ha_par ha_ess hb_ess hsup_ab hu_ab
    by_contra hne
    have hex_i0 : ∃ i₀ : Fin m, a i₀ ≠ b i₀ := by
      by_contra hno
      push Not at hno
      exact hne (funext fun i ↦ (hno i).symm)
    obtain ⟨i₀, hi₀_ne⟩ := hex_i0
    let xStar : Fin m → EuclideanSpace ℝ (Fin (n + 1)) := fun i ↦
      (1 / 2 : ℝ) • a i + (1 / 2 : ℝ) • b i
    have hxStar_ess : ∀ i, xStar i ∈ essentialOrthant Set.univ := fun i ↦
      convex_essentialOrthant Set.univ (ha_ess i) (hb_ess i)
        (by norm_num) (by norm_num) (by norm_num)
    have hxStar_sup : ∀ l, totalSupply xStar l = totalSupply a l := by
      intro l
      simp only [xStar, totalSupply_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hsup_l := hsup_ab l
      simp only [totalSupply_def] at hsup_l
      rw [hsup_l]
      ring
    have hxStar_weak : ∀ i, u i (a i) ≤ u i (xStar i) := by
      intro i
      have hconc2 := (isAdmissibleUtility_iff.1 (hu i)).2.1.2
      have hc := hconc2 (ha_ess i) (hb_ess i)
        (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
      simp only [smul_eq_mul] at hc
      linarith [hu_ab i]
    have hxStar_strict : u i₀ (a i₀) < u i₀ (xStar i₀) :=
      admissibleUtility_strict_midpoint_of_eq (hu i₀) (ha_ess i₀) (hb_ess i₀) hi₀_ne (hu_ab i₀)
    rw [isParetoOptimal_def] at ha_par
    exact ha_par.2 ⟨xStar, hxStar_ess, hxStar_sup, hxStar_weak, ⟨i₀, hxStar_strict⟩⟩
  have hnotrade_sub : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ k, IsNoTradeState u (x (ψ k)) (δ (ψ k)) := by
    have hex : ∀ k : ℕ, ∃ m_idx : ℕ, k ≤ m_idx ∧ IsNoTradeState u (x m_idx) (δ m_idx) :=
      Filter.frequently_atTop.1 hfreq_notrade
    choose f hf_ge hf_no using hex
    let ψ : ℕ → ℕ := Nat.rec (f 0) (fun _ prev ↦ f (prev + 1))
    have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun k ↦
      Nat.lt_of_lt_of_le (Nat.lt_succ_self (ψ k)) (hf_ge (ψ k + 1))
    refine ⟨ψ, hψ_mono, fun k ↦ ?_⟩
    cases k with
    | zero => exact hf_no 0
    | succ k => exact hf_no (ψ k + 1)
  obtain ⟨ψ, hψ_mono, hψ_no⟩ := hnotrade_sub
  obtain ⟨z, hzC, θ, hθ_mono, hz_lim⟩ := hCprod_comp.tendsto_subseq fun k ↦ hx_in_Cprod (ψ k)
  have hz_ess : ∀ i, z i ∈ essentialOrthant Set.univ := fun i ↦
    (mem_holdingInvariantSet_iff.1 (hzC i (Set.mem_univ i))).1
  have hz_unb : IsUnblockedState u z := by
    rw [isUnblockedState_iff_threshold_ge]
    intro l hl a b _
    have hlim_a : Tendsto (fun k ↦ priceThreshold (u a) (x (ψ (θ k)) a) l)
        atTop (𝓝 (priceThreshold (u a) (z a) l)) :=
      (hthr_cont a l (z a) (hzC a (Set.mem_univ a))).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((continuous_apply a).continuousAt.tendsto.comp hz_lim)
          (Eventually.of_forall fun k ↦ hxC (ψ (θ k)) a))
    have hlim_b : Tendsto (fun k ↦ priceThreshold (u b) (x (ψ (θ k)) b) l)
        atTop (𝓝 (priceThreshold (u b) (z b) l)) :=
      (hthr_cont b l (z b) (hzC b (Set.mem_univ b))).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((continuous_apply b).continuousAt.tendsto.comp hz_lim)
          (Eventually.of_forall fun k ↦ hxC (ψ (θ k)) b))
    have hδ_l : Tendsto (fun k ↦ δ (ψ (θ k)) a l + δ (ψ (θ k)) b l) atTop (𝓝 0) := by
      have hδ_sub : Tendsto (fun k ↦ δ (ψ (θ k))) atTop (𝓝 0) :=
        hδ_lim.comp (hψ_mono.comp hθ_mono).tendsto_atTop
      have h1 : Tendsto (fun k ↦ δ (ψ (θ k)) a l) atTop (𝓝 0) := by
        simpa only [Pi.zero_apply] using tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hδ_sub a) l
      have h2 : Tendsto (fun k ↦ δ (ψ (θ k)) b l) atTop (𝓝 0) := by
        simpa only [Pi.zero_apply] using tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hδ_sub b) l
      simpa using h1.add h2
    have hgap_l : |priceThreshold (u a) (z a) l - priceThreshold (u b) (z b) l| ≤ 0 :=
      le_of_tendsto_of_tendsto (hlim_a.sub hlim_b).abs hδ_l
        (Eventually.of_forall fun k ↦
          (theorem3_no_trade_threshold_gap
            (fun i ↦ essentialOrthant_univ n ▸ hx_ess (ψ (θ k)) i)
            (hψ_no (θ k)) a b hl).le)
    have heq_l : priceThreshold (u a) (z a) l = priceThreshold (u b) (z b) l :=
      sub_eq_zero.1 (abs_nonpos_iff.1 hgap_l)
    linarith
  have hz_eq : IsPriceHoldingsEquilibrium u (fun _ ↦ Set.univ) z (equilibriumPrices u z) :=
    theorem1_unblocked_is_equilibrium hu hz_ess hz_unb
  have hz_par : IsParetoOptimal u (fun _ ↦ Set.univ) z :=
    equilibrium_is_paretoOptimal hu hz_eq
  have hsub_u : ∀ (y : Fin m → EuclideanSpace ℝ (Fin (n + 1))) (φ : ℕ → ℕ),
      Tendsto φ atTop atTop → Tendsto (x ∘ φ) atTop (𝓝 y) → y ∈ Cprod →
        ∀ i, u i (y i) = uBar i := by
    intro y φ hφ hlim hyC i
    have h1 : Tendsto (fun k ↦ u i (x (φ k) i)) atTop (𝓝 (u i (y i))) :=
      (hu_cont i (y i) (hyC i (Set.mem_univ i))).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((continuous_apply i).continuousAt.tendsto.comp hlim)
          (Eventually.of_forall fun k ↦ hxC (φ k) i))
    have h2 : Tendsto (fun k ↦ u i (x (φ k) i)) atTop (𝓝 (uBar i)) :=
      (hu_tendsto i).comp hφ
    exact tendsto_nhds_unique h1 h2
  have hsub_sup : ∀ (y : Fin m → EuclideanSpace ℝ (Fin (n + 1))) (φ : ℕ → ℕ),
      Tendsto (x ∘ φ) atTop (𝓝 y) → ∀ l, totalSupply y l = totalSupply (x 0) l := by
    intro y φ hlim l
    have hcont_s : Continuous (fun w : Fin m → EuclideanSpace ℝ (Fin (n + 1)) ↦
        totalSupply w l) := by
      simp only [totalSupply_def]
      exact continuous_finsetSum _ fun i _ ↦
        (PiLp.continuous_apply 2 (fun _ ↦ ℝ) l).comp (continuous_apply i)
    have h1 : Tendsto (fun k ↦ totalSupply (x (φ k)) l) atTop (𝓝 (totalSupply y l)) :=
      hcont_s.continuousAt.tendsto.comp hlim
    have h2 : Tendsto (fun k ↦ totalSupply (x (φ k)) l) atTop (𝓝 (totalSupply (x 0) l)) :=
      tendsto_const_nhds.congr fun k ↦ (hsup (φ k) l).symm
    exact tendsto_nhds_unique h1 h2
  have hz_u : ∀ i, u i (z i) = uBar i :=
    hsub_u z (ψ ∘ θ) (hψ_mono.comp hθ_mono).tendsto_atTop hz_lim hzC
  have hz_sup : ∀ l, totalSupply z l = totalSupply (x 0) l :=
    hsub_sup z (ψ ∘ θ) hz_lim
  have hcluster_eq_z : ∀ y : Fin m → EuclideanSpace ℝ (Fin (n + 1)),
      (∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ Tendsto (x ∘ φ) atTop (𝓝 y)) → y = z := by
    rintro y ⟨φ, hφ, hlim⟩
    have hyC : y ∈ Cprod :=
      hCprod_comp.isClosed.mem_of_tendsto hlim (Eventually.of_forall fun k ↦ hx_in_Cprod (φ k))
    have hy_ess : ∀ i, y i ∈ essentialOrthant Set.univ := fun i ↦
      (mem_holdingInvariantSet_iff.1 (hyC i (Set.mem_univ i))).1
    have hy_u := hsub_u y φ hφ hlim hyC
    have hy_sup := hsub_sup y φ hlim
    exact h_unique_of_pareto z y hz_par hz_ess hy_ess
      (fun l ↦ (hy_sup l).trans (hz_sup l).symm) (fun i ↦ (hz_u i).trans (hy_u i).symm)
  have hx_tendsto : Tendsto x atTop (𝓝 z) := by
    refine tendsto_of_subseq_tendsto fun φ hφ ↦ ?_
    obtain ⟨y, _, ψ', hψ'_mono, hy_sub⟩ := hCprod_comp.tendsto_subseq fun k ↦ hx_in_Cprod (φ k)
    have hy_eq : y = z := hcluster_eq_z y ⟨φ ∘ ψ', hφ.comp hψ'_mono.tendsto_atTop, hy_sub⟩
    exact ⟨ψ', hy_eq ▸ hy_sub⟩
  have hz_thr : ∀ i : Fin m, ∀ j : Fin (n + 1), j ≠ 0 →
      priceThreshold (u i) (z i) j = equilibriumPrices u z j := fun i j hj ↦
    (isUnblockedState_iff_equal_max_threshold.1 hz_unb i j hj).1
      ((mem_essentialOrthant_iff.1 (hz_ess i)).2 j (Set.mem_univ j))
  refine ⟨z, hz_eq, hz_thr, hx_tendsto, fun i j hj ↦ ?_⟩
  rw [← hz_thr i j hj]
  exact (hthr_cont i j (z i) (hzC i (Set.mem_univ i))).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_apply i).continuousAt.tendsto.comp hx_tendsto)
      (Eventually.of_forall fun k ↦ hxC k i))

/-! ### 2. Boundary Extension with Permanent Zero Holdings on Inessential Goods -/

/-- Convexity of the extended admissible holdings set `restrictedEssentialOrthant J J₀` where `J`
are essential goods and `J₀` are permanently zero-held inessential goods. -/
theorem convex_restrictedEssentialOrthant {n : ℕ} (J J₀ : Set (Fin (n + 1))) :
    Convex ℝ (restrictedEssentialOrthant J J₀) := by
  intro x hx y hy a b ha hb hab
  rw [mem_restrictedEssentialOrthant_iff] at hx hy ⊢
  refine ⟨fun j ↦ ?_, fun j hj ↦ ?_, fun j hj0 ↦ ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx.1 j)) (mul_nonneg hb (hy.1 j))
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_mul, zero_add]
      have hb1 : b = 1 := by linarith
      rw [hb1, one_mul]
      exact hy.2.1 j hj
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hx.2.1 j hj)) (mul_nonneg hb (hy.1 j))
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx.2.2 j hj0, hy.2.2 j hj0,
      mul_zero, add_zero]

/-- Characterization of `restrictedEssentialOrthant J J₀` as the intersection of
`essentialOrthant J` with the coordinate subspace vanishing on `J₀`. -/
theorem restrictedEssentialOrthant_eq_inter_subspace {n : ℕ} (J J₀ : Set (Fin (n + 1))) :
    restrictedEssentialOrthant J J₀ =
      essentialOrthant J ∩ {x : EuclideanSpace ℝ (Fin (n + 1)) | ∀ j ∈ J₀, x.ofLp j = 0} := by
  ext x
  simp only [mem_restrictedEssentialOrthant_iff, mem_essentialOrthant_iff,
    Set.mem_inter_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- When `J ∪ J₀ = Set.univ`, every holding vector in `restrictedEssentialOrthant J J₀` has
strictly positive coordinates on all non-inert goods `j ∉ J₀`. -/
theorem restrictedEssentialOrthant_pos_off_inert {n : ℕ} {J J₀ : Set (Fin (n + 1))}
    (huniv : J ∪ J₀ = Set.univ) {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ restrictedEssentialOrthant J J₀) {j : Fin (n + 1)} (hj : j ∉ J₀) :
    0 < x.ofLp j := by
  have hj_univ : j ∈ J ∪ J₀ := huniv.symm ▸ Set.mem_univ j
  rcases hj_univ with hjJ | hj0
  · exact (mem_restrictedEssentialOrthant_iff.1 hx).2.1 j hjJ
  · exact False.elim (hj hj0)

/-- Extended utility assumptions permitting zero holdings on a partition `J₀` of inessential goods:
money `0` lies in `J`, `J` and `J₀` partition `Set.univ`, `u` is concave and `C^2` on an open
neighborhood of `essentialOrthant J`, has strictly positive marginal utilities on `J` and zero
marginal utilities on `J₀`, has negative-definite Hessian orthogonal to `∇u` along directions
vanishing on `J₀`, and has closed upper level sets in `restrictedEssentialOrthant J J₀`. -/
@[nolint defsWithUnderscore]
def IsExtendedUtility {n : ℕ} (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (J J₀ : Set (Fin (n + 1))) : Prop :=
  (0 : Fin (n + 1)) ∈ J ∧
    Disjoint J J₀ ∧
    J ∪ J₀ = Set.univ ∧
    ConcaveOn ℝ (essentialOrthant J) u ∧
    (∃ U : Set (EuclideanSpace ℝ (Fin (n + 1))),
      IsOpen U ∧ essentialOrthant J ⊆ U ∧ ContDiffOn ℝ 2 u U) ∧
    (∀ x ∈ essentialOrthant J, ∀ j ∈ J, 0 < partialDeriv u x j) ∧
    (∀ x ∈ essentialOrthant J, ∀ j ∈ J₀, partialDeriv u x j = 0) ∧
    (∀ x ∈ essentialOrthant J, ∀ v : EuclideanSpace ℝ (Fin (n + 1)),
      v ≠ 0 → (∀ j ∈ J₀, v.ofLp j = 0) → fderiv ℝ u x v = 0 →
        fderiv ℝ (fderiv ℝ u) x v v < 0) ∧
    (∀ x₀ ∈ restrictedEssentialOrthant J J₀,
      IsClosed {x ∈ restrictedEssentialOrthant J J₀ | u x₀ ≤ u x})

theorem isExtendedUtility_def {n : ℕ} (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (J J₀ : Set (Fin (n + 1))) :
    IsExtendedUtility u J J₀ =
      ((0 : Fin (n + 1)) ∈ J ∧
        Disjoint J J₀ ∧
        J ∪ J₀ = Set.univ ∧
        ConcaveOn ℝ (essentialOrthant J) u ∧
        (∃ U : Set (EuclideanSpace ℝ (Fin (n + 1))),
          IsOpen U ∧ essentialOrthant J ⊆ U ∧ ContDiffOn ℝ 2 u U) ∧
        (∀ x ∈ essentialOrthant J, ∀ j ∈ J, 0 < partialDeriv u x j) ∧
        (∀ x ∈ essentialOrthant J, ∀ j ∈ J₀, partialDeriv u x j = 0) ∧
        (∀ x ∈ essentialOrthant J, ∀ v : EuclideanSpace ℝ (Fin (n + 1)),
          v ≠ 0 → (∀ j ∈ J₀, v.ofLp j = 0) → fderiv ℝ u x v = 0 →
            fderiv ℝ (fderiv ℝ u) x v v < 0) ∧
        (∀ x₀ ∈ restrictedEssentialOrthant J J₀,
          IsClosed {x ∈ restrictedEssentialOrthant J J₀ | u x₀ ≤ u x})) := by rfl

theorem isExtendedUtility_iff {n : ℕ} {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {J J₀ : Set (Fin (n + 1))} :
    IsExtendedUtility u J J₀ ↔
      (0 : Fin (n + 1)) ∈ J ∧
        Disjoint J J₀ ∧
        J ∪ J₀ = Set.univ ∧
        ConcaveOn ℝ (essentialOrthant J) u ∧
        (∃ U : Set (EuclideanSpace ℝ (Fin (n + 1))),
          IsOpen U ∧ essentialOrthant J ⊆ U ∧ ContDiffOn ℝ 2 u U) ∧
        (∀ x ∈ essentialOrthant J, ∀ j ∈ J, 0 < partialDeriv u x j) ∧
        (∀ x ∈ essentialOrthant J, ∀ j ∈ J₀, partialDeriv u x j = 0) ∧
        (∀ x ∈ essentialOrthant J, ∀ v : EuclideanSpace ℝ (Fin (n + 1)),
          v ≠ 0 → (∀ j ∈ J₀, v.ofLp j = 0) → fderiv ℝ u x v = 0 →
            fderiv ℝ (fderiv ℝ u) x v v < 0) ∧
        (∀ x₀ ∈ restrictedEssentialOrthant J J₀,
          IsClosed {x ∈ restrictedEssentialOrthant J J₀ | u x₀ ≤ u x}) := by exact Iff.rfl

/-- When all goods are essential (`J = Set.univ`, `J₀ = ∅`), `IsExtendedUtility` is equivalent to
`IsAdmissibleUtility`. -/
theorem isExtendedUtility_univ_empty {n : ℕ} (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :
    IsExtendedUtility u Set.univ ∅ ↔ IsAdmissibleUtility u Set.univ := by
  have heq_set : restrictedEssentialOrthant (Set.univ : Set (Fin (n + 1))) ∅ =
      essentialOrthant Set.univ := by
    ext x
    simp [mem_restrictedEssentialOrthant_iff, mem_essentialOrthant_iff]
  rw [isExtendedUtility_iff, isAdmissibleUtility_iff]
  simp [heq_set]

/-- Under the extended utility model with zero-held inessential goods `J₀`, any available bilateral
trade occurs exclusively in goods essential to both trading partners (`j ∈ J i₁ ∧ j ∈ J i₂`),
never trades any inert good, and preserves membership in `restrictedEssentialOrthant (J i) (J₀ i)`
for every agent. -/
theorem restrictedEssentialOrthant_no_inert_trade {m n : ℕ} [DecidableEq (Fin m)]
    {u : Fin m → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {J J₀ : Fin m → Set (Fin (n + 1))}
    (hu : ∀ i, IsExtendedUtility (u i) (J i) (J₀ i))
    {x : Fin m → EuclideanSpace ℝ (Fin (n + 1))}
    (hx : ∀ i, x i ∈ restrictedEssentialOrthant (J i) (J₀ i))
    {δ : Fin m → Fin (n + 1) → ℝ}
    (hδ : ∀ i k, 0 < δ i k)
    {i₁ i₂ : Fin m} {j : Fin (n + 1)} {π : ℝ}
    (havail : IsTradeAvailable u x δ i₁ i₂ j π) :
    j ∈ J i₁ ∧ j ∈ J i₂ ∧ j ∉ J₀ i₁ ∧ j ∉ J₀ i₂ ∧
      ∀ i : Fin m, executeTrade u J x i₁ i₂ j π i ∈ restrictedEssentialOrthant (J i) (J₀ i) := by
  have hne : i₁ ≠ i₂ := executeTrade_ne_agents havail (hδ i₁ j) (hδ i₂ j)
  rw [isTradeAvailable_iff] at havail
  obtain ⟨hj, hx1j_pos, hspread, _⟩ := havail
  have hx_ess : ∀ i, x i ∈ essentialOrthant (J i) := fun i ↦ by
    have h := mem_restrictedEssentialOrthant_iff.1 (hx i)
    exact mem_essentialOrthant_iff.2 ⟨h.1, h.2.1⟩
  obtain ⟨h0_1, hdisj1, huniv1, _, _, hpos1, _, _, _⟩ := isExtendedUtility_iff.1 (hu i₁)
  have hj_not_J0_1 : j ∉ J₀ i₁ := fun hj0 ↦ by
    have hz := (mem_restrictedEssentialOrthant_iff.1 (hx i₁)).2.2 j hj0
    linarith
  have hj1 : j ∈ J i₁ := (huniv1.symm ▸ Set.mem_univ j).resolve_right hj_not_J0_1
  have hp1_pos : 0 < priceThreshold (u i₁) (x i₁) j := by
    rw [priceThreshold_def]
    exact div_pos (hpos1 (x i₁) (hx_ess i₁) j hj1) (hpos1 (x i₁) (hx_ess i₁) 0 h0_1)
  have hp2_pos : 0 < priceThreshold (u i₂) (x i₂) j := by
    simp only [askPrice_def, bidPrice_def] at hspread
    linarith [hδ i₁ j, hδ i₂ j]
  obtain ⟨h0_2, hdisj2, huniv2, _, _, _, hzero2, _, _⟩ := isExtendedUtility_iff.1 (hu i₂)
  have hj_not_J0_2 : j ∉ J₀ i₂ := fun hj0 ↦ by
    have hdz := hzero2 (x i₂) (hx_ess i₂) j hj0
    have hp2_eq : priceThreshold (u i₂) (x i₂) j = 0 := by
      rw [priceThreshold_def, hdz, zero_div]
    linarith
  have hj2 : j ∈ J i₂ := (huniv2.symm ▸ Set.mem_univ j).resolve_right hj_not_J0_2
  refine ⟨hj1, hj2, hj_not_J0_1, hj_not_J0_2, fun i ↦ ?_⟩
  let ξSell := sellerOptimalQty (u i₁) (J i₁) (x i₁) j π
  let ξBuy := buyerOptimalQty (u i₂) (J i₂) (x i₂) j π
  let ξ := tradeQuantity u J x i₁ i₂ j π
  have hξSell_spec : 0 ≤ ξSell ∧ x i₁ + ξSell • tradeStep j π ∈ essentialOrthant (J i₁) := by
    dsimp only [ξSell]
    rw [sellerOptimalQty_def]
    classical
    split_ifs with h
    · have hspec := isSellerOptimalQty_iff.1 (Classical.choose_spec h)
      exact ⟨hspec.1, hspec.2.1⟩
    · exact ⟨le_rfl, by simpa using hx_ess i₁⟩
  have hξBuy_spec : 0 ≤ ξBuy ∧ x i₂ - ξBuy • tradeStep j π ∈ essentialOrthant (J i₂) := by
    dsimp only [ξBuy]
    rw [buyerOptimalQty_def]
    classical
    split_ifs with h
    · have hspec := isBuyerOptimalQty_iff.1 (Classical.choose_spec h)
      exact ⟨hspec.1, hspec.2.1⟩
    · exact ⟨le_rfl, by simpa using hx_ess i₂⟩
  have hξ_nn : 0 ≤ ξ := by
    dsimp only [ξ]; rw [tradeQuantity_def]; exact le_min hξSell_spec.1 hξBuy_spec.1
  have hξ_le_sell : ξ ≤ ξSell := by
    dsimp only [ξ]; rw [tradeQuantity_def]; exact min_le_left _ _
  have hξ_le_buy : ξ ≤ ξBuy := by
    dsimp only [ξ]; rw [tradeQuantity_def]; exact min_le_right _ _
  by_cases hi1 : i = i₁
  · subst hi1
    rw [executeTrade_apply_seller]
    have hx'_ess : x i + ξ • tradeStep j π ∈ essentialOrthant (J i) := by
      rcases eq_or_lt_of_le hξSell_spec.1 with h0 | hpos_s
      · have hξ0 : ξ = 0 := le_antisymm (h0 ▸ hξ_le_sell) hξ_nn
        simpa [ξ, hξ0] using hx_ess i
      · let α := ξ / ξSell
        have hα0 : 0 ≤ α := div_nonneg hξ_nn hpos_s.le
        have hα1 : α ≤ 1 := (div_le_one hpos_s).2 hξ_le_sell
        have hcomb : x i + ξ • tradeStep j π =
            (1 - α) • x i + α • (x i + ξSell • tradeStep j π) := by
          have hmul : α * ξSell = ξ := div_mul_cancel₀ _ hpos_s.ne'
          calc x i + ξ • tradeStep j π = x i + (α * ξSell) • tradeStep j π := by rw [hmul]
            _ = (1 - α) • x i + α • (x i + ξSell • tradeStep j π) := by module
        rw [hcomb]
        exact convex_essentialOrthant (J i) (hx_ess i) hξSell_spec.2
          (sub_nonneg.2 hα1) hα0 (sub_add_cancel 1 α)
    rw [mem_restrictedEssentialOrthant_iff]
    refine ⟨(mem_essentialOrthant_iff.1 hx'_ess).1,
      (mem_essentialOrthant_iff.1 hx'_ess).2, fun k hk0 ↦ ?_⟩
    have hk_ne0 : k ≠ 0 := fun h ↦ Set.disjoint_left.1 hdisj1 h0_1 (h ▸ hk0)
    have hk_nej : k ≠ j := fun h ↦ Set.disjoint_left.1 hdisj1 hj1 (h ▸ hk0)
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      tradeStep_apply_of_ne hk_ne0 hk_nej, mul_zero, add_zero]
    exact (mem_restrictedEssentialOrthant_iff.1 (hx i)).2.2 k hk0
  · by_cases hi2 : i = i₂
    · subst hi2
      rw [executeTrade_apply_buyer _ _ _ hne]
      have hx'_ess : x i - ξ • tradeStep j π ∈ essentialOrthant (J i) := by
        rcases eq_or_lt_of_le hξBuy_spec.1 with h0 | hpos_b
        · have hξ0 : ξ = 0 := le_antisymm (h0 ▸ hξ_le_buy) hξ_nn
          simpa [ξ, hξ0] using hx_ess i
        · let α := ξ / ξBuy
          have hα0 : 0 ≤ α := div_nonneg hξ_nn hpos_b.le
          have hα1 : α ≤ 1 := (div_le_one hpos_b).2 hξ_le_buy
          have hcomb : x i - ξ • tradeStep j π =
              (1 - α) • x i + α • (x i - ξBuy • tradeStep j π) := by
            have hmul : α * ξBuy = ξ := div_mul_cancel₀ _ hpos_b.ne'
            calc x i - ξ • tradeStep j π = x i - (α * ξBuy) • tradeStep j π := by rw [hmul]
              _ = (1 - α) • x i + α • (x i - ξBuy • tradeStep j π) := by module
          rw [hcomb]
          exact convex_essentialOrthant (J i) (hx_ess i) hξBuy_spec.2
            (sub_nonneg.2 hα1) hα0 (sub_add_cancel 1 α)
      rw [mem_restrictedEssentialOrthant_iff]
      refine ⟨(mem_essentialOrthant_iff.1 hx'_ess).1,
        (mem_essentialOrthant_iff.1 hx'_ess).2, fun k hk0 ↦ ?_⟩
      have hk_ne0 : k ≠ 0 := fun h ↦ Set.disjoint_left.1 hdisj2 h0_2 (h ▸ hk0)
      have hk_nej : k ≠ j := fun h ↦ Set.disjoint_left.1 hdisj2 hj2 (h ▸ hk0)
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        tradeStep_apply_of_ne hk_ne0 hk_nej, mul_zero, sub_zero]
      exact (mem_restrictedEssentialOrthant_iff.1 (hx i)).2.2 k hk0
    · rw [executeTrade_apply_other _ _ _ hi1 hi2]
      exact hx i

/-- At any no-trade state on the extended holdings domain, any pair of agents for whom good
`j ≠ 0` is essential satisfy the strict threshold bound `|p_{i₁ j} - p_{i₂ j}| < δ_{i₁ j} +
δ_{i₂ j}`, while every agent assigns zero price threshold to all inessential goods `j ∈ J₀ i`. -/
theorem restrictedEssentialOrthant_no_trade_thresholds {m n : ℕ}
    {u : Fin m → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {J J₀ : Fin m → Set (Fin (n + 1))}
    (hu : ∀ i, IsExtendedUtility (u i) (J i) (J₀ i))
    {x : Fin m → EuclideanSpace ℝ (Fin (n + 1))}
    (hx : ∀ i, x i ∈ restrictedEssentialOrthant (J i) (J₀ i))
    {δ : Fin m → Fin (n + 1) → ℝ}
    (hno : IsNoTradeState u x δ) :
    (∀ i₁ i₂ : Fin m, ∀ j : Fin (n + 1), j ≠ 0 → j ∈ J i₁ → j ∈ J i₂ →
      |priceThreshold (u i₁) (x i₁) j - priceThreshold (u i₂) (x i₂) j| < δ i₁ j + δ i₂ j) ∧
    (∀ i : Fin m, ∀ j ∈ J₀ i, priceThreshold (u i) (x i) j = 0) := by
  refine ⟨fun i₁ i₂ j hj hj1 hj2 ↦ ?_, fun i j hj0 ↦ ?_⟩
  · exact no_trade_threshold_gap_of_pos hno hj
      ((mem_restrictedEssentialOrthant_iff.1 (hx i₁)).2.1 j hj1)
      ((mem_restrictedEssentialOrthant_iff.1 (hx i₂)).2.1 j hj2)
  · have hxi_ess : x i ∈ essentialOrthant (J i) := by
      have h := mem_restrictedEssentialOrthant_iff.1 (hx i)
      exact mem_essentialOrthant_iff.2 ⟨h.1, h.2.1⟩
    obtain ⟨_, _, _, _, _, _, hzero, _, _⟩ := isExtendedUtility_iff.1 (hu i)
    rw [priceThreshold_def, hzero (x i) hxi_ess j hj0, zero_div]

/-- Under the extended utility model, if every non-money good is essential for at least one agent,
then `equilibriumPrices u x j` is strictly positive for all `j ≠ 0`. -/
theorem restrictedEssentialOrthant_equilibriumPrices_pos {m n : ℕ} [Nonempty (Fin m)]
    {u : Fin m → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {J J₀ : Fin m → Set (Fin (n + 1))}
    (hu : ∀ i, IsExtendedUtility (u i) (J i) (J₀ i))
    {x : Fin m → EuclideanSpace ℝ (Fin (n + 1))}
    (hx : ∀ i, x i ∈ restrictedEssentialOrthant (J i) (J₀ i))
    (hess : ∀ j : Fin (n + 1), j ≠ 0 → ∃ i : Fin m, j ∈ J i)
    {j : Fin (n + 1)} (hj : j ≠ 0) :
    0 < equilibriumPrices u x j := by
  obtain ⟨i, hiJ⟩ := hess j hj
  have hxi_ess : x i ∈ essentialOrthant (J i) := by
    have h := mem_restrictedEssentialOrthant_iff.1 (hx i)
    exact mem_essentialOrthant_iff.2 ⟨h.1, h.2.1⟩
  obtain ⟨h0, _, _, _, _, hpos, _, _, _⟩ := isExtendedUtility_iff.1 (hu i)
  have hp_pos : 0 < priceThreshold (u i) (x i) j := by
    rw [priceThreshold_def]
    exact div_pos (hpos (x i) hxi_ess j hiJ) (hpos (x i) hxi_ess 0 h0)
  rw [equilibriumPrices_def, ite_eq_right_iff.2 fun h ↦ absurd h hj]
  exact hp_pos.trans_le
    (Finset.le_sup' (fun k ↦ priceThreshold (u k) (x k) j) (Finset.mem_univ i))

/-- Characterization of unblocked states under the extended zero-holding model: a state in the
extended domain is unblocked if and only if every agent matches `equilibriumPrices` on its
essential goods `J i` and does not exceed `equilibriumPrices` on its inessential goods `J₀ i`. -/
theorem restrictedEssentialOrthant_unblocked_iff {m n : ℕ} [Nonempty (Fin m)]
    {u : Fin m → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {J J₀ : Fin m → Set (Fin (n + 1))}
    (hu : ∀ i, IsExtendedUtility (u i) (J i) (J₀ i))
    {x : Fin m → EuclideanSpace ℝ (Fin (n + 1))}
    (hx : ∀ i, x i ∈ restrictedEssentialOrthant (J i) (J₀ i)) :
    IsUnblockedState u x ↔
      ∀ i : Fin m, ∀ j : Fin (n + 1), j ≠ 0 →
        ((j ∈ J i → priceThreshold (u i) (x i) j = equilibriumPrices u x j) ∧
          (j ∈ J₀ i → priceThreshold (u i) (x i) j ≤ equilibriumPrices u x j)) := by
  rw [isUnblockedState_iff_equal_max_threshold]
  refine ⟨fun h i j hj ↦ ?_, fun h i j hj ↦ ?_⟩
  · refine ⟨fun hjJ ↦ (h i j hj).1 ((mem_restrictedEssentialOrthant_iff.1 (hx i)).2.1 j hjJ),
      fun hj0 ↦ (h i j hj).2 ((mem_restrictedEssentialOrthant_iff.1 (hx i)).2.2 j hj0)⟩
  · refine ⟨fun hxj_pos ↦ ?_, fun _ ↦ ?_⟩
    · obtain ⟨_, _, huniv, _, _, _, _, _, _⟩ := isExtendedUtility_iff.1 (hu i)
      have hj_not_J0 : j ∉ J₀ i := fun hj0 ↦ by
        have hz := (mem_restrictedEssentialOrthant_iff.1 (hx i)).2.2 j hj0
        linarith
      have hjJ : j ∈ J i := (huniv.symm ▸ Set.mem_univ j).resolve_right hj_not_J0
      exact (h i j hj).1 hjJ
    · rw [equilibriumPrices_def, ite_eq_right_iff.2 fun h0 ↦ absurd h0 hj]
      exact Finset.le_sup' (fun k ↦ priceThreshold (u k) (x k) j) (Finset.mem_univ i)

/-! ### 3. Bilateral Trading Scheme (`BTS`) Algorithm and Termination -/

/-- Average threshold price vector across agents in the Bilateral Trading Scheme (`1` for money
and the arithmetic mean of agents' price thresholds for non-money goods `j ≠ 0`). -/
@[nolint defsWithUnderscore]
noncomputable def btsAveragePrice {m n : ℕ}
    (u : Fin m → EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin (n + 1))) (j : Fin (n + 1)) : ℝ :=
  if j = 0 then 1 else (∑ i : Fin m, priceThreshold (u i) (x i) j) / m

theorem btsAveragePrice_def {m n : ℕ}
    (u : Fin m → EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin (n + 1))) (j : Fin (n + 1)) :
    btsAveragePrice u x j =
      if j = 0 then 1 else (∑ i : Fin m, priceThreshold (u i) (x i) j) / m := by rfl

@[simp]
theorem btsAveragePrice_zero {m n : ℕ}
    (u : Fin m → EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin (n + 1))) :
    btsAveragePrice u x 0 = 1 := by
  simp [btsAveragePrice_def]

/-- Positivity of `btsAveragePrice u x j` whenever at least one agent is present and holdings lie
in the essential orthants of admissible utility functions. -/
theorem btsAveragePrice_pos {m n : ℕ} [Nonempty (Fin m)]
    {u : Fin m → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {J : Fin m → Set (Fin (n + 1))}
    (hu : ∀ i, IsAdmissibleUtility (u i) (J i))
    {x : Fin m → EuclideanSpace ℝ (Fin (n + 1))}
    (hx : ∀ i, x i ∈ essentialOrthant (J i)) (j : Fin (n + 1)) :
    0 < btsAveragePrice u x j := by
  by_cases hj : j = 0
  · subst hj; simp
  · rw [btsAveragePrice_def, ite_eq_right_iff.2 fun h ↦ absurd h hj]
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 (Fin.pos ‹Nonempty (Fin m)›.some)
    refine div_pos ?_ hm_pos
    exact Finset.sum_pos (fun i _ ↦ priceThreshold_pos (hu i) (hx i) j) Finset.univ_nonempty

/-- Standard deviation of agents' price thresholds for good `j` around `btsAveragePrice u x j`. -/
@[nolint defsWithUnderscore]
noncomputable def btsPriceStdDev {m n : ℕ}
    (u : Fin m → EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin (n + 1))) (j : Fin (n + 1)) : ℝ :=
  Real.sqrt ((∑ i : Fin m, (priceThreshold (u i) (x i) j - btsAveragePrice u x j) ^ 2) / m)

theorem btsPriceStdDev_def {m n : ℕ}
    (u : Fin m → EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin (n + 1))) (j : Fin (n + 1)) :
    btsPriceStdDev u x j =
      Real.sqrt
        ((∑ i : Fin m, (priceThreshold (u i) (x i) j - btsAveragePrice u x j) ^ 2) / m) := by
  rfl

/-- Trajectory predicate for the Bilateral Trading Scheme (`BTS`) with geometric premium
shrinkage factor `lam ∈ (0, 1)`: starting from positive initial premiums `δ 0`, each step either
executes an available bilateral trade keeping premiums fixed or, when no trade is available, keeps
holdings fixed and scales every premium by `lam`. -/
@[nolint defsWithUnderscore]
def IsBTSTrajectory {m n : ℕ} [DecidableEq (Fin m)]
    (u : Fin m → EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (x : ℕ → Fin m → EuclideanSpace ℝ (Fin (n + 1)))
    (δ : ℕ → Fin m → Fin (n + 1) → ℝ) (lam : ℝ) : Prop :=
  lam ∈ Set.Ioo (0 : ℝ) 1 ∧
    (∀ i j, 0 < δ 0 i j) ∧
    ∀ k : ℕ,
      (∃ i₁ i₂ j π, IsTradeAvailable u (x k) (δ k) i₁ i₂ j π ∧
        x (k + 1) = executeTrade u (fun _ ↦ Set.univ) (x k) i₁ i₂ j π ∧ δ (k + 1) = δ k) ∨
      (IsNoTradeState u (x k) (δ k) ∧ x (k + 1) = x k ∧
        ∀ i j, δ (k + 1) i j = lam * δ k i j)

theorem isBTSTrajectory_def {m n : ℕ} [DecidableEq (Fin m)]
    (u : Fin m → EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (x : ℕ → Fin m → EuclideanSpace ℝ (Fin (n + 1)))
    (δ : ℕ → Fin m → Fin (n + 1) → ℝ) (lam : ℝ) :
    IsBTSTrajectory u x δ lam =
      (lam ∈ Set.Ioo (0 : ℝ) 1 ∧
        (∀ i j, 0 < δ 0 i j) ∧
        ∀ k : ℕ,
          (∃ i₁ i₂ j π, IsTradeAvailable u (x k) (δ k) i₁ i₂ j π ∧
            x (k + 1) = executeTrade u (fun _ ↦ Set.univ) (x k) i₁ i₂ j π ∧ δ (k + 1) = δ k) ∨
          (IsNoTradeState u (x k) (δ k) ∧ x (k + 1) = x k ∧
            ∀ i j, δ (k + 1) i j = lam * δ k i j)) := by rfl

theorem isBTSTrajectory_iff {m n : ℕ} [DecidableEq (Fin m)]
    {u : Fin m → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {x : ℕ → Fin m → EuclideanSpace ℝ (Fin (n + 1))}
    {δ : ℕ → Fin m → Fin (n + 1) → ℝ} {lam : ℝ} :
    IsBTSTrajectory u x δ lam ↔
      lam ∈ Set.Ioo (0 : ℝ) 1 ∧
        (∀ i j, 0 < δ 0 i j) ∧
        ∀ k : ℕ,
          (∃ i₁ i₂ j π, IsTradeAvailable u (x k) (δ k) i₁ i₂ j π ∧
            x (k + 1) = executeTrade u (fun _ ↦ Set.univ) (x k) i₁ i₂ j π ∧ δ (k + 1) = δ k) ∨
          (IsNoTradeState u (x k) (δ k) ∧ x (k + 1) = x k ∧
            ∀ i j, δ (k + 1) i j = lam * δ k i j) := by exact Iff.rfl

/-- Every `BTS` trajectory is a valid bilateral trading trajectory. -/
theorem isBTSTrajectory_isTradingTrajectory {m n : ℕ} [DecidableEq (Fin m)]
    {u : Fin m → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {x : ℕ → Fin m → EuclideanSpace ℝ (Fin (n + 1))}
    {δ : ℕ → Fin m → Fin (n + 1) → ℝ} {lam : ℝ}
    (hbts : IsBTSTrajectory u x δ lam) :
    IsTradingTrajectory u (fun _ ↦ Set.univ) x δ := by
  rw [isBTSTrajectory_iff] at hbts
  obtain ⟨hlam, hδ0, hstep⟩ := hbts
  have hδ_pos : ∀ k i j, 0 < δ k i j := by
    intro k
    induction k with
    | zero => exact hδ0
    | succ k ih =>
      intro i j
      rcases hstep k with ⟨_, _, _, _, _, _, hδ_eq⟩ | ⟨_, _, hδ_mul⟩
      · rw [hδ_eq]; exact ih i j
      · rw [hδ_mul i j]; exact mul_pos hlam.1 (ih i j)
  rw [isTradingTrajectory_def]
  refine ⟨hδ_pos, fun k ↦ ?_⟩
  rcases hstep k with htr | ⟨hno, hx_eq, hδ_mul⟩
  · exact Or.inl htr
  · refine Or.inr ⟨hno, hx_eq, fun i j ↦ ?_⟩
    rw [hδ_mul i j]
    exact mul_le_of_le_one_left (hδ_pos k i j).le hlam.2.le

/-- Along any `BTS` trajectory starting from strictly positive holdings with admissible utilities,
premiums converge to zero (`Tendsto δ atTop (𝓝 0)`). -/
theorem isBTSTrajectory_delta_tendsto_zero {m n : ℕ} [DecidableEq (Fin m)] [Nonempty (Fin m)]
    {u : Fin m → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hu : ∀ i, IsAdmissibleUtility (u i) Set.univ)
    {x : ℕ → Fin m → EuclideanSpace ℝ (Fin (n + 1))}
    {δ : ℕ → Fin m → Fin (n + 1) → ℝ} {lam : ℝ}
    (hx0 : ∀ i, x 0 i ∈ positiveOrthant n)
    (hbts : IsBTSTrajectory u x δ lam) :
    Tendsto δ atTop (𝓝 0) := by
  have htraj := isBTSTrajectory_isTradingTrajectory hbts
  have hx0_ess : ∀ i, x 0 i ∈ essentialOrthant Set.univ := fun i ↦
    essentialOrthant_univ n ▸ hx0 i
  obtain ⟨hx_ess, _, _, _⟩ := trajectory_invariants hu hx0_ess htraj
  rw [isTradingTrajectory_def] at htraj
  rw [isBTSTrajectory_iff] at hbts
  obtain ⟨hlam, _, hstep⟩ := hbts
  have hshrink_freq : ∀ N : ℕ, ∃ k ≥ N,
      IsNoTradeState u (x k) (δ k) ∧ x (k + 1) = x k ∧
        ∀ i j, δ (k + 1) i j = lam * δ k i j := by
    intro N
    by_contra hno_shrink
    push Not at hno_shrink
    have hδ_const : ∀ t : ℕ, δ (N + t) = δ N := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        rcases hstep (N + t) with ⟨_, _, _, _, _, _, hδ_eq⟩ | ⟨hno, hx_eq, hδ_mul⟩
        · rw [← Nat.add_assoc, hδ_eq, ih]
        · obtain ⟨i, j, hij⟩ := hno_shrink (N + t) (Nat.le_add_right N t) hno hx_eq
          exact False.elim (hij (hδ_mul i j))
    have hshift_traj :
        IsTradingTrajectory u (fun _ ↦ Set.univ) (fun t ↦ x (N + t)) (fun _ ↦ δ N) := by
      rw [isTradingTrajectory_def]
      refine ⟨fun _ i j ↦ htraj.1 N i j, fun t ↦ ?_⟩
      rcases hstep (N + t) with ⟨i₁, i₂, j, π, havail, hx_eq, _⟩ | ⟨hno, hx_eq, hδ_mul⟩
      · left
        rw [hδ_const t] at havail
        exact ⟨i₁, i₂, j, π, havail, by simpa [Nat.add_assoc] using hx_eq, rfl⟩
      · obtain ⟨i, j, hij⟩ := hno_shrink (N + t) (Nat.le_add_right N t) hno hx_eq
        exact False.elim (hij (hδ_mul i j))
    have hxN_pos : ∀ i, x N i ∈ positiveOrthant n := fun i ↦
      essentialOrthant_univ n ▸ hx_ess N i
    obtain ⟨K, hK⟩ := theorem3_finite_trades_at_fixed_premiums hu hxN_pos (htraj.1 N) hshift_traj
    have hno_NK := hK K le_rfl
    rcases hstep (N + K) with ⟨i₁, i₂, j, π, havail, _, _⟩ | ⟨hno, hx_eq, hδ_mul⟩
    · rw [hδ_const K] at havail
      rw [isNoTradeState_def] at hno_NK
      exact hno_NK i₁ i₂ j π havail
    · obtain ⟨i, j, hij⟩ := hno_shrink (N + K) (Nat.le_add_right N K) hno hx_eq
      exact hij (hδ_mul i j)
  have hδ_anti : ∀ {a b : ℕ}, a ≤ b → ∀ i j, δ b i j ≤ δ a i j := by
    intro a b hab i j
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction d with
    | zero => simp
    | succ d ih =>
      rcases htraj.2 (a + d) with ⟨_, _, _, _, _, _, hδ_eq⟩ | ⟨_, _, hδ_le⟩
      · have h1 : δ (a + (d + 1)) i j = δ (a + d) i j := by
          rw [← Nat.add_assoc, hδ_eq]
        exact h1.le.trans ih
      · exact (hδ_le i j).trans ih
  have hpow_shrink : ∀ r : ℕ, ∃ K : ℕ, ∀ i j, δ K i j ≤ lam ^ r * δ 0 i j := by
    intro r
    induction r with
    | zero => exact ⟨0, fun i j ↦ by simp⟩
    | succ r ih =>
      obtain ⟨K₀, hK₀⟩ := ih
      obtain ⟨k, hk_ge, _, _, hδ_mul⟩ := hshrink_freq K₀
      refine ⟨k + 1, fun i j ↦ ?_⟩
      rw [hδ_mul i j]
      have h1 : δ k i j ≤ lam ^ r * δ 0 i j := (hδ_anti hk_ge i j).trans (hK₀ i j)
      have h2 : lam * δ k i j ≤ lam * (lam ^ r * δ 0 i j) :=
        mul_le_mul_of_nonneg_left h1 hlam.1.le
      linarith [show lam ^ (r + 1) * δ 0 i j = lam * (lam ^ r * δ 0 i j) by ring]
  rw [tendsto_pi_nhds]
  intro i
  rw [tendsto_pi_nhds]
  intro j
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hpow_lim : Tendsto (fun r : ℕ ↦ lam ^ r * δ 0 i j) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hlam.1.le hlam.2).mul_const (δ 0 i j)
    simpa only [zero_mul] using h
  obtain ⟨r, hr⟩ := (hpow_lim.eventually (Iio_mem_nhds hε)).exists
  obtain ⟨K, hK⟩ := hpow_shrink r
  refine ⟨K, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, Pi.zero_apply, Pi.zero_apply, sub_zero, abs_of_pos (htraj.1 k i j)]
  exact ((hδ_anti hk i j).trans (hK i j)).trans_lt hr

/-- Full convergence and finite stopping of the Bilateral Trading Scheme (`BTS`): any `BTS`
trajectory starting from positive holdings converges to a price-holdings equilibrium `x̄`, the
averaged `BTS` prices converge to `equilibriumPrices u x̄`, and for every pair of positive stopping
tolerances `ε_p, ε_δ`, both termination criteria hold eventually along the trajectory. -/
theorem bts_convergence_and_termination {m n : ℕ} [DecidableEq (Fin m)] [Nonempty (Fin m)]
    {u : Fin m → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hu : ∀ i, IsAdmissibleUtility (u i) Set.univ)
    {x : ℕ → Fin m → EuclideanSpace ℝ (Fin (n + 1))}
    {δ : ℕ → Fin m → Fin (n + 1) → ℝ} {lam : ℝ}
    (hx0 : ∀ i, x 0 i ∈ positiveOrthant n)
    (hbts : IsBTSTrajectory u x δ lam) :
    ∃ xBar : Fin m → EuclideanSpace ℝ (Fin (n + 1)),
      IsPriceHoldingsEquilibrium u (fun _ ↦ Set.univ) xBar (equilibriumPrices u xBar) ∧
      Tendsto x atTop (𝓝 xBar) ∧
      (∀ j : Fin (n + 1),
        Tendsto (fun k ↦ btsAveragePrice u (x k) j) atTop (𝓝 (equilibriumPrices u xBar j))) ∧
      (∀ {ε_p ε_δ : ℝ}, 0 < ε_p → 0 < ε_δ →
        ∀ᶠ k in atTop,
          (∀ j : Fin (n + 1), j ≠ 0 → btsPriceStdDev u (x k) j < ε_p) ∧
          (∀ i : Fin m, ∀ j : Fin (n + 1), δ k i j < ε_δ)) := by
  have htraj := isBTSTrajectory_isTradingTrajectory hbts
  have hδ_lim := isBTSTrajectory_delta_tendsto_zero hu hx0 hbts
  obtain ⟨xBar, hxBar_eq, _, hx_lim, hthr_lim⟩ :=
    theorem3_convergence_to_equilibrium hu hx0 htraj hδ_lim
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 (Fin.pos ‹Nonempty (Fin m)›.some)
  have havg_lim : ∀ j : Fin (n + 1),
      Tendsto (fun k ↦ btsAveragePrice u (x k) j) atTop (𝓝 (equilibriumPrices u xBar j)) := by
    intro j
    by_cases hj : j = 0
    · subst hj
      simp only [btsAveragePrice_zero, equilibriumPrices_zero]
      exact tendsto_const_nhds
    · have heq : (fun k ↦ btsAveragePrice u (x k) j) =
          fun k ↦ (∑ i : Fin m, priceThreshold (u i) (x k i) j) / m := by
        ext k; rw [btsAveragePrice_def, ite_eq_right_iff.2 fun h ↦ absurd h hj]
      rw [heq]
      have hsum : Tendsto (fun k ↦ ∑ i : Fin m, priceThreshold (u i) (x k i) j) atTop
          (𝓝 (∑ _i : Fin m, equilibriumPrices u xBar j)) :=
        tendsto_finsetSum Finset.univ fun i _ ↦ hthr_lim i j hj
      have hdiv : Tendsto (fun k ↦ (∑ i : Fin m, priceThreshold (u i) (x k i) j) / m) atTop
          (𝓝 ((∑ _i : Fin m, equilibriumPrices u xBar j) / m)) := hsum.div_const m
      have htarget : (∑ _i : Fin m, equilibriumPrices u xBar j) / m =
          equilibriumPrices u xBar j := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_div_cancel_left₀ _ hm_pos.ne'
      rwa [htarget] at hdiv
  have hstd_lim : ∀ j : Fin (n + 1), j ≠ 0 →
      Tendsto (fun k ↦ btsPriceStdDev u (x k) j) atTop (𝓝 0) := by
    intro j hj
    have hterm : ∀ i : Fin m,
        Tendsto (fun k ↦ (priceThreshold (u i) (x k i) j - btsAveragePrice u (x k) j) ^ 2)
          atTop (𝓝 0) := by
      intro i
      have hdiff := (hthr_lim i j hj).sub (havg_lim j)
      simpa only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using
        hdiff.pow 2
    have hsum : Tendsto
        (fun k ↦ ∑ i : Fin m, (priceThreshold (u i) (x k i) j - btsAveragePrice u (x k) j) ^ 2)
        atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using
        tendsto_finsetSum Finset.univ fun i _ ↦ hterm i
    have hdiv : Tendsto
        (fun k ↦ (∑ i : Fin m,
          (priceThreshold (u i) (x k i) j - btsAveragePrice u (x k) j) ^ 2) / m)
        atTop (𝓝 0) := by
      simpa only [zero_div] using hsum.div_const m
    have hsqrt : Tendsto (fun k ↦ btsPriceStdDev u (x k) j) atTop (𝓝 (Real.sqrt 0)) := by
      simp_rw [btsPriceStdDev_def]
      exact Real.continuous_sqrt.continuousAt.tendsto.comp hdiv
    simpa only [Real.sqrt_zero] using hsqrt
  refine ⟨xBar, hxBar_eq, hx_lim, havg_lim, fun {ε_p ε_δ} hε_p hε_δ ↦ ?_⟩
  have hev_std : ∀ᶠ k in atTop, ∀ j : Fin (n + 1), j ≠ 0 → btsPriceStdDev u (x k) j < ε_p := by
    rw [Filter.eventually_all]
    intro j
    by_cases hj : j = 0
    · exact Eventually.of_forall fun _ h ↦ absurd hj h
    · filter_upwards [(hstd_lim j hj).eventually (Iio_mem_nhds hε_p)] with k hk _
      exact hk
  have hev_delta : ∀ᶠ k in atTop, ∀ i : Fin m, ∀ j : Fin (n + 1), δ k i j < ε_δ := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro j
    have hlim_ij : Tendsto (fun k ↦ δ k i j) atTop (𝓝 0) := by
      simpa only [Pi.zero_apply] using tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hδ_lim i) j
    exact hlim_ij.eventually (Iio_mem_nhds hε_δ)
  exact hev_std.and hev_delta

end Papers.arxiv_2305_17577
