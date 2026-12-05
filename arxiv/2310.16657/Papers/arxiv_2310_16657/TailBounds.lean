module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ze-Chun Hu, Xue Peng, Renming Song, Yuan
   Tan, "The asymptotic behavior of rarely visited edges of the simple random walk",
   arXiv:2310.16657 (v2), https://arxiv.org/abs/2310.16657. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_16657.SubsetMoments

import Papers.arxiv_2310_16657.TailAsymptotics

/-!
# Large-Deviation Tail Asymptotics for Rarely Visited Edge Counts

This module establishes the truncated moment tail bounds (`Lemma 3.3`) and the logarithmic tail
bounds for the total count `α(n)` and the positive half-axis count `α⁺(n)` of rarely visited edges
of a one-dimensional simple symmetric random walk up to time `n`, formalizing Section 3.1
(Lemma 3.3) and Section 3.2 (Theorem 1.2 and Remark 3.6) of Ze-Chun Hu, Xue
Peng, Renming Song, and Yuan Tan, *The asymptotic behavior of rarely visited edges of the simple
random walk* (`arXiv:2310.16657v2`).

Combining the `k`-subset moment asymptotics (`lemma_main` and `lemma_main_pos`) with the
Stirling-based binomial estimates from `TailAsymptotics`, Markov's inequality on
`α_k(n) = (α(n)).choose k`, and a three-way range decomposition at `a (log n)^2` and
`a (1 + 2 δ) (log n)^2`, we establish the one-third tail-part estimates (`lem_tail_part_estimates`)
and show that for every `a > 0` and `ε > 0`, both `ℙ(α(n) > a (log n)^2)` and
`ℙ(α⁺(n) > a (log n)^2)` lie strictly between `n ^ (-2 a - ε)` and `n ^ (-2 a + ε)` for all
sufficiently large `n`.

## Main declarations

- `Papers.arxiv_2310_16657.lem_tail_part_estimates`: for `a_bar = a * (1 + 2 * δ)` and
  `k' n = ⌊2 * a * (1 + δ) * Real.log n⌋₊`, the upper (`m ≥ a_bar (log n)^2`) and lower
  (`m ≤ a (log n)^2`) tail sums of `ℙ(α(n) = m) * m.choose (k' n)` are each bounded by
  `(1 / 3) * 𝔼[α_{k'}(n)]` for sufficiently large `n` (Lemma 3.3).
- `Papers.arxiv_2310_16657.thm_inequality_of_alpha`: logarithmic upper and lower tail bounds
  `n ^ (-2 a - ε) < P.real {ω | a * (Real.log n) ^ 2 < (rarelyVisitedEdgeCount S n ω : ℝ)} <
  n ^ (-2 a + ε)` for sufficiently large `n` (Theorem 1.2).
- `Papers.arxiv_2310_16657.rem_alpha_positive`: analogous logarithmic upper and lower tail
  bounds for the positive half-axis rarely visited edge count `posRarelyVisitedEdgeCount S n`
  (Remark 3.6).

## Source correspondence

`Rarely-visited-edges_2026-1-19.tex` (`arXiv:2310.16657v2`):
- Section 3.1, Lemma 3.3 (lines 653–735, `\eqref{eq: part estimate01}`,
  `\eqref{eq: part estimate02}`): `lem_tail_part_estimates`.
- Section 1, Theorem 1.2 (lines 148–153) and Section 3.2
  (lines 759–872, `\eqref{eq: alpha n ineuq upper bound01}`, `\eqref{eq: alpha n upper}`,
  `\eqref{eq: E alpha lower bound}`, `\eqref{eq: alpha n lower}`): `thm_inequality_of_alpha`.
- Section 3.2, Remark 3.6 (lines 875–885): `rem_alpha_positive`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Papers.arxiv_2310_16657

/-! ### Finite-support expectation decomposition and Markov bounds -/

section ProbabilityDecomposition

private lemma integrable_finset_sum_simple {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_simple {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, ∑ i ∈ s, f i ω ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_simple s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integral_choose_eq_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℕ} (hX : Measurable X) {n : ℕ}
    (hX_le : ∀ ω, X ω ≤ n) (k : ℕ) :
    ∫ ω, ((X ω).choose k : ℝ) ∂P =
      ∑ m ∈ Finset.Icc 0 n, P.real {ω | X ω = m} * (m.choose k : ℝ) := by
  have hsum_pt : ∀ ω : Ω, ((X ω).choose k : ℝ) =
      ∑ m ∈ Finset.Icc 0 n, Set.indicator (X ⁻¹' {m}) (fun _ ↦ (m.choose k : ℝ)) ω := by
    intro ω
    rw [Finset.sum_eq_single (X ω)]
    · simp
    · intro m _ hm; simp [Set.indicator_of_notMem, Ne.symm hm]
    · intro hnot; exact False.elim (hnot (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hX_le ω⟩))
  simp_rw [hsum_pt]
  rw [integral_finset_sum_simple]
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [integral_indicator_const _ (hX (measurableSet_singleton m)), smul_eq_mul]
    rfl
  · intro m _; exact (integrable_const _).indicator (hX (measurableSet_singleton m))

private lemma measureReal_gt_eq_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℕ} (hX : Measurable X) {n : ℕ}
    (hX_le : ∀ ω, X ω ≤ n) (x : ℝ) :
    P.real {ω | x < (X ω : ℝ)} =
      ∑ m ∈ (Finset.Icc (0 : ℕ) n).filter (fun m : ℕ ↦ x < (m : ℝ)), P.real {ω | X ω = m} := by
  have hunion : {ω : Ω | x < (X ω : ℝ)} =
      ⋃ m ∈ (Finset.Icc (0 : ℕ) n).filter (fun m : ℕ ↦ x < (m : ℝ)), {ω | X ω = m} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_Icc, exists_prop]
    exact ⟨fun hx ↦ ⟨X ω, ⟨⟨Nat.zero_le _, hX_le ω⟩, hx⟩, rfl⟩,
      fun ⟨m, ⟨_, hm⟩, hXm⟩ ↦ hXm ▸ hm⟩
  rw [hunion, measureReal_biUnion_finset]
  · intro m₁ _ m₂ _ hne
    exact Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.symm.trans h2)
  · intro m _; exact hX (measurableSet_singleton m)

private lemma partition_Icc_three (n : ℕ) {x y : ℝ} (hxy : x < y) (f : ℕ → ℝ) :
    ∑ m ∈ Finset.Icc (0 : ℕ) n, f m =
      (∑ m ∈ (Finset.Icc (0 : ℕ) n).filter (fun m : ℕ ↦ y ≤ (m : ℝ)), f m) +
        (∑ m ∈ (Finset.Icc (0 : ℕ) n).filter (fun m : ℕ ↦ x < (m : ℝ) ∧ (m : ℝ) < y), f m) +
        (∑ m ∈ (Finset.Icc (0 : ℕ) n).filter (fun m : ℕ ↦ (m : ℝ) ≤ x), f m) := by
  have h1 :=
    (Finset.sum_filter_add_sum_filter_not (Finset.Icc (0 : ℕ) n) (fun m : ℕ ↦ y ≤ (m : ℝ)) f).symm
  have h2 := (Finset.sum_filter_add_sum_filter_not
    ((Finset.Icc (0 : ℕ) n).filter (fun m : ℕ ↦ ¬ y ≤ (m : ℝ))) (fun m : ℕ ↦ (m : ℝ) ≤ x) f).symm
  have hmid :
      ((Finset.Icc (0 : ℕ) n).filter (fun m : ℕ ↦ ¬ y ≤ (m : ℝ))).filter
          (fun m : ℕ ↦ ¬ (m : ℝ) ≤ x) =
        (Finset.Icc (0 : ℕ) n).filter (fun m : ℕ ↦ x < (m : ℝ) ∧ (m : ℝ) < y) := by
    ext m; simp only [Finset.mem_filter, not_le]; tauto
  have hlo :
      ((Finset.Icc (0 : ℕ) n).filter (fun m : ℕ ↦ ¬ y ≤ (m : ℝ))).filter
          (fun m : ℕ ↦ (m : ℝ) ≤ x) =
        (Finset.Icc (0 : ℕ) n).filter (fun m : ℕ ↦ (m : ℝ) ≤ x) := by
    ext m; simp only [Finset.mem_filter, not_le]
    exact ⟨fun ⟨⟨hm, _⟩, hmx⟩ ↦ ⟨hm, hmx⟩, fun ⟨hm, hmx⟩ ↦ ⟨⟨hm, lt_of_le_of_lt hmx hxy⟩, hmx⟩⟩
  rw [h1, h2, hmid, hlo]
  ring

private lemma subset_moments_of_half_subset_moments {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α_sub : ℕ → ℕ → Ω → ℕ}
    (hhalf : ∀ {a ε : ℝ} {k : ℕ → ℕ}, 0 < a → 0 < ε → ε < 1 / 2 →
      Tendsto (fun n : ℕ ↦ (k n : ℝ) / (a * Real.log n)) atTop (𝓝 1) →
      ∀ᶠ n : ℕ in atTop,
        (1 / 2) * ((1 / 2 - ε) * Real.log n) ^ k n < ∫ ω, (α_sub (k n) n ω : ℝ) ∂P ∧
          ∫ ω, (α_sub (k n) n ω : ℝ) ∂P < (1 / 2) * ((1 / 2 + ε) * Real.log n) ^ k n)
    {a ε : ℝ} {k : ℕ → ℕ} (ha : 0 < a) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (a * Real.log n)) atTop (𝓝 1)) :
    ∀ᶠ n : ℕ in atTop,
      ((1 / 2 - ε) * Real.log n) ^ k n < ∫ ω, (α_sub (k n) n ω : ℝ) ∂P ∧
        ∫ ω, (α_sub (k n) n ω : ℝ) ∂P < ((1 / 2 + ε) * Real.log n) ^ k n := by
  have hlog := tendsto_log_nat_atTop
  have hk_inf : Tendsto k atTop atTop := by
    have hmul := Tendsto.pos_mul_atTop one_pos hk (hlog.const_mul_atTop ha)
    have hkeq : ∀ᶠ n : ℕ in atTop,
        (k n : ℝ) = ((k n : ℝ) / (a * Real.log n)) * (a * Real.log n) := by
      filter_upwards [hlog.eventually_gt_atTop 1] with n hL
      have hne : a * Real.log n ≠ 0 := by positivity
      field_simp
    exact tendsto_natCast_atTop_iff.mp (Tendsto.congr' (hkeq.mono fun _ h ↦ h.symm) hmul)
  set r : ℝ := (1 / 2 - ε) / (1 / 2 - ε / 2)
  have hr0 : 0 < r := div_pos (by linarith) (by linarith)
  have hr1 : r < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hrpow : Tendsto (fun n : ℕ ↦ r ^ k n) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).comp hk_inf
  filter_upwards [hhalf ha (show 0 < ε / 2 by linarith) (show ε / 2 < 1 / 2 by linarith) hk,
    hlog.eventually_gt_atTop 1, hrpow.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))]
    with n ⟨hlo, hhi⟩ hL hpow
  have hL_pos : 0 < Real.log n := by linarith
  refine ⟨?_, ?_⟩
  · have hpos : 0 < ((1 / 2 - ε / 2) * Real.log n) ^ k n :=
      pow_pos (mul_pos (by linarith) hL_pos) _
    have h1 :
        ((1 / 2 - ε) * Real.log n) ^ k n < (1 / 2) * ((1 / 2 - ε / 2) * Real.log n) ^ k n := by
      have hne1 : (1 : ℝ) - ε ≠ 0 := by linarith
      have hdiv : ((1 / 2 - ε) * Real.log n) ^ k n =
          r ^ k n * ((1 / 2 - ε / 2) * Real.log n) ^ k n := by
        simp only [r, ← mul_pow]; congr 1; field_simp
      rw [hdiv]
      exact mul_lt_mul_of_pos_right hpow hpos
    exact h1.trans hlo
  · have hbase_pos : 0 < (1 / 2 + ε / 2) * Real.log n := mul_pos (by linarith) hL_pos
    have hpos : 0 < ((1 / 2 + ε / 2) * Real.log n) ^ k n := pow_pos hbase_pos _
    have h2 : ((1 / 2 + ε / 2) * Real.log n) ^ k n < ((1 / 2 + ε) * Real.log n) ^ k n := by
      rcases Nat.eq_zero_or_pos (k n) with hk0 | hk_pos
      · exfalso; have : r ^ 0 = 1 := pow_zero r; rw [hk0, this] at hpow; linarith
      · exact pow_lt_pow_left₀ (by nlinarith) hbase_pos.le hk_pos.ne'
    exact hhi.trans ((by linarith :
      (1 / 2) * ((1 / 2 + ε / 2) * Real.log n) ^ k n ≤
        ((1 / 2 + ε / 2) * Real.log n) ^ k n).trans_lt h2)

end ProbabilityDecomposition

/-! ### General tail-bound assembly (Steps 1–3) -/

section TailBoundAssembly

private lemma floor_mul_log_div_tendsto_one {b : ℝ} (hb : 0 < b) :
    Tendsto (fun n : ℕ ↦ ((⌊b * Real.log n⌋₊ : ℝ) / (b * Real.log n))) atTop (𝓝 1) := by
  have heq : ∀ᶠ n : ℕ in atTop,
      ((⌊b * Real.log n⌋₊ : ℝ) / (b * Real.log n)) =
        ((⌊b * Real.log n⌋₊ : ℝ) / Real.log n) / b := by
    filter_upwards [tendsto_log_nat_atTop.eventually_gt_atTop 1] with n hL; field_simp
  refine Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
  simpa [div_self hb.ne'] using (tendsto_floor_mul_log_div hb).div_const b

private lemma exists_nhds_zero_pos {f : ℝ → ℝ} {L : ℝ} (hcont : ContinuousAt f 0)
    (hL : f 0 < L) {B : ℝ} (hB : 0 < B) :
    ∃ η : ℝ, 0 < η ∧ η < B ∧ f η < L := by
  have hev : ∀ᶠ t : ℝ in 𝓝 0, f t < L := hcont.eventually (gt_mem_nhds hL)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨r, hr0, hr⟩ := hev
  refine ⟨min (B / 2) (r / 2), by positivity, by linarith [min_le_left (B / 2) (r / 2)], ?_⟩
  apply hr
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
  linarith [min_le_right (B / 2) (r / 2)]

private lemma eventually_floor_order {b₁ b₂ c : ℝ} (hb₁ : 0 < b₁) (hb₂ : b₁ ≤ b₂) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop,
      2 ≤ Real.log n ∧ ⌊b₁ * Real.log n⌋₊ ≤ ⌊b₂ * Real.log n⌋₊ ∧
        ⌊b₂ * Real.log n⌋₊ + 1 ≤ ⌊c * (Real.log n) ^ 2⌋₊ := by
  have hb₂_pos : 0 < b₂ := lt_of_lt_of_le hb₁ hb₂
  have hlog := tendsto_log_nat_atTop
  filter_upwards [hlog.eventually_gt_atTop 2,
    hlog.eventually_gt_atTop (2 * (b₂ + 1) / c)] with n hL2 hLb
  have hL_pos : 0 < Real.log n := by linarith
  have hk12 : ⌊b₁ * Real.log n⌋₊ ≤ ⌊b₂ * Real.log n⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right hb₂ hL_pos.le)
  have hM_ge : (⌊b₂ * Real.log n⌋₊ : ℝ) + 1 ≤ c * (Real.log n) ^ 2 := by
    have hk_le : (⌊b₂ * Real.log n⌋₊ : ℝ) ≤ b₂ * Real.log n :=
      Nat.floor_le (mul_nonneg hb₂_pos.le hL_pos.le)
    have h2 : 2 * (b₂ + 1) < Real.log n * c := (div_lt_iff₀ hc).mp hLb
    nlinarith
  have hkM : ⌊b₂ * Real.log n⌋₊ + 1 ≤ ⌊c * (Real.log n) ^ 2⌋₊ := by
    have hcast : ((⌊b₂ * Real.log n⌋₊ + 1 : ℕ) : ℝ) ≤ c * (Real.log n) ^ 2 := by
      push_cast; exact hM_ge
    exact Nat.le_floor hcast
  exact ⟨hL2.le, hk12, hkM⟩

private lemma half_add_mul_log_pow (η L : ℝ) (k : ℕ) :
    ((1 / 2 + η) * L) ^ k = (1 + 2 * η) ^ k * ((1 / 2) * L) ^ k := by
  rw [← mul_pow]; congr 1; ring

private lemma half_sub_mul_log_pow (η L : ℝ) (k : ℕ) :
    ((1 / 2 - η) * L) ^ k = (1 - 2 * η) ^ k * ((1 / 2) * L) ^ k := by
  rw [← mul_pow]; congr 1; ring

private lemma tail_upper_bound_of_subset_moments {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α : ℕ → Ω → ℕ}
    (hα_meas : ∀ n : ℕ, Measurable (α n)) (hα_le : ∀ n ω, α n ω ≤ n)
    (hmom : ∀ {a ε : ℝ} {k : ℕ → ℕ}, 0 < a → 0 < ε → ε < 1 / 2 →
      Tendsto (fun n : ℕ ↦ (k n : ℝ) / (a * Real.log n)) atTop (𝓝 1) →
      ∀ᶠ n : ℕ in atTop,
        ((1 / 2 - ε) * Real.log n) ^ k n < ∫ ω, ((α n ω).choose (k n) : ℝ) ∂P ∧
          ∫ ω, ((α n ω).choose (k n) : ℝ) ∂P < ((1 / 2 + ε) * Real.log n) ^ k n)
    {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      P.real {ω | a * (Real.log n) ^ 2 < (α n ω : ℝ)} < (n : ℝ) ^ (-2 * a + ε) := by
  have hcont : ContinuousAt (fun t : ℝ ↦ 2 * a * Real.log (1 + 2 * t)) 0 :=
    ((Real.continuousAt_log (by norm_num)).comp
      (continuous_const.add (continuous_const.mul continuous_id)).continuousAt).const_mul (2 * a)
  obtain ⟨η, hη0, hη1, hη_log⟩ := exists_nhds_zero_pos hcont
    (show 2 * a * Real.log (1 + 2 * (0 : ℝ)) < ε / 2 by simp; linarith)
    (by norm_num : (0 : ℝ) < 1 / 2)
  let k : ℕ → ℕ := fun n ↦ ⌊2 * a * Real.log n⌋₊
  let M : ℕ → ℕ := fun n ↦ ⌊a * (Real.log n) ^ 2⌋₊
  let rhs : ℕ → ℝ := fun n ↦
    ((1 + 2 * η) ^ k n * ((1 / 2) * Real.log n) ^ k n) / ((M n).choose (k n) : ℝ)
  have h_ev_pos : ∀ᶠ n : ℕ in atTop, 2 ≤ Real.log n ∧ k n + 1 ≤ M n :=
    (eventually_floor_order (show 0 < 2 * a by positivity) le_rfl ha).mono
      fun _ ⟨hL2, _, hkM⟩ ↦ ⟨hL2, hkM⟩
  have hrhs_pos : ∀ᶠ n : ℕ in atTop, 0 < rhs n := by
    filter_upwards [h_ev_pos] with n ⟨hL2, hkM⟩
    have hL_pos : 0 < Real.log n := by linarith
    have hchoose_pos : (0 : ℝ) < ((M n).choose (k n) : ℝ) := by
      exact_mod_cast Nat.choose_pos (Nat.le_of_lt hkM)
    dsimp only [rhs]; positivity
  have hrhs_lim : Tendsto (fun n : ℕ ↦ Real.log (rhs n) / Real.log n) atTop
      (𝓝 (2 * a * Real.log (1 + 2 * η) - 2 * a)) := by
    have hmaster := tendsto_choose_log_ratio (show 0 < 2 * a by positivity) ha
    have h1 := (tendsto_floor_mul_log_div (show 0 < 2 * a by positivity)).mul_const
      (Real.log (1 + 2 * η))
    have heq : ∀ᶠ n : ℕ in atTop,
        Real.log (rhs n) / Real.log n =
          ((k n : ℝ) / Real.log n) * Real.log (1 + 2 * η) +
            ((k n : ℝ) * Real.log ((1 / 2) * Real.log n) -
              Real.log (((M n).choose (k n) : ℝ))) / Real.log n := by
      filter_upwards [h_ev_pos] with n ⟨hL2, hkM⟩
      have hL_pos : 0 < Real.log n := by linarith
      have hchoose_pos : (0 : ℝ) < ((M n).choose (k n) : ℝ) := by
        exact_mod_cast Nat.choose_pos (Nat.le_of_lt hkM)
      dsimp only [rhs]
      rw [Real.log_div (by positivity) hchoose_pos.ne',
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      field_simp; ring
    refine Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
    have hlim_eq :
        2 * a * Real.log (1 + 2 * η) + ((2 * a) * Real.log ((2 * a) / (2 * a)) - 2 * a) =
          2 * a * Real.log (1 + 2 * η) - 2 * a := by
      rw [div_self (by positivity), Real.log_one]; ring
    have htot := h1.add hmaster
    rwa [hlim_eq] at htot
  have hrpow := eventually_lt_rpow_of_tendsto_log_div hrhs_pos hrhs_lim
    (show 2 * a * Real.log (1 + 2 * η) - 2 * a < -2 * a + ε by linarith)
  filter_upwards [hmom (show 0 < 2 * a by positivity) hη0 hη1
      (floor_mul_log_div_tendsto_one (show 0 < 2 * a by positivity)),
    h_ev_pos, hrpow] with n ⟨_, hmom_hi⟩ ⟨hL2, hkM⟩ hr_lt
  have hchoose_pos : (0 : ℝ) < ((M n).choose (k n) : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_of_lt hkM)
  have hmarkov :
      ((M n).choose (k n) : ℝ) * P.real {ω | a * (Real.log n) ^ 2 < (α n ω : ℝ)} ≤
        ∫ ω, ((α n ω).choose (k n) : ℝ) ∂P := by
    rw [integral_choose_eq_sum (hα_meas n) (hα_le n) (k n),
      measureReal_gt_eq_sum (hα_meas n) (hα_le n), Finset.mul_sum]
    calc
      ∑ m ∈ (Finset.Icc (0 : ℕ) n).filter (fun m : ℕ ↦ a * (Real.log n) ^ 2 < (m : ℝ)),
          ((M n).choose (k n) : ℝ) * P.real {ω | α n ω = m}
        ≤ ∑ m ∈ (Finset.Icc (0 : ℕ) n).filter (fun m : ℕ ↦ a * (Real.log n) ^ 2 < (m : ℝ)),
            P.real {ω | α n ω = m} * (m.choose (k n) : ℝ) := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          have hm_gt : a * (Real.log n) ^ 2 < (m : ℝ) := (Finset.mem_filter.mp hm).2
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left
            (by exact_mod_cast Nat.choose_le_choose (k n) (Nat.floor_le_of_le hm_gt.le))
            ENNReal.toReal_nonneg
      _ ≤ ∑ m ∈ Finset.Icc (0 : ℕ) n, P.real {ω | α n ω = m} * (m.choose (k n) : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ ↦ by positivity)
  have hprob_le : P.real {ω | a * (Real.log n) ^ 2 < (α n ω : ℝ)} ≤ rhs n := by
    rw [le_div_iff₀ hchoose_pos, mul_comm]
    exact hmarkov.trans (hmom_hi.le.trans_eq (half_add_mul_log_pow η (Real.log n) (k n)))
  exact hprob_le.trans_lt hr_lt

private lemma tail_high_part_estimate_of_subset_moments {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α : ℕ → Ω → ℕ}
    (hα_meas : ∀ n : ℕ, Measurable (α n)) (hα_le : ∀ n ω, α n ω ≤ n)
    (hmom : ∀ {a ε : ℝ} {k : ℕ → ℕ}, 0 < a → 0 < ε → ε < 1 / 2 →
      Tendsto (fun n : ℕ ↦ (k n : ℝ) / (a * Real.log n)) atTop (𝓝 1) →
      ∀ᶠ n : ℕ in atTop,
        ((1 / 2 - ε) * Real.log n) ^ k n < ∫ ω, ((α n ω).choose (k n) : ℝ) ∂P ∧
          ∫ ω, ((α n ω).choose (k n) : ℝ) ∂P < ((1 / 2 + ε) * Real.log n) ^ k n)
    {a δ : ℝ} (ha : 0 < a) (hδ0 : 0 < δ) :
    let a_bar := a * (1 + 2 * δ)
    let k' : ℕ → ℕ := fun n ↦ ⌊2 * a * (1 + δ) * Real.log n⌋₊
    ∀ᶠ n : ℕ in atTop,
      (∑ m ∈ (Finset.Icc (0 : ℕ) n).filter (fun m : ℕ ↦ a_bar * (Real.log n) ^ 2 ≤ (m : ℝ)),
        P.real {ω | α n ω = m} * (m.choose (k' n) : ℝ)) ≤
          (1 / 3) * ∫ ω, ((α n ω).choose (k' n) : ℝ) ∂P := by
  intro a_bar k'
  let d : ℝ := 2 * a
  let k'' : ℕ → ℕ := fun n ↦ ⌊d * (1 + 2 * δ) * Real.log n⌋₊
  let M_bar : ℕ → ℕ := fun n ↦ ⌊a_bar * (Real.log n) ^ 2⌋₊
  have ha_bar : 0 < a_bar := by dsimp [a_bar]; positivity
  have hd : 0 < d := by dsimp [d]; positivity
  have hb' : 0 < d * (1 + δ) := by positivity
  have hb'' : 0 < d * (1 + 2 * δ) := by positivity
  set x : ℝ := (1 + δ) / (1 + 2 * δ)
  set Φ_hi : ℝ :=
    (d * (1 + 2 * δ) * Real.log ((d * (1 + 2 * δ)) / (2 * a_bar)) - d * (1 + 2 * δ)) -
      (d * (1 + δ) * Real.log ((d * (1 + δ)) / (2 * a_bar)) - d * (1 + δ))
  have hΦ_hi_neg : Φ_hi < 0 := by
    have h1 : (d * (1 + 2 * δ)) / (2 * a_bar) = 1 := by dsimp [d, a_bar]; field_simp
    have h2 : (d * (1 + δ)) / (2 * a_bar) = x := by dsimp [d, a_bar, x]; field_simp
    have h3 : d * (1 + δ) = 2 * a_bar * x := by dsimp [d, a_bar, x]; field_simp
    have h4 : d * (1 + 2 * δ) = 2 * a_bar := by dsimp [d, a_bar]; ring
    have hx0 : 0 < x := by dsimp [x]; positivity
    have hx1 : x < 1 := by dsimp [x]; rw [div_lt_one (by positivity)]; linarith
    have hpos := one_sub_add_mul_log_pos hx0 hx1
    have hrewrite : Φ_hi = -2 * a_bar * (1 - x + x * Real.log x) := by
      dsimp [Φ_hi]; rw [h1, Real.log_one, h2, h3, h4]; ring
    nlinarith
  have hcont_hi : ContinuousAt
      (fun t : ℝ ↦ d * (1 + 2 * δ) * Real.log (1 + 2 * t) - d * (1 + δ) * Real.log (1 - 2 * t)) 0 :=
    (((Real.continuousAt_log (by norm_num)).comp
      (continuous_const.add (continuous_const.mul continuous_id)).continuousAt).const_mul _).sub
      (((Real.continuousAt_log (by norm_num)).comp
        (continuous_const.sub (continuous_const.mul continuous_id)).continuousAt).const_mul _)
  obtain ⟨η, hη0, hη1, hη_bound⟩ := exists_nhds_zero_pos hcont_hi
    (show d * (1 + 2 * δ) * Real.log (1 + 2 * (0 : ℝ)) -
      d * (1 + δ) * Real.log (1 - 2 * (0 : ℝ)) < -Φ_hi / 2 by simp; linarith)
    (by norm_num : (0 : ℝ) < 1 / 2)
  have hη_sub : 0 < 1 - 2 * η := by linarith
  have h_ord_ev : ∀ᶠ n : ℕ in atTop, 2 ≤ Real.log n ∧ k' n ≤ k'' n ∧ k'' n + 1 ≤ M_bar n :=
    eventually_floor_order hb' (by nlinarith) ha_bar
  let R₁ : ℕ → ℝ := fun n ↦
    ((1 + 2 * η) ^ k'' n / (1 - 2 * η) ^ k' n) *
      ((((1 / 2) * Real.log n) ^ k'' n / ((M_bar n).choose (k'' n) : ℝ)) /
        (((1 / 2) * Real.log n) ^ k' n / ((M_bar n).choose (k' n) : ℝ)))
  have hR₁_pos : ∀ᶠ n : ℕ in atTop, 0 < R₁ n := by
    filter_upwards [h_ord_ev] with n ⟨hL2, hk12, hk''M⟩
    have hL_pos : 0 < Real.log n := by linarith
    have hc1 : (0 : ℝ) < ((M_bar n).choose (k'' n) : ℝ) := by
      exact_mod_cast Nat.choose_pos (Nat.le_of_lt hk''M)
    have hc2 : (0 : ℝ) < ((M_bar n).choose (k' n) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : k' n ≤ M_bar n)
    dsimp only [R₁]; positivity
  have hR₁_lt := eventually_lt_const_of_tendsto_log_div hR₁_pos
    (tendsto_choose_pair_ratio_log_div hb'' hb' ha_bar hη0 hη1)
    (by dsimp [Φ_hi] at hη_bound; linarith) (by norm_num : (0 : ℝ) < 1 / 3)
  filter_upwards [hmom hb' hη0 hη1 (floor_mul_log_div_tendsto_one hb'),
    hmom hb'' hη0 hη1 (floor_mul_log_div_tendsto_one hb''),
    h_ord_ev, hR₁_lt] with n ⟨hm'_lo, _⟩ ⟨_, hm''_hi⟩ ⟨hL2, hk12, hk''M⟩ hR1
  have hL_pos : 0 < Real.log n := by linarith
  have hE'_pos : 0 < ∫ ω, ((α n ω).choose (k' n) : ℝ) ∂P := lt_trans (by positivity) hm'_lo
  have hc''_pos : (0 : ℝ) < ((M_bar n).choose (k'' n) : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_of_lt hk''M)
  have hsum_hi :
      (∑ m ∈ (Finset.Icc (0 : ℕ) n).filter (fun m : ℕ ↦ a_bar * (Real.log n) ^ 2 ≤ (m : ℝ)),
        P.real {ω | α n ω = m} * (m.choose (k' n) : ℝ)) ≤
      (∫ ω, ((α n ω).choose (k'' n) : ℝ) ∂P) *
        (((M_bar n).choose (k' n) : ℝ) / ((M_bar n).choose (k'' n) : ℝ)) := by
    rw [integral_choose_eq_sum (hα_meas n) (hα_le n) (k'' n), Finset.sum_mul]
    calc
      ∑ m ∈ (Finset.Icc (0 : ℕ) n).filter (fun m : ℕ ↦ a_bar * (Real.log n) ^ 2 ≤ (m : ℝ)),
          P.real {ω | α n ω = m} * (m.choose (k' n) : ℝ)
        ≤ ∑ m ∈ (Finset.Icc (0 : ℕ) n).filter (fun m : ℕ ↦ a_bar * (Real.log n) ^ 2 ≤ (m : ℝ)),
            P.real {ω | α n ω = m} * (m.choose (k'' n) : ℝ) *
              (((M_bar n).choose (k' n) : ℝ) / ((M_bar n).choose (k'' n) : ℝ)) := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          have hm_ge : a_bar * (Real.log n) ^ 2 ≤ (m : ℝ) := (Finset.mem_filter.mp hm).2
          have hcomb : (m.choose (k' n) : ℝ) * ((M_bar n).choose (k'' n) : ℝ) ≤
              (m.choose (k'' n) : ℝ) * ((M_bar n).choose (k' n) : ℝ) := by
            exact_mod_cast
              choose_mul_choose_le hk12 (Nat.le_of_lt hk''M) (Nat.floor_le_of_le hm_ge)
          have hdiv : (m.choose (k' n) : ℝ) ≤
              (m.choose (k'' n) : ℝ) *
                (((M_bar n).choose (k' n) : ℝ) / ((M_bar n).choose (k'' n) : ℝ)) := by
            rw [mul_div_assoc', le_div_iff₀ hc''_pos]; exact hcomb
          calc
            P.real {ω | α n ω = m} * (m.choose (k' n) : ℝ)
              ≤ P.real {ω | α n ω = m} * ((m.choose (k'' n) : ℝ) *
                  (((M_bar n).choose (k' n) : ℝ) / ((M_bar n).choose (k'' n) : ℝ))) :=
                mul_le_mul_of_nonneg_left hdiv ENNReal.toReal_nonneg
            _ = P.real {ω | α n ω = m} * (m.choose (k'' n) : ℝ) *
                  (((M_bar n).choose (k' n) : ℝ) / ((M_bar n).choose (k'' n) : ℝ)) := by ring
      _ ≤ ∑ m ∈ Finset.Icc (0 : ℕ) n, P.real {ω | α n ω = m} * (m.choose (k'' n) : ℝ) *
            (((M_bar n).choose (k' n) : ℝ) / ((M_bar n).choose (k'' n) : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ ↦ by positivity)
  have hratio_le :
      ((∫ ω, ((α n ω).choose (k'' n) : ℝ) ∂P) *
          (((M_bar n).choose (k' n) : ℝ) / ((M_bar n).choose (k'' n) : ℝ))) /
        (∫ ω, ((α n ω).choose (k' n) : ℝ) ∂P) ≤ R₁ n := by
    calc
      ((∫ ω, ((α n ω).choose (k'' n) : ℝ) ∂P) *
          (((M_bar n).choose (k' n) : ℝ) / ((M_bar n).choose (k'' n) : ℝ))) /
        (∫ ω, ((α n ω).choose (k' n) : ℝ) ∂P)
        ≤ (((1 / 2 + η) * Real.log n) ^ k'' n *
            (((M_bar n).choose (k' n) : ℝ) / ((M_bar n).choose (k'' n) : ℝ))) /
          (((1 / 2 - η) * Real.log n) ^ k' n) :=
          div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_right hm''_hi.le (by positivity)) (by positivity) hm'_lo.le
      _ = R₁ n := by
          dsimp only [R₁]
          rw [half_add_mul_log_pow η (Real.log n) (k'' n),
            half_sub_mul_log_pow η (Real.log n) (k' n)]
          field_simp
  have hle_third :
      (∫ ω, ((α n ω).choose (k'' n) : ℝ) ∂P) *
        (((M_bar n).choose (k' n) : ℝ) / ((M_bar n).choose (k'' n) : ℝ)) ≤
      (1 / 3) * ∫ ω, ((α n ω).choose (k' n) : ℝ) ∂P := by
    rw [← div_le_iff₀ hE'_pos]; exact hratio_le.trans hR1.le
  exact hsum_hi.trans hle_third

private lemma tail_low_part_estimate_of_subset_moments {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α : ℕ → Ω → ℕ}
    (hα_meas : ∀ n : ℕ, Measurable (α n)) (hα_le : ∀ n ω, α n ω ≤ n)
    (hmom : ∀ {a ε : ℝ} {k : ℕ → ℕ}, 0 < a → 0 < ε → ε < 1 / 2 →
      Tendsto (fun n : ℕ ↦ (k n : ℝ) / (a * Real.log n)) atTop (𝓝 1) →
      ∀ᶠ n : ℕ in atTop,
        ((1 / 2 - ε) * Real.log n) ^ k n < ∫ ω, ((α n ω).choose (k n) : ℝ) ∂P ∧
          ∫ ω, ((α n ω).choose (k n) : ℝ) ∂P < ((1 / 2 + ε) * Real.log n) ^ k n)
    {a δ : ℝ} (ha : 0 < a) (hδ0 : 0 < δ) :
    let k' : ℕ → ℕ := fun n ↦ ⌊2 * a * (1 + δ) * Real.log n⌋₊
    ∀ᶠ n : ℕ in atTop,
      (∑ m ∈ (Finset.Icc (0 : ℕ) n).filter (fun m : ℕ ↦ (m : ℝ) ≤ a * (Real.log n) ^ 2),
        P.real {ω | α n ω = m} * (m.choose (k' n) : ℝ)) ≤
          (1 / 3) * ∫ ω, ((α n ω).choose (k' n) : ℝ) ∂P := by
  intro k'
  let d : ℝ := 2 * a
  let k : ℕ → ℕ := fun n ↦ ⌊d * Real.log n⌋₊
  let M : ℕ → ℕ := fun n ↦ ⌊a * (Real.log n) ^ 2⌋₊
  have hd : 0 < d := by dsimp [d]; positivity
  have hb' : 0 < d * (1 + δ) := by positivity
  set Φ_lo : ℝ :=
    (d * Real.log (d / (2 * a)) - d) -
      (d * (1 + δ) * Real.log ((d * (1 + δ)) / (2 * a)) - d * (1 + δ))
  have hΦ_lo_neg : Φ_lo < 0 := by
    have h1 : d / (2 * a) = 1 := by dsimp [d]; field_simp
    have h2 : (d * (1 + δ)) / (2 * a) = 1 + δ := by dsimp [d]; field_simp
    have hpos := mul_log_sub_pos hδ0
    have hrewrite : Φ_lo = -2 * a * ((1 + δ) * Real.log (1 + δ) - δ) := by
      dsimp [Φ_lo]; rw [h1, Real.log_one, h2]; dsimp [d]; ring
    nlinarith
  have hcont_lo : ContinuousAt
      (fun t : ℝ ↦ d * Real.log (1 + 2 * t) - d * (1 + δ) * Real.log (1 - 2 * t)) 0 :=
    (((Real.continuousAt_log (by norm_num)).comp
      (continuous_const.add (continuous_const.mul continuous_id)).continuousAt).const_mul _).sub
      (((Real.continuousAt_log (by norm_num)).comp
        (continuous_const.sub (continuous_const.mul continuous_id)).continuousAt).const_mul _)
  obtain ⟨η, hη0, hη1, hη_bound⟩ := exists_nhds_zero_pos hcont_lo
    (show d * Real.log (1 + 2 * (0 : ℝ)) -
      d * (1 + δ) * Real.log (1 - 2 * (0 : ℝ)) < -Φ_lo / 2 by simp; linarith)
    (by norm_num : (0 : ℝ) < 1 / 2)
  have hη_sub : 0 < 1 - 2 * η := by linarith
  have h_ord_ev : ∀ᶠ n : ℕ in atTop, 2 ≤ Real.log n ∧ k n ≤ k' n ∧ k' n + 1 ≤ M n :=
    eventually_floor_order hd (by nlinarith) ha
  let R₂ : ℕ → ℝ := fun n ↦
    ((1 + 2 * η) ^ k n / (1 - 2 * η) ^ k' n) *
      ((((1 / 2) * Real.log n) ^ k n / ((M n).choose (k n) : ℝ)) /
        (((1 / 2) * Real.log n) ^ k' n / ((M n).choose (k' n) : ℝ)))
  have hR₂_pos : ∀ᶠ n : ℕ in atTop, 0 < R₂ n := by
    filter_upwards [h_ord_ev] with n ⟨hL2, hk01, hk'M⟩
    have hL_pos : 0 < Real.log n := by linarith
    have hc1 : (0 : ℝ) < ((M n).choose (k n) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : k n ≤ M n)
    have hc2 : (0 : ℝ) < ((M n).choose (k' n) : ℝ) := by
      exact_mod_cast Nat.choose_pos (Nat.le_of_lt hk'M)
    dsimp only [R₂]; positivity
  have hR₂_lt := eventually_lt_const_of_tendsto_log_div hR₂_pos
    (tendsto_choose_pair_ratio_log_div hd hb' ha hη0 hη1)
    (by dsimp [Φ_lo] at hη_bound; linarith) (by norm_num : (0 : ℝ) < 1 / 3)
  filter_upwards [hmom hb' hη0 hη1 (floor_mul_log_div_tendsto_one hb'),
    hmom hd hη0 hη1 (floor_mul_log_div_tendsto_one hd),
    h_ord_ev, hR₂_lt] with n ⟨hm'_lo, _⟩ ⟨_, hm0_hi⟩ ⟨hL2, hk01, hk'M⟩ hR2
  have hL_pos : 0 < Real.log n := by linarith
  have hE'_pos : 0 < ∫ ω, ((α n ω).choose (k' n) : ℝ) ∂P := lt_trans (by positivity) hm'_lo
  have hc0_pos : (0 : ℝ) < ((M n).choose (k n) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k n ≤ M n)
  have hsum_lo :
      (∑ m ∈ (Finset.Icc (0 : ℕ) n).filter (fun m : ℕ ↦ (m : ℝ) ≤ a * (Real.log n) ^ 2),
        P.real {ω | α n ω = m} * (m.choose (k' n) : ℝ)) ≤
      (∫ ω, ((α n ω).choose (k n) : ℝ) ∂P) *
        (((M n).choose (k' n) : ℝ) / ((M n).choose (k n) : ℝ)) := by
    rw [integral_choose_eq_sum (hα_meas n) (hα_le n) (k n), Finset.sum_mul]
    calc
      ∑ m ∈ (Finset.Icc (0 : ℕ) n).filter (fun m : ℕ ↦ (m : ℝ) ≤ a * (Real.log n) ^ 2),
          P.real {ω | α n ω = m} * (m.choose (k' n) : ℝ)
        ≤ ∑ m ∈ (Finset.Icc (0 : ℕ) n).filter (fun m : ℕ ↦ (m : ℝ) ≤ a * (Real.log n) ^ 2),
            P.real {ω | α n ω = m} * (m.choose (k n) : ℝ) *
              (((M n).choose (k' n) : ℝ) / ((M n).choose (k n) : ℝ)) := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          have hm_le : (m : ℝ) ≤ a * (Real.log n) ^ 2 := (Finset.mem_filter.mp hm).2
          have hcomb : (m.choose (k' n) : ℝ) * ((M n).choose (k n) : ℝ) ≤
              (m.choose (k n) : ℝ) * ((M n).choose (k' n) : ℝ) := by
            by_cases hmk' : k' n ≤ m
            · have hnat : m.choose (k' n) * (M n).choose (k n) ≤
                  m.choose (k n) * (M n).choose (k' n) := by
                simpa only [mul_comm] using choose_mul_choose_le hk01 hmk' (Nat.le_floor hm_le)
              exact_mod_cast hnat
            · have hzero : m.choose (k' n) = 0 := Nat.choose_eq_zero_of_lt (not_le.mp hmk')
              simp only [hzero, Nat.cast_zero, zero_mul]; positivity
          have hdiv : (m.choose (k' n) : ℝ) ≤
              (m.choose (k n) : ℝ) * (((M n).choose (k' n) : ℝ) / ((M n).choose (k n) : ℝ)) := by
            rw [mul_div_assoc', le_div_iff₀ hc0_pos]; exact hcomb
          calc
            P.real {ω | α n ω = m} * (m.choose (k' n) : ℝ)
              ≤ P.real {ω | α n ω = m} * ((m.choose (k n) : ℝ) *
                  (((M n).choose (k' n) : ℝ) / ((M n).choose (k n) : ℝ))) :=
                mul_le_mul_of_nonneg_left hdiv ENNReal.toReal_nonneg
            _ = P.real {ω | α n ω = m} * (m.choose (k n) : ℝ) *
                  (((M n).choose (k' n) : ℝ) / ((M n).choose (k n) : ℝ)) := by ring
      _ ≤ ∑ m ∈ Finset.Icc (0 : ℕ) n, P.real {ω | α n ω = m} * (m.choose (k n) : ℝ) *
            (((M n).choose (k' n) : ℝ) / ((M n).choose (k n) : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ ↦ by positivity)
  have hratio_le :
      ((∫ ω, ((α n ω).choose (k n) : ℝ) ∂P) *
          (((M n).choose (k' n) : ℝ) / ((M n).choose (k n) : ℝ))) /
        (∫ ω, ((α n ω).choose (k' n) : ℝ) ∂P) ≤ R₂ n := by
    calc
      ((∫ ω, ((α n ω).choose (k n) : ℝ) ∂P) *
          (((M n).choose (k' n) : ℝ) / ((M n).choose (k n) : ℝ))) /
        (∫ ω, ((α n ω).choose (k' n) : ℝ) ∂P)
        ≤ (((1 / 2 + η) * Real.log n) ^ k n *
            (((M n).choose (k' n) : ℝ) / ((M n).choose (k n) : ℝ))) /
          (((1 / 2 - η) * Real.log n) ^ k' n) :=
          div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_right hm0_hi.le (by positivity)) (by positivity) hm'_lo.le
      _ = R₂ n := by
          dsimp only [R₂]
          rw [half_add_mul_log_pow η (Real.log n) (k n),
            half_sub_mul_log_pow η (Real.log n) (k' n)]
          field_simp
  have hle_third :
      (∫ ω, ((α n ω).choose (k n) : ℝ) ∂P) *
        (((M n).choose (k' n) : ℝ) / ((M n).choose (k n) : ℝ)) ≤
      (1 / 3) * ∫ ω, ((α n ω).choose (k' n) : ℝ) ∂P := by
    rw [← div_le_iff₀ hE'_pos]; exact hratio_le.trans hR2.le
  exact hsum_lo.trans hle_third

private lemma tail_lower_bound_of_subset_moments {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α : ℕ → Ω → ℕ}
    (hα_meas : ∀ n : ℕ, Measurable (α n)) (hα_le : ∀ n ω, α n ω ≤ n)
    (hmom : ∀ {a ε : ℝ} {k : ℕ → ℕ}, 0 < a → 0 < ε → ε < 1 / 2 →
      Tendsto (fun n : ℕ ↦ (k n : ℝ) / (a * Real.log n)) atTop (𝓝 1) →
      ∀ᶠ n : ℕ in atTop,
        ((1 / 2 - ε) * Real.log n) ^ k n < ∫ ω, ((α n ω).choose (k n) : ℝ) ∂P ∧
          ∫ ω, ((α n ω).choose (k n) : ℝ) ∂P < ((1 / 2 + ε) * Real.log n) ^ k n)
    {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (-2 * a - ε) < P.real {ω | a * (Real.log n) ^ 2 < (α n ω : ℝ)} := by
  let Φ : ℝ → ℝ := fun t ↦
    2 * a * (1 + t) * Real.log ((1 + t) / (1 + 2 * t)) - 2 * a * (1 + t)
  have hcont_Φ : ContinuousAt Φ 0 := by
    have hquot : ContinuousAt (fun t : ℝ ↦ (1 + t) / (1 + 2 * t)) 0 :=
      (continuous_const.add continuous_id).continuousAt.div
        (continuous_const.add (continuous_const.mul continuous_id)).continuousAt (by norm_num)
    exact ((continuous_const.mul (continuous_const.add continuous_id)).continuousAt.mul
      ((Real.continuousAt_log (by norm_num)).comp hquot)).sub
      (continuous_const.mul (continuous_const.add continuous_id)).continuousAt
  obtain ⟨δ, hδ0, hδ1, hδ_bound⟩ := exists_nhds_zero_pos (f := fun t ↦ -Φ t) hcont_Φ.neg
    (show -Φ 0 < 2 * a + ε / 2 by simp [Φ, hε]) (by norm_num : (0 : ℝ) < 1 / 2)
  have hΦ_gt : -2 * a - ε / 2 < Φ δ := by linarith
  let a_bar : ℝ := a * (1 + 2 * δ); let d : ℝ := 2 * a
  let k' : ℕ → ℕ := fun n ↦ ⌊d * (1 + δ) * Real.log n⌋₊
  let M_bar : ℕ → ℕ := fun n ↦ ⌊a_bar * (Real.log n) ^ 2⌋₊
  have ha_bar : 0 < a_bar := by dsimp [a_bar]; positivity
  have hb' : 0 < d * (1 + δ) := by dsimp [d]; positivity
  have hcont_η : ContinuousAt (fun t : ℝ ↦ -(d * (1 + δ) * Real.log (1 - 2 * t))) 0 :=
    (((Real.continuousAt_log (by norm_num)).comp
      (continuous_const.sub (continuous_const.mul continuous_id)).continuousAt).const_mul _).neg
  obtain ⟨η, hη0, hη1, hη_bound⟩ := exists_nhds_zero_pos hcont_η
    (show -(d * (1 + δ) * Real.log (1 - 2 * (0 : ℝ))) < ε / 4 by simp [hε])
    (by norm_num : (0 : ℝ) < 1 / 2)
  have hη_sub : 0 < 1 - 2 * η := by linarith
  let lhs : ℕ → ℝ := fun n ↦
    (1 / 3) * (1 - 2 * η) ^ k' n * (((1 / 2) * Real.log n) ^ k' n / ((M_bar n).choose (k' n) : ℝ))
  have h_ev_pos : ∀ᶠ n : ℕ in atTop, 2 ≤ Real.log n ∧ k' n + 1 ≤ M_bar n :=
    (eventually_floor_order hb' le_rfl ha_bar).mono fun _ ⟨hL2, _, hk'M⟩ ↦ ⟨hL2, hk'M⟩
  have hlhs_pos : ∀ᶠ n : ℕ in atTop, 0 < lhs n := by
    filter_upwards [h_ev_pos] with n ⟨hL2, hk'M⟩
    have hc : (0 : ℝ) < ((M_bar n).choose (k' n) : ℝ) := by
      exact_mod_cast Nat.choose_pos (Nat.le_of_lt hk'M)
    have hL_pos : 0 < Real.log n := by linarith
    dsimp only [lhs]; positivity
  have hlhs_lim : Tendsto (fun n : ℕ ↦ Real.log (lhs n) / Real.log n) atTop
      (𝓝 (d * (1 + δ) * Real.log (1 - 2 * η) + Φ δ)) := by
    have hmaster := tendsto_choose_log_ratio hb' ha_bar
    have h0 : Tendsto (fun n : ℕ ↦ Real.log (1 / 3) / Real.log n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_log_nat_atTop
    have h1 := (tendsto_floor_mul_log_div hb').mul_const (Real.log (1 - 2 * η))
    have heq : ∀ᶠ n : ℕ in atTop,
        Real.log (lhs n) / Real.log n =
          Real.log (1 / 3) / Real.log n +
            ((k' n : ℝ) / Real.log n) * Real.log (1 - 2 * η) +
            ((k' n : ℝ) * Real.log ((1 / 2) * Real.log n) -
              Real.log (((M_bar n).choose (k' n) : ℝ))) / Real.log n := by
      filter_upwards [h_ev_pos] with n ⟨hL2, hk'M⟩
      have hL_pos : 0 < Real.log n := by linarith
      have hc : (0 : ℝ) < ((M_bar n).choose (k' n) : ℝ) := by
        exact_mod_cast Nat.choose_pos (Nat.le_of_lt hk'M)
      dsimp only [lhs]
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_div (by positivity) hc.ne', Real.log_pow, Real.log_pow]
      field_simp
    refine Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
    have hΦ_eq : d * (1 + δ) * Real.log ((d * (1 + δ)) / (2 * a_bar)) - d * (1 + δ) = Φ δ := by
      dsimp [d, a_bar, Φ]; congr 2; field_simp
    have htot := (h0.add h1).add hmaster
    rw [zero_add, hΦ_eq] at htot
    exact htot
  have hrpow := eventually_rpow_lt_of_tendsto_log_div hlhs_pos hlhs_lim
    (show -2 * a - ε < d * (1 + δ) * Real.log (1 - 2 * η) + Φ δ by linarith)
  filter_upwards [tail_high_part_estimate_of_subset_moments hα_meas hα_le hmom ha hδ0,
    tail_low_part_estimate_of_subset_moments hα_meas hα_le hmom ha hδ0,
    hmom hb' hη0 hη1 (floor_mul_log_div_tendsto_one hb'), h_ev_pos, hrpow] with
    n hhi_part hlo_part ⟨hm'_lo, _⟩ ⟨hL2, hk'M⟩ hr_gt
  have hL_pos : 0 < Real.log n := by linarith
  have hLsq_pos : 0 < (Real.log n) ^ 2 := sq_pos_of_pos hL_pos
  have hc : (0 : ℝ) < ((M_bar n).choose (k' n) : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_of_lt hk'M)
  have hxy : a * (Real.log n) ^ 2 < a_bar * (Real.log n) ^ 2 := by
    dsimp only [a_bar]; nlinarith [mul_pos ha hLsq_pos]
  have hpart := partition_Icc_three n hxy (fun m ↦ P.real {ω | α n ω = m} * (m.choose (k' n) : ℝ))
  have htot_eq :
      ∫ ω, ((α n ω).choose (k' n) : ℝ) ∂P =
        ∑ m ∈ Finset.Icc (0 : ℕ) n, P.real {ω | α n ω = m} * (m.choose (k' n) : ℝ) :=
    integral_choose_eq_sum (hα_meas n) (hα_le n) (k' n)
  have hhi_part' :
      (∑ m ∈ (Finset.Icc (0 : ℕ) n).filter (fun m : ℕ ↦ a_bar * (Real.log n) ^ 2 ≤ (m : ℝ)),
        P.real {ω | α n ω = m} * (m.choose (k' n) : ℝ)) ≤
          (1 / 3) * ∫ ω, ((α n ω).choose (k' n) : ℝ) ∂P := hhi_part
  have hlo_part' :
      (∑ m ∈ (Finset.Icc (0 : ℕ) n).filter (fun m : ℕ ↦ (m : ℝ) ≤ a * (Real.log n) ^ 2),
        P.real {ω | α n ω = m} * (m.choose (k' n) : ℝ)) ≤
          (1 / 3) * ∫ ω, ((α n ω).choose (k' n) : ℝ) ∂P := hlo_part
  have hmid_ge : (1 / 3) * ∫ ω, ((α n ω).choose (k' n) : ℝ) ∂P ≤
      ∑ m ∈ (Finset.Icc (0 : ℕ) n).filter
        (fun m : ℕ ↦ a * (Real.log n) ^ 2 < (m : ℝ) ∧ (m : ℝ) < a_bar * (Real.log n) ^ 2),
        P.real {ω | α n ω = m} * (m.choose (k' n) : ℝ) := by
    linarith [htot_eq, hpart, hhi_part', hlo_part']
  have hmid_le :
      (∑ m ∈ (Finset.Icc (0 : ℕ) n).filter
        (fun m : ℕ ↦ a * (Real.log n) ^ 2 < (m : ℝ) ∧ (m : ℝ) < a_bar * (Real.log n) ^ 2),
        P.real {ω | α n ω = m} * (m.choose (k' n) : ℝ)) ≤
      ((M_bar n).choose (k' n) : ℝ) * P.real {ω | a * (Real.log n) ^ 2 < (α n ω : ℝ)} := by
    rw [measureReal_gt_eq_sum (hα_meas n) (hα_le n), Finset.mul_sum]
    calc
      ∑ m ∈ (Finset.Icc (0 : ℕ) n).filter
          (fun m : ℕ ↦ a * (Real.log n) ^ 2 < (m : ℝ) ∧ (m : ℝ) < a_bar * (Real.log n) ^ 2),
          P.real {ω | α n ω = m} * (m.choose (k' n) : ℝ)
        ≤ ∑ m ∈ (Finset.Icc (0 : ℕ) n).filter
            (fun m : ℕ ↦ a * (Real.log n) ^ 2 < (m : ℝ) ∧ (m : ℝ) < a_bar * (Real.log n) ^ 2),
            ((M_bar n).choose (k' n) : ℝ) * P.real {ω | α n ω = m} := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          have hm_lt : (m : ℝ) < a_bar * (Real.log n) ^ 2 := (Finset.mem_filter.mp hm).2.2
          have hch : (m.choose (k' n) : ℝ) ≤ ((M_bar n).choose (k' n) : ℝ) := by
            exact_mod_cast Nat.choose_le_choose (k' n) (Nat.le_floor hm_lt.le)
          exact (mul_le_mul_of_nonneg_left hch ENNReal.toReal_nonneg).trans_eq (mul_comm _ _)
      _ ≤ ∑ m ∈ (Finset.Icc (0 : ℕ) n).filter (fun m : ℕ ↦ a * (Real.log n) ^ 2 < (m : ℝ)),
            ((M_bar n).choose (k' n) : ℝ) * P.real {ω | α n ω = m} := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
          intro m hm
          rcases Finset.mem_filter.mp hm with ⟨hm0, hgt, _⟩
          exact Finset.mem_filter.mpr ⟨hm0, hgt⟩
  have hprob_ge :
      ((1 / 3) * ∫ ω, ((α n ω).choose (k' n) : ℝ) ∂P) / ((M_bar n).choose (k' n) : ℝ) ≤
        P.real {ω | a * (Real.log n) ^ 2 < (α n ω : ℝ)} := by
    rw [div_le_iff₀ hc, mul_comm (P.real _)]
    exact hmid_ge.trans hmid_le
  have hlhs_le : lhs n ≤
      ((1 / 3) * ∫ ω, ((α n ω).choose (k' n) : ℝ) ∂P) / ((M_bar n).choose (k' n) : ℝ) := by
    dsimp only [lhs]
    have hnum : (1 / 3) * (1 - 2 * η) ^ k' n * ((1 / 2) * Real.log n) ^ k' n ≤
        (1 / 3) * ∫ ω, ((α n ω).choose (k' n) : ℝ) ∂P := by
      have hm'2 := hm'_lo.le
      rw [half_sub_mul_log_pow η (Real.log n) (k' n)] at hm'2
      linarith
    calc
      (1 / 3) * (1 - 2 * η) ^ k' n *
          (((1 / 2) * Real.log n) ^ k' n / ((M_bar n).choose (k' n) : ℝ))
        = ((1 / 3) * (1 - 2 * η) ^ k' n * ((1 / 2) * Real.log n) ^ k' n) /
            ((M_bar n).choose (k' n) : ℝ) := by ring
      _ ≤ ((1 / 3) * ∫ ω, ((α n ω).choose (k' n) : ℝ) ∂P) / ((M_bar n).choose (k' n) : ℝ) :=
          div_le_div_of_nonneg_right hnum hc.le
  exact hr_gt.trans_le (hlhs_le.trans hprob_ge)

private lemma exists_tail_bounds_of_subset_moments {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α : ℕ → Ω → ℕ}
    (hα_meas : ∀ n : ℕ, Measurable (α n)) (hα_le : ∀ n ω, α n ω ≤ n)
    (hmom : ∀ {a ε : ℝ} {k : ℕ → ℕ}, 0 < a → 0 < ε → ε < 1 / 2 →
      Tendsto (fun n : ℕ ↦ (k n : ℝ) / (a * Real.log n)) atTop (𝓝 1) →
      ∀ᶠ n : ℕ in atTop,
        ((1 / 2 - ε) * Real.log n) ^ k n < ∫ ω, ((α n ω).choose (k n) : ℝ) ∂P ∧
          ∫ ω, ((α n ω).choose (k n) : ℝ) ∂P < ((1 / 2 + ε) * Real.log n) ^ k n)
    {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n > N₀,
      (n : ℝ) ^ (-2 * a - ε) < P.real {ω | a * (Real.log n) ^ 2 < (α n ω : ℝ)} ∧
        P.real {ω | a * (Real.log n) ^ 2 < (α n ω : ℝ)} < (n : ℝ) ^ (-2 * a + ε) := by
  have hlo := tail_lower_bound_of_subset_moments hα_meas hα_le hmom ha hε
  have hhi := tail_upper_bound_of_subset_moments hα_meas hα_le hmom ha hε
  rw [eventually_atTop] at hlo hhi
  obtain ⟨N₁, hN₁⟩ := hlo; obtain ⟨N₂, hN₂⟩ := hhi
  exact ⟨max N₁ N₂, fun n hn ↦
    ⟨hN₁ n (le_of_lt (lt_of_le_of_lt (le_max_left N₁ N₂) hn)),
     hN₂ n (le_of_lt (lt_of_le_of_lt (le_max_right N₁ N₂) hn))⟩⟩

end TailBoundAssembly

/-! ### Main results: Lemma 3.3, Theorem 1.2, and Remark 3.6 -/

/-- For every `a > 0` and `δ > 0`, with `a_bar = a * (1 + 2 * δ)` and
`k' n = ⌊2 * a * (1 + δ) * Real.log n⌋₊`, the upper (`m ≥ a_bar (log n)^2`) and lower
(`m ≤ a (log n)^2`) tail sums of `ℙ(α(n) = m) * m.choose (k' n)` are each bounded above by
`(1 / 3) * 𝔼[α_{k'}(n)]` for all sufficiently large `n` (Lemma 3.3, `\label{lem-3.4}` of
`arXiv:2310.16657v2`). -/
theorem lem_tail_part_estimates {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S : ℕ → Ω → ℤ} [IsSimpleSymmRandomWalk P S]
    {a δ : ℝ} (ha : 0 < a) (hδ0 : 0 < δ) :
    let a_bar : ℝ := a * (1 + 2 * δ)
    let d : ℝ := 2 * a
    let k' : ℕ → ℕ := fun n ↦ ⌊d * (1 + δ) * Real.log n⌋₊
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      (∑' m : ℕ, if a_bar * (Real.log n) ^ 2 ≤ (m : ℝ) then
        P.real {ω | rarelyVisitedEdgeCount S n ω = m} * (m.choose (k' n) : ℝ) else 0) ≤
        (1 / 3) * ∫ ω, (rarelyVisitedEdgeSubsets S (k' n) n ω : ℝ) ∂P ∧
      (∑' m : ℕ, if (m : ℝ) ≤ a * (Real.log n) ^ 2 then
        P.real {ω | rarelyVisitedEdgeCount S n ω = m} * (m.choose (k' n) : ℝ) else 0) ≤
        (1 / 3) * ∫ ω, (rarelyVisitedEdgeSubsets S (k' n) n ω : ℝ) ∂P := by
  intro a_bar d k'
  have hS := IsSimpleSymmRandomWalkAt.measurable_step (P := P) (S := S) (x := 0)
  have hmom : ∀ {b ε : ℝ} {k : ℕ → ℕ}, 0 < b → 0 < ε → ε < 1 / 2 →
      Tendsto (fun n : ℕ ↦ (k n : ℝ) / (b * Real.log n)) atTop (𝓝 1) →
      ∀ᶠ n : ℕ in atTop,
        ((1 / 2 - ε) * Real.log n) ^ k n <
          ∫ ω, ((rarelyVisitedEdgeCount S n ω).choose (k n) : ℝ) ∂P ∧
        ∫ ω, ((rarelyVisitedEdgeCount S n ω).choose (k n) : ℝ) ∂P <
          ((1 / 2 + ε) * Real.log n) ^ k n := by
    intro b ε k hb hε0 hε1 hk
    simpa only [rarelyVisitedEdgeSubsets_eq_choose] using
      Filter.eventually_atTop.mpr (lemma_main (P := P) (S := S) hb hk hε0 hε1)
  have hhi : ∀ᶠ n : ℕ in atTop,
      (∑ m ∈ (Finset.Icc (0 : ℕ) n).filter (fun m : ℕ ↦ a_bar * (Real.log n) ^ 2 ≤ (m : ℝ)),
        P.real {ω | rarelyVisitedEdgeCount S n ω = m} * (m.choose (k' n) : ℝ)) ≤
          (1 / 3) * ∫ ω, ((rarelyVisitedEdgeCount S n ω).choose (k' n) : ℝ) ∂P :=
    tail_high_part_estimate_of_subset_moments
      (measurable_rarelyVisitedEdgeCount hS) (rarelyVisitedEdgeCount_le S) hmom ha hδ0
  have hlo : ∀ᶠ n : ℕ in atTop,
      (∑ m ∈ (Finset.Icc (0 : ℕ) n).filter (fun m : ℕ ↦ (m : ℝ) ≤ a * (Real.log n) ^ 2),
        P.real {ω | rarelyVisitedEdgeCount S n ω = m} * (m.choose (k' n) : ℝ)) ≤
          (1 / 3) * ∫ ω, ((rarelyVisitedEdgeCount S n ω).choose (k' n) : ℝ) ∂P :=
    tail_low_part_estimate_of_subset_moments
      (measurable_rarelyVisitedEdgeCount hS) (rarelyVisitedEdgeCount_le S) hmom ha hδ0
  rw [eventually_atTop] at hhi hlo
  obtain ⟨N₁, hN₁⟩ := hhi
  obtain ⟨N₂, hN₂⟩ := hlo
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hhi_n := hN₁ n (le_trans (le_max_left N₁ N₂) hn)
  have hlo_n := hN₂ n (le_trans (le_max_right N₁ N₂) hn)
  have hzero : ∀ m : ℕ, m ∉ Finset.Icc (0 : ℕ) n →
      P.real {ω | rarelyVisitedEdgeCount S n ω = m} * (m.choose (k' n) : ℝ) = 0 := by
    intro m hm
    have hnm : n < m := by
      simp only [Finset.mem_Icc, Nat.zero_le, true_and, not_le] at hm
      exact hm
    have hempty : {ω : Ω | rarelyVisitedEdgeCount S n ω = m} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun ω (hω : rarelyVisitedEdgeCount S n ω = m) ↦ by
        have hle := rarelyVisitedEdgeCount_le S n ω
        omega
    rw [hempty, measureReal_empty, zero_mul]
  have hsum_hi :
      (∑' m : ℕ, if a_bar * (Real.log n) ^ 2 ≤ (m : ℝ) then
        P.real {ω | rarelyVisitedEdgeCount S n ω = m} * (m.choose (k' n) : ℝ) else 0) =
      ∑ m ∈ (Finset.Icc (0 : ℕ) n).filter (fun m : ℕ ↦ a_bar * (Real.log n) ^ 2 ≤ (m : ℝ)),
        P.real {ω | rarelyVisitedEdgeCount S n ω = m} * (m.choose (k' n) : ℝ) := by
    have htsum :
        (∑' m : ℕ, if a_bar * (Real.log n) ^ 2 ≤ (m : ℝ) then
          P.real {ω | rarelyVisitedEdgeCount S n ω = m} * (m.choose (k' n) : ℝ) else 0) =
        ∑ m ∈ Finset.Icc (0 : ℕ) n, if a_bar * (Real.log n) ^ 2 ≤ (m : ℝ) then
          P.real {ω | rarelyVisitedEdgeCount S n ω = m} * (m.choose (k' n) : ℝ) else 0 := by
      refine tsum_eq_sum fun m hm ↦ ?_
      split_ifs
      · exact hzero m hm
      · rfl
    rw [htsum]
    exact (Finset.sum_filter (s := Finset.Icc (0 : ℕ) n)
      (fun m : ℕ ↦ a_bar * (Real.log n) ^ 2 ≤ (m : ℝ))
      (fun m ↦ P.real {ω | rarelyVisitedEdgeCount S n ω = m} * (m.choose (k' n) : ℝ))).symm
  have hsum_lo :
      (∑' m : ℕ, if (m : ℝ) ≤ a * (Real.log n) ^ 2 then
        P.real {ω | rarelyVisitedEdgeCount S n ω = m} * (m.choose (k' n) : ℝ) else 0) =
      ∑ m ∈ (Finset.Icc (0 : ℕ) n).filter (fun m : ℕ ↦ (m : ℝ) ≤ a * (Real.log n) ^ 2),
        P.real {ω | rarelyVisitedEdgeCount S n ω = m} * (m.choose (k' n) : ℝ) := by
    have htsum :
        (∑' m : ℕ, if (m : ℝ) ≤ a * (Real.log n) ^ 2 then
          P.real {ω | rarelyVisitedEdgeCount S n ω = m} * (m.choose (k' n) : ℝ) else 0) =
        ∑ m ∈ Finset.Icc (0 : ℕ) n, if (m : ℝ) ≤ a * (Real.log n) ^ 2 then
          P.real {ω | rarelyVisitedEdgeCount S n ω = m} * (m.choose (k' n) : ℝ) else 0 := by
      refine tsum_eq_sum fun m hm ↦ ?_
      split_ifs
      · exact hzero m hm
      · rfl
    rw [htsum]
    exact (Finset.sum_filter (s := Finset.Icc (0 : ℕ) n)
      (fun m : ℕ ↦ (m : ℝ) ≤ a * (Real.log n) ^ 2)
      (fun m ↦ P.real {ω | rarelyVisitedEdgeCount S n ω = m} * (m.choose (k' n) : ℝ))).symm
  refine ⟨?_, ?_⟩
  · simpa only [rarelyVisitedEdgeSubsets_eq_choose] using hsum_hi.trans_le hhi_n
  · simpa only [rarelyVisitedEdgeSubsets_eq_choose] using hsum_lo.trans_le hlo_n

/-- For every `a > 0` and `ε > 0`, the upper-tail probability
`ℙ(α(n) > a (log n)^2)` satisfies `n ^ (-2 a - ε) < ℙ(α(n) > a (log n)^2) < n ^ (-2 a + ε)` for
all sufficiently large `n` (Theorem 1.2, `\label{thm: inequality of alpha(n)}` of
`arXiv:2310.16657v2`). -/
theorem thm_inequality_of_alpha {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S : ℕ → Ω → ℤ} [IsSimpleSymmRandomWalk P S]
    {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n > N₀,
      (n : ℝ) ^ (-2 * a - ε) <
        P.real {ω | a * (Real.log n) ^ 2 < (rarelyVisitedEdgeCount S n ω : ℝ)} ∧
      P.real {ω | a * (Real.log n) ^ 2 < (rarelyVisitedEdgeCount S n ω : ℝ)} <
        (n : ℝ) ^ (-2 * a + ε) := by
  have hS := IsSimpleSymmRandomWalkAt.measurable_step (P := P) (S := S) (x := 0)
  refine exists_tail_bounds_of_subset_moments
    (measurable_rarelyVisitedEdgeCount hS) (rarelyVisitedEdgeCount_le S)
    (fun {b δ k} hb hδ0 hδ1 hk ↦ ?_) ha hε
  simpa only [rarelyVisitedEdgeSubsets_eq_choose] using
    Filter.eventually_atTop.mpr (lemma_main (P := P) (S := S) hb hk hδ0 hδ1)

/-- For every `a > 0` and `ε > 0`, the upper-tail probability
`ℙ(α⁺(n) > a (log n)^2)` for the positive half-axis rarely visited edge count satisfies
`n ^ (-2 a - ε) < ℙ(α⁺(n) > a (log n)^2) < n ^ (-2 a + ε)` for all sufficiently large `n`
(Remark 3.6, `\label{rem: alpha positive}` of `arXiv:2310.16657v2`). -/
theorem rem_alpha_positive {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S : ℕ → Ω → ℤ} [IsSimpleSymmRandomWalk P S]
    {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n > N₀,
      (n : ℝ) ^ (-2 * a - ε) <
        P.real {ω | a * (Real.log n) ^ 2 < (posRarelyVisitedEdgeCount S n ω : ℝ)} ∧
      P.real {ω | a * (Real.log n) ^ 2 < (posRarelyVisitedEdgeCount S n ω : ℝ)} <
        (n : ℝ) ^ (-2 * a + ε) := by
  have hS := IsSimpleSymmRandomWalkAt.measurable_step (P := P) (S := S) (x := 0)
  refine exists_tail_bounds_of_subset_moments
    (measurable_posRarelyVisitedEdgeCount hS) (posRarelyVisitedEdgeCount_le S)
    (fun {b δ k} hb hδ0 hδ1 hk ↦ ?_) ha hε
  simpa only [posRarelyVisitedEdgeSubsets_eq_choose] using
    subset_moments_of_half_subset_moments
      (fun {b' δ' k'} hb' hδ'0 hδ'1 hk' ↦
        Filter.eventually_atTop.mpr (lemma_main_pos (P := P) (S := S) hb' hk' hδ'0 hδ'1))
      hb hδ0 hδ1 hk

end Papers.arxiv_2310_16657
