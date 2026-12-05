module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Remco van der Hofstad, Bas Lodewijks,
   "Long-range first-passage percolation on the torus", arXiv:2311.16088,
   https://arxiv.org/abs/2311.16088. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_16088.GrowthRate
public import Papers.arxiv_2311_16088.LimitingConstants

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Basic
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Long-Range First-Passage Percolation on the Torus: Large-Deviation Upper Bounds

This module builds on `Papers.«arxiv-2311.16088».GrowthRate` and
`Papers.«arxiv-2311.16088».LimitingConstants` to formalize in Lean with standard Lean axioms the
non-asymptotic large-deviation upper bounds of Section 2.3 from Remco van der Hofstad and Bas
Lodewijks, *Long-range first-passage percolation on the torus*, `arXiv:2311.16088`:

1. **Path-bridge upper bounds**: deterministic decomposition
   `transmissionTime_le_discoveryTime_add_bridge` and the restricted-exploration excess-bridge
   bound `transmissionTime_le_discoveryTime_add_subset_excess_bridge`.
2. **Restricted exploration increments, cut rates, and exponential moments**: almost-sure
   telescoping identity `ae_subsetDiscoveryTime_eq_sum_div`, uniform subset cut-rate lower bound
   `subset_cutRate_lower_bound`, and exponential moment bound
   `integral_exp_mul_subsetDiscoveryTime_le`.
3. **Bridge tail and joint discovery-time large-deviation bounds**: shifted-exponential bridge
   tail bound `prob_fppBall_eq_and_excessBridge_ge_le`, joint Chernoff discovery-time bound
   `prob_discoveryTime_add_restricted_ge_le`, and parameterized tail upper bound
   `prob_transmissionTime_ge_le_of_parameters`.

## Main declarations

* `Papers.«arxiv-2311.16088».transmissionTime_le_discoveryTime_add_bridge`,
  `Papers.«arxiv-2311.16088».excessBridgeWeight`,
  `Papers.«arxiv-2311.16088».transmissionTime_le_discoveryTime_add_subset_excess_bridge`
* `Papers.«arxiv-2311.16088».ae_subsetDiscoveryTime_eq_sum_div`,
  `Papers.«arxiv-2311.16088».subset_cutRate_lower_bound`,
  `Papers.«arxiv-2311.16088».integral_exp_mul_subsetDiscoveryTime_le`
* `Papers.«arxiv-2311.16088».prob_fppBall_eq_and_excessBridge_ge_le`,
  `Papers.«arxiv-2311.16088».prob_discoveryTime_add_restricted_ge_le`,
  `Papers.«arxiv-2311.16088».prob_transmissionTime_ge_le_of_parameters`

## Source correspondence

* Section 2.3 (`sec-LD-diameter`, `eq:timeub`, `eq:nsquarebound`, `eq:bridge`):
  `transmissionTime_le_discoveryTime_add_bridge`,
  `transmissionTime_le_discoveryTime_add_subset_excess_bridge`,
  `integral_exp_mul_subsetDiscoveryTime_le`, `prob_fppBall_eq_and_excessBridge_ge_le`,
  `prob_discoveryTime_add_restricted_ge_le`, and `prob_transmissionTime_ge_le_of_parameters`.
-/

public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology Papers.arxiv_2311_16088

namespace Papers.arxiv_2311_16088

/-! ### 1. Path-Bridge Upper Bounds -/

/-- Path-bridge upper bound: for nonnegative edge weights, any vertices `x` and `y` in the
respective discovery balls at index `a` around `u` and `v` yield
`X_{u,v} ≤ τ_a^{(u)} + τ_a^{(v)} + T_{x,y}`. -/
theorem transmissionTime_le_discoveryTime_add_bridge {d m : ℕ} [NeZero m] {p : ℝ≥0∞} {α : ℝ}
    {E : TorusEdge d m → ℝ} (hE : ∀ e, 0 ≤ E e) (u v : DiscreteTorus d m) (a : ℕ)
    {x y : DiscreteTorus d m}
    (hx : x ∈ fppBall p α E u (discoveryTime p α E u a))
    (hy : y ∈ fppBall p α E v (discoveryTime p α E v a)) :
    transmissionTime p α E u v ≤
      discoveryTime p α E u a + discoveryTime p α E v a + pairWeight p α E x y := by
  have hyv := (transmissionTime_symm p α E y v).trans_le (mem_fppBall.mp hy)
  linarith [mem_fppBall.mp hx, transmissionTime_le_pairWeight p α E x y,
    transmissionTime_triangle (p := p) (α := α) hE u x v,
    transmissionTime_triangle (p := p) (α := α) hE x y v]

/-- Excess cut-edge bridge weight relative to an explored ball `S` around `u`:
`T_{x,y} - (sup_{z ∈ S} X^S_{u,z} - X^S_{u,x})`. -/
noncomputable def excessBridgeWeight {d m : ℕ} (p : ℝ≥0∞) (α : ℝ)
    (E : TorusEdge d m → ℝ) (S : Finset (DiscreteTorus d m)) (u : DiscreteTorus d m)
    (hu : u ∈ S) (x y : DiscreteTorus d m) : ℝ :=
  pairWeight p α E x y -
    (S.sup' ⟨u, hu⟩ (subsetTransmissionTime p α E S u) - subsetTransmissionTime p α E S u x)
theorem excessBridgeWeight_def {d m : ℕ} (p : ℝ≥0∞) (α : ℝ)
    (E : TorusEdge d m → ℝ) (S : Finset (DiscreteTorus d m)) (u : DiscreteTorus d m)
    (hu : u ∈ S) (x y : DiscreteTorus d m) : excessBridgeWeight p α E S u hu x y =
      pairWeight p α E x y - (S.sup' ⟨u, hu⟩ (subsetTransmissionTime p α E S u) -
        subsetTransmissionTime p α E S u x) := by rfl

/-- Restricted-exploration path-bridge upper bound: on `{fppBall p α E u (discoveryTime p α E u a)
= S}` with `S.card = a + 1` and `v ∉ S`, any `x ∈ S` and `y` in the `Sᶜ`-restricted discovery ball
around `v` yield `X_{u,v} ≤ τ_a^{(u)} + τ̂_a^{(v)} + excessBridgeWeight p α E S u hu x y`. -/
theorem transmissionTime_le_discoveryTime_add_subset_excess_bridge {d m : ℕ} [NeZero m]
    {p : ℝ≥0∞} {α : ℝ} {E : TorusEdge d m → ℝ} (hE : ∀ e, 0 ≤ E e)
    {S : Finset (DiscreteTorus d m)} {u v : DiscreteTorus d m} (hu : u ∈ S) (hv : v ∉ S)
    {a : ℕ} (hS_card : S.card = a + 1)
    (hball : fppBall p α E u (discoveryTime p α E u a) = S)
    {x y : DiscreteTorus d m} (hx : x ∈ S)
    (hy : y ∈ subsetFppBall p α E (Finset.univ \ S) v
      (subsetDiscoveryTime p α E (Finset.univ \ S) v a)) :
    transmissionTime p α E u v ≤ discoveryTime p α E u a +
      subsetDiscoveryTime p α E (Finset.univ \ S) v a + excessBridgeWeight p α E S u hu x y := by
  have hball' : subsetFppBall p α E Finset.univ u
      (subsetDiscoveryTime p α E Finset.univ u (S.card - 1)) = S := by
    simpa [subsetFppBall_univ, subsetDiscoveryTime_univ, hS_card] using hball
  have hτ_eq : discoveryTime p α E u a = S.sup' ⟨u, hu⟩ (subsetTransmissionTime p α E S u) := by
    simpa [subsetDiscoveryTime_univ, hS_card] using
      subsetDiscoveryTime_eq_sup'_of_subsetFppBall_eq hE (Finset.subset_univ S) hu hball'
  have hx_eq : transmissionTime p α E u x = subsetTransmissionTime p α E S u x := by
    simpa [subsetTransmissionTime_univ] using
      subsetTransmissionTime_eq_of_subsetFppBall_eq hE (Finset.subset_univ S) hu hball' hx
  have hyv := (transmissionTime_symm p α E y v).trans_le
    ((transmissionTime_le_subsetTransmissionTime p α E (Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ v, hv⟩) (mem_subsetFppBall.mp hy).1).trans (mem_subsetFppBall.mp hy).2)
  rw [excessBridgeWeight_def, ← hτ_eq, ← hx_eq]
  linarith [transmissionTime_le_pairWeight p α E x y,
    transmissionTime_triangle (p := p) (α := α) hE u x v,
    transmissionTime_triangle (p := p) (α := α) hE x y v]

/-! ### 2. Restricted Exploration Increments, Cut Rates, and Exponential Moments -/

private lemma isIidRateOneExp_edgeSpace (d m : ℕ) [NeZero m] :
    IsIidRateOneExp (edgeSpaceMeasure d m) fun e E ↦ E e := by
  rw [isIidRateOneExp_iff, edgeSpaceMeasure_def]
  exact ⟨ProbabilityTheory.iIndepFun_pi (μ := fun _ : TorusEdge d m ↦ expMeasure 1)
      (X := fun _ x ↦ x) (fun _ ↦ aemeasurable_id),
    fun e ↦ (measurePreserving_eval (fun _ : TorusEdge d m ↦ expMeasure 1) e).hasLaw⟩

/-- Almost-sure telescoping identity for `subsetDiscoveryTime` in terms of the rescaled
subset exploration increments and cut rates. -/
theorem ae_subsetDiscoveryTime_eq_sum_div {d m : ℕ} [NeZero m] {p : ℝ≥0∞} (hp : 1 ≤ p)
    (α : ℝ) {U : Finset (DiscreteTorus d m)} {v : DiscreteTorus d m} (hv : v ∈ U)
    {a : ℕ} (ha : a < U.card) :
    ∀ᵐ E ∂edgeSpaceMeasure d m, subsetDiscoveryTime p α E U v a = ∑ j : Fin a,
      subsetExplorationIncrement p α E U v j.1 /
        cutRate p α (subsetFppBall p α E U v (subsetDiscoveryTime p α E U v j.1)) U := by
  filter_upwards [ae_edgeSpaceMeasure_pos, ae_injOn_subsetTransmissionTime_edgeSpace hp α] with
    E hE_pos hE_inj
  have hE : ∀ e, 0 ≤ E e := fun e ↦ (hE_pos e).le
  have htele := (Finset.sum_range_sub (fun j ↦ subsetDiscoveryTime p α E U v j) a).symm
  rw [subsetDiscoveryTime_zero hE hv, sub_zero, ← Fin.sum_univ_eq_sum_range] at htele
  rw [htele]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hr_pos := cutRate_pos hp α (fun _ hu ↦ (mem_subsetFppBall.mp hu).1)
    (mem_subsetFppBall.mpr ⟨hv, (subsetTransmissionTime_self hE U v).le.trans
      (subsetDiscoveryTime_nonneg p α E U v j.1)⟩)
    (by rw [card_subsetFppBall_eq_of_injOn hE (hE_inj U v hv) (j.2.trans ha)]; omega)
  rw [subsetExplorationIncrement_def, mul_div_cancel_left₀ _ hr_pos.ne']

/-- Uniform spatial lower bound on the cut rate `cutRate p α B U` when `B ⊆ U` has size `j + 1`
with `j < a` and `|(Finset.univ \ U)| ≤ a + 1`. -/
theorem subset_cutRate_lower_bound {d : ℕ} (hd : 1 ≤ d) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {α : ℝ} (hα₀ : 0 ≤ α) (hαd : α < (d : ℝ)) :
    ∃ C_sub : ℝ, 0 < C_sub ∧
      ∀ (m : ℕ) [NeZero m] {U B : Finset (DiscreteTorus d m)} {a j : ℕ},
        B ⊆ U → B.card = j + 1 → (Finset.univ \ U).card ≤ a + 1 → j < a →
          ((j : ℝ) + 1) * (torusRateSum d m p α -
              C_sub * ((2 * a + 1 : ℕ) : ℝ) ^ (1 - α / (d : ℝ))) ≤ cutRate p α B U := by
  obtain ⟨C_sub, hC_sub_pos, hC⟩ := exists_subset_rate_sum_bound hd hp hα₀ hαd
  have hq_pos : 0 < 1 - α / (d : ℝ) :=
    sub_pos.mpr ((div_lt_one (by exact_mod_cast hd : (0 : ℝ) < d)).mpr hαd)
  refine ⟨C_sub, hC_sub_pos, fun m _ U B a j hBU hB_card hU_compl _ ↦ ?_⟩; rw [cutRate_def]
  let r_lb := torusRateSum d m p α - C_sub * ((2 * a + 1 : ℕ) : ℝ) ^ (1 - α / (d : ℝ))
  refine ((by rw [Finset.sum_const, nsmul_eq_mul, hB_card]; push_cast; rfl :
    ((j : ℝ) + 1) * r_lb = ∑ _ ∈ B, r_lb)).trans_le (Finset.sum_le_sum fun x hx ↦ ?_)
  let W_pre := B.erase x ∪ (Finset.univ \ U)
  let emb : DiscreteTorus d m ↪ DiscreteTorus d m := ⟨fun y ↦ x - y, sub_right_injective⟩
  have hdisj : Disjoint (U \ B) W_pre := Finset.disjoint_left.mpr fun y hyUB hyW ↦
    (Finset.mem_union.mp hyW).elim (fun h ↦ (Finset.mem_sdiff.mp hyUB).2
      (Finset.mem_of_mem_erase h)) fun h ↦ (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mp hyUB).1
  have hsum_le : torusRateSum d m p α ≤ (∑ y ∈ U \ B, torusNorm p (x - y) ^ (-α)) +
      ∑ y ∈ W_pre, torusNorm p (x - y) ^ (-α) := by
    rw [torusRateSum_eq_sum_erase p α x, ← Finset.sum_union hdisj]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun y hy ↦ by
      have hyx := (Finset.mem_erase.mp hy).1
      by_cases hyU : y ∈ U <;> by_cases hyB : y ∈ B <;> simp [W_pre, hyx, hyU, hyB])
      fun _ _ _ ↦ Real.rpow_nonneg (torusNorm_nonneg hp _) _
  have h0W : (0 : DiscreteTorus d m) ∉ W_pre.map emb := fun h0 ↦ by
    rcases Finset.mem_map.mp h0 with ⟨y, hyW, hy0⟩; have hyx : y = x := (sub_eq_zero.mp hy0).symm
    exact (Finset.mem_union.mp hyW).elim (fun h ↦ (Finset.mem_erase.mp h).1 hyx)
      fun h ↦ (Finset.mem_sdiff.mp h).2 (hyx ▸ hBU hx)
  have hW_card : (W_pre.map emb).card ≤ 2 * a + 1 := by
    have := Finset.card_union_le (B.erase x) (Finset.univ \ U)
    have := Finset.card_erase_of_mem hx; rw [Finset.card_map]; dsimp [W_pre]; omega
  have hC_bound : ∑ y ∈ W_pre, torusNorm p (x - y) ^ (-α) ≤
      C_sub * ((2 * a + 1 : ℕ) : ℝ) ^ (1 - α / (d : ℝ)) := by
    rw [show (∑ y ∈ W_pre, torusNorm p (x - y) ^ (-α)) =
        ∑ u ∈ W_pre.map emb, torusNorm p u ^ (-α) by simp [emb]]
    exact (hC m (W_pre.map emb) h0W).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (Nat.cast_nonneg _) (by exact_mod_cast hW_card) hq_pos.le) hC_sub_pos.le)
  dsimp only [r_lb]; linarith

private lemma harmonic_fin_le_one_add_log {n : ℕ} (hn : 1 ≤ n) :
    ∑ j : Fin n, ((j.1 : ℝ) + 1)⁻¹ ≤ 1 + Real.log (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    have hlog := Real.log_le_sub_one_of_pos
      (div_pos (Nat.cast_pos.mpr hn) (by positivity : (0 : ℝ) < (n : ℝ) + 1))
    rw [Real.log_div (Nat.cast_pos.mpr hn).ne' (by positivity), show (n : ℝ) / ((n : ℝ) + 1) - 1 =
      -((n : ℝ) + 1)⁻¹ by field_simp; ring] at hlog; push_cast; linarith

private lemma prod_inv_one_sub_div_le_exp {θ : ℝ} (hθ_nn : 0 ≤ θ) (hθ_lt : θ < 1) (a : ℕ) :
    ∏ j : Fin a, (1 - θ / ((j.1 : ℝ) + 1))⁻¹ ≤
      Real.exp (θ / (1 - θ) + θ * (1 + Real.log (a : ℝ))) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha_pos
  · simp [add_nonneg (div_nonneg hθ_nn (sub_pos.mpr hθ_lt).le) hθ_nn]
  obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha_pos.ne'
  have hprod_le : ∏ j : Fin (a' + 1), (1 - θ / ((j.1 : ℝ) + 1))⁻¹ ≤
      Real.exp (∑ j : Fin (a' + 1), θ / (((j.1 : ℝ) + 1) - θ)) := by
    refine (Finset.prod_le_prod₀ (fun j _ ↦ inv_nonneg.mpr (sub_pos.mpr ((div_lt_one
      (by positivity)).mpr (by linarith [(Nat.cast_nonneg j.1 : (0 : ℝ) ≤ j.1)]))).le)
      fun j _ ↦ ?_).trans_eq (Real.exp_sum _ _).symm
    have hden : 0 < ((j.1 : ℝ) + 1) - θ := by linarith [(Nat.cast_nonneg j.1 : (0 : ℝ) ≤ j.1)]
    rw [show (1 - θ / ((j.1 : ℝ) + 1))⁻¹ = θ / (((j.1 : ℝ) + 1) - θ) + 1 by
      field_simp [hden.ne']; ring]; exact Real.add_one_le_exp _
  refine hprod_le.trans (Real.exp_le_exp.mpr ?_); rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.cast_zero, zero_add, Fin.val_succ, Nat.cast_add, Nat.cast_one]
  have htail : ∑ j : Fin a', θ / (((j.1 : ℝ) + 1 + 1) - θ) ≤
      θ * (1 + Real.log ((a' + 1 : ℕ) : ℝ)) :=
    (Finset.sum_le_sum (g := fun j : Fin a' ↦ θ * ((j.1 : ℝ) + 1)⁻¹) fun j _ ↦ by
      rw [← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left hθ_nn (by positivity) (by linarith)).trans (by
    rw [← Finset.mul_sum]; refine mul_le_mul_of_nonneg_left ?_ hθ_nn
    rcases Nat.eq_zero_or_pos a' with rfl | ha' <;> [simp; linarith
      [harmonic_fin_le_one_add_log ha', Real.log_le_log (Nat.cast_pos.mpr ha')
        (by exact_mod_cast Nat.le_succ a' : (a' : ℝ) ≤ ((a' + 1 : ℕ) : ℝ))]])
  push_cast [Nat.succ_eq_add_one] at htail ⊢; linarith

/-- Exponential moment bound for `subsetDiscoveryTime`: when `cutRate p α B U ≥ (|B|) * r_min`
on explored balls of size `≤ a` and `0 ≤ s < r_min`, `exp(s * subsetDiscoveryTime)` is integrable
and bounded by `exp((s / r_min) / (1 - s / r_min) + (s / r_min) * (1 + log a))`. -/
theorem integral_exp_mul_subsetDiscoveryTime_le {d m : ℕ} [NeZero m] {p : ℝ≥0∞} (hp : 1 ≤ p)
    (α : ℝ) {U : Finset (DiscreteTorus d m)} {v : DiscreteTorus d m} (hv : v ∈ U)
    {a : ℕ} (ha : a < U.card) {r_min s : ℝ} (hr_pos : 0 < r_min)
    (hs_nn : 0 ≤ s) (hs_lt : s < r_min)
    (hcut : ∀ B ⊆ U, ∀ j < a, B.card = j + 1 → ((j : ℝ) + 1) * r_min ≤ cutRate p α B U) :
    Integrable (fun E ↦ Real.exp (s * subsetDiscoveryTime p α E U v a)) (edgeSpaceMeasure d m) ∧
      ∫ E, Real.exp (s * subsetDiscoveryTime p α E U v a) ∂(edgeSpaceMeasure d m) ≤
        Real.exp ((s / r_min) / (1 - s / r_min) + (s / r_min) * (1 + Real.log (a : ℝ))) := by
  let Z (j : Fin a) (E) := subsetExplorationIncrement p α E U v j.1
  let c (j : Fin a) : ℝ := s / (((j.1 : ℝ) + 1) * r_min)
  let X (j : Fin a) (E) : ℝ := c j * Z j E
  have hc_lt (j : Fin a) : c j < 1 := (div_lt_one (by positivity)).mpr
    (lt_of_lt_of_le hs_lt (by nlinarith [(Nat.cast_nonneg j.1 : (0 : ℝ) ≤ j.1)]))
  have hlaw := hasLaw_subsetExplorationIncrement_pi (isIidRateOneExp_edgeSpace d m) hp α hv ha
  have hZ_meas (j : Fin a) : Measurable (Z j) := measurable_subsetExplorationIncrement p α U v j.1
  have hZ_law (j : Fin a) : HasLaw (Z j) (expMeasure 1) (edgeSpaceMeasure d m) :=
    ((measurePreserving_eval (fun _ : Fin a ↦ expMeasure 1) j).hasLaw).comp hlaw
  have hX_meas (j : Fin a) : Measurable (X j) := measurable_const.mul (hZ_meas j)
  have hX_indep : iIndepFun X (edgeSpaceMeasure d m) :=
    iIndepFun.comp (by
      rw [ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map fun j ↦ (hZ_meas j).aemeasurable,
        hlaw.map_eq]
      exact congrArg Measure.pi (funext fun j ↦ (hZ_law j).map_eq.symm))
      (fun j x ↦ c j * x) fun _ ↦ measurable_const_mul _
  have hsum_int : Integrable (fun E ↦ Real.exp (1 * (∑ j : Fin a, X j) E))
      (edgeSpaceMeasure d m) := hX_indep.integrable_exp_mul_sum hX_meas fun j _ ↦
    (show (fun ω ↦ Real.exp (1 * X j ω)) = (fun x ↦ Real.exp (c j * x)) ∘ Z j by
      ext ω; simp [X]) ▸ (hZ_law j).integrable_comp
      ((TauCeti.Probability.integrable_exp_mul_expMeasure_iff one_pos).mpr (hc_lt j))
  have hmgf_sum : ∫ E, Real.exp (1 * (∑ j : Fin a, X j) E) ∂(edgeSpaceMeasure d m) =
      ∏ j : Fin a, (1 - c j)⁻¹ := by
    change mgf (∑ j : Fin a, X j) (edgeSpaceMeasure d m) 1 = _
    rw [hX_indep.mgf_sum hX_meas Finset.univ]; refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hcomp := (hZ_law j).integral_comp (f := fun x : ℝ ↦ Real.exp (c j * x))
      (Real.measurable_exp.comp (measurable_const_mul _)).aestronglyMeasurable
    rw [show mgf (X j) (edgeSpaceMeasure d m) 1 = mgf id (expMeasure 1) (c j) by
        simpa [mgf, Function.comp_apply, X, one_mul] using hcomp,
      TauCeti.Probability.mgf_id_expMeasure one_pos (hc_lt j), one_div]
  have hae_le : ∀ᵐ E ∂edgeSpaceMeasure d m,
      Real.exp (s * subsetDiscoveryTime p α E U v a) ≤ Real.exp (1 * (∑ j : Fin a, X j) E) := by
    filter_upwards [ae_edgeSpaceMeasure_pos, ae_subsetDiscoveryTime_eq_sum_div hp α hv ha,
      ae_all_iff.mpr fun j : Fin a ↦ ae_ball_subset_univ_card hp α U v hv (j.2.trans ha),
      ae_all_iff.mpr fun j : Fin a ↦ (ae_ball_subset_univ_card hp α U v hv
        (by omega : j.1 + 1 < U.card)).mono fun _ h ↦ h.2.2] with E hE_pos hdecomp hballs hnext
    rw [hdecomp, Finset.mul_sum, one_mul, Finset.sum_apply]
    refine Real.exp_le_exp.mpr (Finset.sum_le_sum fun j _ ↦ ?_)
    have hcut_lb := hcut _ (hballs j).2.1 j.1 j.2 (hballs j).2.2
    have hZ_nn : 0 ≤ Z j E := by
      dsimp [Z]; rw [subsetExplorationIncrement_def]
      exact mul_nonneg (lt_of_lt_of_le (by positivity) hcut_lb).le (sub_nonneg.mpr
        ((subsetDiscoveryTime_le_iff (fun e ↦ (hE_pos e).le) v (j.2.trans ha)
          (subsetDiscoveryTime_nonneg p α E U v (j.1 + 1))).mpr (by rw [hnext j]; omega)))
    exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hZ_nn (by positivity) hcut_lb)
      hs_nn).trans_eq (by dsimp [X, c]; ring)
  refine ⟨hsum_int.mono' (Real.measurable_exp.comp (measurable_const.mul
      (continuous_subsetDiscoveryTime p α U v a).measurable)).aestronglyMeasurable
      (hae_le.mono fun E hle ↦ by rwa [Real.norm_of_nonneg (Real.exp_pos _).le]),
    (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
      hsum_int hae_le).trans (hmgf_sum ▸ ?_)⟩
  rw [show (∏ j : Fin a, (1 - c j)⁻¹) = ∏ j : Fin a, (1 - (s / r_min) / ((j.1 : ℝ) + 1))⁻¹ from
    Finset.prod_congr rfl fun j _ ↦ by dsimp [c]; field_simp]
  exact prod_inv_one_sub_div_le_exp (div_nonneg hs_nn hr_pos.le) ((div_lt_one hr_pos).mpr hs_lt) a

/-! ### 3. Bridge Tail and Joint Discovery-Time Large-Deviation Bounds -/

private abbrev InEdge {d m : ℕ} (S : Finset (DiscreteTorus d m)) :=
  {e : TorusEdge d m // edgeInS S e}
private abbrev CutPair {d m : ℕ} (S U : Finset (DiscreteTorus d m)) := ↥(S ×ˢ (U \ S))
private abbrev RemEdge {d m : ℕ} (S U : Finset (DiscreteTorus d m)) :=
  {e : TorusEdge d m // edgeRem S U e}
private noncomputable def edgeOf {d m : ℕ} (P : TorusEdge d m → Prop) [DecidablePred P]
    (f : {e : TorusEdge d m // P e} → ℝ) (e : TorusEdge d m) : ℝ :=
  if h : P e then f ⟨e, h⟩ else 0
private lemma measurable_edgeOf {d m : ℕ} (P : TorusEdge d m → Prop) [DecidablePred P] :
    Measurable (edgeOf P : ({e : TorusEdge d m // P e} → ℝ) → TorusEdge d m → ℝ) :=
  measurable_pi_iff.mpr fun e ↦ by
    dsimp [edgeOf]; split_ifs with h
    exacts [measurable_pi_apply (⟨e, h⟩ : {e : TorusEdge d m // P e}), measurable_const]
private lemma symm_eq_edgeOfIn {d m : ℕ} (S U : Finset (DiscreteTorus d m))
    (f₁ : InEdge S → ℝ) (f₂ : CutPair S U → ℝ) (f₃ : RemEdge S U → ℝ) (e : TorusEdge d m)
    (he : ∀ w ∈ e.1, w ∈ S) :
    (threeWayEdgeConfigEquiv S U).symm ((f₁, f₂), f₃) e = edgeOf (edgeInS S) f₁ e := by
  have h := threeWayEdgeConfigEquiv_apply_left_left S U
    ((threeWayEdgeConfigEquiv S U).symm ((f₁, f₂), f₃)) ⟨e, edgeInS_iff.mpr he⟩
  rw [MeasurableEquiv.apply_symm_apply] at h; rw [edgeOf, dite_eq_left (edgeInS_iff.mpr he)]
  exact h.symm
private lemma edge_eq_edgeOfRem {d m : ℕ} (S U : Finset (DiscreteTorus d m))
    (E : TorusEdge d m → ℝ) (e : TorusEdge d m) (he : ∀ w ∈ e.1, w ∈ U \ S) :
    E e = edgeOf (edgeRem S U) (threeWayEdgeConfigEquiv S U E).2 e := by
  have hrem : edgeRem S U e := by
    rcases e with ⟨e, _⟩; induction e using Sym2.ind with | _ w₁ w₂ =>
    rw [edgeRem_iff, edgeInS_iff, edgeCross_iff]
    exact ⟨fun h ↦ (Finset.mem_sdiff.mp (he w₁ (by simp))).2 (h _ (by simp)),
      fun ⟨x, hxS, _, _, hxy⟩ ↦ (Finset.mem_sdiff.mp (he x (hxy ▸ by simp))).2 hxS⟩
  simp [edgeOf, hrem, threeWayEdgeConfigEquiv_apply_right]
private noncomputable def inBallSup {d m : ℕ} (p : ℝ≥0∞) (α : ℝ)
    (S : Finset (DiscreteTorus d m)) {u : DiscreteTorus d m} (hu : u ∈ S) (f₁ : InEdge S → ℝ) :
    ℝ := S.sup' ⟨u, hu⟩ (subsetTransmissionTime p α (edgeOf (edgeInS S) f₁) S u)
private noncomputable def cutR {d m : ℕ} [NeZero m] (p : ℝ≥0∞) (α : ℝ)
    (S : Finset (DiscreteTorus d m)) (xy : CutPair S Finset.univ) : ℝ :=
  edgeNorm p (cutPairOfEdge S Finset.univ xy) ^ (-α)
private noncomputable def cutC {d m : ℕ} [NeZero m] (p : ℝ≥0∞) (α : ℝ)
    (S : Finset (DiscreteTorus d m)) {u : DiscreteTorus d m} (hu : u ∈ S) (f₁ : InEdge S → ℝ)
    (xy : CutPair S Finset.univ) : ℝ :=
  inBallSup p α S hu f₁ - subsetTransmissionTime p α (edgeOf (edgeInS S) f₁) S u xy.1.1
private def ballCutEvent {d m : ℕ} [NeZero m] (p : ℝ≥0∞) (α : ℝ) (S : Finset (DiscreteTorus d m))
    {u : DiscreteTorus d m} (hu : u ∈ S) : Set ((InEdge S → ℝ) × (CutPair S Finset.univ → ℝ)) :=
  {q | ∀ xy, cutR p α S xy * cutC p α S hu q.1 xy < q.2 xy}
private noncomputable def ballCand {d m : ℕ} [NeZero m] (u v : DiscreteTorus d m) (a : ℕ) :
    Finset (Finset (DiscreteTorus d m)) :=
  let _ := Classical.propDecidable
  (Finset.univ.powersetCard (a + 1)).filter fun S : Finset (DiscreteTorus d m) ↦ u ∈ S ∧ v ∉ S
private lemma mem_ballCand {d m : ℕ} [NeZero m] {u v : DiscreteTorus d m} {a : ℕ}
    {S : Finset (DiscreteTorus d m)} : S ∈ ballCand u v a ↔ u ∈ S ∧ v ∉ S ∧ S.card = a + 1 := by
  classical
  simp only [ballCand, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h3, h1⟩, fun ⟨h2, h3, h1⟩ ↦ ⟨h1, h2, h3⟩⟩
private lemma measurable_cutC {d m : ℕ} [NeZero m] (p : ℝ≥0∞) (α : ℝ)
    (S : Finset (DiscreteTorus d m)) {u : DiscreteTorus d m} (hu : u ∈ S)
    (xy : CutPair S Finset.univ) : Measurable (fun f₁ ↦ cutC p α S hu f₁ xy) :=
  ((Continuous.finset_sup'_apply ⟨u, hu⟩ fun w _ ↦
    continuous_subsetTransmissionTime p α S u w).measurable.comp (measurable_edgeOf _)).sub
    ((continuous_subsetTransmissionTime p α S u xy.1.1).measurable.comp (measurable_edgeOf _))
private lemma measurableSet_fppBall_eq {d m : ℕ} [NeZero m] (p : ℝ≥0∞) (α : ℝ)
    (S : Finset (DiscreteTorus d m)) (u : DiscreteTorus d m) (a : ℕ) :
    MeasurableSet {E | fppBall p α E u (discoveryTime p α E u a) = S} := by
  simpa only [subsetFppBall_univ, subsetDiscoveryTime_univ] using
    measurableSet_subsetFppBall_eq p α Finset.univ S u a
private lemma measurableSet_ballCut {d m : ℕ} [NeZero m] (p : ℝ≥0∞) (α : ℝ)
    (S : Finset (DiscreteTorus d m)) {u : DiscreteTorus d m} (hu : u ∈ S) :
    MeasurableSet (ballCutEvent p α S hu) := by
  rw [show ballCutEvent p α S hu = ⋂ xy, {q : (InEdge S → ℝ) × (CutPair S Finset.univ → ℝ) |
      cutR p α S xy * cutC p α S hu q.1 xy < q.2 xy} by ext q; simp [ballCutEvent]]
  exact MeasurableSet.iInter fun xy ↦ measurableSet_lt (measurable_const.mul
    ((measurable_cutC p α S hu xy).comp measurable_fst)) ((measurable_pi_apply xy).comp
    measurable_snd)
private lemma ae_threeWay_symm_ball_split {d m : ℕ} [NeZero m] {p : ℝ≥0∞} (hp : 1 ≤ p)
    (α : ℝ) {S : Finset (DiscreteTorus d m)} {u : DiscreteTorus d m} (hu : u ∈ S) {a : ℕ}
    (hS_card : S.card = a + 1) :
    ∀ᵐ z ∂(((Measure.pi fun _ : InEdge S ↦ expMeasure 1).prod
        (Measure.pi fun _ : CutPair S Finset.univ ↦ expMeasure 1)).prod
      (Measure.pi fun _ : RemEdge S Finset.univ ↦ expMeasure 1)),
      let E := (threeWayEdgeConfigEquiv S Finset.univ).symm z
      (∀ e, 0 ≤ E e) ∧
      (fppBall p α E u (discoveryTime p α E u a) = S ↔ z.1 ∈ ballCutEvent p α S hu) ∧
      (fppBall p α E u (discoveryTime p α E u a) = S →
        discoveryTime p α E u a = inBallSup p α S hu z.1.1) := by
  have hae : ∀ᵐ E ∂edgeSpaceMeasure d m,
      (∀ e, 0 ≤ E e) ∧ Function.Injective (transmissionTime p α E u) :=
    ae_edgeSpaceMeasure_pos.mp ((ae_injective_transmissionTime hp α
      (isIidRateOneExp_edgeSpace d m)).mono fun _ h2 h1 ↦ ⟨fun e ↦ (h1 e).le, h2 u⟩)
  filter_upwards [(measurePreserving_threeWayEdgeConfigEquiv S
    Finset.univ).symm.quasiMeasurePreserving.ae hae] with ⟨⟨f₁, f₂⟩, f₃⟩ ⟨hE_nn, hinj⟩
  let E := (threeWayEdgeConfigEquiv S Finset.univ).symm ((f₁, f₂), f₃)
  have happ := (threeWayEdgeConfigEquiv S Finset.univ).apply_symm_apply ((f₁, f₂), f₃)
  have hsplit := subset_edge_partition_split hp α (Finset.subset_univ S) hu f₁ f₂ f₃
    (fun e ↦ (by rw [← threeWayEdgeConfigEquiv_apply_left_left S _ E e, happ] :
      f₁ e = E e.1) ▸ hE_nn e.1) (fun xy ↦ (by
      rw [← threeWayEdgeConfigEquiv_apply_left_right S _ E xy, happ] : f₂ xy = E _) ▸ hE_nn _)
    (fun e ↦ (by rw [← threeWayEdgeConfigEquiv_apply_right S _ E e, happ] :
      f₃ e = E e.1) ▸ hE_nn e.1) fun x _ y _ hxy ↦
      hinj (by simpa only [subsetTransmissionTime_univ] using hxy)
  simp only [subsetFppBall_univ, subsetDiscoveryTime_univ, hS_card, Nat.add_sub_cancel] at hsplit
  refine ⟨hE_nn, hsplit, fun hball ↦ ?_⟩
  have hτ := subsetDiscoveryTime_eq_sup'_of_subsetFppBall_eq hE_nn (Finset.subset_univ S) hu
    (by simpa [subsetFppBall_univ, subsetDiscoveryTime_univ, hS_card] using hball)
  rw [subsetDiscoveryTime_univ, hS_card, Nat.add_sub_cancel] at hτ
  exact hτ.trans (Finset.sup'_congr ⟨u, hu⟩ rfl fun w _ ↦ subsetTransmissionTime_congr_edges p α
    (symm_eq_edgeOfIn S Finset.univ f₁ f₂ f₃) u w)
private lemma ae_rem_good {d m : ℕ} [NeZero m] {p : ℝ≥0∞} (hp : 1 ≤ p) (α : ℝ)
    (S : Finset (DiscreteTorus d m)) {v : DiscreteTorus d m} (hv : v ∉ S) :
    ∀ᵐ f₃ ∂Measure.pi fun _ : RemEdge S Finset.univ ↦ expMeasure 1,
      (∀ e, 0 ≤ edgeOf (edgeRem S Finset.univ) f₃ e) ∧
        Set.InjOn (subsetTransmissionTime p α (edgeOf (edgeRem S Finset.univ) f₃)
          (Finset.univ \ S) v) (Finset.univ \ S : Finset (DiscreteTorus d m)) := by
  let U' := Finset.univ \ S
  let tt (f₃) (w) := subsetTransmissionTime p α (edgeOf (edgeRem S Finset.univ) f₃) U' v w
  have hm_inj : MeasurableSet {f₃ | Set.InjOn (tt f₃) U'} := by
    rw [show {f₃ | Set.InjOn (tt f₃) U'} = ⋂ w₁ ∈ U', ⋂ w₂ ∈ U', ⋂ (_ : w₁ ≠ w₂),
        {f₃ | tt f₃ w₁ ≠ tt f₃ w₂} by ext f₃; simp [Set.InjOn]; grind]
    exact MeasurableSet.biInter U'.countable_toSet fun w₁ _ ↦ MeasurableSet.biInter
      U'.countable_toSet fun w₂ _ ↦ MeasurableSet.iInter fun _ ↦ (measurableSet_eq_fun
        ((continuous_subsetTransmissionTime p α U' v w₁).measurable.comp (measurable_edgeOf _))
        ((continuous_subsetTransmissionTime p α U' v w₂).measurable.comp
          (measurable_edgeOf _))).compl
  have mp_rem :=
    measurePreserving_snd.comp (measurePreserving_threeWayEdgeConfigEquiv S Finset.univ)
  have hae_inj : ∀ᵐ f₃ ∂Measure.pi fun _ : RemEdge S Finset.univ ↦ expMeasure 1,
      Set.InjOn (tt f₃) U' := by
    rw [← mp_rem.map_eq, ae_map_iff mp_rem.measurable.aemeasurable hm_inj]
    filter_upwards [ae_injOn_subsetTransmissionTime_edgeSpace hp α] with E hE w₁ hw₁ w₂ hw₂ h
    have hc (w) : tt (threeWayEdgeConfigEquiv S Finset.univ E).2 w =
        subsetTransmissionTime p α E U' v w := subsetTransmissionTime_congr_edges p α
      (fun e he ↦ (edge_eq_edgeOfRem S Finset.univ E e he).symm) v w
    exact hE U' v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩) hw₁ hw₂
      ((hc w₁).symm.trans (h.trans (hc w₂)))
  filter_upwards [expMeasure_one_ae_pos_all, hae_inj] with f₃ hf₃ hinj
  exact ⟨fun e ↦ by dsimp [edgeOf]; split_ifs with h; exacts [(hf₃ ⟨e, h⟩).le, le_rfl], hinj⟩
private lemma expMeasure_one_Ici_le {b : ℝ} (hb : 0 ≤ b) :
    expMeasure 1 (Set.Ici b) ≤ ENNReal.ofReal (Real.exp (-b)) := by
  refine (measure_mono (fun _ hx ↦ (lt_or_eq_of_le (Set.mem_Ici.mp hx)).elim Or.inr fun h ↦
    Or.inl h.symm : Set.Ici b ⊆ {b} ∪ Set.Ioi b)).trans ((measure_union_le _ _).trans ?_)
  rw [measure_singleton, zero_add, TauCeti.Probability.measure_Ioi_expMeasure one_pos,
    ite_eq_left_iff.mpr fun h ↦ absurd hb h, one_mul]
private lemma cut_slice_measure_le {d m : ℕ} [NeZero m] (hd : 1 ≤ d) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {α : ℝ} (hα₀ : 0 ≤ α) {S : Finset (DiscreteTorus d m)} {u : DiscreteTorus d m} (hu : u ∈ S)
    {a : ℕ} (hS_card : S.card = a + 1) {t : ℝ} (ht : 0 ≤ t) (f₁ : InEdge S → ℝ)
    {B_v : Finset (DiscreteTorus d m)} (hB_sub : B_v ⊆ Finset.univ \ S)
    (hB_card : B_v.card = a + 1) :
    (Measure.pi fun _ : CutPair S Finset.univ ↦ expMeasure 1)
        {f₂ | (∀ xy, cutR p α S xy * cutC p α S hu f₁ xy < f₂ xy) ∧
          ∀ xy, xy.1.2 ∈ B_v → cutR p α S xy * (t + cutC p α S hu f₁ xy) ≤ f₂ xy} ≤
      ENNReal.ofReal (Real.exp (-(((a : ℝ) + 1) ^ 2 * ((d : ℝ) * (m : ℝ)) ^ (-α)) * t)) *
        (Measure.pi fun _ : CutPair S Finset.univ ↦ expMeasure 1)
          (Prod.mk f₁ ⁻¹' ballCutEvent p α S hu) := by
  let a_xy (xy) := cutR p α S xy * cutC p α S hu f₁ xy
  let b_xy (xy) := cutR p α S xy * (t + cutC p α S hu f₁ xy)
  have hc_nn (xy) : 0 ≤ cutC p α S hu f₁ xy :=
    sub_nonneg.mpr (Finset.le_sup' _ (Finset.mem_product.mp xy.2).1)
  rw [show {f₂ | (∀ xy, a_xy xy < f₂ xy) ∧ ∀ xy, xy.1.2 ∈ B_v → b_xy xy ≤ f₂ xy} =
      Set.univ.pi fun xy : CutPair S Finset.univ ↦ Set.Ioi (a_xy xy) ∩
        if xy.1.2 ∈ B_v then Set.Ici (b_xy xy) else Set.univ by
      ext f₂; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_inter_iff]
      exact ⟨fun ⟨h1, h2⟩ xy ↦ ⟨h1 xy, by split_ifs with hm <;> [exact h2 xy hm; trivial]⟩,
        fun h ↦ ⟨fun xy ↦ (h xy).1, fun xy hm ↦ by simpa [hm] using (h xy).2⟩⟩,
    show Prod.mk f₁ ⁻¹' ballCutEvent p α S hu = Set.univ.pi fun xy ↦ Set.Ioi (a_xy xy) by
      ext f₂; simp [ballCutEvent, a_xy], Measure.pi_pi, Measure.pi_pi]
  let q := ENNReal.ofReal (Real.exp (-(((d : ℝ) * (m : ℝ)) ^ (-α)) * t))
  have hterm (xy : CutPair S Finset.univ) : expMeasure 1 (Set.Ioi (a_xy xy) ∩
      if xy.1.2 ∈ B_v then Set.Ici (b_xy xy) else Set.univ) ≤
      (if xy.1.2 ∈ B_v then q else 1) * expMeasure 1 (Set.Ioi (a_xy xy)) := by
    split_ifs with hmem
    · have hr_nn : 0 ≤ cutR p α S xy := Real.rpow_nonneg (edgeNorm_pos hp _).le _
      have hr_lb : ((d : ℝ) * (m : ℝ)) ^ (-α) ≤ cutR p α S xy := Real.rpow_le_rpow_of_nonpos
        (edgeNorm_pos hp _) (edgeNorm_le_dim_mul_side hp hd (cutPairOfEdge S Finset.univ xy))
        (neg_nonpos.mpr hα₀)
      refine (measure_mono Set.inter_subset_right).trans ((expMeasure_one_Ici_le
        (mul_nonneg hr_nn (add_nonneg ht (hc_nn xy)))).trans ?_)
      rw [TauCeti.Probability.measure_Ioi_expMeasure one_pos,
        ite_eq_left_iff.mpr fun h ↦ absurd (mul_nonneg hr_nn (hc_nn xy)) h, one_mul,
        show -b_xy xy = -(cutR p α S xy * t) + -a_xy xy by dsimp [a_xy, b_xy]; ring,
        Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith))) _
    · rw [Set.inter_univ, one_mul]
  have hbij : (Finset.univ.filter fun xy : CutPair S Finset.univ ↦ xy.1.2 ∈ B_v).card =
      (S ×ˢ B_v).card := Finset.card_bij (fun xy _ ↦ xy.1) (fun xy h ↦ Finset.mem_product.mpr
    ⟨(Finset.mem_product.mp xy.2).1, (Finset.mem_filter.mp h).2⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
    fun ⟨x, y⟩ h ↦ ⟨⟨(x, y), Finset.mem_product.mpr ⟨(Finset.mem_product.mp h).1,
      hB_sub (Finset.mem_product.mp h).2⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_product.mp h).2⟩, rfl⟩
  refine (Finset.prod_le_prod fun xy _ ↦ hterm xy).trans ?_
  rw [Finset.prod_mul_distrib]; refine mul_le_mul_left (le_of_eq ?_) _
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, hbij,
    Finset.card_product, hS_card, hB_card, sq, ← ENNReal.ofReal_pow (Real.exp_nonneg _),
    ← Real.exp_nat_mul]; congr 2; push_cast; ring
private lemma threeWay_lintegral_ball_mul_rem {d m : ℕ} [NeZero m] {p : ℝ≥0∞} (hp : 1 ≤ p)
    (α : ℝ) {S : Finset (DiscreteTorus d m)} {u v : DiscreteTorus d m} (hu : u ∈ S)
    {a : ℕ} (hS_card : S.card = a + 1) (s : ℝ) :
    ∫⁻ E, {E | fppBall p α E u (discoveryTime p α E u a) = S}.indicator (fun E ↦
        ENNReal.ofReal (Real.exp (s * discoveryTime p α E u a)) *
          ENNReal.ofReal (Real.exp (s * subsetDiscoveryTime p α E (Finset.univ \ S) v a))) E
      ∂edgeSpaceMeasure d m =
    (∫⁻ E in {E | fppBall p α E u (discoveryTime p α E u a) = S},
        ENNReal.ofReal (Real.exp (s * discoveryTime p α E u a)) ∂edgeSpaceMeasure d m) *
      ∫⁻ E, ENNReal.ofReal (Real.exp (s * subsetDiscoveryTime p α E (Finset.univ \ S) v a))
        ∂edgeSpaceMeasure d m := by
  let U' := Finset.univ \ S; let e := threeWayEdgeConfigEquiv S Finset.univ
  let B_S := {E : TorusEdge d m → ℝ | fppBall p α E u (discoveryTime p α E u a) = S}
  let mp := measurePreserving_threeWayEdgeConfigEquiv S Finset.univ
  let Eexp (x : ℝ) := ENNReal.ofReal (Real.exp (s * x))
  let p₁ : (InEdge S → ℝ) × (CutPair S Finset.univ → ℝ) → ℝ≥0∞ :=
    (ballCutEvent p α S hu).indicator fun q ↦ Eexp (inBallSup p α S hu q.1)
  let p₂ (f₃ : RemEdge S Finset.univ → ℝ) :=
    Eexp (subsetDiscoveryTime p α (edgeOf (edgeRem S Finset.univ) f₃) U' v a)
  have hp₁_meas : Measurable p₁ := ((measurable_const.mul (((Continuous.finset_sup'_apply ⟨u, hu⟩
    fun w _ ↦ continuous_subsetTransmissionTime p α S u w).measurable.comp
    (measurable_edgeOf _)).comp measurable_fst)).exp.ennreal_ofReal).indicator
    (measurableSet_ballCut p α S hu)
  have hp₂_meas : Measurable p₂ := (measurable_const.mul ((continuous_subsetDiscoveryTime p α
    U' v a).measurable.comp (measurable_edgeOf _))).exp.ennreal_ofReal
  have hp₂_congr (z) : p₂ z.2 = Eexp (subsetDiscoveryTime p α (e.symm z) U' v a) :=
    congrArg Eexp (subsetDiscoveryTime_congr_edges p α (fun w hw ↦ by
      simpa [e] using (edge_eq_edgeOfRem S Finset.univ (e.symm z) w hw).symm) v a)
  have hae := ae_threeWay_symm_ball_split hp α hu hS_card
  rw [← mp.symm.lintegral_comp_emb e.symm.measurableEmbedding _, lintegral_congr_ae (hae.mono
    fun z ⟨_, hball, hτ⟩ ↦ show B_S.indicator (fun E ↦ Eexp (discoveryTime p α E u a) *
      Eexp (subsetDiscoveryTime p α E U' v a)) (e.symm z) = p₁ z.1 * p₂ z.2 by
    dsimp only [p₁]; rw [hp₂_congr z]; by_cases hz : e.symm z ∈ B_S
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (hball.mp hz), hτ hz]
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (mt hball.mpr hz), zero_mul]),
    lintegral_prod_mul hp₁_meas.aemeasurable hp₂_meas.aemeasurable]
  congr 1
  · rw [← (measurePreserving_fst (ν := Measure.pi fun _ : RemEdge S Finset.univ ↦
        expMeasure 1)).lintegral_comp hp₁_meas,
      lintegral_congr_ae (hae.mono fun z ⟨_, hball, hτ⟩ ↦
      show p₁ z.1 = B_S.indicator (fun E ↦ Eexp (discoveryTime p α E u a)) (e.symm z) by
        dsimp only [p₁]; by_cases hz : e.symm z ∈ B_S
        · rw [Set.indicator_of_mem (hball.mp hz), Set.indicator_of_mem hz, hτ hz]
        · rw [Set.indicator_of_notMem (mt hball.mpr hz), Set.indicator_of_notMem hz]),
      mp.symm.lintegral_comp_emb e.symm.measurableEmbedding _,
      lintegral_indicator (measurableSet_fppBall_eq p α S u a)]
  · rw [← (measurePreserving_snd (μ := (Measure.pi fun _ : InEdge S ↦ expMeasure 1).prod
          (Measure.pi fun _ : CutPair S Finset.univ ↦ expMeasure 1))).lintegral_comp hp₂_meas,
      show (fun z ↦ p₂ z.2) = fun z ↦ Eexp (subsetDiscoveryTime p α (e.symm z) U' v a) from
        funext hp₂_congr, mp.symm.lintegral_comp_emb e.symm.measurableEmbedding
        (fun E ↦ Eexp (subsetDiscoveryTime p α E U' v a))]
private lemma integral_exp_mul_discoveryTime_le {d m : ℕ} [NeZero m] {p : ℝ≥0∞} (hp : 1 ≤ p)
    (α : ℝ) (u : DiscreteTorus d m) {a : ℕ} (ha : a < m ^ d) {r_min s : ℝ} (hr_pos : 0 < r_min)
    (hs_nn : 0 ≤ s) (hs_lt : s < r_min) (hcut : ∀ (U B : Finset (DiscreteTorus d m)),
      (Finset.univ \ U).card ≤ a + 1 → B ⊆ U → ∀ j < a, B.card = j + 1 →
        ((j : ℝ) + 1) * r_min ≤ cutRate p α B U) :
    Integrable (fun E ↦ Real.exp (s * discoveryTime p α E u a)) (edgeSpaceMeasure d m) ∧
      ∫ E, Real.exp (s * discoveryTime p α E u a) ∂edgeSpaceMeasure d m ≤
        Real.exp ((s / r_min) / (1 - s / r_min) + (s / r_min) * (1 + Real.log (a : ℝ))) := by
  simpa only [subsetDiscoveryTime_univ] using integral_exp_mul_subsetDiscoveryTime_le hp α
    (Finset.mem_univ u) (by rw [Finset.card_univ, card_discreteTorus]; exact ha) hr_pos hs_nn
    hs_lt fun B hBU j hja hB ↦ hcut Finset.univ B (by simp) hBU j hja hB
private lemma pairwiseDisjoint_fppBall_eq {d m : ℕ} (p : ℝ≥0∞) (α : ℝ)
    (u : DiscreteTorus d m) (a : ℕ) (F : Finset (Finset (DiscreteTorus d m))) :
    (↑F : Set (Finset (DiscreteTorus d m))).PairwiseDisjoint
      fun S ↦ {E | fppBall p α E u (discoveryTime p α E u a) = S} :=
  fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ (h1 : fppBall p α _ u _ = _)
    (h2 : fppBall p α _ u _ = _) ↦ hne (h1.symm.trans h2)

/-- Shifted-exponential bridge tail bound (`eq:bridge`): conditionally on `B_u(τ_a) = S` with
`u ∈ S`, `v ∉ S`, `|S| = a + 1`, the minimum excess bridge weight between `S` and the
`Sᶜ`-restricted ball around `v` has at least `(a + 1)^2` independent exponential cut edges of rate
at least `(d * m)^{-α}`. -/
theorem prob_fppBall_eq_and_excessBridge_ge_le {d m : ℕ} [NeZero m] (hd : 1 ≤ d)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {α : ℝ} (hα₀ : 0 ≤ α) (u v : DiscreteTorus d m)
    {a : ℕ} (ha : 2 * a + 1 < m ^ d) {t : ℝ} (ht : 0 ≤ t) :
    (edgeSpaceMeasure d m).real {E | ∃ (S : Finset (DiscreteTorus d m)) (hu : u ∈ S),
      v ∉ S ∧ S.card = a + 1 ∧ fppBall p α E u (discoveryTime p α E u a) = S ∧
      ∀ x ∈ S, ∀ y ∈ subsetFppBall p α E (Finset.univ \ S) v
        (subsetDiscoveryTime p α E (Finset.univ \ S) v a),
        t ≤ excessBridgeWeight p α E S u hu x y} ≤
      Real.exp (-(((a : ℝ) + 1) ^ 2 * ((d : ℝ) * (m : ℝ)) ^ (-α)) * t) := by
  classical
  let q_tot := ENNReal.ofReal (Real.exp (-(((a : ℝ) + 1) ^ 2 * ((d : ℝ) * (m : ℝ)) ^ (-α)) * t))
  let A_S (S : Finset (DiscreteTorus d m)) : Set (TorusEdge d m → ℝ) :=
    {E | ∃ hu : u ∈ S, fppBall p α E u (discoveryTime p α E u a) = S ∧ ∀ x ∈ S, ∀ y ∈
      subsetFppBall p α E (Finset.univ \ S) v (subsetDiscoveryTime p α E (Finset.univ \ S) v a),
      t ≤ excessBridgeWeight p α E S u hu x y}
  have hS_bound : ∀ S ∈ ballCand u v a, edgeSpaceMeasure d m (A_S S) ≤
      q_tot * edgeSpaceMeasure d m {E | fppBall p α E u (discoveryTime p α E u a) = S} := by
    intro S hSF; rcases mem_ballCand.mp hSF with ⟨hu, hv, hS_card⟩
    let U' := Finset.univ \ S; let e := threeWayEdgeConfigEquiv S Finset.univ
    have hU'_card : a < U'.card := by
      simp [U', Finset.card_sdiff_of_subset (Finset.subset_univ S), hS_card]; omega
    let B_v (f₃) := subsetFppBall p α (edgeOf (edgeRem S Finset.univ) f₃) U' v
      (subsetDiscoveryTime p α (edgeOf (edgeRem S Finset.univ) f₃) U' v a)
    let G : Set (((InEdge S → ℝ) × (CutPair S Finset.univ → ℝ)) × (RemEdge S Finset.univ → ℝ)) :=
      {z | z.1 ∈ ballCutEvent p α S hu ∧
        ∀ xy, xy.1.2 ∈ B_v z.2 → cutR p α S xy * (t + cutC p α S hu z.1.1 xy) ≤ z.1.2 xy}
    have hG_meas : MeasurableSet G := by
      rw [show G = (ballCutEvent p α S hu).preimage Prod.fst ∩ ⋂ xy : CutPair S Finset.univ,
          {z | ¬subsetTransmissionTime p α (edgeOf (edgeRem S Finset.univ) z.2) U' v xy.1.2 ≤
            subsetDiscoveryTime p α (edgeOf (edgeRem S Finset.univ) z.2) U' v a} ∪
          {z | cutR p α S xy * (t + cutC p α S hu z.1.1 xy) ≤ z.1.2 xy} by
        ext z; simp only [G, B_v, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
          Set.mem_iInter, Set.mem_union, mem_subsetFppBall]
        exact and_congr_right fun _ ↦ forall_congr' fun xy ↦ by
          have := (Finset.mem_product.mp xy.2).2; tauto]
      exact ((measurableSet_ballCut p α S hu).preimage measurable_fst).inter
        (MeasurableSet.iInter fun xy ↦ (measurableSet_le ((continuous_subsetTransmissionTime
          p α U' v xy.1.2).measurable.comp ((measurable_edgeOf _).comp measurable_snd))
          ((continuous_subsetDiscoveryTime p α U' v a).measurable.comp
            ((measurable_edgeOf _).comp measurable_snd))).compl.union (measurableSet_le
          (measurable_const.mul (measurable_const.add ((measurable_cutC p α S hu xy).comp
            (measurable_fst.comp measurable_fst)))) ((measurable_pi_apply xy).comp
            (measurable_snd.comp measurable_fst))))
    let hmp := measurePreserving_threeWayEdgeConfigEquiv S Finset.univ
    rw [show edgeSpaceMeasure d m (A_S S) = edgeSpaceMeasure d m (e ⁻¹' (e.symm ⁻¹' A_S S)) from
        congrArg _ (by ext E; simp), ← e.measurableEmbedding.map_apply, hmp.map_eq]
    refine (measure_mono_ae (t := G) ?_).trans ((?_ : _ ≤ q_tot * ((Measure.pi fun _ : InEdge S ↦
        expMeasure 1).prod (Measure.pi fun _ : CutPair S Finset.univ ↦ expMeasure 1))
        (ballCutEvent p α S hu)).trans_eq (congrArg (q_tot * ·) ?_))
    · filter_upwards [ae_threeWay_symm_ball_split hp α hu hS_card] with ⟨⟨f₁, f₂⟩, f₃⟩
        ⟨_, hball, _⟩ ⟨_, hb, hbr⟩
      have hrem (w) (hw : ∀ z ∈ w.1, z ∈ U') :
          edgeOf (edgeRem S Finset.univ) f₃ w = e.symm ((f₁, f₂), f₃) w := by
        simpa [e] using (edge_eq_edgeOfRem S Finset.univ (e.symm ((f₁, f₂), f₃)) w hw).symm
      refine ⟨hball.mp hb, fun xy hxy ↦ ?_⟩; dsimp only [B_v] at hxy
      rw [mem_subsetFppBall, subsetTransmissionTime_congr_edges p α hrem v xy.1.2,
        subsetDiscoveryTime_congr_edges p α hrem v a, ← mem_subsetFppBall] at hxy
      dsimp only [U'] at hxy
      have hbr' := hbr xy.1.1 (Finset.mem_product.mp xy.2).1 xy.1.2 hxy
      have hc (w) := subsetTransmissionTime_congr_edges p α (symm_eq_edgeOfIn S _ f₁ f₂ f₃) u w
      rw [excessBridgeWeight_def, edgeWeight_cutPairOfEdge, (by simpa [e] using
        (threeWayEdgeConfigEquiv_apply_left_right S Finset.univ (e.symm ((f₁, f₂), f₃)) xy).symm :
        e.symm ((f₁, f₂), f₃) (cutPairOfEdge S Finset.univ xy) = f₂ xy),
        Finset.sup'_congr ⟨u, hu⟩ rfl (fun w _ ↦ hc w), hc xy.1.1] at hbr'
      have hnorm := edgeNorm_pos hp (cutPairOfEdge S Finset.univ xy)
      refine (mul_le_mul_of_nonneg_left (show t + cutC p α S hu f₁ xy ≤
          edgeNorm p (cutPairOfEdge S Finset.univ xy) ^ α * f₂ xy by
        dsimp [cutC, inBallSup]; linarith) (Real.rpow_pos_of_pos hnorm (-α)).le).trans_eq ?_
      dsimp [cutR]; rw [← mul_assoc, ← Real.rpow_add hnorm]; simp
    · rw [Measure.prod_apply_symm hG_meas]
      refine (lintegral_mono_ae ?_).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
      filter_upwards [ae_rem_good hp α S hv] with f₃ ⟨hf₃_nn, hinj_rem⟩
      rw [Measure.prod_apply (hG_meas.preimage (measurable_id'.prodMk measurable_const))]
      refine (lintegral_mono_ae (g := fun f₁ ↦ q_tot * (Measure.pi fun _ : CutPair S Finset.univ ↦
          expMeasure 1) (Prod.mk f₁ ⁻¹' ballCutEvent p α S hu)) ?_).trans_eq (by
        rw [Measure.prod_apply (measurableSet_ballCut p α S hu), lintegral_const_mul q_tot
          (measurable_measure_prodMk_left (measurableSet_ballCut p α S hu))])
      filter_upwards [expMeasure_one_ae_pos_all] with f₁ _
      exact cut_slice_measure_le hd hp hα₀ hu hS_card ht f₁ (fun _ hy ↦ (mem_subsetFppBall.mp
        hy).1) (card_subsetFppBall_eq_of_injOn hf₃_nn hinj_rem hU'_card)
    · rw [← (measurePreserving_fst (ν := Measure.pi fun _ : RemEdge S Finset.univ ↦
          expMeasure 1)).measure_preimage (measurableSet_ballCut p α S hu).nullMeasurableSet,
        ← hmp.symm.measure_preimage (measurableSet_fppBall_eq p α S u a).nullMeasurableSet]
      exact measure_congr ((ae_threeWay_symm_ball_split hp α hu hS_card).mono fun _ h ↦
        h.2.1.symm)
  rw [measureReal_def, show {E | ∃ (S : Finset (DiscreteTorus d m)) (hu : u ∈ S), v ∉ S ∧
      S.card = a + 1 ∧ fppBall p α E u (discoveryTime p α E u a) = S ∧ ∀ x ∈ S, ∀ y ∈
        subsetFppBall p α E (Finset.univ \ S) v (subsetDiscoveryTime p α E (Finset.univ \ S) v a),
        t ≤ excessBridgeWeight p α E S u hu x y} = ⋃ S ∈ ballCand u v a, A_S S by
    ext E; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_ballCand, A_S]
    exact ⟨fun ⟨S, hu, hv, hc, hb, hbr⟩ ↦ ⟨S, ⟨hu, hv, hc⟩, hu, hb, hbr⟩,
      fun ⟨S, ⟨hu, hv, hc⟩, _, hb, hbr⟩ ↦ ⟨S, hu, hv, hc, hb, hbr⟩⟩]
  refine ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le ((measure_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum hS_bound).trans ?_))
  rw [← Finset.mul_sum, ← measure_biUnion_finset (pairwiseDisjoint_fppBall_eq p α u a _)
      fun S _ ↦ measurableSet_fppBall_eq p α S u a]
  exact mul_le_of_le_one_right' (measure_mono (Set.subset_univ _) |>.trans_eq measure_univ)

/-- Joint Chernoff bound for `τ_a^{(u)} + τ̂_a^{(v)}` on the event `B_u(τ_a) = S` (`v ∉ S`). -/
theorem prob_discoveryTime_add_restricted_ge_le {d m : ℕ} [NeZero m] {p : ℝ≥0∞} (hp : 1 ≤ p)
    (α : ℝ) (u v : DiscreteTorus d m) {a : ℕ} (ha : 2 * a + 1 < m ^ d)
    {r_min s t : ℝ} (hr_pos : 0 < r_min) (hs_nn : 0 ≤ s) (hs_lt : s < r_min)
    (hcut : ∀ (U B : Finset (DiscreteTorus d m)),
      (Finset.univ \ U).card ≤ a + 1 → B ⊆ U → ∀ j < a, B.card = j + 1 →
        ((j : ℝ) + 1) * r_min ≤ cutRate p α B U) :
    (edgeSpaceMeasure d m).real {E | ∃ (S : Finset (DiscreteTorus d m)),
      u ∈ S ∧ v ∉ S ∧ S.card = a + 1 ∧ fppBall p α E u (discoveryTime p α E u a) = S ∧
      t ≤ discoveryTime p α E u a + subsetDiscoveryTime p α E (Finset.univ \ S) v a} ≤
      Real.exp (-s * t +
        2 * ((s / r_min) / (1 - s / r_min) + (s / r_min) * (1 + Real.log (a : ℝ)))) := by
  classical
  let Eexp (x : ℝ) := ENNReal.ofReal (Real.exp (s * x))
  let M_r := ENNReal.ofReal
    (Real.exp ((s / r_min) / (1 - s / r_min) + (s / r_min) * (1 + Real.log (a : ℝ))))
  let B_S (S : Finset (DiscreteTorus d m)) := {E | fppBall p α E u (discoveryTime p α E u a) = S}
  let A_S (S : Finset (DiscreteTorus d m)) := {E | fppBall p α E u (discoveryTime p α E u a) = S ∧
    t ≤ discoveryTime p α E u a + subsetDiscoveryTime p α E (Finset.univ \ S) v a}
  have hS_bound : ∀ S ∈ ballCand u v a, edgeSpaceMeasure d m (A_S S) ≤ ENNReal.ofReal
      (Real.exp (-s * t)) * M_r * ∫⁻ E in B_S S, Eexp (discoveryTime p α E u a)
        ∂edgeSpaceMeasure d m := by
    intro S hSF; rcases mem_ballCand.mp hSF with ⟨hu, hv, hS_card⟩
    let U' := Finset.univ \ S
    let g_S := (B_S S).indicator fun E ↦
      Eexp (discoveryTime p α E u a) * Eexp (subsetDiscoveryTime p α E U' v a)
    have hg_meas : Measurable g_S := ((measurable_const.mul (measurable_discoveryTime p α u
      a)).exp.ennreal_ofReal.mul ((measurable_const.mul (continuous_subsetDiscoveryTime p α U' v
        a).measurable).exp.ennreal_ofReal)).indicator (measurableSet_fppBall_eq p α S u a)
    have hA_le : edgeSpaceMeasure d m (A_S S) ≤
        ENNReal.ofReal (Real.exp (-s * t)) * ∫⁻ E, g_S E ∂edgeSpaceMeasure d m := by
      rw [← lintegral_const_mul _ hg_meas]
      refine (measure_mono (t := {E | (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (-s * t)) * g_S E})
        fun E (hE : E ∈ A_S S) ↦ ?_).trans ((one_mul _).symm.trans_le
        (mul_meas_ge_le_lintegral₀ (hg_meas.const_mul _).aemeasurable 1))
      simp only [Set.mem_ofPred_eq, g_S, Eexp, Set.indicator_of_mem (show E ∈ B_S S from hE.1),
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      exact ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (Real.exp_zero ▸
        Real.exp_le_exp.mpr (by nlinarith [hE.2]))
    have hmom := integral_exp_mul_subsetDiscoveryTime_le hp α (Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ v, hv⟩) (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ S),
        Finset.card_univ, card_discreteTorus, hS_card]; omega) hr_pos hs_nn hs_lt fun B hBU
      j hja hB ↦ hcut U' B (by rw [Finset.sdiff_sdiff_eq_self (Finset.subset_univ S), hS_card])
      hBU j hja hB
    have hrem_le : ∫⁻ E, Eexp (subsetDiscoveryTime p α E U' v a) ∂edgeSpaceMeasure d m ≤ M_r :=
      (ofReal_integral_eq_lintegral_ofReal hmom.1 (ae_of_all _ fun _ ↦
        (Real.exp_pos _).le)).symm.trans_le (ENNReal.ofReal_le_ofReal hmom.2)
    refine hA_le.trans ?_; rw [threeWay_lintegral_ball_mul_rem hp α hu hS_card s]
    exact (mul_le_mul_right (mul_le_mul_right hrem_le _) _).trans_eq (by ring)
  have hmom_u := integral_exp_mul_discoveryTime_le hp α u (by omega) hr_pos hs_nn hs_lt hcut
  rw [measureReal_def, show {E | ∃ (S : Finset (DiscreteTorus d m)), u ∈ S ∧ v ∉ S ∧
      S.card = a + 1 ∧ fppBall p α E u (discoveryTime p α E u a) = S ∧
      t ≤ discoveryTime p α E u a + subsetDiscoveryTime p α E (Finset.univ \ S) v a} =
      ⋃ S ∈ ballCand u v a, A_S S by
    ext E; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_ballCand, A_S]
    exact ⟨fun ⟨S, hu, hv, hc, hb, ht'⟩ ↦ ⟨S, ⟨hu, hv, hc⟩, hb, ht'⟩,
      fun ⟨S, ⟨hu, hv, hc⟩, hb, ht'⟩ ↦ ⟨S, hu, hv, hc, hb, ht'⟩⟩]
  refine ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le ((measure_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum hS_bound).trans ?_))
  rw [← Finset.mul_sum, ← lintegral_biUnion_finset (pairwiseDisjoint_fppBall_eq p α u a _)
      fun S _ ↦ measurableSet_fppBall_eq p α S u a]
  have htail := (setLIntegral_le_lintegral (⋃ S ∈ ballCand u v a, B_S S)
      (fun E ↦ Eexp (discoveryTime p α E u a))).trans
    ((ofReal_integral_eq_lintegral_ofReal hmom_u.1 (ae_of_all _ fun _ ↦
      (Real.exp_pos _).le)).symm.trans_le (ENNReal.ofReal_le_ofReal hmom_u.2))
  refine (mul_le_mul_right htail _).trans_eq ?_
  dsimp [M_r]; rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
    ← Real.exp_add, ← Real.exp_add]; congr 2; ring

/-- Parameterized tail bound (`eq:timeub`): combines the single-ball exponential moment bound,
the joint `τ_a + τ̂_a` Chernoff bound, and the bridge tail bound for `u, v : DiscreteTorus d m`
and `2 * a + 1 < m ^ d`. -/
theorem prob_transmissionTime_ge_le_of_parameters {d m : ℕ} [NeZero m] (hd : 1 ≤ d)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {α : ℝ} (hα₀ : 0 ≤ α) (u v : DiscreteTorus d m)
    {a : ℕ} (ha : 2 * a + 1 < m ^ d) {r_min s t_τ t_B : ℝ} (hr_pos : 0 < r_min)
    (hs_nn : 0 ≤ s) (hs_lt : s < r_min) (ht_B : 0 ≤ t_B)
    (hcut : ∀ (U B : Finset (DiscreteTorus d m)),
      (Finset.univ \ U).card ≤ a + 1 → B ⊆ U → ∀ j < a, B.card = j + 1 →
        ((j : ℝ) + 1) * r_min ≤ cutRate p α B U) :
    (edgeSpaceMeasure d m).real {E | t_τ + t_B ≤ transmissionTime p α E u v} ≤
      2 * Real.exp (-s * t_τ +
        2 * ((s / r_min) / (1 - s / r_min) + (s / r_min) * (1 + Real.log (a : ℝ)))) +
        Real.exp (-(((a : ℝ) + 1) ^ 2 * ((d : ℝ) * (m : ℝ)) ^ (-α)) * t_B) := by
  let E₁ := {E | t_τ ≤ discoveryTime p α E u a}
  let E₂ := {E | ∃ (S : Finset (DiscreteTorus d m)), u ∈ S ∧ v ∉ S ∧ S.card = a + 1 ∧
    fppBall p α E u (discoveryTime p α E u a) = S ∧
    t_τ ≤ discoveryTime p α E u a + subsetDiscoveryTime p α E (Finset.univ \ S) v a}
  let E₃ := {E | ∃ (S : Finset (DiscreteTorus d m)) (hu : u ∈ S), v ∉ S ∧ S.card = a + 1 ∧
    fppBall p α E u (discoveryTime p α E u a) = S ∧ ∀ x ∈ S, ∀ y ∈
      subsetFppBall p α E (Finset.univ \ S) v (subsetDiscoveryTime p α E (Finset.univ \ S) v a),
      t_B ≤ excessBridgeWeight p α E S u hu x y}
  have hae_sub : {E | t_τ + t_B ≤ transmissionTime p α E u v} ≤ᵐ[edgeSpaceMeasure d m]
      E₁ ∪ E₂ ∪ E₃ := by
    filter_upwards [ae_edgeSpaceMeasure_pos,
      ae_injective_transmissionTime hp α (isIidRateOneExp_edgeSpace d m)] with E hE_pos hinj hX
    have hE_nn (e) : 0 ≤ E e := (hE_pos e).le
    let S := fppBall p α E u (discoveryTime p α E u a)
    by_cases hvS : v ∈ S
    · exact Or.inl (Or.inl (show t_τ ≤ discoveryTime p α E u a by linarith [mem_fppBall.mp hvS]))
    · have huS : u ∈ S := self_mem_fppBall hE_nn u (discoveryTime_nonneg p α E u a)
      have hS_card : S.card = a + 1 :=
        card_fppBall_eq_of_injective_discoveryTime hE_nn (hinj u) (by omega)
      by_cases hE2 : E ∈ E₂
      · exact Or.inl (Or.inr hE2)
      · refine Or.inr ⟨S, huS, hvS, hS_card, rfl, fun x hx y hy ↦ ?_⟩; by_contra!
        linarith [not_le.mp fun hle ↦ hE2 ⟨S, huS, hvS, hS_card, rfl, hle⟩,
          transmissionTime_le_discoveryTime_add_subset_excess_bridge hE_nn huS hvS
            hS_card rfl hx hy]
  have hmom := integral_exp_mul_discoveryTime_le hp α u (by omega) hr_pos hs_nn hs_lt hcut
  let pen := (s / r_min) / (1 - s / r_min) + (s / r_min) * (1 + Real.log (a : ℝ))
  have hpen : 0 ≤ pen := add_nonneg (div_nonneg (div_nonneg hs_nn hr_pos.le)
    (sub_pos.mpr ((div_lt_one hr_pos).mpr hs_lt)).le) (mul_nonneg (div_nonneg hs_nn hr_pos.le)
    (by rcases Nat.eq_zero_or_pos a with rfl | h <;> [simp;
      linarith [Real.log_nonneg (by exact_mod_cast h : (1 : ℝ) ≤ a)]]))
  have hE1_le : (edgeSpaceMeasure d m).real E₁ ≤ Real.exp (-s * t_τ + 2 * pen) := by
    rw [Real.exp_add, neg_mul, Real.exp_neg, inv_mul_eq_div]
    exact (le_div_iff₀' (Real.exp_pos _)).mpr (((mul_le_mul_of_nonneg_left (measureReal_mono
      fun _ h ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hs_nn))
      (Real.exp_pos _).le).trans (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦
      (Real.exp_pos _).le) hmom.1 _)).trans (hmom.2.trans (Real.exp_le_exp.mpr (by linarith))))
  have hmono : (edgeSpaceMeasure d m).real {E | t_τ + t_B ≤ transmissionTime p α E u v} ≤
      (edgeSpaceMeasure d m).real E₁ + (edgeSpaceMeasure d m).real E₂ +
        (edgeSpaceMeasure d m).real E₃ :=
    (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hae_sub)).trans
      ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl))
  have h2 := prob_discoveryTime_add_restricted_ge_le hp α u v ha hr_pos hs_nn hs_lt (t := t_τ) hcut
  dsimp only [pen] at hE1_le
  linarith [prob_fppBall_eq_and_excessBridge_ge_le hd hp hα₀ u v ha ht_B]

end Papers.arxiv_2311_16088
