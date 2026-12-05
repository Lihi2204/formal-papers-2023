/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Murmann, Marcel Schmidt, "Harris'
   criterion and Hardy inequalites on graphs", arXiv:2303.07092,
   https://arxiv.org/abs/2303.07092v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_07092.SobolevClosure
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function

import PaperLib.Combinatorics.WeightedGraph.HardyRellich
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Discrete Chain Rules and Hardy Inequalities

Formalizes Section 4 of *Harris' criterion and Hardy inequalities on graphs* (`arXiv:2303.07092`):
domain properties of the formal $p$-Laplacian $\mathcal{F}_p$, the discrete $p$-chain rule for
increasing concave functions, the comparison identity for $2 f \mathcal{L} f$, the square-root
main estimate, Picone's inequality, and the resulting Hardy inequalities.

## Main declarations

* `Papers.arxiv_2303_07092.inFormalDomain_iff_summable_rpow_sub_one`,
  `pGradENN_lt_top_iff_inFormalDomain`, `inFormalDomain_mono`, `inFormalDomain_of_bdd`,
  `inFormalDomain_of_adj_ratio_bdd`, `inFormalDomain_sqrt_of_inFormalDomain`,
  `inFormalDomain_add_one_sqrt_of_inFormalDomain`.
* `Papers.arxiv_2303_07092.pGradENN_comp_ge_of_concaveOn`,
  `ofReal_rpow_mul_pGradENN_le_of_concaveOn`, `rpow_mul_pGrad_le_of_concaveOn`,
  `exists_fin2_not_pchain_rule_min`.
* `Papers.arxiv_2303_07092.two_mul_mul_pLaplacian_eq`.
* `Papers.arxiv_2303_07092.two_mul_sqrt_mul_pLaplacian_ge_of_two_le`,
  `exists_fin2_not_main_estimate_lt_two`, `two_mul_sqrt_mul_pLaplacian_ge_of_ratio_bdd`.
* `Papers.arxiv_2303_07092.picone_hardy_le_pEnergy`.
* `Papers.arxiv_2303_07092.hardy_sqrt_le_pEnergy_of_two_le`,
  `hardy_le_pEnergy_of_ratio_bdd_of_two_le`, `exists_nat_not_prop_hardy_lt_two`,
  `hardy_sqrt_le_pEnergy_of_ratio_bdd`, `hardy_le_pEnergy_of_ratio_bdd`.

## Source correspondence

* Section 4 (lines 695–880): Lemma 4.1,
  Lemma 4.2, Lemma 4.3,
  Lemma 4.4, Lemma 4.5 (Picone's inequality),
  Proposition 4.6.

## Formalization Notes

* Lemma 4.2 prints `f(x) \wedge f(y)` instead of `f(x) \vee f(y)`;
  since $\varphi'$ is decreasing for concave $\varphi$, the lower bound holds with
  $\max(f(x), f(y))$ and fails with $\min(f(x), f(y))$ (`exists_fin2_not_pchain_rule_min`).
* Lemma 4.4 holds for $p \ge 2$
  (`two_mul_sqrt_mul_pLaplacian_ge_of_two_le`) but fails for $1 < p < 2$
  (`exists_fin2_not_main_estimate_lt_two`). Under an edge-ratio bound $f(y) \le K f(x)$, a
  corrected estimate holds for all $p > 1$ (`two_mul_sqrt_mul_pLaplacian_ge_of_ratio_bdd`).
* Proposition 4.6 holds for $p \ge 2$
  (`hardy_sqrt_le_pEnergy_of_two_le`, `hardy_le_pEnergy_of_ratio_bdd_of_two_le`) but fails for
  $1 < p < 2$ (`exists_nat_not_prop_hardy_lt_two`); under an edge-ratio bound, corrected Hardy
  inequalities hold for all $p > 1$ (`hardy_sqrt_le_pEnergy_of_ratio_bdd`,
  `hardy_le_pEnergy_of_ratio_bdd`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2303_07092

private lemma tsum_ofReal_lt_top_iff'' {α : Type*} {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    (∑' x, ENNReal.ofReal (f x)) < ⊤ ↔ Summable f := by
  have hcoe : (fun x ↦ ENNReal.ofReal (f x)) = fun x ↦ ((Real.toNNReal (f x) : ℝ≥0) : ℝ≥0∞) :=
    rfl
  rw [hcoe, lt_top_iff_ne_top, ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe]
  simp_rw [Real.coe_toNNReal _ (hf _)]

private lemma add_rpow_le_two_rpow {r : ℝ} (hr : 0 ≤ r) (a b : ℝ) :
    |a - b| ^ r ≤ 2 ^ r * (|a| ^ r + |b| ^ r) := by
  have htri : |a - b| ≤ 2 * max |a| |b| := by
    calc |a - b| ≤ |a| + |b| := abs_sub _ _
      _ ≤ 2 * max |a| |b| := by linarith [le_max_left |a| |b|, le_max_right |a| |b|]
  have hpow : |a - b| ^ r ≤ (2 * max |a| |b|) ^ r :=
    Real.rpow_le_rpow (abs_nonneg _) htri hr
  rw [Real.mul_rpow zero_le_two (le_max_of_le_left (abs_nonneg _))] at hpow
  have hmax : max |a| |b| ^ r ≤ |a| ^ r + |b| ^ r := by
    rcases le_total |a| |b| with h | h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _)
  exact hpow.trans (mul_le_mul_of_nonneg_left hmax (Real.rpow_nonneg zero_le_two _))

private lemma rpow_le_one_add_rpow {a r s : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (hrs : r ≤ s) :
    a ^ r ≤ 1 + a ^ s := by
  rcases le_or_gt a 1 with ha1 | ha1
  · exact (Real.rpow_le_one ha ha1 hr).trans (le_add_of_nonneg_right (Real.rpow_nonneg ha _))
  · exact (Real.rpow_le_rpow_of_exponent_le ha1.le hrs).trans (le_add_of_nonneg_left zero_le_one)

private def fin2UnitGraph : WeightedGraph (Fin 2) where
  b := fun i j ↦ if i ≠ j then 1 else 0
  b_nonneg := fun i j ↦ by by_cases h : i ≠ j <;> simp [h]
  b_symm := fun i j ↦ by simp only [ne_comm]
  b_diag := fun i ↦ by simp
  summable_b := fun _ ↦ (hasSum_fintype _).summable

section FormalDomain

variable {X : Type*}

/-! ### Domain properties of the formal $p$-Laplacian -/

/-- A function lies in `InFormalDomain G p f` if and only if `y ↦ G.b x y * |f y| ^ (p - 1)` is
summable at every vertex `x`. -/
theorem inFormalDomain_iff_summable_rpow_sub_one (G : WeightedGraph X) {p : ℝ} (hp : 1 ≤ p)
    (f : X → ℝ) :
    InFormalDomain G p f ↔ ∀ x, Summable fun y ↦ G.b x y * |f y| ^ (p - 1) := by
  have hp1 : 0 ≤ p - 1 := sub_nonneg.mpr hp
  constructor
  · intro hf x
    refine Summable.of_nonneg_of_le
      (fun y ↦ mul_nonneg (G.b_nonneg x y) (Real.rpow_nonneg (abs_nonneg _) _)) (fun y ↦ ?_)
      (((G.summable_b x).mul_right (|f x| ^ (p - 1))).add (hf x) |>.mul_left (2 ^ (p - 1)))
    have hfy : |f y| ^ (p - 1) ≤ 2 ^ (p - 1) * (|f x| ^ (p - 1) + |f x - f y| ^ (p - 1)) := by
      simpa [sub_sub_cancel] using add_rpow_le_two_rpow hp1 (f x) (f x - f y)
    calc G.b x y * |f y| ^ (p - 1)
        ≤ G.b x y * (2 ^ (p - 1) * (|f x| ^ (p - 1) + |f x - f y| ^ (p - 1))) :=
          mul_le_mul_of_nonneg_left hfy (G.b_nonneg x y)
      _ = 2 ^ (p - 1) * (G.b x y * |f x| ^ (p - 1) + G.b x y * |f x - f y| ^ (p - 1)) := by ring
  · intro hf x
    refine Summable.of_nonneg_of_le
      (fun y ↦ mul_nonneg (G.b_nonneg x y) (Real.rpow_nonneg (abs_nonneg _) _)) (fun y ↦ ?_)
      (((G.summable_b x).mul_right (|f x| ^ (p - 1))).add (hf x) |>.mul_left (2 ^ (p - 1)))
    calc G.b x y * |f x - f y| ^ (p - 1)
        ≤ G.b x y * (2 ^ (p - 1) * (|f x| ^ (p - 1) + |f y| ^ (p - 1))) :=
          mul_le_mul_of_nonneg_left (add_rpow_le_two_rpow hp1 (f x) (f y)) (G.b_nonneg x y)
      _ = 2 ^ (p - 1) * (G.b x y * |f x| ^ (p - 1) + G.b x y * |f y| ^ (p - 1)) := by ring

/-- Pointwise finiteness of `pGradENN G m p f` characterizes `InFormalDomain G (p + 1) f`. -/
theorem pGradENN_lt_top_iff_inFormalDomain (G : WeightedGraph X) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) {p : ℝ} (hp : 0 < p) (f : X → ℝ) :
    (∀ x, pGradENN G m p f x < ⊤) ↔ InFormalDomain G (p + 1) f := by
  have hp_inv : 0 < 1 / p := one_div_pos.mpr hp
  have hm_inv_ne0 : ∀ x, (ENNReal.ofReal (m x))⁻¹ ≠ 0 := fun _ ↦
    ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
  have hm_inv_top : ∀ x, (ENNReal.ofReal (m x))⁻¹ < ⊤ := fun x ↦
    lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (hm x)).ne')
  have heq : ∀ x, (pGradENN G m p f x < ⊤) ↔ Summable fun y ↦ G.b x y * |f x - f y| ^ p :=
    fun x ↦ by
      rw [pGradENN_def, ENNReal.rpow_lt_top_iff_of_pos hp_inv, ENNReal.mul_lt_top_iff]
      have hiff : ((ENNReal.ofReal (m x))⁻¹ < ⊤ ∧
          ∑' y, ENNReal.ofReal (G.b x y * |f x - f y| ^ p) < ⊤) ∨
          (ENNReal.ofReal (m x))⁻¹ = 0 ∨
          ∑' y, ENNReal.ofReal (G.b x y * |f x - f y| ^ p) = 0 ↔
          ∑' y, ENNReal.ofReal (G.b x y * |f x - f y| ^ p) < ⊤ := by
        simp only [hm_inv_top x, true_and, hm_inv_ne0 x, false_or]
        exact ⟨fun h ↦ h.elim id fun h0 ↦ h0 ▸ ENNReal.zero_lt_top, Or.inl⟩
      rw [hiff, tsum_ofReal_lt_top_iff'' fun y ↦
        mul_nonneg (G.b_nonneg x y) (Real.rpow_nonneg (abs_nonneg _) _)]
  simp only [heq, inFormalDomain_def, add_sub_cancel_right]

/-- Summability of `y ↦ G.b x y * |f x - f y| ^ p` from `InFormalDomain G (p + 1) f`. -/
lemma summable_pGrad_of_inFormalDomain_add_one (G : WeightedGraph X) {p : ℝ} {f : X → ℝ}
    (hf : InFormalDomain G (p + 1) f) (x : X) :
    Summable fun y ↦ G.b x y * |f x - f y| ^ p := by
  simpa [add_sub_cancel_right] using hf x

/-- Real-valued formula `pGrad G m p f x ^ p = (m x)⁻¹ * ∑' y, G.b x y * |f x - f y| ^ p` when
`InFormalDomain G (p + 1) f`. -/
lemma pGrad_rpow_eq_tsum (G : WeightedGraph X) {m : X → ℝ} (hm : ∀ x, 0 < m x) {p : ℝ}
    (hp : 0 < p) {f : X → ℝ} (hf : InFormalDomain G (p + 1) f) (x : X) :
    pGrad G m p f x ^ p = (m x)⁻¹ * ∑' y, G.b x y * |f x - f y| ^ p := by
  have hsum : Summable fun y ↦ G.b x y * |f x - f y| ^ p :=
    summable_pGrad_of_inFormalDomain_add_one G hf x
  have hnn : ∀ y, 0 ≤ G.b x y * |f x - f y| ^ p := fun y ↦
    mul_nonneg (G.b_nonneg x y) (Real.rpow_nonneg (abs_nonneg _) _)
  have hpow := congrArg ENNReal.toReal (pGradENN_rpow G hm hp f x)
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← pGrad_def, ENNReal.toReal_ofReal (hm x).le,
    ← ENNReal.ofReal_tsum_of_nonneg hnn hsum, ENNReal.toReal_ofReal (tsum_nonneg hnn)] at hpow
  rw [eq_inv_mul_iff_mul_eq₀ (hm x).ne', mul_comm]
  exact hpow

/-- Monotonicity of formal domains: `InFormalDomain G q f` implies `InFormalDomain G p f` for
`1 ≤ p ≤ q`. -/
theorem inFormalDomain_mono (G : WeightedGraph X) {p q : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q)
    {f : X → ℝ} (hf : InFormalDomain G q f) :
    InFormalDomain G p f := by
  have hq : 1 ≤ q := hp.trans hpq
  rw [inFormalDomain_iff_summable_rpow_sub_one G hp]
  have hq_sum := (inFormalDomain_iff_summable_rpow_sub_one G hq f).mp hf
  intro x
  refine Summable.of_nonneg_of_le
    (fun y ↦ mul_nonneg (G.b_nonneg x y) (Real.rpow_nonneg (abs_nonneg _) _)) (fun y ↦ ?_)
    ((G.summable_b x).add (hq_sum x))
  have hr : |f y| ^ (p - 1) ≤ 1 + |f y| ^ (q - 1) :=
    rpow_le_one_add_rpow (abs_nonneg _) (sub_nonneg.mpr hp) (sub_le_sub_right hpq 1)
  calc G.b x y * |f y| ^ (p - 1) ≤ G.b x y * (1 + |f y| ^ (q - 1)) :=
        mul_le_mul_of_nonneg_left hr (G.b_nonneg x y)
    _ = G.b x y + G.b x y * |f y| ^ (q - 1) := by ring

/-- Bounded functions belong to `InFormalDomain G p f` for every `1 ≤ p`. -/
theorem inFormalDomain_of_bdd (G : WeightedGraph X) {p : ℝ} (hp : 1 ≤ p) {f : X → ℝ} {M : ℝ}
    (hf : ∀ x, |f x| ≤ M) :
    InFormalDomain G p f := by
  rw [inFormalDomain_iff_summable_rpow_sub_one G hp]
  intro x
  refine Summable.of_nonneg_of_le
    (fun y ↦ mul_nonneg (G.b_nonneg x y) (Real.rpow_nonneg (abs_nonneg _) _)) (fun y ↦ ?_)
    ((G.summable_b x).mul_right ((max M 0) ^ (p - 1)))
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (abs_nonneg _) ((hf y).trans (le_max_left _ _)) (sub_nonneg.mpr hp))
    (G.b_nonneg x y)

/-- Functions with bounded edge ratios `|f y| ≤ K * |f x|` along edges belong to
`InFormalDomain G p f` for every `1 ≤ p`. -/
theorem inFormalDomain_of_adj_ratio_bdd (G : WeightedGraph X) {p : ℝ} (hp : 1 ≤ p)
    {f : X → ℝ} {K : ℝ} (hK : ∀ x y, G.Adj x y → |f y| ≤ K * |f x|) :
    InFormalDomain G p f := by
  rw [inFormalDomain_iff_summable_rpow_sub_one G hp]
  intro x
  refine Summable.of_nonneg_of_le
    (fun y ↦ mul_nonneg (G.b_nonneg x y) (Real.rpow_nonneg (abs_nonneg _) _)) (fun y ↦ ?_)
    ((G.summable_b x).mul_right ((max K 0 * |f x|) ^ (p - 1)))
  by_cases hadj : G.Adj x y
  · have hle : |f y| ≤ max K 0 * |f x| :=
      (hK x y hadj).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) hle (sub_nonneg.mpr hp)) (G.b_nonneg x y)
  · simp [G.b_eq_zero_of_not_adj hadj]

/-- If `f ≥ 0` and `InFormalDomain G p f` with `1 ≤ p`, then `InFormalDomain G p (√f)`. -/
theorem inFormalDomain_sqrt_of_inFormalDomain (G : WeightedGraph X) {p : ℝ} (hp : 1 ≤ p)
    {f : X → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (hf : InFormalDomain G p f) :
    InFormalDomain G p (fun x ↦ Real.sqrt (f x)) := by
  rw [inFormalDomain_iff_summable_rpow_sub_one G hp]
  have hf_sum := (inFormalDomain_iff_summable_rpow_sub_one G hp f).mp hf
  intro x
  refine Summable.of_nonneg_of_le
    (fun y ↦ mul_nonneg (G.b_nonneg x y) (Real.rpow_nonneg (abs_nonneg _) _)) (fun y ↦ ?_)
    ((G.summable_b x).add (hf_sum x))
  have hpow : |Real.sqrt (f y)| ^ (p - 1) ≤ 1 + |f y| ^ (p - 1) := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (hf_nn y), Real.sqrt_eq_rpow,
      ← Real.rpow_mul (hf_nn y)]
    exact rpow_le_one_add_rpow (hf_nn y) (by linarith) (by linarith)
  calc G.b x y * |Real.sqrt (f y)| ^ (p - 1)
      ≤ G.b x y * (1 + |f y| ^ (p - 1)) := mul_le_mul_of_nonneg_left hpow (G.b_nonneg x y)
    _ = G.b x y + G.b x y * |f y| ^ (p - 1) := by ring

/-- If `f ≥ 0` and `InFormalDomain G (p / 2 + 1) f` with `0 ≤ p`, then
`InFormalDomain G (p + 1) (√f)`. -/
theorem inFormalDomain_add_one_sqrt_of_inFormalDomain (G : WeightedGraph X) {p : ℝ}
    (hp : 0 ≤ p) {f : X → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (hf : InFormalDomain G (p / 2 + 1) f) :
    InFormalDomain G (p + 1) (fun x ↦ Real.sqrt (f x)) := by
  have hp1 : 1 ≤ p + 1 := by linarith
  have hp2 : 1 ≤ p / 2 + 1 := by linarith
  rw [inFormalDomain_iff_summable_rpow_sub_one G hp1]
  have hf_sum := (inFormalDomain_iff_summable_rpow_sub_one G hp2 f).mp hf
  intro x
  refine (hf_sum x).congr fun y ↦ ?_
  rw [add_sub_cancel_right, add_sub_cancel_right, abs_of_nonneg (hf_nn y),
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul (hf_nn y)]
  ring_nf

end FormalDomain

section ChainRule

variable {X : Type*}

/-! ### Discrete $p$-chain rule for increasing concave functions and Erratum 1 -/

private lemma concaveOn_monotoneOn_slope_aux {I : Set ℝ} {φ φ' : ℝ → ℝ}
    (hmono : MonotoneOn φ I) (hconc : ConcaveOn ℝ I φ)
    (hderiv : ∀ t ∈ I, HasDerivWithinAt φ (φ' t) I t) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I)
    (hab : a < b) :
    0 ≤ φ' b ∧ φ' b * (b - a) ≤ φ b - φ a := by
  let L : ℝ → ℝ := fun t ↦ b + t * (a - b)
  have hL_mem : ∀ t ∈ Ioo (0 : ℝ) 1, L t ∈ I \ {b} := fun t ht ↦ by
    have hL_eq : L t = (1 - t) • b + t • a := by simp [L, smul_eq_mul]; ring
    refine ⟨hL_eq ▸ hconc.1 hb ha (by linarith [ht.2]) ht.1.le (by ring), ?_⟩
    simp only [Set.mem_singleton_iff, L]
    linarith [mul_neg_of_pos_of_neg ht.1 (sub_neg.mpr hab)]
  have hL_lt : ∀ t ∈ Ioo (0 : ℝ) 1, L t < b := fun t ht ↦ by
    simp only [L]
    linarith [mul_neg_of_pos_of_neg ht.1 (sub_neg.mpr hab)]
  have hL_tend : Tendsto L (𝓝[>] (0 : ℝ)) (𝓝[I \ {b}] b) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : ContinuousAt L 0 := by fun_prop
      have hL0 : L 0 = b := by simp [L]
      rw [← hL0]
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      exact hL_mem t ht
  have hslope_tend : Tendsto (fun t ↦ slope φ b (L t)) (𝓝[>] (0 : ℝ)) (𝓝 (φ' b)) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp (hderiv b hb)).comp hL_tend
  have hnonneg : 0 ≤ φ' b := by
    refine ge_of_tendsto hslope_tend ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    exact hmono.slope_nonneg hb (hL_mem t ht).1
  have hle : φ' b ≤ (φ b - φ a) / (b - a) := by
    refine le_of_tendsto hslope_tend ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hL_eq : L t = (1 - t) • b + t • a := by simp [L, smul_eq_mul]; ring
    have hconc_t : (1 - t) * φ b + t * φ a ≤ φ (L t) := by
      simpa [hL_eq, smul_eq_mul] using hconc.2 hb ha (by linarith [ht.2]) ht.1.le (by ring)
    have hnum : t * (φ a - φ b) ≤ φ (L t) - φ b := by linarith
    have hden : L t - b = t * (a - b) := by simp [L]
    have hden_neg : L t - b < 0 := sub_neg.mpr (hL_lt t ht)
    rw [slope_def_field, div_eq_mul_inv]
    calc (φ (L t) - φ b) * (L t - b)⁻¹
        ≤ (t * (φ a - φ b)) * (L t - b)⁻¹ :=
          mul_le_mul_of_nonpos_right hnum (inv_nonpos.mpr hden_neg.le)
      _ = (φ b - φ a) / (b - a) := by
          rw [hden, ← div_eq_mul_inv, show a - b = -(b - a) by ring, mul_neg, div_neg,
            mul_div_mul_left _ _ ht.1.ne', ← neg_div, neg_sub]
  exact ⟨hnonneg, (le_div_iff₀ (sub_pos.mpr hab)).mp hle⟩

private lemma concaveOn_monotoneOn_slope_bound {I : Set ℝ} {φ φ' : ℝ → ℝ}
    (hmono : MonotoneOn φ I) (hconc : ConcaveOn ℝ I φ)
    (hderiv : ∀ t ∈ I, HasDerivWithinAt φ (φ' t) I t) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) :
    ENNReal.ofReal (φ' (max a b)) * ENNReal.ofReal |a - b| ≤ ENNReal.ofReal |φ a - φ b| := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · obtain ⟨hφ'_nn, hmul⟩ := concaveOn_monotoneOn_slope_aux hmono hconc hderiv ha hb hab
    rw [max_eq_right hab.le, abs_of_neg (sub_neg.mpr hab), neg_sub,
      abs_of_nonpos (sub_nonpos.mpr (hmono ha hb hab.le)), neg_sub,
      ← ENNReal.ofReal_mul hφ'_nn]
    exact ENNReal.ofReal_le_ofReal hmul
  · simp
  · obtain ⟨hφ'_nn, hmul⟩ := concaveOn_monotoneOn_slope_aux hmono hconc hderiv hb ha hba
    rw [max_eq_left hba.le, abs_of_pos (sub_pos.mpr hba),
      abs_of_nonneg (sub_nonneg.mpr (hmono hb ha hba.le)),
      ← ENNReal.ofReal_mul hφ'_nn]
    exact ENNReal.ofReal_le_ofReal hmul

/-- Discrete $p$-chain rule for increasing concave functions `φ` on an interval `I`:
the lower bound uses `max (f x) (f y)`, since `φ'` is decreasing on `I`. -/
theorem pGradENN_comp_ge_of_concaveOn (G : WeightedGraph X) (m : X → ℝ) {p : ℝ} (hp : 0 < p)
    {I : Set ℝ} {φ φ' : ℝ → ℝ} (hmono : MonotoneOn φ I) (hconc : ConcaveOn ℝ I φ)
    (hderiv : ∀ t ∈ I, HasDerivWithinAt φ (φ' t) I t) {f : X → ℝ} (hf : ∀ x, f x ∈ I)
    (x : X) :
    (⨅ y : {y // G.Adj x y}, ENNReal.ofReal (φ' (max (f x) (f y.1))) ^ p) *
        pGradENN G m p f x ^ p ≤
      pGradENN G m p (φ ∘ f) x ^ p := by
  let C : ℝ≥0∞ := ⨅ y : {y // G.Adj x y}, ENNReal.ofReal (φ' (max (f x) (f y.1))) ^ p
  have hpow : ∀ u : X → ℝ, pGradENN G m p u x ^ p =
      (ENNReal.ofReal (m x))⁻¹ * ∑' y, ENNReal.ofReal (G.b x y * |u x - u y| ^ p) := fun u ↦ by
    rw [pGradENN_def, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  change C * pGradENN G m p f x ^ p ≤ pGradENN G m p (φ ∘ f) x ^ p
  rw [hpow f, hpow (φ ∘ f), mul_left_comm, ← ENNReal.tsum_mul_left]
  refine mul_le_mul_right (tsum_le_tsum fun y ↦ ?_) _
  by_cases hadj : G.Adj x y
  · have hC : C ≤ ENNReal.ofReal (φ' (max (f x) (f y))) ^ p :=
      iInf_le (fun y : {y // G.Adj x y} ↦ ENNReal.ofReal (φ' (max (f x) (f y.1))) ^ p) ⟨y, hadj⟩
    have hterm := ENNReal.rpow_le_rpow
      (concaveOn_monotoneOn_slope_bound hmono hconc hderiv (hf x) (hf y)) hp.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le] at hterm
    rw [ENNReal.ofReal_mul (G.b_nonneg x y), ENNReal.ofReal_mul (G.b_nonneg x y),
      ← mul_assoc, mul_comm C (ENNReal.ofReal (G.b x y)), mul_assoc]
    refine mul_le_mul_right ?_ _
    exact (mul_le_mul_left hC _).trans hterm
  · simp [G.b_eq_zero_of_not_adj hadj]

/-- Constant lower-bound form of the discrete $p$-chain rule for increasing concave `φ`. -/
theorem ofReal_rpow_mul_pGradENN_le_of_concaveOn (G : WeightedGraph X) (m : X → ℝ) {p : ℝ}
    (hp : 0 < p) {I : Set ℝ} {φ φ' : ℝ → ℝ} (hmono : MonotoneOn φ I)
    (hconc : ConcaveOn ℝ I φ) (hderiv : ∀ t ∈ I, HasDerivWithinAt φ (φ' t) I t)
    {f : X → ℝ} (hf : ∀ x, f x ∈ I) (x : X) {c : ℝ} (hc : 0 ≤ c)
    (hbound : ∀ y, G.Adj x y → c ≤ φ' (max (f x) (f y))) :
    ENNReal.ofReal (c ^ p) * pGradENN G m p f x ^ p ≤ pGradENN G m p (φ ∘ f) x ^ p := by
  have hc_le : ENNReal.ofReal (c ^ p) ≤
      ⨅ y : {y // G.Adj x y}, ENNReal.ofReal (φ' (max (f x) (f y.1))) ^ p := by
    rw [← ENNReal.ofReal_rpow_of_nonneg hc hp.le]
    refine le_iInf fun y ↦ ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hbound y.1 y.2)) hp.le
  exact (mul_le_mul_left hc_le _).trans
    (pGradENN_comp_ge_of_concaveOn G m hp hmono hconc hderiv hf x)

/-- Real-valued discrete $p$-chain rule for increasing concave `φ` assuming finiteness of
`pGradENN G m p (φ ∘ f) x`. -/
theorem rpow_mul_pGrad_le_of_concaveOn (G : WeightedGraph X) (m : X → ℝ) {p : ℝ}
    (hp : 0 < p) {I : Set ℝ} {φ φ' : ℝ → ℝ} (hmono : MonotoneOn φ I)
    (hconc : ConcaveOn ℝ I φ) (hderiv : ∀ t ∈ I, HasDerivWithinAt φ (φ' t) I t)
    {f : X → ℝ} (hf : ∀ x, f x ∈ I) (x : X) {c : ℝ} (hc : 0 ≤ c)
    (hbound : ∀ y, G.Adj x y → c ≤ φ' (max (f x) (f y)))
    (hfin : pGradENN G m p (φ ∘ f) x < ⊤) :
    c ^ p * pGrad G m p f x ^ p ≤ pGrad G m p (φ ∘ f) x ^ p := by
  rcases eq_or_lt_of_le hc with rfl | _
  · simp [Real.zero_rpow hp.ne', Real.rpow_nonneg (pGrad_nonneg _ _ _ _ _)]
  have hENN := ofReal_rpow_mul_pGradENN_le_of_concaveOn G m hp hmono hconc hderiv hf x hc hbound
  have hreal := ENNReal.toReal_mono (ENNReal.rpow_lt_top_of_nonneg hp.le hfin.ne).ne hENN
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hc _),
    ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, ← pGrad_def, ← pGrad_def] at hreal
  exact hreal

/-- Erratum counterexample: the discrete $p$-chain rule printed with `min (f x) (f y)` fails for
`φ = Real.sqrt` on `I = Set.Ioi 0` on `Fin 2` at `p = 2`. -/
theorem exists_fin2_not_pchain_rule_min :
    ∃ (G : WeightedGraph (Fin 2)) (m f : Fin 2 → ℝ) (I : Set ℝ) (φ φ' : ℝ → ℝ) (p : ℝ),
      0 < p ∧ Convex ℝ I ∧ (∀ x, f x ∈ I) ∧ MonotoneOn φ I ∧ ConcaveOn ℝ I φ ∧
      ContinuousOn φ I ∧ ContinuousOn φ' I ∧ (∀ t ∈ I, HasDerivAt φ (φ' t) t) ∧
      (∀ x, 0 < m x) ∧
      pGrad G m p (φ ∘ f) 0 ^ p <
        φ' (min (f 0) (f 1)) ^ p * pGrad G m p f 0 ^ p := by
  let m : Fin 2 → ℝ := fun _ ↦ 1
  let f : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 4
  let I : Set ℝ := Set.Ioi 0
  let φ : ℝ → ℝ := Real.sqrt
  let φ' : ℝ → ℝ := fun t ↦ (2 * Real.sqrt t)⁻¹
  have hconc : ConcaveOn ℝ I φ :=
    (Real.strictConcaveOn_sqrt.concaveOn).subset Set.Ioi_subset_Ici_self (convex_Ioi 0)
  have hderiv : ∀ t ∈ I, HasDerivAt φ (φ' t) t := fun t ht ↦ by
    simpa only [φ', one_div] using Real.hasDerivAt_sqrt (ne_of_gt ht)
  have hcont : ContinuousOn φ I := Real.continuous_sqrt.continuousOn
  have hcont' : ContinuousOn φ' I := ContinuousOn.inv₀ (continuousOn_const.mul hcont)
    fun t ht ↦ mul_ne_zero two_ne_zero (Real.sqrt_ne_zero'.mpr ht)
  have hf_mem : ∀ x, f x ∈ I := fun x ↦ by fin_cases x <;> simp [I, f]
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hgrad1 : pGrad fin2UnitGraph m 2 (φ ∘ f) 0 ^ (2 : ℝ) = 1 := by
    have hinf : InFormalDomain fin2UnitGraph (2 + 1) (φ ∘ f) := fun _ ↦ (hasSum_fintype _).summable
    rw [pGrad_rpow_eq_tsum fin2UnitGraph (fun _ ↦ zero_lt_one) zero_lt_two hinf 0, tsum_fintype,
      Fin.sum_univ_two]
    dsimp [fin2UnitGraph, m, f, φ]
    simp [hsqrt4]
    norm_num
  have hgrad2 : pGrad fin2UnitGraph m 2 f 0 ^ (2 : ℝ) = 9 := by
    have hinf : InFormalDomain fin2UnitGraph (2 + 1) f := fun _ ↦ (hasSum_fintype _).summable
    rw [pGrad_rpow_eq_tsum fin2UnitGraph (fun _ ↦ zero_lt_one) zero_lt_two hinf 0, tsum_fintype,
      Fin.sum_univ_two]
    dsimp [fin2UnitGraph, m, f]
    simp
    norm_num
  refine ⟨fin2UnitGraph, m, f, I, φ, φ', 2, zero_lt_two, convex_Ioi 0, hf_mem,
    Real.sqrt_monotone.monotoneOn _, hconc, hcont, hcont', hderiv, fun _ ↦ zero_lt_one, ?_⟩
  rw [hgrad1, hgrad2]
  dsimp [f, φ']
  simp
  norm_num

end ChainRule

section ComparisonIdentity

variable {X : Type*}

/-! ### Comparison identity for `2 * f * pLaplacian` -/

private lemma two_mul_pLaplacian_term_eq {p : ℝ} (hp : 0 < p) (a b : ℝ) :
    2 * a * ((a - b) * |a - b| ^ (p - 2)) =
      |a - b| ^ p + (a + b) * (a - b) * |a - b| ^ (p - 2) := by
  by_cases hab : a = b
  · subst hab; simp [Real.zero_rpow hp.ne']
  · have hpos : 0 < |a - b| := abs_pos.mpr (sub_ne_zero.mpr hab)
    have hrpow : |a - b| ^ p = (a - b) ^ 2 * |a - b| ^ (p - 2) := by
      rw [← sq_abs (a - b), ← Real.rpow_natCast |a - b| 2, ← Real.rpow_add hpos]
      norm_num
    rw [hrpow]
    ring

lemma summable_add_mul_sub_rpow (G : WeightedGraph X) {p : ℝ} (hp : 1 ≤ p) {f : X → ℝ}
    (hf : InFormalDomain G (p + 1) f) (x : X) :
    Summable fun y ↦ G.b x y * (f x + f y) * (f x - f y) * |f x - f y| ^ (p - 2) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hp_f : InFormalDomain G p f := inFormalDomain_mono G hp (by linarith) hf
  have hs1 := (summable_pLaplacian_term G hp hp_f x).mul_left (2 * f x)
  have hs2 := summable_pGrad_of_inFormalDomain_add_one G hf x
  refine (hs1.sub hs2).congr fun y ↦ ?_
  have h := two_mul_pLaplacian_term_eq hp0 (f x) (f y)
  calc 2 * f x * (G.b x y * (f x - f y) * |f x - f y| ^ (p - 2)) - G.b x y * |f x - f y| ^ p
      = G.b x y * (2 * f x * ((f x - f y) * |f x - f y| ^ (p - 2)) - |f x - f y| ^ p) := by ring
    _ = G.b x y * ((f x + f y) * (f x - f y) * |f x - f y| ^ (p - 2)) := by rw [h]; ring
    _ = G.b x y * (f x + f y) * (f x - f y) * |f x - f y| ^ (p - 2) := by ring

/-- Algebraic comparison identity relating `2 * f(x) * L f(x)` to `|∇ f|^p(x)` and the symmetric
difference term, with all series absolutely convergent. -/
theorem two_mul_mul_pLaplacian_eq (G : WeightedGraph X) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    {p : ℝ} (hp : 1 ≤ p) {f : X → ℝ} (_hf_pos : ∀ x, 0 < f x)
    (hf : InFormalDomain G (p + 1) f) :
    InFormalDomain G p f ∧
      (∀ x, Summable fun y ↦ G.b x y * |f x - f y| ^ p) ∧
      (∀ x, Summable fun y ↦ G.b x y * (f x + f y) * (f x - f y) * |f x - f y| ^ (p - 2)) ∧
      ∀ x, 2 * f x * pLaplacian G m p f x = pGrad G m p f x ^ p +
        (m x)⁻¹ * ∑' y, G.b x y * (f x + f y) * (f x - f y) * |f x - f y| ^ (p - 2) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hp_f : InFormalDomain G p f := inFormalDomain_mono G hp (by linarith) hf
  have hsum1 := fun x ↦ summable_pGrad_of_inFormalDomain_add_one G hf x
  have hsum2 := fun x ↦ summable_add_mul_sub_rpow G hp hf x
  refine ⟨hp_f, hsum1, hsum2, fun x ↦ ?_⟩
  rw [pLaplacian_def, pGrad_rpow_eq_tsum G hm hp0 hf x, ← mul_assoc, mul_comm (2 * f x) (m x)⁻¹,
    mul_assoc, ← mul_add, ← (hsum1 x).tsum_add (hsum2 x), ← tsum_mul_left]
  congr 1
  refine tsum_congr fun y ↦ ?_
  have h := two_mul_pLaplacian_term_eq hp0 (f x) (f y)
  calc 2 * f x * (G.b x y * (f x - f y) * |f x - f y| ^ (p - 2))
      = G.b x y * (2 * f x * ((f x - f y) * |f x - f y| ^ (p - 2))) := by ring
    _ = G.b x y * (|f x - f y| ^ p + (f x + f y) * (f x - f y) * |f x - f y| ^ (p - 2)) := by
        rw [h]
    _ = G.b x y * |f x - f y| ^ p +
          G.b x y * (f x + f y) * (f x - f y) * |f x - f y| ^ (p - 2) := by ring

end ComparisonIdentity

section MainEstimate

variable {X : Type*}

/-! ### Square-root main estimate, Erratum 2a, and general-$p$ ratio repair -/

private lemma sqrt_diff_term_le_of_two_le {p a b : ℝ} (hp : 2 ≤ p) (ha : 0 < a) (hb : 0 < b) :
    (2 ^ (p - 2) * (a ^ 2) ^ ((p - 2) / 2))⁻¹ * ((a ^ 2 - b ^ 2) * |a ^ 2 - b ^ 2| ^ (p - 2)) ≤
      (a + b) * (a - b) * |a - b| ^ (p - 2) := by
  have hp2 : 0 ≤ p - 2 := sub_nonneg.mpr hp
  have hab_pos : 0 < a + b := add_pos ha hb
  have ha_sq : (a ^ 2) ^ ((p - 2) / 2) = a ^ (p - 2) := by
    rw [← Real.rpow_natCast a 2, ← Real.rpow_mul ha.le]; ring_nf
  have hden : 2 ^ (p - 2) * (a ^ 2) ^ ((p - 2) / 2) = (2 * a) ^ (p - 2) := by
    rw [ha_sq, Real.mul_rpow zero_le_two ha.le]
  have hprod : a ^ 2 - b ^ 2 = (a + b) * (a - b) := by ring
  have habs : |a ^ 2 - b ^ 2| ^ (p - 2) = (a + b) ^ (p - 2) * |a - b| ^ (p - 2) := by
    rw [hprod, abs_mul, abs_of_pos hab_pos, Real.mul_rpow hab_pos.le (abs_nonneg _)]
  have hrewrite :
      (2 ^ (p - 2) * (a ^ 2) ^ ((p - 2) / 2))⁻¹ * ((a ^ 2 - b ^ 2) * |a ^ 2 - b ^ 2| ^ (p - 2)) =
        ((a + b) / (2 * a)) ^ (p - 2) * ((a + b) * (a - b) * |a - b| ^ (p - 2)) := by
    rw [hden, habs, hprod, Real.div_rpow hab_pos.le (by positivity)]
    ring
  rw [hrewrite]
  rcases le_total a b with hle | hge
  · have hs : 1 ≤ ((a + b) / (2 * a)) ^ (p - 2) :=
      Real.one_le_rpow (by rw [one_le_div (by positivity)]; linarith) hp2
    have hnonpos : (a + b) * (a - b) * |a - b| ^ (p - 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hab_pos.le (sub_nonpos.mpr hle))
        (Real.rpow_nonneg (abs_nonneg _) _)
    calc ((a + b) / (2 * a)) ^ (p - 2) * ((a + b) * (a - b) * |a - b| ^ (p - 2))
        ≤ 1 * ((a + b) * (a - b) * |a - b| ^ (p - 2)) := mul_le_mul_of_nonpos_right hs hnonpos
      _ = (a + b) * (a - b) * |a - b| ^ (p - 2) := one_mul _
  · have hs : ((a + b) / (2 * a)) ^ (p - 2) ≤ 1 :=
      Real.rpow_le_one (div_nonneg hab_pos.le (by positivity))
        ((div_le_one (by positivity)).mpr (by linarith)) hp2
    have hnonneg : 0 ≤ (a + b) * (a - b) * |a - b| ^ (p - 2) :=
      mul_nonneg (mul_nonneg hab_pos.le (sub_nonneg.mpr hge)) (Real.rpow_nonneg (abs_nonneg _) _)
    calc ((a + b) / (2 * a)) ^ (p - 2) * ((a + b) * (a - b) * |a - b| ^ (p - 2))
        ≤ 1 * ((a + b) * (a - b) * |a - b| ^ (p - 2)) := mul_le_mul_of_nonneg_right hs hnonneg
      _ = (a + b) * (a - b) * |a - b| ^ (p - 2) := one_mul _

/-- Square-root main estimate for `2 ≤ p`:
`2 * √(f x) * L(√f)(x) ≥ |∇(√f)|^p(x) + (2^(p-2) * f(x)^((p-2)/2))⁻¹ * L f(x)`. -/
theorem two_mul_sqrt_mul_pLaplacian_ge_of_two_le (G : WeightedGraph X) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) {p : ℝ} (hp : 2 ≤ p) {f : X → ℝ} (hf_pos : ∀ x, 0 < f x)
    (hf_p : InFormalDomain G p f) (hf_p2 : InFormalDomain G (p / 2 + 1) f) :
    InFormalDomain G p (fun x ↦ Real.sqrt (f x)) ∧
      ∀ x, pGrad G m p (fun y ↦ Real.sqrt (f y)) x ^ p +
          (2 ^ (p - 2) * f x ^ ((p - 2) / 2))⁻¹ * pLaplacian G m p f x ≤
        2 * Real.sqrt (f x) * pLaplacian G m p (fun y ↦ Real.sqrt (f y)) x := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  let g : X → ℝ := fun x ↦ Real.sqrt (f x)
  have hg_pos : ∀ x, 0 < g x := fun x ↦ Real.sqrt_pos.mpr (hf_pos x)
  have hg_p1 : InFormalDomain G (p + 1) g :=
    inFormalDomain_add_one_sqrt_of_inFormalDomain G hp0.le (fun x ↦ (hf_pos x).le) hf_p2
  obtain ⟨hg_p, _, hsum_rem, hcomp⟩ := two_mul_mul_pLaplacian_eq G hm hp1 hg_pos hg_p1
  refine ⟨hg_p, fun x ↦ ?_⟩
  rw [hcomp x, add_le_add_iff_left, pLaplacian_def, ← mul_assoc, mul_comm _ (m x)⁻¹, mul_assoc,
    ← tsum_mul_left]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (hm x).le)
  have hsum_L : Summable fun y ↦ (2 ^ (p - 2) * f x ^ ((p - 2) / 2))⁻¹ *
      (G.b x y * (f x - f y) * |f x - f y| ^ (p - 2)) :=
    (summable_pLaplacian_term G hp1 hf_p x).mul_left _
  refine hsum_L.tsum_le_tsum (fun y ↦ ?_) (hsum_rem x)
  have hfx_sq : f x = g x ^ 2 := (Real.sq_sqrt (hf_pos x).le).symm
  have hfy_sq : f y = g y ^ 2 := (Real.sq_sqrt (hf_pos y).le).symm
  calc (2 ^ (p - 2) * f x ^ ((p - 2) / 2))⁻¹ * (G.b x y * (f x - f y) * |f x - f y| ^ (p - 2))
      = G.b x y * ((2 ^ (p - 2) * (g x ^ 2) ^ ((p - 2) / 2))⁻¹ *
          ((g x ^ 2 - g y ^ 2) * |g x ^ 2 - g y ^ 2| ^ (p - 2))) := by
        rw [hfx_sq, hfy_sq]; ring
    _ ≤ G.b x y * ((g x + g y) * (g x - g y) * |g x - g y| ^ (p - 2)) :=
        mul_le_mul_of_nonneg_left
          (sqrt_diff_term_le_of_two_le hp (hg_pos x) (hg_pos y)) (G.b_nonneg x y)
    _ = G.b x y * (g x + g y) * (g x - g y) * |g x - g y| ^ (p - 2) := by ring

/-- Erratum counterexample: the square-root main estimate fails for `p = 3 / 2 ∈ (1, 2)` on
`Fin 2`. -/
theorem exists_fin2_not_main_estimate_lt_two :
    ∃ (G : WeightedGraph (Fin 2)) (m f : Fin 2 → ℝ) (p : ℝ),
      1 < p ∧ p < 2 ∧ (∀ x, 0 < m x) ∧ (∀ x, 0 < f x) ∧
      InFormalDomain G p f ∧ InFormalDomain G (p / 2 + 1) f ∧
      2 * Real.sqrt (f 0) * pLaplacian G m p (fun y ↦ Real.sqrt (f y)) 0 <
        pGrad G m p (fun y ↦ Real.sqrt (f y)) 0 ^ p +
          (2 ^ (p - 2) * f 0 ^ ((p - 2) / 2))⁻¹ * pLaplacian G m p f 0 := by
  let m : Fin 2 → ℝ := fun _ ↦ 1
  let f : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 100
  let p : ℝ := 3 / 2
  have hfin : ∀ q g, InFormalDomain fin2UnitGraph q g := fun q g _ ↦ (hasSum_fintype _).summable
  have hsqrt100 : Real.sqrt 100 = 10 := by
    rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h9_rpow : (9 : ℝ) ^ (-1 / 2 : ℝ) = 3⁻¹ := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, ← Real.rpow_natCast (3 : ℝ) 2,
      ← Real.rpow_mul (by norm_num)]; norm_num
  have h9_rpow2 : (9 : ℝ) ^ (3 / 2 : ℝ) = 27 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, ← Real.rpow_natCast (3 : ℝ) 2,
      ← Real.rpow_mul (by norm_num)]; norm_num
  have hLHS : 2 * Real.sqrt (f 0) * pLaplacian fin2UnitGraph m p (fun y ↦ Real.sqrt (f y)) 0 =
      -6 := by
    rw [pLaplacian_def, tsum_fintype, Fin.sum_univ_two]
    dsimp [fin2UnitGraph, m, f, p]
    simp only [zero_mul, sub_self, abs_zero, Real.sqrt_one, mul_one, zero_add, one_mul, hsqrt100,
      inv_one]
    rw [show (1 : ℝ) - 10 = -9 by norm_num, abs_neg, abs_of_pos (by norm_num),
      show (3 / 2 : ℝ) - 2 = -1 / 2 by norm_num, h9_rpow]
    norm_num
  have hgrad : pGrad fin2UnitGraph m p (fun y ↦ Real.sqrt (f y)) 0 ^ p = 27 := by
    rw [pGrad_rpow_eq_tsum fin2UnitGraph (fun _ ↦ zero_lt_one) (by norm_num) (hfin _ _) 0,
      tsum_fintype, Fin.sum_univ_two]
    dsimp [fin2UnitGraph, m, f, p]
    simp only [ne_eq, zero_mul, sub_self, abs_zero, div_eq_zero_iff, OfNat.ofNat_ne_zero, or_self,
      not_false_eq_true, Real.zero_rpow, zero_add, one_mul, Real.sqrt_one, hsqrt100, inv_one]
    rw [show (1 : ℝ) - 10 = -9 by norm_num, abs_neg, abs_of_pos (by norm_num), h9_rpow2]
  have hLf0 : pLaplacian fin2UnitGraph m p f 0 = -(99 ^ (1 / 2 : ℝ)) := by
    rw [pLaplacian_def, tsum_fintype, Fin.sum_univ_two]
    dsimp [fin2UnitGraph, m, f, p]
    simp only [zero_mul, sub_self, abs_zero, mul_zero, zero_add, one_mul, inv_one]
    rw [show (1 : ℝ) - 100 = -99 by norm_num, abs_neg, abs_of_pos (by norm_num),
      show (3 / 2 : ℝ) - 2 = -1 / 2 by norm_num, neg_div, Real.rpow_neg (by norm_num)]
    have h99 : (99 : ℝ) * ((99 : ℝ) ^ (1 / 2 : ℝ))⁻¹ = 99 ^ (1 / 2 : ℝ) := by
      have hsq : Real.sqrt 99 ^ 2 = 99 := Real.sq_sqrt (by norm_num)
      rw [← Real.sqrt_eq_rpow]
      field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 99)]
      exact hsq.symm
    rw [show (-99 : ℝ) * ((99 : ℝ) ^ (1 / 2 : ℝ))⁻¹ =
        -(99 * ((99 : ℝ) ^ (1 / 2 : ℝ))⁻¹) by ring, h99]
  have h99_lt : (99 : ℝ) ^ (1 / 2 : ℝ) < 10 := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_lt' (by norm_num)]; norm_num
  have h2_lt : (2 : ℝ) ^ (1 / 2 : ℝ) < 2 := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_lt' (by norm_num)]; norm_num
  have h2_inv : ((2 : ℝ) ^ (3 / 2 - 2 : ℝ))⁻¹ = 2 ^ (1 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) - 2 = -(1 / 2) by norm_num, Real.rpow_neg zero_le_two, inv_inv]
  refine ⟨fin2UnitGraph, m, f, p, by norm_num, by norm_num, fun _ ↦ zero_lt_one,
    fun i ↦ by fin_cases i <;> simp [f], hfin _ _, hfin _ _, ?_⟩
  rw [hLHS, hgrad, hLf0]
  simp only [f, p, Fin.isValue, ↓reduceIte, Real.one_rpow, mul_one, h2_inv]
  nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (1 / 2 : ℝ),
    Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 99) (1 / 2 : ℝ)]

private lemma mvt_rpow_ratio_ge {p a b K : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (ha : 0 < a)
    (hb : 0 < b) (hbK : b ≤ Real.sqrt K * a) :
    (p - 1) * (max 1 ((1 + Real.sqrt K) / 2)) ^ (p - 2) * |a - b| ^ p +
        (2 ^ (p - 2) * (a ^ 2) ^ ((p - 2) / 2))⁻¹ * ((a ^ 2 - b ^ 2) * |a ^ 2 - b ^ 2| ^ (p - 2)) ≤
      2 * a * ((a - b) * |a - b| ^ (p - 2)) := by
  by_cases hab : a = b
  · subst hab; simp [abs_zero, Real.zero_rpow (by linarith : p ≠ 0)]
  have hp_sub1 : 0 < p - 1 := sub_pos.mpr hp1
  have hp_sub2 : p - 2 ≤ 0 := sub_nonpos.mpr hp2
  set M := max 1 ((1 + Real.sqrt K) / 2)
  have hM1 : 1 ≤ M := le_max_left _ _
  set s := (a + b) / (2 * a)
  have hs_pos : 0 < s := div_pos (add_pos ha hb) (by positivity)
  have hs_le : s ≤ M := by
    have : s ≤ (1 + Real.sqrt K) / 2 := by
      rw [div_le_div_iff₀ (by positivity) zero_lt_two]; nlinarith
    exact this.trans (le_max_right _ _)
  have hab_pos : 0 < |a - b| := abs_pos.mpr (sub_ne_zero.mpr hab)
  have ha_sq : (a ^ 2) ^ ((p - 2) / 2) = a ^ (p - 2) := by
    rw [← Real.rpow_natCast a 2, ← Real.rpow_mul ha.le]; ring_nf
  have hden : 2 ^ (p - 2) * (a ^ 2) ^ ((p - 2) / 2) = (2 * a) ^ (p - 2) := by
    rw [ha_sq, Real.mul_rpow zero_le_two ha.le]
  have hprod : a ^ 2 - b ^ 2 = (a + b) * (a - b) := by ring
  have habs_sq : |a ^ 2 - b ^ 2| ^ (p - 2) = (a + b) ^ (p - 2) * |a - b| ^ (p - 2) := by
    rw [hprod, abs_mul, abs_of_pos (add_pos ha hb), Real.mul_rpow (add_pos ha hb).le (abs_nonneg _)]
  have hsub_s : a - b = 2 * a * (1 - s) := by simp only [s]; field_simp [ha.ne']; ring
  have hadd_s : a + b = 2 * a * s := by simp only [s]; field_simp [ha.ne']
  have hs_ne1 : s ≠ 1 := by
    intro h1; apply hab
    have : 2 * a * (1 - s) = 0 := by rw [h1, sub_self, mul_zero]
    linarith [hsub_s]
  have hdiff_eq :
      2 * a * ((a - b) * |a - b| ^ (p - 2)) -
          (2 ^ (p - 2) * (a ^ 2) ^ ((p - 2) / 2))⁻¹ *
            ((a ^ 2 - b ^ 2) * |a ^ 2 - b ^ 2| ^ (p - 2)) =
        ((s ^ (p - 1) - 1) / (s - 1)) * |a - b| ^ p := by
    have hterm2 : (2 ^ (p - 2) * (a ^ 2) ^ ((p - 2) / 2))⁻¹ *
        ((a ^ 2 - b ^ 2) * |a ^ 2 - b ^ 2| ^ (p - 2)) =
        2 * a * s ^ (p - 1) * (a - b) * |a - b| ^ (p - 2) := by
      rw [hden, habs_sq, hprod]
      have hs_mul : s ^ (p - 2) * s = s ^ (p - 1) := by
        rw [← Real.rpow_add_one hs_pos.ne']; ring_nf
      rw [← hs_mul, show s = (a + b) / (2 * a) from rfl,
        Real.div_rpow (add_pos ha hb).le (by positivity), Real.mul_rpow zero_le_two ha.le, hadd_s]
      field_simp [ha.ne', (Real.rpow_pos_of_pos zero_lt_two (p - 2)).ne',
        (Real.rpow_pos_of_pos ha (p - 2)).ne']
    have hrpow_p : |a - b| ^ p = (a - b) ^ 2 * |a - b| ^ (p - 2) := by
      rw [← sq_abs (a - b), ← Real.rpow_natCast |a - b| 2, ← Real.rpow_add hab_pos]; norm_num
    rw [hterm2, hrpow_p, hsub_s]
    have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hs_ne1.symm
    have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs_ne1
    field_simp [h1s, hs1]; ring
  have hratio_ge : (p - 1) * M ^ (p - 2) ≤ (s ^ (p - 1) - 1) / (s - 1) := by
    have hcont : ∀ {u v : ℝ}, 0 < u → ContinuousOn (fun t : ℝ ↦ t ^ (p - 1)) (Icc u v) :=
      fun hu t ht ↦ (Real.continuousAt_rpow_const t (p - 1)
        (Or.inl (lt_of_lt_of_le hu ht.1).ne')).continuousWithinAt
    have hder : ∀ {u v : ℝ}, 0 < u →
        ∀ t ∈ Ioo u v, HasDerivAt (fun x : ℝ ↦ x ^ (p - 1)) ((p - 1) * t ^ (p - 2)) t :=
      fun hu t ht ↦ by
        rw [show p - 2 = (p - 1) - 1 by ring]
        exact Real.hasDerivAt_rpow_const (x := t) (p := p - 1) (Or.inl (lt_trans hu ht.1).ne')
    rcases lt_or_gt_of_ne hs_ne1 with hs_lt | hs_gt
    · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (p - 1))
        (fun t : ℝ ↦ (p - 1) * t ^ (p - 2)) hs_lt (hcont hs_pos) (hder hs_pos)
      rw [Real.one_rpow] at hslope
      have hratio : (s ^ (p - 1) - 1) / (s - 1) = (p - 1) * ξ ^ (p - 2) := by
        rw [hslope, show s - 1 = -(1 - s) by ring, div_neg,
          show s ^ (p - 1) - 1 = -(1 - s ^ (p - 1)) by ring, neg_div, neg_neg]
      rw [hratio]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (lt_trans hs_pos hξ.1) (hξ.2.le.trans hM1) hp_sub2)
        hp_sub1.le
    · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (p - 1))
        (fun t : ℝ ↦ (p - 1) * t ^ (p - 2)) hs_gt (hcont zero_lt_one) (hder zero_lt_one)
      rw [Real.one_rpow] at hslope
      rw [← hslope]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (lt_trans zero_lt_one hξ.1) (hξ.2.le.trans hs_le) hp_sub2)
        hp_sub1.le
  have hdiff_ge : (p - 1) * M ^ (p - 2) * |a - b| ^ p ≤
      2 * a * ((a - b) * |a - b| ^ (p - 2)) -
        (2 ^ (p - 2) * (a ^ 2) ^ ((p - 2) / 2))⁻¹ *
          ((a ^ 2 - b ^ 2) * |a ^ 2 - b ^ 2| ^ (p - 2)) := by
    rw [hdiff_eq]
    exact mul_le_mul_of_nonneg_right hratio_ge (Real.rpow_nonneg (abs_nonneg _) _)
  linarith

/-- General-$p$ (`1 < p`) square-root main estimate under a neighbor ratio bound `f y ≤ K * f x`.
When `2 ≤ p`, the factor `min 1 ((p - 1) * (max 1 ((1 + Real.sqrt K) / 2)) ^ (p - 2))` equals `1`.
-/
theorem two_mul_sqrt_mul_pLaplacian_ge_of_ratio_bdd (G : WeightedGraph X) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) {p : ℝ} (hp : 1 < p) {f : X → ℝ} (hf_pos : ∀ x, 0 < f x)
    (hf_p : InFormalDomain G p f) (hf_p2 : InFormalDomain G (p / 2 + 1) f)
    {K : ℝ} (hK : ∀ x y, G.Adj x y → f y ≤ K * f x) :
    InFormalDomain G p (fun x ↦ Real.sqrt (f x)) ∧
      ∀ x, min 1 ((p - 1) * (max 1 ((1 + Real.sqrt K) / 2)) ^ (p - 2)) *
            pGrad G m p (fun y ↦ Real.sqrt (f y)) x ^ p +
          (2 ^ (p - 2) * f x ^ ((p - 2) / 2))⁻¹ * pLaplacian G m p f x ≤
        2 * Real.sqrt (f x) * pLaplacian G m p (fun y ↦ Real.sqrt (f y)) x := by
  have hp0 : 0 < p := by linarith
  let c₀ := min 1 ((p - 1) * (max 1 ((1 + Real.sqrt K) / 2)) ^ (p - 2))
  let g : X → ℝ := fun x ↦ Real.sqrt (f x)
  have hg_pos : ∀ x, 0 < g x := fun x ↦ Real.sqrt_pos.mpr (hf_pos x)
  have hg_p1 : InFormalDomain G (p + 1) g :=
    inFormalDomain_add_one_sqrt_of_inFormalDomain G hp0.le (fun x ↦ (hf_pos x).le) hf_p2
  have hg_p : InFormalDomain G p g := inFormalDomain_mono G hp.le (by linarith) hg_p1
  refine ⟨hg_p, fun x ↦ ?_⟩
  rcases le_or_gt 2 p with hp2 | hp2
  · obtain ⟨_, hmain⟩ := two_mul_sqrt_mul_pLaplacian_ge_of_two_le G hm hp2 hf_pos hf_p hf_p2
    have hc_le : c₀ ≤ 1 := min_le_left _ _
    have hgrad_le : c₀ * pGrad G m p g x ^ p ≤ pGrad G m p g x ^ p := by
      calc c₀ * pGrad G m p g x ^ p ≤ 1 * pGrad G m p g x ^ p :=
            mul_le_mul_of_nonneg_right hc_le (Real.rpow_nonneg (pGrad_nonneg _ _ _ _ _) _)
        _ = pGrad G m p g x ^ p := one_mul _
    exact (add_le_add hgrad_le le_rfl).trans (hmain x)
  · have hc_le : c₀ ≤ (p - 1) * (max 1 ((1 + Real.sqrt K) / 2)) ^ (p - 2) := min_le_right _ _
    have hsum_gL := (summable_pLaplacian_term G hp.le hg_p x).mul_left (2 * g x)
    have hsum_fL := (summable_pLaplacian_term G hp.le hf_p x).mul_left
      ((2 ^ (p - 2) * f x ^ ((p - 2) / 2))⁻¹)
    have hsum_grad := (summable_pGrad_of_inFormalDomain_add_one G hg_p1 x).mul_left c₀
    change c₀ * pGrad G m p g x ^ p +
        (2 ^ (p - 2) * f x ^ ((p - 2) / 2))⁻¹ * pLaplacian G m p f x ≤
      2 * g x * pLaplacian G m p g x
    rw [pGrad_rpow_eq_tsum G hm hp0 hg_p1 x, pLaplacian_def, pLaplacian_def,
      mul_left_comm c₀ (m x)⁻¹, mul_left_comm _ (m x)⁻¹, mul_left_comm (2 * g x) (m x)⁻¹,
      ← mul_add, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
      ← hsum_grad.tsum_add hsum_fL]
    refine mul_le_mul_of_nonneg_left (Summable.tsum_le_tsum (fun y ↦ ?_)
      (hsum_grad.add hsum_fL) hsum_gL) (inv_nonneg.mpr (hm x).le)
    by_cases hadj : G.Adj x y
    · have hby : g y ≤ Real.sqrt K * g x := by
        have hfy := hK x y hadj
        have hK0 : 0 ≤ K := nonneg_of_mul_nonneg_left (lt_of_lt_of_le (hf_pos y) hfy).le (hf_pos x)
        calc g y = Real.sqrt (f y) := rfl
          _ ≤ Real.sqrt (K * f x) := Real.sqrt_le_sqrt hfy
          _ = Real.sqrt K * g x := Real.sqrt_mul hK0 (f x)
      have hterm := mvt_rpow_ratio_ge hp hp2.le (hg_pos x) (hg_pos y) hby
      have hfx_sq : f x = g x ^ 2 := (Real.sq_sqrt (hf_pos x).le).symm
      have hfy_sq : f y = g y ^ 2 := (Real.sq_sqrt (hf_pos y).le).symm
      have hc_mul : c₀ * |g x - g y| ^ p ≤
          (p - 1) * (max 1 ((1 + Real.sqrt K) / 2)) ^ (p - 2) * |g x - g y| ^ p :=
        mul_le_mul_of_nonneg_right hc_le (Real.rpow_nonneg (abs_nonneg _) _)
      have hcomb := (add_le_add hc_mul le_rfl).trans hterm
      have hleft :
          c₀ * (G.b x y * |g x - g y| ^ p) +
            (2 ^ (p - 2) * f x ^ ((p - 2) / 2))⁻¹ *
              (G.b x y * (f x - f y) * |f x - f y| ^ (p - 2)) =
            G.b x y * (c₀ * |g x - g y| ^ p +
              (2 ^ (p - 2) * (g x ^ 2) ^ ((p - 2) / 2))⁻¹ *
                ((g x ^ 2 - g y ^ 2) * |g x ^ 2 - g y ^ 2| ^ (p - 2))) := by
        rw [hfx_sq, hfy_sq]; ring
      rw [hleft]
      calc G.b x y * (c₀ * |g x - g y| ^ p +
              (2 ^ (p - 2) * (g x ^ 2) ^ ((p - 2) / 2))⁻¹ *
                ((g x ^ 2 - g y ^ 2) * |g x ^ 2 - g y ^ 2| ^ (p - 2)))
          ≤ G.b x y * (2 * g x * ((g x - g y) * |g x - g y| ^ (p - 2))) :=
            mul_le_mul_of_nonneg_left hcomb (G.b_nonneg x y)
        _ = 2 * g x * (G.b x y * (g x - g y) * |g x - g y| ^ (p - 2)) := by ring
    · simp [G.b_eq_zero_of_not_adj hadj]

end MainEstimate

section Picone

variable {X : Type*}

/-! ### Discrete Picone inequality -/

private lemma summable_prod_of_left_finite {F : X → X → ℝ} (S : Finset X)
    (hsupp : ∀ x y, x ∉ S → F x y = 0) (hrow : ∀ x ∈ S, Summable (F x)) :
    Summable fun xy : X × X ↦ F xy.1 xy.2 := by
  classical
  have hdecomp : (fun xy : X × X ↦ F xy.1 xy.2) =
      fun xy : X × X ↦ ∑ x ∈ S, if x = xy.1 then F x xy.2 else 0 := by
    ext xy
    by_cases hx : xy.1 ∈ S
    · rw [Finset.sum_eq_single xy.1 (fun x _ hne ↦ by simp [hne]) (fun h ↦ absurd hx h)]
      simp
    · rw [Finset.sum_eq_zero fun x hxS ↦ by simp [show x ≠ xy.1 from fun h ↦ hx (h ▸ hxS)],
        hsupp _ _ hx]
  rw [hdecomp]
  refine summable_sum fun x hx ↦ ?_
  let g : X → X × X := fun y ↦ (x, y)
  have hg : Function.Injective g := fun y₁ y₂ h ↦ (Prod.ext_iff.mp h).2
  refine (hg.summable_iff (f := fun xy : X × X ↦ if x = xy.1 then F x xy.2 else 0) ?_).mp ?_
  · intro xy hxy
    by_contra hne
    apply hxy
    have h1 : x = xy.1 := by
      by_contra h1
      exact hne (by simp [h1])
    exact ⟨xy.2, Prod.ext h1 rfl⟩
  · simpa [Function.comp_def, g] using hrow x hx

/-- Picone's inequality for `1 < p`, `h > 0` in `InFormalDomain G p h`, and finitely supported
`φ`. -/
theorem picone_hardy_le_pEnergy (G : WeightedGraph X) {m : X → ℝ} (hm : ∀ x, 0 < m x) {p : ℝ}
    (hp : 1 < p) {h : X → ℝ} (hh_pos : ∀ x, 0 < h x) (hh : InFormalDomain G p h) (φ : X → ℝ)
    (hsupp : Set.Finite (Function.support φ)) :
    Summable (fun x ↦ (pLaplacian G m p h x / h x ^ (p - 1)) * |φ x| ^ p * m x) ∧
      (2 / p) * ∑' x, (pLaplacian G m p h x / h x ^ (p - 1)) * |φ x| ^ p * m x ≤
        pEnergy G p φ := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  let S := hsupp.toFinset
  have hsum_lhs : Summable fun x ↦ (pLaplacian G m p h x / h x ^ (p - 1)) * |φ x| ^ p * m x := by
    refine summable_of_ne_finset_zero (s := S) fun x hx ↦ ?_
    have hφ0 : φ x = 0 := by
      by_contra hne
      exact hx (hsupp.mem_toFinset.mpr hne)
    simp [hφ0, Real.zero_rpow hp0.ne']
  refine ⟨hsum_lhs, ?_⟩
  let ψ : X → ℝ := fun x ↦ |φ x| ^ p / h x ^ (p - 1)
  let F : X → X → ℝ := fun x y ↦
    G.b x y * ψ x * _root_.WeightedGraph.signedPow (p - 1) (h x - h y)
  have hF_supp : ∀ x y, x ∉ S → F x y = 0 := fun x y hx ↦ by
    have hφ0 : φ x = 0 := by
      by_contra hne
      exact hx (hsupp.mem_toFinset.mpr hne)
    simp [F, ψ, hφ0, Real.zero_rpow hp0.ne']
  have hF_row : ∀ x ∈ S, Summable (F x) := fun x _ ↦ by
    refine ((summable_pLaplacian_term G hp.le hh x).mul_left (ψ x)).congr fun y ↦ ?_
    simp only [F, _root_.WeightedGraph.signedPow_def, show p - 1 - 1 = p - 2 by ring]
    ring
  have hsum_F : Summable fun xy : X × X ↦ F xy.1 xy.2 :=
    summable_prod_of_left_finite S hF_supp hF_row
  have hsum_F_swap : Summable fun xy : X × X ↦ F xy.2 xy.1 :=
    hsum_F.comp_injective (Equiv.prodComm X X).injective
  have htsum_swap : (∑' xy : X × X, F xy.2 xy.1) = ∑' xy : X × X, F xy.1 xy.2 :=
    (Equiv.prodComm X X).tsum_eq (fun xy : X × X ↦ F xy.1 xy.2)
  have htsum_F : (∑' xy : X × X, F xy.1 xy.2) =
      ∑' x, (pLaplacian G m p h x / h x ^ (p - 1)) * |φ x| ^ p * m x := by
    rw [hsum_F.tsum_prod]
    refine tsum_congr fun x ↦ ?_
    have heq_row : (fun y ↦ F x y) = fun y ↦
        ψ x * (G.b x y * (h x - h y) * |h x - h y| ^ (p - 2)) := by
      ext y
      simp only [F, _root_.WeightedGraph.signedPow_def, show p - 1 - 1 = p - 2 by ring]
      ring
    rw [heq_row, tsum_mul_left]
    have hm0 : m x ≠ 0 := (hm x).ne'
    have hL : m x * pLaplacian G m p h x = ∑' y, G.b x y * (h x - h y) * |h x - h y| ^ (p - 2) := by
      rw [pLaplacian_def, ← mul_assoc, mul_inv_cancel₀ hm0, one_mul]
    rw [← hL]
    simp only [ψ]
    ring
  have hsum_E : Summable fun xy : X × X ↦ G.b xy.1 xy.2 * |φ xy.1 - φ xy.2| ^ p :=
    (hasFiniteEnergy_iff_summable G hp0 φ).mp (H1p.hasFiniteEnergy_of_finite_support G hp0 hsupp)
  have hle_prod :
      ∑' xy : X × X, (F xy.1 xy.2 + F xy.2 xy.1) ≤
        ∑' xy : X × X, G.b xy.1 xy.2 * |φ xy.1 - φ xy.2| ^ p := by
    refine (hsum_F.add hsum_F_swap).tsum_le_tsum (fun xy ↦ ?_) hsum_E
    have hpic := _root_.WeightedGraph.picone_inequality hp (φ xy.1) (φ xy.2) (h xy.1) (h xy.2)
      (hh_pos xy.1) (hh_pos xy.2)
    have hsymm : F xy.1 xy.2 + F xy.2 xy.1 =
        G.b xy.1 xy.2 * ((ψ xy.1 - ψ xy.2) *
          _root_.WeightedGraph.signedPow (p - 1) (h xy.1 - h xy.2)) := by
      simp only [F]
      rw [G.b_symm xy.2 xy.1, show h xy.2 - h xy.1 = -(h xy.1 - h xy.2) by ring,
        _root_.WeightedGraph.signedPow_neg]
      ring
    rw [hsymm]
    exact mul_le_mul_of_nonneg_left hpic (G.b_nonneg _ _)
  rw [(hsum_F.tsum_add hsum_F_swap), htsum_swap, ← two_mul, htsum_F] at hle_prod
  rw [pEnergy_eq_tsum G hp0 hsum_E, show (2 / p) = p⁻¹ * 2 by ring, mul_assoc]
  exact mul_le_mul_of_nonneg_left hle_prod (inv_nonneg.mpr hp0.le)

end Picone

section HardyInequalities

variable {X : Type*}

/-! ### Hardy inequalities, Erratum 2b, and general-$p$ ratio repair -/

private lemma hardy_core_of_pointwise_estimate (G : WeightedGraph X) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) {p : ℝ} (hp : 1 < p) {f : X → ℝ} (hf_pos : ∀ x, 0 < f x)
    (hf_p2 : InFormalDomain G (p / 2 + 1) f) {lam c₀ : ℝ}
    (hlam : ∀ x, lam * f x ^ (p - 1) ≤ pLaplacian G m p f x)
    (hest : ∀ x, c₀ * pGrad G m p (fun y ↦ Real.sqrt (f y)) x ^ p +
        (2 ^ (p - 2) * f x ^ ((p - 2) / 2))⁻¹ * pLaplacian G m p f x ≤
      2 * Real.sqrt (f x) * pLaplacian G m p (fun y ↦ Real.sqrt (f y)) x)
    (φ : X → ℝ) (hsupp : Set.Finite (Function.support φ)) :
    (c₀ / p) * ∑' x, (pGrad G m p (fun y ↦ Real.sqrt (f y)) x ^ p / f x ^ (p / 2)) *
          |φ x| ^ p * m x +
        (lam / (p * 2 ^ (p - 2))) * ellPNorm m p φ ^ p ≤
      pEnergy G p φ := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  let g : X → ℝ := fun x ↦ Real.sqrt (f x)
  have hg_pos : ∀ x, 0 < g x := fun x ↦ Real.sqrt_pos.mpr (hf_pos x)
  have hg_p1 : InFormalDomain G (p + 1) g :=
    inFormalDomain_add_one_sqrt_of_inFormalDomain G hp0.le (fun x ↦ (hf_pos x).le) hf_p2
  have hg_p : InFormalDomain G p g := inFormalDomain_mono G hp.le (by linarith) hg_p1
  obtain ⟨hsum_pic, hpic⟩ := picone_hardy_le_pEnergy G hm hp hg_pos hg_p φ hsupp
  have hpic' : ∑' x, (2 / p) * (pLaplacian G m p g x / g x ^ (p - 1) * |φ x| ^ p * m x) ≤
      pEnergy G p φ := by
    rwa [tsum_mul_left]
  let S := hsupp.toFinset
  have hsum_ell : Summable fun x ↦ |φ x| ^ p * m x :=
    (memEllP_iff_summable hm p φ).mp (H1p.memEllP_of_finite_support m hp0 hsupp)
  have hsum_grad : Summable fun x ↦ (pGrad G m p g x ^ p / f x ^ (p / 2)) * |φ x| ^ p * m x :=
    summable_of_ne_finset_zero (s := S) fun x hx ↦ by
      have hφ0 : φ x = 0 := by by_contra hne; exact hx (hsupp.mem_toFinset.mpr hne)
      simp [hφ0, Real.zero_rpow hp0.ne']
  have hell : ellPNorm m p φ ^ p = ∑' x, |φ x| ^ p * m x :=
    ellPNorm_rpow_eq_tsum (fun x ↦ (hm x).le) hp0 hsum_ell
  rw [hell, ← tsum_mul_left, ← tsum_mul_left, ← (hsum_grad.mul_left _).tsum_add
    (hsum_ell.mul_left _)]
  refine le_trans ((hsum_grad.mul_left _).add (hsum_ell.mul_left _) |>.tsum_le_tsum
    (fun x ↦ ?_) (hsum_pic.mul_left _)) hpic'
  have hfx_pos := hf_pos x
  have hgx_pos := hg_pos x
  have hpow_g : g x ^ (p - 1) = f x ^ (p / 2) / g x := by
    rw [show g x = f x ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow (f x),
      ← Real.rpow_mul hfx_pos.le, ← Real.rpow_sub hfx_pos]; ring_nf
  have hpow_split : f x ^ ((p - 2) / 2) * f x ^ (p / 2) = f x ^ (p - 1) := by
    rw [← Real.rpow_add hfx_pos]; ring_nf
  have hdiv_step : lam / 2 ^ (p - 2) ≤
      (pLaplacian G m p f x / (2 ^ (p - 2) * f x ^ ((p - 2) / 2))) / f x ^ (p / 2) := by
    calc lam / 2 ^ (p - 2)
        = (lam * f x ^ (p - 1)) / (2 ^ (p - 2) * f x ^ (p - 1)) := by
          have hf0 : f x ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hfx_pos _).ne'
          field_simp [hf0]
      _ ≤ pLaplacian G m p f x / (2 ^ (p - 2) * f x ^ (p - 1)) :=
          div_le_div_of_nonneg_right (hlam x) (by positivity)
      _ = (pLaplacian G m p f x / (2 ^ (p - 2) * f x ^ ((p - 2) / 2))) / f x ^ (p / 2) := by
          rw [← hpow_split]; ring
  have hmain_div :
      c₀ * (pGrad G m p g x ^ p / f x ^ (p / 2)) + lam / 2 ^ (p - 2) ≤
        2 * (pLaplacian G m p g x / g x ^ (p - 1)) := by
    have heq_rhs : 2 * (pLaplacian G m p g x / g x ^ (p - 1)) =
        (2 * g x * pLaplacian G m p g x) / f x ^ (p / 2) := by
      rw [hpow_g]; field_simp [hgx_pos.ne']
    rw [heq_rhs]
    calc c₀ * (pGrad G m p g x ^ p / f x ^ (p / 2)) + lam / 2 ^ (p - 2)
        ≤ (c₀ * pGrad G m p g x ^ p) / f x ^ (p / 2) +
            (pLaplacian G m p f x / (2 ^ (p - 2) * f x ^ ((p - 2) / 2))) / f x ^ (p / 2) := by
          rw [mul_div_assoc']; exact add_le_add le_rfl hdiv_step
      _ = (c₀ * pGrad G m p g x ^ p +
            (2 ^ (p - 2) * f x ^ ((p - 2) / 2))⁻¹ * pLaplacian G m p f x) / f x ^ (p / 2) := by
          rw [← add_div, inv_mul_eq_div]
      _ ≤ (2 * g x * pLaplacian G m p g x) / f x ^ (p / 2) :=
          div_le_div_of_nonneg_right (hest x) (Real.rpow_nonneg hfx_pos.le _)
  have hwt : 0 ≤ |φ x| ^ p * m x := mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hm x).le
  have hfinal := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmain_div hwt)
    (one_div_nonneg.mpr hp0.le)
  have hLHS :
      (1 / p) * ((c₀ * (pGrad G m p g x ^ p / f x ^ (p / 2)) + lam / 2 ^ (p - 2)) *
          (|φ x| ^ p * m x)) =
        c₀ / p * ((pGrad G m p g x ^ p / f x ^ (p / 2)) * |φ x| ^ p * m x) +
          lam / (p * 2 ^ (p - 2)) * (|φ x| ^ p * m x) := by ring
  have hRHS :
      (1 / p) * (2 * (pLaplacian G m p g x / g x ^ (p - 1)) * (|φ x| ^ p * m x)) =
        2 / p * (pLaplacian G m p g x / g x ^ (p - 1) * |φ x| ^ p * m x) := by ring
  rw [hLHS, hRHS] at hfinal
  exact hfinal

private lemma hardy_grad_from_sqrt_core (G : WeightedGraph X) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) {p : ℝ} (hp : 1 < p) {f : X → ℝ} (hf_pos : ∀ x, 0 < f x)
    (hf_p2 : InFormalDomain G (p / 2 + 1) f) {lam K c₀ : ℝ} (hK_pos : 0 < K)
    (hK : ∀ x y, G.Adj x y → f y ≤ K * f x) (hc₀ : 0 ≤ c₀) (φ : X → ℝ)
    (hsupp : Set.Finite (Function.support φ))
    (hsqrt_ineq : (c₀ / p) * ∑' x, (pGrad G m p (fun y ↦ Real.sqrt (f y)) x ^ p / f x ^ (p / 2)) *
          |φ x| ^ p * m x + (lam / (p * 2 ^ (p - 2))) * ellPNorm m p φ ^ p ≤
        pEnergy G p φ) :
    (c₀ / (p * 2 ^ p * K ^ (p / 2))) *
          ∑' x, (pGrad G m p f x ^ p / f x ^ p) * |φ x| ^ p * m x +
        (lam / (p * 2 ^ (p - 2))) * ellPNorm m p φ ^ p ≤
      pEnergy G p φ := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  let g : X → ℝ := fun x ↦ Real.sqrt (f x)
  have hg_p1 : InFormalDomain G (p + 1) g :=
    inFormalDomain_add_one_sqrt_of_inFormalDomain G hp0.le (fun x ↦ (hf_pos x).le) hf_p2
  have hconc : ConcaveOn ℝ (Set.Ioi 0) Real.sqrt :=
    (Real.strictConcaveOn_sqrt.concaveOn).subset Set.Ioi_subset_Ici_self (convex_Ioi 0)
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt Real.sqrt (2 * Real.sqrt t)⁻¹ (Set.Ioi 0) t :=
    fun t ht ↦ by simpa only [one_div] using (Real.hasDerivAt_sqrt (ne_of_gt ht)).hasDerivWithinAt
  have hchain : ∀ x, (2 ^ p * K ^ (p / 2) * f x ^ (p / 2))⁻¹ * pGrad G m p f x ^ p ≤
      pGrad G m p g x ^ p := fun x ↦ by
    let c := (2 * Real.sqrt (K * f x))⁻¹
    have hc : 0 ≤ c := inv_nonneg.mpr (by positivity)
    have hc_pow : c ^ p = (2 ^ p * K ^ (p / 2) * f x ^ (p / 2))⁻¹ := by
      simp only [c, Real.inv_rpow (by positivity : 0 ≤ 2 * Real.sqrt (K * f x))]
      congr 1
      rw [Real.mul_rpow zero_le_two (Real.sqrt_nonneg _), Real.sqrt_mul hK_pos.le,
        Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow K,
        Real.sqrt_eq_rpow (f x), ← Real.rpow_mul hK_pos.le, ← Real.rpow_mul (hf_pos x).le]
      ring_nf
    have hbound : ∀ y, G.Adj x y → c ≤ (2 * Real.sqrt (max (f x) (f y)))⁻¹ := fun y hadj ↦ by
      have hK1 : 1 ≤ K := by
        by_contra hlt
        push Not at hlt
        have hfxK : K * f x < f x := mul_lt_of_lt_one_left (hf_pos x) hlt
        have hfxK2 : K * (K * f x) ≤ K * f x := mul_le_mul_of_nonneg_left hfxK.le hK_pos.le
        have h12 : f x ≤ K * (K * f x) :=
          (hK y x (G.adj_symm hadj)).trans (mul_le_mul_of_nonneg_left (hK x y hadj) hK_pos.le)
        linarith
      have hmax : max (f x) (f y) ≤ K * f x :=
        max_le (le_mul_of_one_le_left (hf_pos x).le hK1) (hK x y hadj)
      refine inv_anti₀ (mul_pos two_pos (Real.sqrt_pos.mpr (lt_max_of_lt_left (hf_pos x)))) ?_
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmax) zero_le_two
    have hfin : pGradENN G m p g x < ⊤ :=
      (pGradENN_lt_top_iff_inFormalDomain G hm hp0 g).mpr hg_p1 x
    have hres := rpow_mul_pGrad_le_of_concaveOn G m hp0 (Real.sqrt_monotone.monotoneOn _) hconc
      hderiv hf_pos x hc hbound hfin
    rwa [hc_pow] at hres
  let S := hsupp.toFinset
  have hsum1 : Summable fun x ↦ (pGrad G m p f x ^ p / f x ^ p) * |φ x| ^ p * m x :=
    summable_of_ne_finset_zero (s := S) fun x hx ↦ by
      have hφ0 : φ x = 0 := by by_contra hne; exact hx (hsupp.mem_toFinset.mpr hne)
      simp [hφ0, Real.zero_rpow hp0.ne']
  have hsum2 : Summable fun x ↦ (pGrad G m p g x ^ p / f x ^ (p / 2)) * |φ x| ^ p * m x :=
    summable_of_ne_finset_zero (s := S) fun x hx ↦ by
      have hφ0 : φ x = 0 := by by_contra hne; exact hx (hsupp.mem_toFinset.mpr hne)
      simp [hφ0, Real.zero_rpow hp0.ne']
  have hle_sum :
      (c₀ / (p * 2 ^ p * K ^ (p / 2))) *
          ∑' x, (pGrad G m p f x ^ p / f x ^ p) * |φ x| ^ p * m x ≤
        (c₀ / p) * ∑' x, (pGrad G m p g x ^ p / f x ^ (p / 2)) * |φ x| ^ p * m x := by
    rw [← tsum_mul_left, ← tsum_mul_left]
    refine (hsum1.mul_left _).tsum_le_tsum (fun x ↦ ?_) (hsum2.mul_left _)
    have hfx_pos := hf_pos x
    have hpow_half : f x ^ (p / 2) * f x ^ (p / 2) = f x ^ p := by
      rw [← Real.rpow_add hfx_pos]; ring_nf
    have hpt : (2 ^ p * K ^ (p / 2))⁻¹ * (pGrad G m p f x ^ p / f x ^ p) ≤
        pGrad G m p g x ^ p / f x ^ (p / 2) := by
      calc (2 ^ p * K ^ (p / 2))⁻¹ * (pGrad G m p f x ^ p / f x ^ p)
          = ((2 ^ p * K ^ (p / 2) * f x ^ (p / 2))⁻¹ * pGrad G m p f x ^ p) / f x ^ (p / 2) := by
            rw [← hpow_half]; ring
        _ ≤ pGrad G m p g x ^ p / f x ^ (p / 2) :=
            div_le_div_of_nonneg_right (hchain x) (Real.rpow_nonneg hfx_pos.le _)
    have hwt : 0 ≤ (c₀ / p) * (|φ x| ^ p * m x) :=
      mul_nonneg (div_nonneg hc₀ hp0.le) (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hm x).le)
    have hmul := mul_le_mul_of_nonneg_left hpt hwt
    have hL : (c₀ / p) * (|φ x| ^ p * m x) *
          ((2 ^ p * K ^ (p / 2))⁻¹ * (pGrad G m p f x ^ p / f x ^ p)) =
        (c₀ / (p * 2 ^ p * K ^ (p / 2))) *
          ((pGrad G m p f x ^ p / f x ^ p) * |φ x| ^ p * m x) := by ring
    have hR : (c₀ / p) * (|φ x| ^ p * m x) * (pGrad G m p g x ^ p / f x ^ (p / 2)) =
        (c₀ / p) * ((pGrad G m p g x ^ p / f x ^ (p / 2)) * |φ x| ^ p * m x) := by ring
    rw [hL, hR] at hmul
    exact hmul
  exact (add_le_add hle_sum le_rfl).trans hsqrt_ineq

/-- Hardy inequality involving `|∇(√f)|^p / f^{p/2}` for `2 ≤ p`. -/
theorem hardy_sqrt_le_pEnergy_of_two_le (G : WeightedGraph X) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    {p : ℝ} (hp : 2 ≤ p) {f : X → ℝ} (hf_pos : ∀ x, 0 < f x) (hf_p : InFormalDomain G p f)
    (hf_p2 : InFormalDomain G (p / 2 + 1) f) {lam : ℝ}
    (hlam : ∀ x, lam * f x ^ (p - 1) ≤ pLaplacian G m p f x) (φ : X → ℝ)
    (hsupp : Set.Finite (Function.support φ)) :
    (1 / p) * ∑' x, (pGrad G m p (fun y ↦ Real.sqrt (f y)) x ^ p / f x ^ (p / 2)) *
          |φ x| ^ p * m x +
        (lam / (p * 2 ^ (p - 2))) * ellPNorm m p φ ^ p ≤
      pEnergy G p φ := by
  have hp1 : 1 < p := by linarith
  obtain ⟨_, hest⟩ := two_mul_sqrt_mul_pLaplacian_ge_of_two_le G hm hp hf_pos hf_p hf_p2
  exact hardy_core_of_pointwise_estimate G hm hp1 hf_pos hf_p2 hlam
    (fun x ↦ by simpa only [one_mul] using hest x) φ hsupp

/-- Hardy inequality involving `|∇ f|^p / f^p` for `2 ≤ p` under a neighbor ratio bound. -/
theorem hardy_le_pEnergy_of_ratio_bdd_of_two_le (G : WeightedGraph X) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) {p : ℝ} (hp : 2 ≤ p) {f : X → ℝ} (hf_pos : ∀ x, 0 < f x)
    (hf_p : InFormalDomain G p f) (hf_p2 : InFormalDomain G (p / 2 + 1) f) {lam K : ℝ}
    (hlam : ∀ x, lam * f x ^ (p - 1) ≤ pLaplacian G m p f x) (hK_pos : 0 < K)
    (hK : ∀ x y, G.Adj x y → f y ≤ K * f x) (φ : X → ℝ)
    (hsupp : Set.Finite (Function.support φ)) :
    (1 / (p * 2 ^ p * K ^ (p / 2))) *
          ∑' x, (pGrad G m p f x ^ p / f x ^ p) * |φ x| ^ p * m x +
        (lam / (p * 2 ^ (p - 2))) * ellPNorm m p φ ^ p ≤
      pEnergy G p φ := by
  have hp1 : 1 < p := by linarith
  exact hardy_grad_from_sqrt_core G hm hp1 hf_pos hf_p2 hK_pos hK zero_le_one φ hsupp
    (hardy_sqrt_le_pEnergy_of_two_le G hm hp hf_pos hf_p hf_p2 hlam φ hsupp)

private def natGeomWeight (n k : ℕ) : ℝ :=
  if k = n + 1 then (100 : ℝ) ^ n else if n = k + 1 then (100 : ℝ) ^ k else 0

private lemma natGeomWeight_zero_of_ge {n k : ℕ} (hnk : n + 2 ≤ k) : natGeomWeight n k = 0 := by
  have h1 : k ≠ n + 1 := by omega
  have h2 : n ≠ k + 1 := by omega
  simp [natGeomWeight, h1, h2]

private def natGeomGraph : WeightedGraph ℕ where
  b := natGeomWeight
  b_nonneg := fun n k ↦ by
    by_cases h1 : k = n + 1
    · simp [natGeomWeight, h1]
    · by_cases h2 : n = k + 1
      · subst h2; simp [natGeomWeight, show k ≠ k + 1 + 1 by omega]
      · simp [natGeomWeight, h1, h2]
  b_symm := fun n k ↦ by
    by_cases h1 : k = n + 1
    · subst h1; simp [natGeomWeight, show n ≠ n + 1 + 1 by omega]
    · by_cases h2 : n = k + 1
      · subst h2; simp [natGeomWeight, show k ≠ k + 1 + 1 by omega]
      · simp [natGeomWeight, h1, h2]
  b_diag := fun n ↦ by simp [natGeomWeight]
  summable_b := fun n ↦ summable_of_ne_finset_zero (s := Finset.range (n + 2)) fun k hk ↦
    natGeomWeight_zero_of_ge (by simpa using hk)

/-- Erratum counterexample: both Hardy inequalities fail for `p = 3 / 2 ∈ (1, 2)` on the
nearest-neighbor graph on `ℕ` with `b n (n + 1) = 100 ^ n`, `f n = 10000⁻ⁿ`, and `φ = 1_{1}`. -/
theorem exists_nat_not_prop_hardy_lt_two :
    ∃ (G : WeightedGraph ℕ) (m f φ : ℕ → ℝ) (p K lam : ℝ),
      1 < p ∧ p < 2 ∧ 0 < K ∧ (∀ x, 0 < m x) ∧ (∀ x, 0 < f x) ∧
      InFormalDomain G p f ∧ InFormalDomain G (p / 2 + 1) f ∧
      (∀ x, lam * f x ^ (p - 1) ≤ pLaplacian G m p f x) ∧
      (∀ x y, G.Adj x y → f y ≤ K * f x ∧ f x ≤ K * f y) ∧
      (∃ x y, G.Adj x y ∧ f x / f y = K) ∧
      Set.Finite (Function.support φ) ∧
      pEnergy G p φ <
        (1 / p) * ∑' x, (pGrad G m p (fun y ↦ Real.sqrt (f y)) x ^ p / f x ^ (p / 2)) *
            |φ x| ^ p * m x +
          (lam / (p * 2 ^ (p - 2))) * ellPNorm m p φ ^ p ∧
      pEnergy G p φ <
        (1 / (p * 2 ^ p * K ^ (p / 2))) *
            ∑' x, (pGrad G m p f x ^ p / f x ^ p) * |φ x| ^ p * m x +
          (lam / (p * 2 ^ (p - 2))) * ellPNorm m p φ ^ p := by
  let m : ℕ → ℝ := fun _ ↦ 1
  let f : ℕ → ℝ := fun n ↦ ((10000 : ℝ) ^ n)⁻¹
  let φ : ℕ → ℝ := fun n ↦ if n = 1 then 1 else 0
  let p : ℝ := 3 / 2
  let K : ℝ := 10000
  have hf_pos : ∀ n, 0 < f n := fun n ↦ by positivity
  have hfin : ∀ q g, InFormalDomain natGeomGraph q g := fun q g x ↦
    summable_of_ne_finset_zero (s := Finset.range (x + 2)) fun y hy ↦ by
      simp [natGeomGraph, natGeomWeight_zero_of_ge (by simpa using hy)]
  have hlam : ∀ x, (0 : ℝ) * f x ^ (p - 1) ≤ pLaplacian natGeomGraph m p f x := fun x ↦ by
    rw [zero_mul, pLaplacian_def, inv_one, one_mul]
    rcases x with _ | k
    · have hsupp0 : ∀ y ∉ Finset.range 2,
          natGeomGraph.b 0 y * (f 0 - f y) * |f 0 - f y| ^ (p - 2) = 0 := fun y hy ↦ by
        have hb0 : natGeomGraph.b 0 y = 0 :=
          natGeomWeight_zero_of_ge (by simp only [Finset.mem_range, not_lt] at hy; omega)
        rw [hb0, zero_mul, zero_mul]
      rw [tsum_eq_sum hsupp0, Finset.sum_range_succ, Finset.sum_range_one, natGeomGraph.b_diag,
        zero_mul, zero_mul, zero_add]
      have h01 : natGeomGraph.b 0 1 = 1 := by simp [natGeomGraph, natGeomWeight]
      have hf01 : 0 ≤ f 0 - f 1 := by dsimp [f]; norm_num
      rw [h01]; positivity
    · have hsupp_k : ∀ y ∉ ({k, k + 2} : Finset ℕ),
          natGeomGraph.b (k + 1) y * (f (k + 1) - f y) * |f (k + 1) - f y| ^ (p - 2) = 0 :=
        fun y hy ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
          have h1 : y ≠ (k + 1) + 1 := by omega
          have h2 : k ≠ y := by omega
          have hb0 : natGeomGraph.b (k + 1) y = 0 := by simp [natGeomGraph, natGeomWeight, h1, h2]
          rw [hb0, zero_mul, zero_mul]
      rw [tsum_eq_sum hsupp_k, Finset.sum_pair (by omega)]
      have hbk1 : natGeomGraph.b (k + 1) k = (100 : ℝ) ^ k := by
        have h1 : k ≠ (k + 1) + 1 := by omega
        simp [natGeomGraph, natGeomWeight, h1]
      have hbk2 : natGeomGraph.b (k + 1) (k + 2) = (100 : ℝ) ^ (k + 1) := by
        simp [natGeomGraph, natGeomWeight]
      let c : ℝ := 9999 / 10000
      have hc_pos : 0 < c := by norm_num [c]
      let ak : ℝ := (100 : ℝ) ^ k
      have hak_pos : 0 < ak := by positivity
      have h10000_sq : ∀ n : ℕ, (10000 : ℝ) ^ n = ((100 : ℝ) ^ n) ^ 2 := fun n ↦ by
        rw [show (10000 : ℝ) = 100 ^ 2 by norm_num, pow_right_comm]
      have hdiff1 : f (k + 1) - f k = -(c * (ak ^ 2)⁻¹) := by
        dsimp [f, ak, c]; rw [h10000_sq k, pow_succ, h10000_sq k]
        field_simp [hak_pos.ne']; ring
      have hdiff2 : f (k + 1) - f (k + 2) = c * (((100 : ℝ) ^ (k + 1)) ^ 2)⁻¹ := by
        dsimp [f, c]; rw [pow_succ _ (k + 1), h10000_sq (k + 1)]
        field_simp [pow_ne_zero (k + 1) (by norm_num : (100 : ℝ) ≠ 0)]; ring
      have hpow_inv : ∀ u : ℝ, 0 < u → ((u ^ 2)⁻¹) ^ (p - 2) = u := fun u hu ↦ by
        rw [show p - 2 = -(1 / 2 : ℝ) by norm_num [p],
          ← Real.rpow_natCast u 2, ← Real.rpow_neg hu.le, ← Real.rpow_mul hu.le]; norm_num
      have hterm1 : natGeomGraph.b (k + 1) k * (f (k + 1) - f k) *
          |f (k + 1) - f k| ^ (p - 2) = -(c * c ^ (p - 2)) := by
        rw [hbk1, hdiff1, abs_neg, abs_of_pos (mul_pos hc_pos (by positivity)),
          Real.mul_rpow hc_pos.le (by positivity), hpow_inv ak hak_pos]
        change ak * -(c * (ak ^ 2)⁻¹) * (c ^ (p - 2) * ak) = -(c * c ^ (p - 2))
        field_simp [hak_pos.ne']
      have hterm2 : natGeomGraph.b (k + 1) (k + 2) * (f (k + 1) - f (k + 2)) *
          |f (k + 1) - f (k + 2)| ^ (p - 2) = c * c ^ (p - 2) := by
        let ak1 : ℝ := (100 : ℝ) ^ (k + 1)
        have hak1_pos : 0 < ak1 := by positivity
        rw [hbk2, hdiff2, abs_of_pos (mul_pos hc_pos (by positivity)),
          Real.mul_rpow hc_pos.le (by positivity), hpow_inv ak1 hak1_pos]
        change ak1 * (c * (ak1 ^ 2)⁻¹) * (c ^ (p - 2) * ak1) = c * c ^ (p - 2)
        field_simp [hak1_pos.ne']
      rw [hterm1, hterm2, neg_add_cancel]
  have hK_adj : ∀ x y, natGeomGraph.Adj x y → f y ≤ K * f x ∧ f x ≤ K * f y := fun x y hadj ↦ by
    have hne0 : natGeomWeight x y ≠ 0 := ne_of_gt hadj
    by_cases h1 : y = x + 1
    · subst h1; dsimp [f, K]; rw [pow_succ]
      have hpos : 0 < (10000 : ℝ) ^ x := by positivity
      exact ⟨by field_simp [hpos.ne']; norm_num, by field_simp [hpos.ne']; norm_num⟩
    · have h2 : x = y + 1 := by by_contra h2; apply hne0; simp [natGeomWeight, h1, h2]
      subst h2; dsimp [f, K]; rw [pow_succ]
      have hpos : 0 < (10000 : ℝ) ^ y := by positivity
      exact ⟨by field_simp [hpos.ne']; norm_num, by field_simp [hpos.ne']; norm_num⟩
  have hK_att : ∃ x y, natGeomGraph.Adj x y ∧ f x / f y = K :=
    ⟨0, 1, by simp [WeightedGraph.adj_def, natGeomGraph, natGeomWeight], by dsimp [f, K]; norm_num⟩
  have hsupp_φ : Set.Finite (Function.support φ) := (Set.finite_singleton 1).subset fun x hx ↦ by
    by_contra h1
    have hne : x ≠ 1 := by simpa using h1
    exact hx (by simp [φ, hne])
  have hE_eq : pEnergy natGeomGraph p φ = 404 / 3 := by
    have hp0 : 0 < p := by norm_num [p]
    have hsum_E : Summable fun xy : ℕ × ℕ ↦ natGeomGraph.b xy.1 xy.2 * |φ xy.1 - φ xy.2| ^ p :=
      (hasFiniteEnergy_iff_summable natGeomGraph hp0 φ).mp
        (H1p.hasFiniteEnergy_of_finite_support natGeomGraph hp0 hsupp_φ)
    rw [pEnergy_eq_tsum natGeomGraph hp0 hsum_E]
    have hsupp_prod : ∀ xy : ℕ × ℕ, xy ∉ Finset.range 3 ×ˢ Finset.range 3 →
        natGeomGraph.b xy.1 xy.2 * |φ xy.1 - φ xy.2| ^ p = 0 := fun xy hxy ↦ by
      simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hxy
      by_cases hb0 : natGeomGraph.b xy.1 xy.2 = 0
      · rw [hb0, zero_mul]
      · have hadj : xy.2 = xy.1 + 1 ∨ xy.1 = xy.2 + 1 := by
          by_contra hnone; push Not at hnone
          exact hb0 (by dsimp [natGeomGraph, natGeomWeight]; simp [hnone.1, hnone.2])
        rcases hxy with h1 | h2
        · have hne1 : xy.1 ≠ 1 := by omega
          have hne2 : xy.2 ≠ 1 := by omega
          simp [φ, hne1, hne2, Real.zero_rpow hp0.ne']
        · have hne1 : xy.1 ≠ 1 := by omega
          have hne2 : xy.2 ≠ 1 := by omega
          simp [φ, hne1, hne2, Real.zero_rpow hp0.ne']
    rw [tsum_eq_sum hsupp_prod, Finset.sum_product]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have hb01 : natGeomGraph.b 0 1 = 1 := by simp [natGeomGraph, natGeomWeight]
    have hb10 : natGeomGraph.b 1 0 = 1 := by simp [natGeomGraph, natGeomWeight]
    have hb12 : natGeomGraph.b 1 2 = 100 := by simp [natGeomGraph, natGeomWeight]
    have hb21 : natGeomGraph.b 2 1 = 100 := by simp [natGeomGraph, natGeomWeight]
    have hb02 : natGeomGraph.b 0 2 = 0 := by simp [natGeomGraph, natGeomWeight]
    have hb20 : natGeomGraph.b 2 0 = 0 := by simp [natGeomGraph, natGeomWeight]
    simp only [natGeomGraph.b_diag, hb01, hb10, hb12, hb21, hb02, hb20, φ]
    norm_num [p]
  have hLHS1 :
      404 / 3 < (1 / p) * ∑' x, (pGrad natGeomGraph m p (fun y ↦ Real.sqrt (f y)) x ^ p /
          f x ^ (p / 2)) * |φ x| ^ p * m x +
        (0 / (p * 2 ^ (p - 2))) * ellPNorm m p φ ^ p := by
    rw [zero_div, zero_mul, add_zero, tsum_eq_sum (s := {1}) fun x hx ↦ by
      have h1 : x ≠ 1 := by simpa using hx
      simp [φ, h1, Real.zero_rpow (by norm_num [p] : p ≠ 0)], Finset.sum_singleton]
    simp only [φ, ↓reduceIte, abs_one, Real.one_rpow, mul_one, m]
    have hg_grad : natGeomGraph.b 1 0 * |Real.sqrt (f 1) - Real.sqrt (f 0)| ^ p ≤
        pGrad natGeomGraph m p (fun y ↦ Real.sqrt (f y)) 1 ^ p := by
      have hp0 : 0 < p := by norm_num [p]
      rw [pGrad_rpow_eq_tsum natGeomGraph (fun _ ↦ zero_lt_one) hp0
        (hfin (p + 1) (fun y ↦ Real.sqrt (f y))) 1, inv_one, one_mul]
      exact (summable_pGrad_of_inFormalDomain_add_one natGeomGraph
        (hfin (p + 1) (fun y ↦ Real.sqrt (f y))) 1).le_tsum 0 fun y _ ↦
        mul_nonneg (natGeomGraph.b_nonneg 1 y) (Real.rpow_nonneg (abs_nonneg _) _)
    have hb10 : natGeomGraph.b 1 0 = 1 := by simp [natGeomGraph, natGeomWeight]
    have hf0_sqrt : Real.sqrt (f 0) = 1 := by simp [f]
    have hf1_sqrt : Real.sqrt (f 1) = 100⁻¹ := by
      rw [show f 1 = (100⁻¹ : ℝ) ^ 2 by norm_num [f], Real.sqrt_sq (by norm_num)]
    have hf1_pow : f 1 ^ (p / 2) = (100⁻¹ : ℝ) ^ p := by
      rw [show f 1 = (100⁻¹ : ℝ) ^ 2 by norm_num [f], ← Real.rpow_natCast (100⁻¹ : ℝ) 2,
        ← Real.rpow_mul (by norm_num)]; ring_nf
    have hdiv_ge : 99 ^ p ≤
        pGrad natGeomGraph m p (fun y ↦ Real.sqrt (f y)) 1 ^ p / f 1 ^ (p / 2) := by
      refine le_trans ?_ (div_le_div_of_nonneg_right hg_grad (Real.rpow_nonneg (hf_pos 1).le _))
      rw [hb10, one_mul, hf0_sqrt, hf1_sqrt, hf1_pow,
        show |(100⁻¹ : ℝ) - 1| = 99 * (100⁻¹ : ℝ) by norm_num,
        Real.mul_rpow (by norm_num) (by norm_num)]
      rw [mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos (by norm_num) _).ne']
    have h99_ge : (729 : ℝ) ≤ 99 ^ p := by
      calc (729 : ℝ) = (81 : ℝ) ^ p := by
            rw [show (81 : ℝ) = 9 ^ 2 by norm_num, ← Real.rpow_natCast (9 : ℝ) 2,
              ← Real.rpow_mul (by norm_num)]; norm_num [p]
        _ ≤ 99 ^ p := Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num [p])
    have hmul : (1 / p) * 729 ≤ (1 / p) *
        (pGrad natGeomGraph m p (fun y ↦ Real.sqrt (f y)) 1 ^ p / f 1 ^ (p / 2)) :=
      mul_le_mul_of_nonneg_left (h99_ge.trans hdiv_ge) (by norm_num [p])
    linarith [show (404 / 3 : ℝ) < (1 / p) * 729 by norm_num [p]]
  have hLHS2 :
      404 / 3 < (1 / (p * 2 ^ p * K ^ (p / 2))) *
          ∑' x, (pGrad natGeomGraph m p f x ^ p / f x ^ p) * |φ x| ^ p * m x +
        (0 / (p * 2 ^ (p - 2))) * ellPNorm m p φ ^ p := by
    rw [zero_div, zero_mul, add_zero, tsum_eq_sum (s := {1}) fun x hx ↦ by
      have h1 : x ≠ 1 := by simpa using hx
      simp [φ, h1, Real.zero_rpow (by norm_num [p] : p ≠ 0)], Finset.sum_singleton]
    simp only [φ, ↓reduceIte, abs_one, Real.one_rpow, mul_one, m]
    have hf_grad : natGeomGraph.b 1 0 * |f 1 - f 0| ^ p ≤ pGrad natGeomGraph m p f 1 ^ p := by
      have hp0 : 0 < p := by norm_num [p]
      rw [pGrad_rpow_eq_tsum natGeomGraph (fun _ ↦ zero_lt_one) hp0 (hfin (p + 1) f) 1, inv_one,
        one_mul]
      exact (summable_pGrad_of_inFormalDomain_add_one natGeomGraph (hfin (p + 1) f) 1).le_tsum 0
        fun y _ ↦ mul_nonneg (natGeomGraph.b_nonneg 1 y) (Real.rpow_nonneg (abs_nonneg _) _)
    have hb10 : natGeomGraph.b 1 0 = 1 := by simp [natGeomGraph, natGeomWeight]
    have hf1_eq : f 1 = (10000 : ℝ)⁻¹ := by simp [f]
    have hf0_eq : f 0 = 1 := by simp [f]
    have hdiv_ge : 9999 ^ p ≤ pGrad natGeomGraph m p f 1 ^ p / f 1 ^ p := by
      refine le_trans ?_ (div_le_div_of_nonneg_right hf_grad (Real.rpow_nonneg (hf_pos 1).le _))
      rw [hb10, one_mul, hf0_eq, hf1_eq,
        show |(10000 : ℝ)⁻¹ - 1| = 9999 * (10000 : ℝ)⁻¹ by norm_num,
        Real.mul_rpow (by norm_num) (by norm_num)]
      rw [mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos (by norm_num) _).ne']
    have h9999_ge : (970299 : ℝ) ≤ 9999 ^ p := by
      calc (970299 : ℝ) = (9801 : ℝ) ^ p := by
            rw [show (9801 : ℝ) = 99 ^ 2 by norm_num, ← Real.rpow_natCast (99 : ℝ) 2,
              ← Real.rpow_mul (by norm_num)]; norm_num [p]
        _ ≤ 9999 ^ p := Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num [p])
    have hK_pow : K ^ (p / 2) = 1000 := by
      rw [show K = (10 : ℝ) ^ 4 by norm_num [K], ← Real.rpow_natCast (10 : ℝ) 4,
        ← Real.rpow_mul (by norm_num)]; norm_num [p]
    have h2_lt : (2 : ℝ) ^ p < 3 := by
      have hsq : ((2 : ℝ) ^ p) ^ 2 < 3 ^ 2 := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ p) 2, ← Real.rpow_mul zero_le_two]; norm_num [p]
      nlinarith [Real.rpow_nonneg zero_le_two p]
    have hden_lt : p * 2 ^ p * K ^ (p / 2) < 4500 := by
      rw [hK_pow]
      rw [show p = 3 / 2 from rfl] at h2_lt
      dsimp only [p]
      nlinarith
    have hden_pos : 0 < p * 2 ^ p * K ^ (p / 2) := by positivity
    have hinv_gt : (4500 : ℝ)⁻¹ < 1 / (p * 2 ^ p * K ^ (p / 2)) := by
      rw [one_div]; exact inv_strictAnti₀ hden_pos hden_lt
    have hfinal : (4500 : ℝ)⁻¹ * 970299 <
        (1 / (p * 2 ^ p * K ^ (p / 2))) * (pGrad natGeomGraph m p f 1 ^ p / f 1 ^ p) :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_right hinv_gt (by norm_num))
        (mul_le_mul_of_nonneg_left (h9999_ge.trans hdiv_ge) (one_div_nonneg.mpr hden_pos.le))
    linarith [show (404 / 3 : ℝ) < (4500 : ℝ)⁻¹ * 970299 by norm_num]
  refine ⟨natGeomGraph, m, f, φ, p, K, 0, by norm_num [p], by norm_num [p], by norm_num [K],
    fun _ ↦ zero_lt_one, hf_pos, hfin _ _, hfin _ _, hlam, hK_adj, hK_att, hsupp_φ, ?_, ?_⟩
  · simpa only [hE_eq] using hLHS1
  · simpa only [hE_eq] using hLHS2

/-- General-$p$ (`1 < p`) repaired first Hardy inequality under an edge-ratio bound. -/
theorem hardy_sqrt_le_pEnergy_of_ratio_bdd (G : WeightedGraph X) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) {p : ℝ} (hp : 1 < p) {f : X → ℝ} (hf_pos : ∀ x, 0 < f x)
    (hf_p : InFormalDomain G p f) (hf_p2 : InFormalDomain G (p / 2 + 1) f) {lam K : ℝ}
    (hlam : ∀ x, lam * f x ^ (p - 1) ≤ pLaplacian G m p f x)
    (hK : ∀ x y, G.Adj x y → f y ≤ K * f x) (φ : X → ℝ)
    (hsupp : Set.Finite (Function.support φ)) :
    (min 1 ((p - 1) * (max 1 ((1 + Real.sqrt K) / 2)) ^ (p - 2)) / p) *
          ∑' x, (pGrad G m p (fun y ↦ Real.sqrt (f y)) x ^ p / f x ^ (p / 2)) *
            |φ x| ^ p * m x +
        (lam / (p * 2 ^ (p - 2))) * ellPNorm m p φ ^ p ≤
      pEnergy G p φ := by
  obtain ⟨_, hest⟩ := two_mul_sqrt_mul_pLaplacian_ge_of_ratio_bdd G hm hp hf_pos hf_p hf_p2 hK
  exact hardy_core_of_pointwise_estimate G hm hp hf_pos hf_p2 hlam hest φ hsupp

/-- General-$p$ (`1 < p`) repaired second Hardy inequality under an edge-ratio bound. -/
theorem hardy_le_pEnergy_of_ratio_bdd (G : WeightedGraph X) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    {p : ℝ} (hp : 1 < p) {f : X → ℝ} (hf_pos : ∀ x, 0 < f x) (hf_p : InFormalDomain G p f)
    (hf_p2 : InFormalDomain G (p / 2 + 1) f) {lam K : ℝ}
    (hlam : ∀ x, lam * f x ^ (p - 1) ≤ pLaplacian G m p f x) (hK_pos : 0 < K)
    (hK : ∀ x y, G.Adj x y → f y ≤ K * f x) (φ : X → ℝ)
    (hsupp : Set.Finite (Function.support φ)) :
    (min 1 ((p - 1) * (max 1 ((1 + Real.sqrt K) / 2)) ^ (p - 2)) /
          (p * 2 ^ p * K ^ (p / 2))) *
          ∑' x, (pGrad G m p f x ^ p / f x ^ p) * |φ x| ^ p * m x +
        (lam / (p * 2 ^ (p - 2))) * ellPNorm m p φ ^ p ≤
      pEnergy G p φ := by
  have hc₀ : 0 ≤ min 1 ((p - 1) * (max 1 ((1 + Real.sqrt K) / 2)) ^ (p - 2)) :=
    le_min zero_le_one (mul_nonneg (sub_nonneg.mpr hp.le)
      (Real.rpow_nonneg (zero_le_one.trans (le_max_left _ _)) _))
  exact hardy_grad_from_sqrt_core G hm hp hf_pos hf_p2 hK_pos hK hc₀ φ hsupp
    (hardy_sqrt_le_pEnergy_of_ratio_bdd G hm hp hf_pos hf_p hf_p2 hlam hK φ hsupp)

end HardyInequalities

end Papers.arxiv_2303_07092
