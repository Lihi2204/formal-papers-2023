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

public import Papers.arxiv_2303_07092.ChainRulesHardy

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Topology.Instances.ENNReal

/-!
# Harris' Criterion on Discrete Graphs

Formalizes Harris' criterion (`thm:Theorem 1`) and Corollaries 2.3–2.5 from Sections 2 and 5 of
*Harris' criterion and Hardy inequalities on graphs* (`arXiv:2303.07092`).

## Main declarations

* `Papers.arxiv_2303_07092.MemEllPPGradDiv`, `memEllPPGradDiv_iff_tsum_ennreal_lt_top`,
  `memEllPPGradDiv_of_memEllP_div`.
* `Papers.arxiv_2303_07092.inH01p_of_memEllPPGradDiv`,
  `inH01p_of_finite_superlevel`, `inH01p_of_tendsto_cofinite`.
* `Papers.arxiv_2303_07092.inH01p_of_delta_rpow_memEllPPGradDiv`, `inH01p_of_div_delta`.
* `Papers.arxiv_2303_07092.cauchyBoundary_eq_empty_of_finite_closedBalls`,
  `inH01p_iff_inH1p_of_finite_closedBalls`, `inH01p_iff_inH1p_of_finite_balls`,
  `h01p_eq_top_of_finite_closedBalls`.
* `Papers.arxiv_2303_07092.inH01p_iff_inH1p_of_deg_div_bdd`,
  `h01p_eq_top_of_deg_div_bdd` (Corollary 2.5).

## Source correspondence

* Section 2 (lines 371–437) and Section 5 (lines 884–944): Theorem 2.2,
  Corollary 2.3, Corollary 2.4,
  Corollary 2.5.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology UniformSpace
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2303_07092

private lemma deg_div_bdd_of_finite {X : Type*} (G : WeightedGraph X) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) {S : Set X} (hS : S.Finite) : ∃ C : ℝ, ∀ x ∈ S, G.deg x ≤ C * m x := by
  classical
  rcases eq_empty_or_nonempty S with rfl | hne
  · exact ⟨0, fun _ hx ↦ False.elim hx⟩
  · obtain ⟨x₀, _, hx₀⟩ := hS.toFinset.exists_max_image (fun x ↦ G.deg x / m x)
      ((Set.Finite.toFinset_nonempty hS).mpr hne)
    exact ⟨G.deg x₀ / m x₀, fun x hx ↦ (div_le_iff₀ (hm x)).mp (hx₀ x (hS.mem_toFinset.mpr hx))⟩

private lemma add_rpow_le_two_rpow' {p a b : ℝ} (hp : 0 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ p ≤ 2 ^ p * (a ^ p + b ^ p) := by
  have h2 : (a + b) ^ p ≤ (2 * max a b) ^ p :=
    Real.rpow_le_rpow (add_nonneg ha hb) (by linarith [le_max_left a b, le_max_right a b]) hp
  rw [Real.mul_rpow zero_le_two (le_max_of_le_left ha)] at h2
  have hmax : max a b ^ p ≤ a ^ p + b ^ p := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; exact le_add_of_nonneg_left (Real.rpow_nonneg ha _)
    · rw [max_eq_left h]; exact le_add_of_nonneg_right (Real.rpow_nonneg hb _)
  exact h2.trans (mul_le_mul_of_nonneg_left hmax (Real.rpow_nonneg zero_le_two _))

private lemma three_term_rpow_le {p a b c : ℝ} (hp : 0 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) :
    (a + (2 * b + c)) ^ p ≤ 2 ^ p * a ^ p + 8 ^ p * b ^ p + 4 ^ p * c ^ p := by
  have hp2 := add_rpow_le_two_rpow' hp ha (add_nonneg (mul_nonneg zero_le_two hb) hc)
  have hp3 := add_rpow_le_two_rpow' hp (mul_nonneg zero_le_two hb) hc
  rw [Real.mul_rpow zero_le_two hb] at hp3
  have h24 : (2 : ℝ) ^ p * 2 ^ p = 4 ^ p := by
    rw [← Real.mul_rpow zero_le_two zero_le_two]; norm_num
  have h42 : (2 : ℝ) ^ p * 4 ^ p = 8 ^ p := by
    rw [← Real.mul_rpow zero_le_two (by norm_num)]; norm_num
  have hle := hp2.trans (mul_le_mul_of_nonneg_left (add_le_add_right hp3 _)
    (Real.rpow_nonneg zero_le_two _))
  simp only [mul_add, ← mul_assoc, h24, h42] at hle; linarith

section WeightedGradientRatio

variable {X : Type*}

/-! ### Weighted gradient-ratio condition -/

/-- Weighted gradient-ratio integrability `(|\nabla h| / h) f \in \ell^p(X, m)`, properly
requiring `f(x) = 0` at vertices `x` where `pGradENN G m p h x = ⊤`. -/
def MemEllPPGradDiv (G : WeightedGraph X) (m : X → ℝ) (p : ℝ) (h f : X → ℝ) : Prop :=
  (∀ x, pGradENN G m p h x = ⊤ → f x = 0) ∧ MemEllP m p (fun x ↦ pGrad G m p h x / h x * f x)

lemma memEllPPGradDiv_def (G : WeightedGraph X) (m : X → ℝ) (p : ℝ) (h f : X → ℝ) :
    MemEllPPGradDiv G m p h f ↔
      (∀ x, pGradENN G m p h x = ⊤ → f x = 0) ∧
        MemEllP m p (fun x ↦ pGrad G m p h x / h x * f x) := Iff.rfl

/-- Equivalence of `MemEllPPGradDiv G m p h f` with finiteness of the extended `ENNReal` sum
`∑' x, ((pGradENN G m p h x / ENNReal.ofReal (h x)) * ENNReal.ofReal |f x|) ^ p * ofReal (m x)`.
-/
theorem memEllPPGradDiv_iff_tsum_ennreal_lt_top (G : WeightedGraph X) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) {p : ℝ} (hp : 0 < p) {h : X → ℝ} (hh : ∀ x, 0 < h x) (f : X → ℝ) :
    MemEllPPGradDiv G m p h f ↔
      (∑' x, ((pGradENN G m p h x / ENNReal.ofReal (h x)) *
        ENNReal.ofReal |f x|) ^ p * ENNReal.ofReal (m x)) < ⊤ := by
  have hcongr : ∀ {g : X → ℝ}, (∀ x, pGradENN G m p h x = ⊤ → g x = 0) →
      (fun x ↦ ((pGradENN G m p h x / ENNReal.ofReal (h x)) * ENNReal.ofReal |g x|) ^ p *
          ENNReal.ofReal (m x)) =
        fun x ↦ ENNReal.ofReal (|pGrad G m p h x / h x * g x| ^ p * m x) := fun hz ↦
    funext fun x ↦ by
      by_cases htop : pGradENN G m p h x = ⊤
      · simp [hz x htop, Real.zero_rpow hp.ne', ENNReal.zero_rpow_of_pos hp]
      · have hnn : 0 ≤ pGrad G m p h x / h x := div_nonneg (pGrad_nonneg G m p h x) (hh x).le
        rw [(by rw [pGrad_def, ENNReal.ofReal_toReal htop] :
            pGradENN G m p h x = ENNReal.ofReal (pGrad G m p h x)),
          ← ENNReal.ofReal_div_of_pos (hh x), ← ENNReal.ofReal_mul hnn,
          ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hnn (abs_nonneg _)) hp.le,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg (mul_nonneg hnn (abs_nonneg _)) _)]
        congr 1; rw [abs_mul, abs_of_nonneg hnn]
  refine ⟨fun ⟨hz, hmem⟩ ↦ ?_, fun hlt ↦ ?_⟩
  · rw [memEllP_def, ellPEnergy_def] at hmem; rwa [hcongr hz]
  · have hzero : ∀ x, pGradENN G m p h x = ⊤ → f x = 0 := fun x htop ↦ by
      by_contra hfx
      have hterm := lt_of_le_of_lt (le_tsum (fun y ↦ ((pGradENN G m p h y /
        ENNReal.ofReal (h y)) * ENNReal.ofReal |f y|) ^ p * ENNReal.ofReal (m y)) x) hlt
      rw [htop, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top,
        ENNReal.top_mul (ENNReal.ofReal_pos.mpr (abs_pos.mpr hfx)).ne',
        ENNReal.top_rpow_of_pos hp, ENNReal.top_mul (ENNReal.ofReal_pos.mpr (hm x)).ne'] at hterm
      exact lt_irrefl ⊤ hterm
    refine ⟨hzero, ?_⟩; rw [memEllP_def, ellPEnergy_def, ← hcongr hzero]; exact hlt

/-- If `pGradENN G m p h` is uniformly bounded above by a finite `C : ℝ≥0`, then
`MemEllP m p (fun x ↦ f x / h x)` implies `MemEllPPGradDiv G m p h f`. -/
theorem memEllPPGradDiv_of_memEllP_div (G : WeightedGraph X) {m : X → ℝ} (hm : ∀ x, 0 ≤ m x)
    {p : ℝ} (hp : 0 ≤ p) {h f : X → ℝ} {C : ℝ≥0} (hC : ∀ x, pGradENN G m p h x ≤ C)
    (hf : MemEllP m p (fun x ↦ f x / h x)) : MemEllPPGradDiv G m p h f := by
  refine ⟨fun x htop ↦ absurd htop fun h ↦ ENNReal.coe_ne_top (top_le_iff.mp (h ▸ hC x)), ?_⟩
  rw [memEllP_def, ellPEnergy_def] at hf ⊢
  refine lt_of_le_of_lt (le_trans (tsum_le_tsum fun x ↦ ?_) (ENNReal.tsum_mul_left).le)
    (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := (C : ℝ) ^ p)) hf)
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg C.coe_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hrpow : |pGrad G m p h x / h x * f x| ^ p ≤ ((C : ℝ) * |f x / h x|) ^ p :=
    Real.rpow_le_rpow (abs_nonneg _) (by
      rw [show pGrad G m p h x / h x * f x = pGrad G m p h x * (f x / h x) by ring, abs_mul,
        abs_of_nonneg (pGrad_nonneg G m p h x)]
      exact mul_le_mul_of_nonneg_right
        (by simpa [pGrad_def] using ENNReal.toReal_mono ENNReal.coe_ne_top (hC x)) (abs_nonneg _))
      hp
  rw [Real.mul_rpow C.coe_nonneg (abs_nonneg _)] at hrpow
  exact (mul_le_mul_of_nonneg_right hrpow (hm x)).trans_eq (by ring)

end WeightedGradientRatio

section HarrisTheorem

variable {X : Type*}

/-! ### Main Harris criterion (`thm:Theorem 1`) and $C_0(X)$ corollaries -/

private lemma tsum_grad_div_mul_eq_ellPEnergy (G : WeightedGraph X) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) {p : ℝ} (hp : 0 < p) {h f : X → ℝ} (hh : ∀ x, 0 < h x)
    (hfG : MemEllPPGradDiv G m p h f) :
    (∑' xy : X × X, ENNReal.ofReal (G.b xy.1 xy.2 * (|f xy.2| / h xy.2 * |h xy.1 - h xy.2|) ^ p)) =
      ellPEnergy m p (fun y ↦ pGrad G m p h y / h y * f y) := by
  rw [← (Equiv.prodComm X X).tsum_eq, tsum_prod', ellPEnergy_def]
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]; refine tsum_congr fun y ↦ ?_
  rw [(funext fun x ↦ by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (div_nonneg (abs_nonneg _) (hh y).le) _),
      G.b_symm x y, abs_sub_comm (h x) (h y),
      Real.mul_rpow (div_nonneg (abs_nonneg _) (hh y).le) (abs_nonneg _)]; ring_nf :
    (fun x ↦ ENNReal.ofReal (G.b x y * (|f y| / h y * |h x - h y|) ^ p)) =
      fun x ↦ ENNReal.ofReal ((|f y| / h y) ^ p) * ENNReal.ofReal (G.b y x * |h y - h x| ^ p)),
    ENNReal.tsum_mul_left, ← pGradENN_rpow G hm hp h y]
  by_cases htop : pGradENN G m p h y = ⊤
  · simp [hfG.1 y htop, Real.zero_rpow hp.ne']
  · rw [(by rw [pGrad_def, ENNReal.ofReal_toReal htop] :
        pGradENN G m p h y = ENNReal.ofReal (pGrad G m p h y)),
      ENNReal.ofReal_rpow_of_nonneg (pGrad_nonneg _ _ _ _ _) hp.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (pGrad_nonneg _ _ _ _ _) _),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (div_nonneg (abs_nonneg _) (hh y).le) _)]
    congr 1; rw [abs_mul, abs_of_nonneg (div_nonneg (pGrad_nonneg _ _ _ _ _) (hh y).le),
      Real.mul_rpow (div_nonneg (pGrad_nonneg _ _ _ _ _) (hh y).le) (abs_nonneg _),
      Real.div_rpow (pGrad_nonneg _ _ _ _ _) (hh y).le, Real.div_rpow (abs_nonneg _) (hh y).le]
    ring

private lemma cutoff_rho_lipschitz {X : Type*} [PseudoMetricSpace X] (o : X) (n : ℕ) :
    LipschitzWith 1 (fun x : X ↦ min (max (2 - dist x o / ((n : ℝ) + 1)) 0) 1) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_; rw [NNReal.coe_one, one_mul, Real.dist_eq]
  have h1 := abs_min_sub_min_le_max (max (2 - dist x o / ((n : ℝ) + 1)) 0) 1
    (max (2 - dist y o / ((n : ℝ) + 1)) 0) 1
  have h2 := abs_max_sub_max_le_max (2 - dist x o / ((n : ℝ) + 1)) 0
    (2 - dist y o / ((n : ℝ) + 1)) 0
  simp only [sub_self, abs_zero] at h1 h2
  rw [max_eq_left (abs_nonneg (max _ (0 : ℝ) - _))] at h1
  rw [max_eq_left (abs_nonneg (((2 : ℝ) - _) - _))] at h2
  refine (h1.trans h2).trans ?_
  rw [show (2 - dist x o / ((n : ℝ) + 1)) - (2 - dist y o / ((n : ℝ) + 1)) =
      (dist y o - dist x o) / ((n : ℝ) + 1) by ring,
    abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  exact (div_le_self (abs_nonneg _) (by linarith)).trans
    ((abs_dist_sub_le y x o).trans (dist_comm y x).le)

private lemma cutoff_diff_le {X : Type*} {h u ρ f : X → ℝ} (hh_pos : ∀ x, 0 < h x)
    (hu_nn : ∀ x, 0 ≤ u x) (hu_le : ∀ x, u x ≤ h x) (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_le : ∀ x, ρ x ≤ 1)
    (hu_lip : ∀ x y, |u x - u y| ≤ |h x - h y|) (x y : X) :
    |(u x * ρ x / h x) * f x - (u y * ρ y / h y) * f y| ≤
      |f x - f y| + (2 * (|f y| / h y * |h x - h y|) + |f y| * |ρ x - ρ y|) := by
  have hχ_rat : |u x * ρ x / h x| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg (mul_nonneg (hu_nn x) (hρ_nn x)) (hh_pos x).le)]
    exact (div_le_one (hh_pos x)).mpr
      ((mul_le_mul (hu_le x) (hρ_le x) (hρ_nn x) (hh_pos x).le).trans_eq (mul_one _))
  have hu_rat : |u y| / h y ≤ 1 := by
    rw [abs_of_nonneg (hu_nn y)]; exact (div_le_one (hh_pos y)).mpr (hu_le y)
  have hfy : 0 ≤ |f y| / h y := div_nonneg (abs_nonneg _) (hh_pos y).le
  have hid : (u x * ρ x / h x) * f x - (u y * ρ y / h y) * f y =
      (u x * ρ x / h x) * (f x - f y) + (u x * ρ x / h x) * (f y / h y) * (h y - h x) +
        ((f y / h y) * u y * (ρ x - ρ y) + (f y / h y) * ρ x * (u x - u y)) := by
    field_simp [(hh_pos x).ne', (hh_pos y).ne']; ring
  calc |(u x * ρ x / h x) * f x - (u y * ρ y / h y) * f y|
      ≤ |(u x * ρ x / h x) * (f x - f y)| + |(u x * ρ x / h x) * (f y / h y) * (h y - h x)| +
          (|(f y / h y) * u y * (ρ x - ρ y)| + |(f y / h y) * ρ x * (u x - u y)|) := by
        rw [hid]; exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))
    _ ≤ 1 * |f x - f y| + 1 * (|f y| / h y * |h x - h y|) +
          (|f y| * 1 * |ρ x - ρ y| + |f y| / h y * 1 * |h x - h y|) := by
        refine add_le_add (add_le_add ?_ ?_) (add_le_add ?_ ?_)
        · rw [abs_mul]; exact mul_le_mul_of_nonneg_right hχ_rat (abs_nonneg _)
        · rw [abs_mul, abs_mul, abs_sub_comm (h y) (h x), abs_div (f y) (h y),
            abs_of_pos (hh_pos y), ← mul_assoc (1 : ℝ)]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hχ_rat hfy) (abs_nonneg _)
        · rw [abs_mul, abs_mul, abs_div, abs_of_pos (hh_pos y),
            show |f y| / h y * |u y| * |ρ x - ρ y| = |f y| * (|u y| / h y) * |ρ x - ρ y| by ring]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu_rat (abs_nonneg _))
            (abs_nonneg _)
        · rw [abs_mul, abs_mul, abs_div, abs_of_pos (hh_pos y)]
          exact mul_le_mul (mul_le_mul_of_nonneg_left
            (by simpa [abs_of_nonneg (hρ_nn x)] using hρ_le x) hfy) (hu_lip x y) (abs_nonneg _)
            (mul_nonneg hfy zero_le_one)
    _ = _ := by ring

/-- Harris' criterion (general intrinsic-metric version): for `1 < p`, a $p$-intrinsic pseudo metric
`σ`, and a positive function `h` such that `deg / m` is bounded on `σ`-bounded subsets of
`{x | ε ≤ h x}` for every `ε > 0`, every `f ∈ H^{1,p}(X, m)` with `MemEllPPGradDiv G m p h f`
belongs to `H_0^{1,p}(X, m)`. -/
theorem inH01p_of_memEllPPGradDiv (G : WeightedGraph X) {m : X → ℝ} (hm : ∀ x, 0 < m x) {p : ℝ}
    (hp : 1 < p) [PseudoMetricSpace X] (hσ : IsPIntrinsic G m p) {h : X → ℝ}
    (hh_pos : ∀ x, 0 < h x)
    (hdeg : ∀ ε > 0, ∀ S ⊆ {x | ε ≤ h x}, Bornology.IsBounded S →
      ∃ C : ℝ, ∀ x ∈ S, G.deg x ≤ C * m x)
    {f : X → ℝ} (hfH : InH1p G m p f) (hfG : MemEllPPGradDiv G m p h f) :
    InH01p G m p f := by
  by_cases hempty : IsEmpty X
  · exact inH01p_of_finite_support G m hp.le ((Set.eq_empty_of_isEmpty (Function.support f)) ▸
      Set.finite_empty)
  have hne : Nonempty X := not_isEmpty_iff.mp hempty
  let o : X := Classical.arbitrary X; have hp0 : 0 < p := lt_trans zero_lt_one hp
  rw [inH01p_iff_inD0_and_memEllP G hm hp]; refine ⟨?_, hfH.2⟩
  let ρ : ℕ → X → ℝ := fun n x ↦ min (max (2 - dist x o / ((n : ℝ) + 1)) 0) 1
  let u : ℕ → X → ℝ := fun n x ↦ max (h x - 1 / ((n : ℝ) + 1)) 0
  let fSeq : ℕ → X → ℝ := fun n x ↦ (u n x * ρ n x / h x) * f x
  have hρ_nn : ∀ n x, 0 ≤ ρ n x := fun _ _ ↦ le_min (le_max_right _ _) zero_le_one
  have hρ_le : ∀ n x, ρ n x ≤ 1 := fun _ _ ↦ min_le_right _ _
  have hu_nn : ∀ n x, 0 ≤ u n x := fun _ _ ↦ le_max_right _ _
  have hu_le : ∀ n x, u n x ≤ h x := fun _ x ↦ max_le (sub_le_self _ (by positivity)) (hh_pos x).le
  have hfn_inD0 : ∀ n, InD0 G p (fSeq n) := fun n ↦ by
    let K : Set X := Metric.ball o (2 * ((n : ℝ) + 1)) ∩ {x | 1 / ((n : ℝ) + 1) ≤ h x}
    obtain ⟨C, hC⟩ := hdeg (1 / ((n : ℝ) + 1)) (by positivity) K inter_subset_right
      (Metric.isBounded_ball.subset inter_subset_left)
    refine ((inH01p_iff_inD0_and_memEllP G hm hp (fSeq n)).mp
      (inH01p_of_support_subset_deg_div_bdd G hm hp.le hC (fun x hx ↦ ?_) ?_)).1
    · simp only [Function.mem_support, ne_eq, fSeq] at hx
      have hsub : 0 < h x - 1 / ((n : ℝ) + 1) := by
        by_contra hle; have h0 : u n x = 0 := max_eq_right (not_lt.mp hle); exact hx (by simp [h0])
      have hball : 0 < 2 - dist x o / ((n : ℝ) + 1) := by
        by_contra hle; exact hx (by simp [ρ, max_eq_right (not_lt.mp hle)])
      exact ⟨Metric.mem_ball.mpr ((div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mp
        (by linarith)), le_of_lt (sub_pos.mp hsub)⟩
    · rw [memEllP_iff_summable hm p]
      refine Summable.of_nonneg_of_le (fun x ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (hm x).le) (fun x ↦ ?_) ((memEllP_iff_summable hm p f).mp hfH.2)
      have hrat : |u n x * ρ n x / h x| ≤ 1 :=
        (abs_of_nonneg (div_nonneg (mul_nonneg (hu_nn n x) (hρ_nn n x)) (hh_pos x).le)).symm ▸
          (div_le_one (hh_pos x)).mpr
            ((mul_le_mul (hu_le n x) (hρ_le n x) (hρ_nn n x) (hh_pos x).le).trans_eq (mul_one _))
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) (by
        simpa [fSeq, abs_mul] using mul_le_mul_of_nonneg_right hrat (abs_nonneg (f x))) hp0.le)
        (hm x).le
  have hfn_pt : ∀ x, Tendsto (fun n ↦ fSeq n x) atTop (𝓝 (f x)) := fun x ↦ by
    have hinv0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hu_pt : Tendsto (fun n ↦ u n x) atTop (𝓝 (h x)) := by
      simpa [u, max_eq_left (hh_pos x).le] using
        ((tendsto_const_nhds (x := h x)).sub hinv0).max (tendsto_const_nhds (x := (0 : ℝ)))
    have hρ_pt : Tendsto (fun n ↦ ρ n x) atTop (𝓝 1) := by
      simpa [ρ, div_eq_mul_inv] using (((tendsto_const_nhds (x := (2 : ℝ))).sub
        ((tendsto_const_nhds (x := dist x o)).mul hinv0)).max
        (tendsto_const_nhds (x := (0 : ℝ)))).min (tendsto_const_nhds (x := (1 : ℝ)))
    simpa [fSeq, div_self (hh_pos x).ne'] using ((hu_pt.mul hρ_pt).div_const (h x)).mul_const (f x)
  let E_grad : ℝ≥0∞ := ∑' xy : X × X,
    ENNReal.ofReal (G.b xy.1 xy.2 * (|f xy.2| / h xy.2 * |h xy.1 - h xy.2|) ^ p)
  have hE_grad_lt : E_grad < ⊤ := by
    dsimp only [E_grad]; rw [tsum_grad_div_mul_eq_ellPEnergy G hm hp0 hh_pos hfG]; exact hfG.2
  have hbound : ∀ n : ℕ, pEnergyENN G p (fSeq n) ≤
      ENNReal.ofReal (2 ^ p) * pEnergyENN G p f +
        ENNReal.ofReal (8 ^ p / p) * E_grad + ENNReal.ofReal (4 ^ p / p) * ellPEnergy m p f :=
    fun n ↦ by
      have hdiff_le := cutoff_diff_le (f := f) hh_pos (hu_nn n) (hu_le n) (hρ_nn n) (hρ_le n)
        fun x y ↦ by
          simpa [sub_self, u] using abs_max_sub_max_le_max (h x - 1 / ((n : ℝ) + 1)) 0
            (h y - 1 / ((n : ℝ) + 1)) 0
      have hρ_sum_le : (∑' xy : X × X,
          ENNReal.ofReal (G.b xy.1 xy.2 * (|f xy.2| * |ρ n xy.1 - ρ n xy.2|) ^ p)) ≤
          ellPEnergy m p f := by
        rw [← (Equiv.prodComm X X).tsum_eq, tsum_prod', ellPEnergy_def]
        simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
        refine tsum_le_tsum fun y ↦ ?_
        rw [(funext fun x ↦ by
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _), G.b_symm x y,
            abs_sub_comm (ρ n x) (ρ n y), Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]; ring_nf :
          (fun x ↦ ENNReal.ofReal (G.b x y * (|f y| * |ρ n x - ρ n y|) ^ p)) =
            fun x ↦ ENNReal.ofReal (|f y| ^ p) * ENNReal.ofReal (G.b y x * |ρ n y - ρ n x| ^ p)),
          ENNReal.tsum_mul_left, ← pGradENN_rpow G hm hp0 (ρ n) y]
        have hρ_grad : pGradENN G m p (ρ n) y ≤ 1 := by
          simpa using pGradENN_le_of_lipschitzWith G m hp0 hσ (cutoff_rho_lipschitz o n) y
        exact (mul_le_mul_right (mul_le_mul_left
          (by simpa using ENNReal.rpow_le_rpow hρ_grad hp0.le) _) _).trans_eq
          (by rw [one_mul, ← ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _)])
      have hsum_xy : (∑' xy : X × X,
            ENNReal.ofReal (G.b xy.1 xy.2 * |fSeq n xy.1 - fSeq n xy.2| ^ p)) ≤
          ENNReal.ofReal (2 ^ p) *
            (∑' xy : X × X, ENNReal.ofReal (G.b xy.1 xy.2 * |f xy.1 - f xy.2| ^ p)) +
          ENNReal.ofReal (8 ^ p) * E_grad + ENNReal.ofReal (4 ^ p) * ellPEnergy m p f := calc
        _ ≤ ∑' xy : X × X,
              (ENNReal.ofReal (2 ^ p) * ENNReal.ofReal (G.b xy.1 xy.2 * |f xy.1 - f xy.2| ^ p) +
                ENNReal.ofReal (8 ^ p) *
                  ENNReal.ofReal (G.b xy.1 xy.2 * (|f xy.2| / h xy.2 * |h xy.1 - h xy.2|) ^ p) +
                ENNReal.ofReal (4 ^ p) *
                  ENNReal.ofReal (G.b xy.1 xy.2 * (|f xy.2| * |ρ n xy.1 - ρ n xy.2|) ^ p)) :=
            tsum_le_tsum fun ⟨x, y⟩ ↦ by
              have hr := (mul_le_mul_of_nonneg_left
                ((Real.rpow_le_rpow (abs_nonneg _) (hdiff_le x y) hp0.le).trans
                  (three_term_rpow_le hp0.le (abs_nonneg _)
                    (mul_nonneg (div_nonneg (abs_nonneg _) (hh_pos y).le) (abs_nonneg _))
                    (mul_nonneg (abs_nonneg _) (abs_nonneg _)))) (G.b_nonneg x y)).trans_eq
                (by ring : G.b x y * _ = 2 ^ p * (G.b x y * |f x - f y| ^ p) +
                  8 ^ p * (G.b x y * (|f y| / h y * |h x - h y|) ^ p) +
                  4 ^ p * (G.b x y * (|f y| * |ρ n x - ρ n y|) ^ p))
              exact (ENNReal.ofReal_le_ofReal hr).trans
                ((ENNReal.ofReal_add_le.trans (add_le_add_left ENNReal.ofReal_add_le _)).trans_eq
                  (by rw [ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _),
                    ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _),
                    ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]))
        _ = ENNReal.ofReal (2 ^ p) *
              (∑' xy : X × X, ENNReal.ofReal (G.b xy.1 xy.2 * |f xy.1 - f xy.2| ^ p)) +
            ENNReal.ofReal (8 ^ p) * E_grad +
            ENNReal.ofReal (4 ^ p) * ∑' xy : X × X,
              ENNReal.ofReal (G.b xy.1 xy.2 * (|f xy.2| * |ρ n xy.1 - ρ n xy.2|) ^ p) := by
            rw [tsum_add, tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
              ENNReal.tsum_mul_left]
        _ ≤ _ := by gcongr
      rw [pEnergyENN_def, pEnergyENN_def]; refine (mul_le_mul_right hsum_xy _).trans_eq ?_
      have hinv : ∀ c : ℝ, 0 ≤ c →
          (ENNReal.ofReal p)⁻¹ * ENNReal.ofReal c = ENNReal.ofReal (c / p) := fun c _ ↦ by
        rw [← ENNReal.ofReal_inv_of_pos hp0, ← ENNReal.ofReal_mul (inv_nonneg.mpr hp0.le),
          inv_mul_eq_div]
      rw [← hinv (8 ^ p) (by positivity), ← hinv (4 ^ p) (by positivity)]; ring
  have hB : Filter.liminf (fun n ↦ pEnergyZeroENN G p (fSeq n)) atTop ≤
      ENNReal.ofReal (2 ^ p) * pEnergyENN G p f +
        ENNReal.ofReal (8 ^ p / p) * E_grad + ENNReal.ofReal (4 ^ p / p) * ellPEnergy m p f :=
    Filter.liminf_le_of_frequently_le' (Eventually.of_forall fun n ↦ by
      rw [pEnergyZeroENN_eq_of_inD0 G p (hfn_inD0 n)]; exact hbound n).frequently
  exact inD0_of_bounded_liminf G hp hfn_pt (lt_of_le_of_lt hB
    (ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((hasFiniteEnergy_def G p f).mp hfH.1),
       ENNReal.mul_lt_top ENNReal.ofReal_lt_top hE_grad_lt⟩,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((memEllP_def m p f).mp hfH.2)⟩))

/-- If every superlevel set `{x | ε ≤ h x}` (`ε > 0`) is finite, then any `f ∈ H^{1,p}(X, m)`
satisfying `MemEllPPGradDiv G m p h f` belongs to `H_0^{1,p}(X, m)`. -/
theorem inH01p_of_finite_superlevel (G : WeightedGraph X) {m : X → ℝ} (hm : ∀ x, 0 < m x) {p : ℝ}
    (hp : 1 < p) {h : X → ℝ} (hh_pos : ∀ x, 0 < h x)
    (hfin : ∀ ε > 0, {x | ε ≤ h x}.Finite) {f : X → ℝ} (hfH : InH1p G m p f)
    (hfG : MemEllPPGradDiv G m p h f) : InH01p G m p f := by
  let _ : PseudoMetricSpace X :=
    { dist := fun _ _ ↦ 0, dist_self := fun _ ↦ rfl, dist_comm := fun _ _ ↦ rfl,
      dist_triangle := fun _ _ _ ↦ by simp }
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  exact inH01p_of_memEllPPGradDiv G hm hp (fun x ↦ by
    have hz : (fun y ↦ ENNReal.ofReal (G.b x y * (dist x y) ^ p)) = fun _ ↦ 0 := funext fun y ↦ by
      change ENNReal.ofReal (G.b x y * (0 : ℝ) ^ p) = 0; simp [Real.zero_rpow hp0.ne']
    rw [hz, tsum_zero, mul_zero]; exact zero_le_one) hh_pos
    (fun ε hε S hS _ ↦ deg_div_bdd_of_finite G hm ((hfin ε hε).subset hS)) hfH hfG

/-- $C_0(X)$ criterion: if `h > 0` tends to `0` along `cofinite`, then any `f ∈ H^{1,p}(X, m)`
satisfying `MemEllPPGradDiv G m p h f` belongs to `H_0^{1,p}(X, m)`. -/
theorem inH01p_of_tendsto_cofinite (G : WeightedGraph X) {m : X → ℝ} (hm : ∀ x, 0 < m x) {p : ℝ}
    (hp : 1 < p) {h : X → ℝ} (hh_pos : ∀ x, 0 < h x)
    (htend : Tendsto h cofinite (𝓝 0)) {f : X → ℝ} (hfH : InH1p G m p f)
    (hfG : MemEllPPGradDiv G m p h f) : InH01p G m p f :=
  inH01p_of_finite_superlevel G hm hp hh_pos (fun ε hε ↦ by
    simpa [eventually_cofinite, not_lt] using (tendsto_order.mp htend).2 ε hε) hfH hfG

end HarrisTheorem

section Corollaries2345

variable {X : Type*}

/-! ### Corollaries 2.3, 2.4, and 2.5 -/

/-- Power boundary-distance Harris criterion for `(delta X D) ^ α`. -/
theorem inH01p_of_delta_rpow_memEllPPGradDiv (G : WeightedGraph X) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) {p : ℝ} (hp : 1 < p) {D α : ℝ} (hD : 0 < D) (hα : 0 < α)
    [PseudoMetricSpace X] (hσ : IsPIntrinsic G m p) (hclosed : IsClosed (cauchyBoundary X))
    (hdeg : ∀ ε > 0, ∀ S ⊆ {x | ε ≤ delta X D x}, Bornology.IsBounded S →
      ∃ C : ℝ, ∀ x ∈ S, G.deg x ≤ C * m x)
    {f : X → ℝ} (hfH : InH1p G m p f)
    (hfG : MemEllPPGradDiv G m p (fun x ↦ delta X D x ^ α) f) : InH01p G m p f :=
  inH01p_of_memEllPPGradDiv G hm hp hσ
    (fun x ↦ Real.rpow_pos_of_pos ((delta_pos_iff_isClosed X hD).mpr hclosed x) α)
    (fun ε hε S hS hSbdd ↦ hdeg (ε ^ (1 / α)) (Real.rpow_pos_of_pos hε _) S (fun x hx ↦ by
      have h1 := Real.rpow_le_rpow hε.le (hS hx) (one_div_nonneg.mpr hα.le)
      rwa [← Real.rpow_mul (delta_nonneg X D x), mul_one_div_cancel hα.ne', Real.rpow_one] at h1)
      hSbdd) hfH hfG

/-- Harris' criterion for discrete spaces (`f / delta ∈ ℓ^p(X, m)` form). -/
theorem inH01p_of_div_delta (G : WeightedGraph X) {m : X → ℝ} (hm : ∀ x, 0 < m x) {p : ℝ}
    (hp : 1 < p) {D : ℝ} (hD : 0 < D) [PseudoMetricSpace X] (hσ : IsPIntrinsic G m p)
    (hclosed : IsClosed (cauchyBoundary X))
    (hdeg : ∀ ε > 0, ∀ S ⊆ {x | ε ≤ delta X D x}, Bornology.IsBounded S →
      ∃ C : ℝ, ∀ x ∈ S, G.deg x ≤ C * m x)
    {f : X → ℝ} (hfH : InH1p G m p f) (hfD : MemEllP m p (fun x ↦ f x / delta X D x)) :
    InH01p G m p f := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  refine inH01p_of_delta_rpow_memEllPPGradDiv G hm hp hD zero_lt_one hσ hclosed hdeg hfH ?_
  rw [show (fun x ↦ delta X D x ^ (1 : ℝ)) = delta X D from funext fun _ ↦ Real.rpow_one _]
  exact memEllPPGradDiv_of_memEllP_div G (fun x ↦ (hm x).le) hp0.le (C := 1)
    (fun x ↦ by simpa using pGradENN_delta_le_one G m hp0 hσ D x) hfD

/-- If every closed ball in a pseudo metric space `X` is finite, then `X` is complete and its
Cauchy boundary `cauchyBoundary X` is empty. -/
theorem cauchyBoundary_eq_empty_of_finite_closedBalls (X : Type*) [PseudoMetricSpace X]
    (hfin : ∀ (x : X) (r : ℝ), (Metric.closedBall x r).Finite) : cauchyBoundary X = ∅ := by
  classical
  rw [cauchyBoundary_def, Set.compl_empty_iff, Set.eq_univ_iff_forall]; intro z
  have hz_cl : z ∈ closure (Set.range ((↑) : X → Completion X)) := by
    rw [Completion.denseRange_coe.closure_eq]; trivial
  obtain ⟨_, ⟨x₀, rfl⟩, hu₀⟩ := Metric.mem_closure_iff.mp hz_cl 1 zero_lt_one
  choose x hx using fun n : ℕ ↦
    show ∃ x : X, dist (x : Completion X) z < 1 / ((n : ℝ) + 1) by
      obtain ⟨_, ⟨x, rfl⟩, hw⟩ :=
        Metric.mem_closure_iff.mp hz_cl (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨x, by simpa [dist_comm] using hw⟩
  have hxF : ∀ n : ℕ, x n ∈ (hfin x₀ 2).toFinset := fun n ↦ by
    rw [Set.Finite.mem_toFinset, Metric.mem_closedBall, ← Completion.dist_eq]
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_self zero_le_one (by linarith)
    linarith [dist_triangle (x n : Completion X) z (x₀ : Completion X), hx n,
      (by simpa [dist_comm] using hu₀ : dist z (x₀ : Completion X) < 1)]
  obtain ⟨x₁, _, hx₁⟩ : ∃ x₁ ∈ (hfin x₀ 2).toFinset, ∃ᶠ n in atTop, x n = x₁ := by
    by_contra hno; push Not at hno
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((Filter.eventually_all_finset _).mpr hno)
    exact hN N le_rfl (x N) (hxF N) rfl
  refine ⟨x₁, dist_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) dist_nonneg)⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε; obtain ⟨n, _, hxn⟩ := hx₁.forall_exists_of_atTop N
  rw [zero_add, ← hxn]; exact (hx n).le.trans (le_trans (by gcongr) hN.le)

/-- Closed-ball completeness criterion: if there exists a $p$-intrinsic pseudo metric (`1 < p`)
whose closed balls are finite, then `H^{1,p}(X, m) = H_0^{1,p}(X, m)`. -/
theorem inH01p_iff_inH1p_of_finite_closedBalls (G : WeightedGraph X) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) {p : ℝ} (hp : 1 < p) [PseudoMetricSpace X] (hσ : IsPIntrinsic G m p)
    (hfin : ∀ (x : X) (r : ℝ), (Metric.closedBall x r).Finite) (f : X → ℝ) :
    InH01p G m p f ↔ InH1p G m p f := by
  refine ⟨fun h ↦ h.1, fun hf ↦ ?_⟩
  have hempty : cauchyBoundary X = ∅ := cauchyBoundary_eq_empty_of_finite_closedBalls X hfin
  refine inH01p_of_div_delta G hm hp zero_lt_one hσ (hempty ▸ isClosed_empty)
    (fun _ _ S _ hSbdd ↦ ?_) hf (by
      simpa [delta_eq_of_cauchyBoundary_empty X zero_le_one hempty] using hf.2)
  rcases eq_empty_or_nonempty S with rfl | ⟨x₀, _⟩
  · exact ⟨0, fun _ hx ↦ False.elim hx⟩
  · obtain ⟨r, hr⟩ := hSbdd.subset_closedBall x₀
    exact deg_div_bdd_of_finite G hm ((hfin x₀ r).subset hr)

/-- Open-ball completeness criterion: if there exists a $p$-intrinsic pseudo metric (`1 < p`)
whose open balls are finite, then `H^{1,p}(X, m) = H_0^{1,p}(X, m)`. -/
theorem inH01p_iff_inH1p_of_finite_balls (G : WeightedGraph X) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    {p : ℝ} (hp : 1 < p) [PseudoMetricSpace X] (hσ : IsPIntrinsic G m p)
    (hfin : ∀ (x : X) (r : ℝ), (Metric.ball x r).Finite) (f : X → ℝ) :
    InH01p G m p f ↔ InH1p G m p f :=
  inH01p_iff_inH1p_of_finite_closedBalls G hm hp hσ
    (fun x r ↦ (hfin x (r + 1)).subset (Metric.closedBall_subset_ball (by linarith))) f

/-- Submodule equality `H01p G m p = ⊤` under finite closed balls of a $p$-intrinsic pseudo metric.
-/
theorem h01p_eq_top_of_finite_closedBalls (G : WeightedGraph X) (m : X → ℝ) (p : ℝ)
    [hm : Fact (∀ x, 0 < m x)] [Fact (1 ≤ p)] (hp : 1 < p) [PseudoMetricSpace X]
    (hσ : IsPIntrinsic G m p) (hfin : ∀ (x : X) (r : ℝ), (Metric.closedBall x r).Finite) :
    H01p G m p = ⊤ :=
  eq_top_iff.mpr fun f _ ↦ ((inH01p_iff_mem_H01p G m p f).mp
    ((inH01p_iff_inH1p_of_finite_closedBalls G hm.out hp hσ hfin f).mpr ⟨f.2, f.3⟩)).2

/-- Bounded-degree criterion: if `deg / m` is bounded on `X`, then
`H^{1,p}(X, m) = H_0^{1,p}(X, m)` for all `1 < p < ∞`. -/
theorem inH01p_iff_inH1p_of_deg_div_bdd (G : WeightedGraph X) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    {p : ℝ} (hp : 1 < p) (hdeg : ∃ C : ℝ, ∀ x, G.deg x ≤ C * m x) (f : X → ℝ) :
    InH01p G m p f ↔ InH1p G m p f :=
  ⟨fun h ↦ h.1, fun hf ↦ let ⟨_, hC⟩ := hdeg; inH01p_of_support_subset_deg_div_bdd G hm hp.le
    (K := Set.univ) (fun x _ ↦ hC x) (Set.subset_univ _) hf.2⟩

/-- Submodule equality `H01p G m p = ⊤` when `deg / m` is uniformly bounded. -/
theorem h01p_eq_top_of_deg_div_bdd (G : WeightedGraph X) (m : X → ℝ) (p : ℝ)
    [hm : Fact (∀ x, 0 < m x)] [Fact (1 ≤ p)] (hp : 1 < p)
    (hdeg : ∃ C : ℝ, ∀ x, G.deg x ≤ C * m x) : H01p G m p = ⊤ :=
  eq_top_iff.mpr fun f _ ↦ ((inH01p_iff_mem_H01p G m p f).mp
    ((inH01p_iff_inH1p_of_deg_div_bdd G hm.out hp hdeg f).mpr ⟨f.2, f.3⟩)).2

end Corollaries2345

end Papers.arxiv_2303_07092
