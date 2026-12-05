module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zoran D. Mitrovic, Ivan D. Arandjelovic,
   "Some fixed points results for extended nonlinear contractions defined on $d-CS$ spaces",
   arXiv:2309.10429, https://arxiv.org/abs/2309.10429. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.BMetricSpace.Basic
public import Papers.arxiv_2309_10429.ComparisonFunctions
public import Papers.arxiv_2309_10429.DCSpaces
public import Papers.arxiv_2309_10429.IterMaxDist

import Mathlib.Tactic

/-!
# Main Fixed Point Results on $d$-CS Spaces

This module formalizes under standard Lean axioms the main fixed-point theorems of Section 4 of
Aranđelović and Mitrović (`arXiv:2309.10429`) for nonlinear contractions, extended nonlinear
contractions, and Marjanović-type iterated-maximum contractions governed by comparison functions in
the class $\Phi$ on $d$-CS spaces satisfying `(W3)` and `(JMS)`, together with concrete non-metric,
non-Boyd–Wong intended-domain witnesses on both $[0, 1]$ and $\mathbb{R}$.

All four main fixed-point statements hold unconditionally on nonempty $d$-CS spaces satisfying
`(W3)` and `(JMS)` without requiring symmetry, the triangle inequality, boundedness of the space,
or vanishing of self-distances $d(x, x) = 0$.

## Main declarations

* `Papers.arxiv_2309_10429.isLeftSeqContinuous_of_isComparisonFun`: every nonlinear contraction
  governed by a comparison function on a nonnegative distance space is left sequentially
  $d$-continuous.
* `Papers.arxiv_2309_10429.existsUnique_fixedPt_of_supComparison_le_half`,
  `existsUnique_fixedPt_of_forall_Icc_le_half`,
  `existsUnique_fixedPt_and_tendsto_of_supComparison_le_half`: existence and uniqueness of a fixed
  point and global convergence of Picard iterates in both $d$ and $\tau_d$ under the small-scale
  supremum bound $\sup_{t \in [0, \eta]} \varphi(t) \le \delta / 2$.
* `Papers.arxiv_2309_10429.existsUnique_fixedPt_of_memPhi`,
  `existsUnique_fixedPt_and_tendsto_of_memPhi`, `existsUnique_fixedPt_of_isContraction`: global
  unique fixed-point theorem for nonlinear $\Phi$-contractions (and Banach contractions) on $d$-CS
  spaces satisfying `(W3)` and `(JMS)`.
* `Papers.arxiv_2309_10429.existsUnique_fixedPt_of_extended_memPhi`,
  `existsUnique_fixedPt_and_tendsto_of_extended_memPhi`,
  `existsUnique_fixedPt_of_extended_memPhi_single`: global unique fixed-point theorem for extended
  nonlinear contractions governed by $\varphi_1, \varphi_2, \varphi_3 \in \Phi$ for left
  sequentially $d$-continuous self-maps.
* `Papers.arxiv_2309_10429.existsUnique_fixedPt_of_iterate_max_memPhi`,
  `existsUnique_fixedPt_of_uncondIterMaxDist_memPhi`,
  `existsUnique_fixedPt_and_tendsto_of_iterate_max_memPhi`: Marjanović-type iterated-maximum
  fixed-point theorem for $d(f^{n+1}(x), f^{n+1}(y)) \le \varphi(\max_{0 \le i \le n}
  d(f^i(x), f^i(y)))$.
* `Papers.arxiv_2309_10429.unitIntervalSqDist`, `unitIntervalHalfMap`, `clampedHalfMap`,
  `unitIntervalHalfMap_unique_fixedPt_zero`, `intendedDomain_unbounded_nonmetric_witness`:
  non-degenerate intended-domain witnesses on $([0, 1], (x - y)^2)$ and $(\mathbb{R}, (x - y)^2)$
  with `truncatedHalfPhi`, simultaneously violating the metric triangle inequality `(A3)`, bounded
  diameter (on $\mathbb{R}$), and Boyd–Wong's strict right upper limit condition while satisfying
  all hypotheses of Section 4.

## Source correspondence

* Section 4, Lemma 4.3: `isLeftSeqContinuous_of_isComparisonFun`,
  `existsUnique_fixedPt_of_supComparison_le_half`, `existsUnique_fixedPt_of_forall_Icc_le_half`,
  `existsUnique_fixedPt_and_tendsto_of_supComparison_le_half`.
* Section 4, Theorem 4.4: `existsUnique_fixedPt_of_memPhi`,
  `existsUnique_fixedPt_and_tendsto_of_memPhi`, `existsUnique_fixedPt_of_isContraction`.
* Section 4, Theorem 4.5: `existsUnique_fixedPt_of_extended_memPhi`,
  `existsUnique_fixedPt_and_tendsto_of_extended_memPhi`,
  `existsUnique_fixedPt_of_extended_memPhi_single`.
* Section 4, Theorem 4.6: `existsUnique_fixedPt_of_iterate_max_memPhi`,
  `existsUnique_fixedPt_of_uncondIterMaxDist_memPhi`,
  `existsUnique_fixedPt_and_tendsto_of_iterate_max_memPhi`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Function
open scoped NNReal Topology

namespace Papers.arxiv_2309_10429

/-! ### Left sequential continuity and fixed-point extraction helpers -/

section Helpers

variable {X : Type*}

private lemma eq_zero_of_le_apply {φ : ℝ≥0 → ℝ≥0} (hφ : IsComparisonFun φ) {r : ℝ≥0}
    (hr : r ≤ φ r) : r = 0 := by
  rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0) ≤ r) with h0 | hpos
  · exact h0.symm
  · exact absurd (hr.trans_lt (hφ.lt_self hpos)) (lt_irrefl r)

private lemma dist_eq_zero_of_le_comparison {d : X → X → ℝ} (hd : IsNonnegDist d)
    {φ : ℝ≥0 → ℝ≥0} (hφ : IsComparisonFun φ) {x y : X}
    (h : d x y ≤ (φ (Real.toNNReal (d x y)) : ℝ)) : d x y = 0 := by
  have hnn : Real.toNNReal (d x y) = 0 :=
    eq_zero_of_le_apply hφ (Real.toNNReal_le_iff_le_coe.mpr h)
  exact le_antisymm (Real.toNNReal_eq_zero.mp hnn) (isNonnegDist_iff.mp hd x y)

private lemma existsUnique_and_tendsto_of_conj {d : X → X → ℝ} {f : X → X}
    (h : (∃! y : X, IsFixedPt f y) ∧
      ∀ y : X, IsFixedPt f y → ∀ x : X,
        DConvergesTo d (picardIter f x) y ∧
          Tendsto (picardIter f x) atTop (@nhds X (dcTopology d) y)) :
    ∃! y : X, IsFixedPt f y ∧ ∀ x : X,
      DConvergesTo d (picardIter f x) y ∧
        Tendsto (picardIter f x) atTop (@nhds X (dcTopology d) y) := by
  rcases h with ⟨⟨y, hy, huniq⟩, hconv⟩
  exact ⟨y, ⟨hy, hconv y hy⟩, fun z hz ↦ huniq z hz.1⟩

private theorem existsUnique_fixedPt_of_leftCauchy_picardIter [Nonempty X]
    {d : X → X → ℝ} (hd : IsDCSSpace d) (hw3 : SatisfiesW3 d) {f : X → X}
    (hf_cont : IsLeftSeqContinuous d f)
    (hcauchy : ∀ x : X, IsLeftCauchy d (picardIter f x))
    (hfix_dist : ∀ y y' : X, IsFixedPt f y → IsFixedPt f y' → d y y' = 0) :
    (∃! y : X, IsFixedPt f y) ∧
      ∀ y : X, IsFixedPt f y → ∀ x : X,
        DConvergesTo d (picardIter f x) y ∧
          Tendsto (picardIter f x) atTop (@nhds X (dcTopology d) y) := by
  have huniq : ∀ y₁ y₂ : X, IsFixedPt f y₁ → IsFixedPt f y₂ → y₁ = y₂ := by
    intro y₁ y₂ hy₁ hy₂
    have hc₁ : DConvergesTo d (fun _ ↦ y₁) y₁ :=
      dConvergesTo_const (hfix_dist y₁ y₁ hy₁ hy₁)
    have hc₂ : DConvergesTo d (fun _ ↦ y₁) y₂ := by
      rw [dConvergesTo_iff]
      simp [hfix_dist y₁ y₂ hy₁ hy₂]
    exact satisfiesW3_iff.mp hw3 hc₁ hc₂
  have horbit : ∀ x : X, ∃ y : X, IsFixedPt f y ∧ DConvergesTo d (picardIter f x) y := by
    intro x
    obtain ⟨y, hy⟩ := hd.exists_dConvergesTo (hcauchy x)
    have hfy : DConvergesTo d (fun n ↦ f (picardIter f x n)) (f y) :=
      isLeftSeqContinuous_iff.mp hf_cont hy
    have hshift : DConvergesTo d (fun n ↦ f (picardIter f x n)) y := by
      have hs : DConvergesTo d (fun n ↦ picardIter f x (n + 1)) y := hy.shift 1
      simpa only [picardIter_succ] using hs
    exact ⟨y, satisfiesW3_iff.mp hw3 hfy hshift, hy⟩
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨y₀, hy₀_fix, _⟩ := horbit x₀
  refine ⟨⟨y₀, hy₀_fix, fun z hz ↦ huniq z y₀ hz hy₀_fix⟩, fun y hy x ↦ ?_⟩
  obtain ⟨yx, hyx_fix, hyx_conv⟩ := horbit x
  have heq : yx = y := huniq yx y hyx_fix hy
  rw [← heq]
  exact ⟨hyx_conv, tendsto_dcTopology_of_dConvergesTo hd.nonneg hyx_conv⟩

/-- Every $d$-nonexpansive self-map ($d(f(x), f(y)) \le d(x, y)$) on a nonnegative distance space
is left sequentially $d$-continuous. -/
theorem isLeftSeqContinuous_of_dist_le {d : X → X → ℝ} (hd : IsNonnegDist d) {f : X → X}
    (hle : ∀ x y : X, d (f x) (f y) ≤ d x y) :
    IsLeftSeqContinuous d f := by
  rw [isLeftSeqContinuous_iff]
  intro u x hu
  rw [dConvergesTo_iff] at hu ⊢
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun n ↦ isNonnegDist_iff.mp hd (f (u n)) (f x)) (fun n ↦ hle (u n) x)

/-- Every nonlinear contraction governed by a comparison function on a nonnegative distance space
satisfies $d(f(x), f(y)) \le d(x, y)$ and is therefore left sequentially $d$-continuous. -/
theorem isLeftSeqContinuous_of_isComparisonFun {d : X → X → ℝ} (hd : IsNonnegDist d) {f : X → X}
    {φ : ℝ≥0 → ℝ≥0} (hφ : IsComparisonFun φ)
    (hcontr : ∀ x y : X, d (f x) (f y) ≤ (φ (Real.toNNReal (d x y)) : ℝ)) :
    IsLeftSeqContinuous d f := by
  refine isLeftSeqContinuous_of_dist_le hd fun x y ↦ ?_
  calc
    d (f x) (f y) ≤ (φ (Real.toNNReal (d x y)) : ℝ) := hcontr x y
    _ ≤ (Real.toNNReal (d x y) : ℝ) := NNReal.coe_le_coe.mpr (hφ.le_self _)
    _ = d x y := Real.coe_toNNReal (d x y) (isNonnegDist_iff.mp hd x y)

end Helpers

/-! ### Small-scale supremum contraction fixed-point theorem -/

section SmallScaleLemma

variable {X : Type*}

/-- On a nonempty $d$-CS space satisfying `(W3)` and small-pair boundedness with parameters
$\delta, \eta > 0$ ($d(x, z) + d(y, z) < \delta \implies d(x, y) < \eta$), if $f : X \to X$
satisfies $d(f(x), f(y)) \le \varphi(d(x, y))$ for some $\varphi \in \Phi$ with
$\sup_{t \in [0, \eta]} \varphi(t) \le \delta / 2$, then $f$ has a unique fixed point and every
sequence of Picard iterates converges to it both in $d$ and in $\tau_d$. -/
theorem existsUnique_fixedPt_of_supComparison_le_half [Nonempty X]
    {d : X → X → ℝ} (hd : IsDCSSpace d) (hw3 : SatisfiesW3 d)
    {f : X → X} {φ : ℝ≥0 → ℝ≥0} (hφ : MemPhi φ)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (hjms_pair : ∀ x y z : X, d x z + d y z < δ → d x y < η)
    (hcontr : ∀ x y : X, d (f x) (f y) ≤ (φ (Real.toNNReal (d x y)) : ℝ))
    (hsup : supComparison φ (Real.toNNReal η) ≤ Real.toNNReal (δ / 2)) :
    (∃! y : X, IsFixedPt f y) ∧
      ∀ y : X, IsFixedPt f y → ∀ x : X,
        DConvergesTo d (picardIter f x) y ∧
          Tendsto (picardIter f x) atTop (@nhds X (dcTopology d) y) := by
  have hd0 : ∀ u v : X, 0 ≤ d u v := isNonnegDist_iff.mp hd.nonneg
  let ϕ : ℝ≥0 → ℝ≥0 := supComparison φ
  have hϕ_mono : Monotone ϕ := monotone_supComparison hφ.isComparisonFun
  have hcontr_ϕ : ∀ u v : X, d (f u) (f v) ≤ (ϕ (Real.toNNReal (d u v)) : ℝ) := fun u v ↦
    (hcontr u v).trans (NNReal.coe_le_coe.mpr (le_supComparison hφ.isComparisonFun _))
  have hiter_le : ∀ (n : ℕ) (u v : X),
      d (f^[n] u) (f^[n] v) ≤ (ϕ^[n] (Real.toNNReal (d u v)) : ℝ) :=
    iterate_dist_le_of_monotone hd0 hϕ_mono hcontr_ϕ
  have hϕ_eta : (ϕ (Real.toNNReal η) : ℝ) ≤ δ / 2 := by
    calc
      (ϕ (Real.toNNReal η) : ℝ) ≤ (Real.toNNReal (δ / 2) : ℝ) := NNReal.coe_le_coe.mpr hsup
      _ = δ / 2 := Real.coe_toNNReal (δ / 2) (half_pos hδ).le
  have hjms_symm : ∀ u v z : X, d u z + d v z < δ → d u v < η ∧ d v u < η :=
    fun u v z hsum ↦ ⟨hjms_pair u v z hsum, hjms_pair v u z (by linarith)⟩
  have hphi_zero : ∀ r : ℝ≥0, Tendsto (fun n ↦ (ϕ^[n] r : ℝ)) atTop (𝓝 0) := fun r ↦ by
    simpa using NNReal.tendsto_coe.mpr (tendsto_iterate_supComparison_zero hφ r)
  have hcauchy : ∀ x : X, IsLeftCauchy d (picardIter f x) := by
    intro x
    have hfwd_zero : Tendsto (fun n ↦ d (f^[n] x) (f^[n + 1] x)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (hphi_zero (Real.toNNReal (d x (f x)))) (fun n ↦ hd0 _ _) fun n ↦ ?_
      rw [Function.iterate_succ_apply f n x]
      exact hiter_le n x (f x)
    have hrev_zero : Tendsto (fun n ↦ d (f^[n + 1] x) (f^[n] x)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (hphi_zero (Real.toNNReal (d (f x) x))) (fun n ↦ hd0 _ _) fun n ↦ ?_
      rw [Function.iterate_succ_apply f n x]
      exact hiter_le n (f x) x
    have hμ : 0 < min (δ / 2) η := lt_min (half_pos hδ) hη
    have hev : ∀ᶠ n in atTop,
        d (f^[n] x) (f^[n + 1] x) < min (δ / 2) η ∧
          d (f^[n + 1] x) (f^[n] x) < min (δ / 2) η :=
      (hfwd_zero.eventually (gt_mem_nhds hμ)).and (hrev_zero.eventually (gt_mem_nhds hμ))
    obtain ⟨k, hk_fwd, hk_rev⟩ := hev.exists
    have hbound : ∀ m : ℕ,
        d (f^[k] x) (f^[k + (m + 1)] x) ≤ η ∧ d (f^[k + (m + 1)] x) (f^[k] x) ≤ η := by
      intro m
      induction m with
      | zero =>
        exact ⟨hk_fwd.le.trans (min_le_right _ _), hk_rev.le.trans (min_le_right _ _)⟩
      | succ m ih =>
        have h1 : d (f^[k] x) (f^[k + 1] x) < δ / 2 := hk_fwd.trans_le (min_le_left _ _)
        have h2 : d (f^[k + (m + 2)] x) (f^[k + 1] x) ≤ δ / 2 := by
          have hstep : f^[k + (m + 2)] x = f (f^[k + (m + 1)] x) := by
            rw [show k + (m + 2) = (k + (m + 1)) + 1 by omega, Function.iterate_succ_apply']
          rw [hstep, Function.iterate_succ_apply' f k x]
          have hnn_le : Real.toNNReal (d (f^[k + (m + 1)] x) (f^[k] x)) ≤ Real.toNNReal η :=
            (Real.toNNReal_le_toNNReal_iff hη.le).mpr ih.2
          calc
            d (f (f^[k + (m + 1)] x)) (f (f^[k] x))
              ≤ (ϕ (Real.toNNReal (d (f^[k + (m + 1)] x) (f^[k] x))) : ℝ) := hcontr_ϕ _ _
            _ ≤ (ϕ (Real.toNNReal η) : ℝ) := NNReal.coe_le_coe.mpr (hϕ_mono hnn_le)
            _ ≤ δ / 2 := hϕ_eta
        have hlt := hjms_symm (f^[k] x) (f^[k + (m + 2)] x) (f^[k + 1] x) (by linarith)
        exact ⟨hlt.1.le, hlt.2.le⟩
    rw [isLeftCauchy_iff]
    intro ε hε
    obtain ⟨P, hP⟩ :=
      eventually_atTop.mp ((hphi_zero (Real.toNNReal η)).eventually (gt_mem_nhds hε))
    refine ⟨k + P, fun n m hn hnm ↦ ?_⟩
    let p : ℕ := n - k
    let q : ℕ := m - n - 1
    have hpP : P ≤ p := by omega
    have hn_eq : n = p + k := by omega
    have hm_eq : m = p + (k + (q + 1)) := by omega
    rw [picardIter_apply, picardIter_apply, hn_eq, hm_eq,
      Function.iterate_add_apply, Function.iterate_add_apply]
    have hnn_q : Real.toNNReal (d (f^[k] x) (f^[k + (q + 1)] x)) ≤ Real.toNNReal η :=
      (Real.toNNReal_le_toNNReal_iff hη.le).mpr (hbound q).1
    calc
      d (f^[p] (f^[k] x)) (f^[p] (f^[k + (q + 1)] x))
        ≤ (ϕ^[p] (Real.toNNReal (d (f^[k] x) (f^[k + (q + 1)] x))) : ℝ) := hiter_le p _ _
      _ ≤ (ϕ^[p] (Real.toNNReal η) : ℝ) := NNReal.coe_le_coe.mpr (hϕ_mono.iterate p hnn_q)
      _ < ε := hP p hpP
  refine existsUnique_fixedPt_of_leftCauchy_picardIter hd hw3
    (isLeftSeqContinuous_of_isComparisonFun hd.nonneg hφ.isComparisonFun hcontr) hcauchy ?_
  intro y y' hy hy'
  apply dist_eq_zero_of_le_comparison hd.nonneg hφ.isComparisonFun
  calc
    d y y' = d (f y) (f y') := by rw [hy.eq, hy'.eq]
    _ ≤ (φ (Real.toNNReal (d y y')) : ℝ) := hcontr y y'

/-- Pointwise $[0, \eta]$ formulation of `existsUnique_fixedPt_of_supComparison_le_half`, assuming
$\varphi(t) \le \delta / 2$ directly for all $t \in [0, \eta]$. -/
theorem existsUnique_fixedPt_of_forall_Icc_le_half [Nonempty X]
    {d : X → X → ℝ} (hd : IsDCSSpace d) (hw3 : SatisfiesW3 d)
    {f : X → X} {φ : ℝ≥0 → ℝ≥0} (hφ : MemPhi φ)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (hjms_pair : ∀ x y z : X, d x z + d y z < δ → d x y < η)
    (hcontr : ∀ x y : X, d (f x) (f y) ≤ (φ (Real.toNNReal (d x y)) : ℝ))
    (hsup : ∀ t ∈ Icc (0 : ℝ≥0) (Real.toNNReal η), φ t ≤ Real.toNNReal (δ / 2)) :
    (∃! y : X, IsFixedPt f y) ∧
      ∀ y : X, IsFixedPt f y → ∀ x : X,
        DConvergesTo d (picardIter f x) y ∧
          Tendsto (picardIter f x) atTop (@nhds X (dcTopology d) y) :=
  existsUnique_fixedPt_of_supComparison_le_half hd hw3 hφ hδ hη hjms_pair hcontr
    ((supComparison_le_iff hφ.isComparisonFun).mpr fun t ht ↦ hsup t ⟨bot_le, ht⟩)

/-- Single-quantifier unique fixed-point and global Picard-convergence formulation of
`existsUnique_fixedPt_of_supComparison_le_half`. -/
theorem existsUnique_fixedPt_and_tendsto_of_supComparison_le_half [Nonempty X]
    {d : X → X → ℝ} (hd : IsDCSSpace d) (hw3 : SatisfiesW3 d)
    {f : X → X} {φ : ℝ≥0 → ℝ≥0} (hφ : MemPhi φ)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (hjms_pair : ∀ x y z : X, d x z + d y z < δ → d x y < η)
    (hcontr : ∀ x y : X, d (f x) (f y) ≤ (φ (Real.toNNReal (d x y)) : ℝ))
    (hsup : supComparison φ (Real.toNNReal η) ≤ Real.toNNReal (δ / 2)) :
    ∃! y : X, IsFixedPt f y ∧ ∀ x : X,
      DConvergesTo d (picardIter f x) y ∧
        Tendsto (picardIter f x) atTop (@nhds X (dcTopology d) y) :=
  existsUnique_and_tendsto_of_conj
    (existsUnique_fixedPt_of_supComparison_le_half hd hw3 hφ hδ hη hjms_pair hcontr hsup)

end SmallScaleLemma

/-! ### Nonlinear $\Phi$-contractions on $d$-CS spaces -/

section NonlinearPhiContraction

variable {X : Type*}

/-- Every nonlinear contraction $d(f(x), f(y)) \le \varphi(d(x, y))$ with $\varphi \in \Phi$ on a
nonempty $d$-CS space satisfying `(W3)` and `(JMS)` possesses a unique fixed point $y \in X$, and
for every $x \in X$ the sequence of Picard iterates $(f^n(x))$ converges to $y$ both in $d$ and in
the topology $\tau_d$. -/
theorem existsUnique_fixedPt_of_memPhi [Nonempty X]
    {d : X → X → ℝ} (hd : IsDCSSpace d) (hw3 : SatisfiesW3 d) (hjms : SatisfiesJMS d)
    {f : X → X} {φ : ℝ≥0 → ℝ≥0} (hφ : MemPhi φ)
    (hcontr : ∀ x y : X, d (f x) (f y) ≤ (φ (Real.toNNReal (d x y)) : ℝ)) :
    (∃! y : X, IsFixedPt f y) ∧
      ∀ y : X, IsFixedPt f y → ∀ x : X,
        DConvergesTo d (picardIter f x) y ∧
          Tendsto (picardIter f x) atTop (@nhds X (dcTopology d) y) := by
  obtain ⟨δ, hδ, η, hη, hjms_pair⟩ := (satisfiesJMS_iff_exists_lt hd.nonneg).mp hjms
  let ϕ : ℝ≥0 → ℝ≥0 := supComparison φ
  have hϕ_mono : Monotone ϕ := monotone_supComparison hφ.isComparisonFun
  have hϕ_mem : MemPhi ϕ := memPhi_supComparison hφ
  have hcontr_ϕ : ∀ x y : X, d (f x) (f y) ≤ (ϕ (Real.toNNReal (d x y)) : ℝ) := fun x y ↦
    (hcontr x y).trans (NNReal.coe_le_coe.mpr (le_supComparison hφ.isComparisonFun _))
  have hδ2_pos : (0 : ℝ≥0) < Real.toNNReal (δ / 2) := Real.toNNReal_pos.mpr (half_pos hδ)
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    ((tendsto_iterate_supComparison_zero hφ (Real.toNNReal η)).eventually (Iio_mem_nhds hδ2_pos))
  let j : ℕ := K + 1
  have hj : 0 < j := Nat.succ_pos K
  have hϕj_le : ϕ^[j] (Real.toNNReal η) ≤ Real.toNNReal (δ / 2) := (hK j (Nat.le_succ K)).le
  have hϕj_mem : MemPhi (ϕ^[j]) := hϕ_mem.iterate_of_monotone hϕ_mono hj
  have hcontr_j : ∀ x y : X, d (f^[j] x) (f^[j] y) ≤ ((ϕ^[j]) (Real.toNNReal (d x y)) : ℝ) :=
    iterate_dist_le_of_monotone (isNonnegDist_iff.mp hd.nonneg) hϕ_mono hcontr_ϕ j
  have hsup_j : supComparison (ϕ^[j]) (Real.toNNReal η) ≤ Real.toNNReal (δ / 2) :=
    (supComparison_le_iff hϕj_mem.isComparisonFun).mpr fun t ht ↦
      (hϕ_mono.iterate j ht).trans hϕj_le
  obtain ⟨huniq_j, hconv_j⟩ :=
    existsUnique_fixedPt_of_supComparison_le_half hd hw3 hϕj_mem hδ hη hjms_pair hcontr_j hsup_j
  refine ⟨existsUnique_fixedPt_of_iterate huniq_j, fun y hy x ↦ ?_⟩
  have hd_conv : DConvergesTo d (picardIter f x) y := by
    rw [dConvergesTo_iff]
    refine tendsto_comp_picardIter_of_forall_iterate (g := fun w ↦ d w y) hj (fun z ↦ ?_) x
    exact dConvergesTo_iff.mp (hconv_j y (hy.iterate j) z).1
  exact ⟨hd_conv, tendsto_dcTopology_of_dConvergesTo hd.nonneg hd_conv⟩

/-- Single-quantifier unique fixed-point and global Picard-convergence formulation of
`existsUnique_fixedPt_of_memPhi`. -/
theorem existsUnique_fixedPt_and_tendsto_of_memPhi [Nonempty X]
    {d : X → X → ℝ} (hd : IsDCSSpace d) (hw3 : SatisfiesW3 d) (hjms : SatisfiesJMS d)
    {f : X → X} {φ : ℝ≥0 → ℝ≥0} (hφ : MemPhi φ)
    (hcontr : ∀ x y : X, d (f x) (f y) ≤ (φ (Real.toNNReal (d x y)) : ℝ)) :
    ∃! y : X, IsFixedPt f y ∧ ∀ x : X,
      DConvergesTo d (picardIter f x) y ∧
        Tendsto (picardIter f x) atTop (@nhds X (dcTopology d) y) :=
  existsUnique_and_tendsto_of_conj (existsUnique_fixedPt_of_memPhi hd hw3 hjms hφ hcontr)

/-- Banach contraction corollary on $d$-CS spaces: every `IsContraction d f` on a nonempty $d$-CS
space satisfying `(W3)` and `(JMS)` has a unique fixed point to which all Picard orbits converge
in $d$ and in $\tau_d$. -/
theorem existsUnique_fixedPt_of_isContraction [Nonempty X]
    {d : X → X → ℝ} (hd : IsDCSSpace d) (hw3 : SatisfiesW3 d) (hjms : SatisfiesJMS d)
    {f : X → X} (hf : IsContraction d f) :
    (∃! y : X, IsFixedPt f y) ∧
      ∀ y : X, IsFixedPt f y → ∀ x : X,
        DConvergesTo d (picardIter f x) y ∧
          Tendsto (picardIter f x) atTop (@nhds X (dcTopology d) y) := by
  obtain ⟨α, hα0, hα1, hcontr⟩ := isContraction_iff.mp hf
  let αnn : ℝ≥0 := Real.toNNReal α
  have hα_lt : αnn < 1 := by
    rw [← Real.toNNReal_one]
    exact (Real.toNNReal_lt_toNNReal_iff_of_nonneg hα0).mpr hα1
  let φ : ℝ≥0 → ℝ≥0 := fun r ↦ αnn * r
  have hφ_comp : IsComparisonFun φ := by
    rw [isComparisonFun_iff]
    exact ⟨mul_zero αnn, fun r hr ↦ by simpa [φ] using mul_lt_mul_of_pos_right hα_lt hr⟩
  have hφ_mono : Monotone φ := fun _ _ h ↦ mul_le_mul_of_nonneg_left h bot_le
  have hφ_cont : Continuous φ := continuous_const.mul continuous_id
  have hφ_mem : MemPhi φ := by
    refine MemPhi.of_isComparisonFun hφ_comp
      (fun r hr ↦ (leftLimsup_le_of_monotone hφ_mono hr).trans_lt (hφ_comp.lt_self hr)) ?_
    intro s hs hlim
    rw [rightLimsup_eq_of_continuousWithinAt hφ_cont.continuousAt.continuousWithinAt] at hlim
    exact absurd hlim (hφ_comp.lt_self hs).ne
  refine existsUnique_fixedPt_of_memPhi hd hw3 hjms hφ_mem fun x y ↦ ?_
  have hdxy : 0 ≤ d x y := isNonnegDist_iff.mp hd.nonneg x y
  calc
    d (f x) (f y) ≤ α * d x y := hcontr x y
    _ = (φ (Real.toNNReal (d x y)) : ℝ) := by
      simp [φ, αnn, Real.coe_toNNReal α hα0, Real.coe_toNNReal (d x y) hdxy]

end NonlinearPhiContraction

/-! ### Extended nonlinear $\Phi$-contractions on $d$-CS spaces -/

section ExtendedPhiContraction

variable {X : Type*}

/-- Every left sequentially $d$-continuous extended nonlinear contraction satisfying
$d(f(x), f(y)) \le \max\{\varphi_1(d(x, y)), \varphi_2(d(x, f(x))), \varphi_3(d(y, f(y)))\}$ with
$\varphi_1, \varphi_2, \varphi_3 \in \Phi$ on a nonempty $d$-CS space with `(W3)` and `(JMS)`
possesses a unique fixed point $y \in X$, and for every $x \in X$ the sequence of Picard iterates
$(f^n(x))$ converges to $y$ both in $d$ and in the topology $\tau_d$. -/
theorem existsUnique_fixedPt_of_extended_memPhi [Nonempty X]
    {d : X → X → ℝ} (hd : IsDCSSpace d) (hw3 : SatisfiesW3 d) (hjms : SatisfiesJMS d)
    {f : X → X} (hf_cont : IsLeftSeqContinuous d f)
    {φ₁ φ₂ φ₃ : ℝ≥0 → ℝ≥0} (hφ₁ : MemPhi φ₁) (hφ₂ : MemPhi φ₂) (hφ₃ : MemPhi φ₃)
    (hcontr : ∀ x y : X, d (f x) (f y) ≤
      max (φ₁ (Real.toNNReal (d x y)) : ℝ)
        (max (φ₂ (Real.toNNReal (d x (f x))) : ℝ) (φ₃ (Real.toNNReal (d y (f y))) : ℝ))) :
    (∃! y : X, IsFixedPt f y) ∧
      ∀ y : X, IsFixedPt f y → ∀ x : X,
        DConvergesTo d (picardIter f x) y ∧
          Tendsto (picardIter f x) atTop (@nhds X (dcTopology d) y) := by
  have hd0 : ∀ u v : X, 0 ≤ d u v := isNonnegDist_iff.mp hd.nonneg
  obtain ⟨ϕ, hϕ_mono, hϕ_mem, hdom⟩ := exists_monotone_memPhi_le_three hφ₁ hφ₂ hφ₃
  have hϕ_comp : IsComparisonFun ϕ := hϕ_mem.isComparisonFun
  let nnDist : X → X → ℝ≥0 := fun u v ↦ Real.toNNReal (d u v)
  have hcontr_nn : ∀ u v : X, nnDist (f u) (f v) ≤
      max (ϕ (nnDist u v)) (max (ϕ (nnDist u (f u))) (ϕ (nnDist v (f v)))) := by
    intro u v
    refine Real.toNNReal_le_iff_le_coe.mpr ((hcontr u v).trans ?_)
    push_cast
    exact max_le_max (NNReal.coe_le_coe.mpr (hdom _).1)
      (max_le_max (NNReal.coe_le_coe.mpr (hdom _).2.1) (NNReal.coe_le_coe.mpr (hdom _).2.2))
  have hfwd_step : ∀ z : X, nnDist (f z) (f (f z)) ≤ ϕ (nnDist z (f z)) := by
    intro z
    have h := hϕ_comp.le_of_le_max_three_right (hcontr_nn z (f z))
    rwa [max_self] at h
  have hfwd_iter : ∀ (m : ℕ) (z : X), nnDist (f^[m] z) (f^[m + 1] z) ≤ ϕ^[m] (nnDist z (f z)) := by
    intro m
    induction m with
    | zero => intro z; simp
    | succ m ih =>
      intro z
      rw [Function.iterate_succ_apply' f (m + 1) z, Function.iterate_succ_apply' f m z,
        Function.iterate_succ_apply' ϕ m]
      refine (hfwd_step (f^[m] z)).trans (hϕ_mono ?_)
      rw [← Function.iterate_succ_apply' f m z]
      exact ih z
  let extMax : X → X → ℝ≥0 :=
    fun p q ↦ max (nnDist p q) (max (nnDist p (f p)) (nnDist q (f q)))
  have hm_step : ∀ (m : ℕ) (p q : X), nnDist (f^[m] p) (f^[m] q) ≤ ϕ^[m] (extMax p q) := by
    intro m
    induction m with
    | zero => intro p q; exact le_max_left _ _
    | succ m ih =>
      intro p q
      rw [Function.iterate_succ_apply' f m p, Function.iterate_succ_apply' f m q,
        Function.iterate_succ_apply' ϕ m]
      refine (hcontr_nn (f^[m] p) (f^[m] q)).trans (max_le (hϕ_mono (ih p q)) (max_le ?_ ?_))
      · have hp : nnDist (f^[m] p) (f (f^[m] p)) ≤ ϕ^[m] (extMax p q) := by
          rw [← Function.iterate_succ_apply' f m p]
          exact (hfwd_iter m p).trans
            (hϕ_mono.iterate m ((le_max_left _ _).trans (le_max_right _ _)))
        exact hϕ_mono hp
      · have hq : nnDist (f^[m] q) (f (f^[m] q)) ≤ ϕ^[m] (extMax p q) := by
          rw [← Function.iterate_succ_apply' f m q]
          exact (hfwd_iter m q).trans
            (hϕ_mono.iterate m ((le_max_right _ _).trans (le_max_right _ _)))
        exact hϕ_mono hq
  obtain ⟨δ, hδ, η, hη, hjms_max⟩ := (satisfiesJMS_iff_exists_max_lt hd.nonneg).mp hjms
  let ηnn : ℝ≥0 := Real.toNNReal η
  let δ2nn : ℝ≥0 := Real.toNNReal (δ / 2)
  have hηnn_pos : 0 < ηnn := Real.toNNReal_pos.mpr hη
  have hδ2nn_pos : 0 < δ2nn := Real.toNNReal_pos.mpr (half_pos hδ)
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    ((hϕ_mem.tendsto_iterate_zero ηnn).eventually (Iio_mem_nhds hδ2nn_pos))
  let j : ℕ := K + 1
  have hj : 0 < j := Nat.succ_pos K
  have hϕj_le : ϕ^[j] ηnn ≤ δ2nn := (hK j (Nat.le_succ K)).le
  have hcauchy : ∀ x : X, IsLeftCauchy d (picardIter f x) := by
    intro x
    have hshift_zero : ∀ s : ℕ,
        Tendsto (fun n ↦ nnDist (f^[n] x) (f^[n + s] x)) atTop (𝓝 0) ∧
          Tendsto (fun n ↦ nnDist (f^[n + s] x) (f^[n] x)) atTop (𝓝 0) := by
      intro s
      refine ⟨?_, ?_⟩
      · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (hϕ_mem.tendsto_iterate_zero (extMax x (f^[s] x))) (fun _ ↦ bot_le) fun n ↦ ?_
        rw [Function.iterate_add_apply f n s x]
        exact hm_step n x (f^[s] x)
      · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (hϕ_mem.tendsto_iterate_zero (extMax (f^[s] x) x)) (fun _ ↦ bot_le) fun n ↦ ?_
        rw [Function.iterate_add_apply f n s x]
        exact hm_step n (f^[s] x) x
    let μnn : ℝ≥0 := min δ2nn ηnn
    have hμnn_pos : 0 < μnn := lt_min hδ2nn_pos hηnn_pos
    have hfin : ∀ s : Fin (j + 1), ∀ᶠ n in atTop,
        nnDist (f^[n] x) (f^[n + s.1] x) < μnn ∧ nnDist (f^[n + s.1] x) (f^[n] x) < μnn :=
      fun s ↦ ((hshift_zero s.1).1.eventually (Iio_mem_nhds hμnn_pos)).and
        ((hshift_zero s.1).2.eventually (Iio_mem_nhds hμnn_pos))
    rw [← Filter.eventually_all, Filter.eventually_atTop] at hfin
    obtain ⟨k, hk⟩ := hfin
    have hadj_le : ∀ n ≥ k, nnDist (f^[n] x) (f (f^[n] x)) ≤ ηnn := by
      intro n hn
      rw [← Function.iterate_succ_apply' f n x]
      exact (hk n hn ⟨1, Nat.succ_lt_succ hj⟩).1.le.trans (min_le_right _ _)
    have hbound : ∀ r : ℕ,
        nnDist (f^[k] x) (f^[k + r] x) ≤ ηnn ∧ nnDist (f^[k + r] x) (f^[k] x) ≤ ηnn := by
      intro r
      induction r using Nat.strong_induction_on with
      | ind r ih =>
        rcases le_or_gt r j with hrj | hjr
        · have hr := hk k le_rfl ⟨r, Nat.lt_succ_of_le hrj⟩
          exact ⟨hr.1.le.trans (min_le_right _ _), hr.2.le.trans (min_le_right _ _)⟩
        · let m : ℕ := r - j
          have hm_lt : m < r := by omega
          have hr_eq : k + r = j + (k + m) := by omega
          have hj_eq : k + j = j + k := by omega
          have hext_le : extMax (f^[k + m] x) (f^[k] x) ≤ ηnn :=
            max_le (ih m hm_lt).2 (max_le (hadj_le (k + m) (Nat.le_add_right k m))
              (hadj_le k le_rfl))
          have h2_nn : nnDist (f^[k + r] x) (f^[k + j] x) ≤ δ2nn := by
            rw [hr_eq, hj_eq, Function.iterate_add_apply f j (k + m) x,
              Function.iterate_add_apply f j k x]
            exact (hm_step j (f^[k + m] x) (f^[k] x)).trans
              ((hϕ_mono.iterate j hext_le).trans hϕj_le)
          have h2 : d (f^[k + r] x) (f^[k + j] x) ≤ δ / 2 := by
            calc
              d (f^[k + r] x) (f^[k + j] x) = (nnDist (f^[k + r] x) (f^[k + j] x) : ℝ) :=
                (Real.coe_toNNReal _ (hd0 _ _)).symm
              _ ≤ (δ2nn : ℝ) := NNReal.coe_le_coe.mpr h2_nn
              _ = δ / 2 := Real.coe_toNNReal (δ / 2) (half_pos hδ).le
          have h1_nn : nnDist (f^[k] x) (f^[k + j] x) < δ2nn :=
            (hk k le_rfl ⟨j, Nat.lt_succ_self j⟩).1.trans_le (min_le_left _ _)
          have h1 : d (f^[k] x) (f^[k + j] x) < δ / 2 := by
            calc
              d (f^[k] x) (f^[k + j] x) = (nnDist (f^[k] x) (f^[k + j] x) : ℝ) :=
                (Real.coe_toNNReal _ (hd0 _ _)).symm
              _ < (δ2nn : ℝ) := NNReal.coe_lt_coe.mpr h1_nn
              _ = δ / 2 := Real.coe_toNNReal (δ / 2) (half_pos hδ).le
          have hmax := hjms_max (f^[k] x) (f^[k + r] x) (f^[k + j] x) (by linarith)
          exact ⟨(Real.toNNReal_le_toNNReal_iff hη.le).mpr ((le_max_left _ _).trans hmax.le),
            (Real.toNNReal_le_toNNReal_iff hη.le).mpr ((le_max_right _ _).trans hmax.le)⟩
    rw [isLeftCauchy_iff]
    intro ε hε
    have hphi_zero : Tendsto (fun p ↦ (ϕ^[p] ηnn : ℝ)) atTop (𝓝 0) := by
      simpa using NNReal.tendsto_coe.mpr (hϕ_mem.tendsto_iterate_zero ηnn)
    obtain ⟨P, hP⟩ := eventually_atTop.mp (hphi_zero.eventually (gt_mem_nhds hε))
    refine ⟨k + P, fun n m hn hnm ↦ ?_⟩
    let p : ℕ := n - k
    let q : ℕ := m - n
    have hpP : P ≤ p := by omega
    have hn_eq : n = p + k := by omega
    have hm_eq : m = p + (k + q) := by omega
    have hext_q : extMax (f^[k] x) (f^[k + q] x) ≤ ηnn :=
      max_le (hbound q).1 (max_le (hadj_le k le_rfl) (hadj_le (k + q) (Nat.le_add_right k q)))
    have hnn_pm : nnDist (f^[n] x) (f^[m] x) ≤ ϕ^[p] ηnn := by
      rw [hn_eq, hm_eq, Function.iterate_add_apply, Function.iterate_add_apply]
      exact (hm_step p (f^[k] x) (f^[k + q] x)).trans (hϕ_mono.iterate p hext_q)
    calc
      d (picardIter f x n) (picardIter f x m) = (nnDist (f^[n] x) (f^[m] x) : ℝ) :=
        (Real.coe_toNNReal _ (hd0 _ _)).symm
      _ ≤ (ϕ^[p] ηnn : ℝ) := NNReal.coe_le_coe.mpr hnn_pm
      _ < ε := hP p hpP
  refine existsUnique_fixedPt_of_leftCauchy_picardIter hd hw3 hf_cont hcauchy ?_
  intro y y' hy hy'
  have hself : ∀ z : X, IsFixedPt f z → d z z = 0 := by
    intro z hz
    apply dist_eq_zero_of_le_comparison hd.nonneg hϕ_comp
    have hzz : nnDist z z ≤ ϕ (nnDist z z) := by
      have hc := hcontr_nn z z
      simpa only [hz.eq, max_self] using hc
    calc
      d z z = (nnDist z z : ℝ) := (Real.coe_toNNReal _ (hd0 z z)).symm
      _ ≤ (ϕ (nnDist z z) : ℝ) := NNReal.coe_le_coe.mpr hzz
  apply dist_eq_zero_of_le_comparison hd.nonneg hϕ_comp
  have hy0 : nnDist y y = 0 := by simp [nnDist, hself y hy]
  have hy'0 : nnDist y' y' = 0 := by simp [nnDist, hself y' hy']
  have hyy' : nnDist y y' ≤ ϕ (nnDist y y') := by
    have hc := hcontr_nn y y'
    rw [hy.eq, hy'.eq, hy0, hy'0, hϕ_comp.map_zero, max_self, max_eq_left zero_le] at hc
    exact hc
  calc
    d y y' = (nnDist y y' : ℝ) := (Real.coe_toNNReal _ (hd0 y y')).symm
    _ ≤ (ϕ (nnDist y y') : ℝ) := NNReal.coe_le_coe.mpr hyy'

/-- Single-quantifier unique fixed-point and global Picard-convergence formulation of
`existsUnique_fixedPt_of_extended_memPhi`. -/
theorem existsUnique_fixedPt_and_tendsto_of_extended_memPhi [Nonempty X]
    {d : X → X → ℝ} (hd : IsDCSSpace d) (hw3 : SatisfiesW3 d) (hjms : SatisfiesJMS d)
    {f : X → X} (hf_cont : IsLeftSeqContinuous d f)
    {φ₁ φ₂ φ₃ : ℝ≥0 → ℝ≥0} (hφ₁ : MemPhi φ₁) (hφ₂ : MemPhi φ₂) (hφ₃ : MemPhi φ₃)
    (hcontr : ∀ x y : X, d (f x) (f y) ≤
      max (φ₁ (Real.toNNReal (d x y)) : ℝ)
        (max (φ₂ (Real.toNNReal (d x (f x))) : ℝ) (φ₃ (Real.toNNReal (d y (f y))) : ℝ))) :
    ∃! y : X, IsFixedPt f y ∧ ∀ x : X,
      DConvergesTo d (picardIter f x) y ∧
        Tendsto (picardIter f x) atTop (@nhds X (dcTopology d) y) :=
  existsUnique_and_tendsto_of_conj
    (existsUnique_fixedPt_of_extended_memPhi hd hw3 hjms hf_cont hφ₁ hφ₂ hφ₃ hcontr)

/-- Single-comparison-function specialization of `existsUnique_fixedPt_of_extended_memPhi` when a
single $\varphi \in \Phi$ governs all three terms $\max\{\varphi(d(x, y)), \varphi(d(x, f(x))),
\varphi(d(y, f(y)))\}$. -/
theorem existsUnique_fixedPt_of_extended_memPhi_single [Nonempty X]
    {d : X → X → ℝ} (hd : IsDCSSpace d) (hw3 : SatisfiesW3 d) (hjms : SatisfiesJMS d)
    {f : X → X} (hf_cont : IsLeftSeqContinuous d f)
    {φ : ℝ≥0 → ℝ≥0} (hφ : MemPhi φ)
    (hcontr : ∀ x y : X, d (f x) (f y) ≤
      max (φ (Real.toNNReal (d x y)) : ℝ)
        (max (φ (Real.toNNReal (d x (f x))) : ℝ) (φ (Real.toNNReal (d y (f y))) : ℝ))) :
    (∃! y : X, IsFixedPt f y) ∧
      ∀ y : X, IsFixedPt f y → ∀ x : X,
        DConvergesTo d (picardIter f x) y ∧
          Tendsto (picardIter f x) atTop (@nhds X (dcTopology d) y) :=
  existsUnique_fixedPt_of_extended_memPhi hd hw3 hjms hf_cont hφ hφ hφ hcontr

end ExtendedPhiContraction

/-! ### Iterated-maximum nonlinear $\Phi$-contractions on $d$-CS spaces -/

section IterateMaxContraction

variable {X : Type*}

/-- Marjanović-type iterated-maximum fixed-point theorem on $d$-CS spaces (formulated directly via
`uncondIterMaxDist`): if $f : X \to X$ is left sequentially $d$-continuous on a nonempty $d$-CS
space satisfying `(W3)` and `(JMS)`, $\varphi \in \Phi$, and
$d(f^{n+1}(x), f^{n+1}(y)) \le \varphi(\max_{0 \le i \le n} d(f^i(x), f^i(y)))$ for all
$x, y \in X$, then $f$ has a unique fixed point to which all Picard orbits converge in both $d$
and $\tau_d$. -/
theorem existsUnique_fixedPt_of_uncondIterMaxDist_memPhi [Nonempty X]
    {d : X → X → ℝ} (hd : IsDCSSpace d) (hw3 : SatisfiesW3 d) (hjms : SatisfiesJMS d)
    {f : X → X} (hf_cont : IsLeftSeqContinuous d f)
    {φ : ℝ≥0 → ℝ≥0} (hφ : MemPhi φ) {n : ℕ}
    (hcontr : ∀ x y : X,
      d (f^[n + 1] x) (f^[n + 1] y) ≤ (φ (Real.toNNReal (uncondIterMaxDist d f n x y)) : ℝ)) :
    (∃! y : X, IsFixedPt f y) ∧
      ∀ y : X, IsFixedPt f y → ∀ x : X,
        DConvergesTo d (picardIter f x) y ∧
          Tendsto (picardIter f x) atTop (@nhds X (dcTopology d) y) := by
  let dSharp : X → X → ℝ := uncondIterMaxDist d f n
  have hdSharp_dcs : IsDCSSpace dSharp := isDCSSpace_uncondIterMaxDist hd hf_cont n
  have hdSharp_w3 : SatisfiesW3 dSharp := satisfiesW3_uncondIterMaxDist hd.nonneg hw3 f n
  have hdSharp_jms : SatisfiesJMS dSharp := satisfiesJMS_uncondIterMaxDist hd.nonneg hjms f n
  let ϕ : ℝ≥0 → ℝ≥0 := supComparison φ
  have hϕ_mono : Monotone ϕ := monotone_supComparison hφ.isComparisonFun
  have hϕ_comp : IsComparisonFun ϕ := isComparisonFun_supComparison hφ
  have hϕ_mem : MemPhi ϕ := memPhi_supComparison hφ
  have hcontr_ϕ : ∀ u v : X,
      d (f^[n + 1] u) (f^[n + 1] v) ≤ (ϕ (Real.toNNReal (dSharp u v)) : ℝ) := fun u v ↦
    (hcontr u v).trans (NNReal.coe_le_coe.mpr (le_supComparison hφ.isComparisonFun _))
  have hdSharp_contr : ∀ x y : X,
      dSharp (f^[n + 1] x) (f^[n + 1] y) ≤ (ϕ (Real.toNNReal (dSharp x y)) : ℝ) := by
    intro x y
    let R : ℝ := (ϕ (Real.toNNReal (dSharp x y)) : ℝ)
    have hnn_xy : 0 ≤ dSharp x y := isNonnegDist_iff.mp hdSharp_dcs.nonneg x y
    have hR_le : R ≤ dSharp x y := by
      calc
        R ≤ (Real.toNNReal (dSharp x y) : ℝ) := NNReal.coe_le_coe.mpr (hϕ_comp.le_self _)
        _ = dSharp x y := Real.coe_toNNReal (dSharp x y) hnn_xy
    have hstep : ∀ i : ℕ, i ≤ n → d (f^[i] (f^[n + 1] x)) (f^[i] (f^[n + 1] y)) ≤ R := by
      intro i
      induction i using Nat.strong_induction_on with
      | ind i ih =>
        intro hi
        have hcomm : ∀ z : X, f^[i] (f^[n + 1] z) = f^[n + 1] (f^[i] z) := fun z ↦ by
          rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply]
        rw [hcomm x, hcomm y]
        have hsub : dSharp (f^[i] x) (f^[i] y) ≤ dSharp x y := by
          rw [uncondIterMaxDist_le_iff]
          intro j hj_le
          rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]
          rcases le_or_gt (j + i) n with hji | hji
          · exact iterate_le_uncondIterMaxDist f hji x y
          · let k : ℕ := j + i - (n + 1)
            have hk_lt : k < i := by omega
            have hk_le : k ≤ n := by omega
            have hji_eq : j + i = k + (n + 1) := by omega
            rw [hji_eq, Function.iterate_add_apply f k (n + 1) x,
              Function.iterate_add_apply f k (n + 1) y]
            exact (ih k hk_lt hk_le).trans hR_le
        have hnn_sub : Real.toNNReal (dSharp (f^[i] x) (f^[i] y)) ≤ Real.toNNReal (dSharp x y) :=
          (Real.toNNReal_le_toNNReal_iff hnn_xy).mpr hsub
        exact (hcontr_ϕ (f^[i] x) (f^[i] y)).trans (NNReal.coe_le_coe.mpr (hϕ_mono hnn_sub))
    exact uncondIterMaxDist_le_iff.mpr hstep
  obtain ⟨huniq_iter, hconv_iter⟩ :=
    existsUnique_fixedPt_of_memPhi hdSharp_dcs hdSharp_w3 hdSharp_jms hϕ_mem hdSharp_contr
  refine ⟨existsUnique_fixedPt_of_iterate huniq_iter, fun y hy x ↦ ?_⟩
  have hd_conv : DConvergesTo d (picardIter f x) y := by
    rw [dConvergesTo_iff]
    refine tendsto_comp_picardIter_of_forall_iterate (g := fun w ↦ d w y) (Nat.succ_pos n)
      (fun z ↦ ?_) x
    have hz_sharp : DConvergesTo dSharp (picardIter (f^[n + 1]) z) y :=
      (hconv_iter y (hy.iterate (n + 1)) z).1
    exact dConvergesTo_iff.mp (hz_sharp.mono_dist hd.nonneg (le_uncondIterMaxDist f n))
  exact ⟨hd_conv, tendsto_dcTopology_of_dConvergesTo hd.nonneg hd_conv⟩

/-- Marjanović-type iterated-maximum fixed-point theorem on $d$-CS spaces: if $f : X \to X$ is
left sequentially $d$-continuous on a nonempty $d$-CS space satisfying `(W3)` and `(JMS)`,
$\varphi \in \Phi$, and $d(f^{n+1}(x), f^{n+1}(y)) \le \varphi(\max_{0 \le i \le n}
d(f^i(x), f^i(y)))$ for all $x, y \in X$, then $f$ has a unique fixed point $y \in X$ and every
Picard-iterate sequence converges to $y$ both in $d$ and in $\tau_d$. -/
theorem existsUnique_fixedPt_of_iterate_max_memPhi [Nonempty X]
    {d : X → X → ℝ} (hd : IsDCSSpace d) (hw3 : SatisfiesW3 d) (hjms : SatisfiesJMS d)
    {f : X → X} (hf_cont : IsLeftSeqContinuous d f)
    {φ : ℝ≥0 → ℝ≥0} (hφ : MemPhi φ) {n : ℕ}
    (hcontr : ∀ x y : X,
      d (f^[n + 1] x) (f^[n + 1] y) ≤
        (φ (Real.toNNReal
          ((Finset.Iic n).sup' Finset.nonempty_Iic (fun i ↦ d (f^[i] x) (f^[i] y)))) : ℝ)) :
    (∃! y : X, IsFixedPt f y) ∧
      ∀ y : X, IsFixedPt f y → ∀ x : X,
        DConvergesTo d (picardIter f x) y ∧
          Tendsto (picardIter f x) atTop (@nhds X (dcTopology d) y) := by
  refine existsUnique_fixedPt_of_uncondIterMaxDist_memPhi (n := n) hd hw3 hjms hf_cont hφ
    fun x y ↦ ?_
  rw [uncondIterMaxDist_apply]
  exact hcontr x y

/-- Single-quantifier unique fixed-point and global Picard-convergence formulation of
`existsUnique_fixedPt_of_iterate_max_memPhi`. -/
theorem existsUnique_fixedPt_and_tendsto_of_iterate_max_memPhi [Nonempty X]
    {d : X → X → ℝ} (hd : IsDCSSpace d) (hw3 : SatisfiesW3 d) (hjms : SatisfiesJMS d)
    {f : X → X} (hf_cont : IsLeftSeqContinuous d f)
    {φ : ℝ≥0 → ℝ≥0} (hφ : MemPhi φ) {n : ℕ}
    (hcontr : ∀ x y : X,
      d (f^[n + 1] x) (f^[n + 1] y) ≤
        (φ (Real.toNNReal
          ((Finset.Iic n).sup' Finset.nonempty_Iic (fun i ↦ d (f^[i] x) (f^[i] y)))) : ℝ)) :
    ∃! y : X, IsFixedPt f y ∧ ∀ x : X,
      DConvergesTo d (picardIter f x) y ∧
        Tendsto (picardIter f x) atTop (@nhds X (dcTopology d) y) :=
  existsUnique_and_tendsto_of_conj
    (existsUnique_fixedPt_of_iterate_max_memPhi hd hw3 hjms hf_cont hφ hcontr)

end IterateMaxContraction

/-! ### Non-degenerate intended-domain witnesses -/

section IntendedDomainWitnesses

/-- Squared distance $d(x, y) = (x - y)^2$ on the unit interval $[0, 1]$, forming a complete
non-metric $b$-metric space with constant $s = 2$. -/
def unitIntervalSqDist (x y : Icc (0 : ℝ) 1) : ℝ :=
  BMetric.sqDist (x : ℝ) (y : ℝ)

/-- Definitional unfolding of `unitIntervalSqDist`. -/
theorem unitIntervalSqDist_def (x y : Icc (0 : ℝ) 1) :
    unitIntervalSqDist x y = BMetric.sqDist (x : ℝ) (y : ℝ) :=
  rfl

/-- Pointwise evaluation of `unitIntervalSqDist`. -/
@[simp, grind =]
theorem unitIntervalSqDist_apply (x y : Icc (0 : ℝ) 1) :
    unitIntervalSqDist x y = ((x : ℝ) - (y : ℝ)) ^ 2 :=
  rfl

/-- `unitIntervalSqDist` is a $b$-metric on $[0, 1]$ with constant $s = 2$. -/
theorem isBMetric_two_unitIntervalSqDist : BMetric.IsBMetric 2 unitIntervalSqDist := by
  rw [BMetric.isBMetric_iff]
  refine ⟨by norm_num, fun x y ↦ sq_nonneg _, fun x y ↦ ?_, fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · simp [Subtype.ext_iff, sub_eq_zero]
  · simp only [unitIntervalSqDist_apply]
    ring
  · exact BMetric.isBMetric_two_sqDist.triangle (x : ℝ) (y : ℝ) (z : ℝ)

/-- `unitIntervalSqDist` fails the metric triangle inequality `(A3)` on $[0, 1]$, witnessed by
$d(0, 1) = 1 > 1/4 + 1/4 = d(0, 1/2) + d(1/2, 1)$. -/
theorem not_satisfiesA3_unitIntervalSqDist : ¬ SatisfiesA3 unitIntervalSqDist := by
  intro ha3
  have h := satisfiesA3_iff.mp ha3 ⟨0, by norm_num⟩ ⟨1, by norm_num⟩ ⟨1 / 2, by norm_num⟩
  norm_num [unitIntervalSqDist_apply] at h

/-- `([0, 1], unitIntervalSqDist)` is complete as a $b$-metric space. -/
theorem isComplete_unitIntervalSqDist : BMetric.IsComplete unitIntervalSqDist := by
  rw [BMetric.isComplete_iff]
  intro u hu
  have hu_real : BMetric.IsCauchySeq BMetric.sqDist (fun n ↦ (u n : ℝ)) := by
    rw [BMetric.isCauchySeq_iff] at hu ⊢
    exact hu
  obtain ⟨l, hl⟩ := BMetric.isComplete_iff.mp BMetric.isComplete_sqDist (fun n ↦ (u n : ℝ)) hu_real
  have hl0 : 0 ≤ l := by
    by_contra! hneg
    obtain ⟨N, hN⟩ := (BMetric.isBMetric_two_sqDist.convergesTo_iff_eps.mp hl)
      (l ^ 2) (sq_pos_of_neg hneg)
    have hNN := hN N le_rfl
    have hge : 0 ≤ (u N : ℝ) := (u N).2.1
    rw [BMetric.sqDist_apply] at hNN
    nlinarith
  have hl1 : l ≤ 1 := by
    by_contra! hgt
    obtain ⟨N, hN⟩ := (BMetric.isBMetric_two_sqDist.convergesTo_iff_eps.mp hl)
      ((l - 1) ^ 2) (sq_pos_of_pos (sub_pos.mpr hgt))
    have hNN := hN N le_rfl
    have hle : (u N : ℝ) ≤ 1 := (u N).2.2
    rw [BMetric.sqDist_apply] at hNN
    nlinarith
  refine ⟨⟨l, hl0, hl1⟩, ?_⟩
  rw [BMetric.convergesTo_iff] at hl ⊢
  exact hl

/-- `([0, 1], unitIntervalSqDist)` is a $d$-CS space. -/
theorem isDCSSpace_unitIntervalSqDist : IsDCSSpace unitIntervalSqDist :=
  isDCSSpace_of_bMetric isBMetric_two_unitIntervalSqDist isComplete_unitIntervalSqDist

/-- `([0, 1], unitIntervalSqDist)` satisfies `(W3)`. -/
theorem satisfiesW3_unitIntervalSqDist : SatisfiesW3 unitIntervalSqDist :=
  satisfiesW3_of_bMetric isBMetric_two_unitIntervalSqDist

/-- `([0, 1], unitIntervalSqDist)` satisfies `(JMS)`. -/
theorem satisfiesJMS_unitIntervalSqDist : SatisfiesJMS unitIntervalSqDist :=
  satisfiesJMS_of_bMetric isBMetric_two_unitIntervalSqDist

/-- Halving map $f(x) = x / 2$ on $[0, 1]$. -/
noncomputable def unitIntervalHalfMap (x : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 :=
  ⟨(x : ℝ) / 2, ⟨by linarith [x.2.1], by linarith [x.2.2]⟩⟩

/-- Definitional unfolding of `unitIntervalHalfMap`. -/
theorem unitIntervalHalfMap_def (x : Icc (0 : ℝ) 1) :
    unitIntervalHalfMap x = ⟨(x : ℝ) / 2, ⟨by linarith [x.2.1], by linarith [x.2.2]⟩⟩ :=
  rfl

/-- Coercion evaluation of `unitIntervalHalfMap`. -/
@[simp, grind =]
theorem coe_unitIntervalHalfMap (x : Icc (0 : ℝ) 1) :
    (unitIntervalHalfMap x : ℝ) = (x : ℝ) / 2 :=
  rfl

private lemma truncatedHalfPhi_le_half (t : ℝ≥0) : truncatedHalfPhi t ≤ (1 / 2 : ℝ≥0) := by
  rcases le_or_gt t (1 / 2 : ℝ≥0) with ht | ht
  · rw [truncatedHalfPhi_of_le ht]
    exact (div_le_div_of_nonneg_right ht zero_le).trans (half_le_self bot_le)
  · rw [truncatedHalfPhi_of_lt ht]

/-- `truncatedHalfPhi` fails Boyd–Wong's strict right upper limit condition (`rightLimsup φ s < s`
for all `s > 0`), witnessed at `s = 1 / 2`. -/
theorem not_forall_rightLimsup_lt_truncatedHalfPhi :
    ¬ ∀ s > (0 : ℝ≥0), rightLimsup truncatedHalfPhi s < s := by
  intro h
  have hlt := h (1 / 2 : ℝ≥0) (by norm_num)
  rw [rightLimsup_truncatedHalfPhi_half] at hlt
  exact lt_irrefl _ hlt

private lemma quarter_le_coe_truncatedHalfPhi {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t / 4 ≤ (truncatedHalfPhi (Real.toNNReal t) : ℝ) := by
  let tnn : ℝ≥0 := Real.toNNReal t
  have hcoe : (tnn : ℝ) = t := Real.coe_toNNReal t ht0
  rcases le_or_gt tnn (1 / 2 : ℝ≥0) with hle | hgt
  · rw [truncatedHalfPhi_of_le hle, NNReal.coe_div, NNReal.coe_ofNat, hcoe]
    linarith
  · rw [truncatedHalfPhi_of_lt hgt]
    push_cast
    linarith

/-- On `([0, 1], unitIntervalSqDist)`, `unitIntervalHalfMap` satisfies the nonlinear contraction
inequality governed by the non-Boyd–Wong comparison function `truncatedHalfPhi ∈ Φ`, and the pair
`0, 1 ∈ [0, 1]` exercises the flat region `d(0, 1) = 1 > 1 / 2`. -/
theorem unitIntervalHalfMap_contraction_truncatedHalfPhi (x y : Icc (0 : ℝ) 1) :
    unitIntervalSqDist (unitIntervalHalfMap x) (unitIntervalHalfMap y) ≤
      (truncatedHalfPhi (Real.toNNReal (unitIntervalSqDist x y)) : ℝ) := by
  have ht0 : 0 ≤ unitIntervalSqDist x y := sq_nonneg _
  have ht1 : unitIntervalSqDist x y ≤ 1 := by
    rw [unitIntervalSqDist_apply]
    nlinarith [x.2.1, x.2.2, y.2.1, y.2.2]
  have hq : unitIntervalSqDist (unitIntervalHalfMap x) (unitIntervalHalfMap y) =
      unitIntervalSqDist x y / 4 := by
    simp only [unitIntervalSqDist_apply, coe_unitIntervalHalfMap]
    ring
  rw [hq]
  exact quarter_le_coe_truncatedHalfPhi ht0 ht1

/-- `unitIntervalHalfMap` is left sequentially `unitIntervalSqDist`-continuous. -/
theorem isLeftSeqContinuous_unitIntervalHalfMap :
    IsLeftSeqContinuous unitIntervalSqDist unitIntervalHalfMap :=
  isLeftSeqContinuous_of_isComparisonFun isDCSSpace_unitIntervalSqDist.nonneg
    isComparisonFun_truncatedHalfPhi unitIntervalHalfMap_contraction_truncatedHalfPhi

/-- For every `n : ℕ`, `unitIntervalHalfMap` satisfies the iterated-maximum contraction bound with
`truncatedHalfPhi`. -/
theorem unitIntervalHalfMap_iterate_max_contraction (n : ℕ) (x y : Icc (0 : ℝ) 1) :
    unitIntervalSqDist (unitIntervalHalfMap^[n + 1] x) (unitIntervalHalfMap^[n + 1] y) ≤
      (truncatedHalfPhi (Real.toNNReal
        ((Finset.Iic n).sup' Finset.nonempty_Iic
          (fun i ↦ unitIntervalSqDist (unitIntervalHalfMap^[i] x)
            (unitIntervalHalfMap^[i] y)))) : ℝ) := by
  have hd0 := isNonnegDist_iff.mp isDCSSpace_unitIntervalSqDist.nonneg
  have hiter := iterate_dist_le_of_monotone hd0 monotone_truncatedHalfPhi
    unitIntervalHalfMap_contraction_truncatedHalfPhi (n + 1) x y
  rw [Function.iterate_succ_apply' truncatedHalfPhi n] at hiter
  have hle1 : truncatedHalfPhi^[n] (Real.toNNReal (unitIntervalSqDist x y)) ≤
      Real.toNNReal (unitIntervalSqDist x y) :=
    isComparisonFun_truncatedHalfPhi.iterate_le_self n _
  have hmax_ge : unitIntervalSqDist x y ≤ uncondIterMaxDist unitIntervalSqDist
      unitIntervalHalfMap n x y :=
    le_uncondIterMaxDist unitIntervalHalfMap n x y
  have hmax_nn : 0 ≤ uncondIterMaxDist unitIntervalSqDist unitIntervalHalfMap n x y :=
    (hd0 x y).trans hmax_ge
  have hle2 : Real.toNNReal (unitIntervalSqDist x y) ≤
      Real.toNNReal (uncondIterMaxDist unitIntervalSqDist unitIntervalHalfMap n x y) :=
    (Real.toNNReal_le_toNNReal_iff hmax_nn).mpr hmax_ge
  rw [← uncondIterMaxDist_apply]
  exact hiter.trans (NNReal.coe_le_coe.mpr (monotone_truncatedHalfPhi (hle1.trans hle2)))

/-- Joint intended-domain witness on `([0, 1], unitIntervalSqDist)`: the space is a non-metric
$d$-CS space satisfying `(W3)` and `(JMS)`, `unitIntervalHalfMap` is non-constant,
`truncatedHalfPhi` is in `Φ` yet fails Boyd–Wong's condition while `(0, 1)` lies in its flat region
`(1/2, +∞)`, all four main theorem hypothesis sets hold simultaneously, and `0` is the unique fixed
point to which every Picard orbit converges in both `unitIntervalSqDist` and
`dcTopology unitIntervalSqDist`. -/
theorem unitIntervalHalfMap_unique_fixedPt_zero :
    IsDCSSpace unitIntervalSqDist ∧
      SatisfiesW3 unitIntervalSqDist ∧
      SatisfiesJMS unitIntervalSqDist ∧
      ¬ SatisfiesA3 unitIntervalSqDist ∧
      MemPhi truncatedHalfPhi ∧
      (¬ ∀ s > (0 : ℝ≥0), rightLimsup truncatedHalfPhi s < s) ∧
      unitIntervalHalfMap ⟨0, by norm_num⟩ ≠ unitIntervalHalfMap ⟨1, by norm_num⟩ ∧
      (1 / 2 : ℝ) < unitIntervalSqDist ⟨0, by norm_num⟩ ⟨1, by norm_num⟩ ∧
      supComparison truncatedHalfPhi (Real.toNNReal 2) ≤ Real.toNNReal ((1 : ℝ) / 2) ∧
      (∀ z : Icc (0 : ℝ) 1, IsFixedPt unitIntervalHalfMap z ↔ z = ⟨0, by norm_num⟩) ∧
      ∀ x : Icc (0 : ℝ) 1,
        DConvergesTo unitIntervalSqDist (picardIter unitIntervalHalfMap x) ⟨0, by norm_num⟩ ∧
          Tendsto (picardIter unitIntervalHalfMap x) atTop
            (@nhds _ (dcTopology unitIntervalSqDist) ⟨0, by norm_num⟩) := by
  have hne : unitIntervalHalfMap ⟨0, by norm_num⟩ ≠ unitIntervalHalfMap ⟨1, by norm_num⟩ := by
    intro h
    have hc : ((unitIntervalHalfMap ⟨0, by norm_num⟩ : Icc (0 : ℝ) 1) : ℝ) =
        (unitIntervalHalfMap ⟨1, by norm_num⟩ : ℝ) := congrArg Subtype.val h
    norm_num [coe_unitIntervalHalfMap] at hc
  have hgt_half : (1 / 2 : ℝ) < unitIntervalSqDist ⟨0, by norm_num⟩ ⟨1, by norm_num⟩ := by
    norm_num [unitIntervalSqDist_apply]
  have hsup : supComparison truncatedHalfPhi (Real.toNNReal 2) ≤ Real.toNNReal ((1 : ℝ) / 2) := by
    rw [supComparison_le_iff isComparisonFun_truncatedHalfPhi]
    intro u _
    have hcoe : (Real.toNNReal ((1 : ℝ) / 2)) = (1 / 2 : ℝ≥0) := by
      ext
      simp
    rw [hcoe]
    exact truncatedHalfPhi_le_half u
  have hzero_fix : IsFixedPt unitIntervalHalfMap ⟨0, by norm_num⟩ := by
    ext
    norm_num [coe_unitIntervalHalfMap]
  have : Nonempty (Icc (0 : ℝ) 1) := ⟨⟨0, by norm_num⟩⟩
  obtain ⟨⟨y, _, huniq⟩, hconv⟩ := existsUnique_fixedPt_of_memPhi
    isDCSSpace_unitIntervalSqDist satisfiesW3_unitIntervalSqDist satisfiesJMS_unitIntervalSqDist
    memPhi_truncatedHalfPhi unitIntervalHalfMap_contraction_truncatedHalfPhi
  have hy0 : y = ⟨0, by norm_num⟩ := (huniq ⟨0, by norm_num⟩ hzero_fix).symm
  subst hy0
  exact ⟨isDCSSpace_unitIntervalSqDist, satisfiesW3_unitIntervalSqDist,
    satisfiesJMS_unitIntervalSqDist, not_satisfiesA3_unitIntervalSqDist, memPhi_truncatedHalfPhi,
    not_forall_rightLimsup_lt_truncatedHalfPhi, hne, hgt_half, hsup,
    fun z ↦ ⟨fun hz ↦ huniq z hz, fun hz ↦ hz ▸ hzero_fix⟩, hconv _ hzero_fix⟩

/-- Clamped halving map $g(x) = \min(\max(0, x / 2), 1 / 2)$ on the unbounded space $\mathbb{R}$.
-/
noncomputable def clampedHalfMap (x : ℝ) : ℝ :=
  min (max 0 (x / 2)) (1 / 2)

/-- Definitional unfolding of `clampedHalfMap`. -/
theorem clampedHalfMap_def (x : ℝ) :
    clampedHalfMap x = min (max 0 (x / 2)) (1 / 2) :=
  rfl

/-- Pointwise evaluation of `clampedHalfMap`. -/
@[simp, grind =]
theorem clampedHalfMap_apply (x : ℝ) :
    clampedHalfMap x = min (max 0 (x / 2)) (1 / 2) :=
  rfl

/-- `(ℝ, BMetric.sqDist)` is an unbounded $d$-CS space satisfying `(W3)` and `(JMS)` while failing
`(A3)`. -/
theorem isDCSSpace_sqDist :
    IsDCSSpace BMetric.sqDist ∧
      SatisfiesW3 BMetric.sqDist ∧
      SatisfiesJMS BMetric.sqDist ∧
      ¬ SatisfiesA3 BMetric.sqDist ∧
      ∀ M : ℝ, ∃ x y : ℝ, M < BMetric.sqDist x y := by
  refine ⟨isDCSSpace_of_bMetric BMetric.isBMetric_two_sqDist BMetric.isComplete_sqDist,
    satisfiesW3_of_bMetric BMetric.isBMetric_two_sqDist,
    satisfiesJMS_of_bMetric BMetric.isBMetric_two_sqDist, ?_, fun M ↦ ?_⟩
  · intro ha3
    have h := satisfiesA3_iff.mp ha3 0 2 1
    norm_num [BMetric.sqDist_apply] at h
  · refine ⟨max M 0 + 1, 0, ?_⟩
    rw [BMetric.sqDist_apply]
    have h0 : 0 ≤ max M 0 := le_max_right M 0
    have hM : M ≤ max M 0 := le_max_left M 0
    nlinarith

private lemma clampedHalfMap_sub_le (x y : ℝ) :
    clampedHalfMap x - clampedHalfMap y ≤ |x - y| / 2 := by
  have hy0 : 0 ≤ clampedHalfMap y := le_min (le_max_left 0 (y / 2)) (by norm_num)
  have habs0 : 0 ≤ |x - y| := abs_nonneg (x - y)
  by_cases hx : x / 2 ≤ 0
  · have hx0 : clampedHalfMap x ≤ 0 := (min_le_left _ _).trans_eq (max_eq_left hx)
    linarith
  · have hx_le : clampedHalfMap x ≤ x / 2 :=
      (min_le_left _ _).trans_eq (max_eq_right (le_of_not_ge hx))
    have hx_half : clampedHalfMap x ≤ 1 / 2 := min_le_right _ _
    by_cases hy : 1 / 2 ≤ max 0 (y / 2)
    · have hy_eq : clampedHalfMap y = 1 / 2 := min_eq_right hy
      linarith
    · have hy_ge : y / 2 ≤ clampedHalfMap y :=
        (le_max_right 0 (y / 2)).trans_eq (min_eq_left (le_of_not_ge hy)).symm
      have hxy : x - y ≤ |x - y| := le_abs_self (x - y)
      linarith

/-- On the unbounded non-metric $d$-CS space `(ℝ, BMetric.sqDist)`, `clampedHalfMap` satisfies the
nonlinear contraction bound governed by `truncatedHalfPhi`. -/
theorem clampedHalfMap_contraction_truncatedHalfPhi (x y : ℝ) :
    BMetric.sqDist (clampedHalfMap x) (clampedHalfMap y) ≤
      (truncatedHalfPhi (Real.toNNReal (BMetric.sqDist x y)) : ℝ) := by
  have h1 : clampedHalfMap x - clampedHalfMap y ≤ |x - y| / 2 := clampedHalfMap_sub_le x y
  have h2 : clampedHalfMap y - clampedHalfMap x ≤ |x - y| / 2 := by
    simpa only [abs_sub_comm] using clampedHalfMap_sub_le y x
  have hsq_quarter : (clampedHalfMap x - clampedHalfMap y) ^ 2 ≤ (x - y) ^ 2 / 4 := by
    have habs_le : |clampedHalfMap x - clampedHalfMap y| ≤ |x - y| / 2 :=
      abs_le.mpr ⟨by linarith, h1⟩
    have hsq := mul_self_le_mul_self (abs_nonneg _) habs_le
    nlinarith [sq_abs (clampedHalfMap x - clampedHalfMap y), sq_abs (x - y)]
  have hx0 : 0 ≤ clampedHalfMap x := le_min (le_max_left 0 (x / 2)) (by norm_num)
  have hx1 : clampedHalfMap x ≤ 1 / 2 := min_le_right _ _
  have hy0 : 0 ≤ clampedHalfMap y := le_min (le_max_left 0 (y / 2)) (by norm_num)
  have hy1 : clampedHalfMap y ≤ 1 / 2 := min_le_right _ _
  have hsq_bound : (clampedHalfMap x - clampedHalfMap y) ^ 2 ≤ 1 / 4 := by nlinarith
  let t : ℝ := BMetric.sqDist x y
  have ht0 : 0 ≤ t := sq_nonneg (x - y)
  let tnn : ℝ≥0 := Real.toNNReal t
  have hcoe : (tnn : ℝ) = t := Real.coe_toNNReal t ht0
  rcases le_or_gt tnn (1 / 2 : ℝ≥0) with hle | hgt
  · rw [BMetric.sqDist_apply, truncatedHalfPhi_of_le hle, NNReal.coe_div, NNReal.coe_ofNat, hcoe]
    change (clampedHalfMap x - clampedHalfMap y) ^ 2 ≤ (x - y) ^ 2 / 2
    linarith [sq_nonneg (x - y)]
  · rw [BMetric.sqDist_apply, truncatedHalfPhi_of_lt hgt]
    push_cast
    linarith

/-- Joint unbounded non-metric intended-domain witness on `(ℝ, BMetric.sqDist)`: simultaneously
unbounded (violating Browder's boundedness hypothesis), non-metric (violating `(A3)`), and governed
by `truncatedHalfPhi ∈ Φ` (violating Boyd–Wong's condition), yet `clampedHalfMap` satisfies all
hypotheses of `existsUnique_fixedPt_of_memPhi`, `existsUnique_fixedPt_of_extended_memPhi`, and
`existsUnique_fixedPt_of_iterate_max_memPhi` with unique fixed point `0`. -/
theorem intendedDomain_unbounded_nonmetric_witness :
    IsDCSSpace BMetric.sqDist ∧
      SatisfiesW3 BMetric.sqDist ∧
      SatisfiesJMS BMetric.sqDist ∧
      ¬ SatisfiesA3 BMetric.sqDist ∧
      (∀ M : ℝ, ∃ x y : ℝ, M < BMetric.sqDist x y) ∧
      IsLeftSeqContinuous BMetric.sqDist clampedHalfMap ∧
      clampedHalfMap 0 ≠ clampedHalfMap 1 ∧
      (∀ z : ℝ, IsFixedPt clampedHalfMap z ↔ z = 0) ∧
      ∀ x : ℝ,
        DConvergesTo BMetric.sqDist (picardIter clampedHalfMap x) 0 ∧
          Tendsto (picardIter clampedHalfMap x) atTop (@nhds ℝ (dcTopology BMetric.sqDist) 0) := by
  obtain ⟨hdcs, hw3, hjms, hna3, hunb⟩ := isDCSSpace_sqDist
  have hcont : IsLeftSeqContinuous BMetric.sqDist clampedHalfMap :=
    isLeftSeqContinuous_of_isComparisonFun hdcs.nonneg isComparisonFun_truncatedHalfPhi
      clampedHalfMap_contraction_truncatedHalfPhi
  have hne : clampedHalfMap 0 ≠ clampedHalfMap 1 := by norm_num [clampedHalfMap_apply]
  have hfix0 : IsFixedPt clampedHalfMap 0 := by
    change clampedHalfMap 0 = 0
    norm_num [clampedHalfMap_apply]
  obtain ⟨⟨y, _, huniq⟩, hconv⟩ := existsUnique_fixedPt_of_memPhi hdcs hw3 hjms
    memPhi_truncatedHalfPhi clampedHalfMap_contraction_truncatedHalfPhi
  have hy0 : y = 0 := (huniq 0 hfix0).symm
  subst hy0
  exact ⟨hdcs, hw3, hjms, hna3, hunb, hcont, hne,
    fun z ↦ ⟨fun hz ↦ huniq z hz, fun hz ↦ hz ▸ hfix0⟩, hconv 0 hfix0⟩

end IntendedDomainWitnesses

end Papers.arxiv_2309_10429
