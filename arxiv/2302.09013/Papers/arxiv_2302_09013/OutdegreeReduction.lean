module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Chen, Cassandra Marcussen, "Uniformity
   Testing over Hypergrids with Subcube Conditioning", arXiv:2302.09013 (v1),
   https://arxiv.org/abs/2302.09013. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09013.GraphOrientation
public import Papers.arxiv_2302_09013.RobustPisier

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities

/-!
# Bernstein-Type Gradient Bound and Outdegree Reduction

Formalization of Section 4.1 (`main.tex:858-972`) of Xi Chen and Cassandra Marcussen,
*"Uniformity Testing over Hypergrids with Subcube Conditioning"* (`arXiv:2302.09013v1`),
connecting total variation distance from uniform to expected square-root outdegrees of the uneven
and scale digraphs:

- **Centered density and directional gradient norms**: `centeredDensity`, `dirGradNormSq`, and
  `relGradNormSq`.
- **Bernstein-type gradient bound**: `bernstein_bound` and `bernstein_bound_expectPMF`
  (`\label{bernstein_bound}`, `main.tex:865-868, 919-923`), derived from
  `extended_robust_pisier` via Jensen's inequality and Parseval's identity.
- **Outdegree reduction**: `outDegree_le_of_adj_hypergrid`, `one_lt_two_mul_log`, and `lemma3_6`
  (`\label{Lemma3.6}`, `main.tex:955-972`).

## Main declarations

- `Papers.arxiv_2302_09013.centeredDensity`, `Papers.arxiv_2302_09013.dirGradNormSq`,
  `Papers.arxiv_2302_09013.relGradNormSq`
- `Papers.arxiv_2302_09013.bernstein_bound`,
  `Papers.arxiv_2302_09013.bernstein_bound_expectPMF`
- `Papers.arxiv_2302_09013.outDegree_le_of_adj_hypergrid`,
  `Papers.arxiv_2302_09013.one_lt_two_mul_log`, `Papers.arxiv_2302_09013.lemma3_6`

## Source correspondence

- `\label{bernstein_bound}` (`main.tex:865-868, 919-923`): `bernstein_bound`,
  `bernstein_bound_expectPMF`
- `\label{Lemma3.6}` (`main.tex:955-972`): `lemma3_6`

## Formalization Notes

None in this module; the logarithmic factors in `bernstein_bound` and `lemma3_6` use explicit
constants and `Real.log (· + 2)` or `2 ≤ ·` guards so the bounds hold without asymptotic
`O(·)` ambiguity.
-/

public section

namespace Papers.arxiv_2302_09013

open Finset ProbabilityTheory
open scoped BigOperators

/-! ### 1. Centered density, gradient norms, and Bernstein-type bound -/

section BernsteinAndLemma36

private lemma expectUniformC_stdAddChar_mul {L : ℕ} [NeZero L] (k : ZMod L) :
    expectUniformC (fun a : ZMod L ↦ ZMod.stdAddChar (k * a)) = if k = 0 then 1 else 0 := by
  have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  rw [expectUniformC_def, sum_stdAddChar_mul, ZMod.card]
  split_ifs
  · exact inv_mul_cancel₀ hL
  · simp

/-- Centered density function $f(x) = |\mathbb{Z}_K| \cdot \ell(x) - 1$ (`main.tex:860`). -/
noncomputable def centeredDensity {ι_K : Type*} [Fintype ι_K] [DecidableEq ι_K] {K : ι_K → ℕ}
    [∀ i, NeZero (K i)] (ℓ : PMF (Hypergrid K)) (x : Hypergrid K) : ℝ :=
  (Fintype.card (Hypergrid K) : ℝ) * ℓ.toProbDist x - 1

lemma centeredDensity_def {ι_K : Type*} [Fintype ι_K] [DecidableEq ι_K] {K : ι_K → ℕ}
    [∀ i, NeZero (K i)] (ℓ : PMF (Hypergrid K)) (x : Hypergrid K) :
    centeredDensity ℓ x = (Fintype.card (Hypergrid K) : ℝ) * ℓ.toProbDist x - 1 := by rfl

lemma expectPMF_centeredDensity {ι_K : Type*} [Fintype ι_K] [DecidableEq ι_K] {K : ι_K → ℕ}
    [∀ i, NeZero (K i)] (ℓ : PMF (Hypergrid K)) :
    expectPMF (uniformPMF (Hypergrid K)) (centeredDensity ℓ) = 0 := by
  have hcard : (Fintype.card (Hypergrid K) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [expectPMF_def]
  simp_rw [toProbDist_uniformPMF, centeredDensity_def]
  calc ∑ x : Hypergrid K, (Fintype.card (Hypergrid K) : ℝ)⁻¹ *
          ((Fintype.card (Hypergrid K) : ℝ) * ℓ.toProbDist x - 1)
      = ∑ x : Hypergrid K, (ℓ.toProbDist x - (Fintype.card (Hypergrid K) : ℝ)⁻¹) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          field_simp [hcard]
    _ = (∑ x : Hypergrid K, ℓ.toProbDist x) -
          ∑ _x : Hypergrid K, (Fintype.card (Hypergrid K) : ℝ)⁻¹ := by
          rw [Finset.sum_sub_distrib]
    _ = 1 - (Fintype.card (Hypergrid K) : ℝ) * (Fintype.card (Hypergrid K) : ℝ)⁻¹ := by
          rw [ℓ.isProbDist_toProbDist.sum_eq_one, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul]
    _ = 0 := by rw [mul_inv_cancel₀ hcard, sub_self]

lemma expectUniformC_centeredDensity {ι_K : Type*} [Fintype ι_K] [DecidableEq ι_K] {K : ι_K → ℕ}
    [∀ i, NeZero (K i)] (ℓ : PMF (Hypergrid K)) :
    expectUniformC (fun x ↦ (centeredDensity ℓ x : ℂ)) = 0 := by
  rw [expectUniformC_ofReal, expectPMF_centeredDensity, Complex.ofReal_zero]

lemma lpNormUniform_one_centeredDensity {ι_K : Type*} [Fintype ι_K] [DecidableEq ι_K]
    {K : ι_K → ℕ} [∀ i, NeZero (K i)] (ℓ : PMF (Hypergrid K)) :
    lpNormUniform 1 (fun x ↦ (centeredDensity ℓ x : ℂ)) = 2 * tvDistUniform ℓ := by
  have hcard : (Fintype.card (Hypergrid K) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcard_pos : (0 : ℝ) < Fintype.card (Hypergrid K) :=
    Nat.cast_pos.mpr Fintype.card_pos
  rw [lpNormUniform_one, expectPMF_def, tvDistUniform_def, tvDistPMF_def]
  simp_rw [Complex.norm_real, Real.norm_eq_abs, toProbDist_uniformPMF, centeredDensity_def]
  have hterm (x : Hypergrid K) :
      (Fintype.card (Hypergrid K) : ℝ)⁻¹ *
          |(Fintype.card (Hypergrid K) : ℝ) * ℓ.toProbDist x - 1| =
        |ℓ.toProbDist x - (Fintype.card (Hypergrid K) : ℝ)⁻¹| := by
    calc (Fintype.card (Hypergrid K) : ℝ)⁻¹ *
            |(Fintype.card (Hypergrid K) : ℝ) * ℓ.toProbDist x - 1|
        = |(Fintype.card (Hypergrid K) : ℝ)⁻¹| *
            |(Fintype.card (Hypergrid K) : ℝ) * ℓ.toProbDist x - 1| := by
          rw [abs_of_pos (inv_pos.mpr hcard_pos)]
      _ = |(Fintype.card (Hypergrid K) : ℝ)⁻¹ *
            ((Fintype.card (Hypergrid K) : ℝ) * ℓ.toProbDist x - 1)| := (abs_mul _ _).symm
      _ = |ℓ.toProbDist x - (Fintype.card (Hypergrid K) : ℝ)⁻¹| := by
          congr 1
          field_simp [hcard]
  simp_rw [hterm]
  ring

/-- Sum of squared directional Laplacians over all outgoing arcs of a digraph `D` at `x`,
$\sum_{i} \sum_{b : D.\mathrm{Adj}\; x\; x^{(i) \to b}} (L_i^b f(x))^2$ (`main.tex:867`). -/
noncomputable def dirGradNormSq {ι_K : Type*} [Fintype ι_K] [DecidableEq ι_K] {K : ι_K → ℕ}
    [∀ i, NeZero (K i)] (D : Digraph (Hypergrid K)) (f : Hypergrid K → ℝ)
    (x : Hypergrid K) : ℝ := by
  classical
  exact ∑ i : ι_K, ∑ b ∈ univ.filter (fun b : ZMod (K i) ↦ D.Adj x (coordUpdate x i b)),
    (coordLaplacianDirReal i b f x) ^ 2

lemma dirGradNormSq_eq_sum {ι_K : Type*} [Fintype ι_K] [DecidableEq ι_K] {K : ι_K → ℕ}
    [∀ i, NeZero (K i)] (D : Digraph (Hypergrid K)) [DecidableRel D.Adj]
    (f : Hypergrid K → ℝ) (x : Hypergrid K) :
    dirGradNormSq D f x =
      ∑ i : ι_K, ∑ b ∈ univ.filter (fun b : ZMod (K i) ↦ D.Adj x (coordUpdate x i b)),
        (coordLaplacianDirReal i b f x) ^ 2 := by
  rw [dirGradNormSq]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext b
  simp

/-- Sum of squared relative probability differences over outgoing arcs of `D` at `x`,
$\sum_{i} \sum_{b : D.\mathrm{Adj}\; x\; x^{(i) \to b}} ((\ell(x) - \ell(x^{(i) \to b})) /
\ell(x))^2$ (`main.tex:929`). -/
noncomputable def relGradNormSq {ι_K : Type*} [Fintype ι_K] [DecidableEq ι_K] {K : ι_K → ℕ}
    [∀ i, NeZero (K i)] (D : Digraph (Hypergrid K)) (ℓ : PMF (Hypergrid K))
    (x : Hypergrid K) : ℝ := by
  classical
  exact ∑ i : ι_K, ∑ b ∈ univ.filter (fun b : ZMod (K i) ↦ D.Adj x (coordUpdate x i b)),
    ((ℓ.toProbDist x - ℓ.toProbDist (coordUpdate x i b)) / ℓ.toProbDist x) ^ 2

lemma relGradNormSq_eq_sum {ι_K : Type*} [Fintype ι_K] [DecidableEq ι_K] {K : ι_K → ℕ}
    [∀ i, NeZero (K i)] (D : Digraph (Hypergrid K)) [DecidableRel D.Adj]
    (ℓ : PMF (Hypergrid K)) (x : Hypergrid K) :
    relGradNormSq D ℓ x =
      ∑ i : ι_K, ∑ b ∈ univ.filter (fun b : ZMod (K i) ↦ D.Adj x (coordUpdate x i b)),
        ((ℓ.toProbDist x - ℓ.toProbDist (coordUpdate x i b)) / ℓ.toProbDist x) ^ 2 := by
  rw [relGradNormSq]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext b
  simp

lemma dirGradNormSq_nonneg {ι_K : Type*} [Fintype ι_K] [DecidableEq ι_K] {K : ι_K → ℕ}
    [∀ i, NeZero (K i)] (D : Digraph (Hypergrid K)) (f : Hypergrid K → ℝ)
    (x : Hypergrid K) : 0 ≤ dirGradNormSq D f x := by
  rw [dirGradNormSq]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

lemma relGradNormSq_nonneg {ι_K : Type*} [Fintype ι_K] [DecidableEq ι_K] {K : ι_K → ℕ}
    [∀ i, NeZero (K i)] (D : Digraph (Hypergrid K)) (ℓ : PMF (Hypergrid K))
    (x : Hypergrid K) : 0 ≤ relGradNormSq D ℓ x := by
  rw [relGradNormSq]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

lemma dirGradNormSq_fullOrientation_eq_nonZeroDigraph {ι_K : Type*} [Fintype ι_K]
    [DecidableEq ι_K] {K : ι_K → ℕ} [∀ i, NeZero (K i)] (m_max : ℕ) (ℓ : PMF (Hypergrid K))
    (x : Hypergrid K) :
    dirGradNormSq (fullOrientation m_max ℓ) (centeredDensity ℓ) x =
      dirGradNormSq (nonZeroDigraph m_max ℓ) (centeredDensity ℓ) x := by
  classical
  rw [dirGradNormSq_eq_sum, dirGradNormSq_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Finset.sum_filter]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [fullOrientation_adj_iff]
  by_cases hnz : (nonZeroDigraph m_max ℓ).Adj x (coordUpdate x i b)
  · simp only [hnz, or_true, ↓reduceIte]
  · by_cases hz : (zeroDigraph ℓ).Adj x (coordUpdate x i b)
    · have heq : ℓ.toProbDist x = ℓ.toProbDist (coordUpdate x i b) :=
        (isZeroEdge_iff.mp (zeroDigraph_adj_iff.mp hz).1).2
      have hzero : coordLaplacianDirReal i b (centeredDensity ℓ) x = 0 := by
        rw [coordLaplacianDirReal_def, centeredDensity_def, centeredDensity_def, heq, sub_self,
          zero_div]
      simp only [hz, hnz, or_false, ↓reduceIte, hzero]
      norm_num
    · simp only [hz, hnz, or_self, ↓reduceIte]

private lemma expectPMF_y_norm_robustPisierKernel_le {ι_K : Type*} [Fintype ι_K] [DecidableEq ι_K]
    {K : ι_K → ℕ} [∀ i, NeZero (K i)] {m_max : ℕ} (hK : ∀ i, K i ≤ m_max)
    (ℓ : PMF (Hypergrid K)) (x : Hypergrid K) :
    expectPMF (uniformPMF (Hypergrid K))
        (fun y ↦ ‖robustPisierKernel (fun z ↦ (centeredDensity ℓ z : ℂ))
          (fullOrientation m_max ℓ) x y‖) ≤
      2 * (m_max : ℝ) * √(dirGradNormSq (nonZeroDigraph m_max ℓ) (centeredDensity ℓ) x) := by
  classical
  let G := fullOrientation m_max ℓ
  let f := centeredDensity ℓ
  let fC : Hypergrid K → ℂ := fun z ↦ (f z : ℂ)
  let c (i : ι_K) (a : ZMod (K i)) : ℂ :=
    ∑ d ∈ univ.filter (fun d : ZMod (K i) ↦ d ≠ 0 ∧ G.Adj x (coordUpdate x i (x i + d))),
      (1 - ZMod.stdAddChar (a * d)) * ZMod.stdAddChar (a * x i) *
        coordLaplacianDir i (x i + d) fC x
  let X (i : ι_K) (yi : ZMod (K i)) : ℂ :=
    ∑ a ∈ univ.filter (fun a : ZMod (K i) ↦ a ≠ 0), ZMod.stdAddChar (-a * yi) * c i a
  have hker (y : Hypergrid K) :
      robustPisierKernel (fun z ↦ (centeredDensity ℓ z : ℂ)) (fullOrientation m_max ℓ) x y =
        ∑ i : ι_K, X i (y i) := by
    rw [robustPisierKernel_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    dsimp only [X, c, G, fC, f]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    ring
  simp_rw [hker]
  have hjensen :
      (expectPMF (uniformPMF (Hypergrid K)) (fun y ↦ ‖∑ i : ι_K, X i (y i)‖)) ^ 2 ≤
        expectPMF (uniformPMF (Hypergrid K)) (fun y ↦ ‖∑ i : ι_K, X i (y i)‖ ^ 2) := by
    have hj := Real.inner_le_weight_mul_Lp_of_nonneg (s := univ) (p := 2) (by norm_num)
      (uniformPMF (Hypergrid K)).toProbDist (fun y ↦ ‖∑ i : ι_K, X i (y i)‖)
      (fun y ↦ (uniformPMF (Hypergrid K)).toProbDist_nonneg y) (fun y ↦ norm_nonneg _)
    rw [(uniformPMF (Hypergrid K)).isProbDist_toProbDist.sum_eq_one, Real.one_rpow, one_mul] at hj
    have hj2 : expectPMF (uniformPMF (Hypergrid K)) (fun y ↦ ‖∑ i : ι_K, X i (y i)‖) ≤
        (expectPMF (uniformPMF (Hypergrid K))
          (fun y ↦ ‖∑ i : ι_K, X i (y i)‖ ^ (2 : ℝ))) ^ (1 / 2 : ℝ) := by
      simpa [expectPMF_def, one_div] using hj
    have hexp_nn :
        0 ≤ expectPMF (uniformPMF (Hypergrid K)) (fun y ↦ ‖∑ i : ι_K, X i (y i)‖ ^ 2) :=
      expectPMF_nonneg _ fun _ ↦ sq_nonneg _
    have hsq := pow_le_pow_left₀ (expectPMF_nonneg _ fun _ ↦ norm_nonneg _) hj2 2
    refine hsq.trans_eq ?_
    simp_rw [Real.rpow_two]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hexp_nn]
    norm_num
  have hX_mean (i : ι_K) : expectUniformC (fun yi : ZMod (K i) ↦ X i yi) = 0 := by
    dsimp only [X]
    rw [expectUniformC_sum]
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    have hna : (-a : ZMod (K i)) ≠ 0 := neg_ne_zero.mpr (Finset.mem_filter.mp ha).2
    rw [expectUniformC_mul_const, expectUniformC_stdAddChar_mul,
      ite_eq_right_iff.mpr fun h ↦ absurd h hna, zero_mul]
  have hcoord_prod (h : ∀ k : ι_K, ZMod (K k) → ℂ) :
      expectUniformC (fun y : Hypergrid K ↦ ∏ k : ι_K, h k (y k)) =
        ∏ k : ι_K, expectUniformC (h k) := by
    rw [expectUniformC_def, card_hypergrid, Nat.cast_prod, ← Finset.prod_inv_distrib,
      ← Fintype.prod_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ ↦ by rw [expectUniformC_def, ZMod.card]
  have hcross {i j : ι_K} (hij : i ≠ j) :
      expectUniformC (fun y : Hypergrid K ↦ X i (y i) * starRingEnd ℂ (X j (y j))) = 0 := by
    let h : ∀ k : ι_K, ZMod (K k) → ℂ := fun k yk ↦
      if h1 : k = i then X i (h1 ▸ yk) else
      if h2 : k = j then starRingEnd ℂ (X j (h2 ▸ yk)) else 1
    have hfun : (fun y : Hypergrid K ↦ X i (y i) * starRingEnd ℂ (X j (y j))) =
        fun y ↦ ∏ k : ι_K, h k (y k) := by
      ext y
      rw [← Finset.mul_prod_erase univ _ (mem_univ i)]
      have hjmem : j ∈ univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, mem_univ j⟩
      rw [← Finset.mul_prod_erase (univ.erase i) _ hjmem]
      have hrest : ∏ k ∈ (univ.erase i).erase j, h k (y k) = 1 :=
        Finset.prod_eq_one fun k hk ↦ by
          have hk1 : k ≠ j := Finset.ne_of_mem_erase hk
          have hk2 : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
          simp [h, hk1, hk2]
      simp [h, hij.symm, hrest]
    rw [hfun, hcoord_prod, ← Finset.mul_prod_erase univ _ (mem_univ i)]
    have hi_term : expectUniformC (h i) = 0 := by
      simpa [h] using hX_mean i
    rw [hi_term, zero_mul]
  have hdiag (i : ι_K) :
      expectUniformC (fun y : Hypergrid K ↦ X i (y i) * starRingEnd ℂ (X i (y i))) =
        ∑ a ∈ univ.filter (fun a : ZMod (K i) ↦ a ≠ 0), (‖c i a‖ ^ 2 : ℂ) := by
    let h : ∀ k : ι_K, ZMod (K k) → ℂ := fun k yk ↦
      if h1 : k = i then X i (h1 ▸ yk) * starRingEnd ℂ (X i (h1 ▸ yk)) else 1
    have hfun : (fun y : Hypergrid K ↦ X i (y i) * starRingEnd ℂ (X i (y i))) =
        fun y ↦ ∏ k : ι_K, h k (y k) := by
      ext y
      symm
      rw [Finset.prod_eq_single i]
      · simp [h]
      · intro k _ hki; simp [h, hki]
      · intro hi; exact absurd (mem_univ i) hi
    rw [hfun, hcoord_prod, ← Finset.mul_prod_erase univ _ (mem_univ i)]
    have hrest : ∏ k ∈ univ.erase i, expectUniformC (h k) = 1 :=
      Finset.prod_eq_one fun k hk ↦ by
        have hki : k ≠ i := Finset.ne_of_mem_erase hk
        have hkeq : h k = fun _ ↦ (1 : ℂ) := by ext yk; simp [h, hki]
        rw [hkeq, expectUniformC_const]
    rw [hrest, mul_one]
    have hinner : expectUniformC (h i) =
        expectUniformC (fun z : ZMod (K i) ↦ X i z * starRingEnd ℂ (X i z)) := by
      simp [h]
    rw [hinner]
    have hexp (z : ZMod (K i)) :
        X i z * starRingEnd ℂ (X i z) =
          ∑ a ∈ univ.filter (fun a : ZMod (K i) ↦ a ≠ 0),
            ∑ b ∈ univ.filter (fun b : ZMod (K i) ↦ b ≠ 0),
              (c i a * starRingEnd ℂ (c i b)) * ZMod.stdAddChar ((b - a) * z) := by
      dsimp only [X]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [map_mul (starRingEnd ℂ), conj_stdAddChar]
      have hch : ZMod.stdAddChar (-a * z) * ZMod.stdAddChar (-(-b * z)) =
          ZMod.stdAddChar ((b - a) * z) := by
        rw [← AddChar.map_add_eq_mul]; congr 1; ring
      calc ZMod.stdAddChar (-a * z) * c i a * (ZMod.stdAddChar (-(-b * z)) *
            starRingEnd ℂ (c i b))
          = (c i a * starRingEnd ℂ (c i b)) *
              (ZMod.stdAddChar (-a * z) * ZMod.stdAddChar (-(-b * z))) := by ring
        _ = _ := by rw [hch]
    simp_rw [hexp]
    rw [expectUniformC_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [expectUniformC_sum]
    simp_rw [expectUniformC_const_mul, expectUniformC_stdAddChar_mul]
    rw [Finset.sum_eq_single a]
    · simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    · intro b _ hba
      have hba' : b - a ≠ 0 := sub_ne_zero.mpr hba
      simp [hba']
    · intro ha'; exact absurd ha ha'
  have hparseval :
      expectPMF (uniformPMF (Hypergrid K)) (fun y ↦ ‖∑ i : ι_K, X i (y i)‖ ^ 2) =
        ∑ i : ι_K, ∑ a ∈ univ.filter (fun a : ZMod (K i) ↦ a ≠ 0), ‖c i a‖ ^ 2 := by
    have hC : expectUniformC (fun y : Hypergrid K ↦ ((‖∑ i : ι_K, X i (y i)‖ ^ 2 : ℝ) : ℂ)) =
        ∑ i : ι_K, ∑ a ∈ univ.filter (fun a : ZMod (K i) ↦ a ≠ 0), (‖c i a‖ ^ 2 : ℂ) := by
      have hnormSq (y : Hypergrid K) :
          ((‖∑ i : ι_K, X i (y i)‖ ^ 2 : ℝ) : ℂ) =
            ∑ i : ι_K, ∑ j : ι_K, X i (y i) * starRingEnd ℂ (X j (y j)) := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, mul_comm,
          Finset.sum_mul, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
      simp_rw [hnormSq]
      rw [expectUniformC_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [expectUniformC_sum, Finset.sum_eq_single i]
      · exact hdiag i
      · intro j _ hji; exact hcross hji.symm
      · intro hi; exact absurd (mem_univ i) hi
    have hre := congrArg Complex.re hC
    rw [expectUniformC_ofReal, Complex.ofReal_re, Complex.re_sum] at hre
    refine hre.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have hbound_c :
      ∑ i : ι_K, ∑ a ∈ univ.filter (fun a : ZMod (K i) ↦ a ≠ 0), ‖c i a‖ ^ 2 ≤
        4 * (m_max : ℝ) ^ 2 * dirGradNormSq G f x := by
    have hper_i (i : ι_K) :
        ∑ a ∈ univ.filter (fun a : ZMod (K i) ↦ a ≠ 0), ‖c i a‖ ^ 2 ≤
          4 * (m_max : ℝ) ^ 2 *
            ∑ b ∈ univ.filter (fun b : ZMod (K i) ↦ G.Adj x (coordUpdate x i b)),
              (coordLaplacianDirReal i b f x) ^ 2 := by
      let Di := univ.filter (fun d : ZMod (K i) ↦ d ≠ 0 ∧ G.Adj x (coordUpdate x i (x i + d)))
      have hDi_le : (Di.card : ℝ) ≤ (m_max : ℝ) := by
        have hsub : Di ⊆ univ.erase 0 := fun d hd ↦
          Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hd).2.1, mem_univ d⟩
        have hcard : Di.card ≤ m_max :=
          (Finset.card_le_card hsub).trans (by have := hK i; simp [ZMod.card]; omega)
        exact_mod_cast hcard
      have hA_le : ((univ.filter (fun a : ZMod (K i) ↦ a ≠ 0)).card : ℝ) ≤ (m_max : ℝ) := by
        have hsub : univ.filter (fun a : ZMod (K i) ↦ a ≠ 0) ⊆ univ.erase 0 := fun a ha ↦
          Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp ha).2, mem_univ a⟩
        have hcard : (univ.filter (fun a : ZMod (K i) ↦ a ≠ 0)).card ≤ m_max :=
          (Finset.card_le_card hsub).trans (by have := hK i; simp [ZMod.card]; omega)
        exact_mod_cast hcard
      have hDi_sum : ∑ d ∈ Di, (coordLaplacianDirReal i (x i + d) f x) ^ 2 ≤
          ∑ b ∈ univ.filter (fun b : ZMod (K i) ↦ G.Adj x (coordUpdate x i b)),
            (coordLaplacianDirReal i b f x) ^ 2 := by
        dsimp only [Di]
        simp_rw [Finset.sum_filter]
        rw [← Fintype.sum_equiv (Equiv.addLeft (x i))
          (fun d ↦ if G.Adj x (coordUpdate x i (x i + d)) then
            (coordLaplacianDirReal i (x i + d) f x) ^ 2 else 0)
          (fun b ↦ if G.Adj x (coordUpdate x i b) then (coordLaplacianDirReal i b f x) ^ 2 else 0)
          fun _ ↦ rfl]
        refine Finset.sum_le_sum fun d _ ↦ ?_
        by_cases hd : d ≠ 0 ∧ G.Adj x (coordUpdate x i (x i + d))
        · simp [hd]
        · simp only [hd, ↓reduceIte]
          split_ifs <;> positivity
      have hc_le (a : ZMod (K i)) :
          ‖c i a‖ ^ 2 ≤
            4 * (m_max : ℝ) * ∑ d ∈ Di, (coordLaplacianDirReal i (x i + d) f x) ^ 2 := by
        have htri : ‖c i a‖ ≤ ∑ d ∈ Di, 2 * |coordLaplacianDirReal i (x i + d) f x| := by
          refine (norm_sum_le Di _).trans (Finset.sum_le_sum fun d _ ↦ ?_)
          rw [norm_mul, norm_mul, ← ofReal_coordLaplacianDirReal, Complex.norm_real,
            Real.norm_eq_abs]
          have h1 : ‖(1 : ℂ) - ZMod.stdAddChar (a * d)‖ ≤ 2 := by
            have hch : ‖ZMod.stdAddChar (a * d)‖ = 1 := by
              rw [ZMod.stdAddChar_apply]; exact Circle.norm_coe _
            exact (norm_sub_le _ _).trans (by rw [norm_one, hch]; norm_num)
          have h2 : ‖ZMod.stdAddChar (a * x i)‖ = 1 := by
            rw [ZMod.stdAddChar_apply]; exact Circle.norm_coe _
          rw [h2, mul_one]
          exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
        have hcs : (∑ d ∈ Di, 2 * |coordLaplacianDirReal i (x i + d) f x|) ^ 2 ≤
            (Di.card : ℝ) * ∑ d ∈ Di, (2 * |coordLaplacianDirReal i (x i + d) f x|) ^ 2 := by
          have h := Finset.sum_mul_sq_le_sq_mul_sq Di (fun _ ↦ (1 : ℝ))
            (fun d ↦ 2 * |coordLaplacianDirReal i (x i + d) f x|)
          simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using h
        calc ‖c i a‖ ^ 2
            ≤ (∑ d ∈ Di, 2 * |coordLaplacianDirReal i (x i + d) f x|) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) htri 2
          _ ≤ (Di.card : ℝ) * ∑ d ∈ Di, (2 * |coordLaplacianDirReal i (x i + d) f x|) ^ 2 := hcs
          _ = (Di.card : ℝ) * (4 * ∑ d ∈ Di, (coordLaplacianDirReal i (x i + d) f x) ^ 2) := by
              congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ ↦ ?_
              rw [mul_pow, sq_abs]; norm_num
          _ ≤ (m_max : ℝ) * (4 * ∑ d ∈ Di, (coordLaplacianDirReal i (x i + d) f x) ^ 2) :=
              mul_le_mul_of_nonneg_right hDi_le
                (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
          _ = 4 * (m_max : ℝ) * ∑ d ∈ Di, (coordLaplacianDirReal i (x i + d) f x) ^ 2 := by ring
      calc ∑ a ∈ univ.filter (fun a : ZMod (K i) ↦ a ≠ 0), ‖c i a‖ ^ 2
          ≤ ∑ _a ∈ univ.filter (fun a : ZMod (K i) ↦ a ≠ 0),
              4 * (m_max : ℝ) * ∑ d ∈ Di, (coordLaplacianDirReal i (x i + d) f x) ^ 2 :=
            Finset.sum_le_sum fun a _ ↦ hc_le a
        _ = ((univ.filter (fun a : ZMod (K i) ↦ a ≠ 0)).card : ℝ) *
              (4 * (m_max : ℝ) * ∑ d ∈ Di, (coordLaplacianDirReal i (x i + d) f x) ^ 2) := by
            simp
        _ ≤ (m_max : ℝ) * (4 * (m_max : ℝ) *
              ∑ b ∈ univ.filter (fun b : ZMod (K i) ↦ G.Adj x (coordUpdate x i b)),
                (coordLaplacianDirReal i b f x) ^ 2) := by
            refine mul_le_mul hA_le (mul_le_mul_of_nonneg_left hDi_sum (by positivity))
              (by positivity) (Nat.cast_nonneg _)
        _ = 4 * (m_max : ℝ) ^ 2 *
              ∑ b ∈ univ.filter (fun b : ZMod (K i) ↦ G.Adj x (coordUpdate x i b)),
                (coordLaplacianDirReal i b f x) ^ 2 := by ring
    rw [dirGradNormSq_eq_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ hper_i i
  rw [dirGradNormSq_fullOrientation_eq_nonZeroDigraph] at hbound_c
  have hsq_le : (expectPMF (uniformPMF (Hypergrid K)) (fun y ↦ ‖∑ i : ι_K, X i (y i)‖)) ^ 2 ≤
      (2 * (m_max : ℝ) * √(dirGradNormSq (nonZeroDigraph m_max ℓ) f x)) ^ 2 := by
    calc (expectPMF (uniformPMF (Hypergrid K)) (fun y ↦ ‖∑ i : ι_K, X i (y i)‖)) ^ 2
        ≤ expectPMF (uniformPMF (Hypergrid K)) (fun y ↦ ‖∑ i : ι_K, X i (y i)‖ ^ 2) := hjensen
      _ = ∑ i : ι_K, ∑ a ∈ univ.filter (fun a : ZMod (K i) ↦ a ≠ 0), ‖c i a‖ ^ 2 := hparseval
      _ ≤ 4 * (m_max : ℝ) ^ 2 * dirGradNormSq (nonZeroDigraph m_max ℓ) f x := hbound_c
      _ = (2 * (m_max : ℝ) * √(dirGradNormSq (nonZeroDigraph m_max ℓ) f x)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (dirGradNormSq_nonneg _ _ _)]; ring
  exact (Real.le_sqrt_of_sq_le hsq_le).trans_eq
    (Real.sqrt_sq (mul_nonneg (by positivity) (Real.sqrt_nonneg _)))

/-- Lemma `\ref{bernstein_bound}` (`main.tex:865-868`): bounding
$d_{\mathrm{TV}}(\ell, \mathcal{U})$ by the uniform expectation of the square root of the squared
directional gradients along `fullOrientation m_max ℓ`. -/
theorem bernstein_bound {ι_K : Type*} [Fintype ι_K] [DecidableEq ι_K] {K : ι_K → ℕ}
    [∀ i, NeZero (K i)] {m_max : ℕ} (hm : 2 ≤ m_max) (hK : ∀ i, K i ≤ m_max)
    (ℓ : PMF (Hypergrid K)) :
    tvDistUniform ℓ ≤ 6 * (m_max : ℝ) * Real.log ((Fintype.card ι_K : ℝ) + 2) *
      expectPMF (uniformPMF (Hypergrid K))
        (fun x ↦ √(dirGradNormSq (fullOrientation m_max ℓ) (centeredDensity ℓ) x)) := by
  have hpis := extended_robust_pisier (s := 1) le_rfl (expectUniformC_centeredDensity ℓ)
    (isOrientationOf_fullOrientation hm ℓ)
  rw [lpNormUniform_one_centeredDensity, lpNormUniform_one] at hpis
  have hprod : expectPMF (uniformPMF (Hypergrid K × Hypergrid K))
      (fun p ↦ ‖robustPisierKernel (fun z ↦ (centeredDensity ℓ z : ℂ))
        (fullOrientation m_max ℓ) p.1 p.2‖) =
      expectPMF (uniformPMF (Hypergrid K)) (fun x ↦
        expectPMF (uniformPMF (Hypergrid K)) (fun y ↦
          ‖robustPisierKernel (fun z ↦ (centeredDensity ℓ z : ℂ))
            (fullOrientation m_max ℓ) x y‖)) := by
    have h1 := expectUniformC_ofReal (fun p : Hypergrid K × Hypergrid K ↦
      ‖robustPisierKernel (fun z ↦ (centeredDensity ℓ z : ℂ))
        (fullOrientation m_max ℓ) p.1 p.2‖)
    rw [expectUniformC_prod] at h1
    have h2 : expectUniformC (fun x : Hypergrid K ↦ expectUniformC (fun y : Hypergrid K ↦
        ((‖robustPisierKernel (fun z ↦ (centeredDensity ℓ z : ℂ))
          (fullOrientation m_max ℓ) x y‖ : ℝ) : ℂ))) =
        ((expectPMF (uniformPMF (Hypergrid K)) (fun x ↦
          expectPMF (uniformPMF (Hypergrid K)) (fun y ↦
            ‖robustPisierKernel (fun z ↦ (centeredDensity ℓ z : ℂ))
              (fullOrientation m_max ℓ) x y‖)) : ℝ) : ℂ) := by
      simp_rw [expectUniformC_ofReal]
    exact Complex.ofReal_injective (h1.symm.trans h2)
  rw [hprod] at hpis
  have hstep : 2 * tvDistUniform ℓ ≤ 6 * Real.log ((Fintype.card ι_K : ℝ) + 2) *
      expectPMF (uniformPMF (Hypergrid K)) (fun x ↦ 2 * (m_max : ℝ) *
        √(dirGradNormSq (fullOrientation m_max ℓ) (centeredDensity ℓ) x)) := by
    refine hpis.trans (mul_le_mul_of_nonneg_left (expectPMF_mono _ fun x ↦ ?_) ?_)
    · rw [dirGradNormSq_fullOrientation_eq_nonZeroDigraph]
      exact expectPMF_y_norm_robustPisierKernel_le hK ℓ x
    · exact mul_nonneg (by norm_num)
        (Real.log_nonneg (by linarith [show (0 : ℝ) ≤ Fintype.card ι_K from Nat.cast_nonneg _]))
  rw [expectPMF_const_mul] at hstep
  linarith

/-- Expectation-over-`ℓ` form of Lemma `\ref{bernstein_bound}` (`main.tex:919-923`), relating
$d_{\mathrm{TV}}(\ell, \mathcal{U})$ to `relGradNormSq (nonZeroDigraph m_max ℓ) ℓ`. -/
theorem bernstein_bound_expectPMF {ι_K : Type*} [Fintype ι_K] [DecidableEq ι_K] {K : ι_K → ℕ}
    [∀ i, NeZero (K i)] {m_max : ℕ} (hm : 2 ≤ m_max) (hK : ∀ i, K i ≤ m_max)
    (ℓ : PMF (Hypergrid K)) :
    tvDistUniform ℓ ≤ 6 * (m_max : ℝ) * Real.log ((Fintype.card ι_K : ℝ) + 2) *
      expectPMF ℓ (fun x ↦ √(relGradNormSq (nonZeroDigraph m_max ℓ) ℓ x)) := by
  classical
  have hbase := bernstein_bound hm hK ℓ
  refine hbase.trans (mul_le_mul_of_nonneg_left ?_ (by
    exact mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
      (Real.log_nonneg (by linarith [show (0 : ℝ) ≤ Fintype.card ι_K from Nat.cast_nonneg _]))))
  rw [expectPMF_def, expectPMF_def]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [toProbDist_uniformPMF, dirGradNormSq_fullOrientation_eq_nonZeroDigraph]
  rcases eq_or_lt_of_le (ℓ.toProbDist_nonneg x) with hx0 | hxpos
  · have hzero : dirGradNormSq (nonZeroDigraph m_max ℓ) (centeredDensity ℓ) x = 0 := by
      rw [dirGradNormSq_eq_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hempty : univ.filter (fun b : ZMod (K i) ↦
          (nonZeroDigraph m_max ℓ).Adj x (coordUpdate x i b)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro b _ hadj
        have hpos := pos_of_nonZeroDigraph_adj hadj
        linarith
      rw [hempty, Finset.sum_empty]
    rw [hzero, Real.sqrt_zero, mul_zero, ← hx0, zero_mul]
  · have hcard_pos : (0 : ℝ) < (Fintype.card (Hypergrid K) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hdir_le : dirGradNormSq (nonZeroDigraph m_max ℓ) (centeredDensity ℓ) x ≤
        ((Fintype.card (Hypergrid K) : ℝ) * ℓ.toProbDist x) ^ 2 *
          relGradNormSq (nonZeroDigraph m_max ℓ) ℓ x := by
      rw [dirGradNormSq_eq_sum, relGradNormSq_eq_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun b _ ↦ ?_
      have hKi : (1 : ℝ) ≤ (K i : ℝ) := by exact_mod_cast NeZero.pos (K i)
      have hdiff : coordLaplacianDirReal i b (centeredDensity ℓ) x =
          (Fintype.card (Hypergrid K) : ℝ) * ℓ.toProbDist x *
            (((ℓ.toProbDist x - ℓ.toProbDist (coordUpdate x i b)) / ℓ.toProbDist x) /
              (K i : ℝ)) := by
        rw [coordLaplacianDirReal_def, centeredDensity_def, centeredDensity_def]
        field_simp [hxpos.ne']
        ring
      rw [hdiff, mul_pow, mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [div_pow, div_le_iff₀ (sq_pos_of_pos (by linarith : (0 : ℝ) < K i))]
      have h1 : (1 : ℝ) ≤ (K i : ℝ) ^ 2 := one_le_pow₀ hKi
      exact le_mul_of_one_le_right (sq_nonneg _) h1
    have hsqrt := Real.sqrt_le_sqrt hdir_le
    rw [Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (mul_nonneg hcard_pos.le hxpos.le)] at hsqrt
    have hmul := mul_le_mul_of_nonneg_left hsqrt (inv_nonneg.mpr hcard_pos.le)
    refine hmul.trans_eq ?_
    field_simp [hcard_pos.ne']

/-- Outdegree of any vertex in any subdigraph of `hypergridGraph K` is at most
`Fintype.card ι_K * (m_max - 1)` when `∀ i, K i ≤ m_max`. -/
lemma outDegree_le_of_adj_hypergrid {ι_K : Type*} [Fintype ι_K] [DecidableEq ι_K] {K : ι_K → ℕ}
    [∀ i, NeZero (K i)] (D : Digraph (Hypergrid K)) {m_max : ℕ} (hK : ∀ i, K i ≤ m_max)
    (hsub : ∀ x y, D.Adj x y → (hypergridGraph K).Adj x y) (x : Hypergrid K) :
    D.outDegree x ≤ Fintype.card ι_K * (m_max - 1) := by
  classical
  rw [← sum_card_coordUpdate_eq_outDegree D x (hsub x)]
  calc ∑ i : ι_K, #(univ.filter (fun b : ZMod (K i) ↦ D.Adj x (coordUpdate x i b)))
      ≤ ∑ i : ι_K, #(univ.erase (x i)) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.card_le_card fun b hb ↦ ?_
        rw [mem_filter] at hb
        have hne := (hypergridGraph_adj_coordUpdate_iff x i b).mp (hsub _ _ hb.2)
        exact Finset.mem_erase.mpr ⟨hne.symm, mem_univ b⟩
    _ = ∑ i : ι_K, (K i - 1) := by simp [ZMod.card]
    _ ≤ ∑ _i : ι_K, (m_max - 1) := Finset.sum_le_sum fun i _ ↦ Nat.sub_le_sub_right (hK i) 1
    _ = Fintype.card ι_K * (m_max - 1) := by simp

private lemma sum_Icc_zpow_inv_le {m_max : ℕ} (hm : 2 ≤ m_max) (a b : ℕ) :
    ∑ κ ∈ Finset.Icc (a + 1) b, (m_max : ℝ) ^ (-(κ : ℤ)) ≤ (2 : ℝ) ^ (-(a : ℤ)) := by
  have hm_real : (2 : ℝ) ≤ (m_max : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m_max : ℝ) := by linarith
  have hr_nn : (0 : ℝ) ≤ (m_max : ℝ)⁻¹ := inv_nonneg.mpr hm_pos.le
  have hr_le : (m_max : ℝ)⁻¹ ≤ (1 / 2 : ℝ) := by
    rw [one_div]; exact inv_anti₀ (by norm_num) hm_real
  have hgeom : ∑ κ ∈ Finset.Icc (a + 1) b, ((m_max : ℝ)⁻¹) ^ κ ≤
      ∑ κ ∈ Finset.Icc (a + 1) b, (1 / 2 : ℝ) ^ κ :=
    Finset.sum_le_sum fun κ _ ↦ pow_le_pow_left₀ hr_nn hr_le κ
  have hhalf : ∑ κ ∈ Finset.Icc (a + 1) b, (1 / 2 : ℝ) ^ κ ≤ (2 : ℝ) ^ (-(a : ℤ)) := by
    rcases le_or_gt b a with hba | hab
    · have hempty : Finset.Icc (a + 1) b = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hempty, Finset.sum_empty]
      positivity
    · have hsum : ∑ κ ∈ Finset.Icc (a + 1) b, (1 / 2 : ℝ) ^ κ =
          (2 : ℝ) ^ (-(a : ℤ)) - (2 : ℝ) ^ (-(b : ℤ)) := by
        clear hgeom
        induction b, hab using Nat.le_induction with
        | base =>
          simp only [Finset.Icc_self, Finset.sum_singleton]
          simp only [zpow_neg, zpow_natCast, one_div, inv_pow, pow_succ]
          ring
        | succ b hab ih =>
          rw [Finset.sum_Icc_succ_top (by omega : a + 1 ≤ b + 1), ih]
          simp only [zpow_neg, zpow_natCast, one_div, inv_pow, pow_succ]
          ring
      rw [hsum]
      linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (-(b : ℤ)) by positivity]
  refine (Finset.sum_congr rfl fun κ _ ↦ ?_).symm.trans_le (hgeom.trans hhalf)
  rw [zpow_neg, zpow_natCast, inv_pow]

private lemma sqrt_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    √(∑ i ∈ s, f i) ≤ ∑ i ∈ s, √(f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hsum_nn : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg fun i _ ↦ hf i
    refine (Real.sqrt_le_sqrt (le_refl _)).trans ?_
    have hsq : √(f a + ∑ i ∈ s, f i) ≤ √(f a) + √(∑ i ∈ s, f i) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [add_sq, Real.sq_sqrt (hf a), Real.sq_sqrt hsum_nn]
      linarith [mul_nonneg (Real.sqrt_nonneg (f a)) (Real.sqrt_nonneg (∑ i ∈ s, f i))]
    exact hsq.trans (add_le_add le_rfl ih)

/-- Elementary logarithmic lower bound $1 < 2 \log X$ for all $X \ge 2$. -/
lemma one_lt_two_mul_log {X : ℝ} (hX : 2 ≤ X) : 1 < 2 * Real.log X := by
  have hexp4 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h1 : 1 < Real.log 4 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hexp4
  have h2 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat]
  have h3 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX
  linarith

/-- Lemma `\ref{Lemma3.6}` (`main.tex:955-972`): either the uneven digraph `unevenDigraph m_max ℓ`
or some scale digraph `scaleDigraph m_max ℓ κ` with `1 ≤ κ ≤ 24 * log (k * m_max / β)` has
large expected square-root outdegree under `ℓ`. -/
theorem lemma3_6 {ι_K : Type*} [Fintype ι_K] [DecidableEq ι_K] {K : ι_K → ℕ}
    [∀ i, NeZero (K i)] {m_max : ℕ} (hm : 2 ≤ m_max) (hK : ∀ i, K i ≤ m_max)
    (ℓ : PMF (Hypergrid K)) :
    tvDistUniform ℓ / (24 * (m_max : ℝ) ^ (5 / 2 : ℝ) * Real.log ((Fintype.card ι_K : ℝ) + 2)) ≤
        expectPMF ℓ (fun x ↦ √((unevenDigraph m_max ℓ).outDegree x : ℝ)) ∨
      (0 < tvDistUniform ℓ ∧ 1 ≤ Fintype.card ι_K ∧ ∃ κ : ℕ, 1 ≤ κ ∧
        (κ : ℝ) ≤ 24 * Real.log ((Fintype.card ι_K : ℝ) * m_max / tvDistUniform ℓ) ∧
        (m_max : ℝ) ^ κ * tvDistUniform ℓ /
          (1152 * (m_max : ℝ) ^ 3 * Real.log ((Fintype.card ι_K : ℝ) + 2) *
            Real.log ((Fintype.card ι_K : ℝ) * m_max / tvDistUniform ℓ)) ≤
          expectPMF ℓ (fun x ↦ √((scaleDigraph m_max ℓ κ).outDegree x : ℝ))) := by
  classical
  let k := Fintype.card ι_K
  let β := tvDistUniform ℓ
  have hm_real : (2 : ℝ) ≤ (m_max : ℝ) := by exact_mod_cast hm
  have hlogk_pos : 0 < Real.log ((k : ℝ) + 2) :=
    Real.log_pos (by linarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k])
  rcases eq_or_lt_of_le (tvDistUniform_nonneg ℓ) with hβ0 | hβ_pos
  · left
    rw [← hβ0, zero_div]
    exact expectPMF_nonneg ℓ fun _ ↦ Real.sqrt_nonneg _
  · have hk_pos : 1 ≤ k := by
      by_contra hk0
      have hk_eq : k = 0 := by omega
      have hempty : IsEmpty ι_K := Fintype.card_eq_zero_iff.mp hk_eq
      have hsub : Subsingleton (Hypergrid K) :=
        ⟨fun _ _ ↦ funext fun i ↦ hempty.elim i⟩
      have hℓu : ℓ = uniformPMF (Hypergrid K) := by
        apply (probDistEquivPMF _).symm.injective
        ext x
        simp only [probDistEquivPMF_symm_apply]
        have h1 : ℓ.toProbDist x = 1 := by
          rw [← ℓ.isProbDist_toProbDist.sum_eq_one, Fintype.sum_unique]
          exact congrArg _ (Subsingleton.elim x _)
        have h2 : (uniformPMF (Hypergrid K)).toProbDist x = 1 := by
          rw [← (uniformPMF (Hypergrid K)).isProbDist_toProbDist.sum_eq_one, Fintype.sum_unique]
          exact congrArg _ (Subsingleton.elim x _)
        exact h1.trans h2.symm
      rw [hℓu, tvDistUniform_uniform] at hβ_pos
      exact lt_irrefl 0 hβ_pos
    have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
    have hβ_le1 : β ≤ 1 := tvDistUniform_le_one ℓ
    let X : ℝ := (k : ℝ) * m_max / β
    have hX_ge2 : 2 ≤ X := by
      dsimp only [X]
      rw [le_div_iff₀ hβ_pos]
      nlinarith
    have hX_pos : 0 < X := lt_of_lt_of_le (by norm_num) hX_ge2
    have hlogX_gt : 1 < 2 * Real.log X := one_lt_two_mul_log hX_ge2
    have hlogX_pos : 0 < Real.log X := by linarith
    let K_cut : ℕ := Nat.ceil (22 * Real.log X)
    have hKcut_ge1 : 1 ≤ K_cut := by
      dsimp only [K_cut]
      rw [Nat.one_le_ceil_iff]
      linarith
    have hKcut_lt : (K_cut : ℝ) < 24 * Real.log X := by
      have hceil : (K_cut : ℝ) < 22 * Real.log X + 1 := Nat.ceil_lt_add_one (by positivity)
      linarith
    have hpow2_ge : X ^ 11 ≤ (2 : ℝ) ^ K_cut := by
      have hle : 22 * Real.log X ≤ (K_cut : ℝ) := Nat.le_ceil _
      have hexp4 : Real.exp 1 ≤ 4 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
      have hX11 : X ^ 11 = (Real.exp 1) ^ (11 * Real.log X) := by
        rw [Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul,
          show (11 : ℝ) * Real.log X = ((11 : ℕ) : ℝ) * Real.log X by norm_num,
          Real.exp_nat_mul, Real.exp_log hX_pos]
      have h4_le : (4 : ℝ) ^ (11 * Real.log X) ≤ (2 : ℝ) ^ K_cut := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        linarith
      exact hX11.le.trans
        ((Real.rpow_le_rpow (Real.exp_pos 1).le hexp4 (by positivity)).trans h4_le)
    obtain ⟨K_max, hK_max⟩ := exists_scaleDigraph_eq_bot_of_gt m_max ℓ
    let M := max K_max K_cut
    let S_κ := Finset.range (M + 1)
    have hS_κ : ∀ κ : ℕ, scaleDigraph m_max ℓ κ ≠ ⊥ → κ ∈ S_κ := fun κ hne ↦
      Finset.mem_range.mpr (by by_contra hge; exact hne (hK_max κ (by omega)))
    have hbern := bernstein_bound_expectPMF hm hK ℓ
    have hpt (x : Hypergrid K) :
        √(relGradNormSq (nonZeroDigraph m_max ℓ) ℓ x) ≤
          (m_max : ℝ) ^ (3 / 2 : ℝ) * √((unevenDigraph m_max ℓ).outDegree x : ℝ) +
          ∑ κ ∈ Finset.Icc 1 M,
            2 * (m_max : ℝ) ^ (-(κ : ℤ) + 2) * √((scaleDigraph m_max ℓ κ).outDegree x : ℝ) := by
      have h35 := lemma3_5_finset hm hK ℓ x S_κ hS_κ
      have h35' : relGradNormSq (nonZeroDigraph m_max ℓ) ℓ x ≤
          (m_max : ℝ) ^ 3 * ((unevenDigraph m_max ℓ).outDegree x : ℝ) +
          ∑ κ ∈ S_κ, if 1 ≤ κ then
            4 * (m_max : ℝ) ^ (-(2 * (κ : ℤ)) + 4) * ((scaleDigraph m_max ℓ κ).outDegree x : ℝ)
          else 0 := by
        refine le_trans ?_ h35
        rw [relGradNormSq_eq_sum]
      refine (Real.sqrt_le_sqrt h35').trans ?_
      have hsplit_sqrt :
          √((m_max : ℝ) ^ 3 * ((unevenDigraph m_max ℓ).outDegree x : ℝ) +
            ∑ κ ∈ S_κ, if 1 ≤ κ then
              4 * (m_max : ℝ) ^ (-(2 * (κ : ℤ)) + 4) * ((scaleDigraph m_max ℓ κ).outDegree x : ℝ)
            else 0) ≤
          √((m_max : ℝ) ^ 3 * ((unevenDigraph m_max ℓ).outDegree x : ℝ)) +
          √(∑ κ ∈ S_κ, if 1 ≤ κ then
              4 * (m_max : ℝ) ^ (-(2 * (κ : ℤ)) + 4) * ((scaleDigraph m_max ℓ κ).outDegree x : ℝ)
            else 0) := by
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        rw [add_sq, Real.sq_sqrt (by positivity),
          Real.sq_sqrt (Finset.sum_nonneg fun κ _ ↦ by split_ifs <;> positivity)]
        linarith [mul_nonneg (Real.sqrt_nonneg ((m_max : ℝ) ^ 3 *
            ((unevenDigraph m_max ℓ).outDegree x : ℝ)))
          (Real.sqrt_nonneg (∑ κ ∈ S_κ, if 1 ≤ κ then
            4 * (m_max : ℝ) ^ (-(2 * (κ : ℤ)) + 4) * ((scaleDigraph m_max ℓ κ).outDegree x : ℝ)
            else 0))]
      refine hsplit_sqrt.trans (add_le_add ?_ ?_)
      · rw [Real.sqrt_mul (by positivity)]
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
        norm_num
      · refine (sqrt_finset_sum_le S_κ _ fun κ ↦ by split_ifs <;> positivity).trans_eq ?_
        have hIcc : S_κ = insert 0 (Finset.Icc 1 M) := by
          ext κ; simp [S_κ]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        have h0 : ¬ (1 : ℕ) ≤ 0 := by omega
        simp only [h0, ↓reduceIte, Real.sqrt_zero, zero_add]
        refine Finset.sum_congr rfl fun κ hκ ↦ ?_
        have hκ1 : 1 ≤ κ := (Finset.mem_Icc.mp hκ).1
        simp only [hκ1, ↓reduceIte]
        rw [Real.sqrt_mul (by positivity)]
        congr 1
        have h4 : (4 : ℝ) * (m_max : ℝ) ^ (-(2 * (κ : ℤ)) + 4) =
            (2 * (m_max : ℝ) ^ (-(κ : ℤ) + 2)) ^ 2 := by
          have hne : (m_max : ℝ) ≠ 0 := by linarith
          rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, sq, ← zpow_add₀ hne]
          congr 2; ring
        rw [h4, Real.sqrt_sq (by positivity)]
    have hdeg_scale (x : Hypergrid K) (κ : ℕ) :
        ((scaleDigraph m_max ℓ κ).outDegree x : ℝ) ≤ (k : ℝ) * (m_max : ℝ) := by
      have hd := outDegree_le_of_adj_hypergrid (scaleDigraph m_max ℓ κ) hK (fun u v huv ↦ by
        rw [scaleDigraph_adj_iff, scaleCleanGraph_adj_iff] at huv
        rcases huv with ⟨_, ⟨_, _, _, _, hs, _⟩, _⟩
        exact (isEvenEdge_iff.mp (isScaleEdge_iff.mp hs).2.1).1) x
      have hd2 : (scaleDigraph m_max ℓ κ).outDegree x ≤ k * m_max :=
        hd.trans (Nat.mul_le_mul_left k (Nat.sub_le m_max 1))
      exact_mod_cast hd2
    have htail_pt (x : Hypergrid K) :
        ∑ κ ∈ Finset.Icc (K_cut + 1) M,
          2 * (m_max : ℝ) ^ (-(κ : ℤ) + 2) * √((scaleDigraph m_max ℓ κ).outDegree x : ℝ) ≤
          2 * (k : ℝ) * (m_max : ℝ) ^ 3 * (2 : ℝ) ^ (-(K_cut : ℤ)) := by
      have hsqrt_km : √((k : ℝ) * m_max) ≤ (k : ℝ) * m_max := by
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        nlinarith [show (1 : ℝ) ≤ (k : ℝ) * m_max by nlinarith]
      calc ∑ κ ∈ Finset.Icc (K_cut + 1) M,
            2 * (m_max : ℝ) ^ (-(κ : ℤ) + 2) * √((scaleDigraph m_max ℓ κ).outDegree x : ℝ)
          ≤ ∑ κ ∈ Finset.Icc (K_cut + 1) M,
              2 * (m_max : ℝ) ^ (-(κ : ℤ) + 2) * ((k : ℝ) * m_max) := by
            refine Finset.sum_le_sum fun κ _ ↦ mul_le_mul_of_nonneg_left
              ((Real.sqrt_le_sqrt (hdeg_scale x κ)).trans hsqrt_km) (by positivity)
        _ = 2 * (k : ℝ) * (m_max : ℝ) ^ 3 *
              ∑ κ ∈ Finset.Icc (K_cut + 1) M, (m_max : ℝ) ^ (-(κ : ℤ)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun κ _ ↦ ?_
            have hne : (m_max : ℝ) ≠ 0 := by linarith
            rw [show -(κ : ℤ) + 2 = -(κ : ℤ) + (2 : ℤ) by ring, zpow_add₀ hne]
            norm_num; ring
        _ ≤ 2 * (k : ℝ) * (m_max : ℝ) ^ 3 * (2 : ℝ) ^ (-(K_cut : ℤ)) :=
            mul_le_mul_of_nonneg_left (sum_Icc_zpow_inv_le hm K_cut M) (by positivity)
    have hsplit_Icc (x : Hypergrid K) :
        ∑ κ ∈ Finset.Icc 1 M,
          2 * (m_max : ℝ) ^ (-(κ : ℤ) + 2) * √((scaleDigraph m_max ℓ κ).outDegree x : ℝ) =
        (∑ κ ∈ Finset.Icc 1 K_cut,
          2 * (m_max : ℝ) ^ (-(κ : ℤ) + 2) * √((scaleDigraph m_max ℓ κ).outDegree x : ℝ)) +
        (∑ κ ∈ Finset.Icc (K_cut + 1) M,
          2 * (m_max : ℝ) ^ (-(κ : ℤ) + 2) * √((scaleDigraph m_max ℓ κ).outDegree x : ℝ)) := by
      have hd : Disjoint (Finset.Icc 1 K_cut) (Finset.Icc (K_cut + 1) M) := by
        rw [Finset.disjoint_left]
        intro a ha hb
        rw [Finset.mem_Icc] at ha hb
        omega
      have hun : Finset.Icc 1 K_cut ∪ Finset.Icc (K_cut + 1) M = Finset.Icc 1 M := by
        ext a; simp only [Finset.mem_union, Finset.mem_Icc]; omega
      rw [← hun, Finset.sum_union hd]
    have hpt_comb (x : Hypergrid K) :
        √(relGradNormSq (nonZeroDigraph m_max ℓ) ℓ x) ≤
          (m_max : ℝ) ^ (3 / 2 : ℝ) * √((unevenDigraph m_max ℓ).outDegree x : ℝ) +
          (∑ κ ∈ Finset.Icc 1 K_cut,
            2 * (m_max : ℝ) ^ (-(κ : ℤ) + 2) * √((scaleDigraph m_max ℓ κ).outDegree x : ℝ)) +
          2 * (k : ℝ) * (m_max : ℝ) ^ 3 * (2 : ℝ) ^ (-(K_cut : ℤ)) := by
      have h1 := hpt x
      rw [hsplit_Icc] at h1
      linarith [htail_pt x]
    have hexp_comb :
        expectPMF ℓ (fun x ↦ √(relGradNormSq (nonZeroDigraph m_max ℓ) ℓ x)) ≤
          (m_max : ℝ) ^ (3 / 2 : ℝ) *
            expectPMF ℓ (fun x ↦ √((unevenDigraph m_max ℓ).outDegree x : ℝ)) +
          ∑ κ ∈ Finset.Icc 1 K_cut, 2 * (m_max : ℝ) ^ (-(κ : ℤ) + 2) *
            expectPMF ℓ (fun x ↦ √((scaleDigraph m_max ℓ κ).outDegree x : ℝ)) +
          2 * (k : ℝ) * (m_max : ℝ) ^ 3 * (2 : ℝ) ^ (-(K_cut : ℤ)) := by
      have h1 := expectPMF_mono ℓ hpt_comb
      rw [expectPMF_add, expectPMF_add, expectPMF_const_mul, expectPMF_const] at h1
      refine h1.trans_eq ?_
      congr 2
      simp_rw [expectPMF_def, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun κ _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
    have htail_small :
        6 * (m_max : ℝ) * Real.log ((k : ℝ) + 2) *
          (2 * (k : ℝ) * (m_max : ℝ) ^ 3 * (2 : ℝ) ^ (-(K_cut : ℤ))) ≤ β / 2 := by
      have hlog_le : Real.log ((k : ℝ) + 2) ≤ 2 * (k : ℝ) := by
        have h1 : Real.log ((k : ℝ) + 2) ≤ ((k : ℝ) + 2) - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
        linarith
      have hpow_bound : 24 * (k : ℝ) ^ 2 * (m_max : ℝ) ^ 4 ≤ 24 * X ^ 4 * β := by
        have h4 : (k : ℝ) ^ 2 * (m_max : ℝ) ^ 4 ≤ X ^ 4 * β := by
          have hpow4 : X ^ 4 * β = (k : ℝ) ^ 4 * (m_max : ℝ) ^ 4 / β ^ 3 := by
            dsimp only [X]; field_simp [hβ_pos.ne']
          rw [hpow4, le_div_iff₀ (pow_pos hβ_pos 3)]
          have hk2 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 4 := by
            have : 1 ≤ (k : ℝ) ^ 2 := one_le_pow₀ hk_real
            nlinarith
          have hβ3 : β ^ 3 ≤ 1 := pow_le_one₀ hβ_pos.le hβ_le1
          have hm4 : (0 : ℝ) ≤ (m_max : ℝ) ^ 4 := pow_nonneg (Nat.cast_nonneg m_max) 4
          nlinarith [mul_nonneg (sq_nonneg (k : ℝ)) hm4]
        linarith
      have h48 : 48 * X ^ 4 ≤ (2 : ℝ) ^ K_cut := by
        have hX7 : 48 ≤ X ^ 7 := by
          have h27 : (48 : ℝ) ≤ (2 : ℝ) ^ 7 := by norm_num
          exact h27.trans (pow_le_pow_left₀ (by norm_num) hX_ge2 7)
        calc 48 * X ^ 4 ≤ X ^ 7 * X ^ 4 := mul_le_mul_of_nonneg_right hX7 (by positivity)
          _ = X ^ 11 := by ring
          _ ≤ (2 : ℝ) ^ K_cut := hpow2_ge
      calc 6 * (m_max : ℝ) * Real.log ((k : ℝ) + 2) *
            (2 * (k : ℝ) * (m_max : ℝ) ^ 3 * (2 : ℝ) ^ (-(K_cut : ℤ)))
          ≤ 6 * (m_max : ℝ) * (2 * (k : ℝ)) *
              (2 * (k : ℝ) * (m_max : ℝ) ^ 3 * (2 : ℝ) ^ (-(K_cut : ℤ))) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le (by positivity))
              (by positivity)
        _ = 24 * (k : ℝ) ^ 2 * (m_max : ℝ) ^ 4 * (2 : ℝ) ^ (-(K_cut : ℤ)) := by ring
        _ ≤ (24 * X ^ 4 * β) * (2 : ℝ) ^ (-(K_cut : ℤ)) :=
            mul_le_mul_of_nonneg_right hpow_bound (by positivity)
        _ = (24 * X ^ 4 / (2 : ℝ) ^ K_cut) * β := by
            rw [zpow_neg, zpow_natCast]; ring
        _ ≤ (24 * X ^ 4 / (48 * X ^ 4)) * β := by
            refine mul_le_mul_of_nonneg_right ?_ hβ_pos.le
            exact div_le_div_of_nonneg_left (by positivity) (by positivity) h48
        _ = β / 2 := by
            have hX4_ne : X ^ 4 ≠ 0 := (pow_pos hX_pos 4).ne'
            field_simp [hX4_ne]
            ring
    have hhalf : β / 2 ≤ 6 * (m_max : ℝ) * Real.log ((k : ℝ) + 2) *
        ((m_max : ℝ) ^ (3 / 2 : ℝ) *
          expectPMF ℓ (fun x ↦ √((unevenDigraph m_max ℓ).outDegree x : ℝ)) +
        ∑ κ ∈ Finset.Icc 1 K_cut, 2 * (m_max : ℝ) ^ (-(κ : ℤ) + 2) *
          expectPMF ℓ (fun x ↦ √((scaleDigraph m_max ℓ κ).outDegree x : ℝ))) := by
      have h1 := hbern.trans (mul_le_mul_of_nonneg_left hexp_comb (by positivity))
      rw [mul_add] at h1
      linarith
    by_cases hcase1 : β / 4 ≤ 6 * (m_max : ℝ) * Real.log ((k : ℝ) + 2) *
        ((m_max : ℝ) ^ (3 / 2 : ℝ) *
          expectPMF ℓ (fun x ↦ √((unevenDigraph m_max ℓ).outDegree x : ℝ)))
    · left
      have hrpow : (m_max : ℝ) * (m_max : ℝ) ^ (3 / 2 : ℝ) = (m_max : ℝ) ^ (5 / 2 : ℝ) := by
        have h1 : (m_max : ℝ) * (m_max : ℝ) ^ (3 / 2 : ℝ) =
            (m_max : ℝ) ^ (1 : ℝ) * (m_max : ℝ) ^ (3 / 2 : ℝ) := by rw [Real.rpow_one]
        rw [h1, ← Real.rpow_add (by positivity)]
        norm_num
      rw [div_le_iff₀ (by positivity)]
      calc β = 4 * (β / 4) := by ring
        _ ≤ 4 * (6 * (m_max : ℝ) * Real.log ((k : ℝ) + 2) *
              ((m_max : ℝ) ^ (3 / 2 : ℝ) *
                expectPMF ℓ (fun x ↦ √((unevenDigraph m_max ℓ).outDegree x : ℝ)))) :=
            by linarith
        _ = expectPMF ℓ (fun x ↦ √((unevenDigraph m_max ℓ).outDegree x : ℝ)) *
              (24 * ((m_max : ℝ) * (m_max : ℝ) ^ (3 / 2 : ℝ)) * Real.log ((k : ℝ) + 2)) := by
            ring
        _ = expectPMF ℓ (fun x ↦ √((unevenDigraph m_max ℓ).outDegree x : ℝ)) *
              (24 * (m_max : ℝ) ^ (5 / 2 : ℝ) * Real.log ((k : ℝ) + 2)) := by
            rw [hrpow]
    · right
      push Not at hcase1
      have hcase2 : β / 4 ≤ 6 * (m_max : ℝ) * Real.log ((k : ℝ) + 2) *
          ∑ κ ∈ Finset.Icc 1 K_cut, 2 * (m_max : ℝ) ^ (-(κ : ℤ) + 2) *
            expectPMF ℓ (fun x ↦ √((scaleDigraph m_max ℓ κ).outDegree x : ℝ)) := by
        rw [mul_add] at hhalf
        linarith
      have hne : (Finset.Icc 1 K_cut).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hKcut_ge1⟩⟩
      have hcard : (Finset.Icc 1 K_cut).card = K_cut := by simp
      have hsum_ge : β / (24 * (m_max : ℝ) * Real.log ((k : ℝ) + 2)) ≤
          ∑ κ ∈ Finset.Icc 1 K_cut, 2 * (m_max : ℝ) ^ (-(κ : ℤ) + 2) *
            expectPMF ℓ (fun x ↦ √((scaleDigraph m_max ℓ κ).outDegree x : ℝ)) := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      obtain ⟨κ, hκ_mem, hκ_ge⟩ : ∃ κ ∈ Finset.Icc 1 K_cut,
          β / (24 * (m_max : ℝ) * Real.log ((k : ℝ) + 2) * (K_cut : ℝ)) ≤
            2 * (m_max : ℝ) ^ (-(κ : ℤ) + 2) *
              expectPMF ℓ (fun x ↦ √((scaleDigraph m_max ℓ κ).outDegree x : ℝ)) := by
        by_contra hall
        push Not at hall
        have hlt := Finset.sum_lt_sum_of_nonempty hne hall
        simp only [Finset.sum_const, hcard, nsmul_eq_mul] at hlt
        have hK_ne : (K_cut : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have heq : (K_cut : ℝ) * (β / (24 * (m_max : ℝ) * Real.log ((k : ℝ) + 2) * (K_cut : ℝ))) =
            β / (24 * (m_max : ℝ) * Real.log ((k : ℝ) + 2)) := by
          field_simp [hK_ne]
        linarith
      have hκ_bounds := Finset.mem_Icc.mp hκ_mem
      refine ⟨hβ_pos, hk_pos, κ, hκ_bounds.1, ?_, ?_⟩
      · have hle : (κ : ℝ) ≤ (K_cut : ℝ) := by exact_mod_cast hκ_bounds.2
        exact hle.trans hKcut_lt.le
      · have hden_pos : 0 < 2 * (m_max : ℝ) ^ (-(κ : ℤ) + 2) := by positivity
        have hm_ne : (m_max : ℝ) ≠ 0 := by linarith
        have hκ_div : (m_max : ℝ) ^ κ * β /
            (48 * (m_max : ℝ) ^ 3 * Real.log ((k : ℝ) + 2) * (K_cut : ℝ)) ≤
            expectPMF ℓ (fun x ↦ √((scaleDigraph m_max ℓ κ).outDegree x : ℝ)) := by
          have h1 := div_le_div_of_nonneg_right hκ_ge hden_pos.le
          have h2 : 2 * (m_max : ℝ) ^ (-(κ : ℤ) + 2) *
              expectPMF ℓ (fun x ↦ √((scaleDigraph m_max ℓ κ).outDegree x : ℝ)) /
              (2 * (m_max : ℝ) ^ (-(κ : ℤ) + 2)) =
              expectPMF ℓ (fun x ↦ √((scaleDigraph m_max ℓ κ).outDegree x : ℝ)) :=
            mul_div_cancel_left₀ _ hden_pos.ne'
          rw [h2] at h1
          refine le_trans ?_ h1
          have hpow_eq : (m_max : ℝ) ^ (-(κ : ℤ) + 2) =
              (m_max : ℝ) ^ 2 / (m_max : ℝ) ^ κ := by
            rw [show -(κ : ℤ) + 2 = (2 : ℤ) - (κ : ℤ) by ring, zpow_sub₀ hm_ne,
              zpow_natCast, zpow_ofNat]
          rw [hpow_eq, div_div]
          have hpow_ne : (m_max : ℝ) ^ κ ≠ 0 := pow_ne_zero κ hm_ne
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          apply le_of_eq
          field_simp [hpow_ne]
          ring
        refine le_trans ?_ hκ_div
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        have h1152 : (48 : ℝ) * (m_max : ℝ) ^ 3 * Real.log ((k : ℝ) + 2) * (K_cut : ℝ) ≤
            1152 * (m_max : ℝ) ^ 3 * Real.log ((k : ℝ) + 2) * Real.log X := by
          have hK_le : 48 * (K_cut : ℝ) ≤ 1152 * Real.log X := by linarith
          calc 48 * (m_max : ℝ) ^ 3 * Real.log ((k : ℝ) + 2) * (K_cut : ℝ)
              = (m_max : ℝ) ^ 3 * Real.log ((k : ℝ) + 2) * (48 * (K_cut : ℝ)) := by ring
            _ ≤ (m_max : ℝ) ^ 3 * Real.log ((k : ℝ) + 2) * (1152 * Real.log X) :=
                mul_le_mul_of_nonneg_left hK_le (by positivity)
            _ = 1152 * (m_max : ℝ) ^ 3 * Real.log ((k : ℝ) + 2) * Real.log X := by ring
        exact h1152

end BernsteinAndLemma36

end Papers.arxiv_2302_09013
