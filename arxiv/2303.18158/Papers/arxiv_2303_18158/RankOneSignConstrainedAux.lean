/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soroosh Shafiee, Fatma Kılınç-Karzan,
   "Constrained Optimization of Rank-One Functions with Indicator Variables", arXiv:2303.18158
   (v1), https://arxiv.org/abs/2303.18158. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_18158.ProblemSets
public import Papers.arxiv_2303_18158.SignConstrainedBinaryPolyhedra
import Mathlib.Analysis.Convex.Caratheodory

/-!
# Auxiliary Lifted Sets and Convex-Hull Lifting for Sign-Constrained Rank-One Sets

This module develops the recession-direction lemma, lifted auxiliary sets, and convex-hull lifting
needed for the sign-constrained rank-one mixed-binary closed convex hull theorem in Section 3.3 of
Soroosh Shafiee and Fatma Kılınç-Karzan (`sections/`):

1. **Recession directions**: any sign-constrained vector $\bar x$ orthogonal to $a$ is a recession
   direction of $\mathrm{cl}\,\mathrm{conv}(\mathcal{T})$ via pairwise cancellation across
   $K_{>} = \{k : a_k \bar x_k > 0\}$ and $K_{<} = \{k : a_k \bar x_k < 0\}$
   (`Papers.arxiv_2303_18158.add_mem_closure_convexHull_rankOneSet_of_signConstrained`).
2. **Auxiliary lifted sets**: `Papers.arxiv_2303_18158.rankOneSignHat` ($\widehat{\mathcal{T}}$)
   and `Papers.arxiv_2303_18158.rankOneSignBar` ($\overline{\mathcal{T}}_s$), together with the
   equivalence
   $\mathrm{cl}\,\mathrm{conv}(\mathcal{T}) = \mathrm{cl}\,\mathrm{conv}(\overline{\mathcal{T}}_s)$
   (`Papers.arxiv_2303_18158.closure_convexHull_rankOneSet_eq_signBar`).
3. **Convex-hull lifting**: exact commutation of $\mathrm{conv}$ with the rank-one linear link
   $a^\top s = a^\top x$ and epigraph sum link $\mathbf{1}^\top t = \tau$ via iterative rounding
   (`Papers.arxiv_2303_18158.convexHull_rankOneSignBar`).

## Main declarations

* `Papers.arxiv_2303_18158.add_mem_closure_convexHull_rankOneSet_of_signConstrained`: recession
  invariance along `{xbar ∈ signConstrainedSpace I | ∑ i, a i * xbar i = 0}`.
* `Papers.arxiv_2303_18158.rankOneSignHat`, `Papers.arxiv_2303_18158.rankOneSignHat_def`,
  `Papers.arxiv_2303_18158.mem_rankOneSignHat_iff`: auxiliary lifted set $\widehat{\mathcal{T}}$.
* `Papers.arxiv_2303_18158.rankOneSignBar`, `Papers.arxiv_2303_18158.rankOneSignBar_def`,
  `Papers.arxiv_2303_18158.mem_rankOneSignBar_iff`: projected auxiliary set
  $\overline{\mathcal{T}}_s$.
* `Papers.arxiv_2303_18158.closure_convexHull_rankOneSet_eq_signBar`: equality of closed convex
  hulls of `rankOneSet` and `rankOneSignBar`.
* `Papers.arxiv_2303_18158.convexHull_rankOneSignBar`: exact convex-hull lifting from
  `rankOneSignHat` to `rankOneSignBar`.

## Source correspondence

Read against `sections/application.tex` (ll. 417–592):
* `\label{asmp:nonnegative}` (ll. 417–420): standing hypotheses for this module.
* `\label{lem:rec:T:nonnegative}` (ll. 453–482):
  `Papers.arxiv_2303_18158.add_mem_closure_convexHull_rankOneSet_of_signConstrained`.
* `\eqref{eq:T:hat}` and `\overline{\mathcal{T}}_s` (ll. 484–498):
  `Papers.arxiv_2303_18158.rankOneSignHat`, `Papers.arxiv_2303_18158.rankOneSignBar`.
* `\label{prop:nonnegative}` (ll. 500–538):
  `Papers.arxiv_2303_18158.closure_convexHull_rankOneSet_eq_signBar`.
* `\label{lem:conv}` (ll. 541–592):
  `Papers.arxiv_2303_18158.convexHull_rankOneSignBar`.

## Formalization Notes

1. `sections/application.tex` (l. 475, proof of `\label{lem:rec:T:nonnegative}`): states
   $(0, \lambda \mathbf{x}^{kl}, \mathbf{z}^{kl}) \in \mathcal{T}$ for every
   $\lambda \in \mathbb{R}$, whereas sign-constrained membership $\lambda \mathbf{x}^{kl} \in
   \mathcal{X}$ requires $\lambda \ge 0$ (which suffices for the $\lambda \to +\infty$ limit).
2. `sections/application.tex` (ll. 513, 525, proof of `\label{prop:nonnegative}`): when
   $a^\top x = 0$, setting $t = \mathbf{0}$ only enforces $\mathbf{1}^\top t \le \tau$ rather than
   $\mathbf{1}^\top t = \tau$ (similarly $t^k = h(a^\top \hat x^k) e_k$ when $a^\top x \ne 0$).
   Using $t = \tau e_{i_0}$ (for any $i_0 \in \iota$) and $\hat t^k = \tau e_k$ yields exact
   equality $\mathbf{1}^\top t = \tau$ while preserving $h(a_i s_i) \le t_i$ via $h(0) = 0$.
-/

public section
noncomputable section

namespace Papers.arxiv_2303_18158

open Filter Set Topology
open scoped BigOperators

/-! ### Recession Directions of the Sign-Constrained Rank-One Set -/

section RecessionDirection

private lemma exists_pairwise_ray_decomp_of_signConstrained {ι : Type*} [Fintype ι]
    {I : Set ι} {Z : Set (ι → ℝ)} (hZ_pair : ∀ i j : ι, ∃ z ∈ Z, z i = 1 ∧ z j = 1)
    {a : ι → ℝ} (ha : ∀ i, a i ≠ 0) {h : ℝ → EReal} (hh0 : h 0 = 0)
    {xbar : ι → ℝ} (hxbar_mem : xbar ∈ signConstrainedSpace I)
    (hxbar_orth : ∑ i, a i * xbar i = 0) (hpos_ex : ∃ k, 0 < a k * xbar k) :
    ∃ (Kpos Kneg : Finset ι) (xkl zkl : ι → ι → (ι → ℝ)),
      Kpos.Nonempty ∧ Kneg.Nonempty ∧
      (∑ k ∈ Kpos, ∑ l ∈ Kneg, xkl k l = xbar) ∧
      ∀ k ∈ Kpos, ∀ l ∈ Kneg, ∀ r : ℝ, 0 ≤ r →
        ((0 : ℝ), r • xkl k l, zkl k l) ∈ rankOneSet (signConstrainedSpace I) Z a h := by
  classical
  let Kpos : Finset ι := Finset.univ.filter fun k ↦ 0 < a k * xbar k
  let Kneg : Finset ι := Finset.univ.filter fun k ↦ a k * xbar k < 0
  let Spos : ℝ := ∑ q ∈ Kpos, a q * xbar q
  let Sneg : ℝ := ∑ j ∈ Kneg, a j * xbar j
  have hdisj : Disjoint Kpos Kneg := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
  have hSpos_add_Sneg : Spos + Sneg = 0 := by
    rw [← Finset.sum_union hdisj, ← hxbar_orth]
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Kpos, Kneg,
      not_or, not_lt] at hi
    exact le_antisymm hi.1 hi.2
  have hKpos_ne : Kpos.Nonempty := by
    obtain ⟨k₀, hk₀⟩ := hpos_ex
    exact ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, hk₀⟩⟩
  have hSpos_pos : 0 < Spos :=
    Finset.sum_pos (fun q hq ↦ (Finset.mem_filter.mp hq).2) hKpos_ne
  have hSneg_neg : Sneg < 0 := by linarith
  have hKneg_ne : Kneg.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp [Sneg, hne] at hSneg_neg
  let eVec : ι → (ι → ℝ) := fun idx ↦ Pi.single idx (1 : ℝ)
  let xkl : ι → ι → (ι → ℝ) := fun k l ↦
    (a l * xbar l * xbar k / Sneg) • eVec k + (a k * xbar k * xbar l / Spos) • eVec l
  choose zkl hzkl_mem hzkl_k hzkl_l using hZ_pair
  have hxkl_orth : ∀ k ∈ Kpos, ∀ l ∈ Kneg, ∑ i, a i * xkl k l i = 0 := fun k _ l _ ↦ by
    have hsum_single (idx : ι) (c : ℝ) : ∑ i, a i * (c • eVec idx) i = a idx * c := by
      rw [Finset.sum_eq_single idx]
      · simp [eVec]
      · intro i _ hi; simp [eVec, Pi.single_eq_of_ne hi]
      · intro hmem; exact (hmem (Finset.mem_univ idx)).elim
    simp only [xkl, Pi.add_apply, mul_add, Finset.sum_add_distrib, hsum_single]
    rw [show Sneg = -Spos by linarith]
    field_simp [hSpos_pos.ne']
    ring
  have hxkl_sign : ∀ k ∈ Kpos, ∀ l ∈ Kneg, xkl k l ∈ signConstrainedSpace I := by
    intro k hk l hl
    rw [mem_signConstrainedSpace_iff]
    intro i hi
    have hxk_ge : 0 ≤ a l * xbar l / Sneg :=
      div_nonneg_of_nonpos (Finset.mem_filter.mp hl).2.le hSneg_neg.le
    have hxl_ge : 0 ≤ a k * xbar k / Spos :=
      div_nonneg (Finset.mem_filter.mp hk).2.le hSpos_pos.le
    simp only [xkl, Pi.add_apply, Pi.smul_apply, smul_eq_mul, eVec]
    refine add_nonneg ?_ ?_
    · by_cases hik : i = k
      · subst hik
        rw [Pi.single_eq_same, mul_one, mul_div_right_comm]
        exact mul_nonneg hxk_ge (mem_signConstrainedSpace_iff.mp hxbar_mem i hi)
      · simp [Pi.single_eq_of_ne hik]
    · by_cases hil : i = l
      · subst hil
        rw [Pi.single_eq_same, mul_one, mul_div_right_comm]
        exact mul_nonneg hxl_ge (mem_signConstrainedSpace_iff.mp hxbar_mem i hi)
      · simp [Pi.single_eq_of_ne hil]
  have hxkl_sum : ∑ k ∈ Kpos, ∑ l ∈ Kneg, xkl k l = xbar := by
    ext i
    simp only [Finset.sum_apply, xkl, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib]
    have hterm1 : ∑ k ∈ Kpos, ∑ l ∈ Kneg, a l * xbar l * xbar k / Sneg * eVec k i =
        ∑ k ∈ Kpos, xbar k * eVec k i := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hrw : ∀ l ∈ Kneg, a l * xbar l * xbar k / Sneg * eVec k i =
          (a l * xbar l) * (xbar k / Sneg * eVec k i) := fun l _ ↦ by ring
      rw [Finset.sum_congr rfl hrw, ← Finset.sum_mul]
      change Sneg * (xbar k / Sneg * eVec k i) = _
      field_simp [hSneg_neg.ne]
    have hterm2 : ∑ k ∈ Kpos, ∑ l ∈ Kneg, a k * xbar k * xbar l / Spos * eVec l i =
        ∑ l ∈ Kneg, xbar l * eVec l i := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hrw : ∀ k ∈ Kpos, a k * xbar k * xbar l / Spos * eVec l i =
          (a k * xbar k) * (xbar l / Spos * eVec l i) := fun k _ ↦ by ring
      rw [Finset.sum_congr rfl hrw, ← Finset.sum_mul]
      change Spos * (xbar l / Spos * eVec l i) = _
      field_simp [hSpos_pos.ne']
    rw [hterm1, hterm2, ← Finset.sum_union hdisj]
    by_cases hi : i ∈ Kpos ∪ Kneg
    · rw [Finset.sum_eq_single i]
      · simp [eVec]
      · intro k _ hki; simp [eVec, Pi.single_eq_of_ne (Ne.symm hki)]
      · intro hnot; exact (hnot hi).elim
    · have hzero : ∑ k ∈ Kpos ∪ Kneg, xbar k * eVec k i = 0 := Finset.sum_eq_zero fun k hk ↦ by
        simp [eVec, Pi.single_eq_of_ne (fun heq : i = k ↦ hi (heq ▸ hk))]
      rw [hzero]
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Kpos, Kneg,
        not_or, not_lt] at hi
      exact ((mul_eq_zero.mp (le_antisymm hi.1 hi.2)).resolve_left (ha i)).symm
  refine ⟨Kpos, Kneg, xkl, zkl, hKpos_ne, hKneg_ne, hxkl_sum, fun k hk l hl r hr ↦ ?_⟩
  rw [mem_rankOneSet_iff]
  refine ⟨smul_mem_signConstrainedSpace hr (hxkl_sign k hk l hl), hzkl_mem k l, ?_, fun i ↦ ?_⟩
  · have hsum0 : ∑ i, a i * (r • xkl k l) i = 0 := by
      have hrw : ∀ i, a i * (r • xkl k l) i = r * (a i * xkl k l i) := fun i ↦ by
        simp only [Pi.smul_apply, smul_eq_mul]; ring
      simp only [hrw, ← Finset.mul_sum, hxkl_orth k hk l hl, mul_zero]
    rw [hsum0, hh0, EReal.coe_zero]
  · by_cases hik : i = k
    · subst hik; simp [hzkl_k i l]
    · by_cases hil : i = l
      · subst hil; simp [hzkl_l k i]
      · simp [xkl, eVec, Pi.single_eq_of_ne hik, Pi.single_eq_of_ne hil]

/-- For a sign-constrained rank-one mixed-binary set under pairwise co-occurrence of `Z`, nonzero
weights `a`, and `h 0 = 0`, every vector `xbar ∈ signConstrainedSpace I` satisfying
`∑ i, a i * xbar i = 0` is a recession direction of
`closure (convexHull ℝ (rankOneSet (signConstrainedSpace I) Z a h))`. -/
theorem add_mem_closure_convexHull_rankOneSet_of_signConstrained {ι : Type*} [Fintype ι]
    {I : Set ι} {Z : Set (ι → ℝ)} (hZ_pair : ∀ i j : ι, ∃ z ∈ Z, z i = 1 ∧ z j = 1)
    {a : ι → ℝ} (ha : ∀ i, a i ≠ 0) {h : ℝ → EReal} (hh0 : h 0 = 0)
    {p : ℝ × (ι → ℝ) × (ι → ℝ)}
    (hp : p ∈ closure (convexHull ℝ (rankOneSet (signConstrainedSpace I) Z a h)))
    {xbar : ι → ℝ} (hxbar_mem : xbar ∈ signConstrainedSpace I)
    (hxbar_orth : ∑ i, a i * xbar i = 0) :
    (p.1, p.2.1 + xbar, p.2.2) ∈
      closure (convexHull ℝ (rankOneSet (signConstrainedSpace I) Z a h)) := by
  classical
  let T := rankOneSet (signConstrainedSpace I) Z a h
  by_cases hpos_ex : ∃ k, 0 < a k * xbar k
  · obtain ⟨Kpos, Kneg, xkl, zkl, hKpos_ne, hKneg_ne, hxkl_sum, hT_mem⟩ :=
      exists_pairwise_ray_decomp_of_signConstrained hZ_pair ha hh0 hxbar_mem hxbar_orth hpos_ex
    let κ : ℝ := (Kpos.card : ℝ) * (Kneg.card : ℝ)
    let fam : ℝ → ℝ × (ι → ℝ) × (ι → ℝ) := fun r ↦
      ((r - κ) / r) • p + ∑ k ∈ Kpos, ∑ l ∈ Kneg, r⁻¹ • ((0 : ℝ), r • xkl k l, zkl k l)
    have hfam_eq : ∀ {r : ℝ}, 0 < r →
        fam r = (((r - κ) / r) * p.1,
          ((r - κ) / r) • p.2.1 + xbar,
          ((r - κ) / r) • p.2.2 + r⁻¹ • ∑ k ∈ Kpos, ∑ l ∈ Kneg, zkl k l) := by
      intro r hr
      refine Prod.ext (by simp [fam, Prod.fst_sum]) (Prod.ext ?_ ?_)
      · simp only [fam, Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, Prod.snd_sum,
          Prod.fst_sum, smul_smul, inv_mul_cancel₀ hr.ne', one_smul, hxkl_sum]
      · simp only [fam, Prod.snd_add, Prod.smul_snd, Prod.snd_sum, Finset.smul_sum]
    have hcoeff_lim : Tendsto (fun r : ℝ ↦ (r - κ) / r) atTop (𝓝 1) := by
      have heq : ∀ᶠ r : ℝ in atTop, (r - κ) / r = 1 - κ * r⁻¹ :=
        (eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ by field_simp [hr.ne']
      refine Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
      simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.const_mul κ)
    have hlim : Tendsto fam atTop (𝓝 (p.1, p.2.1 + xbar, p.2.2)) := by
      have h1 : Tendsto (fun r : ℝ ↦ ((r - κ) / r) * p.1) atTop (𝓝 p.1) := by
        simpa using hcoeff_lim.mul_const p.1
      have h2 : Tendsto (fun r : ℝ ↦ ((r - κ) / r) • p.2.1 + xbar) atTop (𝓝 (p.2.1 + xbar)) := by
        simpa using (hcoeff_lim.smul_const p.2.1).add tendsto_const_nhds
      have h3 : Tendsto (fun r : ℝ ↦
          ((r - κ) / r) • p.2.2 + r⁻¹ • ∑ k ∈ Kpos, ∑ l ∈ Kneg, zkl k l) atTop (𝓝 p.2.2) := by
        have h3b : Tendsto (fun r : ℝ ↦ r⁻¹ • ∑ k ∈ Kpos, ∑ l ∈ Kneg, zkl k l) atTop (𝓝 0) := by
          simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const (∑ k ∈ Kpos, ∑ l ∈ Kneg, zkl k l)
        simpa using (hcoeff_lim.smul_const p.2.2).add h3b
      exact (h1.prodMk_nhds (h2.prodMk_nhds h3)).congr'
        ((eventually_gt_atTop (0 : ℝ)).mono fun _ hr ↦ (hfam_eq hr).symm)
    refine isClosed_closure.mem_of_tendsto hlim ?_
    filter_upwards [eventually_gt_atTop (max κ 0)] with r hr
    have hr_pos : 0 < r := (le_max_right κ 0).trans_lt hr
    have hr_gt_κ : κ < r := (le_max_left κ 0).trans_lt hr
    have hκ_pos : 0 < κ := mul_pos (Nat.cast_pos.mpr hKpos_ne.card_pos)
      (Nat.cast_pos.mpr hKneg_ne.card_pos)
    let avg : ℝ × (ι → ℝ) × (ι → ℝ) :=
      κ⁻¹ • ∑ k ∈ Kpos, ∑ l ∈ Kneg, ((0 : ℝ), r • xkl k l, zkl k l)
    have havg_mem : avg ∈ closure (convexHull ℝ T) := by
      have havg_eq : avg = ∑ p_idx ∈ Kpos ×ˢ Kneg,
          κ⁻¹ • ((0 : ℝ), r • xkl p_idx.1 p_idx.2, zkl p_idx.1 p_idx.2) := by
        simp only [avg, Finset.sum_product, Finset.smul_sum]
      rw [havg_eq]
      refine (convex_convexHull ℝ T).closure.sum_mem (fun _ _ ↦ (inv_pos.mpr hκ_pos).le) ?_
        fun q hq ↦ subset_closure (subset_convexHull ℝ T
          (hT_mem q.1 (Finset.mem_product.mp hq).1 q.2 (Finset.mem_product.mp hq).2 r hr_pos.le))
      rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul, Nat.cast_mul]
      exact mul_inv_cancel₀ hκ_pos.ne'
    have hfam_comb : fam r = ((r - κ) / r) • p + (κ / r) • avg := by
      simp only [fam, avg, smul_smul, Finset.smul_sum]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      congr 1; field_simp [hκ_pos.ne', hr_pos.ne']
    rw [hfam_comb]
    exact (convex_convexHull ℝ T).closure hp havg_mem
      (div_nonneg (sub_nonneg.mpr hr_gt_κ.le) hr_pos.le)
      (div_nonneg hκ_pos.le hr_pos.le) (by field_simp [hr_pos.ne']; ring)
  · push Not at hpos_ex
    have hneg_sum : ∑ i, -(a i * xbar i) = 0 := by
      rw [Finset.sum_neg_distrib, hxbar_orth, neg_zero]
    have hxbar0 : xbar = 0 := funext fun i ↦ by
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ neg_nonneg.mpr (hpos_ex k)).mp
        hneg_sum i (Finset.mem_univ i)
      exact (mul_eq_zero.mp (neg_eq_zero.mp hi)).resolve_left (ha i)
    simpa [hxbar0] using hp

end RecessionDirection

/-! ### Auxiliary Lifted Sets `rankOneSignHat` and `rankOneSignBar` -/

section AuxiliarySets

/-- The lifted mixed-binary set $\widehat{\mathcal{T}}$ for sign-constrained rank-one functions:
five-tuples `(x, z, s, w, t)` with `x, s ∈ signConstrainedSpace I`,
`h (a i * s i) ≤ (t i : EReal)`, `s i * (1 - w i) = 0`, `(w, z) ∈ omegaSet Z`, and
`s i ≤ x i` for all `i ∈ I`. -/
def rankOneSignHat {ι : Type*} [Fintype ι] (I : Set ι) (Z : Set (ι → ℝ)) (a : ι → ℝ)
    (h : ℝ → EReal) :
    Set ((ι → ℝ) × (ι → ℝ) × (ι → ℝ) × (ι → ℝ) × (ι → ℝ)) :=
  {q | q.1 ∈ signConstrainedSpace I ∧ q.2.2.1 ∈ signConstrainedSpace I ∧
    (∀ i, h (a i * q.2.2.1 i) ≤ (q.2.2.2.2 i : EReal)) ∧
    (∀ i, q.2.2.1 i * (1 - q.2.2.2.1 i) = 0) ∧
    (q.2.2.2.1, q.2.1) ∈ omegaSet Z ∧
    ∀ i ∈ I, q.2.2.1 i ≤ q.1 i}

/-- Defining set presentation of `rankOneSignHat`. -/
theorem rankOneSignHat_def {ι : Type*} [Fintype ι] (I : Set ι) (Z : Set (ι → ℝ)) (a : ι → ℝ)
    (h : ℝ → EReal) :
    rankOneSignHat I Z a h =
      {q | q.1 ∈ signConstrainedSpace I ∧ q.2.2.1 ∈ signConstrainedSpace I ∧
        (∀ i, h (a i * q.2.2.1 i) ≤ (q.2.2.2.2 i : EReal)) ∧
        (∀ i, q.2.2.1 i * (1 - q.2.2.2.1 i) = 0) ∧
        (q.2.2.2.1, q.2.1) ∈ omegaSet Z ∧
        ∀ i ∈ I, q.2.2.1 i ≤ q.1 i} := by
  rfl

/-- Membership characterization for `rankOneSignHat`. -/
@[simp, grind =]
theorem mem_rankOneSignHat_iff {ι : Type*} [Fintype ι] {I : Set ι} {Z : Set (ι → ℝ)}
    {a : ι → ℝ} {h : ℝ → EReal}
    {q : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) × (ι → ℝ) × (ι → ℝ)} :
    q ∈ rankOneSignHat I Z a h ↔
      q.1 ∈ signConstrainedSpace I ∧ q.2.2.1 ∈ signConstrainedSpace I ∧
        (∀ i, h (a i * q.2.2.1 i) ≤ (q.2.2.2.2 i : EReal)) ∧
        (∀ i, q.2.2.1 i * (1 - q.2.2.2.1 i) = 0) ∧
        (q.2.2.2.1, q.2.1) ∈ omegaSet Z ∧
        ∀ i ∈ I, q.2.2.1 i ≤ q.1 i :=
  Iff.rfl

/-- The projected auxiliary mixed-binary set $\overline{\mathcal{T}}_s$: triples `(τ, x, z)` for
which there exist `s, w, t` with `(x, z, s, w, t) ∈ rankOneSignHat I Z a h`,
`∑ i, a i * x i = ∑ i, a i * s i`, and `∑ i, t i = τ`. -/
def rankOneSignBar {ι : Type*} [Fintype ι] (I : Set ι) (Z : Set (ι → ℝ)) (a : ι → ℝ)
    (h : ℝ → EReal) : Set (ℝ × (ι → ℝ) × (ι → ℝ)) :=
  {p | ∃ s w t, (p.2.1, p.2.2, s, w, t) ∈ rankOneSignHat I Z a h ∧
    ∑ i, a i * p.2.1 i = ∑ i, a i * s i ∧ ∑ i, t i = p.1}

/-- Defining set presentation of `rankOneSignBar`. -/
theorem rankOneSignBar_def {ι : Type*} [Fintype ι] (I : Set ι) (Z : Set (ι → ℝ)) (a : ι → ℝ)
    (h : ℝ → EReal) :
    rankOneSignBar I Z a h =
      {p | ∃ s w t, (p.2.1, p.2.2, s, w, t) ∈ rankOneSignHat I Z a h ∧
        ∑ i, a i * p.2.1 i = ∑ i, a i * s i ∧ ∑ i, t i = p.1} := by
  rfl

/-- Membership characterization for `rankOneSignBar`. -/
@[simp, grind =]
theorem mem_rankOneSignBar_iff {ι : Type*} [Fintype ι] {I : Set ι} {Z : Set (ι → ℝ)}
    {a : ι → ℝ} {h : ℝ → EReal} {p : ℝ × (ι → ℝ) × (ι → ℝ)} :
    p ∈ rankOneSignBar I Z a h ↔
      ∃ s w t, (p.2.1, p.2.2, s, w, t) ∈ rankOneSignHat I Z a h ∧
        ∑ i, a i * p.2.1 i = ∑ i, a i * s i ∧ ∑ i, t i = p.1 :=
  Iff.rfl

end AuxiliarySets

/-! ### Equivalence of Closed Convex Hulls of `rankOneSet` and `rankOneSignBar` -/

section SignBarEquivalence

private lemma ereal_coe_sum_univ {ι : Type*} [Fintype ι] (t : ι → ℝ) :
    ∑ i : ι, (t i : EReal) = ((∑ i : ι, t i : ℝ) : EReal) := by
  classical
  have haux : ∀ s : Finset ι, ∑ i ∈ s, (t i : EReal) = ((∑ i ∈ s, t i : ℝ) : EReal) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, EReal.coe_add]
  exact haux Finset.univ

private lemma xhat_mem_rankOneSignBar_of_rankOneSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    {I : Set ι} {Z : Set (ι → ℝ)} (hZ_sub : Z ⊆ binaryCube ι)
    {a : ι → ℝ} (ha : ∀ i, a i ≠ 0) {h : ℝ → EReal} (hh0 : h 0 = 0)
    {τ : ℝ} {x z : ι → ℝ} (hx_ge : ∀ i ∈ I, 0 ≤ x i) (hz_mem : z ∈ Z)
    (hh_le : h (∑ i, a i * x i) ≤ (τ : EReal)) (hcomp : ∀ i, x i * (1 - z i) = 0)
    (Kpos : Finset ι)
    (hKpos_spec : ∀ k, k ∈ Kpos ↔ 0 < (a k * x k) * ∑ i, a i * x i)
    (hax0 : ∑ i, a i * x i ≠ 0)
    (hadelta_ax_pos : 0 < (∑ k ∈ Kpos, a k * x k) * ∑ i, a i * x i)
    (hratio_pos : 0 < (∑ i, a i * x i) / ∑ k ∈ Kpos, a k * x k)
    (hratio_le_one : (∑ i, a i * x i) / (∑ k ∈ Kpos, a k * x k) ≤ 1)
    {k : ι} (hk : k ∈ Kpos) :
    (τ, x - (fun i ↦ if i ∈ Kpos then x i else 0) +
      ((∑ j ∈ Kpos, a j * x j) / a k) • Pi.single k (1 : ℝ), z) ∈
      rankOneSignBar I Z a h := by
  let ax : ℝ := ∑ i, a i * x i
  let δ : ι → ℝ := fun i ↦ if i ∈ Kpos then x i else 0
  let adelta : ℝ := ∑ j ∈ Kpos, a j * x j
  let eVec : ι → (ι → ℝ) := fun idx ↦ Pi.single idx (1 : ℝ)
  let xhat : ι → ℝ := x - δ + (adelta / a k) • eVec k
  let shat : ι → ℝ := (ax / a k) • eVec k
  have hadelta_ne : adelta ≠ 0 := fun h0 ↦ by
    change 0 < adelta * ax at hadelta_ax_pos
    rw [h0, zero_mul] at hadelta_ax_pos; linarith
  have hz_nonneg : ∀ i, 0 ≤ z i := fun i ↦ by
    rcases mem_binaryCube_iff.mp (hZ_sub hz_mem) i with h0 | h1 <;> linarith
  have hkx_pos : 0 < (a k * x k) * ax := (hKpos_spec k).mp hk
  have hxk_ne : x k ≠ 0 := fun hx0 ↦ by simp [hx0] at hkx_pos
  have hzk1 : z k = 1 := by
    have h1z : 1 - z k = 0 := (mul_eq_zero.mp (hcomp k)).resolve_left hxk_ne
    linarith
  have hax_ne : ax ≠ 0 := hax0
  have hratio_k_pos : 0 < (adelta / a k) / x k := by
    have h1 : 0 < adelta * ax / ((a k * x k) * ax) := div_pos hadelta_ax_pos hkx_pos
    rwa [show adelta * ax / ((a k * x k) * ax) = (adelta / a k) / x k by
      field_simp [ha k, hxk_ne, hax_ne]] at h1
  have hadelta_ak_nonneg : k ∈ I → 0 ≤ adelta / a k := fun hkI ↦ by
    have hxk_pos' : 0 < x k := lt_of_le_of_ne (hx_ge k hkI) hxk_ne.symm
    have hmul := mul_pos hratio_k_pos hxk_pos'
    rw [div_mul_cancel₀ _ hxk_ne] at hmul; exact hmul.le
  have hax_ak_nonneg : k ∈ I → 0 ≤ ax / a k := fun hkI ↦ by
    rw [show ax / a k = (ax / adelta) * (adelta / a k) by field_simp [hadelta_ne, ha k]]
    exact mul_nonneg hratio_pos.le (hadelta_ak_nonneg hkI)
  have hax_le_adelta_ak : k ∈ I → ax / a k ≤ adelta / a k := fun hkI ↦ by
    rw [show ax / a k = (ax / adelta) * (adelta / a k) by field_simp [hadelta_ne, ha k]]
    exact mul_le_of_le_one_left (hadelta_ak_nonneg hkI) hratio_le_one
  refine ⟨shat, eVec k, τ • eVec k, ?_, ?_, ?_⟩
  · rw [mem_rankOneSignHat_iff]
    refine ⟨mem_signConstrainedSpace_iff.mpr fun i hi ↦ ?_,
      mem_signConstrainedSpace_iff.mpr fun i hi ↦ ?_,
      fun i ↦ ?_, fun i ↦ ?_, ?_, fun i hi ↦ ?_⟩
    · simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hik : i = k
      · subst hik; simp only [hk, ↓reduceIte, Pi.single_eq_same, mul_one, sub_self, zero_add]
        exact hadelta_ak_nonneg hi
      · simp only [Pi.single_eq_of_ne hik, mul_zero, add_zero]
        by_cases hiK : i ∈ Kpos <;> simp [hiK, hx_ge i hi]
    · by_cases hik : i = k
      · subst hik; simp [shat, eVec, hax_ak_nonneg hi]
      · simp [shat, eVec, Pi.single_eq_of_ne hik]
    · by_cases hik : i = k
      · subst hik; simpa [shat, eVec, mul_div_cancel₀ _ (ha i)] using hh_le
      · simp [shat, eVec, Pi.single_eq_of_ne hik, hh0]
    · by_cases hik : i = k <;> simp [shat, eVec, hik]
    · rw [mem_omegaSet_iff]
      refine ⟨fun i ↦ by by_cases hik : i = k <;> simp [eVec, hik], hz_mem, by simp [eVec],
        fun i ↦ ?_⟩
      by_cases hik : i = k
      · subst hik; simp [eVec, hzk1]
      · simp [eVec, Pi.single_eq_of_ne hik, hz_nonneg i]
    · by_cases hik : i = k
      · subst hik
        simp only [shat, eVec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
          Pi.single_eq_same, smul_eq_mul, mul_one, hk, ↓reduceIte, sub_self, zero_add]
        exact hax_le_adelta_ak hi
      · simp only [shat, eVec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
          Pi.single_eq_of_ne hik, smul_eq_mul, mul_zero, add_zero]
        by_cases hiK : i ∈ Kpos <;> simp [hiK, hx_ge i hi]
  · have hadelta_δ : ∑ i, a i * δ i = adelta := by
      simp only [δ, adelta, mul_ite, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]
    have hsum_xhat : ∑ i, a i * xhat i = ax := by
      simp only [xhat, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_add,
        mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, hadelta_δ]
      have hsingle : ∑ i, a i * (adelta / a k * eVec k i) = adelta := by
        rw [Finset.sum_eq_single k (fun _ _ hi ↦ by simp [eVec, Pi.single_eq_of_ne hi])
          (fun hmem ↦ (hmem (Finset.mem_univ k)).elim)]
        simp [eVec, mul_div_cancel₀ _ (ha k)]
      rw [hsingle]; ring
    have hsum_shat : ∑ i, a i * shat i = ax := by
      rw [Finset.sum_eq_single k (fun _ _ hi ↦ by simp [shat, eVec, Pi.single_eq_of_ne hi])
        (fun hmem ↦ (hmem (Finset.mem_univ k)).elim)]
      simp [shat, eVec, mul_div_cancel₀ _ (ha k)]
    rw [hsum_xhat, hsum_shat]
  · rw [Finset.sum_eq_single k (fun _ _ hi ↦ by simp [eVec, Pi.single_eq_of_ne hi])
      (fun hmem ↦ (hmem (Finset.mem_univ k)).elim)]
    simp [eVec]

private lemma mem_convexHull_rankOneSignBar_of_rankOneSet_ne_zero {ι : Type*} [Fintype ι]
    {I : Set ι} {Z : Set (ι → ℝ)} (hZ_sub : Z ⊆ binaryCube ι)
    {a : ι → ℝ} (ha : ∀ i, a i ≠ 0) {h : ℝ → EReal} (hh0 : h 0 = 0)
    {τ : ℝ} {x z : ι → ℝ} (hp : (τ, x, z) ∈ rankOneSet (signConstrainedSpace I) Z a h)
    (hax0 : ∑ i, a i * x i ≠ 0) :
    (τ, x, z) ∈ convexHull ℝ (rankOneSignBar I Z a h) := by
  classical
  rw [mem_rankOneSet_iff] at hp
  obtain ⟨hx_sign, hz_mem, hh_le, hcomp⟩ := hp
  have hx_ge : ∀ i ∈ I, 0 ≤ x i := mem_signConstrainedSpace_iff.mp hx_sign
  let ax : ℝ := ∑ i, a i * x i
  let Kpos : Finset ι := Finset.univ.filter fun k ↦ 0 < (a k * x k) * ax
  have hKpos_spec : ∀ k, k ∈ Kpos ↔ 0 < (a k * x k) * ax := fun k ↦ by
    simp [Kpos]
  have hKpos_ne : Kpos.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hle0 : ∀ k : ι, (a k * x k) * ax ≤ 0 := fun k ↦ by
      by_contra hgt; push Not at hgt
      have hk : k ∈ Kpos := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hgt⟩
      rw [hemp] at hk; exact Finset.notMem_empty k hk
    have hsum_le : ∑ k : ι, (a k * x k) * ax ≤ 0 := Finset.sum_nonpos fun k _ ↦ hle0 k
    have hsum_eq : ∑ k : ι, (a k * x k) * ax = ax * ax := by rw [← Finset.sum_mul]
    linarith [mul_self_pos.mpr hax0]
  let δ : ι → ℝ := fun i ↦ if i ∈ Kpos then x i else 0
  let adelta : ℝ := ∑ k ∈ Kpos, a k * x k
  have hadelta_ax_pos : 0 < adelta * ax := by
    rw [Finset.sum_mul]
    exact Finset.sum_pos (fun k hk ↦ (Finset.mem_filter.mp hk).2) hKpos_ne
  have hadelta_ne : adelta ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hadelta_ax_pos; linarith
  have hratio_pos : 0 < ax / adelta := by
    have h := div_pos hadelta_ax_pos (mul_self_pos.mpr hadelta_ne)
    rwa [show adelta * ax / (adelta * adelta) = ax / adelta by field_simp [hadelta_ne]] at h
  have hratio_le_one : ax / adelta ≤ 1 := by
    have hdiff_nonpos : (ax - adelta) * ax ≤ 0 := by
      have hsub : ax - adelta = ∑ k ∈ Kposᶜ, a k * x k := by
        have htot := Finset.sum_add_sum_compl Kpos (fun k ↦ a k * x k)
        change ∑ k ∈ Kpos, a k * x k + ∑ k ∈ Kposᶜ, a k * x k = ax at htot
        linarith
      rw [hsub, Finset.sum_mul]
      refine Finset.sum_nonpos fun k hk ↦ ?_
      have hk' : k ∉ Kpos := Finset.mem_compl.mp hk
      simp only [Kpos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk'
      exact hk'
    have hax_ne : ax ≠ 0 := hax0
    have hdiv := div_nonpos_of_nonpos_of_nonneg hdiff_nonpos hadelta_ax_pos.le
    rw [show (ax - adelta) * ax / (adelta * ax) = ax / adelta - 1 by
      field_simp [hadelta_ne, hax_ne]] at hdiv
    linarith
  let eVec : ι → (ι → ℝ) := fun idx ↦ Pi.single idx (1 : ℝ)
  let xhat : ι → (ι → ℝ) := fun k ↦ x - δ + (adelta / a k) • eVec k
  let lam : ι → ℝ := fun k ↦ (a k * x k) / adelta
  have hlam_pos : ∀ k ∈ Kpos, 0 < lam k := fun k hk ↦ by
    have hax_ne : ax ≠ 0 := hax0
    have hdiv := div_pos (Finset.mem_filter.mp hk).2 hadelta_ax_pos
    rwa [show (a k * x k) * ax / (adelta * ax) = lam k by
      simp only [lam]; field_simp [hadelta_ne, hax_ne]] at hdiv
  have hlam_sum : ∑ k ∈ Kpos, lam k = 1 := by
    simp only [lam, ← Finset.sum_div]
    exact div_self hadelta_ne
  have hcomb_eq : ∑ k ∈ Kpos, lam k • (τ, xhat k, z) = (τ, x, z) := by
    refine Prod.ext (by simp [Prod.fst_sum, ← Finset.sum_mul, hlam_sum]) (Prod.ext ?_ ?_)
    · ext i
      simp only [Prod.snd_sum, Prod.fst_sum, Prod.smul_snd, Prod.smul_fst, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, xhat, Pi.add_apply, Pi.sub_apply, mul_add,
        Finset.sum_add_distrib, ← Finset.sum_mul, hlam_sum, one_mul]
      by_cases hiK : i ∈ Kpos
      · have hsingle : ∑ k ∈ Kpos, lam k * (adelta / a k * eVec k i) = x i := by
          rw [Finset.sum_eq_single i]
          · simp only [lam, eVec, Pi.single_eq_same, mul_one]; field_simp [hadelta_ne, ha i]
          · intro k _ hki; simp [eVec, Pi.single_eq_of_ne (Ne.symm hki)]
          · intro hnot; exact (hnot hiK).elim
        rw [hsingle]; simp [δ, hiK]
      · have hsingle : ∑ k ∈ Kpos, lam k * (adelta / a k * eVec k i) = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by
            have hki : i ≠ k := fun heq ↦ hiK (heq ▸ hk)
            simp [eVec, Pi.single_eq_of_ne hki]
        rw [hsingle]; simp [δ, hiK]
    · simp [Prod.snd_sum, ← Finset.sum_smul, hlam_sum]
  rw [← hcomb_eq]
  refine (convex_convexHull ℝ _).sum_mem (fun k hk ↦ (hlam_pos k hk).le) hlam_sum fun k hk ↦
    subset_convexHull ℝ _ (xhat_mem_rankOneSignBar_of_rankOneSet hZ_sub ha hh0 hx_ge hz_mem hh_le
      hcomp Kpos hKpos_spec hax0 hadelta_ax_pos hratio_pos hratio_le_one hk)

private lemma mem_closure_convexHull_rankOneSet_of_rankOneSignBar {ι : Type*} [Fintype ι]
    {I : Set ι} {Z : Set (ι → ℝ)} (hZ_sub : Z ⊆ binaryCube ι)
    (hZ_pair : ∀ i j : ι, ∃ z ∈ Z, z i = 1 ∧ z j = 1)
    {a : ι → ℝ} (ha : ∀ i, a i ≠ 0) {h : ℝ → EReal} (hh0 : h 0 = 0)
    {p : ℝ × (ι → ℝ) × (ι → ℝ)} (hp : p ∈ rankOneSignBar I Z a h) :
    p ∈ closure (convexHull ℝ (rankOneSet (signConstrainedSpace I) Z a h)) := by
  classical
  let T := rankOneSet (signConstrainedSpace I) Z a h
  rcases p with ⟨τ, x, z⟩
  rw [mem_rankOneSignBar_iff] at hp
  obtain ⟨s, w, t, hhat, hax_eq, ht_sum⟩ := hp
  rw [mem_rankOneSignHat_iff] at hhat
  obtain ⟨_, hs_sign, hht, hs_comp, homega, hs_le_x⟩ := hhat
  rw [mem_omegaSet_iff] at homega
  obtain ⟨hw_bin, hz_mem, hw_sum, hw_le⟩ := homega
  have hsum_h_le : ∑ i, h (a i * s i) ≤ (τ : EReal) := calc
    ∑ i, h (a i * s i) ≤ ∑ i, (t i : EReal) := Finset.sum_le_sum fun i _ ↦ hht i
    _ = ((∑ i, t i : ℝ) : EReal) := ereal_coe_sum_univ t
    _ = (τ : EReal) := by rw [ht_sum]
  have hcard_s : ∀ i j, s i ≠ 0 → s j ≠ 0 → i = j := fun i j hsi hsj ↦ by
    by_contra hij
    have hwi : w i = 1 := by linarith [(mul_eq_zero.mp (hs_comp i)).resolve_left hsi]
    have hwj : w j = 1 := by linarith [(mul_eq_zero.mp (hs_comp j)).resolve_left hsj]
    have hpair : ∑ k ∈ ({i, j} : Finset ι), w k ≤ ∑ k : ι, w k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ ↦ by
        rcases hw_bin k with h0 | h1 <;> linarith
    rw [Finset.sum_pair hij, hwi, hwj] at hpair; linarith
  have hh_sum_eq : h (∑ i, a i * s i) = ∑ i, h (a i * s i) := by
    by_cases hex : ∃ i₀, s i₀ ≠ 0
    · obtain ⟨i₀, hi₀⟩ := hex
      have hother : ∀ i, i ≠ i₀ → s i = 0 := fun i hi ↦ by
        by_contra hne; exact hi (hcard_s i i₀ hne hi₀)
      rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [hother i hi]) (by simp),
        Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [hother i hi, hh0]) (by simp)]
    · push Not at hex; simp [hex, hh0]
  have hs_mem_T : (τ, s, z) ∈ T := by
    rw [mem_rankOneSet_iff]
    refine ⟨hs_sign, hz_mem, hh_sum_eq.symm ▸ hsum_h_le, fun i ↦ ?_⟩
    by_cases hsi : s i = 0
    · simp [hsi]
    · have hwi : w i = 1 := by linarith [(mul_eq_zero.mp (hs_comp i)).resolve_left hsi]
      have hzi : z i = 1 := by
        have hle : 1 ≤ z i := hwi ▸ hw_le i
        rcases mem_binaryCube_iff.mp (hZ_sub hz_mem) i with h0 | h1
        · linarith
        · exact h1
      simp [hzi]
  have hdiff_orth : ∑ i, a i * (x - s) i = 0 := by
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, hax_eq, sub_self]
  simpa [add_sub_cancel] using add_mem_closure_convexHull_rankOneSet_of_signConstrained hZ_pair ha
    hh0 (subset_closure (subset_convexHull ℝ T hs_mem_T)) (xbar := x - s)
    (mem_signConstrainedSpace_iff.mpr fun i hi ↦ sub_nonneg.mpr (hs_le_x i hi)) hdiff_orth

/-- The closed convex hull of the sign-constrained rank-one mixed-binary set coincides with the
closed convex hull of the auxiliary set `rankOneSignBar`. -/
theorem closure_convexHull_rankOneSet_eq_signBar {ι : Type*} [Fintype ι] [Nonempty ι]
    {I : Set ι} {Z : Set (ι → ℝ)} (hZ_sub : Z ⊆ binaryCube ι)
    (hZ_pair : ∀ i j : ι, ∃ z ∈ Z, z i = 1 ∧ z j = 1)
    {a : ι → ℝ} (ha : ∀ i, a i ≠ 0) {h : ℝ → EReal} (hh0 : h 0 = 0) :
    closure (convexHull ℝ (rankOneSet (signConstrainedSpace I) Z a h)) =
      closure (convexHull ℝ (rankOneSignBar I Z a h)) := by
  classical
  let T := rankOneSet (signConstrainedSpace I) Z a h
  let Tbar := rankOneSignBar I Z a h
  refine Subset.antisymm ?_ ?_
  · refine closure_minimal (convexHull_min (fun p hp ↦ ?_) (convex_convexHull ℝ Tbar).closure)
      isClosed_closure
    rcases p with ⟨τ, x, z⟩
    by_cases hax0 : ∑ i, a i * x i = 0
    · rw [mem_rankOneSet_iff] at hp
      obtain ⟨hx_sign, hz_mem, hh_le, _⟩ := hp
      have hx_ge : ∀ i ∈ I, 0 ≤ x i := mem_signConstrainedSpace_iff.mp hx_sign
      have hz_nonneg : ∀ i, 0 ≤ z i := fun i ↦ by
        rcases mem_binaryCube_iff.mp (hZ_sub hz_mem) i with h0 | h1 <;> linarith
      apply subset_closure; apply subset_convexHull
      rw [mem_rankOneSignBar_iff]
      obtain ⟨i₀⟩ := ‹Nonempty ι›
      have hτ_nonneg : 0 ≤ τ := by
        rw [hax0, hh0] at hh_le
        exact EReal.coe_nonneg.mp hh_le
      let e₀ : ι → ℝ := Pi.single i₀ (1 : ℝ)
      refine ⟨0, 0, τ • e₀, mem_rankOneSignHat_iff.mpr ⟨hx_sign, zero_mem_signConstrainedSpace I,
        fun i ↦ ?_, fun _ ↦ by simp,
        mem_omegaSet_iff.mpr ⟨fun _ ↦ .inl rfl, hz_mem, by simp, fun i ↦ hz_nonneg i⟩,
        fun i hi ↦ hx_ge i hi⟩, ?_, ?_⟩
      · change h (a i * 0) ≤ ((τ * e₀ i : ℝ) : EReal)
        rw [mul_zero, hh0]
        by_cases hi : i = i₀
        · subst hi; simp [e₀, hτ_nonneg]
        · simp [e₀, Pi.single_eq_of_ne hi]
      · simp [hax0]
      · change ∑ i, τ * e₀ i = τ
        rw [Finset.sum_eq_single i₀]
        · simp [e₀]
        · intro i _ hi; simp [e₀, Pi.single_eq_of_ne hi]
        · intro hmem; exact (hmem (Finset.mem_univ i₀)).elim
    · exact subset_closure
        (mem_convexHull_rankOneSignBar_of_rankOneSet_ne_zero hZ_sub ha hh0 hp hax0)
  · refine closure_minimal (convexHull_min (fun _ hp ↦ ?_) (convex_convexHull ℝ T).closure)
      isClosed_closure
    exact mem_closure_convexHull_rankOneSet_of_rankOneSignBar hZ_sub hZ_pair ha hh0 hp

end SignBarEquivalence

/-! ### Convex Hull Lifting from `rankOneSignHat` to `rankOneSignBar` -/

section ConvexHullLifting

private lemma mem_convexHull_rankOneSignBar_of_sum_eq {ι : Type*} [Fintype ι]
    {I : Set ι} {Z : Set (ι → ℝ)} {a : ι → ℝ} {h : ℝ → EReal}
    {q : ℕ} {lam : Fin q → ℝ} (hlam_pos : ∀ k, 0 < lam k) (hlam_sum : ∑ k, lam k = 1)
    {x z s w t : Fin q → (ι → ℝ)}
    (hmem : ∀ k, (x k, z k, s k, w k, t k) ∈ rankOneSignHat I Z a h)
    (heq_sum : ∑ k, lam k * (∑ i, a i * s k i) = ∑ k, lam k * (∑ i, a i * x k i)) :
    (∑ k, lam k * (∑ i, t k i), ∑ k, lam k • x k, ∑ k, lam k • z k) ∈
      convexHull ℝ (rankOneSignBar I Z a h) := by
  classical
  let count : (Fin q → (ι → ℝ)) → ℕ := fun x' ↦
    (Finset.univ.filter fun k : Fin q ↦ ∑ i, a i * s k i ≠ ∑ i, a i * x' k i).card
  suffices hstrong : ∀ m : ℕ, ∀ x' : Fin q → (ι → ℝ),
      count x' = m →
      (∀ k, (x' k, z k, s k, w k, t k) ∈ rankOneSignHat I Z a h) →
      ∑ k, lam k * (∑ i, a i * s k i) = ∑ k, lam k * (∑ i, a i * x' k i) →
      (∑ k, lam k * (∑ i, t k i), ∑ k, lam k • x' k, ∑ k, lam k • z k) ∈
        convexHull ℝ (rankOneSignBar I Z a h) from
    hstrong (count x) x rfl hmem heq_sum
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro x' hm hmem' heq_sum'
    by_cases hm0 : m = 0
    · have hall : ∀ k : Fin q, ∑ i, a i * x' k i = ∑ i, a i * s k i := fun k ↦ by
        by_contra hne
        have hk : k ∈ Finset.univ.filter fun k : Fin q ↦
            ∑ i, a i * s k i ≠ ∑ i, a i * x' k i :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ k, Ne.symm hne⟩
        have hpos : 0 < count x' := Finset.card_pos.mpr ⟨k, hk⟩
        omega
      have hcomb_eq : (∑ k, lam k * (∑ i, t k i), ∑ k, lam k • x' k, ∑ k, lam k • z k) =
          ∑ k : Fin q, lam k • (∑ i, t k i, x' k, z k) := by
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [Prod.fst_sum, Prod.snd_sum]
      rw [hcomb_eq]
      exact (convex_convexHull ℝ _).sum_mem (fun k _ ↦ (hlam_pos k).le) hlam_sum fun k _ ↦
        subset_convexHull ℝ _ (mem_rankOneSignBar_iff.mpr ⟨s k, w k, t k, hmem' k, hall k, rfl⟩)
    · have hdiff_sum : ∑ k : Fin q, lam k * (∑ i, a i * s k i - ∑ i, a i * x' k i) = 0 := by
        simp only [mul_sub, Finset.sum_sub_distrib, heq_sum', sub_self]
      have hne_exists : ∃ k : Fin q, ∑ i, a i * s k i ≠ ∑ i, a i * x' k i := by
        have hpos : 0 < count x' := by omega
        obtain ⟨k, hk⟩ := Finset.card_pos.mp hpos
        exact ⟨k, (Finset.mem_filter.mp hk).2⟩
      have hex_lt : ∃ j : Fin q, ∑ i, a i * s j i < ∑ i, a i * x' j i := by
        by_contra hall_ge; push Not at hall_ge
        obtain ⟨k₀, hk₀⟩ := hne_exists
        have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
          mul_nonneg (hlam_pos k).le (sub_nonneg.mpr (hall_ge k))).mp hdiff_sum k₀
          (Finset.mem_univ k₀)
        exact hk₀ (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (hlam_pos k₀).ne'))
      have hex_gt : ∃ l : Fin q, ∑ i, a i * x' l i < ∑ i, a i * s l i := by
        by_contra hall_le; push Not at hall_le
        obtain ⟨k₀, hk₀⟩ := hne_exists
        have hneg_sum : ∑ k : Fin q, -(lam k * (∑ i, a i * s k i - ∑ i, a i * x' k i)) = 0 := by
          rw [Finset.sum_neg_distrib, hdiff_sum, neg_zero]
        have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ neg_nonneg.mpr
          (mul_nonpos_of_nonneg_of_nonpos (hlam_pos k).le (sub_nonpos.mpr (hall_le k)))).mp
          hneg_sum k₀ (Finset.mem_univ k₀)
        exact hk₀ (sub_eq_zero.mp ((mul_eq_zero.mp (neg_eq_zero.mp h0)).resolve_left
          (hlam_pos k₀).ne'))
      obtain ⟨j, hj_lt⟩ := hex_lt
      obtain ⟨l, hl_gt⟩ := hex_gt
      have hjl : j ≠ l := fun h ↦ by subst h; linarith
      let x'' : Fin q → (ι → ℝ) := fun k ↦
        if k = j then s j
        else if k = l then x' l + (lam j / lam l) • (x' j - s j)
        else x' k
      have hx''_mem : ∀ k, (x'' k, z k, s k, w k, t k) ∈ rankOneSignHat I Z a h := by
        intro k
        have hmk := hmem' k
        rw [mem_rankOneSignHat_iff] at hmk ⊢
        obtain ⟨hxk, hsk, hht, hcomp, homega, hsle⟩ := hmk
        by_cases hkj : k = j
        · subst hkj
          refine ⟨by simpa [x''] using hsk, hsk, hht, hcomp, homega, fun i _ ↦ ?_⟩
          simp [x'']
        · by_cases hkl : k = l
          · subst hkl
            have hdiff_j : ∀ i ∈ I, 0 ≤ x' j i - s j i := fun i hi ↦
              sub_nonneg.mpr ((mem_rankOneSignHat_iff.mp (hmem' j)).2.2.2.2.2 i hi)
            have hratio_pos : 0 ≤ lam j / lam k := div_nonneg (hlam_pos j).le (hlam_pos k).le
            refine ⟨mem_signConstrainedSpace_iff.mpr fun i hi ↦ ?_, hsk, hht, hcomp, homega,
              fun i hi ↦ ?_⟩
            · have hx''k : x'' k = x' k + (lam j / lam k) • (x' j - s j) := by simp [x'', hkj]
              change 0 ≤ x'' k i
              rw [hx''k, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
              exact add_nonneg (mem_signConstrainedSpace_iff.mp hxk i hi)
                (mul_nonneg hratio_pos (hdiff_j i hi))
            · have hx''k : x'' k = x' k + (lam j / lam k) • (x' j - s j) := by simp [x'', hkj]
              change s k i ≤ x'' k i
              rw [hx''k, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
              linarith [hsle i hi, mul_nonneg hratio_pos (hdiff_j i hi)]
          · simpa [x'', hkj, hkl] using hmem' k
      have hsum_x'' : ∑ k, lam k • x'' k = ∑ k, lam k • x' k := by
        have hdiff_zero : ∑ k : Fin q, lam k • (x'' k - x' k) = 0 := by
          rw [← Finset.sum_subset (Finset.subset_univ ({j, l} : Finset (Fin q)))]
          · rw [Finset.sum_pair hjl]
            have hx''j : x'' j = s j := by simp [x'']
            have hx''l : x'' l = x' l + (lam j / lam l) • (x' j - s j) := by
              simp [x'', hjl.symm]
            ext i
            rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.sub_apply, Pi.sub_apply,
              hx''j, hx''l, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply]
            simp only [smul_eq_mul]
            field_simp [(hlam_pos l).ne']; ring
          · intro k _ hk
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
            simp [x'', hk.1, hk.2]
        have hsplit : ∑ k, lam k • (x'' k - x' k) = ∑ k, lam k • x'' k - ∑ k, lam k • x' k := by
          simp [smul_sub, Finset.sum_sub_distrib]
        exact sub_eq_zero.mp (hsplit ▸ hdiff_zero)
      have heq_sum'' : ∑ k, lam k * (∑ i, a i * s k i) = ∑ k, lam k * (∑ i, a i * x'' k i) := by
        rw [heq_sum']
        have hswap (y : Fin q → (ι → ℝ)) :
            ∑ k, lam k * (∑ i, a i * y k i) = ∑ i, a i * (∑ k, lam k • y k) i := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hswap x', hswap x'', hsum_x'']
      have hcard_lt : count x'' < count x' := by
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
          by_cases hkj : k = j
          · subst hkj; simp [x''] at hk
          · by_cases hkl : k = l
            · subst hkl; exact hl_gt.ne'
            · simpa [x'', hkj, hkl] using hk
        · intro heq
          have hj_old : j ∈ Finset.univ.filter fun k : Fin q ↦
              ∑ i, a i * s k i ≠ ∑ i, a i * x' k i :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_lt.ne⟩
          rw [← heq] at hj_old
          simp [x''] at hj_old
      rw [← hsum_x'']
      exact ih (count x'') (hm ▸ hcard_lt) x'' rfl hx''_mem heq_sum''

/-- Exact convex-hull lifting from `rankOneSignHat` to `rankOneSignBar`: taking the convex hull
commutes with enforcing `∑ i, t i = p.1` and `∑ i, a i * s i = ∑ i, a i * p.2.1 i`. -/
theorem convexHull_rankOneSignBar {ι : Type*} [Fintype ι] {I : Set ι} {Z : Set (ι → ℝ)}
    {a : ι → ℝ} {h : ℝ → EReal} :
    convexHull ℝ (rankOneSignBar I Z a h) =
      {p : ℝ × (ι → ℝ) × (ι → ℝ) | ∃ s w t,
        (p.2.1, p.2.2, s, w, t) ∈ convexHull ℝ (rankOneSignHat I Z a h) ∧
        ∑ i, t i = p.1 ∧ ∑ i, a i * s i = ∑ i, a i * p.2.1 i} := by
  classical
  refine Subset.antisymm ?_ ?_
  · refine convexHull_min (fun p hp ↦ ?_) ?_
    · rw [mem_rankOneSignBar_iff] at hp
      obtain ⟨s, w, t, hhat, hax, ht⟩ := hp
      exact ⟨s, w, t, subset_convexHull ℝ _ hhat, ht, hax.symm⟩
    · rintro p₁ ⟨s₁, w₁, t₁, h₁, ht₁, hax₁⟩ p₂ ⟨s₂, w₂, t₂, h₂, ht₂, hax₂⟩ c d hc hd hcd
      refine ⟨c • s₁ + d • s₂, c • w₁ + d • w₂, c • t₁ + d • t₂,
        (convex_convexHull ℝ _) h₁ h₂ hc hd hcd, ?_, ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, ht₁, ht₂, Prod.fst_add, Prod.smul_fst]
      · have hlin (u v : ι → ℝ) :
            ∑ i, a i * (c • u + d • v) i = c * ∑ i, a i * u i + d * ∑ i, a i * v i := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
            Finset.mul_sum]
          congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by ring
        change ∑ i, a i * (c • s₁ + d • s₂) i = ∑ i, a i * (c • p₁.2.1 + d • p₂.2.1) i
        rw [hlin s₁ s₂, hlin p₁.2.1 p₂.2.1, hax₁, hax₂]
  · rintro ⟨τ, x, z⟩ ⟨s, w, t, hmem, ht_sum, hax_eq⟩
    dsimp only at hmem ht_sum hax_eq
    rw [mem_convexHull_iff_exists_fintype] at hmem
    obtain ⟨κ, _, lam, pts, hlam_nonneg, hlam_sum, hpts_mem, hcomb⟩ := hmem
    let Spos : Finset κ := Finset.univ.filter fun k ↦ 0 < lam k
    let e : Fin Spos.card ≃ Spos := (Fintype.equivFinOfCardEq (Fintype.card_coe Spos)).symm
    let lam' : Fin Spos.card → ℝ := fun k ↦ lam (e k).1
    have hlam'_pos : ∀ k, 0 < lam' k := fun k ↦ (Finset.mem_filter.mp (e k).2).2
    have hlam'_sum : ∑ k : Fin Spos.card, lam' k = 1 := by
      have h1 : ∑ k : Fin Spos.card, lam' k = ∑ k ∈ Spos, lam k := by
        rw [Equiv.sum_comp e (fun k : Spos ↦ lam k.1), Finset.univ_eq_attach,
          Finset.sum_attach Spos lam]
      rw [h1, ← hlam_sum, ← Finset.sum_subset (Finset.subset_univ Spos)]
      intro k _ hk
      simp only [Spos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk
      exact le_antisymm hk (hlam_nonneg k)
    have hcomb_Spos :
        ∑ k : Fin Spos.card, lam' k • pts (e k).1 = (x, z, s, w, t) := by
      rw [← hcomb]
      have h1 : ∑ k : Fin Spos.card, lam' k • pts (e k).1 = ∑ k ∈ Spos, lam k • pts k := by
        rw [Equiv.sum_comp e (fun k : Spos ↦ lam k.1 • pts k.1), Finset.univ_eq_attach,
          Finset.sum_attach Spos (fun k ↦ lam k • pts k)]
      rw [h1, Finset.sum_subset (Finset.subset_univ Spos)]
      intro k _ hk
      simp only [Spos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk
      rw [le_antisymm hk (hlam_nonneg k), zero_smul]
    let x' : Fin Spos.card → (ι → ℝ) := fun k ↦ (pts (e k).1).1
    let z' : Fin Spos.card → (ι → ℝ) := fun k ↦ (pts (e k).1).2.1
    let s' : Fin Spos.card → (ι → ℝ) := fun k ↦ (pts (e k).1).2.2.1
    let w' : Fin Spos.card → (ι → ℝ) := fun k ↦ (pts (e k).1).2.2.2.1
    let t' : Fin Spos.card → (ι → ℝ) := fun k ↦ (pts (e k).1).2.2.2.2
    have hx_eq : ∑ k, lam' k • x' k = x := by
      simpa [x', Prod.fst_sum] using congrArg Prod.fst hcomb_Spos
    have hz_eq : ∑ k, lam' k • z' k = z := by
      simpa [z', Prod.snd_sum, Prod.fst_sum] using congrArg (fun q ↦ q.2.1) hcomb_Spos
    have hs_eq : ∑ k, lam' k • s' k = s := by
      simpa [s', Prod.snd_sum, Prod.fst_sum] using congrArg (fun q ↦ q.2.2.1) hcomb_Spos
    have ht_eq : ∑ k, lam' k • t' k = t := by
      simpa [t', Prod.snd_sum] using congrArg (fun q ↦ q.2.2.2.2) hcomb_Spos
    have hτ_eq : ∑ k, lam' k * (∑ i, t' k i) = τ := by
      rw [← ht_sum, ← ht_eq]
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hax_sum_eq : ∑ k, lam' k * (∑ i, a i * s' k i) = ∑ k, lam' k * (∑ i, a i * x' k i) := by
      have hswap (y : Fin Spos.card → (ι → ℝ)) :
          ∑ k, lam' k * (∑ i, a i * y k i) = ∑ i, a i * (∑ k, lam' k • y k) i := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hswap s', hswap x', hs_eq, hx_eq, hax_eq]
    have hres := mem_convexHull_rankOneSignBar_of_sum_eq hlam'_pos hlam'_sum
      (fun k ↦ hpts_mem (e k).1) hax_sum_eq
    rwa [hτ_eq, hx_eq, hz_eq] at hres

end ConvexHullLifting

end Papers.arxiv_2303_18158

end
end
