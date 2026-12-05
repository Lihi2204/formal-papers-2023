module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frederik Broucke, Athanasios Kouroupis,
   Karl-Mikael Perfekt, "A note on Bohr’s theorem for Beurling integer systems",
   arXiv:2301.11782, https://arxiv.org/abs/2301.11782v1, DOI:
   https://doi.org/10.1007/s00208-023-02756-x. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_11782.LiNodes

import Papers.arxiv_2301_11782.FiniteAdjoin

/-!
# Probabilistic Diophantine Gaps for Random Beurling Primes

This module formalizes the probabilistic Borel--Cantelli gap construction and finite-pruning
argument from the proof of Theorem 1.3 in Broucke--Kouroupis--Perfekt (`arXiv:2301.11782`,
`D12.tex`, lines 298--340 and 365--366):

* **Deterministic-radius bad gap events**: for $A \in \mathbb{R}$, coordinate index $k \in
  \mathbb{N}$, power $j + 1 \ge 1$, and prefix exponent tuples $e, f : \mathrm{Finset.range}\;k
  \to \mathbb{N}$, we define the deterministic node product `xProd`, deterministic approximation
  radius `gapRadius`, measurable prefix-dependent center `gapCenter`, and bad-approximation event
  `badGapEvent`.
* **Uniform Euler product bound and Borel--Cantelli summability**: using the conditional interval
  concentration estimate `measure_eval_mem_Icc_le` from `Papers.arxiv_2301_11782.LiNodes`
  together with a uniform Euler product upper bound `tsum_xProd_rpow_neg_le` and geometric
  summation in $j$, we prove $\sum_{k=0}^\infty P(\mathrm{badGapEvent}\;A\;k) < \infty$ for every
  $A > 1$ (`tsum_measure_badGapEvent_lt_top`), whence almost surely
  $\omega \notin \mathrm{badGapEvent}\;A\;k$ for all sufficiently large $k$
  (`ae_eventually_notMem_badGapEvent_infinitePi`).
* **Deterministic finite pruning and Bohr's condition**: removing any finite index set $S$ covering
  all bad indices $k$ of a Beurling prime sequence $\omega$ bounded below by $\mathrm{liNode}(n+1)$
  yields an infinite Beurling prime set $\mathrm{range}(\omega) \setminus \omega(S)$ whose Beurling
  integers satisfy the pairwise Diophantine separation $|\nu - \mu| \ge (\nu \mu)^{-A}$
  (`pairwise_gap_of_sdiff_finset`, `ae_exists_finset_sdiff_gap_infinitePi`). Any such pairwise
  power-law gap on a nonempty Beurling prime set implies `Beurling.HasPolyGap` with constants
  $c = 1$, $C = 2A$ (for $A \ge 0$) and `Beurling.SatisfiesBohrCondition` for the logarithmic
  frequency sequence (`hasPolyGap_of_pairwise_rpow_gap`,
  `satisfiesBohrCondition_of_pairwise_rpow_gap`).

## Main declarations

- `Papers.arxiv_2301_11782.xProd`, `Papers.arxiv_2301_11782.xProd_def`,
  `Papers.arxiv_2301_11782.xProd_zero`, `Papers.arxiv_2301_11782.xProd_zero_exp`,
  `Papers.arxiv_2301_11782.one_le_xProd`, `Papers.arxiv_2301_11782.xProd_pos`
- `Papers.arxiv_2301_11782.gapRadius`, `Papers.arxiv_2301_11782.gapRadius_def`,
  `Papers.arxiv_2301_11782.gapRadius_eq_mul_rpow`, `Papers.arxiv_2301_11782.gapRadius_pos`
- `Papers.arxiv_2301_11782.gapCenter`, `Papers.arxiv_2301_11782.gapCenter_def`,
  `Papers.arxiv_2301_11782.gapCenter_zero`, `Papers.arxiv_2301_11782.measurable_gapCenter`
- `Papers.arxiv_2301_11782.badGapEvent`, `Papers.arxiv_2301_11782.badGapEvent_def`,
  `Papers.arxiv_2301_11782.mem_badGapEvent_iff`,
  `Papers.arxiv_2301_11782.const_one_mem_badGapEvent_zero`,
  `Papers.arxiv_2301_11782.const_three_notMem_badGapEvent_zero`
- `Papers.arxiv_2301_11782.tsum_xProd_rpow_neg_le`,
  `Papers.arxiv_2301_11782.measure_badGapEvent_le`,
  `Papers.arxiv_2301_11782.tsum_measure_badGapEvent_lt_top`,
  `Papers.arxiv_2301_11782.ae_eventually_notMem_badGapEvent_infinitePi`
- `Papers.arxiv_2301_11782.isPrimeSet_range_sdiff_image`,
  `Papers.arxiv_2301_11782.infinite_range_sdiff_image`,
  `Papers.arxiv_2301_11782.pairwise_gap_of_sdiff_finset`,
  `Papers.arxiv_2301_11782.ae_exists_finset_sdiff_gap_infinitePi`
- `Papers.arxiv_2301_11782.hasPolyGap_of_pairwise_rpow_gap`,
  `Papers.arxiv_2301_11782.satisfiesBohrCondition_of_pairwise_rpow_gap`,
  `Papers.arxiv_2301_11782.pairwise_rpow_gap_ordinaryPrimeSet`

## Source correspondence

- `D12.tex`, proof of Theorem 1.3,
  lines 298--340: bad-approximation events `Papers.arxiv_2301_11782.badGapEvent`, Euler product
  and probability summability `Papers.arxiv_2301_11782.tsum_measure_badGapEvent_lt_top`, and
  Borel--Cantelli conclusion
  `Papers.arxiv_2301_11782.ae_eventually_notMem_badGapEvent_infinitePi`.
- `D12.tex`, proof of Theorem 1.3,
  property `(b)` (line 310) and finite-exception pruning (lines 365--366):
  `Papers.arxiv_2301_11782.pairwise_gap_of_sdiff_finset`,
  `Papers.arxiv_2301_11782.ae_exists_finset_sdiff_gap_infinitePi`,
  `Papers.arxiv_2301_11782.hasPolyGap_of_pairwise_rpow_gap`,
  `Papers.arxiv_2301_11782.satisfiesBohrCondition_of_pairwise_rpow_gap`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_11782

open PaperLib.Beurling Filter Finset MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Deterministic Node Products, Gap Radii, Centers, and Bad-Gap Events -/

/-- The deterministic node lower-bound product
$\prod_{i < k} \mathrm{liNode}(i + 1)^{e(i)}$ associated to a prefix exponent tuple
$e : \mathrm{Finset.range}\;k \to \mathbb{N}$. -/
noncomputable def xProd (k : ℕ) (e : Finset.range k → ℕ) : ℝ :=
  ∏ i : Finset.range k, (liNode (i.1 + 1)) ^ (e i)

private lemma finset_prod_le_prod_real {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 := hf a (Finset.mem_insert_self a t)
    have hag := hfg a (Finset.mem_insert_self a t)
    have ht0 : ∀ i ∈ t, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hag (ih ht0 fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))
      (Finset.prod_nonneg ht0) (ha0.trans hag)

/-- Definitional unfolding of `xProd`. -/
theorem xProd_def (k : ℕ) (e : Finset.range k → ℕ) :
    xProd k e = ∏ i : Finset.range k, (liNode (i.1 + 1)) ^ (e i) := by rfl

/-- At $k = 0$, the empty product `xProd 0 e` equals $1$. -/
@[simp, grind =]
theorem xProd_zero (e : Finset.range 0 → ℕ) : xProd 0 e = 1 := by
  rw [xProd_def]
  exact Finset.prod_eq_one fun i _ ↦ (by have hi := i.2; simp at hi)

/-- For the zero exponent tuple, `xProd k 0` equals $1$. -/
@[simp, grind =]
theorem xProd_zero_exp (k : ℕ) : xProd k 0 = 1 := by
  simp [xProd_def]

/-- Every node product `xProd k e` satisfies $1 \le \mathrm{xProd}\;k\;e$. -/
theorem one_le_xProd (k : ℕ) (e : Finset.range k → ℕ) : 1 ≤ xProd k e := by
  rw [xProd_def, ← Finset.prod_const_one (s := (Finset.univ : Finset (Finset.range k)))]
  exact finset_prod_le_prod_real Finset.univ (fun _ _ ↦ zero_le_one)
    fun i _ ↦ one_le_pow₀ (one_le_liNode (i.1 + 1))

/-- Every node product `xProd k e` is strictly positive. -/
theorem xProd_pos (k : ℕ) (e : Finset.range k → ℕ) : 0 < xProd k e :=
  zero_lt_one.trans_le (one_le_xProd k e)

/-- The deterministic approximation radius
$\bigl(\mathrm{liNode}(k + 1)^{(A + 1)(j + 1) - 1}\,\mathrm{xProd}(k, e)^{1 + A}\,
\mathrm{xProd}(k, f)^A\bigr)^{-1}$ for coordinate $k$, power $j + 1$, and prefix exponent tuples
$e, f : \mathrm{Finset.range}\;k \to \mathbb{N}$. -/
noncomputable def gapRadius (A : ℝ) (k j : ℕ) (e f : Finset.range k → ℕ) : ℝ :=
  ((liNode (k + 1)) ^ ((A + 1) * (j + 1 : ℝ) - 1) *
    (xProd k e) ^ (1 + A) * (xProd k f) ^ A)⁻¹

/-- Definitional unfolding of `gapRadius`. -/
theorem gapRadius_def (A : ℝ) (k j : ℕ) (e f : Finset.range k → ℕ) :
    gapRadius A k j e f =
      ((liNode (k + 1)) ^ ((A + 1) * (j + 1 : ℝ) - 1) *
        (xProd k e) ^ (1 + A) * (xProd k f) ^ A)⁻¹ := by rfl

/-- Factored negative-power representation of `gapRadius`. -/
theorem gapRadius_eq_mul_rpow (A : ℝ) (k j : ℕ) (e f : Finset.range k → ℕ) :
    gapRadius A k j e f =
      (liNode (k + 1)) ^ (1 - (A + 1) * (j + 1 : ℝ)) *
        (xProd k e) ^ (-(1 + A)) * (xProd k f) ^ (-A) := by
  rw [gapRadius_def, mul_inv, mul_inv,
    ← Real.rpow_neg (liNode_pos (k + 1)).le,
    ← Real.rpow_neg (xProd_pos k e).le,
    ← Real.rpow_neg (xProd_pos k f).le]
  congr 3
  ring

/-- Every `gapRadius` is strictly positive. -/
theorem gapRadius_pos (A : ℝ) (k j : ℕ) (e f : Finset.range k → ℕ) :
    0 < gapRadius A k j e f := by
  rw [gapRadius_def]
  exact inv_pos.mpr (mul_pos (mul_pos (Real.rpow_pos_of_pos (liNode_pos (k + 1)) _)
    (Real.rpow_pos_of_pos (xProd_pos k e) _)) (Real.rpow_pos_of_pos (xProd_pos k f) _))

/-- The prefix-dependent approximation center
$\bigl(\prod_{i < k} v_i^{f(i)} / \prod_{i < k} v_i^{e(i)}\bigr)^{1 / (j + 1)}$
evaluated on a coordinate prefix $v : \mathrm{Finset.range}\;k \to \mathbb{R}$. -/
noncomputable def gapCenter (k j : ℕ) (e f : Finset.range k → ℕ)
    (v : Finset.range k → ℝ) : ℝ :=
  ((∏ i : Finset.range k, (v i) ^ (f i)) /
    (∏ i : Finset.range k, (v i) ^ (e i))) ^ ((j + 1 : ℝ)⁻¹)

/-- Definitional unfolding of `gapCenter`. -/
theorem gapCenter_def (k j : ℕ) (e f : Finset.range k → ℕ) (v : Finset.range k → ℝ) :
    gapCenter k j e f v =
      ((∏ i : Finset.range k, (v i) ^ (f i)) /
        (∏ i : Finset.range k, (v i) ^ (e i))) ^ ((j + 1 : ℝ)⁻¹) := by rfl

/-- At $k = 0$, the empty quotient in `gapCenter 0 j e f v` evaluates to $1$. -/
@[simp, grind =]
theorem gapCenter_zero (j : ℕ) (e f : Finset.range 0 → ℕ) (v : Finset.range 0 → ℝ) :
    gapCenter 0 j e f v = 1 := by
  rw [gapCenter_def,
    Finset.prod_eq_one (fun i _ ↦ (by have hi := i.2; simp at hi)),
    Finset.prod_eq_one (fun i _ ↦ (by have hi := i.2; simp at hi))]
  simp

/-- Borel measurability of `gapCenter k j e f` in the prefix coordinates. -/
theorem measurable_gapCenter (k j : ℕ) (e f : Finset.range k → ℕ) :
    Measurable (gapCenter k j e f) := by
  rw [funext (gapCenter_def k j e f)]
  have hf : Measurable (fun v : Finset.range k → ℝ ↦ ∏ i : Finset.range k, (v i) ^ (f i)) :=
    Finset.measurable_prod _ fun i _ ↦ (measurable_pi_apply i).pow_const (f i)
  have he : Measurable (fun v : Finset.range k → ℝ ↦ ∏ i : Finset.range k, (v i) ^ (e i)) :=
    Finset.measurable_prod _ fun i _ ↦ (measurable_pi_apply i).pow_const (e i)
  exact (hf.div he).pow_const ((j + 1 : ℝ)⁻¹)

/-- The bad-approximation event at coordinate $k \in \mathbb{N}$ for gap exponent
$A \in \mathbb{R}$: sequences $\omega : \mathbb{N} \to \mathbb{R}$ for which $\omega(k)$ falls
within `gapRadius A k j e f` of `gapCenter k j e f` evaluated on the prefix
$\omega|_{< k}$, for some $j \in \mathbb{N}$ and $e, f : \mathrm{Finset.range}\;k \to \mathbb{N}$.
-/
def badGapEvent (A : ℝ) (k : ℕ) : Set (ℕ → ℝ) :=
  ⋃ (j : ℕ) (e : Finset.range k → ℕ) (f : Finset.range k → ℕ),
    {ω : ℕ → ℝ | ω k ∈ Set.Icc
      (gapCenter k j e f ((Finset.range k).restrict ω) - gapRadius A k j e f)
      (gapCenter k j e f ((Finset.range k).restrict ω) + gapRadius A k j e f)}

/-- Definitional unfolding of `badGapEvent`. -/
theorem badGapEvent_def (A : ℝ) (k : ℕ) :
    badGapEvent A k =
      ⋃ (j : ℕ) (e : Finset.range k → ℕ) (f : Finset.range k → ℕ),
        {ω : ℕ → ℝ | ω k ∈ Set.Icc
          (gapCenter k j e f ((Finset.range k).restrict ω) - gapRadius A k j e f)
          (gapCenter k j e f ((Finset.range k).restrict ω) + gapRadius A k j e f)} := by rfl

/-- Membership characterization for `badGapEvent`. -/
@[simp, grind =]
theorem mem_badGapEvent_iff {A : ℝ} {k : ℕ} {ω : ℕ → ℝ} :
    ω ∈ badGapEvent A k ↔
      ∃ (j : ℕ) (e f : Finset.range k → ℕ),
        ω k ∈ Set.Icc
          (gapCenter k j e f ((Finset.range k).restrict ω) - gapRadius A k j e f)
          (gapCenter k j e f ((Finset.range k).restrict ω) + gapRadius A k j e f) := by
  simp [badGapEvent_def]

/-- Positive witness for `badGapEvent`: the constant sequence $1$ belongs to
`badGapEvent A 0` for every $A \in \mathbb{R}$. -/
theorem const_one_mem_badGapEvent_zero (A : ℝ) :
    (fun _ : ℕ ↦ (1 : ℝ)) ∈ badGapEvent A 0 := by
  rw [mem_badGapEvent_iff]
  refine ⟨0, 0, 0, ?_⟩
  have hr : 0 < gapRadius A 0 0 0 0 := gapRadius_pos A 0 0 0 0
  simp only [gapCenter_zero, Set.mem_Icc]
  exact ⟨by linarith, by linarith⟩

/-- Negative witness for `badGapEvent`: whenever $A \ge 0$, the constant sequence $3$
does not belong to `badGapEvent A 0`. -/
theorem const_three_notMem_badGapEvent_zero {A : ℝ} (hA : 0 ≤ A) :
    (fun _ : ℕ ↦ (3 : ℝ)) ∉ badGapEvent A 0 := by
  rw [mem_badGapEvent_iff]
  rintro ⟨j, e, f, _, hupper⟩
  rw [gapCenter_zero] at hupper
  have hexp : 0 ≤ (A + 1) * (j + 1 : ℝ) - 1 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have hpow : 1 ≤ (liNode 1) ^ ((A + 1) * (j + 1 : ℝ) - 1) :=
    Real.one_le_rpow (one_le_liNode 1) hexp
  have hr_le : gapRadius A 0 j e f ≤ 1 := by
    rw [gapRadius_def, xProd_zero, xProd_zero, Real.one_rpow, Real.one_rpow, mul_one, mul_one]
    exact inv_le_one_of_one_le₀ hpow
  linarith

/-! ### 2. Uniform Euler Product Bound and Borel--Cantelli Summability -/

private lemma finset_prod_rpow_of_pos {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 < f i) (y : ℝ) :
    (∏ i ∈ s, f i) ^ y = ∏ i ∈ s, (f i) ^ y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have ha_pos : 0 < f a := hf a (Finset.mem_insert_self a t)
    have ht_pos : ∀ i ∈ t, 0 < f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow ha_pos.le (Finset.prod_pos ht_pos).le, ih ht_pos]

private lemma tsum_pi_prod_pow_ennreal (s : Finset ℕ) (a : ℕ → ℝ≥0∞) :
    (∑' e : s → ℕ, ∏ i : s, (a i.1) ^ (e i)) = ∏ i ∈ s, ∑' n : ℕ, (a i) ^ n := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    have h0 : ∀ e : (∅ : Finset ℕ) → ℕ, (∏ i : (∅ : Finset ℕ), (a i.1) ^ (e i)) = 1 :=
      fun _ ↦ Finset.prod_eq_one fun i _ ↦ (Finset.notMem_empty i.1 i.2).elim
    simp_rw [h0]
    rw [tsum_eq_single (0 : (∅ : Finset ℕ) → ℕ)
      (fun e he ↦ absurd (Subsingleton.elim e 0) he)]
  | @insert x t hx ih =>
    rw [Finset.prod_insert hx, ← ih]
    let eqv : (↥(insert x t) → ℕ) ≃ ℕ × (↥t → ℕ) :=
      { toFun := fun e ↦ (e ⟨x, Finset.mem_insert_self x t⟩,
          fun i ↦ e ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
        invFun := fun p i ↦ if h : i.1 = x then p.1
          else p.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
        left_inv := fun e ↦ by
          ext ⟨i, hi⟩
          by_cases hix : i = x
          · subst hix; simp
          · simp [hix]
        right_inv := fun ⟨n, e'⟩ ↦ by
          ext
          · simp
          · rename_i i
            have hix : i.1 ≠ x := fun h ↦ hx (h ▸ i.2)
            simp [hix] }
    rw [← eqv.symm.tsum_eq]
    have hprod : ∀ e : ↥(insert x t) → ℕ,
        (∏ i : ↥(insert x t), (a i.1) ^ (e i)) =
          (a x) ^ (eqv e).1 * ∏ i : ↥t, (a i.1) ^ ((eqv e).2 i) := fun e ↦ by
      have h1 : (∏ i : ↥(insert x t), (a i.1) ^ (e i)) =
          ∏ i : ↥(insert x t), if h : i.1 ∈ insert x t then (a i.1) ^ (e ⟨i.1, h⟩) else 1 :=
        Finset.prod_congr rfl fun i _ ↦ by rw [dite_eq_left i.2]
      rw [h1, Finset.prod_coe_sort (insert x t)
        (fun i ↦ if h : i ∈ insert x t then (a i) ^ (e ⟨i, h⟩) else 1),
        Finset.prod_insert hx, dite_eq_left (Finset.mem_insert_self x t)]
      congr 1
      rw [← Finset.prod_coe_sort t (fun i ↦ if h : i ∈ insert x t then
        (a i) ^ (e ⟨i, h⟩) else 1)]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      exact dite_eq_left (Finset.mem_insert_of_mem i.2)
    have hterm : ∀ p : ℕ × (↥t → ℕ),
        (∏ i : ↥(insert x t), (a i.1) ^ (eqv.symm p i)) =
          (a x) ^ p.1 * ∏ i : ↥t, (a i.1) ^ (p.2 i) := fun p ↦ by
      have hp := hprod (eqv.symm p)
      rwa [eqv.apply_symm_apply] at hp
    simp_rw [hterm]
    rw [tsum_prod']
    simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]

private lemma liNode_succ_rpow_neg_lt_half {σ : ℝ} (hσ : 1 < σ) (i : ℕ) :
    (liNode (i + 1)) ^ (-σ) < 1 / 2 := by
  have h2_lt : (2 : ℝ) < liNode (i + 1) :=
    two_lt_liNode_one.trans_le (strictMono_liNode.monotone (Nat.le_add_left 1 i))
  calc (liNode (i + 1)) ^ (-σ)
      ≤ (2 : ℝ) ^ (-σ) := Real.rpow_le_rpow_of_nonpos two_pos h2_lt.le (by linarith)
    _ < (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
    _ = 1 / 2 := by rw [Real.rpow_neg_one, one_div]

/-- Uniform Euler product upper bound for `xProd`: for every $\sigma > 1$ and every
$k \in \mathbb{N}$,
$\sum_{e : \mathrm{Finset.range}\;k \to \mathbb{N}} \mathrm{xProd}(k, e)^{-\sigma} \le
\exp\bigl(2 \sum_{i=0}^\infty \mathrm{liNode}(i + 1)^{-\sigma}\bigr)$. -/
theorem tsum_xProd_rpow_neg_le {σ : ℝ} (hσ : 1 < σ) (k : ℕ) :
    (∑' e : Finset.range k → ℕ, ENNReal.ofReal ((xProd k e) ^ (-σ))) ≤
      ENNReal.ofReal (Real.exp (2 * ∑' i : ℕ, (liNode (i + 1)) ^ (-σ))) := by
  let r : ℕ → ℝ := fun i ↦ (liNode (i + 1)) ^ (-σ)
  have hr_pos : ∀ i : ℕ, 0 < r i := fun i ↦ Real.rpow_pos_of_pos (liNode_pos (i + 1)) _
  have hr_half : ∀ i : ℕ, r i < 1 / 2 := liNode_succ_rpow_neg_lt_half hσ
  have hr_lt_one : ∀ i : ℕ, r i < 1 := fun i ↦ (hr_half i).trans (by norm_num)
  have hsum_r : Summable r := summable_liNode_succ_rpow_neg hσ
  have heq_term : ∀ e : Finset.range k → ℕ,
      ENNReal.ofReal ((xProd k e) ^ (-σ)) =
        ∏ i : Finset.range k, (ENNReal.ofReal (r i.1)) ^ (e i) := fun e ↦ by
    rw [xProd_def,
      finset_prod_rpow_of_pos _ _ (fun i _ ↦ pow_pos (liNode_pos (i.1 + 1)) _) (-σ)]
    have hpow : ∀ i : Finset.range k,
        ((liNode (i.1 + 1)) ^ (e i)) ^ (-σ) = (r i.1) ^ (e i) := fun i ↦ by
      have h0 : 0 ≤ liNode (i.1 + 1) := (liNode_pos (i.1 + 1)).le
      rw [← Real.rpow_natCast (liNode (i.1 + 1)), ← Real.rpow_mul h0, mul_comm,
        Real.rpow_mul h0, Real.rpow_natCast]
    simp_rw [hpow]
    rw [ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ pow_nonneg (hr_pos i.1).le _)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [ENNReal.ofReal_pow (hr_pos i.1).le]
  simp_rw [heq_term]
  rw [tsum_pi_prod_pow_ennreal (Finset.range k) (fun i ↦ ENNReal.ofReal (r i))]
  have hgeom : ∀ i : ℕ, (∑' n : ℕ, (ENNReal.ofReal (r i)) ^ n) =
      ENNReal.ofReal ((1 - r i)⁻¹) := fun i ↦ by
    simp_rw [← ENNReal.ofReal_pow (hr_pos i).le]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ pow_nonneg (hr_pos i).le n)
      (summable_geometric_of_lt_one (hr_pos i).le (hr_lt_one i)),
      tsum_geometric_of_lt_one (hr_pos i).le (hr_lt_one i)]
  simp_rw [hgeom]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ inv_nonneg.mpr (sub_pos.mpr (hr_lt_one i)).le)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ∏ i ∈ Finset.range k, (1 - r i)⁻¹
      ≤ ∏ i ∈ Finset.range k, Real.exp (2 * r i) := by
        refine finset_prod_le_prod_real (Finset.range k)
          (fun i _ ↦ inv_nonneg.mpr (sub_pos.mpr (hr_lt_one i)).le) fun i _ ↦ ?_
        have hinv : (1 - r i)⁻¹ ≤ 1 + 2 * r i := by
          rw [inv_le_iff_one_le_mul₀ (sub_pos.mpr (hr_lt_one i))]
          nlinarith [hr_pos i, hr_half i]
        exact hinv.trans (by linarith [Real.add_one_le_exp (2 * r i)])
    _ = Real.exp (∑ i ∈ Finset.range k, 2 * r i) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (2 * ∑' i : ℕ, r i) := by
        rw [← Finset.mul_sum]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (hsum_r.sum_le_tsum (Finset.range k) fun i _ ↦ (hr_pos i).le) zero_le_two)

/-- Quantitative probability upper bound for `badGapEvent A k` under
`Measure.infinitePi liNodeMeasure` when $A > 1$. -/
theorem measure_badGapEvent_le {A : ℝ} (hA : 1 < A) (k : ℕ) :
    Measure.infinitePi liNodeMeasure (badGapEvent A k) ≤
      ENNReal.ofReal (4 * Real.exp (2 * ∑' i : ℕ, (liNode (i + 1)) ^ (-(1 + A))) *
          Real.exp (2 * ∑' i : ℕ, (liNode (i + 1)) ^ (-A))) *
        ENNReal.ofReal ((liNode (k + 1)) ^ (-A)) := by
  let P : Measure (ℕ → ℝ) := Measure.infinitePi liNodeMeasure
  let E (j : ℕ) (e f : Finset.range k → ℕ) : Set (ℕ → ℝ) :=
    {ω : ℕ → ℝ | ω k ∈ Set.Icc
      (gapCenter k j e f ((Finset.range k).restrict ω) - gapRadius A k j e f)
      (gapCenter k j e f ((Finset.range k).restrict ω) + gapRadius A k j e f)}
  have h1 : P (badGapEvent A k) ≤
      ∑' j : ℕ, ∑' e : Finset.range k → ℕ, ∑' f : Finset.range k → ℕ,
        ENNReal.ofReal (2 * gapRadius A k j e f) := by
    rw [badGapEvent_def]
    refine (measure_iUnion_le _).trans (tsum_le_tsum fun j ↦ ?_)
    refine (measure_iUnion_le _).trans (tsum_le_tsum fun e ↦ ?_)
    refine (measure_iUnion_le _).trans (tsum_le_tsum fun f ↦ ?_)
    exact measure_eval_mem_Icc_le k (gapCenter k j e f) (measurable_gapCenter k j e f)
      (gapRadius A k j e f)
  have hfac : ∀ (j : ℕ) (e f : Finset.range k → ℕ),
      ENNReal.ofReal (2 * gapRadius A k j e f) =
        ENNReal.ofReal 2 *
          ENNReal.ofReal ((liNode (k + 1)) ^ (1 - (A + 1) * (j + 1 : ℝ))) *
          ENNReal.ofReal ((xProd k e) ^ (-(1 + A))) *
          ENNReal.ofReal ((xProd k f) ^ (-A)) := fun j e f ↦ by
    rw [gapRadius_eq_mul_rpow, ← mul_assoc, ← mul_assoc,
      ENNReal.ofReal_mul (mul_nonneg (mul_nonneg zero_le_two
        (Real.rpow_nonneg (liNode_pos (k + 1)).le _))
        (Real.rpow_nonneg (xProd_pos k e).le _)),
      ENNReal.ofReal_mul (mul_nonneg zero_le_two (Real.rpow_nonneg (liNode_pos (k + 1)).le _)),
      ENNReal.ofReal_mul zero_le_two]
  have hfactor :
      (∑' j : ℕ, ∑' e : Finset.range k → ℕ, ∑' f : Finset.range k → ℕ,
        ENNReal.ofReal (2 * gapRadius A k j e f)) =
      ENNReal.ofReal 2 *
        (∑' j : ℕ, ENNReal.ofReal ((liNode (k + 1)) ^ (1 - (A + 1) * (j + 1 : ℝ)))) *
        (∑' e : Finset.range k → ℕ, ENNReal.ofReal ((xProd k e) ^ (-(1 + A)))) *
        (∑' f : Finset.range k → ℕ, ENNReal.ofReal ((xProd k f) ^ (-A))) := by
    simp_rw [hfac, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left,
      ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
  have hj_bound :
      (∑' j : ℕ, ENNReal.ofReal ((liNode (k + 1)) ^ (1 - (A + 1) * (j + 1 : ℝ)))) ≤
        ENNReal.ofReal 2 * ENNReal.ofReal ((liNode (k + 1)) ^ (-A)) := by
    set x : ℝ := liNode (k + 1)
    have hx_pos : 0 < x := liNode_pos (k + 1)
    set q : ℝ := x ^ (-(A + 1))
    have hq_pos : 0 < q := Real.rpow_pos_of_pos hx_pos _
    have hq_half : q < 1 / 2 := liNode_succ_rpow_neg_lt_half (by linarith : 1 < A + 1) k
    have hq_lt_one : q < 1 := hq_half.trans (by norm_num)
    have hj_eq : ∀ j : ℕ,
        x ^ (1 - (A + 1) * (j + 1 : ℝ)) = x ^ (-A) * q ^ j := fun j ↦ by
      have hexp : 1 - (A + 1) * (j + 1 : ℝ) = -A + -(A + 1) * (j : ℝ) := by ring
      rw [hexp, Real.rpow_add hx_pos, Real.rpow_mul hx_pos.le, Real.rpow_natCast]
    simp_rw [hj_eq, ENNReal.ofReal_mul (Real.rpow_nonneg hx_pos.le _), ENNReal.tsum_mul_left]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ pow_nonneg hq_pos.le j)
      (summable_geometric_of_lt_one hq_pos.le hq_lt_one),
      tsum_geometric_of_lt_one hq_pos.le hq_lt_one, mul_comm]
    refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
    rw [inv_le_iff_one_le_mul₀ (sub_pos.mpr hq_lt_one)]
    linarith
  let M₁ : ℝ := Real.exp (2 * ∑' i : ℕ, (liNode (i + 1)) ^ (-(1 + A)))
  let M₂ : ℝ := Real.exp (2 * ∑' i : ℕ, (liNode (i + 1)) ^ (-A))
  have hM₁ : (∑' e : Finset.range k → ℕ, ENNReal.ofReal ((xProd k e) ^ (-(1 + A)))) ≤
      ENNReal.ofReal M₁ := tsum_xProd_rpow_neg_le (by linarith : 1 < 1 + A) k
  have hM₂ : (∑' f : Finset.range k → ℕ, ENNReal.ofReal ((xProd k f) ^ (-A))) ≤
      ENNReal.ofReal M₂ := tsum_xProd_rpow_neg_le hA k
  calc P (badGapEvent A k)
      ≤ ENNReal.ofReal 2 *
          (∑' j : ℕ, ENNReal.ofReal ((liNode (k + 1)) ^ (1 - (A + 1) * (j + 1 : ℝ)))) *
          (∑' e : Finset.range k → ℕ, ENNReal.ofReal ((xProd k e) ^ (-(1 + A)))) *
          (∑' f : Finset.range k → ℕ, ENNReal.ofReal ((xProd k f) ^ (-A))) := h1.trans_eq hfactor
    _ ≤ ENNReal.ofReal 2 * (ENNReal.ofReal 2 * ENNReal.ofReal ((liNode (k + 1)) ^ (-A))) *
          ENNReal.ofReal M₁ * ENNReal.ofReal M₂ := by
        gcongr
    _ = ENNReal.ofReal (4 * M₁ * M₂) * ENNReal.ofReal ((liNode (k + 1)) ^ (-A)) := by
        have h4 : (4 : ℝ) * M₁ * M₂ = 2 * 2 * M₁ * M₂ := by ring
        rw [h4, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul zero_le_two]
        ring

/-- Borel--Cantelli summability: for every $A > 1$, the probabilities of `badGapEvent A k`
under `Measure.infinitePi liNodeMeasure` have finite sum over $k \in \mathbb{N}$. -/
theorem tsum_measure_badGapEvent_lt_top {A : ℝ} (hA : 1 < A) :
    (∑' k : ℕ, Measure.infinitePi liNodeMeasure (badGapEvent A k)) < ⊤ := by
  let C : ℝ := 4 * Real.exp (2 * ∑' i : ℕ, (liNode (i + 1)) ^ (-(1 + A))) *
    Real.exp (2 * ∑' i : ℕ, (liNode (i + 1)) ^ (-A))
  have hle : (∑' k : ℕ, Measure.infinitePi liNodeMeasure (badGapEvent A k)) ≤
      ENNReal.ofReal C * ∑' k : ℕ, ENNReal.ofReal ((liNode (k + 1)) ^ (-A)) := by
    rw [← ENNReal.tsum_mul_left]
    exact tsum_le_tsum fun k ↦ measure_badGapEvent_le hA k
  have hsum : (∑' k : ℕ, ENNReal.ofReal ((liNode (k + 1)) ^ (-A))) < ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ Real.rpow_nonneg (liNode_pos (k + 1)).le _)
      (summable_liNode_succ_rpow_neg hA)]
    exact ENNReal.ofReal_lt_top
  exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hsum)

/-- First Borel--Cantelli conclusion: for every $A > 1$, almost surely under
`Measure.infinitePi liNodeMeasure`, the sample sequence $\omega$ lies outside
`badGapEvent A k` for all sufficiently large $k \in \mathbb{N}$. -/
theorem ae_eventually_notMem_badGapEvent_infinitePi {A : ℝ} (hA : 1 < A) :
    ∀ᵐ ω ∂Measure.infinitePi liNodeMeasure, ∀ᶠ k in atTop, ω ∉ badGapEvent A k :=
  MeasureTheory.ae_eventually_notMem (tsum_measure_badGapEvent_lt_top hA).ne

/-! ### 3. Deterministic Finite Pruning and Pairwise Diophantine Separation -/

/-- Removing finitely many primes from the range of a Beurling prime sequence preserves
`Beurling.IsPrimeSet`. -/
theorem isPrimeSet_range_sdiff_image {ω : ℕ → ℝ} (hω : IsPrimeSeq ω) (S : Finset ℕ) :
    IsPrimeSet (Set.range ω \ ω '' (S : Set ℕ)) :=
  hω.isPrimeSet_range.mono Set.sdiff_subset

/-- Removing finitely many primes from the range of a Beurling prime sequence leaves an infinite
set. -/
theorem infinite_range_sdiff_image {ω : ℕ → ℝ} (hω : IsPrimeSeq ω) (S : Finset ℕ) :
    (Set.range ω \ ω '' (S : Set ℕ)).Infinite :=
  hω.infinite_range.sdiff (S.finite_toSet.image ω)

private lemma abs_sub_mul_pow_le_abs_pow_sub {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (j : ℕ) :
    |u - v| * u ^ j ≤ |u ^ (j + 1) - v ^ (j + 1)| := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hmul : |u - v| * u ^ (j + 1) ≤ |u ^ (j + 1) - v ^ (j + 1)| * u := by
      rw [pow_succ, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right ih hu
    refine hmul.trans ?_
    rcases le_total v u with hvu | huv
    · rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hv hvu _)),
        abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hv hvu _))]
      nlinarith [mul_le_mul_of_nonneg_right hvu (pow_nonneg hv (j + 1)),
        pow_succ' v (j + 1), pow_succ u (j + 1)]
    · rw [abs_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ hu huv _)),
        abs_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ hu huv _))]
      nlinarith [mul_le_mul_of_nonneg_right huv (pow_nonneg hv (j + 1)),
        pow_succ' v (j + 1), pow_succ u (j + 1)]

private lemma mem_badGapEvent_of_max_prime {A : ℝ} (hA : 0 ≤ A) {ω : ℕ → ℝ} (hω : IsPrimeSeq ω)
    (hlow : ∀ n : ℕ, liNode (n + 1) ≤ ω n) {S : Finset ℕ}
    {d₁ d₂ : (Set.range ω \ ω '' (S : Set ℕ) : Set ℝ) →₀ ℕ}
    {k : ℕ} {p_max : (Set.range ω \ ω '' (S : Set ℕ) : Set ℝ)}
    (hp_eq : ω k = p_max.1)
    (hd₁_pos : d₁ p_max ≠ 0) (hd₂_zero : d₂ p_max = 0)
    (hmax : ∀ p ∈ d₁.support ∪ d₂.support, ∀ n : ℕ, ω n = p.1 → n ≤ k)
    (hclose : |(factorizationMap _ d₁ : ℝ) - (factorizationMap _ d₂ : ℝ)| <
      ((factorizationMap _ d₁ : ℝ) * (factorizationMap _ d₂ : ℝ)) ^ (-A)) :
    ω ∈ badGapEvent A k := by
  classical
  let P_pruned : Set ℝ := Set.range ω \ ω '' (S : Set ℕ)
  have hP : IsPrimeSet P_pruned := isPrimeSet_range_sdiff_image hω S
  let idx : P_pruned → ℕ := fun p ↦ Classical.choose p.2.1
  have hω_idx : ∀ p : P_pruned, ω (idx p) = p.1 := fun p ↦ Classical.choose_spec p.2.1
  have hidx_inj : Function.Injective idx := fun p q hpq ↦
    Subtype.ext (by rw [← hω_idx p, ← hω_idx q, hpq])
  have hidx_max : idx p_max = k := hω.strictMono.injective ((hω_idx p_max).trans hp_eq.symm)
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hd₁_pos
  let e : Finset.range k → ℕ := fun i ↦ if h : ω i.1 ∈ P_pruned then d₁ ⟨ω i.1, h⟩ else 0
  let f : Finset.range k → ℕ := fun i ↦ if h : ω i.1 ∈ P_pruned then d₂ ⟨ω i.1, h⟩ else 0
  let ν' : ℝ := ∏ i : Finset.range k, (ω i.1) ^ (e i)
  let μ' : ℝ := ∏ i : Finset.range k, (ω i.1) ^ (f i)
  have hprod_eval : ∀ (d : P_pruned →₀ ℕ) (T : Finset P_pruned),
      T ⊆ d.support →
      (∀ p ∈ T, idx p < k) →
      (∀ p ∈ d.support, p ∉ T → idx p = k) →
      (∏ p ∈ T, p.1 ^ (d p)) =
        ∏ i : Finset.range k, (ω i.1) ^ (if h : ω i.1 ∈ P_pruned then d ⟨ω i.1, h⟩ else 0) := by
    intro d T hTsub hTlt hTcompl
    have himg_sub : T.image idx ⊆ Finset.range k := fun n hn ↦ by
      obtain ⟨p, hpT, rfl⟩ := Finset.mem_image.mp hn
      exact Finset.mem_range.mpr (hTlt p hpT)
    rw [Finset.prod_coe_sort (Finset.range k)
      (fun i ↦ (ω i) ^ (if h : ω i ∈ P_pruned then d ⟨ω i, h⟩ else 0))]
    rw [← Finset.prod_subset himg_sub]
    · rw [Finset.prod_image (fun p _ q _ h ↦ hidx_inj h)]
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      have hmem : ω (idx p) ∈ P_pruned := (hω_idx p).symm ▸ p.2
      rw [dite_eq_left hmem]
      have hsub_eq : (⟨ω (idx p), hmem⟩ : P_pruned) = p := Subtype.ext (hω_idx p)
      rw [hsub_eq, hω_idx p]
    · intro i hi hni
      by_cases hmem : ω i ∈ P_pruned
      · rw [dite_eq_left hmem]
        let p : P_pruned := ⟨ω i, hmem⟩
        have hidx_p : idx p = i := hω.strictMono.injective (hω_idx p)
        have hp_not_supp : p ∉ d.support := by
          intro hp_supp
          by_cases hpT : p ∈ T
          · exact hni (Finset.mem_image.mpr ⟨p, hpT, hidx_p⟩)
          · have hik : i = k := hidx_p ▸ hTcompl p hp_supp hpT
            exact (Finset.mem_range.mp hi).ne hik
        rw [Finsupp.notMem_support_iff.mp hp_not_supp, pow_zero]
      · rw [dite_eq_right hmem, pow_zero]
  have hμ₁_eq : (factorizationMap P_pruned d₂ : ℝ) = μ' := by
    rw [coe_factorizationMap, Finsupp.prod]
    refine hprod_eval d₂ d₂.support Finset.Subset.rfl ?_ (fun _ hp hn ↦ (hn hp).elim)
    intro p hp
    have hle : idx p ≤ k := hmax p (Finset.mem_union_right _ hp) (idx p) (hω_idx p)
    have hne : idx p ≠ k := fun h ↦ by
      have hp_eq' : p = p_max := hidx_inj (h.trans hidx_max.symm)
      exact (Finsupp.mem_support_iff.mp hp) (hp_eq' ▸ hd₂_zero)
    omega
  have hν₁_eq : (factorizationMap P_pruned d₁ : ℝ) = (ω k) ^ (j + 1) * ν' := by
    rw [coe_factorizationMap, Finsupp.prod]
    have hp_mem : p_max ∈ d₁.support := Finsupp.mem_support_iff.mpr hd₁_pos
    rw [← Finset.mul_prod_erase d₁.support (fun p ↦ p.1 ^ (d₁ p)) hp_mem, hj, hp_eq]
    congr 1
    refine hprod_eval d₁ (d₁.support.erase p_max) (Finset.erase_subset _ _) ?_ ?_
    · intro p hp
      have hle : idx p ≤ k :=
        hmax p (Finset.mem_union_left _ (Finset.mem_of_mem_erase hp)) (idx p) (hω_idx p)
      have hne : idx p ≠ k := fun h ↦
        (Finset.ne_of_mem_erase hp) (hidx_inj (h.trans hidx_max.symm))
      omega
    · intro p hp hne
      have hp_eq' : p = p_max := by
        by_contra h
        exact hne (Finset.mem_erase.mpr ⟨h, hp⟩)
      exact hp_eq' ▸ hidx_max
  have hωk_ge : liNode (k + 1) ≤ ω k := hlow k
  have hωk_pos : 0 < ω k := (liNode_pos (k + 1)).trans_le hωk_ge
  have hx_le_ν' : xProd k e ≤ ν' := by
    rw [xProd_def]
    exact finset_prod_le_prod_real Finset.univ
      (fun i _ ↦ pow_nonneg (liNode_pos (i.1 + 1)).le _)
      fun i _ ↦ pow_le_pow_left₀ (liNode_pos (i.1 + 1)).le (hlow i.1) (e i)
  have hx_le_μ' : xProd k f ≤ μ' := by
    rw [xProd_def]
    exact finset_prod_le_prod_real Finset.univ
      (fun i _ ↦ pow_nonneg (liNode_pos (i.1 + 1)).le _)
      fun i _ ↦ pow_le_pow_left₀ (liNode_pos (i.1 + 1)).le (hlow i.1) (f i)
  have hν'_pos : 0 < ν' := (xProd_pos k e).trans_le hx_le_ν'
  have hμ'_pos : 0 < μ' := (xProd_pos k f).trans_le hx_le_μ'
  rw [hν₁_eq, hμ₁_eq] at hclose
  have hpow_close : |(ω k) ^ (j + 1) - μ' / ν'| <
      (ω k) ^ (-A * (j + 1 : ℝ)) * (ν') ^ (-(1 + A)) * (μ') ^ (-A) := by
    have hmul : |(ω k) ^ (j + 1) - μ' / ν'| * ν' = |(ω k) ^ (j + 1) * ν' - μ'| := by
      calc |(ω k) ^ (j + 1) - μ' / ν'| * ν'
          = |(ω k) ^ (j + 1) - μ' / ν'| * |ν'| := by rw [abs_of_pos hν'_pos]
        _ = |((ω k) ^ (j + 1) - μ' / ν') * ν'| := (abs_mul _ _).symm
        _ = |(ω k) ^ (j + 1) * ν' - μ'| := by congr 1; field_simp [hν'_pos.ne']
    have hdiv := (lt_div_iff₀ hν'_pos).mpr (hmul.symm ▸ hclose)
    refine hdiv.trans_eq ?_
    rw [Real.mul_rpow (mul_nonneg (pow_nonneg hωk_pos.le _) hν'_pos.le) hμ'_pos.le,
      Real.mul_rpow (pow_nonneg hωk_pos.le _) hν'_pos.le,
      ← Real.rpow_natCast (ω k) (j + 1), ← Real.rpow_mul hωk_pos.le,
      div_eq_mul_inv, ← Real.rpow_neg_one ν']
    have hν'_exp : (ν') ^ (-A) * (ν') ^ (-1 : ℝ) = (ν') ^ (-(1 + A)) := by
      rw [← Real.rpow_add hν'_pos]
      congr 1; ring
    have hω_exp : ((j + 1 : ℕ) : ℝ) * -A = -A * (j + 1 : ℝ) := by push_cast; ring
    rw [hω_exp]
    calc (ω k) ^ (-A * (j + 1 : ℝ)) * (ν') ^ (-A) * (μ') ^ (-A) * (ν') ^ (-1 : ℝ)
        = (ω k) ^ (-A * (j + 1 : ℝ)) * ((ν') ^ (-A) * (ν') ^ (-1 : ℝ)) * (μ') ^ (-A) := by ring
      _ = (ω k) ^ (-A * (j + 1 : ℝ)) * (ν') ^ (-(1 + A)) * (μ') ^ (-A) := by rw [hν'_exp]
  let c : ℝ := gapCenter k j e f ((Finset.range k).restrict ω)
  have hc_eq : c = (μ' / ν') ^ ((j + 1 : ℝ)⁻¹) := by
    rw [show c = gapCenter k j e f ((Finset.range k).restrict ω) from rfl, gapCenter_def]
    rfl
  have hc_nonneg : 0 ≤ c := by
    rw [hc_eq]
    exact Real.rpow_nonneg (div_pos hμ'_pos hν'_pos).le _
  have hc_pow : c ^ (j + 1) = μ' / ν' := by
    rw [hc_eq, ← Real.rpow_natCast _ (j + 1), ← Real.rpow_mul (div_pos hμ'_pos hν'_pos).le,
      Nat.cast_add_one, inv_mul_cancel₀ (by positivity : (j : ℝ) + 1 ≠ 0), Real.rpow_one]
  have habs_le : |ω k - c| ≤
      (ω k) ^ (1 - (A + 1) * (j + 1 : ℝ)) * (ν') ^ (-(1 + A)) * (μ') ^ (-A) := by
    have hstep := (abs_sub_mul_pow_le_abs_pow_sub hωk_pos.le hc_nonneg j).trans
      (hc_pow ▸ hpow_close.le)
    refine ((le_div_iff₀ (pow_pos hωk_pos j)).mpr hstep).trans_eq ?_
    rw [div_eq_mul_inv, ← Real.rpow_natCast (ω k) j, ← Real.rpow_neg hωk_pos.le]
    have hexp : -A * (j + 1 : ℝ) + -(j : ℝ) = 1 - (A + 1) * (j + 1 : ℝ) := by ring
    calc (ω k) ^ (-A * (j + 1 : ℝ)) * (ν') ^ (-(1 + A)) * (μ') ^ (-A) * (ω k) ^ (-(j : ℝ))
        = ((ω k) ^ (-A * (j + 1 : ℝ)) * (ω k) ^ (-(j : ℝ))) *
            (ν') ^ (-(1 + A)) * (μ') ^ (-A) := by ring
      _ = (ω k) ^ (1 - (A + 1) * (j + 1 : ℝ)) * (ν') ^ (-(1 + A)) * (μ') ^ (-A) := by
          rw [← Real.rpow_add hωk_pos, hexp]
  have hrad_le : |ω k - c| ≤ gapRadius A k j e f := by
    rw [gapRadius_eq_mul_rpow]
    have h1 : (ω k) ^ (1 - (A + 1) * (j + 1 : ℝ)) ≤
        (liNode (k + 1)) ^ (1 - (A + 1) * (j + 1 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (liNode_pos (k + 1)) hωk_ge
        (by nlinarith [Nat.cast_nonneg (α := ℝ) j])
    have h2 : (ν') ^ (-(1 + A)) ≤ (xProd k e) ^ (-(1 + A)) :=
      Real.rpow_le_rpow_of_nonpos (xProd_pos k e) hx_le_ν' (by linarith)
    have h3 : (μ') ^ (-A) ≤ (xProd k f) ^ (-A) :=
      Real.rpow_le_rpow_of_nonpos (xProd_pos k f) hx_le_μ' (by linarith)
    refine habs_le.trans ?_
    have h12 : (ω k) ^ (1 - (A + 1) * (j + 1 : ℝ)) * (ν') ^ (-(1 + A)) ≤
        (liNode (k + 1)) ^ (1 - (A + 1) * (j + 1 : ℝ)) * (xProd k e) ^ (-(1 + A)) :=
      mul_le_mul h1 h2 (Real.rpow_nonneg hν'_pos.le _)
        (Real.rpow_nonneg (liNode_pos (k + 1)).le _)
    exact mul_le_mul h12 h3 (Real.rpow_nonneg hμ'_pos.le _)
      (mul_nonneg (Real.rpow_nonneg (liNode_pos (k + 1)).le _)
        (Real.rpow_nonneg (xProd_pos k e).le _))
  rw [mem_badGapEvent_iff]
  refine ⟨j, e, f, ?_⟩
  have hIcc := abs_sub_le_iff.mp hrad_le
  exact ⟨by linarith [hIcc.2], by linarith [hIcc.1]⟩

/-- Deterministic finite-pruning gap lemma: if $\omega$ is a Beurling prime sequence satisfying
$\mathrm{liNode}(n + 1) \le \omega(n)$ for all $n \in \mathbb{N}$, $A \ge 0$, and $S \subseteq
\mathbb{N}$ is a finite set such that $\omega \notin \mathrm{badGapEvent}\;A\;k$ for every
$k \notin S$, then all distinct Beurling integers $\nu, \mu$ generated by the pruned prime set
$\mathrm{range}(\omega) \setminus \omega(S)$ satisfy $|\nu - \mu| \ge (\nu \mu)^{-A}$. -/
theorem pairwise_gap_of_sdiff_finset {A : ℝ} (hA : 0 ≤ A) {ω : ℕ → ℝ} (hω : IsPrimeSeq ω)
    (hlow : ∀ n : ℕ, liNode (n + 1) ≤ ω n) {S : Finset ℕ}
    (hnot : ∀ k : ℕ, k ∉ S → ω ∉ badGapEvent A k)
    (ν μ : integers (Set.range ω \ ω '' (S : Set ℕ))) (hne : (ν : ℝ) ≠ (μ : ℝ)) :
    ((ν : ℝ) * (μ : ℝ)) ^ (-A) ≤ |(ν : ℝ) - (μ : ℝ)| := by
  classical
  let P_pruned : Set ℝ := Set.range ω \ ω '' (S : Set ℕ)
  have hP : IsPrimeSet P_pruned := isPrimeSet_range_sdiff_image hω S
  by_contra! hlt
  let e₁ : P_pruned →₀ ℕ := Multiplicative.toAdd ((factorizationMulEquiv hP).symm ν)
  let e₂ : P_pruned →₀ ℕ := Multiplicative.toAdd ((factorizationMulEquiv hP).symm μ)
  have hν_eq : ν = factorizationMap P_pruned e₁ := by
    apply Subtype.ext
    rw [← (factorizationMulEquiv hP).apply_symm_apply ν, coe_factorizationMulEquiv_apply,
      ← coe_factorizationMap]
  have hμ_eq : μ = factorizationMap P_pruned e₂ := by
    apply Subtype.ext
    rw [← (factorizationMulEquiv hP).apply_symm_apply μ, coe_factorizationMulEquiv_apply,
      ← coe_factorizationMap]
  let g_exp : P_pruned →₀ ℕ := e₁ ⊓ e₂
  let d₁ : P_pruned →₀ ℕ := e₁ - g_exp
  let d₂ : P_pruned →₀ ℕ := e₂ - g_exp
  have he₁_add : g_exp + d₁ = e₁ := by
    ext p; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.inf_apply, g_exp, d₁]; omega
  have he₂_add : g_exp + d₂ = e₂ := by
    ext p; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.inf_apply, g_exp, d₂]; omega
  have hdisj : ∀ p : P_pruned, d₁ p = 0 ∨ d₂ p = 0 := fun p ↦ by
    simp only [Finsupp.tsub_apply, Finsupp.inf_apply, g_exp, d₁, d₂]; omega
  let g : integers P_pruned := factorizationMap P_pruned g_exp
  let ν₁ : integers P_pruned := factorizationMap P_pruned d₁
  let μ₁ : integers P_pruned := factorizationMap P_pruned d₂
  have hν_mul : (ν : ℝ) = (g : ℝ) * (ν₁ : ℝ) := by
    rw [hν_eq, ← he₁_add, factorizationMap_add, Submonoid.coe_mul]
  have hμ_mul : (μ : ℝ) = (g : ℝ) * (μ₁ : ℝ) := by
    rw [hμ_eq, ← he₂_add, factorizationMap_add, Submonoid.coe_mul]
  have hg_ge : 1 ≤ (g : ℝ) := hP.one_le_of_mem_integers g.2
  have hg_pos : 0 < (g : ℝ) := zero_lt_one.trans_le hg_ge
  have hν₁_pos : 0 < (ν₁ : ℝ) := hP.pos_of_mem_integers ν₁.2
  have hμ₁_pos : 0 < (μ₁ : ℝ) := hP.pos_of_mem_integers μ₁.2
  have hclose : |(ν₁ : ℝ) - (μ₁ : ℝ)| < ((ν₁ : ℝ) * (μ₁ : ℝ)) ^ (-A) := by
    have hleft : |(ν₁ : ℝ) - (μ₁ : ℝ)| ≤ |(ν : ℝ) - (μ : ℝ)| := by
      rw [hν_mul, hμ_mul, ← mul_sub, abs_mul, abs_of_pos hg_pos]
      exact le_mul_of_one_le_left (abs_nonneg _) hg_ge
    have hright : ((ν : ℝ) * (μ : ℝ)) ^ (-A) ≤ ((ν₁ : ℝ) * (μ₁ : ℝ)) ^ (-A) := by
      rw [hν_mul, hμ_mul, show (g : ℝ) * (ν₁ : ℝ) * ((g : ℝ) * (μ₁ : ℝ)) =
        ((g : ℝ) * (g : ℝ)) * ((ν₁ : ℝ) * (μ₁ : ℝ)) by ring,
        Real.mul_rpow (mul_nonneg hg_pos.le hg_pos.le) (mul_nonneg hν₁_pos.le hμ₁_pos.le)]
      have hgg : ((g : ℝ) * (g : ℝ)) ^ (-A) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (one_le_mul_of_one_le_of_one_le hg_ge hg_ge)
          (neg_nonpos.mpr hA)
      exact mul_le_of_le_one_left (Real.rpow_nonneg (mul_nonneg hν₁_pos.le hμ₁_pos.le) _) hgg
    exact hleft.trans_lt (hlt.trans_le hright)
  have hd_ne : d₁ ≠ d₂ := fun h ↦ hne (by
    rw [hν_eq, hμ_eq, ← he₁_add, ← he₂_add, h])
  have hsupp_ne : (d₁.support ∪ d₂.support).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty] at hempty
    exact hd_ne ((Finsupp.support_eq_empty.mp hempty.1).trans
      (Finsupp.support_eq_empty.mp hempty.2).symm)
  let idx : P_pruned → ℕ := fun p ↦ Classical.choose p.2.1
  have hω_idx : ∀ p : P_pruned, ω (idx p) = p.1 := fun p ↦ Classical.choose_spec p.2.1
  have hidx_notS : ∀ p : P_pruned, idx p ∉ S := fun p hpS ↦
    p.2.2 ⟨idx p, hpS, hω_idx p⟩
  let Kset : Finset ℕ := (d₁.support ∪ d₂.support).image idx
  have hKset_ne : Kset.Nonempty := hsupp_ne.image idx
  let k : ℕ := Kset.max' hKset_ne
  obtain ⟨p_max, hp_max_supp, hp_max_idx⟩ := Finset.mem_image.mp (Finset.max'_mem Kset hKset_ne)
  have hk_notS : k ∉ S := by
    change Kset.max' hKset_ne ∉ S
    rw [← hp_max_idx]
    exact hidx_notS p_max
  have hp_eq : ω k = p_max.1 := by
    change ω (Kset.max' hKset_ne) = p_max.1
    rw [← hp_max_idx]
    exact hω_idx p_max
  have hmax : ∀ p ∈ d₁.support ∪ d₂.support, ∀ n : ℕ, ω n = p.1 → n ≤ k := fun p hp n hn ↦ by
    have hn_eq : n = idx p := hω.strictMono.injective (hn.trans (hω_idx p).symm)
    rw [hn_eq]
    exact Finset.le_max' Kset (idx p) (Finset.mem_image_of_mem idx hp)
  have hbad : ω ∈ badGapEvent A k := by
    rcases hdisj p_max with hd₁_zero | hd₂_zero
    · have hd₂_pos : d₂ p_max ≠ 0 := by
        rcases Finset.mem_union.mp hp_max_supp with h1 | h2
        · exact absurd hd₁_zero (Finsupp.mem_support_iff.mp h1)
        · exact Finsupp.mem_support_iff.mp h2
      have hclose_symm : |(μ₁ : ℝ) - (ν₁ : ℝ)| < ((μ₁ : ℝ) * (ν₁ : ℝ)) ^ (-A) := by
        rwa [abs_sub_comm, mul_comm (μ₁ : ℝ)]
      exact mem_badGapEvent_of_max_prime hA hω hlow hp_eq hd₂_pos hd₁_zero
        (fun p hp ↦ hmax p (Finset.union_comm d₂.support d₁.support ▸ hp)) hclose_symm
    · have hd₁_pos : d₁ p_max ≠ 0 := by
        rcases Finset.mem_union.mp hp_max_supp with h1 | h2
        · exact Finsupp.mem_support_iff.mp h1
        · exact absurd hd₂_zero (Finsupp.mem_support_iff.mp h2)
      exact mem_badGapEvent_of_max_prime hA hω hlow hp_eq hd₁_pos hd₂_zero hmax hclose
  exact hnot k hk_notS hbad

/-- Almost surely under `Measure.infinitePi liNodeMeasure`, for any exponent $A > 1$,
there exists a finite index set $S \subseteq \mathbb{N}$ such that the pruned prime set
$\mathrm{range}(\omega) \setminus \omega(S)$ is an infinite Beurling prime set whose Beurling
integers satisfy $|\nu - \mu| \ge (\nu \mu)^{-A}$ for all distinct $\nu, \mu$. -/
theorem ae_exists_finset_sdiff_gap_infinitePi {A : ℝ} (hA : 1 < A) :
    ∀ᵐ ω ∂Measure.infinitePi liNodeMeasure,
      ∃ S : Finset ℕ,
        IsPrimeSet (Set.range ω \ ω '' (S : Set ℕ)) ∧
        (Set.range ω \ ω '' (S : Set ℕ)).Infinite ∧
        ∀ ν μ : integers (Set.range ω \ ω '' (S : Set ℕ)),
          (ν : ℝ) ≠ (μ : ℝ) → ((ν : ℝ) * (μ : ℝ)) ^ (-A) ≤ |(ν : ℝ) - (μ : ℝ)| := by
  filter_upwards [ae_isPrimeSeq_infinitePi, ae_mem_Ioo_liNode_infinitePi,
    ae_eventually_notMem_badGapEvent_infinitePi hA] with ω hω hIoo hev
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hev
  refine ⟨Finset.range K, isPrimeSet_range_sdiff_image hω (Finset.range K),
    infinite_range_sdiff_image hω (Finset.range K), fun ν μ hne ↦ ?_⟩
  refine pairwise_gap_of_sdiff_finset (by linarith) hω (fun n ↦ (hIoo n).1.le)
    (fun k hk ↦ hK k (Nat.le_of_not_lt (Finset.mem_range.not.mp hk))) ν μ hne

/-! ### 4. From Pairwise Power-Law Gaps to `HasPolyGap` and Bohr's Condition -/

/-- Any nonempty Beurling prime set $P$ whose distinct Beurling integers satisfy
$|\nu - \mu| \ge (\nu \mu)^{-A}$ with $A \ge 0$ satisfies `Beurling.HasPolyGap` with
constants $c = 1$ and $C = 2A$. -/
theorem hasPolyGap_of_pairwise_rpow_gap {P : Set ℝ} (hP : IsPrimeSet P) (hne : P.Nonempty)
    {A : ℝ} (hA : 0 ≤ A)
    (hgap : ∀ ν μ : integers P, (ν : ℝ) ≠ (μ : ℝ) →
      ((ν : ℝ) * (μ : ℝ)) ^ (-A) ≤ |(ν : ℝ) - (μ : ℝ)|) :
    HasPolyGap (integerSeq hP hne) 1 (2 * A) := by
  refine ⟨zero_lt_one, integerSeq_strictMono hP hne, one_le_integerSeq hP hne 0, fun n ↦ ?_⟩
  let a : integers P := ⟨integerSeq hP hne (n + 1), integerSeq_mem_integers hP hne (n + 1)⟩
  let b : integers P := ⟨integerSeq hP hne n, integerSeq_mem_integers hP hne n⟩
  have hlt : (b : ℝ) < (a : ℝ) := integerSeq_strictMono hP hne (Nat.lt_succ_self n)
  have ha_pos : 0 < (a : ℝ) := integerSeq_pos hP hne (n + 1)
  have hb_pos : 0 < (b : ℝ) := integerSeq_pos hP hne n
  have hstep := hgap a b hlt.ne'
  rw [abs_of_pos (sub_pos.mpr hlt)] at hstep
  have hprod_le : (a : ℝ) * (b : ℝ) ≤ (a : ℝ) * (a : ℝ) :=
    mul_le_mul_of_nonneg_left hlt.le ha_pos.le
  have hrpow_le : ((a : ℝ) * (a : ℝ)) ^ (-A) ≤ ((a : ℝ) * (b : ℝ)) ^ (-A) :=
    Real.rpow_le_rpow_of_nonpos (mul_pos ha_pos hb_pos) hprod_le (neg_nonpos.mpr hA)
  have hsq : ((a : ℝ) * (a : ℝ)) ^ (-A) = (a : ℝ) ^ (-(2 * A)) := by
    rw [Real.mul_rpow ha_pos.le ha_pos.le, ← Real.rpow_add ha_pos]
    congr 1; ring
  rw [one_mul]
  exact (hsq ▸ hrpow_le).trans hstep

/-- Any nonempty Beurling prime set $P$ whose distinct Beurling integers satisfy
$|\nu - \mu| \ge (\nu \mu)^{-A}$ for some $A \in \mathbb{R}$ satisfies Bohr's condition on its
logarithmic frequency sequence `Beurling.zetaFreqSeq`. -/
theorem satisfiesBohrCondition_of_pairwise_rpow_gap {P : Set ℝ} (hP : IsPrimeSet P)
    (hne : P.Nonempty) {A : ℝ}
    (hgap : ∀ ν μ : integers P, (ν : ℝ) ≠ (μ : ℝ) →
      ((ν : ℝ) * (μ : ℝ)) ^ (-A) ≤ |(ν : ℝ) - (μ : ℝ)|) :
    SatisfiesBohrCondition (zetaFreqSeq hP hne) := by
  rw [satisfiesBohrCondition_zetaFreqSeq_iff_exists_hasPolyGap hP hne]
  rcases le_or_gt 0 A with hA | hA
  · exact ⟨1, 2 * A, hasPolyGap_of_pairwise_rpow_gap hP hne hA hgap⟩
  · refine ⟨1, 2 * 0, hasPolyGap_of_pairwise_rpow_gap hP hne le_rfl fun ν μ hne_νμ ↦ ?_⟩
    have h1 : 1 ≤ (ν : ℝ) * (μ : ℝ) :=
      one_le_mul_of_one_le_of_one_le (hP.one_le_of_mem_integers ν.2)
        (hP.one_le_of_mem_integers μ.2)
    have hpow : ((ν : ℝ) * (μ : ℝ)) ^ (-(0 : ℝ)) ≤ ((ν : ℝ) * (μ : ℝ)) ^ (-A) :=
      Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
    exact hpow.trans (hgap ν μ hne_νμ)

/-- Active non-vacuity witness: the classical prime set `Beurling.ordinaryPrimeSet` satisfies the
pairwise power-law gap hypothesis for every $A \ge 0$. -/
theorem pairwise_rpow_gap_ordinaryPrimeSet {A : ℝ} (hA : 0 ≤ A)
    (ν μ : integers ordinaryPrimeSet) (hne : (ν : ℝ) ≠ (μ : ℝ)) :
    ((ν : ℝ) * (μ : ℝ)) ^ (-A) ≤ |(ν : ℝ) - (μ : ℝ)| := by
  have hν_mem : (ν : ℝ) ∈ (integers ordinaryPrimeSet : Set ℝ) := ν.2
  have hμ_mem : (μ : ℝ) ∈ (integers ordinaryPrimeSet : Set ℝ) := μ.2
  rw [integers_ordinaryPrimeSet_coe] at hν_mem hμ_mem
  obtain ⟨m, hm_pos, hm_eq⟩ := hν_mem
  obtain ⟨n, hn_pos, hn_eq⟩ := hμ_mem
  have hmn : m ≠ n := fun h ↦ hne (by rw [← hm_eq, ← hn_eq, h])
  have hone_le_abs : (1 : ℝ) ≤ |(ν : ℝ) - (μ : ℝ)| := by
    rw [← hm_eq, ← hn_eq]
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (Nat.cast_lt.mpr hlt))]
      have : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      linarith
    · rw [abs_of_pos (sub_pos.mpr (Nat.cast_lt.mpr hgt))]
      have : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      linarith
  have hprod_ge : 1 ≤ (ν : ℝ) * (μ : ℝ) :=
    one_le_mul_of_one_le_of_one_le (isPrimeSet_ordinaryPrimeSet.one_le_of_mem_integers ν.2)
      (isPrimeSet_ordinaryPrimeSet.one_le_of_mem_integers μ.2)
  exact (Real.rpow_le_one_of_one_le_of_nonpos hprod_ge (neg_nonpos.mpr hA)).trans hone_le_abs

end Papers.arxiv_2301_11782
