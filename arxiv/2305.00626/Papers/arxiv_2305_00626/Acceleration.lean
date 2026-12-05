module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell and Paul Levrie, "On two-term
   hypergeometric recursions with free lower parameters", arXiv:2305.00626,
   https://arxiv.org/abs/2305.00626. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00626.Pochhammer

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# P-Recursiveness, Markov–WZ Pairs, Telescoping, and Two-Term Series Acceleration

This module formalizes the Zeilberger-based telescoping and two-term hypergeometric series
acceleration framework of Section 3 of Campbell and Levrie (`arXiv:2305.00626`), together with
reusable summability, polynomial-weighted tail decay, and uniform boundedness theorems for the
hypergeometric series families studied in Section 4.

## Main declarations

* **P-recursiveness and Markov–WZ pairs**: `Papers.arxiv_2305_00626.IsPRecursive`,
  `isPRecursive_def`, `isPRecursive_of_polynomial`, `IsMarkovWZPair`, `isMarkovWZPair_def`,
  `isMarkovWZPair_of_wzPair`.
* **Telescoping and two-term acceleration**: `Papers.arxiv_2305_00626.sum_range_zeilberger_eq`,
  `tendsto_zeilberger_recurrence`, `tsum_zeilberger_recurrence`, `twoTermRecurrence_partialSum`,
  `tendsto_twoTermRecurrence_series`, `hasSum_twoTermRecurrence_of_tendsto_g2`,
  `tsum_twoTermRecurrence_of_tendsto_g2`, `hasSum_twoTermRecurrence_step2`,
  `tsum_twoTermRecurrence_step2`, `hasSum_shift_one`.
* **Convergence, decay, and uniform boundedness**:
  `Papers.arxiv_2305_00626.summable_abs_poch_two_div_two`, `summable_poch_two_div_two`,
  `tendsto_poch_two_div_two_zero_of_lt`, `tendsto_poly_mul_poch_two_div_two_zero`,
  `summable_poch_two_div_two_shift_one`, `tendsto_poly_mul_poch_two_div_two_shift_one_zero`,
  `abs_poch_div_poch_le`, `abs_poch_two_div_two_le_sq`, `exists_bound_tsum_poch_two_div_two`,
  `exists_bound_tsum_poch_two_div_two_alt`, `exists_bound_tsum_poch_two_div_two_shift_one`,
  `summable_abs_poch_three_div_three`, `summable_poch_three_div_three`,
  `tendsto_poly_mul_poch_three_div_three_zero`, `exists_bound_tsum_poch_three_div_three`,
  `alternatingPochSum`, `alternatingPochSum_def`, `tendsto_sum_range_alternatingPochSum`,
  `alternatingPochSum_eq_tsum`, `exists_bound_alternatingPochSum`.

## Source correspondence

* `FreeV48.tex` (`arXiv:2305.00626`):
  - Section 3: `IsPRecursive`, `IsMarkovWZPair`.
  - Section 3:
    `sum_range_zeilberger_eq`, `tendsto_zeilberger_recurrence`, `tsum_zeilberger_recurrence`.
  - Section 3:
    `twoTermRecurrence_partialSum`, `tendsto_twoTermRecurrence_series`,
    `hasSum_twoTermRecurrence_of_tendsto_g2`, `tsum_twoTermRecurrence_of_tendsto_g2`.
  - Section 4.9: `hasSum_twoTermRecurrence_step2`,
    `tsum_twoTermRecurrence_step2`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset Polynomial
open scoped Asymptotics Nat Topology

namespace Papers.arxiv_2305_00626

/-! ### P-recursiveness, Markov–WZ pairs, telescoping, and two-term acceleration -/

section Acceleration

/-- A real sequence `a : ℕ → ℝ` is P-recursive if it satisfies a nontrivial homogeneous linear
recurrence with polynomial coefficients. -/
def IsPRecursive (a : ℕ → ℝ) : Prop :=
  ∃ (d : ℕ) (c : Fin (d + 1) → Polynomial ℝ),
    c ⟨d, Nat.lt_succ_self d⟩ ≠ 0 ∧
      ∀ n : ℕ, ∑ i : Fin (d + 1), (c i).eval (n : ℝ) * a (n + i) = 0

/-- Unfolding lemma for `IsPRecursive`. -/
@[grind =]
theorem isPRecursive_def (a : ℕ → ℝ) :
    IsPRecursive a ↔
      ∃ (d : ℕ) (c : Fin (d + 1) → Polynomial ℝ),
        c ⟨d, Nat.lt_succ_self d⟩ ≠ 0 ∧
          ∀ n : ℕ, ∑ i : Fin (d + 1), (c i).eval (n : ℝ) * a (n + i) = 0 := Iff.rfl

/-- Every polynomial sequence `n ↦ p.eval (n : ℝ)` is P-recursive. -/
theorem isPRecursive_of_polynomial (p : Polynomial ℝ) :
    IsPRecursive (fun n : ℕ ↦ p.eval (n : ℝ)) := by
  by_cases hp : p = 0
  · exact ⟨0, fun _ ↦ 1, one_ne_zero, fun n ↦ by simp [hp]⟩
  · refine ⟨1, ![-(p.comp (X + 1)), p], by simpa using hp, fun n ↦ ?_⟩
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, add_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
      eval_neg, eval_comp, eval_add, eval_X, eval_one, Nat.cast_add, Nat.cast_one]
    ring

/-- A pair `(F, G)` of bivariate functions is a Markov–WZ pair if there exists a polynomial
`p(n, k) = ∑ i, a_i(n) k^i` with P-recursive coefficients `a_i` satisfying
`p(n + 1, k) F(n + 1, k) - p(n, k) F(n, k) = G(n, k + 1) - G(n, k)`. -/
def IsMarkovWZPair (F G : ℕ → ℕ → ℝ) : Prop :=
  ∃ (ℓ : ℕ) (a : Fin (ℓ + 1) → ℕ → ℝ),
    (∀ i : Fin (ℓ + 1), IsPRecursive (a i)) ∧
      let p : ℕ → ℕ → ℝ := fun n k ↦ ∑ i : Fin (ℓ + 1), a i n * (k : ℝ) ^ (i : ℕ)
      ∀ n k : ℕ, p (n + 1) k * F (n + 1) k - p n k * F n k = G n (k + 1) - G n k

/-- Unfolding lemma for `IsMarkovWZPair`. -/
@[grind =]
theorem isMarkovWZPair_def (F G : ℕ → ℕ → ℝ) :
    IsMarkovWZPair F G ↔
      ∃ (ℓ : ℕ) (a : Fin (ℓ + 1) → ℕ → ℝ),
        (∀ i : Fin (ℓ + 1), IsPRecursive (a i)) ∧
          let p : ℕ → ℕ → ℝ := fun n k ↦ ∑ i : Fin (ℓ + 1), a i n * (k : ℝ) ^ (i : ℕ)
          ∀ n k : ℕ, p (n + 1) k * F (n + 1) k - p n k * F n k = G n (k + 1) - G n k := Iff.rfl

/-- Any classical WZ pair satisfying `F (n + 1) k - F n k = G n (k + 1) - G n k` is a Markov–WZ
pair with constant polynomial `p(n, k) = 1`. -/
theorem isMarkovWZPair_of_wzPair {F G : ℕ → ℕ → ℝ}
    (hwz : ∀ n k : ℕ, F (n + 1) k - F n k = G n (k + 1) - G n k) :
    IsMarkovWZPair F G := by
  refine ⟨0, fun _ _ ↦ 1, fun _ ↦ ?_, fun n k ↦ ?_⟩
  · simpa using isPRecursive_of_polynomial 1
  · simpa using hwz n k

/-- Finite telescoping sum of a Zeilberger difference equation
`p1 * F_next k + p2 * F_curr k = G (k + 1) - G k`. -/
theorem sum_range_zeilberger_eq {F_curr F_next G : ℕ → ℝ} {p1 p2 : ℝ}
    (hdiff : ∀ k : ℕ, p1 * F_next k + p2 * F_curr k = G (k + 1) - G k) (m : ℕ) :
    p1 * (∑ k ∈ Finset.range m, F_next k) + p2 * (∑ k ∈ Finset.range m, F_curr k) =
      G m - G 0 := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    Finset.sum_congr rfl fun k _ ↦ hdiff k, Finset.sum_range_sub]

/-- Passage to the limit in a telescoped Zeilberger difference equation, yielding a two-term
recurrence for the partial-sum limits `S_curr` and `S_next`. -/
theorem tendsto_zeilberger_recurrence {F_curr F_next G : ℕ → ℝ} {p1 p2 S_curr S_next : ℝ}
    (hcurr : Tendsto (fun m ↦ ∑ k ∈ Finset.range m, F_curr k) atTop (𝓝 S_curr))
    (hnext : Tendsto (fun m ↦ ∑ k ∈ Finset.range m, F_next k) atTop (𝓝 S_next))
    (hG : Tendsto G atTop (𝓝 0)) (hp2 : p2 ≠ 0)
    (hdiff : ∀ k : ℕ, p1 * F_next k + p2 * F_curr k = G (k + 1) - G k) :
    S_curr = -G 0 / p2 - (p1 / p2) * S_next := by
  have hlhs : Tendsto (fun m ↦ p1 * (∑ k ∈ Finset.range m, F_next k) +
      p2 * (∑ k ∈ Finset.range m, F_curr k)) atTop (𝓝 (p1 * S_next + p2 * S_curr)) :=
    (hnext.const_mul p1).add (hcurr.const_mul p2)
  have hrhs : Tendsto (fun m ↦ G m - G 0) atTop (𝓝 (-G 0)) := by
    simpa using hG.sub (tendsto_const_nhds (x := G 0))
  have heq : p1 * S_next + p2 * S_curr = -G 0 :=
    tendsto_nhds_unique (hlhs.congr (sum_range_zeilberger_eq hdiff)) hrhs
  field_simp [hp2]; linear_combination heq

/-- Two-term `tsum` recurrence derived from a Zeilberger difference equation for summable
series `F_curr` and `F_next`. -/
theorem tsum_zeilberger_recurrence {F_curr F_next G : ℕ → ℝ} {p1 p2 : ℝ}
    (hcurr : Summable F_curr) (hnext : Summable F_next)
    (hG : Tendsto G atTop (𝓝 0)) (hp2 : p2 ≠ 0)
    (hdiff : ∀ k : ℕ, p1 * F_next k + p2 * F_curr k = G (k + 1) - G k) :
    ∑' k : ℕ, F_curr k = -G 0 / p2 - (p1 / p2) * (∑' k : ℕ, F_next k) :=
  tendsto_zeilberger_recurrence hcurr.hasSum.tendsto_sum_nat hnext.hasSum.tendsto_sum_nat
    hG hp2 hdiff

/-- Inductive expansion of a two-term recurrence `f j = g1 j + g2 j * f (j + 1)` to depth `N`. -/
theorem twoTermRecurrence_partialSum {f g1 g2 : ℕ → ℝ}
    (hrec : ∀ j : ℕ, f j = g1 j + g2 j * f (j + 1)) (N : ℕ) :
    f 0 = (∑ j ∈ Finset.range N, (∏ i ∈ Finset.range j, g2 i) * g1 j) +
      (∏ i ∈ Finset.range N, g2 i) * f N := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, Finset.prod_range_succ, ih, hrec N]; ring

/-- Convergence of the accelerated series to `f 0` whenever the remainder term
`(∏_{i < N} g2 i) * f N` vanishes as `N → ∞`. -/
theorem tendsto_twoTermRecurrence_series {f g1 g2 : ℕ → ℝ}
    (hrec : ∀ j : ℕ, f j = g1 j + g2 j * f (j + 1))
    (hvanish : Tendsto (fun N ↦ (∏ i ∈ Finset.range N, g2 i) * f N) atTop (𝓝 0)) :
    Tendsto (fun N ↦ ∑ j ∈ Finset.range N, (∏ i ∈ Finset.range j, g2 i) * g1 j)
      atTop (𝓝 (f 0)) := by
  have hsub : Tendsto (fun N ↦ f 0 - (∏ i ∈ Finset.range N, g2 i) * f N) atTop (𝓝 (f 0)) := by
    simpa using (tendsto_const_nhds (x := f 0)).sub hvanish
  exact hsub.congr fun N ↦ by linarith [twoTermRecurrence_partialSum hrec N]

private lemma exists_geom_bound_prod_range {g2 : ℕ → ℝ} {ρ : ℝ}
    (hg2 : Tendsto g2 atTop (𝓝 ρ)) (hρ : |ρ| < 1) :
    ∃ r C : ℝ, 0 < r ∧ r < 1 ∧ 0 ≤ C ∧
      ∀ᶠ j in atTop, |∏ i ∈ Finset.range j, g2 i| ≤ C * r ^ j := by
  set r : ℝ := (|ρ| + 1) / 2
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by simp only [r]; linarith
  have hρr : |ρ| < r := by simp only [r]; linarith
  have hev : ∀ᶠ i in atTop, |g2 i| ≤ r := by
    filter_upwards [(hg2.abs).eventually (gt_mem_nhds hρr)] with i hi using hi.le
  rw [eventually_atTop] at hev
  obtain ⟨K, hK⟩ := hev
  set C0 : ℝ := |∏ i ∈ Finset.range K, g2 i|
  refine ⟨r, C0 / r ^ K, hr0, hr1, by positivity, ?_⟩
  have hstep : ∀ m : ℕ, |∏ i ∈ Finset.range (K + m), g2 i| ≤ C0 * r ^ m := by
    intro m
    induction m with
    | zero => simp [C0]
    | succ m ih =>
      rw [← add_assoc, Finset.prod_range_succ, abs_mul, pow_succ, ← mul_assoc]
      exact mul_le_mul ih (hK (K + m) (Nat.le_add_right K m)) (abs_nonneg _) (by positivity)
  filter_upwards [eventually_ge_atTop K] with j hj
  have hsub := hstep (j - K)
  rw [Nat.add_sub_of_le hj] at hsub
  have hpow : C0 * r ^ (j - K) = C0 / r ^ K * r ^ j := by
    rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero K hr0.ne'), mul_assoc, ← pow_add,
      Nat.sub_add_cancel hj]
  exact hsub.trans_eq hpow

/-- Two-term series acceleration in `HasSum` form: if `f j = g1 j + g2 j * f (j + 1)`,
`g2 j → ρ` with `|ρ| < 1`, and `f`, `g1` are eventually bounded, then the accelerated series
converges unconditionally to `f 0`. -/
theorem hasSum_twoTermRecurrence_of_tendsto_g2 {f g1 g2 : ℕ → ℝ} {ρ : ℝ}
    (hrec : ∀ j : ℕ, f j = g1 j + g2 j * f (j + 1))
    (hg2 : Tendsto g2 atTop (𝓝 ρ)) (hρ : |ρ| < 1)
    (hf_bdd : ∃ M : ℝ, ∀ᶠ j in atTop, |f j| ≤ M)
    (hg1_bdd : ∃ M : ℝ, ∀ᶠ j in atTop, |g1 j| ≤ M) :
    HasSum (fun j : ℕ ↦ (∏ i ∈ Finset.range j, g2 i) * g1 j) (f 0) := by
  obtain ⟨r, C, hr0, hr1, hC0, hprod_le⟩ := exists_geom_bound_prod_range hg2 hρ
  obtain ⟨Mf, hMf⟩ := hf_bdd
  obtain ⟨Mg, hMg⟩ := hg1_bdd
  have hvanish : Tendsto (fun N ↦ (∏ i ∈ Finset.range N, g2 i) * f N) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (g := fun N : ℕ ↦ C * r ^ N * max Mf 0)
      (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ ?_
    · filter_upwards [hprod_le, hMf] with N hN hMfN
      rw [Function.comp_apply, abs_mul]
      exact mul_le_mul hN (hMfN.trans (le_max_left _ _)) (abs_nonneg _)
        (mul_nonneg hC0 (pow_nonneg hr0.le N))
    · simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).const_mul C).mul_const
        (max Mf 0)
  have hsummable : Summable (fun j : ℕ ↦ (∏ i ∈ Finset.range j, g2 i) * g1 j) := by
    have hgeom : Summable (fun j : ℕ ↦ C * max Mg 0 * r ^ j) :=
      (summable_geometric_of_lt_one hr0.le hr1).mul_left (C * max Mg 0)
    refine summable_of_isBigO_nat hgeom (Asymptotics.IsBigO.of_bound 1 ?_)
    filter_upwards [hprod_le, hMg] with j hj hMgj
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (mul_nonneg (mul_nonneg hC0 (le_max_right _ _)) (pow_nonneg hr0.le j))]
    calc |∏ i ∈ Finset.range j, g2 i| * |g1 j|
        ≤ (C * r ^ j) * max Mg 0 :=
          mul_le_mul hj (hMgj.trans (le_max_left _ _)) (abs_nonneg _)
            (mul_nonneg hC0 (pow_nonneg hr0.le j))
      _ = C * max Mg 0 * r ^ j := by ring
  have htend := tendsto_twoTermRecurrence_series hrec hvanish
  exact (tendsto_nhds_unique hsummable.hasSum.tendsto_sum_nat htend) ▸ hsummable.hasSum

/-- Two-term series acceleration in `tsum` form. -/
theorem tsum_twoTermRecurrence_of_tendsto_g2 {f g1 g2 : ℕ → ℝ} {ρ : ℝ}
    (hrec : ∀ j : ℕ, f j = g1 j + g2 j * f (j + 1))
    (hg2 : Tendsto g2 atTop (𝓝 ρ)) (hρ : |ρ| < 1)
    (hf_bdd : ∃ M : ℝ, ∀ᶠ j in atTop, |f j| ≤ M)
    (hg1_bdd : ∃ M : ℝ, ∀ᶠ j in atTop, |g1 j| ≤ M) :
    ∑' j : ℕ, (∏ i ∈ Finset.range j, g2 i) * g1 j = f 0 :=
  (hasSum_twoTermRecurrence_of_tendsto_g2 hrec hg2 hρ hf_bdd hg1_bdd).tsum_eq

/-- Step-2 two-term series acceleration in `HasSum` form: if `f (n + 2 * j) = g1 (n + 2 * j) +
g2 (n + 2 * j) * f (n + 2 * (j + 1))`, then `∑' j, (∏_{i < j} g2 (n + 2 * i)) * g1 (n + 2 * j) =
f n`. -/
theorem hasSum_twoTermRecurrence_step2 {f g1 g2 : ℝ → ℝ} {n ρ : ℝ}
    (hrec : ∀ j : ℕ, f (n + 2 * j) = g1 (n + 2 * j) + g2 (n + 2 * j) * f (n + 2 * (j + 1)))
    (hg2 : Tendsto (fun j : ℕ ↦ g2 (n + 2 * j)) atTop (𝓝 ρ)) (hρ : |ρ| < 1)
    (hf_bdd : ∃ M : ℝ, ∀ᶠ j : ℕ in atTop, |f (n + 2 * j)| ≤ M)
    (hg1_bdd : ∃ M : ℝ, ∀ᶠ j : ℕ in atTop, |g1 (n + 2 * j)| ≤ M) :
    HasSum (fun j : ℕ ↦ (∏ i ∈ Finset.range j, g2 (n + 2 * i)) * g1 (n + 2 * j)) (f n) := by
  simpa using hasSum_twoTermRecurrence_of_tendsto_g2 (f := fun j : ℕ ↦ f (n + 2 * j))
    (g1 := fun j : ℕ ↦ g1 (n + 2 * j)) (g2 := fun j : ℕ ↦ g2 (n + 2 * j))
    (fun j ↦ by push_cast; exact hrec j) hg2 hρ hf_bdd hg1_bdd

/-- Step-2 two-term series acceleration in `tsum` form. -/
theorem tsum_twoTermRecurrence_step2 {f g1 g2 : ℝ → ℝ} {n ρ : ℝ}
    (hrec : ∀ j : ℕ, f (n + 2 * j) = g1 (n + 2 * j) + g2 (n + 2 * j) * f (n + 2 * (j + 1)))
    (hg2 : Tendsto (fun j : ℕ ↦ g2 (n + 2 * j)) atTop (𝓝 ρ)) (hρ : |ρ| < 1)
    (hf_bdd : ∃ M : ℝ, ∀ᶠ j : ℕ in atTop, |f (n + 2 * j)| ≤ M)
    (hg1_bdd : ∃ M : ℝ, ∀ᶠ j : ℕ in atTop, |g1 (n + 2 * j)| ≤ M) :
    ∑' j : ℕ, (∏ i ∈ Finset.range j, g2 (n + 2 * i)) * g1 (n + 2 * j) = f n :=
  (hasSum_twoTermRecurrence_step2 hrec hg2 hρ hf_bdd hg1_bdd).tsum_eq

/-- Shifting a `HasSum` evaluation by one index with a nonzero constant prefactor `c`. -/
theorem hasSum_shift_one {u : ℕ → ℝ} {c S : ℝ} (hc : c ≠ 0)
    (h : HasSum (fun j : ℕ ↦ c * u (j + 1)) S) :
    HasSum u (u 0 + S / c) := by
  have h1 : HasSum (fun j : ℕ ↦ u (j + 1)) (S / c) := by
    refine ((h.mul_left c⁻¹).congr_fun fun j ↦ ?_).trans ?_
    · field_simp [hc]
    · rw [inv_mul_eq_div]
  rw [← hasSum_nat_add_iff' 1]
  simpa using h1

end Acceleration

/-! ### Convergence, decay, and uniform boundedness for hypergeometric families -/

section Convergence

private lemma isEquivalent_poch_div_poch {a c : ℝ}
    (ha : ∀ k : ℕ, a ≠ -(k : ℝ)) (hc : ∀ k : ℕ, c + k ≠ 0) :
    (fun k : ℕ ↦ poch a k / poch c k) ~[atTop]
      fun k : ℕ ↦ (Real.Gamma c / Real.Gamma a) * (k : ℝ) ^ (a - c) := by
  have hc' : ∀ k : ℕ, c ≠ -(k : ℝ) := fun k hk ↦ hc k (by linear_combination hk)
  have hGa := Real.Gamma_ne_zero ha
  have hGc := Real.Gamma_ne_zero hc'
  have hq := (Asymptotics.IsEquivalent.refl (u := fun _ : ℕ ↦ Real.Gamma c / Real.Gamma a)).mul
    ((Real.isEquivalent_Gamma_natCast_add_one_add (a - 1)).div
      (Real.isEquivalent_Gamma_natCast_add_one_add (c - 1)))
  refine (hq.congr_left ?_).congr_right ?_
  · refine Eventually.of_forall fun k ↦ ?_
    have hGck : Real.Gamma (c + k) ≠ 0 :=
      Real.Gamma_ne_zero fun m hm ↦ hc (k + m) (by push_cast; linear_combination hm)
    simp only [Pi.mul_apply, Pi.div_apply]
    rw [show (k : ℝ) + 1 + (a - 1) = a + k by ring,
      show (k : ℝ) + 1 + (c - 1) = c + k by ring,
      poch_eq_Gamma_div_Gamma ha, poch_eq_Gamma_div_Gamma hc']
    field_simp [hGa, hGc, hGck]
  · filter_upwards [eventually_ne_atTop 0] with k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    have hfac : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    simp only [Pi.mul_apply, Pi.div_apply]
    congr 1
    rw [show (k : ℝ) ^ (a - 1) * (k ! : ℝ) / ((k : ℝ) ^ (c - 1) * (k ! : ℝ)) =
      (k : ℝ) ^ (a - 1) / (k : ℝ) ^ (c - 1) by field_simp [hfac], ← Real.rpow_sub hk_pos]
    congr 1; ring

private lemma isEquivalent_poch_two_div_two {a b c d : ℝ}
    (ha : ∀ k : ℕ, a ≠ -(k : ℝ)) (hb : ∀ k : ℕ, b ≠ -(k : ℝ))
    (hc : ∀ k : ℕ, c + k ≠ 0) (hd : ∀ k : ℕ, d + k ≠ 0) :
    (fun k : ℕ ↦ poch a k * poch b k / (poch c k * poch d k)) ~[atTop]
      fun k : ℕ ↦ (Real.Gamma c * Real.Gamma d / (Real.Gamma a * Real.Gamma b)) *
        (k : ℝ) ^ (a + b - c - d) := by
  refine (((isEquivalent_poch_div_poch ha hc).mul
    (isEquivalent_poch_div_poch hb hd)).congr_left ?_).congr_right ?_
  · exact Eventually.of_forall fun k ↦ by simp only [Pi.mul_apply]; ring
  · filter_upwards [eventually_ne_atTop 0] with k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    simp only [Pi.mul_apply]
    have hrpow : (k : ℝ) ^ (a - c) * (k : ℝ) ^ (b - d) = (k : ℝ) ^ (a + b - c - d) := by
      rw [← Real.rpow_add hk_pos]; congr 1; ring
    calc (Real.Gamma c / Real.Gamma a) * (k : ℝ) ^ (a - c) *
          ((Real.Gamma d / Real.Gamma b) * (k : ℝ) ^ (b - d))
        = (Real.Gamma c * Real.Gamma d / (Real.Gamma a * Real.Gamma b)) *
            ((k : ℝ) ^ (a - c) * (k : ℝ) ^ (b - d)) := by ring
      _ = (Real.Gamma c * Real.Gamma d / (Real.Gamma a * Real.Gamma b)) *
            (k : ℝ) ^ (a + b - c - d) := by rw [hrpow]

private lemma eventually_zero_poch_two_div_two {a b c d : ℝ}
    (hab : (∃ k : ℕ, a = -(k : ℝ)) ∨ ∃ k : ℕ, b = -(k : ℝ)) :
    ∃ K : ℕ, ∀ k : ℕ, K < k → poch a k * poch b k / (poch c k * poch d k) = 0 := by
  rcases hab with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact ⟨m, fun k hmk ↦ by rw [poch_neg_natCast_of_lt hmk, zero_mul, zero_div]⟩
  · exact ⟨m, fun k hmk ↦ by rw [poch_neg_natCast_of_lt hmk, mul_zero, zero_div]⟩

private lemma summable_abs_of_isEquivalent_rpow {t : ℕ → ℝ} {C s : ℝ} (hs : s < -1)
    (heq : t ~[atTop] fun k : ℕ ↦ C * (k : ℝ) ^ s) :
    Summable (fun k : ℕ ↦ |t k|) := by
  have hsum := (Real.summable_nat_rpow.mpr hs).mul_left |C|
  refine summable_of_isBigO_nat hsum
    (heq.isBigO.norm_left.trans (Asymptotics.isBigO_of_le atTop fun k ↦ ?_))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _),
    abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg k) _))]

private lemma tendsto_poly_mul_zero_of_isEquivalent_rpow {q t : ℕ → ℝ} {C s : ℝ} (hs : s < -1)
    (heq : t ~[atTop] fun k : ℕ ↦ C * (k : ℝ) ^ s)
    (hq : ∃ M : ℝ, ∀ᶠ k in atTop, |q k| ≤ M * (k + 1 : ℝ)) :
    Tendsto (fun k : ℕ ↦ q k * t k) atTop (𝓝 0) := by
  have hlin : (fun k : ℕ ↦ (k : ℝ) + 1) ~[atTop] fun k : ℕ ↦ (k : ℝ) :=
    Asymptotics.IsEquivalent.refl.add_isLittleO
      ((Asymptotics.isLittleO_const_id_atTop (1 : ℝ)).comp_tendsto tendsto_natCast_atTop_atTop)
  have hlim_lin : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) * t k) atTop (𝓝 0) := by
    have hexp : 0 < -(1 + s) := by linarith
    have hr := ((tendsto_rpow_neg_atTop hexp).comp tendsto_natCast_atTop_atTop).const_mul C
    rw [mul_zero] at hr
    refine (hlin.mul heq).symm.tendsto_nhds (hr.congr' ?_)
    filter_upwards [eventually_ne_atTop 0] with k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    simp only [Function.comp_apply, Pi.mul_apply, neg_neg]
    calc C * (k : ℝ) ^ (1 + s)
        = C * ((k : ℝ) ^ (1 : ℝ) * (k : ℝ) ^ s) := by rw [← Real.rpow_add hk_pos]
      _ = (k : ℝ) * (C * (k : ℝ) ^ s) := by rw [Real.rpow_one]; ring
  obtain ⟨M, hM⟩ := hq
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (g := fun k : ℕ ↦ max M 0 * |((k : ℝ) + 1) * t k|)
    (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ ?_
  · filter_upwards [hM] with k hk
    rw [Function.comp_apply, abs_mul]
    calc |q k| * |t k|
        ≤ (max M 0 * ((k : ℝ) + 1)) * |t k| := by
          gcongr; exact hk.trans (mul_le_mul_of_nonneg_right (le_max_left M 0) (by positivity))
      _ = max M 0 * |((k : ℝ) + 1) * t k| := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < k + 1)]; ring
  · simpa using hlim_lin.abs.const_mul (max M 0)

/-- Absolute summability of `(a)_k (b)_k / ((c)_k (d)_k)` whenever `c + k ≠ 0`, `d + k ≠ 0`,
and `1 < c + d - a - b`. -/
theorem summable_abs_poch_two_div_two {a b c d : ℝ}
    (hc : ∀ k : ℕ, c + k ≠ 0) (hd : ∀ k : ℕ, d + k ≠ 0)
    (h : 1 < c + d - a - b) :
    Summable (fun k : ℕ ↦ |poch a k * poch b k / (poch c k * poch d k)|) := by
  by_cases hab : (∃ k : ℕ, a = -(k : ℝ)) ∨ ∃ k : ℕ, b = -(k : ℝ)
  · obtain ⟨K, hK⟩ := eventually_zero_poch_two_div_two (c := c) (d := d) hab
    refine summable_of_ne_finset_zero (s := Finset.range (K + 1)) fun k hk ↦ ?_
    rw [hK k (by rw [Finset.mem_range, not_lt] at hk; omega), abs_zero]
  push Not at hab
  exact summable_abs_of_isEquivalent_rpow (by linarith)
    (isEquivalent_poch_two_div_two hab.1 hab.2 hc hd)

/-- Summability of `(a)_k (b)_k / ((c)_k (d)_k)` whenever `c + k ≠ 0`, `d + k ≠ 0`, and
`1 < c + d - a - b`. -/
theorem summable_poch_two_div_two {a b c d : ℝ}
    (hc : ∀ k : ℕ, c + k ≠ 0) (hd : ∀ k : ℕ, d + k ≠ 0)
    (h : 1 < c + d - a - b) :
    Summable (fun k : ℕ ↦ poch a k * poch b k / (poch c k * poch d k)) :=
  (summable_abs_poch_two_div_two hc hd h).of_abs

/-- Decay `(a)_k (b)_k / ((c)_k (d)_k) → 0` under the weak excess condition `0 < c + d - a - b`. -/
theorem tendsto_poch_two_div_two_zero_of_lt {a b c d : ℝ}
    (hc : ∀ k : ℕ, c + k ≠ 0) (hd : ∀ k : ℕ, d + k ≠ 0)
    (h : 0 < c + d - a - b) :
    Tendsto (fun k : ℕ ↦ poch a k * poch b k / (poch c k * poch d k)) atTop (𝓝 0) := by
  by_cases hab : (∃ k : ℕ, a = -(k : ℝ)) ∨ ∃ k : ℕ, b = -(k : ℝ)
  · obtain ⟨K, hK⟩ := eventually_zero_poch_two_div_two (c := c) (d := d) hab
    exact tendsto_atTop_of_eventually_const (i₀ := K + 1) fun k hk ↦ hK k (by omega)
  push Not at hab
  have hr := ((tendsto_rpow_neg_atTop h).comp tendsto_natCast_atTop_atTop).const_mul
    (Real.Gamma c * Real.Gamma d / (Real.Gamma a * Real.Gamma b))
  rw [mul_zero] at hr
  refine (isEquivalent_poch_two_div_two hab.1 hab.2 hc hd).symm.tendsto_nhds (hr.congr fun k ↦ ?_)
  simp [show -(c + d - a - b) = a + b - c - d by ring]

/-- Decay `q k * ((a)_k (b)_k / ((c)_k (d)_k)) → 0` for linearly bounded `q` whenever
`c + k ≠ 0`, `d + k ≠ 0`, and `1 < c + d - a - b`. -/
theorem tendsto_poly_mul_poch_two_div_two_zero {a b c d : ℝ} {q : ℕ → ℝ}
    (hc : ∀ k : ℕ, c + k ≠ 0) (hd : ∀ k : ℕ, d + k ≠ 0)
    (h : 1 < c + d - a - b)
    (hq : ∃ M : ℝ, ∀ᶠ k in atTop, |q k| ≤ M * (k + 1 : ℝ)) :
    Tendsto (fun k : ℕ ↦ q k * (poch a k * poch b k / (poch c k * poch d k))) atTop (𝓝 0) := by
  by_cases hab : (∃ k : ℕ, a = -(k : ℝ)) ∨ ∃ k : ℕ, b = -(k : ℝ)
  · obtain ⟨K, hK⟩ := eventually_zero_poch_two_div_two (c := c) (d := d) hab
    exact tendsto_atTop_of_eventually_const (i₀ := K + 1) fun k hk ↦ by
      rw [hK k (by omega), mul_zero]
  push Not at hab
  exact tendsto_poly_mul_zero_of_isEquivalent_rpow (by linarith)
    (isEquivalent_poch_two_div_two hab.1 hab.2 hc hd) hq

private lemma poch_two_div_two_shift_one_eq {a b n : ℝ} (hn0 : n ≠ 0) (k : ℕ) :
    poch a k * poch b k / (((k : ℝ) + n) * (poch n k) ^ 2) =
      n⁻¹ * (poch a k * poch b k / (poch n k * poch (n + 1) k)) := by
  have hshift : poch n k * ((k : ℝ) + n) = n * poch (n + 1) k := by
    linarith [poch_succ n k, poch_succ_left n k]
  have hden : ((k : ℝ) + n) * (poch n k) ^ 2 = n * (poch n k * poch (n + 1) k) := by
    calc ((k : ℝ) + n) * (poch n k) ^ 2
        = poch n k * (poch n k * ((k : ℝ) + n)) := by ring
      _ = poch n k * (n * poch (n + 1) k) := by rw [hshift]
      _ = n * (poch n k * poch (n + 1) k) := by ring
  rw [hden]; field_simp [hn0]

/-- Summability of `(a)_k (b)_k / ((k + n) (n)_k^2)` when `n + k ≠ 0` and `0 < 2 n - a - b`. -/
theorem summable_poch_two_div_two_shift_one {a b n : ℝ}
    (hn : ∀ k : ℕ, n + k ≠ 0) (h : 0 < 2 * n - a - b) :
    Summable (fun k : ℕ ↦ poch a k * poch b k / (((k : ℝ) + n) * (poch n k) ^ 2)) := by
  have hn0 : n ≠ 0 := by simpa using hn 0
  have hn1 : ∀ k : ℕ, (n + 1) + k ≠ 0 := fun k ↦ by
    simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℝ)] using hn (k + 1)
  exact ((summable_poch_two_div_two (a := a) (b := b) hn hn1 (by linarith)).mul_left n⁻¹).congr
    fun k ↦ (poch_two_div_two_shift_one_eq hn0 k).symm

/-- Decay `q k * ((a)_k (b)_k / ((k + n) (n)_k^2)) → 0` for linearly bounded `q` whenever
`n + k ≠ 0` and `0 < 2 n - a - b`. -/
theorem tendsto_poly_mul_poch_two_div_two_shift_one_zero {a b n : ℝ} {q : ℕ → ℝ}
    (hn : ∀ k : ℕ, n + k ≠ 0) (h : 0 < 2 * n - a - b)
    (hq : ∃ M : ℝ, ∀ᶠ k in atTop, |q k| ≤ M * (k + 1 : ℝ)) :
    Tendsto (fun k : ℕ ↦ q k * (poch a k * poch b k / (((k : ℝ) + n) * (poch n k) ^ 2)))
      atTop (𝓝 0) := by
  have hn0 : n ≠ 0 := by simpa using hn 0
  have hn1 : ∀ k : ℕ, (n + 1) + k ≠ 0 := fun k ↦ by
    simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℝ)] using hn (k + 1)
  have ht := (tendsto_poly_mul_poch_two_div_two_zero (a := a) (b := b) hn hn1 (by linarith)
    hq).const_mul n⁻¹
  rw [mul_zero] at ht
  exact ht.congr fun k ↦ by rw [poch_two_div_two_shift_one_eq hn0 k]; ring

/-- Elementary single-ratio tail bound: for `0 < u`, `|a| ≤ u`, and `u + 1 ≤ c`,
`|(a)_k / (c)_k| ≤ u / (u + k)`. -/
theorem abs_poch_div_poch_le {a c u : ℝ} (hu : 0 < u) (hau : |a| ≤ u) (huc : u + 1 ≤ c) (k : ℕ) :
    |poch a k / poch c k| ≤ u / (u + k) := by
  induction k with
  | zero => simp [div_self hu.ne']
  | succ k ih =>
    have hc_pos : 0 < c + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hu_pos : 0 < u + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hu1_pos : 0 < u + 1 + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hstep : |(a + k) / (c + k)| ≤ (u + k) / (u + 1 + k) := by
      rw [abs_div, abs_of_pos hc_pos]
      have habs_k : |(k : ℝ)| = (k : ℝ) := abs_of_nonneg (Nat.cast_nonneg k)
      calc |a + k| / (c + k)
          ≤ (|a| + |(k : ℝ)|) / (c + k) := by gcongr; exact abs_add_le a k
        _ = (|a| + k) / (c + k) := by rw [habs_k]
        _ ≤ (u + k) / (u + 1 + k) := by rw [div_le_div_iff₀ hc_pos hu1_pos]; nlinarith
    rw [poch_succ, poch_succ, mul_div_mul_comm, abs_mul]
    calc |poch a k / poch c k| * |(a + k) / (c + k)|
        ≤ (u / (u + k)) * ((u + k) / (u + 1 + k)) :=
          mul_le_mul ih hstep (abs_nonneg _) (by positivity)
      _ = u / (u + ((k + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp [hu_pos.ne', hu1_pos.ne']; ring

/-- Uniform quadratic tail bound for `(a)_k (b)_k / ((c)_k (d)_k)` when
`max |a| |b| + 2 ≤ c` and `max |a| |b| + 2 ≤ d`. -/
theorem abs_poch_two_div_two_le_sq {a b c d : ℝ}
    (hc : max |a| |b| + 2 ≤ c) (hd : max |a| |b| + 2 ≤ d) (k : ℕ) :
    |poch a k * poch b k / (poch c k * poch d k)| ≤
      ((max |a| |b| + 1) / ((max |a| |b| + 1) + k)) ^ 2 := by
  set u : ℝ := max |a| |b| + 1
  have hu : 0 < u := by positivity
  have ha : |a| ≤ u := (le_max_left |a| |b|).trans (by linarith)
  have hb : |b| ≤ u := (le_max_right |a| |b|).trans (by linarith)
  have h1 := abs_poch_div_poch_le hu ha (by linarith : u + 1 ≤ c) k
  have h2 := abs_poch_div_poch_le hu hb (by linarith : u + 1 ≤ d) k
  rw [mul_div_mul_comm, abs_mul, sq]
  exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)

private lemma summable_div_add_sq {u : ℝ} (hu : 0 < u) :
    Summable (fun k : ℕ ↦ (u / (u + k)) ^ 2) := by
  rw [← summable_nat_add_iff 1]
  have hdom : Summable (fun k : ℕ ↦ u ^ 2 * (1 / ((k + 1 : ℕ) : ℝ) ^ 2)) :=
    ((Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective Nat.succ_injective).mul_left
      (u ^ 2)
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) hdom
  have hk1 : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos k)
  have hle : u / (u + ((k + 1 : ℕ) : ℝ)) ≤ u / ((k + 1 : ℕ) : ℝ) := by gcongr; linarith
  have hsq : (u / (u + ((k + 1 : ℕ) : ℝ))) ^ 2 ≤ (u / ((k + 1 : ℕ) : ℝ)) ^ 2 := by
    rw [sq, sq]; exact mul_le_mul hle hle (by positivity) (by positivity)
  exact hsq.trans_eq (by ring)

private lemma abs_tsum_le_tsum_of_abs_le {f g : ℕ → ℝ} (hg : Summable g)
    (hfg : ∀ k : ℕ, |f k| ≤ g k) : |∑' k : ℕ, f k| ≤ ∑' k : ℕ, g k := by
  have habs : Summable (fun k : ℕ ↦ |f k|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hfg hg
  have hnorm : Summable (fun k : ℕ ↦ ‖f k‖) := by simpa only [Real.norm_eq_abs] using habs
  have h1 : |∑' k : ℕ, f k| ≤ ∑' k : ℕ, |f k| := by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm
  exact h1.trans (habs.tsum_le_tsum hfg hg)

/-- Uniform bound on `|∑' k, (a)_k (b)_k / ((c)_k (d)_k)|` for all `c, d ≥ max |a| |b| + 2`. -/
theorem exists_bound_tsum_poch_two_div_two (a b : ℝ) :
    ∃ M : ℝ, ∀ c d : ℝ, max |a| |b| + 2 ≤ c → max |a| |b| + 2 ≤ d →
      |∑' k : ℕ, poch a k * poch b k / (poch c k * poch d k)| ≤ M := by
  set u : ℝ := max |a| |b| + 1
  have hmaj := summable_div_add_sq (u := u) (by positivity)
  exact ⟨∑' k : ℕ, (u / (u + k)) ^ 2, fun c d hc hd ↦
    abs_tsum_le_tsum_of_abs_le hmaj (abs_poch_two_div_two_le_sq hc hd)⟩

/-- Uniform bound on `|∑' k, (-1)^k (a)_k (b)_k / ((c)_k (d)_k)|` for all
`c, d ≥ max |a| |b| + 2`. -/
theorem exists_bound_tsum_poch_two_div_two_alt (a b : ℝ) :
    ∃ M : ℝ, ∀ c d : ℝ, max |a| |b| + 2 ≤ c → max |a| |b| + 2 ≤ d →
      |∑' k : ℕ, (-1 : ℝ) ^ k * poch a k * poch b k / (poch c k * poch d k)| ≤ M := by
  set u : ℝ := max |a| |b| + 1
  have hmaj := summable_div_add_sq (u := u) (by positivity)
  refine ⟨∑' k : ℕ, (u / (u + k)) ^ 2, fun c d hc hd ↦
    abs_tsum_le_tsum_of_abs_le hmaj fun k ↦ ?_⟩
  rw [mul_assoc, mul_div_assoc, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact abs_poch_two_div_two_le_sq hc hd k

/-- Uniform bound on `|∑' k, (a)_k (b)_k / ((k + n) (n)_k^2)|` for all
`n ≥ max |a| |b| + 2`. -/
theorem exists_bound_tsum_poch_two_div_two_shift_one (a b : ℝ) :
    ∃ M : ℝ, ∀ n : ℝ, max |a| |b| + 2 ≤ n →
      |∑' k : ℕ, poch a k * poch b k / (((k : ℝ) + n) * (poch n k) ^ 2)| ≤ M := by
  obtain ⟨M, hM⟩ := exists_bound_tsum_poch_two_div_two a b
  refine ⟨max M 0, fun n hn ↦ ?_⟩
  have hn_ge1 : (1 : ℝ) ≤ n := by linarith [le_max_left |a| |b|, abs_nonneg a]
  have hn0 : n ≠ 0 := by linarith
  have htsum : (∑' k : ℕ, poch a k * poch b k / (((k : ℝ) + n) * (poch n k) ^ 2)) =
      n⁻¹ * ∑' k : ℕ, poch a k * poch b k / (poch n k * poch (n + 1) k) := by
    rw [← tsum_mul_left]; exact tsum_congr (poch_two_div_two_shift_one_eq hn0)
  rw [htsum, abs_mul, abs_inv, abs_of_pos (by linarith : (0 : ℝ) < n)]
  calc n⁻¹ * |∑' k : ℕ, poch a k * poch b k / (poch n k * poch (n + 1) k)|
      ≤ 1 * max M 0 := mul_le_mul (inv_le_one_of_one_le₀ hn_ge1)
        ((hM n (n + 1) hn (by linarith)).trans (le_max_left M 0)) (abs_nonneg _) zero_le_one
    _ = max M 0 := one_mul _

private lemma isEquivalent_poch_three_div_three {a n : ℝ}
    (ha : ∀ k : ℕ, a ≠ -(k : ℝ)) (hn : ∀ k : ℕ, n + k ≠ 0) :
    (fun k : ℕ ↦ (poch a k) ^ 3 / (poch n k) ^ 3) ~[atTop]
      fun k : ℕ ↦ (Real.Gamma n / Real.Gamma a) ^ 3 * (k : ℝ) ^ (3 * (a - n)) := by
  have h1 := isEquivalent_poch_div_poch ha hn
  refine ((h1.mul (h1.mul h1)).congr_left ?_).congr_right ?_
  · exact Eventually.of_forall fun k ↦ by simp only [Pi.mul_apply]; ring
  · filter_upwards [eventually_ne_atTop 0] with k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    simp only [Pi.mul_apply]
    have hrpow : (k : ℝ) ^ (a - n) * ((k : ℝ) ^ (a - n) * (k : ℝ) ^ (a - n)) =
        (k : ℝ) ^ (3 * (a - n)) := by
      rw [← Real.rpow_add hk_pos, ← Real.rpow_add hk_pos]; congr 1; ring
    calc (Real.Gamma n / Real.Gamma a) * (k : ℝ) ^ (a - n) *
          ((Real.Gamma n / Real.Gamma a) * (k : ℝ) ^ (a - n) *
            ((Real.Gamma n / Real.Gamma a) * (k : ℝ) ^ (a - n)))
        = (Real.Gamma n / Real.Gamma a) ^ 3 *
            ((k : ℝ) ^ (a - n) * ((k : ℝ) ^ (a - n) * (k : ℝ) ^ (a - n))) := by ring
      _ = (Real.Gamma n / Real.Gamma a) ^ 3 * (k : ℝ) ^ (3 * (a - n)) := by rw [hrpow]

/-- Absolute summability of `(a)_k^3 / (n)_k^3` whenever `n + k ≠ 0` and `1 < 3 * (n - a)`. -/
theorem summable_abs_poch_three_div_three {a n : ℝ}
    (hn : ∀ k : ℕ, n + k ≠ 0) (h : 1 < 3 * (n - a)) :
    Summable (fun k : ℕ ↦ |(poch a k) ^ 3 / (poch n k) ^ 3|) := by
  by_cases ha : ∃ k : ℕ, a = -(k : ℝ)
  · obtain ⟨K, rfl⟩ := ha
    refine summable_of_ne_finset_zero (s := Finset.range (K + 1)) fun k hk ↦ ?_
    rw [poch_neg_natCast_of_lt (by rw [Finset.mem_range, not_lt] at hk; omega),
      zero_pow (by norm_num), zero_div, abs_zero]
  push Not at ha
  exact summable_abs_of_isEquivalent_rpow (by linarith) (isEquivalent_poch_three_div_three ha hn)

/-- Summability of `(a)_k^3 / (n)_k^3` whenever `n + k ≠ 0` and `1 < 3 * (n - a)`. -/
theorem summable_poch_three_div_three {a n : ℝ}
    (hn : ∀ k : ℕ, n + k ≠ 0) (h : 1 < 3 * (n - a)) :
    Summable (fun k : ℕ ↦ (poch a k) ^ 3 / (poch n k) ^ 3) :=
  (summable_abs_poch_three_div_three hn h).of_abs

/-- Decay `q k * ((a)_k^3 / (n)_k^3) → 0` for linearly bounded `q` whenever `n + k ≠ 0` and
`1 < 3 * (n - a)`. -/
theorem tendsto_poly_mul_poch_three_div_three_zero {a n : ℝ} {q : ℕ → ℝ}
    (hn : ∀ k : ℕ, n + k ≠ 0) (h : 1 < 3 * (n - a))
    (hq : ∃ M : ℝ, ∀ᶠ k in atTop, |q k| ≤ M * (k + 1 : ℝ)) :
    Tendsto (fun k : ℕ ↦ q k * ((poch a k) ^ 3 / (poch n k) ^ 3)) atTop (𝓝 0) := by
  by_cases ha : ∃ k : ℕ, a = -(k : ℝ)
  · obtain ⟨K, rfl⟩ := ha
    exact tendsto_atTop_of_eventually_const (i₀ := K + 1) fun k hk ↦ by
      rw [poch_neg_natCast_of_lt (by omega), zero_pow (by norm_num), zero_div, mul_zero]
  push Not at ha
  exact tendsto_poly_mul_zero_of_isEquivalent_rpow (by linarith)
    (isEquivalent_poch_three_div_three ha hn) hq

/-- Uniform bound on `|∑' k, (a)_k^3 / (n)_k^3|` for all `n ≥ |a| + 2`. -/
theorem exists_bound_tsum_poch_three_div_three (a : ℝ) :
    ∃ M : ℝ, ∀ n : ℝ, |a| + 2 ≤ n →
      |∑' k : ℕ, (poch a k) ^ 3 / (poch n k) ^ 3| ≤ M := by
  set u : ℝ := |a| + 1
  have hu : 0 < u := by positivity
  have hmaj := summable_div_add_sq hu
  refine ⟨∑' k : ℕ, (u / (u + k)) ^ 2, fun n hn ↦
    abs_tsum_le_tsum_of_abs_le hmaj fun k ↦ ?_⟩
  have h1 := abs_poch_div_poch_le hu (by linarith : |a| ≤ u) (by linarith : u + 1 ≤ n) k
  have hle1 : u / (u + k) ≤ 1 := by
    rw [div_le_one (by linarith [Nat.cast_nonneg (α := ℝ) k])]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [← div_pow, abs_pow]
  calc |poch a k / poch n k| ^ 3
      ≤ (u / (u + k)) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) h1 3
    _ = (u / (u + k)) ^ 2 * (u / (u + k)) := by ring
    _ ≤ (u / (u + k)) ^ 2 * 1 := mul_le_mul_of_nonneg_left hle1 (sq_nonneg _)
    _ = (u / (u + k)) ^ 2 := mul_one _

/-- Conditionally convergent alternating hypergeometric series
`∑_{k = 0}^∞ (-1)^k (a)_k (b)_k / ((a + n + 1)_k (b + n + 1)_k)` defined as the limit of its
partial sums. -/
def alternatingPochSum (a b n : ℝ) : ℝ :=
  limUnder atTop (fun m : ℕ ↦ ∑ k ∈ Finset.range m,
    (-1 : ℝ) ^ k * poch a k * poch b k / (poch (a + n + 1) k * poch (b + n + 1) k))

/-- Unfolding lemma for `alternatingPochSum`. -/
theorem alternatingPochSum_def (a b n : ℝ) :
    alternatingPochSum a b n = limUnder atTop (fun m : ℕ ↦ ∑ k ∈ Finset.range m,
      (-1 : ℝ) ^ k * poch a k * poch b k / (poch (a + n + 1) k * poch (b + n + 1) k)) := by
  rw [alternatingPochSum]

/-- Convergence of the partial sums of `alternatingPochSum a b n` whenever `-1 < n` and the
lower Pochhammer parameters avoid nonpositive integers. -/
theorem tendsto_sum_range_alternatingPochSum {a b n : ℝ} (hn : -1 < n)
    (hden : ∀ k : ℕ, a + n + 1 + k ≠ 0 ∧ b + n + 1 + k ≠ 0) :
    Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.range m,
        (-1 : ℝ) ^ k * poch a k * poch b k / (poch (a + n + 1) k * poch (b + n + 1) k))
      atTop (𝓝 (alternatingPochSum a b n)) := by
  let t : ℕ → ℝ := fun k ↦
    poch a k * poch b k / (poch (a + n + 1) k * poch (b + n + 1) k)
  have ht0 : Tendsto t atTop (𝓝 0) :=
    tendsto_poch_two_div_two_zero_of_lt (fun k ↦ (hden k).1) (fun k ↦ (hden k).2) (by linarith)
  obtain ⟨K, hK⟩ := exists_nat_gt (max (-a) (-b))
  have haK : ∀ j : ℕ, 0 < a + ((K + j : ℕ) : ℝ) := fun j ↦ by
    push_cast; linarith [le_max_left (-a) (-b), Nat.cast_nonneg (α := ℝ) j]
  have hbK : ∀ j : ℕ, 0 < b + ((K + j : ℕ) : ℝ) := fun j ↦ by
    push_cast; linarith [le_max_right (-a) (-b), Nat.cast_nonneg (α := ℝ) j]
  have hratio_step : ∀ j : ℕ, t (K + (j + 1)) = t (K + j) *
      (((a + ((K + j : ℕ) : ℝ)) * (b + ((K + j : ℕ) : ℝ))) /
        ((a + n + 1 + ((K + j : ℕ) : ℝ)) * (b + n + 1 + ((K + j : ℕ) : ℝ)))) := fun j ↦ by
    have hpc1 : poch (a + n + 1) (K + j) ≠ 0 := poch_ne_zero fun i _ ↦ (hden i).1
    have hpc2 : poch (b + n + 1) (K + j) ≠ 0 := poch_ne_zero fun i _ ↦ (hden i).2
    have h1 := (hden (K + j)).1; have h2 := (hden (K + j)).2
    simp only [t, ← add_assoc, poch_succ]; field_simp [hpc1, hpc2, h1, h2]
  have hratio_bounds : ∀ j : ℕ,
      0 ≤ ((a + ((K + j : ℕ) : ℝ)) * (b + ((K + j : ℕ) : ℝ))) /
        ((a + n + 1 + ((K + j : ℕ) : ℝ)) * (b + n + 1 + ((K + j : ℕ) : ℝ))) ∧
      ((a + ((K + j : ℕ) : ℝ)) * (b + ((K + j : ℕ) : ℝ))) /
        ((a + n + 1 + ((K + j : ℕ) : ℝ)) * (b + n + 1 + ((K + j : ℕ) : ℝ))) ≤ 1 := by
    intro j
    have ha_pos := haK j; have hb_pos := hbK j
    have hca : a + ((K + j : ℕ) : ℝ) ≤ a + n + 1 + ((K + j : ℕ) : ℝ) := by linarith
    have hdb : b + ((K + j : ℕ) : ℝ) ≤ b + n + 1 + ((K + j : ℕ) : ℝ) := by linarith
    have hca_pos : 0 < a + n + 1 + ((K + j : ℕ) : ℝ) := by linarith
    have hdb_pos : 0 < b + n + 1 + ((K + j : ℕ) : ℝ) := by linarith
    have hden_pos := mul_pos hca_pos hdb_pos
    exact ⟨div_nonneg (mul_nonneg ha_pos.le hb_pos.le) hden_pos.le,
      (div_le_one hden_pos).mpr (mul_le_mul hca hdb hb_pos.le hca_pos.le)⟩
  have ht_shift0 : Tendsto (fun j : ℕ ↦ t (K + j)) atTop (𝓝 0) :=
    (ht0.comp (tendsto_add_atTop_nat K)).congr fun j ↦ by rw [Function.comp_apply, add_comm]
  have htail_conv : ∃ L : ℝ,
      Tendsto (fun m : ℕ ↦ ∑ j ∈ Finset.range m, (-1 : ℝ) ^ j * t (K + j)) atTop (𝓝 L) := by
    rcases le_total 0 (t K) with hnonneg | hnonpos
    · have hsign : ∀ j : ℕ, 0 ≤ t (K + j) := fun j ↦ by
        induction j with
        | zero => simpa using hnonneg
        | succ j ih => rw [hratio_step j]; exact mul_nonneg ih (hratio_bounds j).1
      have hanti : Antitone (fun j : ℕ ↦ t (K + j)) := antitone_nat_of_succ_le fun j ↦ by
        rw [hratio_step j]; exact mul_le_of_le_one_right (hsign j) (hratio_bounds j).2
      exact hanti.tendsto_alternating_series_of_tendsto_zero ht_shift0
    · have hsign : ∀ j : ℕ, t (K + j) ≤ 0 := fun j ↦ by
        induction j with
        | zero => simpa using hnonpos
        | succ j ih =>
          rw [hratio_step j]; exact mul_nonpos_of_nonpos_of_nonneg ih (hratio_bounds j).1
      have hmono : Monotone (fun j : ℕ ↦ t (K + j)) := monotone_nat_of_le_succ fun j ↦ by
        rw [hratio_step j]; linarith [mul_le_mul_of_nonpos_left (hratio_bounds j).2 (hsign j)]
      exact hmono.tendsto_alternating_series_of_tendsto_zero ht_shift0
  obtain ⟨L, hL⟩ := htail_conv
  have hshift_sum : Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.range (m + K),
      (-1 : ℝ) ^ k * poch a k * poch b k / (poch (a + n + 1) k * poch (b + n + 1) k))
      atTop (𝓝 ((∑ k ∈ Finset.range K, (-1 : ℝ) ^ k * t k) + (-1 : ℝ) ^ K * L)) := by
    have hlim := (hL.const_mul ((-1 : ℝ) ^ K)).const_add (∑ k ∈ Finset.range K, (-1 : ℝ) ^ k * t k)
    refine hlim.congr fun m ↦ ?_
    rw [add_comm m K, Finset.sum_range_add, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun k _ ↦ by simp only [t]; ring
    · exact Finset.sum_congr rfl fun j _ ↦ by simp only [t, pow_add]; ring
  have hfull : Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.range m,
      (-1 : ℝ) ^ k * poch a k * poch b k / (poch (a + n + 1) k * poch (b + n + 1) k))
      atTop (𝓝 ((∑ k ∈ Finset.range K, (-1 : ℝ) ^ k * t k) + (-1 : ℝ) ^ K * L)) :=
    (tendsto_add_atTop_iff_nat K).mp hshift_sum
  rwa [alternatingPochSum, hfull.limUnder_eq]

/-- In the absolutely convergent regime `-1 / 2 < n`, `alternatingPochSum a b n` agrees with
the unconditional `tsum`. -/
theorem alternatingPochSum_eq_tsum {a b n : ℝ} (hn : -(1 : ℝ) / 2 < n)
    (hden : ∀ k : ℕ, a + n + 1 + k ≠ 0 ∧ b + n + 1 + k ≠ 0) :
    alternatingPochSum a b n =
      ∑' k : ℕ, (-1 : ℝ) ^ k * poch a k * poch b k /
        (poch (a + n + 1) k * poch (b + n + 1) k) := by
  have habs := summable_abs_poch_two_div_two (a := a) (b := b)
    (fun k ↦ (hden k).1) (fun k ↦ (hden k).2) (by linarith)
  have hs : Summable (fun k : ℕ ↦
      (-1 : ℝ) ^ k * poch a k * poch b k / (poch (a + n + 1) k * poch (b + n + 1) k)) := by
    refine Summable.of_abs (habs.congr fun k ↦ ?_)
    symm; rw [mul_assoc, mul_div_assoc, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact hs.hasSum.tendsto_sum_nat.limUnder_eq

/-- Uniform bound on `|alternatingPochSum a b n|` for all sufficiently large `n`. -/
theorem exists_bound_alternatingPochSum (a b : ℝ) :
    ∃ M : ℝ, ∀ n : ℝ, max |a| |b| + 2 ≤ a + n + 1 → max |a| |b| + 2 ≤ b + n + 1 →
      |alternatingPochSum a b n| ≤ M := by
  obtain ⟨M, hM⟩ := exists_bound_tsum_poch_two_div_two_alt a b
  refine ⟨M, fun n h1 h2 ↦ ?_⟩
  have hn : -(1 : ℝ) / 2 < n := by linarith [le_max_left |a| |b|, le_abs_self a]
  have hden : ∀ k : ℕ, a + n + 1 + k ≠ 0 ∧ b + n + 1 + k ≠ 0 := fun k ↦ by
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hm : 0 ≤ max |a| |b| := le_trans (abs_nonneg a) (le_max_left |a| |b|)
    exact ⟨by linarith, by linarith⟩
  rw [alternatingPochSum_eq_tsum hn hden]
  exact hM (a + n + 1) (b + n + 1) h1 h2

end Convergence

end Papers.arxiv_2305_00626

end
