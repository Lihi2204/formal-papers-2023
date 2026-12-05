module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eshan Chattopadhyay, Jesse Goodman, Mohit
   Gurumukhani, "Extractors for Polynomial Sources over $\mathbb{F}_2$", arXiv:2309.11019,
   https://arxiv.org/abs/2309.11019. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_11019.Defs
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Probability.MinEntropy.Flat
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2309_11019.SumsetDisperserLowerBound

/-!
# Section 5.4: Sumset Extractor Lower Bounds for Quadratic NOBF Sources

This module formalizes Section 5.4 of arXiv:2309.11019 (`sections/impossibility.tex:327-402`):

## Main results

* `lem_znam_bipartite_bound` (`sections/impossibility.tex:367`, Znám 1963) and
  `lem_bipartite_ramsey_bound` (`lem:bipartite-ramsey-bound`, `sections/impossibility.tex:374`):
  bipartite Zarankiewicz upper bound and complete bipartite subgraph corollary.
* `lem_worst_case_average_case_sumset` (`lem:worst-case-average-case-sumset`,
  `sections/impossibility.tex:343`), `lem_convex_comb_far` (`lem:convex-comb-far`,
  `sections/impossibility.tex:350`), and `thm_quadratic_nobf_sumset_extractor_lower_bound`
  (`thm:quadratic-nobf-sumset-extractor-lower-bound`, `sections/impossibility.tex:333`):
  quadratic polynomial NOBF sources of min-entropy `n - c₂ n / log log n` that are `(1 - ε)`-far
  from every convex combination of sumset sources of min-entropy `c₁ log n`.
-/

public section

namespace Papers.arxiv_2309_11019

open Cslib Cslib.BitString Cslib.Probability Cslib.Probability.PMF Finset
open scoped BigOperators ENNReal NNReal

/-! ### Section 5.4: Znám's bipartite Zarankiewicz bound and sumset extractor lower bounds -/

/-- Product of two nonnegative, monotone, convex functions on `ℝ` is convex. -/
private theorem convexOn_mul_of_monotone {f g : ℝ → ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hf_mono : Monotone f) (hg_mono : Monotone g)
    (hf_conv : ConvexOn ℝ Set.univ f) (hg_conv : ConvexOn ℝ Set.univ g) :
    ConvexOn ℝ Set.univ (fun x ↦ f x * g x) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hf := hf_conv.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  have hg := hg_conv.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  simp only [smul_eq_mul] at hf hg ⊢
  have hprod : f (a * x + b * y) * g (a * x + b * y) ≤
      (a * f x + b * f y) * (a * g x + b * g y) :=
    mul_le_mul hf hg (hg0 _) (by have := hf0 x; have := hf0 y; positivity)
  have hcheb : 0 ≤ (f x - f y) * (g x - g y) := by
    rcases le_total x y with hxy | hyx
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hf_mono hxy))
        (sub_nonpos.mpr (hg_mono hxy))
    · exact mul_nonneg (sub_nonneg.mpr (hf_mono hyx)) (sub_nonneg.mpr (hg_mono hyx))
  have hdiff : a * (f x * g x) + b * (f y * g y) - (a * f x + b * f y) * (a * g x + b * g y) =
      a * b * ((f x - f y) * (g x - g y)) := by
    have hb_eq : b = 1 - a := by linarith
    subst hb_eq
    ring
  nlinarith [mul_nonneg (mul_nonneg ha hb) hcheb]

/-- The truncated falling factorial `x ↦ ∏ j ∈ range t, max (x - j) 0` is convex on `ℝ`. -/
private theorem convexOn_truncFalling (t : ℕ) :
    ConvexOn ℝ Set.univ (fun x : ℝ ↦ ∏ j ∈ Finset.range t, max (x - (j : ℝ)) 0) := by
  induction t with
  | zero =>
    simpa only [Finset.range_zero, Finset.prod_empty] using convexOn_const (1 : ℝ) convex_univ
  | succ t ih =>
    have hEq : (fun x : ℝ ↦ ∏ j ∈ Finset.range (t + 1), max (x - (j : ℝ)) 0) =
        fun x ↦ (∏ j ∈ Finset.range t, max (x - (j : ℝ)) 0) * max (x - (t : ℝ)) 0 := by
      funext x; rw [Finset.prod_range_succ]
    rw [hEq]
    refine convexOn_mul_of_monotone (fun x ↦ Finset.prod_nonneg fun j _ ↦ le_max_right _ _)
      (fun x ↦ le_max_right _ _)
      (fun x y hxy ↦ by gcongr)
      (fun x y hxy ↦ max_le_max_right 0 (by linarith))
      ih ?_
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hlin : a * x + b * y - (t : ℝ) = a * (x - (t : ℝ)) + b * (y - (t : ℝ)) := by
      have : a * (t : ℝ) + b * (t : ℝ) = (t : ℝ) := by rw [← add_mul, hab, one_mul]
      linarith
    rw [hlin]
    refine max_le ?_ ?_
    · exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
    · exact add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _))

/-- On natural numbers `m : ℕ`, the truncated falling factorial equals `t! * m.choose t`. -/
private theorem truncFalling_nat (t m : ℕ) :
    ∏ j ∈ Finset.range t, max ((m : ℝ) - (j : ℝ)) 0 = (t.factorial : ℝ) * (m.choose t : ℝ) := by
  by_cases hmt : m < t
  · rw [Nat.choose_eq_zero_of_lt hmt, Nat.cast_zero, mul_zero]
    exact Finset.prod_eq_zero (Finset.mem_range.mpr hmt) (by simp)
  · push Not at hmt
    have hprod : ∏ j ∈ Finset.range t, max ((m : ℝ) - (j : ℝ)) 0 =
        ∏ j ∈ Finset.range t, ((m - j : ℕ) : ℝ) := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hj_lt : j < t := Finset.mem_range.mp hj
      have hj_le : j ≤ m := by omega
      rw [Nat.cast_sub hj_le, max_eq_left (sub_nonneg.mpr (by exact_mod_cast hj_le))]
    rw [hprod, ← Nat.cast_prod, ← Nat.descFactorial_eq_prod_range,
      Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]

/-- **Lemma 5.17 (Znám 1963)** (`sections/impossibility.tex:367-369`): the maximum number of edges
in a bipartite graph over `Fin n × Fin n` without a complete `t × t` bipartite subgraph
(`2 ≤ t ≤ n`) is at most `(t - 1) ^ (1 / t) * n ^ (2 - 1 / t) + ((t - 1) / 2) * n`. -/
theorem lem_znam_bipartite_bound {n t : ℕ} (ht2 : 2 ≤ t) (htn : t ≤ n)
    (S : Finset (Fin n × Fin n))
    (hS : ∀ I J : Finset (Fin n), #I = t → #J = t → ¬ I ×ˢ J ⊆ S) :
    (#S : ℝ) ≤
      ((t : ℝ) - 1) ^ ((1 : ℝ) / (t : ℝ)) * (n : ℝ) ^ (2 - (1 : ℝ) / (t : ℝ)) +
        ((t : ℝ) - 1) / 2 * (n : ℝ) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have ht1_pos : (0 : ℝ) < (t : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
    linarith
  -- Double count `(I, b)` with `#I = t` and `I × {b} ⊆ S`.
  let col : Fin n → Finset (Fin n) := fun b ↦ Finset.univ.filter fun a ↦ (a, b) ∈ S
  have hsum_deg : ∑ b : Fin n, #(col b) = #S := by
    simp only [col, Finset.card_filter]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']
    simp
  have hfew : ∀ I ∈ Finset.powersetCard t (Finset.univ : Finset (Fin n)),
      #(Finset.univ.filter fun b : Fin n ↦ I ⊆ col b) ≤ t - 1 := by
    intro I hI
    rw [Finset.mem_powersetCard] at hI
    by_contra hlt
    push Not at hlt
    obtain ⟨J, hJ, hJcard⟩ := Finset.exists_subset_card_eq
      (s := Finset.univ.filter fun b : Fin n ↦ I ⊆ col b) (n := t) (by omega)
    refine hS I J hI.2 hJcard fun p hp ↦ ?_
    rw [Finset.mem_product] at hp
    have := (Finset.mem_filter.mp (hJ hp.2)).2 hp.1
    simpa [col] using this
  have hdouble : ∑ b : Fin n, (#(col b)).choose t ≤ (t - 1) * n.choose t := by
    have key := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := Finset.powersetCard t (Finset.univ : Finset (Fin n)))
      (t := (Finset.univ : Finset (Fin n))) (r := fun I b ↦ I ⊆ col b)
    calc ∑ b : Fin n, (#(col b)).choose t
        = ∑ b : Fin n, #((Finset.powersetCard t (Finset.univ : Finset (Fin n))).bipartiteBelow
            (fun I b ↦ I ⊆ col b) b) := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [← Finset.card_powersetCard, Finset.bipartiteBelow]
          congr 1; ext I
          simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
          tauto
      _ = ∑ I ∈ Finset.powersetCard t (Finset.univ : Finset (Fin n)),
            #((Finset.univ : Finset (Fin n)).bipartiteAbove (fun I b ↦ I ⊆ col b) I) := key.symm
      _ ≤ ∑ _I ∈ Finset.powersetCard t (Finset.univ : Finset (Fin n)), (t - 1) :=
          Finset.sum_le_sum hfew
      _ = (t - 1) * n.choose t := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, mul_comm]
  -- Apply Jensen to `f(x) = ∏_{j<t} max(x - j, 0)`.
  let f : ℝ → ℝ := fun x ↦ ∏ j ∈ Finset.range t, max (x - (j : ℝ)) 0
  let y : ℝ := (#S : ℝ) / (n : ℝ)
  have hf_y_le : f y ≤ ((t : ℝ) - 1) * (∏ j ∈ Finset.range t, ((n : ℝ) - (j : ℝ)) / (n : ℝ)) *
      (n : ℝ) ^ (t - 1) := by
    have hjensen := (convexOn_truncFalling t).map_sum_le
      (t := (Finset.univ : Finset (Fin n)))
      (w := fun _ ↦ ((n : ℝ)⁻¹)) (p := fun b ↦ (#(col b) : ℝ))
      (fun _ _ ↦ by positivity)
      (by simp [Finset.card_univ, Fintype.card_fin, mul_inv_cancel₀ hn_pos.ne'])
      (fun _ _ ↦ Set.mem_univ _)
    simp only [smul_eq_mul, ← Finset.mul_sum] at hjensen
    have havg : (n : ℝ)⁻¹ * ∑ b : Fin n, (#(col b) : ℝ) = y := by
      dsimp only [y]
      rw [← Nat.cast_sum, hsum_deg, div_eq_inv_mul]
    rw [havg] at hjensen
    have hsum_f : ∑ b : Fin n, f (#(col b) : ℝ) ≤
        ((t : ℝ) - 1) * ∏ j ∈ Finset.range t, ((n : ℝ) - (j : ℝ)) := by
      have h1 : ∑ b : Fin n, f (#(col b) : ℝ) =
          (t.factorial : ℝ) * (∑ b : Fin n, ((#(col b)).choose t : ℝ)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ ↦ truncFalling_nat t (#(col b))
      have h2 : (∑ b : Fin n, ((#(col b)).choose t : ℝ)) ≤
          ((t : ℝ) - 1) * (n.choose t : ℝ) := by
        have hcast : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
          exact_mod_cast Nat.cast_sub (by omega : 1 ≤ t)
        rw [← Nat.cast_sum, ← hcast, ← Nat.cast_mul]
        exact_mod_cast hdouble
      have h3 : (t.factorial : ℝ) * (n.choose t : ℝ) =
          ∏ j ∈ Finset.range t, ((n : ℝ) - (j : ℝ)) := by
        rw [← truncFalling_nat t n]
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hj_le : j ≤ n := by have := Finset.mem_range.mp hj; omega
        rw [max_eq_left (sub_nonneg.mpr (by exact_mod_cast hj_le))]
      calc ∑ b : Fin n, f (#(col b) : ℝ)
          = (t.factorial : ℝ) * (∑ b : Fin n, ((#(col b)).choose t : ℝ)) := h1
        _ ≤ (t.factorial : ℝ) * (((t : ℝ) - 1) * (n.choose t : ℝ)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = ((t : ℝ) - 1) * ((t.factorial : ℝ) * (n.choose t : ℝ)) := by ring
        _ = ((t : ℝ) - 1) * ∏ j ∈ Finset.range t, ((n : ℝ) - (j : ℝ)) := by rw [h3]
    have hprod_scale : (n : ℝ)⁻¹ * ∏ j ∈ Finset.range t, ((n : ℝ) - (j : ℝ)) =
        (∏ j ∈ Finset.range t, ((n : ℝ) - (j : ℝ)) / (n : ℝ)) * (n : ℝ) ^ (t - 1) := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
      have hnt : (n : ℝ) ^ t = (n : ℝ) * (n : ℝ) ^ (t - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ t)]
      rw [hnt]
      field_simp
    calc f y ≤ (n : ℝ)⁻¹ * ∑ b : Fin n, f (#(col b) : ℝ) := hjensen
      _ ≤ (n : ℝ)⁻¹ * (((t : ℝ) - 1) * ∏ j ∈ Finset.range t, ((n : ℝ) - (j : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum_f (by positivity)
      _ = ((t : ℝ) - 1) * ((n : ℝ)⁻¹ * ∏ j ∈ Finset.range t, ((n : ℝ) - (j : ℝ))) := by ring
      _ = ((t : ℝ) - 1) * (∏ j ∈ Finset.range t, ((n : ℝ) - (j : ℝ)) / (n : ℝ)) *
            (n : ℝ) ^ (t - 1) := by rw [hprod_scale]; ring
  -- Now prove `y ≤ a + (t - 1) / 2` by contradiction.
  let a : ℝ := ((t : ℝ) - 1) ^ ((1 : ℝ) / (t : ℝ)) * (n : ℝ) ^ (1 - (1 : ℝ) / (t : ℝ))
  have ha_pos : 0 < a := by positivity
  have ha_pow_t : a ^ t = ((t : ℝ) - 1) * (n : ℝ) ^ (t - 1) := by
    dsimp only [a]
    rw [mul_pow, ← Real.rpow_natCast _ t, ← Real.rpow_natCast _ t,
      ← Real.rpow_mul ht1_pos.le, ← Real.rpow_mul hn_pos.le]
    have h1 : (1 : ℝ) / (t : ℝ) * (t : ℝ) = 1 := by field_simp
    have h2 : (1 - (1 : ℝ) / (t : ℝ)) * (t : ℝ) = ((t - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
      field_simp
    rw [h1, h2, Real.rpow_one, Real.rpow_natCast]
  suffices hy_le : y ≤ a + ((t : ℝ) - 1) / 2 by
    have hmul := mul_le_mul_of_nonneg_right hy_le hn_pos.le
    have hy_mul : y * (n : ℝ) = (#S : ℝ) := div_mul_cancel₀ _ hn_pos.ne'
    rw [hy_mul, add_mul] at hmul
    refine hmul.trans_eq ?_
    congr 1
    dsimp only [a]
    rw [mul_assoc, ← Real.rpow_add_one hn_pos.ne']
    congr 2; ring
  by_contra hgt
  push Not at hgt
  -- Key inequalities: `t - 1 ≤ a` and `(t - 1) * n ≤ a ^ 2`.
  have htn_sub : (t : ℝ) - 1 ≤ (n : ℝ) := by
    have : (t : ℝ) ≤ (n : ℝ) := by exact_mod_cast htn
    linarith
  have ha_ge_s : (t : ℝ) - 1 ≤ a := by
    have hpow : ((t : ℝ) - 1) ^ t ≤ a ^ t := by
      rw [ha_pow_t]
      calc ((t : ℝ) - 1) ^ t = ((t : ℝ) - 1) * ((t : ℝ) - 1) ^ (t - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ t)]
        _ ≤ ((t : ℝ) - 1) * (n : ℝ) ^ (t - 1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht1_pos.le htn_sub _) ht1_pos.le
    exact le_of_pow_le_pow_left₀ (by omega : t ≠ 0) ha_pos.le hpow
  have ha_sq_ge : ((t : ℝ) - 1) * (n : ℝ) ≤ a ^ 2 := by
    have hpow : (((t : ℝ) - 1) * (n : ℝ)) ^ t ≤ (a ^ 2) ^ t := by
      rw [mul_pow, ← pow_mul, mul_comm 2 t, pow_mul, ha_pow_t, mul_pow, ← pow_mul]
      have h1 : ((t : ℝ) - 1) ^ t = ((t : ℝ) - 1) ^ 2 * ((t : ℝ) - 1) ^ (t - 2) := by
        rw [← pow_add, show 2 + (t - 2) = t by omega]
      have h2 : (n : ℝ) ^ ((t - 1) * 2) = (n : ℝ) ^ t * (n : ℝ) ^ (t - 2) := by
        rw [← pow_add, show t + (t - 2) = (t - 1) * 2 by omega]
      rw [h1, h2]
      calc ((t : ℝ) - 1) ^ 2 * ((t : ℝ) - 1) ^ (t - 2) * (n : ℝ) ^ t
          = ((t : ℝ) - 1) ^ 2 * (n : ℝ) ^ t * ((t : ℝ) - 1) ^ (t - 2) := by ring
        _ ≤ ((t : ℝ) - 1) ^ 2 * (n : ℝ) ^ t * (n : ℝ) ^ (t - 2) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht1_pos.le htn_sub _) (by positivity)
        _ = ((t : ℝ) - 1) ^ 2 * ((n : ℝ) ^ t * (n : ℝ) ^ (t - 2)) := by ring
    exact le_of_pow_le_pow_left₀ (by omega : t ≠ 0) (by positivity) hpow
  -- Strictly lower-bound `f y` by `∏_{j<t} (a + (t-1)/2 - j) = a^t * P_L`.
  let s : ℝ := (t : ℝ) - 1
  let PL : ℝ := ∏ j ∈ Finset.range t, (1 + (s / 2 - (j : ℝ)) / a)
  let PR : ℝ := ∏ j ∈ Finset.range t, (1 - (j : ℝ) / (n : ℝ))
  have hterm_pos (j : ℕ) (hj : j ∈ Finset.range t) : 0 < a + s / 2 - (j : ℝ) := by
    have hj_le : (j : ℝ) ≤ s := by
      have : j ≤ t - 1 := by have := Finset.mem_range.mp hj; omega
      have hcast : ((t - 1 : ℕ) : ℝ) = s := by
        dsimp only [s]; exact_mod_cast Nat.cast_sub (by omega : 1 ≤ t)
      rw [← hcast]; exact_mod_cast this
    linarith [ha_ge_s, ht1_pos]
  have hfy_gt : a ^ t * PL < f y := by
    have hprod_lt : ∏ j ∈ Finset.range t, (a + s / 2 - (j : ℝ)) <
        ∏ j ∈ Finset.range t, max (y - (j : ℝ)) 0 := by
      have hgen (U : Finset ℕ) (hU : U.Nonempty)
          (hpos : ∀ j ∈ U, 0 < a + s / 2 - (j : ℝ))
          (hlt : ∀ j ∈ U, a + s / 2 - (j : ℝ) < max (y - (j : ℝ)) 0) :
          ∏ j ∈ U, (a + s / 2 - (j : ℝ)) < ∏ j ∈ U, max (y - (j : ℝ)) 0 := by
        induction hU using Finset.Nonempty.cons_induction with
        | singleton j => simpa using hlt j (Finset.mem_singleton_self j)
        | cons j U hj hU ih =>
          rw [Finset.prod_cons, Finset.prod_cons]
          exact mul_lt_mul'' (hlt j (Finset.mem_cons_self j U))
            (ih (fun x hx ↦ hpos x (Finset.mem_cons_of_mem hx))
              (fun x hx ↦ hlt x (Finset.mem_cons_of_mem hx)))
            (hpos j (Finset.mem_cons_self j U)).le
            (Finset.prod_nonneg fun x hx ↦ (hpos x (Finset.mem_cons_of_mem hx)).le)
      exact hgen (Finset.range t) (Finset.nonempty_range_iff.mpr (by omega)) hterm_pos
        fun j _ ↦ lt_of_lt_of_le (by linarith) (le_max_left _ _)
    refine lt_of_eq_of_lt ?_ hprod_lt
    dsimp only [PL]
    rw [show a ^ t = ∏ _j ∈ Finset.range t, a by simp, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    field_simp
    ring
  have hPR_le_PL : PR ≤ PL := by
    have hPL_nonneg : 0 ≤ PL := Finset.prod_nonneg fun j hj ↦ by
      have hp := hterm_pos j hj
      have : 1 + (s / 2 - (j : ℝ)) / a = (a + s / 2 - (j : ℝ)) / a := by field_simp; ring
      rw [this]; positivity
    have hPR_nonneg : 0 ≤ PR := Finset.prod_nonneg fun j hj ↦ by
      have : (j : ℝ) ≤ (n : ℝ) := by
        have := Finset.mem_range.mp hj; exact_mod_cast (by omega : j ≤ n)
      rw [sub_nonneg, div_le_one hn_pos]; exact this
    -- Square both `PR` and `PL` by multiplying with the reversed product `j ↦ t - 1 - j`.
    have hPL_sq : PL ^ 2 = ∏ j ∈ Finset.range t, (1 - ((s / 2 - (j : ℝ)) / a) ^ 2) := by
      rw [sq]
      have hrev : PL = ∏ j ∈ Finset.range t, (1 - (s / 2 - (j : ℝ)) / a) := by
        dsimp only [PL]
        rw [← Finset.prod_range_reflect]
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hj_le : j ≤ t - 1 := by have := Finset.mem_range.mp hj; omega
        have hcast : ((t - 1 - j : ℕ) : ℝ) = s - (j : ℝ) := by
          rw [Nat.cast_sub hj_le, Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
        rw [hcast]
        ring
      conv_lhs => arg 2; rw [hrev]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ by ring
    have hPR_sq : PR ^ 2 =
        ∏ j ∈ Finset.range t, ((1 - (j : ℝ) / (n : ℝ)) * (1 - (s - (j : ℝ)) / (n : ℝ))) := by
      rw [sq]
      have hrev : PR = ∏ j ∈ Finset.range t, (1 - (s - (j : ℝ)) / (n : ℝ)) := by
        dsimp only [PR]
        rw [← Finset.prod_range_reflect]
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hj_le : j ≤ t - 1 := by have := Finset.mem_range.mp hj; omega
        have hcast : ((t - 1 - j : ℕ) : ℝ) = s - (j : ℝ) := by
          rw [Nat.cast_sub hj_le, Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
        rw [hcast]
      conv_lhs => arg 2; rw [hrev]
      rw [← Finset.prod_mul_distrib]
    have hsq_le : PR ^ 2 ≤ PL ^ 2 := by
      have hpt_nonneg (j : ℕ) (hj : j ∈ Finset.range t) :
          0 ≤ (1 - (j : ℝ) / (n : ℝ)) * (1 - (s - (j : ℝ)) / (n : ℝ)) := by
        have hj_le : (j : ℝ) ≤ s := by
          have : j ≤ t - 1 := by have := Finset.mem_range.mp hj; omega
          have hcast : ((t - 1 : ℕ) : ℝ) = s := by
            dsimp only [s]; exact_mod_cast Nat.cast_sub (by omega : 1 ≤ t)
          rw [← hcast]; exact_mod_cast this
        have h1 : 0 ≤ 1 - (j : ℝ) / (n : ℝ) := by
          rw [sub_nonneg, div_le_one hn_pos]; linarith
        have h2 : 0 ≤ 1 - (s - (j : ℝ)) / (n : ℝ) := by
          rw [sub_nonneg, div_le_one hn_pos]; linarith
        exact mul_nonneg h1 h2
      have hpt_le (j : ℕ) (hj : j ∈ Finset.range t) :
          (1 - (j : ℝ) / (n : ℝ)) * (1 - (s - (j : ℝ)) / (n : ℝ)) ≤
            1 - ((s / 2 - (j : ℝ)) / a) ^ 2 := by
        -- Key identity:
        -- `(s/2 - j)^2 / a^2 + j*(s - j) / n^2 ≤ (s^2 / 4) / (s * n) = s / (4 n) ≤ s / n`.
        have hj_le : (j : ℝ) ≤ s := by
          have : j ≤ t - 1 := by have := Finset.mem_range.mp hj; omega
          have hcast : ((t - 1 : ℕ) : ℝ) = s := by
            dsimp only [s]; exact_mod_cast Nat.cast_sub (by omega : 1 ≤ t)
          rw [← hcast]; exact_mod_cast this
        have hsn_pos : 0 < s * (n : ℝ) := mul_pos ht1_pos hn_pos
        have hnsq_ge : s * (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
        have hterm1 : ((s / 2 - (j : ℝ)) / a) ^ 2 ≤ (s / 2 - (j : ℝ)) ^ 2 / (s * (n : ℝ)) := by
          rw [div_pow]
          exact div_le_div_of_nonneg_left (sq_nonneg _) hsn_pos ha_sq_ge
        have hterm2 : (j : ℝ) * (s - (j : ℝ)) / (n : ℝ) ^ 2 ≤
            (j : ℝ) * (s - (j : ℝ)) / (s * (n : ℝ)) :=
          div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg j) (by linarith)) hsn_pos hnsq_ge
        have hsum_id : (s / 2 - (j : ℝ)) ^ 2 / (s * (n : ℝ)) +
            (j : ℝ) * (s - (j : ℝ)) / (s * (n : ℝ)) = s / (4 * (n : ℝ)) := by
          rw [← add_div]
          have hnum : (s / 2 - (j : ℝ)) ^ 2 + (j : ℝ) * (s - (j : ℝ)) = s ^ 2 / 4 := by ring
          rw [hnum]
          field_simp
        have hsn4 : s / (4 * (n : ℝ)) ≤ s / (n : ℝ) := by
          have : 0 ≤ s / (n : ℝ) := div_nonneg ht1_pos.le hn_pos.le
          have h4 : s / (4 * (n : ℝ)) = (s / (n : ℝ)) / 4 := by ring
          linarith
        have hexpand : (1 - (j : ℝ) / (n : ℝ)) * (1 - (s - (j : ℝ)) / (n : ℝ)) =
            1 - s / (n : ℝ) + (j : ℝ) * (s - (j : ℝ)) / (n : ℝ) ^ 2 := by
          field_simp; ring
        linarith
      rw [hPR_sq, hPL_sq]
      gcongr with j hj
      · intro j hj
        exact hpt_nonneg j hj
      · exact hpt_le j hj
    nlinarith [hPL_nonneg, hPR_nonneg]
  have hPR_eq : a ^ t * PR =
      ((t : ℝ) - 1) * (∏ j ∈ Finset.range t, ((n : ℝ) - (j : ℝ)) / (n : ℝ)) *
        (n : ℝ) ^ (t - 1) := by
    rw [ha_pow_t]
    have hprod_eq : PR = ∏ j ∈ Finset.range t, ((n : ℝ) - (j : ℝ)) / (n : ℝ) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      field_simp
    rw [hprod_eq]; ring
  have hle_final : a ^ t * PR ≤ a ^ t * PL :=
    mul_le_mul_of_nonneg_left hPR_le_PL (by positivity)
  linarith

/-- **Corollary 5.18** (`lem:bipartite-ramsey-bound`, `sections/impossibility.tex:373-378`):
for any `0 < δ ≤ 1`, there exists `ε > 0` depending only on `δ` such that every bipartite graph
over `Fin n × Fin n` (`n ≥ 2`) with at least `δ * n ^ 2` edges contains a complete bipartite
subgraph `I ×ˢ J` with `|I|, |J| ≥ ε * log₂ n`. -/
theorem lem_bipartite_ramsey_bound {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ {n : ℕ}, 2 ≤ n → ∀ S : Finset (Fin n × Fin n),
        δ * (n : ℝ) ^ 2 ≤ (#S : ℝ) →
        ∃ I J : Finset (Fin n),
          ε * Real.logb 2 (n : ℝ) ≤ (I.card : ℝ) ∧
          ε * Real.logb 2 (n : ℝ) ≤ (J.card : ℝ) ∧
          I ×ˢ J ⊆ S := by
  have hlog_4d_ge : 2 ≤ Real.logb 2 (4 / δ) := by
    have h4 : (2 : ℝ) ^ (2 : ℕ) ≤ 4 / δ := by
      rw [le_div_iff₀ hδ0]; norm_num; linarith
    calc (2 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) := by rw [Real.logb_two_pow]; norm_num
      _ ≤ Real.logb 2 (4 / δ) := Real.logb_le_logb_of_le (by norm_num) (by positivity) h4
  let ε : ℝ := min (1 / 4) (min (δ / 2) (1 / (2 * (Real.logb 2 (4 / δ) + 2))))
  have hε_pos : 0 < ε := by
    refine lt_min (by norm_num) (lt_min (by positivity) ?_)
    have : 0 < Real.logb 2 (4 / δ) + 2 := by linarith
    positivity
  refine ⟨ε, hε_pos, fun {n} hn2 S hS ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn_ge1 : 1 ≤ Real.logb 2 (n : ℝ) := by
    have h2 : (2 : ℝ) ^ (1 : ℕ) ≤ (n : ℝ) := by exact_mod_cast hn2
    calc (1 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (1 : ℕ)) := by rw [Real.logb_two_pow]; norm_num
      _ ≤ Real.logb 2 (n : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by positivity) h2
  have hlogn_le_n : Real.logb 2 (n : ℝ) ≤ (n : ℝ) := by
    have h1 : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self)
    calc Real.logb 2 (n : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ n) :=
          Real.logb_le_logb_of_le (by norm_num) hn_pos h1
      _ = (n : ℝ) := Real.logb_two_pow n
  let t : ℕ := Nat.ceil (ε * Real.logb 2 (n : ℝ))
  by_cases ht2 : t < 2
  · -- When `⌈ε log₂ n⌉ ≤ 1`, any single edge `(a, b) ∈ S` yields a `1 × 1` rectangle.
    have hS_pos : 0 < #S := by
      have : (0 : ℝ) < (#S : ℝ) := lt_of_lt_of_le (by positivity) hS
      exact_mod_cast this
    obtain ⟨⟨a, b⟩, hab⟩ := Finset.card_pos.mp hS_pos
    refine ⟨{a}, {b}, ?_, ?_, ?_⟩
    · have h1 : ε * Real.logb 2 (n : ℝ) ≤ (t : ℝ) := Nat.le_ceil _
      have h2 : (t : ℝ) ≤ 1 := by exact_mod_cast (by omega : t ≤ 1)
      simp only [Finset.card_singleton, Nat.cast_one]; linarith
    · have h1 : ε * Real.logb 2 (n : ℝ) ≤ (t : ℝ) := Nat.le_ceil _
      have h2 : (t : ℝ) ≤ 1 := by exact_mod_cast (by omega : t ≤ 1)
      simp only [Finset.card_singleton, Nat.cast_one]; linarith
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_singleton] at hp
      rcases p with ⟨x, y⟩
      obtain ⟨rfl, rfl⟩ := hp
      exact hab
  · push Not at ht2
    -- We have `2 ≤ t`, so `1 < ε * log₂ n`, hence `t ≤ 2 * ε * log₂ n ≤ log₂ n / 2 ≤ n`.
    have h1_lt : 1 < ε * Real.logb 2 (n : ℝ) := by
      by_contra hle; push Not at hle
      have : t ≤ 1 := Nat.ceil_le.mpr (by simpa using hle)
      omega
    have ht_le_2 : (t : ℝ) ≤ 2 * (ε * Real.logb 2 (n : ℝ)) := by
      have hlt := Nat.ceil_lt_add_one (show 0 ≤ ε * Real.logb 2 (n : ℝ) by positivity)
      linarith
    have hε_le_q : ε ≤ 1 / 4 := min_le_left _ _
    have hε_le_d : ε ≤ δ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hε_le_log : ε ≤ 1 / (2 * (Real.logb 2 (4 / δ) + 2)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have htn : t ≤ n := by
      have : (t : ℝ) ≤ (n : ℝ) := by nlinarith [hlogn_le_n, hε_le_q, hlogn_ge1]
      exact_mod_cast this
    by_contra hno
    push Not at hno
    have hno_t : ∀ I J : Finset (Fin n), #I = t → #J = t → ¬ I ×ˢ J ⊆ S := by
      intro I J hI hJ
      exact hno I J (hI ▸ Nat.le_ceil _) (hJ ▸ Nat.le_ceil _)
    have hznam := lem_znam_bipartite_bound ht2 htn S hno_t
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
    -- Bound term 1: `(t - 1)^(1/t) * n^(2 - 1/t) ≤ (δ / 8) * n^2`.
    have ht1_rpow : ((t : ℝ) - 1) ^ ((1 : ℝ) / (t : ℝ)) ≤ 2 := by
      have h1 : (t : ℝ) - 1 ≤ (2 : ℝ) ^ t := by
        have : t ≤ 2 ^ t := Nat.le_of_lt Nat.lt_two_pow_self
        have : (t : ℝ) ≤ (2 : ℝ) ^ t := by exact_mod_cast this
        linarith
      calc ((t : ℝ) - 1) ^ ((1 : ℝ) / (t : ℝ))
          ≤ ((2 : ℝ) ^ t) ^ ((1 : ℝ) / (t : ℝ)) :=
            Real.rpow_le_rpow (by
              have : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
              linarith) h1 (by positivity)
        _ = 2 := by
            rw [← Real.rpow_natCast _ t, ← Real.rpow_mul two_pos.le,
              mul_one_div_cancel ht_pos.ne', Real.rpow_one]
    have hlog_div_t : Real.logb 2 (4 / δ) + 2 ≤ Real.logb 2 (n : ℝ) / (t : ℝ) := by
      have h1 : 1 / (2 * ε) ≤ Real.logb 2 (n : ℝ) / (t : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) ht_pos]
        linarith
      have h2 : Real.logb 2 (4 / δ) + 2 ≤ 1 / (2 * ε) := by
        rw [le_div_iff₀ (by positivity)]
        have h3 := (le_div_iff₀ (by linarith : 0 < 2 * (Real.logb 2 (4 / δ) + 2))).mp hε_le_log
        linarith
      linarith
    have hn_neg : (n : ℝ) ^ (-((1 : ℝ) / (t : ℝ))) ≤ δ / 16 := by
      have hn_eq : (n : ℝ) ^ (-((1 : ℝ) / (t : ℝ))) =
          (2 : ℝ) ^ (-(Real.logb 2 (n : ℝ) / (t : ℝ))) := by
        conv_lhs => rw [← Real.rpow_logb two_pos (by norm_num) hn_pos]
        rw [← Real.rpow_mul two_pos.le]
        congr 1; ring
      rw [hn_eq]
      calc (2 : ℝ) ^ (-(Real.logb 2 (n : ℝ) / (t : ℝ)))
          ≤ (2 : ℝ) ^ (-(Real.logb 2 (4 / δ) + 2)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = ((2 : ℝ) ^ Real.logb 2 (4 / δ) * (2 : ℝ) ^ (2 : ℕ))⁻¹ := by
            rw [Real.rpow_neg two_pos.le, Real.rpow_add two_pos, Real.rpow_ofNat]
        _ = (4 / δ * 4)⁻¹ := by rw [Real.rpow_logb two_pos (by norm_num) (by positivity)]; norm_num
        _ = δ / 16 := by field_simp; ring
    have hterm1 : ((t : ℝ) - 1) ^ ((1 : ℝ) / (t : ℝ)) * (n : ℝ) ^ (2 - (1 : ℝ) / (t : ℝ)) ≤
        (δ / 8) * (n : ℝ) ^ 2 := by
      have hn_split : (n : ℝ) ^ (2 - (1 : ℝ) / (t : ℝ)) =
          (n : ℝ) ^ 2 * (n : ℝ) ^ (-((1 : ℝ) / (t : ℝ))) := by
        rw [sub_eq_add_neg, Real.rpow_add hn_pos, Real.rpow_ofNat]
      rw [hn_split]
      have hmul : ((t : ℝ) - 1) ^ ((1 : ℝ) / (t : ℝ)) * (n : ℝ) ^ (-((1 : ℝ) / (t : ℝ))) ≤
          2 * (δ / 16) :=
        mul_le_mul ht1_rpow hn_neg (by positivity) (by norm_num)
      nlinarith [sq_nonneg (n : ℝ)]
    -- Bound term 2: `((t - 1) / 2) * n ≤ (δ / 4) * n^2`.
    have hterm2 : ((t : ℝ) - 1) / 2 * (n : ℝ) ≤ (δ / 4) * (n : ℝ) ^ 2 := by
      have ht1_le : (t : ℝ) - 1 ≤ ε * Real.logb 2 (n : ℝ) := by
        have hlt := Nat.ceil_lt_add_one (show 0 ≤ ε * Real.logb 2 (n : ℝ) by positivity)
        linarith
      have hle_n : (t : ℝ) - 1 ≤ (δ / 2) * (n : ℝ) := by
        calc (t : ℝ) - 1 ≤ ε * Real.logb 2 (n : ℝ) := ht1_le
          _ ≤ (δ / 2) * (n : ℝ) := mul_le_mul hε_le_d hlogn_le_n (by positivity) (by positivity)
      nlinarith [hn_pos]
    nlinarith [sq_pos_of_pos hn_pos]

/-- Averaging over all `M`-element subsets of a finite set `R` of size `≥ M` reproduces the
expectation over `R`: each element of `R` belongs to exactly `(R.card - 1).choose (M - 1)`
such `M`-element subsets. -/
private theorem sum_powersetCard_indicator {α : Type*}
    (R : Finset α) {M : ℕ} (hM : 1 ≤ M) (f : α → ℝ) :
    ∑ R' ∈ R.powersetCard M, ∑ r ∈ R', f r =
      ((R.card - 1).choose (M - 1) : ℝ) * ∑ r ∈ R, f r := by
  classical
  have hswap : ∑ R' ∈ R.powersetCard M, ∑ r ∈ R', f r =
      ∑ r ∈ R, ∑ _R' ∈ (R.powersetCard M).filter (r ∈ ·), f r := by
    calc ∑ R' ∈ R.powersetCard M, ∑ r ∈ R', f r
        = ∑ R' ∈ R.powersetCard M, ∑ r ∈ R, if r ∈ R' then f r else 0 := by
          refine Finset.sum_congr rfl fun R' hR' ↦ ?_
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.mpr (Finset.mem_powersetCard.mp hR').1]
      _ = ∑ r ∈ R, ∑ R' ∈ R.powersetCard M, if r ∈ R' then f r else 0 := Finset.sum_comm
      _ = ∑ r ∈ R, ∑ _R' ∈ (R.powersetCard M).filter (r ∈ ·), f r := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.sum_filter]
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hcard : #((R.powersetCard M).filter (r ∈ ·)) = (R.card - 1).choose (M - 1) := by
    have hbij : ((R.powersetCard M).filter (r ∈ ·)) =
        ((R.erase r).powersetCard (M - 1)).image (insert r) := by
      ext R'
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_image]
      constructor
      · rintro ⟨⟨hsub, hcard⟩, hr'⟩
        refine ⟨R'.erase r, ⟨?_, ?_⟩, Finset.insert_erase hr'⟩
        · exact Finset.erase_subset_erase r hsub
        · rw [Finset.card_erase_of_mem hr', hcard]
      · rintro ⟨T, ⟨hTsub, hTcard⟩, rfl⟩
        have hrT : r ∉ T := fun h ↦ (Finset.mem_erase.mp (hTsub h)).1 rfl
        refine ⟨⟨Finset.insert_subset hr (hTsub.trans (Finset.erase_subset r R)), ?_⟩,
          Finset.mem_insert_self r T⟩
        rw [Finset.card_insert_of_notMem hrT, hTcard, Nat.sub_add_cancel hM]
    rw [hbij, Finset.card_image_of_injOn, Finset.card_powersetCard, Finset.card_erase_of_mem hr]
    intro T₁ hT₁ T₂ hT₂ hEq
    have hr1 : r ∉ T₁ := fun h ↦ (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hT₁).1 h)).1 rfl
    have hr2 : r ∉ T₂ := fun h ↦ (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hT₂).1 h)).1 rfl
    have := congrArg (fun s ↦ s.erase r) hEq
    simpa only [Finset.erase_insert hr1, Finset.erase_insert hr2] using this
  exact_mod_cast hcard

/-- Helper: for flat sources on `R, S : Finset (BitString n)`, the probability that `r + s ∈ T`
equals `#{p ∈ R ×ˢ S | p.1 + p.2 ∈ T} / (|R| * |S|)`. -/
private theorem flat_sumset_prob_eq {n : ℕ} (R S : Finset (BitString n))
    (hR : R.Nonempty) (hS : S.Nonempty) (T : Set (BitString n)) [DecidablePred (· ∈ T)] :
    (((PMF.uniformOfFinset R hR).bind fun r ↦
        (PMF.uniformOfFinset S hS).map fun s ↦ r + s).toOuterMeasure T).toReal =
      (#((R ×ˢ S).filter fun p ↦ p.1 + p.2 ∈ T) : ℝ) / ((R.card : ℝ) * (S.card : ℝ)) := by
  classical
  let μ := (PMF.uniformOfFinset R hR).bind fun r ↦ (PMF.uniformOfFinset S hS).map fun s ↦ r + s
  rw [toOuterMeasure_apply_toReal]
  have hpoint (x : BitString n) : (μ x).toReal =
      ∑ r ∈ R, ∑ s ∈ S, if r + s = x then ((R.card : ℝ) * (S.card : ℝ))⁻¹ else 0 := by
    rw [bind_apply_toReal]
    have hsumR : ∑ r : BitString n,
        (PMF.uniformOfFinset R hR r).toReal *
          (((PMF.uniformOfFinset S hS).map fun s ↦ r + s) x).toReal =
        ∑ r ∈ R, ((R.card : ℝ)⁻¹) *
          (((PMF.uniformOfFinset S hS).map fun s ↦ r + s) x).toReal := by
      rw [← Finset.sum_subset (Finset.subset_univ R)]
      · refine Finset.sum_congr rfl fun r hr ↦ ?_
        simp [PMF.uniformOfFinset_apply, hr]
      · intro r _ hr
        simp [PMF.uniformOfFinset_apply, hr]
    rw [hsumR]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_apply_toReal]
    have hsumS : ∑ s : BitString n,
        (if x = r + s then (PMF.uniformOfFinset S hS s).toReal else 0) =
        ∑ s ∈ S, if r + s = x then (S.card : ℝ)⁻¹ else 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · refine Finset.sum_congr rfl fun s hs ↦ ?_
        by_cases h : r + s = x
        · simp [PMF.uniformOfFinset_apply, hs, h]
        · have h' : x ≠ r + s := Ne.symm h
          simp [h, h']
      · intro s _ hs
        simp [PMF.uniformOfFinset_apply, hs]
    rw [hsumS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    split_ifs <;> simp [mul_comm]
  calc _ = ∑ x : BitString n, if x ∈ T then (μ x).toReal else 0 :=
        Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ T <;> simp only [hx, ↓reduceIte]; rfl
    _ = ∑ x : BitString n, ∑ r ∈ R, ∑ s ∈ S,
          if x ∈ T ∧ r + s = x then ((R.card : ℝ) * (S.card : ℝ))⁻¹ else 0 := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [hpoint x]
        by_cases hx : x ∈ T
        · simp [hx]
        · simp [hx]
    _ = ∑ r ∈ R, ∑ s ∈ S, ∑ x : BitString n,
          if x ∈ T ∧ r + s = x then ((R.card : ℝ) * (S.card : ℝ))⁻¹ else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm
    _ = ∑ r ∈ R, ∑ s ∈ S, if r + s ∈ T then ((R.card : ℝ) * (S.card : ℝ))⁻¹ else 0 := by
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.sum_eq_single (r + s)]
        · by_cases h : r + s ∈ T <;> simp [h]
        · intro x _ hne; simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
    _ = (#((R ×ˢ S).filter fun p ↦ p.1 + p.2 ∈ T) : ℝ) / ((R.card : ℝ) * (S.card : ℝ)) := by
        rw [← Finset.sum_product', Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- **Lemma 5.15** (`lem:worst-case-average-case-sumset`, `sections/impossibility.tex:342-345`):
for any fixed `0 < δ < 1`, there exists `c > 0` depending only on `δ` such that if
`X : PMF (BitString n)` has no sumset `A + B ⊆ supp(X)` with `|A|, |B| ≥ 2 ^ t` (`t ≥ 0`), then for
all flat sources `R, S` with `minEntropy ≥ c * 2 ^ t`, `Pr_{r ~ R, s ~ S}[r + s ∈ supp(X)] ≤ δ`. -/
theorem lem_worst_case_average_case_sumset {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {n : ℕ} {t : ℝ}, 0 ≤ t →
        ∀ X : PMF (BitString n),
          (∀ A B : Finset (BitString n),
            (2 : ℝ) ^ t ≤ (A.card : ℝ) → (2 : ℝ) ^ t ≤ (B.card : ℝ) →
            ¬ (∀ a ∈ A, ∀ b ∈ B, a + b ∈ X.support)) →
          ∀ (R S : Finset (BitString n)) (hR : R.Nonempty) (hS : S.Nonempty),
            c * (2 : ℝ) ^ t ≤ minEntropy (PMF.uniformOfFinset R hR) →
            c * (2 : ℝ) ^ t ≤ minEntropy (PMF.uniformOfFinset S hS) →
            (((PMF.uniformOfFinset R hR).bind fun r ↦
                (PMF.uniformOfFinset S hS).map fun s ↦ r + s).toOuterMeasure X.support).toReal ≤
              δ := by
  classical
  obtain ⟨ε, hε_pos, hramsey⟩ := lem_bipartite_ramsey_bound hδ0 hδ1.le
  let c : ℝ := max 1 (1 / ε)
  have hc_pos : 0 < c := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨c, hc_pos, fun {n t} ht X hno R S hR hS hR_ent hS_ent ↦ ?_⟩
  rw [minEntropy_uniformOfFinset] at hR_ent hS_ent
  -- Let `M := Nat.ceil (2 ^ (c * 2 ^ t))`. Note `2 ≤ M ≤ R.card` and `M ≤ S.card`.
  let M : ℕ := Nat.ceil ((2 : ℝ) ^ (c * (2 : ℝ) ^ t))
  have h2pow_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ (c * (2 : ℝ) ^ t) := by
    have h1 : (1 : ℝ) ≤ c * (2 : ℝ) ^ t := by
      have hc1 : (1 : ℝ) ≤ c := le_max_left _ _
      have h2t : (1 : ℝ) ≤ (2 : ℝ) ^ t := Real.one_le_rpow (by norm_num) ht
      nlinarith
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ (2 : ℝ) ^ (c * (2 : ℝ) ^ t) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
  have hM2 : 2 ≤ M := by
    have : (2 : ℝ) ≤ (M : ℝ) := h2pow_ge2.trans (Nat.le_ceil _)
    exact_mod_cast this
  have hMR : M ≤ R.card := by
    refine Nat.ceil_le.mpr ?_
    have hRpos : (0 : ℝ) < (R.card : ℝ) := by exact_mod_cast hR.card_pos
    calc (2 : ℝ) ^ (c * (2 : ℝ) ^ t)
        ≤ (2 : ℝ) ^ Real.logb 2 (R.card : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hR_ent
      _ = (R.card : ℝ) := Real.rpow_logb two_pos (by norm_num) hRpos
  have hMS : M ≤ S.card := by
    refine Nat.ceil_le.mpr ?_
    have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS.card_pos
    calc (2 : ℝ) ^ (c * (2 : ℝ) ^ t)
        ≤ (2 : ℝ) ^ Real.logb 2 (S.card : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hS_ent
      _ = (S.card : ℝ) := Real.rpow_logb two_pos (by norm_num) hSpos
  -- First show that for every equal-size pair `R' ⊆ R`, `S' ⊆ S` with `|R'| = |S'| = M`,
  -- `#{p ∈ R' ×ˢ S' | p.1 + p.2 ∈ supp(X)} < δ * M ^ 2`.
  have hpair_lt (R' S' : Finset (BitString n)) (hR' : #R' = M) (hS' : #S' = M) :
      (#((R' ×ˢ S').filter fun p ↦ p.1 + p.2 ∈ X.support) : ℝ) < δ * (M : ℝ) ^ 2 := by
    by_contra hge
    push Not at hge
    let eR : Fin M ≃ R' := (finCongr hR'.symm).trans R'.equivFin.symm
    let eS : Fin M ≃ S' := (finCongr hS'.symm).trans S'.equivFin.symm
    let G : Finset (Fin M × Fin M) :=
      Finset.univ.filter fun p ↦ (eR p.1).1 + (eS p.2).1 ∈ X.support
    have hG_card : #G = #((R' ×ˢ S').filter fun p ↦ p.1 + p.2 ∈ X.support) := by
      let e : Fin M × Fin M ≃ R' × S' := Equiv.prodCongr eR eS
      refine Finset.card_bij (fun p _ ↦ ((eR p.1).1, (eS p.2).1)) ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_filter] at hp ⊢
        exact ⟨Finset.mem_product.mpr ⟨(eR p.1).2, (eS p.2).2⟩, hp.2⟩
      · intro p₁ _ p₂ _ hEq
        have h1 : eR p₁.1 = eR p₂.1 := Subtype.ext (congrArg Prod.fst hEq)
        have h2 : eS p₁.2 = eS p₂.2 := Subtype.ext (congrArg Prod.snd hEq)
        exact Prod.ext (eR.injective h1) (eS.injective h2)
      · intro q hq
        rw [Finset.mem_filter, Finset.mem_product] at hq
        refine ⟨(eR.symm ⟨q.1, hq.1.1⟩, eS.symm ⟨q.2, hq.1.2⟩), ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          simpa only [Equiv.apply_symm_apply] using hq.2
        · simp
    rw [← hG_card] at hge
    obtain ⟨I, J, hI, hJ, hIJ⟩ := hramsey hM2 G hge
    let A : Finset (BitString n) := I.image fun i ↦ (eR i).1
    let B : Finset (BitString n) := J.image fun j ↦ (eS j).1
    have hA_card : #A = #I := Finset.card_image_of_injective _ fun i₁ i₂ h ↦
      eR.injective (Subtype.ext h)
    have hB_card : #B = #J := Finset.card_image_of_injective _ fun j₁ j₂ h ↦
      eS.injective (Subtype.ext h)
    have hlogM_ge : c * (2 : ℝ) ^ t ≤ Real.logb 2 (M : ℝ) := by
      have h1 : (2 : ℝ) ^ (c * (2 : ℝ) ^ t) ≤ (M : ℝ) := Nat.le_ceil _
      calc c * (2 : ℝ) ^ t = Real.logb 2 ((2 : ℝ) ^ (c * (2 : ℝ) ^ t)) :=
            (Real.logb_rpow (by norm_num) (by norm_num)).symm
        _ ≤ Real.logb 2 (M : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by positivity) h1
    have h2t_le : (2 : ℝ) ^ t ≤ ε * Real.logb 2 (M : ℝ) := by
      have hεc : 1 ≤ ε * c := by
        have h1 : 1 / ε ≤ c := le_max_right _ _
        have h2 := mul_le_mul_of_nonneg_left h1 hε_pos.le
        rwa [mul_one_div_cancel hε_pos.ne'] at h2
      calc (2 : ℝ) ^ t = 1 * (2 : ℝ) ^ t := (one_mul _).symm
        _ ≤ (ε * c) * (2 : ℝ) ^ t := mul_le_mul_of_nonneg_right hεc (by positivity)
        _ = ε * (c * (2 : ℝ) ^ t) := by ring
        _ ≤ ε * Real.logb 2 (M : ℝ) := mul_le_mul_of_nonneg_left hlogM_ge hε_pos.le
    refine hno A B (h2t_le.trans (hA_card.symm ▸ hI)) (h2t_le.trans (hB_card.symm ▸ hJ)) ?_
    intro a ha b hb
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
    have hmem : (i, j) ∈ I ×ˢ J := Finset.mem_product.mpr ⟨hi, hj⟩
    exact (Finset.mem_filter.mp (hIJ hmem)).2
  -- Average over `(R', S') ∈ powersetCard M R × powersetCard M S`.
  rw [flat_sumset_prob_eq R S hR hS X.support]
  have havg :
      ∑ R' ∈ R.powersetCard M, ∑ S' ∈ S.powersetCard M,
        (#((R' ×ˢ S').filter fun p ↦ p.1 + p.2 ∈ X.support) : ℝ) =
      (((R.card - 1).choose (M - 1) : ℝ) * ((S.card - 1).choose (M - 1) : ℝ)) *
        (#((R ×ˢ S).filter fun p ↦ p.1 + p.2 ∈ X.support) : ℝ) := by
    have hcard_eq (A B : Finset (BitString n)) :
        (#((A ×ˢ B).filter fun p ↦ p.1 + p.2 ∈ X.support) : ℝ) =
          ∑ r ∈ A, ∑ s ∈ B, (if r + s ∈ X.support then (1 : ℝ) else 0) := by
      rw [← Finset.sum_product', Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul, mul_one]
    simp_rw [hcard_eq]
    have hinner (R' : Finset (BitString n)) :
        ∑ S' ∈ S.powersetCard M, ∑ r ∈ R', ∑ s ∈ S', (if r + s ∈ X.support then (1 : ℝ) else 0) =
        ((S.card - 1).choose (M - 1) : ℝ) *
          ∑ r ∈ R', ∑ s ∈ S, (if r + s ∈ X.support then (1 : ℝ) else 0) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      exact sum_powersetCard_indicator S (by omega)
        (fun s ↦ if r + s ∈ X.support then (1 : ℝ) else 0)
    simp_rw [hinner, ← Finset.mul_sum]
    rw [sum_powersetCard_indicator R (by omega)
      (fun r ↦ ∑ s ∈ S, if r + s ∈ X.support then (1 : ℝ) else 0)]
    ring
  have hsum_le :
      ∑ R' ∈ R.powersetCard M, ∑ S' ∈ S.powersetCard M,
        (#((R' ×ˢ S').filter fun p ↦ p.1 + p.2 ∈ X.support) : ℝ) ≤
      ((R.card.choose M : ℝ) * (S.card.choose M : ℝ)) * (δ * (M : ℝ) ^ 2) := by
    calc ∑ R' ∈ R.powersetCard M, ∑ S' ∈ S.powersetCard M,
          (#((R' ×ˢ S').filter fun p ↦ p.1 + p.2 ∈ X.support) : ℝ)
        ≤ ∑ _R' ∈ R.powersetCard M, ∑ _S' ∈ S.powersetCard M, (δ * (M : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun R' hR' ↦ Finset.sum_le_sum fun S' hS' ↦ ?_
          exact (hpair_lt R' S' (Finset.mem_powersetCard.mp hR').2
            (Finset.mem_powersetCard.mp hS').2).le
      _ = ((R.card.choose M : ℝ) * (S.card.choose M : ℝ)) * (δ * (M : ℝ) ^ 2) := by
          simp only [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
          ring
  have hch_R :
      (M : ℝ) * (R.card.choose M : ℝ) = (R.card : ℝ) * ((R.card - 1).choose (M - 1) : ℝ) := by
    have hnat : R.card * (R.card - 1).choose (M - 1) = M * R.card.choose M := by
      have := Nat.add_one_mul_choose_eq (R.card - 1) (M - 1)
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ R.card), Nat.sub_add_cancel (by omega : 1 ≤ M),
        mul_comm (R.card.choose M) M] at this
    exact_mod_cast hnat.symm
  have hch_S :
      (M : ℝ) * (S.card.choose M : ℝ) = (S.card : ℝ) * ((S.card - 1).choose (M - 1) : ℝ) := by
    have hnat : S.card * (S.card - 1).choose (M - 1) = M * S.card.choose M := by
      have := Nat.add_one_mul_choose_eq (S.card - 1) (M - 1)
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ S.card), Nat.sub_add_cancel (by omega : 1 ≤ M),
        mul_comm (S.card.choose M) M] at this
    exact_mod_cast hnat.symm
  have hpos_R : (0 : ℝ) < ((R.card - 1).choose (M - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : M - 1 ≤ R.card - 1)
  have hpos_S : (0 : ℝ) < ((S.card - 1).choose (M - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : M - 1 ≤ S.card - 1)
  rw [havg] at hsum_le
  have hrhs : ((R.card.choose M : ℝ) * (S.card.choose M : ℝ)) * (δ * (M : ℝ) ^ 2) =
      (((R.card - 1).choose (M - 1) : ℝ) * ((S.card - 1).choose (M - 1) : ℝ)) *
        (δ * ((R.card : ℝ) * (S.card : ℝ))) := by
    calc ((R.card.choose M : ℝ) * (S.card.choose M : ℝ)) * (δ * (M : ℝ) ^ 2)
        = δ * (((M : ℝ) * (R.card.choose M : ℝ)) * ((M : ℝ) * (S.card.choose M : ℝ))) := by ring
      _ = δ * (((R.card : ℝ) * ((R.card - 1).choose (M - 1) : ℝ)) *
            ((S.card : ℝ) * ((S.card - 1).choose (M - 1) : ℝ))) := by rw [hch_R, hch_S]
      _ = (((R.card - 1).choose (M - 1) : ℝ) * ((S.card - 1).choose (M - 1) : ℝ)) *
            (δ * ((R.card : ℝ) * (S.card : ℝ))) := by ring
  rw [hrhs] at hsum_le
  have hfin : (#((R ×ˢ S).filter fun p ↦ p.1 + p.2 ∈ X.support) : ℝ) ≤
      δ * ((R.card : ℝ) * (S.card : ℝ)) :=
    le_of_mul_le_mul_left hsum_le (mul_pos hpos_R hpos_S)
  have hRS_pos : (0 : ℝ) < (R.card : ℝ) * (S.card : ℝ) :=
    mul_pos (by exact_mod_cast hR.card_pos) (by exact_mod_cast hS.card_pos)
  exact (div_le_iff₀ hRS_pos).mpr hfin

/-- **Lemma 5.16** (`lem:convex-comb-far`, `sections/impossibility.tex:349-353`):
if `X : PMF (BitString n)` satisfies `Pr_{r ~ R, s ~ S}[r + s ∈ supp(X)] ≤ δ` for all flat
`k`-sources `R, S` (`k : ℕ`, `minEntropy R, minEntropy S ≥ k`), then every convex combination `Y`
of sumset sources of min-entropy at least `k` has statistical distance `dist X Y ≥ 1 - δ`. -/
theorem lem_convex_comb_far {n k : ℕ} {δ : ℝ} (X : PMF (BitString n))
    (hflat : ∀ (R S : Finset (BitString n)) (hR : R.Nonempty) (hS : S.Nonempty),
      (k : ℝ) ≤ minEntropy (PMF.uniformOfFinset R hR) →
      (k : ℝ) ≤ minEntropy (PMF.uniformOfFinset S hS) →
      (((PMF.uniformOfFinset R hR).bind fun r ↦
          (PMF.uniformOfFinset S hS).map fun s ↦ r + s).toOuterMeasure X.support).toReal ≤ δ)
    {Y : PMF (BitString n)} (hY : IsConvexCombination (SumsetSources n (k : ℝ)) Y) :
    1 - δ ≤ dist X Y := by
  classical
  -- Step 1: Bound `Pr[Z ∈ supp(X)] ≤ δ` for any single sumset source `Z ∈ SumsetSources n k`.
  have hsingle (Z : PMF (BitString n)) (hZ : Z ∈ SumsetSources n (k : ℝ)) :
      (Z.toOuterMeasure X.support).toReal ≤ δ := by
    obtain ⟨A, B, hA, hB, rfl⟩ := hZ
    obtain ⟨mixA, rfl⟩ := exists_eq_bind_uniformOfFinset_of_le_minEntropy A hA
    obtain ⟨mixB, rfl⟩ := exists_eq_bind_uniformOfFinset_of_le_minEntropy B hB
    -- Rewrite the double bind and bound by `δ`.
    let F : {S : Finset (BitString n) // S.card = 2 ^ k} →
        {S : Finset (BitString n) // S.card = 2 ^ k} → PMF (BitString n) :=
      fun R S ↦
        (PMF.uniformOfFinset R.1
          (Finset.card_ne_zero.mp (R.2.trans_ne (pow_ne_zero k two_ne_zero)))).bind
          fun r ↦ (PMF.uniformOfFinset S.1
            (Finset.card_ne_zero.mp (S.2.trans_ne (pow_ne_zero k two_ne_zero)))).map (r + ·)
    have hZeq :
        ((mixA.bind fun R ↦
            PMF.uniformOfFinset R.1
              (Finset.card_ne_zero.mp (R.2.trans_ne (pow_ne_zero k two_ne_zero)))).bind fun r ↦
          (mixB.bind fun S ↦
            PMF.uniformOfFinset S.1
              (Finset.card_ne_zero.mp (S.2.trans_ne (pow_ne_zero k two_ne_zero)))).map (r + ·)) =
        mixA.bind fun R ↦ mixB.bind fun S ↦ F R S := by
      simp only [F, PMF.bind_bind, PMF.map_bind]
      congr 1; funext R; rw [PMF.bind_comm]
    rw [hZeq, toOuterMeasure_apply_toReal]
    have hpt (x : BitString n) :
        ((mixA.bind fun R ↦ mixB.bind fun S ↦ F R S) x).toReal =
        ∑ R, ∑ S, (mixA R).toReal * ((mixB S).toReal * (F R S x).toReal) := by
      rw [bind_apply_toReal]
      refine Finset.sum_congr rfl fun R _ ↦ ?_
      rw [bind_apply_toReal, Finset.mul_sum]
    calc ∑ x : BitString n, (if x ∈ X.support then
            ((mixA.bind fun R ↦ mixB.bind fun S ↦ F R S) x).toReal else 0)
        = ∑ x : BitString n, ∑ R, ∑ S,
            (mixA R).toReal * ((mixB S).toReal *
              (if x ∈ X.support then (F R S x).toReal else 0)) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [hpt x]
          by_cases hx : x ∈ X.support
          · simp [hx]
          · simp [hx]
      _ = ∑ R, (mixA R).toReal * ∑ S, (mixB S).toReal *
            ∑ x : BitString n, (if x ∈ X.support then (F R S x).toReal else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun R _ ↦ ?_
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
      _ ≤ ∑ R, (mixA R).toReal * ∑ S, (mixB S).toReal * δ := by
          refine Finset.sum_le_sum fun R _ ↦
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun S _ ↦
              mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
          rw [← toOuterMeasure_apply_toReal]
          have hR_ent : (k : ℝ) ≤ minEntropy (PMF.uniformOfFinset R.1
              (Finset.card_ne_zero.mp (R.2.trans_ne (pow_ne_zero k two_ne_zero)))) := by
            rw [minEntropy_uniformOfFinset, R.2, Nat.cast_pow, Nat.cast_ofNat, Real.logb_two_pow]
          have hS_ent : (k : ℝ) ≤ minEntropy (PMF.uniformOfFinset S.1
              (Finset.card_ne_zero.mp (S.2.trans_ne (pow_ne_zero k two_ne_zero)))) := by
            rw [minEntropy_uniformOfFinset, S.2, Nat.cast_pow, Nat.cast_ofNat, Real.logb_two_pow]
          exact hflat R.1 S.1 _ _ hR_ent hS_ent
      _ = δ := by
          simp_rw [← Finset.sum_mul, sum_toReal, one_mul]
  -- Step 2: Bound `Pr[Y ∈ supp(X)] ≤ δ` for the convex combination `Y`.
  have hY_prob : (Y.toOuterMeasure X.support).toReal ≤ δ := by
    obtain ⟨ι, hfin, μ, Z, hZ, rfl⟩ := hY
    let _ := Fintype.ofFinite ι
    rw [toOuterMeasure_apply_toReal]
    calc ∑ x : BitString n, (if x ∈ X.support then ((μ.bind Z) x).toReal else 0)
        = ∑ x : BitString n, ∑ i : ι,
            (μ i).toReal * (if x ∈ X.support then (Z i x).toReal else 0) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [bind_apply_toReal]
          by_cases hx : x ∈ X.support <;> simp [hx]
      _ = ∑ i : ι, (μ i).toReal * ∑ x : BitString n,
            (if x ∈ X.support then (Z i x).toReal else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ i : ι, (μ i).toReal * δ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          by_cases hi : i ∈ μ.support
          · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            rw [← toOuterMeasure_apply_toReal]
            exact hsingle (Z i) (hZ i hi)
          · have h0 : μ i = 0 := (PMF.apply_eq_zero_iff μ i).mpr hi
            simp [h0]
      _ = δ := by rw [← Finset.sum_mul, sum_toReal, one_mul]
  -- Step 3: `dist X Y ≥ Pr[X ∈ supp(X)] - Pr[Y ∈ supp(X)] = 1 - Pr[Y ∈ supp(X)] ≥ 1 - δ`.
  have hdist_ge : (X.toOuterMeasure X.support).toReal - (Y.toOuterMeasure X.support).toReal ≤
      dist X Y := by
    let S : Finset (BitString n) := Finset.univ.filter (· ∈ X.support)
    have hX_eq : ∑ x ∈ S, (X x).toReal = (X.toOuterMeasure X.support).toReal := by
      rw [toOuterMeasure_apply_toReal, Finset.sum_filter]
    have hY_eq : ∑ x ∈ S, (Y x).toReal = (Y.toOuterMeasure X.support).toReal := by
      rw [toOuterMeasure_apply_toReal, Finset.sum_filter]
    have htot : (∑ x ∈ S, ((X x).toReal - (Y x).toReal)) +
        (∑ x ∈ Sᶜ, ((X x).toReal - (Y x).toReal)) = 0 := by
      rw [Finset.sum_add_sum_compl, Finset.sum_sub_distrib, sum_toReal, sum_toReal, sub_self]
    have hle1 : ∑ x ∈ S, ((X x).toReal - (Y x).toReal) ≤
        ∑ x ∈ S, |(X x).toReal - (Y x).toReal| :=
      Finset.sum_le_sum fun x _ ↦ le_abs_self _
    have hle2 : ∑ x ∈ Sᶜ, ((Y x).toReal - (X x).toReal) ≤
        ∑ x ∈ Sᶜ, |(X x).toReal - (Y x).toReal| :=
      Finset.sum_le_sum fun x _ ↦ by rw [abs_sub_comm]; exact le_abs_self _
    have hneg : ∑ x ∈ Sᶜ, ((Y x).toReal - (X x).toReal) =
        -(∑ x ∈ Sᶜ, ((X x).toReal - (Y x).toReal)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    have hsum_abs : (∑ x ∈ S, |(X x).toReal - (Y x).toReal|) +
        (∑ x ∈ Sᶜ, |(X x).toReal - (Y x).toReal|) = 2 * dist X Y := by
      rw [Finset.sum_add_sum_compl, dist_eq]; ring
    rw [← hX_eq, ← hY_eq, ← Finset.sum_sub_distrib]
    linarith
  have hX_one : (X.toOuterMeasure X.support).toReal = 1 := by
    rw [toOuterMeasure_apply_toReal]
    have hpt (x : BitString n) : (if x ∈ X.support then (X x).toReal else 0) = (X x).toReal := by
      by_cases hx : x ∈ X.support
      · rw [ite_eq_left hx]
      · rw [ite_eq_right hx, (PMF.apply_eq_zero_iff X x).mpr hx, ENNReal.toReal_zero]
    simp_rw [hpt, sum_toReal]
  linarith

/-- Helper to transport a `BitString (k + t)` NOBF lower bound to `BitString n` when `k + t = n`. -/
private theorem nobf_no_sumset_cast {t k n : ℕ} (hkt : k + t = n) {c_nobf : ℝ}
    (h : ∃ X : PMF (BitString (k + t)),
      IsBinaryPolyNOBFSource 2 k X ∧ minEntropy X = (k : ℝ) ∧
      ∀ A B : Finset (BitString (k + t)),
        (2 : ℝ) ^ (c_nobf * ((k + t : ℕ) : ℝ) / (t : ℝ)) ≤ (A.card : ℝ) →
        (2 : ℝ) ^ (c_nobf * ((k + t : ℕ) : ℝ) / (t : ℝ)) ≤ (B.card : ℝ) →
        ¬ (∀ a ∈ A, ∀ b ∈ B, a + b ∈ X.support)) :
    ∃ X : PMF (BitString n),
      IsBinaryPolyNOBFSource 2 k X ∧ minEntropy X = (k : ℝ) ∧
      ∀ A B : Finset (BitString n),
        (2 : ℝ) ^ (c_nobf * (n : ℝ) / (t : ℝ)) ≤ (A.card : ℝ) →
        (2 : ℝ) ^ (c_nobf * (n : ℝ) / (t : ℝ)) ≤ (B.card : ℝ) →
        ¬ (∀ a ∈ A, ∀ b ∈ B, a + b ∈ X.support) := by
  subst hkt
  exact h

/-- **Theorem 5.14** (`thm:quadratic-nobf-sumset-extractor-lower-bound`,
`sections/impossibility.tex:332-336`): for any `0 < ε < 1` and `0 < c₁`, there exist `c₂ > 0`
and `N₀` such that for all `n ≥ N₀`, there exists a degree-`2` binary polynomial NOBF source `X`
on `n` bits with `minEntropy X ≥ n - c₂ * n / log₂ (log₂ n)` such that `X` is `(1 - ε)`-far from
every convex combination of sumset sources of min-entropy at least `c₁ * log₂ n`. -/
theorem thm_quadratic_nobf_sumset_extractor_lower_bound {ε c₁ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hc₁ : 0 < c₁) :
    ∃ (c₂ : ℝ) (N₀ : ℕ), 0 < c₂ ∧
      ∀ n ≥ N₀,
        ∃ X : PMF (BitString n),
          (∃ k, IsBinaryPolyNOBFSource 2 k X ∧
            (n : ℝ) - c₂ * (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ)) ≤ (k : ℝ)) ∧
          ∀ Y : PMF (BitString n),
            IsConvexCombination (SumsetSources n (c₁ * Real.logb 2 (n : ℝ))) Y →
            1 - ε ≤ dist X Y := by
  obtain ⟨c_nobf, hc_nobf_pos, hnobf_gen⟩ := prop_quadratic_nobf_no_sumset_general
  obtain ⟨c_wc, hc_wc_pos, hwc_gen⟩ := lem_worst_case_average_case_sumset hε0 hε1
  -- Choose `c₂ := 4 * c_nobf` and pick `N₀` so that:
  -- (1) `c₁ * log₂ n ≥ 2` and `log₂ (log₂ n) ≥ 2 * (c₂ + 2 + log₂ (2 * c_wc / c₁) + 2)`,
  -- (2) `2 ≤ c₂ * n / log₂ (log₂ n) ≤ n / 4`.
  let c₂ : ℝ := 4 * c_nobf
  have hc₂_pos : 0 < c₂ := by positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let B₀ : ℝ := max 4 (max (4 * c₂ + 4) (2 * |Real.logb 2 (2 * c_wc / c₁)| + 4))
  let M : ℕ := max 4 (max (Nat.ceil (2 / c₁)) (Nat.ceil ((2 : ℝ) ^ B₀)))
  let K : ℕ := Nat.ceil (((2 / Real.log 2) * (2 / c₂)) ^ 2) + 1
  let N₀ : ℕ := max (2 ^ M) K
  refine ⟨c₂, N₀, hc₂_pos, fun n hn ↦ ?_⟩
  have hn4 : 4 ≤ n := by
    have hM4 : 4 ≤ M := le_max_left _ _
    have : 4 ≤ 2 ^ M := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ M := Nat.pow_le_pow_right two_pos (by omega)
    exact this.trans ((le_max_left _ _).trans hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_ge_M : (M : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have h1 : (2 : ℝ) ^ M ≤ (n : ℝ) := by exact_mod_cast (le_max_left _ _).trans hn
    rw [← Real.logb_two_pow M]
    exact Real.logb_le_logb_of_le (by norm_num) (by positivity) h1
  have hlog_pos : 0 < Real.logb 2 (n : ℝ) := by
    have : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_left 4 _
    linarith
  have hloglog_ge_B₀ : B₀ ≤ Real.logb 2 (Real.logb 2 (n : ℝ)) := by
    have h2B : (2 : ℝ) ^ B₀ ≤ Real.logb 2 (n : ℝ) := by
      have hceil : (2 : ℝ) ^ B₀ ≤ (M : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans (le_max_right 4 _))
      linarith
    calc B₀ = Real.logb 2 ((2 : ℝ) ^ B₀) := (Real.logb_rpow (by norm_num) (by norm_num)).symm
      _ ≤ Real.logb 2 (Real.logb 2 (n : ℝ)) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) h2B
  have hB₀_ge4 : 4 ≤ B₀ := le_max_left _ _
  have hloglog_pos : 0 < Real.logb 2 (Real.logb 2 (n : ℝ)) := by linarith
  have hc1_log_ge2 : 2 ≤ c₁ * Real.logb 2 (n : ℝ) := by
    have h1 : 2 / c₁ ≤ (M : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans (le_max_right 4 _))
    have h2 : 2 / c₁ ≤ Real.logb 2 (n : ℝ) := h1.trans hlog_ge_M
    have h3 := (div_le_iff₀ hc₁).mp h2
    linarith
  set tReal : ℝ := c₂ * (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ))
  have htReal_le : tReal ≤ (n : ℝ) / 4 := by
    have h1 : 4 * c₂ + 4 ≤ B₀ := (le_max_left _ _).trans (le_max_right 4 _)
    dsimp only [tReal]
    rw [div_le_iff₀ hloglog_pos]
    nlinarith
  have htReal_ge2 : 2 ≤ tReal := by
    -- Since `log₂ (log₂ n) ≤ log₂ n ≤ (c₂ / 2) * n`:
    have hloglog_le_log : Real.logb 2 (Real.logb 2 (n : ℝ)) ≤ Real.logb 2 (n : ℝ) := by
      have hM4 : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_left 4 _
      have hy1 : 1 ≤ Real.logb 2 (n : ℝ) := by linarith
      set m : ℕ := Nat.floor (Real.logb 2 (n : ℝ))
      have hm_le : (m : ℝ) ≤ Real.logb 2 (n : ℝ) := Nat.floor_le (by linarith)
      have hlt_m1 : Real.logb 2 (n : ℝ) ≤ (m + 1 : ℕ) := by
        have := (Nat.lt_floor_add_one (Real.logb 2 (n : ℝ))).le
        push_cast; exact this
      have hm1_le_pow : (m + 1 : ℕ) ≤ 2 ^ m := Nat.succ_le_of_lt Nat.lt_two_pow_self
      have hy_le_2y : Real.logb 2 (n : ℝ) ≤ (2 : ℝ) ^ Real.logb 2 (n : ℝ) := by
        calc Real.logb 2 (n : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := hlt_m1
          _ ≤ ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast hm1_le_pow
          _ = (2 : ℝ) ^ (m : ℝ) := by rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
          _ ≤ (2 : ℝ) ^ Real.logb 2 (n : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hm_le
      calc Real.logb 2 (Real.logb 2 (n : ℝ))
          ≤ Real.logb 2 ((2 : ℝ) ^ Real.logb 2 (n : ℝ)) :=
            Real.logb_le_logb_of_le (by norm_num) hlog_pos hy_le_2y
        _ = Real.logb 2 (n : ℝ) := Real.logb_rpow (by norm_num) (by norm_num)
    have hlog_le_cn : Real.logb 2 (n : ℝ) ≤ (c₂ / 2) * (n : ℝ) := by
      have hlog_le : Real.log (n : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 2) := by
        have h1 : Real.log ((n : ℝ) ^ ((1 : ℝ) / 2)) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
          linarith [Real.log_le_sub_one_of_pos (show 0 < (n : ℝ) ^ ((1 : ℝ) / 2) by positivity)]
        rw [Real.log_rpow hn_pos] at h1; linarith
      have hlogb_le : Real.logb 2 (n : ℝ) ≤ (2 / Real.log 2) * (n : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [Real.logb, div_le_iff₀ hlog2_pos]
        calc Real.log (n : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 2) := hlog_le
          _ = (2 / Real.log 2) * (n : ℝ) ^ ((1 : ℝ) / 2) * Real.log 2 := by field_simp
      have hC_le : (2 / Real.log 2) * (2 / c₂) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
        have hnK : ((2 / Real.log 2) * (2 / c₂)) ^ 2 ≤ (n : ℝ) := by
          have hK1 : ((2 / Real.log 2) * (2 / c₂)) ^ 2 ≤ (K : ℝ) := by
            have : ((2 / Real.log 2) * (2 / c₂)) ^ 2 ≤
                (Nat.ceil (((2 / Real.log 2) * (2 / c₂)) ^ 2) : ℝ) := Nat.le_ceil _
            have hK_eq : (K : ℝ) = (Nat.ceil (((2 / Real.log 2) * (2 / c₂)) ^ 2) : ℝ) + 1 := by
              dsimp only [K]; push_cast; rfl
            linarith
          exact hK1.trans (by exact_mod_cast (le_max_right _ _).trans hn)
        have hsq : (((2 / Real.log 2) * (2 / c₂)) ^ 2) ^ ((1 : ℝ) / 2) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow (by positivity) hnK (by norm_num)
        rwa [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity), Nat.cast_ofNat,
          show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one] at hsq
      have hhalf_sq : (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) = (n : ℝ) := by
        rw [← Real.rpow_add hn_pos, show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num, Real.rpow_one]
      have hmul := mul_le_mul_of_nonneg_right hC_le
        (show 0 ≤ (c₂ / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) by positivity)
      calc Real.logb 2 (n : ℝ) ≤ (2 / Real.log 2) * (n : ℝ) ^ ((1 : ℝ) / 2) := hlogb_le
        _ = (2 / Real.log 2) * (2 / c₂) * ((c₂ / 2) * (n : ℝ) ^ ((1 : ℝ) / 2)) := by field_simp
        _ ≤ (n : ℝ) ^ ((1 : ℝ) / 2) * ((c₂ / 2) * (n : ℝ) ^ ((1 : ℝ) / 2)) := hmul
        _ = (c₂ / 2) * ((n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2)) := by ring
        _ = (c₂ / 2) * (n : ℝ) := by rw [hhalf_sq]
    dsimp only [tReal]
    rw [le_div_iff₀ hloglog_pos]
    linarith
  set t : ℕ := Nat.floor tReal
  have ht_pos : 0 < t := Nat.floor_pos.mpr (by linarith)
  have ht_le_real : (t : ℝ) ≤ tReal := Nat.floor_le (by positivity)
  have ht_ge_half : tReal / 2 ≤ (t : ℝ) := by
    have hlt := Nat.lt_floor_add_one tReal; linarith
  have h4t : 4 * t ≤ n := by
    have : ((4 * t : ℕ) : ℝ) ≤ (n : ℝ) := by push_cast; linarith
    exact_mod_cast this
  obtain ⟨k, hkt⟩ : ∃ k : ℕ, k + t = n := ⟨n - t, Nat.sub_add_cancel (by omega)⟩
  have htk : t < k := by omega
  obtain ⟨X, hnobf, -, hno⟩ := nobf_no_sumset_cast hkt (hnobf_gen ht_pos htk)
  refine ⟨X, ⟨k, hnobf, ?_⟩, fun Y hY ↦ ?_⟩
  · have hcast : (n : ℝ) - (t : ℝ) = (k : ℝ) := by
      have : (k : ℝ) + (t : ℝ) = (n : ℝ) := by exact_mod_cast hkt
      linarith
    linarith [ht_le_real]
  · -- Use integer `k₀ := Nat.floor (c₁ * log₂ n) ≥ (c₁ / 2) * log₂ n`.
    let k₀ : ℕ := Nat.floor (c₁ * Real.logb 2 (n : ℝ))
    have hk₀_le : (k₀ : ℝ) ≤ c₁ * Real.logb 2 (n : ℝ) := Nat.floor_le (by positivity)
    have hk₀_ge : (c₁ / 2) * Real.logb 2 (n : ℝ) ≤ (k₀ : ℝ) := by
      have hlt := Nat.lt_floor_add_one (c₁ * Real.logb 2 (n : ℝ))
      linarith
    have hY' : IsConvexCombination (SumsetSources n (k₀ : ℝ)) Y := by
      obtain ⟨ι, hfin, μ, Z, hZ, rfl⟩ := hY
      refine ⟨ι, hfin, μ, Z, fun i hi ↦ ?_, rfl⟩
      obtain ⟨A, B, hA, hB, hEq⟩ := hZ i hi
      exact ⟨A, B, hk₀_le.trans hA, hk₀_le.trans hB, hEq⟩
    refine lem_convex_comb_far X (fun R S hR hS hR_ent hS_ent ↦ ?_) hY'
    -- Choose `t' := c_nobf * n / t`, so `t' ≤ (1 / 2) * log₂ (log₂ n)`,
    -- hence `c_wc * 2 ^ t' ≤ (c₁ / 2) * log₂ n ≤ k₀`!
    let t' : ℝ := c_nobf * (n : ℝ) / (t : ℝ)
    have ht'_nonneg : 0 ≤ t' := by positivity
    have ht'_le_half : t' ≤ Real.logb 2 (Real.logb 2 (n : ℝ)) / 2 := by
      have h1 : tReal / 2 = 2 * c_nobf * (n : ℝ) /
          Real.logb 2 (Real.logb 2 (n : ℝ)) := by
        dsimp only [tReal, c₂]; ring
      dsimp only [t']
      rw [div_le_div_iff₀ (by exact_mod_cast ht_pos) (by norm_num)]
      have h2 := (div_le_iff₀ hloglog_pos).mp (h1 ▸ ht_ge_half)
      linarith
    have hc_wc_le : c_wc * (2 : ℝ) ^ t' ≤ (k₀ : ℝ) := by
      have hB_log : 2 * |Real.logb 2 (2 * c_wc / c₁)| + 4 ≤ B₀ :=
        (le_max_right _ _).trans (le_max_right 4 _)
      have hlog_bound : t' + Real.logb 2 (2 * c_wc / c₁) ≤
          Real.logb 2 (Real.logb 2 (n : ℝ)) := by
        have habs := le_abs_self (Real.logb 2 (2 * c_wc / c₁))
        linarith
      have hpow : (2 : ℝ) ^ (t' + Real.logb 2 (2 * c_wc / c₁)) ≤
          Real.logb 2 (n : ℝ) := by
        calc (2 : ℝ) ^ (t' + Real.logb 2 (2 * c_wc / c₁))
            ≤ (2 : ℝ) ^ Real.logb 2 (Real.logb 2 (n : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog_bound
          _ = Real.logb 2 (n : ℝ) := Real.rpow_logb two_pos (by norm_num) hlog_pos
      rw [Real.rpow_add two_pos, Real.rpow_logb two_pos (by norm_num) (by positivity)] at hpow
      have hmul : c_wc * (2 : ℝ) ^ t' ≤ (c₁ / 2) * Real.logb 2 (n : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left hpow (show 0 ≤ c₁ / 2 by positivity)
        have h2 : c₁ / 2 * ((2 : ℝ) ^ t' * (2 * c_wc / c₁)) = c_wc * (2 : ℝ) ^ t' := by
          field_simp
        rwa [h2] at h1
      exact hmul.trans hk₀_ge
    exact hwc_gen ht'_nonneg X hno R S hR hS (hc_wc_le.trans hR_ent) (hc_wc_le.trans hS_ent)

end Papers.arxiv_2309_11019
