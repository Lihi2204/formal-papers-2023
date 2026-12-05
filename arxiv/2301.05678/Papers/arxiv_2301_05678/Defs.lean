module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachel Kirsch, JD Nir, "A Localized
   Approach to Generalized Turán Problems", arXiv:2301.05678 (v2),
   https://arxiv.org/abs/2301.05678v2, DOI: https://doi.org/10.37236/12132. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.CliqueJoin
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.RingTheory.Binomial
public import Mathlib.Topology.Algebra.Ring.Real

import PaperLib.Combinatorics.ExtremalGraphTheory.EdgeGeneralizedTuran
import PaperLib.Combinatorics.ExtremalGraphTheory.ZykovSymmetrization
import PaperLib.Combinatorics.SetFamily.LovaszShadow
import Mathlib.Data.Fintype.Perm
import TauCeti.Combinatorics.SimpleGraph.Counting

/-!
# Preliminaries for Localized Generalized Turán Problems

Shared preliminary definitions, truncated generalized binomial coefficient properties, Lovász's
edge-to-clique bound, and disjoint-clique-union component characterizations for Kirsch and Nir's
localized approach to generalized Turán and generalized edge Turán problems
(`arXiv:2301.05678v2`), proved under standard Lean axioms.

## Main declarations

* Truncated generalized binomial coefficients: `genChoose`, `genChoose_natCast`,
  `strictMonoOn_genChoose`, `monotone_genChoose`, `continuous_genChoose`,
  `existsUnique_genChoose_eq`, `genChoose_mul_genChoose_sub`, `two_pow_mul_genChoose_le`,
  `two_pow_mul_genChoose_lt`, `not_forall_two_pow_mul_genChoose_le_zero`.
* Lovász edge-to-clique bound: `le_card_verts_of_card_edgeFinset_eq_genChoose`,
  `copyCount_top_le_genChoose`.
* Disjoint clique union component characterizations: `nonempty_iso_cliqueUnion_iff`,
  `nonempty_iso_cliqueUnion_const_iff`, `nonempty_iso_cliqueUnion_sum_bot_iff`,
  `nonempty_iso_cliqueUnion_const_sum_bot_iff`.

## Source correspondence

From `version2.tex`:
* §2.1 Notation (lines 160–176): `nonempty_iso_cliqueUnion_iff`,
  `nonempty_iso_cliqueUnion_const_iff`, `nonempty_iso_cliqueUnion_sum_bot_iff`,
  `nonempty_iso_cliqueUnion_const_sum_bot_iff`.
* §2.2 Generalized binomial coefficients (lines 179–205): `genChoose`, `obs:falling_fact`
  (Observation 2.1: `two_pow_mul_genChoose_le`, `two_pow_mul_genChoose_lt`), `lem:LKKgraph`
  (Observation 2.2: `le_card_verts_of_card_edgeFinset_eq_genChoose`), and `thm:LKKgraph`
  (Theorem 2.3: `copyCount_top_le_genChoose`).

## Formalization Notes

None. In `obs:falling_fact` (lines 181–185), the source follows the convention
$\mathbb{N} = \mathbb{Z}_{\ge 1}$; in Lean's `0`-indexed `ℕ`, the boundary guard `1 ≤ n` is sharp,
as witnessed by `not_forall_two_pow_mul_genChoose_le_zero` at `n = 0` and `x = -3 / 4`.
-/

public section

namespace Papers.arxiv_2301_05678

open Finset SimpleGraph
open scoped FinsetFamily

/-! ### 1. Truncated Generalized Binomial Coefficients -/

/-- The truncated generalized binomial coefficient $\binom{x}{k}$ for $x \in \mathbb{R}$ and
$k \in \mathbb{N}$: equal to the falling-factorial polynomial `Ring.choose x k` when
$x \ge k - 1$, and `0` when $x < k - 1$. -/
noncomputable def genChoose (x : ℝ) (k : ℕ) : ℝ :=
  if (k : ℝ) - 1 ≤ x then Ring.choose x k else 0

/-- Definitional unfolding of `genChoose`. -/
theorem genChoose_def (x : ℝ) (k : ℕ) :
    genChoose x k = if (k : ℝ) - 1 ≤ x then Ring.choose x k else 0 := by rfl

/-- On `[k - 1, ∞)`, `genChoose x k` agrees with `Ring.choose x k`. -/
theorem genChoose_of_le {x : ℝ} {k : ℕ} (hx : (k : ℝ) - 1 ≤ x) :
    genChoose x k = Ring.choose x k := by
  rw [genChoose_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

/-- Below `k - 1`, `genChoose x k` vanishes. -/
theorem genChoose_of_lt {x : ℝ} {k : ℕ} (hx : x < (k : ℝ) - 1) :
    genChoose x k = 0 := by
  rw [genChoose_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hx)

private lemma natCast_sub_one_eq {k : ℕ} (hk : 1 ≤ k) :
    ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]

/-- At the threshold `x = k - 1` (`1 ≤ k`), `genChoose (k - 1) k = 0`. -/
theorem genChoose_self_sub_one {k : ℕ} (hk : 1 ≤ k) : genChoose ((k : ℝ) - 1) k = 0 := by
  rw [genChoose_of_le le_rfl, ← natCast_sub_one_eq hk, Ring.choose_real_self_sub_one hk]

/-- For `x ≥ -1`, `genChoose x 0 = 1`. -/
theorem genChoose_zero_right_of_neg_one_le {x : ℝ} (hx : -1 ≤ x) : genChoose x 0 = 1 := by
  rw [genChoose_of_le (by simpa using hx), Ring.choose_zero_right]

/-- For `0 ≤ x`, `genChoose x 1 = x`. -/
theorem genChoose_one_right_of_nonneg {x : ℝ} (hx : 0 ≤ x) : genChoose x 1 = x := by
  rw [genChoose_of_le (by simpa using hx), Ring.choose_one_right]

/-- On natural numbers, `genChoose (n : ℝ) k` agrees with `(n.choose k : ℝ)`. -/
@[simp, grind =]
theorem genChoose_natCast (n k : ℕ) : genChoose (n : ℝ) k = (n.choose k : ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [genChoose_zero_right_of_neg_one_le (by linarith [Nat.cast_nonneg (α := ℝ) n]),
      Nat.choose_zero_right, Nat.cast_one]
  · by_cases hnk : (k : ℝ) - 1 ≤ (n : ℝ)
    · rw [genChoose_of_le hnk, Ring.choose_natCast]
    · push Not at hnk
      rw [genChoose_of_lt hnk, Nat.choose_eq_zero_of_lt (by exact_mod_cast (by linarith :
        (n : ℝ) < (k : ℝ))), Nat.cast_zero]

/-- `genChoose x k` is nonnegative for all `x : ℝ` and `k : ℕ`. -/
theorem genChoose_nonneg (x : ℝ) (k : ℕ) : 0 ≤ genChoose x k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · by_cases hx : ((0 : ℕ) : ℝ) - 1 ≤ x
    · rw [genChoose_of_le hx, Ring.choose_zero_right]; positivity
    · rw [genChoose_of_lt (lt_of_not_ge hx)]
  · by_cases hx : (k : ℝ) - 1 ≤ x
    · rw [genChoose_of_le hx]
      exact Ring.choose_real_nonneg_of_sub_one_le ((natCast_sub_one_eq hk).trans_le hx)
    · rw [genChoose_of_lt (lt_of_not_ge hx)]

/-- For `1 ≤ k`, `genChoose x k` is strictly positive if and only if `k - 1 < x`. -/
theorem genChoose_pos_iff {x : ℝ} {k : ℕ} (hk : 1 ≤ k) :
    0 < genChoose x k ↔ (k : ℝ) - 1 < x := by
  refine ⟨fun hpos ↦ ?_, fun hlt ↦ ?_⟩
  · by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · rw [genChoose_self_sub_one hk] at hpos; exact lt_irrefl 0 hpos
    · rw [genChoose_of_lt hlt] at hpos; exact lt_irrefl 0 hpos
  · rw [genChoose_of_le hlt.le]
    exact Ring.choose_real_pos_of_sub_one_lt hk ((natCast_sub_one_eq hk).trans_lt hlt)

/-- For `1 ≤ k`, `genChoose x k = 0` if and only if `x ≤ k - 1`. -/
theorem genChoose_eq_zero_iff_le {x : ℝ} {k : ℕ} (hk : 1 ≤ k) :
    genChoose x k = 0 ↔ x ≤ (k : ℝ) - 1 := by
  refine ⟨fun h0 ↦ ?_, fun hle ↦ ?_⟩
  · by_contra hlt; push Not at hlt; exact ((genChoose_pos_iff hk).mpr hlt).ne' h0
  · rcases eq_or_lt_of_le hle with rfl | hlt
    · exact genChoose_self_sub_one hk
    · exact genChoose_of_lt hlt

/-- For `1 ≤ k`, `x ↦ genChoose x k` is strictly increasing on `[k - 1, ∞)`. -/
theorem strictMonoOn_genChoose {k : ℕ} (hk : 1 ≤ k) :
    StrictMonoOn (fun x ↦ genChoose x k) (Set.Ici ((k : ℝ) - 1)) := by
  intro a ha b hb hab; dsimp only; rw [Set.mem_Ici] at ha hb
  rw [genChoose_of_le ha, genChoose_of_le hb]
  exact Ring.strictMonoOn_choose_real hk
    (Set.mem_Ici.mpr ((natCast_sub_one_eq hk).trans_le ha))
    (Set.mem_Ici.mpr ((natCast_sub_one_eq hk).trans_le hb)) hab

/-- `x ↦ genChoose x k` is monotone on all of `ℝ` for every `k : ℕ`. -/
theorem monotone_genChoose (k : ℕ) : Monotone (fun x ↦ genChoose x k) := by
  intro a b hab; dsimp only
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · by_cases ha : ((0 : ℕ) : ℝ) - 1 ≤ a
    · rw [genChoose_of_le ha, genChoose_of_le (ha.trans hab), Ring.choose_zero_right,
        Ring.choose_zero_right]
    · rw [genChoose_of_lt (lt_of_not_ge ha)]; exact genChoose_nonneg b 0
  · by_cases ha : (k : ℝ) - 1 ≤ a
    · exact (strictMonoOn_genChoose hk).monotoneOn
        (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr (ha.trans hab)) hab
    · rw [genChoose_of_lt (lt_of_not_ge ha)]; exact genChoose_nonneg b k

/-- Order-reflection on `[k - 1, ∞)` (`1 ≤ k`): `genChoose x k ≤ genChoose y k ↔ x ≤ y`. -/
theorem genChoose_le_genChoose_iff {x y : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hx : (k : ℝ) - 1 ≤ x) (hy : (k : ℝ) - 1 ≤ y) :
    genChoose x k ≤ genChoose y k ↔ x ≤ y :=
  (strictMonoOn_genChoose hk).le_iff_le (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr hy)

/-- Injectivity on `[k - 1, ∞)` (`1 ≤ k`): `genChoose x k = genChoose y k ↔ x = y`. -/
theorem genChoose_eq_genChoose_iff {x y : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hx : (k : ℝ) - 1 ≤ x) (hy : (k : ℝ) - 1 ≤ y) :
    genChoose x k = genChoose y k ↔ x = y :=
  (strictMonoOn_genChoose hk).injOn.eq_iff (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr hy)

/-- For `1 ≤ k`, `x ↦ genChoose x k` is continuous on `ℝ`. -/
theorem continuous_genChoose {k : ℕ} (hk : 1 ≤ k) : Continuous (fun x ↦ genChoose x k) := by
  have heq : (fun x ↦ genChoose x k) =
      fun x ↦ if x ≤ (k : ℝ) - 1 then (0 : ℝ) else Ring.choose x k := by
    ext x
    split_ifs with hx
    · exact (genChoose_eq_zero_iff_le hk).mpr hx
    · push Not at hx; exact genChoose_of_le hx.le
  rw [heq]
  refine Continuous.if_le continuous_const (Ring.continuous_choose_real k)
    continuous_id continuous_const fun x hx ↦ ?_
  rw [hx, ← natCast_sub_one_eq hk, Ring.choose_real_self_sub_one hk]

/-- For `1 ≤ k` and every `y ≥ 0`, there exists a unique `x ≥ k - 1` with `genChoose x k = y`. -/
theorem existsUnique_genChoose_eq {k : ℕ} (hk : 1 ≤ k) {y : ℝ} (hy : 0 ≤ y) :
    ∃! x : ℝ, (k : ℝ) - 1 ≤ x ∧ genChoose x k = y := by
  obtain ⟨x, hx, hxy⟩ := Ring.exists_choose_real_eq hk hy
  have hx' : (k : ℝ) - 1 ≤ x := (natCast_sub_one_eq hk).symm.trans_le hx
  refine ⟨x, ⟨hx', (genChoose_of_le hx').trans hxy⟩, fun z ⟨hz, hzy⟩ ↦
    (genChoose_eq_genChoose_iff hk hz hx').mp (hzy.trans ((genChoose_of_le hx').trans hxy).symm)⟩

/-- Subset-absorption identity for truncated generalized binomial coefficients: for `i ≤ t` and
all `x : ℝ`, `genChoose x i * genChoose (x - i) (t - i) = t.choose i * genChoose x t`. -/
theorem genChoose_mul_genChoose_sub (x : ℝ) {i t : ℕ} (hit : i ≤ t) :
    genChoose x i * genChoose (x - (i : ℝ)) (t - i) = (t.choose i : ℝ) * genChoose x t := by
  by_cases hxt : (t : ℝ) - 1 ≤ x
  · have hxi : (i : ℝ) - 1 ≤ x := by have := Nat.cast_le (α := ℝ).mpr hit; linarith
    have hxti : ((t - i : ℕ) : ℝ) - 1 ≤ x - (i : ℝ) := by rw [Nat.cast_sub hit]; linarith
    rw [genChoose_of_le hxi, genChoose_of_le hxti, genChoose_of_le hxt,
      Ring.choose_real_eq_prod, Ring.choose_real_eq_prod, Ring.choose_real_eq_prod]
    have hsplit : ∏ j ∈ range t, (x - (j : ℝ)) =
        (∏ j ∈ range i, (x - (j : ℝ))) * ∏ j ∈ range (t - i), (x - (i : ℝ) - (j : ℝ)) := by
      conv_lhs => rw [(Nat.add_sub_of_le hit).symm, prod_range_add]
      exact congrArg _ (prod_congr rfl fun j _ ↦ by push_cast; ring)
    have hfac : (t.factorial : ℝ) =
        (t.choose i : ℝ) * ((i.factorial : ℝ) * ((t - i).factorial : ℝ)) := by
      have hcast : ((t.choose i * i.factorial * (t - i).factorial : ℕ) : ℝ) = (t.factorial : ℝ) :=
        by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hit
      push_cast at hcast; linarith
    have hprod_ne : (i.factorial : ℝ) * ((t - i).factorial : ℝ) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr i.factorial_ne_zero)
        (Nat.cast_ne_zero.mpr (t - i).factorial_ne_zero)
    have hch : (t.choose i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hit).ne'
    rw [hsplit, div_mul_div_comm, mul_div_left_comm (t.choose i : ℝ), hfac]; field_simp
  · push Not at hxt; rw [genChoose_of_lt hxt, mul_zero]
    by_cases hxi : x < (i : ℝ) - 1
    · rw [genChoose_of_lt hxi, zero_mul]
    · push Not at hxi
      have hxti : x - (i : ℝ) < ((t - i : ℕ) : ℝ) - 1 := by rw [Nat.cast_sub hit]; linarith
      rw [genChoose_of_lt hxti, mul_zero]

private lemma two_pow_mul_prod_choose (x : ℝ) (n : ℕ) :
    (2 : ℝ) ^ n * ∏ i ∈ range n, (x - (i : ℝ)) = ∏ i ∈ range n, (2 * x - 2 * (i : ℝ)) := by
  have h2 : (2 : ℝ) ^ n = ∏ _i ∈ range n, (2 : ℝ) := by rw [prod_const, card_range]
  rw [h2, ← prod_mul_distrib]; exact prod_congr rfl fun _ _ ↦ by ring

/-- Doubling inequality for truncated generalized binomial coefficients (`1 ≤ n`):
`2 ^ n * genChoose x n ≤ genChoose (2 * x) n`. -/
theorem two_pow_mul_genChoose_le {x : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) ^ n * genChoose x n ≤ genChoose (2 * x) n := by
  by_cases hx : x ≤ (n : ℝ) - 1
  · rw [(genChoose_eq_zero_iff_le hn).mpr hx, mul_zero]; exact genChoose_nonneg (2 * x) n
  · push Not at hx
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [genChoose_of_le hx.le, genChoose_of_le (by linarith), Ring.choose_real_eq_prod,
      Ring.choose_real_eq_prod, ← mul_div_assoc, two_pow_mul_prod_choose]
    refine div_le_div_of_nonneg_right (prod_le_prod₀ (fun i hi ↦ ?_) fun i _ ↦ ?_)
      (Nat.cast_nonneg _)
    · have hi' : (i : ℝ) ≤ (n : ℝ) - 1 := by
        rw [← natCast_sub_one_eq hn]
        exact_mod_cast (by have := mem_range.mp hi; omega : i ≤ n - 1)
      linarith
    · linarith [Nat.cast_nonneg (α := ℝ) i]

/-- Strict doubling inequality for truncated generalized binomial coefficients: when `2 ≤ n` and
`(n : ℝ) < 2 * x + 1`, `2 ^ n * genChoose x n < genChoose (2 * x) n`. -/
theorem two_pow_mul_genChoose_lt {x : ℝ} {n : ℕ} (hn : 2 ≤ n) (hx : (n : ℝ) < 2 * x + 1) :
    (2 : ℝ) ^ n * genChoose x n < genChoose (2 * x) n := by
  have hn1 : 1 ≤ n := by omega
  by_cases hle : x ≤ (n : ℝ) - 1
  · rw [(genChoose_eq_zero_iff_le hn1).mpr hle, mul_zero]
    exact (genChoose_pos_iff hn1).mpr (by linarith)
  · push Not at hle
    rw [genChoose_of_le hle.le, genChoose_of_le (by linarith), Ring.choose_real_eq_prod,
      Ring.choose_real_eq_prod, ← mul_div_assoc, two_pow_mul_prod_choose]
    refine div_lt_div_of_pos_right ?_ (Nat.cast_pos.mpr n.factorial_pos)
    have hmem1 : 1 ∈ range n := mem_range.mpr hn
    rw [← mul_prod_erase (range n) (fun i ↦ 2 * x - 2 * (i : ℝ)) hmem1,
      ← mul_prod_erase (range n) (fun i ↦ 2 * x - (i : ℝ)) hmem1]
    have hpos_i : ∀ i ∈ range n, 0 < 2 * x - 2 * (i : ℝ) := fun i hi ↦ by
      have hi' : (i : ℝ) ≤ (n : ℝ) - 1 := by
        rw [← natCast_sub_one_eq hn1]
        exact_mod_cast (by have := mem_range.mp hi; omega : i ≤ n - 1)
      linarith
    have hrest_pos : 0 < ∏ i ∈ (range n).erase 1, (2 * x - (i : ℝ)) :=
      prod_pos fun i hi ↦ (hpos_i i (mem_of_mem_erase hi)).trans_le
        (by linarith [Nat.cast_nonneg (α := ℝ) i])
    have hrest_le : ∏ i ∈ (range n).erase 1, (2 * x - 2 * (i : ℝ)) ≤
        ∏ i ∈ (range n).erase 1, (2 * x - (i : ℝ)) :=
      prod_le_prod₀ (fun i hi ↦ (hpos_i i (mem_of_mem_erase hi)).le)
        fun i _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) i]
    exact (mul_le_mul_of_nonneg_left hrest_le (hpos_i 1 hmem1).le).trans_lt
      (mul_lt_mul_of_pos_right (by push_cast; linarith) hrest_pos)

/-- Sharpness of the `1 ≤ n` guard in `two_pow_mul_genChoose_le`: at `n = 0` and `x = -3 / 4`,
`(2 : ℝ) ^ 0 * genChoose (-3 / 4) 0 = 1 > 0 = genChoose (2 * (-3 / 4)) 0`. -/
theorem not_forall_two_pow_mul_genChoose_le_zero :
    ¬ ∀ x : ℝ, (2 : ℝ) ^ 0 * genChoose x 0 ≤ genChoose (2 * x) 0 := by
  intro h
  have hspec := h (-3 / 4)
  rw [pow_zero, one_mul, genChoose_zero_right_of_neg_one_le (by norm_num),
    genChoose_of_lt (by norm_num)] at hspec
  linarith

/-! ### 2. Graph Clique Copy Counts and Lovász Edge-to-Clique Bound -/

private lemma exists_superset_of_mem_shadow_iterate {V : Type*} [DecidableEq V] :
    ∀ (k : ℕ) {𝒢 : Finset (Finset V)} {B : Finset V},
      B ∈ (∂^[k] 𝒢) → ∃ S ∈ 𝒢, B ⊆ S
  | 0, _, B, hB => ⟨B, hB, Subset.rfl⟩
  | k + 1, _, _, hB => by
    rw [Function.iterate_succ_apply'] at hB
    obtain ⟨C, hC, a, _, rfl⟩ := mem_shadow_iff.mp hB
    obtain ⟨S, hS, hCS⟩ := exists_superset_of_mem_shadow_iterate k hC
    exact ⟨S, hS, (erase_subset a C).trans hCS⟩

section CliqueCopyCount

variable {V : Type*}

/-- If a finite graph `G` has at least one edge and `#G.edgeFinset = genChoose x 2` with `2 ≤ x`,
then `x ≤ Fintype.card V`. -/
theorem le_card_verts_of_card_edgeFinset_eq_genChoose [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {x : ℝ} (he : 1 ≤ #G.edgeFinset) (hx : 2 ≤ x)
    (hm : (#G.edgeFinset : ℝ) = genChoose x 2) :
    x ≤ (Fintype.card V : ℝ) := by
  have hle_choose : #G.edgeFinset ≤ (Fintype.card V).choose 2 :=
    G.card_edgeFinset_le_card_choose_two
  have hn2 : 2 ≤ Fintype.card V := by
    by_contra hlt
    have h0 : (Fintype.card V).choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
    omega
  have hgen_le : genChoose x 2 ≤ genChoose (Fintype.card V : ℝ) 2 := by
    rw [← hm, genChoose_natCast]; exact_mod_cast hle_choose
  have hn1 : ((2 : ℕ) : ℝ) - 1 ≤ (Fintype.card V : ℝ) := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn2
    push_cast; linarith
  exact (genChoose_le_genChoose_iff (by omega : 1 ≤ 2) (by push_cast; linarith) hn1).mp hgen_le

/-- **Lovász Kruskal–Katona Clique Bound for Graphs**: for `2 ≤ t`, any finite simple graph `G`,
and any real number `1 ≤ x` with `(#G.edgeFinset : ℝ) = genChoose x 2`,
`(G.copyCount (⊤ : SimpleGraph (Fin t)) : ℝ) ≤ genChoose x t`. -/
theorem copyCount_top_le_genChoose [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {t : ℕ} {x : ℝ} (ht : 2 ≤ t) (hx : 1 ≤ x)
    (hm : (#G.edgeFinset : ℝ) = genChoose x 2) :
    (G.copyCount (⊤ : SimpleGraph (Fin t)) : ℝ) ≤ genChoose x t := by
  classical
  rw [copyCount_top_eq_card_cliqueFinset]
  by_cases hne : (G.cliqueFinset t).Nonempty
  · have ht1 : 1 ≤ t := by omega
    have hsized : (G.cliqueFinset t : Set (Finset V)).Sized t :=
      fun _ hS ↦ (G.mem_cliqueFinset_iff.mp hS).card_eq
    obtain ⟨y, hy_ge, hy_eq⟩ := Ring.exists_choose_real_eq ht1
      (Nat.cast_nonneg #(G.cliqueFinset t))
    have ht_le_y : (t : ℝ) ≤ y := by
      have h1 : Ring.choose (t : ℝ) t ≤ Ring.choose y t := by
        rw [Ring.choose_natCast, Nat.choose_self, Nat.cast_one, hy_eq]
        exact_mod_cast card_pos.mpr hne
      exact (Ring.strictMonoOn_choose_real ht1).le_iff_le
        (Set.mem_Ici.mpr (by exact_mod_cast Nat.sub_le t 1)) (Set.mem_Ici.mpr hy_ge) |>.mp h1
    have hshad_le : Ring.choose y 2 ≤ (#(∂^[t - 2] (G.cliqueFinset t)) : ℝ) := by
      have hstep := Finset.choose_sub_le_card_shadow_iterate (Nat.sub_le t 2) ht_le_y hsized
        hy_eq.le
      rwa [show t - (t - 2) = 2 by omega] at hstep
    have hshad_sub : ∂^[t - 2] (G.cliqueFinset t) ⊆ G.cliqueFinset 2 := fun e he ↦ by
      have hcard_e : #e = 2 := by
        have hsz := hsized.shadow_iterate (k := t - 2) he; omega
      obtain ⟨S, hS, heS⟩ := exists_superset_of_mem_shadow_iterate (t - 2) he
      exact G.mem_cliqueFinset_iff.mpr
        (G.isNClique_iff.mpr ⟨(G.mem_cliqueFinset_iff.mp hS).isClique.subset heS, hcard_e⟩)
    have hcard_cl2 : #(G.cliqueFinset 2) = #G.edgeFinset := by
      rw [← copyCount_top_eq_card_cliqueFinset, G.copyCount_top_fin_two]
    have hy_2_ge : ((2 : ℕ) : ℝ) - 1 ≤ y := by
      have : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      push_cast; linarith
    have hx_2_ge : ((2 : ℕ) : ℝ) - 1 ≤ x := by push_cast; linarith
    have hgen_le : genChoose y 2 ≤ genChoose x 2 := by
      rw [genChoose_of_le hy_2_ge, ← hm, ← hcard_cl2]
      exact hshad_le.trans (by exact_mod_cast card_le_card hshad_sub)
    have hyx : y ≤ x := (genChoose_le_genChoose_iff (by omega : 1 ≤ 2) hy_2_ge hx_2_ge).mp hgen_le
    rw [← hy_eq, ← genChoose_of_le (by linarith : (t : ℝ) - 1 ≤ y)]
    exact monotone_genChoose t hyx
  · rw [not_nonempty_iff_eq_empty.mp hne, card_empty, Nat.cast_zero]
    exact genChoose_nonneg x t

end CliqueCopyCount

/-! ### 3. Disjoint Clique Union (`cliqueUnion`) Component Characterizations -/

section CliqueUnionComponents

variable {V : Type*}

private lemma cliqueUnion_reachable_iff {ι : Type*} {ns : ι → ℕ} {u v : Σ i : ι, Fin (ns i)} :
    (cliqueUnion ns).Reachable u v ↔ u.1 = v.1 := by
  constructor
  · rintro ⟨p⟩; induction p with
    | nil => rfl
    | cons hadj _ ih => exact (cliqueUnion_adj.mp hadj).2.trans ih
  · intro h
    by_cases huv : u = v
    · subst huv; rfl
    · exact Adj.reachable (cliqueUnion_adj.mpr ⟨huv, h⟩)

private lemma sum_reachable_inl_iff {α β : Type*} {G₁ : SimpleGraph α} {G₂ : SimpleGraph β}
    {a : α} {y : α ⊕ β} :
    (G₁ ⊕g G₂).Reachable (.inl a) y ↔ ∃ b : α, y = .inl b ∧ G₁.Reachable a b := by
  constructor
  · rintro ⟨p⟩
    have haux : ∀ {x y : α ⊕ β} (q : (G₁ ⊕g G₂).Walk x y) (a₀ : α), x = .inl a₀ →
        ∃ b : α, y = .inl b ∧ G₁.Reachable a₀ b := by
      intro x y q; induction q with
      | nil => intro a₀ hx; subst hx; exact ⟨a₀, rfl, Reachable.rfl⟩
      | @cons _ z _ hadj _ ih =>
        intro a₀ hx; subst hx
        cases z with
        | inr _ => simp at hadj
        | inl a₁ =>
          obtain ⟨b, rfl, hreach⟩ := ih a₁ rfl
          exact ⟨b, rfl, (Adj.reachable (sum_adj_inl.mp hadj)).trans hreach⟩
    exact haux p a rfl
  · rintro ⟨b, rfl, ⟨p⟩⟩
    exact ⟨p.map { toFun := Sum.inl, map_rel' := fun h ↦ sum_adj_inl.mpr h }⟩

private lemma sum_reachable_inr_bot_iff {α β : Type*} {G₁ : SimpleGraph α}
    {b : β} {y : α ⊕ β} :
    (G₁ ⊕g (⊥ : SimpleGraph β)).Reachable (.inr b) y ↔ y = .inr b := by
  refine ⟨fun ⟨p⟩ ↦ ?_, fun h ↦ h ▸ Reachable.rfl⟩
  cases p with
  | nil => rfl
  | @cons _ z _ hadj _ => cases z <;> simp at hadj

private lemma iso_reachable_iff {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) {u v : V} : G.Reachable u v ↔ H.Reachable (φ u) (φ v) :=
  ⟨fun ⟨p⟩ ↦ ⟨p.map φ.toHom⟩,
    fun ⟨q⟩ ↦ ⟨(q.map φ.symm.toHom).copy (φ.symm_apply_apply u) (φ.symm_apply_apply v)⟩⟩

private lemma mem_supp_connectedComponentMk {G : SimpleGraph V} {u v : V} :
    v ∈ (G.connectedComponentMk u).supp ↔ G.Reachable u v := by
  rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
  exact ⟨Reachable.symm, Reachable.symm⟩

private lemma cliqueUnion_fiber_ncard {ι : Type*} (ns : ι → ℕ) (i : ι) :
    ({w : Σ j : ι, Fin (ns j) | w.1 = i} : Set (Σ j : ι, Fin (ns j))).ncard = ns i := by
  let f : Fin (ns i) → Σ j : ι, Fin (ns j) := fun x ↦ ⟨i, x⟩
  have hrange : Set.range f = {w : Σ j : ι, Fin (ns j) | w.1 = i} := by
    ext ⟨j, x⟩; simp only [Set.mem_range, Set.mem_ofPred_eq, f]
    exact ⟨fun ⟨_, h⟩ ↦ (congrArg Sigma.fst h).symm, fun h ↦ by subst h; exact ⟨x, rfl⟩⟩
  rw [← hrange, Set.ncard_range_of_injective fun _ _ h ↦ by simpa [f] using h, Nat.card_fin]

private noncomputable def isoCliqueUnionOfComponents [Finite V] (G : SimpleGraph V)
    (hcl : ∀ C : G.ConnectedComponent, G.IsClique C.supp) :
    Σ k : ℕ, Σ ns : Fin k → ℕ, PLift ((∀ i, ∃ C : G.ConnectedComponent, ns i = C.supp.ncard) ∧
      Nonempty (G ≃g cliqueUnion ns)) := by
  classical
  let _ := Fintype.ofFinite V
  have _ : Finite G.ConnectedComponent :=
    Finite.of_surjective G.connectedComponentMk fun C ↦ ConnectedComponent.ind (⟨·, rfl⟩) C
  let _ := Fintype.ofFinite G.ConnectedComponent
  let k := Fintype.card G.ConnectedComponent
  let eC : G.ConnectedComponent ≃ Fin k := Fintype.equivFin G.ConnectedComponent
  let ns : Fin k → ℕ := fun i ↦ (eC.symm i).supp.ncard
  let eS : ∀ C : G.ConnectedComponent, C.supp ≃ Fin (ns (eC C)) := fun C ↦
    Fintype.equivFinOfCardEq (by simp [ns, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq])
  let toSigma : V ≃ Σ C : G.ConnectedComponent, C.supp :=
    { toFun := fun v ↦ ⟨G.connectedComponentMk v, ⟨v, mem_supp_connectedComponentMk.mpr .rfl⟩⟩
      invFun := fun p ↦ p.2.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨C, v, hv⟩ ↦ by
        have hC : G.connectedComponentMk v = C := (ConnectedComponent.mem_supp_iff C v).mp hv
        subst hC; rfl }
  let eV : V ≃ Σ i : Fin k, Fin (ns i) := toSigma.trans (Equiv.sigmaCongr eC eS)
  refine ⟨k, ns, ⟨⟨fun i ↦ ⟨eC.symm i, rfl⟩, ⟨{ toEquiv := eV, map_rel_iff' := ?_ }⟩⟩⟩⟩
  intro u v
  have hfst : ∀ x : V, (eV x).1 = eC (G.connectedComponentMk x) := fun _ ↦ rfl
  rw [cliqueUnion_adj, ne_eq, eV.injective.eq_iff, hfst u, hfst v, eC.injective.eq_iff]
  refine ⟨fun ⟨huv, hcomp⟩ ↦ ?_, fun hadj ↦ ⟨hadj.ne, ConnectedComponent.eq.mpr hadj.reachable⟩⟩
  exact hcl (G.connectedComponentMk u) (mem_supp_connectedComponentMk.mpr .rfl)
    ((ConnectedComponent.mem_supp_iff _ _).mpr hcomp.symm) huv

private lemma component_of_iso_cliqueUnion {G : SimpleGraph V} {k : ℕ} {ns : Fin k → ℕ}
    (φ : G ≃g cliqueUnion ns) (C : G.ConnectedComponent) :
    ∃ i : Fin k, G.IsClique C.supp ∧ C.supp.ncard = ns i := by
  induction C using ConnectedComponent.ind with | h u =>
  refine ⟨(φ u).1, fun a ha b hb hab ↦ ?_, ?_⟩
  · rw [mem_supp_connectedComponentMk, iso_reachable_iff φ, cliqueUnion_reachable_iff] at ha hb
    exact φ.map_rel_iff.mp (cliqueUnion_adj.mpr ⟨φ.injective.ne hab, ha.symm.trans hb⟩)
  · have hsupp : φ '' (G.connectedComponentMk u).supp =
        {w : Σ j : Fin k, Fin (ns j) | w.1 = (φ u).1} := by
      ext w; simp only [Set.mem_image, mem_supp_connectedComponentMk, Set.mem_ofPred_eq]
      refine ⟨fun ⟨v, huv, hvw⟩ ↦ hvw ▸ (cliqueUnion_reachable_iff.mp
        ((iso_reachable_iff φ).mp huv)).symm, fun hw ↦ ⟨φ.symm w, ?_, φ.apply_symm_apply w⟩⟩
      rw [iso_reachable_iff φ, φ.apply_symm_apply, cliqueUnion_reachable_iff]; exact hw.symm
    rw [← Set.ncard_image_of_injective _ φ.injective, hsupp, cliqueUnion_fiber_ncard]

private lemma component_of_iso_cliqueUnion_sum_bot {G : SimpleGraph V} {k m₀ : ℕ}
    {ns : Fin k → ℕ} (φ : G ≃g (cliqueUnion ns ⊕g (⊥ : SimpleGraph (Fin m₀))))
    (C : G.ConnectedComponent) :
    C.supp.ncard = 1 ∨ ∃ i : Fin k, G.IsClique C.supp ∧ C.supp.ncard = ns i := by
  induction C using ConnectedComponent.ind with | h u =>
  rcases hφu : φ u with x | z
  · right; refine ⟨x.1, fun a ha b hb hab ↦ ?_, ?_⟩
    · rw [mem_supp_connectedComponentMk, iso_reachable_iff φ, hφu, sum_reachable_inl_iff] at ha hb
      rcases ha with ⟨wa, hφa, hra⟩; rcases hb with ⟨wb, hφb, hrb⟩
      have hwne : wa ≠ wb := fun h ↦ hab (φ.injective (hφa.trans (h ▸ hφb.symm)))
      exact φ.map_rel_iff.mp <| by
        rw [hφa, hφb, sum_adj_inl, cliqueUnion_adj]
        exact ⟨hwne, (cliqueUnion_reachable_iff.mp hra).symm.trans
          (cliqueUnion_reachable_iff.mp hrb)⟩
    · have hsupp : φ '' (G.connectedComponentMk u).supp =
          Sum.inl '' {w : Σ j : Fin k, Fin (ns j) | w.1 = x.1} := by
        ext y; simp only [Set.mem_image, mem_supp_connectedComponentMk, Set.mem_ofPred_eq]
        refine ⟨fun ⟨v, huv, hy⟩ ↦ ?_,
          fun ⟨w, hwx, hy⟩ ↦ hy ▸ ⟨φ.symm (.inl w), ?_, φ.apply_symm_apply _⟩⟩
        · rw [iso_reachable_iff φ, hφu, sum_reachable_inl_iff] at huv
          rcases huv with ⟨w, hφv, hreach⟩
          exact ⟨w, (cliqueUnion_reachable_iff.mp hreach).symm, hφv.symm.trans hy⟩
        · rw [iso_reachable_iff φ, hφu, φ.apply_symm_apply, sum_reachable_inl_iff]
          exact ⟨w, rfl, cliqueUnion_reachable_iff.mpr hwx.symm⟩
      rw [← Set.ncard_image_of_injective _ φ.injective, hsupp,
        Set.ncard_image_of_injective _ Sum.inl_injective, cliqueUnion_fiber_ncard]
  · left
    have hsupp : (G.connectedComponentMk u).supp = {u} := by
      ext v; rw [mem_supp_connectedComponentMk, Set.mem_singleton_iff, iso_reachable_iff φ, hφu,
        sum_reachable_inr_bot_iff]
      exact ⟨fun h ↦ φ.injective (h.trans hφu.symm), fun h ↦ h ▸ hφu⟩
    rw [hsupp, Set.ncard_singleton]

/-- A finite simple graph `G` is isomorphic to a disjoint union of cliques `cliqueUnion ns` of
orders at least `t` if and only if every connected component of `G` is a clique of cardinality at
least `t`. -/
theorem nonempty_iso_cliqueUnion_iff [Finite V] (G : SimpleGraph V) {t : ℕ} :
    (∃ (k : ℕ) (ns : Fin k → ℕ), (∀ i, t ≤ ns i) ∧ Nonempty (G ≃g cliqueUnion ns)) ↔
      ∀ C : G.ConnectedComponent, G.IsClique C.supp ∧ t ≤ C.supp.ncard := by
  refine ⟨fun ⟨_, ns, hns, ⟨φ⟩⟩ C ↦ ?_, fun hC ↦ ?_⟩
  · obtain ⟨i, hcl, hnc⟩ := component_of_iso_cliqueUnion φ C; exact ⟨hcl, hnc ▸ hns i⟩
  · obtain ⟨k, ns, ⟨⟨hns_ex, hφ⟩⟩⟩ := isoCliqueUnionOfComponents G (fun C ↦ (hC C).1)
    exact ⟨k, ns, fun i ↦ by obtain ⟨C, hCi⟩ := hns_ex i; exact hCi ▸ (hC C).2, hφ⟩

/-- A finite simple graph `G` satisfies `r ∣ Fintype.card V` and is isomorphic to a disjoint
union of copies of `K_r` (`1 ≤ r`) if and only if every connected component of `G` is a clique of
cardinality `r`. -/
theorem nonempty_iso_cliqueUnion_const_iff [Fintype V] (G : SimpleGraph V) {r : ℕ} (hr : 1 ≤ r) :
    (r ∣ Fintype.card V ∧
        Nonempty (G ≃g cliqueUnion (fun _ : Fin (Fintype.card V / r) ↦ r))) ↔
      ∀ C : G.ConnectedComponent, G.IsClique C.supp ∧ C.supp.ncard = r := by
  refine ⟨fun ⟨_, ⟨φ⟩⟩ C ↦ ?_, fun hC ↦ ?_⟩
  · obtain ⟨_, hcl, hnc⟩ := component_of_iso_cliqueUnion φ C; exact ⟨hcl, hnc⟩
  · obtain ⟨k, ns, ⟨⟨hns_ex, ⟨φ⟩⟩⟩⟩ := isoCliqueUnionOfComponents G (fun C ↦ (hC C).1)
    have hns_fun : ns = (fun _ : Fin k ↦ r) := funext fun i ↦ by
      obtain ⟨C, hCi⟩ := hns_ex i; exact hCi.trans (hC C).2
    subst hns_fun
    have hcardV : Fintype.card V = r * k := by
      rw [Fintype.card_congr φ.toEquiv, card_cliqueUnion_verts]; simp [mul_comm]
    refine ⟨⟨k, hcardV⟩, ?_⟩; rw [hcardV, Nat.mul_div_cancel_left k hr]; exact ⟨φ⟩

private noncomputable def isoSplitIsolated [Finite V] (G : SimpleGraph V) :
    let S₁ : Set V := {v : V | (G.connectedComponentMk v).supp.ncard ≠ 1}
    Σ m₀ : ℕ, PLift (Nonempty (G ≃g (G.induce S₁ ⊕g (⊥ : SimpleGraph (Fin m₀)))) ∧
      ∀ D : (G.induce S₁).ConnectedComponent, ∃ C : G.ConnectedComponent, C.supp.ncard ≠ 1 ∧
        ((G.induce S₁).IsClique D.supp ↔ G.IsClique C.supp) ∧ D.supp.ncard = C.supp.ncard) := by
  classical
  let _ := Fintype.ofFinite V
  let S₁ : Set V := {v : V | (G.connectedComponentMk v).supp.ncard ≠ 1}
  have hclosed : ∀ {u v : V}, G.Adj u v → (u ∈ S₁ ↔ v ∈ S₁) := fun hadj ↦ by
    simp only [S₁, Set.mem_ofPred_eq, ConnectedComponent.eq.mpr hadj.reachable]
  have hnot_compl : ∀ {u v : V} (hu : u ∉ S₁) (_ : v ∉ S₁), ¬G.Adj u v := fun hu _ hadj ↦ by
    have hle := Set.ncard_le_ncard (Set.insert_subset (mem_supp_connectedComponentMk.mpr .rfl)
      (Set.singleton_subset_iff.mpr (mem_supp_connectedComponentMk.mpr hadj.reachable)))
    rw [Set.ncard_pair hadj.ne, not_ne_iff.mp hu] at hle; omega
  let m₀ := Fintype.card ↥S₁ᶜ
  let isoSum : G ≃g (G.induce S₁ ⊕g (⊥ : SimpleGraph (Fin m₀))) :=
    { toEquiv := (Equiv.Set.sumCompl S₁).symm.trans
        (Equiv.sumCongr (.refl _) (Fintype.equivFin _))
      map_rel_iff' := fun {u v} ↦ by
        by_cases hu : u ∈ S₁ <;> by_cases hv : v ∈ S₁
        · simp [Equiv.Set.sumCompl_symm_apply_of_mem, hu, hv]
        · simp [Equiv.Set.sumCompl_symm_apply_of_mem hu,
            Equiv.Set.sumCompl_symm_apply_of_notMem hv,
            show ¬G.Adj u v from fun hadj ↦ hv ((hclosed hadj).mp hu)]
        · simp [Equiv.Set.sumCompl_symm_apply_of_notMem hu,
            Equiv.Set.sumCompl_symm_apply_of_mem hv,
            show ¬G.Adj u v from fun hadj ↦ hu ((hclosed hadj).mpr hv)]
        · simp [Equiv.Set.sumCompl_symm_apply_of_notMem hu,
            Equiv.Set.sumCompl_symm_apply_of_notMem hv, hnot_compl hu hv] }
  refine ⟨m₀, ⟨⟨⟨isoSum⟩, fun D ↦ ?_⟩⟩⟩
  induction D using ConnectedComponent.ind with | h u₀ =>
  rcases u₀ with ⟨u, hu⟩
  have hwalk_sub : ∀ {a b : V} (p : G.Walk a b), a ∈ S₁ → ∀ z ∈ p.support, z ∈ S₁ := by
    intro a b p; induction p with
    | nil => intro ha z hz; rw [Walk.mem_support_nil_iff.mp hz]; exact ha
    | cons hadj _ ih =>
      intro ha z hz; rcases List.mem_cons.mp (Walk.support_cons .. ▸ hz) with rfl | hz'
      · exact ha
      · exact ih ((hclosed hadj).mp ha) z hz'
  have hreach_iff : ∀ y : ↥S₁, y ∈ ((G.induce S₁).connectedComponentMk ⟨u, hu⟩).supp ↔
      y.1 ∈ (G.connectedComponentMk u).supp := fun y ↦ by
    simp only [mem_supp_connectedComponentMk]
    exact ⟨fun ⟨p⟩ ↦ ⟨p.map (Embedding.induce S₁).toHom⟩,
      fun ⟨p⟩ ↦ ⟨p.induce S₁ (hwalk_sub p hu)⟩⟩
  have himg : Subtype.val '' ((G.induce S₁).connectedComponentMk ⟨u, hu⟩).supp =
      (G.connectedComponentMk u).supp := by
    ext z; simp only [Set.mem_image, Subtype.exists]
    refine ⟨fun ⟨w, hwS, hwD, hwz⟩ ↦ hwz ▸ (hreach_iff ⟨w, hwS⟩).mp hwD, fun hz ↦ ?_⟩
    obtain ⟨p⟩ := mem_supp_connectedComponentMk.mp hz
    have hzS : z ∈ S₁ := hwalk_sub p hu z p.end_mem_support
    exact ⟨z, hzS, (hreach_iff ⟨z, hzS⟩).mpr hz, rfl⟩
  refine ⟨G.connectedComponentMk u, hu, ⟨fun hclD a ha b hb hab ↦ ?_,
    fun hclC a ha b hb hab ↦ hclC ((hreach_iff a).mp ha) ((hreach_iff b).mp hb)
      (Subtype.coe_ne_coe.mpr hab)⟩, ?_⟩
  · rw [← himg] at ha hb; rcases ha with ⟨a', ha', rfl⟩; rcases hb with ⟨b', hb', rfl⟩
    exact hclD ha' hb' (Subtype.coe_ne_coe.mp hab)
  · rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]

/-- A finite graph `G` is isomorphic to a disjoint union of cliques of orders at least `t`
together with isolated vertices if and only if every connected component of `G` either has
cardinality `1` or is a clique of cardinality at least `t`. -/
theorem nonempty_iso_cliqueUnion_sum_bot_iff [Finite V] (G : SimpleGraph V) {t : ℕ} :
    (∃ (k m₀ : ℕ) (ns : Fin k → ℕ), (∀ i, t ≤ ns i) ∧
        Nonempty (G ≃g (cliqueUnion ns ⊕g (⊥ : SimpleGraph (Fin m₀))))) ↔
      ∀ C : G.ConnectedComponent, C.supp.ncard = 1 ∨ (G.IsClique C.supp ∧ t ≤ C.supp.ncard) := by
  refine ⟨fun ⟨_, _, ns, hns, ⟨φ⟩⟩ C ↦ (component_of_iso_cliqueUnion_sum_bot φ C).imp_right
    fun ⟨i, hcl, hnc⟩ ↦ ⟨hcl, hnc ▸ hns i⟩, fun hC ↦ ?_⟩
  obtain ⟨m₀, ⟨⟨⟨isoSum⟩, hD⟩⟩⟩ := isoSplitIsolated G
  let S₁ : Set V := {v : V | (G.connectedComponentMk v).supp.ncard ≠ 1}
  have hcompS₁ : ∀ D : (G.induce S₁).ConnectedComponent,
      (G.induce S₁).IsClique D.supp ∧ t ≤ D.supp.ncard := fun D ↦ by
    obtain ⟨C, hCne, hcl_iff, hncard⟩ := hD D
    exact (hC C).resolve_left hCne |>.imp hcl_iff.mpr (hncard ▸ ·)
  obtain ⟨k, ns, hns, ⟨isoCU⟩⟩ := (nonempty_iso_cliqueUnion_iff (G.induce S₁)).mpr hcompS₁
  exact ⟨k, m₀, ns, hns, ⟨isoSum.trans (Iso.sumCongr isoCU Iso.refl)⟩⟩

/-- For `2 ≤ r`, a finite graph `G` satisfies `r.choose 2 ∣ #G.edgeFinset` and is isomorphic to
a disjoint union of `#G.edgeFinset / r.choose 2` copies of `K_r` together with isolated vertices
if and only if every connected component of `G` either has cardinality `1` or is a clique of
cardinality `r`. -/
theorem nonempty_iso_cliqueUnion_const_sum_bot_iff [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r : ℕ} (hr : 2 ≤ r) :
    (r.choose 2 ∣ #G.edgeFinset ∧
        ∃ m₀ : ℕ, Nonempty
          (G ≃g (cliqueUnion (fun _ : Fin (#G.edgeFinset / r.choose 2) ↦ r) ⊕g
            (⊥ : SimpleGraph (Fin m₀))))) ↔
      ∀ C : G.ConnectedComponent, C.supp.ncard = 1 ∨ (G.IsClique C.supp ∧ C.supp.ncard = r) := by
  refine ⟨fun ⟨_, _, ⟨φ⟩⟩ C ↦ (component_of_iso_cliqueUnion_sum_bot φ C).imp_right
    fun ⟨_, hcl, hnc⟩ ↦ ⟨hcl, hnc⟩, fun hC ↦ ?_⟩
  classical
  obtain ⟨m₀, ⟨⟨⟨isoSum⟩, hD⟩⟩⟩ := isoSplitIsolated G
  let S₁ : Set V := {v : V | (G.connectedComponentMk v).supp.ncard ≠ 1}
  have hcompS₁ : ∀ D : (G.induce S₁).ConnectedComponent,
      (G.induce S₁).IsClique D.supp ∧ D.supp.ncard = r := fun D ↦ by
    obtain ⟨C, hCne, hcl_iff, hncard⟩ := hD D
    exact (hC C).resolve_left hCne |>.imp hcl_iff.mpr hncard.trans
  obtain ⟨_, ⟨isoCU⟩⟩ :=
    (nonempty_iso_cliqueUnion_const_iff (G.induce S₁) (by omega : 1 ≤ r)).mpr hcompS₁
  let k := Fintype.card ↥S₁ / r
  let ψ : G ≃g (cliqueUnion (fun _ : Fin k ↦ r) ⊕g (⊥ : SimpleGraph (Fin m₀))) :=
    isoSum.trans (Iso.sumCongr isoCU Iso.refl)
  have hedge : #G.edgeFinset = r.choose 2 * k := by
    rw [← copyCount_top_fin_two, copyCount_iso_congr ψ .refl, copyCount_top_fin_two,
      card_edgeFinset_sum, card_edgeFinset_cliqueUnion]; simp [mul_comm]
  refine ⟨⟨k, hedge⟩, m₀, ?_⟩
  rw [hedge, Nat.mul_div_cancel_left k (Nat.choose_pos hr)]; exact ⟨ψ⟩

end CliqueUnionComponents

end Papers.arxiv_2301_05678
