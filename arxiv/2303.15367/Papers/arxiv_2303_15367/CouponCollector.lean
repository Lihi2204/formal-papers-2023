module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eoin Hurley, François Pirot, "Uniformly
   Random Colourings of Sparse Graphs", arXiv:2303.15367 (v1), https://arxiv.org/abs/2303.15367,
   DOI: https://doi.org/10.1145/3564246.3585242. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Pi
public import Papers.arxiv_2303_15367.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Coupon-Collector Lemmas and Simplified Main Theorem

Formalization of the single-colour avoidance estimate, the Generalised Coupon-Collector Lemma,
the Coupon-Collector Lemma, the simplified triangle-free main theorem, and the deterministic
good-colouring corollary from Hurley and Pirot, *Uniformly Random Colourings of Sparse Graphs*
(`arXiv:2303.15367v1`).

## Main declarations

- `couponConvexFun`, `convexOn_couponConvexFun`, `mul_exp_neg_div_le_couponConvexFun`,
  `exp_neg_inv_sub_one_le_one_sub_inv`: convex extension `z ↦ z exp(-C / z)` and bounds.
- `isListColorable_of_deg_lt_card`, `prob_forall_ne_ge_prod_mem_of_deg_lt_card`,
  `prob_forall_ne_ge_prod_of_deg_lt_card`: greedy list-colourability and colour avoidance.
- `shortVertexSet`, `det_generalized_coupon_collector`, `generalized_coupon_collector`,
  `generalized_coupon_collector_range`: Generalised Coupon-Collector Lemma.
- `coupon_collector`, `det_coupon_collector_finset`, `det_coupon_collector_finset_fin`:
  Coupon-Collector Lemma for independent uniform list choices.
- `exists_threshold_main_simp`, `main_simp_card_ge`, `main_simp`, `main_simp_full_graph`:
  counting induction and expected available colour lower bound for triangle-free graphs.
- `exists_good_coloring_of_few_short_lists`, `exists_good_coloring_fin_of_few_short_lists`:
  deterministic existence of a list-choice leaving at least `Δ^(ε/2)` unused colours.

## Source correspondence

Corresponds to `HuPi23.tex` (`arXiv:2303.15367v1`):
- Section 1 (`thm:main_simp`, L165-172, L193-239), Sections 1 & 3.1 (`lem:coupon-collector`,
  L176-185, L602-644; `cor:find_good_col`, L649-652), and Appendix A (`lem:maxdeg`, L1012-1026;
  `lem:coupon-collector-gen`, L1045-1092).
-/

public section

open MeasureTheory ProbabilityTheory SimpleGraph Finset
open scoped ProbabilityTheory BigOperators

namespace Papers.arxiv_2303_15367

/-! ### Convexity and Elementary Exponential Inequalities -/

section AnalyticHelpers

/-- Convex extension of `z ↦ z * exp (-C / z)` to all of `ℝ`, vanishing on `(-∞, 0]`. -/
noncomputable def couponConvexFun (C z : ℝ) : ℝ :=
  if 0 < z then z * Real.exp (-C / z) else 0

/-- Definitional expansion of `couponConvexFun`. -/
lemma couponConvexFun_def (C z : ℝ) :
    couponConvexFun C z = if 0 < z then z * Real.exp (-C / z) else 0 := by rfl

/-- Evaluation of `couponConvexFun` at positive arguments. -/
@[simp]
lemma couponConvexFun_of_pos {C z : ℝ} (hz : 0 < z) :
    couponConvexFun C z = z * Real.exp (-C / z) := by simp [couponConvexFun_def, hz]

/-- Evaluation of `couponConvexFun` at nonpositive arguments. -/
@[simp]
lemma couponConvexFun_of_nonpos {C z : ℝ} (hz : z ≤ 0) :
    couponConvexFun C z = 0 := by simp [couponConvexFun_def, not_lt.mpr hz]

/-- `couponConvexFun C z` is everywhere nonnegative. -/
lemma couponConvexFun_nonneg (C z : ℝ) : 0 ≤ couponConvexFun C z := by
  by_cases hz : 0 < z
  · rw [couponConvexFun_of_pos hz]
    exact mul_nonneg hz.le (Real.exp_pos _).le
  · rw [couponConvexFun_of_nonpos (not_lt.mp hz)]

/-- Everywhere comparison `z * exp (-C / z) ≤ couponConvexFun C z`. -/
lemma mul_exp_neg_div_le_couponConvexFun {C : ℝ} (z : ℝ) :
    z * Real.exp (-C / z) ≤ couponConvexFun C z := by
  by_cases hz : 0 < z
  · rw [couponConvexFun_of_pos hz]
  · rw [couponConvexFun_of_nonpos (not_lt.mp hz)]
    exact mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hz) (Real.exp_pos _).le

/-- For `C ≥ 0`, `couponConvexFun C` is monotone increasing on `ℝ`. -/
lemma monotone_couponConvexFun {C : ℝ} (hC : 0 ≤ C) : Monotone (couponConvexFun C) := by
  intro x y hxy
  by_cases hx : 0 < x
  · have hy : 0 < y := hx.trans_le hxy
    rw [couponConvexFun_of_pos hx, couponConvexFun_of_pos hy]
    refine mul_le_mul hxy (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le hy.le
    rw [neg_div, neg_div, neg_le_neg_iff]; exact div_le_div_of_nonneg_left hC hx hxy
  · rw [couponConvexFun_of_nonpos (not_lt.mp hx)]; exact couponConvexFun_nonneg C y

/-- `couponConvexFun C z` is antitone in the numerator parameter `C`. -/
lemma couponConvexFun_anti_left {C₁ C₂ : ℝ} (hC : C₁ ≤ C₂) (z : ℝ) :
    couponConvexFun C₂ z ≤ couponConvexFun C₁ z := by
  by_cases hz : 0 < z
  · rw [couponConvexFun_of_pos hz, couponConvexFun_of_pos hz]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hC) hz.le)) hz.le
  · simp [not_lt.mp hz]

private lemma convexOn_Ioi_mul_exp_neg_div (C : ℝ) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun z ↦ z * Real.exp (-C / z)) := by
  have hdivNeg : ∀ z : ℝ, z ≠ 0 → HasDerivAt (fun w : ℝ ↦ -C / w) (C / z ^ 2) z := fun z hz ↦ by
    convert (hasDerivAt_const z (-C)).fun_div (hasDerivAt_id' z) hz using 1; field_simp [hz]; ring
  have hf : ∀ z ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun w : ℝ ↦ w * Real.exp (-C / w)) ((1 + C / z) * Real.exp (-C / z)) z :=
    fun z hz ↦ by
      have hzne : z ≠ 0 := ne_of_gt hz
      convert (hasDerivAt_id' z).fun_mul (hdivNeg z hzne).exp using 1; field_simp [hzne]
  have hf' : ∀ z ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun w : ℝ ↦ (1 + C / w) * Real.exp (-C / w))
        (C ^ 2 / z ^ 3 * Real.exp (-C / z)) z := fun z hz ↦ by
    have hzne : z ≠ 0 := ne_of_gt hz
    have h1 : HasDerivAt (fun w : ℝ ↦ 1 + C / w) (-C / z ^ 2) z := by
      convert (hasDerivAt_const z (1 : ℝ)).fun_add
        ((hasDerivAt_const z C).fun_div (hasDerivAt_id' z) hzne) using 1
      field_simp [hzne]; ring
    convert h1.fun_mul (hdivNeg z hzne).exp using 1; field_simp [hzne]; ring
  have hint : interior (Set.Ioi (0 : ℝ)) = Set.Ioi 0 := isOpen_Ioi.interior_eq
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioi 0)
    (fun z hz ↦ (hf z hz).continuousAt.continuousWithinAt)
    (fun z hz ↦ (hf z (hint ▸ hz)).hasDerivWithinAt)
    (fun z hz ↦ (hf' z (hint ▸ hz)).hasDerivWithinAt) fun z hz ↦ by
      rw [hint] at hz
      exact mul_nonneg (div_nonneg (sq_nonneg C) (pow_nonneg (le_of_lt hz) 3)) (Real.exp_pos _).le

/-- For every `C ≥ 0`, `couponConvexFun C` is convex on all of `ℝ`. -/
theorem convexOn_couponConvexFun {C : ℝ} (hC : 0 ≤ C) :
    ConvexOn ℝ Set.univ (couponConvexFun C) := by
  have hpos := convexOn_Ioi_mul_exp_neg_div C
  have hside : ∀ {x y a b : ℝ}, 0 < x → y ≤ 0 → 0 ≤ a → 0 ≤ b → a + b = 1 → 0 < a * x + b * y →
      couponConvexFun C (a * x + b * y) ≤ a * couponConvexFun C x + b * couponConvexFun C y := by
    intro x y a b hx hy ha hb hab hxy
    have hby : b * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb hy
    have hax : 0 < a * x := by linarith
    have ha0 : 0 < a := pos_of_mul_pos_left hax hx.le
    calc couponConvexFun C (a * x + b * y)
        ≤ couponConvexFun C (a * x) := monotone_couponConvexFun hC (by linarith)
      _ ≤ a * couponConvexFun C x := by
          rw [couponConvexFun_of_pos hax, couponConvexFun_of_pos hx, mul_assoc]
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hx.le) ha0.le
          rw [neg_div, neg_div, neg_le_neg_iff]
          exact div_le_div_of_nonneg_left hC hax (mul_le_of_le_one_left hx.le (by linarith))
      _ = a * couponConvexFun C x + b * couponConvexFun C y := by simp [hy]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  by_cases hxy : 0 < a * x + b * y
  · by_cases hx : 0 < x <;> by_cases hy : 0 < y
    · simpa [smul_eq_mul, hx, hy, hxy] using hpos.2 hx hy ha hb hab
    · exact hside hx (not_lt.mp hy) ha hb hab hxy
    · rw [add_comm (a * x), add_comm (a * couponConvexFun C x)]
      exact hside hy (not_lt.mp hx) hb ha (by linarith) (by linarith)
    · have := mul_nonpos_of_nonneg_of_nonpos ha (not_lt.mp hx)
      have := mul_nonpos_of_nonneg_of_nonpos hb (not_lt.mp hy); linarith
  · rw [couponConvexFun_of_nonpos (not_lt.mp hxy)]
    exact add_nonneg (mul_nonneg ha (couponConvexFun_nonneg C x))
      (mul_nonneg hb (couponConvexFun_nonneg C y))

/-- Elementary exponential bound `exp (-1 / (z - 1)) ≤ 1 - 1 / z` for `z > 1`. -/
lemma exp_neg_inv_sub_one_le_one_sub_inv {z : ℝ} (hz : 1 < z) :
    Real.exp (-(1 / (z - 1))) ≤ 1 - 1 / z := by
  have hz0 : 0 < z := by linarith
  have hz1 : 0 < z - 1 := sub_pos.mpr hz
  have hexp := Real.add_one_le_exp (1 / (z - 1))
  rw [show 1 / (z - 1) + 1 = z / (z - 1) by field_simp [hz1.ne']; ring] at hexp
  have hinv := inv_anti₀ (div_pos hz0 hz1) hexp
  rw [← Real.exp_neg, inv_div] at hinv
  rwa [show (z - 1) / z = 1 - 1 / z by field_simp [hz0.ne']] at hinv

end AnalyticHelpers

/-! ### Greedy List-Colourability and Single-Colour Avoidance (Appendix A) -/

section MaxDegAvoidance

private lemma card_compl_singleton_eq {V : Type*} [Fintype V] {n : ℕ}
    (hn : Fintype.card V = n + 1) (v : V) [Fintype ({v}ᶜ : Set V)] :
    Fintype.card ({v}ᶜ : Set V) = n := by
  classical
  have h := Fintype.card_subtype_compl (fun x : V ↦ x = v); simp only [Fintype.card_unique] at h
  have : Fintype.card ({v}ᶜ : Set V) = Fintype.card {x : V // ¬ x = v} :=
    Fintype.card_congr (Equiv.refl _)
  omega

private lemma degree_induce_le {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (s : Set V) [Fintype s] [DecidableRel (H.induce s).Adj] (u : s) :
    (H.induce s).degree u ≤ H.degree u.1 := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  exact Finset.card_le_card_of_injOn Subtype.val
    (fun w hw ↦ by simpa [SimpleGraph.mem_neighborFinset] using hw) (fun _ _ _ _ h ↦ Subtype.ext h)

private lemma card_sub_filter_le_availCountOn {V : Type*} [Finite V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (L : V → Finset ℕ) (U : Set V) [Fintype U] (σ : U → ℕ) (v : V) :
    (L v).card - (Finset.univ.filter (fun u : U ↦ H.Adj v u.1)).card ≤ availCountOn H L U σ v := by
  classical
  have hsub : L v \ (Finset.univ.filter (fun u : U ↦ H.Adj v u.1)).image σ ⊆
      availColorsOn H L U σ v := fun x hx ↦ by
    simp only [mem_sdiff, mem_image, mem_filter, mem_univ, true_and, not_exists, not_and,
      mem_availColorsOn] at hx ⊢; exact hx
  rw [availCountOn_def]
  exact ((Nat.sub_le_sub_left Finset.card_image_le _).trans (Finset.le_card_sdiff _ _)).trans
    (Finset.card_le_card hsub)

private lemma card_sub_degree_le_availCountOn {V : Type*} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (L : V → Finset ℕ) (U : Set V) (σ : U → ℕ) (v : V) :
    (L v).card - H.degree v ≤ availCountOn H L U σ v := by
  classical
  have := Fintype.ofFinite U
  have hle : (Finset.univ.filter (fun u : U ↦ H.Adj v u.1)).card ≤ H.degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_le_card_of_injOn Subtype.val
      (fun u hu ↦ by simpa [SimpleGraph.mem_neighborFinset] using hu)
      (fun _ _ _ _ h ↦ Subtype.ext h)
  exact (Nat.sub_le_sub_left hle _).trans (card_sub_filter_le_availCountOn H L U σ v)

/-- Greedy list-colourability: any finite graph `H` with `|L(v)| ≥ deg_H(v) + 1` for all `v`
is `L`-colourable. -/
theorem isListColorable_of_deg_lt_card {V : Type*} [Fintype V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {L : V → Finset ℕ} (hL : ∀ v : V, H.degree v + 1 ≤ (L v).card) :
    H.IsListColorable L := by
  classical
  induction hn : Fintype.card V generalizing V with
  | zero =>
    have : IsEmpty V := Fintype.card_eq_zero_iff.mp hn
    exact ⟨isEmptyElim, fun v ↦ isEmptyElim v, fun {u} ↦ isEmptyElim u⟩
  | succ n ih =>
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    let v : V := Classical.arbitrary V
    have hL' : ∀ u : ({v}ᶜ : Set V), (H.induce ({v}ᶜ : Set V)).degree u + 1 ≤ (L u.1).card :=
      fun u ↦ (Nat.add_le_add_right (degree_induce_le H ({v}ᶜ : Set V) u) 1).trans (hL u.1)
    obtain ⟨σ, hσ⟩ := listColoringSet_nonempty_iff.mpr (ih hL' (card_compl_singleton_eq hn v))
    have hav : 1 ≤ availCountOn H L ({v}ᶜ : Set V) σ v := by
      have := card_sub_degree_le_availCountOn H L ({v}ᶜ : Set V) σ v; have := hL v; omega
    have hpos : 0 < (listColoringSet H L).card := by
      rw [card_listColoringSet_eq_sum_delete H L v]
      exact lt_of_lt_of_le (by omega) (Finset.single_le_sum
        (f := fun τ ↦ availCountOn H L ({v}ᶜ : Set V) τ v) (fun _ _ ↦ Nat.zero_le _) hσ)
    exact listColoringSet_nonempty_iff.mp (Finset.card_pos.mp hpos)

private lemma card_fiber_delete_filter {V : Type*} [Finite V] (H : SimpleGraph V)
    (L : V → Finset ℕ) (v : V) (Q : ℕ → Prop) [DecidablePred Q] (σ' : ({v}ᶜ : Set V) → ℕ)
    (hσ' : σ' ∈ listColoringSet (H.induce ({v}ᶜ : Set V)) (fun u ↦ L u.1))
    [DecidablePred fun σ : V → ℕ ↦ Q (σ v) ∧ (fun u : ({v}ᶜ : Set V) ↦ σ u.1) = σ'] :
    ((listColoringSet H L).filter
        (fun σ : V → ℕ ↦ Q (σ v) ∧ (fun u : ({v}ᶜ : Set V) ↦ σ u.1) = σ')).card =
      ((availColorsOn H L ({v}ᶜ : Set V) σ' v).filter Q).card := by
  classical
  rw [mem_listColoringSet, SimpleGraph.isListColoring_iff] at hσ'
  refine Finset.card_bij (fun σ _ ↦ σ v) ?_ ?_ ?_
  · intro σ hσ; rw [mem_filter, mem_listColoringSet, SimpleGraph.isListColoring_iff] at hσ
    exact mem_filter.mpr ⟨mem_availColorsOn.mpr ⟨hσ.1.1 v, fun u hu ↦ by
      rw [← hσ.2.2]; exact (hσ.1.2 hu).symm⟩, hσ.2.1⟩
  · intro σ₁ hσ₁ σ₂ hσ₂ heq; rw [mem_filter] at hσ₁ hσ₂; funext w
    by_cases hw : w = v
    · exact hw ▸ heq
    · exact (congrFun hσ₁.2.2 ⟨w, hw⟩).trans (congrFun hσ₂.2.2 ⟨w, hw⟩).symm
  · intro c hc; rw [mem_filter, mem_availColorsOn] at hc
    refine ⟨fun w ↦ if hw : w = v then c else σ' ⟨w, hw⟩, ?_, by simp⟩
    rw [mem_filter, mem_listColoringSet, SimpleGraph.isListColoring_iff]
    refine ⟨⟨fun w ↦ ?_, fun u w huw ↦ ?_⟩, by simpa using hc.2,
      by funext u; have hu : u.1 ≠ v := u.2; simp [hu]⟩
    · by_cases hw : w = v
      · simpa [hw] using hc.1.1
      · simpa [hw] using hσ'.1 ⟨w, hw⟩
    · by_cases hu : u = v <;> by_cases hw : w = v
      · exact (H.ne_of_adj huw (hu.trans hw.symm)).elim
      · simpa [hu, hw] using (hc.1.2 ⟨w, hw⟩ (hu ▸ huw)).symm
      · simpa [hu, hw] using hc.1.2 ⟨u, hu⟩ (hw ▸ huw.symm)
      · simpa [hu, hw] using hσ'.2 (u := ⟨u, hu⟩) (v := ⟨w, hw⟩) huw

private lemma card_filter_avoid_ge_prod {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (L : V → Finset ℕ) (hL : ∀ v : V, H.degree v + 1 ≤ (L v).card)
    (x : ℕ) (S : Finset V) :
    (∏ v ∈ S.filter (fun v ↦ x ∈ L v), (1 - 1 / (((L v).card : ℝ) - (H.degree v : ℝ)))) *
        ((listColoringSet H L).card : ℝ) ≤
      (((listColoringSet H L).filter (fun σ ↦ ∀ v ∈ S, σ v ≠ x)).card : ℝ) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert v T hvT ih =>
    by_cases hxv : x ∈ L v
    · simp only [Finset.filter_insert, hxv, ↓reduceIte]
      rw [Finset.prod_insert (fun h ↦ hvT (mem_filter.mp h).1), mul_assoc]
      have hm1 : (1 : ℝ) ≤ ((L v).card : ℝ) - (H.degree v : ℝ) := by
        have : (H.degree v : ℝ) + 1 ≤ ((L v).card : ℝ) := by exact_mod_cast hL v
        linarith
      refine (mul_le_mul_of_nonneg_left ih
        (by linarith [(div_le_one (by linarith)).mpr hm1])).trans ?_
      classical
      let cHL := listColoringSet H L; let res : (V → ℕ) → (({v}ᶜ : Set V) → ℕ) := fun σ u ↦ σ u.1
      let B := (listColoringSet (H.induce ({v}ᶜ : Set V)) (fun u ↦ L u.1)).filter
        (fun σ' ↦ ∀ u : ({v}ᶜ : Set V), u.1 ∈ T → σ' u ≠ x)
      have hmaps₁ : ∀ σ ∈ cHL.filter (fun σ ↦ ∀ u ∈ T, σ u ≠ x), res σ ∈ B := fun σ hσ ↦ by
        rw [mem_filter, mem_listColoringSet, SimpleGraph.isListColoring_iff] at hσ
        exact mem_filter.mpr ⟨mem_listColoringSet.mpr (SimpleGraph.isListColoring_iff.mpr
          ⟨fun u ↦ hσ.1.1 u.1, fun _ _ huw ↦ hσ.1.2 huw⟩), fun u hu ↦ hσ.2 u.1 hu⟩
      have hmaps₂ : ∀ σ ∈ cHL.filter (fun σ ↦ ∀ u ∈ insert v T, σ u ≠ x), res σ ∈ B :=
        fun σ hσ ↦ hmaps₁ σ (mem_filter.mpr ⟨(mem_filter.mp hσ).1,
          fun u hu ↦ (mem_filter.mp hσ).2 u (mem_insert_of_mem hu)⟩)
      rw [Finset.card_eq_sum_card_fiberwise hmaps₁, Finset.card_eq_sum_card_fiberwise hmaps₂]
      push_cast; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun σ' hσ' ↦ ?_
      have hσ'B := mem_filter.mp hσ'
      have hT : ∀ σ, res σ = σ' → ∀ u ∈ T, σ u ≠ x := fun σ hr u hu ↦ by
        have := hσ'B.2 ⟨u, fun heq ↦ hvT (heq ▸ hu)⟩ hu; rwa [← hr] at this
      let A := availColorsOn H L ({v}ᶜ : Set V) σ' v
      have hfib₁ : ((cHL.filter (fun σ ↦ ∀ u ∈ T, σ u ≠ x)).filter (fun σ ↦ res σ = σ')).card =
          A.card := by
        rw [show (cHL.filter (fun σ ↦ ∀ u ∈ T, σ u ≠ x)).filter (fun σ ↦ res σ = σ') =
            cHL.filter (fun σ ↦ True ∧ res σ = σ') by
              ext σ; simp only [mem_filter, true_and]
              exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun ⟨hc, hr⟩ ↦ ⟨⟨hc, hT σ hr⟩, hr⟩⟩,
          card_fiber_delete_filter H L v (fun _ ↦ True) σ' hσ'B.1]
        simp [A]
      have hfib₂ : ((cHL.filter (fun σ ↦ ∀ u ∈ insert v T, σ u ≠ x)).filter
          (fun σ ↦ res σ = σ')).card = (A.erase x).card := by
        rw [show (cHL.filter (fun σ ↦ ∀ u ∈ insert v T, σ u ≠ x)).filter (fun σ ↦ res σ = σ') =
            cHL.filter (fun σ ↦ σ v ≠ x ∧ res σ = σ') by
              ext σ; simp only [mem_filter, mem_insert, forall_eq_or_imp]
              exact ⟨fun h ↦ ⟨h.1.1, h.1.2.1, h.2⟩,
                fun ⟨hc, hvx, hr⟩ ↦ ⟨⟨hc, hvx, hT σ hr⟩, hr⟩⟩,
          card_fiber_delete_filter H L v (fun c ↦ c ≠ x) σ' hσ'B.1]
        congr 1; ext c; simp [A, mem_erase, and_comm]
      rw [hfib₁, hfib₂]
      have h1 : (L v).card - H.degree v ≤ A.card := by
        simpa [availCountOn_def] using card_sub_degree_le_availCountOn H L ({v}ᶜ : Set V) σ' v
      have ha_ge : ((L v).card : ℝ) - (H.degree v : ℝ) ≤ (A.card : ℝ) := by
        have hvL := hL v
        have : ((L v).card : ℝ) ≤ (A.card : ℝ) + (H.degree v : ℝ) := by
          exact_mod_cast (by omega : (L v).card ≤ A.card + H.degree v)
        linarith
      have ha_pos : (0 : ℝ) < (A.card : ℝ) := by linarith
      have herase : (A.card : ℝ) - 1 ≤ ((A.erase x).card : ℝ) := by
        have hpe := Finset.pred_card_le_card_erase (s := A) (a := x)
        have : (A.card : ℝ) ≤ ((A.erase x).card : ℝ) + 1 := by
          exact_mod_cast (by omega : A.card ≤ (A.erase x).card + 1)
        linarith
      calc (1 - 1 / (((L v).card : ℝ) - (H.degree v : ℝ))) * (A.card : ℝ)
          ≤ (1 - 1 / (A.card : ℝ)) * (A.card : ℝ) := mul_le_mul_of_nonneg_right
              (by linarith [one_div_le_one_div_of_le (by linarith) ha_ge]) ha_pos.le
        _ = (A.card : ℝ) - 1 := by field_simp [ha_pos.ne']
        _ ≤ ((A.erase x).card : ℝ) := herase
    · simp only [Finset.filter_insert, hxv, ↓reduceIte]
      rw [show (listColoringSet H L).filter (fun σ ↦ ∀ u ∈ insert v T, σ u ≠ x) =
          (listColoringSet H L).filter (fun σ ↦ ∀ u ∈ T, σ u ≠ x) by
        ext σ; simp only [mem_filter, mem_insert, forall_eq_or_imp]
        exact ⟨fun ⟨hc, _, hT⟩ ↦ ⟨hc, hT⟩, fun ⟨hc, hT⟩ ↦ ⟨hc, fun heq ↦
          hxv (heq ▸ (SimpleGraph.isListColoring_iff.mp (mem_listColoringSet.mp hc)).1 v), hT⟩⟩]
      exact ih

/-- Sharpened single-colour avoidance bound (Appendix A): under `|L(v)| ≥ deg_H(v) + 1`,
a uniformly random `L`-colouring of `H` avoids `x` at all vertices with probability at least
`∏_{v : x ∈ L(v)} (1 - 1 / (|L(v)| - deg_H(v)))`. -/
theorem prob_forall_ne_ge_prod_mem_of_deg_lt_card {V : Type*} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (L : V → Finset ℕ) (hL : ∀ v : V, H.degree v + 1 ≤ (L v).card) (x : ℕ) :
    ∏ v ∈ Finset.univ.filter (fun v ↦ x ∈ L v),
        (1 - 1 / (((L v).card : ℝ) - (H.degree v : ℝ))) ≤
      (uniformListColoringMeasure H L).real {σ | ∀ v : V, σ v ≠ x} := by
  classical
  have hpos : (0 : ℝ) < ((listColoringSet H L).card : ℝ) := by
    exact_mod_cast (listColoringSet_nonempty_iff.mpr (isListColorable_of_deg_lt_card hL)).card_pos
  rw [uniformListColoringMeasure_real_setOf, le_div_iff₀ hpos]
  convert card_filter_avoid_ge_prod H L hL x Finset.univ using 3; ext σ; simp

/-- Single-colour avoidance bound (Appendix A): under `|L(v)| ≥ deg_H(v) + 1`, a uniformly random
`L`-colouring of `H` avoids `x` at all vertices with probability at least
`∏_{v ∈ V} (1 - 1 / (|L(v)| - deg_H(v)))`. -/
theorem prob_forall_ne_ge_prod_of_deg_lt_card {V : Type*} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (L : V → Finset ℕ) (hL : ∀ v : V, H.degree v + 1 ≤ (L v).card) (x : ℕ) :
    ∏ v : V, (1 - 1 / (((L v).card : ℝ) - (H.degree v : ℝ))) ≤
      (uniformListColoringMeasure H L).real {σ | ∀ v : V, σ v ≠ x} := by
  classical
  have h1 : ∀ v : V, (1 : ℝ) ≤ ((L v).card : ℝ) - (H.degree v : ℝ) := fun v ↦ by
    have : (H.degree v : ℝ) + 1 ≤ ((L v).card : ℝ) := by exact_mod_cast hL v
    linarith
  refine (Finset.prod_le_prod_of_subset_of_le_one₀ (Finset.filter_subset _ _)
    (fun v _ ↦ by linarith [(div_le_one (by linarith [h1 v])).mpr (h1 v)])
    (fun v _ _ ↦ by
      have : 0 ≤ 1 / (((L v).card : ℝ) - (H.degree v : ℝ)) := by have := h1 v; positivity
      linarith)).trans (prob_forall_ne_ge_prod_mem_of_deg_lt_card H L hL x)

end MaxDegAvoidance

/-! ### Generalised Coupon-Collector Lemma (Appendix A) -/

section GeneralizedCouponCollector

/-- Set of vertices of `H` with short lists relative to threshold `(deg_H(v) + 1)(t + 1)`. -/
noncomputable def shortVertexSet {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (L : V → Finset ℕ) (t : ℝ) : Finset V := by
  classical
  exact Finset.univ.filter (fun v : V ↦ ((L v).card : ℝ) < ((H.degree v : ℝ) + 1) * (t + 1))

/-- Membership characterization of `shortVertexSet`. -/
@[simp]
lemma mem_shortVertexSet {V : Type*} [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {L : V → Finset ℕ} {t : ℝ} {v : V} :
    v ∈ shortVertexSet H L t ↔ ((L v).card : ℝ) < ((H.degree v : ℝ) + 1) * (t + 1) := by
  classical simp [shortVertexSet]

/-- On an edgeless graph `⊥` with natural threshold `t`, `shortVertexSet` consists of vertices
whose list has size at most `t`. -/
lemma shortVertexSet_bot_eq {ι : Type*} [Fintype ι] (L : ι → Finset ℕ) (t : ℕ) :
    shortVertexSet (⊥ : SimpleGraph ι) L (t : ℝ) =
      Finset.univ.filter (fun i : ι ↦ (L i).card ≤ t) := by
  ext i
  simp only [mem_shortVertexSet, mem_filter, mem_univ, true_and, SimpleGraph.bot_degree,
    Nat.cast_zero, zero_add, one_mul]
  exact_mod_cast Nat.lt_succ_iff

private lemma molloy_double_sum_le {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (L : V → Finset ℕ) {t : ℝ} (ht : 0 < t) (X₀ : Finset ℕ) :
    ∑ x ∈ X₀, ∑ v ∈ (Finset.univ \ shortVertexSet H L t).filter (fun v ↦ x ∈ L v),
        1 / (((L v).card : ℝ) - (H.degree v : ℝ) - 1) ≤
      (1 + 1 / t) * (Fintype.card V : ℝ) := by
  classical
  let B := Finset.univ \ shortVertexSet H L t
  have hbig : ∀ v ∈ B, ((H.degree v : ℝ) + 1) * (t + 1) ≤ ((L v).card : ℝ) := fun v hv ↦
    not_lt.mp (mem_shortVertexSet.not.mp (mem_sdiff.mp hv).2)
  have h1 : ∑ x ∈ X₀, ∑ v ∈ B.filter (fun v ↦ x ∈ L v),
      1 / (((L v).card : ℝ) - (H.degree v : ℝ) - 1) ≤
      ∑ x ∈ X₀, ∑ v ∈ B.filter (fun v ↦ x ∈ L v), (1 + 1 / t) / ((L v).card : ℝ) := by
    refine Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun v hv ↦ ?_
    have hvB := hbig v (mem_filter.mp hv).1
    have hd1 : (0 : ℝ) < (H.degree v : ℝ) + 1 := by positivity
    rw [div_le_div_iff₀ (by nlinarith) (lt_of_lt_of_le (mul_pos hd1 (by linarith)) hvB), one_mul]
    have : (1 + 1 / t) * (((L v).card : ℝ) - (H.degree v : ℝ) - 1) - ((L v).card : ℝ) =
        (((L v).card : ℝ) - ((H.degree v : ℝ) + 1) * (t + 1)) / t := by field_simp [ht.ne']; ring
    linarith [div_nonneg (sub_nonneg.mpr hvB) ht.le]
  have h2 : ∑ x ∈ X₀, ∑ v ∈ B.filter (fun v ↦ x ∈ L v), (1 + 1 / t) / ((L v).card : ℝ) =
      (1 + 1 / t) * ∑ v ∈ B, ((X₀.filter (fun x ↦ x ∈ L v)).card : ℝ) / ((L v).card : ℝ) := by
    simp_rw [Finset.sum_filter]; rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
  have h3 : ∑ v ∈ B, ((X₀.filter (fun x ↦ x ∈ L v)).card : ℝ) / ((L v).card : ℝ) ≤
      (B.card : ℝ) := by
    refine (Finset.sum_le_sum fun v hv ↦ ?_).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_one])
    rw [div_le_one (lt_of_lt_of_le (mul_pos (by positivity) (by linarith)) (hbig v hv))]
    exact_mod_cast Finset.card_le_card (fun x hx ↦ (mem_filter.mp hx).2)
  exact (h1.trans_eq h2).trans (mul_le_mul_of_nonneg_left
    (h3.trans (by exact_mod_cast Finset.card_le_univ B)) (by positivity))

private lemma degree_partition_eq {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (S : Finset V) (v : V) (hv : v ∈ Finset.univ \ S)
    [DecidableRel (H.induce ((Finset.univ \ S : Finset V) : Set V)).Adj] :
    H.degree v = (H.induce ((Finset.univ \ S : Finset V) : Set V)).degree ⟨v, hv⟩ +
      (Finset.univ.filter (fun u : {w : V // w ∈ S} ↦ H.Adj v u.1)).card := by
  classical
  let B : Finset V := Finset.univ \ S
  have hpart : H.neighborFinset v = (H.neighborFinset v ∩ B) ∪ (H.neighborFinset v ∩ S) := by
    ext w; simp only [mem_union, mem_inter, B, mem_sdiff, mem_univ, true_and]; tauto
  have hdisj : Disjoint (H.neighborFinset v ∩ B) (H.neighborFinset v ∩ S) :=
    Finset.disjoint_left.mpr fun w hwB hwS ↦
      (mem_sdiff.mp (mem_inter.mp hwB).2).2 (mem_inter.mp hwS).2
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hpart, Finset.card_union_of_disjoint hdisj]
  congr 1
  · rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w hw ↦ ⟨w, (mem_inter.mp hw).2⟩)
      (fun w hw ↦ by simpa [SimpleGraph.mem_neighborFinset] using (mem_inter.mp hw).1)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun w hw ↦
        ⟨w.1, mem_inter.mpr ⟨by simpa [SimpleGraph.mem_neighborFinset] using hw, w.2⟩, rfl⟩)
  · refine Finset.card_bij (fun w hw ↦ ⟨w, (mem_inter.mp hw).2⟩)
      (fun w hw ↦ by simpa [SimpleGraph.mem_neighborFinset] using (mem_inter.mp hw).1)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun w hw ↦
        ⟨w.1, mem_inter.mpr ⟨by simpa [SimpleGraph.mem_neighborFinset] using hw, w.2⟩, rfl⟩)

private lemma sum_fiber_split_eq {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    (L : V → Finset ℕ) (S : Finset V) (σ₀ : {u : V // u ∈ S} → ℕ)
    (hσ₀ : ∃ σ ∈ listColoringSet H L, (fun u : {u : V // u ∈ S} ↦ σ u.1) = σ₀)
    (f : (V → ℕ) → ℝ) (g : ({v : V // v ∈ Finset.univ \ S} → ℕ) → ℝ)
    (hfg : ∀ σ ∈ listColoringSet H L, (fun u : {u : V // u ∈ S} ↦ σ u.1) = σ₀ →
      f σ = g (fun v ↦ σ v.1)) :
    ∑ σ ∈ (listColoringSet H L).filter (fun σ ↦ (fun u : {u : V // u ∈ S} ↦ σ u.1) = σ₀), f σ =
      ∑ σ₁ ∈ listColoringSet (H.induce ((Finset.univ \ S : Finset V) : Set V))
          (fun v ↦ availColorsOn H L (S : Set V) σ₀ v.1), g σ₁ := by
  classical
  obtain ⟨σ_ref, hσ_ref, hσ_ref_eq⟩ := hσ₀
  have href := SimpleGraph.isListColoring_iff.mp (mem_listColoringSet.mp hσ_ref)
  refine Finset.sum_bij (fun σ _ (v : {v : V // v ∈ Finset.univ \ S}) ↦ σ v.1) ?_ ?_ ?_
    (fun σ hσ ↦ hfg σ (mem_filter.mp hσ).1 (mem_filter.mp hσ).2)
  · intro σ hσ
    rw [mem_filter, mem_listColoringSet, SimpleGraph.isListColoring_iff] at hσ
    exact mem_listColoringSet.mpr (SimpleGraph.isListColoring_iff.mpr
      ⟨fun v ↦ mem_availColorsOn.mpr
          ⟨hσ.1.1 v.1, fun u hu ↦ by rw [← hσ.2]; exact (hσ.1.2 hu).symm⟩,
        fun _ _ huw ↦ hσ.1.2 huw⟩)
  · intro σ₁ hσ₁ σ₂ hσ₂ heq; rw [mem_filter] at hσ₁ hσ₂; funext w
    by_cases hw : w ∈ S
    · exact (congrFun hσ₁.2 ⟨w, hw⟩).trans (congrFun hσ₂.2 ⟨w, hw⟩).symm
    · exact congrFun heq ⟨w, mem_sdiff.mpr ⟨mem_univ w, hw⟩⟩
  · intro σ₁ hσ₁
    rw [mem_listColoringSet, SimpleGraph.isListColoring_iff] at hσ₁
    refine ⟨fun w ↦ if hw : w ∈ S then σ₀ ⟨w, hw⟩ else σ₁ ⟨w, mem_sdiff.mpr ⟨mem_univ w, hw⟩⟩,
      ?_, by funext v; have hv : v.1 ∉ S := (mem_sdiff.mp v.2).2; simp [hv]⟩
    rw [mem_filter, mem_listColoringSet, SimpleGraph.isListColoring_iff]
    refine ⟨⟨fun w ↦ ?_, fun u w huw ↦ ?_⟩, by funext u; simp [u.2]⟩
    · by_cases hw : w ∈ S
      · simp only [hw, ↓reduceDIte]; rw [← hσ_ref_eq]; exact href.1 w
      · simpa [hw] using (mem_availColorsOn.mp (hσ₁.1 ⟨w, mem_sdiff.mpr ⟨mem_univ w, hw⟩⟩)).1
    · by_cases hu : u ∈ S <;> by_cases hw : w ∈ S
      · simp only [hu, hw, ↓reduceDIte]; rw [← hσ_ref_eq]; exact href.2 huw
      · simpa [hu, hw] using
          (mem_availColorsOn.mp (hσ₁.1 ⟨w, mem_sdiff.mpr ⟨mem_univ w, hw⟩⟩)).2 ⟨u, hu⟩ huw.symm
      · simpa [hu, hw] using
          ((mem_availColorsOn.mp (hσ₁.1 ⟨u, mem_sdiff.mpr ⟨mem_univ u, hu⟩⟩)).2 ⟨w, hw⟩ huw).symm
      · simpa [hu, hw] using hσ₁.2 (u := ⟨u, mem_sdiff.mpr ⟨mem_univ u, hu⟩⟩)
          (v := ⟨w, mem_sdiff.mpr ⟨mem_univ w, hw⟩⟩) huw

private lemma jensen_exp_neg_sum {α : Type*} (s : Finset α) (hs : s.Nonempty) (g : α → ℝ) :
    (s.card : ℝ) * Real.exp (-(1 / (s.card : ℝ)) * ∑ x ∈ s, g x) ≤
      ∑ x ∈ s, Real.exp (-g x) := by
  have hpos : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast hs.card_pos
  have hw1 : ∑ _x ∈ s, (s.card : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hpos.ne']
  have hmap := convexOn_exp.map_sum_le (fun _ _ ↦ inv_nonneg.mpr hpos.le) hw1
    (p := fun x ↦ -g x) (fun _ _ ↦ Set.mem_univ _)
  simp only [smul_eq_mul] at hmap
  have hmul := mul_le_mul_of_nonneg_left hmap hpos.le
  rwa [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_neg_distrib,
    show (s.card : ℝ)⁻¹ * -∑ x ∈ s, g x = -(1 / (s.card : ℝ)) * ∑ x ∈ s, g x by ring,
    ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul

private lemma det_generalized_coupon_collector_fiber {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (L : V → Finset ℕ) (C : Finset ℕ) {t : ℝ}
    (ht : 0 < t) (hz : 0 < (C.card : ℝ) - ((shortVertexSet H L t).card : ℝ))
    (σ₀ : {u : V // u ∈ shortVertexSet H L t} → ℕ)
    (hσ₀ : ∃ σ ∈ listColoringSet H L, (fun u : {u : V // u ∈ shortVertexSet H L t} ↦ σ u.1) = σ₀) :
    couponConvexFun ((1 + 1 / t) * (Fintype.card V : ℝ))
        ((C.card : ℝ) - ((shortVertexSet H L t).card : ℝ)) *
        (((listColoringSet H L).filter
          (fun σ ↦ (fun u : {u : V // u ∈ shortVertexSet H L t} ↦ σ u.1) = σ₀)).card : ℝ) ≤
      ∑ σ ∈ (listColoringSet H L).filter
          (fun σ ↦ (fun u : {u : V // u ∈ shortVertexSet H L t} ↦ σ u.1) = σ₀),
        ((C \ Finset.univ.image σ).card : ℝ) := by
  classical
  let S := shortVertexSet H L t; let B := Finset.univ \ S
  let C' : ℝ := (1 + 1 / t) * (Fintype.card V : ℝ); let HB := H.induce (B : Set V)
  let L₀ : {v : V // v ∈ B} → Finset ℕ := fun v ↦ availColorsOn H L (S : Set V) σ₀ v.1
  let X₀ : Finset ℕ := C \ Finset.univ.image σ₀
  let g : V → ℝ := fun v ↦ ((L v).card : ℝ) - (H.degree v : ℝ)
  have hX₀_ge : (C.card : ℝ) - (S.card : ℝ) ≤ (X₀.card : ℝ) := by
    have h1 : C.card - (Finset.univ.image σ₀).card ≤ X₀.card := Finset.le_card_sdiff _ C
    have h2 : (Finset.univ.image σ₀).card ≤ S.card :=
      Finset.card_image_le.trans (Fintype.card_coe S).le
    have : (C.card : ℝ) ≤ (X₀.card : ℝ) + (S.card : ℝ) := by
      exact_mod_cast (by omega : C.card ≤ X₀.card + S.card)
    linarith
  have hX₀_pos : (0 : ℝ) < (X₀.card : ℝ) := lt_of_lt_of_le hz hX₀_ge
  have hgap_gt1 : ∀ v : {v : V // v ∈ B}, (1 : ℝ) < g v.1 := fun v ↦ by
    have hvB : ((H.degree v.1 : ℝ) + 1) * (t + 1) ≤ ((L v.1).card : ℝ) :=
      not_lt.mp (mem_shortVertexSet.not.mp (mem_sdiff.mp v.2).2)
    dsimp [g]; linarith [mul_pos (show (0 : ℝ) < (H.degree v.1 : ℝ) + 1 by positivity) ht]
  have hdeg_gap : ∀ v : {v : V // v ∈ B}, g v.1 ≤ ((L₀ v).card : ℝ) - (HB.degree v : ℝ) :=
    fun v ↦ by
      let dS := (Finset.univ.filter fun u : {w : V // w ∈ S} ↦ H.Adj v.1 u.1).card
      have hpart : H.degree v.1 = HB.degree v + dS := degree_partition_eq H S v.1 v.2
      have hav : (L v.1).card - dS ≤ (L₀ v).card := by
        simpa [availCountOn_def, dS] using card_sub_filter_le_availCountOn H L (S : Set V) σ₀ v.1
      have : ((L v.1).card : ℝ) + (HB.degree v : ℝ) ≤ ((L₀ v).card : ℝ) + (H.degree v.1 : ℝ) := by
        exact_mod_cast (by omega : (L v.1).card + HB.degree v ≤ (L₀ v).card + H.degree v.1)
      dsimp [g]; linarith
  have hL₀_deg : ∀ v : {v : V // v ∈ B}, HB.degree v + 1 ≤ (L₀ v).card := fun v ↦ by
    exact_mod_cast (show (HB.degree v : ℝ) + 1 ≤ (L₀ v).card by linarith [hdeg_gap v, hgap_gt1 v])
  have hL₀_pos : (0 : ℝ) < ((listColoringSet HB L₀).card : ℝ) := by
    exact_mod_cast
      (listColoringSet_nonempty_iff.mpr (isListColorable_of_deg_lt_card hL₀_deg)).card_pos
  have hF_card : (((listColoringSet H L).filter
      (fun σ ↦ (fun u : {u : V // u ∈ S} ↦ σ u.1) = σ₀)).card : ℝ) =
      ((listColoringSet HB L₀).card : ℝ) := by
    simpa using sum_fiber_split_eq H L S σ₀ hσ₀ (fun _ ↦ 1) (fun _ ↦ 1) (fun _ _ _ ↦ rfl)
  have hF_sum : ∑ σ ∈ (listColoringSet H L).filter
      (fun σ ↦ (fun u : {u : V // u ∈ S} ↦ σ u.1) = σ₀), ((C \ Finset.univ.image σ).card : ℝ) =
      ∑ σ₁ ∈ listColoringSet HB L₀, ((X₀ \ Finset.univ.image σ₁).card : ℝ) := by
    refine sum_fiber_split_eq H L S σ₀ hσ₀ _ _ fun σ _ hres ↦ ?_
    congr 2; ext c; simp only [X₀, mem_sdiff, mem_image, mem_univ, true_and, not_exists]
    refine ⟨fun ⟨hc, hne⟩ ↦ ⟨⟨hc, fun u ↦ by rw [← hres]; exact hne u.1⟩, fun v ↦ hne v.1⟩,
      fun ⟨⟨hc, hneS⟩, hneB⟩ ↦ ⟨hc, fun w ↦ ?_⟩⟩
    by_cases hw : w ∈ S
    · have := hneS ⟨w, hw⟩; rwa [← hres] at this
    · exact hneB ⟨w, mem_sdiff.mpr ⟨mem_univ w, hw⟩⟩
  rw [hF_card, hF_sum, ← le_div_iff₀ hL₀_pos]
  have hexp_sum : (∑ σ₁ ∈ listColoringSet HB L₀, ((X₀ \ Finset.univ.image σ₁).card : ℝ)) /
      ((listColoringSet HB L₀).card : ℝ) =
      ∑ x ∈ X₀, (uniformListColoringMeasure HB L₀).real {σ₁ | ∀ v, σ₁ v ≠ x} := by
    simp_rw [show ∀ σ₁ : {v : V // v ∈ B} → ℕ, ((X₀ \ Finset.univ.image σ₁).card : ℝ) =
      ∑ x ∈ X₀, if ∀ v, σ₁ v ≠ x then (1 : ℝ) else 0 by
        intro σ₁; rw [Finset.sum_boole]; congr 2; ext x; simp [mem_sdiff, mem_image, mem_filter]]
    rw [Finset.sum_comm, Finset.sum_div]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [uniformListColoringMeasure_real_setOf]; simp [Finset.sum_boole]
  rw [hexp_sum]
  have hterm_ge : ∀ x ∈ X₀, Real.exp (-∑ v ∈ B.filter (fun v ↦ x ∈ L v), 1 / (g v - 1)) ≤
      (uniformListColoringMeasure HB L₀).real {σ₁ | ∀ v, σ₁ v ≠ x} := fun x _ ↦ by
    have hfac_nn : ∀ v : {v : V // v ∈ B}, 0 ≤ 1 - 1 / g v.1 := fun v ↦ by
      linarith [(div_le_one (by linarith [hgap_gt1 v])).mpr (hgap_gt1 v).le]
    have hsum_eq : ∑ v ∈ Finset.univ.filter (fun v : {v : V // v ∈ B} ↦ x ∈ L v.1),
        (-(1 / (g v.1 - 1))) = -∑ v ∈ B.filter (fun v ↦ x ∈ L v), 1 / (g v - 1) := by
      rw [Finset.sum_neg_distrib]; congr 1
      refine Finset.sum_bij (fun v _ ↦ v.1) (fun v hv ↦ mem_filter.mpr ⟨v.2, (mem_filter.mp hv).2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun v hv ↦
          ⟨⟨v, (mem_filter.mp hv).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [← hsum_eq, Real.exp_sum]
    exact (Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le)
      (fun v _ ↦ exp_neg_inv_sub_one_le_one_sub_inv (hgap_gt1 v))).trans <|
      (Finset.prod_le_prod_of_subset_of_le_one₀
        (fun v hv ↦ mem_filter.mpr ⟨mem_univ v, (mem_availColorsOn.mp (mem_filter.mp hv).2).1⟩)
        (fun v _ ↦ hfac_nn v) (fun v _ _ ↦ by
          have : 0 ≤ 1 / g v.1 := by have := hgap_gt1 v; positivity
          linarith)).trans <|
      (Finset.prod_le_prod₀ (fun v _ ↦ hfac_nn v) (fun v _ ↦ by
        linarith [one_div_le_one_div_of_le (by linarith [hgap_gt1 v]) (hdeg_gap v)])).trans
        (prob_forall_ne_ge_prod_mem_of_deg_lt_card HB L₀ hL₀_deg x)
  calc couponConvexFun C' ((C.card : ℝ) - (S.card : ℝ))
      ≤ couponConvexFun C' (X₀.card : ℝ) := monotone_couponConvexFun (by positivity) hX₀_ge
    _ = (X₀.card : ℝ) * Real.exp (-C' / (X₀.card : ℝ)) := couponConvexFun_of_pos hX₀_pos
    _ ≤ (X₀.card : ℝ) * Real.exp (-(1 / (X₀.card : ℝ)) *
          ∑ x ∈ X₀, ∑ v ∈ B.filter (fun v ↦ x ∈ L v), 1 / (g v - 1)) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hX₀_pos.le
        rw [show -C' / (X₀.card : ℝ) = -(1 / (X₀.card : ℝ)) * C' by ring]
        exact mul_le_mul_of_nonpos_left (molloy_double_sum_le H L ht X₀)
          (neg_nonpos.mpr (by positivity))
    _ ≤ ∑ x ∈ X₀, Real.exp (-∑ v ∈ B.filter (fun v ↦ x ∈ L v), 1 / (g v - 1)) :=
        jensen_exp_neg_sum X₀ (Finset.card_pos.mp (by exact_mod_cast hX₀_pos)) _
    _ ≤ ∑ x ∈ X₀, (uniformListColoringMeasure HB L₀).real {σ₁ | ∀ v, σ₁ v ≠ x} :=
        Finset.sum_le_sum hterm_ge

/-- Deterministic realization of the Generalised Coupon-Collector Lemma (Appendix A):
for a fixed `L`-colourable list assignment on `H`, a target palette `C`, and `t > 0`,
the expected number of colours in `C` unused by a uniformly random `L`-colouring of `H` is at
least `couponConvexFun ((1 + 1 / t) * |V|) (|C| - |S|)`, where `S = shortVertexSet H L t`. -/
theorem det_generalized_coupon_collector {V : Type*} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (L : V → Finset ℕ) (hcol : H.IsListColorable L)
    (C : Finset ℕ) {t : ℝ} (ht : 0 < t) :
    couponConvexFun ((1 + 1 / t) * (Fintype.card V : ℝ))
        ((C.card : ℝ) - ((shortVertexSet H L t).card : ℝ)) ≤
      ∫ σ, ((C \ Finset.univ.image σ).card : ℝ) ∂(uniformListColoringMeasure H L) := by
  classical
  rw [uniformListColoringMeasure_def, Finset.integral_uniformOn_finset, smul_eq_mul,
    ← div_eq_inv_mul,
    le_div_iff₀ (by exact_mod_cast (listColoringSet_nonempty_iff.mpr hcol).card_pos)]
  by_cases hz : 0 < (C.card : ℝ) - ((shortVertexSet H L t).card : ℝ)
  · let restrictS : (V → ℕ) → ({u : V // u ∈ shortVertexSet H L t} → ℕ) := fun σ u ↦ σ u.1
    have hmaps : ∀ σ ∈ listColoringSet H L, restrictS σ ∈ (listColoringSet H L).image restrictS :=
      fun σ hσ ↦ Finset.mem_image_of_mem restrictS hσ
    rw [Finset.card_eq_sum_card_fiberwise hmaps, ← Finset.sum_fiberwise_of_maps_to hmaps]
    push_cast; rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun σ₀ hσ₀ ↦
      det_generalized_coupon_collector_fiber H L C ht hz σ₀ (Finset.mem_image.mp hσ₀)
  · rw [couponConvexFun_of_nonpos (not_lt.mp hz), zero_mul]
    exact Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

/-- Generalised Coupon-Collector Lemma (Lemma A.2, `lem:coupon-collector-gen`,
HuPi23.tex:1045-1054): for a finite graph `H`, a random `H`-colourable list assignment `bL` on an
arbitrary probability space `(Ω, P)`, target palette `C`, and `t > 0`, writing
`k₀ = |C| - E[|shortVertexSet H bL t|]`, the expected number of colours in `C` unused by a
uniformly random `bL`-colouring of `H` is at least `k₀ * exp (-(1 + 1 / t) * |V(H)| / k₀)`. -/
theorem generalized_coupon_collector {V Ω : Type*} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (bL : Ω → V → Finset ℕ) (hcol : ∀ ω : Ω, H.IsListColorable (bL ω)) (C : Finset ℕ)
    {t : ℝ} (ht : 0 < t)
    (hshort : AEMeasurable (fun ω ↦ ((shortVertexSet H (bL ω) t).card : ℝ)) P)
    (hval : AEMeasurable (fun ω ↦ ∫ σ, ((C \ Finset.univ.image σ).card : ℝ)
      ∂(uniformListColoringMeasure H (bL ω))) P) :
    let k₀ : ℝ := (C.card : ℝ) - ∫ ω, ((shortVertexSet H (bL ω) t).card : ℝ) ∂P
    k₀ * Real.exp (-(1 + 1 / t) * (Fintype.card V : ℝ) / k₀) ≤
      ∫ ω, (∫ σ, ((C \ Finset.univ.image σ).card : ℝ)
        ∂(uniformListColoringMeasure H (bL ω))) ∂P := by
  classical
  intro k₀
  let C' : ℝ := (1 + 1 / t) * (Fintype.card V : ℝ)
  let f : Ω → ℝ := fun ω ↦ (C.card : ℝ) - ((shortVertexSet H (bL ω) t).card : ℝ)
  let g : ℝ → ℝ := couponConvexFun C'
  let Y : Ω → ℝ := fun ω ↦ ∫ σ, ((C \ Finset.univ.image σ).card : ℝ)
    ∂(uniformListColoringMeasure H (bL ω))
  have hC' : 0 ≤ C' := by positivity
  have hshort_int : Integrable (fun ω ↦ ((shortVertexSet H (bL ω) t).card : ℝ)) P :=
    Integrable.of_bound hshort.aestronglyMeasurable (Fintype.card V : ℝ) <|
      Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast Finset.card_le_univ (shortVertexSet H (bL ω) t)
  have hf_int : Integrable f P := (integrable_const (C.card : ℝ)).sub hshort_int
  have hint_f : ∫ ω, f ω ∂P = k₀ := by
    dsimp only [f, k₀]
    rw [integral_sub (integrable_const _) hshort_int, integral_const, probReal_univ, one_smul]
  have hg_conv : ConvexOn ℝ Set.univ g := convexOn_couponConvexFun hC'
  have hg_contOn : ContinuousOn g Set.univ := by
    simpa [interior_univ] using hg_conv.continuousOn_interior
  have hg_cont : Continuous g := continuousOn_univ.mp hg_contOn
  have hgf_int : Integrable (g ∘ f) P :=
    Integrable.of_bound (hg_cont.comp_aestronglyMeasurable hf_int.aestronglyMeasurable)
      (g (C.card : ℝ)) <| Filter.Eventually.of_forall fun ω ↦ by
        rw [Function.comp_apply, Real.norm_of_nonneg (couponConvexFun_nonneg C' (f ω))]
        exact monotone_couponConvexFun hC' (sub_le_self _ (Nat.cast_nonneg _))
  have hY_int : Integrable Y P :=
    Integrable.of_bound hval.aestronglyMeasurable (C.card : ℝ) <|
      Filter.Eventually.of_forall fun ω ↦ by
        have hY_nonneg : 0 ≤ Y ω := by
          dsimp only [Y]; rw [uniformListColoringMeasure_def, Finset.integral_uniformOn_finset,
            smul_eq_mul]
          exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
            (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
        have hY_le : Y ω ≤ (C.card : ℝ) := by
          dsimp only [Y]; rw [uniformListColoringMeasure_def, Finset.integral_uniformOn_finset,
            smul_eq_mul]
          have hpos : (0 : ℝ) < ((listColoringSet H (bL ω)).card : ℝ) := by
            exact_mod_cast (listColoringSet_nonempty_iff.mpr (hcol ω)).card_pos
          calc ((listColoringSet H (bL ω)).card : ℝ)⁻¹ *
                ∑ σ ∈ listColoringSet H (bL ω), ((C \ Finset.univ.image σ).card : ℝ)
              ≤ ((listColoringSet H (bL ω)).card : ℝ)⁻¹ *
                ∑ _σ ∈ listColoringSet H (bL ω), (C.card : ℝ) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦ by
                exact_mod_cast Finset.card_le_card Finset.sdiff_subset) (inv_nonneg.mpr hpos.le)
            _ = (C.card : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hpos.ne']
        rwa [Real.norm_of_nonneg hY_nonneg]
  have hjensen : g (∫ ω, f ω ∂P) ≤ ∫ ω, g (f ω) ∂P :=
    hg_conv.map_integral_le hg_contOn isClosed_univ (Filter.Eventually.of_forall fun _ ↦ trivial)
      hf_int hgf_int
  rw [hint_f] at hjensen
  rw [show -(1 + 1 / t) * (Fintype.card V : ℝ) / k₀ = -C' / k₀ by dsimp [C']; ring]
  exact (mul_exp_neg_div_le_couponConvexFun k₀).trans <| hjensen.trans <|
    integral_mono hgf_int hY_int fun ω ↦ det_generalized_coupon_collector H (bL ω) (hcol ω) C ht

/-- Specialization of `generalized_coupon_collector` to the standard palette
`C = Finset.range k`. -/
theorem generalized_coupon_collector_range {V Ω : Type*} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (bL : Ω → V → Finset ℕ) (hcol : ∀ ω : Ω, H.IsListColorable (bL ω)) (k : ℕ)
    {t : ℝ} (ht : 0 < t)
    (hshort : AEMeasurable (fun ω ↦ ((shortVertexSet H (bL ω) t).card : ℝ)) P)
    (hval : AEMeasurable (fun ω ↦ ∫ σ, ((Finset.range k \ Finset.univ.image σ).card : ℝ)
      ∂(uniformListColoringMeasure H (bL ω))) P) :
    let k₀ : ℝ := (k : ℝ) - ∫ ω, ((shortVertexSet H (bL ω) t).card : ℝ) ∂P
    k₀ * Real.exp (-(1 + 1 / t) * (Fintype.card V : ℝ) / k₀) ≤
      ∫ ω, (∫ σ, ((Finset.range k \ Finset.univ.image σ).card : ℝ)
        ∂(uniformListColoringMeasure H (bL ω))) ∂P := by
  simpa only [Finset.card_range] using
    generalized_coupon_collector H P bL hcol (Finset.range k) ht hshort hval

end GeneralizedCouponCollector

/-! ### Coupon-Collector Lemma for Independent Lists (Sections 1 and 3.1) -/

section CouponCollector

private lemma listColoringSet_bot_eq_piFinset {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : ι → Finset ℕ) : listColoringSet (⊥ : SimpleGraph ι) L = Fintype.piFinset L := by
  ext σ; simp [mem_listColoringSet, SimpleGraph.isListColoring_iff, Fintype.mem_piFinset]

private lemma card_compl_image_fin_eq_range {ι : Type*} [Fintype ι] {k : ℕ} (σ : ι → Fin k) :
    (Finset.univ \ Finset.univ.image σ).card =
      (Finset.range k \ Finset.univ.image (fun i ↦ (σ i).val)).card := by
  refine Finset.card_bij (fun c _ ↦ c.val) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
  · intro c hc; rw [mem_sdiff, mem_image] at hc; rw [mem_sdiff, mem_range, mem_image]
    exact ⟨c.isLt, fun ⟨i, _, hi⟩ ↦ hc.2 ⟨i, mem_univ i, Fin.ext hi⟩⟩
  · intro n hn; rw [mem_sdiff, mem_range, mem_image] at hn
    refine ⟨⟨n, hn.1⟩, mem_sdiff.mpr ⟨mem_univ _, ?_⟩, rfl⟩
    rw [mem_image]; rintro ⟨i, _, hi⟩; exact hn.2 ⟨i, mem_univ i, congrArg Fin.val hi⟩

/-- Coupon-Collector Lemma (Lemmas 1.2 & 3.1, `lem:coupon-collector`, HuPi23.tex:176-185, 602-611):
given random nonempty finite lists `bL_1, ..., bL_d ⊆ ℕ` on an arbitrary probability space
`(Ω, P)` and an integer `t ≥ 1`, letting `X = #{i : |bL_i| ≤ t}` and `k₀ = k - E[X]`, choosing
`σ(i) ∈ bL_i` independently and uniformly leaves at least `k₀ * exp (-(1 + 1 / t) * d / k₀)`
unused colours from `{0, ..., k - 1}` in expectation. -/
theorem coupon_collector {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (d k t : ℕ) (ht : 1 ≤ t) (bL : Ω → Fin d → Finset ℕ) (hbL : ∀ ω i, (bL ω i).Nonempty)
    (hX : AEMeasurable (fun ω ↦
      ((Finset.univ.filter fun i : Fin d ↦ (bL ω i).card ≤ t).card : ℝ)) P)
    (hval : AEMeasurable (fun ω ↦ ∫ σ, ((Finset.range k \ Finset.univ.image σ).card : ℝ)
      ∂(uniformListColoringMeasure (⊥ : SimpleGraph (Fin d)) (bL ω))) P) :
    let X : Ω → ℕ := fun ω ↦ (Finset.univ.filter fun i : Fin d ↦ (bL ω i).card ≤ t).card
    let k₀ : ℝ := (k : ℝ) - ∫ ω, (X ω : ℝ) ∂P
    k₀ * Real.exp (-(1 + 1 / (t : ℝ)) * (d : ℝ) / k₀) ≤
      ∫ ω, (∫ σ, ((Finset.range k \ Finset.univ.image σ).card : ℝ)
        ∂(uniformListColoringMeasure (⊥ : SimpleGraph (Fin d)) (bL ω))) ∂P := by
  have hcol : ∀ ω : Ω, (⊥ : SimpleGraph (Fin d)).IsListColorable (bL ω) := fun ω ↦
    ⟨fun i ↦ (hbL ω i).choose, fun i ↦ (hbL ω i).choose_spec, fun {_ _} h ↦ False.elim h⟩
  have hshort : AEMeasurable
      (fun ω ↦ ((shortVertexSet (⊥ : SimpleGraph (Fin d)) (bL ω) (t : ℝ)).card : ℝ)) P := by
    simpa only [shortVertexSet_bot_eq] using hX
  simpa only [shortVertexSet_bot_eq, Fintype.card_fin] using
    generalized_coupon_collector_range (⊥ : SimpleGraph (Fin d)) P bL hcol k
      (by exact_mod_cast (show 0 < t by omega) : (0 : ℝ) < (t : ℝ)) hshort hval

/-- Deterministic `Fintype.piFinset` form of the Coupon-Collector Lemma for arbitrary finite lists
in `ℕ`. -/
theorem det_coupon_collector_finset {ι : Type*} [Fintype ι] [DecidableEq ι] (L : ι → Finset ℕ)
    (hL : ∀ i : ι, (L i).Nonempty) (C : Finset ℕ) {t : ℕ} (ht : 1 ≤ t) :
    couponConvexFun ((1 + 1 / (t : ℝ)) * (Fintype.card ι : ℝ))
        ((C.card : ℝ) - ((Finset.univ.filter fun i : ι ↦ (L i).card ≤ t).card : ℝ)) ≤
      ((Fintype.piFinset L).card : ℝ)⁻¹ *
        ∑ σ ∈ Fintype.piFinset L, ((C \ Finset.univ.image σ).card : ℝ) := by
  have hcol : (⊥ : SimpleGraph ι).IsListColorable L :=
    ⟨fun i ↦ (hL i).choose, fun i ↦ (hL i).choose_spec, fun {_ _} h ↦ False.elim h⟩
  have hdet := det_generalized_coupon_collector (⊥ : SimpleGraph ι) L hcol C
    (by exact_mod_cast (show 0 < t by omega) : (0 : ℝ) < (t : ℝ))
  rwa [shortVertexSet_bot_eq, uniformListColoringMeasure_def, listColoringSet_bot_eq_piFinset,
    Finset.integral_uniformOn_finset, smul_eq_mul] at hdet

/-- Deterministic `Fintype.piFinset` form of the Coupon-Collector Lemma for lists of colours in
`Fin k`. -/
theorem det_coupon_collector_finset_fin {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (L : ι → Finset (Fin k)) (hL : ∀ i : ι, (L i).Nonempty) {t : ℕ} (ht : 1 ≤ t) :
    couponConvexFun ((1 + 1 / (t : ℝ)) * (Fintype.card ι : ℝ))
        ((k : ℝ) - ((Finset.univ.filter fun i : ι ↦ (L i).card ≤ t).card : ℝ)) ≤
      ((Fintype.piFinset L).card : ℝ)⁻¹ *
        ∑ σ ∈ Fintype.piFinset L, ((Finset.univ \ Finset.univ.image σ).card : ℝ) := by
  let L' : ι → Finset ℕ := fun i ↦ (L i).map Fin.valEmbedding
  have hL'_card : ∀ i : ι, (L' i).card = (L i).card := fun i ↦ Finset.card_map _
  have hdet := det_coupon_collector_finset L' (fun i ↦ (hL i).map) (Finset.range k) ht
  simp only [Finset.card_range, hL'_card] at hdet
  have hcard_eq : (Fintype.piFinset L').card = (Fintype.piFinset L).card := by
    simp only [Fintype.card_piFinset, hL'_card]
  have hsum_eq : ∑ σ' ∈ Fintype.piFinset L', ((Finset.range k \ Finset.univ.image σ').card : ℝ) =
      ∑ σ ∈ Fintype.piFinset L, ((Finset.univ \ Finset.univ.image σ).card : ℝ) := by
    symm
    refine Finset.sum_bij (fun σ _ i ↦ (σ i).val)
      (fun σ hσ ↦ Fintype.mem_piFinset.mpr fun i ↦
        Finset.mem_map.mpr ⟨σ i, Fintype.mem_piFinset.mp hσ i, rfl⟩)
      (fun _ _ _ _ heq ↦ funext fun i ↦ Fin.ext (congrFun heq i)) ?_
      (fun σ _ ↦ by exact_mod_cast card_compl_image_fin_eq_range σ)
    intro σ' hσ'
    have hlt : ∀ i, σ' i < k := fun i ↦ by
      obtain ⟨c, _, hc⟩ := Finset.mem_map.mp (Fintype.mem_piFinset.mp hσ' i); exact hc ▸ c.isLt
    refine ⟨fun i ↦ ⟨σ' i, hlt i⟩, Fintype.mem_piFinset.mpr fun i ↦ ?_, by funext i; rfl⟩
    obtain ⟨c, hcL, hc⟩ := Finset.mem_map.mp (Fintype.mem_piFinset.mp hσ' i)
    exact (show (⟨σ' i, hlt i⟩ : Fin k) = c from Fin.ext hc.symm) ▸ hcL
  rwa [hcard_eq, hsum_eq] at hdet

end CouponCollector

/-! ### Simplified Main Theorem for Triangle-Free Graphs (Section 1) -/

section MainSimp

private lemma lower_bound_of_le_mul_log {Δ k M α : ℝ} (hΔ : 1 ≤ Δ) (hk : 1 < k)
    (hM : 1 ≤ M) (hα1 : α < 1) (hΔk : Δ ≤ k * Real.log k)
    (hbig : (2 * M ^ (1 + (1 - α) / 2) / (1 - α)) ^ (2 / (1 - α)) < Δ) :
    M * Δ ^ α ≤ k := by
  by_contra hlt; push Not at hlt
  have hΔpos : 0 < Δ := by linarith
  have hMpos : 0 < M := by linarith
  have hMΔ : M * Δ ^ α ≤ M * Δ :=
    mul_le_mul_of_nonneg_left (by simpa using Real.rpow_le_rpow_of_exponent_le hΔ hα1.le) hMpos.le
  have hlog_pow : Real.log (M * Δ) ≤ (M * Δ) ^ ((1 - α) / 2) / ((1 - α) / 2) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (mul_pos hMpos hΔpos) ((1 - α) / 2))
    rw [Real.log_rpow (mul_pos hMpos hΔpos)] at h1
    exact (le_div_iff₀' (by linarith)).mpr (by linarith)
  have h2 : Δ ≤ (2 * M ^ (1 + (1 - α) / 2) / (1 - α)) * Δ ^ (α + (1 - α) / 2) := by
    refine (hΔk.trans <| (mul_le_mul hlt.le (Real.log_le_log (by linarith) (hlt.le.trans hMΔ))
      (Real.log_pos hk).le (mul_nonneg hMpos.le (Real.rpow_nonneg hΔpos.le _))).trans <|
      mul_le_mul_of_nonneg_left hlog_pow
        (mul_nonneg hMpos.le (Real.rpow_nonneg hΔpos.le _))).trans_eq ?_
    rw [Real.mul_rpow hMpos.le hΔpos.le,
      show M ^ (1 + (1 - α) / 2) = M * M ^ ((1 - α) / 2) by
        rw [Real.rpow_add hMpos, Real.rpow_one], Real.rpow_add hΔpos]
    field_simp [(show 1 - α ≠ 0 by linarith)]
  have h3 : Δ ^ ((1 - α) / 2) ≤ 2 * M ^ (1 + (1 - α) / 2) / (1 - α) := by
    have : Δ ^ ((1 - α) / 2) * Δ ^ (α + (1 - α) / 2) = Δ := by
      rw [← Real.rpow_add hΔpos, show (1 - α) / 2 + (α + (1 - α) / 2) = 1 by ring, Real.rpow_one]
    nlinarith [Real.rpow_pos_of_pos hΔpos (α + (1 - α) / 2)]
  have h4 := Real.rpow_le_rpow (Real.rpow_nonneg hΔpos.le _) h3 (by positivity : 0 ≤ 2 / (1 - α))
  rw [← Real.rpow_mul hΔpos.le,
    show (1 - α) / 2 * (2 / (1 - α)) = 1 by field_simp [(show 1 - α ≠ 0 by linarith)],
    Real.rpow_one] at h4
  exact absurd h4 (not_le.mpr hbig)

private lemma exponent_factor_bound {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (1 + 1 / (Nat.floor (5 / ε) : ℝ)) * (1 - ε) / (1 - ε / 5) ≤ 1 - 3 * ε / 5 := by
  have h5sub : 0 < 5 - ε := by linarith
  have hlb : (5 - ε) / ε < (Nat.floor (5 / ε) : ℝ) := by
    linarith [Nat.sub_one_lt_floor (5 / ε), show 5 / ε - 1 = (5 - ε) / ε by field_simp [hε0.ne']]
  have hinv := one_div_lt_one_div_of_lt (div_pos h5sub hε0) hlb; rw [one_div_div] at hinv
  have h1t : 1 + 1 / (Nat.floor (5 / ε) : ℝ) < 5 / (5 - ε) := by
    linarith [show 1 + ε / (5 - ε) = 5 / (5 - ε) by field_simp [h5sub.ne']; ring]
  have hden : 0 < 1 - ε / 5 := by linarith
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right h1t.le (by linarith)) hden.le).trans ?_
  have hdiff : (1 - 3 * ε / 5) - 5 / (5 - ε) * (1 - ε) / (1 - ε / 5) =
      ε ^ 2 * (35 - 3 * ε) / (5 * (5 - ε) ^ 2) := by field_simp [h5sub.ne', hden.ne']; ring
  linarith [div_nonneg (mul_nonneg (sq_nonneg ε) (show 0 ≤ 35 - 3 * ε by linarith))
    (show 0 ≤ 5 * (5 - ε) ^ 2 by positivity)]

/-- Reusable analytic threshold for the simplified main theorem and its corollaries:
for every `ε ∈ (0, 1)`, there exists `Δ₀ ≥ 2` such that all `Δ ≥ Δ₀` and `k` with
`Δ ≤ (1 - ε) k ln k` satisfy the list-size, short-list, and Coupon-Collector exponent bounds
for both `t = ⌊5 / ε⌋₊` and `t = ⌈5 / ε⌉₊`. -/
theorem exists_threshold_main_simp (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ Δ₀ : ℕ, 2 ≤ Δ₀ ∧ ∀ Δ ≥ Δ₀, ∀ k : ℕ, (Δ : ℝ) ≤ (1 - ε) * (k : ℝ) * Real.log (k : ℝ) →
      2 ≤ k ∧
      (Δ : ℝ) ^ (ε / 2) ≤ (k : ℝ) ∧
      (Δ : ℝ) * (Nat.ceil (5 / ε) : ℝ) / (Δ : ℝ) ^ (ε / 2) ≤ ε * (k : ℝ) / 5 ∧
      (Δ : ℝ) ^ (ε / 2) ≤ (1 - ε / 5) * (k : ℝ) *
        Real.exp (-(1 + 1 / (Nat.floor (5 / ε) : ℝ)) * (Δ : ℝ) / ((1 - ε / 5) * (k : ℝ))) ∧
      (Δ : ℝ) ^ (ε / 2) ≤ (1 - ε / 5) * (k : ℝ) *
        Real.exp (-(1 + 1 / (Nat.ceil (5 / ε) : ℝ)) * (Δ : ℝ) / ((1 - ε / 5) * (k : ℝ))) := by
  let t₀ : ℕ := Nat.floor (5 / ε); let t₁ : ℕ := Nat.ceil (5 / ε); let M : ℝ := 5 * (t₁ : ℝ) / ε
  have ht₁_pos : (1 : ℝ) ≤ (t₁ : ℝ) := by
    exact_mod_cast (Nat.lt_ceil.mpr (by rw [Nat.cast_zero]; positivity) : 0 < t₁)
  have hM_ge1 : 1 ≤ M := by
    have : (1 : ℝ) ≤ 5 / ε := (le_div_iff₀ hε0).mpr (by linarith)
    have : M = (5 / ε) * (t₁ : ℝ) := by dsimp [M]; ring
    nlinarith
  let r₁ : ℝ := (2 * (1 : ℝ) ^ (1 + (1 - (11 / 12 : ℝ)) / 2) / (1 - (11 / 12 : ℝ))) ^
    (2 / (1 - (11 / 12 : ℝ)))
  let r₂ : ℝ := (2 : ℝ) ^ (20 / ε)
  let r₃ : ℝ := (2 * M ^ (1 + (1 - (1 - ε / 2)) / 2) / (1 - (1 - ε / 2))) ^
    (2 / (1 - (1 - ε / 2)))
  refine ⟨max 2 (max (Nat.ceil r₁ + 1) (max (Nat.ceil r₂ + 1) (Nat.ceil r₃ + 1))),
    le_max_left _ _, fun Δ hΔ k hΔk ↦ ?_⟩
  have hceil : ∀ r : ℝ, Nat.ceil r + 1 ≤ Δ → r < (Δ : ℝ) := fun r hr ↦ by
    have : (Nat.ceil r : ℝ) + 1 ≤ (Δ : ℝ) := by exact_mod_cast hr
    linarith [Nat.le_ceil r]
  have hΔ2 : 2 ≤ Δ := by omega
  have hΔr₁ := hceil r₁ (by omega)
  have hΔr₂ := hceil r₂ (by omega)
  have hΔr₃ := hceil r₃ (by omega)
  have hΔpos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (show 0 < Δ by omega)
  have hΔge1 : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast (show 1 ≤ Δ by omega)
  have hk2 : 2 ≤ k := by
    by_contra hklt; push Not at hklt
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> simp at hΔk <;> linarith
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hkgt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (show 1 < k by omega)
  have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos hkgt1
  have hΔ_klogk : (Δ : ℝ) ≤ (k : ℝ) * Real.log (k : ℝ) :=
    hΔk.trans (by nlinarith [mul_pos hkpos hlogk_pos])
  have hk_11_12 : (Δ : ℝ) ^ (11 / 12 : ℝ) ≤ (k : ℝ) := by
    simpa only [one_mul] using
      lower_bound_of_le_mul_log hΔge1 hkgt1 le_rfl (by norm_num) hΔ_klogk hΔr₁
  have hshort : (Δ : ℝ) * (t₁ : ℝ) / (Δ : ℝ) ^ (ε / 2) ≤ ε * (k : ℝ) / 5 := by
    have hneed := lower_bound_of_le_mul_log hΔge1 hkgt1 hM_ge1 (by linarith) hΔ_klogk hΔr₃
    rw [show (Δ : ℝ) * (t₁ : ℝ) / (Δ : ℝ) ^ (ε / 2) = (ε / 5) * (M * (Δ : ℝ) ^ (1 - ε / 2)) by
      rw [mul_div_right_comm, show (Δ : ℝ) / (Δ : ℝ) ^ (ε / 2) = (Δ : ℝ) ^ (1 - ε / 2) by
        rw [Real.rpow_sub hΔpos, Real.rpow_one]]
      dsimp [M]; field_simp [hε0.ne']]
    linarith [mul_le_mul_of_nonneg_left hneed (by positivity : (0 : ℝ) ≤ ε / 5)]
  have hcc_floor : (Δ : ℝ) ^ (ε / 2) ≤ (1 - ε / 5) * (k : ℝ) *
      Real.exp (-(1 + 1 / (t₀ : ℝ)) * (Δ : ℝ) / ((1 - ε / 5) * (k : ℝ))) := by
    have hden_pos : 0 < (1 - ε / 5) * (k : ℝ) := mul_pos (by linarith) hkpos
    have hexp_ge : -(1 - 3 * ε / 5) * Real.log (k : ℝ) ≤
        -(1 + 1 / (t₀ : ℝ)) * (Δ : ℝ) / ((1 - ε / 5) * (k : ℝ)) := by
      have h1 : (1 + 1 / (t₀ : ℝ)) * (Δ : ℝ) / ((1 - ε / 5) * (k : ℝ)) ≤
          ((1 + 1 / (t₀ : ℝ)) * (1 - ε) / (1 - ε / 5)) * Real.log (k : ℝ) := by
        refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hΔk
          (by positivity : 0 ≤ 1 + 1 / (t₀ : ℝ))) hden_pos.le).trans_eq ?_
        field_simp [hkpos.ne', (show (1 - ε / 5 : ℝ) ≠ 0 by linarith)]
      have h2 := h1.trans (mul_le_mul_of_nonneg_right (exponent_factor_bound hε0 hε1) hlogk_pos.le)
      linarith [show -(1 + 1 / (t₀ : ℝ)) * (Δ : ℝ) / ((1 - ε / 5) * (k : ℝ)) =
        -((1 + 1 / (t₀ : ℝ)) * (Δ : ℝ) / ((1 - ε / 5) * (k : ℝ))) by ring]
    have hΔ_20 : (2 : ℝ) ≤ (Δ : ℝ) ^ (ε / 20) := by
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) hΔr₂.le
        (by positivity : (0 : ℝ) ≤ ε / 20)
      rwa [← Real.rpow_mul (by norm_num), show 20 / ε * (ε / 20) = 1 by field_simp [hε0.ne'],
        Real.rpow_one] at hpow
    have hkpow : (Δ : ℝ) ^ (11 * ε / 20) ≤ (k : ℝ) ^ (3 * ε / 5) := by
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hΔpos.le _) hk_11_12
        (by positivity : (0 : ℝ) ≤ 3 * ε / 5)
      rwa [← Real.rpow_mul hΔpos.le, show (11 / 12 : ℝ) * (3 * ε / 5) = 11 * ε / 20 by ring] at h1
    calc (Δ : ℝ) ^ (ε / 2)
        ≤ (1 - ε / 5) * (Δ : ℝ) ^ (ε / 20) * (Δ : ℝ) ^ (ε / 2) :=
          le_mul_of_one_le_left (Real.rpow_nonneg hΔpos.le _) (by nlinarith)
      _ = (1 - ε / 5) * (Δ : ℝ) ^ (11 * ε / 20) := by
          rw [mul_assoc, ← Real.rpow_add hΔpos]; congr 2; ring
      _ ≤ (1 - ε / 5) * (k : ℝ) ^ (3 * ε / 5) := mul_le_mul_of_nonneg_left hkpow (by linarith)
      _ = (1 - ε / 5) * (k : ℝ) * Real.exp (-(1 - 3 * ε / 5) * Real.log (k : ℝ)) := by
          rw [mul_assoc, show Real.exp (-(1 - 3 * ε / 5) * Real.log (k : ℝ)) =
            (k : ℝ) ^ (-(1 - 3 * ε / 5)) by rw [Real.rpow_def_of_pos hkpos, mul_comm],
            ← Real.rpow_one_add' hkpos.le (by linarith)]; congr 2; ring
      _ ≤ (1 - ε / 5) * (k : ℝ) *
          Real.exp (-(1 + 1 / (t₀ : ℝ)) * (Δ : ℝ) / ((1 - ε / 5) * (k : ℝ))) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_ge) hden_pos.le
  refine ⟨hk2, (Real.rpow_le_rpow_of_exponent_le hΔge1 (by linarith : ε / 2 ≤ 11 / 12)).trans
    hk_11_12, hshort, hcc_floor, hcc_floor.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (mul_nonneg (by linarith) hkpos.le))⟩
  have hfl_pos : (0 : ℝ) < (t₀ : ℝ) := by
    have : 1 ≤ t₀ := Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ hε0]; linarith)
    exact_mod_cast (show 0 < t₀ by omega)
  have hinv := one_div_le_one_div_of_le hfl_pos
    (by exact_mod_cast Nat.floor_le_ceil (5 / ε) : (t₀ : ℝ) ≤ (t₁ : ℝ))
  exact div_le_div_of_nonneg_right (by nlinarith) (mul_nonneg (by linarith) hkpos.le)

private lemma tail_short_list_bound {W : Type*} [Finite W] (H : SimpleGraph W) (k t : ℕ)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (hHcol : H.Colorable k) (u : W)
    (hcard : ℓ * ((kColoringSet (H.induce ({u}ᶜ : Set W)) k).card : ℝ) ≤
      ((kColoringSet H k).card : ℝ)) :
    (((kColoringSet H k).filter (fun σ ↦ availCountK H k σ u ≤ t)).card : ℝ) /
        ((kColoringSet H k).card : ℝ) ≤ (t : ℝ) / ℓ := by
  classical
  have hHpos : (0 : ℝ) < ((kColoringSet H k).card : ℝ) := by
    exact_mod_cast (kColoringSet_nonempty_iff.mpr hHcol).card_pos
  let Hu := H.induce ({u}ᶜ : Set W)
  let F := (kColoringSet H k).filter (fun σ ↦ availCountK H k σ u ≤ t)
  let resu : (W → Fin k) → (({u}ᶜ : Set W) → Fin k) := fun σ w ↦ σ w.1
  have hmapu : ∀ σ ∈ F, resu σ ∈ kColoringSet Hu k := fun σ hσ ↦
    mem_kColoringSet.mpr fun _ _ hab ↦ (mem_kColoringSet.mp (mem_filter.mp hσ).1) hab
  have hnum : F.card ≤ t * (kColoringSet Hu k).card := by
    rw [Finset.card_eq_sum_card_fiberwise hmapu]
    refine (Finset.sum_le_sum fun σ' _ ↦ ?_).trans (by rw [Finset.sum_const, smul_eq_mul, mul_comm])
    by_cases hle : availCountKOn H k ({u}ᶜ : Set W) σ' u ≤ t
    · refine (Finset.card_le_card_of_injOn (t := availColorsKOn H k ({u}ᶜ : Set W) σ' u)
        (fun σ ↦ σ u) ?_ ?_).trans (by rwa [← availCountKOn_def])
      · intro σ hσ; rw [Finset.mem_coe, mem_filter, mem_filter, mem_kColoringSet] at hσ
        exact mem_availColorsKOn.mpr fun w hw ↦ by rw [← hσ.2]; exact (hσ.1.1 hw).symm
      · intro σ₁ hσ₁ σ₂ hσ₂ heq; rw [Finset.mem_coe, mem_filter] at hσ₁ hσ₂; funext w
        by_cases hw : w = u
        · exact hw ▸ heq
        · exact (congrFun hσ₁.2 ⟨w, hw⟩).trans (congrFun hσ₂.2 ⟨w, hw⟩).symm
    · have hemp : F.filter (fun σ ↦ resu σ = σ') = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun σ hσ ↦ by
          rw [mem_filter, mem_filter] at hσ
          have heq := availCountKOn_compl_singleton H k σ u
          dsimp [resu] at hσ; rw [hσ.2] at heq; exact hle (heq.symm ▸ hσ.1.2)
      rw [hemp, Finset.card_empty]; exact Nat.zero_le t
  have hnumR : (F.card : ℝ) ≤ (t : ℝ) * ((kColoringSet Hu k).card : ℝ) := by exact_mod_cast hnum
  rw [div_le_div_iff₀ hHpos hℓ]; nlinarith

private lemma sum_fiber_indepSet_eq {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    (k : ℕ) {J : Finset W} (hJ : H.IsIndepSet (J : Set W))
    (σ₀ : ((J : Set W)ᶜ : Set W) → Fin k)
    (hσ₀ : σ₀ ∈ kColoringSet (H.induce ((J : Set W)ᶜ : Set W)) k)
    (f : (W → Fin k) → ℝ) (g : (J → Fin k) → ℝ)
    (hfg : ∀ σ ∈ kColoringSet H k, (fun w : ((J : Set W)ᶜ : Set W) ↦ σ w.1) = σ₀ →
      f σ = g (fun u : J ↦ σ u.1)) :
    ∑ σ ∈ (kColoringSet H k).filter (fun σ ↦ (fun w : ((J : Set W)ᶜ : Set W) ↦ σ w.1) = σ₀), f σ =
      ∑ c ∈ Fintype.piFinset (fun u : J ↦ availColorsKOn H k ((J : Set W)ᶜ : Set W) σ₀ u.1),
        g c := by
  classical
  rw [mem_kColoringSet] at hσ₀
  refine Finset.sum_bij (fun σ _ (u : J) ↦ σ u.1) ?_ ?_ ?_
    (fun σ hσ ↦ hfg σ (mem_filter.mp hσ).1 (mem_filter.mp hσ).2)
  · intro σ hσ; rw [mem_filter, mem_kColoringSet] at hσ
    exact Fintype.mem_piFinset.mpr fun u ↦ mem_availColorsKOn.mpr fun w hw ↦ by
      rw [← hσ.2]; exact (hσ.1 hw).symm
  · intro σ₁ hσ₁ σ₂ hσ₂ heq; rw [mem_filter] at hσ₁ hσ₂; funext w
    by_cases hw : w ∈ J
    · exact congrFun heq ⟨w, hw⟩
    · exact (congrFun hσ₁.2 ⟨w, hw⟩).trans (congrFun hσ₂.2 ⟨w, hw⟩).symm
  · intro c hc; rw [Fintype.mem_piFinset] at hc
    refine ⟨fun w ↦ if hw : w ∈ J then c ⟨w, hw⟩ else σ₀ ⟨w, hw⟩, ?_, by funext u; simp [u.2]⟩
    rw [mem_filter, mem_kColoringSet]
    refine ⟨fun a b hab ↦ ?_, by funext w; have hw : w.1 ∉ J := w.2; simp [hw]⟩
    by_cases ha : a ∈ J <;> by_cases hb : b ∈ J
    · exact (hJ ha hb (H.ne_of_adj hab) hab).elim
    · simpa [ha, hb] using ((mem_availColorsKOn.mp (hc ⟨a, ha⟩)) ⟨b, hb⟩ hab).symm
    · simpa [ha, hb] using (mem_availColorsKOn.mp (hc ⟨b, hb⟩)) ⟨a, ha⟩ hab.symm
    · simpa [ha, hb] using hσ₀ (u := ⟨a, ha⟩) (v := ⟨b, hb⟩) hab

private lemma main_simp_vertex_step {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {ε : ℝ} (hε1 : ε < 1) {Δ k t : ℕ} (ht1 : 1 ≤ t) (hkpos : (0 : ℝ) < (k : ℝ))
    {ℓ : ℝ} (hℓpos : 0 < ℓ) (hshort : (Δ : ℝ) * (t : ℝ) / ℓ ≤ ε * (k : ℝ) / 5)
    (hcc : ℓ ≤ (1 - ε / 5) * (k : ℝ) *
      Real.exp (-(1 + 1 / (t : ℝ)) * (Δ : ℝ) / ((1 - ε / 5) * (k : ℝ))))
    (htf : G.CliqueFree 3) (hdeg : ∀ v : V, G.degree v ≤ Δ) (v : V)
    (hHcol : (G.induce ({v}ᶜ : Set V)).Colorable k)
    (hHcard : ∀ u : ({v}ᶜ : Set V),
      ℓ * ((kColoringSet ((G.induce ({v}ᶜ : Set V)).induce ({u}ᶜ : Set _)) k).card : ℝ) ≤
        ((kColoringSet (G.induce ({v}ᶜ : Set V)) k).card : ℝ)) :
    ℓ * ((kColoringSet (G.induce ({v}ᶜ : Set V)) k).card : ℝ) ≤ ((kColoringSet G k).card : ℝ) := by
  classical
  let H := G.induce ({v}ᶜ : Set V); let cH := kColoringSet H k
  have hHpos : (0 : ℝ) < (cH.card : ℝ) := by
    exact_mod_cast (kColoringSet_nonempty_iff.mpr hHcol).card_pos
  let N : Finset ({v}ᶜ : Set V) := Finset.univ.filter (fun u : ({v}ᶜ : Set V) ↦ G.Adj v u.1)
  have hN_card : N.card ≤ Δ := by
    refine (?_ : N.card ≤ G.degree v).trans (hdeg v)
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_le_card_of_injOn Subtype.val (fun u hu ↦ by
      rw [Finset.mem_coe, mem_filter] at hu
      rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset]; exact hu.2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
  have hN_indep : H.IsIndepSet (N : Set ({v}ᶜ : Set V)) := fun u hu w hw _ hadj ↦ by
    simp only [Finset.mem_coe, N, mem_filter, mem_univ, true_and] at hu hw
    exact G.isIndepSet_neighborSet_of_triangleFree htf v hu hw (G.ne_of_adj hadj) hadj
  let X : (({v}ᶜ : Set V) → Fin k) → ℕ := fun σ ↦ (N.filter fun u ↦ availCountK H k σ u ≤ t).card
  have hexpX : (∑ σ ∈ cH, (X σ : ℝ)) / (cH.card : ℝ) ≤ (Δ : ℝ) * (t : ℝ) / ℓ := by
    simp_rw [show ∀ σ, (X σ : ℝ) = ∑ u ∈ N, if availCountK H k σ u ≤ t then (1 : ℝ) else 0 by
      intro σ; simp [X, Finset.sum_boole]]
    rw [Finset.sum_comm, Finset.sum_div]
    refine (Finset.sum_le_sum fun u _ ↦ by
      simpa [cH, Finset.sum_boole] using
        tail_short_list_bound H k t hℓpos hHcol u (hHcard u)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hN_card) (Nat.cast_nonneg t)) hℓpos.le
  let NC : Set ({v}ᶜ : Set V) := (N : Set ({v}ᶜ : Set V))ᶜ
  let Hrest := H.induce NC; let cR := kColoringSet Hrest k
  let resN : (({v}ᶜ : Set V) → Fin k) → (NC → Fin k) := fun σ w ↦ σ w.1
  let fib := fun σ₀ ↦ cH.filter (fun σ ↦ resN σ = σ₀)
  have hmapsN : ∀ σ ∈ cH, resN σ ∈ cR := fun σ hσ ↦
    mem_kColoringSet.mpr fun _ _ hab ↦ (mem_kColoringSet.mp hσ) hab
  let C' : ℝ := (1 + 1 / (t : ℝ)) * (N.card : ℝ)
  let X₀ : (NC → Fin k) → ℕ :=
    fun σ₀ ↦ (Finset.univ.filter fun u : N ↦ availCountKOn H k NC σ₀ u.1 ≤ t).card
  have hfib_bound : ∀ σ₀ ∈ cR, couponConvexFun C' ((k : ℝ) - (X₀ σ₀ : ℝ)) * ((fib σ₀).card : ℝ) ≤
      ∑ σ ∈ fib σ₀, (availCountKOn G k ({v}ᶜ : Set V) σ v : ℝ) := fun σ₀ hσ₀ ↦ by
    let L₀ : N → Finset (Fin k) := fun u ↦ availColorsKOn H k NC σ₀ u.1
    have hcard_eq : ((fib σ₀).card : ℝ) = ((Fintype.piFinset L₀).card : ℝ) := by
      simpa [fib, cH, resN, L₀] using
        sum_fiber_indepSet_eq H k hN_indep σ₀ hσ₀ (fun _ ↦ 1) (fun _ ↦ 1) (fun _ _ _ ↦ rfl)
    have hsum_eq : ∑ σ ∈ fib σ₀, (availCountKOn G k ({v}ᶜ : Set V) σ v : ℝ) =
        ∑ f ∈ Fintype.piFinset L₀, ((Finset.univ \ Finset.univ.image f).card : ℝ) :=
      sum_fiber_indepSet_eq H k hN_indep σ₀ hσ₀ _ _ fun σ _ _ ↦ by
        congr 1; rw [availCountKOn_def]; congr 1; ext c
        simp only [mem_availColorsKOn, mem_sdiff, mem_univ, true_and, mem_image, not_exists]
        exact ⟨fun hc u ↦ hc u.1 (mem_filter.mp u.2).2,
          fun hc u hu ↦ hc ⟨u, mem_filter.mpr ⟨mem_univ u, hu⟩⟩⟩
    rw [hcard_eq, hsum_eq]
    by_cases hne : (Fintype.piFinset L₀).Nonempty
    · have hL₀_ne : ∀ u : N, (L₀ u).Nonempty := by
        obtain ⟨f, hf⟩ := hne; exact fun u ↦ ⟨f u, Fintype.mem_piFinset.mp hf u⟩
      have hpi_pos : (0 : ℝ) < ((Fintype.piFinset L₀).card : ℝ) := by exact_mod_cast hne.card_pos
      have hdet := det_coupon_collector_finset_fin L₀ hL₀_ne ht1
      rw [Fintype.card_coe] at hdet
      have hmul := mul_le_mul_of_nonneg_right hdet hpi_pos.le
      rw [mul_comm (((Fintype.piFinset L₀).card : ℝ)⁻¹), mul_assoc,
        inv_mul_cancel₀ hpi_pos.ne', mul_one] at hmul
      simpa only [C', X₀, availCountKOn_def, L₀] using hmul
    · simp [Finset.not_nonempty_iff_eq_empty.mp hne]
  let w : (NC → Fin k) → ℝ := fun σ₀ ↦ ((fib σ₀).card : ℝ) / (cH.card : ℝ)
  have hw1 : ∑ σ₀ ∈ cR, w σ₀ = 1 := by
    have htot : ∑ σ₀ ∈ cR, ((fib σ₀).card : ℝ) = (cH.card : ℝ) := by
      exact_mod_cast (Finset.card_eq_sum_card_fiberwise hmapsN).symm
    dsimp [w]; rw [← Finset.sum_div, htot, div_self hHpos.ne']
  have havg_eq : ∑ σ₀ ∈ cR, w σ₀ * ((k : ℝ) - (X₀ σ₀ : ℝ)) =
      (k : ℝ) - (∑ σ ∈ cH, (X σ : ℝ)) / (cH.card : ℝ) := by
    simp_rw [mul_sub]; rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul]
    congr 1; dsimp [w]; simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]; congr 1
    rw [← Finset.sum_fiberwise_of_maps_to hmapsN]
    refine Finset.sum_congr rfl fun σ₀ _ ↦ ?_
    have hconst : ∀ σ ∈ fib σ₀, X σ = X₀ σ₀ := fun σ hσ ↦ by
      rw [mem_filter] at hσ
      have hav : ∀ u ∈ N, availCountKOn H k NC σ₀ u = availCountK H k σ u := fun u hu ↦ by
        rw [availCountKOn_def, availCountK_def, ← hσ.2]
        exact congrArg Finset.card (availColorsKOn_compl_of_isIndepSet hN_indep σ hu)
      exact Finset.card_bij (fun u hu ↦ ⟨u, (mem_filter.mp hu).1⟩)
        (fun u hu ↦ mem_filter.mpr
          ⟨mem_univ _, (hav u (mem_filter.mp hu).1).symm ▸ (mem_filter.mp hu).2⟩)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun u hu ↦ ⟨u.1, mem_filter.mpr ⟨u.2, hav u.1 u.2 ▸ (mem_filter.mp hu).2⟩, rfl⟩)
    rw [Finset.sum_congr rfl fun σ hσ ↦ by rw [hconst σ hσ], Finset.sum_const, nsmul_eq_mul]
  have hjensen := (convexOn_couponConvexFun (by positivity : 0 ≤ C')).map_sum_le
    (fun _ _ ↦ by dsimp [w]; positivity) hw1
    (p := fun σ₀ ↦ (k : ℝ) - (X₀ σ₀ : ℝ)) (fun _ _ ↦ Set.mem_univ _)
  simp only [smul_eq_mul] at hjensen; rw [havg_eq] at hjensen
  refine (le_div_iff₀ hHpos).mp ?_
  calc ℓ
      ≤ (1 - ε / 5) * (k : ℝ) *
          Real.exp (-(1 + 1 / (t : ℝ)) * (Δ : ℝ) / ((1 - ε / 5) * (k : ℝ))) := hcc
    _ = couponConvexFun ((1 + 1 / (t : ℝ)) * (Δ : ℝ)) ((1 - ε / 5) * (k : ℝ)) := by
        rw [couponConvexFun_of_pos (mul_pos (by linarith) hkpos)]; congr 2; ring
    _ ≤ couponConvexFun C' ((1 - ε / 5) * (k : ℝ)) := couponConvexFun_anti_left
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hN_card) (by positivity)) _
    _ ≤ couponConvexFun C' ((k : ℝ) - (∑ σ ∈ cH, (X σ : ℝ)) / (cH.card : ℝ)) :=
        monotone_couponConvexFun (by positivity) (by linarith)
    _ ≤ ∑ σ₀ ∈ cR, w σ₀ * couponConvexFun C' ((k : ℝ) - (X₀ σ₀ : ℝ)) := hjensen
    _ ≤ ∑ σ₀ ∈ cR, (∑ σ ∈ fib σ₀, (availCountKOn G k ({v}ᶜ : Set V) σ v : ℝ)) / (cH.card : ℝ) :=
        Finset.sum_le_sum fun σ₀ hσ₀ ↦ by
          dsimp [w]; rw [div_mul_eq_mul_div, mul_comm]
          exact div_le_div_of_nonneg_right (hfib_bound σ₀ hσ₀) hHpos.le
    _ = ((kColoringSet G k).card : ℝ) / (cH.card : ℝ) := by
        rw [← Finset.sum_div, Finset.sum_fiberwise_of_maps_to hmapsN]
        congr 1; exact_mod_cast (card_kColoringSet_eq_sum_delete G k v).symm

/-- Quantitative counting induction for triangle-free graphs (Section 1):
under the analytic bounds for `(ε, Δ, k)`, every finite triangle-free graph `G` of maximum degree
at most `Δ` is `k`-colourable and satisfies `|C_k(G)| ≥ Δ^(ε/2) * |C_k(G \ {v})|` for all `v`. -/
theorem main_simp_card_ge {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {Δ k : ℕ} (hΔ : 1 ≤ Δ)
    (hshort : (Δ : ℝ) * (Nat.ceil (5 / ε) : ℝ) / (Δ : ℝ) ^ (ε / 2) ≤ ε * (k : ℝ) / 5)
    (hcc : (Δ : ℝ) ^ (ε / 2) ≤ (1 - ε / 5) * (k : ℝ) *
      Real.exp (-(1 + 1 / (Nat.ceil (5 / ε) : ℝ)) * (Δ : ℝ) / ((1 - ε / 5) * (k : ℝ))))
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (htf : G.CliqueFree 3) (hdeg : ∀ v : V, G.degree v ≤ Δ) :
    G.Colorable k ∧
      ∀ v : V, (Δ : ℝ) ^ (ε / 2) * ((kColoringSet (G.induce ({v}ᶜ : Set V)) k).card : ℝ) ≤
        ((kColoringSet G k).card : ℝ) := by
  classical
  have hℓpos : 0 < (Δ : ℝ) ^ (ε / 2) :=
    Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < Δ by omega)) (ε / 2)
  have ht1 : 1 ≤ Nat.ceil (5 / ε) := Nat.lt_ceil.mpr (by rw [Nat.cast_zero]; positivity)
  have hkpos : (0 : ℝ) < (k : ℝ) := by
    by_contra hk0
    have hkzero : (k : ℝ) = 0 := le_antisymm (not_lt.mp hk0) (Nat.cast_nonneg k)
    rw [hkzero, mul_zero, zero_mul] at hcc; linarith
  induction hn : Fintype.card V generalizing V with
  | zero =>
    have : IsEmpty V := Fintype.card_eq_zero_iff.mp hn
    exact ⟨⟨SimpleGraph.Coloring.mk isEmptyElim (fun {u} ↦ isEmptyElim u)⟩, fun v ↦ isEmptyElim v⟩
  | succ n ih =>
    have hbound : ∀ v : V, (G.induce ({v}ᶜ : Set V)).Colorable k ∧
        (Δ : ℝ) ^ (ε / 2) * ((kColoringSet (G.induce ({v}ᶜ : Set V)) k).card : ℝ) ≤
          ((kColoringSet G k).card : ℝ) := fun v ↦ by
      have hHtf : (G.induce ({v}ᶜ : Set V)).CliqueFree 3 := fun s hs ↦
        htf (s.map ⟨Subtype.val, Subtype.val_injective⟩)
          ⟨fun _ hx _ hy hxy ↦ by
            obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
            obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
            exact hs.1 ha hb (fun h ↦ hxy (congrArg Subtype.val h)), by simpa using hs.2⟩
      obtain ⟨hHcol, hHcard⟩ := ih (G.induce ({v}ᶜ : Set V)) hHtf
        (fun u ↦ (degree_induce_le G ({v}ᶜ : Set V) u).trans (hdeg u.1))
        (card_compl_singleton_eq hn v)
      exact ⟨hHcol, main_simp_vertex_step G hε1 ht1 hkpos hℓpos hshort hcc htf hdeg v hHcol hHcard⟩
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨hH₀col, hH₀card⟩ := hbound (Classical.arbitrary V)
    have hH₀pos : (0 : ℝ) <
        ((kColoringSet (G.induce ({Classical.arbitrary V}ᶜ : Set V)) k).card : ℝ) := by
      exact_mod_cast (kColoringSet_nonempty_iff.mpr hH₀col).card_pos
    have hGpos : (0 : ℝ) < ((kColoringSet G k).card : ℝ) :=
      lt_of_lt_of_le (mul_pos hℓpos hH₀pos) hH₀card
    exact ⟨kColoringSet_nonempty_iff.mp (Finset.card_pos.mp (by exact_mod_cast hGpos)),
      fun v ↦ (hbound v).2⟩

/-- Simplified main theorem for triangle-free graphs (Section 1): for every `ε ∈ (0, 1)`, there
exists `Δ₀` such that for all `Δ ≥ Δ₀` and `k` with `Δ ≤ (1 - ε) k ln k`, every finite
triangle-free graph `G` of maximum degree at most `Δ` is `k`-colourable and satisfies
`E[ℓ_σ(v)] ≥ Δ^(ε/2)` for a uniformly random proper `k`-colouring `σ` of `G \ {v}`. -/
theorem main_simp (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ Δ₀ : ℕ, ∀ Δ ≥ Δ₀, ∀ k : ℕ, (Δ : ℝ) ≤ (1 - ε) * (k : ℝ) * Real.log (k : ℝ) →
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.CliqueFree 3 → (∀ v : V, G.degree v ≤ Δ) →
        G.Colorable k ∧
          ∀ v : V, (Δ : ℝ) ^ (ε / 2) ≤
            ∫ σ, (availCountKOn G k ({v}ᶜ : Set V) σ v : ℝ)
              ∂(uniformKColoringMeasure (G.induce ({v}ᶜ : Set V)) k) := by
  obtain ⟨Δ₀, hΔ₀2, hthr⟩ := exists_threshold_main_simp ε hε0 hε1
  refine ⟨Δ₀, fun Δ hΔ k hΔk V _ G _ htf hdeg ↦ ?_⟩
  obtain ⟨_, _, hshort, _, hcc⟩ := hthr Δ hΔ k hΔk
  obtain ⟨hcol, hcard⟩ := main_simp_card_ge hε0 hε1 (by omega) hshort hcc G htf hdeg
  refine ⟨hcol, fun v ↦ ?_⟩
  rw [expectation_availCountKOn_eq_div]
  obtain ⟨c⟩ := hcol
  exact (le_div_iff₀ (by exact_mod_cast (kColoringSet_nonempty_iff.mpr
    ⟨c.comp (SimpleGraph.Embedding.induce ({v}ᶜ : Set V)).toHom⟩).card_pos)).mpr (hcard v)

/-- Full-graph version of the simplified main theorem (Section 1): under the same hypotheses,
a uniformly random proper `k`-colouring `τ` of `G` satisfies `E[ℓ_τ(v)] ≥ Δ^(ε/2)` for every `v`. -/
theorem main_simp_full_graph (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ Δ₀ : ℕ, ∀ Δ ≥ Δ₀, ∀ k : ℕ, (Δ : ℝ) ≤ (1 - ε) * (k : ℝ) * Real.log (k : ℝ) →
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.CliqueFree 3 → (∀ v : V, G.degree v ≤ Δ) →
        G.Colorable k ∧
          ∀ v : V, (Δ : ℝ) ^ (ε / 2) ≤
            ∫ τ, (availCountK G k τ v : ℝ) ∂(uniformKColoringMeasure G k) := by
  obtain ⟨Δ₀, hmain⟩ := main_simp ε hε0 hε1
  refine ⟨Δ₀, fun Δ hΔ k hΔk V _ G _ htf hdeg ↦ ?_⟩
  obtain ⟨hcol, hdel⟩ := hmain Δ hΔ k hΔk G htf hdeg
  exact ⟨hcol, fun v ↦ (hdel v).trans (expectation_availCountK_ge_of_delete G k v hcol)⟩

end MainSimp

/-! ### Deterministic Good-Colouring Corollary (Section 3.1) -/

section GoodColoringCorollary

/-- Deterministic first-moment corollary of the Coupon-Collector Lemma (Section 3.1):
given `Δ` nonempty lists `L_1, ..., L_Δ ⊆ ℕ` of which at most `ε k / 5` have size at most
`5 / ε`, there exists a choice `σ(i) ∈ L_i` leaving at least `Δ^(ε/2)` unused colours in
`Finset.range k`. -/
theorem exists_good_coloring_of_few_short_lists (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ Δ₀ : ℕ, ∀ Δ ≥ Δ₀, ∀ k : ℕ, (Δ : ℝ) ≤ (1 - ε) * (k : ℝ) * Real.log (k : ℝ) →
      ∀ (L : Fin Δ → Finset ℕ), (∀ i : Fin Δ, (L i).Nonempty) →
        (Nat.card {i : Fin Δ | ((L i).card : ℝ) ≤ 5 / ε} : ℝ) ≤ ε * (k : ℝ) / 5 →
        ∃ σ : Fin Δ → ℕ, (∀ i : Fin Δ, σ i ∈ L i) ∧
          (Δ : ℝ) ^ (ε / 2) ≤ ((Finset.range k \ Finset.univ.image σ).card : ℝ) := by
  classical
  obtain ⟨Δ₀, _, hthr⟩ := exists_threshold_main_simp ε hε0 hε1
  refine ⟨Δ₀, fun Δ hΔ k hΔk L hL hshort ↦ ?_⟩
  obtain ⟨hk2, _, _, hcc, _⟩ := hthr Δ hΔ k hΔk
  let t : ℕ := Nat.floor (5 / ε)
  have ht1 : 1 ≤ t := Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ hε0]; linarith)
  have hshort_eq : (Finset.univ.filter fun i : Fin Δ ↦ (L i).card ≤ t).card =
      Nat.card {i : Fin Δ | ((L i).card : ℝ) ≤ 5 / ε} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; congr 1; ext i
    simp only [mem_filter, mem_univ, true_and, Set.mem_ofPred_eq, t,
      Nat.le_floor_iff (by positivity : (0 : ℝ) ≤ 5 / ε)]
  have hdet := det_coupon_collector_finset L hL (Finset.range k) ht1
  simp only [Finset.card_range, Fintype.card_fin, hshort_eq] at hdet
  have hcc_eq : (1 - ε / 5) * (k : ℝ) *
      Real.exp (-(1 + 1 / (t : ℝ)) * (Δ : ℝ) / ((1 - ε / 5) * (k : ℝ))) =
      couponConvexFun ((1 + 1 / (t : ℝ)) * (Δ : ℝ)) ((1 - ε / 5) * (k : ℝ)) := by
    rw [couponConvexFun_of_pos (mul_pos (by linarith) (by exact_mod_cast (show 0 < k by omega)))]
    congr 2; ring
  have havg : (Δ : ℝ) ^ (ε / 2) ≤ ((Fintype.piFinset L).card : ℝ)⁻¹ *
      ∑ σ ∈ Fintype.piFinset L, ((Finset.range k \ Finset.univ.image σ).card : ℝ) :=
    (hcc.trans_eq hcc_eq).trans <|
      (monotone_couponConvexFun (by positivity) (by linarith)).trans hdet
  have hpi_ne : (Fintype.piFinset L).Nonempty :=
    ⟨fun i ↦ (hL i).choose, Fintype.mem_piFinset.mpr fun i ↦ (hL i).choose_spec⟩
  have hpi_pos : (0 : ℝ) < ((Fintype.piFinset L).card : ℝ) := by exact_mod_cast hpi_ne.card_pos
  have hsum_ge : ∑ _σ ∈ Fintype.piFinset L, (Δ : ℝ) ^ (ε / 2) ≤
      ∑ σ ∈ Fintype.piFinset L, ((Finset.range k \ Finset.univ.image σ).card : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have hmul := mul_le_mul_of_nonneg_left havg hpi_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hpi_pos.ne', one_mul] at hmul
  obtain ⟨σ, hσ_mem, hσ_ge⟩ := Finset.exists_le_of_sum_le hpi_ne hsum_ge
  exact ⟨σ, Fintype.mem_piFinset.mp hσ_mem, hσ_ge⟩

/-- `Fin k` version of `exists_good_coloring_of_few_short_lists`: given `Δ` nonempty lists
`L_1, ..., L_Δ ⊆ Fin k` with at most `ε k / 5` lists of size at most `5 / ε`, there exists
`σ : Fin Δ → Fin k` with `σ i ∈ L i` leaving at least `Δ^(ε/2)` unused colours in `Fin k`. -/
theorem exists_good_coloring_fin_of_few_short_lists (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ Δ₀ : ℕ, ∀ Δ ≥ Δ₀, ∀ k : ℕ, (Δ : ℝ) ≤ (1 - ε) * (k : ℝ) * Real.log (k : ℝ) →
      ∀ (L : Fin Δ → Finset (Fin k)), (∀ i : Fin Δ, (L i).Nonempty) →
        (Nat.card {i : Fin Δ | ((L i).card : ℝ) ≤ 5 / ε} : ℝ) ≤ ε * (k : ℝ) / 5 →
        ∃ σ : Fin Δ → Fin k, (∀ i : Fin Δ, σ i ∈ L i) ∧
          (Δ : ℝ) ^ (ε / 2) ≤ ((Finset.univ \ Finset.univ.image σ).card : ℝ) := by
  classical
  obtain ⟨Δ₀, hgood⟩ := exists_good_coloring_of_few_short_lists ε hε0 hε1
  refine ⟨Δ₀, fun Δ hΔ k hΔk L hL hshort ↦ ?_⟩
  let L' : Fin Δ → Finset ℕ := fun i ↦ (L i).map Fin.valEmbedding
  have hL'_card : ∀ i : Fin Δ, (L' i).card = (L i).card := fun i ↦ Finset.card_map _
  obtain ⟨σ', hσ'L, hσ'card⟩ := hgood Δ hΔ k hΔk L' (fun i ↦ (hL i).map)
    (by simpa only [hL'_card] using hshort)
  have hlt : ∀ i : Fin Δ, σ' i < k := fun i ↦ by
    obtain ⟨c, _, hc⟩ := Finset.mem_map.mp (hσ'L i); exact hc ▸ c.isLt
  let σ : Fin Δ → Fin k := fun i ↦ ⟨σ' i, hlt i⟩
  refine ⟨σ, fun i ↦ ?_, by rwa [card_compl_image_fin_eq_range σ]⟩
  obtain ⟨c, hcL, hc⟩ := Finset.mem_map.mp (hσ'L i)
  exact (show σ i = c from Fin.ext hc.symm) ▸ hcL

end GoodColoringCorollary

end Papers.arxiv_2303_15367
