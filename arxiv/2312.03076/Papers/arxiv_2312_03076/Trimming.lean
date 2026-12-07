module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Iyer, Anup Rao, "XOR Lemmas for
   Communication via Marginal Information", arXiv:2312.03076v3, https://arxiv.org/abs/2312.03076v3.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03076.Defs
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Trimming and Advantage-Preserving Subrectangles

This module formalizes Section 5 (`trimming.tex`, `argmax.tex`) of Iyer and Rao, *XOR Lemmas for
Communication via Marginal Information* (arXiv:2312.03076):

* `trimming_lemma` (`lem:trimming-1`, `trimming.tex:4-7`): iterative rectangular trimming.
* `adv_preserving` (`lem:adv-preserving`, `argmax.tex:4-10`): advantage preservation inside a
  maximizing rectangle.
* `adv_preserving_split` (`lem:advantage-preserving-1`, `argmax.tex:79-87`): pointwise advantage
  preservation for $w = (x_1, y_2, m)$ inside a maximizing $w$-determined set.
-/

public section

namespace Papers.arxiv_2312_03076

open Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal

/-! ### Elementary real inequalities used in advantage preservation -/

section RealHelpers

/-- Convexity bound $2^\delta \le 1 + \delta$ for $\delta \in [0, 1]$. -/
theorem two_rpow_le_one_add {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    (2 : ℝ) ^ δ ≤ 1 + δ := by
  have h2 : (2 : ℝ) ^ δ = Real.exp (δ * Real.log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (Real.log 2))
    (sub_nonneg.mpr h1) h0 (sub_add_cancel 1 δ)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero,
    Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h
  rw [h2]
  linarith

/-- Bernoulli/concavity bound $(1 - t)^\gamma \le 1 - \gamma t$ for $t, \gamma \in [0, 1]$. -/
theorem one_sub_rpow_le {t γ : ℝ} (_ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (1 - t) ^ γ ≤ 1 - γ * t := by
  have h := Real.geom_mean_le_arith_mean2_weighted hγ0 (sub_nonneg.mpr hγ1)
    (sub_nonneg.mpr ht1) zero_le_one (add_sub_cancel γ 1)
  rw [Real.one_rpow, mul_one] at h
  linarith

/-- Power-mean / Hölder bound for two nonnegative reals:
$a^{1 - \delta} + b^{1 - \delta} \le 2^\delta (a + b)^{1 - \delta}$ for $a, b \ge 0$,
$\delta \in [0, 1]$. -/
theorem rpow_add_rpow_le_two_rpow_mul {a b δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    a ^ (1 - δ) + b ^ (1 - δ) ≤ (2 : ℝ) ^ δ * (a + b) ^ (1 - δ) := by
  by_cases hδ1 : δ = 1
  · subst hδ1
    simp only [sub_self, Real.rpow_zero, Real.rpow_one]
    norm_num
  · by_cases hab : a + b = 0
    · have ha0 : a = 0 := by linarith
      have hb0 : b = 0 := by linarith
      have hne : (1 - δ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hδ1)
      simp [ha0, hb0, Real.zero_rpow hne]
    · have hab_pos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hab)
      have h1δ_nonneg : 0 ≤ 1 - δ := sub_nonneg.mpr h1
      have h2_pos : (0 : ℝ) < (2 : ℝ) ^ δ := Real.rpow_pos_of_pos (by norm_num) δ
      have hab_rpow_pos : 0 < (a + b) ^ (1 - δ) := Real.rpow_pos_of_pos hab_pos (1 - δ)
      have hA := Real.geom_mean_le_arith_mean2_weighted h1δ_nonneg h0
        (div_nonneg ha hab_pos.le) (by norm_num : (0 : ℝ) ≤ 1 / 2) (sub_add_cancel 1 δ)
      have hB := Real.geom_mean_le_arith_mean2_weighted h1δ_nonneg h0
        (div_nonneg hb hab_pos.le) (by norm_num : (0 : ℝ) ≤ 1 / 2) (sub_add_cancel 1 δ)
      have hsum : (a / (a + b)) ^ (1 - δ) * (1 / 2 : ℝ) ^ δ +
          (b / (a + b)) ^ (1 - δ) * (1 / 2 : ℝ) ^ δ ≤ 1 := by
        have hadd := add_le_add hA hB
        have hcancel : (1 - δ) * (a / (a + b)) + δ * (1 / 2) +
            ((1 - δ) * (b / (a + b)) + δ * (1 / 2)) = 1 := by
          field_simp [hab_pos.ne']
          ring
        linarith
      rw [Real.div_rpow ha hab_pos.le, Real.div_rpow hb hab_pos.le,
        Real.div_rpow zero_le_one (by norm_num : (0 : ℝ) ≤ 2), Real.one_rpow] at hsum
      have hmul : (a ^ (1 - δ) + b ^ (1 - δ)) / ((2 : ℝ) ^ δ * (a + b) ^ (1 - δ)) ≤ 1 := by
        calc
          (a ^ (1 - δ) + b ^ (1 - δ)) / ((2 : ℝ) ^ δ * (a + b) ^ (1 - δ))
            = a ^ (1 - δ) / (a + b) ^ (1 - δ) * (1 / (2 : ℝ) ^ δ) +
              b ^ (1 - δ) / (a + b) ^ (1 - δ) * (1 / (2 : ℝ) ^ δ) := by
                field_simp [h2_pos.ne', hab_rpow_pos.ne']
          _ ≤ 1 := hsum
      exact (div_le_one (mul_pos h2_pos hab_rpow_pos)).mp hmul

end RealHelpers

/-! ### Lemma `lem:trimming-1` (`trimming.tex:4-7`) -/

section Trimming

variable {X Y M : Type*} [Fintype X] [Fintype Y] [Fintype M]

private def rectOfSets (A : Finset (X × M)) (B : Finset (Y × M)) (C : Finset M) :
    Set (X × Y × M) :=
  { t | (t.1, t.2.2) ∈ A ∧ (t.2.1, t.2.2) ∈ B ∧ t.2.2 ∈ C }

omit [Fintype X] [Fintype Y] [Fintype M] in
private theorem isRectangularSet_rectOfSets (A : Finset (X × M)) (B : Finset (Y × M))
    (C : Finset M) : IsRectangularSet (rectOfSets A B C) := by
  refine ⟨{ xm | xm ∈ A ∧ xm.2 ∈ C }, { ym | ym ∈ B }, fun x y m => ?_⟩
  simp only [rectOfSets, Set.mem_ofPred_eq]
  tauto

omit [Fintype X] [Fintype Y] [Fintype M] in
/-- **Lemma (`lem:trimming-1`, `trimming.tex:4-7`)**:
For every $0 < \kappa < 1$ and distributions $a(xym), b(xym)$, there exists a rectangular set $T$
such that $a(T) \ge 1 - 3\kappa$ and for every $(x, y, m) \in T$ (with $a(T) > 0$),
$a(xm \mid T) \ge \kappa \, b(xm)$, $a(ym \mid T) \ge \kappa \, b(ym)$, and
$a(m \mid T) \ge \kappa \, a(m)$. -/
theorem trimming_lemma [Finite X] [Finite Y] [Finite M] (a b : PMF (X × Y × M))
    {κ : ℝ} (hκ0 : 0 < κ) (_hκ1 : κ < 1) :
    ∃ T : Set (X × Y × M), IsRectangularSet T ∧
      1 - 3 * κ ≤ (a.toOuterMeasure T).toReal ∧
      ∀ (hne : ∃ t ∈ T, t ∈ a.support),
        ∀ x y m, (x, y, m) ∈ T →
          κ * (margXM b (x, m)).toReal ≤ (margXM (a.filter T hne) (x, m)).toReal ∧
          κ * (margYM b (y, m)).toReal ≤ (margYM (a.filter T hne) (y, m)).toReal ∧
          κ * (margM a m).toReal ≤ (margM (a.filter T hne) m).toReal := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  have := Fintype.ofFinite M
  -- Strong induction on A.card + B.card + C.card maintaining the deleted-mass invariant
  have hstep : ∀ (n : ℕ) (A delA : Finset (X × M)) (B delB : Finset (Y × M)) (C delC : Finset M),
      A.card + B.card + C.card = n →
      Disjoint A delA → Disjoint B delB → Disjoint C delC →
      (a.toOuterMeasure (rectOfSets A B C)ᶜ).toReal ≤
        κ * (∑ xm ∈ delA, (margXM b xm).toReal) +
        κ * (∑ ym ∈ delB, (margYM b ym).toReal) +
        κ * (∑ m ∈ delC, (margM a m).toReal) →
      ∃ A' B' C',
        (a.toOuterMeasure (rectOfSets A' B' C')ᶜ).toReal ≤
          κ * (∑ xm : X × M, (margXM b xm).toReal) +
          κ * (∑ ym : Y × M, (margYM b ym).toReal) +
          κ * (∑ m : M, (margM a m).toReal) ∧
        ∀ (hne : ∃ t ∈ rectOfSets A' B' C', t ∈ a.support),
          ∀ x y m, (x, y, m) ∈ rectOfSets A' B' C' →
            κ * (margXM b (x, m)).toReal ≤
              (margXM (a.filter (rectOfSets A' B' C') hne) (x, m)).toReal ∧
            κ * (margYM b (y, m)).toReal ≤
              (margYM (a.filter (rectOfSets A' B' C') hne) (y, m)).toReal ∧
            κ * (margM a m).toReal ≤
              (margM (a.filter (rectOfSets A' B' C') hne) m).toReal := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro A delA B delB C delC hcard hdisjA hdisjB hdisjC hinv
      by_cases hne : ∃ t ∈ rectOfSets A B C, t ∈ a.support
      · set T := rectOfSets A B C
        set aT := a.filter T hne
        have hTpos : 0 < (a.toOuterMeasure T).toReal :=
          (PMF.toOuterMeasure_toReal_pos_iff a T).mpr hne
        have hTle : (a.toOuterMeasure T).toReal ≤ 1 := by
          have := PMF.toOuterMeasure_toReal_add_compl a T
          have : 0 ≤ (a.toOuterMeasure Tᶜ).toReal := ENNReal.toReal_nonneg
          linarith
        by_cases hbadA : ∃ xm ∈ A, (margXM aT xm).toReal < κ * (margXM b xm).toReal
        · obtain ⟨⟨x₀, m₀⟩, hmem, hlt⟩ := hbadA
          have hcard' : (A.erase (x₀, m₀)).card + B.card + C.card < n := by
            have := Finset.card_erase_lt_of_mem hmem
            omega
          have hnew_compl : (a.toOuterMeasure (rectOfSets (A.erase (x₀, m₀)) B C)ᶜ).toReal ≤
              (a.toOuterMeasure Tᶜ).toReal + κ * (margXM b (x₀, m₀)).toReal := by
            have hdiff : (a.toOuterMeasure (rectOfSets (A.erase (x₀, m₀)) B C)ᶜ).toReal -
                (a.toOuterMeasure Tᶜ).toReal =
                (a.toOuterMeasure T).toReal * (margXM aT (x₀, m₀)).toReal := by
              have h1 := PMF.toOuterMeasure_toReal_add_compl a T
              have h2 := PMF.toOuterMeasure_toReal_add_compl a (rectOfSets (A.erase (x₀, m₀)) B C)
              rw [margXM_apply_toReal]
              simp only [aT, PMF.filter_apply_toReal a T hne]
              rw [Finset.mul_sum]
              have hsimp : (∑ y : Y, (a.toOuterMeasure T).toReal *
                  (if (x₀, y, m₀) ∈ T then (a (x₀, y, m₀)).toReal / (a.toOuterMeasure T).toReal
                    else 0)) =
                  ∑ y : Y, if (x₀, y, m₀) ∈ T then (a (x₀, y, m₀)).toReal else 0 := by
                refine Finset.sum_congr rfl fun y _ => ?_
                split_ifs
                · exact mul_div_cancel₀ _ hTpos.ne'
                · simp
              rw [hsimp]
              rw [PMF.toOuterMeasure_apply_toReal, PMF.toOuterMeasure_apply_toReal] at h1 h2 ⊢
              have hsplit : (∑ t : X × Y × M, if t ∈ T then (a t).toReal else 0) -
                  (∑ t : X × Y × M, if t ∈ rectOfSets (A.erase (x₀, m₀)) B C then
                    (a t).toReal else 0) =
                  ∑ y : Y, if (x₀, y, m₀) ∈ T then (a (x₀, y, m₀)).toReal else 0 := by
                rw [← Finset.sum_sub_distrib]
                simp only [Fintype.sum_prod_type]
                rw [Finset.sum_eq_single x₀]
                · refine Finset.sum_congr rfl fun y _ => ?_
                  rw [Finset.sum_eq_single m₀]
                  · simp only [T, rectOfSets, Set.mem_ofPred_eq, Finset.mem_erase,
                      ne_eq, not_true_eq_false, false_and, ↓reduceIte, sub_zero]
                  · intro m' _ hm'
                    simp [T, rectOfSets, Finset.mem_erase, hm']
                  · intro h; exact absurd (Finset.mem_univ m₀) h
                · intro x' _ hx'
                  refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun m' _ => ?_
                  simp [T, rectOfSets, Finset.mem_erase, hx']
                · intro h; exact absurd (Finset.mem_univ x₀) h
              linarith
            have hmul : (a.toOuterMeasure T).toReal * (margXM aT (x₀, m₀)).toReal ≤
                (margXM aT (x₀, m₀)).toReal :=
              mul_le_of_le_one_left ENNReal.toReal_nonneg hTle
            linarith
          have hnotmem : (x₀, m₀) ∉ delA := Finset.disjoint_left.mp hdisjA hmem
          have hinv' : (a.toOuterMeasure (rectOfSets (A.erase (x₀, m₀)) B C)ᶜ).toReal ≤
              κ * (∑ xm ∈ insert (x₀, m₀) delA, (margXM b xm).toReal) +
              κ * (∑ ym ∈ delB, (margYM b ym).toReal) +
              κ * (∑ m ∈ delC, (margM a m).toReal) := by
            rw [Finset.sum_insert hnotmem, mul_add]
            linarith
          have hdisjA' : Disjoint (A.erase (x₀, m₀)) (insert (x₀, m₀) delA) :=
            Finset.disjoint_left.mpr fun w hw1 hw2 => by
              rcases Finset.mem_insert.mp hw2 with rfl | hw2
              · exact (Finset.mem_erase.mp hw1).1 rfl
              · exact Finset.disjoint_left.mp hdisjA (Finset.mem_erase.mp hw1).2 hw2
          exact ih _ hcard' (A.erase (x₀, m₀)) (insert (x₀, m₀) delA) B delB C delC rfl
            hdisjA' hdisjB hdisjC hinv'
        · by_cases hbadB : ∃ ym ∈ B, (margYM aT ym).toReal < κ * (margYM b ym).toReal
          · obtain ⟨⟨y₀, m₀⟩, hmem, hlt⟩ := hbadB
            have hcard' : A.card + (B.erase (y₀, m₀)).card + C.card < n := by
              have := Finset.card_erase_lt_of_mem hmem
              omega
            have hnew_compl : (a.toOuterMeasure (rectOfSets A (B.erase (y₀, m₀)) C)ᶜ).toReal ≤
                (a.toOuterMeasure Tᶜ).toReal + κ * (margYM b (y₀, m₀)).toReal := by
              have hdiff : (a.toOuterMeasure (rectOfSets A (B.erase (y₀, m₀)) C)ᶜ).toReal -
                  (a.toOuterMeasure Tᶜ).toReal =
                  (a.toOuterMeasure T).toReal * (margYM aT (y₀, m₀)).toReal := by
                have h1 := PMF.toOuterMeasure_toReal_add_compl a T
                have h2 := PMF.toOuterMeasure_toReal_add_compl a
                  (rectOfSets A (B.erase (y₀, m₀)) C)
                rw [margYM_apply_toReal]
                simp only [aT, PMF.filter_apply_toReal a T hne]
                rw [Finset.mul_sum]
                have hsimp : (∑ x : X, (a.toOuterMeasure T).toReal *
                    (if (x, y₀, m₀) ∈ T then (a (x, y₀, m₀)).toReal / (a.toOuterMeasure T).toReal
                      else 0)) =
                    ∑ x : X, if (x, y₀, m₀) ∈ T then (a (x, y₀, m₀)).toReal else 0 := by
                  refine Finset.sum_congr rfl fun x _ => ?_
                  split_ifs
                  · exact mul_div_cancel₀ _ hTpos.ne'
                  · simp
                rw [hsimp]
                rw [PMF.toOuterMeasure_apply_toReal, PMF.toOuterMeasure_apply_toReal] at h1 h2 ⊢
                have hsplit : (∑ t : X × Y × M, if t ∈ T then (a t).toReal else 0) -
                    (∑ t : X × Y × M, if t ∈ rectOfSets A (B.erase (y₀, m₀)) C then
                      (a t).toReal else 0) =
                    ∑ x : X, if (x, y₀, m₀) ∈ T then (a (x, y₀, m₀)).toReal else 0 := by
                  rw [← Finset.sum_sub_distrib]
                  simp only [Fintype.sum_prod_type]
                  refine Finset.sum_congr rfl fun x _ => ?_
                  rw [Finset.sum_eq_single y₀]
                  · rw [Finset.sum_eq_single m₀]
                    · simp only [T, rectOfSets, Set.mem_ofPred_eq, Finset.mem_erase,
                        ne_eq, not_true_eq_false, false_and, and_false, ↓reduceIte, sub_zero]
                    · intro m' _ hm'
                      have hne_pair : (y₀, m') ≠ (y₀, m₀) := fun heq => hm' (Prod.mk.inj heq).2
                      simp [T, rectOfSets, Finset.mem_erase, hne_pair]
                    · intro h; exact absurd (Finset.mem_univ m₀) h
                  · intro y' _ hy'
                    refine Finset.sum_eq_zero fun m' _ => ?_
                    have hne_pair : (y', m') ≠ (y₀, m₀) := fun heq => hy' (Prod.mk.inj heq).1
                    simp [T, rectOfSets, Finset.mem_erase, hne_pair]
                  · intro h; exact absurd (Finset.mem_univ y₀) h
                linarith
              have hmul : (a.toOuterMeasure T).toReal * (margYM aT (y₀, m₀)).toReal ≤
                  (margYM aT (y₀, m₀)).toReal :=
                mul_le_of_le_one_left ENNReal.toReal_nonneg hTle
              linarith
            have hnotmem : (y₀, m₀) ∉ delB := Finset.disjoint_left.mp hdisjB hmem
            have hinv' : (a.toOuterMeasure (rectOfSets A (B.erase (y₀, m₀)) C)ᶜ).toReal ≤
                κ * (∑ xm ∈ delA, (margXM b xm).toReal) +
                κ * (∑ ym ∈ insert (y₀, m₀) delB, (margYM b ym).toReal) +
                κ * (∑ m ∈ delC, (margM a m).toReal) := by
              rw [Finset.sum_insert hnotmem, mul_add]
              linarith
            have hdisjB' : Disjoint (B.erase (y₀, m₀)) (insert (y₀, m₀) delB) :=
              Finset.disjoint_left.mpr fun w hw1 hw2 => by
                rcases Finset.mem_insert.mp hw2 with rfl | hw2
                · exact (Finset.mem_erase.mp hw1).1 rfl
                · exact Finset.disjoint_left.mp hdisjB (Finset.mem_erase.mp hw1).2 hw2
            exact ih _ hcard' A delA (B.erase (y₀, m₀)) (insert (y₀, m₀) delB) C delC rfl
              hdisjA hdisjB' hdisjC hinv'
          · by_cases hbadC : ∃ m ∈ C, (margM aT m).toReal < κ * (margM a m).toReal
            · obtain ⟨m₀, hmem, hlt⟩ := hbadC
              have hcard' : A.card + B.card + (C.erase m₀).card < n := by
                have := Finset.card_erase_lt_of_mem hmem
                omega
              have hnew_compl : (a.toOuterMeasure (rectOfSets A B (C.erase m₀))ᶜ).toReal ≤
                  (a.toOuterMeasure Tᶜ).toReal + κ * (margM a m₀).toReal := by
                have hdiff : (a.toOuterMeasure (rectOfSets A B (C.erase m₀))ᶜ).toReal -
                    (a.toOuterMeasure Tᶜ).toReal =
                    (a.toOuterMeasure T).toReal * (margM aT m₀).toReal := by
                  have h1 := PMF.toOuterMeasure_toReal_add_compl a T
                  have h2 := PMF.toOuterMeasure_toReal_add_compl a (rectOfSets A B (C.erase m₀))
                  rw [margM_apply_toReal]
                  simp only [aT, PMF.filter_apply_toReal a T hne]
                  rw [Finset.mul_sum]
                  have hsimp : (∑ x : X, (a.toOuterMeasure T).toReal * ∑ y : Y,
                      (if (x, y, m₀) ∈ T then (a (x, y, m₀)).toReal / (a.toOuterMeasure T).toReal
                        else 0)) =
                      ∑ x : X, ∑ y : Y, if (x, y, m₀) ∈ T then (a (x, y, m₀)).toReal else 0 := by
                    refine Finset.sum_congr rfl fun x _ => ?_
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun y _ => ?_
                    split_ifs
                    · exact mul_div_cancel₀ _ hTpos.ne'
                    · simp
                  rw [hsimp]
                  rw [PMF.toOuterMeasure_apply_toReal, PMF.toOuterMeasure_apply_toReal] at h1 h2 ⊢
                  have hsplit : (∑ t : X × Y × M, if t ∈ T then (a t).toReal else 0) -
                      (∑ t : X × Y × M, if t ∈ rectOfSets A B (C.erase m₀) then
                        (a t).toReal else 0) =
                      ∑ x : X, ∑ y : Y, if (x, y, m₀) ∈ T then (a (x, y, m₀)).toReal else 0 := by
                    rw [← Finset.sum_sub_distrib]
                    simp only [Fintype.sum_prod_type]
                    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
                    rw [Finset.sum_eq_single m₀]
                    · simp only [T, rectOfSets, Set.mem_ofPred_eq, Finset.mem_erase,
                        ne_eq, not_true_eq_false, false_and, and_false, ↓reduceIte, sub_zero]
                    · intro m' _ hm'
                      simp [T, rectOfSets, Finset.mem_erase, hm']
                    · intro h; exact absurd (Finset.mem_univ m₀) h
                  linarith
                have hmul : (a.toOuterMeasure T).toReal * (margM aT m₀).toReal ≤
                    (margM aT m₀).toReal :=
                  mul_le_of_le_one_left ENNReal.toReal_nonneg hTle
                linarith
              have hnotmem : m₀ ∉ delC := Finset.disjoint_left.mp hdisjC hmem
              have hinv' : (a.toOuterMeasure (rectOfSets A B (C.erase m₀))ᶜ).toReal ≤
                  κ * (∑ xm ∈ delA, (margXM b xm).toReal) +
                  κ * (∑ ym ∈ delB, (margYM b ym).toReal) +
                  κ * (∑ m ∈ insert m₀ delC, (margM a m).toReal) := by
                rw [Finset.sum_insert hnotmem, mul_add]
                linarith
              have hdisjC' : Disjoint (C.erase m₀) (insert m₀ delC) :=
                Finset.disjoint_left.mpr fun w hw1 hw2 => by
                  rcases Finset.mem_insert.mp hw2 with rfl | hw2
                  · exact (Finset.mem_erase.mp hw1).1 rfl
                  · exact Finset.disjoint_left.mp hdisjC (Finset.mem_erase.mp hw1).2 hw2
              exact ih _ hcard' A delA B delB (C.erase m₀) (insert m₀ delC) rfl
                hdisjA hdisjB hdisjC' hinv'
            · -- Termination: no violations remain
              push Not at hbadA hbadB hbadC
              refine ⟨A, B, C, ?_, ?_⟩
              · have hA_le : ∑ xm ∈ delA, (margXM b xm).toReal ≤
                    ∑ xm : X × M, (margXM b xm).toReal :=
                  Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg
                have hB_le : ∑ ym ∈ delB, (margYM b ym).toReal ≤
                    ∑ ym : Y × M, (margYM b ym).toReal :=
                  Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg
                have hC_le : ∑ m ∈ delC, (margM a m).toReal ≤
                    ∑ m : M, (margM a m).toReal :=
                  Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg
                have h1 := mul_le_mul_of_nonneg_left hA_le hκ0.le
                have h2 := mul_le_mul_of_nonneg_left hB_le hκ0.le
                have h3 := mul_le_mul_of_nonneg_left hC_le hκ0.le
                linarith
              · intro _ x y m hmem
                exact ⟨hbadA (x, m) hmem.1, hbadB (y, m) hmem.2.1, hbadC m hmem.2.2⟩
      · -- Empty support intersection: vacuous
        refine ⟨A, B, C, ?_, fun hne' => absurd hne' hne⟩
        have hA_le : ∑ xm ∈ delA, (margXM b xm).toReal ≤
            ∑ xm : X × M, (margXM b xm).toReal :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg
        have hB_le : ∑ ym ∈ delB, (margYM b ym).toReal ≤
            ∑ ym : Y × M, (margYM b ym).toReal :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg
        have hC_le : ∑ m ∈ delC, (margM a m).toReal ≤
            ∑ m : M, (margM a m).toReal :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg
        have h1 := mul_le_mul_of_nonneg_left hA_le hκ0.le
        have h2 := mul_le_mul_of_nonneg_left hB_le hκ0.le
        have h3 := mul_le_mul_of_nonneg_left hC_le hκ0.le
        linarith
  -- Apply with initial universe sets
  have hinit : (a.toOuterMeasure (rectOfSets Finset.univ Finset.univ Finset.univ)ᶜ).toReal ≤
      κ * (∑ xm ∈ (∅ : Finset (X × M)), (margXM b xm).toReal) +
      κ * (∑ ym ∈ (∅ : Finset (Y × M)), (margYM b ym).toReal) +
      κ * (∑ m ∈ (∅ : Finset M), (margM a m).toReal) := by
    have huniv : rectOfSets (Finset.univ : Finset (X × M))
        (Finset.univ : Finset (Y × M)) (Finset.univ : Finset M) = Set.univ := by
      ext t; simp [rectOfSets]
    rw [huniv, Set.compl_univ, MeasureTheory.measure_empty, ENNReal.toReal_zero]
    simp
  obtain ⟨A', B', C', hcompl, hbounds⟩ :=
    hstep _ Finset.univ ∅ Finset.univ ∅ Finset.univ ∅ rfl
      (Finset.disjoint_empty_right _) (Finset.disjoint_empty_right _)
      (Finset.disjoint_empty_right _) hinit
  refine ⟨rectOfSets A' B' C', isRectangularSet_rectOfSets A' B' C', ?_, hbounds⟩
  have hsum := PMF.toOuterMeasure_toReal_add_compl a (rectOfSets A' B' C')
  rw [PMF.sum_toReal, PMF.sum_toReal, PMF.sum_toReal] at hcompl
  linarith

end Trimming

/-! ### Advantage-preserving subrectangles (`argmax.tex`) -/

section AdvPreserving

variable {X Y M : Type*} [Fintype X] [Fintype Y] [Fintype M]

/-- Objective $v(Q)^\delta \cdot \mathbb{E}_{v(m \mid Q)}|\mathbb{E}_{v(xy \mid mQ)}[(-1)^h]|$,
defined as $0$ when $v(Q) = 0$. -/
@[expose] noncomputable def rectAdvObjective (v : PMF (X × Y × M)) (h : X → Y → Bool) (δ : ℝ)
    (Q : Set (X × Y × M)) : ℝ :=
  @dite _ (∃ t ∈ Q,
    t ∈ v.support) (Classical.propDecidable _)
      (fun hne => (v.toOuterMeasure Q).toReal ^ δ * expectedCondAdv (v.filter Q hne) h) (fun _ => 0)

theorem rectAdvObjective_nonneg (v : PMF (X × Y × M)) (h : X → Y → Bool) (δ : ℝ)
    (Q : Set (X × Y × M)) : 0 ≤ rectAdvObjective v h δ Q := by
  classical
  unfold rectAdvObjective
  split_ifs with hne
  · refine mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) ?_
    exact Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _)
  · exact le_rfl

/-- Existence of a rectangular set maximizing `rectAdvObjective v h δ`. -/
theorem exists_max_rectAdvObjective (v : PMF (X × Y × M)) (h : X → Y → Bool) (δ : ℝ) :
    ∃ R : Set (X × Y × M), IsRectangularSet R ∧
      ∀ Q : Set (X × Y × M), IsRectangularSet Q →
        rectAdvObjective v h δ Q ≤ rectAdvObjective v h δ R := by
  classical
  let s : Finset (Finset (X × Y × M)) :=
    Finset.univ.filter fun F => IsRectangularSet (F : Set (X × Y × M))
  have hs : s.Nonempty := by
    refine ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simpa only [Finset.coe_univ] using isRectangularSet_univ (X := X) (Y := Y) (M := M)
  obtain ⟨Fmax, hFmax_mem, hFmax⟩ :=
    Finset.exists_max_image s (fun F => rectAdvObjective v h δ (F : Set (X × Y × M))) hs
  refine ⟨(Fmax : Set (X × Y × M)), (Finset.mem_filter.mp hFmax_mem).2, fun Q hQ => ?_⟩
  let FQ : Finset (X × Y × M) := Set.toFinset Q
  have hFQ_eq : (FQ : Set (X × Y × M)) = Q := Set.coe_toFinset Q
  have hFQ_mem : FQ ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hFQ_eq.symm ▸ hQ⟩
  simpa only [hFQ_eq] using hFmax FQ hFQ_mem

/-- Helper expressing `v(Q) * expectedCondAdv (v.filter Q) h` as an unnormalized sum over `m`. -/
private theorem mul_expectedCondAdv_filter_eq (v : PMF (X × Y × M)) (h : X → Y → Bool)
    (Q : Set (X × Y × M)) (hne : ∃ t ∈ Q, t ∈ v.support) :
    (v.toOuterMeasure Q).toReal * expectedCondAdv (v.filter Q hne) h =
      ∑ m : M, |∑ x : X, ∑ y : Y,
        (@ite _ ((x, y, m) ∈ Q) (Classical.propDecidable _) ((v (x, y,
          m)).toReal) (0)) * boolSign (h x y)| := by
  classical
  have hQpos : 0 < (v.toOuterMeasure Q).toReal :=
    (PMF.toOuterMeasure_toReal_pos_iff v Q).mpr hne
  simp_rw [expectedCondAdv_eq_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  set vQ := v.filter Q hne
  have hm_nonneg : 0 ≤ (margM vQ m).toReal := ENNReal.toReal_nonneg
  have hinner : (v.toOuterMeasure Q).toReal * ((margM vQ m).toReal * |condAdv vQ h m|) =
      |(v.toOuterMeasure Q).toReal * (margM vQ m).toReal * condAdv vQ h m| := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hQpos.le hm_nonneg), mul_assoc]
  rw [hinner]
  congr 1
  simp_rw [condAdv_eq_sum, condXYGivenM_eq_div]
  by_cases hm0 : (margM vQ m).toReal = 0
  · have hall0 : ∀ x y, (if (x, y, m) ∈ Q then (v (x, y, m)).toReal else 0) = 0 := by
      intro x y
      have hle : (vQ (x, y, m)).toReal ≤ (margM vQ m).toReal := by
        rw [margM_apply_toReal]
        have hx : ∑ y' : Y, (vQ (x, y', m)).toReal ≤
            ∑ x' : X, ∑ y' : Y, (vQ (x', y', m)).toReal :=
          Finset.single_le_sum
            (f := fun x' : X => ∑ y' : Y, (vQ (x', y', m)).toReal)
            (fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
            (Finset.mem_univ x)
        exact le_trans
          (Finset.single_le_sum (f := fun y' : Y => (vQ (x, y', m)).toReal)
            (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ y)) hx
      have hvQ0 : (vQ (x, y, m)).toReal = 0 := le_antisymm (hm0 ▸ hle) ENNReal.toReal_nonneg
      rw [PMF.filter_apply_toReal v Q hne] at hvQ0
      by_cases hmem : (x, y, m) ∈ Q
      · simp only [hmem, ↓reduceIte] at hvQ0 ⊢
        exact (div_eq_zero_iff.mp hvQ0).resolve_right hQpos.ne'
      · simp [hmem]
    simp [hm0, hall0]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hmul : (v.toOuterMeasure Q).toReal * (margM vQ m).toReal *
        ((vQ (x, y, m)).toReal / (margM vQ m).toReal * boolSign (h x y)) =
        (v.toOuterMeasure Q).toReal * (vQ (x, y, m)).toReal * boolSign (h x y) := by
      field_simp [hm0]
    rw [hmul]
    congr 1
    rw [PMF.filter_apply_toReal v Q hne]
    split_ifs <;> [exact mul_div_cancel₀ _ hQpos.ne'; simp]

/-- **Lemma (`lem:adv-preserving`, `argmax.tex:4-10`)**:
If $R$ is a rectangular set maximizing $v(R)^\delta \cdot \mathbb{E}_{v(m \mid R)}
|\mathbb{E}_{v(xy \mid mR)}[(-1)^h]|$ (with $\delta \in [0, 1]$), then for every rectangular
$Z \subseteq R$ with $v(Z) > 0$,
$$\mathbb{E}_{v(m \mid Z)}\big|\mathbb{E}_{v(xy \mid mZ)}[(-1)^h]\big| \ge
  \frac{1 - \delta^2 - \delta / v(Z \mid R)}{v(R)^\delta} \cdot
  \mathbb{E}_{v(m)}\big|\mathbb{E}_{v(xy \mid m)}[(-1)^h]\big|.$$ -/
theorem adv_preserving (v : PMF (X × Y × M)) (h : X → Y → Bool) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {R Z : Set (X × Y × M)} (hR_rect : IsRectangularSet R)
    (hR_max : ∀ Q : Set (X × Y × M), IsRectangularSet Q →
      rectAdvObjective v h δ Q ≤ rectAdvObjective v h δ R)
    (hZ_rect : IsRectangularSet Z) (hZR : Z ⊆ R)
    (hZ_ne : ∃ t ∈ Z, t ∈ v.support) :
    ((1 - δ ^ 2 - δ / ((v.toOuterMeasure Z).toReal / (v.toOuterMeasure R).toReal)) /
      (v.toOuterMeasure R).toReal ^ δ) * expectedCondAdv v h ≤
      expectedCondAdv (v.filter Z hZ_ne) h := by
  classical
  have hR_ne : ∃ t ∈ R, t ∈ v.support := let ⟨t, htZ, htv⟩ := hZ_ne; ⟨t, hZR htZ, htv⟩
  have hvZ_pos : 0 < (v.toOuterMeasure Z).toReal :=
    (PMF.toOuterMeasure_toReal_pos_iff v Z).mpr hZ_ne
  have hvR_pos : 0 < (v.toOuterMeasure R).toReal :=
    (PMF.toOuterMeasure_toReal_pos_iff v R).mpr hR_ne
  set pZR := (v.toOuterMeasure Z).toReal / (v.toOuterMeasure R).toReal
  have hpZR_pos : 0 < pZR := div_pos hvZ_pos hvR_pos
  have hpZR_le_one : pZR ≤ 1 := by
    rw [div_le_one hvR_pos]
    exact ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top v R) (v.toOuterMeasure.mono hZR)
  -- Check if the coefficient is ≤ 0; if so, the bound is trivial since LHS ≤ 0 ≤ RHS
  by_cases hcoeff : 1 - δ ^ 2 - δ / pZR ≤ 0
  · have hE_nonneg : 0 ≤ expectedCondAdv v h :=
      Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _)
    have hEZ_nonneg : 0 ≤ expectedCondAdv (v.filter Z hZ_ne) h :=
      Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _)
    have hLHS : ((1 - δ ^ 2 - δ / pZR) / (v.toOuterMeasure R).toReal ^ δ) *
        expectedCondAdv v h ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg hcoeff (Real.rpow_nonneg hvR_pos.le δ)) hE_nonneg
    exact hLHS.trans hEZ_nonneg
  · push Not at hcoeff
    -- Partition R into Z, Z₁, Z₂
    obtain ⟨A, B, hR⟩ := hR_rect
    obtain ⟨A', B', hZ⟩ := hZ_rect
    let Z₁ : Set (X × Y × M) := { t | (t.1, t.2.2) ∈ A \ A' ∧ (t.2.1, t.2.2) ∈ B }
    let Z₂ : Set (X × Y × M) := { t | (t.1, t.2.2) ∈ A ∩ A' ∧ (t.2.1, t.2.2) ∈ B \ B' }
    have hZ₁_rect : IsRectangularSet Z₁ := ⟨A \ A', B, fun _ _ _ => Iff.rfl⟩
    have hZ₂_rect : IsRectangularSet Z₂ := ⟨A ∩ A', B \ B', fun _ _ _ => Iff.rfl⟩
    have hpart_mem : ∀ t : X × Y × M, t ∈ R ↔ t ∈ Z ∨ t ∈ Z₁ ∨ t ∈ Z₂ := by
      rintro ⟨x, y, m⟩
      simp only [Z₁, Z₂, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_inter_iff]
      constructor
      · intro htR
        by_cases htZ : (x, y, m) ∈ Z
        · exact Or.inl htZ
        · rw [hR] at htR
          rw [hZ] at htZ
          by_cases hA' : (x, m) ∈ A'
          · right; right; exact ⟨⟨htR.1, hA'⟩, htR.2, fun hB' => htZ ⟨hA', hB'⟩⟩
          · right; left; exact ⟨⟨htR.1, hA'⟩, htR.2⟩
      · rintro (htZ | ⟨⟨hA, _⟩, hB⟩ | ⟨⟨hA, _⟩, hB, _⟩)
        · exact hZR htZ
        · exact (hR x y m).mpr ⟨hA, hB⟩
        · exact (hR x y m).mpr ⟨hA, hB⟩
    have hdisj_Z_Z₁ : Disjoint Z Z₁ := Set.disjoint_left.mpr fun ⟨x, y, m⟩ htZ ht₁ =>
      ht₁.1.2 ((hZ x y m).mp htZ).1
    have hdisj_Z_Z₂ : Disjoint Z Z₂ := Set.disjoint_left.mpr fun ⟨x, y, m⟩ htZ ht₂ =>
      ht₂.2.2 ((hZ x y m).mp htZ).2
    have hdisj_Z₁_Z₂ : Disjoint Z₁ Z₂ := Set.disjoint_left.mpr fun ⟨x, y, m⟩ ht₁ ht₂ =>
      ht₁.1.2 ht₂.1.2
    -- Sum of probabilities v(Z) + v(Z₁) + v(Z₂) = v(R)
    have hv_sum : (v.toOuterMeasure Z).toReal + (v.toOuterMeasure Z₁).toReal +
        (v.toOuterMeasure Z₂).toReal = (v.toOuterMeasure R).toReal := by
      simp only [PMF.toOuterMeasure_apply_toReal]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hdisj1 : ¬(t ∈ Z ∧ t ∈ Z₁) := fun ⟨h1, h2⟩ =>
        Set.disjoint_left.mp hdisj_Z_Z₁ h1 h2
      have hdisj2 : ¬(t ∈ Z ∧ t ∈ Z₂) := fun ⟨h1, h2⟩ =>
        Set.disjoint_left.mp hdisj_Z_Z₂ h1 h2
      have hdisj3 : ¬(t ∈ Z₁ ∧ t ∈ Z₂) := fun ⟨h1, h2⟩ =>
        Set.disjoint_left.mp hdisj_Z₁_Z₂ h1 h2
      by_cases h0 : t ∈ Z <;> by_cases h1 : t ∈ Z₁ <;> by_cases h2 : t ∈ Z₂ <;>
        simp_all [hpart_mem t]
    -- Direct bound for each piece Z_i (i = 1, 2) using maximality of R
    have hpiece : ∀ W : Set (X × Y × M), IsRectangularSet W →
        (∑ m : M, |∑ x : X, ∑ y : Y,
          (if (x, y, m) ∈ W then (v (x, y, m)).toReal else 0) * boolSign (h x y)|) ≤
        ((v.toOuterMeasure W).toReal / (v.toOuterMeasure R).toReal) ^ (1 - δ) *
          ((v.toOuterMeasure R).toReal * expectedCondAdv (v.filter R hR_ne) h) := by
      intro W hW_rect
      by_cases hW_ne : ∃ t ∈ W, t ∈ v.support
      · rw [← mul_expectedCondAdv_filter_eq v h W hW_ne]
        have hvW_pos : 0 < (v.toOuterMeasure W).toReal :=
          (PMF.toOuterMeasure_toReal_pos_iff v W).mpr hW_ne
        have hmaxW : (v.toOuterMeasure W).toReal ^ δ * expectedCondAdv (v.filter W hW_ne) h ≤
            (v.toOuterMeasure R).toReal ^ δ * expectedCondAdv (v.filter R hR_ne) h := by
          have := hR_max W hW_rect
          simpa only [rectAdvObjective, hW_ne, hR_ne, ↓reduceDIte] using this
        have hdiv : (v.toOuterMeasure W).toReal =
            ((v.toOuterMeasure W).toReal / (v.toOuterMeasure R).toReal) ^ (1 - δ) *
              ((v.toOuterMeasure W).toReal ^ δ * (v.toOuterMeasure R).toReal ^ (1 - δ)) := by
          rw [Real.div_rpow hvW_pos.le hvR_pos.le]
          have h1 : (v.toOuterMeasure W).toReal ^ (1 - δ) * (v.toOuterMeasure W).toReal ^ δ =
              (v.toOuterMeasure W).toReal := by
            rw [← Real.rpow_add hvW_pos]
            simp
          have h2 : (v.toOuterMeasure R).toReal ^ (1 - δ) ≠ 0 :=
            (Real.rpow_pos_of_pos hvR_pos _).ne'
          field_simp [h2]
          nlinarith [h1]
        have hR_split : (v.toOuterMeasure R).toReal ^ δ * (v.toOuterMeasure R).toReal ^ (1 - δ) =
            (v.toOuterMeasure R).toReal := by
          rw [← Real.rpow_add hvR_pos]
          simp
        calc
          (v.toOuterMeasure W).toReal * expectedCondAdv (v.filter W hW_ne) h
            = ((v.toOuterMeasure W).toReal / (v.toOuterMeasure R).toReal) ^ (1 - δ) *
              (v.toOuterMeasure R).toReal ^ (1 - δ) *
              ((v.toOuterMeasure W).toReal ^ δ * expectedCondAdv (v.filter W hW_ne) h) := by
                conv_lhs => rw [hdiv]
                ring
          _ ≤ ((v.toOuterMeasure W).toReal / (v.toOuterMeasure R).toReal) ^ (1 - δ) *
              (v.toOuterMeasure R).toReal ^ (1 - δ) *
              ((v.toOuterMeasure R).toReal ^ δ * expectedCondAdv (v.filter R hR_ne) h) := by
                refine mul_le_mul_of_nonneg_left hmaxW ?_
                exact mul_nonneg (Real.rpow_nonneg (div_nonneg hvW_pos.le hvR_pos.le) _)
                  (Real.rpow_nonneg hvR_pos.le _)
          _ = ((v.toOuterMeasure W).toReal / (v.toOuterMeasure R).toReal) ^ (1 - δ) *
              ((v.toOuterMeasure R).toReal * expectedCondAdv (v.filter R hR_ne) h) := by
                have hrew : ((v.toOuterMeasure W).toReal / (v.toOuterMeasure R).toReal) ^ (1 - δ) *
                    (v.toOuterMeasure R).toReal ^ (1 - δ) *
                    ((v.toOuterMeasure R).toReal ^ δ * expectedCondAdv (v.filter R hR_ne) h) =
                    ((v.toOuterMeasure W).toReal / (v.toOuterMeasure R).toReal) ^ (1 - δ) *
                    (((v.toOuterMeasure R).toReal ^ δ * (v.toOuterMeasure R).toReal ^ (1 - δ)) *
                      expectedCondAdv (v.filter R hR_ne) h) := by ring
                rw [hrew, hR_split]
      · have hW0 : ∀ t ∈ W, (v t).toReal = 0 := by
          intro t ht
          have hns : t ∉ v.support := fun hs => hW_ne ⟨t, ht, hs⟩
          rw [PMF.mem_support_iff, not_not] at hns
          simp [hns]
        have hlhs0 : ∑ m : M, |∑ x : X, ∑ y : Y,
            (if (x, y, m) ∈ W then (v (x, y, m)).toReal else 0) * boolSign (h x y)| = 0 := by
          refine Finset.sum_eq_zero fun m _ => ?_
          have : (∑ x : X, ∑ y : Y,
              (if (x, y, m) ∈ W then (v (x, y, m)).toReal else 0) * boolSign (h x y)) = 0 := by
            refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
            split_ifs with hmem
            · simp [hW0 _ hmem]
            · simp
          rw [this, abs_zero]
        rw [hlhs0]
        refine mul_nonneg (Real.rpow_nonneg (div_nonneg ENNReal.toReal_nonneg hvR_pos.le) _) ?_
        exact mul_nonneg hvR_pos.le
          (Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _))
    -- Triangle inequality on R = Z ⊔ Z₁ ⊔ Z₂
    have htri : (v.toOuterMeasure R).toReal * expectedCondAdv (v.filter R hR_ne) h ≤
        (v.toOuterMeasure Z).toReal * expectedCondAdv (v.filter Z hZ_ne) h +
        (((v.toOuterMeasure Z₁).toReal / (v.toOuterMeasure R).toReal) ^ (1 - δ) +
         ((v.toOuterMeasure Z₂).toReal / (v.toOuterMeasure R).toReal) ^ (1 - δ)) *
          ((v.toOuterMeasure R).toReal * expectedCondAdv (v.filter R hR_ne) h) := by
      have h1 := hpiece Z₁ hZ₁_rect
      have h2 := hpiece Z₂ hZ₂_rect
      have hsum_tri : (v.toOuterMeasure R).toReal * expectedCondAdv (v.filter R hR_ne) h ≤
          (v.toOuterMeasure Z).toReal * expectedCondAdv (v.filter Z hZ_ne) h +
          (∑ m : M, |∑ x : X, ∑ y : Y,
            (if (x, y, m) ∈ Z₁ then (v (x, y, m)).toReal else 0) * boolSign (h x y)|) +
          (∑ m : M, |∑ x : X, ∑ y : Y,
            (if (x, y, m) ∈ Z₂ then (v (x, y, m)).toReal else 0) * boolSign (h x y)|) := by
        rw [mul_expectedCondAdv_filter_eq v h R hR_ne, mul_expectedCondAdv_filter_eq v h Z hZ_ne]
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun m _ => ?_
        have heq_inner :
            (∑ x : X, ∑ y : Y, (if (x, y, m) ∈ R then (v (x, y, m)).toReal else 0) *
              boolSign (h x y)) =
            (∑ x : X, ∑ y : Y, (if (x, y, m) ∈ Z then (v (x, y, m)).toReal else 0) *
              boolSign (h x y)) +
            (∑ x : X, ∑ y : Y, (if (x, y, m) ∈ Z₁ then (v (x, y, m)).toReal else 0) *
              boolSign (h x y)) +
            (∑ x : X, ∑ y : Y, (if (x, y, m) ∈ Z₂ then (v (x, y, m)).toReal else 0) *
              boolSign (h x y)) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y _ => ?_
          have hd1 : ¬((x, y, m) ∈ Z ∧ (x, y, m) ∈ Z₁) := fun ⟨a, b⟩ =>
            Set.disjoint_left.mp hdisj_Z_Z₁ a b
          have hd2 : ¬((x, y, m) ∈ Z ∧ (x, y, m) ∈ Z₂) := fun ⟨a, b⟩ =>
            Set.disjoint_left.mp hdisj_Z_Z₂ a b
          have hd3 : ¬((x, y, m) ∈ Z₁ ∧ (x, y, m) ∈ Z₂) := fun ⟨a, b⟩ =>
            Set.disjoint_left.mp hdisj_Z₁_Z₂ a b
          by_cases h0 : (x, y, m) ∈ Z <;> by_cases h1' : (x, y, m) ∈ Z₁ <;>
            by_cases h2' : (x, y, m) ∈ Z₂ <;> simp_all [hpart_mem (x, y, m)]
        rw [heq_inner]
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      have h1' : (∑ m : M, |∑ x : X, ∑ y : Y,
            (if (x, y, m) ∈ Z₁ then (v (x, y, m)).toReal else 0) * boolSign (h x y)|) ≤
          ((v.toOuterMeasure Z₁).toReal / (v.toOuterMeasure R).toReal) ^ (1 - δ) *
            ((v.toOuterMeasure R).toReal * expectedCondAdv (v.filter R hR_ne) h) := by
        convert h1 using 1
        refine Finset.sum_congr rfl fun m _ => congrArg abs ?_
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        split_ifs <;> rfl
      have h2' : (∑ m : M, |∑ x : X, ∑ y : Y,
            (if (x, y, m) ∈ Z₂ then (v (x, y, m)).toReal else 0) * boolSign (h x y)|) ≤
          ((v.toOuterMeasure Z₂).toReal / (v.toOuterMeasure R).toReal) ^ (1 - δ) *
            ((v.toOuterMeasure R).toReal * expectedCondAdv (v.filter R hR_ne) h) := by
        convert h2 using 1
        refine Finset.sum_congr rfl fun m _ => congrArg abs ?_
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        split_ifs <;> rfl
      linarith [hsum_tri, h1', h2']
    -- Apply Hölder + convexity bounds
    have hholder :
        ((v.toOuterMeasure Z₁).toReal / (v.toOuterMeasure R).toReal) ^ (1 - δ) +
        ((v.toOuterMeasure Z₂).toReal / (v.toOuterMeasure R).toReal) ^ (1 - δ) ≤
        (1 + δ) * (1 - (1 - δ) * pZR) := by
      have hsum_z12 : (v.toOuterMeasure Z₁).toReal / (v.toOuterMeasure R).toReal +
          (v.toOuterMeasure Z₂).toReal / (v.toOuterMeasure R).toReal = 1 - pZR := by
        simp only [pZR]
        field_simp [hvR_pos.ne']
        linarith
      calc
        ((v.toOuterMeasure Z₁).toReal / (v.toOuterMeasure R).toReal) ^ (1 - δ) +
          ((v.toOuterMeasure Z₂).toReal / (v.toOuterMeasure R).toReal) ^ (1 - δ)
          ≤ (2 : ℝ) ^ δ * ((v.toOuterMeasure Z₁).toReal / (v.toOuterMeasure R).toReal +
              (v.toOuterMeasure Z₂).toReal / (v.toOuterMeasure R).toReal) ^ (1 - δ) :=
            rpow_add_rpow_le_two_rpow_mul (div_nonneg ENNReal.toReal_nonneg hvR_pos.le)
              (div_nonneg ENNReal.toReal_nonneg hvR_pos.le) hδ0 hδ1
        _ = (2 : ℝ) ^ δ * (1 - pZR) ^ (1 - δ) := by rw [hsum_z12]
        _ ≤ (1 + δ) * (1 - (1 - δ) * pZR) := by
            have h2 := two_rpow_le_one_add hδ0 hδ1
            have h1 := one_sub_rpow_le hpZR_pos.le hpZR_le_one (sub_nonneg.mpr hδ1)
              (sub_le_self 1 hδ0)
            have hnn1 : 0 ≤ (1 - pZR) ^ (1 - δ) := Real.rpow_nonneg (sub_nonneg.mpr hpZR_le_one) _
            have hnn2 : 0 ≤ 1 + δ := by linarith
            exact mul_le_mul h2 h1 hnn1 hnn2
    have hER_nonneg : 0 ≤ (v.toOuterMeasure R).toReal * expectedCondAdv (v.filter R hR_ne) h :=
      mul_nonneg hvR_pos.le
        (Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _))
    have hstep1 : (v.toOuterMeasure R).toReal * expectedCondAdv (v.filter R hR_ne) h ≤
        (v.toOuterMeasure Z).toReal * expectedCondAdv (v.filter Z hZ_ne) h +
        (1 + δ) * (1 - (1 - δ) * pZR) *
          ((v.toOuterMeasure R).toReal * expectedCondAdv (v.filter R hR_ne) h) := by
      have := mul_le_mul_of_nonneg_right hholder hER_nonneg
      linarith
    -- Rearrange to isolate expectedCondAdv (v.filter Z) h
    have hstep2 : (1 - δ ^ 2 - δ / pZR) * expectedCondAdv (v.filter R hR_ne) h ≤
        expectedCondAdv (v.filter Z hZ_ne) h := by
      have halg : (1 - (1 + δ) * (1 - (1 - δ) * pZR)) = (1 - δ ^ 2) * pZR - δ := by ring
      have hdiv : (1 - δ ^ 2 - δ / pZR) * pZR = (1 - δ ^ 2) * pZR - δ := by
        field_simp [hpZR_pos.ne']
      have hsub : ((1 - δ ^ 2) * pZR - δ) *
          ((v.toOuterMeasure R).toReal * expectedCondAdv (v.filter R hR_ne) h) ≤
          (v.toOuterMeasure Z).toReal * expectedCondAdv (v.filter Z hZ_ne) h := by
        nlinarith [hstep1, halg]
      have hmulZ : (v.toOuterMeasure Z).toReal = pZR * (v.toOuterMeasure R).toReal := by
        simp only [pZR]
        field_simp [hvR_pos.ne']
      rw [hmulZ] at hsub
      have hmul_pos : 0 < pZR * (v.toOuterMeasure R).toReal := mul_pos hpZR_pos hvR_pos
      have hrew : ((1 - δ ^ 2) * pZR - δ) *
          ((v.toOuterMeasure R).toReal * expectedCondAdv (v.filter R hR_ne) h) =
          (pZR * (v.toOuterMeasure R).toReal) *
          ((1 - δ ^ 2 - δ / pZR) * expectedCondAdv (v.filter R hR_ne) h) := by
        rw [← hdiv]; ring
      rw [hrew] at hsub
      exact le_of_mul_le_mul_left hsub hmul_pos
    -- Finally use maximality of R against Set.univ
    have huniv_max : expectedCondAdv v h ≤
        (v.toOuterMeasure R).toReal ^ δ * expectedCondAdv (v.filter R hR_ne) h := by
      have hU_ne : ∃ t ∈ (Set.univ : Set (X × Y × M)), t ∈ v.support :=
        let ⟨t, ht⟩ := v.support_nonempty; ⟨t, Set.mem_univ t, ht⟩
      have hU := hR_max Set.univ isRectangularSet_univ
      simp only [rectAdvObjective, hU_ne, hR_ne, ↓reduceDIte] at hU
      have hvU : (v.toOuterMeasure Set.univ).toReal = 1 := by
        rw [PMF.toOuterMeasure_apply_toReal]
        simp [PMF.sum_toReal]
      have hfiltU : v.filter Set.univ hU_ne = v := by
        ext t
        have := PMF.filter_apply_toReal v Set.univ hU_ne t
        simp only [Set.mem_univ, ↓reduceIte, hvU, div_one] at this
        exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp this
      rw [hvU, Real.one_rpow, one_mul, hfiltU] at hU
      exact hU
    have hvR_rpow_pos : 0 < (v.toOuterMeasure R).toReal ^ δ := Real.rpow_pos_of_pos hvR_pos δ
    have hER_lb : expectedCondAdv v h / (v.toOuterMeasure R).toReal ^ δ ≤
        expectedCondAdv (v.filter R hR_ne) h :=
      (div_le_iff₀ hvR_rpow_pos).mpr (by linarith)
    calc
      ((1 - δ ^ 2 - δ / pZR) / (v.toOuterMeasure R).toReal ^ δ) * expectedCondAdv v h
        = (1 - δ ^ 2 - δ / pZR) * (expectedCondAdv v h / (v.toOuterMeasure R).toReal ^ δ) := by
          ring
      _ ≤ (1 - δ ^ 2 - δ / pZR) * expectedCondAdv (v.filter R hR_ne) h :=
          mul_le_mul_of_nonneg_left hER_lb hcoeff.le
      _ ≤ expectedCondAdv (v.filter Z hZ_ne) h := hstep2

end AdvPreserving

/-! ### Split advantage preservation (`lem:advantage-preserving-1`, `argmax.tex:79-87`) -/

section AdvPreservingSplit

variable {X₁ X₂ Y₁ Y₂ M : Type*}
  [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂] [Fintype M]

/-- Conditional advantage given $w = (x_1, y_2, m)$:
$\mathbb{E}_{q(xy \mid w)}[(-1)^{h(xy)}]$. -/
@[expose] noncomputable def condAdvGivenW (q : PMF ((X₁ × X₂) × (Y₁ × Y₂) × M))
    (h : (X₁ × X₂) → (Y₁ × Y₂) → Bool) (x₁ : X₁) (y₂ : Y₂) (m : M) : ℝ :=
  ∑ x₂ : X₂, ∑ y₁ : Y₁,
    ((q ((x₁, x₂), (y₁, y₂), m)).toReal / (margW q (x₁, y₂, m)).toReal) *
      boolSign (h (x₁, x₂) (y₁, y₂))

/-- Conditional advantage given $(m, G)$ for a $w$-determined set
$G \subseteq X_1 \times Y_2 \times M$. -/
@[expose] noncomputable def condAdvGivenMG (q : PMF ((X₁ × X₂) × (Y₁ × Y₂) × M))
    (h : (X₁ × X₂) → (Y₁ × Y₂) → Bool) (G : Set (X₁ × Y₂ × M)) (m : M) : ℝ :=
  (∑ x₁ : X₁, ∑ y₂ : Y₂, @ite _ ((x₁, y₂, m) ∈ G) (Classical.propDecidable _) ((margW q (x₁, y₂,
    m)).toReal * condAdvGivenW q h x₁ y₂ m) (0)) /
  (∑ x₁ : X₁, ∑ y₂ : Y₂, @ite _ ((x₁, y₂, m) ∈ G) (Classical.propDecidable _) ((margW q (x₁, y₂,
    m)).toReal) (0))

/-- Conditional mass $q(G \mid m)$ of a $w$-determined set $G$. -/
@[expose] noncomputable def probGivenM (q : PMF ((X₁ × X₂) × (Y₁ × Y₂) × M))
    (G : Set (X₁ × Y₂ × M)) (m : M) : ℝ :=
  (∑ x₁ : X₁, ∑ y₂ : Y₂, @ite _ ((x₁, y₂, m) ∈ G) (Classical.propDecidable _) ((margW q (x₁, y₂,
    m)).toReal) (0)) /
    (margM q m).toReal

/-- Objective $q(G \mid m)^\delta \cdot |\mathbb{E}_{q(xy \mid mG)}[(-1)^h]|$ for fixed $m$. -/
@[expose] noncomputable def splitAdvObjective (q : PMF ((X₁ × X₂) × (Y₁ × Y₂) × M))
    (h : (X₁ × X₂) → (Y₁ × Y₂) → Bool) (δ : ℝ) (m : M) (G : Set (X₁ × Y₂ × M)) : ℝ :=
  (probGivenM q G m) ^ δ * |condAdvGivenMG q h G m|

omit [Fintype M] in
/-- Existence of a $w$-determined set $G$ maximizing `splitAdvObjective` for every `m`. -/
theorem exists_max_splitAdvObjective (q : PMF ((X₁ × X₂) × (Y₁ × Y₂) × M))
    (h : (X₁ × X₂) → (Y₁ × Y₂) → Bool) (δ : ℝ) :
    ∃ G : Set (X₁ × Y₂ × M), ∀ (m : M) (S : Set (X₁ × Y₂ × M)),
      splitAdvObjective q h δ m S ≤ splitAdvObjective q h δ m G := by
  classical
  have hm : ∀ m : M, ∃ Gm : Set (X₁ × Y₂),
      ∀ Sm : Set (X₁ × Y₂),
        splitAdvObjective q h δ m { w | (w.1, w.2.1) ∈ Sm } ≤
        splitAdvObjective q h δ m { w | (w.1, w.2.1) ∈ Gm } := by
    intro m
    let s : Finset (Finset (X₁ × Y₂)) := Finset.univ
    have hs : s.Nonempty := ⟨Finset.univ, Finset.mem_univ _⟩
    obtain ⟨Fmax, _, hFmax⟩ :=
      Finset.exists_max_image s
        (fun F => splitAdvObjective q h δ m { w | (w.1, w.2.1) ∈ (F : Set (X₁ × Y₂)) }) hs
    refine ⟨(Fmax : Set (X₁ × Y₂)), fun Sm => ?_⟩
    let FS : Finset (X₁ × Y₂) := Set.toFinset Sm
    have hFS : (FS : Set (X₁ × Y₂)) = Sm := Set.coe_toFinset Sm
    simpa only [hFS] using hFmax FS (Finset.mem_univ _)
  choose Gm hGm using hm
  refine ⟨{ w | (w.1, w.2.1) ∈ Gm w.2.2 }, fun m S => ?_⟩
  have h1 : splitAdvObjective q h δ m S =
      splitAdvObjective q h δ m { w | (w.1, w.2.1) ∈ { p : X₁ × Y₂ | (p.1, p.2, m) ∈ S } } := by
    simp [splitAdvObjective, probGivenM, condAdvGivenMG]
  have h2 : splitAdvObjective q h δ m { w | (w.1, w.2.1) ∈ Gm m } =
      splitAdvObjective q h δ m { w | (w.1, w.2.1) ∈ Gm w.2.2 } := by
    simp [splitAdvObjective, probGivenM, condAdvGivenMG]
  rw [h1, ← h2]
  exact hGm m { p : X₁ × Y₂ | (p.1, p.2, m) ∈ S }

omit [Fintype M] in
/-- **Lemma (`lem:advantage-preserving-1`, `argmax.tex:79-87`)**:
If $G \subseteq X_1 \times Y_2 \times M$ maximizes $q(G \mid m)^\delta \cdot
|\mathbb{E}_{q(xy \mid mG)}[(-1)^{f \oplus g}]|$ for each $m$ (with $\delta \in [0, 1]$), then for
every $w = (x_1, y_2, m) \in G$ with $q(w) > 0$,
$$|\mathbb{E}_{q(xy \mid w)}[(-1)^{f \oplus g}]| \ge
  (1 - \delta) \cdot q(G \mid m)^{-\delta} \cdot |\mathbb{E}_{q(xy \mid m)}[(-1)^{f \oplus g}]|.$$
-/
theorem adv_preserving_split (q : PMF ((X₁ × X₂) × (Y₁ × Y₂) × M))
    (f : X₁ → Y₁ → Bool) (g : X₂ → Y₂ → Bool) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {G : Set (X₁ × Y₂ × M)}
    (hG_max : ∀ (m : M) (S : Set (X₁ × Y₂ × M)),
      splitAdvObjective q (fun x y => xor (f x.1 y.1) (g x.2 y.2)) δ m S ≤
      splitAdvObjective q (fun x y => xor (f x.1 y.1) (g x.2 y.2)) δ m G)
    {x₁ : X₁} {y₂ : Y₂} {m : M} (hwG : (x₁, y₂, m) ∈ G)
    (hw_pos : 0 < (margW q (x₁, y₂, m)).toReal) :
    let h := fun (x : X₁ × X₂) (y : Y₁ × Y₂) => xor (f x.1 y.1) (g x.2 y.2)
    (1 - δ) * (probGivenM q G m) ^ (-δ) * |condAdv q h m| ≤ |condAdvGivenW q h x₁ y₂ m| := by
  classical
  intro h
  set qG := ∑ a : X₁, ∑ b : Y₂, if (a, b, m) ∈ G then (margW q (a, b, m)).toReal else 0
  have hqG_pos : 0 < qG := by
    have hle : (margW q (x₁, y₂, m)).toReal ≤ qG := by
      have hinner : (margW q (x₁, y₂, m)).toReal ≤
          ∑ b : Y₂, if (x₁, b, m) ∈ G then (margW q (x₁, b, m)).toReal else 0 := by
        calc
          (margW q (x₁, y₂, m)).toReal =
              if (x₁, y₂, m) ∈ G then (margW q (x₁, y₂, m)).toReal else 0 := by simp [hwG]
          _ ≤ _ := Finset.single_le_sum
            (f := fun b : Y₂ => if (x₁, b, m) ∈ G then (margW q (x₁, b, m)).toReal else 0)
            (fun b _ => by split_ifs <;> positivity) (Finset.mem_univ y₂)
      exact hinner.trans (Finset.single_le_sum
        (f := fun a : X₁ => ∑ b : Y₂, if (a, b, m) ∈ G then (margW q (a, b, m)).toReal else 0)
        (fun a _ => Finset.sum_nonneg fun b _ => by split_ifs <;> positivity)
        (Finset.mem_univ x₁))
    linarith
  have hm_pos : 0 < (margM q m).toReal := by
    have hle : qG ≤ (margM q m).toReal := by
      rw [margM_apply_toReal]
      have : (∑ a : X₁, ∑ b : Y₂, (margW q (a, b, m)).toReal) =
          ∑ x : X₁ × X₂, ∑ y : Y₁ × Y₂, (q (x, y, m)).toReal := by
        simp only [margW_apply_toReal, Fintype.sum_prod_type]
        calc
          ∑ a : X₁, ∑ b : Y₂, ∑ c : X₂, ∑ d : Y₁, (q ((a, c), (d, b), m)).toReal
            = ∑ a : X₁, ∑ c : X₂, ∑ b : Y₂, ∑ d : Y₁, (q ((a, c), (d, b), m)).toReal := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
          _ = ∑ a : X₁, ∑ c : X₂, ∑ d : Y₁, ∑ b : Y₂, (q ((a, c), (d, b), m)).toReal := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => Finset.sum_comm
      rw [← this]
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
      split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
    linarith
  set G' : Set (X₁ × Y₂ × M) := G \ {(x₁, y₂, m)}
  set qG' := ∑ a : X₁, ∑ b : Y₂, if (a, b, m) ∈ G' then (margW q (a, b, m)).toReal else 0
  have hqG'_add : qG' + (margW q (x₁, y₂, m)).toReal = qG := by
    have hsplit : qG = qG' + (margW q (x₁, y₂, m)).toReal := by
      simp only [qG, qG']
      have hdiff : (∑ a : X₁, ∑ b : Y₂, if (a, b, m) ∈ G then (margW q (a, b, m)).toReal else 0) -
          (∑ a : X₁, ∑ b : Y₂, if (a, b, m) ∈ G' then (margW q (a, b, m)).toReal else 0) =
          (margW q (x₁, y₂, m)).toReal := by
        rw [← Finset.sum_sub_distrib]
        rw [Finset.sum_eq_single x₁]
        · rw [← Finset.sum_sub_distrib, Finset.sum_eq_single y₂]
          · simp [G', hwG]
          · intro b _ hb
            have hne : (x₁, b, m) ≠ (x₁, y₂, m) := fun heq => hb (by cases heq; rfl)
            simp [G', hne]
          · intro hc; exact absurd (Finset.mem_univ y₂) hc
        · intro a _ ha
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_eq_zero fun b _ => ?_
          have hne : (a, b, m) ≠ (x₁, y₂, m) := fun heq => ha (by cases heq; rfl)
          simp [G', hne]
        · intro hc; exact absurd (Finset.mem_univ x₁) hc
      linarith
    linarith
  have hqG'_nonneg : 0 ≤ qG' :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  set t := (margW q (x₁, y₂, m)).toReal / qG
  have ht_pos : 0 < t := div_pos hw_pos hqG_pos
  have ht_le : t ≤ 1 := by rw [div_le_one hqG_pos]; linarith
  have h1mt : 1 - t = qG' / qG := by
    simp only [t]
    field_simp [hqG_pos.ne']
    linarith
  -- Triangle inequality on condAdvGivenMG q h G m
  have htri : |condAdvGivenMG q h G m| ≤
      t * |condAdvGivenW q h x₁ y₂ m| + (1 - t) * |condAdvGivenMG q h G' m| := by
    have hsum_eq :
        (∑ a : X₁, ∑ b : Y₂, if (a, b, m) ∈ G then
          (margW q (a, b, m)).toReal * condAdvGivenW q h a b m else 0) =
        (margW q (x₁, y₂, m)).toReal * condAdvGivenW q h x₁ y₂ m +
        (∑ a : X₁, ∑ b : Y₂, if (a, b, m) ∈ G' then
          (margW q (a, b, m)).toReal * condAdvGivenW q h a b m else 0) := by
      have hdiff :
          (∑ a : X₁, ∑ b : Y₂, if (a, b, m) ∈ G then
            (margW q (a, b, m)).toReal * condAdvGivenW q h a b m else 0) -
          (∑ a : X₁, ∑ b : Y₂, if (a, b, m) ∈ G' then
            (margW q (a, b, m)).toReal * condAdvGivenW q h a b m else 0) =
          (margW q (x₁, y₂, m)).toReal * condAdvGivenW q h x₁ y₂ m := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single x₁]
        · rw [← Finset.sum_sub_distrib, Finset.sum_eq_single y₂]
          · simp [G', hwG]
          · intro b _ hb
            have hne : (x₁, b, m) ≠ (x₁, y₂, m) := fun heq => hb (by cases heq; rfl)
            simp [G', hne]
          · intro hc; exact absurd (Finset.mem_univ y₂) hc
        · intro a _ ha
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_eq_zero fun b _ => ?_
          have hne : (a, b, m) ≠ (x₁, y₂, m) := fun heq => ha (by cases heq; rfl)
          simp [G', hne]
        · intro hc; exact absurd (Finset.mem_univ x₁) hc
      linarith
    unfold condAdvGivenMG
    have hqG'_eq : (∑ a : X₁, ∑ b : Y₂,
        @ite ℝ ((a, b, m) ∈ G') (Classical.propDecidable _) (margW q (a, b, m)).toReal 0) = qG' :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl
    have hnumG'_eq : (∑ a : X₁, ∑ b : Y₂,
        @ite ℝ ((a, b, m) ∈ G') (Classical.propDecidable _)
          ((margW q (a, b, m)).toReal * condAdvGivenW q h a b m) 0) =
        ∑ a : X₁, ∑ b : Y₂, if (a, b, m) ∈ G' then
          (margW q (a, b, m)).toReal * condAdvGivenW q h a b m else 0 :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl
    have hqG_eq : (∑ a : X₁, ∑ b : Y₂,
        @ite ℝ ((a, b, m) ∈ G) (Classical.propDecidable _) (margW q (a, b, m)).toReal 0) = qG :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl
    have hnumG_eq : (∑ a : X₁, ∑ b : Y₂,
        @ite ℝ ((a, b, m) ∈ G) (Classical.propDecidable _)
          ((margW q (a, b, m)).toReal * condAdvGivenW q h a b m) 0) =
        ∑ a : X₁, ∑ b : Y₂, if (a, b, m) ∈ G then
          (margW q (a, b, m)).toReal * condAdvGivenW q h a b m else 0 :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl
    rw [hqG'_eq, hnumG'_eq, hqG_eq, hnumG_eq, hsum_eq, add_div, h1mt]
    calc
      |(margW q (x₁, y₂, m)).toReal * condAdvGivenW q h x₁ y₂ m / qG +
        (∑ a : X₁, ∑ b : Y₂, if (a, b, m) ∈ G' then
          (margW q (a, b, m)).toReal * condAdvGivenW q h a b m else 0) / qG|
        ≤ |(margW q (x₁, y₂, m)).toReal * condAdvGivenW q h x₁ y₂ m / qG| +
          |(∑ a : X₁, ∑ b : Y₂, if (a, b, m) ∈ G' then
            (margW q (a, b, m)).toReal * condAdvGivenW q h a b m else 0) / qG| := abs_add_le _ _
      _ = t * |condAdvGivenW q h x₁ y₂ m| +
          qG' / qG * |(∑ a : X₁, ∑ b : Y₂, if (a, b, m) ∈ G' then
            (margW q (a, b, m)).toReal * condAdvGivenW q h a b m else 0) / qG'| := by
          congr 1
          · rw [mul_div_right_comm, abs_mul, abs_of_pos ht_pos]
          · by_cases hqG'0 : qG' = 0
            · have hall0 : ∀ a b, (a, b, m) ∈ G' → (margW q (a, b, m)).toReal = 0 := by
                intro a b hab
                have hle : (margW q (a, b, m)).toReal ≤ qG' := by
                  have hin : (margW q (a, b, m)).toReal ≤
                      ∑ b' : Y₂, if (a, b', m) ∈ G' then (margW q (a, b', m)).toReal else 0 := by
                    calc
                      (margW q (a, b, m)).toReal =
                          if (a, b, m) ∈ G' then (margW q (a, b, m)).toReal else 0 := by simp [hab]
                      _ ≤ _ := Finset.single_le_sum
                        (f := fun b' : Y₂ =>
                          if (a, b', m) ∈ G' then (margW q (a, b', m)).toReal else 0)
                        (fun _ _ => by split_ifs <;> positivity) (Finset.mem_univ b)
                  exact hin.trans (Finset.single_le_sum
                    (f := fun a' : X₁ => ∑ b' : Y₂,
                      if (a', b', m) ∈ G' then (margW q (a', b', m)).toReal else 0)
                    (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
                    (Finset.mem_univ a))
                linarith [ENNReal.toReal_nonneg (a := margW q (a, b, m))]
              have hnum0 : (∑ a : X₁, ∑ b : Y₂, if (a, b, m) ∈ G' then
                  (margW q (a, b, m)).toReal * condAdvGivenW q h a b m else 0) = 0 := by
                refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
                split_ifs with hab
                · simp [hall0 a b hab]
                · rfl
              simp [hqG'0, hnum0]
            · have hqG'_pos : 0 < qG' := lt_of_le_of_ne hqG'_nonneg (Ne.symm hqG'0)
              rw [abs_div, abs_div, abs_of_pos hqG_pos, abs_of_pos hqG'_pos]
              field_simp [hqG_pos.ne', hqG'_pos.ne']
  -- Bound (1 - t) * |condAdvGivenMG q h G' m| using maximality of G
  have hmaxG' : (1 - t) * |condAdvGivenMG q h G' m| ≤
      (1 - t) ^ (1 - δ) * |condAdvGivenMG q h G m| := by
    have hmax := hG_max m G'
    simp only [splitAdvObjective, probGivenM] at hmax
    have hqG'_eq : (∑ a : X₁, ∑ b : Y₂,
        @ite ℝ ((a, b, m) ∈ G') (Classical.propDecidable _) (margW q (a, b, m)).toReal 0) = qG' :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl
    have hqG_eq : (∑ a : X₁, ∑ b : Y₂,
        @ite ℝ ((a, b, m) ∈ G) (Classical.propDecidable _) (margW q (a, b, m)).toReal 0) = qG :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl
    rw [hqG'_eq, hqG_eq] at hmax
    have hratio : qG' / (margM q m).toReal = (1 - t) * (qG / (margM q m).toReal) := by
      rw [h1mt]; field_simp [hqG_pos.ne', hm_pos.ne']
    rw [hratio, Real.mul_rpow (sub_nonneg.mpr ht_le) (div_nonneg hqG_pos.le hm_pos.le)] at hmax
    have hpos_pow : 0 < (qG / (margM q m).toReal) ^ δ :=
      Real.rpow_pos_of_pos (div_pos hqG_pos hm_pos) δ
    have hle_pow : (1 - t) ^ δ * |condAdvGivenMG q h G' m| ≤ |condAdvGivenMG q h G m| := by
      nlinarith [hmax, hpos_pow]
    calc
      (1 - t) * |condAdvGivenMG q h G' m|
        = (1 - t) ^ (1 - δ) * ((1 - t) ^ δ * |condAdvGivenMG q h G' m|) := by
          rw [← mul_assoc, ← Real.rpow_add_of_nonneg (sub_nonneg.mpr ht_le)
            (sub_nonneg.mpr hδ1) hδ0]
          simp
      _ ≤ (1 - t) ^ (1 - δ) * |condAdvGivenMG q h G m| :=
          mul_le_mul_of_nonneg_left hle_pow (Real.rpow_nonneg (sub_nonneg.mpr ht_le) _)
  -- Apply (1 - t)^(1 - δ) ≤ 1 - (1 - δ) * t
  have hber : (1 - t) ^ (1 - δ) ≤ 1 - (1 - δ) * t :=
    one_sub_rpow_le ht_pos.le ht_le (sub_nonneg.mpr hδ1) (sub_le_self 1 hδ0)
  have hstep1 : (1 - δ) * |condAdvGivenMG q h G m| ≤ |condAdvGivenW q h x₁ y₂ m| := by
    have hcomb : |condAdvGivenMG q h G m| ≤
        t * |condAdvGivenW q h x₁ y₂ m| + (1 - (1 - δ) * t) * |condAdvGivenMG q h G m| := by
      have := mul_le_mul_of_nonneg_right hber (abs_nonneg (condAdvGivenMG q h G m))
      linarith
    have hmul : t * ((1 - δ) * |condAdvGivenMG q h G m|) ≤ t * |condAdvGivenW q h x₁ y₂ m| := by
      linarith
    exact le_of_mul_le_mul_left hmul ht_pos
  -- Compare |condAdvGivenMG q h G m| with |condAdv q h m| via maximality against Set.univ
  have hmaxU : (probGivenM q G m) ^ (-δ) * |condAdv q h m| ≤ |condAdvGivenMG q h G m| := by
    have hU := hG_max m Set.univ
    simp only [splitAdvObjective] at hU
    have hpU : probGivenM q Set.univ m = 1 := by
      unfold probGivenM
      have hsumW : (∑ a : X₁, ∑ b : Y₂, (margW q (a, b, m)).toReal) = (margM q m).toReal := by
        rw [margM_apply_toReal]
        simp only [margW_apply_toReal, Fintype.sum_prod_type]
        calc
          ∑ a : X₁, ∑ b : Y₂, ∑ c : X₂, ∑ d : Y₁, (q ((a, c), (d, b), m)).toReal
            = ∑ a : X₁, ∑ c : X₂, ∑ b : Y₂, ∑ d : Y₁, (q ((a, c), (d, b), m)).toReal := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
          _ = ∑ a : X₁, ∑ c : X₂, ∑ d : Y₁, ∑ b : Y₂, (q ((a, c), (d, b), m)).toReal := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => Finset.sum_comm
      simp [hsumW, div_self hm_pos.ne']
    have hcU : condAdvGivenMG q h Set.univ m = condAdv q h m := by
      unfold condAdvGivenMG; simp_rw [condAdv_eq_sum, condXYGivenM_eq_div]
      have hsumW : (∑ a : X₁, ∑ b : Y₂, (margW q (a, b, m)).toReal) = (margM q m).toReal := by
        rw [margM_apply_toReal]
        simp only [margW_apply_toReal, Fintype.sum_prod_type]
        calc
          ∑ a : X₁, ∑ b : Y₂, ∑ c : X₂, ∑ d : Y₁, (q ((a, c), (d, b), m)).toReal
            = ∑ a : X₁, ∑ c : X₂, ∑ b : Y₂, ∑ d : Y₁, (q ((a, c), (d, b), m)).toReal := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
          _ = ∑ a : X₁, ∑ c : X₂, ∑ d : Y₁, ∑ b : Y₂, (q ((a, c), (d, b), m)).toReal := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => Finset.sum_comm
      simp only [Set.mem_univ, ↓reduceIte, hsumW]
      simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
      congr 1
      simp only [Fintype.sum_prod_type, condAdvGivenW]
      calc
        ∑ a : X₁, ∑ b : Y₂, (margW q (a, b, m)).toReal *
            ∑ c : X₂, ∑ d : Y₁,
              (q ((a, c), (d, b), m)).toReal / (margW q (a, b, m)).toReal *
                boolSign (h (a, c) (d, b))
          = ∑ a : X₁, ∑ b : Y₂, ∑ c : X₂, ∑ d : Y₁,
              (q ((a, c), (d, b), m)).toReal * boolSign (h (a, c) (d, b)) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun d _ => ?_
            by_cases hwb : (margW q (a, b, m)).toReal = 0
            · have hq0 : (q ((a, c), (d, b), m)).toReal = 0 := by
                have hle : (q ((a, c), (d, b), m)).toReal ≤ (margW q (a, b, m)).toReal := by
                  rw [margW_apply_toReal]
                  exact le_trans
                    (Finset.single_le_sum
                      (f := fun y₁ : Y₁ => (q ((a, c), (y₁, b), m)).toReal)
                      (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ d))
                    (Finset.single_le_sum
                      (f := fun x₂ : X₂ => ∑ y₁ : Y₁, (q ((a, x₂), (y₁, b), m)).toReal)
                      (fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
                      (Finset.mem_univ c))
                linarith [ENNReal.toReal_nonneg (a := q ((a, c), (d, b), m))]
              simp [hwb, hq0]
            · field_simp [hwb]
        _ = ∑ a : X₁, ∑ c : X₂, ∑ d : Y₁, ∑ b : Y₂,
              (q ((a, c), (d, b), m)).toReal * boolSign (h (a, c) (d, b)) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => Finset.sum_comm
    rw [hpU, Real.one_rpow, one_mul, hcU] at hU
    have hpG_pos : 0 < probGivenM q G m := div_pos hqG_pos hm_pos
    rw [Real.rpow_neg hpG_pos.le, inv_mul_eq_div]
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hpG_pos δ)).mpr (by linarith)
  calc
    (1 - δ) * (probGivenM q G m) ^ (-δ) * |condAdv q h m|
      = (1 - δ) * ((probGivenM q G m) ^ (-δ) * |condAdv q h m|) := by ring
    _ ≤ (1 - δ) * |condAdvGivenMG q h G m| :=
        mul_le_mul_of_nonneg_left hmaxU (sub_nonneg.mpr hδ1)
    _ ≤ |condAdvGivenW q h x₁ y₂ m| := hstep1

end AdvPreservingSplit

section TrimmingAPI

theorem rectAdvObjective_eq {X Y M : Type*} [Fintype X] [Fintype Y] [Fintype M]
    (v : PMF (X × Y × M)) (h : X → Y → Bool) (δ : ℝ) (Q : Set (X × Y × M)) :
    rectAdvObjective v h δ Q =
      @dite _ (∃ t ∈ Q, t ∈ v.support) (Classical.propDecidable _)
        (fun hne => (v.toOuterMeasure Q).toReal ^ δ * expectedCondAdv (v.filter Q hne) h)
        (fun _ => 0) := rfl

theorem condAdvGivenW_eq {X₁ X₂ Y₁ Y₂ M : Type*} [Fintype X₂] [Fintype Y₁]
    (q : PMF ((X₁ × X₂) × (Y₁ × Y₂) × M)) (h : (X₁ × X₂) → (Y₁ × Y₂) → Bool)
    (x₁ : X₁) (y₂ : Y₂) (m : M) :
    condAdvGivenW q h x₁ y₂ m =
      ∑ x₂ : X₂, ∑ y₁ : Y₁,
        ((q ((x₁, x₂), (y₁, y₂), m)).toReal / (margW q (x₁, y₂, m)).toReal) *
          boolSign (h (x₁, x₂) (y₁, y₂)) := rfl

theorem condAdvGivenMG_eq {X₁ X₂ Y₁ Y₂ M : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y₁]
    [Fintype Y₂] (q : PMF ((X₁ × X₂) × (Y₁ × Y₂) × M)) (h : (X₁ × X₂) → (Y₁ × Y₂) → Bool)
    (G : Set (X₁ × Y₂ × M)) (m : M) :
    condAdvGivenMG q h G m =
      (∑ x₁ : X₁, ∑ y₂ : Y₂,
        @ite _ ((x₁, y₂, m) ∈ G) (Classical.propDecidable _)
          ((margW q (x₁, y₂, m)).toReal * condAdvGivenW q h x₁ y₂ m) 0) /
      (∑ x₁ : X₁, ∑ y₂ : Y₂,
        @ite _ ((x₁, y₂, m) ∈ G) (Classical.propDecidable _)
          (margW q (x₁, y₂, m)).toReal 0) := rfl

theorem probGivenM_eq {X₁ X₂ Y₁ Y₂ M : Type*} [Fintype X₁] [Fintype Y₂]
    (q : PMF ((X₁ × X₂) × (Y₁ × Y₂) × M)) (G : Set (X₁ × Y₂ × M)) (m : M) :
    probGivenM q G m =
      (∑ x₁ : X₁, ∑ y₂ : Y₂,
        @ite _ ((x₁, y₂, m) ∈ G) (Classical.propDecidable _)
          (margW q (x₁, y₂, m)).toReal 0) / (margM q m).toReal := rfl

theorem splitAdvObjective_eq {X₁ X₂ Y₁ Y₂ M : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y₁]
    [Fintype Y₂] (q : PMF ((X₁ × X₂) × (Y₁ × Y₂) × M)) (h : (X₁ × X₂) → (Y₁ × Y₂) → Bool)
    (δ : ℝ) (m : M) (G : Set (X₁ × Y₂ × M)) :
    splitAdvObjective q h δ m G = (probGivenM q G m) ^ δ * |condAdvGivenMG q h G m| := rfl

end TrimmingAPI

end Papers.arxiv_2312_03076
