module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Bun, Nadezhda Voronova, "Approximate
   degree lower bounds for oracle identification problems", arXiv:2303.03921,
   https://arxiv.org/abs/2303.03921. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_03921.Defs
import CslibFrontier.Computability.QueryComplexity.Degree
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Union
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Packaged Good Bases and Newman-Style Derandomization

This module provides the shared decision-tree, inner-product equality test, and packaged good-base
derandomization infrastructure used in Sections 3.3, 3.5, 4.2, and Appendix B of Mark Bun and
Nadezhda Voronova, "Approximate degree lower bounds for oracle identification problems"
(arXiv:2303.03921), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `Papers.arxiv_2303_03921.mapQueryTree`, `Papers.arxiv_2303_03921.allMatchTree`:
  decision-tree query relabeling and conjunction checks.
- `Papers.arxiv_2303_03921.packagedGoodBase`, `Papers.arxiv_2303_03921.packagePMF`:
  `t`-fold independent repetition of a single-package template family together with the standard
  basis vectors.

## Main results

- `Papers.arxiv_2303_03921.prob_repeat_innerProd_err_le`: `α` independent inner-product tests on
  template `τ` err with probability at most `(1 / 2) ^ α`.
- `Papers.arxiv_2303_03921.packagedGoodBase_newman_approx`: Hoeffding + union-bound
  derandomization converting single-package depth-`≤ D` decision trees with error `≤ 1 / 12` into
  degree-`≤ D` `(1 / 6)`-approximating polynomials holding simultaneously for all `(q, x)` with
  probability at least `2 / 3`.
-/

public section

namespace Papers.arxiv_2303_03921

open Cslib Cslib.BitString Cslib.Probability Finset
open scoped BigOperators

/-- Relabel query indices of a decision tree along `f : ι₁ → ι₂`. -/
def mapQueryTree {ι₁ ι₂ β : Type*} (f : ι₁ → ι₂) : DecisionTree ι₁ β → DecisionTree ι₂ β
  | .leaf b => .leaf b
  | .node i t₀ t₁ => .node (f i) (mapQueryTree f t₀) (mapQueryTree f t₁)

/-- Evaluating a relabeled decision tree on `y` equals evaluating the original tree on `y ∘ f`. -/
@[simp] theorem eval_mapQueryTree {ι₁ ι₂ β : Type*} (f : ι₁ → ι₂) (t : DecisionTree ι₁ β)
    (y : ι₂ → Bool) : (mapQueryTree f t).eval y = t.eval (y ∘ f) := by
  induction t with
  | leaf _ => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [mapQueryTree, DecisionTree.eval, Function.comp_apply]
    cases y (f i) <;> [exact ih₀; exact ih₁]

/-- Relabeling queries preserves decision tree depth. -/
@[simp] theorem depth_mapQueryTree {ι₁ ι₂ β : Type*} (f : ι₁ → ι₂) (t : DecisionTree ι₁ β) :
    (mapQueryTree f t).depth = t.depth := by
  induction t with
  | leaf _ => rfl
  | node _ _ _ ih₀ ih₁ => simp [mapQueryTree, ih₀, ih₁]

/-- Decision tree checking whether `α` queried bits all match expected values `exp`, taking
`tTrue` if all match and `tFalse` on the first mismatch. -/
def allMatchTree {ι β : Type*} :
    (α : ℕ) → (Fin α → ι) → (Fin α → Bool) →
    DecisionTree ι β → DecisionTree ι β → DecisionTree ι β
  | 0, _, _, _, tTrue => tTrue
  | α + 1, idx, exp, tFalse, tTrue =>
    let rest := allMatchTree α (fun j => idx j.succ) (fun j => exp j.succ) tFalse tTrue
    if exp 0 then .node (idx 0) tFalse rest
    else .node (idx 0) rest tFalse

/-- `allMatchTree` adds at most `α` to the maximum subtree depth. -/
theorem depth_allMatchTree {ι β : Type*} (α : ℕ) (idx : Fin α → ι) (exp : Fin α → Bool)
    (tFalse tTrue : DecisionTree ι β) :
    (allMatchTree α idx exp tFalse tTrue).depth ≤ α + max tFalse.depth tTrue.depth := by
  induction α with
  | zero =>
    simp only [allMatchTree, zero_add]
    exact le_max_right _ _
  | succ α ih =>
    simp only [allMatchTree]
    have hrest := ih (fun j => idx j.succ) (fun j => exp j.succ)
    split_ifs <;> simp only [DecisionTree.depth_node] <;> omega

/-- `allMatchTree` evaluates `tTrue` iff every queried coordinate matches `exp`, else `tFalse`. -/
theorem eval_allMatchTree {ι β : Type*} (α : ℕ) (idx : Fin α → ι) (exp : Fin α → Bool)
    (tFalse tTrue : DecisionTree ι β) (y : ι → Bool) :
    (allMatchTree α idx exp tFalse tTrue).eval y =
      if ∀ j : Fin α, y (idx j) = exp j then tTrue.eval y else tFalse.eval y := by
  induction α with
  | zero => simp [allMatchTree]
  | succ α ih =>
    simp only [allMatchTree]
    have hrest := ih (fun j => idx j.succ) (fun j => exp j.succ)
    cases he : exp 0 <;> cases hy : y (idx 0) <;>
      simp only [Bool.false_eq_true, ↓reduceIte, DecisionTree.eval, hy, hrest]
    · by_cases hall : ∀ j : Fin α, y (idx j.succ) = exp j.succ
      · have hall' : ∀ j : Fin (α + 1), y (idx j) = exp j :=
          Fin.cases (by rw [hy, he]) hall
        simp [hall, hall']
      · have hnot : ¬∀ j : Fin (α + 1), y (idx j) = exp j := fun h => hall fun j => h j.succ
        simp [hall, hnot]
    · have hnot : ¬∀ j : Fin (α + 1), y (idx j) = exp j := fun h => by
        have := h 0; rw [hy, he] at this; exact Bool.false_ne_true.symm this
      simp [hnot]
    · have hnot : ¬∀ j : Fin (α + 1), y (idx j) = exp j := fun h => by
        have := h 0; rw [hy, he] at this; exact Bool.false_ne_true this
      simp [hnot]
    · by_cases hall : ∀ j : Fin α, y (idx j.succ) = exp j.succ
      · have hall' : ∀ j : Fin (α + 1), y (idx j) = exp j :=
          Fin.cases (by rw [hy, he]) hall
        simp [hall, hall']
      · have hnot : ¬∀ j : Fin (α + 1), y (idx j) = exp j := fun h => hall fun j => h j.succ
        simp [hall, hnot]

/-- Single random inner-product equality test on template `τ`: if `x` and `y` agree on the support
of `τ`, the inner products always agree; if they disagree on some `k` with `τ k = true`, then
under `uniformOfFintype (TemplateSet τ)` they agree with probability exactly `1 / 2`. -/
theorem prob_innerProdMod2_eq_of_diff_template {n : ℕ} (τ x y : BitString n)
    (hdiff : ∃ k : Fin n, τ k = true ∧ x k ≠ y k) :
    ((PMF.uniformOfFintype (TemplateSet τ)).toOuterMeasure
      {r | innerProdMod2 r.1 x = innerProdMod2 r.1 y}).toReal = 1 / 2 := by
  classical
  obtain ⟨k₀, hτk₀, hxy⟩ := hdiff
  let flip (r : TemplateSet τ) : TemplateSet τ :=
    ⟨Function.update r.1 k₀ (!r.1 k₀), fun k hk => by
      by_cases hkk : k = k₀
      · subst hkk; rw [hτk₀] at hk; exact absurd hk Bool.false_ne_true.symm
      · simp [Function.update, hkk, r.2 k hk]⟩
  have hflip_invol (r : TemplateSet τ) : flip (flip r) = r := by
    apply Subtype.ext; funext k
    by_cases hkk : k = k₀
    · subst hkk; simp [flip]
    · simp [flip, hkk]
  have hflip_eq (r : TemplateSet τ) :
      (innerProdMod2 (flip r).1 x = innerProdMod2 (flip r).1 y) ↔
        innerProdMod2 r.1 x ≠ innerProdMod2 r.1 y := by
    have hdiff_ip (z : BitString n) :
        innerProdMod2 (flip r).1 z = (innerProdMod2 r.1 z ^^ z k₀) := by
      rw [innerProdMod2_eq_sum, innerProdMod2_eq_sum, ← Finset.add_sum_erase univ _ (mem_univ k₀),
        ← Finset.add_sum_erase univ _ (mem_univ k₀)]
      have hrest : ∑ j ∈ univ.erase k₀, ((flip r).1 j && z j) =
          ∑ j ∈ univ.erase k₀, (r.1 j && z j) :=
        Finset.sum_congr rfl fun j hj => by simp [flip, (mem_erase.mp hj).1]
      rw [hrest]
      simp only [flip, Function.update_self]
      cases r.1 k₀ <;> cases z k₀ <;> cases (∑ j ∈ univ.erase k₀, (r.1 j && z j)) <;> rfl
    rw [hdiff_ip x, hdiff_ip y]
    cases hx : x k₀ <;> cases hy : y k₀
    · exact absurd (hx.trans hy.symm) hxy
    · cases innerProdMod2 r.1 x <;> cases innerProdMod2 r.1 y <;> simp
    · cases innerProdMod2 r.1 x <;> cases innerProdMod2 r.1 y <;> simp
    · exact absurd (hx.trans hy.symm) hxy
  have hcard_eq :
      #(univ.filter fun r : TemplateSet τ => innerProdMod2 r.1 x = innerProdMod2 r.1 y) =
      #(univ.filter fun r : TemplateSet τ => innerProdMod2 r.1 x ≠ innerProdMod2 r.1 y) := by
    refine Finset.card_bij (fun r _ => flip r) ?_ ?_ ?_
    · intro r hr
      simp only [mem_filter, mem_univ, true_and] at hr ⊢
      exact (hflip_eq (flip r)).mp (by simpa [hflip_invol] using hr)
    · intro r₁ _ r₂ _ h
      have := congrArg flip h
      rwa [hflip_invol, hflip_invol] at this
    · intro r hr
      refine ⟨flip r, ?_, hflip_invol r⟩
      simp only [mem_filter, mem_univ, true_and] at hr ⊢
      exact (hflip_eq r).mpr hr
  have htot := Finset.card_filter_add_card_filter_not (s := (univ : Finset (TemplateSet τ)))
    (fun r => innerProdMod2 r.1 x = innerProdMod2 r.1 y)
  simp only [card_univ] at htot
  simp only [ne_eq] at hcard_eq
  have h2 : 2 * #(univ.filter fun r : TemplateSet τ =>
      innerProdMod2 r.1 x = innerProdMod2 r.1 y) = Fintype.card (TemplateSet τ) := by omega
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  simp only [PMF.uniformOfFintype_apply, Set.mem_ofPred_eq, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_zero, add_zero]
  have hcard_pos : (0 : ℝ) < Fintype.card (TemplateSet τ) := Nat.cast_pos.mpr Fintype.card_pos
  have h2R : 2 * (#(univ.filter fun r : TemplateSet τ =>
      innerProdMod2 r.1 x = innerProdMod2 r.1 y) : ℝ) = Fintype.card (TemplateSet τ) := by
    exact_mod_cast h2
  rw [← div_eq_mul_inv, div_eq_iff hcard_pos.ne']
  linarith

/-- If `x` and `y` agree on every bit `k` where `τ k = true`, then `⟨r, x⟩ = ⟨r, y⟩` for every
`r : TemplateSet τ`. -/
theorem innerProdMod2_eq_of_template_agree {n : ℕ} {τ x y : BitString n}
    (hagree : ∀ k : Fin n, τ k = true → x k = y k) (r : TemplateSet τ) :
    innerProdMod2 r.1 x = innerProdMod2 r.1 y := by
  rw [innerProdMod2_eq_sum, innerProdMod2_eq_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  cases hτ : τ k
  · simp [r.2 k hτ]
  · rw [hagree k hτ]

/-- `α` independent inner-product tests on template `τ` determine whether `x` and `y` agree on
the support of `τ` with error probability at most `(1 / 2) ^ α`. -/
theorem prob_repeat_innerProd_err_le {n α : ℕ} (τ x y : BitString n) :
    ((Cslib.Probability.PMF.pi fun _ : Fin α => PMF.uniformOfFintype (TemplateSet τ)).toOuterMeasure
      {r | decide (∀ c : Fin α, innerProdMod2 (r c).1 x = innerProdMod2 (r c).1 y) ≠
        decide (∀ k : Fin n, τ k = true → x k = y k)}).toReal ≤ (1 / 2 : ℝ) ^ α := by
  classical
  by_cases hagree : ∀ k : Fin n, τ k = true → x k = y k
  · have hempty :
        {r : Fin α → TemplateSet τ |
          decide (∀ c : Fin α, innerProdMod2 (r c).1 x = innerProdMod2 (r c).1 y) ≠
            decide (∀ k : Fin n, τ k = true → x k = y k)} = ∅ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, ne_eq, not_not,
        decide_eq_decide]
      exact ⟨fun _ => hagree, fun _ c => innerProdMod2_eq_of_template_agree hagree (r c)⟩
    rw [hempty]
    simp only [MeasureTheory.measure_empty, ENNReal.toReal_zero]
    positivity
  · have hdiff : ∃ k : Fin n, τ k = true ∧ x k ≠ y k := by
      push Not at hagree; exact hagree
    have hevent :
        {r : Fin α → TemplateSet τ |
          decide (∀ c : Fin α, innerProdMod2 (r c).1 x = innerProdMod2 (r c).1 y) ≠
            decide (∀ k : Fin n, τ k = true → x k = y k)} =
        {r | ∀ c : Fin α, innerProdMod2 (r c).1 x = innerProdMod2 (r c).1 y} := by
      ext r
      simp [hagree]
    rw [hevent, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    have hsum_eq :
        ∑ r : Fin α → TemplateSet τ,
          (if r ∈ {r : Fin α → TemplateSet τ |
              ∀ c : Fin α, innerProdMod2 (r c).1 x = innerProdMod2 (r c).1 y}
           then (Cslib.Probability.PMF.pi
             (fun _ : Fin α => PMF.uniformOfFintype (TemplateSet τ)) r).toReal
           else 0) =
        (∑ r : TemplateSet τ,
          if innerProdMod2 r.1 x = innerProdMod2 r.1 y
          then (PMF.uniformOfFintype (TemplateSet τ) r).toReal else 0) ^ α := by
      have hterm (r : Fin α → TemplateSet τ) :
          (if r ∈ {r : Fin α → TemplateSet τ |
              ∀ c : Fin α, innerProdMod2 (r c).1 x = innerProdMod2 (r c).1 y}
           then (Cslib.Probability.PMF.pi
             (fun _ : Fin α => PMF.uniformOfFintype (TemplateSet τ)) r).toReal
           else 0) =
          ∏ c : Fin α, (if innerProdMod2 (r c).1 x = innerProdMod2 (r c).1 y
            then (PMF.uniformOfFintype (TemplateSet τ) (r c)).toReal else 0) := by
        simp only [Set.mem_ofPred_eq, Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
        split_ifs with hall
        · exact Finset.prod_congr rfl fun c _ => by simp [hall c]
        · push Not at hall
          obtain ⟨c₀, hc₀⟩ := hall
          exact (Finset.prod_eq_zero (mem_univ c₀) (by simp [hc₀])).symm
      simp_rw [hterm]
      rw [← Fintype.prod_sum (fun (_ : Fin α) (r : TemplateSet τ) =>
        if innerProdMod2 r.1 x = innerProdMod2 r.1 y
        then (PMF.uniformOfFintype (TemplateSet τ) r).toReal else 0),
        Finset.prod_const, card_univ, Fintype.card_fin]
    have hsingle := prob_innerProdMod2_eq_of_diff_template τ x y hdiff
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal] at hsingle
    have hcongr_single :
        (∑ r : TemplateSet τ,
          if innerProdMod2 r.1 x = innerProdMod2 r.1 y
          then (PMF.uniformOfFintype (TemplateSet τ) r).toReal else 0) = 1 / 2 := by
      refine (Finset.sum_congr rfl fun r _ => ?_).trans hsingle
      simp only [Set.mem_ofPred_eq]; split_ifs <;> rfl
    refine le_of_eq ?_
    refine (Finset.sum_congr rfl fun r _ => by split_ifs <;> rfl).trans (hsum_eq.trans ?_)
    rw [hcongr_single]

/-- A *packaged good base* repeating a single-package template family `pkg : Fin L → BitString n`
independently `t` times, together with the `n` standard basis vectors. -/
@[expose] def packagedGoodBase (n t L : ℕ) (pkg : Fin L → BitString n) : GoodBase n where
  m' := t * L
  templates ℓ := pkg (finProdFinEquiv.symm ℓ).2

/-- Size formula for `packagedGoodBase`. -/
@[simp] theorem packagedGoodBase_size (n t L : ℕ) (pkg : Fin L → BitString n) :
    (packagedGoodBase n t L pkg).size = n + t * L := rfl

/-- Embed `(basis ⊕ single-package)` coordinate into package `j` of `packagedGoodBase`. -/
@[expose] def packagedIdx {n t L : ℕ} (pkg : Fin L → BitString n) (j : Fin t) :
    Fin n ⊕ Fin L → Fin (packagedGoodBase n t L pkg).size
  | .inl k => ⟨k.1, by simp only [packagedGoodBase_size]; omega⟩
  | .inr u => ⟨n + (finProdFinEquiv (j, u)).1, by
      simp only [packagedGoodBase_size]
      exact Nat.add_lt_add_left (finProdFinEquiv (j, u)).2 n⟩

/-- Extract the `j`-th package sample `∀ u : Fin L, TemplateSet (pkg u)` from a sample of
`packagedGoodBase n t L pkg`. -/
@[expose] def packagedExtract {n t L : ℕ} {pkg : Fin L → BitString n}
    (r : (packagedGoodBase n t L pkg).Sample) (j : Fin t) (u : Fin L) : TemplateSet (pkg u) :=
  ⟨(r (finProdFinEquiv (j, u))).1, by
    simpa [packagedGoodBase] using (r (finProdFinEquiv (j, u))).2⟩

/-- Equivalence factoring `(packagedGoodBase n t L pkg).Sample` as `t` independent packages. -/
@[expose] def packagedSampleEquiv {n t L : ℕ} (pkg : Fin L → BitString n) :
    (packagedGoodBase n t L pkg).Sample ≃ (Fin t → ∀ u : Fin L, TemplateSet (pkg u)) where
  toFun r j u := packagedExtract r j u
  invFun s ℓ :=
    ⟨(s (finProdFinEquiv.symm ℓ).1 (finProdFinEquiv.symm ℓ).2).1,
      (s (finProdFinEquiv.symm ℓ).1 (finProdFinEquiv.symm ℓ).2).2⟩
  left_inv r := by
    funext (ℓ : Fin (t * L)); apply Subtype.ext
    change (r (finProdFinEquiv (finProdFinEquiv.symm ℓ))).1 = (r ℓ).1
    rw [Equiv.apply_symm_apply]
  right_inv s := by
    funext j u; apply Subtype.ext
    dsimp only [packagedExtract]
    have h1 : (finProdFinEquiv.symm (finProdFinEquiv (j, u))).1 = j := by simp
    have h2 : (finProdFinEquiv.symm (finProdFinEquiv (j, u))).2 = u := by simp
    rw [h1, h2]

/-- Single-package uniform distribution `∏_{u < L} uniformOfFintype (TemplateSet (pkg u))`. -/
noncomputable def packagePMF {n L : ℕ} (pkg : Fin L → BitString n) :
    PMF (∀ u : Fin L, TemplateSet (pkg u)) :=
  Cslib.Probability.PMF.pi fun u : Fin L => PMF.uniformOfFintype (TemplateSet (pkg u))

/-- `packagePMF pkg` assigns uniform probability `(|∀ u, TemplateSet (pkg u)|)⁻¹` to each sample. -/
theorem packagePMF_apply_eq_inv {n L : ℕ} (pkg : Fin L → BitString n)
    (r : ∀ u : Fin L, TemplateSet (pkg u)) :
    packagePMF pkg r =
      (Fintype.card (∀ u : Fin L, TemplateSet (pkg u)) : ENNReal)⁻¹ := by
  classical
  simp only [packagePMF, Cslib.Probability.PMF.pi_apply, PMF.uniformOfFintype_apply,
    Fintype.card_pi, Nat.cast_prod]
  exact (ENNReal.prod_inv_distrib fun _ _ _ _ _ =>
    Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)).symm

/-- Pushing `(packagedGoodBase n t L pkg).uniform` along `packagedSampleEquiv` gives the
`t`-fold product of `packagePMF pkg`. -/
theorem map_packagedSampleEquiv_uniform {n t L : ℕ} (pkg : Fin L → BitString n) :
    (packagedGoodBase n t L pkg).uniform.map (packagedSampleEquiv pkg) =
      Cslib.Probability.PMF.pi (fun _ : Fin t => packagePMF pkg) := by
  classical
  ext s
  have hpi_const :
      Cslib.Probability.PMF.pi (fun _ : Fin t => packagePMF pkg) s =
        (Fintype.card ((packagedGoodBase n t L pkg).Sample) : ENNReal)⁻¹ := by
    have hcard : Fintype.card ((packagedGoodBase n t L pkg).Sample) =
        (∏ u : Fin L, Fintype.card (TemplateSet (pkg u))) ^ t := by
      rw [Fintype.card_congr (packagedSampleEquiv pkg), Fintype.card_fun, Fintype.card_fin,
        Fintype.card_pi]
    simp only [Cslib.Probability.PMF.pi_apply, packagePMF, PMF.uniformOfFintype_apply, hcard,
      Nat.cast_pow, Nat.cast_prod, ENNReal.inv_pow, Finset.prod_const, card_univ, Fintype.card_fin]
    congr 1
    exact (ENNReal.prod_inv_distrib fun _ _ _ _ _ =>
      Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)).symm
  rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single ((packagedSampleEquiv pkg).symm s)]
  · simp only [Equiv.apply_symm_apply, ↓reduceIte, GoodBase.uniform_apply, hpi_const]
  · intro r _ hr
    have hne : s ≠ packagedSampleEquiv pkg r := fun h => hr (by rw [h]; simp)
    simp [hne]
  · simp

/-- Evaluating a lifted single-package tree on `B.oracle r x` depends only on `x` and the `j`-th
package `packagedExtract r j`. -/
theorem eval_packagedTree {n t L : ℕ} (pkg : Fin L → BitString n)
    (r : (packagedGoodBase n t L pkg).Sample) (j : Fin t) (x : BitString n)
    (T : DecisionTree (Fin n ⊕ Fin L) Bool) :
    (mapQueryTree (packagedIdx pkg j) T).eval ((packagedGoodBase n t L pkg).oracle r x) =
      T.eval (Sum.elim x fun u => innerProdMod2 (packagedExtract r j u).1 x) := by
  rw [eval_mapQueryTree]
  congr 1
  funext c
  cases c with
  | inl k =>
    simp only [Function.comp_apply, packagedIdx, Sum.elim_inl]
    exact GoodBase.oracle_basis (packagedGoodBase n t L pkg) r x k
  | inr u =>
    simp only [packagedIdx, packagedExtract, Function.comp_apply, Sum.elim_inr]
    exact GoodBase.oracle_rand (packagedGoodBase n t L pkg) r x (finProdFinEquiv (j, u))

/-- **Newman's Hoeffding + Union Bound for Packaged Good Bases**:
Given `B = packagedGoodBase n t L pkg` with `t = 72 * (2 * n + 4)`, a finite query index set `Q`
with `Fintype.card Q ≤ 2 ^ (n + 2)`, target Boolean functions `target : Q → BitString n → Bool`,
and single-package depth-`≤ D` decision trees `pkgTree r_pkg q` that compute `target q x` with
error probability `≤ 1 / 12` under `r_pkg ← packagePMF pkg` for every `(q, x)`, the uniform
average over `j : Fin t` produces degree-`≤ D` polynomials `qPoly r q` such that with probability
at least `2 / 3` over `r ← B.uniform`, `|qPoly r q (B.oracle r x) - bitVal ℝ (target q x)| ≤ 1 / 6`
simultaneously for ALL `q : Q` and `x : BitString n`. -/
theorem packagedGoodBase_newman_approx {n L D : ℕ} {Q : Type*} [Fintype Q]
    (hQcard : Fintype.card Q ≤ 2 ^ (n + 2))
    (pkg : Fin L → BitString n) (target : Q → BitString n → Bool)
    (pkgTree : (∀ u : Fin L, TemplateSet (pkg u)) → Q → DecisionTree (Fin n ⊕ Fin L) Bool)
    (hdepth : ∀ r_pkg q, (pkgTree r_pkg q).depth ≤ D)
    (herr : ∀ (q : Q) (x : BitString n),
      ((packagePMF pkg).toOuterMeasure
        {r_pkg | (pkgTree r_pkg q).eval (Sum.elim x fun u => innerProdMod2 (r_pkg u).1 x) ≠
          target q x}).toReal ≤ 1 / 12) :
    let t := 72 * (2 * n + 4)
    let B := packagedGoodBase n t L pkg
    ∃ qPoly : B.Sample → Q → BitString B.size → ℝ,
      (∀ r q, qPoly r q ∈ lowDegree ℝ (Fin B.size) D) ∧
      (2 / 3 : ℝ) ≤ (B.uniform.toOuterMeasure
        {r | ∀ (q : Q) (x : BitString n),
          |qPoly r q (B.oracle r x) - bitVal ℝ (target q x)| ≤ 1 / 6}).toReal := by
  classical
  intro t B
  have ht_pos : (0 : ℝ) < t := by simp only [t]; positivity
  let qPoly (r : B.Sample) (q : Q) (y : BitString B.size) : ℝ :=
    (1 / (t : ℝ)) * ∑ j : Fin t,
      bitVal ℝ ((mapQueryTree (packagedIdx pkg j) (pkgTree (packagedExtract r j) q)).eval y)
  refine ⟨qPoly, ?_, ?_⟩
  · intro r q
    have hsmul : qPoly r q = (1 / (t : ℝ)) • ∑ j : Fin t,
        (fun y => bitVal ℝ ((mapQueryTree (packagedIdx pkg j)
          (pkgTree (packagedExtract r j) q)).eval y)) := by
      funext y; simp only [qPoly, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    rw [hsmul]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ => ?_)
    have hdeg := DecisionTree.comp_eval_mem_lowDegree (R := ℝ) (bitVal ℝ)
      (mapQueryTree (packagedIdx pkg j) (pkgTree (packagedExtract r j) q))
    rw [depth_mapQueryTree] at hdeg
    exact lowDegree_mono (hdepth (packagedExtract r j) q) hdeg
  · have hcompl :
        (B.uniform.toOuterMeasure
          {r | ∀ (q : Q) (x : BitString n),
            |qPoly r q (B.oracle r x) - bitVal ℝ (target q x)| ≤ 1 / 6}).toReal +
        (B.uniform.toOuterMeasure
          {r | ∃ (q : Q) (x : BitString n),
            1 / 6 < |qPoly r q (B.oracle r x) - bitVal ℝ (target q x)|}).toReal = 1 := by
      have hceq :
          ({r : B.Sample | ∀ (q : Q) (x : BitString n),
            |qPoly r q (B.oracle r x) - bitVal ℝ (target q x)| ≤ 1 / 6})ᶜ =
          {r | ∃ (q : Q) (x : BitString n),
            1 / 6 < |qPoly r q (B.oracle r x) - bitVal ℝ (target q x)|} := by
        ext r; simp
      rw [← hceq]
      exact Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl B.uniform _
    suffices hbad :
        (B.uniform.toOuterMeasure
          {r | ∃ (q : Q) (x : BitString n),
            1 / 6 < |qPoly r q (B.oracle r x) - bitVal ℝ (target q x)|}).toReal ≤ 1 / 3 by
      linarith
    have hsingle (q : Q) (x : BitString n) :
        (B.uniform.toOuterMeasure
          {r | 1 / 6 < |qPoly r q (B.oracle r x) - bitVal ℝ (target q x)|}).toReal ≤
          (1 / 2 : ℝ) ^ (2 * n + 4) := by
      let W (r_pkg : ∀ u : Fin L, TemplateSet (pkg u)) : ℝ :=
        if (pkgTree r_pkg q).eval (Sum.elim x fun u => innerProdMod2 (r_pkg u).1 x) ≠ target q x
        then 1 else 0
      have hdiff_eq (r : B.Sample) :
          |qPoly r q (B.oracle r x) - bitVal ℝ (target q x)| =
            (1 / (t : ℝ)) * ∑ j : Fin t, W (packagedExtract r j) := by
        have hsum_term (j : Fin t) :
            bitVal ℝ ((mapQueryTree (packagedIdx pkg j)
              (pkgTree (packagedExtract r j) q)).eval (B.oracle r x)) -
              bitVal ℝ (target q x) =
            (if target q x then -1 else 1) * W (packagedExtract r j) := by
          rw [eval_packagedTree]
          simp only [W]
          cases (pkgTree (packagedExtract r j) q).eval
            (Sum.elim x fun u => innerProdMod2 (packagedExtract r j u).1 x) <;>
          cases target q x <;> simp
        have hrew : qPoly r q (B.oracle r x) - bitVal ℝ (target q x) =
            (1 / (t : ℝ)) * ((if target q x then (-1 : ℝ) else 1) *
              ∑ j : Fin t, W (packagedExtract r j)) := by
          have h1 : bitVal ℝ (target q x) =
              (1 / (t : ℝ)) * ∑ _j : Fin t, bitVal ℝ (target q x) := by
            simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [ht_pos.ne']
          conv_lhs => rw [h1]
          simp only [qPoly, ← mul_sub, ← Finset.sum_sub_distrib, hsum_term, ← Finset.mul_sum]
        rw [hrew, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / t)]
        have hsign : |(if target q x then (-1 : ℝ) else 1)| = 1 := by
          cases target q x <;> norm_num
        have hWnn : 0 ≤ ∑ j : Fin t, W (packagedExtract r j) :=
          Finset.sum_nonneg fun j _ => by simp only [W]; split_ifs <;> norm_num
        rw [hsign, one_mul, abs_of_nonneg hWnn]
      let μ_dist := Cslib.Probability.PMF.pi (fun _ : Fin t => packagePMF pkg)
      have hpush :
          B.uniform.toOuterMeasure
            {r | 1 / 6 < |qPoly r q (B.oracle r x) - bitVal ℝ (target q x)|} =
          μ_dist.toOuterMeasure {s | (t : ℝ) / 6 < ∑ j : Fin t, W (s j)} := by
        have hmap := map_packagedSampleEquiv_uniform (t := t) pkg
        simp only [μ_dist, ← hmap]
        rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
        rw [tsum_fintype, tsum_fintype]
        refine (Fintype.sum_equiv (packagedSampleEquiv pkg) _ _ fun r => ?_)
        have hmem :
            (r ∈ {r : B.Sample | 1 / 6 < |qPoly r q (B.oracle r x) - bitVal ℝ (target q x)|}) ↔
            (packagedSampleEquiv pkg r ∈ {s : Fin t → ∀ u : Fin L, TemplateSet (pkg u) |
              (t : ℝ) / 6 < ∑ j : Fin t, W (s j)}) := by
          change (1 / 6 < |qPoly r q (B.oracle r x) - bitVal ℝ (target q x)|) ↔
            ((t : ℝ) / 6 < ∑ j : Fin t, W (packagedExtract r j))
          rw [hdiff_eq r]
          constructor
          · intro h
            have := mul_lt_mul_of_pos_left h ht_pos
            field_simp [ht_pos.ne'] at this
            linarith
          · intro h
            have h1 : (t : ℝ) * (1 / 6) < ∑ j : Fin t, W (packagedExtract r j) := by linarith
            calc (1 / 6 : ℝ) = (1 / (t : ℝ)) * ((t : ℝ) * (1 / 6)) := by field_simp [ht_pos.ne']
              _ < (1 / (t : ℝ)) * ∑ j : Fin t, W (packagedExtract r j) :=
                mul_lt_mul_of_pos_left h1 (by positivity)
        have hprob_eq :
            ((packagedGoodBase n t L pkg).uniform.map (packagedSampleEquiv pkg))
              (packagedSampleEquiv pkg r) = B.uniform r := by
          rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single r]
          · simp [B]
          · intro r' _ hr'
            have hne : packagedSampleEquiv pkg r ≠ packagedSampleEquiv pkg r' :=
              fun h => hr' ((packagedSampleEquiv pkg).injective h).symm
            simp [hne]
          · simp
        by_cases hm : r ∈ {r : B.Sample |
            1 / 6 < |qPoly r q (B.oracle r x) - bitVal ℝ (target q x)|}
        · simp only [Set.indicator, hm, hmem.mp hm, ↓reduceIte, hprob_eq]
        · simp only [Set.indicator, hm, mt hmem.mpr hm, ↓reduceIte]
      rw [hpush]
      have hmean_one : ∑ a, (packagePMF pkg a).toReal * W a ≤ 1 / 12 := by
        have h := herr q x
        rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal] at h
        refine le_trans (le_of_eq ?_) h
        exact Finset.sum_congr rfl fun a _ => by
          simp only [W, Set.mem_ofPred_eq]; split_ifs <;> ring
      have hsub_hoeff :
          {s : Fin t → ∀ u : Fin L, TemplateSet (pkg u) | (t : ℝ) / 6 < ∑ j : Fin t, W (s j)} ⊆
          {s | (∑ _j : Fin t, ∑ a, (packagePMF pkg a).toReal * W a) +
              (Fintype.card (Fin t) : ℝ) * (1 / 12) ≤ ∑ j : Fin t, W (s j)} := by
        intro s hs
        simp only [Set.mem_ofPred_eq, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs ⊢
        have : (t : ℝ) * ∑ a, (packagePMF pkg a).toReal * W a ≤ (t : ℝ) * (1 / 12) :=
          mul_le_mul_of_nonneg_left hmean_one ht_pos.le
        linarith
      have hhoeff := Cslib.Probability.PMF.pi_sum_ge_mean_add_card_mul
        (fun _ : Fin t => packagePMF pkg) (fun _ a => W a)
        (fun _ a _ => by simp only [W]; split_ifs <;> simp) (γ := 1 / 12) (by norm_num)
      have hexp_le : Real.exp (-2 * (Fintype.card (Fin t) : ℝ) * (1 / 12 : ℝ) ^ 2) ≤
          (1 / 2 : ℝ) ^ (2 * n + 4) := by
        have harg : -2 * (Fintype.card (Fin t) : ℝ) * (1 / 12 : ℝ) ^ 2 =
            ((2 * n + 4 : ℕ) : ℝ) * (-1 : ℝ) := by
          simp only [Fintype.card_fin, t]; push_cast; ring
        rw [harg, Real.exp_nat_mul]
        have hexp1 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
          rw [Real.exp_neg, inv_eq_one_div]
          exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
        exact pow_le_pow_left₀ (Real.exp_nonneg _) hexp1 (2 * n + 4)
      exact (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        (MeasureTheory.measure_mono hsub_hoeff)).trans (hhoeff.trans hexp_le)
    have hsub_all :
        {r : B.Sample | ∃ (q : Q) (x : BitString n),
          1 / 6 < |qPoly r q (B.oracle r x) - bitVal ℝ (target q x)|} ⊆
        ⋃ p ∈ (univ : Finset (Q × BitString n)),
          {r : B.Sample | 1 / 6 < |qPoly r p.1 (B.oracle r p.2) - bitVal ℝ (target p.1 p.2)|} := by
      intro r ⟨q, x, h⟩
      exact Set.mem_biUnion (mem_univ (q, x)) h
    calc (B.uniform.toOuterMeasure
            {r | ∃ (q : Q) (x : BitString n),
              1 / 6 < |qPoly r q (B.oracle r x) - bitVal ℝ (target q x)|}).toReal
        ≤ (B.uniform.toOuterMeasure
            (⋃ p ∈ (univ : Finset (Q × BitString n)),
              {r : B.Sample |
                1 / 6 < |qPoly r p.1 (B.oracle r p.2) - bitVal ℝ (target p.1 p.2)|})).toReal :=
          ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
            (MeasureTheory.measure_mono hsub_all)
      _ ≤ ∑ p ∈ (univ : Finset (Q × BitString n)),
            (B.uniform.toOuterMeasure
              {r : B.Sample |
                1 / 6 < |qPoly r p.1 (B.oracle r p.2) - bitVal ℝ (target p.1 p.2)|}).toReal :=
          Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le B.uniform _ _
      _ ≤ ∑ _p ∈ (univ : Finset (Q × BitString n)), (1 / 2 : ℝ) ^ (2 * n + 4) :=
          Finset.sum_le_sum fun p _ => hsingle p.1 p.2
      _ = (Fintype.card Q : ℝ) * (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ (2 * n + 4) := by
          simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_bool, nsmul_eq_mul]
          push_cast; ring
      _ ≤ (2 : ℝ) ^ (n + 2) * (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ (2 * n + 4) := by
          have hQR : (Fintype.card Q : ℝ) ≤ (2 : ℝ) ^ (n + 2) := by exact_mod_cast hQcard
          gcongr
      _ = 1 / 4 := by
          rw [← pow_add, one_div_pow, show n + 2 + n = 2 * n + 2 by omega,
            show 2 * n + 4 = (2 * n + 2) + 2 by omega, pow_add]
          field_simp
          ring
      _ ≤ 1 / 3 := by norm_num

end Papers.arxiv_2303_03921
