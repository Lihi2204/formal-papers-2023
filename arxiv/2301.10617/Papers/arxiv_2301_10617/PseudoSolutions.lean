module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Krajíček, "Extended Nullstellensatz
   proof systems", arXiv:2301.10617v1, https://arxiv.org/abs/2301.10617, DOI:
   https://doi.org/10.1090/proc/16709. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.ProofComplexity.ExtendedNullstellensatz
public import PaperLib.Logic.ProofComplexity.Nullstellensatz
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Algebra.Field.IsField
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.Fintype.BigOperators
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3 (Part 1): Pseudo-Solutions and Companion-Block Averaging

This module formalizes the first part of Section 3 of Jan Krajíček,
*"Extended Nullstellensatz proof systems"* (`arXiv:2301.10617v1`):

1. **Designs, decision trees, and $(d, e, \gamma)$-pseudo-solutions** (Definition `\label{1.1}`,
   `IsPseudoSolution`, `isPseudoSolution_iff`).
2. **Factor polynomials and probabilistic non-vanishing bound for a single companion block**
   (Eq. `\label{9.7.21a}` and Lemma `\label{2.3}`, `IsFactorPoly`,
   `single_block_nonvanishing_prob`).
3. **Stratified extension-block disjointness and bottom-up level-by-level averaging**
   (Lemma `\label{2.4a}`, `areBlocksStratified_of_levels`, `activeBlockPolys_disjoint`,
   `exists_ext_eval_vanishing_factor_deg_le`, `exists_ext_eval_vanishing_factor`).

## Main declarations

- `Papers.arxiv_2301_10617.IsFactorPoly`,
  `Papers.arxiv_2301_10617.IsPseudoSolution`,
  `Papers.arxiv_2301_10617.single_block_nonvanishing_prob`.
- `Papers.arxiv_2301_10617.areBlocksStratified_of_levels`,
  `Papers.arxiv_2301_10617.activeBlockPolys_disjoint`,
  `Papers.arxiv_2301_10617.exists_ext_eval_vanishing_factor_deg_le`,
  `Papers.arxiv_2301_10617.exists_ext_eval_vanishing_factor`.

## Source correspondence

- `main.tex` (Definition `\label{1.1}`, Eq. `\label{9.7.21a}`):
  `IsPseudoSolution`, `IsFactorPoly`.
- `main.tex` (Lemma `\label{2.3}`):
  `single_block_nonvanishing_prob`.
- `main.tex` (Lemma `\label{2.4a}`):
  `areBlocksStratified_of_levels`, `activeBlockPolys_disjoint`,
  `exists_ext_eval_vanishing_factor_deg_le`, `exists_ext_eval_vanishing_factor`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_10617

open ProofComplexity

section Helpers

private lemma evalRight_congr_vars' {R : Type*} [CommRing R] {σ τ : Type*}
    {b₁ b₂ : τ → R} {f : MvPolynomial (σ ⊕ τ) R}
    (h : ∀ r : τ, Sum.inr r ∈ f.vars → b₁ r = b₂ r) :
    evalRight (σ := σ) b₁ f = evalRight (σ := σ) b₂ f := by
  apply MvPolynomial.hom_congr_vars (by ext; simp) _ rfl
  rintro (x | r) _
  · intro _; simp [evalRight_X_inl]
  · intro hx; simp [evalRight_X_inr, h r hx]

private lemma mem_foldr_union_iff' {α : Type*} [DecidableEq α] {l : List (Finset α)} {x : α} :
    x ∈ l.foldr (· ∪ ·) ∅ ↔ ∃ s ∈ l, x ∈ s := by
  induction l with | nil => simp | cons _ _ ih => simp [ih]

private lemma totalDegree_rename_inl' {R : Type*} [CommRing R] {σ τ : Type*}
    (f : MvPolynomial σ R) :
    (MvPolynomial.rename (Sum.inl : σ → σ ⊕ τ) f).totalDegree = f.totalDegree := by
  refine le_antisymm (MvPolynomial.totalDegree_rename_le Sum.inl f) ?_
  have heq : evalRight (fun _ : τ ↦ (0 : R)) (MvPolynomial.rename Sum.inl f) = f := by
    simp [evalRight_rename_inl]
  calc f.totalDegree
      = (evalRight (fun _ : τ ↦ (0 : R)) (MvPolynomial.rename Sum.inl f)).totalDegree := by
        rw [heq]
    _ ≤ (MvPolynomial.rename (Sum.inl : σ → σ ⊕ τ) f).totalDegree :=
        totalDegree_evalRight_le _ _

private lemma mem_vars_iff_degreeOf_pos' {R : Type*} [CommRing R] {σ : Type*}
    (f : MvPolynomial σ R) (v : σ) :
    v ∈ f.vars ↔ 0 < f.degreeOf v := by
  classical
  constructor
  · intro hv
    rw [MvPolynomial.degreeOf_eq_sup]
    obtain ⟨m, hm, hmv⟩ := (MvPolynomial.mem_vars_iff_mem_support _).mp hv
    exact Nat.pos_of_ne_zero fun h0 ↦
      (Finsupp.mem_support_iff.mp hmv)
        (Nat.eq_zero_of_le_zero (h0 ▸ Finset.le_sup (f := fun m ↦ m v) hm))
  · intro hpos
    rw [MvPolynomial.degreeOf_eq_sup] at hpos
    by_contra hnot
    have hsup0 : (f.support.sup fun m ↦ m v) = 0 :=
      Finset.sup_eq_zero.mpr fun m hm ↦ by
        by_contra hmv
        exact hnot ((MvPolynomial.mem_vars_iff_mem_support _).mpr
          ⟨m, hm, Finsupp.mem_support_iff.mpr hmv⟩)
    omega

private lemma mem_vars_mul_left' {R : Type*} [CommRing R] [IsDomain R] {σ : Type*}
    {p q : MvPolynomial σ R} (hp : p ≠ 0) (hq : q ≠ 0) {v : σ} (hv : v ∈ p.vars) :
    v ∈ (p * q).vars := by
  rw [mem_vars_iff_degreeOf_pos', MvPolynomial.degreeOf_mul_eq hp hq]
  have := (mem_vars_iff_degreeOf_pos' p v).mp hv
  omega

private lemma mem_vars_mul_right' {R : Type*} [CommRing R] [IsDomain R] {σ : Type*}
    {p q : MvPolynomial σ R} (hp : p ≠ 0) (hq : q ≠ 0) {v : σ} (hv : v ∈ q.vars) :
    v ∈ (p * q).vars := by
  rw [mem_vars_iff_degreeOf_pos', MvPolynomial.degreeOf_mul_eq hp hq]
  have := (mem_vars_iff_degreeOf_pos' q v).mp hv
  omega

private lemma mem_vars_finset_prod' {R : Type*} [CommRing R] [IsDomain R] {σ ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial σ R) (hne : ∀ u ∈ s, f u ≠ 0)
    {u₀ : ι} (hu₀ : u₀ ∈ s) {v : σ} (hv : v ∈ (f u₀).vars) :
    v ∈ (∏ u ∈ s, f u).vars := by
  classical
  induction s using Finset.induction_on with
  | empty => exact False.elim (Finset.notMem_empty u₀ hu₀)
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have ha_ne : f a ≠ 0 := hne a (Finset.mem_insert_self a t)
    have ht_ne : (∏ u ∈ t, f u) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun u hu ↦ hne u (Finset.mem_insert_of_mem hu)
    rcases Finset.mem_insert.mp hu₀ with rfl | hu₀'
    · exact mem_vars_mul_left' ha_ne ht_ne hv
    · exact mem_vars_mul_right' ha_ne ht_ne
        (ih (fun u hu ↦ hne u (Finset.mem_insert_of_mem hu)) hu₀')

private lemma companionFactor_ne_zero' {p m h : ℕ} [Fact p.Prime] {σ τ : Type*}
    (g : Fin m → MvPolynomial (σ ⊕ τ) (ZMod p)) (r : Fin h → Fin m → τ) (u : Fin h) :
    companionFactor g r u ≠ 0 := by
  intro h0
  have hc := congrArg MvPolynomial.constantCoeff h0
  simp only [companionFactor_def, map_sub, map_one, map_sum, map_mul, MvPolynomial.constantCoeff_X,
    zero_mul, Finset.sum_const_zero, sub_zero, map_zero] at hc
  exact one_ne_zero hc

private lemma companionExtPoly_ne_zero_iff' {p m h : ℕ} [Fact p.Prime] {σ τ : Type*}
    (g : Fin m → MvPolynomial (σ ⊕ τ) (ZMod p)) (r : Fin h → Fin m → τ) (i : Fin m) :
    companionExtPoly g r i ≠ 0 ↔ g i ≠ 0 := by
  have hP : (∏ u : Fin h, companionFactor g r u) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun u _ ↦ companionFactor_ne_zero' g r u
  simp only [companionExtPoly_def, ← companionFactor_def, ne_eq, mul_eq_zero, hP, or_false]

private lemma one_sub_div_pow_le_exp_neg' {p : ℕ} (hp : 0 < p) (h : ℕ) :
    (((p - 1 : ℕ) : ℝ) / (p : ℝ)) ^ h ≤ Real.exp (-((h : ℝ) / (p : ℝ))) := by
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hbase : ((p - 1 : ℕ) : ℝ) / (p : ℝ) = 1 - 1 / (p : ℝ) := by
    rw [Nat.cast_sub hp, Nat.cast_one, sub_div, div_self hpR.ne']
  have hstep : ((p - 1 : ℕ) : ℝ) / (p : ℝ) ≤ Real.exp (-(1 / (p : ℝ))) := by
    rw [hbase]; linarith [Real.add_one_le_exp (-(1 / (p : ℝ)))]
  calc (((p - 1 : ℕ) : ℝ) / (p : ℝ)) ^ h ≤ (Real.exp (-(1 / (p : ℝ)))) ^ h :=
        pow_le_pow_left₀ (by positivity) hstep h
    _ = Real.exp ((h : ℝ) * (-(1 / (p : ℝ)))) := (Real.exp_nat_mul _ h).symm
    _ = Real.exp (-((h : ℝ) / (p : ℝ))) := by ring_nf

private lemma split_assign_card' {p h : ℕ} [Fact p.Prime] {τ : Type*} [DecidableEq τ]
    (R_vars : Finset τ) (extVar : Fin h → τ) (hinj : Function.Injective extVar)
    (hsub : Finset.univ.image extVar ⊆ R_vars) (P : (τ → ZMod p) → Prop) [DecidablePred P]
    (hfib : ∀ b₀ : τ → ZMod p,
      ((Finset.univ.filter fun w : Fin h → ZMod p ↦
        P (fun r ↦ @dite _ (∃ u, extVar u = r) (Classical.propDecidable _)
          (fun hm ↦ w (Classical.choose hm)) (fun _ ↦ b₀ r))).card) ≤ (p - 1) ^ h) :
    ((Finset.univ.filter fun b : R_vars → ZMod p ↦
        P (fun r ↦ if hr : r ∈ R_vars then b ⟨r, hr⟩ else 0)).card : ℝ) ≤
      Real.exp (-((h : ℝ) / (p : ℝ))) * (Fintype.card (R_vars → ZMod p) : ℝ) := by
  classical
  set S_u : Finset R_vars := Finset.univ.image fun u : Fin h ↦
    ⟨extVar u, hsub (Finset.mem_image_of_mem _ (Finset.mem_univ u))⟩
  set S_rest : Finset R_vars := Finset.univ \ S_u
  let emb : Fin h ↪ R_vars :=
    ⟨fun u ↦ ⟨extVar u, hsub (Finset.mem_image_of_mem _ (Finset.mem_univ u))⟩,
      fun _ _ heq ↦ hinj (Subtype.mk.inj heq)⟩
  let splitE : (R_vars → ZMod p) ≃ ((Fin h → ZMod p) × (S_rest → ZMod p)) :=
    { toFun := fun b ↦ (fun u ↦ b (emb u), fun x ↦ b x.1)
      invFun := fun ⟨w, rest⟩ x ↦ if hx : x ∈ S_u then w (Classical.choose (Finset.mem_image.mp hx))
        else rest ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩
      left_inv := fun b ↦ by
        ext x; dsimp only; split_ifs with hx
        · exact congrArg b (Classical.choose_spec (Finset.mem_image.mp hx)).2
        · rfl
      right_inv := fun ⟨w, rest⟩ ↦ by
        ext1
        · ext u; dsimp only
          have hx : emb u ∈ S_u := Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩
          rw [dite_eq_left hx]
          exact congrArg w (emb.injective (Classical.choose_spec (Finset.mem_image.mp hx)).2)
        · ext ⟨x, hx⟩; dsimp only; rw [dite_eq_right (Finset.mem_sdiff.mp hx).2] }
  let extA (b : R_vars → ZMod p) (r : τ) : ZMod p := if hr : r ∈ R_vars then b ⟨r, hr⟩ else 0
  have hcard_eq : (Finset.univ.filter fun b : R_vars → ZMod p ↦ P (extA b)).card =
      (Finset.univ.filter fun pair : (Fin h → ZMod p) × (S_rest → ZMod p) ↦
        P (extA (splitE.symm pair))).card :=
    Finset.card_bij (fun b _ ↦ splitE b) (fun _ hb ↦ by simpa using Finset.mem_filter.mp hb)
      (fun _ _ _ _ h ↦ splitE.injective h)
      (fun pair hp ↦ ⟨splitE.symm pair, by simpa using Finset.mem_filter.mp hp, by simp⟩)
  have hprod_le : (Finset.univ.filter fun pair : (Fin h → ZMod p) × (S_rest → ZMod p) ↦
        P (extA (splitE.symm pair))).card ≤ (p - 1) ^ h * Fintype.card (S_rest → ZMod p) := by
    rw [← Finset.univ_product_univ, Finset.card_eq_sum_ones, Finset.sum_filter,
      Finset.sum_product_right]
    simp_rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
    have hstep : ∀ rest : S_rest → ZMod p, (Finset.univ.filter fun w : Fin h → ZMod p ↦
        P (extA (splitE.symm (w, rest)))).card ≤ (p - 1) ^ h := fun rest ↦ by
      have heq_fn : ∀ w : Fin h → ZMod p, extA (splitE.symm (w, rest)) =
          fun r ↦ @dite _ (∃ u, extVar u = r) (Classical.propDecidable _)
            (fun hmem ↦ w (Classical.choose hmem))
            (fun _ ↦ extA (splitE.symm (0, rest)) r) := fun w ↦ by
        ext r; by_cases hmem : ∃ u, extVar u = r
        · rw [dite_eq_left hmem]; set u := Classical.choose hmem
          have hu := Classical.choose_spec hmem; rw [← hu]
          have hmem' : extVar u ∈ R_vars := (emb u).2
          dsimp only [extA]; rw [dite_eq_left hmem']
          exact congrFun (congrArg Prod.fst (splitE.apply_symm_apply (w, rest))) u
        · rw [dite_eq_right hmem]; dsimp only [extA]; split_ifs with hr
          · have hnot : (⟨r, hr⟩ : R_vars) ∉ S_u := fun hs ↦ by
              obtain ⟨u, _, heq⟩ := Finset.mem_image.mp hs; exact hmem ⟨u, Subtype.mk.inj heq⟩
            simp [splitE, dite_eq_right hnot]
          · rfl
      have hsub_w : (Finset.univ.filter fun w : Fin h → ZMod p ↦ P (extA (splitE.symm (w, rest)))) =
          (Finset.univ.filter fun w : Fin h → ZMod p ↦
            P (fun r ↦ @dite _ (∃ u, extVar u = r) (Classical.propDecidable _)
              (fun hm ↦ w (Classical.choose hm)) (fun _ ↦ extA (splitE.symm (0, rest)) r))) := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [heq_fn w]
      rw [hsub_w]; exact hfib (extA (splitE.symm (0, rest)))
    calc (∑ rest : S_rest → ZMod p, _) ≤ ∑ _ : S_rest → ZMod p, (p - 1) ^ h :=
          Finset.sum_le_sum fun rest _ ↦ hstep rest
      _ = (p - 1) ^ h * Fintype.card (S_rest → ZMod p) := by simp [mul_comm]
  have htotal : Fintype.card (R_vars → ZMod p) = p ^ h * Fintype.card (S_rest → ZMod p) := by
    rw [Fintype.card_congr splitE, Fintype.card_prod, Fintype.card_pi_const, ZMod.card]
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hexp := one_sub_div_pow_le_exp_neg' hp_pos h
  rw [div_pow, div_le_iff₀ (pow_pos (Nat.cast_pos.mpr hp_pos) h)] at hexp
  calc ((Finset.univ.filter fun b : R_vars → ZMod p ↦ P (extA b)).card : ℝ)
      ≤ ((p - 1 : ℕ) : ℝ) ^ h * (Fintype.card (S_rest → ZMod p) : ℝ) := by
        exact_mod_cast hcard_eq ▸ hprod_le
    _ ≤ (Real.exp (-((h : ℝ) / (p : ℝ))) * (p : ℝ) ^ h) * _ :=
        mul_le_mul_of_nonneg_right hexp (Nat.cast_nonneg _)
    _ = Real.exp (-((h : ℝ) / (p : ℝ))) * (Fintype.card (R_vars → ZMod p) : ℝ) := by
        rw [htotal]; push_cast; ring

private lemma exists_min_bad_of_avg' {α β : Type*} [Fintype α] [Nonempty α]
    (s : Finset β) (P : α → β → Prop) [DecidableRel P] (c : ℝ)
    (hsum : ∀ b ∈ s,
      ((Finset.univ.filter fun a : α ↦ P a b).card : ℝ) ≤ c * (Fintype.card α : ℝ)) :
    ∃ a : α, ((s.filter fun b : β ↦ P a b).card : ℝ) ≤ c * (s.card : ℝ) := by
  by_contra hnone; push Not at hnone
  have h1 : (Fintype.card α : ℝ) * (c * (s.card : ℝ)) <
      ∑ a : α, ((s.filter fun b : β ↦ P a b).card : ℝ) := by
    simpa [Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := α)) fun a _ ↦ hnone a
  have h2 : (∑ a : α, (s.filter fun b : β ↦ P a b).card) =
      ∑ b ∈ s, (Finset.univ.filter fun a : α ↦ P a b).card := by
    simp only [Finset.card_filter]; rw [Finset.sum_comm]
  have h2R : (∑ a : α, ((s.filter fun b : β ↦ P a b).card : ℝ)) =
      ∑ b ∈ s, ((Finset.univ.filter fun a : α ↦ P a b).card : ℝ) := by exact_mod_cast h2
  have h3 : (∑ b ∈ s, ((Finset.univ.filter fun a : α ↦ P a b).card : ℝ)) ≤
      (s.card : ℝ) * (c * (Fintype.card α : ℝ)) :=
    (Finset.sum_le_sum hsum).trans (by simp [nsmul_eq_mul])
  linarith

private lemma exists_var_of_block_eq' {p h : ℕ} {σ τ : Type*}
    {B₁ B₂ : ExtensionBlock p σ τ h} (heq : B₁ = B₂) (j : Fin B₁.arity) (r : τ)
    (hr : Sum.inr r ∈ (B₁.g j).vars) :
    ∃ j' : Fin B₂.arity, Sum.inr r ∈ (B₂.g j').vars := by
  subst heq; exact ⟨j, hr⟩

private lemma notMem_lower_block_polys' {p h : ℕ} [Fact p.Prime] (hh : 1 ≤ h) {σ τ : Type*}
    {blocks : List (ExtensionBlock p σ τ h)} (hBstrat : AreBlocksStratified blocks)
    {idx₁ idx₂ : ℕ} (h₁ : idx₁ < blocks.length) (h₂ : idx₂ < blocks.length) (hlt : idx₁ < idx₂)
    {E : MvPolynomial (σ ⊕ τ) (ZMod p)} (hE₁ : E ∈ (blocks[idx₁]).polys)
    (hE₂ : E ∈ (blocks[idx₂]).polys) (hE_nz : E ≠ 0) : False := by
  classical
  obtain ⟨i₁, hi₁⟩ := (blocks[idx₁]).mem_polys_iff.mp hE₁
  obtain ⟨i₂, hi₂⟩ := (blocks[idx₂]).mem_polys_iff.mp hE₂
  let u₀ : Fin h := ⟨0, hh⟩
  let r₀ : τ := (blocks[idx₂]).extVar u₀ i₂
  have hgi₂_nz : (blocks[idx₂]).g i₂ ≠ 0 :=
    (companionExtPoly_ne_zero_iff' _ _ _).mp (hi₂.symm ▸ hE_nz)
  have hfresh₂ : ∀ (u : Fin h) (j k : Fin (blocks[idx₂]).arity),
      Sum.inr ((blocks[idx₂]).extVar u j) ∉ ((blocks[idx₂]).g k).vars := by
    intro u j k hm
    obtain ⟨prev, hprev, hr_prev⟩ := hBstrat.2 idx₂ h₂ k _ hm
    exact Finset.disjoint_left.mp (hBstrat.1 idx₂ h₂ prev (hprev.trans h₂) (by omega))
      ((blocks[idx₂]).mem_usedExtVars_iff.mpr ⟨u, j, rfl⟩) hr_prev
  obtain ⟨mi, hmi⟩ := MvPolynomial.support_nonempty.mpr hgi₂_nz
  let m₁ : (σ ⊕ τ) →₀ ℕ := mi + Finsupp.single (Sum.inr r₀) 1
  have hmi_r₀ : mi (Sum.inr r₀) = 0 :=
    Finsupp.notMem_support_iff.mp fun hms ↦
      hfresh₂ u₀ i₂ i₂ ((MvPolynomial.mem_vars_iff_mem_support _).mpr ⟨mi, hmi, hms⟩)
  have hcoeff_sum : (∑ j : Fin (blocks[idx₂]).arity,
      MvPolynomial.X (Sum.inr ((blocks[idx₂]).extVar u₀ j)) *
        (blocks[idx₂]).g j).coeff m₁ = ((blocks[idx₂]).g i₂).coeff mi := by
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single i₂]
    · have hm₁_eq : m₁ = Finsupp.single (Sum.inr r₀) 1 + mi := add_comm _ _
      rw [hm₁_eq, MvPolynomial.coeff_X_mul]
    · intro j _ hne_j; by_contra hcj
      have hr1 : m₁ (Sum.inr r₀) = 1 := by simp [m₁, hmi_r₀]
      have hmem_v : Sum.inr r₀ ∈
          (MvPolynomial.X (Sum.inr ((blocks[idx₂]).extVar u₀ j)) *
            (blocks[idx₂]).g j).vars :=
        (MvPolynomial.mem_vars_iff_mem_support _).mpr
          ⟨m₁, MvPolynomial.mem_support_iff.mpr hcj, by simp [hr1]⟩
      rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hmem_v) with hX | hg_v
      · rw [MvPolynomial.vars_X, Finset.mem_singleton, Sum.inr.injEq,
          (blocks[idx₂]).extVar_injective.eq_iff] at hX
        exact hne_j hX.2.symm
      · exact hfresh₂ u₀ i₂ j hg_v
    · intro h; exact False.elim (h (Finset.mem_univ i₂))
  have hm₁_nz : m₁ ≠ 0 := fun h0 ↦ by
    have : m₁ (Sum.inr r₀) = 0 := by simp [h0]
    simp [m₁] at this
  have hr₀_in_fac : Sum.inr r₀ ∈
      (companionFactor (blocks[idx₂]).g (blocks[idx₂]).extVar u₀).vars := by
    refine (MvPolynomial.mem_vars_iff_mem_support _).mpr ⟨m₁, ?_, by simp [m₁]⟩
    rw [MvPolynomial.mem_support_iff, companionFactor_def, MvPolynomial.coeff_sub,
      MvPolynomial.coeff_one, ite_eq_right (Ne.symm hm₁_nz), zero_sub, hcoeff_sum, neg_ne_zero]
    exact MvPolynomial.mem_support_iff.mp hmi
  have hr₀_mem : Sum.inr r₀ ∈ E.vars := by
    rw [← hi₂, companionExtPoly_def]
    exact mem_vars_mul_right' hgi₂_nz
      (Finset.prod_ne_zero_iff.mpr fun u _ ↦ companionFactor_ne_zero' _ _ u)
      (mem_vars_finset_prod' Finset.univ _ (fun u _ ↦ companionFactor_ne_zero' _ _ u)
        (Finset.mem_univ u₀) hr₀_in_fac)
  rw [← hi₁] at hr₀_mem
  have hr₀_used₂ : r₀ ∈ (blocks[idx₂]).usedExtVars :=
    (blocks[idx₂]).mem_usedExtVars_iff.mpr ⟨u₀, i₂, rfl⟩
  rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hr₀_mem) with hgi₁ | hprod₁
  · obtain ⟨prev, hprev, hr_prev⟩ := hBstrat.2 idx₁ h₁ i₁ r₀ hgi₁
    exact Finset.disjoint_left.mp (hBstrat.1 idx₂ h₂ prev (hprev.trans h₁) (by omega))
      hr₀_used₂ hr_prev
  · obtain ⟨u, _, hu⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_prod _ hprod₁)
    have hu' : Sum.inr r₀ ∈
        ((1 : MvPolynomial (σ ⊕ τ) (ZMod p)) - ∑ j : Fin (blocks[idx₁]).arity,
          MvPolynomial.X (Sum.inr ((blocks[idx₁]).extVar u j)) *
            (blocks[idx₁]).g j).vars := hu
    rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset (p := 1) hu') with h1_v | hsum_v
    · rw [MvPolynomial.vars_one] at h1_v; exact Finset.notMem_empty _ h1_v
    · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hsum_v)
      rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hj) with hX | hgj
      · rw [MvPolynomial.vars_X, Finset.mem_singleton, Sum.inr.injEq] at hX
        exact Finset.disjoint_left.mp (hBstrat.1 idx₂ h₂ idx₁ h₁ (by omega))
          hr₀_used₂ ((blocks[idx₁]).mem_usedExtVars_iff.mpr ⟨u, j, hX.symm⟩)
      · obtain ⟨prev, hprev, hr_prev⟩ := hBstrat.2 idx₁ h₁ j r₀ hgj
        exact Finset.disjoint_left.mp (hBstrat.1 idx₂ h₂ prev (hprev.trans h₁) (by omega))
          hr₀_used₂ hr_prev

end Helpers

section DefinitionsAndAveraging

/-- Factor polynomial of $E_{i, \overline{g}}$ (Section 3, Eq. `\label{9.7.21a}`): either $g_i$ or
one of the $h$ linear factors $1 - \sum_{j \le m} r_{u, j} g_j$ ($u \in \mathrm{Fin}\,h$). -/
abbrev IsFactorPoly {p m h : ℕ} {σ τ : Type*}
    (g : Fin m → MvPolynomial (σ ⊕ τ) (ZMod p)) (r : Fin h → Fin m → τ) (i : Fin m)
    (q : MvPolynomial (σ ⊕ τ) (ZMod p)) : Prop :=
  IsCompanionFactor g r i q

/-- Definition `\label{1.1}`: a $(d, e, \gamma)$-pseudo-solution of $\mathcal{F}$ is a nonempty
finite set $\Omega$ of degree-$d$ $\mathcal{F}$-designs such that for every $(d, e)$-tree $T$,
at least a $\gamma$-fraction of $\omega \in \Omega$ do not have $T(\omega)$ as a conflict pair. -/
abbrev IsPseudoSolution {R : Type*} [CommRing R] {σ : Type*}
    (F : Finset (MvPolynomial σ R)) (d e : ℕ) (γ : ℝ)
    (Ω : Finset (Design R F d)) : Prop :=
  ProofComplexity.IsPseudoSolution F d e γ Ω

/-- Flattening a stratified level hierarchy of extension blocks preserves stratification in the
linear block order `AreBlocksStratified levels.flatten`. -/
theorem areBlocksStratified_of_levels {p h : ℕ} {σ τ : Type*}
    {levels : List (List (ExtensionBlock p σ τ h))} (hstrat : AreLevelsStratified levels) :
    AreBlocksStratified levels.flatten := by
  induction levels using List.reverseRecOn with
  | nil => exact ⟨fun _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩
  | append_singleton init last ih =>
    have hinit : AreLevelsStratified init := by
      refine ⟨fun t₁ ht₁ t₂ ht₂ i₁ hi₁ i₂ hi₂ hne ↦ ?_, fun t ht i hi j r hr ↦ ?_⟩
      · have ht₁' : t₁ < (init ++ [last]).length := by simp; omega
        have ht₂' : t₂ < (init ++ [last]).length := by simp; omega
        have hi₁' : i₁ < ((init ++ [last])[t₁]).length := by
          simpa [List.getElem_append_left ht₁] using hi₁
        have hi₂' : i₂ < ((init ++ [last])[t₂]).length := by
          simpa [List.getElem_append_left ht₂] using hi₂
        have hd := hstrat.1 t₁ ht₁' t₂ ht₂' i₁ hi₁' i₂ hi₂' hne
        simpa [List.getElem_append_left ht₁, List.getElem_append_left ht₂] using hd
      · have ht' : t < (init ++ [last]).length := by simp; omega
        have hi' : i < ((init ++ [last])[t]).length := by
          simpa [List.getElem_append_left ht] using hi
        have heq_blk : init[t][i] = (init ++ [last])[t][i] := by
          simp [List.getElem_append_left ht]
        obtain ⟨j', hr'⟩ := exists_var_of_block_eq' heq_blk j r hr
        obtain ⟨s, hs, k, hk, hmem⟩ := hstrat.2 t ht' i hi' j' r hr'
        exact ⟨s, hs, k, by simpa [List.getElem_append_left (hs.trans ht)] using hk,
          by simpa [List.getElem_append_left (hs.trans ht)] using hmem⟩
    have ihB := ih hinit
    rw [List.flatten_append, List.flatten_singleton]
    have hlast_idx : init.length < (init ++ [last]).length := by simp
    have hlast_eq : (init ++ [last])[init.length] = last := by simp
    refine ⟨fun idx₁ h₁ idx₂ h₂ hne ↦ ?_, fun idx hidx j r hr ↦ ?_⟩
    · rw [List.length_append] at h₁ h₂
      by_cases hb₁ : idx₁ < init.flatten.length <;> by_cases hb₂ : idx₂ < init.flatten.length
      · simpa [List.getElem_append_left hb₁, List.getElem_append_left hb₂] using
          ihB.1 idx₁ hb₁ idx₂ hb₂ hne
      · rw [List.getElem_append_left hb₁, List.getElem_append_right (Nat.le_of_not_lt hb₂)]
        obtain ⟨lvl, hlvl_mem, hBlvl⟩ := List.mem_flatten.mp (List.getElem_mem hb₁)
        obtain ⟨t₁, ht₁, ht₁_eq⟩ := List.getElem_of_mem hlvl_mem; rw [← ht₁_eq] at hBlvl
        obtain ⟨i₁, hi₁, hi₁_eq⟩ := List.getElem_of_mem hBlvl
        have hi₂ : idx₂ - init.flatten.length < ((init ++ [last])[init.length]).length := by
          rw [hlast_eq]; omega
        have hd := hstrat.1 t₁ (by simp; omega) init.length hlast_idx i₁
          (by simpa [List.getElem_append_left ht₁] using hi₁) (idx₂ - init.flatten.length) hi₂
          (by intro heq; have := (Prod.mk.inj heq).1; omega)
        rw [← hi₁_eq]; simpa [List.getElem_append_left ht₁, hlast_eq] using hd
      · rw [List.getElem_append_right (Nat.le_of_not_lt hb₁), List.getElem_append_left hb₂]
        obtain ⟨lvl, hlvl_mem, hBlvl⟩ := List.mem_flatten.mp (List.getElem_mem hb₂)
        obtain ⟨t₂, ht₂, ht₂_eq⟩ := List.getElem_of_mem hlvl_mem; rw [← ht₂_eq] at hBlvl
        obtain ⟨i₂, hi₂, hi₂_eq⟩ := List.getElem_of_mem hBlvl
        have hi₁ : idx₁ - init.flatten.length < ((init ++ [last])[init.length]).length := by
          rw [hlast_eq]; omega
        have hd := hstrat.1 init.length hlast_idx t₂ (by simp; omega)
          (idx₁ - init.flatten.length) hi₁ i₂
          (by simpa [List.getElem_append_left ht₂] using hi₂)
          (by intro heq; have := (Prod.mk.inj heq).1; omega)
        rw [← hi₂_eq]; simpa [List.getElem_append_left ht₂, hlast_eq] using hd
      · have hi₁ : idx₁ - init.flatten.length < ((init ++ [last])[init.length]).length := by
          rw [hlast_eq]; omega
        have hi₂ : idx₂ - init.flatten.length < ((init ++ [last])[init.length]).length := by
          rw [hlast_eq]; omega
        have hd := hstrat.1 init.length hlast_idx init.length hlast_idx
          (idx₁ - init.flatten.length) hi₁ (idx₂ - init.flatten.length) hi₂
          (by intro heq; exact hne (by have := (Prod.mk.inj heq).2; omega))
        simpa [List.getElem_append_right (Nat.le_of_not_lt hb₁),
          List.getElem_append_right (Nat.le_of_not_lt hb₂), hlast_eq] using hd
    · rw [List.length_append] at hidx
      by_cases hb : idx < init.flatten.length
      · have heq_blk : (init.flatten ++ last)[idx] = init.flatten[idx] :=
          List.getElem_append_left hb
        obtain ⟨j', hr'⟩ := exists_var_of_block_eq' heq_blk j r hr
        obtain ⟨prev, hprev, hmem⟩ := ihB.2 idx hb j' r hr'
        exact ⟨prev, hprev, by simpa [List.getElem_append_left (hprev.trans hb)] using hmem⟩
      · have hi_last : idx - init.flatten.length < ((init ++ [last])[init.length]).length := by
          rw [hlast_eq]; omega
        have heq_blk : (init.flatten ++ last)[idx] =
            (init ++ [last])[init.length][idx - init.flatten.length] := by
          rw [List.getElem_append_right (Nat.le_of_not_lt hb)]
          simp [hlast_eq]
        obtain ⟨j', hr'⟩ := exists_var_of_block_eq' heq_blk j r hr
        obtain ⟨s, hs, k, hk, hmem⟩ :=
          hstrat.2 init.length hlast_idx (idx - init.flatten.length) hi_last j' r hr'
        obtain ⟨prev, hprev_lt, hprev_eq⟩ := List.getElem_of_mem (List.mem_flatten.mpr
          ⟨init[s], List.getElem_mem hs,
            List.getElem_mem (by simpa [List.getElem_append_left hs] using hk)⟩)
        refine ⟨prev, lt_of_lt_of_le hprev_lt (Nat.le_of_not_lt hb), ?_⟩
        rw [List.getElem_append_left hprev_lt, hprev_eq]
        simpa [List.getElem_append_left hs] using hmem

/-- Distinct blocks in a stratified block sequence of accuracy $h \ge 1$ share no nonzero
companion extension polynomials. -/
theorem activeBlockPolys_disjoint {p h : ℕ} [Fact p.Prime] (hh : 1 ≤ h) {σ τ : Type*}
    {blocks : List (ExtensionBlock p σ τ h)} (hBstrat : AreBlocksStratified blocks)
    {idx₁ idx₂ : ℕ} (h₁ : idx₁ < blocks.length) (h₂ : idx₂ < blocks.length) (hne : idx₁ ≠ idx₂) :
    let _ := Classical.decEq (MvPolynomial (σ ⊕ τ) (ZMod p))
    Disjoint ((blocks[idx₁]).polys.filter (· ≠ 0)) ((blocks[idx₂]).polys.filter (· ≠ 0)) := by
  let _ := Classical.decEq (MvPolynomial (σ ⊕ τ) (ZMod p))
  dsimp only
  rw [Finset.disjoint_left]
  intro E hE₁ hE₂
  obtain ⟨hE₁_mem, hE₁_nz⟩ := Finset.mem_filter.mp hE₁
  obtain ⟨hE₂_mem, _⟩ := Finset.mem_filter.mp hE₂
  rcases lt_trichotomy idx₁ idx₂ with hlt | rfl | hgt
  · exact notMem_lower_block_polys' hh hBstrat h₁ h₂ hlt hE₁_mem hE₂_mem hE₁_nz
  · exact hne rfl
  · exact notMem_lower_block_polys' hh hBstrat h₂ h₁ hgt hE₂_mem hE₁_mem hE₁_nz

private lemma single_block_nonvanishing_prob_one {p m h d : ℕ} [Fact p.Prime] (hh : 1 ≤ h)
    {σ τ : Type*} [DecidableEq τ]
    (g : Fin m → MvPolynomial σ (ZMod p)) (r : Fin h → Fin m → τ)
    (hr_inj : Function.Injective2 r) (R_vars : Finset τ)
    (hR_sub : ∀ u j, r u j ∈ R_vars)
    (ω : MvPolynomial.restrictTotalDegree σ (ZMod p) d →ₗ[ZMod p] ZMod p)
    (i : Fin m)
    (hdegE :
      (companionExtPoly (fun j ↦ MvPolynomial.rename Sum.inl (g j)) r i).totalDegree ≤ d) :
    let g_emb : Fin m → MvPolynomial (σ ⊕ τ) (ZMod p) :=
      fun j ↦ MvPolynomial.rename Sum.inl (g j)
    let extA (b : R_vars → ZMod p) (z : τ) : ZMod p :=
      if hz : z ∈ R_vars then b ⟨z, hz⟩ else 0
    ((@Finset.filter _ (fun b : R_vars → ZMod p ↦
      ∀ q : MvPolynomial (σ ⊕ τ) (ZMod p), IsFactorPoly g_emb r i q →
        ∃ hq : (evalRight (extA b) q).totalDegree ≤ d,
          ω ⟨evalRight (extA b) q, (MvPolynomial.mem_restrictTotalDegree σ d _).mpr hq⟩ ≠ 0)
      (Classical.decPred _) Finset.univ).card : ℝ) ≤
      Real.exp (-((h : ℝ) / (p : ℝ))) * (Fintype.card (R_vars → ZMod p) : ℝ) := by
  classical
  intro g_emb extA
  by_cases hgi0 : g i = 0
  · have hemp : (@Finset.filter _ (fun b : R_vars → ZMod p ↦
        ∀ q : MvPolynomial (σ ⊕ τ) (ZMod p), IsFactorPoly g_emb r i q →
          ∃ hq : (evalRight (extA b) q).totalDegree ≤ d,
            ω ⟨evalRight (extA b) q, (MvPolynomial.mem_restrictTotalDegree σ d _).mpr hq⟩ ≠ 0)
        (Classical.decPred _) Finset.univ) = ∅ := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_forall]
      refine ⟨g_emb i, Or.inl rfl, fun ⟨hq, hne⟩ ↦ hne ?_⟩
      have heval : evalRight (extA b) (g_emb i) = 0 := by simp [g_emb, hgi0]
      have hsub0 : (⟨evalRight (extA b) (g_emb i),
          (MvPolynomial.mem_restrictTotalDegree σ d _).mpr hq⟩ :
          MvPolynomial.restrictTotalDegree σ (ZMod p) d) = 0 := Subtype.ext heval
      rw [hsub0, map_zero]
    rw [hemp, Finset.card_empty, Nat.cast_zero]
    positivity
  · have hfresh : ∀ u j k, Sum.inr (r u j) ∉ (g_emb k).vars := by
      intro u j k hmem
      obtain ⟨z, _, heq⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename Sum.inl (g k) hmem)
      cases heq
    have hgi_emb_ne : g_emb i ≠ 0 := by
      intro h0; apply hgi0
      have := congrArg (evalRight (fun _ : τ ↦ (0 : ZMod p))) h0
      simpa [g_emb] using this
    have hdeg_eq := totalDegree_companionExtPoly_eq (p := p) (g := g_emb) (r := r)
      hr_inj hfresh hgi_emb_ne
    have hdeg_all : ∀ j : Fin m, (g j).totalDegree ≤ d := by
      intro j
      have hd_i := hdegE
      rw [hdeg_eq] at hd_i
      have h1 : (g j).totalDegree = (g_emb j).totalDegree :=
        (totalDegree_rename_inl' (g j)).symm
      have hle_sup : (g_emb j).totalDegree ≤ Finset.univ.sup fun k ↦ (g_emb k).totalDegree :=
        Finset.le_sup (f := fun k ↦ (g_emb k).totalDegree) (Finset.mem_univ j)
      nlinarith
    let g_sub : Fin m → MvPolynomial.restrictTotalDegree σ (ZMod p) d :=
      fun j ↦ ⟨g j, (MvPolynomial.mem_restrictTotalDegree σ d _).mpr (hdeg_all j)⟩
    by_cases hω_gi0 : ω (g_sub i) = 0
    · have hemp : (@Finset.filter _ (fun b : R_vars → ZMod p ↦
          ∀ q : MvPolynomial (σ ⊕ τ) (ZMod p), IsFactorPoly g_emb r i q →
            ∃ hq : (evalRight (extA b) q).totalDegree ≤ d,
              ω ⟨evalRight (extA b) q, (MvPolynomial.mem_restrictTotalDegree σ d _).mpr hq⟩ ≠ 0)
          (Classical.decPred _) Finset.univ) = ∅ := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          not_forall]
        refine ⟨g_emb i, Or.inl rfl, fun ⟨hq, hne⟩ ↦ hne ?_⟩
        have hsub_eq : (⟨evalRight (extA b) (g_emb i),
            (MvPolynomial.mem_restrictTotalDegree σ d _).mpr hq⟩ :
            MvPolynomial.restrictTotalDegree σ (ZMod p) d) = g_sub i := by
          ext; simp [g_emb, g_sub]
        rw [hsub_eq]; exact hω_gi0
      rw [hemp, Finset.card_empty, Nat.cast_zero]
      positivity
    · let one_sub : MvPolynomial.restrictTotalDegree σ (ZMod p) d :=
        ⟨1, (MvPolynomial.mem_restrictTotalDegree σ d _).mpr (by simp)⟩
      let c0 : ZMod p := ω one_sub
      have hsub_filt : (@Finset.filter _ (fun b : R_vars → ZMod p ↦
          ∀ q : MvPolynomial (σ ⊕ τ) (ZMod p), IsFactorPoly g_emb r i q →
            ∃ hq : (evalRight (extA b) q).totalDegree ≤ d,
              ω ⟨evalRight (extA b) q, (MvPolynomial.mem_restrictTotalDegree σ d _).mpr hq⟩ ≠ 0)
          (Classical.decPred _) Finset.univ) ⊆
          (@Finset.filter _ (fun b : R_vars → ZMod p ↦
            ∀ u : Fin h,
              c0 - ∑ j : Fin m, (extA b) (r u j) * ω (g_sub j) ≠ 0)
            (Classical.decPred _) Finset.univ) := by
        intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        intro u
        obtain ⟨hq, hne⟩ := hb (companionFactor g_emb r u) (Or.inr ⟨u, rfl⟩)
        have heval_fac : evalRight (extA b) (companionFactor g_emb r u) =
            1 - ∑ j : Fin m, extA b (r u j) • g j := by
          simp [companionFactor_def, g_emb, map_sub, map_sum, MvPolynomial.smul_eq_C_mul]
        have hsub_eq : (⟨evalRight (extA b) (companionFactor g_emb r u),
            (MvPolynomial.mem_restrictTotalDegree σ d _).mpr hq⟩ :
            MvPolynomial.restrictTotalDegree σ (ZMod p) d) =
            one_sub - ∑ j : Fin m, extA b (r u j) • g_sub j := by
          ext; simp [heval_fac, one_sub, g_sub]
        rw [hsub_eq, map_sub, map_sum] at hne
        simp only [map_smul] at hne
        dsimp only [c0]
        intro heq
        apply hne
        have hsum_eq : (∑ j : Fin m, (extA b (r u j)) • ω (g_sub j)) =
            ∑ j : Fin m, extA b (r u j) * ω (g_sub j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [smul_eq_mul]
        rw [hsum_eq, heq]
      refine (Nat.cast_le.mpr (Finset.card_le_card hsub_filt)).trans ?_
      convert split_assign_card' R_vars (fun u ↦ r u i)
        (fun u₁ u₂ heq ↦ (hr_inj.eq_iff.mp heq).1)
        (fun z hz ↦ by
          obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hz; exact hR_sub u i)
        (fun b : τ → ZMod p ↦ ∀ u : Fin h, c0 - ∑ j : Fin m, b (r u j) * ω (g_sub j) ≠ 0)
        fun b₀ ↦ ?_
      let c : Fin h → ZMod p := fun u ↦
        (ω (g_sub i))⁻¹ * (c0 - ∑ j ∈ Finset.univ.erase i, b₀ (r u j) * ω (g_sub j))
      have hsub_w : (Finset.univ.filter fun w : Fin h → ZMod p ↦
          ∀ u : Fin h, c0 - ∑ j : Fin m,
            (@dite _ (∃ u', r u' i = r u j) (Classical.propDecidable _)
              (fun hm ↦ w (Classical.choose hm)) (fun _ ↦ b₀ (r u j))) * ω (g_sub j) ≠ 0) ⊆
          Fintype.piFinset fun u ↦ Finset.univ.erase (c u) := by
        intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
          Finset.mem_erase, and_true] at hw ⊢
        intro u hwu
        apply hw u
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hex_i : ∃ u', r u' i = r u i := ⟨u, rfl⟩
        have hdiag : (@dite _ (∃ u', r u' i = r u i) (Classical.propDecidable _)
            (fun hm ↦ w (Classical.choose hm)) (fun _ ↦ b₀ (r u i))) = w u := by
          rw [dite_eq_left hex_i]
          exact congrArg w (hr_inj.eq_iff.mp (Classical.choose_spec hex_i)).1
        have hoff : ∀ j ∈ Finset.univ.erase i,
            (@dite _ (∃ u', r u' i = r u j) (Classical.propDecidable _)
              (fun hm ↦ w (Classical.choose hm)) (fun _ ↦ b₀ (r u j))) = b₀ (r u j) := by
          intro j hj
          have hnot : ¬ ∃ u', r u' i = r u j := by
            rintro ⟨u', heq⟩
            exact (Finset.mem_erase.mp hj).1 (hr_inj.eq_iff.mp heq).2.symm
          rw [dite_eq_right hnot]
        rw [hdiag, Finset.sum_congr rfl fun j hj ↦ by rw [hoff j hj], hwu]
        dsimp only [c]
        have hinv : (ω (g_sub i))⁻¹ * (c0 - ∑ j ∈ Finset.univ.erase i, b₀ (r u j) * ω (g_sub j)) *
            ω (g_sub i) = c0 - ∑ j ∈ Finset.univ.erase i, b₀ (r u j) * ω (g_sub j) := by
          calc (ω (g_sub i))⁻¹ * (c0 - ∑ j ∈ Finset.univ.erase i, b₀ (r u j) * ω (g_sub j)) *
                ω (g_sub i)
              = ((ω (g_sub i))⁻¹ * ω (g_sub i)) *
                  (c0 - ∑ j ∈ Finset.univ.erase i, b₀ (r u j) * ω (g_sub j)) := by ring
            _ = c0 - ∑ j ∈ Finset.univ.erase i, b₀ (r u j) * ω (g_sub j) := by
                  rw [inv_mul_cancel₀ hω_gi0, one_mul]
        rw [hinv]; ring
      refine (Finset.card_le_card hsub_w).trans_eq ?_
      rw [Fintype.card_piFinset]
      have herase : ∀ u : Fin h, (Finset.univ.erase (c u)).card = p - 1 := fun u ↦ by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
      simp [herase]

/-- Lemma `\label{2.3}`: for any finite set $\Omega$ of $\mathbb{F}_p$-linear maps
$\mathbb{F}_p^{\le d}[\overline{x}] \to \mathbb{F}_p$ and any companion block $E_{i, \overline{g}}$
($i \in \mathrm{Fin}\,m$) of accuracy $h \ge 1$ and degree $\le d$ in fresh variables $r_{u, j}$,
for every $\omega \in \Omega$ and every $i \in \mathrm{Fin}\,m$, the probability over uniform
random assignments $\overline{b}$ to $\overline{r}$ that $\omega(g'(\overline{x}, \overline{b}))
\ne 0$ for all factor polynomials $g'$ of $E_{i, \overline{g}}$ is at most $e^{-h / p}$. -/
theorem single_block_nonvanishing_prob {p m h d : ℕ} [Fact p.Prime] (hh : 1 ≤ h) {σ τ : Type*}
    (Ω : Finset (MvPolynomial.restrictTotalDegree σ (ZMod p) d →ₗ[ZMod p] ZMod p))
    (g : Fin m → MvPolynomial σ (ZMod p)) (r : Fin h → Fin m → τ)
    (hr_inj : Function.Injective2 r) (R_vars : Finset τ)
    (hR_sub : ∀ u j, r u j ∈ R_vars)
    (hdegE : ∀ i : Fin m,
      (companionExtPoly (fun j ↦ MvPolynomial.rename Sum.inl (g j)) r i).totalDegree ≤ d) :
    let _ := Classical.decEq τ
    let g_emb : Fin m → MvPolynomial (σ ⊕ τ) (ZMod p) :=
      fun j ↦ MvPolynomial.rename Sum.inl (g j)
    let extA (b : R_vars → ZMod p) (z : τ) : ZMod p :=
      if hz : z ∈ R_vars then b ⟨z, hz⟩ else 0
    ∀ ω ∈ Ω, ∀ i : Fin m,
      ((@Finset.filter _ (fun b : R_vars → ZMod p ↦
        ∀ q : MvPolynomial (σ ⊕ τ) (ZMod p), IsFactorPoly g_emb r i q →
          ∃ hq : (evalRight (extA b) q).totalDegree ≤ d,
            ω ⟨evalRight (extA b) q, (MvPolynomial.mem_restrictTotalDegree σ d _).mpr hq⟩ ≠ 0)
        (Classical.decPred _) Finset.univ).card : ℝ) ≤
        Real.exp (-((h : ℝ) / (p : ℝ))) * (Fintype.card (R_vars → ZMod p) : ℝ) := by
  let _ := Classical.decEq τ
  dsimp only
  intro ω _ i
  exact single_block_nonvanishing_prob_one hh g r hr_inj R_vars hR_sub ω i (hdegE i)

private lemma mem_levelsPolys_iff' {p h : ℕ} {σ τ : Type*}
    {levels : List (List (ExtensionBlock p σ τ h))} {E : MvPolynomial (σ ⊕ τ) (ZMod p)} :
    E ∈ levelsPolys levels ↔ ∃ B ∈ levels.flatten, E ∈ B.polys := by
  have hlp : levelsPolys levels =
      let _ := Classical.decEq (MvPolynomial (σ ⊕ τ) (ZMod p))
      (levels.flatten.map ExtensionBlock.polys).foldr (· ∪ ·) ∅ := rfl
  rw [hlp]
  generalize levels.flatten = Bs
  induction Bs with
  | nil => simp
  | cons B Bs ih =>
    simp only [List.map_cons, List.foldr_cons, Finset.mem_union, List.mem_cons]
    constructor
    · rintro (hE | hE)
      · exact ⟨B, Or.inl rfl, hE⟩
      · obtain ⟨B', hB', hEB'⟩ := ih.mp hE
        exact ⟨B', Or.inr hB', hEB'⟩
    · rintro ⟨B', rfl | hB', hEB'⟩
      · exact Or.inl hEB'
      · exact Or.inr (ih.mpr ⟨B', hB', hEB'⟩)

/-- Strengthened degree-filtered form of Lemma `\label{2.4a}`: for any finite set $\Omega$ of
$\mathbb{F}_p$-linear maps $\mathbb{F}_p^{\le d}[\overline{x}] \to \mathbb{F}_p$ and any stratified
hierarchy $\mathcal{E}$ of companion extension polynomials of accuracy $h \ge 1$, there exists an
evaluation $\overline{b}$ of the extension variables by values from $\mathbb{F}_p$ such that for
all $\omega \in \Omega$ outside a fraction of at most $|\mathcal{E}| e^{-h/p}$, every extension
polynomial $E \in \mathcal{E}$ of total degree $\le d$ has a factor polynomial $g'$ with
$\omega(g'(\overline{x}, \overline{b})) = 0$. -/
theorem exists_ext_eval_vanishing_factor_deg_le {p h d : ℕ} [Fact p.Prime] (hh : 1 ≤ h)
    {σ τ : Type*}
    (Ω : Finset (MvPolynomial.restrictTotalDegree σ (ZMod p) d →ₗ[ZMod p] ZMod p))
    (levels : List (List (ExtensionBlock p σ τ h)))
    (hstrat : AreLevelsStratified levels) :
    ∃ b : τ → ZMod p,
      let Good (ω : MvPolynomial.restrictTotalDegree σ (ZMod p) d →ₗ[ZMod p] ZMod p) : Prop :=
        ∀ E ∈ levelsPolys levels, E.totalDegree ≤ d →
          ∃ (t : ℕ) (ht : t < levels.length)
            (ib : ℕ) (hib : ib < (levels[t]).length)
            (i : Fin ((levels[t])[ib]).arity)
            (q : MvPolynomial (σ ⊕ τ) (ZMod p)),
            companionExtPoly ((levels[t])[ib]).g ((levels[t])[ib]).extVar i = E ∧
            IsFactorPoly ((levels[t])[ib]).g ((levels[t])[ib]).extVar i q ∧
            ∃ hq : (evalRight b q).totalDegree ≤ d,
              ω ⟨evalRight b q, (MvPolynomial.mem_restrictTotalDegree σ d _).mpr hq⟩ = 0
      ((@Finset.filter _ (fun ω ↦ ¬ Good ω) (Classical.decPred _) Ω).card : ℝ) ≤
        ((levelsPolys levels).card : ℝ) * Real.exp (-((h : ℝ) / (p : ℝ))) * (Ω.card : ℝ) := by
  classical
  by_cases hΩ_empty : Ω = ∅
  · subst hΩ_empty
    refine ⟨fun _ ↦ 0, ?_⟩
    simp
  have hΩ_ne : Ω.Nonempty := Finset.nonempty_iff_ne_empty.mpr hΩ_empty
  have : Nonempty Ω := Finset.nonempty_coe_sort.mpr hΩ_ne
  set blocks := levels.flatten
  have hBstrat : AreBlocksStratified blocks := areBlocksStratified_of_levels hstrat
  let activeSet (idx : ℕ) (hidx : idx < blocks.length) :
      Finset (MvPolynomial (σ ⊕ τ) (ZMod p)) :=
    (blocks[idx]).polys.filter fun E ↦ E ≠ 0 ∧ E.totalDegree ≤ d
  have hactive_sub : ∀ (idx : ℕ) (hidx : idx < blocks.length),
      activeSet idx hidx ⊆ levelsPolys levels := by
    intro idx hidx E hE
    exact mem_levelsPolys_iff'.mpr
      ⟨blocks[idx], List.getElem_mem hidx, (Finset.mem_filter.mp hE).1⟩
  have hactive_disj : ∀ (idx₁ : ℕ) (h₁ : idx₁ < blocks.length)
      (idx₂ : ℕ) (h₂ : idx₂ < blocks.length), idx₁ ≠ idx₂ →
      Disjoint (activeSet idx₁ h₁) (activeSet idx₂ h₂) := by
    intro idx₁ h₁ idx₂ h₂ hne
    rw [Finset.disjoint_left]
    intro E hE₁ hE₂
    have hd := Finset.disjoint_left.mp (activeBlockPolys_disjoint hh hBstrat h₁ h₂ hne)
    simp only [Finset.mem_filter] at hd
    exact hd ⟨(Finset.mem_filter.mp hE₁).1, (Finset.mem_filter.mp hE₁).2.1⟩
      ⟨(Finset.mem_filter.mp hE₂).1, (Finset.mem_filter.mp hE₂).2.1⟩
  let Good_k (b : τ → ZMod p) (k : ℕ) (hk : k ≤ blocks.length)
      (ω : MvPolynomial.restrictTotalDegree σ (ZMod p) d →ₗ[ZMod p] ZMod p) : Prop :=
    ∀ idx (hidx : idx < k) (E : MvPolynomial (σ ⊕ τ) (ZMod p)),
      E ∈ activeSet idx (lt_of_lt_of_le hidx hk) →
      ∃ (i : Fin (blocks[idx]'(lt_of_lt_of_le hidx hk)).arity)
        (q : MvPolynomial (σ ⊕ τ) (ZMod p)),
        companionExtPoly (blocks[idx]'(lt_of_lt_of_le hidx hk)).g
          (blocks[idx]'(lt_of_lt_of_le hidx hk)).extVar i = E ∧
        IsFactorPoly (blocks[idx]'(lt_of_lt_of_le hidx hk)).g
          (blocks[idx]'(lt_of_lt_of_le hidx hk)).extVar i q ∧
        ∃ hq : (evalRight b q).totalDegree ≤ d,
          ω ⟨evalRight b q, (MvPolynomial.mem_restrictTotalDegree σ d _).mpr hq⟩ = 0
  have hind : ∀ (k : ℕ) (hk : k ≤ blocks.length), ∃ b : τ → ZMod p,
      ((Ω.filter fun ω ↦ ¬ Good_k b k hk ω).card : ℝ) ≤
        ((∑ idx ∈ Finset.range k,
            if hidx : idx < blocks.length then (activeSet idx hidx).card else 0 : ℕ) : ℝ) *
          Real.exp (-((h : ℝ) / (p : ℝ))) * (Ω.card : ℝ) := by
    intro k; induction k with
    | zero =>
      intro hk
      refine ⟨fun _ ↦ 0, ?_⟩
      have hemp : (Ω.filter fun ω ↦ ¬ Good_k (fun _ ↦ 0) 0 hk ω) = ∅ := by
        ext ω; simp [Good_k]
      simp [hemp]
    | succ k ih =>
      intro hk
      have hk_lt : k < blocks.length := hk
      obtain ⟨b₀, hb₀⟩ := ih (Nat.le_of_succ_le hk)
      set B := blocks[k]
      set R_vars := B.usedExtVars
      let g_inst : Fin B.arity → MvPolynomial σ (ZMod p) := fun j ↦ evalRight b₀ (B.g j)
      let g_emb : Fin B.arity → MvPolynomial (σ ⊕ τ) (ZMod p) :=
        fun j ↦ MvPolynomial.rename Sum.inl (g_inst j)
      let b_comb (b_R : R_vars → ZMod p) (z : τ) : ZMod p :=
        if hz : z ∈ R_vars then b_R ⟨z, hz⟩ else b₀ z
      let extA (b_R : R_vars → ZMod p) (z : τ) : ZMod p :=
        if hz : z ∈ R_vars then b_R ⟨z, hz⟩ else 0
      have hb_g_eq : ∀ (b_R : R_vars → ZMod p) (j : Fin B.arity),
          evalRight (b_comb b_R) (B.g j) = g_inst j := by
        intro b_R j
        refine evalRight_congr_vars' fun r hr ↦ ?_
        obtain ⟨prev, hprev, hr_prev⟩ := hBstrat.2 k hk_lt j r hr
        have hr_not : r ∉ R_vars :=
          Finset.disjoint_right.mp (hBstrat.1 k hk_lt prev (hprev.trans hk_lt) (by omega)) hr_prev
        simp [b_comb, hr_not]
      have hb_fac_eq : ∀ (b_R : R_vars → ZMod p) (u : Fin h),
          evalRight (b_comb b_R) (companionFactor B.g B.extVar u) =
            evalRight (extA b_R) (companionFactor g_emb B.extVar u) := by
        intro b_R u
        simp only [companionFactor_def, map_sub, map_one, map_sum, map_mul, evalRight_X_inr]
        congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hmem : B.extVar u j ∈ R_vars := B.mem_usedExtVars_iff.mpr ⟨u, j, rfl⟩
        rw [hb_g_eq b_R j]
        have hemb_eval : evalRight (extA b_R) (g_emb j) = g_inst j := by
          simp [g_emb, evalRight_rename_inl]
        rw [hemb_eval]
        simp [b_comb, extA, hmem]
      let BadPair (b_R : R_vars → ZMod p)
          (pair : (MvPolynomial.restrictTotalDegree σ (ZMod p) d →ₗ[ZMod p] ZMod p) ×
            MvPolynomial (σ ⊕ τ) (ZMod p)) : Prop :=
        ∃ (i : Fin B.arity) (hi : companionExtPoly B.g B.extVar i = pair.2),
          ∀ q : MvPolynomial (σ ⊕ τ) (ZMod p), IsFactorPoly B.g B.extVar i q →
            ∃ hq : (evalRight (b_comb b_R) q).totalDegree ≤ d,
              pair.1 ⟨evalRight (b_comb b_R) q,
                (MvPolynomial.mem_restrictTotalDegree σ d _).mpr hq⟩ ≠ 0
      let pairs : Finset ((MvPolynomial.restrictTotalDegree σ (ZMod p) d →ₗ[ZMod p] ZMod p) ×
          MvPolynomial (σ ⊕ τ) (ZMod p)) :=
        Ω ×ˢ activeSet k hk_lt
      have havg : ∀ pair ∈ pairs,
          ((Finset.univ.filter fun b_R : R_vars → ZMod p ↦ BadPair b_R pair).card : ℝ) ≤
            Real.exp (-((h : ℝ) / (p : ℝ))) * (Fintype.card (R_vars → ZMod p) : ℝ) := by
        intro pair hpair
        obtain ⟨_, hE_mem⟩ := Finset.mem_product.mp hpair
        obtain ⟨hE_polys, _, hE_deg_le⟩ := Finset.mem_filter.mp hE_mem
        obtain ⟨i₀, hi₀⟩ := B.mem_polys_iff.mp hE_polys
        have hdegE_i₀ : (companionExtPoly g_emb B.extVar i₀).totalDegree ≤ d := by
          by_cases hgi0 : g_inst i₀ = 0
          · simp [companionExtPoly_def, g_emb, hgi0]
          · have hBi0 : B.g i₀ ≠ 0 := fun h0 ↦ hgi0 (by simp [g_inst, h0])
            have hfresh_emb : ∀ (u : Fin h) (j k' : Fin B.arity),
                Sum.inr (B.extVar u j) ∉ (g_emb k').vars := by
              intro u j k' hm
              obtain ⟨z, _, heq⟩ :=
                Finset.mem_image.mp (MvPolynomial.vars_rename Sum.inl (g_inst k') hm)
              cases heq
            have hfresh_B : ∀ (u : Fin h) (j k' : Fin B.arity),
                Sum.inr (B.extVar u j) ∉ (B.g k').vars := by
              intro u j k' hm
              obtain ⟨prev, hprev, hr_prev⟩ := hBstrat.2 k hk_lt k' _ hm
              exact Finset.disjoint_left.mp
                (hBstrat.1 k hk_lt prev (hprev.trans hk_lt) (by omega))
                (B.mem_usedExtVars_iff.mpr ⟨u, j, rfl⟩) hr_prev
            have hgi_emb_ne : g_emb i₀ ≠ 0 := fun h0 ↦ hgi0 (by
              have := congrArg (evalRight (fun _ : τ ↦ (0 : ZMod p))) h0
              simpa [g_emb] using this)
            have hdeg_inst_eq := totalDegree_companionExtPoly_eq (p := p) (g := g_emb)
              (r := B.extVar) B.extVar_injective hfresh_emb hgi_emb_ne
            have hdeg_B_eq := totalDegree_companionExtPoly_eq (p := p) (g := B.g)
              (r := B.extVar) B.extVar_injective hfresh_B hBi0
            have hE_B_le : (companionExtPoly B.g B.extVar i₀).totalDegree ≤ d :=
              hi₀.symm ▸ hE_deg_le
            rw [hdeg_B_eq] at hE_B_le
            rw [hdeg_inst_eq]
            have hle_i : (g_emb i₀).totalDegree ≤ (B.g i₀).totalDegree := by
              dsimp only [g_emb, g_inst]
              rw [totalDegree_rename_inl']
              exact totalDegree_evalRight_le b₀ (B.g i₀)
            have hle_sup : (Finset.univ.sup fun j ↦ (g_emb j).totalDegree) ≤
                (Finset.univ.sup fun j ↦ (B.g j).totalDegree) := by
              refine Finset.sup_le fun j _ ↦ ?_
              have hj : (g_emb j).totalDegree ≤ (B.g j).totalDegree := by
                dsimp only [g_emb, g_inst]
                rw [totalDegree_rename_inl']
                exact totalDegree_evalRight_le b₀ (B.g j)
              exact hj.trans (Finset.le_sup (f := fun m ↦ (B.g m).totalDegree) (Finset.mem_univ j))
            nlinarith
        have hsub_bR : (Finset.univ.filter fun b_R : R_vars → ZMod p ↦ BadPair b_R pair) ⊆
            (Finset.univ.filter fun b_R : R_vars → ZMod p ↦
              ∀ q' : MvPolynomial (σ ⊕ τ) (ZMod p), IsFactorPoly g_emb B.extVar i₀ q' →
                ∃ hq' : (evalRight (extA b_R) q').totalDegree ≤ d,
                  pair.1 ⟨evalRight (extA b_R) q',
                    (MvPolynomial.mem_restrictTotalDegree σ d _).mpr hq'⟩ ≠ 0) := by
          intro b_R hb_R
          obtain ⟨i, hi, hfor⟩ := (Finset.mem_filter.mp hb_R).2
          have hP_nz : (∏ u : Fin h, companionFactor B.g B.extVar u) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun u _ ↦ companionFactor_ne_zero' _ _ u
          have hgi_eq : B.g i = B.g i₀ := mul_right_cancel₀ hP_nz (hi.trans hi₀.symm)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro q' hq'
          rcases hq' with rfl | ⟨u, rfl⟩
          · obtain ⟨hq, hne⟩ := hfor (B.g i) (Or.inl rfl)
            have heval_eq : evalRight (extA b_R) (g_emb i₀) = evalRight (b_comb b_R) (B.g i) := by
              rw [hb_g_eq b_R i]
              change evalRight (extA b_R) (g_emb i₀) = evalRight b₀ (B.g i)
              rw [hgi_eq]
              simp [g_emb, g_inst, evalRight_rename_inl]
            refine ⟨heval_eq ▸ hq, ?_⟩
            have hsub_eq : (⟨evalRight (extA b_R) (g_emb i₀),
                (MvPolynomial.mem_restrictTotalDegree σ d _).mpr (heval_eq ▸ hq)⟩ :
                MvPolynomial.restrictTotalDegree σ (ZMod p) d) =
                ⟨evalRight (b_comb b_R) (B.g i),
                  (MvPolynomial.mem_restrictTotalDegree σ d _).mpr hq⟩ := Subtype.ext heval_eq
            rw [hsub_eq]; exact hne
          · obtain ⟨hq, hne⟩ := hfor (companionFactor B.g B.extVar u) (Or.inr ⟨u, rfl⟩)
            have heval_eq : evalRight (extA b_R) (companionFactor g_emb B.extVar u) =
                evalRight (b_comb b_R) (companionFactor B.g B.extVar u) :=
              (hb_fac_eq b_R u).symm
            refine ⟨heval_eq ▸ hq, ?_⟩
            have hsub_eq : (⟨evalRight (extA b_R) (companionFactor g_emb B.extVar u),
                (MvPolynomial.mem_restrictTotalDegree σ d _).mpr (heval_eq ▸ hq)⟩ :
                MvPolynomial.restrictTotalDegree σ (ZMod p) d) =
                ⟨evalRight (b_comb b_R) (companionFactor B.g B.extVar u),
                  (MvPolynomial.mem_restrictTotalDegree σ d _).mpr hq⟩ := Subtype.ext heval_eq
            rw [hsub_eq]; exact hne
        exact (Nat.cast_le.mpr (Finset.card_le_card hsub_bR)).trans
          (single_block_nonvanishing_prob_one hh g_inst B.extVar B.extVar_injective B.usedExtVars
            (fun u j ↦ B.mem_usedExtVars_iff.mpr ⟨u, j, rfl⟩) pair.1 i₀ hdegE_i₀)
      obtain ⟨b_R, hb_R⟩ := exists_min_bad_of_avg' pairs BadPair
        (Real.exp (-((h : ℝ) / (p : ℝ)))) havg
      refine ⟨b_comb b_R, ?_⟩
      have hcov : (Ω.filter fun ω ↦ ¬ Good_k (b_comb b_R) (k + 1) hk ω) ⊆
          (Ω.filter fun ω ↦ ¬ Good_k b₀ k (Nat.le_of_succ_le hk) ω) ∪
          ((pairs.filter fun pair ↦ BadPair b_R pair).image Prod.fst) := by
        intro ω hω
        obtain ⟨hω_mem, hnot_k1⟩ := Finset.mem_filter.mp hω
        by_cases hgood_k : Good_k b₀ k (Nat.le_of_succ_le hk) ω
        · apply Finset.mem_union_right
          dsimp only [Good_k] at hnot_k1
          push Not at hnot_k1
          obtain ⟨idx, hidx, E, hE_act, hno_fac⟩ := hnot_k1
          rcases Nat.lt_succ_iff_lt_or_eq.mp hidx with hlt | rfl
          · exfalso
            obtain ⟨i, q, heq_E, hfac_q, hq_deg, hω_q0⟩ := hgood_k idx hlt E hE_act
            have hq_vars : ∀ r : τ, Sum.inr r ∈ q.vars → r ∉ R_vars := by
              intro r hr
              rcases hfac_q with rfl | ⟨u, rfl⟩
              · obtain ⟨prev, hprev, hr_prev⟩ := hBstrat.2 idx (hlt.trans hk_lt) i r hr
                exact Finset.disjoint_right.mp
                  (hBstrat.1 k hk_lt prev (hprev.trans (hlt.trans hk_lt)) (by omega)) hr_prev
              · rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset (p := 1) hr) with h1 | hs
                · rw [MvPolynomial.vars_one] at h1; exact False.elim (Finset.notMem_empty _ h1)
                · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hs)
                  rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hj) with hX | hgj
                  · rw [MvPolynomial.vars_X, Finset.mem_singleton, Sum.inr.injEq] at hX
                    exact Finset.disjoint_right.mp
                      (hBstrat.1 k hk_lt idx (hlt.trans hk_lt) (by omega))
                      ((blocks[idx]).mem_usedExtVars_iff.mpr ⟨u, j, hX.symm⟩)
                  · obtain ⟨prev, hprev, hr_prev⟩ := hBstrat.2 idx (hlt.trans hk_lt) j r hgj
                    exact Finset.disjoint_right.mp
                      (hBstrat.1 k hk_lt prev (hprev.trans (hlt.trans hk_lt)) (by omega)) hr_prev
            have heval_q : evalRight (b_comb b_R) q = evalRight b₀ q :=
              evalRight_congr_vars' fun r hr ↦ by simp [b_comb, hq_vars r hr]
            exact hno_fac i q heq_E hfac_q (heval_q ▸ hq_deg) (by
              have hsub : (⟨evalRight (b_comb b_R) q,
                  (MvPolynomial.mem_restrictTotalDegree σ d _).mpr (heval_q ▸ hq_deg)⟩ :
                  MvPolynomial.restrictTotalDegree σ (ZMod p) d) =
                  ⟨evalRight b₀ q,
                    (MvPolynomial.mem_restrictTotalDegree σ d _).mpr hq_deg⟩ :=
                Subtype.ext heval_q
              rw [hsub]; exact hω_q0)
          · refine Finset.mem_image.mpr ⟨(ω, E),
              Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hω_mem, hE_act⟩, ?_⟩, rfl⟩
            obtain ⟨hE_polys, hE_nz', hE_le⟩ := Finset.mem_filter.mp hE_act
            obtain ⟨i, hi⟩ := B.mem_polys_iff.mp hE_polys
            refine ⟨i, hi, fun q hfac_q ↦ ?_⟩
            have hq_le : (evalRight (b_comb b_R) q).totalDegree ≤ d := by
              refine (totalDegree_evalRight_le _ q).trans (le_trans ?_ hE_le)
              rw [← hi, companionExtPoly_def]
              simp only [← companionFactor_def]
              have hE_nz : companionExtPoly B.g B.extVar i ≠ 0 := by rw [hi]; exact hE_nz'
              have hgi_nz : B.g i ≠ 0 := left_ne_zero_of_mul hE_nz
              have hprod_nz : (∏ u : Fin h, companionFactor B.g B.extVar u) ≠ 0 :=
                right_ne_zero_of_mul hE_nz
              rw [MvPolynomial.totalDegree_mul_of_isDomain hgi_nz hprod_nz]
              rcases hfac_q with rfl | ⟨u, rfl⟩
              · exact Nat.le_add_right _ _
              · refine le_trans ?_ (Nat.le_add_left _ _)
                have hfac_nz : ∀ v : Fin h, companionFactor B.g B.extVar v ≠ 0 :=
                  companionFactor_ne_zero' B.g B.extVar
                have hdeg_prod : (∏ v : Fin h, companionFactor B.g B.extVar v).totalDegree =
                    ∑ v : Fin h, (companionFactor B.g B.extVar v).totalDegree := by
                  clear hE_le hE_nz hE_nz' hprod_nz hno_fac
                  induction (Finset.univ : Finset (Fin h)) using Finset.induction_on with
                  | empty => simp
                  | insert v s hv ih =>
                    rw [Finset.prod_insert hv, MvPolynomial.totalDegree_mul_of_isDomain
                      (hfac_nz v) (Finset.prod_ne_zero_iff.mpr fun w _ ↦ hfac_nz w),
                      ih, Finset.sum_insert hv]
                rw [hdeg_prod]
                exact Finset.single_le_sum
                  (f := fun v ↦ (companionFactor B.g B.extVar v).totalDegree)
                  (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u)
            exact ⟨hq_le, fun h0 ↦ hno_fac i q hi hfac_q hq_le h0⟩
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hω_mem, hgood_k⟩)
      have hcard_union : ((Ω.filter fun ω ↦ ¬ Good_k (b_comb b_R) (k + 1) hk ω).card : ℝ) ≤
          ((Ω.filter fun ω ↦ ¬ Good_k b₀ k (Nat.le_of_succ_le hk) ω).card : ℝ) +
          ((pairs.filter fun pair ↦ BadPair b_R pair).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hcov).trans
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _))
      have hpairs_card : (pairs.card : ℝ) =
          ((activeSet k hk_lt).card : ℝ) * (Ω.card : ℝ) := by
        dsimp only [pairs]; rw [Finset.card_product]; push_cast; ring
      have hsum_succ :
          ((∑ idx ∈ Finset.range (k + 1),
              if hidx : idx < blocks.length then (activeSet idx hidx).card else 0 : ℕ) : ℝ) =
          ((∑ idx ∈ Finset.range k,
              if hidx : idx < blocks.length then (activeSet idx hidx).card else 0 : ℕ) : ℝ) +
            ((activeSet k hk_lt).card : ℝ) := by
        rw [Finset.sum_range_succ, dite_eq_left hk_lt]; push_cast; ring
      have hexp_pairs : Real.exp (-((h : ℝ) / (p : ℝ))) * (pairs.card : ℝ) =
          ((activeSet k hk_lt).card : ℝ) * Real.exp (-((h : ℝ) / (p : ℝ))) * (Ω.card : ℝ) := by
        rw [hpairs_card]; ring
      rw [hsum_succ]
      nlinarith [hb₀, hb_R, hexp_pairs, hcard_union]
  obtain ⟨b, hb⟩ := hind blocks.length le_rfl
  refine ⟨b, ?_⟩
  intro Good
  have hsub_good : (@Finset.filter _ (fun ω ↦ ¬ Good ω) (Classical.decPred _) Ω) ⊆
      (Ω.filter fun ω ↦ ¬ Good_k b blocks.length le_rfl ω) := by
    intro ω hω
    have hω' := (@Finset.mem_filter _ (fun ω ↦ ¬ Good ω) (Classical.decPred _) Ω ω).mp hω
    refine Finset.mem_filter.mpr ⟨hω'.1, fun hgood_k ↦ hω'.2 fun E hE hE_deg ↦ ?_⟩
    obtain ⟨B_elt, hB_mem, hEs⟩ := mem_levelsPolys_iff'.mp hE
    obtain ⟨idx, hidx, hB_eq⟩ := List.getElem_of_mem hB_mem
    obtain ⟨lvl, hlvl_mem, hBlvl⟩ := List.mem_flatten.mp (List.getElem_mem hidx)
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hlvl_mem
    obtain ⟨ib, hib, hB_tib⟩ := List.getElem_of_mem hBlvl
    have hblk_eq : (levels[t])[ib] = blocks[idx] := hB_tib
    by_cases hE0 : E = 0
    · obtain ⟨i₀, hi₀⟩ := (blocks[idx]).mem_polys_iff.mp (hB_eq ▸ hEs)
      have hgi₀ : (blocks[idx]).g i₀ = 0 := by
        by_contra hgi_nz
        exact (companionExtPoly_ne_zero_iff' _ _ _).mpr hgi_nz (hi₀.trans hE0)
      let i₀' : Fin ((levels[t])[ib]).arity :=
        Fin.cast (congrArg ExtensionBlock.arity hblk_eq.symm) i₀
      have hgi₀' : ((levels[t])[ib]).g i₀' = 0 := by
        have hfun : ∀ {A B : ExtensionBlock p σ τ h} (heq : A = B) (j : Fin B.arity),
            A.g (Fin.cast (congrArg ExtensionBlock.arity heq.symm) j) = B.g j := by
          rintro A _ rfl j; rfl
        exact (hfun hblk_eq i₀).trans hgi₀
      refine ⟨t, ht, ib, hib, i₀', 0,
        by simp [companionExtPoly_def, hgi₀', hE0], Or.inl hgi₀'.symm, by simp, ?_⟩
      have hsub0 : (⟨evalRight b (0 : MvPolynomial (σ ⊕ τ) (ZMod p)),
          (MvPolynomial.mem_restrictTotalDegree σ d _).mpr (by simp)⟩ :
          MvPolynomial.restrictTotalDegree σ (ZMod p) d) = 0 := by ext; simp
      rw [hsub0, map_zero]
    · obtain ⟨i₀, q, heq_E, hfac_q, hq_deg, hω_q0⟩ :=
        hgood_k idx hidx E (Finset.mem_filter.mpr ⟨hB_eq ▸ hEs, hE0, hE_deg⟩)
      let i₀' : Fin ((levels[t])[ib]).arity :=
        Fin.cast (congrArg ExtensionBlock.arity hblk_eq.symm) i₀
      have heq_E' : companionExtPoly ((levels[t])[ib]).g ((levels[t])[ib]).extVar i₀' = E := by
        have hfun : ∀ {A B : ExtensionBlock p σ τ h} (heq : A = B) (j : Fin B.arity),
            companionExtPoly A.g A.extVar (Fin.cast (congrArg ExtensionBlock.arity heq.symm) j) =
              companionExtPoly B.g B.extVar j := by
          rintro A _ rfl j; rfl
        exact (hfun hblk_eq i₀).trans heq_E
      have hfac_q' : IsFactorPoly ((levels[t])[ib]).g ((levels[t])[ib]).extVar i₀' q := by
        have hfun : ∀ {A B : ExtensionBlock p σ τ h} (heq : A = B) (j : Fin B.arity),
            IsFactorPoly A.g A.extVar (Fin.cast (congrArg ExtensionBlock.arity heq.symm) j) q =
              IsFactorPoly B.g B.extVar j q := by
          rintro A _ rfl j; rfl
        exact (hfun hblk_eq i₀).mpr hfac_q
      exact ⟨t, ht, ib, hib, i₀', q, heq_E', hfac_q', hq_deg, hω_q0⟩
  have hsum_le_card :
      ((∑ idx ∈ Finset.range blocks.length,
          if hidx : idx < blocks.length then (activeSet idx hidx).card else 0 : ℕ) : ℝ) ≤
        ((levelsPolys levels).card : ℝ) := by
    exact_mod_cast (by
      have hbi : ((Finset.range blocks.length).biUnion fun idx ↦
          if hidx : idx < blocks.length then activeSet idx hidx else ∅).card =
          ∑ idx ∈ Finset.range blocks.length,
            if hidx : idx < blocks.length then (activeSet idx hidx).card else 0 := by
        rw [Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun idx hidx ↦ ?_
          rw [Finset.mem_range] at hidx
          rw [dite_eq_left hidx, dite_eq_left hidx]
        · intro idx₁ hm₁ idx₂ hm₂ hne
          have h₁ := Finset.mem_range.mp (Finset.mem_coe.mp hm₁)
          have h₂ := Finset.mem_range.mp (Finset.mem_coe.mp hm₂)
          dsimp only [Function.onFun]
          rw [dite_eq_left h₁, dite_eq_left h₂]
          exact hactive_disj idx₁ h₁ idx₂ h₂ hne
      rw [← hbi]
      refine Finset.card_le_card fun E hE ↦ ?_
      obtain ⟨idx, hidx_r, hE_in⟩ := Finset.mem_biUnion.mp hE
      rw [Finset.mem_range] at hidx_r
      rw [dite_eq_left hidx_r] at hE_in
      exact hactive_sub idx hidx_r hE_in)
  refine (Nat.cast_le.mpr (Finset.card_le_card hsub_good)).trans (hb.trans ?_)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hsum_le_card (Real.exp_nonneg _))
    (Nat.cast_nonneg _)

/-- Lemma `\label{2.4a}`: for any finite set $\Omega$ of $\mathbb{F}_p$-linear maps
$\mathbb{F}_p^{\le d}[\overline{x}] \to \mathbb{F}_p$ and any stratified hierarchy $\mathcal{E}$
of companion extension polynomials of accuracy $h \ge 1$ and degree $\le d$, there exists an
evaluation $\overline{b}$ of the extension variables in $\mathcal{E}$ by values from $\mathbb{F}_p$
such that for all $\omega \in \Omega$ outside a fraction of at most $|\mathcal{E}| e^{-h/p}$,
every extension polynomial in $\mathcal{E}$ has a factor polynomial $g'$ with
$\omega(g'(\overline{x}, \overline{b})) = 0$. -/
theorem exists_ext_eval_vanishing_factor {p h d : ℕ} [Fact p.Prime] (hh : 1 ≤ h)
    {σ τ : Type*}
    (Ω : Finset (MvPolynomial.restrictTotalDegree σ (ZMod p) d →ₗ[ZMod p] ZMod p))
    (levels : List (List (ExtensionBlock p σ τ h)))
    (hstrat : AreLevelsStratified levels)
    (hdeg : ∀ E ∈ levelsPolys levels, E.totalDegree ≤ d) :
    ∃ b : τ → ZMod p,
      let Good (ω : MvPolynomial.restrictTotalDegree σ (ZMod p) d →ₗ[ZMod p] ZMod p) : Prop :=
        ∀ E ∈ levelsPolys levels, ∃ (t : ℕ) (ht : t < levels.length)
          (ib : ℕ) (hib : ib < (levels[t]).length)
          (i : Fin ((levels[t])[ib]).arity)
          (q : MvPolynomial (σ ⊕ τ) (ZMod p)),
          companionExtPoly ((levels[t])[ib]).g ((levels[t])[ib]).extVar i = E ∧
          IsFactorPoly ((levels[t])[ib]).g ((levels[t])[ib]).extVar i q ∧
          ∃ hq : (evalRight b q).totalDegree ≤ d,
            ω ⟨evalRight b q, (MvPolynomial.mem_restrictTotalDegree σ d _).mpr hq⟩ = 0
      ((@Finset.filter _ (fun ω ↦ ¬ Good ω) (Classical.decPred _) Ω).card : ℝ) ≤
        ((levelsPolys levels).card : ℝ) * Real.exp (-((h : ℝ) / (p : ℝ))) * (Ω.card : ℝ) := by
  obtain ⟨b, hb⟩ := exists_ext_eval_vanishing_factor_deg_le hh Ω levels hstrat
  refine ⟨b, ?_⟩
  intro Good
  refine (Nat.cast_le.mpr (Finset.card_le_card fun ω hω ↦ ?_)).trans hb
  have hω' := (@Finset.mem_filter _ (fun ω ↦ ¬ Good ω) (Classical.decPred _) Ω ω).mp hω
  exact (@Finset.mem_filter _ _ (Classical.decPred _) Ω ω).mpr
    ⟨hω'.1, fun hgood_le ↦ hω'.2 fun E hE ↦ hgood_le E hE (hdeg E hE)⟩

end DefinitionsAndAveraging

end Papers.arxiv_2301_10617
