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

public import Papers.arxiv_2301_10617.PseudoSolutions
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.Field.IsField
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finsupp.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 3 (Part 2): Degree-Accuracy Lower Bounds (`ENS` and `UENS`)

This module formalizes the core lower-bound theorems of Section 3 of Jan Krajíček,
*"Extended Nullstellensatz proof systems"* (`arXiv:2301.10617v1`); minimal-accuracy $S^2$,
`Problem_15_1_23d`, and Errata 2 continue in `PseudoSolutionApplications`.

1. **Degree-accuracy lower bound ruling out
   $(d, h + \lceil\log_2 S\rceil, \gamma)$-pseudo-solutions**
   (Theorem `\label{15.1.23a}`, `no_pseudoSolution_of_ens`, `no_pseudoSolution_of_uens`).
2. **Minimal-accuracy $2 S^2 \le e^{h/p}$ specializations**
   (Eqs. `\label{20.7.21a}`–`\label{3.6.18a}`, `no_pseudoSolution_of_ens_minimal_accuracy`,
   `no_pseudoSolution_of_uens_minimal_accuracy`).

## Main declarations

- `Papers.arxiv_2301_10617.no_pseudoSolution_of_ens`,
  `Papers.arxiv_2301_10617.no_pseudoSolution_of_ens_minimal_accuracy`.
- `Papers.arxiv_2301_10617.no_pseudoSolution_of_uens`,
  `Papers.arxiv_2301_10617.no_pseudoSolution_of_uens_minimal_accuracy`.

## Source correspondence

- `main.tex` (Theorem `\label{15.1.23a}`,
  Eqs. `\label{20.7.21a}`–`\label{3.6.18a}`):
  `no_pseudoSolution_of_ens`, `no_pseudoSolution_of_ens_minimal_accuracy`,
  `no_pseudoSolution_of_uens`, `no_pseudoSolution_of_uens_minimal_accuracy`.

## Formalization Notes

- See `PseudoSolutionApplications` (`errata_2_natural_log_insufficient`) for the binary-logarithm
  (`Nat.clog 2 S`) verification for line 549 of `main.tex`.
-/

@[expose] public section

namespace Papers.arxiv_2301_10617

open ProofComplexity

section Helpers

private lemma levelsPolys_eq {p h : ℕ} {σ τ : Type*}
    (levels : List (List (ExtensionBlock p σ τ h))) :
    levelsPolys levels =
      let _ := Classical.decEq (MvPolynomial (σ ⊕ τ) (ZMod p))
      (levels.flatten.map ExtensionBlock.polys).foldr (· ∪ ·) ∅ := rfl

private lemma unstructuredExtPoly_poly_eq {p h : ℕ} {σ τ : Type*}
    (U : UnstructuredExtPoly p σ τ h) :
    U.poly = ∏ u : Fin h, (U.g u - MvPolynomial.X (Sum.inr (U.extVar u))) := rfl

private lemma ensRefutation_extCard_eq {p : ℕ} {σ τ : Type*}
    {F : Finset (MvPolynomial σ (ZMod p))} (pf : ENSRefutation p τ F) :
    pf.extCard = (levelsPolys pf.levels).card := rfl

private lemma mem_foldr_union_iff'' {α : Type*} [DecidableEq α] {l : List (Finset α)} {x : α} :
    x ∈ l.foldr (· ∪ ·) ∅ ↔ ∃ s ∈ l, x ∈ s := by
  induction l with | nil => simp | cons _ _ ih => simp [ih]

private lemma evalRight_congr_vars' {R : Type*} [CommRing R] {σ τ : Type*}
    {b₁ b₂ : τ → R} {f : MvPolynomial (σ ⊕ τ) R}
    (h : ∀ r : τ, Sum.inr r ∈ f.vars → b₁ r = b₂ r) :
    evalRight (σ := σ) b₁ f = evalRight (σ := σ) b₂ f := by
  apply MvPolynomial.hom_congr_vars (by ext; simp) _ rfl
  rintro (x | r) _
  · intro _; simp [evalRight_X_inl]
  · intro hx; simp [evalRight_X_inr, h r hx]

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

private lemma polyTree_conflict_of_factors' {p d : ℕ} [Fact p.Prime] {σ : Type*}
    {F : Finset (MvPolynomial σ (ZMod p))} (cof : MvPolynomial σ (ZMod p)) :
    ∀ factors : List (MvPolynomial σ (ZMod p)), factors ≠ [] →
      (cof * factors.prod).totalDegree ≤ d →
      ∃ T : PolyTree (ZMod p) σ d (MvPolynomial σ (ZMod p) × MvPolynomial σ (ZMod p)),
        T.HeightLE (factors.length - 1) ∧ ∀ ω : Design (ZMod p) F d,
          ω.eval (cof * factors.prod) ≠ 0 → (∃ f ∈ factors, ω.eval f = 0) →
          ω.IsConflictPair (T.eval ω.toLinearMap).1 (T.eval ω.toLinearMap).2 := by
  intro factors; induction factors generalizing cof with
  | nil => intro hne; exact False.elim (hne rfl)
  | cons f₀ rest ih =>
    intro _ hdeg
    cases rest with
    | nil =>
      refine ⟨.leaf (f₀, cof), by simp, fun ω hprod ⟨f, hf, hf0⟩ ↦ ?_⟩
      rw [List.mem_singleton] at hf; subst hf
      rw [List.prod_singleton, mul_comm cof f] at hdeg hprod
      have hp_ne : f * cof ≠ 0 := fun h0 ↦ hprod (by simp [h0])
      have hsum_deg := (MvPolynomial.totalDegree_mul_of_isDomain
        (left_ne_zero_of_mul hp_ne) (right_ne_zero_of_mul hp_ne)).symm.trans_le hdeg
      rw [PolyTree.eval_leaf]; dsimp only
      exact ⟨by omega, by omega, hdeg, by rw [hf0, zero_mul]; exact hprod.symm⟩
    | cons f₁ tail =>
      by_cases hf₀_le : f₀.totalDegree ≤ d
      · obtain ⟨T_rest, hT_h, hT_spec⟩ := ih (cof * f₀) (by simp)
          (by simpa [List.prod_cons, mul_assoc] using hdeg)
        refine ⟨.branch ⟨f₀, (MvPolynomial.mem_restrictTotalDegree σ d f₀).mpr hf₀_le⟩
          (fun v ↦ if v = 0 then .leaf (f₀, cof * (f₁ :: tail).prod) else T_rest),
          ?_, fun ω hprod ⟨f, hf, hf0⟩ ↦ ?_⟩
        · simp only [List.length_cons, Nat.add_sub_cancel, PolyTree.heightLE_succ_branch]
          intro v; split_ifs <;> [simp; exact hT_h]
        · rw [PolyTree.eval_branch, Design.toLinearMap_apply]
          change ω.IsConflictPair
            ((if ω.eval f₀ = 0 then PolyTree.leaf (f₀, cof * (f₁ :: tail).prod) else T_rest).eval
              ω.toLinearMap).1
            ((if ω.eval f₀ = 0 then PolyTree.leaf (f₀, cof * (f₁ :: tail).prod) else T_rest).eval
              ω.toLinearMap).2
          by_cases hv : ω.eval f₀ = 0
          · rw [ite_eq_left hv, PolyTree.eval_leaf]
            have hrew : f₀ * (cof * (f₁ :: tail).prod) = cof * (f₀ :: f₁ :: tail).prod := by
              simp [List.prod_cons, mul_left_comm]
            have hp_ne : f₀ * (cof * (f₁ :: tail).prod) ≠ 0 :=
              fun h0 ↦ hprod (by rw [← hrew, h0]; simp)
            have hsum_deg : f₀.totalDegree + (cof * (f₁ :: tail).prod).totalDegree ≤ d :=
              (MvPolynomial.totalDegree_mul_of_isDomain
                (left_ne_zero_of_mul hp_ne) (right_ne_zero_of_mul hp_ne)).symm.trans_le
                (hrew.symm ▸ hdeg)
            exact ⟨hf₀_le, le_trans (Nat.le_add_left _ _) hsum_deg,
              hrew.symm ▸ hdeg, by rw [hv, zero_mul, hrew]; exact hprod.symm⟩
          · rw [ite_eq_right hv]
            exact hT_spec ω (by simpa [List.prod_cons, mul_assoc] using hprod)
              ⟨f, (List.mem_cons.mp hf).resolve_left fun hEq ↦ hv (hEq ▸ hf0), hf0⟩
      · refine ⟨.leaf (0, 0), by simp, fun ω hprod _ ↦ False.elim ?_⟩
        have hp_ne : cof * (f₀ * (f₁ :: tail).prod) ≠ 0 := fun h0 ↦ by
          apply hprod; rw [List.prod_cons, h0, ω.eval_zero]
        have h1 : f₀ * (f₁ :: tail).prod ≠ 0 := right_ne_zero_of_mul hp_ne
        have hd1 := MvPolynomial.totalDegree_mul_of_isDomain (left_ne_zero_of_mul hp_ne) h1
        have hd2 := MvPolynomial.totalDegree_mul_of_isDomain (left_ne_zero_of_mul h1)
          (right_ne_zero_of_mul h1)
        rw [List.prod_cons] at hdeg; omega

private def HasBlockCompanionIndex {p h : ℕ} {σ τ : Type*}
    (levels : List (List (ExtensionBlock p σ τ h)))
    (E : MvPolynomial (σ ⊕ τ) (ZMod p)) : Prop :=
  ∃ (t : ℕ) (ht : t < levels.length) (ib : ℕ) (hib : ib < (levels[t]).length)
    (i : Fin ((levels[t])[ib]).arity),
    companionExtPoly ((levels[t])[ib]).g ((levels[t])[ib]).extVar i = E

private noncomputable def companionLeafTreeOfHex {p : ℕ} [Fact p.Prime] {σ τ : Type*}
    {F : Finset (MvPolynomial σ (ZMod p))} (pf : ENSRefutation p τ F)
    (b : τ → ZMod p) (d : ℕ) (E : MvPolynomial (σ ⊕ τ) (ZMod p))
    (hex : HasBlockCompanionIndex pf.levels E)
    (hdeg : (pf.refutation.coeff E * E).totalDegree ≤ d) :
    PolyTree (ZMod p) σ d (MvPolynomial σ (ZMod p) × MvPolynomial σ (ZMod p)) :=
  let t := Classical.choose hex
  let ht := Classical.choose (Classical.choose_spec hex)
  let h2 := Classical.choose_spec (Classical.choose_spec hex)
  let ib := Classical.choose h2
  let hib := Classical.choose (Classical.choose_spec h2)
  let h4 := Classical.choose_spec (Classical.choose_spec h2)
  let i := Classical.choose h4
  let hi_eq := Classical.choose_spec h4
  let B := (pf.levels[t]'ht)[ib]'hib
  let cof := evalRight b (pf.refutation.coeff E)
  let factors : List (MvPolynomial σ (ZMod p)) :=
    (evalRight b (B.g i)) :: (List.finRange pf.accuracy).map fun u ↦
      evalRight b (companionFactor B.g B.extVar u)
  have hprod_eq : cof * factors.prod = evalRight b (pf.refutation.coeff E * E) := by
    dsimp only [cof, factors, B]
    rw [List.prod_cons, map_mul]
    refine congrArg ((evalRight b) (pf.refutation.coeff E) * ·) ?_
    conv_rhs => rw [← hi_eq]
    rw [companionExtPoly_def, map_mul, map_prod, ← Fin.prod_univ_def]
    rfl
  have hdeg_cf : (cof * factors.prod).totalDegree ≤ d := by
    rw [hprod_eq]
    exact (totalDegree_evalRight_le b _).trans hdeg
  Classical.choose (polyTree_conflict_of_factors' (p := p) (d := d) (F := F)
    cof factors (by simp) hdeg_cf)

private noncomputable def companionLeafTree {p : ℕ} [Fact p.Prime] {σ τ : Type*}
    {F : Finset (MvPolynomial σ (ZMod p))} (pf : ENSRefutation p τ F)
    (b : τ → ZMod p) (d : ℕ) (E : MvPolynomial (σ ⊕ τ) (ZMod p)) :
    PolyTree (ZMod p) σ d (MvPolynomial σ (ZMod p) × MvPolynomial σ (ZMod p)) :=
  let _ := Classical.decEq (MvPolynomial (σ ⊕ τ) (ZMod p))
  if hE : E ∈ levelsPolys pf.levels ∧ (pf.refutation.coeff E * E).totalDegree ≤ d then
    have hex : HasBlockCompanionIndex pf.levels E := by
      have h1 := hE.1
      rw [levelsPolys_eq] at h1
      obtain ⟨s, hs, hEs⟩ := mem_foldr_union_iff''.mp h1
      obtain ⟨B_elt, hB_mem, rfl⟩ := List.mem_map.mp hs
      obtain ⟨lvl, hlvl_mem, hBlvl⟩ := List.mem_flatten.mp hB_mem
      obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hlvl_mem
      obtain ⟨ib, hib, hB_eq⟩ := List.getElem_of_mem hBlvl
      obtain ⟨i, hi⟩ := ((pf.levels[t])[ib]).mem_polys_iff.mp (hB_eq ▸ hEs)
      exact ⟨t, ht, ib, hib, i, hi⟩
    companionLeafTreeOfHex pf b d E hex hE.2
  else .leaf (0, 0)

private lemma companionLeafTree_heightLE {p : ℕ} [Fact p.Prime] {σ τ : Type*}
    {F : Finset (MvPolynomial σ (ZMod p))} (pf : ENSRefutation p τ F)
    (b : τ → ZMod p) (d : ℕ) (E : MvPolynomial (σ ⊕ τ) (ZMod p)) :
    (companionLeafTree pf b d E).HeightLE pf.accuracy := by
  let _ := Classical.decEq (MvPolynomial (σ ⊕ τ) (ZMod p))
  by_cases hE : E ∈ levelsPolys pf.levels ∧ (pf.refutation.coeff E * E).totalDegree ≤ d
  · have hex : HasBlockCompanionIndex pf.levels E := by
      have h1 := hE.1
      rw [levelsPolys_eq] at h1
      obtain ⟨s, hs, hEs⟩ := mem_foldr_union_iff''.mp h1
      obtain ⟨B_elt, hB_mem, rfl⟩ := List.mem_map.mp hs
      obtain ⟨lvl, hlvl_mem, hBlvl⟩ := List.mem_flatten.mp hB_mem
      obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hlvl_mem
      obtain ⟨ib, hib, hB_eq⟩ := List.getElem_of_mem hBlvl
      obtain ⟨i, hi⟩ := ((pf.levels[t])[ib]).mem_polys_iff.mp (hB_eq ▸ hEs)
      exact ⟨t, ht, ib, hib, i, hi⟩
    have h_eq : companionLeafTree pf b d E = companionLeafTreeOfHex pf b d E hex hE.2 := by
      unfold companionLeafTree
      exact dite_eq_left hE
    rw [h_eq]
    dsimp only [companionLeafTreeOfHex]
    let t := Classical.choose hex
    let ht := Classical.choose (Classical.choose_spec hex)
    let h2 := Classical.choose_spec (Classical.choose_spec hex)
    let ib := Classical.choose h2
    let hib := Classical.choose (Classical.choose_spec h2)
    let h4 := Classical.choose_spec (Classical.choose_spec h2)
    let i := Classical.choose h4
    let hi_eq := Classical.choose_spec h4
    let B := (pf.levels[t]'ht)[ib]'hib
    let cof := evalRight b (pf.refutation.coeff E)
    let factors : List (MvPolynomial σ (ZMod p)) :=
      (evalRight b (B.g i)) :: (List.finRange pf.accuracy).map fun u ↦
        evalRight b (companionFactor B.g B.extVar u)
    have hprod_eq : cof * factors.prod = evalRight b (pf.refutation.coeff E * E) := by
      dsimp only [cof, factors, B]
      rw [List.prod_cons, map_mul]
      refine congrArg ((evalRight b) (pf.refutation.coeff E) * ·) ?_
      conv_rhs => rw [← hi_eq]
      rw [companionExtPoly_def, map_mul, map_prod, ← Fin.prod_univ_def]
      rfl
    have hdeg_cf : (cof * factors.prod).totalDegree ≤ d := by
      rw [hprod_eq]; exact (totalDegree_evalRight_le b _).trans hE.2
    have hspec := Classical.choose_spec (polyTree_conflict_of_factors' (p := p) (d := d) (F := F)
      cof factors (by simp) hdeg_cf)
    simpa [factors] using hspec.1
  · have h_eq : companionLeafTree pf b d E = .leaf (0, 0) := by
      unfold companionLeafTree
      exact dite_eq_right hE
    rw [h_eq]
    exact PolyTree.heightLE_leaf (σ := σ) _ (0, 0)

private lemma companionLeafTree_conflict {p : ℕ} [Fact p.Prime] {σ τ : Type*}
    {F : Finset (MvPolynomial σ (ZMod p))} (pf : ENSRefutation p τ F)
    (b : τ → ZMod p) (d : ℕ) (E : MvPolynomial (σ ⊕ τ) (ZMod p))
    (hE : E ∈ levelsPolys pf.levels ∧ (pf.refutation.coeff E * E).totalDegree ≤ d)
    (ω : Design (ZMod p) F d)
    (hval : ω.eval (evalRight b (pf.refutation.coeff E * E)) ≠ 0)
    (t' : ℕ) (ht' : t' < pf.levels.length)
    (ib' : ℕ) (hib' : ib' < (pf.levels[t']).length)
    (i' : Fin ((pf.levels[t'])[ib']).arity)
    (q : MvPolynomial (σ ⊕ τ) (ZMod p))
    (heq' : companionExtPoly ((pf.levels[t'])[ib']).g ((pf.levels[t'])[ib']).extVar i' = E)
    (hfac' : IsFactorPoly ((pf.levels[t'])[ib']).g ((pf.levels[t'])[ib']).extVar i' q)
    (hq_deg : (evalRight b q).totalDegree ≤ d)
    (hω_q0 : ω.toLinearMap ⟨evalRight b q,
      (MvPolynomial.mem_restrictTotalDegree σ d _).mpr hq_deg⟩ = 0) :
    ω.IsConflictPair ((companionLeafTree pf b d E).eval ω.toLinearMap).1
      ((companionLeafTree pf b d E).eval ω.toLinearMap).2 := by
  unfold companionLeafTree
  dsimp only
  rw [dite_eq_left hE]
  dsimp only [companionLeafTreeOfHex]
  have hex : HasBlockCompanionIndex pf.levels E := ⟨t', ht', ib', hib', i', heq'⟩
  let t := Classical.choose hex
  let ht := Classical.choose (Classical.choose_spec hex)
  let h2 := Classical.choose_spec (Classical.choose_spec hex)
  let ib := Classical.choose h2
  let hib := Classical.choose (Classical.choose_spec h2)
  let h4 := Classical.choose_spec (Classical.choose_spec h2)
  let i := Classical.choose h4
  let hi_eq := Classical.choose_spec h4
  let B := (pf.levels[t]'ht)[ib]'hib
  let cof := evalRight b (pf.refutation.coeff E)
  let factors : List (MvPolynomial σ (ZMod p)) :=
    (evalRight b (B.g i)) :: (List.finRange pf.accuracy).map fun u ↦
      evalRight b (companionFactor B.g B.extVar u)
  have hprod_eq : cof * factors.prod = evalRight b (pf.refutation.coeff E * E) := by
    dsimp only [cof, factors, B]
    rw [List.prod_cons, map_mul]
    refine congrArg ((evalRight b) (pf.refutation.coeff E) * ·) ?_
    conv_rhs => rw [← hi_eq]
    rw [companionExtPoly_def, map_mul, map_prod, ← Fin.prod_univ_def]
    rfl
  have hdeg_cf : (cof * factors.prod).totalDegree ≤ d := by
    rw [hprod_eq]; exact (totalDegree_evalRight_le b _).trans hE.2
  have hspec := Classical.choose_spec (polyTree_conflict_of_factors' (p := p) (d := d) (F := F)
    cof factors (by simp) hdeg_cf)
  refine hspec.2 ω (hprod_eq.symm ▸ hval) ?_
  have hq_eval0 : ω.eval (evalRight b q) = 0 := by
    rw [ω.eval_of_le hq_deg]; exact hω_q0
  by_cases hsame : (t', ib') = (t, ib)
  · obtain ⟨ht_eq, hib_eq⟩ := Prod.mk.inj hsame
    have hblk_eq : (pf.levels[t'])[ib'] = B := by
      have hfun : ∀ {t₁ t₂ : ℕ} (ht₁ : t₁ < pf.levels.length) (ht₂ : t₂ < pf.levels.length)
          (ht₀ : t₁ = t₂) {i₁ i₂ : ℕ} (hi₁ : i₁ < (pf.levels[t₁]).length)
          (hi₂ : i₂ < (pf.levels[t₂]).length) (hi₀ : i₁ = i₂),
          (pf.levels[t₁])[i₁] = (pf.levels[t₂])[i₂] := by
        rintro t₁ _ ht₁ ht₂ rfl i₁ _ hi₁ hi₂ rfl; rfl
      exact hfun ht' ht ht_eq hib' hib hib_eq
    have heq_cast : companionExtPoly B.g B.extVar
        (Fin.cast (congrArg ExtensionBlock.arity hblk_eq) i') = E := by
      have hfun : ∀ {A C : ExtensionBlock p σ τ pf.accuracy} (heq : A = C) (j : Fin A.arity),
          companionExtPoly C.g C.extVar (Fin.cast (congrArg ExtensionBlock.arity heq) j) =
            companionExtPoly A.g A.extVar j := by
        rintro A _ rfl j; rfl
      exact (hfun hblk_eq i').trans heq'
    rcases hfac' with rfl | ⟨u, rfl⟩
    · refine ⟨evalRight b (B.g i), List.mem_cons_self, ?_⟩
      have hfac_nz : ∀ u : Fin pf.accuracy, companionFactor B.g B.extVar u ≠ 0 := fun u h0 ↦ by
        have hc := congrArg MvPolynomial.constantCoeff h0
        simp only [companionFactor_def, map_sub, map_one, map_sum, map_mul,
          MvPolynomial.constantCoeff_X, zero_mul, Finset.sum_const_zero, sub_zero, map_zero] at hc
        exact one_ne_zero hc
      have hP_nz : (∏ u : Fin pf.accuracy, companionFactor B.g B.extVar u) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun u _ ↦ hfac_nz u
      have hgi_eq : B.g i = B.g (Fin.cast (congrArg ExtensionBlock.arity hblk_eq) i') :=
        mul_right_cancel₀ hP_nz (hi_eq.trans heq_cast.symm)
      have hg_val_eq : B.g (Fin.cast (congrArg ExtensionBlock.arity hblk_eq) i') =
          ((pf.levels[t'])[ib']).g i' := by
        have hfun : ∀ {A C : ExtensionBlock p σ τ pf.accuracy} (heq : A = C) (j : Fin A.arity),
            C.g (Fin.cast (congrArg ExtensionBlock.arity heq) j) = A.g j := by
          rintro A _ rfl j; rfl
        exact hfun hblk_eq i'
      rw [hgi_eq, hg_val_eq]; exact hq_eval0
    · refine ⟨evalRight b (companionFactor B.g B.extVar u),
        List.mem_cons_of_mem _ (List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩), ?_⟩
      have hfac_val_eq : companionFactor B.g B.extVar u =
          companionFactor ((pf.levels[t'])[ib']).g ((pf.levels[t'])[ib']).extVar u := by
        rw [hblk_eq]
      rw [hfac_val_eq]; exact hq_eval0
  · exfalso
    classical
    have hE_nz : E ≠ 0 := fun h0 ↦ hval (by simp [h0, ω.eval_zero])
    have hblocks_strat := areBlocksStratified_of_levels pf.stratified
    obtain ⟨idx', hidx', hidx'_eq⟩ := List.getElem_of_mem (List.mem_flatten.mpr
      ⟨pf.levels[t'], List.getElem_mem ht', List.getElem_mem hib'⟩)
    obtain ⟨idx₀, hidx₀, hidx₀_eq⟩ := List.getElem_of_mem (List.mem_flatten.mpr
      ⟨pf.levels[t]'ht, List.getElem_mem ht, List.getElem_mem hib⟩)
    have hidx_ne : idx' ≠ idx₀ := fun hidx_eq ↦ by
      apply hsame
      subst hidx_eq
      have hblk_same : (pf.levels[t'])[ib'] = B := hidx'_eq.symm.trans hidx₀_eq
      have hu₀ : Fin pf.accuracy := ⟨0, pf.one_le_accuracy⟩
      have hr_in : ((pf.levels[t'])[ib']).extVar hu₀ i' ∈
          ((pf.levels[t'])[ib']).usedExtVars :=
        ((pf.levels[t'])[ib']).mem_usedExtVars_iff.mpr ⟨hu₀, i', rfl⟩
      have hr_in' : ((pf.levels[t'])[ib']).extVar hu₀ i' ∈ B.usedExtVars :=
        hblk_same ▸ hr_in
      exact False.elim (Finset.disjoint_left.mp
        (pf.stratified.1 t' ht' t ht ib' hib' ib hib hsame)
        (((pf.levels[t'])[ib']).mem_usedExtVars_iff.mpr ⟨hu₀, i', rfl⟩) hr_in')
    have hE'_mem : E ∈ (pf.levels.flatten[idx']).polys := by
      rw [hidx'_eq]; exact ((pf.levels[t'])[ib']).mem_polys_iff.mpr ⟨i', heq'⟩
    have hE₀_mem : E ∈ (pf.levels.flatten[idx₀]).polys := by
      rw [hidx₀_eq]; exact B.mem_polys_iff.mpr ⟨i, hi_eq⟩
    have hd := Finset.disjoint_left.mp
      (activeBlockPolys_disjoint pf.one_le_accuracy hblocks_strat hidx' hidx₀ hidx_ne)
    simp only [Finset.mem_filter] at hd
    exact hd ⟨hE'_mem, hE_nz⟩ ⟨hE₀_mem, hE_nz⟩

private noncomputable def unstructuredLeafTreeOfMem {p : ℕ} [Fact p.Prime] {σ τ : Type*}
    {F : Finset (MvPolynomial σ (ZMod p))} (pf : UENSRefutation p τ F)
    (b : τ → ZMod p) (d : ℕ) (E : MvPolynomial (σ ⊕ τ) (ZMod p))
    (hE_mem : let _ := Classical.decEq (MvPolynomial (σ ⊕ τ) (ZMod p))
      E ∈ (pf.extPolys.map UnstructuredExtPoly.poly).toFinset)
    (hE_deg : (pf.refutation.coeff E * E).totalDegree ≤ d) :
    PolyTree (ZMod p) σ d (MvPolynomial σ (ZMod p) × MvPolynomial σ (ZMod p)) :=
  let _ := Classical.decEq (MvPolynomial (σ ⊕ τ) (ZMod p))
  let U := Classical.choose (List.mem_map.mp (List.mem_toFinset.mp hE_mem))
  let cof := evalRight b (pf.refutation.coeff E)
  let factors : List (MvPolynomial σ (ZMod p)) :=
    (List.finRange pf.accuracy).map fun u ↦
      evalRight b (U.g u - MvPolynomial.X (Sum.inr (U.extVar u)))
  Classical.choose (polyTree_conflict_of_factors' (p := p) (d := d) (F := F)
    cof factors (by dsimp only [factors]; simp [Nat.ne_of_gt pf.one_le_accuracy]) (by
      have hU_eq : U.poly = E :=
        (Classical.choose_spec (List.mem_map.mp (List.mem_toFinset.mp hE_mem))).2
      have hprod_eq : cof * factors.prod = evalRight b (pf.refutation.coeff E * E) := by
        dsimp only [cof, factors]
        rw [← hU_eq, unstructuredExtPoly_poly_eq, map_mul, map_prod, ← Fin.prod_univ_def]
      rw [hprod_eq]; exact (totalDegree_evalRight_le b _).trans hE_deg))

private noncomputable def unstructuredLeafTree {p : ℕ} [Fact p.Prime] {σ τ : Type*}
    {F : Finset (MvPolynomial σ (ZMod p))} (pf : UENSRefutation p τ F)
    (b : τ → ZMod p) (d : ℕ) (E : MvPolynomial (σ ⊕ τ) (ZMod p)) :
    PolyTree (ZMod p) σ d (MvPolynomial σ (ZMod p) × MvPolynomial σ (ZMod p)) :=
  let _ := Classical.decEq (MvPolynomial (σ ⊕ τ) (ZMod p))
  if hE : E ∈ (pf.extPolys.map UnstructuredExtPoly.poly).toFinset ∧
      (pf.refutation.coeff E * E).totalDegree ≤ d then
    unstructuredLeafTreeOfMem pf b d E hE.1 hE.2
  else .leaf (0, 0)

private lemma unstructuredLeafTree_heightLE {p : ℕ} [Fact p.Prime] {σ τ : Type*}
    {F : Finset (MvPolynomial σ (ZMod p))} (pf : UENSRefutation p τ F)
    (b : τ → ZMod p) (d : ℕ) (E : MvPolynomial (σ ⊕ τ) (ZMod p)) :
    (unstructuredLeafTree pf b d E).HeightLE pf.accuracy := by
  let _ := Classical.decEq (MvPolynomial (σ ⊕ τ) (ZMod p))
  unfold unstructuredLeafTree
  dsimp only
  split_ifs with hE
  · dsimp only [unstructuredLeafTreeOfMem]
    set U := Classical.choose (List.mem_map.mp (List.mem_toFinset.mp hE.1))
    let cof := evalRight b (pf.refutation.coeff E)
    let factors : List (MvPolynomial σ (ZMod p)) :=
      (List.finRange pf.accuracy).map fun u ↦
        evalRight b (U.g u - MvPolynomial.X (Sum.inr (U.extVar u)))
    have hne_f : factors ≠ [] := by
      dsimp only [factors]
      have := pf.one_le_accuracy
      simp [List.finRange_eq_nil_iff]
      omega
    have hU_eq : U.poly = E :=
      (Classical.choose_spec (List.mem_map.mp (List.mem_toFinset.mp hE.1))).2
    have hdeg_cf : (cof * factors.prod).totalDegree ≤ d := by
      have hprod_eq : cof * factors.prod = evalRight b (pf.refutation.coeff E * E) := by
        dsimp only [cof, factors]
        rw [← hU_eq, unstructuredExtPoly_poly_eq, map_mul, map_prod, ← Fin.prod_univ_def]
      rw [hprod_eq]; exact (totalDegree_evalRight_le b _).trans hE.2
    have hspec := Classical.choose_spec (polyTree_conflict_of_factors' (p := p) (d := d) (F := F)
      cof factors hne_f hdeg_cf)
    exact hspec.1.mono (by simp [factors])
  · exact PolyTree.heightLE_leaf _ (0, 0)

private lemma unstructuredLeafTree_conflict {p : ℕ} [Fact p.Prime] {σ τ : Type*}
    {F : Finset (MvPolynomial σ (ZMod p))} (pf : UENSRefutation p τ F)
    (b : τ → ZMod p) (d : ℕ) (E : MvPolynomial (σ ⊕ τ) (ZMod p))
    (hE : let _ := Classical.decEq (MvPolynomial (σ ⊕ τ) (ZMod p))
      E ∈ (pf.extPolys.map UnstructuredExtPoly.poly).toFinset ∧
        (pf.refutation.coeff E * E).totalDegree ≤ d)
    (ω : Design (ZMod p) F d)
    (hval : ω.eval (evalRight b (pf.refutation.coeff E * E)) ≠ 0)
    (hgood : let _ := Classical.decEq (MvPolynomial (σ ⊕ τ) (ZMod p))
      let U := Classical.choose (List.mem_map.mp (List.mem_toFinset.mp hE.1))
      ∃ u : Fin pf.accuracy,
        ω.eval (evalRight b (U.g u - MvPolynomial.X (Sum.inr (U.extVar u)))) = 0) :
    ω.IsConflictPair ((unstructuredLeafTree pf b d E).eval ω.toLinearMap).1
      ((unstructuredLeafTree pf b d E).eval ω.toLinearMap).2 := by
  let _ := Classical.decEq (MvPolynomial (σ ⊕ τ) (ZMod p))
  unfold unstructuredLeafTree
  dsimp only
  rw [dite_eq_left hE]
  dsimp only [unstructuredLeafTreeOfMem]
  set U := Classical.choose (List.mem_map.mp (List.mem_toFinset.mp hE.1))
  have hU_eq : U.poly = E :=
    (Classical.choose_spec (List.mem_map.mp (List.mem_toFinset.mp hE.1))).2
  let cof := evalRight b (pf.refutation.coeff E)
  let factors : List (MvPolynomial σ (ZMod p)) :=
    (List.finRange pf.accuracy).map fun u ↦
      evalRight b (U.g u - MvPolynomial.X (Sum.inr (U.extVar u)))
  have hprod_eq : cof * factors.prod = evalRight b (pf.refutation.coeff E * E) := by
    dsimp only [cof, factors]
    rw [← hU_eq, unstructuredExtPoly_poly_eq, map_mul, map_prod, ← Fin.prod_univ_def]
  have hne_f : factors ≠ [] := by
    dsimp only [factors]
    have := pf.one_le_accuracy
    simp [List.finRange_eq_nil_iff]
    omega
  have hdeg_cf : (cof * factors.prod).totalDegree ≤ d := by
    rw [hprod_eq]; exact (totalDegree_evalRight_le b _).trans hE.2
  have hspec := Classical.choose_spec (polyTree_conflict_of_factors' (p := p) (d := d) (F := F)
    cof factors hne_f hdeg_cf)
  refine hspec.2 ω (hprod_eq.symm ▸ hval) ?_
  obtain ⟨u, hω_q0⟩ := hgood
  exact ⟨evalRight b (U.g u - MvPolynomial.X (Sum.inr (U.extVar u))),
    List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩, hω_q0⟩

private lemma false_of_nsRefutation_empty_ext {p d : ℕ} [Fact p.Prime] {σ τ : Type*}
    {F : Finset (MvPolynomial σ (ZMod p))} {R_vars : Finset τ}
    {E_set : Finset (MvPolynomial (σ ⊕ τ) (ZMod p))} (hE_empty : E_set = ∅)
    (L : let _ := Classical.decEq (MvPolynomial (σ ⊕ τ) (ZMod p))
      NSRefutation (F.image (MvPolynomial.rename Sum.inl) ∪ E_set ∪ extFieldAxioms p R_vars))
    (hdeg : L.degree ≤ d) (ω : Design (ZMod p) F d) : False := by
  let _ := Classical.decEq (MvPolynomial (σ ⊕ τ) (ZMod p))
  dsimp only at L
  let b0 : τ → ZMod p := fun _ ↦ 0
  let S_all : Finset (MvPolynomial (σ ⊕ τ) (ZMod p)) :=
    F.image (MvPolynomial.rename Sum.inl) ∪ E_set ∪ extFieldAxioms p R_vars
  have h1 := congrArg (evalRight (σ := σ) b0) L.sum_eq_one
  simp only [map_one, map_sum] at h1
  have hsum_S_all : ∑ q ∈ S_all, evalRight b0 (L.coeff q * q) = 1 := h1
  have hdeg_each : ∀ q ∈ S_all, (evalRight b0 (L.coeff q * q)).totalDegree ≤ d := fun q hq ↦
    (totalDegree_evalRight_le b0 _).trans ((L.totalDegree_coeff_mul_le hq).trans hdeg)
  have heval_one : ω.eval (∑ q ∈ S_all, evalRight b0 (L.coeff q * q)) = 1 := by
    rw [hsum_S_all, ω.eval_one]
  rw [ω.eval_sum S_all _ hdeg_each] at heval_one
  have hsum_zero : ∑ q ∈ S_all, ω.eval (evalRight b0 (L.coeff q * q)) = 0 := by
    refine Finset.sum_eq_zero fun q hq ↦ ?_
    rcases Finset.mem_union.mp hq with hFE | hR
    · rcases Finset.mem_union.mp hFE with hF | hE
      · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hF
        have hd_q := hdeg_each _ hq
        rw [map_mul, evalRight_rename_inl] at hd_q ⊢
        exact ω.eval_mul_of_mem_right _ hf hd_q
      · rw [hE_empty] at hE; exact False.elim (Finset.notMem_empty q hE)
    · obtain ⟨r, _, rfl⟩ := mem_extFieldAxioms_iff.mp hR
      have hax0 : evalRight (σ := σ) b0 (fieldAxiom p (Sum.inr r)) = 0 := by
        rw [fieldAxiom_def, map_sub, map_pow, evalRight_X_inr, ← map_pow, ZMod.pow_card, sub_self]
      simp [hax0, ω.eval_zero]
  rw [hsum_zero] at heval_one
  exact zero_ne_one heval_one

end Helpers

section LowerBoundsAndErrata

/-- Theorem `\label{15.1.23a}` (Extended Nullstellensatz): if $\mathcal{F}$ admits a stratified
`ENS`-refutation of degree $\le d$ and accuracy $h \ge 1$ with $S = |\mathcal{E}|$ companion
extension polynomials and $S e^{-h/p} < \gamma$, then $\mathcal{F}$ has no
$(d, h + \lceil \log_2 S \rceil, \gamma)$-pseudo-solution over $\mathbb{F}_p$. -/
theorem no_pseudoSolution_of_ens {p d e : ℕ} [Fact p.Prime] {σ τ : Type*}
    {F : Finset (MvPolynomial σ (ZMod p))} (pf : ENSRefutation p τ F)
    (hdeg : pf.degree ≤ d)
    (he : pf.accuracy + Nat.clog 2 pf.extCard ≤ e)
    {γ : ℝ} (hγ : (pf.extCard : ℝ) * Real.exp (-((pf.accuracy : ℝ) / (p : ℝ))) < γ)
    {Ω : Finset (Design (ZMod p) F d)} (hps : IsPseudoSolution F d e γ Ω) :
    False := by
  classical
  set h := pf.accuracy
  set S := pf.extCard
  let Ω_lin : Finset (MvPolynomial.restrictTotalDegree σ (ZMod p) d →ₗ[ZMod p] ZMod p) :=
    Ω.image Design.toLinearMap
  have hlin_inj : Function.Injective (Design.toLinearMap (R := ZMod p) (F := F) (d := d)) :=
    fun _ _ hEq ↦ Design.ext hEq
  have hΩ_lin_card : Ω_lin.card = Ω.card := Finset.card_image_of_injective Ω hlin_inj
  obtain ⟨b, hb_good⟩ := exists_ext_eval_vanishing_factor_deg_le pf.one_le_accuracy Ω_lin
    pf.levels pf.stratified
  let Good (ω : Design (ZMod p) F d) : Prop :=
    ∀ E ∈ levelsPolys pf.levels, E.totalDegree ≤ d →
      ∃ (t : ℕ) (ht : t < pf.levels.length)
        (ib : ℕ) (hib : ib < (pf.levels[t]).length)
        (i : Fin ((pf.levels[t])[ib]).arity)
        (q : MvPolynomial (σ ⊕ τ) (ZMod p)),
        companionExtPoly ((pf.levels[t])[ib]).g ((pf.levels[t])[ib]).extVar i = E ∧
        IsFactorPoly ((pf.levels[t])[ib]).g ((pf.levels[t])[ib]).extVar i q ∧
        ∃ hq : (evalRight b q).totalDegree ≤ d,
          ω.toLinearMap ⟨evalRight b q, (MvPolynomial.mem_restrictTotalDegree σ d _).mpr hq⟩ = 0
  let Ω₀ : Finset (Design (ZMod p) F d) := Ω.filter Good
  let Bad_lin (φ : MvPolynomial.restrictTotalDegree σ (ZMod p) d →ₗ[ZMod p] ZMod p) : Prop :=
    ¬ ∀ E ∈ levelsPolys pf.levels, E.totalDegree ≤ d →
      ∃ (t : ℕ) (ht : t < pf.levels.length) (ib : ℕ) (hib : ib < (pf.levels[t]).length)
        (i : Fin ((pf.levels[t])[ib]).arity) (q : MvPolynomial (σ ⊕ τ) (ZMod p)),
        companionExtPoly ((pf.levels[t])[ib]).g ((pf.levels[t])[ib]).extVar i = E ∧
        IsFactorPoly ((pf.levels[t])[ib]).g ((pf.levels[t])[ib]).extVar i q ∧
        ∃ hq : (evalRight b q).totalDegree ≤ d,
          φ ⟨evalRight b q, (MvPolynomial.mem_restrictTotalDegree σ d _).mpr hq⟩ = 0
  have hbad_sub : (Ω.filter fun ω ↦ ¬ Good ω).image Design.toLinearMap ⊆
      Ω_lin.filter Bad_lin := by
    intro φ hφ
    obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hφ
    obtain ⟨hω_mem, hnot⟩ := Finset.mem_filter.mp hω
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hω_mem, fun hgood ↦ hnot hgood⟩
  have hbad_card :
      ((Ω.filter fun ω ↦ ¬ Good ω).card : ℝ) ≤
        (S : ℝ) * Real.exp (-((h : ℝ) / (p : ℝ))) * (Ω.card : ℝ) := by
    have h1 := Finset.card_image_of_injective (Ω.filter fun ω ↦ ¬ Good ω) hlin_inj
    have h2 : ((Ω.filter fun ω ↦ ¬ Good ω).card : ℝ) ≤
        ((Ω_lin.filter Bad_lin).card : ℝ) := by
      exact_mod_cast h1 ▸ Finset.card_le_card hbad_sub
    refine h2.trans ?_
    have hb_good' : ((Ω_lin.filter Bad_lin).card : ℝ) ≤
        ((levelsPolys pf.levels).card : ℝ) * Real.exp (-((pf.accuracy : ℝ) / (p : ℝ))) *
          (Ω_lin.card : ℝ) := by
      convert hb_good
    simpa [S, h, ensRefutation_extCard_eq, hΩ_lin_card] using hb_good'
  let S_all : Finset (MvPolynomial (σ ⊕ τ) (ZMod p)) :=
    let _ := Classical.decEq (MvPolynomial (σ ⊕ τ) (ZMod p))
    F.image (MvPolynomial.rename Sum.inl) ∪ levelsPolys pf.levels ∪
      extFieldAxioms p (levelsExtVars pf.levels)
  have hE_sub_all : levelsPolys pf.levels ⊆ S_all := fun _ hE ↦ by
    let _ := Classical.decEq (MvPolynomial (σ ⊕ τ) (ZMod p))
    exact Finset.mem_union_left _ (Finset.mem_union_right _ hE)
  let E_list : List (MvPolynomial (σ ⊕ τ) (ZMod p)) := (levelsPolys pf.levels).toList
  let f_E (E : MvPolynomial (σ ⊕ τ) (ZMod p)) :
      MvPolynomial.restrictTotalDegree σ (ZMod p) d :=
    if hE : E ∈ levelsPolys pf.levels ∧ (pf.refutation.coeff E * E).totalDegree ≤ d then
      ⟨evalRight b (pf.refutation.coeff E * E),
        (MvPolynomial.mem_restrictTotalDegree σ d _).mpr
          ((totalDegree_evalRight_le b _).trans hE.2)⟩
    else 0
  have hsum_one : ∀ ω : Design (ZMod p) F d,
      ω.toLinearMap (E_list.map f_E).sum = 1 := by
    intro ω
    have hlist_sum : (E_list.map f_E).sum.1 =
        ∑ E ∈ levelsPolys pf.levels, (f_E E).1 := by
      have h1 : (E_list.map f_E).sum.1 = (E_list.map fun E ↦ (f_E E).1).sum := by
        induction E_list with | nil => rfl | cons _ _ ih => simp [ih]
      rw [h1]
      exact Finset.sum_map_toList (levelsPolys pf.levels) fun E ↦ (f_E E).1
    have hE_term : ∀ E ∈ levelsPolys pf.levels,
        (f_E E).1 = evalRight b (pf.refutation.coeff E * E) := by
      intro E hE
      have hd_le : (pf.refutation.coeff E * E).totalDegree ≤ d :=
        (pf.refutation.totalDegree_coeff_mul_le (hE_sub_all hE)).trans hdeg
      simp [f_E, hE, hd_le]
    have hval_one : (E_list.map f_E).sum.1 - 1 =
        ∑ q ∈ S_all \ levelsPolys pf.levels,
          -(evalRight b (pf.refutation.coeff q * q)) := by
      have h1 := congrArg (evalRight (σ := σ) b) pf.refutation.sum_eq_one
      simp only [map_one, map_sum] at h1
      have hsum_S_all : ∑ q ∈ S_all, evalRight b (pf.refutation.coeff q * q) = 1 := by
        convert h1
      rw [← Finset.sdiff_union_of_subset hE_sub_all,
        Finset.sum_union Finset.sdiff_disjoint] at hsum_S_all
      rw [hlist_sum, Finset.sum_congr rfl hE_term, Finset.sum_neg_distrib,
        sub_eq_iff_eq_add]
      exact (eq_sub_of_add_eq' hsum_S_all).trans (sub_eq_neg_add _ _)
    have hrest_zero : ω.eval (∑ q ∈ S_all \ levelsPolys pf.levels,
        -(evalRight b (pf.refutation.coeff q * q))) = 0 := by
      have hdeg_each : ∀ q ∈ S_all \ levelsPolys pf.levels,
          (-(evalRight b (pf.refutation.coeff q * q))).totalDegree ≤ d := by
        intro q hq
        rw [MvPolynomial.totalDegree_neg]
        refine (totalDegree_evalRight_le b _).trans ?_
        exact (pf.refutation.totalDegree_coeff_mul_le (Finset.mem_sdiff.mp hq).1).trans hdeg
      rw [ω.eval_sum (S_all \ levelsPolys pf.levels) _ hdeg_each]
      refine Finset.sum_eq_zero fun q hq ↦ ?_
      obtain ⟨hq_all, hq_notE⟩ := Finset.mem_sdiff.mp hq
      have hq_all' : q ∈ F.image (MvPolynomial.rename Sum.inl) ∪
          levelsPolys pf.levels ∪ extFieldAxioms p (levelsExtVars pf.levels) := by
        convert hq_all
      rcases Finset.mem_union.mp hq_all' with hFE | hR
      · rcases Finset.mem_union.mp hFE with hF | hE
        · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hF
          have hdeg_q : (evalRight b (pf.refutation.coeff (MvPolynomial.rename Sum.inl f) *
              MvPolynomial.rename Sum.inl f)).totalDegree ≤ d :=
            (totalDegree_evalRight_le b _).trans
              ((pf.refutation.totalDegree_coeff_mul_le hq_all).trans hdeg)
          rw [map_mul, evalRight_rename_inl, mul_comm] at hdeg_q ⊢
          have hzero_term := ω.map_mul_mem' f hf
            (evalRight b (pf.refutation.coeff (MvPolynomial.rename Sum.inl f))) hdeg_q
          rw [Design.toLinearMap_apply] at hzero_term
          have hneg_eq :
              -(f * evalRight b (pf.refutation.coeff (MvPolynomial.rename Sum.inl f))) =
                (-1 : ZMod p) •
                  (f * evalRight b (pf.refutation.coeff (MvPolynomial.rename Sum.inl f))) := by
            simp
          rw [hneg_eq, ω.eval_smul (-1 : ZMod p) hdeg_q, hzero_term, mul_zero]
        · exact False.elim (hq_notE hE)
      · obtain ⟨r, _, rfl⟩ := mem_extFieldAxioms_iff.mp hR
        have hax0 : evalRight (σ := σ) b (fieldAxiom p (Sum.inr r)) = 0 := by
          rw [fieldAxiom_def]
          rw [map_sub, map_pow, evalRight_X_inr, ← map_pow, ZMod.pow_card, sub_self]
        simp [hax0, ω.eval_zero]
    have hdiff_zero : ω.eval ((E_list.map f_E).sum.1 - 1) = 0 := by
      rw [hval_one]; exact hrest_zero
    have h1_le : (1 : MvPolynomial σ (ZMod p)).totalDegree ≤ d := by simp
    have hsum_le : (E_list.map f_E).sum.1.totalDegree ≤ d :=
      (MvPolynomial.mem_restrictTotalDegree σ d _).mp (E_list.map f_E).sum.2
    have hsub_eq : (E_list.map f_E).sum.1 = ((E_list.map f_E).sum.1 - 1) + 1 := by ring
    have heval_add := ω.eval_add (g₁ := (E_list.map f_E).sum.1 - 1) (g₂ := 1)
      ((MvPolynomial.totalDegree_sub _ _).trans (max_le hsum_le h1_le)) h1_le
    rw [← hsub_eq, hdiff_zero, zero_add, ω.eval_one] at heval_add
    rw [Design.toLinearMap_apply]
    exact heval_add
  let T₁ := PolyTree.binarySearchIndex (0 : MvPolynomial (σ ⊕ τ) (ZMod p)) f_E E_list
  have hT₁_height : T₁.HeightLE (Nat.clog 2 S) := by
    have hlen : E_list.length = S := Finset.length_toList _
    simpa [T₁, hlen] using PolyTree.heightLE_binarySearchIndex
      (0 : MvPolynomial (σ ⊕ τ) (ZMod p)) f_E E_list
  let T_star := T₁.bind (companionLeafTree pf b d)
  have hT_star_height : T_star.HeightLE e :=
    (hT₁_height.bind fun E ↦ companionLeafTree_heightLE pf b d E).mono
      (by omega : Nat.clog 2 S + h ≤ e)
  have hT_star_conf : ∀ ω ∈ Ω₀,
      ω.IsConflictPair (T_star.eval ω.toLinearMap).1 (T_star.eval ω.toLinearMap).2 := by
    intro ω hω₀
    obtain ⟨_, hgood_ω⟩ := Finset.mem_filter.mp hω₀
    rw [PolyTree.eval_bind]
    have hne1 : ω.toLinearMap (E_list.map f_E).sum ≠ 0 := by
      rw [hsum_one ω]; exact one_ne_zero
    obtain ⟨hE₀_list, hE₀_ne⟩ := PolyTree.binarySearchIndex_spec
      (0 : MvPolynomial (σ ⊕ τ) (ZMod p)) f_E E_list ω.toLinearMap hne1
    set E₀ := T₁.eval ω.toLinearMap
    change E₀ ∈ E_list at hE₀_list
    change ω.toLinearMap (f_E E₀) ≠ 0 at hE₀_ne
    have hE₀_mem : E₀ ∈ levelsPolys pf.levels := Finset.mem_toList.mp hE₀_list
    have hdeg_E₀ : (pf.refutation.coeff E₀ * E₀).totalDegree ≤ d :=
      (pf.refutation.totalDegree_coeff_mul_le (hE_sub_all hE₀_mem)).trans hdeg
    have hE₀_cond : E₀ ∈ levelsPolys pf.levels ∧ (pf.refutation.coeff E₀ * E₀).totalDegree ≤ d :=
      ⟨hE₀_mem, hdeg_E₀⟩
    have hval_E₀ : ω.eval (evalRight b (pf.refutation.coeff E₀ * E₀)) ≠ 0 := by
      simpa [f_E, hE₀_cond, Design.toLinearMap_apply] using hE₀_ne
    have hmul_nz : pf.refutation.coeff E₀ * E₀ ≠ 0 :=
      fun h0 ↦ hval_E₀ (by simp [h0, ω.eval_zero])
    have hE₀_deg_only : E₀.totalDegree ≤ d := by
      have hdeg_add := MvPolynomial.totalDegree_mul_of_isDomain
        (left_ne_zero_of_mul hmul_nz) (right_ne_zero_of_mul hmul_nz)
      omega
    obtain ⟨t', ht', ib', hib', i', q, heq', hfac', hq_deg, hω_q0⟩ :=
      hgood_ω E₀ hE₀_mem hE₀_deg_only
    exact companionLeafTree_conflict pf b d E₀ hE₀_cond ω hval_E₀
      t' ht' ib' hib' i' q heq' hfac' hq_deg hω_q0
  obtain ⟨hΩ_ne, hps_tree⟩ := isPseudoSolution_iff.mp hps
  have hΩ_pos : (0 : ℝ) < (Ω.card : ℝ) := Nat.cast_pos.mpr hΩ_ne.card_pos
  have hgood_ps := hps_tree T_star hT_star_height
  have hdisj_f : Disjoint Ω₀
      (Ω.filter fun ω ↦ ¬ ω.IsConflictPair (T_star.eval ω.toLinearMap).1
        (T_star.eval ω.toLinearMap).2) := by
    rw [Finset.disjoint_left]
    intro ω hω₀ hω_nc
    exact (Finset.mem_filter.mp hω_nc).2 (hT_star_conf ω hω₀)
  have hunion_sub : Ω₀ ∪ (Ω.filter fun ω ↦ ¬ ω.IsConflictPair
      (T_star.eval ω.toLinearMap).1 (T_star.eval ω.toLinearMap).2) ⊆ Ω :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hsum_parts : (Ω₀.card : ℝ) +
      ((Ω.filter fun ω ↦ ¬ ω.IsConflictPair (T_star.eval ω.toLinearMap).1
        (T_star.eval ω.toLinearMap).2).card : ℝ) ≤ (Ω.card : ℝ) := by
    exact_mod_cast (Finset.card_union_of_disjoint hdisj_f).symm.trans_le
      (Finset.card_le_card hunion_sub)
  have hstrict : (S : ℝ) * Real.exp (-((h : ℝ) / (p : ℝ))) * (Ω.card : ℝ) <
      γ * (Ω.card : ℝ) := mul_lt_mul_of_pos_right hγ hΩ_pos
  have hgood_ps' : γ * (Ω.card : ℝ) ≤
      ((Ω.filter fun ω ↦ ¬ ω.IsConflictPair (T_star.eval ω.toLinearMap).1
        (T_star.eval ω.toLinearMap).2).card : ℝ) := by
    convert hgood_ps
  have h1_lt : ((Ω.filter fun ω ↦ ¬ Good ω).card : ℝ) <
      ((Ω.filter fun ω ↦ ¬ ω.IsConflictPair (T_star.eval ω.toLinearMap).1
        (T_star.eval ω.toLinearMap).2).card : ℝ) := by
    linarith [hbad_card, hstrict, hgood_ps']
  have h2_le : ((Ω.filter fun ω ↦ ¬ ω.IsConflictPair (T_star.eval ω.toLinearMap).1
        (T_star.eval ω.toLinearMap).2).card : ℝ) ≤
      ((Ω.filter fun ω ↦ ¬ Good ω).card : ℝ) := by
    have hle : Ω₀.card + (Ω.filter fun ω ↦ ¬ ω.IsConflictPair (T_star.eval ω.toLinearMap).1
        (T_star.eval ω.toLinearMap).2).card ≤ Ω.card := by
      exact_mod_cast hsum_parts
    have heq : Ω₀.card + (Ω.filter fun ω ↦ ¬ Good ω).card = Ω.card := by
      rw [← Finset.card_filter_add_card_filter_not Good (s := Ω)]
    exact_mod_cast (show (Ω.filter fun ω ↦ ¬ ω.IsConflictPair (T_star.eval ω.toLinearMap).1
        (T_star.eval ω.toLinearMap).2).card ≤ (Ω.filter fun ω ↦ ¬ Good ω).card by omega)
  exact absurd h1_lt (not_lt.mpr h2_le)

/-- Minimal-accuracy corollary of Theorem `\label{15.1.23a}` (Eqs. `\label{20.7.21a}`–
`\label{29.8.19b}`): if $2 S^2 \le e^{h/p}$ (so $S e^{-h/p} \le 1/(2S) < S^{-1}$ when $S \ge 1$),
then $\mathcal{F}$ has no $(d, h + \lceil \log_2 S \rceil, S^{-1})$-pseudo-solution over
$\mathbb{F}_p$. -/
theorem no_pseudoSolution_of_ens_minimal_accuracy {p d e : ℕ} [Fact p.Prime] {σ τ : Type*}
    {F : Finset (MvPolynomial σ (ZMod p))} (pf : ENSRefutation p τ F)
    (hdeg : pf.degree ≤ d)
    (he : pf.accuracy + Nat.clog 2 pf.extCard ≤ e)
    (hacc : 2 * (pf.extCard : ℝ) ^ 2 ≤ Real.exp ((pf.accuracy : ℝ) / (p : ℝ)))
    {Ω : Finset (Design (ZMod p) F d)}
    (hps : IsPseudoSolution F d e ((pf.extCard : ℝ)⁻¹) Ω) :
    False := by
  by_cases hS_pos : 1 ≤ pf.extCard
  · have hS_posR : (0 : ℝ) < (pf.extCard : ℝ) := Nat.cast_pos.mpr hS_pos
    have hexp_pos : 0 < Real.exp ((pf.accuracy : ℝ) / (p : ℝ)) := Real.exp_pos _
    have hγ :
        (pf.extCard : ℝ) * Real.exp (-((pf.accuracy : ℝ) / (p : ℝ))) < (pf.extCard : ℝ)⁻¹ := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ hexp_pos, inv_mul_eq_div,
        lt_div_iff₀ hS_posR]
      nlinarith [sq_pos_of_pos hS_posR]
    exact no_pseudoSolution_of_ens pf hdeg he hγ hps
  · have hE0 : levelsPolys pf.levels = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos hS_pos)
    obtain ⟨ω, _⟩ := (isPseudoSolution_iff.mp hps).1
    exact false_of_nsRefutation_empty_ext hE0 pf.refutation hdeg ω

/-- Theorem `\label{15.1.23a}` for Unstructured Extended Nullstellensatz (`UENS`): if $\mathcal{F}$
admits a `UENS`-refutation of degree $\le d$ and accuracy $h \ge 1$ with $S = |\mathcal{E}|$
unstructured extension polynomials and $S e^{-h/p} < \gamma$, then $\mathcal{F}$ has no
$(d, h + \lceil \log_2 S \rceil, \gamma)$-pseudo-solution over $\mathbb{F}_p$. -/
theorem no_pseudoSolution_of_uens {p d e : ℕ} [Fact p.Prime] {σ τ : Type*}
    {F : Finset (MvPolynomial σ (ZMod p))} (pf : UENSRefutation p τ F)
    (hdeg : pf.degree ≤ d)
    (he : pf.accuracy + Nat.clog 2 pf.extCard ≤ e)
    {γ : ℝ} (hγ : (pf.extCard : ℝ) * Real.exp (-((pf.accuracy : ℝ) / (p : ℝ))) < γ)
    {Ω : Finset (Design (ZMod p) F d)} (hps : IsPseudoSolution F d e γ Ω) :
    False := by
  classical
  set h := pf.accuracy
  set S := pf.extCard
  let E_set : Finset (MvPolynomial (σ ⊕ τ) (ZMod p)) :=
    let _ := Classical.decEq (MvPolynomial (σ ⊕ τ) (ZMod p))
    (pf.extPolys.map UnstructuredExtPoly.poly).toFinset
  let R_vars := pf.extVars
  let extA (b : R_vars → ZMod p) (r : τ) : ZMod p := if hr : r ∈ R_vars then b ⟨r, hr⟩ else 0
  let getU (E : MvPolynomial (σ ⊕ τ) (ZMod p)) (hE : E ∈ E_set) : UnstructuredExtPoly p σ τ h :=
    let _ := Classical.decEq (MvPolynomial (σ ⊕ τ) (ZMod p))
    Classical.choose (List.mem_map.mp (List.mem_toFinset.mp hE))
  have hgetU_mem : ∀ (E : MvPolynomial (σ ⊕ τ) (ZMod p)) (hE : E ∈ E_set),
      getU E hE ∈ pf.extPolys := fun E hE ↦ by
    let _ := Classical.decEq (MvPolynomial (σ ⊕ τ) (ZMod p))
    exact (Classical.choose_spec (List.mem_map.mp (List.mem_toFinset.mp hE))).1
  let BadPair (b : R_vars → ZMod p)
      (pair : Design (ZMod p) F d × MvPolynomial (σ ⊕ τ) (ZMod p)) : Prop :=
    ∃ hE : pair.2 ∈ E_set,
      ∀ u : Fin h,
        pair.1.eval (evalRight (extA b) ((getU pair.2 hE).g u -
          MvPolynomial.X (Sum.inr ((getU pair.2 hE).extVar u)))) ≠ 0
  let pairs : Finset (Design (ZMod p) F d × MvPolynomial (σ ⊕ τ) (ZMod p)) := Ω ×ˢ E_set
  have havg : ∀ pair ∈ pairs,
      ((Finset.univ.filter fun b : R_vars → ZMod p ↦ BadPair b pair).card : ℝ) ≤
        Real.exp (-((h : ℝ) / (p : ℝ))) * (Fintype.card (R_vars → ZMod p) : ℝ) := by
    intro pair hpair
    obtain ⟨_, hE_mem⟩ := Finset.mem_product.mp hpair
    set U₀ := getU pair.2 hE_mem
    have hsub_b : (Finset.univ.filter fun b : R_vars → ZMod p ↦ BadPair b pair) ⊆
        (Finset.univ.filter fun b : R_vars → ZMod p ↦
          ∀ u : Fin h,
            pair.1.eval (evalRight (extA b) (U₀.g u)) - (extA b) (U₀.extVar u) ≠ 0) := by
      intro b hb
      obtain ⟨hE', hfor⟩ := (Finset.mem_filter.mp hb).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro u
      have hne := hfor u
      have heval_fac : evalRight (extA b) (U₀.g u - MvPolynomial.X (Sum.inr (U₀.extVar u))) =
          evalRight (extA b) (U₀.g u) - MvPolynomial.C ((extA b) (U₀.extVar u)) := by
        simp [map_sub, evalRight_X_inr]
      have hsub_el : evalRight (extA b) ((getU pair.2 hE').g u -
          MvPolynomial.X (Sum.inr ((getU pair.2 hE').extVar u))) =
          evalRight (extA b) (U₀.g u) -
            ((extA b) (U₀.extVar u)) • (1 : MvPolynomial σ (ZMod p)) := by
        simp [U₀, heval_fac, MvPolynomial.smul_eq_C_mul]
      have h1_le : (1 : MvPolynomial σ (ZMod p)).totalDegree ≤ d := by simp
      have hdeg_g : (evalRight (extA b) (U₀.g u)).totalDegree ≤ d := by
        by_contra hgt
        push Not at hgt
        have hgt_sub : (evalRight (extA b) ((getU pair.2 hE').g u -
            MvPolynomial.X (Sum.inr ((getU pair.2 hE').extVar u)))).totalDegree > d := by
          rw [hsub_el, sub_eq_add_neg]
          have h1 : evalRight (extA b) (U₀.g u) =
              (evalRight (extA b) (U₀.g u) +
                (-(((extA b) (U₀.extVar u)) • (1 : MvPolynomial σ (ZMod p))))) +
                (((extA b) (U₀.extVar u)) • (1 : MvPolynomial σ (ZMod p))) := by ring
          have hsmul1 :
              (((extA b) (U₀.extVar u)) • (1 : MvPolynomial σ (ZMod p))).totalDegree ≤ d :=
            (MvPolynomial.totalDegree_smul_le _ _).trans h1_le
          have hle : ((evalRight (extA b) (U₀.g u) +
              (-(((extA b) (U₀.extVar u)) • (1 : MvPolynomial σ (ZMod p))))) +
              (((extA b) (U₀.extVar u)) • (1 : MvPolynomial σ (ZMod p)))).totalDegree ≤
              max (evalRight (extA b) (U₀.g u) +
                (-(((extA b) (U₀.extVar u)) • (1 : MvPolynomial σ (ZMod p))))).totalDegree d :=
            (MvPolynomial.totalDegree_add _ _).trans
              (max_le (le_max_left _ _) (hsmul1.trans (le_max_right _ _)))
          rw [← h1] at hle
          omega
        apply hne
        rw [Design.eval_def]
        rw [dite_eq_right (not_le.mpr hgt_sub)]
      rw [hsub_el, sub_eq_add_neg] at hne
      have hneg1 : (-(((extA b) (U₀.extVar u)) • (1 : MvPolynomial σ (ZMod p)))) =
          (-((extA b) (U₀.extVar u))) • (1 : MvPolynomial σ (ZMod p)) := by simp
      rw [hneg1,
        pair.1.eval_add hdeg_g ((MvPolynomial.totalDegree_smul_le (-((extA b) (U₀.extVar u)))
          (1 : MvPolynomial σ (ZMod p))).trans h1_le),
        pair.1.eval_smul (-((extA b) (U₀.extVar u))) h1_le, pair.1.eval_one, mul_one,
        ← sub_eq_add_neg] at hne
      exact hne
    refine (Nat.cast_le.mpr (Finset.card_le_card hsub_b)).trans ?_
    refine split_assign_card' R_vars U₀.extVar U₀.extVar_injective
      (fun r hr ↦ pf.extVars_superset U₀ (hgetU_mem pair.2 hE_mem)
        (Finset.mem_union_left _ hr))
      (fun b : τ → ZMod p ↦ ∀ u : Fin h,
        pair.1.eval (evalRight b (U₀.g u)) - b (U₀.extVar u) ≠ 0)
      fun b₀ ↦ ?_
    let c : Fin h → ZMod p := fun u ↦ pair.1.eval (evalRight b₀ (U₀.g u))
    have hsub_w : (Finset.univ.filter fun w : Fin h → ZMod p ↦
        ∀ u : Fin h, pair.1.eval (evalRight
          (fun r ↦ @dite _ (∃ u', U₀.extVar u' = r) (Classical.propDecidable _)
            (fun hm ↦ w (Classical.choose hm)) (fun _ ↦ b₀ r)) (U₀.g u)) -
          (@dite _ (∃ u', U₀.extVar u' = U₀.extVar u) (Classical.propDecidable _)
            (fun hm ↦ w (Classical.choose hm)) (fun _ ↦ b₀ (U₀.extVar u))) ≠ 0) ⊆
        Fintype.piFinset fun u ↦ Finset.univ.erase (c u) := by
      intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
        Finset.mem_erase, and_true] at hw ⊢
      intro u hwu
      apply hw u
      have hg_eq : evalRight (fun r ↦ @dite _ (∃ u', U₀.extVar u' = r) (Classical.propDecidable _)
          (fun hm ↦ w (Classical.choose hm)) (fun _ ↦ b₀ r)) (U₀.g u) =
          evalRight b₀ (U₀.g u) := by
        refine evalRight_congr_vars' fun r hr ↦ ?_
        have hnot : ¬ ∃ u', U₀.extVar u' = r := by
          rintro ⟨u', rfl⟩; exact U₀.not_mem_vars u' u hr
        rw [dite_eq_right hnot]
      have hX_eq : (@dite _ (∃ u', U₀.extVar u' = U₀.extVar u) (Classical.propDecidable _)
          (fun hm ↦ w (Classical.choose hm)) (fun _ ↦ b₀ (U₀.extVar u))) = w u := by
        have hex : ∃ u', U₀.extVar u' = U₀.extVar u := ⟨u, rfl⟩
        rw [dite_eq_left hex]; exact congrArg w (U₀.extVar_injective (Classical.choose_spec hex))
      rw [hg_eq, hX_eq, hwu]; exact sub_self _
    refine (Finset.card_le_card hsub_w).trans_eq ?_
    rw [Fintype.card_piFinset]
    have herase : ∀ u : Fin h, (Finset.univ.erase (c u)).card = p - 1 := fun u ↦ by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    simp [herase]
  obtain ⟨b_R, hb_R⟩ := exists_min_bad_of_avg' pairs BadPair
    (Real.exp (-((h : ℝ) / (p : ℝ)))) havg
  let b : τ → ZMod p := extA b_R
  let Good (ω : Design (ZMod p) F d) : Prop :=
    ∀ (E : MvPolynomial (σ ⊕ τ) (ZMod p)) (hE : E ∈ E_set),
      ∃ u : Fin h,
        ω.eval (evalRight b ((getU E hE).g u -
          MvPolynomial.X (Sum.inr ((getU E hE).extVar u)))) = 0
  let Ω₀ : Finset (Design (ZMod p) F d) := Ω.filter Good
  have hbad_sub : (Ω.filter fun ω ↦ ¬ Good ω) ⊆
      (pairs.filter fun pair ↦ BadPair b_R pair).image Prod.fst := by
    intro ω hω
    obtain ⟨hω_mem, hnot⟩ := Finset.mem_filter.mp hω
    dsimp only [Good] at hnot; push Not at hnot
    obtain ⟨E, hE, hfor⟩ := hnot
    exact Finset.mem_image.mpr ⟨(ω, E),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hω_mem, hE⟩, ⟨hE, hfor⟩⟩, rfl⟩
  have hbad_card :
      ((Ω.filter fun ω ↦ ¬ Good ω).card : ℝ) ≤
        (S : ℝ) * Real.exp (-((h : ℝ) / (p : ℝ))) * (Ω.card : ℝ) := by
    have hpairs_card : (pairs.card : ℝ) = (S : ℝ) * (Ω.card : ℝ) := by
      have hcard_eq : E_set.card = S := rfl
      dsimp only [pairs]; rw [Finset.card_product, hcard_eq]; push_cast; ring
    have h1 : ((Ω.filter fun ω ↦ ¬ Good ω).card : ℝ) ≤
        ((pairs.filter fun pair ↦ BadPair b_R pair).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hbad_sub).trans Finset.card_image_le
    have h2 : ((pairs.filter fun pair ↦ BadPair b_R pair).card : ℝ) ≤
        (S : ℝ) * Real.exp (-((h : ℝ) / (p : ℝ))) * (Ω.card : ℝ) := by
      calc ((pairs.filter fun pair ↦ BadPair b_R pair).card : ℝ)
          ≤ Real.exp (-((h : ℝ) / (p : ℝ))) * (pairs.card : ℝ) := hb_R
        _ = Real.exp (-((h : ℝ) / (p : ℝ))) * ((S : ℝ) * (Ω.card : ℝ)) := by rw [hpairs_card]
        _ = (S : ℝ) * Real.exp (-((h : ℝ) / (p : ℝ))) * (Ω.card : ℝ) := by ring
    exact h1.trans h2
  let S_all : Finset (MvPolynomial (σ ⊕ τ) (ZMod p)) :=
    let _ := Classical.decEq (MvPolynomial (σ ⊕ τ) (ZMod p))
    F.image (MvPolynomial.rename Sum.inl) ∪ E_set ∪ extFieldAxioms p R_vars
  have hE_sub_all : E_set ⊆ S_all := fun _ hE ↦ by
    let _ := Classical.decEq (MvPolynomial (σ ⊕ τ) (ZMod p))
    exact Finset.mem_union_left _ (Finset.mem_union_right _ hE)
  let E_list : List (MvPolynomial (σ ⊕ τ) (ZMod p)) := E_set.toList
  let f_E (E : MvPolynomial (σ ⊕ τ) (ZMod p)) :
      MvPolynomial.restrictTotalDegree σ (ZMod p) d :=
    if hE : E ∈ E_set ∧ (pf.refutation.coeff E * E).totalDegree ≤ d then
      ⟨evalRight b (pf.refutation.coeff E * E),
        (MvPolynomial.mem_restrictTotalDegree σ d _).mpr
          ((totalDegree_evalRight_le b _).trans hE.2)⟩
    else 0
  have hsum_one : ∀ ω : Design (ZMod p) F d,
      ω.toLinearMap (E_list.map f_E).sum = 1 := by
    intro ω
    have hlist_sum : (E_list.map f_E).sum.1 = ∑ E ∈ E_set, (f_E E).1 := by
      have h1 : (E_list.map f_E).sum.1 = (E_list.map fun E ↦ (f_E E).1).sum := by
        induction E_list with | nil => rfl | cons _ _ ih => simp [ih]
      rw [h1]
      exact Finset.sum_map_toList E_set fun E ↦ (f_E E).1
    have hE_term : ∀ E ∈ E_set, (f_E E).1 = evalRight b (pf.refutation.coeff E * E) := by
      intro E hE
      have hd_le : (pf.refutation.coeff E * E).totalDegree ≤ d :=
        (pf.refutation.totalDegree_coeff_mul_le (hE_sub_all hE)).trans hdeg
      simp [f_E, hE, hd_le]
    have hval_one : (E_list.map f_E).sum.1 - 1 =
        ∑ q ∈ S_all \ E_set, -(evalRight b (pf.refutation.coeff q * q)) := by
      have h1 := congrArg (evalRight (σ := σ) b) pf.refutation.sum_eq_one
      simp only [map_one, map_sum] at h1
      have hsum_S_all : ∑ q ∈ S_all, evalRight b (pf.refutation.coeff q * q) = 1 := by
        convert h1
      rw [← Finset.sdiff_union_of_subset hE_sub_all,
        Finset.sum_union Finset.sdiff_disjoint] at hsum_S_all
      rw [hlist_sum, Finset.sum_congr rfl hE_term, Finset.sum_neg_distrib,
        sub_eq_iff_eq_add]
      exact (eq_sub_of_add_eq' hsum_S_all).trans (sub_eq_neg_add _ _)
    have hrest_zero : ω.eval (∑ q ∈ S_all \ E_set,
        -(evalRight b (pf.refutation.coeff q * q))) = 0 := by
      have hdeg_each : ∀ q ∈ S_all \ E_set,
          (-(evalRight b (pf.refutation.coeff q * q))).totalDegree ≤ d := fun q hq ↦ by
        rw [MvPolynomial.totalDegree_neg]
        exact (totalDegree_evalRight_le b _).trans
          ((pf.refutation.totalDegree_coeff_mul_le (Finset.mem_sdiff.mp hq).1).trans hdeg)
      rw [ω.eval_sum (S_all \ E_set) _ hdeg_each]
      refine Finset.sum_eq_zero fun q hq ↦ ?_
      obtain ⟨hq_all, hq_notE⟩ := Finset.mem_sdiff.mp hq
      have hq_all' : q ∈ F.image (MvPolynomial.rename Sum.inl) ∪ E_set ∪
          extFieldAxioms p R_vars := by convert hq_all
      rcases Finset.mem_union.mp hq_all' with hFE | hR
      · rcases Finset.mem_union.mp hFE with hF | hE
        · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hF
          have hdeg_q : (evalRight b (pf.refutation.coeff (MvPolynomial.rename Sum.inl f) *
              MvPolynomial.rename Sum.inl f)).totalDegree ≤ d :=
            (totalDegree_evalRight_le b _).trans
              ((pf.refutation.totalDegree_coeff_mul_le hq_all).trans hdeg)
          rw [map_mul, evalRight_rename_inl, mul_comm] at hdeg_q ⊢
          have hzero_term := ω.map_mul_mem' f hf
            (evalRight b (pf.refutation.coeff (MvPolynomial.rename Sum.inl f))) hdeg_q
          rw [Design.toLinearMap_apply] at hzero_term
          have hneg_eq :
              -(f * evalRight b (pf.refutation.coeff (MvPolynomial.rename Sum.inl f))) =
                (-1 : ZMod p) •
                  (f * evalRight b (pf.refutation.coeff (MvPolynomial.rename Sum.inl f))) := by
            simp
          rw [hneg_eq, ω.eval_smul (-1 : ZMod p) hdeg_q, hzero_term, mul_zero]
        · exact False.elim (hq_notE hE)
      · obtain ⟨r, _, rfl⟩ := mem_extFieldAxioms_iff.mp hR
        have hax0 : evalRight (σ := σ) b (fieldAxiom p (Sum.inr r)) = 0 := by
          rw [fieldAxiom_def]
          rw [map_sub, map_pow, evalRight_X_inr, ← map_pow, ZMod.pow_card, sub_self]
        simp [hax0, ω.eval_zero]
    have hdiff_zero : ω.eval ((E_list.map f_E).sum.1 - 1) = 0 := by
      rw [hval_one]; exact hrest_zero
    have h1_le : (1 : MvPolynomial σ (ZMod p)).totalDegree ≤ d := by simp
    have hsum_le : (E_list.map f_E).sum.1.totalDegree ≤ d :=
      (MvPolynomial.mem_restrictTotalDegree σ d _).mp (E_list.map f_E).sum.2
    have hsub_eq : (E_list.map f_E).sum.1 = ((E_list.map f_E).sum.1 - 1) + 1 := by ring
    have heval_add := ω.eval_add (g₁ := (E_list.map f_E).sum.1 - 1) (g₂ := 1)
      ((MvPolynomial.totalDegree_sub _ _).trans (max_le hsum_le h1_le)) h1_le
    rw [← hsub_eq, hdiff_zero, zero_add, ω.eval_one] at heval_add
    rw [Design.toLinearMap_apply]
    exact heval_add
  let T₁ := PolyTree.binarySearchIndex (0 : MvPolynomial (σ ⊕ τ) (ZMod p)) f_E E_list
  have hT₁_height : T₁.HeightLE (Nat.clog 2 S) := by
    have hlen : E_list.length = S := Finset.length_toList _
    simpa [T₁, hlen] using PolyTree.heightLE_binarySearchIndex
      (0 : MvPolynomial (σ ⊕ τ) (ZMod p)) f_E E_list
  let T_star := T₁.bind (unstructuredLeafTree pf b d)
  have hT_star_height : T_star.HeightLE e :=
    (hT₁_height.bind fun E ↦ unstructuredLeafTree_heightLE pf b d E).mono
      (by omega : Nat.clog 2 S + h ≤ e)
  have hT_star_conf : ∀ ω ∈ Ω₀,
      ω.IsConflictPair (T_star.eval ω.toLinearMap).1 (T_star.eval ω.toLinearMap).2 := by
    intro ω hω₀
    obtain ⟨_, hgood_ω⟩ := Finset.mem_filter.mp hω₀
    rw [PolyTree.eval_bind]
    have hne1 : ω.toLinearMap (E_list.map f_E).sum ≠ 0 := by rw [hsum_one ω]; exact one_ne_zero
    obtain ⟨hE₀_list, hE₀_ne⟩ := PolyTree.binarySearchIndex_spec
      (0 : MvPolynomial (σ ⊕ τ) (ZMod p)) f_E E_list ω.toLinearMap hne1
    set E₀ := T₁.eval ω.toLinearMap
    change E₀ ∈ E_list at hE₀_list
    change ω.toLinearMap (f_E E₀) ≠ 0 at hE₀_ne
    have hE₀_mem : E₀ ∈ E_set := Finset.mem_toList.mp hE₀_list
    have hdeg_E₀ : (pf.refutation.coeff E₀ * E₀).totalDegree ≤ d :=
      (pf.refutation.totalDegree_coeff_mul_le (hE_sub_all hE₀_mem)).trans hdeg
    have hE₀_cond : E₀ ∈ E_set ∧ (pf.refutation.coeff E₀ * E₀).totalDegree ≤ d :=
      ⟨hE₀_mem, hdeg_E₀⟩
    have hval_E₀ : ω.eval (evalRight b (pf.refutation.coeff E₀ * E₀)) ≠ 0 := by
      simpa [f_E, hE₀_cond, Design.toLinearMap_apply] using hE₀_ne
    exact unstructuredLeafTree_conflict pf b d E₀ hE₀_cond ω hval_E₀ (hgood_ω E₀ hE₀_mem)
  obtain ⟨hΩ_ne, hps_tree⟩ := isPseudoSolution_iff.mp hps
  have hΩ_pos : (0 : ℝ) < (Ω.card : ℝ) := Nat.cast_pos.mpr hΩ_ne.card_pos
  have hgood_ps := hps_tree T_star hT_star_height
  have hdisj_f : Disjoint Ω₀
      (Ω.filter fun ω ↦ ¬ ω.IsConflictPair (T_star.eval ω.toLinearMap).1
        (T_star.eval ω.toLinearMap).2) := by
    rw [Finset.disjoint_left]
    intro ω hω₀ hω_nc
    exact (Finset.mem_filter.mp hω_nc).2 (hT_star_conf ω hω₀)
  have hunion_sub : Ω₀ ∪ (Ω.filter fun ω ↦ ¬ ω.IsConflictPair
      (T_star.eval ω.toLinearMap).1 (T_star.eval ω.toLinearMap).2) ⊆ Ω :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hsum_parts : (Ω₀.card : ℝ) +
      ((Ω.filter fun ω ↦ ¬ ω.IsConflictPair (T_star.eval ω.toLinearMap).1
        (T_star.eval ω.toLinearMap).2).card : ℝ) ≤ (Ω.card : ℝ) := by
    exact_mod_cast (Finset.card_union_of_disjoint hdisj_f).symm.trans_le
      (Finset.card_le_card hunion_sub)
  have hstrict : (S : ℝ) * Real.exp (-((h : ℝ) / (p : ℝ))) * (Ω.card : ℝ) <
      γ * (Ω.card : ℝ) := mul_lt_mul_of_pos_right hγ hΩ_pos
  have hgood_ps' : γ * (Ω.card : ℝ) ≤
      ((Ω.filter fun ω ↦ ¬ ω.IsConflictPair (T_star.eval ω.toLinearMap).1
        (T_star.eval ω.toLinearMap).2).card : ℝ) := by
    convert hgood_ps
  have h1_lt : ((Ω.filter fun ω ↦ ¬ Good ω).card : ℝ) <
      ((Ω.filter fun ω ↦ ¬ ω.IsConflictPair (T_star.eval ω.toLinearMap).1
        (T_star.eval ω.toLinearMap).2).card : ℝ) := by
    linarith [hbad_card, hstrict, hgood_ps']
  have h2_le : ((Ω.filter fun ω ↦ ¬ ω.IsConflictPair (T_star.eval ω.toLinearMap).1
        (T_star.eval ω.toLinearMap).2).card : ℝ) ≤
      ((Ω.filter fun ω ↦ ¬ Good ω).card : ℝ) := by
    have hle : Ω₀.card + (Ω.filter fun ω ↦ ¬ ω.IsConflictPair (T_star.eval ω.toLinearMap).1
        (T_star.eval ω.toLinearMap).2).card ≤ Ω.card := by
      exact_mod_cast hsum_parts
    have heq : Ω₀.card + (Ω.filter fun ω ↦ ¬ Good ω).card = Ω.card := by
      rw [← Finset.card_filter_add_card_filter_not Good (s := Ω)]
    exact_mod_cast (show (Ω.filter fun ω ↦ ¬ ω.IsConflictPair (T_star.eval ω.toLinearMap).1
        (T_star.eval ω.toLinearMap).2).card ≤ (Ω.filter fun ω ↦ ¬ Good ω).card by omega)
  exact absurd h1_lt (not_lt.mpr h2_le)

/-- Minimal-accuracy corollary of Theorem `\label{15.1.23a}` for `UENS`: if $2 S^2 \le e^{h/p}$
(so $S e^{-h/p} \le 1/(2S) < S^{-1}$ when $S \ge 1$), then $\mathcal{F}$ has no
$(d, h + \lceil \log_2 S \rceil, S^{-1})$-pseudo-solution over $\mathbb{F}_p$. -/
theorem no_pseudoSolution_of_uens_minimal_accuracy {p d e : ℕ} [Fact p.Prime] {σ τ : Type*}
    {F : Finset (MvPolynomial σ (ZMod p))} (pf : UENSRefutation p τ F)
    (hdeg : pf.degree ≤ d)
    (he : pf.accuracy + Nat.clog 2 pf.extCard ≤ e)
    (hacc : 2 * (pf.extCard : ℝ) ^ 2 ≤ Real.exp ((pf.accuracy : ℝ) / (p : ℝ)))
    {Ω : Finset (Design (ZMod p) F d)}
    (hps : IsPseudoSolution F d e ((pf.extCard : ℝ)⁻¹) Ω) :
    False := by
  by_cases hS_pos : 1 ≤ pf.extCard
  · have hS_posR : (0 : ℝ) < (pf.extCard : ℝ) := Nat.cast_pos.mpr hS_pos
    have hexp_pos : 0 < Real.exp ((pf.accuracy : ℝ) / (p : ℝ)) := Real.exp_pos _
    have hγ :
        (pf.extCard : ℝ) * Real.exp (-((pf.accuracy : ℝ) / (p : ℝ))) < (pf.extCard : ℝ)⁻¹ := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ hexp_pos, inv_mul_eq_div,
        lt_div_iff₀ hS_posR]
      nlinarith [sq_pos_of_pos hS_posR]
    exact no_pseudoSolution_of_uens pf hdeg he hγ hps
  · let _ := Classical.decEq (MvPolynomial (σ ⊕ τ) (ZMod p))
    have hcard0 : (pf.extPolys.map UnstructuredExtPoly.poly).toFinset.card = 0 :=
      Nat.eq_zero_of_not_pos hS_pos
    have hE0 : (pf.extPolys.map UnstructuredExtPoly.poly).toFinset = ∅ :=
      Finset.card_eq_zero.mp hcard0
    obtain ⟨ω, _⟩ := (isPseudoSolution_iff.mp hps).1
    exact false_of_nsRefutation_empty_ext hE0 pf.refutation hdeg ω

end LowerBoundsAndErrata

end Papers.arxiv_2301_10617
