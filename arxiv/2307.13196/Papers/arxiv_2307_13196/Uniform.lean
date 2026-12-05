module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barbara Maenhaut, Jeremy Mitchell, Anna
   Puskás, "An Infinite Family of Connected 1-Factorisations of Complete 3-Uniform Hypergraphs",
   arXiv:2307.13196, https://arxiv.org/abs/2307.13196, DOI: https://doi.org/10.37236/12283.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.PairOverlap
public import Papers.arxiv_2307_13196.Defs

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Uniform 1-Factorisations in the Chen–Lu Family `ℱ_q` (Section 4 and Theorem 1.2)

This module formalizes Section 4 and Theorem 1.2 of Barbara Maenhaut,
Jeremy Mitchell, and Anna Puskás, *An Infinite Family of Connected 1-Factorisations of Complete
3-Uniform Hypergraphs* (`arXiv:2307.13196`), under standard Lean axioms.

## Main declarations

- **Pair-overlap characterization and solution tables (§4)**:
  `pairOverlapNum_chenLuFactor_one_zero`,
  `filter_chenLuF_eq_chenLuM_of_beta_zero_of_alpha_neg_one`,
  `filter_chenLuF_eq_chenLuM_of_beta_zero`, `filter_chenLuF_eq_chenLuM_of_add_eq_one`,
  `chenLuF_smul_eq_chenLuM_smul_iff`,
  `filter_chenLuF_inv_eq_chenLuM_of_beta_one_of_alpha_one`,
  `filter_chenLuF_inv_eq_chenLuM_of_beta_one`, `filter_chenLuF_inv_eq_chenLuM_of_add_eq_zero`,
  `chenLuF_inv_smul_eq_chenLuM_smul_iff`.
- **Odd-characteristic non-uniformity (Lemmas 4.1–4.2)**:
  `not_isUniformOneFactorization_of_prime_gt_five`, `not_isUniformOneFactorization_of_five_pow`.
- **Characteristic-`2` trace and non-uniformity (Lemmas 4.3–4.6, Corollary 4.7)**:
  `charTwoTrace`, `charTwoTrace_def`, `charTwoTrace_zero`, `charTwoTrace_add`,
  `pow_two_pow_eq_self`, `charTwoTrace_sq`, `charTwoTrace_mem_zero_one`,
  `exists_sq_add_self_iff_charTwoTrace_eq_zero`, `card_roots_quadratic_charTwo`,
  `charTwoTrace_one_of_odd`, `not_isUniformOneFactorization_of_exists_trace_zero`,
  `charTwoTrace_add_inv_eq_one_of_forall_ne_zero`, `exists_charTwoTrace_add_inv_ne_one`,
  `not_isUniformOneFactorization_of_two_pow_gt_three`.
- **Uniform-connected base cases (`q = 2, 5, 8`) and Theorem 1.2**:
  `isUniformConnectedOneFactorization_of_card_eq_two`,
  `isUniformConnectedOneFactorization_of_card_eq_five`,
  `isUniformConnectedOneFactorization_of_card_eq_eight`,
  `isUniformOneFactorization_chenLuFactorization_iff`, `theorem_secondmain`.
-/

public section

namespace Papers.arxiv_2307_13196

open Finset Function OnePoint TauCeti.UniformHypergraph
open scoped Papers.arxiv_2307_13196 TauCeti.UniformHypergraph

/-! ### Private arithmetic, polynomial, and finite-field helpers -/

private lemma card_onePoint_eq (X : Type*) [Fintype X] :
    Fintype.card (OnePoint X) = Fintype.card X + 1 := Fintype.card_option

private lemma charP_of_card_eq_prime_pow {F : Type*} [Field F] [Fintype F]
    {p ℓ : ℕ} (hp : p.Prime) (hcard : Fintype.card F = p ^ ℓ) : CharP F p := by
  obtain ⟨q, hchar, n, hq, hcard'⟩ := FiniteField.card' F
  have hdvd : q ∣ p ^ ℓ := (hcard'.symm.trans hcard) ▸ dvd_pow_self q (Nat.ne_of_gt n.pos)
  have hpeq : q = p := ((hp.dvd_iff_eq hq.ne_one).mp (hq.dvd_of_dvd_pow hdvd)).symm
  exact hpeq ▸ hchar

private lemma card_filter_onePoint_of_affine {F : Type*} [Fintype F]
    {P : OnePoint F → Prop} [DecidablePred P] {Q : F → Prop} [DecidablePred Q]
    (h : ∀ x : OnePoint F, P x ↔ ∃ t : F, x = (t : OnePoint F) ∧ Q t) :
    #(Finset.univ.filter P) = #(Finset.univ.filter Q) := by
  symm
  refine Finset.card_bij (fun t _ ↦ (t : OnePoint F))
    (fun t ht ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (h _).mpr ⟨t, rfl, (Finset.mem_filter.mp ht).2⟩⟩)
    (fun _ _ _ _ hEq ↦ OnePoint.coe_injective hEq) fun x hx ↦ ?_
  rcases (h x).mp (Finset.mem_filter.mp hx).2 with ⟨t, rfl, ht⟩
  exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩, rfl⟩

private lemma coeff_finset_sum_poly {R ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (k : ℕ) : (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]

private lemma eval_finset_sum_poly {R ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (x : R) : (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Polynomial.eval_add, ih, Finset.sum_insert ha]

private lemma card_roots_quadratic_of_char_ne_two {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (h2 : (2 : F) ≠ 0) {a b c : F} (ha : a ≠ 0) (hd : b ^ 2 - 4 * a * c ≠ 0) :
    #(Finset.univ.filter fun t : F ↦ a * t ^ 2 + b * t + c = 0) =
      if IsSquare (b ^ 2 - 4 * a * c) then 2 else 0 := by
  have h2a : 2 * a ≠ 0 := mul_ne_zero h2 ha
  have h4a : 4 * a ≠ 0 :=
    mul_ne_zero (by rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2) ha
  have hsq_iff : ∀ t : F, a * t ^ 2 + b * t + c = 0 ↔
      (2 * a * t + b) ^ 2 = b ^ 2 - 4 * a * c := fun t ↦ by
    have hid :
        (2 * a * t + b) ^ 2 - (b ^ 2 - 4 * a * c) = 4 * a * (a * t ^ 2 + b * t + c) := by
      ring
    exact ⟨fun ht ↦ sub_eq_zero.mp (by rw [hid, ht, mul_zero]),
      fun ht ↦ (mul_eq_zero.mp (by rw [← hid, ht, sub_self])).resolve_left h4a⟩
  split_ifs with hsq
  · rcases hsq with ⟨s, hs⟩
    have hs2 : s ^ 2 = b ^ 2 - 4 * a * c := by rw [sq, ← hs]
    have hsn : s ≠ -s := fun h ↦ by
      have hs0 : s ≠ 0 := fun h0 ↦ hd (by rw [← hs2, h0, zero_pow (by decide)])
      exact hs0 ((mul_eq_zero.mp (by linear_combination h : 2 * s = 0)).resolve_left h2)
    have hset : Finset.univ.filter (fun t : F ↦ a * t ^ 2 + b * t + c = 0) =
        {(-b + s) / (2 * a), (-b - s) / (2 * a)} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      rw [hsq_iff, ← hs2, sq_eq_sq_iff_eq_or_eq_neg]
      constructor
      · rintro (h | h)
        · left; field_simp [h2a]; linear_combination h
        · right; field_simp [h2a]; linear_combination h
      · rintro (rfl | rfl)
        · left; field_simp [h2a]; ring
        · right; field_simp [h2a]; ring
    have hne : (-b + s) / (2 * a) ≠ (-b - s) / (2 * a) := fun h ↦ hsn <| by
      have hmul := congrArg (· * (2 * a)) h
      simp only [div_mul_cancel₀ _ h2a] at hmul; linear_combination hmul
    rw [hset, Finset.card_pair hne]
  · convert Finset.card_empty
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    exact fun ht ↦ hsq ⟨2 * a * t + b, by rw [← sq, (hsq_iff t).mp ht]⟩

/-! ### 1. Pair-overlap formula and solution tables (§4) -/

section PairOverlapTables

variable {F : Type*} [Field F] [DecidableEq F]

/-- **Pair-overlap characterization for `ℱ_q` (§4)**: the pair overlap number between `F_{1,0}`
and `F_{α,β}` equals the number of solutions in `OnePoint F` to `f(x) = m_{α,β}(x)` plus the
number of solutions in `OnePoint F` to `f⁻¹(x) = m_{α,β}(x)`. -/
theorem pairOverlapNum_chenLuFactor_one_zero [Fintype F] (hq : Fintype.card F % 3 = 2)
    (α : Fˣ) (β : F) :
    TauCeti.UniformHypergraph.pairOverlapNum (chenLuFactor hq 1 0) (chenLuFactor hq α β) =
      #(Finset.univ.filter fun x : OnePoint F ↦ chenLuF F • x = chenLuM α β • x) +
        #(Finset.univ.filter fun x : OnePoint F ↦ (chenLuF F)⁻¹ • x = chenLuM α β • x) := by
  have hquad := sq_sub_add_one_ne_zero_of_card_mod_three_eq_two hq
  set S₁ : Finset (OnePoint F) :=
    Finset.univ.filter fun x : OnePoint F ↦ chenLuF F • x = chenLuM α β • x
  set S₂ : Finset (OnePoint F) :=
    Finset.univ.filter fun x : OnePoint F ↦ (chenLuF F)⁻¹ • x = chenLuM α β • x
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
    have hEq : chenLuF F • x = (chenLuF F)⁻¹ • x :=
      (Finset.mem_filter.mp hx₁).2.trans (Finset.mem_filter.mp hx₂).2.symm
    have h' := congrArg (chenLuF F • ·) hEq
    rw [← mul_smul, ← sq, chenLuF_sq, smul_inv_smul] at h'
    exact chenLuF_smul_ne_self hquad x (inv_smul_eq_iff.mp h').symm
  rw [← Finset.card_union_of_disjoint hdisj, pairOverlapNum_def]
  symm
  refine Finset.card_bij (fun x _ ↦ ({x, chenLuM α β • x} : Finset (OnePoint F))) ?_ ?_ ?_
  · intro x hx
    have hmx : chenLuM α β • x ≠ x := chenLuM_smul_ne_self hquad α β x
    refine mem_repeatedPairs_iff.mpr ⟨Finset.card_pair hmx.symm, ?_,
      ⟨chenLuOrbit α β x, chenLuOrbit_mem_edges_chenLuFactor hq α β x, fun z hz ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with hz | hz
        · rw [hz]; exact mem_chenLuOrbit_self α β x
        · rw [hz]; exact mem_chenLuOrbit_iff.mpr (Or.inr (Or.inl rfl))⟩⟩
    refine ⟨chenLuOrbit 1 0 x, chenLuOrbit_mem_edges_chenLuFactor hq 1 0 x, fun z hz ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with hz | hz
    · rw [hz]; exact mem_chenLuOrbit_self 1 0 x
    · rw [hz]
      rcases Finset.mem_union.mp hx with hx₁ | hx₂
      · rw [← (Finset.mem_filter.mp hx₁).2]
        exact mem_chenLuOrbit_iff.mpr (Or.inr (Or.inl (by simp)))
      · rw [← (Finset.mem_filter.mp hx₂).2]
        exact mem_chenLuOrbit_iff.mpr (Or.inr (Or.inr (by simp)))
  · intro x _ y _ hEq
    have hy_mem : y ∈ ({x, chenLuM α β • x} : Finset (OnePoint F)) :=
      hEq ▸ Finset.mem_insert_self y _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy_mem
    rcases hy_mem with rfl | rfl
    · rfl
    · exfalso
      have hmy : chenLuM α β • (chenLuM α β • x) ∈ ({x, chenLuM α β • x} : Finset (OnePoint F)) :=
        hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      rw [← mul_smul, ← sq, chenLuM_sq] at hmy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmy
      rcases hmy with h1 | h2
      · exact chenLuM_smul_ne_self hquad α β x (inv_smul_eq_iff.mp h1).symm
      · have h' := congrArg (chenLuM α β • ·) h2
        rw [smul_inv_smul, ← mul_smul, ← sq, chenLuM_sq] at h'
        exact chenLuM_smul_ne_self hquad α β x (inv_smul_eq_iff.mp h'.symm).symm
  · intro B hB
    rcases mem_repeatedPairs_iff.mp hB with ⟨hcard, ⟨e₁, he₁, hB₁⟩, ⟨e₂, he₂, hB₂⟩⟩
    rcases Finset.card_eq_two.mp hcard with ⟨u, v, huv, rfl⟩
    rcases mem_edges_chenLuFactor_iff.mp he₂ with ⟨z₂, rfl⟩
    have hv_orb : v ∈ chenLuOrbit α β u :=
      chenLuOrbit_eq_of_mem (hB₂ (Finset.mem_insert_self u {v})) ▸
        hB₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
    have hex : ∃ x : OnePoint F, ({u, v} : Finset (OnePoint F)) = {x, chenLuM α β • x} := by
      rcases mem_chenLuOrbit_iff.mp hv_orb with rfl | rfl | rfl
      · exact absurd rfl huv
      · exact ⟨u, rfl⟩
      · exact ⟨(chenLuM α β)⁻¹ • u, by rw [smul_inv_smul, Finset.pair_comm]⟩
    rcases hex with ⟨x, hB_eq⟩
    refine ⟨x, Finset.mem_union.mpr ?_, hB_eq.symm⟩
    rcases mem_edges_chenLuFactor_iff.mp he₁ with ⟨z₁, rfl⟩
    have hmx_orb : chenLuM α β • x ∈ chenLuOrbit 1 0 x :=
      chenLuOrbit_eq_of_mem (hB₁ (hB_eq ▸ Finset.mem_insert_self x _)) ▸
        hB₁ (hB_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    rcases mem_chenLuOrbit_iff.mp hmx_orb with h | h | h
    · exact absurd h (chenLuM_smul_ne_self hquad α β x)
    · rw [chenLuM_one_zero] at h
      exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.symm⟩)
    · rw [chenLuM_one_zero] at h
      exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.symm⟩)

private lemma chenLuF_smul_coe_eq_chenLuM_smul_coe_iff {α : Fˣ} {β t : F}
    (ht1 : t ≠ 1) (htab : t ≠ (α : F) + β) :
    chenLuF F • (t : OnePoint F) = chenLuM α β • (t : OnePoint F) ↔
      β * t ^ 2 - ((α : F) ^ 2 + (α : F) * β + β ^ 2 + β - 1) * t +
        ((α : F) ^ 2 + (α : F) * β + β ^ 2 - (α : F) - β) = 0 := by
  rw [chenLuF_smul_coe ht1, chenLuM_smul_coe α β htab, OnePoint.coe_eq_coe]
  have h1t : (1 : F) - t ≠ 0 := sub_ne_zero.mpr ht1.symm
  have hab : (α : F) + β - t ≠ 0 := sub_ne_zero.mpr htab.symm
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmul := congrArg (· * ((1 - t) * ((α : F) + β - t))) h
    have hEq : (α : F) + β - t =
        β * (1 - t) * ((α : F) + β - t) + (α : F) ^ 2 * (1 - t) := by
      field_simp [h1t, hab] at hmul; linear_combination hmul
    linear_combination -hEq
  · field_simp [h1t, hab]; linear_combination -h

private lemma chenLuF_smul_coe_iff_of_add_ne_one {α : Fˣ} {β : F}
    (hab : (α : F) + β ≠ 1) (t : F) :
    chenLuF F • (t : OnePoint F) = chenLuM α β • (t : OnePoint F) ↔
      β * t ^ 2 - ((α : F) ^ 2 + (α : F) * β + β ^ 2 + β - 1) * t +
        ((α : F) ^ 2 + (α : F) * β + β ^ 2 - (α : F) - β) = 0 := by
  by_cases ht1 : t = 1
  · subst ht1
    refine ⟨fun hEq ↦ ?_, fun hq ↦ absurd (by linear_combination -hq : (α : F) + β = 1) hab⟩
    rw [chenLuF_smul_one] at hEq
    have h1 := MulAction.injective (chenLuM α β) (hEq.symm.trans (chenLuM_smul_add α β).symm)
    exact absurd (OnePoint.coe_injective h1).symm hab
  · by_cases htab : t = (α : F) + β
    · subst htab
      refine ⟨fun hEq ↦ ?_, fun hq ↦ ?_⟩
      · rw [chenLuM_smul_add] at hEq
        have h1 := MulAction.injective (chenLuF F) (hEq.trans chenLuF_smul_one.symm)
        exact absurd (OnePoint.coe_injective h1) hab
      · have hfac : (α : F) ^ 2 * (1 - ((α : F) + β)) = 0 := by linear_combination hq
        have h10 := (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 α.ne_zero)
        exact absurd (by linear_combination -h10 : (α : F) + β = 1) hab
    · exact chenLuF_smul_coe_eq_chenLuM_smul_coe_iff ht1 htab

private lemma chenLuF_inv_smul_coe_eq_chenLuM_smul_coe_iff {α : Fˣ} {β t : F}
    (ht0 : t ≠ 0) (htab : t ≠ (α : F) + β) :
    (chenLuF F)⁻¹ • (t : OnePoint F) = chenLuM α β • (t : OnePoint F) ↔
      (1 - β) * t ^ 2 + ((α : F) ^ 2 + (α : F) * β + β ^ 2 - (α : F) - β - 1) * t +
        ((α : F) + β) = 0 := by
  rw [chenLuF_inv_smul_coe ht0, chenLuM_smul_coe α β htab, OnePoint.coe_eq_coe]
  have hab : (α : F) + β - t ≠ 0 := sub_ne_zero.mpr htab.symm
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmul := congrArg (· * (t * ((α : F) + β - t))) h
    have hEq : (t - 1) * ((α : F) + β - t) = β * t * ((α : F) + β - t) + (α : F) ^ 2 * t := by
      field_simp [ht0, hab] at hmul; linear_combination hmul
    linear_combination -hEq
  · field_simp [ht0, hab]; linear_combination -h

private lemma chenLuF_inv_smul_coe_iff_of_add_ne_zero {α : Fˣ} {β : F}
    (hab : (α : F) + β ≠ 0) (t : F) :
    (chenLuF F)⁻¹ • (t : OnePoint F) = chenLuM α β • (t : OnePoint F) ↔
      (1 - β) * t ^ 2 + ((α : F) ^ 2 + (α : F) * β + β ^ 2 - (α : F) - β - 1) * t +
        ((α : F) + β) = 0 := by
  by_cases ht0 : t = 0
  · subst ht0
    refine ⟨fun hEq ↦ ?_, fun hq ↦ absurd (by linear_combination hq : (α : F) + β = 0) hab⟩
    rw [chenLuF_inv_smul_zero] at hEq
    have h0 := MulAction.injective (chenLuM α β) (hEq.symm.trans (chenLuM_smul_add α β).symm)
    exact absurd (OnePoint.coe_injective h0).symm hab
  · by_cases htab : t = (α : F) + β
    · subst htab
      refine ⟨fun hEq ↦ ?_, fun hq ↦ ?_⟩
      · rw [chenLuM_smul_add] at hEq
        have h0 := MulAction.injective (chenLuF F)⁻¹ (hEq.trans chenLuF_inv_smul_zero.symm)
        exact absurd (OnePoint.coe_injective h0) hab
      · have hfac : (α : F) ^ 2 * ((α : F) + β) = 0 := by linear_combination hq
        exact absurd ((mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 α.ne_zero)) hab
    · exact chenLuF_inv_smul_coe_eq_chenLuM_smul_coe_iff ht0 htab

/-- **Table 1, Row 1 (`f(x) = m_{α,β}(x)`, `β = 0`, `α = -1 ≠ 1`)**: the unique solution in
`OnePoint F` is `∞`. -/
theorem filter_chenLuF_eq_chenLuM_of_beta_zero_of_alpha_neg_one [Fintype F] {α : Fˣ} {β : F}
    (hβ : β = 0) (hα : (α : F) = -1) (hα1 : (α : F) ≠ 1) :
    Finset.univ.filter (fun x : OnePoint F ↦ chenLuF F • x = chenLuM α β • x) = {∞} := by
  subst hβ
  have h2 : (2 : F) ≠ 0 := fun h ↦ hα1 (by linear_combination hα - h)
  ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  induction x using OnePoint.rec with
  | infty => simp
  | coe t =>
    rw [chenLuF_smul_coe_iff_of_add_ne_one (by simpa using hα1), hα]
    simp only [OnePoint.coe_ne_infty, iff_false]
    exact fun hq ↦ h2 (by linear_combination hq)

/-- **Table 1, Row 2 (`f(x) = m_{α,β}(x)`, `β = 0`, `α ≠ ±1`)**: the solution set in `OnePoint F`
is `{∞, α / (1 + α)}`. -/
theorem filter_chenLuF_eq_chenLuM_of_beta_zero [Fintype F] {α : Fˣ} {β : F}
    (hβ : β = 0) (hαn1 : (α : F) ≠ -1) (hα1 : (α : F) ≠ 1) :
    Finset.univ.filter (fun x : OnePoint F ↦ chenLuF F • x = chenLuM α β • x) =
      {∞, (((α : F) / (1 + (α : F)) : F) : OnePoint F)} := by
  subst hβ
  have h1a : 1 + (α : F) ≠ 0 := fun h ↦ hαn1 (by linear_combination h)
  have ha1 : (α : F) - 1 ≠ 0 := sub_ne_zero.mpr hα1
  ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  induction x using OnePoint.rec with
  | infty => simp
  | coe t =>
    simp only [OnePoint.coe_ne_infty, false_or, OnePoint.coe_eq_coe]
    rw [chenLuF_smul_coe_iff_of_add_ne_one (by simpa using hα1)]
    have hfac : (0 : F) * t ^ 2 - ((α : F) ^ 2 + (α : F) * 0 + 0 ^ 2 + 0 - 1) * t +
        ((α : F) ^ 2 + (α : F) * 0 + 0 ^ 2 - (α : F) - 0) =
        -((α : F) - 1) * ((1 + (α : F)) * t - (α : F)) := by ring
    rw [hfac, mul_eq_zero, neg_eq_zero]
    simp only [ha1, false_or, sub_eq_zero]
    exact ⟨fun h ↦ eq_div_of_mul_eq h1a (by linear_combination h),
      fun h ↦ by rw [h, mul_div_cancel₀ _ h1a]⟩

/-- **Table 1, Row 3 (`f(x) = m_{α,β}(x)`, `β ≠ 0`, `α + β = 1`)**: the solution set in
`OnePoint F` is `{1, -α}`. -/
theorem filter_chenLuF_eq_chenLuM_of_add_eq_one [Fintype F] {α : Fˣ} {β : F}
    (hβ : β ≠ 0) (hab : (α : F) + β = 1) :
    Finset.univ.filter (fun x : OnePoint F ↦ chenLuF F • x = chenLuM α β • x) =
      {((1 : F) : OnePoint F), ((-(α : F) : F) : OnePoint F)} := by
  ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  induction x using OnePoint.rec with
  | infty => simp [hβ.symm]
  | coe t =>
    simp only [OnePoint.coe_eq_coe]
    by_cases ht1 : t = 1
    · subst ht1; simp only [true_or, iff_true]; rw [chenLuF_smul_one, ← hab, chenLuM_smul_add]
    · rw [chenLuF_smul_coe_eq_chenLuM_smul_coe_iff ht1 (by rwa [hab])]
      have hfac : β * t ^ 2 - ((α : F) ^ 2 + (α : F) * β + β ^ 2 + β - 1) * t +
          ((α : F) ^ 2 + (α : F) * β + β ^ 2 - (α : F) - β) =
          -(1 - t) * β * (t + (α : F)) := by
        rw [show β = 1 - (α : F) by linear_combination hab]; ring
      rw [hfac, mul_eq_zero, mul_eq_zero, neg_eq_zero]
      simp only [sub_ne_zero.mpr (Ne.symm ht1), hβ, or_self, false_or, ht1]
      exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

/-- **Table 1, Row 4 (`\eqref{f=m}`, `β ≠ 0`, `α + β ≠ 1`)**: every solution in `OnePoint F` to
`f(x) = m_{α,β}(x)` is affine and satisfies the quadratic equation
`β * t^2 - (α^2 + α*β + β^2 + β - 1) * t + (α^2 + α*β + β^2 - α - β) = 0`. -/
theorem chenLuF_smul_eq_chenLuM_smul_iff {α : Fˣ} {β : F}
    (hβ : β ≠ 0) (hab : (α : F) + β ≠ 1) (x : OnePoint F) :
    chenLuF F • x = chenLuM α β • x ↔
      ∃ t : F, x = (t : OnePoint F) ∧
        β * t ^ 2 - ((α : F) ^ 2 + (α : F) * β + β ^ 2 + β - 1) * t +
          ((α : F) ^ 2 + (α : F) * β + β ^ 2 - (α : F) - β) = 0 := by
  induction x using OnePoint.rec with
  | infty => simp [hβ.symm]
  | coe t =>
    simp only [OnePoint.coe_eq_coe, exists_eq_left']
    exact chenLuF_smul_coe_iff_of_add_ne_one hab t

/-- **Table 2, Row 1 (`f⁻¹(x) = m_{α,β}(x)`, `β = 1`, `α = 1 ≠ -1`)**: the unique solution in
`OnePoint F` is `∞`. -/
theorem filter_chenLuF_inv_eq_chenLuM_of_beta_one_of_alpha_one [Fintype F] {α : Fˣ} {β : F}
    (hβ : β = 1) (hα : (α : F) = 1) (hαn1 : (α : F) ≠ -1) :
    Finset.univ.filter (fun x : OnePoint F ↦ (chenLuF F)⁻¹ • x = chenLuM α β • x) = {∞} := by
  subst hβ
  have h2 : (2 : F) ≠ 0 := fun h ↦ hαn1 (by linear_combination hα + h)
  ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  induction x using OnePoint.rec with
  | infty => simp
  | coe t =>
    rw [chenLuF_inv_smul_coe_iff_of_add_ne_zero (fun h ↦ hαn1 (by linear_combination h)), hα]
    simp only [OnePoint.coe_ne_infty, iff_false]
    exact fun hq ↦ h2 (by linear_combination hq)

/-- **Table 2, Row 2 (`f⁻¹(x) = m_{α,β}(x)`, `β = 1`, `α ≠ ±1`)**: the solution set in
`OnePoint F` is `{∞, (1 - α)⁻¹}`. -/
theorem filter_chenLuF_inv_eq_chenLuM_of_beta_one [Fintype F] {α : Fˣ} {β : F}
    (hβ : β = 1) (hαn1 : (α : F) ≠ -1) (hα1 : (α : F) ≠ 1) :
    Finset.univ.filter (fun x : OnePoint F ↦ (chenLuF F)⁻¹ • x = chenLuM α β • x) =
      {∞, (((1 - (α : F))⁻¹ : F) : OnePoint F)} := by
  subst hβ
  have ha1 : (α : F) + 1 ≠ 0 := fun h ↦ hαn1 (by linear_combination h)
  have h1a : 1 - (α : F) ≠ 0 := sub_ne_zero.mpr hα1.symm
  ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  induction x using OnePoint.rec with
  | infty => simp
  | coe t =>
    simp only [OnePoint.coe_ne_infty, false_or, OnePoint.coe_eq_coe]
    rw [chenLuF_inv_smul_coe_iff_of_add_ne_zero ha1]
    have hfac : (1 - (1 : F)) * t ^ 2 +
        ((α : F) ^ 2 + (α : F) * 1 + 1 ^ 2 - (α : F) - 1 - 1) * t + ((α : F) + 1) =
        ((α : F) + 1) * (1 - (1 - (α : F)) * t) := by ring
    rw [hfac, mul_eq_zero]; simp only [ha1, false_or, sub_eq_zero]
    exact ⟨fun h ↦ eq_inv_of_mul_eq_one_right (by linear_combination -h),
      fun h ↦ by rw [h, mul_inv_cancel₀ h1a]⟩

/-- **Table 2, Row 3 (`f⁻¹(x) = m_{α,β}(x)`, `β ≠ 1`, `α + β = 0`)**: the solution set in
`OnePoint F` is `{0, 1 - α}`. -/
theorem filter_chenLuF_inv_eq_chenLuM_of_add_eq_zero [Fintype F] {α : Fˣ} {β : F}
    (hβ : β ≠ 1) (hab : (α : F) + β = 0) :
    Finset.univ.filter (fun x : OnePoint F ↦ (chenLuF F)⁻¹ • x = chenLuM α β • x) =
      {((0 : F) : OnePoint F), ((1 - (α : F) : F) : OnePoint F)} := by
  ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  induction x using OnePoint.rec with
  | infty => simp [hβ.symm]
  | coe t =>
    simp only [OnePoint.coe_eq_coe]
    by_cases ht0 : t = 0
    · subst ht0
      simp only [true_or, iff_true]
      rw [chenLuF_inv_smul_zero, ← hab, chenLuM_smul_add]
    · rw [chenLuF_inv_smul_coe_eq_chenLuM_smul_coe_iff ht0 (by rwa [hab])]
      have hfac : (1 - β) * t ^ 2 +
          ((α : F) ^ 2 + (α : F) * β + β ^ 2 - (α : F) - β - 1) * t + ((α : F) + β) =
          (1 - β) * t * (t - (1 - (α : F))) := by
        rw [show β = -(α : F) by linear_combination hab]; ring
      rw [hfac, mul_eq_zero, mul_eq_zero]
      simp only [sub_ne_zero.mpr hβ.symm, ht0, or_self, false_or, sub_eq_zero]

/-- **Table 2, Row 4 (`\eqref{finv=m}`, `β ≠ 1`, `α + β ≠ 0`)**: every solution in `OnePoint F`
to `f⁻¹(x) = m_{α,β}(x)` is affine and satisfies the quadratic equation
`(1 - β) * t^2 + (α^2 + α*β + β^2 - α - β - 1) * t + (α + β) = 0`. -/
theorem chenLuF_inv_smul_eq_chenLuM_smul_iff {α : Fˣ} {β : F}
    (hβ : β ≠ 1) (hab : (α : F) + β ≠ 0) (x : OnePoint F) :
    (chenLuF F)⁻¹ • x = chenLuM α β • x ↔
      ∃ t : F, x = (t : OnePoint F) ∧
        (1 - β) * t ^ 2 + ((α : F) ^ 2 + (α : F) * β + β ^ 2 - (α : F) - β - 1) * t +
          ((α : F) + β) = 0 := by
  induction x using OnePoint.rec with
  | infty => simp [hβ.symm]
  | coe t =>
    simp only [OnePoint.coe_eq_coe, exists_eq_left']
    exact chenLuF_inv_smul_coe_iff_of_add_ne_zero hab t

end PairOverlapTables

/-! ### 2. Odd-characteristic non-uniformity (Lemmas 4.1 and 4.2) -/

section OddCharacteristic

/-- **Lemma 4.1 (`lem:oddnot5powernotU1F`)**: If `q = p ^ ℓ` with `p > 5` prime, `ℓ ≥ 1`, and
`q ≡ 2 (mod 3)`, then `ℱ_q` is not a uniform `1`-factorisation of `K_{q+1}^3`. -/
theorem not_isUniformOneFactorization_of_prime_gt_five {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {p ℓ : ℕ} (hp : p.Prime) (hp5 : 5 < p) (hℓ : 1 ≤ ℓ)
    (hcard : Fintype.card F = p ^ ℓ) (hq : Fintype.card F % 3 = 2) :
    ¬ (complete 3 (OnePoint F)).IsUniformOneFactorization (chenLuFactorization hq) := by
  have : CharP F p := charP_of_card_eq_prime_pow hp hcard
  have h2 : (2 : F) ≠ 0 := fun h ↦ by
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff F p 2).mp (by simpa using h)
    exact absurd (Nat.le_of_dvd (by decide) hdvd) (by omega)
  have h5 : (5 : F) ≠ 0 := fun h ↦ by
    have hdvd : p ∣ 5 := (CharP.cast_eq_zero_iff F p 5).mp (by simpa using h)
    exact absurd (Nat.le_of_dvd (by decide) hdvd) (by omega)
  have hn6 : 6 ≤ Fintype.card (OnePoint F) := by
    have hpow : p ≤ p ^ ℓ := Nat.le_self_pow (by omega) p
    rw [card_onePoint_eq, hcard]; omega
  have hneg1 : ((-1 : Fˣ) : F) ≠ 1 := fun h ↦ by
    simp only [Units.val_neg, Units.val_one] at h; exact h2 (by linear_combination -h)
  have hne : chenLuFactor hq (-1 : Fˣ) 0 ≠ chenLuFactor hq 1 0 := by
    rw [ne_eq, chenLuFactor_eq_one_zero_iff]
    rintro (⟨h1, _⟩ | ⟨_, h01⟩)
    · exact hneg1 (by simpa using congrArg Units.val h1)
    · exact zero_ne_one h01
  have hS1 : #(Finset.univ.filter fun x : OnePoint F ↦
      chenLuF F • x = chenLuM (-1 : Fˣ) 0 • x) = 1 := by
    rw [filter_chenLuF_eq_chenLuM_of_beta_zero_of_alpha_neg_one rfl (by simp) hneg1,
      Finset.card_singleton]
  have hS2 : #(Finset.univ.filter fun x : OnePoint F ↦
      (chenLuF F)⁻¹ • x = chenLuM (-1 : Fˣ) 0 • x) = if IsSquare (5 : F) then 2 else 0 := by
    have haff : ∀ x : OnePoint F, (chenLuF F)⁻¹ • x = chenLuM (-1 : Fˣ) 0 • x ↔
        ∃ t : F, x = (t : OnePoint F) ∧ (1 : F) * t ^ 2 + 1 * t + (-1) = 0 := fun x ↦ by
      rw [chenLuF_inv_smul_eq_chenLuM_smul_iff zero_ne_one (by simp)]
      refine exists_congr fun t ↦ and_congr_right fun _ ↦ ?_
      simp only [Units.val_neg, Units.val_one]
      rw [show (1 - (0 : F)) * t ^ 2 + ((-1) ^ 2 + (-1) * 0 + 0 ^ 2 - (-1) - 0 - 1) * t +
          ((-1) + 0) = 1 * t ^ 2 + 1 * t + (-1) by ring]
    rw [card_filter_onePoint_of_affine haff]
    have hdisc : (1 : F) ^ 2 - 4 * 1 * (-1) = 5 := by ring
    have hq := card_roots_quadratic_of_char_ne_two h2 one_ne_zero (hdisc.symm ▸ h5)
    rwa [hdisc] at hq
  have hov : pairOverlapNum (chenLuFactor hq 1 0) (chenLuFactor hq (-1 : Fˣ) 0) ≠ 2 := by
    rw [pairOverlapNum_chenLuFactor_one_zero, hS1, hS2]; split_ifs <;> omega
  exact not_isUniformOneFactorization_of_pairOverlapNum_ne_two hn6
    (chenLuFactor_mem_chenLuFactorization hq 1 0)
    (chenLuFactor_mem_chenLuFactorization hq (-1 : Fˣ) 0) hne.symm hov

private lemma isSquare_mul_of_not_isSquare_finite {F : Type*} [Field F] [Finite F]
    {a b : F} (ha0 : a ≠ 0) (hb0 : b ≠ 0) (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) :
    IsSquare (a * b) := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hg (Units.mk0 a ha0))
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hg (Units.mk0 b hb0))
  have hodd : ∀ {u : F} {hu : u ≠ 0} {e : ℤ}, g ^ e = Units.mk0 u hu → ¬ IsSquare u → ¬ Even e :=
    fun {u hu _} he hns ⟨k, hk⟩ ↦ hns ⟨((g ^ k : Fˣ) : F), congrArg Units.val
      (show Units.mk0 u hu = g ^ k * g ^ k by rw [← he, hk, _root_.zpow_add])⟩
  obtain ⟨k, hk⟩ : Even (m + n) := by
    rcases Int.even_or_odd m with hm' | ⟨i, hi⟩
    · exact absurd hm' (hodd hm ha)
    · rcases Int.even_or_odd n with hn' | ⟨j, hj⟩
      · exact absurd hn' (hodd hn hb)
      · exact ⟨i + j + 1, by omega⟩
  exact ⟨((g ^ k : Fˣ) : F), congrArg Units.val
    (show Units.mk0 a ha0 * Units.mk0 b hb0 = (g ^ k) * (g ^ k) by
      rw [← hm, ← hn, ← _root_.zpow_add, hk, _root_.zpow_add])⟩

/-- **Lemma 4.2 (`lem:powersof5notU1F`)**: If `q = 5 ^ ℓ` with `ℓ > 1` and `q ≡ 2 (mod 3)`, then
`ℱ_q` is not a uniform `1`-factorisation of `K_{q+1}^3`. -/
theorem not_isUniformOneFactorization_of_five_pow {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {ℓ : ℕ} (hℓ : 1 < ℓ) (hcard : Fintype.card F = 5 ^ ℓ)
    (hq : Fintype.card F % 3 = 2) :
    ¬ (complete 3 (OnePoint F)).IsUniformOneFactorization (chenLuFactorization hq) := by
  have : CharP F 5 := charP_of_card_eq_prime_pow (by decide) hcard
  have h5zero : (5 : F) = 0 := by simpa using CharP.cast_eq_zero F 5
  have h2 : (2 : F) ≠ 0 := fun h ↦ by
    have : 5 ∣ 2 := (CharP.cast_eq_zero_iff F 5 2).mp (by simpa using h); omega
  have h25 : 25 ≤ Fintype.card F :=
    hcard ▸ (Nat.pow_le_pow_right (n := 5) (by decide) hℓ : 5 ^ 2 ≤ 5 ^ ℓ)
  have hn6 : 6 ≤ Fintype.card (OnePoint F) := by rw [card_onePoint_eq]; omega
  have hodd : Odd ℓ := by
    by_contra hnot
    rcases Nat.not_odd_iff_even.mp hnot with ⟨k, hk⟩
    have hmod : 5 ^ ℓ % 3 = 1 := by rw [hk, ← two_mul, pow_mul, Nat.pow_mod]; norm_num
    rw [hcard] at hq; omega
  have hex : ∃ α : F, α ^ 5 ≠ α := by
    let P : Polynomial F := Polynomial.X ^ 5 - Polynomial.X
    have hPne : P ≠ 0 := fun h ↦ by
      have hc := congrArg (fun q : Polynomial F ↦ q.coeff 5) h
      simp [P, Polynomial.coeff_X] at hc
    have hPdeg : P.natDegree ≤ 5 := (Polynomial.natDegree_sub_le _ _).trans
      (max_le (Polynomial.natDegree_X_pow_le 5) (Polynomial.natDegree_X_le.trans (by decide)))
    have hsub : Finset.univ.filter (fun x : F ↦ x ^ 5 = x) ⊆ P.roots.toFinset := fun x hx ↦ by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def]
      simp [P, sub_eq_zero.mpr (Finset.mem_filter.mp hx).2]
    have hle : #(Finset.univ.filter fun x : F ↦ x ^ 5 = x) ≤ 5 :=
      (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans
        ((Polynomial.card_roots' P).trans hPdeg))
    obtain ⟨α, _, hα⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show #(Finset.univ.filter fun x : F ↦ x ^ 5 = x) < #(Finset.univ : Finset F) by
        rw [Finset.card_univ]; omega)
    exact ⟨α, fun h ↦ hα (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
  rcases hex with ⟨α, hα5⟩
  have hne_01n1 : ∀ x : F, x ^ 5 ≠ x → x ≠ 0 ∧ x ≠ 1 ∧ x ≠ -1 := fun x hx ↦
    ⟨fun h ↦ hx (by rw [h]; norm_num), fun h ↦ hx (by rw [h]; norm_num),
      fun h ↦ hx (by rw [h]; norm_num)⟩
  have hov_one_sub : ∀ (x : F), x ^ 5 ≠ x → IsSquare (x ^ 2 + x + 1) →
      ¬ (complete 3 (OnePoint F)).IsUniformOneFactorization (chenLuFactorization hq) := by
    intro x hx5 hsq
    obtain ⟨hx0, hx1, hxn1⟩ := hne_01n1 x hx5
    let u : Fˣ := Units.mk0 x hx0
    have hβ0 : (1 : F) - x ≠ 0 := sub_ne_zero.mpr hx1.symm
    have hβ1 : (1 : F) - x ≠ 1 := fun h ↦ hx0 (by linear_combination -h)
    have hne : chenLuFactor hq u (1 - x) ≠ chenLuFactor hq 1 0 := by
      rw [ne_eq, chenLuFactor_eq_one_zero_iff]
      rintro (⟨_, h0⟩ | ⟨_, h1⟩); exacts [hβ0 h0, hβ1 h1]
    have hS1 : #(Finset.univ.filter fun z : OnePoint F ↦
        chenLuF F • z = chenLuM u (1 - x) • z) = 2 := by
      rw [filter_chenLuF_eq_chenLuM_of_add_eq_one hβ0 (by simp [u])]
      refine Finset.card_pair fun h ↦ hxn1 ?_
      have h' := OnePoint.coe_injective h; simp only [u, Units.val_mk0] at h'
      linear_combination h'
    have hS2 : #(Finset.univ.filter fun z : OnePoint F ↦
        (chenLuF F)⁻¹ • z = chenLuM u (1 - x) • z) = 2 := by
      have haff : ∀ z : OnePoint F, (chenLuF F)⁻¹ • z = chenLuM u (1 - x) • z ↔
          ∃ t : F, z = (t : OnePoint F) ∧ x * t ^ 2 + (x ^ 2 - x - 1) * t + 1 = 0 := fun z ↦ by
        rw [chenLuF_inv_smul_eq_chenLuM_smul_iff hβ1 (by simp [u])]
        refine exists_congr fun t ↦ and_congr_right fun _ ↦ ?_
        rw [show (1 - (1 - x)) * t ^ 2 +
            ((u : F) ^ 2 + (u : F) * (1 - x) + (1 - x) ^ 2 - (u : F) - (1 - x) - 1) * t +
            ((u : F) + (1 - x)) = x * t ^ 2 + (x ^ 2 - x - 1) * t + 1 by
          simp only [u, Units.val_mk0]; ring]
      rw [card_filter_onePoint_of_affine haff]
      have hdisc : (x ^ 2 - x - 1) ^ 2 - 4 * x * 1 = (x + 1) ^ 2 * (x ^ 2 + x + 1) := by
        linear_combination -(x ^ 3 + x ^ 2 + x) * h5zero
      have hqne : x ^ 2 + x + 1 ≠ 0 := by
        simpa [neg_sq, sub_neg_eq_add] using
          sq_sub_add_one_ne_zero_of_card_mod_three_eq_two hq (-x)
      have hdisc_ne : (x ^ 2 - x - 1) ^ 2 - 4 * x * 1 ≠ 0 :=
        hdisc.symm ▸ mul_ne_zero (pow_ne_zero 2 (fun h ↦ hxn1 (by linear_combination h))) hqne
      rw [card_roots_quadratic_of_char_ne_two h2 hx0 hdisc_ne, hdisc]
      simp [(IsSquare.sq (x + 1)).mul hsq]
    exact not_isUniformOneFactorization_of_pairOverlapNum_ne_two hn6
      (chenLuFactor_mem_chenLuFactorization hq 1 0)
      (chenLuFactor_mem_chenLuFactorization hq u (1 - x)) hne.symm
      (by rw [pairOverlapNum_chenLuFactor_one_zero, hS1, hS2]; omega)
  by_cases hsq1 : IsSquare (α ^ 2 - α + 1)
  · obtain ⟨hα0, hα1, hαn1⟩ := hne_01n1 α hα5
    let u : Fˣ := Units.mk0 α hα0
    have hβ0 : -α ≠ 0 := neg_ne_zero.mpr hα0
    have hβ1 : -α ≠ 1 := fun h ↦ hαn1 (by linear_combination -h)
    have hne : chenLuFactor hq u (-α) ≠ chenLuFactor hq 1 0 := by
      rw [ne_eq, chenLuFactor_eq_one_zero_iff]
      rintro (⟨_, h0⟩ | ⟨_, h1⟩); exacts [hβ0 h0, hβ1 h1]
    have hS2 : #(Finset.univ.filter fun z : OnePoint F ↦
        (chenLuF F)⁻¹ • z = chenLuM u (-α) • z) = 2 := by
      rw [filter_chenLuF_inv_eq_chenLuM_of_add_eq_zero hβ1 (by simp [u])]
      refine Finset.card_pair fun h ↦ hα1 ?_
      have h' := OnePoint.coe_injective h; simp only [u, Units.val_mk0] at h'
      exact (sub_eq_zero.mp h'.symm).symm
    have hS1 : #(Finset.univ.filter fun z : OnePoint F ↦
        chenLuF F • z = chenLuM u (-α) • z) = 2 := by
      have haff : ∀ z : OnePoint F, chenLuF F • z = chenLuM u (-α) • z ↔
          ∃ t : F, z = (t : OnePoint F) ∧ α * t ^ 2 + (α ^ 2 - α - 1) * t + (-α ^ 2) = 0 :=
        fun z ↦ by
          rw [chenLuF_smul_eq_chenLuM_smul_iff hβ0 (by simp [u])]
          refine exists_congr fun t ↦ and_congr_right fun _ ↦ ?_
          rw [show (-α) * t ^ 2 - ((u : F) ^ 2 + (u : F) * (-α) + (-α) ^ 2 + (-α) - 1) * t +
              ((u : F) ^ 2 + (u : F) * (-α) + (-α) ^ 2 - (u : F) - (-α)) =
              -(α * t ^ 2 + (α ^ 2 - α - 1) * t + (-α ^ 2)) by simp only [u, Units.val_mk0]; ring,
            neg_eq_zero]
      rw [card_filter_onePoint_of_affine haff]
      have hdisc : (α ^ 2 - α - 1) ^ 2 - 4 * α * (-α ^ 2) = (α - 1) ^ 2 * (α ^ 2 - α + 1) := by
        linear_combination (α ^ 3 - α ^ 2 + α) * h5zero
      have hqne : α ^ 2 - α + 1 ≠ 0 := sq_sub_add_one_ne_zero_of_card_mod_three_eq_two hq α
      have hdisc_ne : (α ^ 2 - α - 1) ^ 2 - 4 * α * (-α ^ 2) ≠ 0 :=
        hdisc.symm ▸ mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hα1)) hqne
      rw [card_roots_quadratic_of_char_ne_two h2 hα0 hdisc_ne, hdisc]
      simp [(IsSquare.sq (α - 1)).mul hsq1]
    exact not_isUniformOneFactorization_of_pairOverlapNum_ne_two hn6
      (chenLuFactor_mem_chenLuFactorization hq 1 0)
      (chenLuFactor_mem_chenLuFactorization hq u (-α)) hne.symm
      (by rw [pairOverlapNum_chenLuFactor_one_zero, hS1, hS2]; omega)
  · by_cases hsq2 : IsSquare (α ^ 2 + α + 1)
    · exact hov_one_sub α hα5 hsq2
    · have hα0 : α ≠ 0 := (hne_01n1 α hα5).1
      have hq1 : α ^ 2 - α + 1 ≠ 0 := sq_sub_add_one_ne_zero_of_card_mod_three_eq_two hq α
      have hq2 : α ^ 2 + α + 1 ≠ 0 := by
        simpa [neg_sq, sub_neg_eq_add] using
          sq_sub_add_one_ne_zero_of_card_mod_three_eq_two hq (-α)
      have hsq3 : IsSquare ((α ^ 2) ^ 2 + α ^ 2 + 1) := by
        rw [show (α ^ 2) ^ 2 + α ^ 2 + 1 = (α ^ 2 - α + 1) * (α ^ 2 + α + 1) by ring]
        exact isSquare_mul_of_not_isSquare_finite hq1 hq2 hsq1 hsq2
      have hα2_5 : (α ^ 2) ^ 5 ≠ α ^ 2 := fun h10 ↦ by
        have h8 : α ^ 8 = 1 := mul_left_cancel₀ (pow_ne_zero 2 hα0)
          (by rw [mul_one, ← pow_add]; simpa [← pow_mul] using h10)
        let u : Fˣ := Units.mk0 α hα0
        have hdvd8 : orderOf u ∣ 8 :=
          orderOf_dvd_of_pow_eq_one (Units.ext (by simpa [u] using h8))
        have hord_ne : ¬ orderOf u ∣ 4 := fun h4 ↦ hα5 <| by
          have hα4 : α ^ 4 = 1 := congrArg Units.val (orderOf_dvd_iff_pow_eq_one.mp h4)
          calc α ^ 5 = α ^ 4 * α := by ring
            _ = α := by rw [hα4, one_mul]
        have hord8 : orderOf u = 8 := by
          have hle : orderOf u ≤ 8 := Nat.le_of_dvd (by decide) hdvd8
          interval_cases orderOf u
          · exact absurd hdvd8 (by decide)
          · exact absurd (by decide) hord_ne
          · exact absurd (by decide) hord_ne
          · exact absurd hdvd8 (by decide)
          · exact absurd (by decide) hord_ne
          · exact absurd hdvd8 (by decide)
          · exact absurd hdvd8 (by decide)
          · exact absurd hdvd8 (by decide)
          · rfl
        have h8dvd : 8 ∣ Fintype.card Fˣ := hord8 ▸ orderOf_dvd_card
        rw [Fintype.card_units, hcard] at h8dvd
        rcases hodd with ⟨k, rfl⟩
        rcases h8dvd with ⟨m, hm⟩
        have hmod8 : 5 ^ (2 * k + 1) % 8 = 5 := by
          rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
        have heq : 5 ^ (2 * k + 1) = 8 * m + 1 := by
          rw [← hm, Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))]
        rw [heq] at hmod8
        omega
      exact hov_one_sub (α ^ 2) hα2_5 hsq3

end OddCharacteristic

/-! ### 3. Characteristic-`2` trace theory and non-uniformity (Lemmas 4.3–4.6, Corollary 4.7) -/

section CharTwoTrace

/-- The absolute trace polynomial `Tr(x) = ∑_{i=0}^{ℓ-1} x ^ (2 ^ i)` for a field of
characteristic `2` and cardinality `2 ^ ℓ` (equation `\eqref{eq:tracedef}`). -/
def charTwoTrace {F : Type*} [Field F] (ℓ : ℕ) (x : F) : F :=
  ∑ i ∈ Finset.range ℓ, x ^ (2 ^ i)

/-- Definitional unfolding of `charTwoTrace`. -/
lemma charTwoTrace_def {F : Type*} [Field F] (ℓ : ℕ) (x : F) :
    charTwoTrace ℓ x = ∑ i ∈ Finset.range ℓ, x ^ (2 ^ i) := by rfl

/-- `charTwoTrace ℓ 0 = 0`. -/
@[simp] theorem charTwoTrace_zero {F : Type*} [Field F] (ℓ : ℕ) :
    charTwoTrace ℓ (0 : F) = 0 := by
  rw [charTwoTrace_def]
  exact Finset.sum_eq_zero fun i _ ↦ zero_pow (Nat.ne_of_gt (Nat.two_pow_pos i))

/-- Additivity of `charTwoTrace` in characteristic `2` (Lemma 4.3, `lem:Galoisfacts`). -/
theorem charTwoTrace_add {F : Type*} [Field F] [CharP F 2] (ℓ : ℕ) (x y : F) :
    charTwoTrace ℓ (x + y) = charTwoTrace ℓ x + charTwoTrace ℓ y := by
  simp only [charTwoTrace_def, add_pow_char_pow, Finset.sum_add_distrib]

/-- **Lemma 4.3 (`lem:Galoisfacts`, Frobenius identity)**: In a finite field of order `2 ^ ℓ`
(where `1 ≤ ℓ` follows automatically from `Fintype.card F = 2 ^ ℓ`), every element satisfies
`x ^ (2 ^ ℓ) = x`. -/
theorem pow_two_pow_eq_self {F : Type*} [Field F] [Fintype F] {ℓ : ℕ}
    (hcard : Fintype.card F = 2 ^ ℓ) (x : F) : x ^ (2 ^ ℓ) = x := by
  classical
  by_cases hx : x = 0
  · subst hx; exact zero_pow (Nat.ne_of_gt (Nat.two_pow_pos ℓ))
  · let u : Fˣ := Units.mk0 x hx
    have hu : u ^ Fintype.card Fˣ = 1 := pow_card_eq_one
    rw [Fintype.card_units, hcard] at hu
    have hpow : x ^ (2 ^ ℓ - 1) = 1 := congrArg Units.val hu
    calc x ^ (2 ^ ℓ) = x ^ (2 ^ ℓ - 1 + 1) := by
          rw [Nat.sub_add_cancel (Nat.one_le_pow ℓ 2 (by decide))]
      _ = x ^ (2 ^ ℓ - 1) * x := pow_succ x (2 ^ ℓ - 1)
      _ = x := by rw [hpow, one_mul]

/-- Frobenius invariance of `charTwoTrace`: `Tr(x ^ 2) = Tr(x)` in a finite field of order `2 ^ ℓ`
(where `1 ≤ ℓ` follows automatically from `Fintype.card F = 2 ^ ℓ`). -/
theorem charTwoTrace_sq {F : Type*} [Field F] [Fintype F] {ℓ : ℕ}
    (hcard : Fintype.card F = 2 ^ ℓ) (x : F) :
    charTwoTrace ℓ (x ^ 2) = charTwoTrace ℓ x := by
  have h1 : charTwoTrace ℓ (x ^ 2) + x = ∑ i ∈ Finset.range (ℓ + 1), x ^ (2 ^ i) := by
    rw [Finset.sum_range_succ', pow_zero, pow_one, charTwoTrace_def]
    simp_rw [← pow_mul, pow_succ']
  have h2 : ∑ i ∈ Finset.range (ℓ + 1), x ^ (2 ^ i) = charTwoTrace ℓ x + x := by
    rw [Finset.sum_range_succ, pow_two_pow_eq_self hcard, charTwoTrace_def]
  exact add_right_cancel (h1.trans h2)

private lemma charTwoTrace_sq_eq {F : Type*} [Field F] [CharP F 2] (ℓ : ℕ) (x : F) :
    (charTwoTrace ℓ x) ^ 2 = charTwoTrace ℓ (x ^ 2) := by
  rw [charTwoTrace_def, charTwoTrace_def]
  induction ℓ with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, CharTwo.add_sq, ih, Finset.sum_range_succ, ← pow_mul, ← pow_mul,
      mul_comm 2 (2 ^ k)]

/-- `charTwoTrace ℓ x` takes values in `{0, 1} ⊆ F` for a finite field of order `2 ^ ℓ`
(where `1 ≤ ℓ` follows automatically from `Fintype.card F = 2 ^ ℓ`). -/
theorem charTwoTrace_mem_zero_one {F : Type*} [Field F] [Fintype F] [CharP F 2] {ℓ : ℕ}
    (hcard : Fintype.card F = 2 ^ ℓ) (x : F) :
    charTwoTrace ℓ x = 0 ∨ charTwoTrace ℓ x = 1 := by
  have hsq : (charTwoTrace ℓ x) ^ 2 = charTwoTrace ℓ x := by
    rw [charTwoTrace_sq_eq, charTwoTrace_sq hcard]
  have hmul : charTwoTrace ℓ x * (charTwoTrace ℓ x - 1) = 0 := by linear_combination hsq
  rcases mul_eq_zero.mp hmul with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

private lemma card_filter_charTwoTrace_zero_and_eq_image {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] [CharP F 2] {ℓ : ℕ} (hcard : Fintype.card F = 2 ^ ℓ) :
    Finset.univ.filter (fun x : F ↦ charTwoTrace ℓ x = 0) =
        Finset.univ.image (fun r : F ↦ r ^ 2 + r) ∧
      #(Finset.univ.filter fun x : F ↦ charTwoTrace ℓ x = 0) = 2 ^ (ℓ - 1) := by
  have hℓ : 0 < ℓ := by
    by_contra h0
    have hcard1 : Fintype.card F = 1 := by rw [hcard, show ℓ = 0 by omega, pow_zero]
    have hgt : 1 < Fintype.card F := Fintype.one_lt_card
    omega
  have h2 : (2 : F) = 0 := by simpa using CharP.cast_eq_zero F 2
  let φ : F → F := fun r ↦ r ^ 2 + r
  have hsub : Finset.univ.image φ ⊆ Finset.univ.filter (fun x : F ↦ charTwoTrace ℓ x = 0) := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [charTwoTrace_add, charTwoTrace_sq hcard, CharTwo.add_self_eq_zero]
  have hfib : ∀ y ∈ Finset.univ.image φ, #(Finset.univ.filter fun r : F ↦ φ r = y) = 2 := by
    intro y hy; rcases Finset.mem_image.mp hy with ⟨r₀, _, rfl⟩
    have hset : Finset.univ.filter (fun r : F ↦ φ r = φ r₀) = {r₀, r₀ + 1} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, φ]
      have hdiff : (r + r₀) * (r + r₀ + 1) = (r ^ 2 + r) + (r₀ ^ 2 + r₀) := by
        linear_combination r * r₀ * h2
      rw [← CharTwo.add_eq_zero, ← hdiff, mul_eq_zero, CharTwo.add_eq_zero, CharTwo.add_eq_zero]
      exact or_congr_right ⟨fun h ↦ by linear_combination h - r₀ * h2,
        fun h ↦ by linear_combination h + r₀ * h2⟩
    rw [hset, Finset.card_pair fun h ↦ one_ne_zero (by linear_combination -h)]
  have himg_card : #(Finset.univ.image φ) = 2 ^ (ℓ - 1) := by
    have hsum : ∑ y ∈ Finset.univ.image φ, #(Finset.univ.filter fun r : F ↦ φ r = y) =
        Fintype.card F := by
      rw [← Finset.card_univ]
      exact (Finset.card_eq_sum_card_fiberwise (f := φ) (s := Finset.univ)
        (t := Finset.univ.image φ) fun r _ ↦ Finset.mem_image_of_mem φ (Finset.mem_univ r)).symm
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, hcard,
      show 2 ^ ℓ = 2 ^ (ℓ - 1) * 2 by rw [← pow_succ, Nat.sub_add_cancel hℓ]] at hsum
    exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) hsum
  let P : Polynomial F := ∑ i ∈ Finset.range ℓ, Polynomial.X ^ (2 ^ i)
  have hPne : P ≠ 0 := fun h ↦ by
    have hc := congrArg (fun q : Polynomial F ↦ q.coeff (2 ^ (ℓ - 1))) h
    rw [Polynomial.coeff_zero, coeff_finset_sum_poly,
      Finset.sum_eq_single (ℓ - 1) (fun i _ hne ↦ by
        rw [Polynomial.coeff_X_pow]
        simp [hne.symm])
      (fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot)] at hc
    simp at hc
  have hPdeg : P.natDegree ≤ 2 ^ (ℓ - 1) :=
    Polynomial.natDegree_sum_le_of_forall_le (Finset.range ℓ) _ fun i hi ↦
      (Polynomial.natDegree_X_pow_le (2 ^ i)).trans
        (Nat.pow_le_pow_right (by decide) (by have := Finset.mem_range.mp hi; omega))
  have hker_sub : Finset.univ.filter (fun x : F ↦ charTwoTrace ℓ x = 0) ⊆ P.roots.toFinset :=
    fun x hx ↦ by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def]
      simpa [P, eval_finset_sum_poly, charTwoTrace_def] using (Finset.mem_filter.mp hx).2
  have hEq : Finset.univ.image φ = Finset.univ.filter (fun x : F ↦ charTwoTrace ℓ x = 0) :=
    Finset.eq_of_subset_of_card_le hsub <| by
      rw [himg_card]
      exact (Finset.card_le_card hker_sub).trans
        ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans hPdeg))
  exact ⟨hEq.symm, by rw [← hEq, himg_card]⟩

/-- **Lemma 4.3 (`lem:Galoisfacts`, additive Hilbert 90)**: In a finite field of order `2 ^ ℓ`
(where `1 ≤ ℓ` follows automatically from `Fintype.card F = 2 ^ ℓ`), `x = r ^ 2 + r` has a
solution `r ∈ F` if and only if `charTwoTrace ℓ x = 0`. -/
theorem exists_sq_add_self_iff_charTwoTrace_eq_zero {F : Type*} [Field F] [Fintype F] [CharP F 2]
    {ℓ : ℕ} (hcard : Fintype.card F = 2 ^ ℓ) (x : F) :
    (∃ r : F, x = r ^ 2 + r) ↔ charTwoTrace ℓ x = 0 := by
  classical
  have hmem : x ∈ Finset.univ.filter (fun y : F ↦ charTwoTrace ℓ y = 0) ↔
      x ∈ Finset.univ.image (fun r : F ↦ r ^ 2 + r) := by
    rw [(card_filter_charTwoTrace_zero_and_eq_image hcard).1]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image] at hmem
  exact (exists_congr fun _ ↦ eq_comm).trans hmem.symm

/-- **Lemma 4.3 (`lem:Galoisfacts`, quadratic root count in characteristic `2`)**: In a finite
field of order `2 ^ ℓ` (where `1 ≤ ℓ` follows automatically from `Fintype.card F = 2 ^ ℓ`), for
`L ≠ 0`, the equation `x ^ 2 + L * x + C = 0` has `2` roots in `F` if
`charTwoTrace ℓ (C / L ^ 2) = 0`, and `0` roots otherwise. -/
theorem card_roots_quadratic_charTwo {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    {ℓ : ℕ} (hcard : Fintype.card F = 2 ^ ℓ) {L : F} (hL : L ≠ 0) (C : F) :
    #(Finset.univ.filter fun x : F ↦ x ^ 2 + L * x + C = 0) =
      if charTwoTrace ℓ (C / L ^ 2) = 0 then 2 else 0 := by
  have h2 : (2 : F) = 0 := by simpa using CharP.cast_eq_zero F 2
  have hred : ∀ x : F, x ^ 2 + L * x + C = 0 ↔ (x / L) ^ 2 + (x / L) = C / L ^ 2 := fun x ↦
    ⟨fun hx ↦ by rw [← CharTwo.add_eq_zero]; field_simp [hL]; linear_combination hx,
      fun hx ↦ by
        have hmul := congrArg (· * L ^ 2) hx; field_simp [hL] at hmul
        linear_combination hmul + C * h2⟩
  split_ifs with htr
  · rcases (exists_sq_add_self_iff_charTwoTrace_eq_zero hcard (C / L ^ 2)).mpr htr with ⟨r, hr⟩
    have hset : Finset.univ.filter (fun x : F ↦ x ^ 2 + L * x + C = 0) =
        {L * r, L * (r + 1)} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      rw [hred, hr]
      have hfac : (x / L + r) * (x / L + r + 1) = (x / L) ^ 2 + x / L + (r ^ 2 + r) := by
        linear_combination (x / L) * r * h2
      rw [← CharTwo.add_eq_zero, ← hfac, mul_eq_zero, CharTwo.add_eq_zero, CharTwo.add_eq_zero]
      constructor
      · rintro (h | h)
        · left; field_simp [hL] at h; linear_combination h
        · right; field_simp [hL] at h; linear_combination h - L * r * h2
      · rintro (rfl | rfl)
        · left; field_simp [hL]
        · right; field_simp [hL]; linear_combination r * h2
    rw [hset, Finset.card_pair fun h ↦ hL (by linear_combination -h)]
  · convert Finset.card_empty
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    exact fun hx ↦ htr ((exists_sq_add_self_iff_charTwoTrace_eq_zero hcard (C / L ^ 2)).mp
      ⟨x / L, ((hred x).mp hx).symm⟩)

/-- **Lemma 4.3 (`lem:Galoisfacts`, trace of `1`)**: For odd `ℓ`, `charTwoTrace ℓ 1 = 1`. -/
theorem charTwoTrace_one_of_odd {F : Type*} [Field F] [CharP F 2] {ℓ : ℕ} (hℓ : Odd ℓ) :
    charTwoTrace ℓ (1 : F) = 1 := by
  rw [charTwoTrace_def]
  simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rcases hℓ with ⟨k, rfl⟩
  have h2 : (2 : F) = 0 := by simpa using CharP.cast_eq_zero F 2
  push_cast; rw [h2, zero_mul, zero_add]

/-- **Lemma 4.4 (`lem:ifinR_4overlap-oddpowerof2`)**: Let `F` have cardinality `2 ^ ℓ` with `ℓ`
odd. If there exists `α ∈ Fˣ` with `Tr(α / (α^2 + α + 1)^2) = 0` or
`Tr(α^2 / (α^2 + α + 1)^2) = 0`, then `ℱ_q` is not a uniform `1`-factorisation of `K_{q+1}^3`. -/
theorem not_isUniformOneFactorization_of_exists_trace_zero {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {ℓ : ℕ} (hℓ : Odd ℓ) (hcard : Fintype.card F = 2 ^ ℓ)
    (hq : Fintype.card F % 3 = 2)
    (hα : ∃ α : Fˣ, charTwoTrace ℓ ((α : F) / ((α : F) ^ 2 + (α : F) + 1) ^ 2) = 0 ∨
      charTwoTrace ℓ ((α : F) ^ 2 / ((α : F) ^ 2 + (α : F) + 1) ^ 2) = 0) :
    ¬ (complete 3 (OnePoint F)).IsUniformOneFactorization (chenLuFactorization hq) := by
  have : CharP F 2 := charP_of_card_eq_prime_pow Nat.prime_two hcard
  have h2 : (2 : F) = 0 := by simpa using CharP.cast_eq_zero F 2
  rcases hα with ⟨α, htr⟩
  have hα1 : (α : F) ≠ 1 := fun h1 ↦ by
    have htr1 := charTwoTrace_one_of_odd (F := F) hℓ
    rw [h1, show (1 : F) ^ 2 + 1 + 1 = 1 by linear_combination h2] at htr
    rcases htr with h0 | h0 <;> simp [htr1] at h0
  have hαn1 : (α : F) ≠ -1 := by rwa [CharTwo.neg_one_eq_one]
  have hn6 : 6 ≤ Fintype.card (OnePoint F) := by
    have h3le : 3 ≤ Fintype.card F :=
      (by
        rw [Finset.card_insert_of_notMem (by simp [α.ne_zero.symm]), Finset.card_pair hα1.symm] :
        #({(0 : F), 1, (α : F)} : Finset F) = 3) ▸ Finset.card_le_univ _
    rcases hℓ with ⟨k, rfl⟩
    have hk : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0] at hcard
      norm_num at hcard
      omega
    have h8 : 2 ^ 3 ≤ 2 ^ (2 * k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [card_onePoint_eq, hcard]; omega
  have hL : (α : F) ^ 2 + (α : F) + 1 ≠ 0 := by
    rw [show (α : F) ^ 2 + (α : F) + 1 = (α : F) ^ 2 - (α : F) + 1 by
      linear_combination (α : F) * h2]
    exact sq_sub_add_one_ne_zero_of_card_mod_three_eq_two hq (α : F)
  rcases htr with htr0 | htr1
  · have hne : chenLuFactor hq α 0 ≠ chenLuFactor hq 1 0 := by
      rw [ne_eq, chenLuFactor_eq_one_zero_iff]
      rintro (⟨h1, _⟩ | ⟨_, h01⟩); exacts [hα1 (congrArg Units.val h1), zero_ne_one h01]
    have hS1 : #(Finset.univ.filter fun x : OnePoint F ↦
        chenLuF F • x = chenLuM α 0 • x) = 2 := by
      rw [filter_chenLuF_eq_chenLuM_of_beta_zero rfl hαn1 hα1]
      exact Finset.card_pair (OnePoint.infty_ne_coe _)
    have hS2 : #(Finset.univ.filter fun x : OnePoint F ↦
        (chenLuF F)⁻¹ • x = chenLuM α 0 • x) = 2 := by
      have haff : ∀ x : OnePoint F, (chenLuF F)⁻¹ • x = chenLuM α 0 • x ↔
          ∃ t : F, x = (t : OnePoint F) ∧
            t ^ 2 + ((α : F) ^ 2 + (α : F) + 1) * t + (α : F) = 0 := fun x ↦ by
        rw [chenLuF_inv_smul_eq_chenLuM_smul_iff zero_ne_one (by simp [α.ne_zero])]
        refine exists_congr fun t ↦ and_congr_right fun _ ↦ ?_
        rw [show (1 - (0 : F)) * t ^ 2 +
            ((α : F) ^ 2 + (α : F) * 0 + 0 ^ 2 - (α : F) - 0 - 1) * t + ((α : F) + 0) =
            t ^ 2 + ((α : F) ^ 2 + (α : F) + 1) * t + (α : F) by
          linear_combination -((α : F) + 1) * t * h2]
      rw [card_filter_onePoint_of_affine haff, card_roots_quadratic_charTwo hcard hL]
      simp [htr0]
    exact not_isUniformOneFactorization_of_pairOverlapNum_ne_two hn6
      (chenLuFactor_mem_chenLuFactorization hq 1 0)
      (chenLuFactor_mem_chenLuFactorization hq α 0) hne.symm
      (by rw [pairOverlapNum_chenLuFactor_one_zero, hS1, hS2]; omega)
  · have hne : chenLuFactor hq α 1 ≠ chenLuFactor hq 1 0 := by
      rw [ne_eq, chenLuFactor_eq_one_zero_iff]
      rintro (⟨_, h10⟩ | ⟨h1, _⟩); exacts [one_ne_zero h10, hαn1 (congrArg Units.val h1)]
    have hS2 : #(Finset.univ.filter fun x : OnePoint F ↦
        (chenLuF F)⁻¹ • x = chenLuM α 1 • x) = 2 := by
      rw [filter_chenLuF_inv_eq_chenLuM_of_beta_one rfl hαn1 hα1]
      exact Finset.card_pair (OnePoint.infty_ne_coe _)
    have hS1 : #(Finset.univ.filter fun x : OnePoint F ↦
        chenLuF F • x = chenLuM α 1 • x) = 2 := by
      have haff : ∀ x : OnePoint F, chenLuF F • x = chenLuM α 1 • x ↔
          ∃ t : F, x = (t : OnePoint F) ∧
            t ^ 2 + ((α : F) ^ 2 + (α : F) + 1) * t + (α : F) ^ 2 = 0 := fun x ↦ by
        rw [chenLuF_smul_eq_chenLuM_smul_iff one_ne_zero
          (fun h ↦ α.ne_zero (by linear_combination h))]
        refine exists_congr fun t ↦ and_congr_right fun _ ↦ ?_
        rw [show (1 : F) * t ^ 2 - ((α : F) ^ 2 + (α : F) * 1 + 1 ^ 2 + 1 - 1) * t +
            ((α : F) ^ 2 + (α : F) * 1 + 1 ^ 2 - (α : F) - 1) =
            t ^ 2 + ((α : F) ^ 2 + (α : F) + 1) * t + (α : F) ^ 2 by
          linear_combination -((α : F) ^ 2 + (α : F) + 1) * t * h2]
      rw [card_filter_onePoint_of_affine haff, card_roots_quadratic_charTwo hcard hL]
      simp [htr1]
    exact not_isUniformOneFactorization_of_pairOverlapNum_ne_two hn6
      (chenLuFactor_mem_chenLuFactorization hq 1 0)
      (chenLuFactor_mem_chenLuFactorization hq α 1) hne.symm
      (by rw [pairOverlapNum_chenLuFactor_one_zero, hS1, hS2]; omega)

/-- **Lemma 4.5 (`lem:traceofeltplusrecipnonzero`)**: Let `F` have cardinality `2 ^ ℓ` with `ℓ`
odd. If no `α ∈ Fˣ` satisfies the trace-`0` disjunction of Lemma 4.4, then
`charTwoTrace ℓ (x + x⁻¹) = 1` for every `x ∈ F \ {0, 1}`. -/
theorem charTwoTrace_add_inv_eq_one_of_forall_ne_zero {F : Type*} [Field F] [Fintype F] {ℓ : ℕ}
    (hℓ : Odd ℓ) (hcard : Fintype.card F = 2 ^ ℓ)
    (hno : ¬ ∃ α : Fˣ, charTwoTrace ℓ ((α : F) / ((α : F) ^ 2 + (α : F) + 1) ^ 2) = 0 ∨
      charTwoTrace ℓ ((α : F) ^ 2 / ((α : F) ^ 2 + (α : F) + 1) ^ 2) = 0) :
    ∀ x : F, x ≠ 0 → x ≠ 1 → charTwoTrace ℓ (x + x⁻¹) = 1 := by
  classical
  have hℓpos : 0 < ℓ := by rcases hℓ with ⟨k, rfl⟩; omega
  have : CharP F 2 := charP_of_card_eq_prime_pow Nat.prime_two hcard
  have h2 : (2 : F) = 0 := by simpa using CharP.cast_eq_zero F 2
  have htr1 : charTwoTrace ℓ (1 : F) = 1 := charTwoTrace_one_of_odd hℓ
  have htr_all : ∀ α : Fˣ,
      charTwoTrace ℓ ((α : F) / ((α : F) ^ 2 + (α : F) + 1) ^ 2) = 1 ∧
      charTwoTrace ℓ ((α : F) ^ 2 / ((α : F) ^ 2 + (α : F) + 1) ^ 2) = 1 := fun α ↦ by
    push Not at hno
    exact ⟨(charTwoTrace_mem_zero_one hcard _).resolve_left (hno α).1,
      (charTwoTrace_mem_zero_one hcard _).resolve_left (hno α).2⟩
  set R0 : Finset F := Finset.univ.filter fun x : F ↦ charTwoTrace ℓ x = 0
  set R1 : Finset F := Finset.univ.filter fun x : F ↦ charTwoTrace ℓ x = 1
  have hR0 : #R0 = 2 ^ (ℓ - 1) := (card_filter_charTwoTrace_zero_and_eq_image hcard).2
  have hR1 : #R1 = 2 ^ (ℓ - 1) := by
    have hsum : #R0 + #R1 = 2 ^ ℓ := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x hx0 hx1 ↦
        zero_ne_one ((Finset.mem_filter.mp hx0).2.symm.trans (Finset.mem_filter.mp hx1).2)),
        show R0 ∪ R1 = Finset.univ by
          ext x; simp [R0, R1, charTwoTrace_mem_zero_one hcard x], Finset.card_univ, hcard]
    have hpow : 2 ^ ℓ = 2 ^ (ℓ - 1) + 2 ^ (ℓ - 1) := by
      rw [← two_mul, mul_comm, ← pow_succ, Nat.sub_add_cancel hℓpos]
    omega
  set A : Finset F := R1.erase 1
  set B : Finset F := R0.erase 0
  have h1R1 : (1 : F) ∈ R1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, htr1⟩
  have h0R0 : (0 : F) ∈ R0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, charTwoTrace_zero ℓ⟩
  have hcardAB : #A = #B := by
    simp only [A, B, Finset.card_erase_of_mem h1R1, Finset.card_erase_of_mem h0R0, hR1, hR0]
  have himg_sub : A.image Inv.inv ⊆ B := by
    intro y hy; rcases Finset.mem_image.mp hy with ⟨x, hxA, rfl⟩
    rcases Finset.mem_erase.mp hxA with ⟨hx1, hxR1⟩
    have htrx : charTwoTrace ℓ x = 1 := (Finset.mem_filter.mp hxR1).2
    have hx0 : x ≠ 0 := fun h0 ↦ by rw [h0, charTwoTrace_zero] at htrx; exact zero_ne_one htrx
    have htrx1 : charTwoTrace ℓ (x + 1) = 0 := by
      rw [charTwoTrace_add, htrx, htr1, CharTwo.add_self_eq_zero]
    rcases (exists_sq_add_self_iff_charTwoTrace_eq_zero hcard (x + 1)).mpr htrx1 with ⟨r, hr⟩
    have hxr : x = r ^ 2 + r + 1 := by linear_combination hr - h2
    have hr0 : r ≠ 0 := fun h0 ↦ hx1 (by rw [hxr, h0]; ring)
    have hr1 : r + 1 ≠ 0 := fun h1 ↦ hx1 (by
      rw [hxr, show r = 1 by linear_combination h1 - h2]; linear_combination h2)
    have hquad_r1 : (r + 1) ^ 2 + (r + 1) + 1 = x := by rw [hxr]; linear_combination (r + 1) * h2
    have h1 := (htr_all (Units.mk0 r hr0)).2
    have h2' := (htr_all (Units.mk0 (r + 1) hr1)).1
    simp only [Units.val_mk0, ← hxr, hquad_r1] at h1 h2'
    have hinv_eq : r ^ 2 / x ^ 2 + (r + 1) / x ^ 2 = x⁻¹ := by
      rw [← add_div, ← add_assoc, ← hxr, sq, div_mul_eq_div_div, div_self hx0, one_div]
    have htr_inv : charTwoTrace ℓ x⁻¹ = 0 := by
      rw [← hinv_eq, charTwoTrace_add, h1, h2', CharTwo.add_self_eq_zero]
    exact Finset.mem_erase.mpr
      ⟨inv_ne_zero hx0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htr_inv⟩⟩
  have himg_eq : A.image Inv.inv = B :=
    Finset.eq_of_subset_of_card_le himg_sub
      (by rw [Finset.card_image_of_injective A inv_injective, hcardAB])
  intro x hx0 hx1
  rw [charTwoTrace_add]
  rcases charTwoTrace_mem_zero_one hcard x with h0 | h1
  · have hxB : x ∈ A.image Inv.inv := himg_eq.symm ▸
      Finset.mem_erase.mpr ⟨hx0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩
    rcases Finset.mem_image.mp hxB with ⟨y, hyA, hyx⟩
    have htr_inv : charTwoTrace ℓ x⁻¹ = 1 :=
      (by rw [← hyx, inv_inv] : x⁻¹ = y) ▸ (Finset.mem_filter.mp (Finset.mem_of_mem_erase hyA)).2
    rw [h0, htr_inv, zero_add]
  · have hxB : x⁻¹ ∈ B := himg_sub (Finset.mem_image_of_mem Inv.inv
      (Finset.mem_erase.mpr ⟨hx1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩))
    rw [h1, (Finset.mem_filter.mp (Finset.mem_of_mem_erase hxB)).2, add_zero]

/-- **Lemma 4.6 (`lem:nosuchthingasalwaystrace1`)**: In a finite field of order `2 ^ ℓ` with
`ℓ > 3`, there exists `x ∈ F \ {0, 1}` with `charTwoTrace ℓ (x + x⁻¹) ≠ 1`. -/
theorem exists_charTwoTrace_add_inv_ne_one {F : Type*} [Field F] [Fintype F] {ℓ : ℕ}
    (hℓ : 3 < ℓ) (hcard : Fintype.card F = 2 ^ ℓ) :
    ∃ x : F, x ≠ 0 ∧ x ≠ 1 ∧ charTwoTrace ℓ (x + x⁻¹) ≠ 1 := by
  classical
  have hℓpos : 0 < ℓ := by omega
  have : CharP F 2 := charP_of_card_eq_prime_pow Nat.prime_two hcard
  by_contra hall
  push Not at hall
  set m : ℕ := 2 ^ (ℓ - 1)
  set D : ℕ := 2 ^ (ℓ - 1) + 2 ^ (ℓ - 2)
  have hpow2 : 4 ≤ 2 ^ (ℓ - 2) :=
    (Nat.pow_le_pow_right (n := 2) (by decide) (show 2 ≤ ℓ - 2 by omega) :
      2 ^ 2 ≤ 2 ^ (ℓ - 2))
  have hm_pos : 0 < m := Nat.two_pow_pos _
  let P : Polynomial F :=
    Polynomial.X +
      (∑ i ∈ Finset.range (ℓ - 1), Polynomial.X ^ (m + 2 ^ i)) +
      Polynomial.X ^ m +
      (∑ i ∈ Finset.range ℓ, Polynomial.X ^ (m - 2 ^ i))
  have hPcoeffD : P.coeff D = 1 := by
    have hD1 : 1 ≠ D := by omega
    have hDm : D ≠ m := by omega
    have hsum2 :
        (∑ i ∈ Finset.range ℓ, (Polynomial.X : Polynomial F) ^ (m - 2 ^ i)).coeff D = 0 := by
      rw [coeff_finset_sum_poly]
      have hm_lt_D : m < D := by simp only [m, D]; omega
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [Polynomial.coeff_X_pow]
        simp [Nat.ne_of_gt ((Nat.sub_le m (2 ^ i)).trans_lt hm_lt_D)]
    have hsum1 : (∑ i ∈ Finset.range (ℓ - 1),
        (Polynomial.X : Polynomial F) ^ (m + 2 ^ i)).coeff D = 1 := by
      rw [coeff_finset_sum_poly, Finset.sum_eq_single (ℓ - 2)]
      · simp [m, D]
      · intro i _ hne
        rw [Polynomial.coeff_X_pow]
        simp [m, D, hne.symm]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_X_pow, hD1, hDm,
      ↓reduceIte, hsum1, hsum2, zero_add, add_zero]
  have hPne : P ≠ 0 := fun h ↦ by
    rw [h, Polynomial.coeff_zero] at hPcoeffD; exact zero_ne_one hPcoeffD
  have hPdeg : P.natDegree ≤ D := by
    have hmle : m ≤ D := Nat.le_add_right m _
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · refine (Polynomial.natDegree_add_le _ _).trans
          (max_le (Polynomial.natDegree_X_le.trans (by omega)) ?_)
        exact Polynomial.natDegree_sum_le_of_forall_le (Finset.range (ℓ - 1)) _ fun i hi ↦
          (Polynomial.natDegree_X_pow_le _).trans (Nat.add_le_add_left
            (Nat.pow_le_pow_right (by decide) (by have := Finset.mem_range.mp hi; omega)) m)
      · exact (Polynomial.natDegree_X_pow_le m).trans hmle
    · exact Polynomial.natDegree_sum_le_of_forall_le (Finset.range ℓ) _ fun i _ ↦
        (Polynomial.natDegree_X_pow_le _).trans ((Nat.sub_le m _).trans hmle)
  have hsub : Finset.univ \ ({0, 1} : Finset F) ⊆ P.roots.toFinset := fun x hx ↦ by
    have hx0 : x ≠ 0 := fun h ↦ (Finset.mem_sdiff.mp hx).2 (by simp [h])
    have hx1 : x ≠ 1 := fun h ↦ (Finset.mem_sdiff.mp hx).2 (by simp [h])
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def]
    have hsum_eq : x ^ m * charTwoTrace ℓ (x + x⁻¹) =
        (∑ i ∈ Finset.range ℓ, x ^ (m + 2 ^ i)) + (∑ i ∈ Finset.range ℓ, x ^ (m - 2 ^ i)) := by
      rw [charTwoTrace_def, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [add_pow_char_pow, mul_add, ← pow_add]
      congr 1
      have hle : 2 ^ i ≤ m :=
        Nat.pow_le_pow_right (by decide) (by have := Finset.mem_range.mp hi; omega)
      calc x ^ m * (x⁻¹) ^ (2 ^ i)
            = x ^ (m - 2 ^ i + 2 ^ i) * (x⁻¹) ^ (2 ^ i) := by rw [Nat.sub_add_cancel hle]
        _ = x ^ (m - 2 ^ i) * (x * x⁻¹) ^ (2 ^ i) := by rw [pow_add, mul_assoc, mul_pow]
        _ = x ^ (m - 2 ^ i) := by rw [mul_inv_cancel₀ hx0, one_pow, mul_one]
    have hsplit : ∑ i ∈ Finset.range ℓ, x ^ (m + 2 ^ i) =
        (∑ i ∈ Finset.range (ℓ - 1), x ^ (m + 2 ^ i)) + x := by
      conv_lhs => rw [← Nat.sub_add_cancel hℓpos, Finset.sum_range_succ]
      rw [show m + 2 ^ (ℓ - 1) = 2 ^ ℓ by
          rw [← two_mul, mul_comm, ← pow_succ, Nat.sub_add_cancel hℓpos],
        pow_two_pow_eq_self hcard]
    have hEq' : (∑ i ∈ Finset.range (ℓ - 1), x ^ (m + 2 ^ i)) + x +
        (∑ i ∈ Finset.range ℓ, x ^ (m - 2 ^ i)) = x ^ m := by
      rw [← hsplit, ← hsum_eq, hall x hx0 hx1, mul_one]
    rw [← CharTwo.add_eq_zero] at hEq'
    simp only [P, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_pow,
      eval_finset_sum_poly]
    linear_combination hEq'
  have hcard_le : 2 ^ ℓ - 2 ≤ D := by
    have hsdiff : #(Finset.univ \ ({0, 1} : Finset F)) = 2 ^ ℓ - 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard,
        Finset.card_pair zero_ne_one]
    exact hsdiff ▸ (Finset.card_le_card hsub).trans
      ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans hPdeg))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 4 ≤ ℓ by omega)
  have h1 : 2 ^ (k + 4) = 16 * 2 ^ k := by ring
  have h2' : D = 12 * 2 ^ k := by
    simp only [D, show k + 4 - 1 = k + 3 by omega, show k + 4 - 2 = k + 2 by omega]; ring
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  omega

/-- **Corollary 4.7 (`cor:powerof2notU1F`)**: If `q = 2 ^ ℓ` with `ℓ > 3` odd, then `ℱ_q` is not
a uniform `1`-factorisation of `K_{q+1}^3`. -/
theorem not_isUniformOneFactorization_of_two_pow_gt_three {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {ℓ : ℕ} (hℓ : Odd ℓ) (hℓ3 : 3 < ℓ) (hcard : Fintype.card F = 2 ^ ℓ)
    (hq : Fintype.card F % 3 = 2) :
    ¬ (complete 3 (OnePoint F)).IsUniformOneFactorization (chenLuFactorization hq) := by
  obtain ⟨x, hx0, hx1, htr⟩ := exists_charTwoTrace_add_inv_ne_one hℓ3 hcard
  have hex : ∃ α : Fˣ, charTwoTrace ℓ ((α : F) / ((α : F) ^ 2 + (α : F) + 1) ^ 2) = 0 ∨
      charTwoTrace ℓ ((α : F) ^ 2 / ((α : F) ^ 2 + (α : F) + 1) ^ 2) = 0 := by
    by_contra hno
    exact htr (charTwoTrace_add_inv_eq_one_of_forall_ne_zero hℓ hcard hno x hx0 hx1)
  exact not_isUniformOneFactorization_of_exists_trace_zero hℓ hcard hq hex

end CharTwoTrace

/-! ### 4. Uniform-connected base cases (`q = 2, 5, 8`) and Theorem 1.2 -/

section BaseCasesAndMainTheorem

/-- **Base case `q = 2`**: `ℱ_2` is a uniform-connected `1`-factorisation of `K_3^3`. -/
theorem isUniformConnectedOneFactorization_of_card_eq_two {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hq : Fintype.card F % 3 = 2) (hcard : Fintype.card F = 2) :
    (complete 3 (OnePoint F)).IsUniformConnectedOneFactorization (chenLuFactorization hq) := by
  have h1f := isOneFactorization_chenLuFactorization hq
  have hle : #(chenLuFactorization hq) ≤ 1 := by rw [card_chenLuFactorization hq, hcard]
  have hconn : (complete 3 (OnePoint F)).IsConnected :=
    isConnected_complete (Or.inr ⟨by decide, by rw [card_onePoint_eq, hcard]⟩)
  exact (isUniformConnectedOneFactorization_iff_of_isConnected hconn).mpr
    ⟨IsUniformOneFactorization.of_card_le_one h1f hle,
      IsConnectedOneFactorization.of_card_le_one h1f hle⟩

/-- **Base case `q = 5`**: `ℱ_5` is a uniform-connected `1`-factorisation of `K_6^3`. -/
theorem isUniformConnectedOneFactorization_of_card_eq_five {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hq : Fintype.card F % 3 = 2) (hcard : Fintype.card F = 5) :
    (complete 3 (OnePoint F)).IsUniformConnectedOneFactorization (chenLuFactorization hq) :=
  isUniformConnectedOneFactorization_of_card_eq_six (by rw [card_onePoint_eq, hcard])
    (isOneFactorization_chenLuFactorization hq)

private lemma charTwoTrace_three_add_inv_eq_one {F : Type*} [Field F] [Fintype F] [CharP F 2]
    (hcard : Fintype.card F = 8) {x : F} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    charTwoTrace 3 (x + x⁻¹) = 1 := by
  have hx8 : x ^ 8 = x := pow_two_pow_eq_self (ℓ := 3) hcard x
  have hx7 : x ^ 7 = 1 := mul_left_cancel₀ hx0 (by
    calc x * x ^ 7 = x ^ 8 := by ring
      _ = x * 1 := by rw [hx8, mul_one])
  have hsum : 1 + x + x ^ 2 + x ^ 3 + x ^ 4 + x ^ 5 + x ^ 6 = 0 := by
    have hfac : (x - 1) * (1 + x + x ^ 2 + x ^ 3 + x ^ 4 + x ^ 5 + x ^ 6) = x ^ 7 - 1 := by ring
    exact (mul_eq_zero.mp (hfac.trans (sub_eq_zero.mpr hx7))).resolve_left (sub_ne_zero.mpr hx1)
  have hinv1 : x⁻¹ = x ^ 6 := inv_eq_of_mul_eq_one_right (by simpa [pow_succ'] using hx7)
  have hinv2 : (x⁻¹) ^ 2 = x ^ 5 := by
    rw [hinv1, ← pow_mul]; calc x ^ 12 = x ^ 7 * x ^ 5 := by ring
      _ = x ^ 5 := by rw [hx7, one_mul]
  have hinv4 : (x⁻¹) ^ 4 = x ^ 3 := by
    rw [hinv1, ← pow_mul]; calc x ^ 24 = (x ^ 7) ^ 3 * x ^ 3 := by ring
      _ = x ^ 3 := by rw [hx7, one_pow, one_mul]
  have hpow4 : (x + x⁻¹) ^ 4 = x ^ 4 + (x⁻¹) ^ 4 := by
    simpa using add_pow_char_pow (p := 2) (n := 2) x x⁻¹
  have h2 : (2 : F) = 0 := by simpa using CharP.cast_eq_zero F 2
  rw [charTwoTrace_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num only
  rw [pow_one, CharTwo.add_sq, hpow4, hinv4, hinv2, hinv1]
  linear_combination hsum - h2

private lemma charTwoTrace_three_lin_ne_zero {F : Type*} [Field F] [Fintype F] [CharP F 2]
    (hcard : Fintype.card F = 8) (a : F) {b : F} (hb : b ≠ 0) :
    a ^ 2 + a * b + b ^ 2 + b + 1 ≠ 0 := fun h0 ↦ by
  have hcard' : Fintype.card F = 2 ^ 3 := hcard
  have hEq : (a / b) ^ 2 + a / b = 1 + b⁻¹ + (b⁻¹) ^ 2 := by
    rw [← CharTwo.add_eq_zero]; field_simp [hb]; linear_combination h0
  have htrL : charTwoTrace 3 ((a / b) ^ 2 + a / b) = 0 := by
    rw [charTwoTrace_add, charTwoTrace_sq hcard', CharTwo.add_self_eq_zero]
  have htrR : charTwoTrace 3 (1 + b⁻¹ + (b⁻¹) ^ 2) = 1 := by
    rw [charTwoTrace_add, charTwoTrace_add, charTwoTrace_one_of_odd (by decide),
      charTwoTrace_sq hcard', add_assoc, CharTwo.add_self_eq_zero, add_zero]
  rw [hEq, htrR] at htrL; exact one_ne_zero htrL

private lemma pairOverlapNum_eq_two_of_card_eq_eight {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hq : Fintype.card F % 3 = 2) (hcard : Fintype.card F = 8)
    (α : Fˣ) (β : F) (hne : chenLuFactor hq α β ≠ chenLuFactor hq 1 0) :
    pairOverlapNum (chenLuFactor hq 1 0) (chenLuFactor hq α β) = 2 := by
  have hcard' : Fintype.card F = 2 ^ 3 := hcard
  have : CharP F 2 := charP_of_card_eq_prime_pow Nat.prime_two hcard'
  have h2 : (2 : F) = 0 := by simpa using CharP.cast_eq_zero F 2
  have htr1 : charTwoTrace 3 (1 : F) = 1 := charTwoTrace_one_of_odd (by decide)
  set a : F := (α : F)
  have ha0 : a ≠ 0 := α.ne_zero
  have htr_quad : ∀ x : F, x ≠ 0 → x ≠ 1 → charTwoTrace 3 (x / (x ^ 2 + x + 1)) = 1 := by
    intro x hx0 hx1
    set w : F := (x ^ 2 + x + 1) / x
    have hw0 : w ≠ 0 := div_ne_zero (by
      rw [show x ^ 2 + x + 1 = x ^ 2 - x + 1 by linear_combination x * h2]
      exact sq_sub_add_one_ne_zero_of_card_mod_three_eq_two hq x) hx0
    have hw1 : w ≠ 1 := fun h1 ↦ by
      have hmul := congrArg (· * x) h1
      rw [div_mul_cancel₀ _ hx0, one_mul] at hmul
      exact hx1 (CharTwo.add_eq_zero.mp (eq_zero_of_pow_eq_zero
        (by linear_combination hmul + x * h2 : (x + 1) ^ 2 = 0)))
    have htrw : charTwoTrace 3 w = 0 := by
      rw [show w = x + x⁻¹ + 1 by simp only [w]; field_simp [hx0]; ring,
        charTwoTrace_add, charTwoTrace_three_add_inv_eq_one hcard hx0 hx1, htr1,
        CharTwo.add_self_eq_zero]
    have hsum := charTwoTrace_three_add_inv_eq_one hcard hw0 hw1
    rwa [charTwoTrace_add, htrw, zero_add, inv_div] at hsum
  have htr_C1 : ∀ b : F, a ^ 2 + a * b + b ^ 2 + b + 1 ≠ 0 →
      charTwoTrace 3 (b * (a ^ 2 + a * b + b ^ 2 + a + b) /
        (a ^ 2 + a * b + b ^ 2 + b + 1) ^ 2) =
      charTwoTrace 3 (a / (a ^ 2 + a * b + b ^ 2 + b + 1)) := fun b hL ↦ by
    set L := a ^ 2 + a * b + b ^ 2 + b + 1
    have hid : b * (a ^ 2 + a * b + b ^ 2 + a + b) / L ^ 2 + a ^ 2 / L ^ 2 =
        ((b + 1) / L) ^ 2 + (b + 1) / L := by
      field_simp [hL]; linear_combination -(b + 1) ^ 2 * h2
    have htr_sum : charTwoTrace 3 (b * (a ^ 2 + a * b + b ^ 2 + a + b) / L ^ 2) +
        charTwoTrace 3 (a ^ 2 / L ^ 2) = 0 := by
      rw [← charTwoTrace_add, hid, charTwoTrace_add, charTwoTrace_sq hcard',
        CharTwo.add_self_eq_zero]
    rw [CharTwo.add_eq_zero.mp htr_sum, ← div_pow, charTwoTrace_sq hcard']
  have htr_C2 : ∀ b : F, a ^ 2 + a * b + b ^ 2 + a + b + 1 ≠ 0 →
      charTwoTrace 3 ((1 + b) * (a + b) / (a ^ 2 + a * b + b ^ 2 + a + b + 1) ^ 2) =
      charTwoTrace 3 (a / (a ^ 2 + a * b + b ^ 2 + a + b + 1)) := fun b hL ↦ by
    set L := a ^ 2 + a * b + b ^ 2 + a + b + 1
    have hid : (1 + b) * (a + b) / L ^ 2 + a ^ 2 / L ^ 2 = (1 / L) ^ 2 + 1 / L := by
      field_simp [hL]; linear_combination -h2
    have htr_sum : charTwoTrace 3 ((1 + b) * (a + b) / L ^ 2) +
        charTwoTrace 3 (a ^ 2 / L ^ 2) = 0 := by
      rw [← charTwoTrace_add, hid, charTwoTrace_add, charTwoTrace_sq hcard',
        CharTwo.add_self_eq_zero]
    rw [CharTwo.add_eq_zero.mp htr_sum, ← div_pow, charTwoTrace_sq hcard']
  have hcard_S1_row4 : ∀ (hβ0 : β ≠ 0) (hab1 : a + β ≠ 1),
      #(Finset.univ.filter fun x : OnePoint F ↦ chenLuF F • x = chenLuM α β • x) =
        if charTwoTrace 3 (a / (a ^ 2 + a * β + β ^ 2 + β + 1)) = 0 then 2 else 0 := by
    intro hβ0 hab1
    set L1 := a ^ 2 + a * β + β ^ 2 + β + 1
    have hL1 : L1 ≠ 0 := charTwoTrace_three_lin_ne_zero hcard a hβ0
    have haff : ∀ x : OnePoint F, chenLuF F • x = chenLuM α β • x ↔
        ∃ t : F, x = (t : OnePoint F) ∧
          t ^ 2 + (L1 / β) * t + ((a ^ 2 + a * β + β ^ 2 + a + β) / β) = 0 := fun x ↦ by
      rw [chenLuF_smul_eq_chenLuM_smul_iff hβ0 hab1]
      refine exists_congr fun t ↦ and_congr_right fun _ ↦ ?_
      rw [show β * t ^ 2 - (a ^ 2 + a * β + β ^ 2 + β - 1) * t + (a ^ 2 + a * β + β ^ 2 - a - β) =
          β * (t ^ 2 + (L1 / β) * t + ((a ^ 2 + a * β + β ^ 2 + a + β) / β)) by
        simp only [L1]; field_simp [hβ0]
        linear_combination -((a ^ 2 + a * β + β ^ 2 + β) * t + a + β) * h2, mul_eq_zero]
      simp [hβ0]
    rw [card_filter_onePoint_of_affine haff,
      card_roots_quadratic_charTwo hcard' (div_ne_zero hL1 hβ0),
      show (a ^ 2 + a * β + β ^ 2 + a + β) / β / (L1 / β) ^ 2 =
        β * (a ^ 2 + a * β + β ^ 2 + a + β) / L1 ^ 2 by field_simp [hβ0, hL1], htr_C1 β hL1]
  have hcard_S2_row4 : ∀ (hβ1 : β ≠ 1) (hab0 : a + β ≠ 0),
      #(Finset.univ.filter fun x : OnePoint F ↦ (chenLuF F)⁻¹ • x = chenLuM α β • x) =
        if charTwoTrace 3 (a / (a ^ 2 + a * β + β ^ 2 + a + β + 1)) = 0 then 2 else 0 := by
    intro hβ1 hab0
    have h1b : (1 : F) + β ≠ 0 := fun h ↦ hβ1 (CharTwo.add_eq_zero.mp h).symm
    set L2 := a ^ 2 + a * β + β ^ 2 + a + β + 1
    have hL2 : L2 ≠ 0 :=
      (show L2 = a ^ 2 + a * (1 + β) + (1 + β) ^ 2 + (1 + β) + 1 by
        simp only [L2]; linear_combination -(β + 1) * h2) ▸
      charTwoTrace_three_lin_ne_zero hcard a h1b
    have haff : ∀ x : OnePoint F, (chenLuF F)⁻¹ • x = chenLuM α β • x ↔
        ∃ t : F, x = (t : OnePoint F) ∧
          t ^ 2 + (L2 / (1 + β)) * t + ((a + β) / (1 + β)) = 0 := fun x ↦ by
      rw [chenLuF_inv_smul_eq_chenLuM_smul_iff hβ1 hab0]
      refine exists_congr fun t ↦ and_congr_right fun _ ↦ ?_
      rw [show (1 - β) * t ^ 2 + (a ^ 2 + a * β + β ^ 2 - a - β - 1) * t + (a + β) =
          (1 + β) * (t ^ 2 + (L2 / (1 + β)) * t + ((a + β) / (1 + β))) by
        simp only [L2]; field_simp [h1b]
        linear_combination -(β * t ^ 2 + (a + β + 1) * t) * h2, mul_eq_zero]
      simp [h1b]
    rw [card_filter_onePoint_of_affine haff,
      card_roots_quadratic_charTwo hcard' (div_ne_zero hL2 h1b),
      show (a + β) / (1 + β) / (L2 / (1 + β)) ^ 2 = (1 + β) * (a + β) / L2 ^ 2 by
        field_simp [h1b, hL2], htr_C2 β hL2]
  rw [pairOverlapNum_chenLuFactor_one_zero]
  by_cases hβ0 : β = 0
  · have ha1 : a ≠ 1 := fun h1 ↦ hne <|
      (chenLuFactor_eq_one_zero_iff hq α β).mpr (Or.inl ⟨Units.ext h1, hβ0⟩)
    rw [filter_chenLuF_eq_chenLuM_of_beta_zero hβ0 (by rwa [CharTwo.neg_one_eq_one]) ha1,
      Finset.card_pair (OnePoint.infty_ne_coe _),
      hcard_S2_row4 (hβ0.symm ▸ zero_ne_one) (by simpa [hβ0] using ha0), hβ0]
    have htr_val : charTwoTrace 3 (a / (a ^ 2 + a * 0 + 0 ^ 2 + a + 0 + 1)) = 1 := by
      simpa using htr_quad a ha0 ha1
    rw [htr_val]; simp
  · by_cases hβ1 : β = 1
    · have ha1 : a ≠ 1 := fun h1 ↦ hne <| (chenLuFactor_eq_one_zero_iff hq α β).mpr
        (Or.inr ⟨Units.ext (by
          simp only [Units.val_neg, Units.val_one, CharTwo.neg_one_eq_one]
          exact h1), hβ1⟩)
      rw [filter_chenLuF_inv_eq_chenLuM_of_beta_one hβ1 (by rwa [CharTwo.neg_one_eq_one]) ha1,
        Finset.card_pair (OnePoint.infty_ne_coe _),
        hcard_S1_row4 hβ0 (by rw [hβ1]; intro h; exact ha0 (by linear_combination h)), hβ1,
        show a ^ 2 + a * 1 + 1 ^ 2 + 1 + 1 = a ^ 2 + a + 1 by linear_combination h2,
        htr_quad a ha0 ha1]; simp
    · by_cases hab1 : a + β = 1
      · have ha1 : a ≠ 1 := fun h1 ↦ hβ0 (by linear_combination hab1 - h1)
        rw [filter_chenLuF_eq_chenLuM_of_add_eq_one hβ0 hab1,
          Finset.card_pair (fun h ↦ ha1 (by
            have h' := OnePoint.coe_injective h; rw [CharTwo.neg_eq] at h'; exact h'.symm)),
          hcard_S2_row4 hβ1 (hab1.symm ▸ one_ne_zero),
          show a ^ 2 + a * β + β ^ 2 + a + β + 1 = a ^ 2 + a + 1 by
            rw [show β = a + 1 by linear_combination hab1 - a * h2]
            linear_combination (a + 1) ^ 2 * h2,
          htr_quad a ha0 ha1]; simp
      · by_cases hab0 : a + β = 0
        · have hβ_eq : β = a := (CharTwo.add_eq_zero.mp hab0).symm
          have ha1 : a ≠ 1 := fun h1 ↦ hβ1 (hβ_eq.trans h1)
          rw [filter_chenLuF_inv_eq_chenLuM_of_add_eq_zero hβ1 hab0,
            Finset.card_pair (fun h ↦ ha1
              (sub_eq_zero.mp (OnePoint.coe_injective h).symm).symm),
            hcard_S1_row4 hβ0 hab1,
            show a ^ 2 + a * β + β ^ 2 + β + 1 = a ^ 2 + a + 1 by
              rw [hβ_eq]; linear_combination a ^ 2 * h2,
            htr_quad a ha0 ha1]; simp
        · rw [hcard_S1_row4 hβ0 hab1, hcard_S2_row4 hβ1 hab0]
          set L1 := a ^ 2 + a * β + β ^ 2 + β + 1
          set L2 := a ^ 2 + a * β + β ^ 2 + a + β + 1
          have h1b : (1 : F) + β ≠ 0 := fun h ↦ hβ1 (CharTwo.add_eq_zero.mp h).symm
          have hL1 : L1 ≠ 0 := charTwoTrace_three_lin_ne_zero hcard a hβ0
          have hL2 : L2 ≠ 0 :=
            (show L2 = a ^ 2 + a * (1 + β) + (1 + β) ^ 2 + (1 + β) + 1 by
              simp only [L2]; linear_combination -(β + 1) * h2) ▸
            charTwoTrace_three_lin_ne_zero hcard a h1b
          set z : F := L1 / a
          have hz0 : z ≠ 0 := div_ne_zero hL1 ha0
          have hz1 : z ≠ 1 := fun h1 ↦ hL2 (by
            have hmul := congrArg (· * a) h1
            rw [div_mul_cancel₀ _ ha0, one_mul] at hmul
            simp only [L2, L1] at hmul ⊢; linear_combination hmul + a * h2)
          have hsum_tr : charTwoTrace 3 (a / L1) + charTwoTrace 3 (a / L2) = 1 := by
            have hs1 := charTwoTrace_three_add_inv_eq_one hcard hz0 hz1
            have hs2 := charTwoTrace_three_add_inv_eq_one hcard
              (fun h ↦ hz1 (CharTwo.add_eq_zero.mp h)) (fun h ↦ hz0 (by linear_combination h))
            rw [charTwoTrace_add, inv_div] at hs1
            have hz1_inv : (z + 1)⁻¹ = a / L2 := by
              rw [show z + 1 = L2 / a by simp only [z, L1, L2]; field_simp [ha0]; ring, inv_div]
            rw [charTwoTrace_add, charTwoTrace_add, htr1, hz1_inv] at hs2
            have hadd := congrArg₂ (· + ·) hs1 hs2
            rw [CharTwo.add_self_eq_zero] at hadd
            linear_combination hadd - charTwoTrace 3 z * h2 - h2
          rcases charTwoTrace_mem_zero_one hcard' (a / L1) with ht1 | ht1 <;>
            rcases charTwoTrace_mem_zero_one hcard' (a / L2) with ht2 | ht2
          · rw [ht1, ht2, add_zero] at hsum_tr; exact absurd hsum_tr zero_ne_one
          · simp [ht1, ht2]
          · simp [ht1, ht2]
          · rw [ht1, ht2, CharTwo.add_self_eq_zero] at hsum_tr; exact absurd hsum_tr zero_ne_one

/-- **Base case `q = 8`**: `ℱ_8` is a uniform-connected `1`-factorisation of `K_9^3`. -/
theorem isUniformConnectedOneFactorization_of_card_eq_eight {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hq : Fintype.card F % 3 = 2) (hcard : Fintype.card F = 8) :
    (complete 3 (OnePoint F)).IsUniformConnectedOneFactorization (chenLuFactorization hq) := by
  refine isUniformConnectedOneFactorization_of_card_eq_nine (by rw [card_onePoint_eq, hcard])
    (isOneFactorization_chenLuFactorization hq) fun F₁ hF₁ F₂ hF₂ hne ↦ ?_
  rcases mem_chenLuFactorization_iff.mp hF₁ with ⟨α₁, β₁, rfl⟩
  rcases mem_chenLuFactorization_iff.mp hF₂ with ⟨α₂, β₂, rfl⟩
  let σ : Equiv.Perm (OnePoint F) := MulAction.toPerm (affinePGL α₁⁻¹ (-((α₁ : F)⁻¹) * β₁))
  let α₀ : Fˣ := α₁⁻¹ * α₂
  let β₀ : F := (α₁ : F)⁻¹ * (β₂ - β₁)
  have h1 : (chenLuFactor hq α₁ β₁).mapEquiv σ = chenLuFactor hq 1 0 := by
    rw [chenLuFactor_mapEquiv_affinePGL, inv_mul_cancel]
    simp only [Units.val_inv_eq_inv_val]
    rw [show (α₁ : F)⁻¹ * β₁ + -((α₁ : F)⁻¹) * β₁ = 0 by ring]
  have h2 : (chenLuFactor hq α₂ β₂).mapEquiv σ = chenLuFactor hq α₀ β₀ := by
    rw [chenLuFactor_mapEquiv_affinePGL]
    simp only [Units.val_inv_eq_inv_val]
    rw [show (α₁ : F)⁻¹ * β₂ + -((α₁ : F)⁻¹) * β₁ = β₀ by simp [β₀]; ring]
  have hne0 : chenLuFactor hq α₀ β₀ ≠ chenLuFactor hq 1 0 := fun hEq ↦
    hne (mapEquiv_injective σ (h1.trans (hEq.symm.trans h2.symm)))
  rw [← pairOverlapNum_mapEquiv σ, h1, h2]
  exact pairOverlapNum_eq_two_of_card_eq_eight hq hcard α₀ β₀ hne0

/-- **Theorem 1.2 (`secondmain`, U1F classification)**: For a finite field `F` with
`Fintype.card F % 3 = 2`, the Chen–Lu family `ℱ_q` is a uniform `1`-factorisation of `K_{q+1}^3`
if and only if `Fintype.card F ∈ {2, 5, 8}`. -/
theorem isUniformOneFactorization_chenLuFactorization_iff {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hq : Fintype.card F % 3 = 2) :
    (complete 3 (OnePoint F)).IsUniformOneFactorization (chenLuFactorization hq) ↔
      Fintype.card F = 2 ∨ Fintype.card F = 5 ∨ Fintype.card F = 8 := by
  refine ⟨fun hU ↦ ?_, fun hq' ↦ ?_⟩
  · obtain ⟨p, _, n, hp, hcard⟩ := FiniteField.card' F
    set ℓ : ℕ := (n : ℕ)
    have hℓ : 1 ≤ ℓ := n.pos
    by_cases hp5 : 5 < p
    · exact absurd hU (not_isUniformOneFactorization_of_prime_gt_five hp hp5 hℓ hcard hq)
    · have hp_cases : p = 2 ∨ p = 3 ∨ p = 5 := by
        have hle : p ≤ 5 := by omega
        interval_cases p
        all_goals first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
          exact Or.inr (Or.inr rfl) | exact absurd hp (by decide)
      rcases hp_cases with rfl | rfl | rfl
      · have hodd : Odd ℓ := by
          by_contra hnot
          rcases Nat.not_odd_iff_even.mp hnot with ⟨k, hk⟩
          have hmod : 2 ^ ℓ % 3 = 1 := by rw [hk, ← two_mul, pow_mul, Nat.pow_mod]; norm_num
          rw [hcard] at hq; omega
        by_cases hℓ3 : 3 < ℓ
        · exact absurd hU (not_isUniformOneFactorization_of_two_pow_gt_three hodd hℓ3 hcard hq)
        · rcases hodd with ⟨k, hk⟩
          have hk_le : k ≤ 1 := by omega
          interval_cases k
          · left; rw [hcard, hk]; norm_num
          · right; right; rw [hcard, hk]; norm_num
      · exfalso
        have h3dvd : 3 ∣ 3 ^ ℓ := dvd_pow_self 3 (by omega)
        rw [hcard] at hq; omega
      · by_cases hℓ1 : 1 < ℓ
        · exact absurd hU (not_isUniformOneFactorization_of_five_pow hℓ1 hcard hq)
        · right; left; rw [hcard, show ℓ = 1 by omega, pow_one]
  · rcases hq' with h2 | h5 | h8
    · exact (isUniformConnectedOneFactorization_of_card_eq_two hq h2).isUniformOneFactorization
    · exact (isUniformConnectedOneFactorization_of_card_eq_five hq h5).isUniformOneFactorization
    · exact (isUniformConnectedOneFactorization_of_card_eq_eight hq h8).isUniformOneFactorization

/-- **Theorem 1.2 (`secondmain`)**: For a finite field `F` with `Fintype.card F % 3 = 2`, the
Chen–Lu `1`-factorisation `ℱ_q` of `K_{q+1}^3` is a uniform `1`-factorisation if and only if
`Fintype.card F ∈ {2, 5, 8}`, and in every such case it is a uniform-connected
`1`-factorisation. -/
theorem theorem_secondmain {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F % 3 = 2) :
    ((complete 3 (OnePoint F)).IsUniformOneFactorization (chenLuFactorization hq) ↔
        Fintype.card F = 2 ∨ Fintype.card F = 5 ∨ Fintype.card F = 8) ∧
      ((complete 3 (OnePoint F)).IsUniformOneFactorization (chenLuFactorization hq) →
        (complete 3 (OnePoint F)).IsUniformConnectedOneFactorization
          (chenLuFactorization hq)) := by
  refine ⟨isUniformOneFactorization_chenLuFactorization_iff hq, fun hU ↦ ?_⟩
  rcases (isUniformOneFactorization_chenLuFactorization_iff hq).mp hU with h2 | h5 | h8
  · exact isUniformConnectedOneFactorization_of_card_eq_two hq h2
  · exact isUniformConnectedOneFactorization_of_card_eq_five hq h5
  · exact isUniformConnectedOneFactorization_of_card_eq_eight hq h8

end BaseCasesAndMainTheorem

end Papers.arxiv_2307_13196
