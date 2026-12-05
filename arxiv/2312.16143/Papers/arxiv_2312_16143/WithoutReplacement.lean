module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierfrancesco Beneventano, "On the
   Trajectories of SGD Without Replacement", arXiv:2312.16143 (v1),
   https://arxiv.org/abs/2312.16143. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_16143.Defs
public import Papers.arxiv_2312_16143.Schedules

import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi

/-!
# Expectations Under Sampling Without Replacement

This module formalizes expectations under sampling without replacement:

- equivalence between uniform injective `k`-tuples (`withoutReplacementTuples`,
  `wrTupleExpectation`), uniform `k`-subsets with random permutations (`wrSubsetPermExpectation`),
  and sequential sampling without replacement (`wrSeqExpectation`);
- the bridge from mini-batch schedules (`wrExpectation`) to point tuples (`wrTupleExpectation`)
  for multilinear, scalar, continuous-linear-map, and inner-product observables;
- `wrTupleExpectation_add`, `wrTupleExpectation_sub`, `wrTupleExpectation_smul`,
  `wrTupleExpectation_const`, `wrTupleExpectation_linear_apply`.

All declarations live strictly in `namespace Papers.arxiv_2312_16143`.
-/

@[expose] public section

noncomputable section

open Finset Function
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2312_16143

/-! ### Equivalence of Sampling Models and Mini-Batch Bridge -/

section SamplingModels

variable {Z : Type*}

/-- The finite set of all injective `k`-tuples with entries in `D`. -/
def withoutReplacementTuples [DecidableEq Z] (D : Finset Z) (k : ℕ) : Finset (Fin k → Z) :=
  (Fintype.piFinset fun _ : Fin k => D).filter fun z => ∀ i j : Fin k, z i = z j → i = j

/-- Defining formula for `withoutReplacementTuples`. -/
theorem withoutReplacementTuples_def [DecidableEq Z] (D : Finset Z) (k : ℕ) :
    withoutReplacementTuples D k =
      (Fintype.piFinset fun _ : Fin k => D).filter
        fun z => ∀ i j : Fin k, z i = z j → i = j := rfl

/-- Membership characterization for `withoutReplacementTuples`. -/
theorem mem_withoutReplacementTuples [DecidableEq Z] {D : Finset Z} {k : ℕ} {z : Fin k → Z} :
    z ∈ withoutReplacementTuples D k ↔ (∀ i, z i ∈ D) ∧ Function.Injective z := by
  simp [withoutReplacementTuples_def, Function.Injective]

/-- Uniform expectation over injective `k`-tuples drawn without replacement from `D`. -/
def wrTupleExpectation [DecidableEq Z] {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : Finset Z) (k : ℕ) (F : (Fin k → Z) → V) : V :=
  empAvg (withoutReplacementTuples D k) F

/-- Defining formula for `wrTupleExpectation`. -/
theorem wrTupleExpectation_def [DecidableEq Z] {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : Finset Z) (k : ℕ) (F : (Fin k → Z) → V) :
    wrTupleExpectation D k F = empAvg (withoutReplacementTuples D k) F := rfl

/-- Sequential without-replacement expectation obtained by drawing `z 0 ∈ D`, `z 1 ∈ D \ {z 0}`,
and so on up to `k` draws. -/
def wrSeqExpectation [DecidableEq Z] {V : Type*} [AddCommGroup V] [Module ℝ V] :
    Finset Z → ∀ k : ℕ, ((Fin k → Z) → V) → V
  | _, 0, F => F Fin.elim0
  | D, k + 1, F => empAvg D fun z =>
      wrSeqExpectation (D.erase z) k (fun rest => F (Fin.cons z rest))

/-- Zero-step sequential sampling evaluates `F Fin.elim0`. -/
@[simp]
theorem wrSeqExpectation_zero [DecidableEq Z] {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : Finset Z) (F : (Fin 0 → Z) → V) : wrSeqExpectation D 0 F = F Fin.elim0 := rfl

/-- One-step recursion for sequential sampling without replacement. -/
theorem wrSeqExpectation_succ [DecidableEq Z] {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : Finset Z) (k : ℕ) (F : (Fin (k + 1) → Z) → V) :
    wrSeqExpectation D (k + 1) F =
      empAvg D fun z => wrSeqExpectation (D.erase z) k (fun rest => F (Fin.cons z rest)) := rfl

/-- Uniform expectation obtained by choosing a `k`-element subset `S ⊆ D` uniformly and
applying a uniformly random permutation `σ : Equiv.Perm (Fin k)` to a canonical enumeration. -/
def wrSubsetPermExpectation {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : Finset Z) (k : ℕ) (F : (Fin k → Z) → V) : V :=
  empAvg (D.powersetCard k) fun S =>
    if hS : S.card = k then
      shuffleExpectation k fun σ =>
        F fun i => ((Fintype.equivFinOfCardEq (by simp [hS] : Fintype.card S = k)).symm (σ i)).1
    else 0

/-- Defining formula for `wrSubsetPermExpectation`. -/
theorem wrSubsetPermExpectation_def {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : Finset Z) (k : ℕ) (F : (Fin k → Z) → V) :
    wrSubsetPermExpectation D k F =
      empAvg (D.powersetCard k) fun S =>
        if hS : S.card = k then
          shuffleExpectation k fun σ =>
            F fun i =>
              ((Fintype.equivFinOfCardEq (by simp [hS] : Fintype.card S = k)).symm (σ i)).1
        else 0 := rfl

private theorem withoutReplacementTuples_zero [DecidableEq Z] (D : Finset Z) :
    withoutReplacementTuples D 0 = {Fin.elim0} := by
  ext z; simp only [mem_withoutReplacementTuples, Finset.mem_singleton]
  exact ⟨fun _ => funext fun i => i.elim0, fun h => h ▸ ⟨fun i => i.elim0, fun i => i.elim0⟩⟩

private theorem sum_withoutReplacementTuples_succ [DecidableEq Z] {V : Type*}
    [AddCommMonoid V] (D : Finset Z) (k : ℕ) (F : (Fin (k + 1) → Z) → V) :
    ∑ z ∈ withoutReplacementTuples D (k + 1), F z =
      ∑ z₀ ∈ D, ∑ rest ∈ withoutReplacementTuples (D.erase z₀) k, F (Fin.cons z₀ rest) := by
  rw [← Finset.sum_sigma D (fun z₀ => withoutReplacementTuples (D.erase z₀) k)
    (fun p => F (Fin.cons (α := fun _ => Z) p.1 p.2))]
  refine Finset.sum_bij (fun z _ => ⟨z 0, Fin.tail z⟩) ?_ ?_ ?_ (fun _ _ => by simp)
  · intro z hz; rw [mem_withoutReplacementTuples] at hz
    exact Finset.mem_sigma.mpr ⟨hz.1 0, mem_withoutReplacementTuples.mpr ⟨fun i =>
      Finset.mem_erase.mpr ⟨fun h => Fin.succ_ne_zero i (hz.2 h), hz.1 i.succ⟩,
      fun _ _ hij => Fin.succ_injective _ (hz.2 hij)⟩⟩
  · intro z₁ _ z₂ _ h; ext i; cases i using Fin.cases with
    | zero => exact congrArg Sigma.fst h
    | succ j => exact congrArg (fun p : (x : Z) × (Fin k → Z) => p.2 j) h
  · intro ⟨z₀, rest⟩ hp; rw [Finset.mem_sigma, mem_withoutReplacementTuples] at hp
    refine ⟨Fin.cons z₀ rest, mem_withoutReplacementTuples.mpr ⟨fun i => ?_, fun i j hij => ?_⟩,
      by ext <;> simp⟩
    · cases i using Fin.cases with
      | zero => exact hp.1
      | succ j => exact (Finset.mem_erase.mp (hp.2.1 j)).2
    · cases i using Fin.cases with
      | zero => cases j using Fin.cases with
        | zero => rfl | succ j' => exact ((Finset.mem_erase.mp (hp.2.1 j')).1 hij.symm).elim
      | succ i' => cases j using Fin.cases with
        | zero => exact ((Finset.mem_erase.mp (hp.2.1 i')).1 hij).elim
        | succ j' => exact congrArg Fin.succ (hp.2.2 hij)

/-- The number of injective `k`-tuples in `D` equals `∏ i ∈ Finset.range k, (D.card - i)`. -/
theorem withoutReplacementTuples_card [DecidableEq Z] (D : Finset Z) (k : ℕ) :
    (withoutReplacementTuples D k).card = ∏ i ∈ Finset.range k, (D.card - i) := by
  induction k generalizing D with
  | zero => rw [withoutReplacementTuples_zero, Finset.card_singleton, Finset.prod_range_zero]
  | succ k ih =>
    have hsum := sum_withoutReplacementTuples_succ D k (fun _ => (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsum
    have hinner : ∀ z₀ ∈ D, (withoutReplacementTuples (D.erase z₀) k).card =
        ∏ i ∈ Finset.range k, (D.card - (i + 1)) := fun z₀ hz₀ => by
      rw [ih (D.erase z₀), Finset.card_erase_of_mem hz₀]
      exact Finset.prod_congr rfl fun i _ => by omega
    rw [hsum, Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul,
      Finset.prod_range_succ', Nat.sub_zero, mul_comm]

/-- Whenever `k ≤ D.card`, at least one injective `k`-tuple in `D` exists. -/
theorem withoutReplacementTuples_nonempty [DecidableEq Z] {D : Finset Z} {k : ℕ}
    (hk : k ≤ D.card) : (withoutReplacementTuples D k).Nonempty := by
  rw [← Finset.card_pos, withoutReplacementTuples_card]
  exact Finset.prod_pos fun i hi => by rw [Finset.mem_range] at hi; omega

/-- Additivity of `wrTupleExpectation`. -/
theorem wrTupleExpectation_add [DecidableEq Z] {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : Finset Z) (k : ℕ) (F G : (Fin k → Z) → V) :
    wrTupleExpectation D k (fun z => F z + G z) =
      wrTupleExpectation D k F + wrTupleExpectation D k G := empAvg_add _ F G

/-- Subtraction of `wrTupleExpectation`. -/
theorem wrTupleExpectation_sub [DecidableEq Z] {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : Finset Z) (k : ℕ) (F G : (Fin k → Z) → V) :
    wrTupleExpectation D k (fun z => F z - G z) =
      wrTupleExpectation D k F - wrTupleExpectation D k G := empAvg_sub _ F G

/-- Scalar homogeneity of `wrTupleExpectation`. -/
theorem wrTupleExpectation_smul [DecidableEq Z] {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : Finset Z) (k : ℕ) (a : ℝ) (F : (Fin k → Z) → V) :
    wrTupleExpectation D k (fun z => a • F z) = a • wrTupleExpectation D k F := empAvg_smul _ a F

/-- `wrTupleExpectation` of a constant equals that constant when `k ≤ D.card`. -/
theorem wrTupleExpectation_const [DecidableEq Z] {V : Type*} [AddCommGroup V] [Module ℝ V]
    {D : Finset Z} {k : ℕ} (hk : k ≤ D.card) (c : V) :
    wrTupleExpectation D k (fun _ => c) = c :=
  empAvg_const _ (withoutReplacementTuples_nonempty hk) c

/-- Linear maps commute with `wrTupleExpectation`. -/
theorem wrTupleExpectation_linear_apply [DecidableEq Z] {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (T : V →ₗ[ℝ] W) (D : Finset Z) (k : ℕ) (F : (Fin k → Z) → V) :
    T (wrTupleExpectation D k F) = wrTupleExpectation D k (fun z => T (F z)) :=
  empAvg_linear_apply T _ F

/-- Equivalence of sequential sampling without replacement and uniform sampling over injective
`k`-tuples. -/
theorem wrSeqExpectation_eq_wrTupleExpectation [DecidableEq Z] {V : Type*}
    [AddCommGroup V] [Module ℝ V] (D : Finset Z) (k : ℕ) (F : (Fin k → Z) → V) :
    wrSeqExpectation D k F = wrTupleExpectation D k F := by
  induction k generalizing D with
  | zero =>
    rw [wrSeqExpectation_zero, wrTupleExpectation_def, empAvg_def, withoutReplacementTuples_zero,
      Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, inv_one, one_smul]
  | succ k ih =>
    rw [wrSeqExpectation_succ]; simp_rw [ih]
    by_cases hD : D.Nonempty
    · let m : ℕ := ∏ i ∈ Finset.range k, (D.card - (i + 1))
      have hm_eq : (withoutReplacementTuples D (k + 1)).card = D.card * m := by
        rw [withoutReplacementTuples_card, Finset.prod_range_succ', Nat.sub_zero, mul_comm]
      have hrew : ∑ z₀ ∈ D, wrTupleExpectation (D.erase z₀) k (fun rest => F (Fin.cons z₀ rest)) =
          (m : ℝ)⁻¹ • ∑ z₀ ∈ D, ∑ rest ∈ withoutReplacementTuples (D.erase z₀) k,
            F (Fin.cons z₀ rest) := by
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun z₀ hz₀ => ?_
        have hc : (withoutReplacementTuples (D.erase z₀) k).card = m := by
          rw [withoutReplacementTuples_card, Finset.card_erase_of_mem hz₀]
          exact Finset.prod_congr rfl fun i _ => by omega
        rw [wrTupleExpectation_def, empAvg_def, hc]
      rw [empAvg_def, wrTupleExpectation_def, empAvg_def, sum_withoutReplacementTuples_succ,
        hm_eq, hrew, smul_smul, Nat.cast_mul, mul_inv_rev, mul_comm (m : ℝ)⁻¹]
    · rw [Finset.not_nonempty_iff_eq_empty] at hD; subst hD
      have h0 : withoutReplacementTuples (∅ : Finset Z) (k + 1) = ∅ := by
        ext z; simp [mem_withoutReplacementTuples]
      rw [wrTupleExpectation_def, h0, empAvg_empty, empAvg_empty]

private def tupleFromSubsetPerm {k : ℕ} (S : Finset Z) (hS : S.card = k)
    (σ : Equiv.Perm (Fin k)) : Fin k → Z :=
  fun i => ((Fintype.equivFinOfCardEq (by simp [hS] : Fintype.card S = k)).symm (σ i)).1

/-- Equivalence of subset-plus-permutation sampling and uniform sampling over injective
`k`-tuples. -/
theorem wrSubsetPermExpectation_eq_wrTupleExpectation [DecidableEq Z] {V : Type*}
    [AddCommGroup V] [Module ℝ V] (D : Finset Z) (k : ℕ) (F : (Fin k → Z) → V) :
    wrSubsetPermExpectation D k F = wrTupleExpectation D k F := by
  by_cases hk : k ≤ D.card
  · have hsum : ∑ p ∈ (D.powersetCard k).attach ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin k))),
        F (tupleFromSubsetPerm p.1.1 (Finset.mem_powersetCard.mp p.1.2).2 p.2) =
        ∑ z ∈ withoutReplacementTuples D k, F z := by
      refine Finset.sum_bij
        (fun p _ => tupleFromSubsetPerm p.1.1 (Finset.mem_powersetCard.mp p.1.2).2 p.2)
        ?_ ?_ ?_ (fun _ _ => rfl)
      · intro ⟨⟨S, hS⟩, σ⟩ _; have hS' := Finset.mem_powersetCard.mp hS
        exact mem_withoutReplacementTuples.mpr
          ⟨fun i => hS'.1 (((Fintype.equivFinOfCardEq
              (by simp [hS'.2] : Fintype.card S = k)).symm (σ i)).2),
            fun _ _ hij =>
              σ.injective ((Fintype.equivFinOfCardEq _).symm.injective (Subtype.ext hij))⟩
      · intro ⟨⟨S₁, h1⟩, σ₁⟩ _ ⟨⟨S₂, h2⟩, σ₂⟩ _ heq
        have him : ∀ (S : Finset Z) (hS : S.card = k) (σ : Equiv.Perm (Fin k)),
            Finset.univ.image (tupleFromSubsetPerm S hS σ) = S := fun S hS σ => by
          ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, tupleFromSubsetPerm]
          let e := (Fintype.equivFinOfCardEq (by simp [hS] : Fintype.card S = k)).symm
          exact ⟨fun ⟨i, hi⟩ => hi ▸ (e (σ i)).2, fun hx => ⟨σ.symm (e.symm ⟨x, hx⟩), by
            change (e (σ (σ.symm (e.symm ⟨x, hx⟩)))).1 = x; simp⟩⟩
        have hSeq : S₁ = S₂ := by
          rw [← him S₁ (Finset.mem_powersetCard.mp h1).2 σ₁,
            ← him S₂ (Finset.mem_powersetCard.mp h2).2 σ₂, heq]
        subst hSeq
        exact Prod.ext (Subtype.ext rfl) (Equiv.ext fun i =>
          (Fintype.equivFinOfCardEq _).symm.injective (Subtype.ext (congrFun heq i)))
      · intro z hz; rw [mem_withoutReplacementTuples] at hz
        let S := Finset.univ.image z
        have hSc : S.card = k := by rw [Finset.card_image_of_injective _ hz.2, Finset.card_fin]
        let g : Fin k → S := fun i => ⟨z i, Finset.mem_image_of_mem z (Finset.mem_univ i)⟩
        have hb : Function.Bijective g := (Fintype.bijective_iff_injective_and_card g).mpr
          ⟨fun _ _ hij => hz.2 (congrArg Subtype.val hij), by simp [hSc]⟩
        let eS : Fin k ≃ S := (Fintype.equivFinOfCardEq (by simp [hSc] : Fintype.card S = k)).symm
        refine ⟨(⟨S, Finset.mem_powersetCard.mpr ⟨fun x hx => by
            rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact hz.1 i, hSc⟩⟩,
            (Equiv.ofBijective g hb).trans eS.symm),
          Finset.mem_product.mpr ⟨Finset.mem_attach _ _, Finset.mem_univ _⟩, ?_⟩
        ext i; simp only [tupleFromSubsetPerm, Equiv.trans_apply]
        change (eS (eS.symm ⟨z i, _⟩)).1 = z i; simp
    have hcard : (D.powersetCard k).card * k.factorial = (withoutReplacementTuples D k).card := by
      rw [Finset.card_powersetCard, withoutReplacementTuples_card, mul_comm,
        ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
    have hinner : ∑ S ∈ D.powersetCard k,
        (if hS : S.card = k then
          shuffleExpectation k fun σ => F (tupleFromSubsetPerm S hS σ) else 0) =
        (k.factorial : ℝ)⁻¹ •
          ∑ p ∈ (D.powersetCard k).attach ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin k))),
            F (tupleFromSubsetPerm p.1.1 (Finset.mem_powersetCard.mp p.1.2).2 p.2) := by
      rw [Finset.sum_product, Finset.smul_sum, ← Finset.sum_attach (D.powersetCard k)]
      exact Finset.sum_congr rfl fun ⟨S, hS⟩ _ => by
        simp [(Finset.mem_powersetCard.mp hS).2, shuffleExpectation_def]
    rw [wrSubsetPermExpectation_def, empAvg_def]
    change _ • ∑ S ∈ D.powersetCard k, (if hS : S.card = k then
        shuffleExpectation k fun σ => F (tupleFromSubsetPerm S hS σ) else 0) = _
    rw [hinner, smul_smul, hsum, ← mul_inv, ← Nat.cast_mul, hcard, wrTupleExpectation_def,
      empAvg_def]
  · have h1 : D.powersetCard k = ∅ := Finset.powersetCard_eq_empty.mpr (Nat.lt_of_not_le hk)
    have h2 : withoutReplacementTuples D k = ∅ := by
      rw [← Finset.card_eq_zero, withoutReplacementTuples_card]
      exact Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_of_not_le hk)) (by omega)
    rw [wrSubsetPermExpectation_def, h1, empAvg_empty, wrTupleExpectation_def, h2, empAvg_empty]

private theorem map_swap_eq_self [DecidableEq Z] {D : Finset Z} {a b : Z}
    (ha : a ∈ D) (hb : b ∈ D) : D.map (Equiv.swap a b).toEmbedding = D := by
  ext x; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  have hswap : ∀ y ∈ D, Equiv.swap a b y ∈ D := fun y hy => by
    by_cases h1 : y = a; · simp [h1, hb]
    by_cases h2 : y = b; · simp [h2, ha]
    simp [Equiv.swap_apply_of_ne_of_ne h1 h2, hy]
  exact ⟨fun ⟨y, hy, h⟩ => h ▸ hswap y hy, fun hx => ⟨_, hswap x hx, Equiv.swap_apply_self a b x⟩⟩

private theorem exists_perm_map_eq_and_comp [DecidableEq Z] {D : Finset Z} {m : ℕ}
    {z₁ z₂ : Fin m → Z} (hz₁ : z₁ ∈ withoutReplacementTuples D m)
    (hz₂ : z₂ ∈ withoutReplacementTuples D m) :
    ∃ σ : Equiv.Perm Z,
      D.map σ.toEmbedding = D ∧ (∀ x ∉ D, σ x = x) ∧ (∀ j, σ (z₁ j) = z₂ j) := by
  induction m generalizing D with
  | zero => exact ⟨Equiv.refl Z, by simp, fun _ _ => rfl, fun j => j.elim0⟩
  | succ m ih =>
    rw [mem_withoutReplacementTuples] at hz₁ hz₂
    let a := z₁ 0; let b := z₂ 0; let τ := Equiv.swap a b
    have haD : a ∈ D := hz₁.1 0; have hbD : b ∈ D := hz₂.1 0
    have hτ_D : D.map τ.toEmbedding = D := map_swap_eq_self haD hbD
    have hz₁' : (fun j => τ (z₁ j.succ)) ∈ withoutReplacementTuples (D.erase b) m :=
      mem_withoutReplacementTuples.mpr ⟨fun j => Finset.mem_erase.mpr
        ⟨fun heq => Fin.succ_ne_zero j
            (hz₁.2 (τ.injective (heq.trans (Equiv.swap_apply_left a b).symm))),
          by rw [← hτ_D]; exact Finset.mem_map_of_mem _ (hz₁.1 j.succ)⟩,
        fun _ _ hij => Fin.succ_injective _ (hz₁.2 (τ.injective hij))⟩
    have hz₂' : (fun j => z₂ j.succ) ∈ withoutReplacementTuples (D.erase b) m :=
      mem_withoutReplacementTuples.mpr ⟨fun j => Finset.mem_erase.mpr
        ⟨fun heq => Fin.succ_ne_zero j (hz₂.2 heq), hz₂.1 j.succ⟩,
        fun _ _ hij => Fin.succ_injective _ (hz₂.2 hij)⟩
    obtain ⟨ρ, hρ_erase, hρ_out, hρ_eq⟩ := ih hz₁' hz₂'
    have hρ_b : ρ b = b := hρ_out b (Finset.notMem_erase b D)
    have hρ_D : D.map ρ.toEmbedding = D := by
      conv_lhs => rw [← Finset.insert_erase hbD]
      rw [Finset.map_insert, Equiv.coe_toEmbedding, hρ_b, hρ_erase, Finset.insert_erase hbD]
    refine ⟨τ.trans ρ, by
        rw [show (τ.trans ρ).toEmbedding = τ.toEmbedding.trans ρ.toEmbedding from rfl,
          ← Finset.map_map, hτ_D, hρ_D],
      fun x hx => by
        have hτx : τ x = x :=
          Equiv.swap_apply_of_ne_of_ne (fun h => hx (h ▸ haD)) (fun h => hx (h ▸ hbD))
        simp [hτx, hρ_out x fun h => hx (Finset.mem_erase.mp h).2],
      fun j => by cases j using Fin.cases with
        | zero => simp [τ, a, b, hρ_b]
        | succ j' => simpa using hρ_eq j'⟩

private def mapSchedPerm (σ : Equiv.Perm Z) {k : ℕ} (B : Fin k → Finset Z) : Fin k → Finset Z :=
  fun i => (B i).map σ.toEmbedding

private theorem mapSchedPerm_mem_wr {σ : Equiv.Perm Z} {D : Finset Z}
    (hσD : D.map σ.toEmbedding = D) {k b : ℕ} {B : Fin k → Finset Z}
    (hB : B ∈ withoutReplacementSchedules D k b) :
    mapSchedPerm σ B ∈ withoutReplacementSchedules D k b := by
  rw [mem_withoutReplacementSchedules] at hB ⊢
  refine ⟨fun i => ⟨by rw [← hσD]; exact Finset.map_subset_map.mpr (hB.1 i).1,
      by simp [mapSchedPerm, (hB.1 i).2]⟩, fun i j hij => Finset.disjoint_left.mpr fun x h1 h2 => by
    simp only [mapSchedPerm, Finset.mem_map, Equiv.coe_toEmbedding] at h1 h2
    rcases h1 with ⟨y₁, hy₁, rfl⟩; rcases h2 with ⟨y₂, hy₂, hy⟩
    exact Finset.disjoint_left.mp (hB.2 hij) hy₁ ((σ.injective hy) ▸ hy₂)⟩

private theorem sum_wr_perm_eq_local {V : Type*} [AddCommMonoid V]
    {D : Finset Z} {k b : ℕ} (σ : Equiv.Perm Z) (hσD : D.map σ.toEmbedding = D)
    (F : (Fin k → Finset Z) → V) :
    ∑ B ∈ withoutReplacementSchedules D k b, F (mapSchedPerm σ B) =
      ∑ B ∈ withoutReplacementSchedules D k b, F B := by
  refine Finset.sum_bij (fun B _ => mapSchedPerm σ B) (fun _ hB => mapSchedPerm_mem_wr hσD hB)
    (fun B₁ _ B₂ _ h => by
      ext i z; simpa [mapSchedPerm] using Finset.ext_iff.mp (congrFun h i) (σ z))
    (fun B hB => by
      have hpres : ∀ x, σ x ∈ D ↔ x ∈ D := fun x => by
        simpa [Finset.mem_map] using (Finset.ext_iff.mp hσD (σ x)).symm
      have hσinv : D.map σ.symm.toEmbedding = D := by
        ext z; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
        exact ⟨fun ⟨w, hw, h⟩ => h ▸ (hpres (σ.symm w)).mp (by simpa using hw),
          fun hz => ⟨σ z, (hpres z).mpr hz, σ.symm_apply_apply z⟩⟩
      exact ⟨mapSchedPerm σ.symm B, mapSchedPerm_mem_wr hσinv hB, by ext i z; simp [mapSchedPerm]⟩)
    fun _ _ => rfl

private theorem piFinset_card_of_mem_wr {D : Finset Z} {k b m : ℕ}
    {B : Fin k → Finset Z} (hB : B ∈ withoutReplacementSchedules D k b) (ι : Fin m → Fin k) :
    (Fintype.piFinset (B ∘ ι)).card = b ^ m := by
  rw [Fintype.card_piFinset]
  exact (Finset.prod_congr rfl fun j _ => ((mem_withoutReplacementSchedules.mp hB).1 (ι j)).2).trans
    (by simp)

/-- Batch-to-tuple expectation bridge for an arbitrary embedding `ι : Fin m ↪ Fin k`: averaging a
function `G : (Fin m → Z) → V` over `Fintype.piFinset (B ∘ ι)` under `wrExpectation D k b`
equals `wrTupleExpectation D m G`. -/
theorem wrExpectation_emb_empAvg_piFinset [DecidableEq Z] {V : Type*}
    [AddCommGroup V] [Module ℝ V] {D : Finset Z} {k b m : ℕ}
    (hb : 1 ≤ b) (hkb : k * b ≤ D.card) (ι : Fin m ↪ Fin k) (G : (Fin m → Z) → V) :
    wrExpectation D k b (fun B => empAvg (Fintype.piFinset (B ∘ ι)) G) =
      wrTupleExpectation D m G := by
  classical
  have hm : m ≤ k := by simpa using Fintype.card_le_of_injective ι ι.injective
  have hmk : m ≤ D.card := hm.trans (Nat.le_trans (Nat.le_mul_of_pos_right k hb) hkb)
  have hS := withoutReplacementSchedules_nonempty hkb
  have hT := withoutReplacementTuples_nonempty hmk
  have hS_ne : ((withoutReplacementSchedules D k b).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hS.card_ne_zero
  have hT_ne : ((withoutReplacementTuples D m).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.card_ne_zero
  have hb_ne : ((b ^ m : ℕ) : ℝ) ≠ 0 := by positivity
  have hpi_sub : ∀ B ∈ withoutReplacementSchedules D k b,
      Fintype.piFinset (B ∘ ι) ⊆ withoutReplacementTuples D m := fun B hB z hz => by
    rw [Fintype.mem_piFinset] at hz; have hB' := mem_withoutReplacementSchedules.mp hB
    refine mem_withoutReplacementTuples.mpr ⟨fun j => (hB'.1 (ι j)).1 (hz j), fun i j hij => ?_⟩
    by_contra hne; exact Finset.disjoint_left.mp (hB'.2 (ι.injective.ne hne)) (hz i) (hij ▸ hz j)
  let count (z : Fin m → Z) : ℕ :=
    ((withoutReplacementSchedules D k b).filter fun B => z ∈ Fintype.piFinset (B ∘ ι)).card
  have hcount_eq : ∀ z₁ ∈ withoutReplacementTuples D m, ∀ z₂ ∈ withoutReplacementTuples D m,
      count z₁ = count z₂ := fun z₁ hz₁ z₂ hz₂ => by
    obtain ⟨σ, hσD, _, hσz⟩ := exists_perm_map_eq_and_comp hz₁ hz₂
    have hmem : ∀ B, (z₂ ∈ Fintype.piFinset (mapSchedPerm σ B ∘ ι)) ↔
        (z₁ ∈ Fintype.piFinset (B ∘ ι)) := fun B => by
      simp only [Fintype.mem_piFinset, Function.comp_apply, mapSchedPerm, Finset.mem_map,
        Equiv.coe_toEmbedding]
      refine forall_congr' fun j => ?_; rw [← hσz j]
      exact ⟨fun ⟨y, hy, hy'⟩ => (σ.injective hy') ▸ hy, fun hj => ⟨z₁ j, hj, rfl⟩⟩
    calc count z₁
        = ∑ B ∈ withoutReplacementSchedules D k b,
            if z₁ ∈ Fintype.piFinset (B ∘ ι) then 1 else 0 := by
          simp only [count, Finset.card_filter]
      _ = ∑ B ∈ withoutReplacementSchedules D k b,
            if z₂ ∈ Fintype.piFinset (mapSchedPerm σ B ∘ ι) then 1 else 0 :=
          Finset.sum_congr rfl fun B _ => by simp only [hmem B]
      _ = ∑ B ∈ withoutReplacementSchedules D k b,
            if z₂ ∈ Fintype.piFinset (B ∘ ι) then 1 else 0 :=
          sum_wr_perm_eq_local σ hσD (fun B => if z₂ ∈ Fintype.piFinset (B ∘ ι) then 1 else 0)
      _ = count z₂ := by simp only [count, Finset.card_filter]
  obtain ⟨z₀, hz₀⟩ := hT
  have hfilt_eq : ∀ B ∈ withoutReplacementSchedules D k b,
      (withoutReplacementTuples D m).filter (· ∈ Fintype.piFinset (B ∘ ι)) =
        Fintype.piFinset (B ∘ ι) := fun B hB =>
    Finset.ext fun z => ⟨fun h => (Finset.mem_filter.mp h).2,
      fun hz => Finset.mem_filter.mpr ⟨hpi_sub B hB hz, hz⟩⟩
  have hcount_sum : (withoutReplacementTuples D m).card * count z₀ =
      (withoutReplacementSchedules D k b).card * b ^ m := by
    calc (withoutReplacementTuples D m).card * count z₀
        = ∑ z ∈ withoutReplacementTuples D m, count z := by
          rw [← smul_eq_mul, ← Finset.sum_const]
          exact (Finset.sum_congr rfl fun z hz => hcount_eq z hz z₀ hz₀).symm
      _ = ∑ B ∈ withoutReplacementSchedules D k b, ∑ z ∈ withoutReplacementTuples D m,
            if z ∈ Fintype.piFinset (B ∘ ι) then 1 else 0 := by
          simp_rw [count, Finset.card_filter]; exact Finset.sum_comm
      _ = ∑ B ∈ withoutReplacementSchedules D k b, (Fintype.piFinset (B ∘ ι)).card :=
          Finset.sum_congr rfl fun B hB => by
            rw [← Finset.sum_filter, hfilt_eq B hB, Finset.sum_const, smul_eq_mul, mul_one]
      _ = (withoutReplacementSchedules D k b).card * b ^ m := by
          rw [Finset.sum_congr rfl fun B hB => piFinset_card_of_mem_wr hB ι, Finset.sum_const,
            smul_eq_mul]
  have hcoeff : ((withoutReplacementSchedules D k b).card : ℝ)⁻¹ * ((b ^ m : ℕ) : ℝ)⁻¹ *
      (count z₀ : ℝ) = ((withoutReplacementTuples D m).card : ℝ)⁻¹ := by
    have hcast : ((withoutReplacementTuples D m).card : ℝ) * (count z₀ : ℝ) =
        ((withoutReplacementSchedules D k b).card : ℝ) * ((b ^ m : ℕ) : ℝ) := by
      exact_mod_cast hcount_sum
    field_simp; linarith
  have hsum_inner : ∑ B ∈ withoutReplacementSchedules D k b,
        empAvg (Fintype.piFinset (B ∘ ι)) G =
      ((b ^ m : ℕ) : ℝ)⁻¹ • ∑ B ∈ withoutReplacementSchedules D k b,
        ∑ z ∈ withoutReplacementTuples D m, if z ∈ Fintype.piFinset (B ∘ ι) then G z else 0 := by
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun B hB => by
      rw [empAvg_def, piFinset_card_of_mem_wr hB ι, ← Finset.sum_filter, hfilt_eq B hB]
  rw [wrExpectation_def, empAvg_def, hsum_inner, smul_smul, Finset.sum_comm, Finset.smul_sum]
  calc _ = ∑ z ∈ withoutReplacementTuples D m,
          (((withoutReplacementSchedules D k b).card : ℝ)⁻¹ * ((b ^ m : ℕ) : ℝ)⁻¹ *
            (count z₀ : ℝ)) • G z :=
        Finset.sum_congr rfl fun z hz => by
          rw [← Finset.sum_filter, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ,
            show ((withoutReplacementSchedules D k b).filter
              (fun B => z ∈ Fintype.piFinset (B ∘ ι))).card = count z from rfl,
            hcount_eq z hz z₀ hz₀, smul_smul]
    _ = wrTupleExpectation D m G := by
        rw [← Finset.smul_sum, hcoeff, wrTupleExpectation_def, empAvg_def]

/-- Full-tuple batch-to-point expectation bridge (`ι = Embedding.refl (Fin k)`). -/
theorem wrExpectation_empAvg_piFinset [DecidableEq Z] {V : Type*}
    [AddCommGroup V] [Module ℝ V] {D : Finset Z} {k b : ℕ}
    (hb : 1 ≤ b) (hkb : k * b ≤ D.card) (G : (Fin k → Z) → V) :
    wrExpectation D k b (fun B => empAvg (Fintype.piFinset B) G) = wrTupleExpectation D k G :=
  wrExpectation_emb_empAvg_piFinset hb hkb (Embedding.refl (Fin k)) G

/-- Multilinear batch-to-tuple bridge for an arbitrary embedding `ι : Fin m ↪ Fin k`. -/
theorem wrExpectation_emb_multilinear [DecidableEq Z] {m : ℕ}
    {V : Fin m → Type*} [∀ j, AddCommGroup (V j)] [∀ j, Module ℝ (V j)]
    {W : Type*} [AddCommGroup W] [Module ℝ W]
    {D : Finset Z} {k b : ℕ} (hb : 1 ≤ b) (hkb : k * b ≤ D.card)
    (ι : Fin m ↪ Fin k) (M : (∀ j, V j) →ₘₗ[ℝ] W) (g : ∀ j : Fin m, Z → V j) :
    wrExpectation D k b (fun B => M fun j => empAvg (B (ι j)) (g j)) =
      wrTupleExpectation D m (fun z => M fun j => g j (z j)) := by
  have hbridge : wrExpectation D k b (fun B => M fun j => empAvg (B (ι j)) (g j)) =
      wrExpectation D k b (fun B => empAvg (Fintype.piFinset (B ∘ ι))
        (fun z => M fun j => g j (z j))) := by
    rw [wrExpectation_def, empAvg_def, wrExpectation_def, empAvg_def]; congr 1
    refine Finset.sum_congr rfl fun B hB => ?_
    have hsmul : (fun j : Fin m => empAvg (B (ι j)) (g j)) =
        fun j : Fin m => (b : ℝ)⁻¹ • ∑ z ∈ B (ι j), g j z := by
      ext1 j; rw [empAvg_def, ((mem_withoutReplacementSchedules.mp hB).1 (ι j)).2]
    rw [hsmul, M.map_smul_univ, M.map_sum_finset, empAvg_def, piFinset_card_of_mem_wr hB ι,
      Finset.prod_const, Finset.card_fin, RingHom.id_apply, inv_pow, ← Nat.cast_pow]; rfl
  rw [hbridge]; exact wrExpectation_emb_empAvg_piFinset hb hkb ι _

/-- Scalar product bridge from mini-batches of size `b` to injective `k`-tuples. -/
theorem wrExpectation_prod_empAvg [DecidableEq Z] {D : Finset Z} {k b : ℕ}
    (hb : 1 ≤ b) (hkb : k * b ≤ D.card) (f : Fin k → Z → ℝ) :
    wrExpectation D k b (fun B => ∏ i : Fin k, empAvg (B i) (f i)) =
      wrTupleExpectation D k (fun z => ∏ i : Fin k, f i (z i)) := by
  simpa [MultilinearMap.mkPiAlgebra_apply] using wrExpectation_emb_multilinear hb hkb
    (Embedding.refl (Fin k)) (MultilinearMap.mkPiAlgebra ℝ (Fin k) ℝ) f

/-- Non-commutative ordered product bridge for continuous linear operators along `ι`. -/
theorem wrExpectation_clm_prod_empAvg [DecidableEq Z] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {D : Finset Z} {k b m : ℕ}
    (hb : 1 ≤ b) (hkb : k * b ≤ D.card) (ι : Fin m ↪ Fin k) (T : Fin m → Z → (E →L[ℝ] E)) :
    wrExpectation D k b (fun B => (List.ofFn fun j : Fin m => empAvg (B (ι j)) (T j)).prod) =
      wrTupleExpectation D m (fun z => (List.ofFn fun j : Fin m => T j (z j)).prod) := by
  simpa using
    wrExpectation_emb_multilinear hb hkb ι (MultilinearMap.mkPiAlgebraFin ℝ m (E →L[ℝ] E)) T

private theorem sum_piFinset_snoc {V : Type*} [AddCommMonoid V]
    {m : ℕ} (S : Fin (m + 1) → Finset Z) (H : (Fin (m + 1) → Z) → V) :
    ∑ z ∈ Fintype.piFinset S, H z =
      ∑ z' ∈ Fintype.piFinset (S ∘ Fin.castSucc), ∑ x ∈ S (Fin.last m), H (Fin.snoc z' x) := by
  rw [← Finset.sum_product (Fintype.piFinset (S ∘ Fin.castSucc)) (S (Fin.last m))
    (fun p => H (Fin.snoc p.1 p.2))]
  refine Finset.sum_bij (fun z _ => (fun j => z j.castSucc, z (Fin.last m)))
    (fun z hz => by rw [Fintype.mem_piFinset] at hz
                    exact Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun j => hz _, hz _⟩)
    (fun _ _ _ _ h => by ext i; cases i using Fin.lastCases with
      | last => exact congrArg Prod.snd h | cast j => exact congrFun (congrArg Prod.fst h) j)
    (fun ⟨z', x⟩ hp => by
      rw [Finset.mem_product, Fintype.mem_piFinset] at hp
      refine ⟨Fin.snoc z' x, Fintype.mem_piFinset.mpr fun i => ?_, by ext <;> simp⟩
      cases i using Fin.lastCases with | last => simpa using hp.2 | cast j => simpa using hp.1 j)
    (fun _ _ => by congr 1; ext i; cases i using Fin.lastCases with | last => simp | cast j => simp)

private theorem sum_piFinset_cons {V : Type*} [AddCommMonoid V]
    {m : ℕ} (S : Fin (m + 1) → Finset Z) (H : (Fin (m + 1) → Z) → V) :
    ∑ z ∈ Fintype.piFinset S, H z =
      ∑ x ∈ S 0, ∑ z' ∈ Fintype.piFinset (S ∘ Fin.succ), H (Fin.cons x z') := by
  rw [← Finset.sum_product (S 0) (Fintype.piFinset (S ∘ Fin.succ)) (fun p => H (Fin.cons p.1 p.2))]
  refine Finset.sum_bij (fun z _ => (z 0, Fin.tail z))
    (fun z hz => by
      rw [Fintype.mem_piFinset] at hz
      exact Finset.mem_product.mpr ⟨hz 0, Fintype.mem_piFinset.mpr fun j => hz j.succ⟩)
    (fun z₁ _ z₂ _ h => by
      rw [← Fin.cons_self_tail z₁, ← Fin.cons_self_tail z₂]
      exact congrArg₂ Fin.cons (congrArg Prod.fst h) (congrArg Prod.snd h))
    (fun ⟨x, z'⟩ hp => by
      rw [Finset.mem_product, Fintype.mem_piFinset] at hp
      refine ⟨Fin.cons x z', Fintype.mem_piFinset.mpr fun i => ?_, by ext <;> simp⟩
      cases i using Fin.cases with | zero => simpa using hp.1 | succ j => simpa using hp.2 j)
    (fun _ _ => by simp [Fin.cons_self_tail])

private theorem clm_prod_empAvg_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k m b : ℕ} {B : Fin k → Finset Z} {ι : Fin m → Fin k}
    (hB : ∀ j, (B (ι j)).card = b) (T : Fin m → Z → (E →L[ℝ] E)) :
    (List.ofFn fun j : Fin m => empAvg (B (ι j)) (T j)).prod =
      ((b : ℝ) ^ m)⁻¹ • ∑ z ∈ Fintype.piFinset (B ∘ ι),
        (List.ofFn fun j : Fin m => T j (z j)).prod := by
  let M := MultilinearMap.mkPiAlgebraFin ℝ m (E →L[ℝ] E)
  have hfn : (fun j : Fin m => empAvg (B (ι j)) (T j)) =
      fun j : Fin m => (b : ℝ)⁻¹ • ∑ x ∈ B (ι j), T j x :=
    funext fun j => by rw [empAvg_def, hB j]
  have h1 : (List.ofFn fun j : Fin m => empAvg (B (ι j)) (T j)).prod =
      M fun j => (b : ℝ)⁻¹ • ∑ x ∈ B (ι j), T j x := by
    simp only [M, MultilinearMap.mkPiAlgebraFin_apply, hfn]
  rw [h1, M.map_smul_univ, M.map_sum_finset, Finset.prod_const, Finset.card_fin,
    RingHom.id_apply, inv_pow]; rfl

private theorem clm_prod_apply_empAvg_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k m b : ℕ} {B : Fin k → Finset Z} {ι : Fin (m + 1) → Fin k}
    (hB : ∀ j, (B (ι j)).card = b) (T : Fin m → Z → (E →L[ℝ] E)) (u : Z → E) :
    (List.ofFn fun j : Fin m => empAvg (B (ι j.castSucc)) (T j)).prod
        (empAvg (B (ι (Fin.last m))) u) =
      ((b : ℝ) ^ (m + 1))⁻¹ • ∑ z ∈ Fintype.piFinset (B ∘ ι),
        (List.ofFn fun j : Fin m => T j (z j.castSucc)).prod (u (z (Fin.last m))) := by
  rw [clm_prod_empAvg_eq (fun j => hB j.castSucc) T, empAvg_def, hB (Fin.last m)]
  simp only [smul_apply, map_smul, map_sum, FunLike.coe_sum, Finset.sum_apply]
  rw [← Finset.smul_sum, smul_smul, ← mul_inv, ← pow_succ' (b : ℝ) m,
    sum_piFinset_snoc (B ∘ ι), Finset.sum_comm]
  congr 1; exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z' _ => by
    simp [Fin.snoc_castSucc, Fin.snoc_last]

/-- Non-commutative CLM-product applied to a batch-averaged vector under `wrExpectation`. -/
theorem wrExpectation_clm_prod_apply_empAvg [DecidableEq Z] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {D : Finset Z} {k b m : ℕ}
    (hb : 1 ≤ b) (hkb : k * b ≤ D.card) (ι : Fin (m + 1) ↪ Fin k)
    (T : Fin m → Z → (E →L[ℝ] E)) (u : Z → E) :
    wrExpectation D k b (fun B =>
        (List.ofFn fun j : Fin m => empAvg (B (ι j.castSucc)) (T j)).prod
          (empAvg (B (ι (Fin.last m))) u)) =
      wrTupleExpectation D (m + 1) (fun z =>
        (List.ofFn fun j : Fin m => T j (z j.castSucc)).prod (u (z (Fin.last m)))) := by
  have hbridge : wrExpectation D k b (fun B =>
        (List.ofFn fun j : Fin m => empAvg (B (ι j.castSucc)) (T j)).prod
          (empAvg (B (ι (Fin.last m))) u)) =
      wrExpectation D k b (fun B => empAvg (Fintype.piFinset (B ∘ ι))
        (fun z => (List.ofFn fun j : Fin m => T j (z j.castSucc)).prod (u (z (Fin.last m))))) := by
    rw [wrExpectation_def, empAvg_def, wrExpectation_def, empAvg_def]; congr 1
    refine Finset.sum_congr rfl fun B hB => ?_
    rw [clm_prod_apply_empAvg_eq (fun j => ((mem_withoutReplacementSchedules.mp hB).1 (ι j)).2) T u,
      empAvg_def, piFinset_card_of_mem_wr hB ι, Nat.cast_pow]
  rw [hbridge]; exact wrExpectation_emb_empAvg_piFinset hb hkb ι _

/-- Inner product of a batch-averaged vector against a CLM-product applied to a batch-averaged
vector under `wrExpectation`. -/
theorem wrExpectation_inner_clm_prod_empAvg [DecidableEq Z] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {D : Finset Z} {k b m : ℕ}
    (hb : 1 ≤ b) (hkb : k * b ≤ D.card) (ι : Fin (m + 2) ↪ Fin k)
    (v : Z → E) (T : Fin m → Z → (E →L[ℝ] E)) (u : Z → E) :
    wrExpectation D k b (fun B =>
        ⟪empAvg (B (ι 0)) v,
          (List.ofFn fun j : Fin m => empAvg (B (ι j.succ.castSucc)) (T j)).prod
            (empAvg (B (ι (Fin.last (m + 1)))) u)⟫) =
      wrTupleExpectation D (m + 2) (fun z =>
        ⟪v (z 0),
          (List.ofFn fun j : Fin m => T j (z j.succ.castSucc)).prod
            (u (z (Fin.last (m + 1))))⟫) := by
  have hbridge : wrExpectation D k b (fun B =>
        ⟪empAvg (B (ι 0)) v,
          (List.ofFn fun j : Fin m => empAvg (B (ι j.succ.castSucc)) (T j)).prod
            (empAvg (B (ι (Fin.last (m + 1)))) u)⟫) =
      wrExpectation D k b (fun B => empAvg (Fintype.piFinset (B ∘ ι))
        (fun z => ⟪v (z 0),
          (List.ofFn fun j : Fin m => T j (z j.succ.castSucc)).prod
            (u (z (Fin.last (m + 1))))⟫)) := by
    rw [wrExpectation_def, empAvg_def, wrExpectation_def, empAvg_def]; congr 1
    refine Finset.sum_congr rfl fun B hB => ?_
    have hB' := (mem_withoutReplacementSchedules.mp hB).1
    let ι' : Fin (m + 1) → Fin k := fun j => ι j.succ
    have hright := clm_prod_apply_empAvg_eq (B := B) (ι := ι') (fun j => (hB' (ι' j)).2) T u
    simp_rw [← Fin.succ_castSucc, ← Fin.succ_last]
    rw [empAvg_def, (hB' (ι 0)).2, hright, real_inner_smul_left, real_inner_smul_right,
      sum_inner, empAvg_def, piFinset_card_of_mem_wr hB ι, smul_eq_mul]
    simp_rw [inner_sum]; rw [sum_piFinset_cons (B ∘ ι), ← mul_assoc,
      show (b : ℝ)⁻¹ * ((b : ℝ) ^ (m + 1))⁻¹ = ((b ^ (m + 2) : ℕ) : ℝ)⁻¹ by
        rw [← mul_inv, ← pow_succ' (b : ℝ) (m + 1), Nat.cast_pow]]
    congr 1
  rw [hbridge]; exact wrExpectation_emb_empAvg_piFinset hb hkb ι _

end SamplingModels


end Papers.arxiv_2312_16143
