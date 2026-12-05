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

public import Mathlib.Order.Partition.Finpartition
public import Papers.arxiv_2312_16143.Defs
public import Papers.arxiv_2312_16143.WithoutReplacement

import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Basic

/-!
# Chain Conditional Expectation Identity (`lemma:chain_cond_exp`)

This module formalizes the Möbius-inversion / set-partition product expectation identity for
sampling without replacement from Pierfrancesco Beneventano, *"On the Trajectories of SGD Without
Replacement"* (`arXiv:2312.16143v1`, Lemma `lemma:chain_cond_exp`):

- `injTuples` and `sum_injTuples_prod`: exact inclusion-exclusion / `Finpartition` product
  identity over injective tuples with values in any commutative ring `R`,
- `finpartition_empty_eq`, `sum_finpartition_factorial`: unique partition of `∅` and sum of
  `∏ B ∈ P.parts, (B.card - 1)!` equal to `s.card !`,
- `wrTupleExpectation_prod_subset`, `wrTupleExpectation_prod_eq_finpartition`: exact repaired
  expectation product formula with `(B.card - 1)!` weights and `∏ i < k, n / (n - i)` prefactor,
- `k = 1, 2, 3` non-commutative multilinear/CLM specializations,
- compiling counterexamples (`lemma_chain_cond_exp_perm_counterexample`,
  `lemma_chain_cond_exp_missing_factorial_counterexample`,
  `lemma_chain_cond_exp_upper_bound_counterexample`).

All declarations live strictly in `namespace Papers.arxiv_2312_16143`.
-/

@[expose] public section

noncomputable section

open Finset Function
open scoped BigOperators

namespace Papers.arxiv_2312_16143

/-! ### Chain Conditional Expectation -/

section ChainCondExp

variable {Z α : Type*}

/-- Expectation over without-replacement `k`-tuples equals the inverse falling factorial times the
sum over injective `k`-tuples. -/
theorem wrTupleExpectation_eq_falling_factorial_inv_mul_sum [DecidableEq Z]
    {V : Type*} [AddCommGroup V] [Module ℝ V] (D : Finset Z) (k : ℕ) (F : (Fin k → Z) → V) :
    wrTupleExpectation D k F =
      (∏ i ∈ Finset.range k, ((D.card : ℝ) - i))⁻¹ • ∑ z ∈ withoutReplacementTuples D k, F z := by
  rw [wrTupleExpectation_def, empAvg_def, withoutReplacementTuples_card]
  by_cases hk : k ≤ D.card
  · rw [show ((∏ i ∈ Finset.range k, (D.card - i) : ℕ) : ℝ) =
        ∏ i ∈ Finset.range k, ((D.card : ℝ) - i) by
      rw [Nat.cast_prod]
      exact Finset.prod_congr rfl fun i hi => Nat.cast_sub (by rw [Finset.mem_range] at hi; omega)]
  · have hlt : D.card < k := Nat.lt_of_not_le hk
    rw [Finset.prod_eq_zero (Finset.mem_range.mpr hlt) (Nat.sub_self _),
      Finset.prod_eq_zero (Finset.mem_range.mpr hlt) (sub_self _)]; simp

/-- The finite set of all injective functions from `s` into `D`. -/
def injTuples [DecidableEq α] [DecidableEq Z] (s : Finset α) (D : Finset Z) : Finset (s → Z) :=
  (Fintype.piFinset fun _ : s => D).filter fun z => ∀ i j : s, z i = z j → i = j

/-- Defining formula for `injTuples`. -/
theorem injTuples_def [DecidableEq α] [DecidableEq Z] (s : Finset α) (D : Finset Z) :
    injTuples s D = (Fintype.piFinset fun _ : s => D).filter
      fun z => ∀ i j : s, z i = z j → i = j := rfl

/-- Membership characterization for `injTuples`. -/
theorem mem_injTuples [DecidableEq α] [DecidableEq Z] {s : Finset α} {D : Finset Z} {z : s → Z} :
    z ∈ injTuples s D ↔ (∀ i : s, z i ∈ D) ∧ Function.Injective z := by
  simp [injTuples_def, Function.Injective]

private theorem injTuples_empty [DecidableEq α] [DecidableEq Z] (D : Finset Z) :
    injTuples (∅ : Finset α) D = {fun i => (Finset.notMem_empty _ i.2).elim} := by
  ext z; simp only [mem_injTuples, Finset.mem_singleton]
  exact ⟨fun _ => funext fun i => (Finset.notMem_empty _ i.2).elim, fun h =>
    h ▸ ⟨fun i => (Finset.notMem_empty _ i.2).elim, fun i => (Finset.notMem_empty _ i.2).elim⟩⟩

private theorem sum_injTuples_insert [DecidableEq α] [DecidableEq Z] {V : Type*}
    [AddCommMonoid V] {a : α} {s : Finset α} (ha : a ∉ s) (D : Finset Z)
    (F : (↥(insert a s) → Z) → V) :
    ∑ z ∈ injTuples (insert a s) D, F z =
      ∑ x ∈ D, ∑ z' ∈ injTuples s (D.erase x),
        F fun i =>
          if h : i.1 = a then x else z' ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩ := by
  rw [← Finset.sum_sigma D (fun x => injTuples s (D.erase x)) (fun p => F fun i =>
    if h : i.1 = a then p.1 else p.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩)]
  refine Finset.sum_bij (fun z _ => ⟨z ⟨a, Finset.mem_insert_self a s⟩,
      fun i => z ⟨i.1, Finset.mem_insert_of_mem i.2⟩⟩) ?_ ?_ ?_ fun z _ => ?_
  · intro z hz; rw [mem_injTuples] at hz
    exact Finset.mem_sigma.mpr ⟨hz.1 _, mem_injTuples.mpr ⟨fun i => Finset.mem_erase.mpr
      ⟨fun h => ha (Subtype.mk.inj (hz.2 h) ▸ i.2), hz.1 _⟩,
      fun _ _ hij => Subtype.ext (Subtype.mk.inj (hz.2 hij))⟩⟩
  · intro z₁ _ z₂ _ h; ext i; by_cases hia : i.1 = a
    · exact (congrArg z₁ (Subtype.ext hia)).trans
        ((congrArg Sigma.fst h).trans (congrArg z₂ (Subtype.ext hia.symm)))
    · exact congrFun (congrArg (fun p : (x : Z) × (s → Z) => fun i : s => p.2 i) h)
        ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left hia⟩
  · intro ⟨x, z'⟩ hp; rw [Finset.mem_sigma, mem_injTuples] at hp
    let z : ↥(insert a s) → Z := fun i =>
      if h : i.1 = a then x else z' ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
    refine ⟨z, mem_injTuples.mpr ⟨fun i => ?_, fun i j hij => ?_⟩,
      Sigma.ext (by simp [z]) (heq_of_eq (funext fun i => by
        have hia : i.1 ≠ a := fun h => ha (h ▸ i.2); simp [z, hia]))⟩
    · dsimp only [z]; split_ifs
      · exact hp.1
      · exact (Finset.mem_erase.mp (hp.2.1 _)).2
    · dsimp only [z] at hij; by_cases hi : i.1 = a <;> by_cases hj : j.1 = a
      · exact Subtype.ext (hi.trans hj.symm)
      · simp only [hi, hj, ↓reduceDIte] at hij
        exact ((Finset.mem_erase.mp (hp.2.1 _)).1 hij.symm).elim
      · simp only [hi, hj, ↓reduceDIte] at hij
        exact ((Finset.mem_erase.mp (hp.2.1 _)).1 hij).elim
      · simp only [hi, hj, ↓reduceDIte] at hij; exact Subtype.ext (Subtype.mk.inj (hp.2.2 hij))
  · congr 1; ext i; by_cases hia : i.1 = a
    · simp [show i = ⟨a, Finset.mem_insert_self a s⟩ from Subtype.ext hia]
    · simp [hia]

/-- Number of injective functions from `s` into `D`. -/
theorem injTuples_card [DecidableEq α] [DecidableEq Z] (s : Finset α) (D : Finset Z) :
    (injTuples s D).card = ∏ i ∈ Finset.range s.card, (D.card - i) := by
  classical
  induction s using Finset.induction_on generalizing D with
  | empty => rw [injTuples_empty, Finset.card_singleton, Finset.card_empty, Finset.prod_range_zero]
  | @insert a s ha ih =>
    have hsum := sum_injTuples_insert ha D (fun _ => (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsum
    have hinner : ∀ x ∈ D, (injTuples s (D.erase x)).card =
        ∏ i ∈ Finset.range s.card, (D.card - (i + 1)) := fun x hx => by
      rw [ih (D.erase x), Finset.card_erase_of_mem hx]
      exact Finset.prod_congr rfl fun i _ => by omega
    rw [hsum, Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul,
      Finset.card_insert_of_notMem ha, Finset.prod_range_succ', Nat.sub_zero, mul_comm]

/-- Unique partition of the empty finset. -/
theorem finpartition_empty_eq [DecidableEq α] (P : Finpartition (∅ : Finset α)) :
    P = (Finpartition.empty (Finset α) : Finpartition (∅ : Finset α)) :=
  Finpartition.ext (P.parts_eq_empty_iff.mpr rfl)

private theorem sum_finpartition_empty [DecidableEq α] {M : Type*} [AddCommMonoid M]
    (f : Finpartition (∅ : Finset α) → M) :
    ∑ P : Finpartition (∅ : Finset α), f P = f (Finpartition.empty (Finset α)) :=
  Finset.sum_eq_single (Finpartition.empty (Finset α))
    (fun P _ hP => (hP (finpartition_empty_eq P)).elim) (fun h => (h (Finset.mem_univ _)).elim)

private theorem sum_finpartition_insert [DecidableEq α] {a : α} {s : Finset α} (ha : a ∉ s)
    {M : Type*} [AddCommMonoid M] (F : Finset (Finset α) → M) :
    ∑ Q : Finpartition (insert a s), F Q.parts =
      ∑ U ∈ s.powerset, ∑ P : Finpartition (s \ U), F (insert (insert a U) P.parts) := by
  classical
  let g : Finpartition (insert a s) → Finset α := fun Q => Q.part a \ {a}
  have hg : ∀ Q ∈ (Finset.univ : Finset (Finpartition (insert a s))), g Q ∈ s.powerset :=
    fun Q _ => Finset.mem_powerset.mpr fun x hx => by
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hx
      exact (Finset.mem_insert.mp (Q.le (Q.part_mem.mpr (Finset.mem_insert_self a s))
        hx.1)).resolve_left hx.2
  rw [← Finset.sum_fiberwise_of_maps_to hg]
  refine Finset.sum_congr rfl fun U hU => ?_
  have hU_sub : U ⊆ s := Finset.mem_powerset.mp hU
  refine Finset.sum_bij (fun Q hQ => by
    have hgQ : Q.part a \ {a} = U := (Finset.mem_filter.mp hQ).2
    have hB₀ : Q.part a ∈ Q.parts := Q.part_mem.mpr (Finset.mem_insert_self a s)
    refine Q.ofSubset (Finset.erase_subset (Q.part a) Q.parts) ?_
    ext x; simp only [Finset.mem_sup, id_eq, Finset.mem_erase, Finset.mem_sdiff, ← hgQ]
    exact ⟨fun ⟨p, ⟨hpne, hp⟩, hxp⟩ =>
        ⟨(Finset.mem_insert.mp (Q.le hp hxp)).resolve_left
            (fun h => by subst h; exact hpne (Q.part_eq_of_mem hp hxp).symm),
          fun hxB => hpne (Q.eq_of_mem_parts hp hB₀ hxp hxB.1)⟩,
      fun ⟨hxs, hxU⟩ => let ⟨p, hp, hxp⟩ := Q.exists_mem (Finset.mem_insert_of_mem hxs)
        ⟨p, ⟨fun heq => hxU ⟨heq ▸ hxp, fun h => ha (Finset.mem_singleton.mp h ▸ hxs)⟩, hp⟩, hxp⟩⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun Q₁ hQ₁ Q₂ hQ₂ heq => by
      have hg1 : Q₁.part a \ {a} = U := (Finset.mem_filter.mp hQ₁).2
      have hg2 : Q₂.part a \ {a} = U := (Finset.mem_filter.mp hQ₂).2
      have hpart_eq : Q₁.part a = Q₂.part a := by
        ext x; by_cases hxa : x = a
        · simp [hxa, Q₁.mem_part (Finset.mem_insert_self a s),
            Q₂.mem_part (Finset.mem_insert_self a s)]
        · simpa [Finset.mem_sdiff, hxa] using congrArg (x ∈ ·) (hg1.trans hg2.symm)
      ext p; by_cases hp : p = Q₁.part a
      · simp [hp, Q₁.part_mem.mpr (Finset.mem_insert_self a s),
          hpart_eq ▸ Q₂.part_mem.mpr (Finset.mem_insert_self a s)]
      · simpa [Finset.mem_erase, hp, hpart_eq ▸ hp] using
          congrArg (p ∈ ·) (congrArg Finpartition.parts heq))
    (fun P _ => by
      have hdisj : Disjoint (s \ U) (insert a U) := Finset.disjoint_left.mpr fun x h1 h2 => by
        rw [Finset.mem_sdiff] at h1
        exact (Finset.mem_insert.mp h2).elim (fun h => ha (h ▸ h1.1)) h1.2
      have hsup : (s \ U) ⊔ insert a U = insert a s := by
        ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert]
        exact ⟨fun h => h.elim (fun h1 => Or.inr h1.1) fun h2 =>
            h2.elim Or.inl fun hr => Or.inr (hU_sub hr),
          fun h => h.elim (fun h1 => Or.inr (Or.inl h1)) fun h2 =>
            if hr : x ∈ U then Or.inr (Or.inr hr) else Or.inl ⟨h2, hr⟩⟩
      let Q := P.extend (Finset.insert_ne_empty a U) hdisj hsup
      have hQa : Q.part a = insert a U :=
        Q.part_eq_of_mem (by simp [Q]) (Finset.mem_insert_self a U)
      refine ⟨Q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        ext x; simp only [g, hQa, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨h, hne⟩ => h.resolve_left hne,
          fun hx => ⟨Or.inr hx, fun h => ha (hU_sub (h ▸ hx))⟩⟩⟩, ?_⟩
      ext p; simp only [Finpartition.ofSubset_parts, Finset.mem_erase, Q, Finpartition.extend_parts,
        Finset.mem_insert, hQa]
      exact ⟨fun ⟨hne, h⟩ => h.resolve_left hne, fun hp =>
        ⟨fun heq => ha (Finset.mem_sdiff.mp (P.le hp (heq ▸ Finset.mem_insert_self a U))).1,
          Or.inr hp⟩⟩)
    (fun Q hQ => by
      have hgQ : Q.part a \ {a} = U := (Finset.mem_filter.mp hQ).2
      have hinsert : insert a U = Q.part a := by
        rw [← hgQ]; ext x; simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
        exact ⟨fun h => h.elim (fun hx => hx ▸ Q.mem_part (Finset.mem_insert_self a s)) And.left,
          fun hx => if hxa : x = a then Or.inl hxa else Or.inr ⟨hx, hxa⟩⟩
      congr 1; rw [Finpartition.ofSubset_parts, hinsert,
        Finset.insert_erase (Q.part_mem.mpr (Finset.mem_insert_self a s))])

private theorem sum_finpartition_powerset [DecidableEq α] (s : Finset α)
    {M : Type*} [AddCommMonoid M] (F : Finset (Finset α) × Finset (Finset α) → M) :
    (∑ P : Finpartition s, ∑ T ∈ P.parts.powerset, F (T, P.parts \ T)) =
      ∑ U ∈ s.powerset, ∑ P₁ : Finpartition U, ∑ P₂ : Finpartition (s \ U),
        F (P₁.parts, P₂.parts) := by
  classical
  rw [← Finset.sum_sigma (Finset.univ : Finset (Finpartition s)) (fun P => P.parts.powerset)
    (fun p => F (p.2, p.1.parts \ p.2))]
  have hmaps : ∀ p ∈ (Finset.univ : Finset (Finpartition s)).sigma (fun P => P.parts.powerset),
      p.2.sup id ∈ s.powerset := fun ⟨P, T⟩ hp =>
    Finset.mem_powerset.mpr (Finset.sup_le fun b hb =>
      P.le (Finset.mem_powerset.mp (Finset.mem_sigma.mp hp).2 hb))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun U hU => ?_
  have hU_sub : U ⊆ s := Finset.mem_powerset.mp hU
  rw [← Finset.sum_product (Finset.univ : Finset (Finpartition U))
    (Finset.univ : Finset (Finpartition (s \ U))) (fun p => F (p.1.parts, p.2.parts))]
  refine Finset.sum_bij (fun ⟨P, T⟩ hp => by
    have hmem := Finset.mem_filter.mp hp
    have hT : T ⊆ P.parts := Finset.mem_powerset.mp (Finset.mem_sigma.mp hmem.1).2
    refine (P.ofSubset hT hmem.2, P.ofSubset (Finset.sdiff_subset (s := P.parts) (t := T)) ?_)
    ext x; simp only [Finset.mem_sup, id_eq, Finset.mem_sdiff, ← hmem.2]
    exact ⟨fun ⟨p, ⟨hpP, hpT⟩, hxp⟩ => ⟨P.le hpP hxp,
        fun ⟨q, hqT, hxq⟩ => hpT (P.eq_of_mem_parts hpP (hT hqT) hxp hxq ▸ hqT)⟩,
      fun ⟨hxs, hxU⟩ => let ⟨p, hpP, hxp⟩ := P.exists_mem hxs
        ⟨p, ⟨hpP, fun hpT => hxU ⟨p, hpT, hxp⟩⟩, hxp⟩⟩)
    (fun _ _ => Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
    (fun ⟨P₁, T₁⟩ h1 ⟨P₂, T₂⟩ h2 heq => by
      have hT₁ := Finset.mem_powerset.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp h1).1).2
      have hT₂ := Finset.mem_powerset.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp h2).1).2
      have hT : T₁ = T₂ := congrArg (fun p => p.1.parts) heq
      have hD : P₁.parts \ T₁ = P₂.parts \ T₂ := congrArg (fun p => p.2.parts) heq
      have hP : P₁ = P₂ := by
        ext q; by_cases hq : q ∈ T₁
        · exact ⟨fun _ => hT₂ (hT ▸ hq), fun _ => hT₁ hq⟩
        · exact ⟨fun h => Finset.sdiff_subset (hD ▸ Finset.mem_sdiff.mpr ⟨h, hq⟩),
            fun h => Finset.sdiff_subset (hD.symm ▸ Finset.mem_sdiff.mpr ⟨h, hT ▸ hq⟩)⟩
      subst hP; subst hT; rfl)
    (fun ⟨P₁, P₂⟩ _ => by
      have hdisj : ∀ p ∈ P₁.parts, ∀ q ∈ P₂.parts, Disjoint p q := fun p hp q hq =>
        Finset.disjoint_left.mpr fun x hxp hxq =>
          (Finset.mem_sdiff.mp (P₂.le hq hxq)).2 (P₁.le hp hxp)
      let P : Finpartition s :=
        { parts := P₁.parts ∪ P₂.parts
          supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun p hp q hq hpq => by
            rcases Finset.mem_union.mp hp with hp₁ | hp₂ <;>
              rcases Finset.mem_union.mp hq with hq₁ | hq₂
            · exact P₁.disjoint hp₁ hq₁ hpq
            · exact hdisj p hp₁ q hq₂
            · exact (hdisj q hq₁ p hp₂).symm
            · exact P₂.disjoint hp₂ hq₂ hpq
          sup_parts := by
            rw [Finset.sup_union, P₁.sup_parts, P₂.sup_parts]
            exact Finset.union_sdiff_of_subset hU_sub
          bot_notMem := fun h => (Finset.mem_union.mp h).elim P₁.bot_notMem P₂.bot_notMem }
      have hdisj_parts : Disjoint P₁.parts P₂.parts := Finset.disjoint_left.mpr fun p hp₁ hp₂ => by
        obtain ⟨x, hxp⟩ := P₁.nonempty_of_mem_parts hp₁
        exact (Finset.mem_sdiff.mp (P₂.le hp₂ hxp)).2 (P₁.le hp₁ hxp)
      refine ⟨⟨P, P₁.parts⟩, Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
        Finset.mem_powerset.mpr Finset.subset_union_left⟩, P₁.sup_parts⟩, ?_⟩
      exact Prod.ext (Finpartition.ext (by simp [P]))
        (Finpartition.ext (by simp [P, Finset.union_sdiff_cancel_left hdisj_parts])))
    (fun _ _ => rfl)

/-- Sum over all finite partitions of `s` of `∏ B ∈ P.parts, (B.card - 1)!` equals `s.card !`. -/
theorem sum_finpartition_factorial [DecidableEq α] (s : Finset α) :
    ∑ P : Finpartition s, ∏ B ∈ P.parts, (B.card - 1).factorial = s.card.factorial := by
  classical
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    cases n with
    | zero => rw [Finset.card_eq_zero] at hn; subst hn; rw [sum_finpartition_empty]; simp
    | succ n =>
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
      let s' := s.erase a; have ha' : a ∉ s' := Finset.notMem_erase a s
      have hs'_card : s'.card = n := by rw [Finset.card_erase_of_mem ha, hn]; omega
      rw [← Finset.insert_erase ha,
        sum_finpartition_insert ha' (fun parts => ∏ B ∈ parts, (B.card - 1).factorial)]
      have hstep : ∀ U ∈ s'.powerset,
          (∑ P : Finpartition (s' \ U), ∏ B ∈ insert (insert a U) P.parts, (B.card - 1).factorial) =
            U.card.factorial * (s' \ U).card.factorial := fun U hU => by
        have haU : a ∉ U := fun h => ha' (Finset.mem_powerset.mp hU h)
        have hP : ∀ P : Finpartition (s' \ U),
            (∏ B ∈ insert (insert a U) P.parts, (B.card - 1).factorial) =
              U.card.factorial * ∏ B ∈ P.parts, (B.card - 1).factorial := fun P => by
          have hsub : insert a U ∉ P.parts := fun h =>
            ha' (Finset.mem_sdiff.mp (P.le h (Finset.mem_insert_self a U))).1
          rw [Finset.prod_insert hsub, Finset.card_insert_of_notMem haU, Nat.add_sub_cancel]
        rw [Finset.sum_congr rfl fun P _ => hP P, ← Finset.mul_sum,
          ih (s' \ U).card (Nat.lt_succ_of_le (hs'_card ▸ Finset.card_le_card Finset.sdiff_subset))
            (s' \ U) rfl]
      have hpow : s'.powerset = (Finset.range (s'.card + 1)).biUnion s'.powersetCard := by
        ext U; simp only [Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
          Finset.mem_powersetCard]
        exact ⟨fun h => ⟨U.card, Nat.lt_succ_of_le (Finset.card_le_card h), h, rfl⟩,
          fun ⟨_, _, h, _⟩ => h⟩
      have hchoose : ∀ k ∈ Finset.range (s'.card + 1),
          (∑ U ∈ s'.powersetCard k, U.card.factorial * (s' \ U).card.factorial) =
            s'.card.factorial := fun k hk => by
        have hk' : k ≤ s'.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hU_eq : ∀ U ∈ s'.powersetCard k, U.card.factorial * (s' \ U).card.factorial =
            k.factorial * (s'.card - k).factorial := fun U hU => by
          have hU' := Finset.mem_powersetCard.mp hU
          rw [Finset.card_sdiff_of_subset hU'.1, hU'.2]
        rw [Finset.sum_congr rfl hU_eq, Finset.sum_const, Finset.card_powersetCard, smul_eq_mul,
          ← Nat.mul_assoc]
        exact Nat.choose_mul_factorial_mul_factorial hk'
      rw [Finset.sum_congr rfl hstep, hpow,
        Finset.sum_biUnion (fun i _ j _ hij => Finset.disjoint_left.mpr fun U h1 h2 =>
          hij ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)),
        Finset.sum_congr rfl hchoose, Finset.sum_const, Finset.card_range, smul_eq_mul,
        hs'_card, Nat.factorial_succ]

/-- Exact Möbius-inversion / `Finpartition` product identity over injective tuples from any finite
set `s : Finset α` into `D` with values in an arbitrary commutative ring `R`. -/
theorem sum_injTuples_prod [DecidableEq α] [DecidableEq Z] {R : Type*} [CommRing R]
    (s : Finset α) (D : Finset Z) (f : α → Z → R) :
    ∑ z ∈ injTuples s D, ∏ i : s, f i.1 (z i) =
      ∑ P : Finpartition s,
        (∏ B ∈ P.parts, (-1 : R) ^ (B.card - 1) * ((B.card - 1).factorial : R)) *
          ∏ B ∈ P.parts, ∑ x ∈ D, ∏ i ∈ B, f i x := by
  classical
  let w : Finset α → R := fun B => (-1 : R) ^ (B.card - 1) * ((B.card - 1).factorial : R)
  let A : Finset α → R := fun B => ∑ x ∈ D, ∏ i ∈ B, f i x
  change ∑ z ∈ injTuples s D, ∏ i : s, f i.1 (z i) =
    ∑ P : Finpartition s, (∏ B ∈ P.parts, w B) * ∏ B ∈ P.parts, A B
  induction s using Finset.induction_on generalizing D with
  | empty => rw [injTuples_empty, Finset.sum_singleton, sum_finpartition_empty]; simp
  | @insert a s ha ih =>
    have hsplit : ∑ z ∈ injTuples (insert a s) D, ∏ i : ↥(insert a s), f i.1 (z i) =
        ∑ x ∈ D, f a x * ∑ z' ∈ injTuples s (D.erase x), ∏ i : s, f i.1 (z' i) := by
      rw [sum_injTuples_insert ha]; refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z' _ => ?_
      let g : α → R := fun i => if hi : i ∈ insert a s then
        f i (if h : i = a then x else z' ⟨i, (Finset.mem_insert.mp hi).resolve_left h⟩) else 1
      have hL : (∏ i : ↥(insert a s), f i.1 (if h : i.1 = a then x else
            z' ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩)) = ∏ i ∈ insert a s, g i := by
        rw [← Finset.prod_coe_sort (insert a s) g]
        exact Finset.prod_congr rfl fun i _ => by dsimp only [g]; simp only [i.2, ↓reduceDIte]
      have hR : (∏ i : s, f i.1 (z' i)) = ∏ i ∈ s, g i := by
        rw [← Finset.prod_coe_sort s g]
        exact Finset.prod_congr rfl fun i _ => by
          have hi : i.1 ∈ insert a s := Finset.mem_insert_of_mem i.2
          have hia : i.1 ≠ a := fun h => ha (h ▸ i.2)
          dsimp only [g]; simp only [hi, hia, ↓reduceDIte]
      rw [hL, hR, Finset.prod_insert ha]; simp [g]
    have h_ih : ∀ x ∈ D, (∑ z' ∈ injTuples s (D.erase x), ∏ i : s, f i.1 (z' i)) =
        ∑ P : Finpartition s, (∏ B ∈ P.parts, w B) * ∏ B ∈ P.parts, (A B - ∏ i ∈ B, f i x) :=
      fun x hx => by
        rw [ih (D.erase x)]
        exact Finset.sum_congr rfl fun P _ => congrArg _ (Finset.prod_congr rfl fun B _ =>
          eq_sub_of_add_eq' (Finset.add_sum_erase D (fun y => ∏ i ∈ B, f i y) hx))
    have hexp : ∀ x ∈ D, f a x * ∑ P : Finpartition s, (∏ B ∈ P.parts, w B) *
          ∏ B ∈ P.parts, (A B - ∏ i ∈ B, f i x) =
        ∑ P : Finpartition s, ∑ T ∈ P.parts.powerset,
          ((-1 : R) ^ T.card * ∏ B ∈ T, w B) * (∏ i ∈ insert a (T.sup id), f i x) *
            (∏ B ∈ P.parts \ T, w B) * (∏ B ∈ P.parts \ T, A B) := fun x _ => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun P _ => ?_
      rw [Finset.prod_sub A (fun B => ∏ i ∈ B, f i x) P.parts, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun T hT => ?_
      have hT' := Finset.mem_powerset.mp hT
      have hsup : ∏ B ∈ T, ∏ i ∈ B, f i x = ∏ i ∈ T.sup id, f i x := by
        rw [Finset.sup_eq_biUnion, Finset.prod_biUnion (P.disjoint.subset hT')]; rfl
      have hfa : f a x * ∏ i ∈ T.sup id, f i x = ∏ i ∈ insert a (T.sup id), f i x :=
        (Finset.prod_insert (f := fun i => f i x) fun h =>
          ha ((Finset.sup_le fun B hB => P.le (hT' hB)) h)).symm
      have hw_split : ∏ B ∈ P.parts, w B = (∏ B ∈ T, w B) * ∏ B ∈ P.parts \ T, w B := by
        rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hT']
      rw [hsup, hw_split]
      calc _ = ((-1 : R) ^ T.card * ∏ B ∈ T, w B) * (f a x * ∏ i ∈ T.sup id, f i x) *
              (∏ B ∈ P.parts \ T, w B) * ∏ B ∈ P.parts \ T, A B := by ring
        _ = _ := by rw [hfa]
    calc ∑ z ∈ injTuples (insert a s) D, ∏ i : ↥(insert a s), f i.1 (z i)
        = ∑ x ∈ D, f a x * ∑ P : Finpartition s, (∏ B ∈ P.parts, w B) *
            ∏ B ∈ P.parts, (A B - ∏ i ∈ B, f i x) := by
          rw [hsplit]; exact Finset.sum_congr rfl fun x hx => congrArg (f a x * ·) (h_ih x hx)
      _ = ∑ P : Finpartition s, ∑ T ∈ P.parts.powerset,
            ((-1 : R) ^ T.card * ∏ B ∈ T, w B) * A (insert a (T.sup id)) *
              (∏ B ∈ P.parts \ T, w B) * (∏ B ∈ P.parts \ T, A B) := by
          rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
          refine Finset.sum_congr rfl fun P _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun T _ => ?_
          simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]; ring
      _ = ∑ U ∈ s.powerset, ∑ P₁ : Finpartition U, ∑ P₂ : Finpartition (s \ U),
            (∏ B ∈ P₁.parts, ((B.card - 1).factorial : R)) *
              (((-1 : R) ^ U.card * A (insert a U)) *
                (∏ B ∈ P₂.parts, w B) * (∏ B ∈ P₂.parts, A B)) := by
          rw [sum_finpartition_powerset s (fun TP => ((-1 : R) ^ TP.1.card * ∏ B ∈ TP.1, w B) *
            A (insert a (TP.1.sup id)) * (∏ B ∈ TP.2, w B) * (∏ B ∈ TP.2, A B))]
          refine Finset.sum_congr rfl fun U _ => Finset.sum_congr rfl fun P₁ _ =>
            Finset.sum_congr rfl fun P₂ _ => ?_
          have hpow : (-1 : R) ^ P₁.parts.card * ∏ B ∈ P₁.parts, (-1 : R) ^ (B.card - 1) =
              (-1 : R) ^ U.card := by
            rw [← Finset.prod_const (b := (-1 : R)), ← Finset.prod_mul_distrib]
            calc ∏ B ∈ P₁.parts, (-1 : R) * (-1 : R) ^ (B.card - 1)
                = ∏ B ∈ P₁.parts, (-1 : R) ^ B.card := Finset.prod_congr rfl fun B hB => by
                  rw [← pow_succ', Nat.sub_add_cancel (P₁.nonempty_of_mem_parts hB).card_pos]
              _ = (-1 : R) ^ U.card := by rw [Finset.prod_pow_eq_pow_sum, P₁.sum_card_parts]
          have hP1 : (-1 : R) ^ P₁.parts.card * ∏ B ∈ P₁.parts, w B =
              (-1 : R) ^ U.card * ∏ B ∈ P₁.parts, ((B.card - 1).factorial : R) := by
            simp only [w, Finset.prod_mul_distrib, ← mul_assoc, hpow]
          rw [P₁.sup_parts, hP1]; ring
      _ = ∑ U ∈ s.powerset, ∑ P₂ : Finpartition (s \ U),
            w (insert a U) * A (insert a U) * (∏ B ∈ P₂.parts, w B) * (∏ B ∈ P₂.parts, A B) := by
          refine Finset.sum_congr rfl fun U hU => ?_
          have haU : a ∉ U := fun h => ha (Finset.mem_powerset.mp hU h)
          have hfac : (∑ P₁ : Finpartition U, ∏ B ∈ P₁.parts, ((B.card - 1).factorial : R)) =
              (U.card.factorial : R) := by
            simpa only [Nat.cast_sum, Nat.cast_prod] using
              congrArg ((↑) : ℕ → R) (sum_finpartition_factorial U)
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun P₂ _ => ?_
          rw [← Finset.sum_mul, hfac]
          simp only [w, Finset.card_insert_of_notMem haU, Nat.add_sub_cancel]; ring
      _ = ∑ Q : Finpartition (insert a s), (∏ B ∈ Q.parts, w B) * ∏ B ∈ Q.parts, A B := by
          rw [sum_finpartition_insert ha (fun parts => (∏ B ∈ parts, w B) * ∏ B ∈ parts, A B)]
          refine Finset.sum_congr rfl fun U _ => Finset.sum_congr rfl fun P₂ _ => ?_
          have hnot : insert a U ∉ P₂.parts := fun h =>
            ha (Finset.mem_sdiff.mp (P₂.le h (Finset.mem_insert_self a U))).1
          rw [Finset.prod_insert hnot, Finset.prod_insert hnot]; ring

/-- Marginalized `Finpartition` expansion of a subset product under `wrTupleExpectation`. -/
theorem wrTupleExpectation_prod_subset [DecidableEq Z] {D : Finset Z} {k : ℕ}
    (hk : k ≤ D.card) (A : Finset (Fin k)) (g : Fin k → Z → ℝ) :
    wrTupleExpectation D k (fun z => ∏ i ∈ A, g i (z i)) =
      (∏ i ∈ Finset.range A.card, (D.card : ℝ) / ((D.card : ℝ) - i)) *
        ∑ P : Finpartition A,
          ∏ B ∈ P.parts,
            (-(D.card : ℝ)⁻¹) ^ (B.card - 1) * ((B.card - 1).factorial : ℝ) *
              empAvg D (fun x => ∏ i ∈ B, g i x) := by
  classical
  have hA_le : A.card ≤ k := by simpa using Finset.card_le_univ A
  let rem := (Finset.univ : Finset (Fin k)) \ A
  let c : ℕ := ∏ i ∈ Finset.range (k - A.card), (D.card - A.card - i)
  let res : (Fin k → Z) → (A → Z) := fun z i => z i.1
  have hmaps : ∀ z ∈ withoutReplacementTuples D k, res z ∈ injTuples A D := fun z hz => by
    rw [mem_withoutReplacementTuples] at hz
    exact mem_injTuples.mpr ⟨fun i => hz.1 i.1, fun _ _ hij => Subtype.ext (hz.2 hij)⟩
  have hsplit : ∑ z ∈ withoutReplacementTuples D k, (∏ i ∈ A, g i (z i)) =
      (c : ℝ) * ∑ z' ∈ injTuples A D, ∏ i : A, g i.1 (z' i) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z' hz' => ?_
    have hz'_m := mem_injTuples.mp hz'
    have hbij : ((withoutReplacementTuples D k).filter (fun z => res z = z')).card =
        (injTuples rem (D \ Finset.univ.image z')).card :=
      Finset.card_bij (fun z _ i => z i.1)
        (fun z hz => by
          have hz_m := mem_withoutReplacementTuples.mp (Finset.mem_filter.mp hz).1
          have hz_r := (Finset.mem_filter.mp hz).2
          refine mem_injTuples.mpr ⟨fun i => Finset.mem_sdiff.mpr ⟨hz_m.1 _, ?_⟩,
            fun _ _ hij => Subtype.ext (hz_m.2 hij)⟩
          rw [Finset.mem_image]; rintro ⟨j, _, hj⟩
          exact (Finset.mem_sdiff.mp i.2).2 ((hz_m.2 ((congrFun hz_r j).trans hj)) ▸ j.2))
        (fun z₁ h1 z₂ h2 heq => by
          ext i; by_cases hi : i ∈ A
          · exact (congrFun (Finset.mem_filter.mp h1).2 ⟨i, hi⟩).trans
              (congrFun (Finset.mem_filter.mp h2).2 ⟨i, hi⟩).symm
          · exact congrFun heq ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩)
        (fun z'' hz'' => by
          rw [mem_injTuples] at hz''
          let z : Fin k → Z := fun i => if hi : i ∈ A then z' ⟨i, hi⟩
            else z'' ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩
          refine ⟨z, Finset.mem_filter.mpr ⟨mem_withoutReplacementTuples.mpr ⟨fun i => ?_,
              fun i j hij => ?_⟩, by ext ⟨i, hi⟩; simp [res, z, hi]⟩,
            by ext ⟨i, hi⟩; simp [z, (Finset.mem_sdiff.mp hi).2]⟩
          · dsimp only [z]; split_ifs
            · exact hz'_m.1 _
            · exact (Finset.mem_sdiff.mp (hz''.1 _)).1
          · dsimp only [z] at hij; by_cases hi : i ∈ A <;> by_cases hj : j ∈ A
            · simp only [hi, hj, ↓reduceDIte] at hij; exact Subtype.mk.inj (hz'_m.2 hij)
            · simp only [hi, hj, ↓reduceDIte] at hij
              exact ((Finset.mem_sdiff.mp (hz''.1
                  ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩⟩)).2
                (hij ▸ Finset.mem_image_of_mem z' (Finset.mem_univ (⟨i, hi⟩ : A)))).elim
            · simp only [hi, hj, ↓reduceDIte] at hij
              exact ((Finset.mem_sdiff.mp (hz''.1
                  ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩)).2
                (hij.symm ▸ Finset.mem_image_of_mem z' (Finset.mem_univ (⟨j, hj⟩ : A)))).elim
            · simp only [hi, hj, ↓reduceDIte] at hij; exact Subtype.mk.inj (hz''.2 hij))
    have him : (D \ Finset.univ.image z').card = D.card - A.card := by
      have hsub : Finset.univ.image z' ⊆ D := fun x hx => by
        rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact hz'_m.1 i
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_image_of_injective _ hz'_m.2,
        Finset.card_univ, Fintype.card_coe]
    have hrem : rem.card = k - A.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_fin]
    have hconst : ∀ z ∈ (withoutReplacementTuples D k).filter (fun z => res z = z'),
        (∏ i ∈ A, g i (z i)) = ∏ i : A, g i.1 (z' i) := fun z hz => by
      rw [← Finset.prod_coe_sort A (fun i => g i (z i))]
      exact Finset.prod_congr rfl fun i _ => by rw [← congrFun (Finset.mem_filter.mp hz).2 i]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hbij, injTuples_card, hrem,
      him]
  have hprod_split : (∏ i ∈ Finset.range k, ((D.card : ℝ) - i)) =
      (∏ i ∈ Finset.range A.card, ((D.card : ℝ) - i)) * (c : ℝ) := by
    have hcast : (c : ℝ) =
        ∏ i ∈ Finset.range (k - A.card), ((D.card : ℝ) - ((A.card + i : ℕ) : ℝ)) := by
      rw [Nat.cast_prod]; exact Finset.prod_congr rfl fun i hi => by
        rw [Finset.mem_range] at hi
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_add]; ring
    conv_lhs => rw [show Finset.range k = Finset.range (A.card + (k - A.card)) from
      congrArg Finset.range (Nat.add_sub_of_le hA_le).symm, Finset.prod_range_add]
    rw [hcast]
  have hc_ne : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i hi => by
    rw [Finset.mem_range] at hi; omega)
  rw [wrTupleExpectation_eq_falling_factorial_inv_mul_sum, smul_eq_mul, hsplit, hprod_split,
    mul_inv, mul_assoc, ← mul_assoc (c : ℝ)⁻¹ (c : ℝ), inv_mul_cancel₀ hc_ne, one_mul,
    sum_injTuples_prod]
  by_cases hA0 : A = ∅
  · subst hA0; simp only [Finset.card_empty, Finset.range_zero, Finset.prod_empty, inv_one, one_mul]
    rw [sum_finpartition_empty, sum_finpartition_empty]; simp
  · have hD_ne : (D.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
      (lt_of_lt_of_le (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hA0))
        (hA_le.trans hk)).ne'
    have hpref : ∏ i ∈ Finset.range A.card, (D.card : ℝ) / ((D.card : ℝ) - i) =
        (D.card : ℝ) ^ A.card * (∏ i ∈ Finset.range A.card, ((D.card : ℝ) - i))⁻¹ := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range, div_eq_mul_inv]
    rw [Finset.mul_sum, hpref, Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    have hterm : ∀ B ∈ P.parts,
        (-(D.card : ℝ)⁻¹) ^ (B.card - 1) * ((B.card - 1).factorial : ℝ) *
          empAvg D (fun x => ∏ i ∈ B, g i x) =
        (D.card : ℝ)⁻¹ ^ B.card *
          ((-1 : ℝ) ^ (B.card - 1) * ((B.card - 1).factorial : ℝ) *
            ∑ x ∈ D, ∏ i ∈ B, g i x) := fun B hB => by
      have hs : (-(D.card : ℝ)⁻¹) ^ (B.card - 1) * ((B.card - 1).factorial : ℝ) *
            empAvg D (fun x => ∏ i ∈ B, g i x) =
          ((D.card : ℝ)⁻¹ ^ (B.card - 1) * (D.card : ℝ)⁻¹) *
            ((-1 : ℝ) ^ (B.card - 1) * ((B.card - 1).factorial : ℝ) *
              ∑ x ∈ D, ∏ i ∈ B, g i x) := by
        rw [empAvg_def, smul_eq_mul, neg_eq_neg_one_mul, mul_pow]; ring
      rwa [← pow_succ (D.card : ℝ)⁻¹,
        Nat.sub_add_cancel (P.nonempty_of_mem_parts hB).card_pos] at hs
    have hPow_eq : (D.card : ℝ) ^ A.card *
          (∏ B ∈ P.parts, (-(D.card : ℝ)⁻¹) ^ (B.card - 1) * ((B.card - 1).factorial : ℝ) *
            empAvg D fun x => ∏ i ∈ B, g i x) =
        (∏ B ∈ P.parts, (-1 : ℝ) ^ (B.card - 1) * ((B.card - 1).factorial : ℝ)) *
          ∏ B ∈ P.parts, ∑ x ∈ D, ∏ i ∈ B, g i x := by
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
        P.sum_card_parts, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hD_ne, one_pow, one_mul,
        Finset.prod_mul_distrib]
    rw [← hPow_eq]; ring

/-- Repaired exact product identity under without-replacement sampling via `Finpartition` with
`(B.card - 1)!` weights and `∏ i ∈ Finset.range k, n / (n - i)` prefactor. -/
theorem wrTupleExpectation_prod_eq_finpartition [DecidableEq Z] {D : Finset Z} {k : ℕ}
    (hk : k ≤ D.card) (f : Fin k → Z → ℝ) :
    wrTupleExpectation D k (fun z => ∏ i : Fin k, f i (z i)) =
      (∏ i ∈ Finset.range k, (D.card : ℝ) / ((D.card : ℝ) - i)) *
        ∑ P : Finpartition (Finset.univ : Finset (Fin k)),
          ∏ B ∈ P.parts,
            (-(D.card : ℝ)⁻¹) ^ (B.card - 1) * ((B.card - 1).factorial : ℝ) *
              empAvg D (fun x => ∏ i ∈ B, f i x) := by
  simpa using wrTupleExpectation_prod_subset hk Finset.univ f

private theorem wrTupleExpectation_one [DecidableEq Z] {V : Type*}
    [AddCommGroup V] [Module ℝ V] {D : Finset Z} (F : (Fin 1 → Z) → V) :
    wrTupleExpectation D 1 F = empAvg D (fun z => F (fun _ => z)) := by
  rw [← wrSeqExpectation_eq_wrTupleExpectation, wrSeqExpectation_succ, empAvg_def, empAvg_def]
  congr 1; exact Finset.sum_congr rfl fun z _ => by
    rw [wrSeqExpectation_zero]; congr 1; ext i; rw [Fin.eq_zero i]; rfl

/-- Specialization of the chain expectation identity to `k = 1`. -/
theorem wrTupleExpectation_prod_one [DecidableEq Z] {D : Finset Z} (_hD : 1 ≤ D.card) (f : Z → ℝ) :
    wrTupleExpectation D 1 (fun z => f (z 0)) = empAvg D f :=
  wrTupleExpectation_one (fun z => f (z 0))

private theorem empAvg_erase_eq [DecidableEq Z] {V : Type*} [AddCommGroup V] [Module ℝ V]
    {D : Finset Z} (hD : 2 ≤ D.card) {z₀ : Z} (hz₀ : z₀ ∈ D) (g : Z → V) :
    empAvg (D.erase z₀) g =
      ((D.card : ℝ) / ((D.card : ℝ) - 1)) • empAvg D g - ((D.card : ℝ) - 1)⁻¹ • g z₀ := by
  have hD0 : (D.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hDm1 : (D.card : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ D.card := by exact_mod_cast hD
    linarith
  have hc : ((D.erase z₀).card : ℝ) = (D.card : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem hz₀, Nat.cast_sub (by omega), Nat.cast_one]
  rw [empAvg_def, hc, eq_sub_of_add_eq' (Finset.add_sum_erase D g hz₀), empAvg_def, smul_sub,
    smul_smul]
  congr 1; congr 1; field_simp

/-- Non-commutative bilinear specialization of the chain expectation identity to `k = 2`. -/
theorem wrTupleExpectation_bilinear_two [DecidableEq Z] {U V W : Type*}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {D : Finset Z} (hD : 2 ≤ D.card) (B : U →ₗ[ℝ] V →ₗ[ℝ] W) (u : Z → U) (v : Z → V) :
    wrTupleExpectation D 2 (fun z => B (u (z 0)) (v (z 1))) =
      ((D.card : ℝ) / ((D.card : ℝ) - 1)) • B (empAvg D u) (empAvg D v) -
        ((D.card : ℝ) - 1)⁻¹ • empAvg D (fun x => B (u x) (v x)) := by
  rw [← wrSeqExpectation_eq_wrTupleExpectation, wrSeqExpectation_succ]
  have hstep : ∀ z₀ ∈ D,
      wrSeqExpectation (D.erase z₀) 1
        (fun rest => B (u (Fin.cons (α := fun _ => Z) z₀ rest 0))
          (v (Fin.cons (α := fun _ => Z) z₀ rest 1))) =
      ((D.card : ℝ) / ((D.card : ℝ) - 1)) • B (u z₀) (empAvg D v) -
        ((D.card : ℝ) - 1)⁻¹ • B (u z₀) (v z₀) := fun z₀ hz₀ => by
    rw [wrSeqExpectation_eq_wrTupleExpectation, wrTupleExpectation_one]
    have hcons : (fun y : Z => B (u (Fin.cons (α := fun _ => Z) z₀ (fun _ : Fin 1 => y) 0))
          (v (Fin.cons (α := fun _ => Z) z₀ (fun _ : Fin 1 => y) 1))) =
        fun y => B (u z₀) (v y) := by simp
    rw [hcons, ← empAvg_linear_apply (B (u z₀)) (D.erase z₀) v, empAvg_erase_eq hD hz₀ v,
      map_sub, map_smul, map_smul]
  rw [empAvg_def, Finset.sum_congr rfl hstep, Finset.sum_sub_distrib, ← Finset.smul_sum,
    ← Finset.smul_sum, smul_sub, smul_smul, smul_smul, ← LinearMap.sum_apply, ← map_sum]
  have hL : ((D.card : ℝ)⁻¹ * ((D.card : ℝ) / ((D.card : ℝ) - 1))) • B (∑ x ∈ D, u x) (empAvg D v) =
      ((D.card : ℝ) / ((D.card : ℝ) - 1)) • B (empAvg D u) (empAvg D v) := by
    simp only [empAvg_def, map_smul, LinearMap.smul_apply, smul_smul]; congr 1; ring
  rw [hL, mul_comm (D.card : ℝ)⁻¹, ← smul_smul]; rfl

/-- Scalar product specialization of the chain expectation identity to `k = 2`. -/
theorem wrTupleExpectation_prod_two [DecidableEq Z] {D : Finset Z} (hD : 2 ≤ D.card)
    (f₀ f₁ : Z → ℝ) :
    wrTupleExpectation D 2 (fun z => f₀ (z 0) * f₁ (z 1)) =
      ((D.card : ℝ) / ((D.card : ℝ) - 1)) * (empAvg D f₀ * empAvg D f₁) -
        ((D.card : ℝ) - 1)⁻¹ * empAvg D (fun x => f₀ x * f₁ x) :=
  wrTupleExpectation_bilinear_two hD (LinearMap.mul ℝ ℝ) f₀ f₁

/-- Non-commutative `k = 2` CLM evaluation specialization. -/
theorem wrTupleExpectation_clm_apply_two [DecidableEq Z] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {D : Finset Z} (hD : 2 ≤ D.card)
    (A : Z → (E →L[ℝ] E)) (v : Z → E) :
    wrTupleExpectation D 2 (fun z => A (z 0) (v (z 1))) =
      ((D.card : ℝ) / ((D.card : ℝ) - 1)) • empAvg D A (empAvg D v) -
        ((D.card : ℝ) - 1)⁻¹ • empAvg D (fun x => A x (v x)) :=
  wrTupleExpectation_bilinear_two hD
    (LinearMap.mk₂ ℝ (fun (T : E →L[ℝ] E) (x : E) => T x)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun T x y => map_add T x y)
      (fun _ _ _ => map_smul _ _ _)) A v

/-- Non-commutative `k = 2` CLM composition specialization. -/
theorem wrTupleExpectation_clm_comp_two [DecidableEq Z] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {D : Finset Z} (hD : 2 ≤ D.card)
    (A B : Z → (E →L[ℝ] E)) :
    wrTupleExpectation D 2 (fun z => (A (z 0)).comp (B (z 1))) =
      ((D.card : ℝ) / ((D.card : ℝ) - 1)) • (empAvg D A).comp (empAvg D B) -
        ((D.card : ℝ) - 1)⁻¹ • empAvg D (fun x => (A x).comp (B x)) :=
  wrTupleExpectation_bilinear_two hD (LinearMap.mul ℝ (E →L[ℝ] E)) A B

/-- Non-commutative trilinear specialization of the chain expectation identity to `k = 3`. -/
theorem wrTupleExpectation_trilinear_three [DecidableEq Z] {U₁ U₂ U₃ W : Type*}
    [AddCommGroup U₁] [Module ℝ U₁] [AddCommGroup U₂] [Module ℝ U₂]
    [AddCommGroup U₃] [Module ℝ U₃] [AddCommGroup W] [Module ℝ W]
    {D : Finset Z} (hD : 3 ≤ D.card)
    (T : U₁ →ₗ[ℝ] U₂ →ₗ[ℝ] U₃ →ₗ[ℝ] W)
    (f₁ : Z → U₁) (f₂ : Z → U₂) (f₃ : Z → U₃) :
    wrTupleExpectation D 3 (fun z => T (f₁ (z 0)) (f₂ (z 1)) (f₃ (z 2))) =
      ((D.card : ℝ) ^ 3 / ((D.card : ℝ) * ((D.card : ℝ) - 1) * ((D.card : ℝ) - 2))) •
          T (empAvg D f₁) (empAvg D f₂) (empAvg D f₃) -
        ((D.card : ℝ) ^ 2 / ((D.card : ℝ) * ((D.card : ℝ) - 1) * ((D.card : ℝ) - 2))) •
          (empAvg D (fun x => T (f₁ x) (f₂ x) (empAvg D f₃)) +
           empAvg D (fun x => T (empAvg D f₁) (f₂ x) (f₃ x)) +
           empAvg D (fun x => T (f₁ x) (empAvg D f₂) (f₃ x))) +
        ((2 : ℝ) * D.card / ((D.card : ℝ) * ((D.card : ℝ) - 1) * ((D.card : ℝ) - 2))) •
          empAvg D (fun x => T (f₁ x) (f₂ x) (f₃ x)) := by
  have hD2 : 2 ≤ D.card := by omega
  have hD0 : (D.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h3 : (3 : ℝ) ≤ D.card := by exact_mod_cast hD
  have hDm1 : (D.card : ℝ) - 1 ≠ 0 := by linarith
  have hDm2 : (D.card : ℝ) - 2 ≠ 0 := by linarith
  let n : ℝ := D.card
  let denom : ℝ := n * (n - 1) * (n - 2)
  rw [← wrSeqExpectation_eq_wrTupleExpectation, wrSeqExpectation_succ]
  have hstep : ∀ z₀ ∈ D,
      wrSeqExpectation (D.erase z₀) 2
        (fun r => T (f₁ (Fin.cons (α := fun _ => Z) z₀ r 0))
          (f₂ (Fin.cons (α := fun _ => Z) z₀ r 1))
          (f₃ (Fin.cons (α := fun _ => Z) z₀ r 2))) =
      (n ^ 2 / ((n - 1) * (n - 2))) • T (f₁ z₀) (empAvg D f₂) (empAvg D f₃) -
        (n / ((n - 1) * (n - 2))) •
          (T (f₁ z₀) (f₂ z₀) (empAvg D f₃) + T (f₁ z₀) (empAvg D f₂) (f₃ z₀) +
            empAvg D (fun x => T (f₁ z₀) (f₂ x) (f₃ x))) +
        ((2 : ℝ) / ((n - 1) * (n - 2))) • T (f₁ z₀) (f₂ z₀) (f₃ z₀) := fun z₀ hz₀ => by
    have hD_er : 2 ≤ (D.erase z₀).card := by rw [Finset.card_erase_of_mem hz₀]; omega
    have hcer : ((D.erase z₀).card : ℝ) = n - 1 := by
      rw [Finset.card_erase_of_mem hz₀, Nat.cast_sub (by omega), Nat.cast_one]
    rw [wrSeqExpectation_eq_wrTupleExpectation,
      show (fun r : Fin 2 → Z => T (f₁ (Fin.cons (α := fun _ => Z) z₀ r 0))
          (f₂ (Fin.cons (α := fun _ => Z) z₀ r 1))
          (f₃ (Fin.cons (α := fun _ => Z) z₀ r 2))) =
        fun r => (T (f₁ z₀)) (f₂ (r 0)) (f₃ (r 1)) from rfl,
      wrTupleExpectation_bilinear_two hD_er (T (f₁ z₀)) f₂ f₃, hcer,
      empAvg_erase_eq hD2 hz₀ f₂, empAvg_erase_eq hD2 hz₀ f₃,
      empAvg_erase_eq hD2 hz₀ (fun x => T (f₁ z₀) (f₂ x) (f₃ x))]
    have c1 : ((n - 1) / (n - 2)) * ((n / (n - 1)) * (n / (n - 1))) =
        n ^ 2 / ((n - 1) * (n - 2)) := by field_simp
    have c2 : ((n - 1) / (n - 2)) * ((n / (n - 1)) * (n - 1)⁻¹) =
        n / ((n - 1) * (n - 2)) := by field_simp
    have c3 : ((n - 1) / (n - 2)) * ((n - 1)⁻¹ * (n / (n - 1))) =
        n / ((n - 1) * (n - 2)) := by field_simp
    have c4 : (n - 2)⁻¹ * (n / (n - 1)) = n / ((n - 1) * (n - 2)) := by field_simp
    have c5 : ((n - 1) / (n - 2)) * ((n - 1)⁻¹ * (n - 1)⁻¹) + (n - 2)⁻¹ * (n - 1)⁻¹ =
        (2 : ℝ) / ((n - 1) * (n - 2)) := by field_simp; ring
    simp only [show n - 1 - 1 = n - 2 from by ring, map_sub, map_smul, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_sub, smul_add, smul_smul]
    rw [c1, c2, c3, c4, ← c5]; module
  have ha1 : empAvg D (fun z₀ => T (f₁ z₀) (empAvg D f₂) (empAvg D f₃)) =
      T (empAvg D f₁) (empAvg D f₂) (empAvg D f₃) := by
    rw [show empAvg D f₁ = (D.card : ℝ)⁻¹ • ∑ z₀ ∈ D, f₁ z₀ by rfl,
      map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
      map_sum, LinearMap.sum_apply, LinearMap.sum_apply, empAvg_def]
  have ha4 : empAvg D (fun z₀ => empAvg D (fun x => T (f₁ z₀) (f₂ x) (f₃ x))) =
      empAvg D (fun x => T (empAvg D f₁) (f₂ x) (f₃ x)) := by
    simp only [empAvg_def, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [mul_comm (D.card : ℝ)⁻¹, ← smul_smul, ← Finset.smul_sum,
      map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
  have hn0 : n ≠ 0 := hD0
  have k1 : n ^ 2 / ((n - 1) * (n - 2)) = n ^ 3 / denom := by dsimp only [denom]; field_simp
  have k2 : n / ((n - 1) * (n - 2)) = n ^ 2 / denom := by dsimp only [denom]; field_simp
  have k3 : (2 : ℝ) / ((n - 1) * (n - 2)) = 2 * n / denom := by dsimp only [denom]; field_simp
  rw [empAvg_def, Finset.sum_congr rfl hstep, ← empAvg_def, empAvg_add, empAvg_sub,
    empAvg_smul, empAvg_smul, empAvg_smul, empAvg_add, empAvg_add, ha1, ha4, k1, k2, k3]
  simp only [smul_add]; abel

/-- Scalar product specialization of the chain expectation identity to `k = 3`. -/
theorem wrTupleExpectation_prod_three [DecidableEq Z] {D : Finset Z} (hD : 3 ≤ D.card)
    (f₀ f₁ f₂ : Z → ℝ) :
    wrTupleExpectation D 3 (fun z => f₀ (z 0) * f₁ (z 1) * f₂ (z 2)) =
      ((D.card : ℝ) ^ 3 / ((D.card : ℝ) * ((D.card : ℝ) - 1) * ((D.card : ℝ) - 2))) *
          (empAvg D f₀ * empAvg D f₁ * empAvg D f₂) -
        ((D.card : ℝ) ^ 2 / ((D.card : ℝ) * ((D.card : ℝ) - 1) * ((D.card : ℝ) - 2))) *
          (empAvg D (fun x => f₀ x * f₁ x) * empAvg D f₂ +
           empAvg D f₀ * empAvg D (fun x => f₁ x * f₂ x) +
           empAvg D (fun x => f₀ x * f₂ x) * empAvg D f₁) +
        ((2 : ℝ) * D.card / ((D.card : ℝ) * ((D.card : ℝ) - 1) * ((D.card : ℝ) - 2))) *
          empAvg D (fun x => f₀ x * f₁ x * f₂ x) := by
  let T : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun a b => a • LinearMap.mul ℝ ℝ b)
      (fun _ _ _ => by ext; simp [add_mul]) (fun _ _ _ => by ext; simp [mul_assoc])
      (fun _ _ _ => by ext; simp) (fun _ _ _ => by ext; simp [mul_left_comm])
  have h := wrTupleExpectation_trilinear_three hD T f₀ f₁ f₂
  have h12 : empAvg D (fun x => T (f₀ x) (f₁ x) (empAvg D f₂)) =
      empAvg D (fun x => f₀ x * f₁ x) * empAvg D f₂ := by
    simp only [T, empAvg_def, smul_eq_mul, LinearMap.mk₂_apply, LinearMap.smul_apply,
      LinearMap.mul_apply']
    have hsum : ∑ x ∈ D, f₀ x * (f₁ x * ((D.card : ℝ)⁻¹ * ∑ i ∈ D, f₂ i)) =
        (∑ x ∈ D, f₀ x * f₁ x) * ((D.card : ℝ)⁻¹ * ∑ i ∈ D, f₂ i) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      ring
    rw [hsum]; ring
  have h23 : empAvg D (fun x => T (empAvg D f₀) (f₁ x) (f₂ x)) =
      empAvg D f₀ * empAvg D (fun x => f₁ x * f₂ x) := by
    simp only [T, empAvg_def, smul_eq_mul, LinearMap.mk₂_apply, LinearMap.smul_apply,
      LinearMap.mul_apply', ← Finset.mul_sum]; ring
  have h13 : empAvg D (fun x => T (f₀ x) (empAvg D f₁) (f₂ x)) =
      empAvg D (fun x => f₀ x * f₂ x) * empAvg D f₁ := by
    simp only [T, empAvg_def, smul_eq_mul, LinearMap.mk₂_apply, LinearMap.smul_apply,
      LinearMap.mul_apply']
    rw [show ∑ x ∈ D, f₀ x * (((D.card : ℝ)⁻¹ * ∑ i ∈ D, f₁ i) * f₂ x) =
      (∑ x ∈ D, f₀ x * f₂ x) * ((D.card : ℝ)⁻¹ * ∑ i ∈ D, f₁ i) by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring]; ring
  rw [h12, h23, h13] at h
  simp only [T, LinearMap.mk₂_apply, LinearMap.smul_apply, LinearMap.mul_apply',
    smul_eq_mul] at h
  simp_rw [← mul_assoc] at h; rw [h]; ring

/-- Non-commutative `k = 3` CLM evaluation specialization (`A₀ (A₁ v)`). -/
theorem wrTupleExpectation_clm_apply_three [DecidableEq Z] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {D : Finset Z} (hD : 3 ≤ D.card)
    (A₀ A₁ : Z → (E →L[ℝ] E)) (v : Z → E) :
    wrTupleExpectation D 3 (fun z => A₀ (z 0) (A₁ (z 1) (v (z 2)))) =
      ((D.card : ℝ) ^ 3 / ((D.card : ℝ) * ((D.card : ℝ) - 1) * ((D.card : ℝ) - 2))) •
          (empAvg D A₀) ((empAvg D A₁) (empAvg D v)) -
        ((D.card : ℝ) ^ 2 / ((D.card : ℝ) * ((D.card : ℝ) - 1) * ((D.card : ℝ) - 2))) •
          (empAvg D (fun x => A₀ x (A₁ x (empAvg D v))) +
           empAvg D (fun x => (empAvg D A₀) (A₁ x (v x))) +
           empAvg D (fun x => A₀ x ((empAvg D A₁) (v x)))) +
        ((2 : ℝ) * D.card / ((D.card : ℝ) * ((D.card : ℝ) - 1) * ((D.card : ℝ) - 2))) •
          empAvg D (fun x => A₀ x (A₁ x (v x))) := by
  let app : (E →L[ℝ] E) →ₗ[ℝ] E →ₗ[ℝ] E :=
    LinearMap.mk₂ ℝ (fun S x => S x) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun S x y => map_add S x y) (fun r S x => map_smul S r x)
  let T : (E →L[ℝ] E) →ₗ[ℝ] (E →L[ℝ] E) →ₗ[ℝ] E →ₗ[ℝ] E :=
    LinearMap.mk₂ ℝ (fun S₀ S₁ => app (S₀.comp S₁))
      (fun _ _ _ => by ext; simp [app]) (fun _ _ _ => by ext; simp [app])
      (fun _ _ _ => by ext; simp [app]) (fun _ _ _ => by ext; simp [app])
  simpa [T, app] using wrTupleExpectation_trilinear_three hD T A₀ A₁ v

/-- Non-commutative `k = 3` CLM composition specialization (`A₀ ∘L A₁ ∘L A₂`). -/
theorem wrTupleExpectation_clm_comp_three [DecidableEq Z] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {D : Finset Z} (hD : 3 ≤ D.card)
    (A₀ A₁ A₂ : Z → (E →L[ℝ] E)) :
    wrTupleExpectation D 3 (fun z => (A₀ (z 0)).comp ((A₁ (z 1)).comp (A₂ (z 2)))) =
      ((D.card : ℝ) ^ 3 / ((D.card : ℝ) * ((D.card : ℝ) - 1) * ((D.card : ℝ) - 2))) •
          (empAvg D A₀).comp ((empAvg D A₁).comp (empAvg D A₂)) -
        ((D.card : ℝ) ^ 2 / ((D.card : ℝ) * ((D.card : ℝ) - 1) * ((D.card : ℝ) - 2))) •
          (empAvg D (fun x => (A₀ x).comp ((A₁ x).comp (empAvg D A₂))) +
           empAvg D (fun x => (empAvg D A₀).comp ((A₁ x).comp (A₂ x))) +
           empAvg D (fun x => (A₀ x).comp ((empAvg D A₁).comp (A₂ x)))) +
        ((2 : ℝ) * D.card / ((D.card : ℝ) * ((D.card : ℝ) - 1) * ((D.card : ℝ) - 2))) •
          empAvg D (fun x => (A₀ x).comp ((A₁ x).comp (A₂ x))) := by
  let compL : (E →L[ℝ] E) →ₗ[ℝ] (E →L[ℝ] E) →ₗ[ℝ] (E →L[ℝ] E) :=
    LinearMap.mk₂ ℝ (fun S₁ S₂ => S₁.comp S₂)
      (fun _ _ _ => ContinuousLinearMap.add_comp _ _ _)
      (fun _ _ _ => ContinuousLinearMap.smul_comp _ _ _)
      (fun _ _ _ => ContinuousLinearMap.comp_add _ _ _)
      (fun _ _ _ => ContinuousLinearMap.comp_smul _ _ _)
  let T : (E →L[ℝ] E) →ₗ[ℝ] (E →L[ℝ] E) →ₗ[ℝ] (E →L[ℝ] E) →ₗ[ℝ] (E →L[ℝ] E) :=
    LinearMap.mk₂ ℝ (fun S₀ S₁ => compL S₀ ∘ₗ compL S₁)
      (fun _ _ _ => by ext1; simp [compL]) (fun _ _ _ => by ext1; simp [compL])
      (fun _ _ _ => by ext1; simp [compL]) (fun _ _ _ => by ext1; simp [compL])
  simpa [T, compL] using wrTupleExpectation_trilinear_three hD T A₀ A₁ A₂

/-- Counterexample to the unnormalized permutation-sum formula: summing over all
`σ ∈ Equiv.Perm (Fin 2)` overcounts by `2! = 2` at `D = {0, 1, 2}` and `f _ _ = 1`,
yielding `2 ≠ 1`. -/
theorem lemma_chain_cond_exp_perm_counterexample :
    let D : Finset ℕ := {0, 1, 2}
    let f : Fin 2 → ℕ → ℝ := fun _ _ => 1
    let paperRHS : ℝ :=
      (∏ i ∈ Finset.range 2, (D.card : ℝ) / ((D.card : ℝ) - i)) *
        (∑ _σ : Equiv.Perm (Fin 2),
          (empAvg D (f 0) * empAvg D (f 1) +
            (-(D.card : ℝ)⁻¹) * empAvg D (fun x => f 0 x * f 1 x)))
    wrTupleExpectation D 2 (fun z => f 0 (z 0) * f 1 (z 1)) = 1 ∧ paperRHS = 2 ∧
      paperRHS ≠ wrTupleExpectation D 2 (fun z => f 0 (z 0) * f 1 (z 1)) := by
  dsimp only
  have hD : ({0, 1, 2} : Finset ℕ).card = 3 := by decide
  have hexp : wrTupleExpectation ({0, 1, 2} : Finset ℕ) 2 (fun _ => (1 : ℝ)) = 1 :=
    wrTupleExpectation_const (by decide) 1
  have havg1 : empAvg ({0, 1, 2} : Finset ℕ) (fun _ => (1 : ℝ)) = 1 :=
    empAvg_const _ ⟨0, by decide⟩ 1
  have hrhs : (∏ i ∈ Finset.range 2, (({0, 1, 2} : Finset ℕ).card : ℝ) /
      ((({0, 1, 2} : Finset ℕ).card : ℝ) - i)) *
      (∑ _σ : Equiv.Perm (Fin 2),
        (empAvg ({0, 1, 2} : Finset ℕ) (fun _ => (1 : ℝ)) *
          empAvg ({0, 1, 2} : Finset ℕ) (fun _ => (1 : ℝ)) +
          (-(({0, 1, 2} : Finset ℕ).card : ℝ)⁻¹) *
            empAvg ({0, 1, 2} : Finset ℕ) (fun _ => (1 : ℝ) * 1))) = 2 := by
    simp only [mul_one, havg1, Finset.prod_range_succ, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, hD]; norm_num
  refine ⟨by simpa using hexp, by simpa using hrhs, ?_⟩
  simp only [mul_one] at hrhs ⊢; rw [hrhs, hexp]; norm_num

/-- Counterexample to the unweighted set-partition formula: omitting `(B.card - 1)!` on blocks of
size `l ≥ 3` gives `5 / 6 ≠ 1` at `k = 3`, `D = {0, 1, 2, 3}`, and `f _ _ = 1`. -/
theorem lemma_chain_cond_exp_missing_factorial_counterexample :
    let D : Finset ℕ := {0, 1, 2, 3}
    let f : Fin 3 → ℕ → ℝ := fun _ _ => 1
    let unweightedRHS : ℝ :=
      (∏ i ∈ Finset.range 3, (D.card : ℝ) / ((D.card : ℝ) - i)) *
        ∑ P : Finpartition (Finset.univ : Finset (Fin 3)),
          ∏ B ∈ P.parts,
            (-(D.card : ℝ)⁻¹) ^ (B.card - 1) * empAvg D (fun x => ∏ i ∈ B, f i x)
    wrTupleExpectation D 3 (fun z => ∏ i : Fin 3, f i (z i)) = 1 ∧
      unweightedRHS = 5 / 6 ∧
      unweightedRHS ≠ wrTupleExpectation D 3 (fun z => ∏ i : Fin 3, f i (z i)) := by
  dsimp only
  have hD : ({0, 1, 2, 3} : Finset ℕ).card = 4 := by decide
  have hexp : wrTupleExpectation ({0, 1, 2, 3} : Finset ℕ) 3 (fun _ => ∏ _i : Fin 3, (1 : ℝ)) = 1 :=
    by simpa using wrTupleExpectation_const (D := ({0, 1, 2, 3} : Finset ℕ)) (k := 3) (by decide) 1
  have havg1 : empAvg ({0, 1, 2, 3} : Finset ℕ) (fun _ => (1 : ℝ)) = 1 :=
    empAvg_const _ ⟨0, by decide⟩ 1
  have htrue := wrTupleExpectation_prod_eq_finpartition (D := ({0, 1, 2, 3} : Finset ℕ))
    (k := 3) (by decide) (fun _ _ => (1 : ℝ))
  simp only [Finset.prod_const_one, havg1, mul_one, hD] at htrue; push_cast at htrue
  have hp : (∏ i ∈ Finset.range 3, (4 : ℝ) / ((4 : ℝ) - i)) = 8 / 3 := by
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one]; norm_num
  have htrue1 : (1 : ℝ) = (8 / 3 : ℝ) * ∑ P : Finpartition (Finset.univ : Finset (Fin 3)),
      ∏ B ∈ P.parts, (-(4 : ℝ)⁻¹) ^ (B.card - 1) * ((B.card - 1).factorial : ℝ) := by
    rw [← hp, ← htrue]; simpa using hexp.symm
  let Ptop : Finpartition (Finset.univ : Finset (Fin 3)) :=
    Finpartition.indiscrete
      (Finset.univ_nonempty : (Finset.univ : Finset (Fin 3)).Nonempty).ne_empty
  have hdiff : ∀ P : Finpartition (Finset.univ : Finset (Fin 3)), P ≠ Ptop →
      (∏ B ∈ P.parts, (-(4 : ℝ)⁻¹) ^ (B.card - 1) * ((B.card - 1).factorial : ℝ)) =
        ∏ B ∈ P.parts, (-(4 : ℝ)⁻¹) ^ (B.card - 1) := fun P hP =>
    Finset.prod_congr rfl fun B hB => by
      have hB_le : B.card ≤ 2 := by
        have hle3 : B.card ≤ 3 := by simpa using Finset.card_le_univ B
        by_contra hlt
        have hBu := Finset.eq_univ_of_card B (by simpa using (by omega : B.card = 3))
        apply hP; ext C; simp only [Ptop, Finpartition.indiscrete_parts, Finset.mem_singleton]
        refine ⟨fun hC => ?_, fun hC => by simpa [hC, hBu] using hB⟩
        obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hC
        exact (P.eq_of_mem_parts hC hB hx (hBu ▸ Finset.mem_univ x)).trans hBu
      have h1 : 1 ≤ B.card := (P.nonempty_of_mem_parts hB).card_pos
      rcases (by omega : B.card = 1 ∨ B.card = 2) with h | h <;> simp [h]
  have hsplit_true :
      (∑ P : Finpartition (Finset.univ : Finset (Fin 3)),
          ∏ B ∈ P.parts, (-(4 : ℝ)⁻¹) ^ (B.card - 1) * ((B.card - 1).factorial : ℝ)) -
        ∑ P : Finpartition (Finset.univ : Finset (Fin 3)),
          ∏ B ∈ P.parts, (-(4 : ℝ)⁻¹) ^ (B.card - 1) = (4 : ℝ)⁻¹ ^ 2 := by
    rw [← Finset.sum_sub_distrib,
      Finset.sum_eq_single Ptop (fun P _ hP => sub_eq_zero.mpr (hdiff P hP))
        (fun h => (h (Finset.mem_univ _)).elim)]
    simp only [Ptop, Finpartition.indiscrete_parts, Finset.prod_singleton, Finset.card_univ,
      Fintype.card_fin]; norm_num
  have hrhs : (∏ i ∈ Finset.range 3, (({0, 1, 2, 3} : Finset ℕ).card : ℝ) /
        ((({0, 1, 2, 3} : Finset ℕ).card : ℝ) - i)) *
      ∑ P : Finpartition (Finset.univ : Finset (Fin 3)),
        ∏ B ∈ P.parts, (-(({0, 1, 2, 3} : Finset ℕ).card : ℝ)⁻¹) ^ (B.card - 1) *
          empAvg ({0, 1, 2, 3} : Finset ℕ) (fun _ => ∏ _i ∈ B, (1 : ℝ)) = 5 / 6 := by
    simp only [Finset.prod_const_one, havg1, mul_one, hD]; push_cast; rw [hp]; linarith
  simp only [Finset.prod_const_one] at hrhs hexp ⊢
  refine ⟨hexp, hrhs, ?_⟩; rw [hrhs, hexp]; norm_num

/-- Counterexample to using the `i ≤ k` product prefactor `∏_{i=0}^k n / (n - i)`:
with strictly positive denominators (`n > k`), at `k = 1, n = 2` (`D = {0, 1}`) it yields
`2 ≠ 1`, and at `k = 2, n = 3` (`D = {0, 1, 2}`) it yields `3 ≠ 1`. -/
theorem lemma_chain_cond_exp_upper_bound_counterexample :
    let D1 : Finset ℕ := {0, 1}
    let D2 : Finset ℕ := {0, 1, 2}
    let f1 : Fin 1 → ℕ → ℝ := fun _ _ => 1
    let paper1 : ℝ :=
      (∏ i ∈ Finset.range (1 + 1), (D1.card : ℝ) / ((D1.card : ℝ) - i)) * empAvg D1 (f1 0)
    let paper2 : ℝ :=
      (∏ i ∈ Finset.range (2 + 1), (D2.card : ℝ) / ((D2.card : ℝ) - i)) *
        (empAvg D2 (fun _ => (1 : ℝ)) - (D2.card : ℝ)⁻¹ * empAvg D2 (fun _ => (1 : ℝ)))
    wrTupleExpectation D1 1 (fun z => f1 0 (z 0)) = 1 ∧ paper1 = 2 ∧
      paper1 ≠ wrTupleExpectation D1 1 (fun z => f1 0 (z 0)) ∧
      wrTupleExpectation D2 2 (fun _ => (1 : ℝ)) = 1 ∧ paper2 = 3 ∧
      paper2 ≠ wrTupleExpectation D2 2 (fun _ => (1 : ℝ)) := by
  dsimp only
  have hD1 : ({0, 1} : Finset ℕ).card = 2 := by decide
  have hD2 : ({0, 1, 2} : Finset ℕ).card = 3 := by decide
  have hexp1 : wrTupleExpectation ({0, 1} : Finset ℕ) 1 (fun _ => (1 : ℝ)) = 1 :=
    wrTupleExpectation_const (by decide) 1
  have hexp2 : wrTupleExpectation ({0, 1, 2} : Finset ℕ) 2 (fun _ => (1 : ℝ)) = 1 :=
    wrTupleExpectation_const (by decide) 1
  have havg1 : empAvg ({0, 1} : Finset ℕ) (fun _ => (1 : ℝ)) = 1 :=
    empAvg_const _ ⟨0, by decide⟩ 1
  have havg2 : empAvg ({0, 1, 2} : Finset ℕ) (fun _ => (1 : ℝ)) = 1 :=
    empAvg_const _ ⟨0, by decide⟩ 1
  have hp1 : (∏ i ∈ Finset.range 2, (({0, 1} : Finset ℕ).card : ℝ) /
      ((({0, 1} : Finset ℕ).card : ℝ) - i)) *
      empAvg ({0, 1} : Finset ℕ) (fun _ => (1 : ℝ)) = 2 := by
    rw [Finset.prod_range_succ, Finset.prod_range_one, hD1, havg1]; norm_num
  have hp2 : (∏ i ∈ Finset.range 3, (({0, 1, 2} : Finset ℕ).card : ℝ) /
      ((({0, 1, 2} : Finset ℕ).card : ℝ) - i)) *
      (empAvg ({0, 1, 2} : Finset ℕ) (fun _ => (1 : ℝ)) -
        (({0, 1, 2} : Finset ℕ).card : ℝ)⁻¹ * empAvg ({0, 1, 2} : Finset ℕ) (fun _ => (1 : ℝ))) =
      3 := by
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one, hD2, havg2]
    norm_num
  refine ⟨hexp1, hp1, ?_, hexp2, hp2, ?_⟩
  · rw [hexp1, hp1]; norm_num
  · rw [hexp2, hp2]; norm_num

end ChainCondExp


end Papers.arxiv_2312_16143
