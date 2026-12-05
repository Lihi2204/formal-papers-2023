module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "The third positive
   element in the greedy $B_h$-set", arXiv:2310.14426v2 (submitted 2023-11-18; manuscript dated
   November 19, 2023), https://arxiv.org/abs/2310.14426v2. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Additive.HigherSidon

import Mathlib.Data.Sym.Card

/-!
# Foundations of $B_h$-Sets in Semigroups, Monoids, and Integers

This module formalizes the general $B_h$-set foundations from Section 1 of Melvyn B. Nathanson,
*The third positive element in the greedy $B_h$-set* (`arXiv:2310.14426v2`), covering $h$-fold
sumsets and $B_h$-sets in additive abelian semigroups, the unordered and monotone representation
functions $r_{A,h}(n)$, finite sumset cardinality criteria, multiplicity-vector characterizations,
finite-subset compactness and monotone unions of $B_h[g]$ sets, and translation/reflection
invariance and normalization to nonnegative integer sets with minimum `0`. All declarations are
scoped inside `namespace Papers.arxiv_2310_14426`.

## Main declarations

* `Set.semigroupSumset`, `Set.semigroupSumset_def`, `Set.semigroupSumset_zero`,
  `Set.semigroupSumset_one`, `Set.semigroupSumset_succ_of_pos`, `Set.semigroupSumset_eq_nsmul`,
  `Set.semigroupTupleSum`, `Set.semigroupTupleSum_zero`, `Set.semigroupTupleSum_succ`,
  `Set.semigroupTupleSum_comp_perm`, `Set.semigroupTupleSum_eq_sum`,
  `Set.semigroupSymSum`, `Set.semigroupSymSum_cons_nil`, `Set.semigroupSymSum_cons`,
  `Set.semigroupSymSum_eq_sum`, `Set.mem_semigroupSumset_succ_iff`, `Set.IsSemigroupBhSet`,
  `Set.isSemigroupBhSet_def`, `Set.isSemigroupBhSet_iff`, `Set.isSemigroupBhSet_zero`,
  `Set.isSemigroupBhSet_succ`, `Set.isSemigroupBhSet_iff_isAddSidonOfOrder`,
  `Set.isSemigroupBhSet_two_iff_isAddSidon`:
  $h$-fold sumsets, semigroup $B_h$-sets, and bridge to `Set.IsAddSidonOfOrder`.
* `Set.semigroupRepCount`, `Set.semigroupRepCount_def`, `Set.semigroupRepCount_zero`,
  `Set.semigroupRepCount_empty`, `Set.semigroupRepCount_succ_eq_unorderedAddRepCount_image`,
  `Set.semigroupRepCount_eq_unorderedAddRepCount`,
  `Set.semigroupRepCount_pos_iff_mem_semigroupSumset`,
  `Set.isSemigroupBhSet_iff_semigroupRepCount_le_one`,
  `Set.isSemigroupBhSet_iff_forall_mem_semigroupSumset_eq_one`, `Finset.semigroupSumset`,
  `Finset.semigroupSumset_def`, `Finset.semigroupSumset_zero`, `Finset.semigroupSumset_one`,
  `Finset.semigroupSumset_succ_of_pos`, `Finset.coe_semigroupSumset`,
  `Finset.semigroupSumset_eq_nsmul`, `Finset.semigroupRepCount`, `Finset.semigroupRepCount_def`,
  `Finset.semigroupRepCount_zero`, `Finset.semigroupRepCount_empty`,
  `Finset.coe_semigroupRepCount`, `Finset.semigroupRepCount_eq_unorderedAddRepCount`,
  `Finset.semigroupRepCount_pos_iff_mem_semigroupSumset`,
  `Finset.isSemigroupBhSet_coe_iff_semigroupRepCount_le_one`,
  `Finset.isSemigroupBhSet_coe_iff_forall_mem_semigroupSumset_eq_one`,
  `Finset.card_semigroupSumset_le_choose`,
  `Finset.card_semigroupSumset_eq_choose_iff_isSemigroupBhSet`:
  semigroup representation counts, $B_h$-set criteria, and finite sumset cardinality bounds.
* `Set.unorderedAddRepCount`, `Set.unorderedAddRepCount_def`,
  `Set.unorderedAddRepCount_zero_zero`, `Set.unorderedAddRepCount_zero_of_ne`,
  `Set.unorderedAddRepCount_empty`, `Set.unorderedAddRepCount_pos_iff_mem_nsmul`,
  `Finset.unorderedAddRepCount`, `Finset.unorderedAddRepCount_def`,
  `Finset.unorderedAddRepCount_zero`, `Finset.unorderedAddRepCount_empty`,
  `Finset.coe_unorderedAddRepCount`, `Finset.unorderedAddRepCount_pos_iff_mem_nsmul`:
  unordered representation counts $r_{A,h}(n)$ on monoid sets and finite sets.
* `Set.isAddSidonOfOrder_iff_unorderedAddRepCount_le`,
  `Set.isAddSidonOfOrder_one_iff_unorderedAddRepCount_le_one`,
  `Set.isAddSidonOfOrder_one_iff_forall_mem_nsmul_unorderedAddRepCount_eq_one`,
  `Finset.isAddSidonOfOrder_coe_iff_unorderedAddRepCount_le`,
  `Finset.isAddSidonOfOrder_coe_one_iff_unorderedAddRepCount_le_one`,
  `Finset.isAddSidonOfOrder_coe_one_iff_forall_mem_nsmul_unorderedAddRepCount_eq_one`,
  `Finset.card_sym_eq_choose`, `Finset.card_nsmul_le_choose`,
  `Finset.card_nsmul_eq_choose_iff_isAddSidonOfOrder`:
  monoid representation-count and finite sumset cardinality characterizations of $B_h$-sets.
* `Set.monotoneAddRepCount`, `Set.monotoneAddRepCount_def`,
  `Set.monotoneAddRepCount_eq_unorderedAddRepCount`, `Finset.monotoneAddRepCount`,
  `Finset.monotoneAddRepCount_def`, `Finset.coe_monotoneAddRepCount`,
  `Finset.monotoneAddRepCount_eq_unorderedAddRepCount`, `Set.isAddSidonOfOrder_one_iff_monotone`,
  `Finset.isAddSidonOfOrder_one_iff_coeff`:
  monotone $h$-tuple counts on arbitrary and finite sets and multiplicity-vector criteria.
* `Set.isAddSidonOfOrder_iff_forall_finset_subset`, `Set.isAddSidonOfOrder_iUnion_of_monotone`,
  `Set.isAddSidonOfOrder_iUnion_set_of_monotone`:
  finite-subset compactness and monotone union stability for $B_h[g]$ sets.
* `Set.isAddSidonOfOrder_vadd_set`, `Set.isAddSidonOfOrder_neg`,
  `Set.isAddSidonOfOrder_sub_left`, `Int.isAddSidonOfOrder_natCast_preimage`,
  `Int.exists_vadd_subset_nonneg_min_zero_isAddSidonOfOrder`,
  `Int.exists_vadd_nat_zero_mem_isAddSidonOfOrder`:
  translation and reflection invariance for $B_h[g]$ sets and reduction of bounded-below integer
  sets to nonnegative integer sets containing `0`.

## Source correspondence

Section 1 (`lines 174–238`, excluding `{0, 1, 3, 7}` and `{0} ∪ {3^i}`) of
`main.tex`:
* Lines `176–180`: `Set.semigroupSumset`, `Set.semigroupSumset_eq_nsmul`,
  `Set.mem_semigroupSumset_succ_iff`, `Finset.semigroupSumset`, `Finset.coe_semigroupSumset`,
  `Finset.semigroupSumset_eq_nsmul`.
* Lines `193–211`: `Set.semigroupTupleSum`, `Set.semigroupSymSum`, `Set.IsSemigroupBhSet`,
  `Set.isSemigroupBhSet_iff_isAddSidonOfOrder`, `Set.semigroupRepCount`,
  `Set.semigroupRepCount_pos_iff_mem_semigroupSumset`,
  `Set.isSemigroupBhSet_iff_semigroupRepCount_le_one`,
  `Set.isSemigroupBhSet_iff_forall_mem_semigroupSumset_eq_one`, `Finset.semigroupRepCount`,
  `Set.unorderedAddRepCount`, `Finset.unorderedAddRepCount`,
  `Set.isAddSidonOfOrder_one_iff_unorderedAddRepCount_le_one`,
  `Set.isAddSidonOfOrder_one_iff_forall_mem_nsmul_unorderedAddRepCount_eq_one`,
  `Set.isAddSidonOfOrder_two_one_iff_isAddSidon`.
* Line `212`: `Finset.card_semigroupSumset_le_choose`,
  `Finset.card_semigroupSumset_eq_choose_iff_isSemigroupBhSet`, `Finset.card_nsmul_le_choose`,
  `Finset.card_nsmul_eq_choose_iff_isAddSidonOfOrder`.
* Lines `214–225`: `Set.monotoneAddRepCount`, `Set.monotoneAddRepCount_eq_unorderedAddRepCount`,
  `Finset.monotoneAddRepCount`, `Finset.coe_monotoneAddRepCount`,
  `Finset.monotoneAddRepCount_eq_unorderedAddRepCount`,
  `Set.isAddSidonOfOrder_one_iff_monotone`, `Finset.isAddSidonOfOrder_one_iff_coeff`.
* Lines `233–237`: `Set.isAddSidonOfOrder_vadd_set`, `Set.isAddSidonOfOrder_neg`,
  `Set.isAddSidonOfOrder_sub_left`, `Int.exists_vadd_subset_nonneg_min_zero_isAddSidonOfOrder`,
  `Int.exists_vadd_nat_zero_mem_isAddSidonOfOrder`.
-/

@[expose] public section

open Finset
open scoped Pointwise

namespace Papers.arxiv_2310_14426

section PrivateHelpers

private def optStep {X : Type*} [Add X] : Option X → X → Option X
  | none, x => some x
  | some a, x => some (a + x)

private lemma rightCommutative_optStep {X : Type*} [AddCommSemigroup X] :
    RightCommutative (optStep (X := X)) :=
  ⟨fun y a b ↦ by rcases y with _ | c <;> simp [optStep, add_comm, add_left_comm]⟩

private lemma list_ofFn_snoc {X : Type*} {n : ℕ} (f : Fin (n + 1) → X) :
    List.ofFn f = List.ofFn (fun i : Fin n ↦ f i.castSucc) ++ [f (Fin.last n)] := by
  apply List.ext_getElem
  · simp
  · intro i hi1 _
    rw [List.getElem_ofFn]
    by_cases hlt : i < n
    · rw [List.getElem_append_left (by simpa using hlt), List.getElem_ofFn]; rfl
    · have heq : i = n := by simp only [List.length_ofFn] at hi1; omega
      rw [List.getElem_append_right (by simpa using heq.ge)]
      simp only [List.length_ofFn, heq, Nat.sub_self, List.getElem_singleton]; rfl

private lemma sum_ite_ofFn_eq_count {α : Type*} [DecidableEq α] :
    ∀ {n : ℕ} (u : Fin n → α) (a : α),
      (∑ i : Fin n, if u i = a then 1 else 0) = Multiset.count a (List.ofFn u : Multiset α)
  | 0, u, a => by simp
  | m + 1, u, a => by
    rw [Fin.sum_univ_succ, List.ofFn_succ, sum_ite_ofFn_eq_count (fun i : Fin m ↦ u i.succ) a]
    change (if u 0 = a then 1 else 0) +
        Multiset.count a (List.ofFn (fun i : Fin m ↦ u i.succ) : Multiset α) =
      Multiset.count a (u 0 ::ₘ (List.ofFn (fun i : Fin m ↦ u i.succ) : Multiset α))
    rw [Multiset.count_cons]
    by_cases h : u 0 = a <;> simp [h, add_comm, Ne.symm]

private lemma multiset_ofFn_eq_iff_exists_perm {α : Type*} {n : ℕ} (f g : Fin n → α) :
    (List.ofFn f : Multiset α) = (List.ofFn g : Multiset α) ↔
      ∃ σ : Equiv.Perm (Fin n), g = f ∘ σ := by
  refine ⟨fun h ↦ ?_, fun ⟨σ, hσ⟩ ↦ hσ ▸ Quotient.sound (Equiv.Perm.ofFn_comp_perm σ f).symm⟩
  classical
  have hcount : ∀ a : α,
      Fintype.card {j : Fin n // g j = a} = Fintype.card {i : Fin n // f i = a} := by
    intro a
    have hcard_fn : ∀ u : Fin n → α,
        Fintype.card {i : Fin n // u i = a} = Multiset.count a (List.ofFn u : Multiset α) :=
      fun u ↦ by rw [Fintype.card_subtype, Finset.card_filter]; exact sum_ite_ofFn_eq_count u a
    rw [hcard_fn g, hcard_fn f, h]
  let e : ∀ a : α, {j : Fin n // g j = a} ≃ {i : Fin n // f i = a} :=
    fun a ↦ Fintype.equivOfCardEq (hcount a)
  exact ⟨(Equiv.sigmaFiberEquiv g).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv f)),
    funext fun j ↦ (e (g j) ⟨j, rfl⟩).2.symm⟩

private def tupleToSym {α : Type*} (h : ℕ) (a : Fin h → α) : Sym α h :=
  ⟨↑(List.ofFn a), by simp⟩

private lemma mem_tupleToSym_of_mem {α : Type*} {h : ℕ} {a : Fin h → α} {x : α}
    (hx : x ∈ tupleToSym h a) : ∃ i : Fin h, a i = x :=
  List.mem_ofFn.mp (by simpa [tupleToSym, ← Sym.mem_coe, Multiset.mem_coe] using hx)

private lemma tupleToSym_coe_sum {α : Type*} [AddCommMonoid α] {h : ℕ} (a : Fin h → α) :
    ((tupleToSym h a : Sym α h) : Multiset α).sum = ∑ i, a i := by
  change (List.ofFn a : Multiset α).sum = ∑ i, a i
  rw [Multiset.sum_coe, List.sum_ofFn]

private noncomputable def symToTuple {α : Type*} {n : ℕ} (m : Sym α n) : Fin n → α :=
  let l := Quotient.out (m : Multiset α)
  have hl : l.length = n := by
    simpa [l] using congrArg Multiset.card (Quotient.out_eq (m : Multiset α))
  fun i ↦ l[i.val]'(hl.symm ▸ i.isLt)

private lemma symToTuple_mem {α : Type*} {n : ℕ} (m : Sym α n) (i : Fin n) :
    symToTuple m i ∈ m := by
  let l := Quotient.out (m : Multiset α)
  have hl_coe : (l : Multiset α) = (m : Multiset α) := Quotient.out_eq _
  rw [← Sym.mem_coe, ← hl_coe, Multiset.mem_coe]
  exact List.getElem_mem _

private lemma multiset_ofFn_symToTuple {α : Type*} {n : ℕ} (m : Sym α n) :
    (List.ofFn (symToTuple m) : Multiset α) = (m : Multiset α) := by
  let l := Quotient.out (m : Multiset α)
  have hl_coe : (l : Multiset α) = (m : Multiset α) := Quotient.out_eq _
  have hl_len : l.length = n := by simpa using congrArg Multiset.card hl_coe
  have hlist : List.ofFn (symToTuple m) = l :=
    List.ext_getElem (by simp [hl_len]) fun i hi1 _ ↦ by rw [List.getElem_ofFn]; rfl
  rw [hlist, hl_coe]

private lemma sum_symToTuple {α : Type*} [AddCommMonoid α] {n : ℕ} (m : Sym α n) :
    ∑ i, symToTuple m i = (m : Multiset α).sum := by
  rw [← List.sum_ofFn, ← Multiset.sum_coe, multiset_ofFn_symToTuple]

private def symToMonotoneTuple {α : Type*} [LinearOrder α] (h : ℕ) (m : Sym α h) : Fin h → α :=
  let l := (m : Multiset α).sort (· ≤ ·)
  have hl : l.length = h := by rw [Multiset.length_sort, Sym.card_coe]
  fun i ↦ l[i.val]'(hl.symm ▸ i.isLt)

private lemma monotone_symToMonotoneTuple {α : Type*} [LinearOrder α] (h : ℕ) (m : Sym α h) :
    Monotone (symToMonotoneTuple h m) := by
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (List.pairwise_iff_getElem.mp (Multiset.pairwise_sort _ _)) i.val j.val _ _ hlt

private lemma symToMonotoneTuple_mem {α : Type*} [LinearOrder α] (h : ℕ) (m : Sym α h)
    (i : Fin h) : symToMonotoneTuple h m i ∈ m := by
  rw [← Sym.mem_coe, ← Multiset.mem_sort (· ≤ ·)]
  exact List.getElem_mem _

private lemma list_ofFn_symToMonotoneTuple {α : Type*} [LinearOrder α] (h : ℕ) (m : Sym α h) :
    List.ofFn (symToMonotoneTuple h m) = (m : Multiset α).sort (· ≤ ·) := by
  apply List.ext_getElem (by simp [Multiset.length_sort]) fun i hi1 _ ↦ by
    rw [List.getElem_ofFn]; rfl

private lemma sum_symToMonotoneTuple {α : Type*} [LinearOrder α] [AddCommMonoid α]
    (h : ℕ) (m : Sym α h) :
    ∑ i, symToMonotoneTuple h m i = (m : Multiset α).sum := by
  rw [← List.sum_ofFn, list_ofFn_symToMonotoneTuple, ← Multiset.sum_coe, Multiset.sort_eq]

private lemma list_ofFn_eq_sort_of_monotone {α : Type*} [LinearOrder α] {h : ℕ}
    {a : Fin h → α} (ha : Monotone a) :
    ((List.ofFn a : Multiset α)).sort (· ≤ ·) = List.ofFn a :=
  (by rw [← Multiset.coe_eq_coe, Multiset.sort_eq] :
    List.Perm ((List.ofFn a : Multiset α).sort (· ≤ ·)) (List.ofFn a)).eq_of_pairwise'
      (Multiset.pairwise_sort _ _) ha.sortedLE_ofFn.pairwise

private def semigroupAddEmbed {X : Type*} (x : X) : Additive (WithOne (Multiplicative X)) :=
  Additive.ofMul (WithOne.coe (Multiplicative.ofAdd x))

private lemma semigroupAddEmbed_inj {X : Type*} :
    Function.Injective (semigroupAddEmbed (X := X)) :=
  fun _ _ h ↦ Multiplicative.ofAdd.injective (WithOne.coe_injective (Additive.ofMul.injective h))

private lemma semigroupAddEmbed_add {X : Type*} [Add X] (x y : X) :
    semigroupAddEmbed (x + y) = semigroupAddEmbed x + semigroupAddEmbed y := rfl

end PrivateHelpers

end Papers.arxiv_2310_14426

section
open Set
namespace Papers.arxiv_2310_14426.Set

/-! ### Semigroup $h$-Fold Sumsets and $B_h$-Sets -/

section SemigroupSumset

variable {X : Type*} [Add X]

/-- The `h`-fold sumset of `A : Set X` in an additive magma/semigroup: `0 ↦ ∅`, `1 ↦ A`, and
`n + 2 ↦ semigroupSumset (n + 1) A + A`. -/
def semigroupSumset (h : ℕ) (A : Set X) : Set X :=
  match h with
  | 0 => ∅
  | 1 => A
  | n + 2 => semigroupSumset (n + 1) A + A

/-- Definitional equality unfolding `Set.semigroupSumset`. -/
theorem semigroupSumset_def (h : ℕ) (A : Set X) :
    semigroupSumset h A = match h with
      | 0 => ∅ | 1 => A | n + 2 => semigroupSumset (n + 1) A + A := by
  cases h with | zero => rfl | succ n => cases n <;> rfl

/-- The `0`-fold semigroup sumset is empty. -/
@[simp]
theorem semigroupSumset_zero (A : Set X) : semigroupSumset 0 A = ∅ := rfl

/-- The `1`-fold semigroup sumset of `A` is `A`. -/
@[simp]
theorem semigroupSumset_one (A : Set X) : semigroupSumset 1 A = A := rfl

/-- For `0 < n`, the `(n + 1)`-fold semigroup sumset satisfies
`semigroupSumset (n + 1) A = semigroupSumset n A + A`. -/
@[simp]
theorem semigroupSumset_succ_of_pos {n : ℕ} (hn : 0 < n) (A : Set X) :
    semigroupSumset (n + 1) A = semigroupSumset n A + A := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'; rfl

/-- Left-associated sum of a nonempty `(n + 1)`-tuple in an additive magma `X`. -/
def semigroupTupleSum : ∀ {n : ℕ}, (Fin (n + 1) → X) → X
  | 0, f => f 0
  | _ + 1, f => semigroupTupleSum (fun i ↦ f i.castSucc) + f (Fin.last _)

/-- At length `1`, `Set.semigroupTupleSum f` equals `f 0`. -/
@[simp]
theorem semigroupTupleSum_zero (f : Fin 1 → X) : semigroupTupleSum f = f 0 := rfl

/-- Step equation unfolding `Set.semigroupTupleSum` on a `(n + 2)`-tuple. -/
@[simp]
theorem semigroupTupleSum_succ {n : ℕ} (f : Fin (n + 2) → X) :
    semigroupTupleSum f = semigroupTupleSum (fun i ↦ f i.castSucc) + f (Fin.last _) := rfl

/-- An element `x` belongs to `Set.semigroupSumset (n + 1) A` if and only if `x` is
`Set.semigroupTupleSum f` for some `(n + 1)`-tuple `f` with entries in `A`. -/
theorem mem_semigroupSumset_succ_iff {n : ℕ} {A : Set X} {x : X} :
    x ∈ semigroupSumset (n + 1) A ↔
      ∃ f : Fin (n + 1) → X, (∀ i, f i ∈ A) ∧ semigroupTupleSum f = x := by
  induction n generalizing x with
  | zero =>
    rw [semigroupSumset_one]
    exact ⟨fun hx ↦ ⟨fun _ ↦ x, fun _ ↦ hx, rfl⟩, fun ⟨f, hf, hfx⟩ ↦ hfx ▸ hf 0⟩
  | succ m ih =>
    rw [semigroupSumset_succ_of_pos (Nat.succ_pos m), Set.mem_add]
    refine ⟨?_, fun ⟨f, hf, hfx⟩ ↦ hfx ▸ ⟨semigroupTupleSum (fun i ↦ f i.castSucc),
      ih.mpr ⟨_, fun i ↦ hf _, rfl⟩, f (Fin.last _), hf _, rfl⟩⟩
    rintro ⟨y, hy, z, hz, rfl⟩
    obtain ⟨g, hg, rfl⟩ := ih.mp hy
    refine ⟨Fin.snoc g z, fun i ↦ Fin.lastCases (by simpa [Fin.snoc_last] using hz)
      (fun j ↦ by simpa [Fin.snoc_castSucc] using hg j) i, ?_⟩
    rw [semigroupTupleSum_succ, Fin.snoc_last]
    congr 1; congr 1; ext j; simp

end SemigroupSumset

section AddCommSemigroup

variable {X : Type*} [AddCommSemigroup X]

private lemma foldl_optStep_ofFn :
    ∀ {n : ℕ} (f : Fin (n + 1) → X),
      (List.ofFn f).foldl optStep none = some (semigroupTupleSum f)
  | 0, f => by simp [optStep]
  | m + 1, f => by
    rw [list_ofFn_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil,
      foldl_optStep_ofFn (fun i : Fin (m + 1) ↦ f i.castSucc), semigroupTupleSum_succ]; rfl

/-- In an additive commutative semigroup, `Set.semigroupTupleSum` is invariant under permutations
of the index set `Fin (n + 1)`. -/
theorem semigroupTupleSum_comp_perm {n : ℕ} (f : Fin (n + 1) → X)
    (σ : Equiv.Perm (Fin (n + 1))) :
    semigroupTupleSum (f ∘ σ) = semigroupTupleSum f := by
  apply Option.some.inj
  rw [← foldl_optStep_ofFn (f ∘ σ), ← foldl_optStep_ofFn f]
  exact List.Perm.foldl_eq (rcomm := rightCommutative_optStep)
    (Equiv.Perm.ofFn_comp_perm σ f) none

private lemma semigroupAddEmbed_semigroupTupleSum :
    ∀ {n : ℕ} (f : Fin (n + 1) → X),
      semigroupAddEmbed (semigroupTupleSum f) = ∑ i, semigroupAddEmbed (f i)
  | 0, f => by simp
  | m + 1, f => by
    rw [semigroupTupleSum_succ, semigroupAddEmbed_add, semigroupAddEmbed_semigroupTupleSum,
      ← Fin.sum_univ_castSucc (fun i ↦ semigroupAddEmbed (f i))]

/-- The semigroup sum of a nonempty unordered `(k + 1)`-multiset `m : Sym X (k + 1)` in an
additive commutative semigroup `X`. -/
def semigroupSymSum {k : ℕ} (m : Sym X (k + 1)) : X :=
  Multiplicative.toAdd <|
    @WithOne.unone (Multiplicative X)
      (Additive.toMul ((m : Multiset X).map (fun x : X ↦
        Additive.ofMul (WithOne.coe (Multiplicative.ofAdd x)))).sum) <| by
      obtain ⟨a, s, rfl⟩ := Sym.exists_eq_cons_of_succ m
      rw [Sym.coe_cons, Multiset.map_cons, Multiset.sum_cons]
      change (WithOne.coe (Multiplicative.ofAdd a) *
        Additive.toMul ((s : Multiset X).map (fun x : X ↦
          Additive.ofMul (WithOne.coe (Multiplicative.ofAdd x)))).sum) ≠ 1
      cases Additive.toMul ((s : Multiset X).map (fun x : X ↦
          Additive.ofMul (WithOne.coe (Multiplicative.ofAdd x)))).sum using WithOne.recOneCoe with
      | one => simp
      | coe b => rw [← WithOne.coe_mul]; exact WithOne.coe_ne_one

private lemma semigroupAddEmbed_semigroupSymSum {k : ℕ} (m : Sym X (k + 1)) :
    semigroupAddEmbed (semigroupSymSum m) = ((m : Multiset X).map semigroupAddEmbed).sum := by
  dsimp only [semigroupSymSum, semigroupAddEmbed]
  change Additive.ofMul (WithOne.coe (WithOne.unone _)) = _
  rw [WithOne.coe_unone]
  rfl

/-- At length `1`, `Set.semigroupSymSum (a ::ₛ Sym.nil)` equals `a`. -/
@[simp]
theorem semigroupSymSum_cons_nil (a : X) : semigroupSymSum (a ::ₛ Sym.nil) = a := by
  apply semigroupAddEmbed_inj
  rw [semigroupAddEmbed_semigroupSymSum]
  simp [Sym.coe_cons, Sym.coe_nil]

/-- Step equation for `Set.semigroupSymSum` on `a ::ₛ m`. -/
@[simp]
theorem semigroupSymSum_cons {k : ℕ} (a : X) (m : Sym X (k + 1)) :
    semigroupSymSum (a ::ₛ m) = a + semigroupSymSum m := by
  apply semigroupAddEmbed_inj
  rw [semigroupAddEmbed_add, semigroupAddEmbed_semigroupSymSum,
    semigroupAddEmbed_semigroupSymSum, Sym.coe_cons, Multiset.map_cons, Multiset.sum_cons]

private lemma semigroupSymSum_tupleToSym {k : ℕ} (f : Fin (k + 1) → X) :
    semigroupSymSum (tupleToSym (k + 1) f) = semigroupTupleSum f := by
  apply semigroupAddEmbed_inj
  rw [semigroupAddEmbed_semigroupSymSum, semigroupAddEmbed_semigroupTupleSum]
  change ((List.ofFn f : Multiset X).map semigroupAddEmbed).sum = ∑ i, semigroupAddEmbed (f i)
  rw [Multiset.map_coe, Multiset.sum_coe, List.map_ofFn, List.sum_ofFn]; rfl

private lemma semigroupSymSum_symToTuple {k : ℕ} (m : Sym X (k + 1)) :
    semigroupSymSum m = semigroupTupleSum (symToTuple m) := by
  rw [← semigroupSymSum_tupleToSym (symToTuple m)]
  congr 1; exact Sym.coe_injective (multiset_ofFn_symToTuple m).symm

/-- A subset `A` of an additive commutative semigroup `X` is a $B_h$-set if for `h = k + 1`,
any two `(k + 1)`-tuples in `A` with equal `Set.semigroupTupleSum` agree up to permutation (and
every subset is a $B_0$-set). -/
def IsSemigroupBhSet (A : Set X) (h : ℕ) : Prop :=
  match h with
  | 0 => True
  | k + 1 =>
    ∀ f g : Fin (k + 1) → X, (∀ i, f i ∈ A) → (∀ i, g i ∈ A) →
      semigroupTupleSum f = semigroupTupleSum g → ∃ σ : Equiv.Perm (Fin (k + 1)), g = f ∘ σ

/-- Definitional equality unfolding `Set.IsSemigroupBhSet`. -/
theorem isSemigroupBhSet_def (A : Set X) (h : ℕ) :
    IsSemigroupBhSet A h =
      match h with
      | 0 => True
      | k + 1 =>
        ∀ f g : Fin (k + 1) → X, (∀ i, f i ∈ A) → (∀ i, g i ∈ A) →
          semigroupTupleSum f = semigroupTupleSum g →
            ∃ σ : Equiv.Perm (Fin (k + 1)), g = f ∘ σ := rfl

/-- Logical characterization unfolding `Set.IsSemigroupBhSet`. -/
theorem isSemigroupBhSet_iff {A : Set X} {h : ℕ} :
    IsSemigroupBhSet A h ↔
      match h with
      | 0 => True
      | k + 1 =>
        ∀ f g : Fin (k + 1) → X, (∀ i, f i ∈ A) → (∀ i, g i ∈ A) →
          semigroupTupleSum f = semigroupTupleSum g →
            ∃ σ : Equiv.Perm (Fin (k + 1)), g = f ∘ σ := Iff.rfl

/-- Every subset of an additive commutative semigroup is a $B_0$-set. -/
@[simp]
theorem isSemigroupBhSet_zero (A : Set X) : IsSemigroupBhSet A 0 := trivial

/-- Characterization of `Set.IsSemigroupBhSet` at positive order `k + 1`. -/
theorem isSemigroupBhSet_succ {A : Set X} {k : ℕ} :
    IsSemigroupBhSet A (k + 1) ↔
      ∀ f g : Fin (k + 1) → X, (∀ i, f i ∈ A) → (∀ i, g i ∈ A) →
        semigroupTupleSum f = semigroupTupleSum g →
          ∃ σ : Equiv.Perm (Fin (k + 1)), g = f ∘ σ := Iff.rfl

end AddCommSemigroup

section AddCommMonoidSemigroupBridge

variable {X : Type*} [AddCommMonoid X]

/-- In an additive commutative monoid, `Set.semigroupSumset h A` agrees with `h • A` for `1 ≤ h`. -/
theorem semigroupSumset_eq_nsmul {h : ℕ} (hh : 1 ≤ h) (A : Set X) :
    semigroupSumset h A = h • A := by
  induction h, hh using Nat.le_induction with
  | base => simp
  | succ m hm ih => rw [semigroupSumset_succ_of_pos hm, ih, succ_nsmul', add_comm]

/-- In an additive commutative monoid, `Set.semigroupTupleSum f` equals `∑ i, f i`. -/
theorem semigroupTupleSum_eq_sum {n : ℕ} (f : Fin (n + 1) → X) :
    semigroupTupleSum f = ∑ i, f i := by
  induction n with
  | zero => simp
  | succ m ih => rw [semigroupTupleSum_succ, ih, ← Fin.sum_univ_castSucc]

/-- In an additive commutative monoid, `Set.semigroupSymSum m` equals `(m : Multiset X).sum`. -/
theorem semigroupSymSum_eq_sum :
    ∀ {k : ℕ} (m : Sym X (k + 1)), semigroupSymSum m = (m : Multiset X).sum
  | 0, m => by
    obtain ⟨a, s, rfl⟩ := Sym.exists_eq_cons_of_succ m
    rw [Sym.eq_nil_of_card_zero s, semigroupSymSum_cons_nil, Sym.coe_cons, Sym.coe_nil]
    simp
  | k + 1, m => by
    obtain ⟨a, s, rfl⟩ := Sym.exists_eq_cons_of_succ m
    rw [semigroupSymSum_cons, semigroupSymSum_eq_sum s, Sym.coe_cons, Multiset.sum_cons]

/-- Bridge between `Set.IsSemigroupBhSet` and `Set.IsAddSidonOfOrder`: in an additive commutative
monoid, `A` is a semigroup $B_h$-set if and only if `Set.IsAddSidonOfOrder A h 1`. -/
theorem isSemigroupBhSet_iff_isAddSidonOfOrder {A : Set X} {h : ℕ} :
    IsSemigroupBhSet A h ↔ IsAddSidonOfOrder A h 1 := by
  cases h with
  | zero => simp [isAddSidonOfOrder_zero_iff]
  | succ k =>
    classical
    rw [isSemigroupBhSet_succ, isAddSidonOfOrder_iff]
    refine ⟨fun hB p F hF ↦ ?_, fun hS f g hf hg hsum ↦ ?_⟩
    · refine Finset.card_le_one.mpr fun m₁ hm₁ m₂ hm₂ ↦ ?_
      have hfsum : semigroupTupleSum (symToTuple m₁) = p := by
        rw [semigroupTupleSum_eq_sum, sum_symToTuple, (hF m₁ hm₁).2]
      have hgsum : semigroupTupleSum (symToTuple m₂) = p := by
        rw [semigroupTupleSum_eq_sum, sum_symToTuple, (hF m₂ hm₂).2]
      obtain ⟨σ, hσ⟩ := hB (symToTuple m₁) (symToTuple m₂)
        (fun i ↦ (hF m₁ hm₁).1 _ (symToTuple_mem m₁ i))
        (fun i ↦ (hF m₂ hm₂).1 _ (symToTuple_mem m₂ i)) (hfsum.trans hgsum.symm)
      apply Sym.coe_injective
      rw [← multiset_ofFn_symToTuple m₁, ← multiset_ofFn_symToTuple m₂]
      exact (multiset_ofFn_eq_iff_exists_perm _ _).mpr ⟨σ, hσ⟩
    · have hm₁ : (∀ a ∈ tupleToSym (k + 1) f, a ∈ A) ∧
          (tupleToSym (k + 1) f : Multiset X).sum = semigroupTupleSum f :=
        ⟨fun a ha ↦ let ⟨i, hi⟩ := mem_tupleToSym_of_mem ha; hi ▸ hf i,
          (tupleToSym_coe_sum f).trans (semigroupTupleSum_eq_sum f).symm⟩
      have hm₂ : (∀ a ∈ tupleToSym (k + 1) g, a ∈ A) ∧
          (tupleToSym (k + 1) g : Multiset X).sum = semigroupTupleSum f :=
        ⟨fun a ha ↦ let ⟨i, hi⟩ := mem_tupleToSym_of_mem ha; hi ▸ hg i,
          (tupleToSym_coe_sum g).trans ((semigroupTupleSum_eq_sum g).symm.trans hsum.symm)⟩
      have hcard := hS (semigroupTupleSum f) {tupleToSym (k + 1) f, tupleToSym (k + 1) g}
        fun m hm ↦ (Finset.mem_insert.mp hm).elim (· ▸ hm₁) fun hm' ↦
          (Finset.mem_singleton.mp hm') ▸ hm₂
      have hm_eq : tupleToSym (k + 1) f = tupleToSym (k + 1) g := by
        by_contra hne
        have h2 : ({tupleToSym (k + 1) f, tupleToSym (k + 1) g} :
            Finset (Sym X (k + 1))).card = 2 := card_pair hne
        omega
      exact (multiset_ofFn_eq_iff_exists_perm f g).mp (congrArg Sym.toMultiset hm_eq)

/-- A subset of an additive commutative monoid is a semigroup $B_2$-set if and only if it is an
additive Sidon set. -/
theorem isSemigroupBhSet_two_iff_isAddSidon {A : Set X} :
    IsSemigroupBhSet A 2 ↔ IsAddSidon A :=
  isSemigroupBhSet_iff_isAddSidonOfOrder.trans isAddSidonOfOrder_two_one_iff_isAddSidon

end AddCommMonoidSemigroupBridge

/-! ### Unordered Representation Function $r_{A,h}(n)$ -/

section UnorderedRepCountSet

variable {α : Type*} [AddCommMonoid α]

/-- The unordered `h`-fold representation count `r_{A,h}(n)` of `n : α` as a sum of `h` elements
of `A : Set α`, valued in `ℕ∞`. -/
noncomputable def unorderedAddRepCount (A : Set α) (h : ℕ) (n : α) : ℕ∞ :=
  ({m : Sym α h | (∀ a ∈ m, a ∈ A) ∧ (m : Multiset α).sum = n}).encard

/-- Definitional equality unfolding `Set.unorderedAddRepCount`. -/
theorem unorderedAddRepCount_def (A : Set α) (h : ℕ) (n : α) :
    unorderedAddRepCount A h n =
      ({m : Sym α h | (∀ a ∈ m, a ∈ A) ∧ (m : Multiset α).sum = n}).encard := rfl

/-- At `h = 0` and `n = 0`, `Set.unorderedAddRepCount A 0 0` equals `1`. -/
@[simp]
theorem unorderedAddRepCount_zero_zero (A : Set α) : unorderedAddRepCount A 0 0 = 1 := by
  rw [unorderedAddRepCount_def, show {m : Sym α 0 | (∀ a ∈ m, a ∈ A) ∧ (m : Multiset α).sum = 0} =
    {Sym.nil} from by ext m; simpa [mem_ofPred_eq] using ⟨fun _ ↦ Sym.eq_nil_of_card_zero m,
      fun h ↦ by simp [h]⟩, encard_singleton]

/-- At `h = 0` and `n ≠ 0`, `Set.unorderedAddRepCount A 0 n` vanishes. -/
theorem unorderedAddRepCount_zero_of_ne {A : Set α} {n : α} (hn : n ≠ 0) :
    unorderedAddRepCount A 0 n = 0 := by
  rw [unorderedAddRepCount_def, show {m : Sym α 0 | (∀ a ∈ m, a ∈ A) ∧ (m : Multiset α).sum = n} =
    ∅ from by ext m; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
              rintro ⟨_, hsum⟩
              rw [Sym.eq_nil_of_card_zero m, Sym.coe_nil, Multiset.sum_zero] at hsum
              exact hn hsum.symm, encard_empty]

/-- For `1 ≤ h`, `Set.unorderedAddRepCount (∅ : Set α) h n` vanishes identically. -/
@[simp]
theorem unorderedAddRepCount_empty {h : ℕ} (hh : 1 ≤ h) (n : α) :
    unorderedAddRepCount (∅ : Set α) h n = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hh)
  rw [unorderedAddRepCount_def,
    show {m : Sym α (k + 1) | (∀ a ∈ m, a ∈ (∅ : Set α)) ∧ (m : Multiset α).sum = n} = ∅ from by
      ext m; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨hm, _⟩; obtain ⟨a, ha⟩ := Sym.exists_mem m; exact hm a ha, encard_empty]

/-- `Set.unorderedAddRepCount A h n` is positive if and only if `n ∈ h • A`. -/
theorem unorderedAddRepCount_pos_iff_mem_nsmul {A : Set α} {h : ℕ} {n : α} :
    0 < unorderedAddRepCount A h n ↔ n ∈ h • A := by
  rw [unorderedAddRepCount_def, encard_pos, Set.mem_nsmul]
  refine ⟨?_, fun ⟨f, hf⟩ ↦ ⟨tupleToSym h (fun i ↦ (f i : α)), fun a ha ↦ ?_, ?_⟩⟩
  · rintro ⟨m, hm, hsum⟩
    refine ⟨fun i ↦ ⟨symToTuple m i, hm _ (symToTuple_mem m i)⟩, ?_⟩
    change (List.ofFn (symToTuple m)).sum = n
    rw [← Multiset.sum_coe, multiset_ofFn_symToTuple, hsum]
  · obtain ⟨i, rfl⟩ := mem_tupleToSym_of_mem ha; exact (f i).2
  · rw [tupleToSym_coe_sum, ← List.sum_ofFn]; exact hf

/-- Characterization of $B_h[g]$ sets via the unordered representation function:
`Set.IsAddSidonOfOrder S h g ↔ ∀ x, Set.unorderedAddRepCount S h x ≤ g`. -/
theorem isAddSidonOfOrder_iff_unorderedAddRepCount_le {S : Set α} {h g : ℕ} :
    IsAddSidonOfOrder S h g ↔ ∀ x : α, unorderedAddRepCount S h x ≤ g := by
  rw [isAddSidonOfOrder_iff]
  refine ⟨fun hS x ↦ ?_, fun hx p F hF ↦ ?_⟩
  · by_contra! hgt
    obtain ⟨t, htsub, htcard⟩ := exists_subset_encard_eq (Order.add_one_le_of_lt hgt)
    have htfin : t.Finite := finite_of_encard_eq_coe htcard
    have hcard_le : htfin.toFinset.card ≤ g := hS x htfin.toFinset fun m hm ↦
      htsub (htfin.mem_toFinset.mp hm)
    have hcard_eq : (htfin.toFinset.card : ℕ∞) = g + 1 := by
      rw [← encard_coe_eq_coe_finsetCard, htfin.coe_toFinset, htcard]
    have hnat : htfin.toFinset.card = g + 1 := by exact_mod_cast hcard_eq
    omega
  · have hsub : (F : Set (Sym α h)) ⊆
        {m : Sym α h | (∀ a ∈ m, a ∈ S) ∧ (m : Multiset α).sum = p} :=
      fun m hm ↦ hF m (Finset.mem_coe.mp hm)
    exact_mod_cast (encard_coe_eq_coe_finsetCard F).symm.trans_le
      ((encard_le_encard hsub).trans (hx p))

/-- A subset `A` of an additive commutative monoid is a $B_h$-set if and only if every `x` has
unordered representation count at most `1`. -/
theorem isAddSidonOfOrder_one_iff_unorderedAddRepCount_le_one {A : Set α} {h : ℕ} :
    IsAddSidonOfOrder A h 1 ↔ ∀ x : α, unorderedAddRepCount A h x ≤ 1 := by
  simpa using isAddSidonOfOrder_iff_unorderedAddRepCount_le (S := A) (h := h) (g := 1)

/-- A subset `A` of an additive commutative monoid is a $B_h$-set if and only if every element
`x ∈ h • A` has unordered representation count equal to `1`. -/
theorem isAddSidonOfOrder_one_iff_forall_mem_nsmul_unorderedAddRepCount_eq_one
    {A : Set α} {h : ℕ} :
    IsAddSidonOfOrder A h 1 ↔ ∀ x ∈ h • A, unorderedAddRepCount A h x = 1 := by
  rw [isAddSidonOfOrder_one_iff_unorderedAddRepCount_le_one]
  refine ⟨fun hle x hx ↦ le_antisymm (hle x)
      (Order.one_le_iff_pos.mpr (unorderedAddRepCount_pos_iff_mem_nsmul.mpr hx)),
    fun heq x ↦ ?_⟩
  by_cases hx : x ∈ h • A
  · exact (heq x hx).le
  · have hzero : unorderedAddRepCount A h x = 0 := by
      by_contra hne
      exact hx (unorderedAddRepCount_pos_iff_mem_nsmul.mp (pos_iff_ne_zero.mpr hne))
    rw [hzero]; exact zero_le_one

end UnorderedRepCountSet

section SemigroupRepCountSet

/-- The unordered `h`-fold semigroup representation count `r_{A,h}(x)` of `x : X` as a sum of
`h` elements of `A : Set X` in an additive commutative semigroup `X`, valued in `ℕ∞` (and `0`
when `h = 0`, matching the empty `0`-fold semigroup sumset). -/
noncomputable def semigroupRepCount {X : Type*} [AddCommSemigroup X]
    (A : Set X) (h : ℕ) (x : X) : ℕ∞ :=
  match h with
  | 0 => 0
  | k + 1 => ({m : Sym X (k + 1) | (∀ a ∈ m, a ∈ A) ∧ semigroupSymSum m = x}).encard

/-- Definitional equality unfolding `Set.semigroupRepCount`. -/
theorem semigroupRepCount_def {X : Type*} [AddCommSemigroup X] (A : Set X) (h : ℕ) (x : X) :
    semigroupRepCount A h x =
      match h with
      | 0 => 0
      | k + 1 => ({m : Sym X (k + 1) | (∀ a ∈ m, a ∈ A) ∧ semigroupSymSum m = x}).encard := rfl

/-- At `h = 0`, `Set.semigroupRepCount A 0 x` vanishes. -/
@[simp]
theorem semigroupRepCount_zero {X : Type*} [AddCommSemigroup X] (A : Set X) (x : X) :
    semigroupRepCount A 0 x = 0 := rfl

section SemigroupRepCountSetVars

variable {X : Type*} [AddCommSemigroup X]

/-- The semigroup representation count of `∅ : Set X` vanishes identically. -/
@[simp]
theorem semigroupRepCount_empty (h : ℕ) (x : X) : semigroupRepCount (∅ : Set X) h x = 0 := by
  cases h with
  | zero => rfl
  | succ k =>
    rw [semigroupRepCount_def]
    dsimp only
    rw [show {m : Sym X (k + 1) | (∀ a ∈ m, a ∈ (∅ : Set X)) ∧ semigroupSymSum m = x} = ∅ from by
        ext m; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨hm, _⟩; obtain ⟨a, ha⟩ := Sym.exists_mem m; exact hm a ha, encard_empty]

/-- Relates `Set.semigroupRepCount A (k + 1) x` to `Set.unorderedAddRepCount` along the canonical
additive monoid embedding into `Additive (WithOne (Multiplicative X))`. -/
theorem semigroupRepCount_succ_eq_unorderedAddRepCount_image
    (A : Set X) (k : ℕ) (x : X) :
    semigroupRepCount A (k + 1) x =
      unorderedAddRepCount
        ((fun a : X ↦ Additive.ofMul (WithOne.coe (Multiplicative.ofAdd a))) '' A)
        (k + 1)
        (Additive.ofMul (WithOne.coe (Multiplicative.ofAdd x))) := by
  classical
  change semigroupRepCount A (k + 1) x =
    unorderedAddRepCount (semigroupAddEmbed '' A) (k + 1) (semigroupAddEmbed x)
  rw [semigroupRepCount_def, unorderedAddRepCount_def]; dsimp only
  rw [← (Sym.map_injective semigroupAddEmbed_inj (k + 1)).encard_image]
  congr 1; ext m'; simp only [Set.mem_image, mem_ofPred_eq]
  refine ⟨fun ⟨m, ⟨hm, hsum⟩, hm'⟩ ↦ hm' ▸ ⟨fun b hb ↦ by
      obtain ⟨a, ha, rfl⟩ := Sym.mem_map.mp hb; exact ⟨a, hm a ha, rfl⟩, by
      change ((m : Multiset X).map semigroupAddEmbed).sum = semigroupAddEmbed x
      rw [← semigroupAddEmbed_semigroupSymSum, hsum]⟩,
    fun ⟨hm', hsum'⟩ ↦ ?_⟩
  have hex : ∀ i : Fin (k + 1), ∃ a ∈ A, semigroupAddEmbed a = symToTuple m' i :=
    fun i ↦ hm' _ (symToTuple_mem m' i)
  let f : Fin (k + 1) → X := fun i ↦ Classical.choose (hex i)
  have hmap : Sym.map semigroupAddEmbed (tupleToSym (k + 1) f) = m' := by
    apply Sym.coe_injective
    change (List.ofFn f : Multiset X).map semigroupAddEmbed = (m' : Multiset _)
    rw [Multiset.map_coe, List.map_ofFn,
      show semigroupAddEmbed ∘ f = symToTuple m' from
        funext fun i ↦ (Classical.choose_spec (hex i)).2,
      multiset_ofFn_symToTuple]
  refine ⟨tupleToSym (k + 1) f, ⟨fun a ha ↦ ?_, ?_⟩, hmap⟩
  · obtain ⟨i, rfl⟩ := mem_tupleToSym_of_mem ha; exact (Classical.choose_spec (hex i)).1
  · apply semigroupAddEmbed_inj
    rw [semigroupAddEmbed_semigroupSymSum]
    change ((Sym.map semigroupAddEmbed (tupleToSym (k + 1) f) :
      Sym (Additive (WithOne (Multiplicative X))) (k + 1)) : Multiset _).sum =
      semigroupAddEmbed x
    rw [hmap, hsum']

/-- For `1 ≤ h`, `Set.semigroupRepCount A h x` is positive if and only if
`x ∈ Set.semigroupSumset h A`. -/
theorem semigroupRepCount_pos_iff_mem_semigroupSumset
    {A : Set X} {h : ℕ} (hh : 1 ≤ h) {x : X} :
    0 < semigroupRepCount A h x ↔ x ∈ semigroupSumset h A := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hh)
  rw [semigroupRepCount_def, encard_pos, mem_semigroupSumset_succ_iff]
  exact ⟨fun ⟨m, hm, hsum⟩ ↦ ⟨symToTuple m, fun i ↦ hm _ (symToTuple_mem m i),
      (semigroupSymSum_symToTuple m).symm.trans hsum⟩,
    fun ⟨f, hf, hfx⟩ ↦ ⟨tupleToSym (k + 1) f,
      fun a ha ↦ let ⟨i, hi⟩ := mem_tupleToSym_of_mem ha; hi ▸ hf i,
      (semigroupSymSum_tupleToSym f).trans hfx⟩⟩

/-- A subset `A` of an additive commutative semigroup is a $B_h$-set (`1 ≤ h`) if and only if
every element `x : X` has semigroup representation count at most `1`. -/
theorem isSemigroupBhSet_iff_semigroupRepCount_le_one
    {A : Set X} {h : ℕ} (hh : 1 ≤ h) :
    IsSemigroupBhSet A h ↔ ∀ x : X, semigroupRepCount A h x ≤ 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hh)
  rw [isSemigroupBhSet_succ]
  refine ⟨fun hB x ↦ ?_, fun hle f g hf hg hsum ↦ ?_⟩
  · rw [semigroupRepCount_def]; dsimp only; rw [encard_le_one_iff]
    rintro m₁ m₂ ⟨hm₁, hs₁⟩ ⟨hm₂, hs₂⟩
    obtain ⟨σ, hσ⟩ := hB (symToTuple m₁) (symToTuple m₂)
      (fun i ↦ hm₁ _ (symToTuple_mem m₁ i)) (fun i ↦ hm₂ _ (symToTuple_mem m₂ i))
      ((semigroupSymSum_symToTuple m₁).symm.trans (hs₁.trans (hs₂.symm.trans
        (semigroupSymSum_symToTuple m₂))))
    apply Sym.coe_injective
    rw [← multiset_ofFn_symToTuple m₁, ← multiset_ofFn_symToTuple m₂]
    exact (multiset_ofFn_eq_iff_exists_perm _ _).mpr ⟨σ, hσ⟩
  · have hcard := hle (semigroupTupleSum f)
    rw [semigroupRepCount_def] at hcard; dsimp only at hcard; rw [encard_le_one_iff] at hcard
    have hm_eq := hcard (tupleToSym (k + 1) f) (tupleToSym (k + 1) g)
      ⟨fun a ha ↦ let ⟨i, hi⟩ := mem_tupleToSym_of_mem ha; hi ▸ hf i,
        semigroupSymSum_tupleToSym f⟩
      ⟨fun a ha ↦ let ⟨i, hi⟩ := mem_tupleToSym_of_mem ha; hi ▸ hg i,
        (semigroupSymSum_tupleToSym g).trans hsum.symm⟩
    exact (multiset_ofFn_eq_iff_exists_perm f g).mp (congrArg Sym.toMultiset hm_eq)

/-- A subset `A` of an additive commutative semigroup is a $B_h$-set (`1 ≤ h`) if and only if
every element `x ∈ Set.semigroupSumset h A` has semigroup representation count equal to `1`. -/
theorem isSemigroupBhSet_iff_forall_mem_semigroupSumset_eq_one
    {A : Set X} {h : ℕ} (hh : 1 ≤ h) :
    IsSemigroupBhSet A h ↔ ∀ x ∈ semigroupSumset h A, semigroupRepCount A h x = 1 := by
  rw [isSemigroupBhSet_iff_semigroupRepCount_le_one hh]
  refine ⟨fun hle x hx ↦ le_antisymm (hle x)
      (Order.one_le_iff_pos.mpr ((semigroupRepCount_pos_iff_mem_semigroupSumset hh).mpr hx)),
    fun heq x ↦ ?_⟩
  by_cases hx : x ∈ semigroupSumset h A
  · exact (heq x hx).le
  · have hzero : semigroupRepCount A h x = 0 := by
      by_contra hne
      exact hx ((semigroupRepCount_pos_iff_mem_semigroupSumset hh).mp (pos_iff_ne_zero.mpr hne))
    rw [hzero]; exact zero_le_one

end SemigroupRepCountSetVars

end SemigroupRepCountSet

section SemigroupRepCountMonoidBridge

variable {X : Type*} [AddCommMonoid X]

/-- In an additive commutative monoid, `Set.semigroupRepCount A h x` agrees with
`Set.unorderedAddRepCount A h x` for `1 ≤ h`. -/
theorem semigroupRepCount_eq_unorderedAddRepCount
    (A : Set X) {h : ℕ} (hh : 1 ≤ h) (x : X) :
    semigroupRepCount A h x = unorderedAddRepCount A h x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hh)
  rw [semigroupRepCount_def, unorderedAddRepCount_def]
  simp_rw [semigroupSymSum_eq_sum]

end SemigroupRepCountMonoidBridge

section MonotoneRepCountSet

variable {α : Type*} [LinearOrder α] [AddCommMonoid α]

/-- The monotone `h`-tuple additive representation count of `n : α` in `A : Set α`, counting
monotone `h`-tuples `a : Fin h → α` with entries in `A` whose sum equals `n`, valued in
`ℕ∞`. -/
noncomputable def monotoneAddRepCount (A : Set α) (h : ℕ) (n : α) : ℕ∞ :=
  ({a : Fin h → α | (∀ i, a i ∈ A) ∧ Monotone a ∧ ∑ i, a i = n}).encard

/-- Definitional equality unfolding `Set.monotoneAddRepCount`. -/
theorem monotoneAddRepCount_def (A : Set α) (h : ℕ) (n : α) :
    monotoneAddRepCount A h n =
      ({a : Fin h → α | (∀ i, a i ∈ A) ∧ Monotone a ∧ ∑ i, a i = n}).encard := rfl

/-- On a linearly ordered additive commutative monoid, the monotone `h`-tuple representation
count of any (finite or infinite) set equals the unordered representation count. -/
theorem monotoneAddRepCount_eq_unorderedAddRepCount (A : Set α) (h : ℕ) (n : α) :
    monotoneAddRepCount A h n = unorderedAddRepCount A h n := by
  rw [monotoneAddRepCount_def, unorderedAddRepCount_def]
  refine encard_congr
    ⟨fun a ↦ ⟨tupleToSym h a.1,
      fun x hx ↦ let ⟨i, hi⟩ := mem_tupleToSym_of_mem hx; hi ▸ a.2.1 i,
      (tupleToSym_coe_sum a.1).trans a.2.2.2⟩,
     fun m ↦ ⟨symToMonotoneTuple h m.1,
      fun i ↦ m.2.1 _ (symToMonotoneTuple_mem h m.1 i),
      monotone_symToMonotoneTuple h m.1,
      (sum_symToMonotoneTuple h m.1).trans m.2.2⟩,
     fun a ↦ Subtype.ext <| List.ofFn_injective <| by
       rw [list_ofFn_symToMonotoneTuple]; exact list_ofFn_eq_sort_of_monotone a.2.2.1,
     fun m ↦ Subtype.ext <| Sym.coe_injective <| by
       change (List.ofFn (symToMonotoneTuple h m.1) : Multiset α) = (m.1 : Multiset α)
       rw [list_ofFn_symToMonotoneTuple, Multiset.sort_eq]⟩

end MonotoneRepCountSet

end Papers.arxiv_2310_14426.Set
end

namespace Papers.arxiv_2310_14426.Finset

section UnorderedRepCountFinset

variable {α : Type*} [AddCommMonoid α] [DecidableEq α]

/-- The finite unordered `h`-fold additive representation count `r_{A,h}(n)`: the number of
unordered `h`-multisets `m ∈ A.sym h` whose sum equals `n`. -/
def unorderedAddRepCount (A : Finset α) (h : ℕ) (n : α) : ℕ :=
  #((A.sym h).filter fun m : Sym α h ↦ (m : Multiset α).sum = n)

/-- Definitional equality unfolding `Finset.unorderedAddRepCount`. -/
theorem unorderedAddRepCount_def (A : Finset α) (h : ℕ) (n : α) :
    unorderedAddRepCount A h n =
      #((A.sym h).filter fun m : Sym α h ↦ (m : Multiset α).sum = n) := rfl

/-- At `h = 0`, `unorderedAddRepCount A 0 n` is `1` if `n = 0` and `0` otherwise. -/
@[simp]
theorem unorderedAddRepCount_zero (A : Finset α) (n : α) :
    unorderedAddRepCount A 0 n = if n = 0 then 1 else 0 := by
  rw [unorderedAddRepCount_def, sym_zero]
  split_ifs with hn
  · subst hn
    rw [filter_eq_self.mpr fun m hm ↦ by
      rw [mem_singleton.mp hm, Sym.eq_nil_of_card_zero ∅, Sym.coe_nil, Multiset.sum_zero]]
    simp
  · rw [filter_eq_empty_iff.mpr fun m hm ↦ by
      rw [mem_singleton.mp hm, Sym.eq_nil_of_card_zero ∅, Sym.coe_nil, Multiset.sum_zero]
      exact Ne.symm hn]
    simp

/-- For `1 ≤ h`, `unorderedAddRepCount (∅ : Finset α) h n = 0`. -/
@[simp]
theorem unorderedAddRepCount_empty {h : ℕ} (hh : 1 ≤ h) (n : α) :
    unorderedAddRepCount (∅ : Finset α) h n = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hh)
  rw [unorderedAddRepCount_def, sym_empty, filter_empty, card_empty]

/-- Coercion compatibility between `Finset.unorderedAddRepCount` and
`Set.unorderedAddRepCount`. -/
theorem coe_unorderedAddRepCount (A : Finset α) (h : ℕ) (n : α) :
    ((unorderedAddRepCount A h n : ℕ) : ℕ∞) = Set.unorderedAddRepCount (A : Set α) h n := by
  rw [unorderedAddRepCount_def, Set.unorderedAddRepCount_def, ← Set.encard_coe_eq_coe_finsetCard]
  congr 1; ext m; simp only [mem_coe, mem_filter, mem_sym_iff, Set.mem_ofPred_eq]

/-- `unorderedAddRepCount A h n` is positive if and only if `n ∈ h • A`. -/
theorem unorderedAddRepCount_pos_iff_mem_nsmul {A : Finset α} {h : ℕ} {n : α} :
    0 < unorderedAddRepCount A h n ↔ n ∈ h • A := by
  rw [← Nat.cast_pos (α := ℕ∞), coe_unorderedAddRepCount,
    Set.unorderedAddRepCount_pos_iff_mem_nsmul, ← mem_coe, coe_nsmul]

/-- Characterization of $B_h[g]$ sets for `A : Finset α` via `Finset.unorderedAddRepCount`. -/
theorem isAddSidonOfOrder_coe_iff_unorderedAddRepCount_le {A : Finset α} {h g : ℕ} :
    Set.IsAddSidonOfOrder (A : Set α) h g ↔ ∀ x : α, unorderedAddRepCount A h x ≤ g := by
  rw [Set.isAddSidonOfOrder_iff_unorderedAddRepCount_le]
  exact forall_congr' fun x ↦ by rw [← coe_unorderedAddRepCount, Nat.cast_le]

/-- A finite set `A` is a $B_h$-set if and only if `unorderedAddRepCount A h x ≤ 1` for all `x`. -/
theorem isAddSidonOfOrder_coe_one_iff_unorderedAddRepCount_le_one {A : Finset α} {h : ℕ} :
    Set.IsAddSidonOfOrder (A : Set α) h 1 ↔ ∀ x : α, unorderedAddRepCount A h x ≤ 1 :=
  isAddSidonOfOrder_coe_iff_unorderedAddRepCount_le

/-- A finite set `A` is a $B_h$-set if and only if `unorderedAddRepCount A h x = 1` for all
`x ∈ h • A`. -/
theorem isAddSidonOfOrder_coe_one_iff_forall_mem_nsmul_unorderedAddRepCount_eq_one
    {A : Finset α} {h : ℕ} :
    Set.IsAddSidonOfOrder (A : Set α) h 1 ↔ ∀ x ∈ h • A, unorderedAddRepCount A h x = 1 := by
  rw [Set.isAddSidonOfOrder_one_iff_forall_mem_nsmul_unorderedAddRepCount_eq_one]
  refine ⟨fun hS x hx ↦ ?_, fun hF x hx ↦ ?_⟩
  · have h1 := hS x (by simpa [← coe_nsmul] using hx)
    rw [← coe_unorderedAddRepCount] at h1; exact_mod_cast h1
  · rw [← coe_unorderedAddRepCount]; exact_mod_cast hF x (by simpa [← coe_nsmul] using hx)

end UnorderedRepCountFinset

section CardSym

variable {α : Type*} [DecidableEq α]

/-- The cardinality of `A.sym h` equals `Nat.choose (#A + h - 1) h`. -/
theorem card_sym_eq_choose (A : Finset α) (h : ℕ) :
    #(A.sym h) = Nat.choose (#A + h - 1) h := by
  have hA : A = (Finset.univ : Finset ↥A).map (Function.Embedding.subtype (· ∈ A)) := by
    ext x; simp
  conv_lhs => rw [hA]
  rw [Finset.sym_map, Finset.card_map, Finset.sym_univ, Finset.card_univ, Sym.card_sym_eq_choose,
    Fintype.card_coe]

end CardSym

section CardChoose

variable {α : Type*} [AddCommMonoid α] [DecidableEq α]

private lemma image_sym_sum_eq_nsmul (A : Finset α) {h : ℕ} (hh : 1 ≤ h) :
    (A.sym h).image (fun m : Sym α h ↦ (m : Multiset α).sum) = h • A := by
  apply coe_injective
  rw [coe_image, coe_nsmul, ← Set.semigroupSumset_eq_nsmul hh]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hh)
  ext x; rw [Set.mem_image, Set.mem_semigroupSumset_succ_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨m, hm, rfl⟩; rw [mem_coe, mem_sym_iff] at hm
    exact ⟨symToTuple m, fun i ↦ mem_coe.mpr (hm _ (symToTuple_mem m i)),
      (Set.semigroupTupleSum_eq_sum _).trans (sum_symToTuple m)⟩
  · rintro ⟨f, hf, rfl⟩
    refine ⟨tupleToSym (k + 1) f, mem_coe.mpr (mem_sym_iff.mpr fun a ha ↦ ?_),
      (tupleToSym_coe_sum f).trans (Set.semigroupTupleSum_eq_sum f).symm⟩
    obtain ⟨i, rfl⟩ := mem_tupleToSym_of_mem ha; exact mem_coe.mp (hf i)

/-- For `1 ≤ h`, the cardinality of the `h`-fold sumset `h • A` of a finite set `A` is at most
`Nat.choose (#A + h - 1) h`. -/
theorem card_nsmul_le_choose {h : ℕ} (hh : 1 ≤ h) (A : Finset α) :
    #(h • A) ≤ Nat.choose (#A + h - 1) h := by
  rw [← image_sym_sum_eq_nsmul A hh, ← card_sym_eq_choose A h]; exact card_image_le

/-- For `1 ≤ h`, a finite set `A` satisfies `#(h • A) = Nat.choose (#A + h - 1) h` if and only
if `A` is a $B_h$-set (`Set.IsAddSidonOfOrder (A : Set α) h 1`). -/
theorem card_nsmul_eq_choose_iff_isAddSidonOfOrder {h : ℕ} (hh : 1 ≤ h) {A : Finset α} :
    #(h • A) = Nat.choose (#A + h - 1) h ↔ Set.IsAddSidonOfOrder (A : Set α) h 1 := by
  rw [← image_sym_sum_eq_nsmul A hh, ← card_sym_eq_choose A h, card_image_iff,
    isAddSidonOfOrder_coe_one_iff_unorderedAddRepCount_le_one]
  refine ⟨fun hinj x ↦ ?_, fun hle m₁ hm₁ m₂ hm₂ hsum ↦ ?_⟩
  · rw [unorderedAddRepCount_def, card_le_one]
    intro m₁ hm₁ m₂ hm₂; rw [mem_filter] at hm₁ hm₂
    exact hinj hm₁.1 hm₂.1 (hm₁.2.trans hm₂.2.symm)
  · have hcard := hle (m₁ : Multiset α).sum
    rw [unorderedAddRepCount_def, card_le_one] at hcard
    exact hcard _ (mem_filter.mpr ⟨mem_coe.mp hm₁, rfl⟩) _
      (mem_filter.mpr ⟨mem_coe.mp hm₂, hsum.symm⟩)

end CardChoose

section SemigroupSumsetFinset

section Add

variable {X : Type*} [Add X] [DecidableEq X]

/-- The `h`-fold sumset of `A : Finset X` in an additive magma/semigroup: `0 ↦ ∅`, `1 ↦ A`, and
`n + 2 ↦ semigroupSumset (n + 1) A + A`. -/
def semigroupSumset (h : ℕ) (A : Finset X) : Finset X :=
  match h with
  | 0 => ∅
  | 1 => A
  | n + 2 => semigroupSumset (n + 1) A + A

/-- Definitional equality unfolding `Finset.semigroupSumset`. -/
theorem semigroupSumset_def (h : ℕ) (A : Finset X) :
    semigroupSumset h A = match h with
      | 0 => ∅ | 1 => A | n + 2 => semigroupSumset (n + 1) A + A := by
  cases h with | zero => rfl | succ n => cases n <;> rfl

/-- The `0`-fold finite semigroup sumset is empty. -/
@[simp]
theorem semigroupSumset_zero (A : Finset X) : semigroupSumset 0 A = ∅ := rfl

/-- The `1`-fold finite semigroup sumset of `A` is `A`. -/
@[simp]
theorem semigroupSumset_one (A : Finset X) : semigroupSumset 1 A = A := rfl

/-- For `0 < n`, the `(n + 1)`-fold finite semigroup sumset satisfies
`semigroupSumset (n + 1) A = semigroupSumset n A + A`. -/
@[simp]
theorem semigroupSumset_succ_of_pos {n : ℕ} (hn : 0 < n) (A : Finset X) :
    semigroupSumset (n + 1) A = semigroupSumset n A + A := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'; rfl

/-- Coercion compatibility between `Finset.semigroupSumset` and `Set.semigroupSumset`. -/
theorem coe_semigroupSumset (h : ℕ) (A : Finset X) :
    (semigroupSumset h A : Set X) = Set.semigroupSumset h (A : Set X) := by
  cases h with
  | zero => simp
  | succ n =>
    induction n with
    | zero => simp
    | succ m ih =>
      rw [semigroupSumset_succ_of_pos (Nat.succ_pos m), coe_add, ih,
        Set.semigroupSumset_succ_of_pos (Nat.succ_pos m)]

end Add

section AddCommMonoid

variable {X : Type*} [AddCommMonoid X] [DecidableEq X]

/-- In an additive commutative monoid, `Finset.semigroupSumset h A` agrees with `h • A` for
`1 ≤ h`. -/
theorem semigroupSumset_eq_nsmul {h : ℕ} (hh : 1 ≤ h) (A : Finset X) :
    semigroupSumset h A = h • A := by
  apply coe_injective
  rw [coe_semigroupSumset, coe_nsmul, Set.semigroupSumset_eq_nsmul hh]

end AddCommMonoid

end SemigroupSumsetFinset

section SemigroupRepCountFinset

/-- The finite unordered `h`-fold semigroup representation count `r_{A,h}(x)`: for `h = k + 1`,
the number of unordered `(k + 1)`-multisets `m ∈ A.sym (k + 1)` whose semigroup sum equals `x`
(and `0` when `h = 0`, matching the empty `0`-fold semigroup sumset). -/
def semigroupRepCount {X : Type*} [AddCommSemigroup X] [DecidableEq X]
    (A : Finset X) (h : ℕ) (x : X) : ℕ :=
  match h with
  | 0 => 0
  | k + 1 => #((A.sym (k + 1)).filter fun m : Sym X (k + 1) ↦ Set.semigroupSymSum m = x)

/-- Definitional equality unfolding `Finset.semigroupRepCount`. -/
theorem semigroupRepCount_def {X : Type*} [AddCommSemigroup X] [DecidableEq X]
    (A : Finset X) (h : ℕ) (x : X) :
    semigroupRepCount A h x =
      match h with
      | 0 => 0
      | k + 1 => #((A.sym (k + 1)).filter fun m : Sym X (k + 1) ↦ Set.semigroupSymSum m = x) :=
  rfl

/-- At `h = 0`, `semigroupRepCount A 0 x = 0`. -/
@[simp]
theorem semigroupRepCount_zero {X : Type*} [AddCommSemigroup X] [DecidableEq X]
    (A : Finset X) (x : X) : semigroupRepCount A 0 x = 0 := rfl

section SemigroupRepCountFinsetVars

variable {X : Type*} [AddCommSemigroup X] [DecidableEq X]

/-- `semigroupRepCount (∅ : Finset X) h x = 0`. -/
@[simp]
theorem semigroupRepCount_empty (h : ℕ) (x : X) : semigroupRepCount (∅ : Finset X) h x = 0 := by
  cases h with
  | zero => rfl
  | succ k => rw [semigroupRepCount_def]; dsimp only; rw [sym_empty, filter_empty, card_empty]

/-- Coercion compatibility between `Finset.semigroupRepCount` and `Set.semigroupRepCount`. -/
theorem coe_semigroupRepCount (A : Finset X) (h : ℕ) (x : X) :
    ((semigroupRepCount A h x : ℕ) : ℕ∞) = Set.semigroupRepCount (A : Set X) h x := by
  cases h with
  | zero => simp
  | succ k =>
    rw [semigroupRepCount_def, Set.semigroupRepCount_def, ← Set.encard_coe_eq_coe_finsetCard]
    congr 1; ext m; simp only [mem_coe, mem_filter, mem_sym_iff, Set.mem_ofPred_eq]

/-- For `1 ≤ h`, `semigroupRepCount A h x` is positive if and only if
`x ∈ semigroupSumset h A`. -/
theorem semigroupRepCount_pos_iff_mem_semigroupSumset
    {A : Finset X} {h : ℕ} (hh : 1 ≤ h) {x : X} :
    0 < semigroupRepCount A h x ↔ x ∈ semigroupSumset h A := by
  rw [← Nat.cast_pos (α := ℕ∞), coe_semigroupRepCount,
    Set.semigroupRepCount_pos_iff_mem_semigroupSumset hh, ← mem_coe, coe_semigroupSumset]

/-- For `1 ≤ h`, a finite set `A` is a semigroup $B_h$-set if and only if
`semigroupRepCount A h x ≤ 1` for all `x`. -/
theorem isSemigroupBhSet_coe_iff_semigroupRepCount_le_one
    {A : Finset X} {h : ℕ} (hh : 1 ≤ h) :
    Set.IsSemigroupBhSet (A : Set X) h ↔ ∀ x : X, semigroupRepCount A h x ≤ 1 := by
  rw [Set.isSemigroupBhSet_iff_semigroupRepCount_le_one hh]
  exact forall_congr' fun x ↦ by rw [← coe_semigroupRepCount]; exact_mod_cast Iff.rfl

/-- For `1 ≤ h`, a finite set `A` is a semigroup $B_h$-set if and only if
`semigroupRepCount A h x = 1` for all `x ∈ semigroupSumset h A`. -/
theorem isSemigroupBhSet_coe_iff_forall_mem_semigroupSumset_eq_one
    {A : Finset X} {h : ℕ} (hh : 1 ≤ h) :
    Set.IsSemigroupBhSet (A : Set X) h ↔
      ∀ x ∈ semigroupSumset h A, semigroupRepCount A h x = 1 := by
  rw [Set.isSemigroupBhSet_iff_forall_mem_semigroupSumset_eq_one hh]
  refine ⟨fun hS x hx ↦ ?_, fun hF x hx ↦ ?_⟩
  · have h1 := hS x (by simpa [← coe_semigroupSumset] using hx)
    rw [← coe_semigroupRepCount] at h1; exact_mod_cast h1
  · rw [← coe_semigroupRepCount]
    exact_mod_cast hF x (by simpa [← coe_semigroupSumset] using hx)

private lemma image_sym_semigroupSymSum_eq (A : Finset X) {k : ℕ} :
    (A.sym (k + 1)).image (Set.semigroupSymSum (X := X)) = semigroupSumset (k + 1) A := by
  apply coe_injective
  rw [coe_image, coe_semigroupSumset]
  ext x; rw [Set.mem_image, Set.mem_semigroupSumset_succ_iff]
  exact ⟨fun ⟨m, hm, hmx⟩ ↦ hmx ▸ ⟨symToTuple m, fun i ↦ mem_coe.mpr
      ((mem_sym_iff.mp (mem_coe.mp hm)) _ (symToTuple_mem m i)),
      (Set.semigroupSymSum_symToTuple m).symm⟩,
    fun ⟨f, hf, hfx⟩ ↦ ⟨tupleToSym (k + 1) f, mem_coe.mpr (mem_sym_iff.mpr fun a ha ↦
      let ⟨i, hi⟩ := mem_tupleToSym_of_mem ha; hi ▸ mem_coe.mp (hf i)),
      (Set.semigroupSymSum_tupleToSym f).trans hfx⟩⟩

/-- For `1 ≤ h`, the cardinality of the `h`-fold semigroup sumset `semigroupSumset h A` of a
finite set `A` is at most `Nat.choose (#A + h - 1) h`. -/
theorem card_semigroupSumset_le_choose {h : ℕ} (hh : 1 ≤ h) (A : Finset X) :
    #(semigroupSumset h A) ≤ Nat.choose (#A + h - 1) h := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hh)
  rw [← image_sym_semigroupSymSum_eq A, ← card_sym_eq_choose A (k + 1)]
  exact card_image_le

/-- For `1 ≤ h`, a finite set `A` in an additive commutative semigroup satisfies
`#(semigroupSumset h A) = Nat.choose (#A + h - 1) h` if and only if `A` is a semigroup $B_h$-set
(`Set.IsSemigroupBhSet (A : Set X) h`). -/
theorem card_semigroupSumset_eq_choose_iff_isSemigroupBhSet
    {h : ℕ} (hh : 1 ≤ h) {A : Finset X} :
    #(semigroupSumset h A) = Nat.choose (#A + h - 1) h ↔ Set.IsSemigroupBhSet (A : Set X) h := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hh)
  rw [← image_sym_semigroupSymSum_eq A, ← card_sym_eq_choose A (k + 1), card_image_iff,
    isSemigroupBhSet_coe_iff_semigroupRepCount_le_one (Nat.succ_pos k)]
  refine ⟨fun hinj x ↦ ?_, fun hle m₁ hm₁ m₂ hm₂ hsum ↦ ?_⟩
  · rw [semigroupRepCount_def, card_le_one]
    intro m₁ hm₁ m₂ hm₂; rw [mem_filter] at hm₁ hm₂
    exact hinj hm₁.1 hm₂.1 (hm₁.2.trans hm₂.2.symm)
  · have hcard := hle (Set.semigroupSymSum m₁)
    rw [semigroupRepCount_def, card_le_one] at hcard
    exact hcard _ (mem_filter.mpr ⟨mem_coe.mp hm₁, rfl⟩) _
      (mem_filter.mpr ⟨mem_coe.mp hm₂, hsum.symm⟩)

end SemigroupRepCountFinsetVars

end SemigroupRepCountFinset

section SemigroupRepCountFinsetMonoidBridge

variable {X : Type*} [AddCommMonoid X] [DecidableEq X]

/-- In an additive commutative monoid, `Finset.semigroupRepCount A h x` agrees with
`Finset.unorderedAddRepCount A h x` for `1 ≤ h`. -/
theorem semigroupRepCount_eq_unorderedAddRepCount
    (A : Finset X) {h : ℕ} (hh : 1 ≤ h) (x : X) :
    semigroupRepCount A h x = unorderedAddRepCount A h x := by
  exact_mod_cast (coe_semigroupRepCount A h x).trans
    ((Set.semigroupRepCount_eq_unorderedAddRepCount (A : Set X) hh x).trans
      (coe_unorderedAddRepCount A h x).symm)

end SemigroupRepCountFinsetMonoidBridge

/-! ### Monotone Tuple and Multiplicity-Vector Characterizations -/

section MonotoneRepCount

variable {α : Type*} [LinearOrder α] [AddCommMonoid α] [DecidableEq α]

/-- The monotone `h`-tuple additive representation count of `n` in `A`: the number of monotone
`h`-tuples `a : Fin h → α` with entries in `A` whose sum equals `n`. -/
def monotoneAddRepCount (A : Finset α) (h : ℕ) (n : α) : ℕ :=
  #((Fintype.piFinset fun _ : Fin h ↦ A).filter fun a ↦ Monotone a ∧ ∑ i, a i = n)

/-- Definitional equality unfolding `Finset.monotoneAddRepCount`. -/
theorem monotoneAddRepCount_def (A : Finset α) (h : ℕ) (n : α) :
    monotoneAddRepCount A h n =
      #((Fintype.piFinset fun _ : Fin h ↦ A).filter fun a ↦ Monotone a ∧ ∑ i, a i = n) := rfl

/-- Coercion compatibility between `Finset.monotoneAddRepCount` and
`Set.monotoneAddRepCount`. -/
theorem coe_monotoneAddRepCount (A : Finset α) (h : ℕ) (n : α) :
    ((monotoneAddRepCount A h n : ℕ) : ℕ∞) = Set.monotoneAddRepCount (A : Set α) h n := by
  rw [monotoneAddRepCount_def, Set.monotoneAddRepCount_def, ← Set.encard_coe_eq_coe_finsetCard]
  congr 1; ext a; simp only [mem_coe, mem_filter, Fintype.mem_piFinset, Set.mem_ofPred_eq]

/-- On a linearly ordered additive commutative monoid, the monotone `h`-tuple representation
count equals the unordered representation count. -/
theorem monotoneAddRepCount_eq_unorderedAddRepCount (A : Finset α) (h : ℕ) (n : α) :
    monotoneAddRepCount A h n = unorderedAddRepCount A h n := by
  exact_mod_cast (coe_monotoneAddRepCount A h n).trans
    ((Set.monotoneAddRepCount_eq_unorderedAddRepCount (A : Set α) h n).trans
      (coe_unorderedAddRepCount A h n).symm)

end MonotoneRepCount

end Papers.arxiv_2310_14426.Finset

section
open Set
namespace Papers.arxiv_2310_14426.Set

section MonotoneChar

variable {α : Type*} [LinearOrder α] [AddCommMonoid α]

/-- Characterization of $B_h$-sets in a linearly ordered additive commutative monoid via monotone
`h`-tuples: `S` is a $B_h$-set if and only if any two monotone `h`-tuples in `S` with equal sums
are equal. -/
theorem isAddSidonOfOrder_one_iff_monotone {S : Set α} {h : ℕ} :
    IsAddSidonOfOrder S h 1 ↔
      ∀ f g : Fin h → α, Monotone f → Monotone g →
        (∀ i, f i ∈ S) → (∀ i, g i ∈ S) → ∑ i, f i = ∑ i, g i → f = g := by
  rw [isAddSidonOfOrder_iff]
  refine ⟨fun hS f g hf hg hfS hgS hsum ↦ ?_, fun hmon p F hF ↦ ?_⟩
  · have hm₁ : (∀ a ∈ tupleToSym h f, a ∈ S) ∧ (tupleToSym h f : Multiset α).sum = ∑ i, f i :=
      ⟨fun a ha ↦ let ⟨i, hi⟩ := mem_tupleToSym_of_mem ha; hi ▸ hfS i, tupleToSym_coe_sum f⟩
    have hm₂ : (∀ a ∈ tupleToSym h g, a ∈ S) ∧ (tupleToSym h g : Multiset α).sum = ∑ i, f i :=
      ⟨fun a ha ↦ let ⟨i, hi⟩ := mem_tupleToSym_of_mem ha; hi ▸ hgS i,
        (tupleToSym_coe_sum g).trans hsum.symm⟩
    have hcard := hS (∑ i, f i) {tupleToSym h f, tupleToSym h g} fun m hm ↦
      (Finset.mem_insert.mp hm).elim (· ▸ hm₁) fun hm' ↦ (Finset.mem_singleton.mp hm') ▸ hm₂
    have hm_eq : tupleToSym h f = tupleToSym h g := by
      by_contra hne
      have h2 : ({tupleToSym h f, tupleToSym h g} : Finset (Sym α h)).card = 2 := card_pair hne
      omega
    have hperm : List.Perm (List.ofFn f) (List.ofFn g) :=
      Quotient.exact (congrArg Sym.toMultiset hm_eq)
    exact List.ofFn_injective
      (hperm.eq_of_pairwise' hf.sortedLE_ofFn.pairwise hg.sortedLE_ofFn.pairwise)
  · refine Finset.card_le_one.mpr fun m₁ hm₁ m₂ hm₂ ↦ ?_
    have hfg : symToMonotoneTuple h m₁ = symToMonotoneTuple h m₂ :=
      hmon _ _ (monotone_symToMonotoneTuple h m₁) (monotone_symToMonotoneTuple h m₂)
        (fun i ↦ (hF m₁ hm₁).1 _ (symToMonotoneTuple_mem h m₁ i))
        (fun i ↦ (hF m₂ hm₂).1 _ (symToMonotoneTuple_mem h m₂ i))
        ((sum_symToMonotoneTuple h m₁).trans ((hF m₁ hm₁).2.trans
          ((hF m₂ hm₂).2.symm.trans (sum_symToMonotoneTuple h m₂).symm)))
    apply Sym.coe_injective
    rw [← Multiset.sort_eq (m₁ : Multiset α) (· ≤ ·),
      ← Multiset.sort_eq (m₂ : Multiset α) (· ≤ ·),
      ← list_ofFn_symToMonotoneTuple h m₁, ← list_ofFn_symToMonotoneTuple h m₂, hfg]

end MonotoneChar

end Papers.arxiv_2310_14426.Set
end

namespace Papers.arxiv_2310_14426.Finset

section CoeffChar

private def coeffToMultiset {α : Type*} (A : Finset α) (c : α → ℕ) : Multiset α :=
  ∑ a ∈ A, c a • ({a} : Multiset α)

private lemma card_coeffToMultiset {α : Type*} (A : Finset α) (c : α → ℕ) :
    Multiset.card (coeffToMultiset A c) = ∑ a ∈ A, c a := by simp [coeffToMultiset]

private lemma sum_coeffToMultiset {α : Type*} [AddCommMonoid α] (A : Finset α) (c : α → ℕ) :
    (coeffToMultiset A c).sum = ∑ a ∈ A, c a • a := by
  simp [coeffToMultiset, Multiset.sum_sum, Multiset.sum_nsmul]

private lemma count_coeffToMultiset {α : Type*} [DecidableEq α] (A : Finset α) (c : α → ℕ)
    (x : α) : (coeffToMultiset A c).count x = if x ∈ A then c x else 0 := by
  rw [coeffToMultiset, Multiset.count_sum']
  simp_rw [Multiset.count_nsmul, Multiset.count_singleton]
  split_ifs with hx
  · rw [Finset.sum_eq_single x (fun b _ hbx ↦ by simp [hbx.symm]) fun hxA ↦ (hxA hx).elim]
    simp
  · exact Finset.sum_eq_zero fun b hb ↦ by
      have hbx : b ≠ x := fun h ↦ hx (h ▸ hb); simp [hbx.symm]

private lemma mem_coeffToMultiset_imp {α : Type*} (A : Finset α) (c : α → ℕ) {x : α}
    (hx : x ∈ coeffToMultiset A c) : x ∈ A := by
  classical
  by_contra hxA
  have hzero : (coeffToMultiset A c).count x = 0 := by
    rw [count_coeffToMultiset, ite_eq_right_iff.mpr fun h ↦ (hxA h).elim]
  exact (Multiset.count_pos.mpr hx).ne' hzero

private lemma coeffToMultiset_count_of_mem_sym {α : Type*} [DecidableEq α] {A : Finset α}
    {h : ℕ} {m : Sym α h} (hm : m ∈ A.sym h) :
    coeffToMultiset A (fun a ↦ if a ∈ A then (m : Multiset α).count a else 0) =
      (m : Multiset α) := by
  ext x; rw [count_coeffToMultiset]; split_ifs with hx
  · rfl
  · exact (Multiset.count_eq_zero.mpr fun hx' ↦ hx (mem_sym_iff.mp hm x hx')).symm

/-- Multiplicity-vector characterization of finite $B_h$-sets: a finite set `A` is a $B_h$-set if
and only if any two nonnegative integer coefficient vectors supported on `A` with total weight `h`
and equal weighted sums agree on `A`. -/
theorem isAddSidonOfOrder_one_iff_coeff {α : Type*} [AddCommMonoid α] {A : Finset α} {h : ℕ} :
    Set.IsAddSidonOfOrder (A : Set α) h 1 ↔
      ∀ c d : α → ℕ, (∀ a ∉ A, c a = 0) → (∀ a ∉ A, d a = 0) →
        ∑ a ∈ A, c a = h → ∑ a ∈ A, d a = h →
        ∑ a ∈ A, c a • a = ∑ a ∈ A, d a • a → ∀ a ∈ A, c a = d a := by
  classical
  rw [isAddSidonOfOrder_coe_one_iff_unorderedAddRepCount_le_one]
  refine ⟨fun hrep c d _ _ hc hd hsum a ha ↦ ?_, fun hcoeff x ↦ ?_⟩
  · let m₁ : Sym α h := ⟨coeffToMultiset A c, (card_coeffToMultiset A c).trans hc⟩
    let m₂ : Sym α h := ⟨coeffToMultiset A d, (card_coeffToMultiset A d).trans hd⟩
    have hm₁ : m₁ ∈ A.sym h := mem_sym_iff.mpr fun y hy ↦ mem_coeffToMultiset_imp A c hy
    have hm₂ : m₂ ∈ A.sym h := mem_sym_iff.mpr fun y hy ↦ mem_coeffToMultiset_imp A d hy
    have hcard := hrep (∑ y ∈ A, c y • y)
    rw [unorderedAddRepCount_def, card_le_one] at hcard
    have hm_eq := hcard _ (mem_filter.mpr ⟨hm₁, sum_coeffToMultiset A c⟩) _
      (mem_filter.mpr ⟨hm₂, (sum_coeffToMultiset A d).trans hsum.symm⟩)
    have hcnt := congrArg (fun m : Sym α h ↦ (m : Multiset α).count a) hm_eq
    change (coeffToMultiset A c).count a = (coeffToMultiset A d).count a at hcnt
    simpa [count_coeffToMultiset, ha] using hcnt
  · rw [unorderedAddRepCount_def, card_le_one]
    intro m₁ hm₁ m₂ hm₂; rw [mem_filter] at hm₁ hm₂
    let c : α → ℕ := fun a ↦ if a ∈ A then (m₁ : Multiset α).count a else 0
    let d : α → ℕ := fun a ↦ if a ∈ A then (m₂ : Multiset α).count a else 0
    have hmc := coeffToMultiset_count_of_mem_sym hm₁.1
    have hmd := coeffToMultiset_count_of_mem_sym hm₂.1
    have hcd := hcoeff c d (fun a ha ↦ ite_eq_right_iff.mpr fun h ↦ (ha h).elim)
      (fun a ha ↦ ite_eq_right_iff.mpr fun h ↦ (ha h).elim)
      (by rw [← card_coeffToMultiset, hmc, Sym.card_coe])
      (by rw [← card_coeffToMultiset, hmd, Sym.card_coe])
      (by rw [← sum_coeffToMultiset, hmc, ← sum_coeffToMultiset, hmd, hm₁.2, hm₂.2])
    apply Sym.coe_injective; rw [← hmc, ← hmd]; ext a; simp only [count_coeffToMultiset]
    split_ifs with ha
    · simpa [c, d, ha] using hcd a ha
    · rfl

end CoeffChar

end Papers.arxiv_2310_14426.Finset

section
open Set
namespace Papers.arxiv_2310_14426.Set

/-! ### Finite-Subset Compactness and Monotone Unions for $B_h[g]$ Sets -/

section Compactness

variable {α : Type*} [AddCommMonoid α]

/-- Finite-subset compactness: `S : Set α` is an additive $B_h[g]$ set if and only if every
finite subset `A` of `S` is an additive $B_h[g]$ set. -/
theorem isAddSidonOfOrder_iff_forall_finset_subset {S : Set α} {h g : ℕ} :
    IsAddSidonOfOrder S h g ↔
      ∀ A : Finset α, (A : Set α) ⊆ S → IsAddSidonOfOrder (A : Set α) h g := by
  refine ⟨fun hS A hAS ↦ hS.mono hAS, fun hfin ↦ ?_⟩
  classical
  rw [isAddSidonOfOrder_iff]
  intro p F hF
  let A : Finset α := F.biUnion fun m ↦ (m : Multiset α).toFinset
  have hAS : (A : Set α) ⊆ S := by
    intro a ha; rw [Finset.mem_coe, Finset.mem_biUnion] at ha
    obtain ⟨m, hmF, hma⟩ := ha; exact (hF m hmF).1 a (Multiset.mem_toFinset.mp hma)
  refine (isAddSidonOfOrder_iff.mp (hfin A hAS)) p F fun m hm ↦ ⟨fun a ha ↦ ?_, (hF m hm).2⟩
  exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨m, hm, Multiset.mem_toFinset.mpr ha⟩)

/-- A directed monotone union of $B_h[g]$ sets is a $B_h[g]$ set. -/
theorem isAddSidonOfOrder_iUnion_set_of_monotone {ι : Type*} [Preorder ι] [IsDirectedOrder ι]
    [Nonempty ι] {S : ι → Set α} {h g : ℕ} (hmono : Monotone S)
    (hS : ∀ k, IsAddSidonOfOrder (S k) h g) :
    IsAddSidonOfOrder (⋃ k, S k) h g := by
  rw [isAddSidonOfOrder_iff_forall_finset_subset]
  intro B hB
  have hsub : ∃ k : ι, (B : Set α) ⊆ S k := by
    classical
    induction B using Finset.induction_on with
    | empty => exact ⟨Classical.arbitrary ι, by simp⟩
    | @insert a B ha ih =>
      obtain ⟨k₁, hk₁⟩ := ih ((Finset.coe_subset.mpr (Finset.subset_insert a B)).trans hB)
      obtain ⟨k₂, hk₂⟩ := mem_iUnion.mp (hB (Finset.mem_coe.mpr (Finset.mem_insert_self a B)))
      obtain ⟨k, hk₁', hk₂'⟩ := exists_ge_ge k₁ k₂
      refine ⟨k, ?_⟩; rw [Finset.coe_insert, Set.insert_subset_iff]
      exact ⟨hmono hk₂' hk₂, hk₁.trans (hmono hk₁')⟩
  obtain ⟨k, hk⟩ := hsub; exact (hS k).mono hk

/-- A directed monotone union of finite $B_h[g]$ sets is a $B_h[g]$ set. -/
theorem isAddSidonOfOrder_iUnion_of_monotone {ι : Type*} [Preorder ι] [IsDirectedOrder ι]
    [Nonempty ι] {A : ι → Finset α} {h g : ℕ} (hmono : Monotone A)
    (hA : ∀ k, IsAddSidonOfOrder (A k : Set α) h g) :
    IsAddSidonOfOrder (⋃ k, (A k : Set α)) h g :=
  isAddSidonOfOrder_iUnion_set_of_monotone (fun _ _ hle ↦ Finset.coe_subset.mpr (hmono hle)) hA

end Compactness

/-! ### Translation and Reflection Invariance -/

section AddCommGroupInvariance

variable {G : Type*} [AddCommGroup G]

private lemma unorderedAddRepCount_vadd_set (t : G) (S : Set G) (h : ℕ) (x : G) :
    unorderedAddRepCount (t +ᵥ S) h (h • t + x) = unorderedAddRepCount S h x := by
  rw [unorderedAddRepCount_def, unorderedAddRepCount_def]
  let e : Sym G h ≃ Sym G h := Sym.equivCongr (Equiv.addLeft t)
  symm; refine encard_congr (e.subtypeEquiv ?_); intro m
  have hsum : ((e m : Sym G h) : Multiset G).sum = h • t + (m : Multiset G).sum := by
    change ((m : Multiset G).map (t + ·)).sum = h • t + (m : Multiset G).sum
    rw [Multiset.sum_map_add, Multiset.map_const', Multiset.sum_replicate, Sym.card_coe,
      Multiset.map_id']
  simp only [mem_ofPred_eq]
  refine ⟨fun ⟨hm, hmx⟩ ↦ ⟨fun b hb ↦ ?_, hsum.trans (by rw [hmx])⟩,
    fun ⟨hm, hmx⟩ ↦ ⟨fun a ha ↦ ?_, by rw [hsum] at hmx; exact add_left_cancel hmx⟩⟩
  · have hb' : b ∈ m.map (Equiv.addLeft t) := hb
    obtain ⟨a, ha, rfl⟩ := Sym.mem_map.mp hb'; exact mem_vadd_set.mpr ⟨a, hm a ha, rfl⟩
  · have hmem : t + a ∈ e m := Sym.mem_map.mpr ⟨a, ha, rfl⟩
    obtain ⟨a', ha', haa'⟩ := mem_vadd_set.mp (hm (t + a) hmem)
    exact (add_left_cancel haa') ▸ ha'

private lemma unorderedAddRepCount_neg (S : Set G) (h : ℕ) (x : G) :
    unorderedAddRepCount (-S) h (-x) = unorderedAddRepCount S h x := by
  rw [unorderedAddRepCount_def, unorderedAddRepCount_def]
  let e : Sym G h ≃ Sym G h := Sym.equivCongr (Equiv.neg G)
  symm; refine encard_congr (e.subtypeEquiv ?_); intro m
  have hsum : ((e m : Sym G h) : Multiset G).sum = -(m : Multiset G).sum := by
    change ((m : Multiset G).map (-·)).sum = -(m : Multiset G).sum
    simpa using Multiset.sum_map_neg (m := (m : Multiset G)) (f := id)
  simp only [mem_ofPred_eq]
  refine ⟨fun ⟨hm, hmx⟩ ↦ ⟨fun b hb ↦ ?_, hsum.trans (by rw [hmx])⟩,
    fun ⟨hm, hmx⟩ ↦ ⟨fun a ha ↦ ?_, by rw [hsum] at hmx; exact neg_inj.mp hmx⟩⟩
  · have hb' : b ∈ m.map (Equiv.neg G) := hb
    obtain ⟨a, ha, rfl⟩ := Sym.mem_map.mp hb'; simpa using hm a ha
  · have hmem : -a ∈ e m := Sym.mem_map.mpr ⟨a, ha, rfl⟩
    simpa using hm (-a) hmem

/-- Translation invariance: `t +ᵥ S` is an additive $B_h[g]$ set if and only if `S` is. -/
@[simp]
theorem isAddSidonOfOrder_vadd_set (t : G) (S : Set G) (h g : ℕ) :
    IsAddSidonOfOrder (t +ᵥ S) h g ↔ IsAddSidonOfOrder S h g := by
  rw [isAddSidonOfOrder_iff_unorderedAddRepCount_le,
    isAddSidonOfOrder_iff_unorderedAddRepCount_le]
  refine ⟨fun ht x ↦ ?_, fun hS y ↦ ?_⟩
  · rw [← unorderedAddRepCount_vadd_set t S h x]; exact ht (h • t + x)
  · rw [show y = h • t + (-(h • t) + y) by simp, unorderedAddRepCount_vadd_set]; exact hS _

/-- Reflection invariance: `-S` is an additive $B_h[g]$ set if and only if `S` is. -/
@[simp]
theorem isAddSidonOfOrder_neg (S : Set G) (h g : ℕ) :
    IsAddSidonOfOrder (-S) h g ↔ IsAddSidonOfOrder S h g := by
  rw [isAddSidonOfOrder_iff_unorderedAddRepCount_le,
    isAddSidonOfOrder_iff_unorderedAddRepCount_le]
  refine ⟨fun hn x ↦ ?_, fun hS y ↦ ?_⟩
  · rw [← unorderedAddRepCount_neg S h x]; exact hn (-x)
  · rw [← neg_neg y, unorderedAddRepCount_neg]; exact hS (-y)

/-- Translate-reflection invariance: `(fun a ↦ t - a) '' S` is an additive $B_h[g]$ set if and
only if `S` is. -/
theorem isAddSidonOfOrder_sub_left (t : G) (S : Set G) (h g : ℕ) :
    IsAddSidonOfOrder ((fun a ↦ t - a) '' S) h g ↔ IsAddSidonOfOrder S h g := by
  have himg : (fun a ↦ t - a) '' S = t +ᵥ (-S) := by
    ext x; simp only [Set.mem_image, mem_vadd_set, Set.mem_neg, vadd_eq_add]
    exact ⟨fun ⟨a, ha, hax⟩ ↦ ⟨-a, by simpa using ha, by rw [← sub_eq_add_neg, hax]⟩,
      fun ⟨y, hy, hyx⟩ ↦ ⟨-y, hy, by rw [sub_eq_add_neg, neg_neg, hyx]⟩⟩
  rw [himg, isAddSidonOfOrder_vadd_set, isAddSidonOfOrder_neg]

end AddCommGroupInvariance

end Papers.arxiv_2310_14426.Set
end

namespace Papers.arxiv_2310_14426.Int

/-! ### Reduction of Bounded-Below Integer $B_h[g]$ Sets to $\mathbb{N}$ -/

/-- If `T : Set ℤ` is an additive $B_h[g]$ set, then `{n : ℕ | (n : ℤ) ∈ T}` is an additive
$B_h[g]$ set in `ℕ`. -/
theorem isAddSidonOfOrder_natCast_preimage {T : Set ℤ} {h g : ℕ}
    (hT : Set.IsAddSidonOfOrder T h g) :
    Set.IsAddSidonOfOrder {n : ℕ | (n : ℤ) ∈ T} h g := by
  classical
  rw [Set.isAddSidonOfOrder_iff] at hT ⊢
  intro p F hF
  let f : Sym ℕ h ↪ Sym ℤ h := ⟨Sym.map Nat.cast, Sym.map_injective Nat.cast_injective h⟩
  rw [← Finset.card_map f]
  refine hT (p : ℤ) (F.map f) fun m hm ↦ ?_
  obtain ⟨m₀, hm₀, rfl⟩ := Finset.mem_map.mp hm
  refine ⟨fun b hb ↦ ?_, ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Sym.mem_map.mp hb; exact (hF m₀ hm₀).1 a ha
  · change ((m₀ : Multiset ℕ).map (Nat.castAddMonoidHom ℤ)).sum = (p : ℤ)
    rw [← AddMonoidHom.map_multiset_sum (Nat.castAddMonoidHom ℤ), (hF m₀ hm₀).2]; rfl

/-- Every nonempty bounded-below integer $B_h[g]$ set `S : Set ℤ` has a translate `t +ᵥ S`
contained in `Set.range Nat.cast` with `0 ∈ t +ᵥ S` that is also a $B_h[g]$ set. -/
theorem exists_vadd_subset_nonneg_min_zero_isAddSidonOfOrder
    {S : Set ℤ} {h g : ℕ} (hne : S.Nonempty) (hbdd : BddBelow S)
    (hS : Set.IsAddSidonOfOrder S h g) :
    ∃ t : ℤ, (t +ᵥ S) ⊆ Set.range Nat.cast ∧ (0 : ℤ) ∈ t +ᵥ S ∧
      Set.IsAddSidonOfOrder (t +ᵥ S) h g := by
  refine ⟨-sInf S, fun y hy ↦ ?_, ?_, (Set.isAddSidonOfOrder_vadd_set (-sInf S) S h g).mpr hS⟩
  · obtain ⟨x, hx, rfl⟩ := Set.mem_vadd_set.mp hy
    have hle : sInf S ≤ x := csInf_le hbdd hx
    exact ⟨((-sInf S) + x).toNat, Int.toNat_of_nonneg (by linarith)⟩
  · exact Set.mem_vadd_set.mpr ⟨sInf S, Int.csInf_mem hne hbdd, by simp⟩

/-- Every nonempty bounded-below integer $B_h[g]$ set `S : Set ℤ` translates into `ℕ` as
`{n : ℕ | (n : ℤ) ∈ t +ᵥ S}` containing `0` and satisfying `Set.IsAddSidonOfOrder`. -/
theorem exists_vadd_nat_zero_mem_isAddSidonOfOrder
    {S : Set ℤ} {h g : ℕ} (hne : S.Nonempty) (hbdd : BddBelow S)
    (hS : Set.IsAddSidonOfOrder S h g) :
    ∃ t : ℤ, (t +ᵥ S) ⊆ Set.range Nat.cast ∧ (0 : ℕ) ∈ {n : ℕ | (n : ℤ) ∈ t +ᵥ S} ∧
      Set.IsAddSidonOfOrder {n : ℕ | (n : ℤ) ∈ t +ᵥ S} h g := by
  obtain ⟨t, hsub, hzero, htS⟩ :=
    exists_vadd_subset_nonneg_min_zero_isAddSidonOfOrder hne hbdd hS
  exact ⟨t, hsub, by simpa using hzero, isAddSidonOfOrder_natCast_preimage htS⟩

end Papers.arxiv_2310_14426.Int
