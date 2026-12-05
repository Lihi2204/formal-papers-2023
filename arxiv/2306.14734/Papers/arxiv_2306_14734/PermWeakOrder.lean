module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jennifer Elder, Pamela E. Harris, Jan
   Kretschmann, J. Carlos Mart\'inez Mori, "Parking functions, Fubini rankings, and Boolean
   intervals in the weak order of $\mathfrak{S}_n$", arXiv:2306.14734 (v2),
   https://arxiv.org/abs/2306.14734v2 (DOI: https://doi.org/10.4310/JOC.241216213152). Original
   paper copyright (c) 2023-2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_14734.Defs

import Mathlib.Tactic.FinCases

/-!
# Right Weak Order, Ascents, Descents, and Nonconsecutive Reflections

Permutation ascent and descent sets, right weak order properties on `Equiv.Perm (Fin n)`,
Boolean posets, and involutive products of nonconsecutive adjacent transpositions.
-/

public section

namespace Papers.arxiv_2306_14734

open TauCeti TauCeti.BraidGroup
open scoped List

universe u

/-! ### Ascents and descents of permutations -/

section AscentsDescents

/-- Ascents and descents of `σ` are disjoint. -/
theorem disjoint_ascentSet_descentSet {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Disjoint (ascentSet σ) (descentSet σ) := by
  rw [Finset.disjoint_left]
  intro j hja hjd
  exact lt_asymm (mem_ascentSet.mp hja) (mem_descentSet.mp hjd)

/-- Ascents and descents of `σ` partition `Finset.univ : Finset (Fin (n - 1))`. -/
theorem ascentSet_union_descentSet {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ascentSet σ ∪ descentSet σ = Finset.univ := by
  ext j
  simp only [Finset.mem_union, mem_ascentSet, mem_descentSet, Finset.mem_univ, iff_true]
  exact (σ.injective.ne (strand_ne_strandSucc j)).lt_or_gt

/-- The ascent and descent numbers of `σ : Equiv.Perm (Fin n)` sum to `n - 1`. -/
theorem ascentNum_add_descentNum {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ascentNum σ + descentNum σ = n - 1 := by
  have hdisj := disjoint_ascentSet_descentSet σ
  rw [ascentNum_def, descentNum_def, ← Finset.card_union_of_disjoint hdisj,
    ascentSet_union_descentSet, Finset.card_univ, Fintype.card_fin]

/-- The identity permutation has every index in `Fin (n - 1)` as an ascent. -/
@[simp]
theorem ascentSet_one (n : ℕ) : ascentSet (1 : Equiv.Perm (Fin n)) = Finset.univ := by
  ext j
  simp [Fin.lt_def]

/-- The identity permutation has no descents. -/
@[simp]
theorem descentSet_one (n : ℕ) : descentSet (1 : Equiv.Perm (Fin n)) = ∅ := by
  ext j
  simp [Fin.lt_def]

/-- `j` lies in `descentSet σ` iff `j` is a right descent of `σ` in `permCoxeterSystem n`. -/
theorem mem_descentSet_iff_isRightDescent {n : ℕ} {σ : Equiv.Perm (Fin n)} {j : Fin (n - 1)} :
    j ∈ descentSet σ ↔ (permCoxeterSystem n).IsRightDescent σ j := by
  rw [mem_descentSet, isRightDescent_permCoxeterSystem_iff]

/-- `j` lies in `ascentSet σ` iff `j` is not a right descent of `σ` in `permCoxeterSystem n`. -/
theorem mem_ascentSet_iff_not_isRightDescent {n : ℕ} {σ : Equiv.Perm (Fin n)} {j : Fin (n - 1)} :
    j ∈ ascentSet σ ↔ ¬ (permCoxeterSystem n).IsRightDescent σ j := by
  rw [← mem_descentSet_iff_isRightDescent, mem_ascentSet, mem_descentSet]
  exact ⟨fun h ↦ h.not_gt, fun h ↦
    lt_of_le_of_ne (not_lt.mp h) (σ.injective.ne (strand_ne_strandSucc j))⟩

/-- Right-multiplying `σ` by `transposition j` at an ascent increases its Coxeter length by `1`. -/
theorem length_mul_transposition_of_mem_ascentSet {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {j : Fin (n - 1)} (hj : j ∈ ascentSet σ) :
    (permCoxeterSystem n).length (σ * transposition j) = (permCoxeterSystem n).length σ + 1 := by
  rw [← permCoxeterSystem_simple]
  exact (permCoxeterSystem n).not_isRightDescent_iff.mp
    (mem_ascentSet_iff_not_isRightDescent.mp hj)

/-- Right-multiplying `σ` by `transposition j` at a descent decreases its Coxeter length by `1`. -/
theorem length_mul_transposition_of_mem_descentSet {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {j : Fin (n - 1)} (hj : j ∈ descentSet σ) :
    (permCoxeterSystem n).length (σ * transposition j) + 1 = (permCoxeterSystem n).length σ := by
  rw [← permCoxeterSystem_simple]
  exact (permCoxeterSystem n).isRightDescent_iff.mp
    (mem_descentSet_iff_isRightDescent.mp hj)

end AscentsDescents

/-! ### Right and left weak orders on `Equiv.Perm (Fin n)` -/

section PermWeakOrder

/-- Computable decidability of the right weak order on `Equiv.Perm (Fin n)` via inversion counts. -/
scoped instance instDecidableRightWeakLE (n : ℕ) (u w : Equiv.Perm (Fin n)) :
    Decidable ((permCoxeterSystem n).RightWeakLE u w) :=
  decidable_of_iff
    ((Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ u p.2 < u p.1).card +
      (Finset.univ.filter fun p : Fin n × Fin n ↦
        p.1 < p.2 ∧ (u⁻¹ * w) p.2 < (u⁻¹ * w) p.1).card =
      (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ w p.2 < w p.1).card)
    (by simp only [CoxeterSystem.rightWeakLE_iff, permCoxeterSystem_length_eq_card_inversion])

/-- Cover relation in `(permCoxeterSystem n).RightWeak` in terms of `descentSet`. -/
theorem covBy_permRightWeak_iff {n : ℕ} {τ σ : Equiv.Perm (Fin n)} :
    CovBy (CoxeterSystem.RightWeak.ofElem (cs := permCoxeterSystem n) τ)
        (CoxeterSystem.RightWeak.ofElem σ) ↔
      ∃ i ∈ descentSet σ, τ * transposition i = σ := by
  rw [CoxeterSystem.covBy_rightWeak_iff]
  constructor
  · rintro ⟨i, rfl, hlen⟩
    rw [permCoxeterSystem_simple] at hlen ⊢
    refine ⟨i, mem_descentSet_iff_isRightDescent.mpr ?_, rfl⟩
    rw [CoxeterSystem.isRightDescent_iff, permCoxeterSystem_simple, mul_transposition_mul_self]
    exact hlen
  · rintro ⟨i, hi, rfl⟩
    refine ⟨i, by rw [permCoxeterSystem_simple], ?_⟩
    have hdesc := length_mul_transposition_of_mem_descentSet hi
    rw [mul_transposition_mul_self] at hdesc
    exact hdesc

/-- Cover relation in `(permCoxeterSystem n).RightWeak` in terms of `ascentSet`. -/
theorem covBy_permRightWeak_iff_mem_ascentSet {n : ℕ} {τ σ : Equiv.Perm (Fin n)} :
    CovBy (CoxeterSystem.RightWeak.ofElem (cs := permCoxeterSystem n) τ)
        (CoxeterSystem.RightWeak.ofElem σ) ↔
      ∃ i ∈ ascentSet τ, τ * transposition i = σ := by
  rw [CoxeterSystem.covBy_rightWeak_iff]
  constructor
  · rintro ⟨i, rfl, hlen⟩
    rw [permCoxeterSystem_simple] at hlen ⊢
    refine ⟨i, mem_ascentSet_iff_not_isRightDescent.mpr ?_, rfl⟩
    rw [CoxeterSystem.not_isRightDescent_iff, permCoxeterSystem_simple]
    exact hlen.symm
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, by rw [permCoxeterSystem_simple], (length_mul_transposition_of_mem_ascentSet hi).symm⟩

/-- The longest element of `TauCeti.permCoxeterSystem n` is `Fin.revPerm`. -/
@[scoped simp]
theorem longestElement_permCoxeterSystem (n : ℕ) :
    (permCoxeterSystem n).longestElement = Fin.revPerm := by
  refine (CoxeterSystem.eq_longestElement_of_isLongest _ ?_).symm
  rw [CoxeterSystem.isLongest_iff]
  intro u
  simp only [permCoxeterSystem_length_eq_card_inversion]
  set S : Finset (Fin n × Fin n) := Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2
  have hrev :
      (Finset.univ.filter fun p : Fin n × Fin n ↦
          p.1 < p.2 ∧ (Fin.revPerm : Equiv.Perm (Fin n)) p.2 < Fin.revPerm p.1) = S := by
    ext p
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.revPerm_apply, Fin.rev_lt_rev]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h⟩⟩
  let e : Fin n × Fin n ≃ Fin n × Fin n :=
    (Equiv.prodComm (Fin n) (Fin n)).trans (Equiv.prodCongr Fin.revPerm Fin.revPerm)
  let r : Equiv.Perm (Fin n) := Fin.revPerm
  have he :
      (Finset.univ.filter fun p : Fin n × Fin n ↦
          p.1 < p.2 ∧ (u * r) p.2 < (u * r) p.1) =
        (S.filter fun q ↦ ¬ u q.2 < u q.1).map e.symm.toEmbedding := by
    ext ⟨x, y⟩
    simp only [S, e, r, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv,
      Equiv.symm_symm, Equiv.trans_apply, Equiv.prodComm_apply, Equiv.prodCongr_apply,
      Prod.map_apply, Prod.swap_prod_mk, Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.rev_lt_rev]
    refine ⟨fun ⟨hxy, hu⟩ ↦ ⟨hxy, not_lt.mpr hu.le⟩, fun ⟨hxy, hu⟩ ↦ ⟨hxy, ?_⟩⟩
    exact lt_of_le_of_ne (not_lt.mp hu) fun heq ↦
      hxy.ne (Fin.rev_inj.mp (u.injective heq)).symm
  have hu :
      (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ u p.2 < u p.1) =
        S.filter fun q ↦ u q.2 < u q.1 := by
    ext p; simp [S]
  rw [hrev, he, Finset.card_map, hu, add_comm, Finset.card_filter_add_card_filter_not]

/-- The top element of `(TauCeti.permCoxeterSystem n).RightWeak` has underlying permutation
`Fin.revPerm`. -/
theorem top_elem_permCoxeterSystem (n : ℕ) :
    (⊤ : (permCoxeterSystem n).RightWeak).elem = Fin.revPerm := by
  rw [CoxeterSystem.RightWeak.top_elem, longestElement_permCoxeterSystem]

/-- For `n ≥ 2`, the right weak order lattice on `Equiv.Perm (Fin n)` is nontrivial. -/
theorem nontrivial_permRightWeak_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    Nontrivial (permCoxeterSystem n).RightWeak := by
  refine ⟨⊥, CoxeterSystem.RightWeak.ofElem (transposition ⟨0, by omega⟩), fun h ↦ ?_⟩
  have helem := congrArg CoxeterSystem.RightWeak.elem h
  rw [CoxeterSystem.RightWeak.bot_elem, CoxeterSystem.RightWeak.elem_ofElem,
    ← permCoxeterSystem_simple] at helem
  exact (permCoxeterSystem n).simple_ne_one ⟨0, by omega⟩ helem.symm

/-- For `n ≥ 3`, the right and left weak orders on `Equiv.Perm (Fin n)` are distinct relations
(although isomorphic via `CoxeterSystem.rightWeakOrderIsoLeftWeak`). -/
theorem exists_rightWeakLE_and_not_leftWeakLE {n : ℕ} (hn : 3 ≤ n) :
    ∃ u v : Equiv.Perm (Fin n),
      (permCoxeterSystem n).RightWeakLE u v ∧ ¬ (permCoxeterSystem n).LeftWeakLE u v := by
  let cs := permCoxeterSystem n
  have hs : ∀ i, cs.simple i = transposition i := permCoxeterSystem_simple
  let i0 : Fin (n - 1) := ⟨0, by omega⟩
  let i1 : Fin (n - 1) := ⟨1, by omega⟩
  refine ⟨cs.simple i0, cs.simple i0 * cs.simple i1, ?_, ?_⟩
  · rw [CoxeterSystem.simple_rightWeakLE_iff_isLeftDescent,
      CoxeterSystem.isLeftDescent_iff_not_isLeftDescent_mul,
      CoxeterSystem.simple_mul_simple_cancel_left, isLeftDescent_permCoxeterSystem_iff,
      cs.inv_simple, hs, Fin.lt_def]
    simp only [val_transposition_apply, val_strand, val_strandSucc, i0, i1]
    split_ifs <;> omega
  · rw [CoxeterSystem.leftWeakLE_iff_rightWeakLE_inv, cs.inv_simple,
      CoxeterSystem.simple_rightWeakLE_iff_isLeftDescent, isLeftDescent_permCoxeterSystem_iff,
      inv_inv, Fin.lt_def]
    simp only [hs, Equiv.Perm.mul_apply, val_transposition_apply, val_strand, val_strandSucc,
      i0, i1]
    split_ifs <;> omega

end PermWeakOrder

/-! ### Boolean posets and nonconsecutive simple reflections -/

section BooleanPosets

private noncomputable def finsetOrderIsoSet (k : ℕ) :
    Finset (Fin k) ≃o Set (ULift.{u} (Fin k)) where
  toFun s := ULift.up '' (s : Set (Fin k))
  invFun S := by classical exact Finset.univ.filter fun x ↦ ULift.up x ∈ S
  left_inv s := by ext x; simp
  right_inv S := by ext ⟨x⟩; simp
  map_rel_iff' := (Set.image_subset_image_iff ULift.up_injective).trans Finset.coe_subset

/-- A Boolean poset of finite rank `k` is a Boolean poset. -/
theorem IsBooleanPosetOfRank.isBooleanPoset {P : Type u} [PartialOrder P] {k : ℕ}
    (h : IsBooleanPosetOfRank P k) : IsBooleanPoset P := by
  rw [isBooleanPosetOfRank_def] at h
  rw [isBooleanPoset_def]
  rcases h with ⟨e⟩
  exact ⟨ULift.{u} (Fin k), ⟨e.trans (finsetOrderIsoSet.{u} k)⟩⟩

private noncomputable def setOrderIsoFinsetOfEquiv {I : Type u} [Fintype I] {k : ℕ}
    (hI : I ≃ Fin k) : Set I ≃o Finset (Fin k) where
  toFun S := by classical exact (Finset.univ.filter (· ∈ S)).map hI.toEmbedding
  invFun s := hI ⁻¹' (s : Set (Fin k))
  left_inv S := by ext x; simp
  right_inv s := by ext a; simp
  map_rel_iff' {S₁ S₂} := by
    classical
    change (Finset.univ.filter (· ∈ S₁)).map hI.toEmbedding ⊆
        (Finset.univ.filter (· ∈ S₂)).map hI.toEmbedding ↔ S₁ ⊆ S₂
    rw [Finset.map_subset_map, Finset.subset_iff]
    simp [Set.subset_def]

/-- A finite partial order is a Boolean poset iff it is a Boolean poset of some rank `k`. -/
theorem isBooleanPoset_iff_exists_rank (P : Type u) [PartialOrder P] [Finite P] :
    IsBooleanPoset P ↔ ∃ k : ℕ, IsBooleanPosetOfRank P k := by
  refine ⟨?_, fun ⟨_, hk⟩ ↦ hk.isBooleanPoset⟩
  rw [isBooleanPoset_def]
  rintro ⟨I, ⟨e⟩⟩
  have hfinSet : Finite (Set I) := Finite.of_equiv P e.toEquiv
  have hfinI : Finite I := Finite.of_injective (fun i : I ↦ ({i} : Set I)) fun _ _ h ↦
    Set.singleton_eq_singleton_iff.mp h
  cases nonempty_fintype I
  refine ⟨Fintype.card I, ?_⟩
  rw [isBooleanPosetOfRank_def]
  exact ⟨e.trans (setOrderIsoFinsetOfEquiv (Fintype.equivFin I))⟩

/-- Order-isomorphic partial orders preserve `IsBooleanPosetOfRank`. -/
theorem isBooleanPosetOfRank_iff_of_orderIso {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) {k : ℕ} : IsBooleanPosetOfRank P k ↔ IsBooleanPosetOfRank Q k := by
  simp only [isBooleanPosetOfRank_def]
  exact ⟨fun ⟨h⟩ ↦ ⟨e.symm.trans h⟩, fun ⟨h⟩ ↦ ⟨e.trans h⟩⟩

/-- Order-isomorphic partial orders preserve `IsBooleanPoset`. -/
theorem isBooleanPoset_iff_of_orderIso {P Q : Type u} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) : IsBooleanPoset P ↔ IsBooleanPoset Q := by
  simp only [isBooleanPoset_def]
  exact ⟨fun ⟨I, ⟨h⟩⟩ ↦ ⟨I, ⟨e.symm.trans h⟩⟩, fun ⟨I, ⟨h⟩⟩ ↦ ⟨I, ⟨e.trans h⟩⟩⟩

/-- The rank `k` of a Boolean poset of finite rank is uniquely determined. -/
theorem IsBooleanPosetOfRank.eq_of_isBooleanPosetOfRank {P : Type*} [PartialOrder P]
    {k₁ k₂ : ℕ} (h₁ : IsBooleanPosetOfRank P k₁) (h₂ : IsBooleanPosetOfRank P k₂) :
    k₁ = k₂ := by
  rw [isBooleanPosetOfRank_def] at h₁ h₂
  rcases h₁ with ⟨e₁⟩; rcases h₂ with ⟨e₂⟩
  have hcard := Fintype.card_congr (e₁.symm.trans e₂).toEquiv
  simp only [Fintype.card_finset, Fintype.card_fin] at hcard
  exact Nat.pow_right_injective (by decide : 1 < 2) hcard

end BooleanPosets

section Nonconsecutive

/-- The empty finset is nonconsecutive. -/
@[simp]
theorem isNonconsecutive_empty (m : ℕ) : IsNonconsecutive (∅ : Finset (Fin m)) := by
  rw [isNonconsecutive_iff]
  intro i _ hi
  simp at hi

/-- Any singleton finset is nonconsecutive. -/
@[simp]
theorem isNonconsecutive_singleton {m : ℕ} (i : Fin m) :
    IsNonconsecutive ({i} : Finset (Fin m)) := by
  rw [isNonconsecutive_iff]
  intro a b ha hb hab
  simp only [Finset.mem_singleton] at ha hb
  exact absurd (ha.trans hb.symm) hab

/-- Subsets of a nonconsecutive finset are nonconsecutive. -/
theorem IsNonconsecutive.subset {m : ℕ} {I J : Finset (Fin m)} (hJ : IsNonconsecutive J)
    (hIJ : I ⊆ J) : IsNonconsecutive I :=
  isNonconsecutive_iff.mpr fun _ _ hi hj ↦ isNonconsecutive_iff.mp hJ (hIJ hi) (hIJ hj)

/-- Erasing an element preserves nonconsecutiveness. -/
theorem IsNonconsecutive.erase {m : ℕ} {I : Finset (Fin m)} (hI : IsNonconsecutive I)
    (i : Fin m) : IsNonconsecutive (I.erase i) :=
  hI.subset (Finset.erase_subset i I)

/-- A finset `I : Finset (Fin m)` is nonconsecutive iff distinct elements satisfy
`1 < |(i : ℤ) - (j : ℤ)|`. -/
theorem isNonconsecutive_iff_abs_sub_gt_one {m : ℕ} {I : Finset (Fin m)} :
    IsNonconsecutive I ↔ ∀ ⦃i j : Fin m⦄, i ∈ I → j ∈ I → i ≠ j → 1 < |(i : ℤ) - (j : ℤ)| := by
  rw [isNonconsecutive_iff]
  refine ⟨fun h i j hi hj hij ↦ ?_, fun h i j hi hj hij ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := h hi hj hij
    rcases lt_or_gt_of_ne (fun heq ↦ hij (Fin.ext heq)) with hlt | hlt
    · rw [abs_of_neg (by omega)]; omega
    · rw [abs_of_pos (by omega)]; omega
  · have hlt := h hi hj hij
    rcases le_total (i : ℕ) j with hle | hle
    · rw [abs_of_nonpos (by omega)] at hlt; omega
    · rw [abs_of_nonneg (by omega)] at hlt; omega

/-- A nonconsecutive finset `I : Finset (Fin m)` satisfies `2 * I.card ≤ m + 1`. -/
theorem card_le_of_isNonconsecutive {m : ℕ} {I : Finset (Fin m)} (hI : IsNonconsecutive I) :
    2 * I.card ≤ m + 1 := by
  let A : Finset ℕ := I.image fun i : Fin m ↦ (i : ℕ)
  let B : Finset ℕ := I.image fun i : Fin m ↦ (i : ℕ) + 1
  have hA : A.card = I.card := Finset.card_image_of_injective I Fin.val_injective
  have hB : B.card = I.card :=
    Finset.card_image_of_injective I fun _ _ h ↦ Fin.ext (Nat.succ.inj h)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hxA
    obtain ⟨j, hj, hij⟩ := Finset.mem_image.mp hxB
    exact (isNonconsecutive_iff.mp hI hj hi (by rintro rfl; omega)).1 hij
  have hsub : A ∪ B ⊆ Finset.range (m + 1) := by
    intro x hx
    rw [Finset.mem_range]
    rcases Finset.mem_union.mp hx with hxA | hxB <;>
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ‹_›; omega
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, hA, hB, Finset.card_range] at hcard
  omega

/-- For `I : Finset (Fin (n - 1))`, nonconsecutiveness implies `2 * I.card ≤ n`. -/
theorem two_mul_card_le_of_isNonconsecutive {n : ℕ} {I : Finset (Fin (n - 1))}
    (hI : IsNonconsecutive I) : 2 * I.card ≤ n := by
  cases n with
  | zero =>
    have hI0 : I = ∅ := Finset.eq_empty_of_forall_notMem fun i _ ↦ i.elim0
    simp [hI0]
  | succ k => simpa using card_le_of_isNonconsecutive hI

/-- Adjacent transpositions at nonconsecutive indices commute. -/
theorem transposition_comm_of_nonconsecutive {n : ℕ} {i j : Fin (n - 1)}
    (hij : (i : ℕ) + 1 ≠ (j : ℕ)) (hji : (j : ℕ) + 1 ≠ (i : ℕ)) :
    transposition i * transposition j = transposition j * transposition i := by
  rcases eq_or_ne i j with rfl | hne
  · rfl
  · have hv : (i : ℕ) ≠ j := fun h ↦ hne (Fin.ext h)
    exact transposition_mul_transposition_comm (by omega)

/-- The product over the empty set of simple reflections is `1`. -/
@[simp]
theorem simpleSetProd_empty (n : ℕ) : simpleSetProd (∅ : Finset (Fin (n - 1))) = 1 := by
  simp [simpleSetProd_def]

/-- The product over a singleton `{i}` is `TauCeti.BraidGroup.transposition i`. -/
@[simp]
theorem simpleSetProd_singleton {n : ℕ} (i : Fin (n - 1)) :
    simpleSetProd ({i} : Finset (Fin (n - 1))) = transposition i := by
  simp [simpleSetProd_def]

private lemma prod_map_transposition_eq_of_perm {n : ℕ} {I : Finset (Fin (n - 1))}
    (hI : IsNonconsecutive I) {ω₁ ω₂ : List (Fin (n - 1))} (hperm : ω₁ ~ ω₂)
    (hmem : ∀ i ∈ ω₁, i ∈ I) :
    (ω₁.map transposition).prod = (ω₂.map transposition).prod := by
  refine List.Perm.prod_eq' (hperm.map transposition) ?_
  rw [List.pairwise_map]
  refine List.pairwise_iff_forall_sublist.mpr fun {a b} hab ↦ ?_
  rcases eq_or_ne a b with rfl | hne
  · exact Commute.refl _
  · obtain ⟨h1, h2⟩ :=
      isNonconsecutive_iff.mp hI (hmem a (hab.subset (by simp))) (hmem b (hab.subset (by simp))) hne
    exact transposition_comm_of_nonconsecutive h1 h2

/-- Inserting a nonconsecutive index `i ∉ I` multiplies `simpleSetProd I` on the left by
`transposition i`. -/
theorem simpleSetProd_insert_of_isNonconsecutive {n : ℕ} {i : Fin (n - 1)}
    {I : Finset (Fin (n - 1))} (hi : i ∉ I) (hI : IsNonconsecutive (insert i I)) :
    simpleSetProd (insert i I) = transposition i * simpleSetProd I := by
  rw [simpleSetProd_def, simpleSetProd_def]
  have hperm : (insert i I).sort (· ≤ ·) ~ i :: I.sort (· ≤ ·) := by
    rw [← Multiset.coe_eq_coe]
    change ↑((insert i I).sort (· ≤ ·)) = i ::ₘ ↑(I.sort (· ≤ ·))
    rw [Finset.sort_eq, Finset.sort_eq, Finset.insert_val_of_notMem hi]
  simpa [List.map_cons, List.prod_cons] using
    prod_map_transposition_eq_of_perm hI hperm fun j hj ↦ (Finset.mem_sort _).mp hj

/-- `transposition i` commutes with `simpleSetProd I` whenever `insert i I` is nonconsecutive. -/
theorem commute_transposition_simpleSetProd {n : ℕ} {i : Fin (n - 1)}
    {I : Finset (Fin (n - 1))} (hI : IsNonconsecutive (insert i I)) :
    Commute (transposition i) (simpleSetProd I) := by
  rw [Commute, SemiconjBy, simpleSetProd_def]
  have hperm : i :: I.sort (· ≤ ·) ~ I.sort (· ≤ ·) ++ [i] := by
    simpa using List.perm_append_comm (l₁ := [i]) (l₂ := I.sort (· ≤ ·))
  have hmem : ∀ j ∈ i :: I.sort (· ≤ ·), j ∈ insert i I := by
    intro j hj
    rcases List.mem_cons.mp hj with hji | hj
    · exact hji ▸ Finset.mem_insert_self i I
    · exact Finset.mem_insert_of_mem ((Finset.mem_sort _).mp hj)
  simpa [List.map_cons, List.prod_cons, List.map_append, List.prod_append] using
    prod_map_transposition_eq_of_perm hI hperm hmem

/-- Inserting a nonconsecutive index `i ∉ I` multiplies `simpleSetProd I` on the right by
`transposition i`. -/
theorem simpleSetProd_insert_right_of_isNonconsecutive {n : ℕ} {i : Fin (n - 1)}
    {I : Finset (Fin (n - 1))} (hi : i ∉ I) (hI : IsNonconsecutive (insert i I)) :
    simpleSetProd (insert i I) = simpleSetProd I * transposition i := by
  rw [simpleSetProd_insert_of_isNonconsecutive hi hI, (commute_transposition_simpleSetProd hI).eq]

/-- For a nonconsecutive finset `I`, `simpleSetProd I` is an involution. -/
theorem simpleSetProd_mul_self_of_isNonconsecutive {n : ℕ} {I : Finset (Fin (n - 1))}
    (hI : IsNonconsecutive I) : simpleSetProd I * simpleSetProd I = 1 := by
  induction I using Finset.induction with
  | empty => simp
  | insert i I hi ih =>
    have hcomm := commute_transposition_simpleSetProd hI
    rw [simpleSetProd_insert_of_isNonconsecutive hi hI, mul_assoc, ← mul_assoc (simpleSetProd I),
      ← hcomm.eq, mul_assoc (transposition i), ih (hI.subset (Finset.subset_insert i I)),
      mul_one, transposition_mul_self]

/-- For a nonconsecutive finset `I`, `(simpleSetProd I)⁻¹ = simpleSetProd I`. -/
theorem simpleSetProd_inv_of_isNonconsecutive {n : ℕ} {I : Finset (Fin (n - 1))}
    (hI : IsNonconsecutive I) : (simpleSetProd I)⁻¹ = simpleSetProd I :=
  (mul_eq_one_iff_eq_inv.mp (simpleSetProd_mul_self_of_isNonconsecutive hI)).symm

private lemma prod_map_transposition_apply_of_not_adj {n : ℕ} (ω : List (Fin (n - 1)))
    {x : Fin n} (hx : ∀ i ∈ ω, x ≠ strand i ∧ x ≠ strandSucc i) :
    (ω.map transposition).prod x = x := by
  induction ω with
  | nil => simp
  | cons i ω ih =>
    have hi := hx i (List.mem_cons_self ..)
    rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply,
      ih fun j hj ↦ hx j (List.mem_cons_of_mem i hj), transposition_eq_swap,
      Equiv.swap_apply_of_ne_of_ne hi.1 hi.2]

/-- `simpleSetProd I` fixes any strand `x` that is neither `strand i` nor `strandSucc i` for any
`i ∈ I`. -/
theorem simpleSetProd_apply_of_not_adj {n : ℕ} {I : Finset (Fin (n - 1))} {x : Fin n}
    (hx : ∀ i ∈ I, x ≠ strand i ∧ x ≠ strandSucc i) :
    simpleSetProd I x = x := by
  rw [simpleSetProd_def]
  exact prod_map_transposition_apply_of_not_adj _ fun i hi ↦ hx i ((Finset.mem_sort _).mp hi)

private lemma erase_not_adj_strand {n : ℕ} {I : Finset (Fin (n - 1))} (hI : IsNonconsecutive I)
    {i : Fin (n - 1)} (hi : i ∈ I) :
    (∀ j ∈ I.erase i, strand i ≠ strand j ∧ strand i ≠ strandSucc j) ∧
      (∀ j ∈ I.erase i, strandSucc i ≠ strand j ∧ strandSucc i ≠ strandSucc j) := by
  have helper : ∀ j ∈ I.erase i, (i : ℕ) + 1 ≠ (j : ℕ) ∧ (j : ℕ) + 1 ≠ (i : ℕ) ∧ i ≠ j := by
    intro j hj
    obtain ⟨hji, hjI⟩ := Finset.mem_erase.mp hj
    obtain ⟨h1, h2⟩ := isNonconsecutive_iff.mp hI hi hjI hji.symm
    exact ⟨h1, h2, hji.symm⟩
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩ <;>
    · obtain ⟨h1, h2, hij⟩ := helper j hj
      simp only [ne_eq, Fin.ext_iff, val_strand, val_strandSucc]
      first
      | exact ⟨fun heq ↦ hij (Fin.ext heq), h2.symm⟩
      | exact ⟨h1, fun heq ↦ hij (Fin.ext (Nat.succ.inj heq))⟩

/-- For nonconsecutive `I` and `i ∈ I`, `simpleSetProd I` maps `strand i` to `strandSucc i`. -/
theorem simpleSetProd_strand_of_mem {n : ℕ} {I : Finset (Fin (n - 1))} (hI : IsNonconsecutive I)
    {i : Fin (n - 1)} (hi : i ∈ I) :
    simpleSetProd I (strand i) = strandSucc i := by
  have hIns : insert i (I.erase i) = I := Finset.insert_erase hi
  rw [← hIns, simpleSetProd_insert_right_of_isNonconsecutive (Finset.notMem_erase i I)
      (hIns.symm ▸ hI), Equiv.Perm.mul_apply, transposition_apply_strand]
  exact simpleSetProd_apply_of_not_adj (erase_not_adj_strand hI hi).2

/-- For nonconsecutive `I` and `i ∈ I`, `simpleSetProd I` maps `strandSucc i` to `strand i`. -/
theorem simpleSetProd_strandSucc_of_mem {n : ℕ} {I : Finset (Fin (n - 1))} (hI : IsNonconsecutive I)
    {i : Fin (n - 1)} (hi : i ∈ I) :
    simpleSetProd I (strandSucc i) = strand i := by
  have hIns : insert i (I.erase i) = I := Finset.insert_erase hi
  rw [← hIns, simpleSetProd_insert_right_of_isNonconsecutive (Finset.notMem_erase i I)
      (hIns.symm ▸ hI), Equiv.Perm.mul_apply, transposition_apply_strandSucc]
  exact simpleSetProd_apply_of_not_adj (erase_not_adj_strand hI hi).1

/-- `simpleSetProd` is injective on nonconsecutive finsets. -/
theorem simpleSetProd_injOn_isNonconsecutive (n : ℕ) :
    Set.InjOn (simpleSetProd (n := n)) {I | IsNonconsecutive I} := by
  intro I hI J hJ heq
  have hsub : ∀ {A B : Finset (Fin (n - 1))},
      IsNonconsecutive A → IsNonconsecutive B → simpleSetProd A = simpleSetProd B → A ⊆ B := by
    intro A B hA hB hAB i hi
    have hnotfix : simpleSetProd B (strand i) ≠ strand i := by
      rw [← hAB, simpleSetProd_strand_of_mem hA hi]; exact (strand_ne_strandSucc i).symm
    have hex : ∃ j ∈ B, strand i = strand j ∨ strand i = strandSucc j := by
      by_contra hnone; push Not at hnone; exact hnotfix (simpleSetProd_apply_of_not_adj hnone)
    obtain ⟨j, hj, hstr | hstr⟩ := hex
    · exact (Fin.ext (by simpa [val_strand] using congrArg Fin.val hstr)) ▸ hj
    · exfalso
      have h1 : simpleSetProd B (strandSucc j) = strand j := simpleSetProd_strandSucc_of_mem hB hj
      have h2 : simpleSetProd B (strand i) = strandSucc i := by
        rw [← hAB, simpleSetProd_strand_of_mem hA hi]
      rw [← hstr, h2] at h1
      have hval := congrArg Fin.val h1; have hval' := congrArg Fin.val hstr
      simp only [val_strand, val_strandSucc] at hval hval'; omega
  exact Finset.Subset.antisymm (hsub hI hJ heq) (hsub hJ hI heq.symm)

/-- Right-multiplying `v` by `simpleSetProd I`, where `I ⊆ ascentSet v` is nonconsecutive, adds
`I.card` to the Coxeter length of `v`. -/
theorem length_mul_simpleSetProd_of_subset_ascentSet {n : ℕ} {v : Equiv.Perm (Fin n)}
    {I : Finset (Fin (n - 1))} (hv : I ⊆ ascentSet v) (hI : IsNonconsecutive I) :
    (permCoxeterSystem n).length (v * simpleSetProd I) =
      (permCoxeterSystem n).length v + I.card := by
  induction I using Finset.induction with
  | empty => simp
  | insert i I hi ih =>
    have hlen := ih ((Finset.subset_insert i I).trans hv) (hI.subset (Finset.subset_insert i I))
    have hfix := erase_not_adj_strand hI (Finset.mem_insert_self i I)
    rw [Finset.erase_insert hi] at hfix
    have hasc : i ∈ ascentSet (v * simpleSetProd I) := by
      rw [mem_ascentSet, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        simpleSetProd_apply_of_not_adj hfix.1, simpleSetProd_apply_of_not_adj hfix.2]
      exact mem_ascentSet.mp (hv (Finset.mem_insert_self i I))
    rw [simpleSetProd_insert_right_of_isNonconsecutive hi hI, ← mul_assoc,
      length_mul_transposition_of_mem_ascentSet hasc, hlen, Finset.card_insert_of_notMem hi]
    omega

/-- The Coxeter length of `simpleSetProd I` for a nonconsecutive finset `I` equals `I.card`. -/
theorem length_simpleSetProd_of_isNonconsecutive {n : ℕ} {I : Finset (Fin (n - 1))}
    (hI : IsNonconsecutive I) :
    (permCoxeterSystem n).length (simpleSetProd I) = I.card := by
  simpa using length_mul_simpleSetProd_of_subset_ascentSet (v := (1 : Equiv.Perm (Fin n)))
    (by simp) hI

/-- For nonconsecutive `I`, the left reflection inversions of `simpleSetProd I` are the adjacent
transpositions `transposition i` for `i ∈ I`. -/
theorem leftInversions_simpleSetProd {n : ℕ} {I : Finset (Fin (n - 1))}
    (hI : IsNonconsecutive I) :
    (permCoxeterSystem n).leftInversions (simpleSetProd I) =
      transposition '' (I : Set (Fin (n - 1))) := by
  let cs := permCoxeterSystem n
  have hsub : transposition '' (I : Set (Fin (n - 1))) ⊆ cs.leftInversions (simpleSetProd I) := by
    rintro _ ⟨i, hi, rfl⟩
    rw [cs.mem_leftInversions, ← permCoxeterSystem_simple,
      cs.isLeftInversion_simple_iff_isLeftDescent, cs.isLeftDescent_iff, permCoxeterSystem_simple]
    have hIns : insert i (I.erase i) = I := Finset.insert_erase hi
    have hmul : transposition i * simpleSetProd I = simpleSetProd (I.erase i) := by
      conv_lhs =>
        rw [← hIns, simpleSetProd_insert_of_isNonconsecutive (Finset.notMem_erase i I)
          (hIns.symm ▸ hI), ← mul_assoc, transposition_mul_self, one_mul]
    rw [hmul, length_simpleSetProd_of_isNonconsecutive (hI.erase i),
      length_simpleSetProd_of_isNonconsecutive hI, Finset.card_erase_of_mem hi]
    have hpos : 0 < I.card := Finset.card_pos.mpr ⟨i, hi⟩
    omega
  refine (Set.eq_of_subset_of_ncard_le hsub ?_ (cs.finite_leftInversions _)).symm
  rw [cs.ncard_leftInversions, length_simpleSetProd_of_isNonconsecutive hI,
    Set.ncard_image_of_injective _ transposition_injective, Set.ncard_coe_finset]

end Nonconsecutive

end Papers.arxiv_2306_14734
