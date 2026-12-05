module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Criel Merino, Iain Moffatt, Steven Noble,
   "The critical group of a combinatorial map", arXiv:2308.13342,
   https://arxiv.org/abs/2308.13342, DOI: https://doi.org/10.5070/c65365550. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_13342.InterlaceMatrix

import PaperLib.Combinatorics.SimpleGraph.RibbonGraph.CleanMap.Basic
import PaperLib.GroupTheory.Perm.FirstReturn.Basic
import Mathlib.GroupTheory.Perm.List
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Bouquet Pivots, Walk Splices, and Interlacing Spanning Quasi-Trees

Formalization of the combinatorial dart-word splice and interlace-matrix pivot lemmas from
Section 4 (`\label{sec:bouquet}`) of Criel Merino, Iain Moffatt, and Steven Noble,
*The critical group of a combinatorial map* (`arXiv:2308.13342v2`), under standard Lean axioms:

1. **Cyclic dart-word splice (`\label{lem:walknewtree}`)**: `firstReturn_mul_of_eqOn_compl`,
   `walkNewTree_formPerm`, and `rot_partialDual_symmDiff_pair_of_formPerm`.
2. **Two-edge spanning quasi-tree criterion (`\label{lem:easyobsinterlace}`)**:
   `isCyclicPerm_edgeRevRestrict_pair_mul_of_areInterlacedIn` and
   `isSpanningQuasiTree_symmDiff_pair_iff`.
3. **Bouquet two-edge pivot (`\label{lem:pivots}`)**: `bouquetInterlaceMatrix_partialDual_pair`
   and `interlaceMatrix_symmDiff_pair_eq_skewPivot`.
-/

public section

namespace Papers.arxiv_2308_13342

open Equiv
open scoped Matrix

universe u

/-! ### 1. Support-subset first return, cyclic word splice, and quasi-tree interlacing -/

/-- If `g` fixes everything outside `S`, then `S` is `g`-invariant. -/
theorem mem_iff_mem_of_eqOn_compl {D : Type*} (g : Equiv.Perm D) {S : Set D}
    (hg : ∀ d : D, d ∉ S → g d = d) (d : D) : g d ∈ S ↔ d ∈ S := by
  refine ⟨fun hgd ↦ by_contra fun hd ↦ hd ((hg d hd) ▸ hgd), fun hd ↦ ?_⟩
  by_contra hgd
  exact hgd ((g.injective (hg (g d) hgd)).symm ▸ hd)

/-- If `g` fixes all elements outside `S`, then `firstReturn (g * τ) S` equals the restriction of
`g` to `S` composed with `firstReturn τ S`. -/
theorem firstReturn_mul_of_eqOn_compl {D : Type*} [Finite D] (g τ : Equiv.Perm D) {S : Set D}
    (hg : ∀ d : D, d ∉ S → g d = d) :
    firstReturn (g * τ) S =
      g.subtypePerm (mem_iff_mem_of_eqOn_compl g hg) * firstReturn τ S := by
  classical
  let hS := mem_iff_mem_of_eqOn_compl g hg
  let iS : DecidablePred (· ∈ S) := Classical.decPred _
  rw [firstReturn_eq_perm (g * τ) S iS, firstReturn_eq_perm τ S iS]
  ext x
  let r := @Equiv.Perm.firstReturnTime D _ τ (· ∈ S) iS x
  have hr_pos : 0 < r := @Equiv.Perm.firstReturnTime_pos D _ τ (· ∈ S) iS x
  have hr_mem : (τ ^ r) x.1 ∈ S := @Equiv.Perm.pow_firstReturnTime_apply_prop D _ τ (· ∈ S) iS x
  have hr_lt : ∀ k, 0 < k → k < r → (τ ^ k) x.1 ∉ S := fun k hk₀ hk ↦
    @Equiv.Perm.not_prop_pow_apply_of_lt_firstReturnTime D _ τ (· ∈ S) iS x k hk₀ hk
  have hpow : ∀ k, k < r → ((g * τ) ^ k) x.1 = (τ ^ k) x.1 := fun k hk ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih (Nat.lt_of_succ_lt hk)]
      have hnot : (τ ^ (k + 1)) x.1 ∉ S := hr_lt (k + 1) (Nat.succ_pos k) hk
      rw [pow_succ', Equiv.Perm.mul_apply] at hnot ⊢
      exact hg _ hnot
  have hpow_r : ((g * τ) ^ r) x.1 = g ((τ ^ r) x.1) := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hr_pos.ne'
    rw [hm] at hr_mem ⊢
    rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hpow m (hm ▸ Nat.lt_succ_self m),
      pow_succ', Equiv.Perm.mul_apply]
  have htime : @Equiv.Perm.firstReturnTime D _ (g * τ) (· ∈ S) iS x = r := by
    rw [@Equiv.Perm.firstReturnTime_eq_iff D _ (g * τ) (· ∈ S) iS]
    refine ⟨hr_pos, ?_, fun k hk₀ hk ↦ ?_⟩
    · rw [hpow_r]; exact (hS _).mpr hr_mem
    · rw [hpow k hk]; exact hr_lt k hk₀ hk
  rw [Equiv.Perm.mul_apply, Equiv.Perm.coe_firstReturn_apply, htime, hpow_r]
  rfl

/-- Restricted edge reversal on a single edge `{M.edgeOf d}` is the transposition
`Equiv.swap d (M.edgeRev d)`. -/
theorem edgeRevRestrict_singleton (M : PaperLib.RibbonGraph.{u}) (d : M.D) :
    edgeRevRestrict M {M.edgeOf d} = Equiv.swap d (M.edgeRev d) := by
  ext x
  simp only [edgeRevRestrict_apply, Finset.mem_singleton]
  rcases eq_or_ne x d with rfl | hxd
  · simp
  · rcases eq_or_ne x (M.edgeRev d) with rfl | hxd'
    · simp [M.edgeRev_apply_apply]
    · have hne : M.edgeOf x ≠ M.edgeOf d :=
        fun h ↦ (M.edgeOf_eq_edgeOf_iff.mp h).elim hxd hxd'
      simp [hne, Equiv.swap_apply_of_ne_of_ne hxd hxd']

/-- Restricted edge reversal on a pair of distinct edges `{M.edgeOf d₁, M.edgeOf d₂}` is the
product of the two dart transpositions. -/
theorem edgeRevRestrict_pair (M : PaperLib.RibbonGraph.{u}) {d₁ d₂ : M.D}
    (hef : M.edgeOf d₁ ≠ M.edgeOf d₂) :
    edgeRevRestrict M {M.edgeOf d₁, M.edgeOf d₂} =
      Equiv.swap d₁ (M.edgeRev d₁) * Equiv.swap d₂ (M.edgeRev d₂) := by
  have hsymm : ({M.edgeOf d₁, M.edgeOf d₂} : Finset M.Edge) =
      symmDiff {M.edgeOf d₁} {M.edgeOf d₂} := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_symmDiff]
    exact ⟨fun h ↦ h.elim (fun hx ↦ Or.inl ⟨hx, hx ▸ hef⟩)
        (fun hx ↦ Or.inr ⟨hx, fun h' ↦ hef (h'.symm.trans hx)⟩),
      fun h ↦ h.elim (fun hx ↦ Or.inl hx.1) (fun hx ↦ Or.inr hx.1)⟩
  rw [hsymm, ← edgeRevRestrict_mul_edgeRevRestrict, edgeRevRestrict_singleton,
    edgeRevRestrict_singleton]

private lemma swap_mul_swap_of_ne {D : Type*} [DecidableEq D] {x y z : D}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    Equiv.swap x y * Equiv.swap x z = Equiv.swap x z * Equiv.swap z y := by
  ext w
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  split_ifs <;> simp_all

private lemma swap_mul_swap_comm {D : Type*} [DecidableEq D] {a b c d : D}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    Equiv.swap a b * Equiv.swap c d = Equiv.swap c d * Equiv.swap a b := by
  ext x
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  split_ifs <;> simp_all

private lemma swap_mul_formPerm_append {D : Type*} [DecidableEq D] (x y : D) (A B : List D)
    (hnodup : (x :: A ++ y :: B).Nodup) :
    Equiv.swap x y * (x :: A ++ y :: B).formPerm = (x :: A).formPerm * (y :: B).formPerm := by
  induction A generalizing x with
  | nil =>
    change Equiv.swap x y * (x :: y :: B).formPerm = ([x] : List D).formPerm * (y :: B).formPerm
    rw [List.formPerm_cons_cons, List.formPerm_singleton, one_mul, ← mul_assoc,
      Equiv.swap_mul_self, one_mul]
  | cons z A ih =>
    have hxy : x ≠ y := fun h ↦ by
      have hm := (List.nodup_cons.mp hnodup).1; rw [h] at hm; exact hm (by simp)
    have hxz : x ≠ z := fun h ↦ by
      have hm := (List.nodup_cons.mp hnodup).1; rw [h] at hm; exact hm (by simp)
    have hyz : y ≠ z := fun h ↦ by
      have hm := (List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).1
      rw [← h] at hm; exact hm (by simp)
    have ih' := ih z (List.nodup_cons.mp hnodup).2
    rw [List.cons_append] at ih'
    change Equiv.swap x y * (x :: z :: (A ++ y :: B)).formPerm =
      (x :: z :: A).formPerm * (y :: B).formPerm
    rw [List.formPerm_cons_cons, List.formPerm_cons_cons, ← mul_assoc,
      swap_mul_swap_of_ne hxy hxz hyz, mul_assoc, ih', ← mul_assoc]

private lemma isRotated_append_three {D : Type*} (A B C : List D) :
    (A ++ B ++ C) ~r (B ++ C ++ A) := by
  rw [List.append_assoc]
  exact ⟨A.length, by simp⟩

/-- **Cyclic dart-word splice lemma (`\label{lem:walknewtree}`).** Splicing a cyclic permutation
`(a₁ W b₁ X a₂ Y b₂ Z)` by `Equiv.swap a₁ a₂ * Equiv.swap b₁ b₂` yields
`(a₁ W b₂ Z a₂ Y b₁ X)`. -/
theorem walkNewTree_formPerm {D : Type*} [DecidableEq D]
    (a₁ a₂ b₁ b₂ : D) (W X Y Z : List D)
    (hnodup : ([a₁] ++ W ++ [b₁] ++ X ++ [a₂] ++ Y ++ [b₂] ++ Z).Nodup) :
    (Equiv.swap a₁ a₂ * Equiv.swap b₁ b₂) *
        ([a₁] ++ W ++ [b₁] ++ X ++ [a₂] ++ Y ++ [b₂] ++ Z).formPerm =
      ([a₁] ++ W ++ [b₂] ++ Z ++ [a₂] ++ Y ++ [b₁] ++ X).formPerm := by
  let P₁ : List D := [a₁] ++ W ++ [b₁] ++ X
  let P₂ : List D := [a₂] ++ Y ++ [b₂] ++ Z
  have hp1_eq : [a₁] ++ W ++ [b₁] ++ X ++ [a₂] ++ Y ++ [b₂] ++ Z =
      a₁ :: (W ++ [b₁] ++ X) ++ a₂ :: (Y ++ [b₂] ++ Z) := by simp
  have hnodup_p12 : (P₁ ++ P₂).Nodup := by simpa [P₁, P₂, List.append_assoc] using hnodup
  have hnodup₁ : P₁.Nodup := (List.nodup_append.mp hnodup_p12).1
  have hnodup₂ : P₂.Nodup := (List.nodup_append.mp hnodup_p12).2.1
  have hdisj : ∀ a ∈ P₁, ∀ b ∈ P₂, a ≠ b := (List.nodup_append.mp hnodup_p12).2.2
  have hstep1 : Equiv.swap a₁ a₂ * (a₁ :: (W ++ [b₁] ++ X) ++ a₂ :: (Y ++ [b₂] ++ Z)).formPerm =
      P₁.formPerm * P₂.formPerm := by
    simpa [P₁, P₂, List.append_assoc] using
      swap_mul_formPerm_append a₁ a₂ (W ++ [b₁] ++ X) (Y ++ [b₂] ++ Z) (hp1_eq ▸ hnodup)
  let Q₁ : List D := b₁ :: (X ++ [a₁] ++ W)
  let Q₂ : List D := b₂ :: (Z ++ [a₂] ++ Y)
  have hrot₁ : P₁ ~r Q₁ := by
    simpa [P₁, Q₁, List.append_assoc] using isRotated_append_three ([a₁] ++ W) [b₁] X
  have hrot₂ : P₂ ~r Q₂ := by
    simpa [P₂, Q₂, List.append_assoc] using isRotated_append_three ([a₂] ++ Y) [b₂] Z
  have hfp₁ : P₁.formPerm = Q₁.formPerm := List.formPerm_eq_of_isRotated hnodup₁ hrot₁
  have hfp₂ : P₂.formPerm = Q₂.formPerm := List.formPerm_eq_of_isRotated hnodup₂ hrot₂
  have hdisjQ : ∀ a ∈ Q₁, ∀ b ∈ Q₂, a ≠ b := fun a ha b hb ↦
    hdisj a (hrot₁.mem_iff.mpr ha) b (hrot₂.mem_iff.mpr hb)
  have hnodupQ : (Q₁ ++ Q₂).Nodup :=
    List.nodup_append.mpr ⟨hrot₁.nodup_iff.mp hnodup₁, hrot₂.nodup_iff.mp hnodup₂, hdisjQ⟩
  have hstep2 : Equiv.swap b₁ b₂ * (Q₁.formPerm * Q₂.formPerm) = (Q₁ ++ Q₂).formPerm := by
    have hs := swap_mul_formPerm_append b₁ b₂ (X ++ [a₁] ++ W) (Z ++ [a₂] ++ Y)
      (by simpa [Q₁, Q₂, List.append_assoc] using hnodupQ)
    have hs' := congrArg (Equiv.swap b₁ b₂ * ·) hs
    simpa [Q₁, Q₂, List.append_assoc, Equiv.swap_mul_self_mul] using hs'.symm
  have hrot_out : (Q₁ ++ Q₂) ~r ([a₁] ++ W ++ [b₂] ++ Z ++ [a₂] ++ Y ++ [b₁] ++ X) := by
    have h1 := isRotated_append_three ([b₁] ++ X) ([a₁] ++ W) ([b₂] ++ Z ++ [a₂] ++ Y)
    simpa [Q₁, Q₂, List.append_assoc] using h1
  have hfp_out : (Q₁ ++ Q₂).formPerm =
      ([a₁] ++ W ++ [b₂] ++ Z ++ [a₂] ++ Y ++ [b₁] ++ X).formPerm :=
    List.formPerm_eq_of_isRotated hnodupQ hrot_out
  have ha1b1 : a₁ ≠ b₁ := by
    simp only [P₁, List.append_assoc, List.cons_append, List.nil_append, List.nodup_cons,
      List.mem_append, List.mem_cons, not_or] at hnodup₁
    exact hnodup₁.1.2.1
  have ha2b2 : a₂ ≠ b₂ := by
    simp only [P₂, List.append_assoc, List.cons_append, List.nil_append, List.nodup_cons,
      List.mem_append, List.mem_cons, not_or] at hnodup₂
    exact hnodup₂.1.2.1
  have hcomm : Equiv.swap a₁ a₂ * Equiv.swap b₁ b₂ = Equiv.swap b₁ b₂ * Equiv.swap a₁ a₂ :=
    swap_mul_swap_comm ha1b1
      (hdisj a₁ (by simp [P₁]) b₂ (by simp [P₂]))
      (hdisj b₁ (by simp [P₁]) a₂ (by simp [P₂])).symm
      ha2b2
  calc
    (Equiv.swap a₁ a₂ * Equiv.swap b₁ b₂) *
        ([a₁] ++ W ++ [b₁] ++ X ++ [a₂] ++ Y ++ [b₂] ++ Z).formPerm
      = Equiv.swap b₁ b₂ * (Equiv.swap a₁ a₂ *
          (a₁ :: (W ++ [b₁] ++ X) ++ a₂ :: (Y ++ [b₂] ++ Z)).formPerm) := by
        rw [hcomm, mul_assoc, ← hp1_eq]
    _ = Equiv.swap b₁ b₂ * (P₁.formPerm * P₂.formPerm) := by rw [hstep1]
    _ = (Q₁ ++ Q₂).formPerm := by rw [hfp₁, hfp₂, hstep2]
    _ = ([a₁] ++ W ++ [b₂] ++ Z ++ [a₂] ++ Y ++ [b₁] ++ X).formPerm := hfp_out

/-- **Partial-dual cyclic dart-word splice lemma (`\label{lem:walknewtree}`).** If
`(partialDual M T).rot` has the cyclic word `(a₁ W b₁ X a₂ Y b₂ Z)` where `a₁, a₂ = edgeRev a₁`
are the darts of `e` and `b₁, b₂ = edgeRev b₁` are the darts of `f` (`e ≠ f`), then
`(partialDual M (symmDiff T {e, f})).rot` is `(a₁ W b₂ Z a₂ Y b₁ X)`. -/
theorem rot_partialDual_symmDiff_pair_of_formPerm (M : PaperLib.RibbonGraph.{u})
    (T : Finset M.Edge) {e f : M.Edge} (hef : e ≠ f) (a₁ a₂ b₁ b₂ : M.D)
    (ha₁ : M.edgeOf a₁ = e) (ha₂ : a₂ = M.edgeRev a₁)
    (hb₁ : M.edgeOf b₁ = f) (hb₂ : b₂ = M.edgeRev b₁) (W X Y Z : List M.D)
    (hnodup : ([a₁] ++ W ++ [b₁] ++ X ++ [a₂] ++ Y ++ [b₂] ++ Z).Nodup)
    (hrot : (partialDual M T).rot =
      ([a₁] ++ W ++ [b₁] ++ X ++ [a₂] ++ Y ++ [b₂] ++ Z).formPerm) :
    (partialDual M (symmDiff T {e, f})).rot =
      ([a₁] ++ W ++ [b₂] ++ Z ++ [a₂] ++ Y ++ [b₁] ++ X).formPerm := by
  have hrot' : edgeRevRestrict M T * M.rot =
      ([a₁] ++ W ++ [b₁] ++ X ++ [a₂] ++ Y ++ [b₂] ++ Z).formPerm := hrot
  subst ha₂; subst hb₂
  have hed : M.edgeOf a₁ ≠ M.edgeOf b₁ := by rw [ha₁, hb₁]; exact hef
  have hpair : edgeRevRestrict M {e, f} =
      Equiv.swap a₁ (M.edgeRev a₁) * Equiv.swap b₁ (M.edgeRev b₁) := by
    rw [← ha₁, ← hb₁]; exact edgeRevRestrict_pair M hed
  change edgeRevRestrict M (symmDiff T {e, f}) * M.rot = _
  rw [symmDiff_comm, ← edgeRevRestrict_mul_edgeRevRestrict, mul_assoc, hrot', hpair]
  exact walkNewTree_formPerm a₁ (M.edgeRev a₁) b₁ (M.edgeRev b₁) W X Y Z hnodup

private lemma zpow_mem_pair_of_swap {D : Type*} {σ : Equiv.Perm D} {a b : D}
    (hab : σ a = b) (hba : σ b = a) (k : ℤ) :
    (σ ^ k) a = a ∨ (σ ^ k) a = b := by
  induction k using Int.induction_on with
  | zero => exact Or.inl rfl
  | succ k ih =>
    rw [add_comm (k : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply]
    rcases ih with h | h
    · rw [h]; exact Or.inr hab
    · rw [h]; exact Or.inl hba
  | pred k ih =>
    rw [sub_eq_add_neg, add_comm (-k : ℤ) (-1), zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
    have hia : σ⁻¹ a = b := by rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]; exact hba.symm
    have hib : σ⁻¹ b = a := by rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]; exact hab.symm
    rcases ih with h | h
    · rw [h]; exact Or.inr hia
    · rw [h]; exact Or.inl hib

private lemma zpow_mem_triple_of_cycle {D : Type*} {σ : Equiv.Perm D} {a b c : D}
    (hab : σ a = b) (hbc : σ b = c) (hca : σ c = a) (k : ℤ) :
    (σ ^ k) a = a ∨ (σ ^ k) a = b ∨ (σ ^ k) a = c := by
  induction k using Int.induction_on with
  | zero => exact Or.inl rfl
  | succ k ih =>
    rw [add_comm (k : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply]
    rcases ih with h | h | h
    · rw [h]; exact Or.inr (Or.inl hab)
    · rw [h]; exact Or.inr (Or.inr hbc)
    · rw [h]; exact Or.inl hca
  | pred k ih =>
    rw [sub_eq_add_neg, add_comm (-k : ℤ) (-1), zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
    have hia : σ⁻¹ a = c := by rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]; exact hca.symm
    have hib : σ⁻¹ b = a := by rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]; exact hab.symm
    have hic : σ⁻¹ c = b := by rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]; exact hbc.symm
    rcases ih with h | h | h
    · rw [h]; exact Or.inr (Or.inr hia)
    · rw [h]; exact Or.inl hib
    · rw [h]; exact Or.inr (Or.inl hic)

/-- Multiplying a cyclic dart permutation `τ` by `edgeRevRestrict M {e, f}` preserves cyclicity
whenever `e` and `f` are interlaced in `τ`. -/
theorem isCyclicPerm_edgeRevRestrict_pair_mul_of_areInterlacedIn
    {M : PaperLib.RibbonGraph.{u}} {τ : Equiv.Perm M.D}
    (hτ : IsCyclicPerm τ) {e f : M.Edge} (hinter : AreInterlacedIn M τ e f) :
    IsCyclicPerm (edgeRevRestrict M {e, f} * τ) := by
  rw [areInterlacedIn_def] at hinter
  rcases hinter with ⟨hef, d₁, d₂, hd₁, hd₂, p1, p2, p3, p4⟩
  let a₁ := d₁; let a₂ := M.edgeRev d₁; let b₁ := d₂; let b₂ := M.edgeRev d₂
  have : Nonempty M.D := ⟨a₁⟩
  have ha_ne : a₁ ≠ a₂ := (M.edgeRev_ne a₁).symm
  have hb_ne : b₁ ≠ b₂ := (M.edgeRev_ne b₁).symm
  have hne1 : a₁ ≠ b₁ := fun h ↦ hef (hd₁.symm.trans ((congrArg M.edgeOf h).trans hd₂))
  have hne2 : a₁ ≠ b₂ := fun h ↦
    hef (hd₁.symm.trans ((congrArg M.edgeOf h).trans ((M.edgeOf_edgeRev b₁).trans hd₂)))
  have hne4 : a₂ ≠ b₂ := fun h ↦ hef (hd₁.symm.trans
    ((M.edgeOf_edgeRev a₁).symm.trans ((congrArg M.edgeOf h).trans
      ((M.edgeOf_edgeRev b₁).trans hd₂))))
  have hpair : edgeRevRestrict M {e, f} = Equiv.swap a₁ a₂ * Equiv.swap b₁ b₂ := by
    rw [← hd₁, ← hd₂]; exact edgeRevRestrict_pair M (by rw [hd₁, hd₂]; exact hef)
  rw [hpair, mul_assoc]
  let σ := Equiv.swap b₁ b₂ * τ
  have hσ_orb : TauCeti.orbitCount σ = 2 := by
    rw [TauCeti.orbitCount_swap_mul_of_sameCycle hb_ne (isCyclicPerm_iff.mp hτ b₁ b₂),
      isCyclicPerm_iff_orbitCount_eq_one.mp hτ]
  have hnot_sc : ¬ σ.SameCycle a₁ a₂ := by
    let S : Set M.D := {a₁, a₂, b₁, b₂}
    have hg : ∀ d : M.D, d ∉ S → Equiv.swap b₁ b₂ d = d := fun d hd ↦
      Equiv.swap_apply_of_ne_of_ne (fun h ↦ hd (Or.inr (Or.inr (Or.inl h))))
        (fun h ↦ hd (Or.inr (Or.inr (Or.inr h))))
    have hfr := firstReturn_mul_of_eqOn_compl (Equiv.swap b₁ b₂) τ hg
    let pa₁ : {d : M.D // d ∈ S} := ⟨a₁, Or.inl rfl⟩
    let pa₂ : {d : M.D // d ∈ S} := ⟨a₂, Or.inr (Or.inl rfl)⟩
    let pb₂ : {d : M.D // d ∈ S} := ⟨b₂, Or.inr (Or.inr (Or.inr rfl))⟩
    have hstep1 : firstReturn σ S pa₁ = pb₂ := by
      rw [hfr, Equiv.Perm.mul_apply]; apply Subtype.ext
      change Equiv.swap b₁ b₂ (firstReturn τ S pa₁).1 = b₂
      rw [congrArg Subtype.val p1, Equiv.swap_apply_left]
    have hstep2 : firstReturn σ S pb₂ = pa₁ := by
      rw [hfr, Equiv.Perm.mul_apply]; apply Subtype.ext
      change Equiv.swap b₁ b₂ (firstReturn τ S pb₂).1 = a₁
      rw [congrArg Subtype.val p4, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    intro hsc
    obtain ⟨k, hk⟩ := (sameCycle_firstReturn_iff (x := pa₁) (y := pa₂)).mpr hsc
    rcases zpow_mem_pair_of_swap hstep1 hstep2 k with h | h
    · exact ha_ne (congrArg Subtype.val (h.symm.trans hk))
    · exact hne4.symm (congrArg Subtype.val (h.symm.trans hk))
  rw [isCyclicPerm_iff_orbitCount_eq_one]
  change TauCeti.orbitCount (Equiv.swap a₁ a₂ * σ) = 1
  have hm := TauCeti.orbitCount_swap_mul_add_one_of_not_sameCycle hnot_sc
  omega

private lemma fin4_cases (x : Fin 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  fin_cases x <;> simp

private lemma not_pair_of_isCyclicPerm_fin4 {π : Equiv.Perm (Fin 4)} (hπ : IsCyclicPerm π)
    {a b : Fin 4} (hab : π a = b) (hba : π b = a) : False := by
  have hex : ∃ z : Fin 4, z ≠ a ∧ z ≠ b := by
    fin_cases a <;> fin_cases b <;> decide
  obtain ⟨z, hza, hzb⟩ := hex
  obtain ⟨k, hk⟩ := isCyclicPerm_iff.mp hπ a z
  rcases zpow_mem_pair_of_swap hab hba k with h | h
  · exact hza (hk.symm.trans h)
  · exact hzb (hk.symm.trans h)

private lemma not_triple_of_isCyclicPerm_fin4 {π : Equiv.Perm (Fin 4)} (hπ : IsCyclicPerm π)
    {a b c : Fin 4} (hab : π a = b) (hbc : π b = c) (hca : π c = a) : False := by
  have hex : ∃ z : Fin 4, z ≠ a ∧ z ≠ b ∧ z ≠ c := by
    fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
  obtain ⟨z, hza, hzb, hzc⟩ := hex
  obtain ⟨k, hk⟩ := isCyclicPerm_iff.mp hπ a z
  rcases zpow_mem_triple_of_cycle hab hbc hca k with h | h | h
  · exact hza (hk.symm.trans h)
  · exact hzb (hk.symm.trans h)
  · exact hzc (hk.symm.trans h)

private lemma isCyclicPerm_fin4_pair_interlaced {π : Equiv.Perm (Fin 4)} (hπ : IsCyclicPerm π)
    (hρ : IsCyclicPerm ((Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3) * π)) :
    (π 0 = 2 ∧ π 2 = 1 ∧ π 1 = 3 ∧ π 3 = 0) ∨
      (π 0 = 3 ∧ π 3 = 1 ∧ π 1 = 2 ∧ π 2 = 0) := by
  let g : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
  let ρ : Equiv.Perm (Fin 4) := g * π
  have hfix (f : Equiv.Perm (Fin 4)) (hf : IsCyclicPerm f) (x : Fin 4) : f x ≠ x := fun h ↦ by
    have hex : ∃ z : Fin 4, x ≠ z := by fin_cases x <;> decide
    obtain ⟨z, hxz⟩ := hex
    exact hxz ((isCyclicPerm_iff.mp hf x z).eq_of_left h)
  have hρ_apply (x : Fin 4) : ρ x = g (π x) := rfl
  have hg0 : g 0 = 1 := by decide
  have hg1 : g 1 = 0 := by decide
  have hg2 : g 2 = 3 := by decide
  have hg3 : g 3 = 2 := by decide
  rcases fin4_cases (π 0) with h0 | h0 | h0 | h0
  · exact absurd h0 (hfix π hπ 0)
  · exact absurd (by simp [hρ_apply, h0, hg1] : ρ 0 = 0) (hfix ρ hρ 0)
  · left
    rcases fin4_cases (π 2) with h2 | h2 | h2 | h2
    · exact False.elim (not_pair_of_isCyclicPerm_fin4 hπ h0 h2)
    · refine ⟨h0, h2, ?_⟩
      rcases fin4_cases (π 1) with h1 | h1 | h1 | h1
      · exact False.elim (not_triple_of_isCyclicPerm_fin4 hπ h0 h2 h1)
      · exact absurd h1 (hfix π hπ 1)
      · exact absurd (π.injective (h0.trans h1.symm)) (by decide)
      · refine ⟨h1, ?_⟩
        rcases fin4_cases (π 3) with h3 | h3 | h3 | h3
        · exact h3
        · exact absurd (π.injective (h2.trans h3.symm)) (by decide)
        · exact absurd (π.injective (h0.trans h3.symm)) (by decide)
        · exact absurd h3 (hfix π hπ 3)
    · exact absurd h2 (hfix π hπ 2)
    · have h3 : π 3 = 1 := by
        rcases fin4_cases (π 3) with h3 | h3 | h3 | h3
        · exact False.elim (not_triple_of_isCyclicPerm_fin4 hπ h0 h2 h3)
        · exact h3
        · exact absurd (π.injective (h0.trans h3.symm)) (by decide)
        · exact absurd h3 (hfix π hπ 3)
      have hρ0 : ρ 0 = 3 := by simp [hρ_apply, h0, hg2]
      have hρ3 : ρ 3 = 0 := by simp [hρ_apply, h3, hg1]
      exact False.elim (not_pair_of_isCyclicPerm_fin4 hρ hρ0 hρ3)
  · right
    rcases fin4_cases (π 3) with h3 | h3 | h3 | h3
    · exact False.elim (not_pair_of_isCyclicPerm_fin4 hπ h0 h3)
    · refine ⟨h0, h3, ?_⟩
      rcases fin4_cases (π 1) with h1 | h1 | h1 | h1
      · exact False.elim (not_triple_of_isCyclicPerm_fin4 hπ h0 h3 h1)
      · exact absurd h1 (hfix π hπ 1)
      · refine ⟨h1, ?_⟩
        rcases fin4_cases (π 2) with h2 | h2 | h2 | h2
        · exact h2
        · exact absurd (π.injective (h3.trans h2.symm)) (by decide)
        · exact absurd h2 (hfix π hπ 2)
        · exact absurd (π.injective (h0.trans h2.symm)) (by decide)
      · exact absurd (π.injective (h0.trans h1.symm)) (by decide)
    · have h2 : π 2 = 1 := by
        rcases fin4_cases (π 2) with h2 | h2 | h2 | h2
        · exact False.elim (not_triple_of_isCyclicPerm_fin4 hπ h0 h3 h2)
        · exact h2
        · exact absurd h2 (hfix π hπ 2)
        · exact absurd (π.injective (h0.trans h2.symm)) (by decide)
      have hρ0 : ρ 0 = 2 := by simp [hρ_apply, h0, hg3]
      have hρ2 : ρ 2 = 0 := by simp [hρ_apply, h2, hg1]
      exact False.elim (not_pair_of_isCyclicPerm_fin4 hρ hρ0 hρ2)
    · exact absurd h3 (hfix π hπ 3)

/-- **Two-edge spanning quasi-tree criterion (`\label{lem:easyobsinterlace}`).** For a spanning
quasi-tree `T` of a combinatorial map `M`, `symmDiff T {e, f}` is a spanning quasi-tree of `M` if
and only if `e` and `f` are interlaced in `(partialDual M T).rot`. -/
theorem isSpanningQuasiTree_symmDiff_pair_iff {M : PaperLib.RibbonGraph.{u}} {T : Finset M.Edge}
    (hT : IsSpanningQuasiTree M T) (e f : M.Edge) :
    IsSpanningQuasiTree M (symmDiff T {e, f}) ↔ AreInterlacedIn M (partialDual M T).rot e f := by
  let τ : Equiv.Perm M.D := (partialDual M T).rot
  change IsSpanningQuasiTree M (symmDiff T {e, f}) ↔ AreInterlacedIn M τ e f
  by_cases hef : e = f
  · subst hef
    have hpair : ({e, e} : Finset M.Edge) = {e} := Finset.pair_eq_singleton e
    refine ⟨fun h' ↦ False.elim ?_,
      fun hinter ↦ absurd rfl ((areInterlacedIn_def M τ e e).mp hinter).1⟩
    have heven := even_card_symmDiff_of_isSpanningQuasiTree hT h'
    rw [hpair, symmDiff_symmDiff_cancel_left, Finset.card_singleton] at heven
    exact Nat.not_even_one heven
  · have hτ : IsCyclicPerm τ := (isSpanningQuasiTree_iff_isCyclicPerm M T).mp hT
    have hrot_symm :
        edgeRevRestrict M (symmDiff T {e, f}) * M.rot = edgeRevRestrict M {e, f} * τ := by
      change edgeRevRestrict M (symmDiff T {e, f}) * M.rot =
        edgeRevRestrict M {e, f} * (edgeRevRestrict M T * M.rot)
      rw [symmDiff_comm, ← edgeRevRestrict_mul_edgeRevRestrict, mul_assoc]
    constructor
    · intro h'
      have hρ : IsCyclicPerm (edgeRevRestrict M {e, f} * τ) := by
        rw [← hrot_symm]; exact (isSpanningQuasiTree_iff_isCyclicPerm M _).mp h'
      obtain ⟨a₁, hd₁⟩ := M.edgeOf_surjective e
      obtain ⟨b₁, hd₂⟩ := M.edgeOf_surjective f
      set a₂ := M.edgeRev a₁
      set b₂ := M.edgeRev b₁
      have ha_ne : a₁ ≠ a₂ := (M.edgeRev_ne a₁).symm
      have hb_ne : b₁ ≠ b₂ := (M.edgeRev_ne b₁).symm
      have hne1 : a₁ ≠ b₁ := fun h ↦ hef (hd₁.symm.trans ((congrArg M.edgeOf h).trans hd₂))
      have hne2 : a₁ ≠ b₂ := fun h ↦
        hef (hd₁.symm.trans ((congrArg M.edgeOf h).trans ((M.edgeOf_edgeRev b₁).trans hd₂)))
      have hne3 : a₂ ≠ b₁ := fun h ↦
        hef (hd₁.symm.trans ((M.edgeOf_edgeRev a₁).symm.trans ((congrArg M.edgeOf h).trans hd₂)))
      have hne4 : a₂ ≠ b₂ := fun h ↦ hef (hd₁.symm.trans
        ((M.edgeOf_edgeRev a₁).symm.trans
          ((congrArg M.edgeOf h).trans ((M.edgeOf_edgeRev b₁).trans hd₂))))
      let S : Set M.D := {a₁, a₂, b₁, b₂}
      let eφ : {d : M.D // d ∈ S} ≃ Fin 4 :=
        { toFun := fun x ↦
            if x.1 = a₁ then 0 else if x.1 = a₂ then 1 else if x.1 = b₁ then 2 else 3
          invFun := fun
            | 0 => ⟨a₁, Or.inl rfl⟩
            | 1 => ⟨a₂, Or.inr (Or.inl rfl)⟩
            | 2 => ⟨b₁, Or.inr (Or.inr (Or.inl rfl))⟩
            | 3 => ⟨b₂, Or.inr (Or.inr (Or.inr rfl))⟩
          left_inv := fun ⟨d, hd⟩ ↦ by
            rcases hd with rfl | rfl | rfl | rfl <;>
              simp [ha_ne.symm, hne1.symm, hne2.symm, hne3.symm, hne4.symm, hb_ne.symm]
          right_inv := fun i ↦ by
            fin_cases i <;>
              simp [ha_ne.symm, hne1.symm, hne2.symm, hne3.symm, hne4.symm, hb_ne.symm] }
      have heφ0 : eφ ⟨a₁, Or.inl rfl⟩ = 0 := by simp [eφ]
      have heφ1 : eφ ⟨a₂, Or.inr (Or.inl rfl)⟩ = 1 := by simp [eφ, ha_ne.symm]
      have heφ2 : eφ ⟨b₁, Or.inr (Or.inr (Or.inl rfl))⟩ = 2 := by
        simp [eφ, hne1.symm, hne3.symm]
      have heφ3 : eφ ⟨b₂, Or.inr (Or.inr (Or.inr rfl))⟩ = 3 := by
        simp [eφ, hne2.symm, hne4.symm, hb_ne.symm]
      let π : Equiv.Perm (Fin 4) := eφ.permCongr (firstReturn τ S)
      have hπ_cyc : IsCyclicPerm π := (isCyclicPerm_permCongr eφ).mpr (hτ.firstReturn S)
      have hpair : edgeRevRestrict M {e, f} = Equiv.swap a₁ a₂ * Equiv.swap b₁ b₂ := by
        rw [← hd₁, ← hd₂]; exact edgeRevRestrict_pair M (by rw [hd₁, hd₂]; exact hef)
      have hgS : ∀ d : M.D, d ∉ S → edgeRevRestrict M {e, f} d = d := fun d hd ↦ by
        rw [hpair, Equiv.Perm.mul_apply,
          Equiv.swap_apply_of_ne_of_ne (fun h ↦ hd (Or.inr (Or.inr (Or.inl h))))
            (fun h ↦ hd (Or.inr (Or.inr (Or.inr h)))),
          Equiv.swap_apply_of_ne_of_ne (fun h ↦ hd (Or.inl h))
            (fun h ↦ hd (Or.inr (Or.inl h)))]
      have hfr := firstReturn_mul_of_eqOn_compl (edgeRevRestrict M {e, f}) τ hgS
      let gS := (edgeRevRestrict M {e, f}).subtypePerm (mem_iff_mem_of_eqOn_compl _ hgS)
      have heφ_gS : eφ.permCongr gS = Equiv.swap 0 1 * Equiv.swap 2 3 := by
        ext i
        fin_cases i
        · change (eφ ⟨edgeRevRestrict M {e, f} a₁, _⟩ : ℕ) = 1
          simp [hpair, eφ, ha_ne.symm, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        · change (eφ ⟨edgeRevRestrict M {e, f} a₂, _⟩ : ℕ) = 0
          simp [hpair, eφ, Equiv.swap_apply_of_ne_of_ne hne3 hne4]
        · change (eφ ⟨edgeRevRestrict M {e, f} b₁, _⟩ : ℕ) = 3
          simp [hpair, eφ, hne2.symm, hne4.symm, hb_ne.symm,
            Equiv.swap_apply_of_ne_of_ne hne2.symm hne4.symm]
        · change (eφ ⟨edgeRevRestrict M {e, f} b₂, _⟩ : ℕ) = 2
          simp [hpair, eφ, hne1.symm, hne3.symm,
            Equiv.swap_apply_of_ne_of_ne hne1.symm hne3.symm]
      have hρ_cyc : IsCyclicPerm ((Equiv.swap 0 1 * Equiv.swap 2 3) * π) := by
        have hmul : (Equiv.swap 0 1 * Equiv.swap 2 3) * π =
            eφ.permCongr (gS * firstReturn τ S) := by
          rw [← heφ_gS]; ext x; simp [π, Equiv.permCongr_apply]
        rw [hmul, isCyclicPerm_permCongr, ← hfr]
        exact hρ.firstReturn S
      have hconj (x y : {d : M.D // d ∈ S}) :
          π (eφ x) = eφ y ↔ firstReturn τ S x = y := by
        simp [π, Equiv.permCongr_apply]
      rw [areInterlacedIn_def]
      rcases isCyclicPerm_fin4_pair_interlaced hπ_cyc hρ_cyc with
        ⟨p0, p2, p1, p3⟩ | ⟨p0, p3, p1, p2⟩
      · refine ⟨hef, a₁, b₁, hd₁, hd₂, ?_⟩
        rw [← heφ0, ← heφ2] at p0; rw [← heφ2, ← heφ1] at p2
        rw [← heφ1, ← heφ3] at p1; rw [← heφ3, ← heφ0] at p3
        exact ⟨(hconj _ _).mp p0, (hconj _ _).mp p2, (hconj _ _).mp p1, (hconj _ _).mp p3⟩
      · have hrev_b2 : M.edgeRev b₂ = b₁ := M.edgeRev_apply_apply b₁
        let S' : Set M.D := {a₁, M.edgeRev a₁, b₂, M.edgeRev b₂}
        have hSS' : S = S' := by
          dsimp only [S, S', a₂]
          rw [hrev_b2]
          ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        have hfn (x : M.D) (hx : x ∈ S) (hx' : x ∈ S') :
            (firstReturn τ S' ⟨x, hx'⟩).1 = (firstReturn τ S ⟨x, hx⟩).1 :=
          firstReturn_apply_eq_of_eq τ hSS' hx hx'
        rw [← heφ0, ← heφ3] at p0; rw [← heφ3, ← heφ1] at p3
        rw [← heφ1, ← heφ2] at p1; rw [← heφ2, ← heφ0] at p2
        have q0 : (firstReturn τ S ⟨a₁, Or.inl rfl⟩).1 = b₂ :=
          congrArg Subtype.val ((hconj _ _).mp p0)
        have q3 : (firstReturn τ S ⟨b₂, Or.inr (Or.inr (Or.inr rfl))⟩).1 = M.edgeRev a₁ :=
          congrArg Subtype.val ((hconj _ _).mp p3)
        have q1 : (firstReturn τ S ⟨a₂, Or.inr (Or.inl rfl)⟩).1 = b₁ :=
          congrArg Subtype.val ((hconj _ _).mp p1)
        have q2 : (firstReturn τ S ⟨b₁, Or.inr (Or.inr (Or.inl rfl))⟩).1 = a₁ :=
          congrArg Subtype.val ((hconj _ _).mp p2)
        refine ⟨hef, a₁, b₂, hd₁, (M.edgeOf_edgeRev b₁).trans hd₂, ?_⟩
        simp only [Subtype.ext_iff]
        refine ⟨(hfn a₁ (Or.inl rfl) (Or.inl rfl)).trans q0,
          (hfn b₂ (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inl rfl)))).trans q3,
          (hfn a₂ (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))).trans (q1.trans hrev_b2.symm), ?_⟩
        have hb₁S' : b₁ ∈ S' := by rw [← hrev_b2]; exact Or.inr (Or.inr (Or.inr rfl))
        have hsub : (⟨M.edgeRev b₂, Or.inr (Or.inr (Or.inr rfl))⟩ : {d : M.D // d ∈ S'}) =
            ⟨b₁, hb₁S'⟩ := Subtype.ext hrev_b2
        rw [hsub]
        exact (hfn b₁ (Or.inr (Or.inr (Or.inl rfl))) hb₁S').trans q2
    · intro hinter
      rw [isSpanningQuasiTree_iff_isCyclicPerm, hrot_symm]
      exact isCyclicPerm_edgeRevRestrict_pair_mul_of_areInterlacedIn hτ hinter

/-! ### 2. Bouquet two-edge pivot lemma (`\label{lem:pivots}`) -/

private def spliceIdx (i₁ i₂ i₃ N i : ℕ) : ℕ :=
  if i < i₁ then i
  else if i < i₂ then i + N - i₂
  else if i < i₃ then i₁ + N - i₃ + (i - i₂)
  else i₁ + (i - i₃)

private def unspliceIdx (i₁ i₂ i₃ N k : ℕ) : ℕ :=
  if k < i₁ then k
  else if k < i₁ + N - i₃ then i₃ + (k - i₁)
  else if k < i₁ + N - i₂ then i₂ + (k - (i₁ + N - i₃))
  else i₁ + (k - (i₁ + N - i₂))

private lemma spliceIdx_lt_and_leftInv {i₁ i₂ i₃ N i : ℕ}
    (h1 : 0 < i₁) (h2 : i₁ < i₂) (h3 : i₂ < i₃) (hN : i₃ < N) (hi : i < N) :
    spliceIdx i₁ i₂ i₃ N i < N ∧
      unspliceIdx i₁ i₂ i₃ N (spliceIdx i₁ i₂ i₃ N i) = i := by
  dsimp only [spliceIdx, unspliceIdx]
  split_ifs <;> omega

private lemma unspliceIdx_lt {i₁ i₂ i₃ N k : ℕ}
    (h1 : 0 < i₁) (_h2 : i₁ < i₂) (h3 : i₂ < i₃) (hN : i₃ < N) (hk : k < N) :
    unspliceIdx i₁ i₂ i₃ N k < N := by
  dsimp only [unspliceIdx]
  split_ifs <;> omega

private def arcMemNat (a b x : ℕ) : Prop :=
  if a < b then a < x ∧ x < b else a < x ∨ x < b

private instance instDecidableArcMemNat (a b x : ℕ) : Decidable (arcMemNat a b x) := by
  unfold arcMemNat; infer_instance

private lemma mem_dartInterval_iff_arcMemNat {M : PaperLib.RibbonGraph.{u}} (ω : MapOrientation M)
    {τ : Equiv.Perm M.D} (hτ : IsCyclicPerm τ) (x₀ : M.D) (g : M.Edge) {d : M.D}
    (hdh : d ≠ ω.head g) (hdt : d ≠ ω.tail g) :
    d ∈ dartInterval M ω τ g ↔
      arcMemNat (cyclicIdx hτ x₀ (ω.head g)) (cyclicIdx hτ x₀ (ω.tail g))
        (cyclicIdx hτ x₀ d) := by
  let N := Fintype.card M.D
  have hper := minimalPeriod_eq_card_of_isCyclicPerm hτ x₀
  have hpowN : (τ ^ N) x₀ = x₀ := by
    have hp := Function.iterate_minimalPeriod (f := τ) (x := x₀)
    rwa [hper, ← Equiv.Perm.coe_pow] at hp
  set a := cyclicIdx hτ x₀ (ω.head g)
  set b := cyclicIdx hτ x₀ (ω.tail g)
  set x := cyclicIdx hτ x₀ d
  have ha : a < N ∧ (τ ^ a) x₀ = ω.head g := cyclicIdx_spec hτ x₀ (ω.head g)
  have hb : b < N ∧ (τ ^ b) x₀ = ω.tail g := cyclicIdx_spec hτ x₀ (ω.tail g)
  have hx : x < N ∧ (τ ^ x) x₀ = d := cyclicIdx_spec hτ x₀ d
  have hab : a ≠ b := fun h ↦ ω.head_ne_tail g (ha.2.symm.trans (by rw [h]; exact hb.2))
  have hxa : x ≠ a := fun h ↦ hdh (hx.2.symm.trans (by rw [h]; exact ha.2))
  have hxb : x ≠ b := fun h ↦ hdt (hx.2.symm.trans (by rw [h]; exact hb.2))
  have hshift (c : ℕ) (hc : c < N) (z : M.D) (hz : (τ ^ c) x₀ = z) :
      cyclicIdx hτ (ω.head g) z = if a ≤ c then c - a else N - a + c := by
    split_ifs with hac
    · refine (cyclic_pos_pow_eq_iff hτ (ω.head g)
        (cyclicIdx_spec hτ (ω.head g) z).1 (by omega)).mp ?_
      rw [(cyclicIdx_spec hτ (ω.head g) z).2, ← ha.2, ← Equiv.Perm.mul_apply, ← pow_add,
        Nat.sub_add_cancel hac, hz]
    · refine (cyclic_pos_pow_eq_iff hτ (ω.head g)
        (cyclicIdx_spec hτ (ω.head g) z).1 (by omega)).mp ?_
      rw [(cyclicIdx_spec hτ (ω.head g) z).2, ← ha.2, ← Equiv.Perm.mul_apply, ← pow_add,
        show N - a + c + a = c + N by omega, pow_add, Equiv.Perm.mul_apply, hpowN, hz]
  rw [mem_dartInterval_iff_cyclicIdx ω hτ g d, headToTailSteps_eq_cyclicIdx ω hτ g,
    hshift x hx.1 d hx.2, hshift b hb.1 (ω.tail g) hb.2]
  dsimp only [arcMemNat]
  split_ifs <;> omega

private def regOfIdx (i₁ i₂ i₃ u : ℕ) : Fin 4 :=
  if u < i₁ then 0 else if u < i₂ then 1 else if u < i₃ then 2 else 3

private def ltByReg (ru rv : Fin 4) (luv : Bool) : Bool :=
  decide (ru < rv) || (decide (ru = rv) && luv)

private def regionArcBool (ra rb rx : Fin 4) (lab lax lxb : Bool) : Bool :=
  if ltByReg ra rb lab then ltByReg ra rx lax && ltByReg rx rb lxb
  else ltByReg ra rx lax || ltByReg rx rb lxb

private def swapReg13 : Fin 4 → Fin 4
  | 0 => 0
  | 1 => 3
  | 2 => 2
  | 3 => 1

private lemma regionArc_pivot_identity (ra rb rx ry : Fin 4) (lab lax lxb lay lyb : Bool) :
    let b2z := fun b : Bool ↦ if b then (1 : ℤ) else 0
    let A_gh := b2z (regionArcBool ra rb rx lab lax lxb) -
      b2z (regionArcBool ra rb ry lab lay lyb)
    let Ap_gh := b2z (regionArcBool (swapReg13 ra) (swapReg13 rb) (swapReg13 rx) lab lax lxb) -
      b2z (regionArcBool (swapReg13 ra) (swapReg13 rb) (swapReg13 ry) lab lay lyb)
    let A_eg := b2z (decide (ra = 0 ∨ ra = 1)) - b2z (decide (rb = 0 ∨ rb = 1))
    let A_fg := b2z (decide (ra = 1 ∨ ra = 2)) - b2z (decide (rb = 1 ∨ rb = 2))
    let A_eh := b2z (decide (rx = 0 ∨ rx = 1)) - b2z (decide (ry = 0 ∨ ry = 1))
    let A_fh := b2z (decide (rx = 1 ∨ rx = 2)) - b2z (decide (ry = 1 ∨ ry = 2))
    Ap_gh = A_gh + (A_fg * A_eh - A_eg * A_fh) := by
  revert ra rb rx ry lab lax lxb lay lyb
  decide

private lemma lt_iff_ltByReg {i₁ i₂ i₃ u v : ℕ}
    (_hu : u ≠ 0 ∧ u ≠ i₁ ∧ u ≠ i₂ ∧ u ≠ i₃)
    (_hv : v ≠ 0 ∧ v ≠ i₁ ∧ v ≠ i₂ ∧ v ≠ i₃) :
    (u < v ↔ ltByReg (regOfIdx i₁ i₂ i₃ u) (regOfIdx i₁ i₂ i₃ v) (decide (u < v)) = true) := by
  dsimp only [regOfIdx, ltByReg]
  split_ifs <;> simp_all <;> omega

private lemma spliceIdx_lt_iff_ltByReg {i₁ i₂ i₃ N u v : ℕ}
    (h1 : 0 < i₁) (_h2 : i₁ < i₂) (h3 : i₂ < i₃) (hN : i₃ < N)
    (huN : u < N) (hvN : v < N)
    (_hu : u ≠ 0 ∧ u ≠ i₁ ∧ u ≠ i₂ ∧ u ≠ i₃)
    (_hv : v ≠ 0 ∧ v ≠ i₁ ∧ v ≠ i₂ ∧ v ≠ i₃) :
    (spliceIdx i₁ i₂ i₃ N u < spliceIdx i₁ i₂ i₃ N v ↔
      ltByReg (swapReg13 (regOfIdx i₁ i₂ i₃ u)) (swapReg13 (regOfIdx i₁ i₂ i₃ v))
        (decide (u < v)) = true) := by
  dsimp only [spliceIdx, regOfIdx, swapReg13, ltByReg]
  split_ifs <;> simp_all <;> omega

private lemma row_e_arc_nat {i₁ i₂ i₃ N u : ℕ}
    (h1 : 0 < i₁) (h2 : i₁ < i₂) (h3 : i₂ < i₃) (hN : i₃ < N)
    (hu : u < N ∧ u ≠ 0 ∧ u ≠ i₁ ∧ u ≠ i₂ ∧ u ≠ i₃) :
    (if arcMemNat 0 (i₁ + N - i₃) (spliceIdx i₁ i₂ i₃ N u) then (1 : ℤ) else 0) =
      1 - (if arcMemNat i₁ i₃ u then 1 else 0) := by
  dsimp only [arcMemNat, spliceIdx]
  split_ifs <;> omega

private lemma row_f_arc_nat {i₁ i₂ i₃ N u : ℕ}
    (h1 : 0 < i₁) (h2 : i₁ < i₂) (h3 : i₂ < i₃) (hN : i₃ < N)
    (hu : u < N ∧ u ≠ 0 ∧ u ≠ i₁ ∧ u ≠ i₂ ∧ u ≠ i₃) :
    (if arcMemNat (i₁ + N - i₂) i₁ (spliceIdx i₁ i₂ i₃ N u) then (1 : ℤ) else 0) =
      (if arcMemNat 0 i₂ u then 1 else 0) := by
  dsimp only [arcMemNat, spliceIdx]
  split_ifs <;> omega

private lemma arc_τ_nat (i₁ i₂ i₃ u v w : ℕ)
    (hu : u ≠ 0 ∧ u ≠ i₁ ∧ u ≠ i₂ ∧ u ≠ i₃)
    (hv : v ≠ 0 ∧ v ≠ i₁ ∧ v ≠ i₂ ∧ v ≠ i₃)
    (hw : w ≠ 0 ∧ w ≠ i₁ ∧ w ≠ i₂ ∧ w ≠ i₃) :
    (if arcMemNat u v w then (1 : ℤ) else 0) =
      if regionArcBool (regOfIdx i₁ i₂ i₃ u) (regOfIdx i₁ i₂ i₃ v) (regOfIdx i₁ i₂ i₃ w)
        (decide (u < v)) (decide (u < w)) (decide (w < v)) then 1 else 0 := by
  refine if_congr ?_ rfl rfl
  dsimp only [arcMemNat, regionArcBool]
  have huv := lt_iff_ltByReg (i₁ := i₁) (i₂ := i₂) (i₃ := i₃) hu hv
  have huw := lt_iff_ltByReg (i₁ := i₁) (i₂ := i₂) (i₃ := i₃) hu hw
  have hwv := lt_iff_ltByReg (i₁ := i₁) (i₂ := i₂) (i₃ := i₃) hw hv
  by_cases h : ltByReg (regOfIdx i₁ i₂ i₃ u) (regOfIdx i₁ i₂ i₃ v) (decide (u < v)) = true
  · rw [ite_eq_left (huv.mpr h), ite_eq_left h, Bool.and_eq_true]
    exact and_congr huw hwv
  · rw [ite_eq_right (mt huv.mp h), ite_eq_right h, Bool.or_eq_true]
    exact or_congr huw hwv

private lemma arc_τ'_nat {i₁ i₂ i₃ N : ℕ} (h1 : 0 < i₁) (h2 : i₁ < i₂) (h3 : i₂ < i₃)
    (hN : i₃ < N) (u v w : ℕ)
    (hu : u < N ∧ u ≠ 0 ∧ u ≠ i₁ ∧ u ≠ i₂ ∧ u ≠ i₃)
    (hv : v < N ∧ v ≠ 0 ∧ v ≠ i₁ ∧ v ≠ i₂ ∧ v ≠ i₃)
    (hw : w < N ∧ w ≠ 0 ∧ w ≠ i₁ ∧ w ≠ i₂ ∧ w ≠ i₃) :
    (if arcMemNat (spliceIdx i₁ i₂ i₃ N u) (spliceIdx i₁ i₂ i₃ N v)
        (spliceIdx i₁ i₂ i₃ N w) then (1 : ℤ) else 0) =
      if regionArcBool (swapReg13 (regOfIdx i₁ i₂ i₃ u)) (swapReg13 (regOfIdx i₁ i₂ i₃ v))
        (swapReg13 (regOfIdx i₁ i₂ i₃ w)) (decide (u < v)) (decide (u < w)) (decide (w < v))
      then 1 else 0 := by
  refine if_congr ?_ rfl rfl
  dsimp only [arcMemNat, regionArcBool]
  have huv := spliceIdx_lt_iff_ltByReg h1 h2 h3 hN hu.1 hv.1 hu.2 hv.2
  have huw := spliceIdx_lt_iff_ltByReg h1 h2 h3 hN hu.1 hw.1 hu.2 hw.2
  have hwv := spliceIdx_lt_iff_ltByReg h1 h2 h3 hN hw.1 hv.1 hw.2 hv.2
  by_cases h : ltByReg (swapReg13 (regOfIdx i₁ i₂ i₃ u))
      (swapReg13 (regOfIdx i₁ i₂ i₃ v)) (decide (u < v)) = true
  · rw [ite_eq_left (huv.mpr h), ite_eq_left h, Bool.and_eq_true]
    exact and_congr huw hwv
  · rw [ite_eq_right (mt huv.mp h), ite_eq_right h, Bool.or_eq_true]
    exact or_congr huw hwv

private lemma e_arc_nat {i₁ i₂ i₃ : ℕ} (_h1 : 0 < i₁) (_h2 : i₁ < i₂) (u : ℕ)
    (hu : u ≠ 0 ∧ u ≠ i₁ ∧ u ≠ i₂ ∧ u ≠ i₃) :
    (if arcMemNat 0 i₂ u then (1 : ℤ) else 0) =
      if decide (regOfIdx i₁ i₂ i₃ u = 0 ∨ regOfIdx i₁ i₂ i₃ u = 1) then 1 else 0 := by
  dsimp only [arcMemNat, regOfIdx]
  split_ifs <;> simp_all; omega

private lemma f_arc_nat {i₁ i₂ i₃ : ℕ} (_h1 : 0 < i₁) (_h2 : i₁ < i₂) (_h3 : i₂ < i₃) (u : ℕ)
    (hu : u ≠ 0 ∧ u ≠ i₁ ∧ u ≠ i₂ ∧ u ≠ i₃) :
    (if arcMemNat i₁ i₃ u then (1 : ℤ) else 0) =
      if decide (regOfIdx i₁ i₂ i₃ u = 1 ∨ regOfIdx i₁ i₂ i₃ u = 2) then 1 else 0 := by
  dsimp only [arcMemNat, regOfIdx]
  split_ifs <;> simp_all <;> omega

private lemma interlaceMatrix_pair_eq_skewPivot_of_eq_one {B : PaperLib.RibbonGraph.{u}}
    (hB : IsBouquet B) (ω : MapOrientation B) {e f : B.Edge}
    (h1 : bouquetInterlaceMatrix B ω e f = 1) :
    interlaceMatrix B ω {e, f} = skewPivot (bouquetInterlaceMatrix B ω) e f := by
  classical
  have hef : e ≠ f := fun h ↦ by subst h; simp at h1
  have hfe_ne : f ≠ e := hef.symm
  let τ : Equiv.Perm B.D := B.rot
  have hτ : IsCyclicPerm τ := (isBouquet_iff_isCyclicPerm_rot B).mp hB
  have hinter : AreInterlacedIn B τ e f := by
    rw [← areInterlacedEdges_def]
    exact (areInterlacedEdges_iff ω e f).mpr (by rw [h1]; decide)
  let τ' : Equiv.Perm B.D := edgeRevRestrict B {e, f} * τ
  have hτ' : IsCyclicPerm τ' := isCyclicPerm_edgeRevRestrict_pair_mul_of_areInterlacedIn hτ hinter
  have hne4 := fourDart_pairwise_ne ω hef
  have hef_diff := h1
  rw [bouquetInterlaceMatrix_apply, interlaceEntry_eq_dartInterval_diff ω hτ e f] at hef_diff
  have hfh_mem : ω.head f ∈ dartInterval B ω τ e := by
    by_contra h; split_ifs at hef_diff <;> omega
  have hft_not : ω.tail f ∉ dartInterval B ω τ e := by
    intro h; split_ifs at hef_diff; omega
  rw [mem_dartInterval_iff_cyclicIdx ω hτ e (ω.head f), headToTailSteps_eq_cyclicIdx ω hτ e]
    at hfh_mem
  rw [mem_dartInterval_iff_cyclicIdx ω hτ e (ω.tail f), headToTailSteps_eq_cyclicIdx ω hτ e]
    at hft_not
  set eh := ω.head e with heh_def
  set et := ω.tail e with het_def
  set fh := ω.head f with hfh_def
  set ft := ω.tail f with hft_def
  set N := Fintype.card B.D with hN_def
  have hper := minimalPeriod_eq_card_of_isCyclicPerm hτ eh
  have hpowN : (τ ^ N) eh = eh := by
    have hp := Function.iterate_minimalPeriod (f := τ) (x := eh)
    rwa [hper, ← Equiv.Perm.coe_pow] at hp
  set i₁ := cyclicIdx hτ eh fh
  set i₂ := cyclicIdx hτ eh et
  set i₃ := cyclicIdx hτ eh ft
  have hi₀ : cyclicIdx hτ eh eh = 0 := cyclicIdx_zero hτ eh
  have hi₁_spec : i₁ < N ∧ (τ ^ i₁) eh = fh := cyclicIdx_spec hτ eh fh
  have hi₂_spec : i₂ < N ∧ (τ ^ i₂) eh = et := cyclicIdx_spec hτ eh et
  have hi₃_spec : i₃ < N ∧ (τ ^ i₃) eh = ft := cyclicIdx_spec hτ eh ft
  have hi₁_pos : 0 < i₁ := hfh_mem.1
  have hi₁_lt_i₂ : i₁ < i₂ := hfh_mem.2
  have hi₃_pos : 0 < i₃ := Nat.pos_of_ne_zero fun h ↦ by
    have hp := hi₃_spec.2; rw [h, pow_zero, Equiv.Perm.one_apply] at hp
    exact hne4.2.2.1 hp
  have hi₂_ne_i₃ : i₂ ≠ i₃ := fun h ↦ by
    have hp := hi₂_spec.2; rw [h, hi₃_spec.2] at hp
    exact hne4.2.2.2.2.1 hp.symm
  have hi₂_lt_i₃ : i₂ < i₃ := by omega
  have hi₃_lt_N : i₃ < N := hi₃_spec.1
  have hpair : edgeRevRestrict B {e, f} = Equiv.swap eh et * Equiv.swap fh ft := by
    have hed : B.edgeOf eh ≠ B.edgeOf fh := by
      rw [heh_def, hfh_def, ω.edgeOf_head, ω.edgeOf_head]; exact hef
    have hp := edgeRevRestrict_pair B hed
    rwa [heh_def, hfh_def, ω.edgeOf_head, ω.edgeOf_head, MapOrientation.edgeRev_head,
      MapOrientation.edgeRev_head, ← heh_def, ← het_def, ← hfh_def, ← hft_def] at hp
  have hpow_unsplice : ∀ k : ℕ, k < N → (τ' ^ k) eh = (τ ^ unspliceIdx i₁ i₂ i₃ N k) eh := by
    intro k hk
    induction k with
    | zero =>
      have hu0 : unspliceIdx i₁ i₂ i₃ N 0 = 0 := by dsimp [unspliceIdx]; split_ifs; omega
      simp [hu0]
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih (Nat.lt_of_succ_lt hk)]
      set u := unspliceIdx i₁ i₂ i₃ N k with hu_def
      have hu_lt : u < N := unspliceIdx_lt hi₁_pos hi₁_lt_i₂ hi₂_lt_i₃ hi₃_lt_N
        (Nat.lt_of_succ_lt hk)
      change (edgeRevRestrict B {e, f} * τ) ((τ ^ u) eh) = _
      rw [Equiv.Perm.mul_apply, hpair]
      by_cases hc1 : k + 1 = i₁
      · have hu_eq : u = i₁ - 1 := by
          dsimp only [unspliceIdx] at hu_def; split_ifs at hu_def <;> omega
        have hu1 : unspliceIdx i₁ i₂ i₃ N (k + 1) = i₃ := by
          dsimp [unspliceIdx]; split_ifs <;> omega
        have hstep : τ ((τ ^ u) eh) = fh := by
          rw [← Equiv.Perm.mul_apply, ← pow_succ', show u + 1 = i₁ by omega, hi₁_spec.2]
        rw [hstep, hu1, hi₃_spec.2, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne hne4.2.2.1.symm hne4.2.2.2.2.1.symm]
      · by_cases hc2 : k + 1 = i₁ + N - i₃
        · have hu_eq : u = N - 1 := by
            dsimp only [unspliceIdx] at hu_def; split_ifs at hu_def <;> omega
          have hu1 : unspliceIdx i₁ i₂ i₃ N (k + 1) = i₂ := by
            dsimp [unspliceIdx]; split_ifs <;> omega
          have hstep : τ ((τ ^ u) eh) = eh := by
            rw [← Equiv.Perm.mul_apply, ← pow_succ', show u + 1 = N by omega, hpowN]
          rw [hstep, hu1, hi₂_spec.2, Equiv.Perm.mul_apply,
            Equiv.swap_apply_of_ne_of_ne hne4.2.1 hne4.2.2.1, Equiv.swap_apply_left]
        · by_cases hc3 : k + 1 = i₁ + N - i₂
          · have hu_eq : u = i₃ - 1 := by
              dsimp only [unspliceIdx] at hu_def; split_ifs at hu_def <;> omega
            have hu1 : unspliceIdx i₁ i₂ i₃ N (k + 1) = i₁ := by
              dsimp [unspliceIdx]; split_ifs <;> omega
            have hstep : τ ((τ ^ u) eh) = ft := by
              rw [← Equiv.Perm.mul_apply, ← pow_succ', show u + 1 = i₃ by omega, hi₃_spec.2]
            rw [hstep, hu1, hi₁_spec.2, Equiv.Perm.mul_apply, Equiv.swap_apply_right,
              Equiv.swap_apply_of_ne_of_ne hne4.2.1.symm hne4.2.2.2.1.symm]
          · have hne_u : unspliceIdx i₁ i₂ i₃ N (k + 1) = u + 1 ∧
                u + 1 < N ∧ u + 1 ≠ 0 ∧ u + 1 ≠ i₁ ∧ u + 1 ≠ i₂ ∧ u + 1 ≠ i₃ := by
              dsimp only [unspliceIdx] at hu_def ⊢
              split_ifs at hu_def ⊢ <;> omega
            have hstep : τ ((τ ^ u) eh) = (τ ^ (u + 1)) eh := by
              rw [← Equiv.Perm.mul_apply, ← pow_succ']
            rw [hstep, hne_u.1]
            set d := (τ ^ (u + 1)) eh
            have hd_idx : cyclicIdx hτ eh d = u + 1 := cyclicIdx_pow hτ eh hne_u.2.1
            have hdeh : d ≠ eh := fun h ↦ by rw [h, hi₀] at hd_idx; exact hne_u.2.2.1 hd_idx.symm
            have hdfh : d ≠ fh := fun h ↦ by rw [h] at hd_idx; exact hne_u.2.2.2.1 hd_idx.symm
            have hdet : d ≠ et := fun h ↦ by rw [h] at hd_idx; exact hne_u.2.2.2.2.1 hd_idx.symm
            have hdft : d ≠ ft := fun h ↦ by rw [h] at hd_idx; exact hne_u.2.2.2.2.2 hd_idx.symm
            rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hdfh hdft,
              Equiv.swap_apply_of_ne_of_ne hdeh hdet]
  have hidx' : ∀ d : B.D, cyclicIdx hτ' eh d = spliceIdx i₁ i₂ i₃ N (cyclicIdx hτ eh d) :=
    fun d ↦ by
      have hd := cyclicIdx_spec hτ eh d
      obtain ⟨hs_lt, hs_inv⟩ :=
        spliceIdx_lt_and_leftInv hi₁_pos hi₁_lt_i₂ hi₂_lt_i₃ hi₃_lt_N hd.1
      refine (cyclic_pos_pow_eq_iff hτ' eh (cyclicIdx_spec hτ' eh d).1 hs_lt).mp ?_
      rw [(cyclicIdx_spec hτ' eh d).2, hpow_unsplice _ hs_lt, hs_inv, hd.2]
  have hSkew := bouquetInterlaceMatrix_transpose B ω
  have hdiag := bouquetInterlaceMatrix_diag B ω
  have hSkew' := interlaceMatrix_transpose B ω {e, f}
  have hentry_τ (g h : B.Edge) (hgh : g ≠ h) :
      bouquetInterlaceMatrix B ω g h =
        (if arcMemNat (cyclicIdx hτ eh (ω.head g)) (cyclicIdx hτ eh (ω.tail g))
            (cyclicIdx hτ eh (ω.head h)) then 1 else 0) -
          (if arcMemNat (cyclicIdx hτ eh (ω.head g)) (cyclicIdx hτ eh (ω.tail g))
              (cyclicIdx hτ eh (ω.tail h)) then 1 else 0) := by
    have h4 := fourDart_pairwise_ne ω hgh
    rw [bouquetInterlaceMatrix_apply, interlaceEntry_eq_dartInterval_diff ω hτ g h,
      if_congr (mem_dartInterval_iff_arcMemNat ω hτ eh g h4.2.1.symm h4.2.2.2.1.symm) rfl rfl,
      if_congr (mem_dartInterval_iff_arcMemNat ω hτ eh g h4.2.2.1.symm h4.2.2.2.2.1.symm) rfl rfl]
  have hentry_τ' (g h : B.Edge) (hgh : g ≠ h) :
      interlaceMatrix B ω {e, f} g h =
        (if arcMemNat (spliceIdx i₁ i₂ i₃ N (cyclicIdx hτ eh (ω.head g)))
            (spliceIdx i₁ i₂ i₃ N (cyclicIdx hτ eh (ω.tail g)))
            (spliceIdx i₁ i₂ i₃ N (cyclicIdx hτ eh (ω.head h))) then 1 else 0) -
          (if arcMemNat (spliceIdx i₁ i₂ i₃ N (cyclicIdx hτ eh (ω.head g)))
              (spliceIdx i₁ i₂ i₃ N (cyclicIdx hτ eh (ω.tail g)))
              (spliceIdx i₁ i₂ i₃ N (cyclicIdx hτ eh (ω.tail h))) then 1 else 0) := by
    have h4 := fourDart_pairwise_ne ω hgh
    rw [interlaceMatrix_apply]
    change interlaceEntry B ω τ' g h = _
    rw [interlaceEntry_eq_dartInterval_diff ω hτ' g h,
      if_congr (mem_dartInterval_iff_arcMemNat ω hτ' eh g h4.2.1.symm h4.2.2.2.1.symm) rfl rfl,
      if_congr (mem_dartInterval_iff_arcMemNat ω hτ' eh g h4.2.2.1.symm h4.2.2.2.2.1.symm) rfl rfl]
    simp only [hidx']
  have hdart_out {g : B.Edge} (hge : g ≠ e) (hgf : g ≠ f) (d : B.D)
      (hd : B.edgeOf d = g) :
      cyclicIdx hτ eh d < N ∧ cyclicIdx hτ eh d ≠ 0 ∧ cyclicIdx hτ eh d ≠ i₁ ∧
        cyclicIdx hτ eh d ≠ i₂ ∧ cyclicIdx hτ eh d ≠ i₃ := by
    have hs := cyclicIdx_spec hτ eh d
    refine ⟨hs.1, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
    · have hp := hs.2; rw [h, pow_zero, Equiv.Perm.one_apply, heh_def] at hp
      exact hge (hd.symm.trans ((congrArg B.edgeOf hp.symm).trans (ω.edgeOf_head e)))
    · have hp := hs.2; rw [h, hi₁_spec.2, hfh_def] at hp
      exact hgf (hd.symm.trans ((congrArg B.edgeOf hp.symm).trans (ω.edgeOf_head f)))
    · have hp := hs.2; rw [h, hi₂_spec.2, het_def] at hp
      exact hge (hd.symm.trans ((congrArg B.edgeOf hp.symm).trans (ω.edgeOf_tail e)))
    · have hp := hs.2; rw [h, hi₃_spec.2, hft_def] at hp
      exact hgf (hd.symm.trans ((congrArg B.edgeOf hp.symm).trans (ω.edgeOf_tail f)))
  have hs0 : spliceIdx i₁ i₂ i₃ N (cyclicIdx hτ eh eh) = 0 := by
    rw [hi₀]; dsimp [spliceIdx]; split_ifs; omega
  have hs1 : spliceIdx i₁ i₂ i₃ N i₁ = i₁ + N - i₂ := by dsimp [spliceIdx]; split_ifs <;> omega
  have hs2 : spliceIdx i₁ i₂ i₃ N i₂ = i₁ + N - i₃ := by dsimp [spliceIdx]; split_ifs <;> omega
  have hs3 : spliceIdx i₁ i₂ i₃ N i₃ = i₁ := by dsimp [spliceIdx]; split_ifs <;> omega
  have hrow_e {h : B.Edge} (hhe : h ≠ e) (hhf : h ≠ f) :
      interlaceMatrix B ω {e, f} e h = -bouquetInterlaceMatrix B ω f h := by
    rw [hentry_τ' e h hhe.symm, hentry_τ f h hhf.symm, ← heh_def, ← het_def, ← hfh_def, ← hft_def]
    have hh_h := hdart_out hhe hhf (ω.head h) (ω.edgeOf_head h)
    have hh_t := hdart_out hhe hhf (ω.tail h) (ω.edgeOf_tail h)
    change (if arcMemNat (spliceIdx i₁ i₂ i₃ N (cyclicIdx hτ eh eh)) (spliceIdx i₁ i₂ i₃ N i₂)
        (spliceIdx i₁ i₂ i₃ N _) then 1 else 0) -
      (if arcMemNat (spliceIdx i₁ i₂ i₃ N (cyclicIdx hτ eh eh)) (spliceIdx i₁ i₂ i₃ N i₂)
        (spliceIdx i₁ i₂ i₃ N _) then 1 else 0) =
      -((if arcMemNat i₁ i₃ _ then 1 else 0) - (if arcMemNat i₁ i₃ _ then 1 else 0))
    rw [hs0, hs2, row_e_arc_nat hi₁_pos hi₁_lt_i₂ hi₂_lt_i₃ hi₃_lt_N hh_h,
      row_e_arc_nat hi₁_pos hi₁_lt_i₂ hi₂_lt_i₃ hi₃_lt_N hh_t]
    ring
  have hrow_f {h : B.Edge} (hhe : h ≠ e) (hhf : h ≠ f) :
      interlaceMatrix B ω {e, f} f h = bouquetInterlaceMatrix B ω e h := by
    rw [hentry_τ' f h hhf.symm, hentry_τ e h hhe.symm, ← heh_def, ← het_def, ← hfh_def, ← hft_def]
    have hh_h := hdart_out hhe hhf (ω.head h) (ω.edgeOf_head h)
    have hh_t := hdart_out hhe hhf (ω.tail h) (ω.edgeOf_tail h)
    change (if arcMemNat (spliceIdx i₁ i₂ i₃ N i₁) (spliceIdx i₁ i₂ i₃ N i₃)
        (spliceIdx i₁ i₂ i₃ N _) then 1 else 0) -
      (if arcMemNat (spliceIdx i₁ i₂ i₃ N i₁) (spliceIdx i₁ i₂ i₃ N i₃)
        (spliceIdx i₁ i₂ i₃ N _) then 1 else 0) =
      (if arcMemNat (cyclicIdx hτ eh eh) i₂ _ then 1 else 0) -
        (if arcMemNat (cyclicIdx hτ eh eh) i₂ _ then 1 else 0)
    rw [hi₀, hs1, hs3, row_f_arc_nat hi₁_pos hi₁_lt_i₂ hi₂_lt_i₃ hi₃_lt_N hh_h,
      row_f_arc_nat hi₁_pos hi₁_lt_i₂ hi₂_lt_i₃ hi₃_lt_N hh_t]
  have hef_piv : interlaceMatrix B ω {e, f} e f = -1 := by
    rw [hentry_τ' e f hef, ← heh_def, ← het_def, ← hfh_def, ← hft_def]
    change (if arcMemNat (spliceIdx i₁ i₂ i₃ N (cyclicIdx hτ eh eh)) (spliceIdx i₁ i₂ i₃ N i₂)
        (spliceIdx i₁ i₂ i₃ N i₁) then 1 else 0) -
      (if arcMemNat (spliceIdx i₁ i₂ i₃ N (cyclicIdx hτ eh eh)) (spliceIdx i₁ i₂ i₃ N i₂)
        (spliceIdx i₁ i₂ i₃ N i₃) then 1 else 0) = -1
    rw [hs0, hs1, hs2, hs3]
    dsimp only [arcMemNat]
    split_ifs <;> omega
  ext g h
  by_cases hgh : g = h
  · subst hgh
    rw [interlaceMatrix_diag, (skewPivot_skewSymm hSkew hdiag e f).2]
  · rw [skewPivot_apply_of_ne _ hef, h1]
    by_cases hge : g = e
    · by_cases hhf : h = f
      · rw [hge, hhf]
        simp only [hfe_ne, ↓reduceIte]
        exact hef_piv
      · have hhe : h ≠ e := fun h' ↦ hgh (hge.trans h'.symm)
        rw [hge]
        simp only [hhe, hhf, ↓reduceIte, neg_one_mul]
        exact hrow_e hhe hhf
    · by_cases hgf : g = f
      · by_cases hhe : h = e
        · rw [hgf, hhe]
          have ht := congrFun (congrFun hSkew' e) f
          rw [Matrix.transpose_apply, Matrix.neg_apply, hef_piv, neg_neg] at ht
          simp only [hfe_ne, ↓reduceIte]
          exact ht
        · have hhf : h ≠ f := fun h' ↦ hgh (hgf.trans h'.symm)
          rw [hgf]
          simp only [hfe_ne, hhe, hhf, ↓reduceIte, one_mul]
          exact hrow_f hhe hhf
      · by_cases hhe : h = e
        · rw [hhe]
          have ht1 := congrFun (congrFun hSkew' e) g
          rw [Matrix.transpose_apply, Matrix.neg_apply, hrow_e hge hgf, neg_neg] at ht1
          simp only [hge, hgf, ↓reduceIte, one_mul]
          exact ht1
        · by_cases hhf : h = f
          · rw [hhf]
            have ht1 := congrFun (congrFun hSkew' f) g
            rw [Matrix.transpose_apply, Matrix.neg_apply, hrow_f hge hgf] at ht1
            simp only [hge, hgf, hfe_ne, ↓reduceIte, neg_one_mul]
            exact ht1
          · simp only [hge, hgf, hhe, hhf, ↓reduceIte, one_mul]
            rw [hentry_τ' g h hgh, hentry_τ g h hgh,
              hentry_τ f g (Ne.symm hgf), hentry_τ e h (Ne.symm hhe),
              hentry_τ e g (Ne.symm hge), hentry_τ f h (Ne.symm hhf),
              ← heh_def, ← het_def, ← hfh_def, ← hft_def]
            have ha := hdart_out hge hgf (ω.head g) (ω.edgeOf_head g)
            have hb := hdart_out hge hgf (ω.tail g) (ω.edgeOf_tail g)
            have hx := hdart_out hhe hhf (ω.head h) (ω.edgeOf_head h)
            have hy := hdart_out hhe hhf (ω.tail h) (ω.edgeOf_tail h)
            let a := cyclicIdx hτ eh (ω.head g); let b := cyclicIdx hτ eh (ω.tail g)
            let x := cyclicIdx hτ eh (ω.head h); let y := cyclicIdx hτ eh (ω.tail h)
            change (if arcMemNat (spliceIdx i₁ i₂ i₃ N a) (spliceIdx i₁ i₂ i₃ N b)
                  (spliceIdx i₁ i₂ i₃ N x) then 1 else 0) -
                (if arcMemNat (spliceIdx i₁ i₂ i₃ N a) (spliceIdx i₁ i₂ i₃ N b)
                  (spliceIdx i₁ i₂ i₃ N y) then 1 else 0) =
              ((if arcMemNat a b x then 1 else 0) - (if arcMemNat a b y then 1 else 0)) +
                (((if arcMemNat i₁ i₃ a then 1 else 0) - (if arcMemNat i₁ i₃ b then 1 else 0)) *
                  ((if arcMemNat (cyclicIdx hτ eh eh) i₂ x then 1 else 0) -
                    (if arcMemNat (cyclicIdx hτ eh eh) i₂ y then 1 else 0)) -
                ((if arcMemNat (cyclicIdx hτ eh eh) i₂ a then 1 else 0) -
                    (if arcMemNat (cyclicIdx hτ eh eh) i₂ b then 1 else 0)) *
                  ((if arcMemNat i₁ i₃ x then 1 else 0) - (if arcMemNat i₁ i₃ y then 1 else 0)))
            rw [hi₀,
              arc_τ'_nat hi₁_pos hi₁_lt_i₂ hi₂_lt_i₃ hi₃_lt_N a b x ha hb hx,
              arc_τ'_nat hi₁_pos hi₁_lt_i₂ hi₂_lt_i₃ hi₃_lt_N a b y ha hb hy,
              arc_τ_nat i₁ i₂ i₃ a b x ha.2 hb.2 hx.2,
              arc_τ_nat i₁ i₂ i₃ a b y ha.2 hb.2 hy.2,
              f_arc_nat (i₃ := i₃) hi₁_pos hi₁_lt_i₂ hi₂_lt_i₃ a ha.2,
              f_arc_nat (i₃ := i₃) hi₁_pos hi₁_lt_i₂ hi₂_lt_i₃ b hb.2,
              e_arc_nat (i₃ := i₃) hi₁_pos hi₁_lt_i₂ x hx.2,
              e_arc_nat (i₃ := i₃) hi₁_pos hi₁_lt_i₂ y hy.2,
              e_arc_nat (i₃ := i₃) hi₁_pos hi₁_lt_i₂ a ha.2,
              e_arc_nat (i₃ := i₃) hi₁_pos hi₁_lt_i₂ b hb.2,
              f_arc_nat (i₃ := i₃) hi₁_pos hi₁_lt_i₂ hi₂_lt_i₃ x hx.2,
              f_arc_nat (i₃ := i₃) hi₁_pos hi₁_lt_i₂ hi₂_lt_i₃ y hy.2]
            exact regionArc_pivot_identity
              (regOfIdx i₁ i₂ i₃ a) (regOfIdx i₁ i₂ i₃ b)
              (regOfIdx i₁ i₂ i₃ x) (regOfIdx i₁ i₂ i₃ y)
              (decide (a < b)) (decide (a < x)) (decide (x < b))
              (decide (a < y)) (decide (y < b))

/-- **Bouquet pivot lemma (`\label{lem:pivots}`)**: for a directed bouquet `(B, ω)` and interlaced
edges `e` and `f`, `bouquetInterlaceMatrix (partialDual B {e, f}) = skewPivot A(B) e f`. -/
theorem bouquetInterlaceMatrix_partialDual_pair {B : PaperLib.RibbonGraph.{u}} (hB : IsBouquet B)
    (ω : MapOrientation B) {e f : B.Edge} (hinter : AreInterlacedEdges B e f) :
    bouquetInterlaceMatrix (partialDual B {e, f}) (ω.toPartialDual {e, f}) =
      skewPivot (bouquetInterlaceMatrix B ω) e f := by
  classical
  refine (bouquetInterlaceMatrix_partialDual B ω {e, f}).trans ?_
  have hne : bouquetInterlaceMatrix B ω e f ≠ 0 := (areInterlacedEdges_iff ω e f).mp hinter
  have hinter' : AreInterlacedIn B B.rot e f := by rwa [← areInterlacedEdges_def]
  have hef : e ≠ f := ((areInterlacedIn_def B B.rot e f).mp hinter').1
  rcases interlaceEntry_mem_range B ω B.rot e f with h1 | hm1 | h0
  · exact interlaceMatrix_pair_eq_skewPivot_of_eq_one hB ω
      ((bouquetInterlaceMatrix_apply B ω e f).trans h1)
  · let ω' := ω.reverseEdges {f}
    have hω' : bouquetInterlaceMatrix B ω' = matrixNegSingle (bouquetInterlaceMatrix B ω) f := by
      rw [bouquetInterlaceMatrix_def, interlaceMatrix_reverseEdges, matrixNegSingle_def,
        bouquetInterlaceMatrix_def]
    have h1' : bouquetInterlaceMatrix B ω' e f = 1 := by
      rw [hω', matrixNegSingle_apply, bouquetInterlaceMatrix_apply, hm1]
      simp [hef]
    have hpiv := interlaceMatrix_pair_eq_skewPivot_of_eq_one hB ω' h1'
    rw [interlaceMatrix_reverseEdges, hω', skewPivot_matrixNegSingle, matrixNegSingle_def] at hpiv
    have hinv := congrArg (fun M ↦ matrixNegSet M {f}) hpiv
    rwa [matrixNegSet_self, matrixNegSet_self] at hinv
  · exact absurd ((bouquetInterlaceMatrix_apply B ω e f).trans h0) hne

/-- Two-edge partial-dual pivot identity for general `interlaceMatrix M ω T`. -/
theorem interlaceMatrix_symmDiff_pair_eq_skewPivot {M : PaperLib.RibbonGraph.{u}}
    {T : Finset M.Edge} (hT : IsSpanningQuasiTree M T) (ω : MapOrientation M) {e f : M.Edge}
    (hinter : AreInterlacedIn M (partialDual M T).rot e f) :
    interlaceMatrix M ω (symmDiff T {e, f}) = skewPivot (interlaceMatrix M ω T) e f := by
  let B := partialDual M T
  have hB : IsBouquet B := (isSpanningQuasiTree_iff_isBouquet_partialDual M T).mp hT
  let eB : B.Edge := e
  let fB : B.Edge := f
  have hinterB : AreInterlacedEdges B eB fB := by
    rw [areInterlacedEdges_iff (ω.toPartialDual T)]
    have hmat := congrFun (congrFun (bouquetInterlaceMatrix_partialDual M ω T) e) f
    change bouquetInterlaceMatrix B (ω.toPartialDual T) eB fB = interlaceMatrix M ω T e f at hmat
    rw [hmat]
    exact (areInterlacedIn_partialDual_iff ω T e f).mp hinter
  have hp := (bouquetInterlaceMatrix_partialDual B (ω.toPartialDual T) {eB, fB}).symm.trans
    (bouquetInterlaceMatrix_partialDual_pair hB (ω.toPartialDual T) hinterB)
  have heq_lhs : interlaceMatrix B (ω.toPartialDual T) {eB, fB} =
      interlaceMatrix M ω (symmDiff T {e, f}) := by
    ext g h
    let gM : M.Edge := g
    let hM : M.Edge := h
    let rotB : Equiv.Perm B.D := edgeRevRestrict B {eB, fB} * B.rot
    let rotM : Equiv.Perm M.D := edgeRevRestrict M (symmDiff T {e, f}) * M.rot
    have hL : interlaceMatrix B (ω.toPartialDual T) {eB, fB} g h =
        interlaceEntry B (ω.toPartialDual T) rotB g h :=
      interlaceMatrix_apply B (ω.toPartialDual T) {eB, fB} g h
    have hR : interlaceMatrix M ω (symmDiff T {e, f}) gM hM =
        interlaceEntry M ω rotM gM hM :=
      interlaceMatrix_apply M ω (symmDiff T {e, f}) gM hM
    refine hL.trans ((?_ : interlaceEntry B (ω.toPartialDual T) rotB g h =
      interlaceEntry M ω rotM gM hM).trans hR.symm)
    let φ : B.D ≃ M.D := ⟨id, id, fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hconj : φ.permCongr rotB = rotM := by
      ext d
      rw [Equiv.permCongr_apply]
      let uB : B.D := B.rot (φ.symm d)
      let uM : M.D := φ uB
      change φ (edgeRevRestrict B {eB, fB} uB) =
        edgeRevRestrict M (symmDiff T {e, f}) (M.rot d)
      have h1 : φ (edgeRevRestrict B {eB, fB} uB) = edgeRevRestrict M {e, f} uM := by
        have ha := congrArg φ (edgeRevRestrict_apply B {eB, fB} uB)
        have hb := edgeRevRestrict_apply M {e, f} uM
        refine ha.trans ((?_ : φ (if B.edgeOf uB ∈ ({eB, fB} : Finset B.Edge)
            then B.edgeRev uB else uB) = _).trans hb.symm)
        have hm : B.edgeOf uB ∈ ({eB, fB} : Finset B.Edge) ↔
            M.edgeOf uM ∈ ({e, f} : Finset M.Edge) := Iff.rfl
        by_cases hc : M.edgeOf uM ∈ ({e, f} : Finset M.Edge)
        · rw [ite_eq_left (hm.mpr hc), ite_eq_left hc]; rfl
        · rw [ite_eq_right (mt hm.mp hc), ite_eq_right hc]
      have h2 : edgeRevRestrict M {e, f} uM =
          edgeRevRestrict M (symmDiff T {e, f}) (M.rot d) := by
        change (edgeRevRestrict M {e, f} * (edgeRevRestrict M T * M.rot)) d =
          (edgeRevRestrict M (symmDiff T {e, f}) * M.rot) d
        rw [← mul_assoc, edgeRevRestrict_mul_edgeRevRestrict, symmDiff_comm]
      exact h1.trans h2
    by_cases hgh : g = h
    · subst hgh
      exact (interlaceEntry_self B _ rotB g).trans (interlaceEntry_self M ω rotM gM).symm
    · have hghM : gM ≠ hM := hgh
      refine (interlaceEntry_eq_quadSign _ _ hgh).trans
        ((?_ : quadSign rotB _ _ _ _ = quadSign rotM _ _ _ _).trans
          (interlaceEntry_eq_quadSign _ _ hghM).symm)
      have hq := quadSign_permCongr φ rotB
        ((ω.toPartialDual T).head g) ((ω.toPartialDual T).tail g)
        ((ω.toPartialDual T).head h) ((ω.toPartialDual T).tail h)
      have h1 : φ ((ω.toPartialDual T).head g) = ω.head gM :=
        MapOrientation.toPartialDual_head ω T g
      have h2 : φ ((ω.toPartialDual T).tail g) = ω.tail gM :=
        MapOrientation.toPartialDual_tail ω T g
      have h3 : φ ((ω.toPartialDual T).head h) = ω.head hM :=
        MapOrientation.toPartialDual_head ω T h
      have h4 : φ ((ω.toPartialDual T).tail h) = ω.tail hM :=
        MapOrientation.toPartialDual_tail ω T h
      rw [hconj, h1, h2, h3, h4] at hq
      exact hq.symm
  have heq_rhs : skewPivot (bouquetInterlaceMatrix B (ω.toPartialDual T)) eB fB =
      skewPivot (interlaceMatrix M ω T) e f := by
    have hmat : bouquetInterlaceMatrix B (ω.toPartialDual T) = interlaceMatrix M ω T :=
      bouquetInterlaceMatrix_partialDual M ω T
    exact congrArg (fun X ↦ skewPivot X e f) hmat
  exact heq_lhs.symm.trans (hp.trans heq_rhs)

end Papers.arxiv_2308_13342
