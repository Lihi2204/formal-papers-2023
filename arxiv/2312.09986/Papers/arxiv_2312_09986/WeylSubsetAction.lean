module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kimberly J. Harry, "Computing the
   $q$-Multiplicity of the Positive Roots of $\mathfrak{sl}_{r+1}(\mathbb{C})$ and Products of
   Fibonacci Numbers", arXiv:2312.09986 (v2), https://arxiv.org/abs/2312.09986v2. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_09986.Nonconsecutive
public import Papers.arxiv_2312_09986.TypeARoots
public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Presentation
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.Coxeter.Parabolic
import TauCeti.GroupTheory.Coxeter.Restriction
import TauCeti.LinearAlgebra.RootSystem.Inversions.Length

/-!
# Weyl Group Products of Nonconsecutive Simple Reflections and Dot Action in Type $A_r$

This module studies products of commuting simple reflections `s_\ell` indexed by nonconsecutive
subsets `S \subseteq [1, r]` in the Weyl group of `\mathfrak{sl}_{r+1}(\mathbb{C})`, computing
their Coxeter length, Weyl sign, reduced-word simple-reflection membership, and dot-action shift
`w • (\tilde{\alpha} + \rho) - \rho - \mu`.

## Main definitions

* `Papers.arxiv_2312_09986.weylLengthTypeA`: Coxeter length `\ell(w)` in `typeARootSystem r hr`
  (cardinality of the inversion set).
* `Papers.arxiv_2312_09986.weylProdOfSubset`: product of simple reflections `s_\ell` in
  increasing order `\ell \in S`.
* `Papers.arxiv_2312_09986.permOfSubset`: permutation on `Fin (r + 1)` corresponding to
  `weylProdOfSubset r hr S`.
* `Papers.arxiv_2312_09986.cutExcess`: inversion cut-excess `D_m(\sigma)` at position `m`.
* `Papers.arxiv_2312_09986.IsReducedWordTypeA`: reduced words in the simple reflections
  `s_1, \dots, s_r`.
* `Papers.arxiv_2312_09986.containsSimpleReflTypeA`: membership of `s_m` in a reduced word.

## Main results

* `Papers.arxiv_2312_09986.weylProdOfSubset_insert` & `weylProdOfSubset_injOn`: commutation
  insertion and injectivity of `weylProdOfSubset r hr` on nonconsecutive subsets of `[1, r]`.
* `Papers.arxiv_2312_09986.weylLengthTypeA_weylProdOfSubset` & `weylSign_weylProdOfSubset`:
  `\ell(w_S) = |S|` and `(-1)^{\ell(w_S)} = (-1)^{|S|}`.
* `Papers.arxiv_2312_09986.kostantPartition_pos_iff_exists_nat_simpleRootSpan`: positivity of
  Kostant's partition function `\wp(\xi)` characterizes the nonnegative root cone.
* `Papers.arxiv_2312_09986.weylDotAction_weylProdOfSubset_sub`: simple-root expansion of
  `weylProdOfSubset r hr S • (\tilde{\alpha} + \rho) - \rho - \mu`.
* `Papers.arxiv_2312_09986.weylLengthTypeA_eq_coxeterLength` &
  `Papers.arxiv_2312_09986.isReducedWordTypeA_iff_weylCoxeterSystem`: comparison with
  `TauCeti.weylCoxeterSystem`.
* `Papers.arxiv_2312_09986.containsSimpleReflTypeA_iff_forall_reducedWord`: reflection
  membership is independent of the choice of reduced word.
* `Papers.arxiv_2312_09986.inversionsFinset_weylProdOfSubset`,
  `Papers.arxiv_2312_09986.mem_inversionsFinset_weylProdOfSubset_iff`,
  `Papers.arxiv_2312_09986.isReducedWordTypeA_weylProdOfSubset`,
  `Papers.arxiv_2312_09986.containsSimpleReflTypeA_weylProdOfSubset_iff`,
  `Papers.arxiv_2312_09986.mem_reducedWord_weylProdOfSubset_iff`, and
  `Papers.arxiv_2312_09986.forall_reducedWord_mem_weylProdOfSubset_iff`: exact inversion set and
  reduced-word reflection-membership equivalences for nonconsecutive products `w_S`.

## Source correspondence

* `ArticleForTypeA_Edit_.tex` Section 2 (action of nonconsecutive products
  `s_{\ell_1} \cdots s_{\ell_t}` on `\tilde{\alpha} + \rho` and reduced-expression length) and
  Section 3 (reduced-word membership of `s_m` in `w_S`), `arXiv:2312.09986v2`.
-/

@[expose] public section

namespace Papers.arxiv_2312_09986

open TauCeti TauCeti.DynkinType

section TypeASubsetAction

variable (r : ℕ) (hr : 1 ≤ r)

private def rankEquiv : Fin (DynkinType.A r).rank ≃ Fin r where
  toFun k := ⟨k.1, k.2⟩
  invFun k := ⟨k.1, k.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def numRootsEquiv : Fin (DynkinType.A r).numRoots ≃ Fin (r * (r + 1)) where
  toFun i := ⟨i.1, i.2⟩
  invFun i := ⟨i.1, i.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma val_numRootsEquiv_symm (x : Fin (r * (r + 1))) :
    (((numRootsEquiv r).symm x : Fin (DynkinType.A r).numRoots) : ℕ) = (x : ℕ) := rfl

private lemma val_rankEquiv (k : Fin (DynkinType.A r).rank) :
    ((rankEquiv r k : Fin r) : ℕ) = (k : ℕ) := rfl

private lemma val_rankEquiv_symm (k : Fin r) :
    (((rankEquiv r).symm k : Fin (DynkinType.A r).rank) : ℕ) = (k : ℕ) := rfl

/-- Coxeter length `\ell(w)` of `w` in `typeARootSystem r hr`, defined as the cardinality of its
inversion set. -/
noncomputable def weylLengthTypeA (w : (typeARootSystem r hr).weylGroup) : ℕ :=
  (inversionsFinset (typeARootSystem r hr) (typeABase r hr) w).card

@[simp]
theorem weylLengthTypeA_one : weylLengthTypeA r hr 1 = 0 := by
  rw [weylLengthTypeA, inversionsFinset_one, Finset.card_empty]

/-- Product of simple reflections `s_\ell` for `\ell \in S` in increasing order.
For `S = \emptyset`, this is the identity element `1`. -/
noncomputable def weylProdOfSubset (S : Finset ℕ) : (typeARootSystem r hr).weylGroup :=
  ((S.sort (· ≤ ·)).map fun ℓ ↦
    if h : 1 ≤ ℓ ∧ ℓ ≤ r then typeASimpleRefl r hr ℓ h.1 h.2 else 1).prod

@[simp]
theorem weylProdOfSubset_empty : weylProdOfSubset r hr ∅ = 1 := by
  rw [weylProdOfSubset, Finset.sort_empty]
  rfl

/-- Permutation on `Fin (r + 1)` corresponding to `weylProdOfSubset r hr S`. -/
def permOfSubset (S : Finset ℕ) : Equiv.Perm (Fin (r + 1)) :=
  ((S.sort (· ≤ ·)).map fun ℓ ↦
    if h : 1 ≤ ℓ ∧ ℓ ≤ r then
      Equiv.swap ⟨ℓ - 1, by omega⟩ ⟨ℓ, by omega⟩
    else (1 : Equiv.Perm (Fin (r + 1)))).prod

theorem typeAWeylPermEquiv_weylProdOfSubset (S : Finset ℕ) :
    typeAWeylPermEquiv r hr (weylProdOfSubset r hr S) = permOfSubset r S := by
  rw [weylProdOfSubset, permOfSubset, map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun ℓ _ ↦ ?_
  dsimp only [Function.comp_apply]
  split_ifs with h
  · rw [typeASimpleRefl_def, typeAWeylPermEquiv_def,
      typeARationalWeylGroupEquiv_ofIdx_typeASimpleIndex]
    congr 1
    ext
    simp
    omega
  · exact map_one _

private lemma simpleRefl_comm_of_nonconsecutive {a b : ℕ}
    (ha1 : 1 ≤ a) (har : a ≤ r) (hb1 : 1 ≤ b) (hbr : b ≤ r)
    (hab : a ≠ b) (h1 : a + 1 ≠ b) (h2 : b + 1 ≠ a) :
    Commute (typeASimpleRefl r hr a ha1 har) (typeASimpleRefl r hr b hb1 hbr) := by
  apply (typeAWeylPermEquiv r hr).injective
  rw [map_mul, map_mul]
  simp only [typeASimpleRefl_def, typeAWeylPermEquiv_def,
    typeARationalWeylGroupEquiv_ofIdx_typeASimpleIndex]
  refine Equiv.Perm.Disjoint.commute fun x ↦ ?_
  by_cases hx1 : x = (⟨a - 1, by omega⟩ : Fin r).castSucc
  · right; rw [hx1, Equiv.swap_apply_of_ne_of_ne] <;>
      simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] <;> omega
  · by_cases hx2 : x = (⟨a - 1, by omega⟩ : Fin r).succ
    · right; rw [hx2, Equiv.swap_apply_of_ne_of_ne] <;>
        simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] <;> omega
    · left; exact Equiv.swap_apply_of_ne_of_ne hx1 hx2

private lemma list_prod_perm_of_pairwise_comm {G : Type*} [Monoid G] :
    ∀ {l₁ l₂ : List G}, List.Perm l₁ l₂ →
      (∀ a ∈ l₁, ∀ b ∈ l₁, Commute a b) → l₁.prod = l₂.prod := by
  intro l₁ l₂ hperm
  induction hperm with
  | nil => intro _; rfl
  | cons x hp ih =>
    intro hcomm
    simp only [List.prod_cons]
    congr 1
    exact ih fun a ha b hb ↦ hcomm a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb)
  | @swap x y l =>
    intro hcomm
    simp only [List.prod_cons, ← mul_assoc]
    have hxy : Commute y x := hcomm y (List.mem_cons_self ..) x
      (List.mem_cons_of_mem y (List.mem_cons_self ..))
    rw [hxy.eq]
  | trans hp1 hp2 ih1 ih2 =>
    intro hcomm
    have hcomm2 : ∀ a ∈ _, ∀ b ∈ _, Commute a b := fun a ha b hb ↦
      hcomm a (hp1.mem_iff.mpr ha) b (hp1.mem_iff.mpr hb)
    exact (ih1 hcomm).trans (ih2 hcomm2)

/-- Inserting a nonconsecutive element `a` into `S \subseteq [1, r]` multiplies
`weylProdOfSubset r hr S` on the left by `s_a`. -/
theorem weylProdOfSubset_insert {a : ℕ} {S : Finset ℕ} (ha : a ∉ S)
    (hsub : insert a S ⊆ Finset.Icc 1 r) (hnc : IsNonconsecutive (insert a S)) :
    weylProdOfSubset r hr (insert a S) =
      typeASimpleRefl r hr a
        (Finset.mem_Icc.mp (hsub (Finset.mem_insert_self a S))).1
        (Finset.mem_Icc.mp (hsub (Finset.mem_insert_self a S))).2 *
      weylProdOfSubset r hr S := by
  have ha_mem := Finset.mem_Icc.mp (hsub (Finset.mem_insert_self a S))
  let f : ℕ → (typeARootSystem r hr).weylGroup := fun ℓ ↦
    if h : 1 ≤ ℓ ∧ ℓ ≤ r then typeASimpleRefl r hr ℓ h.1 h.2 else 1
  have hperm : List.Perm ((insert a S).sort (· ≤ ·)) (a :: S.sort (· ≤ ·)) := by
    refine List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _)
      (List.nodup_cons.mpr ⟨by simp [ha], Finset.sort_nodup _ _⟩) |>.mpr fun x ↦ ?_
    simp
  have hcomm : ∀ u ∈ ((insert a S).sort (· ≤ ·)).map f,
      ∀ v ∈ ((insert a S).sort (· ≤ ·)).map f, Commute u v := by
    intro u hu v hv
    rcases List.mem_map.mp hu with ⟨x, hx, rfl⟩
    rcases List.mem_map.mp hv with ⟨y, hy, rfl⟩
    rw [Finset.mem_sort] at hx hy
    by_cases hxy : x = y
    · subst hxy; exact Commute.refl _
    · have hx_icc := Finset.mem_Icc.mp (hsub hx)
      have hy_icc := Finset.mem_Icc.mp (hsub hy)
      simp only [f, hx_icc, hy_icc, and_self, ↓reduceDIte]
      have hnc_ne := (isNonconsecutive_iff_forall_ne _).mp hnc
      exact simpleRefl_comm_of_nonconsecutive r hr hx_icc.1 hx_icc.2 hy_icc.1 hy_icc.2
        hxy (hnc_ne x hx y hy) (hnc_ne y hy x hx)
  rw [weylProdOfSubset, weylProdOfSubset]
  change (((insert a S).sort (· ≤ ·)).map f).prod =
    typeASimpleRefl r hr a ha_mem.1 ha_mem.2 * ((S.sort (· ≤ ·)).map f).prod
  rw [list_prod_perm_of_pairwise_comm (hperm.map f) hcomm, List.map_cons, List.prod_cons]
  congr 1
  simp only [f, ha_mem, and_self, ↓reduceDIte]

/-- Closed-form action of `permOfSubset r S` on `Fin (r + 1)` for a nonconsecutive subset
`S \subseteq [1, r]`. -/
theorem permOfSubset_apply {S : Finset ℕ} (hsub : S ⊆ Finset.Icc 1 r)
    (hnc : IsNonconsecutive S) (x : Fin (r + 1)) :
    permOfSubset r S x =
      if hx1 : (x : ℕ) + 1 ∈ S then
        ⟨(x : ℕ) + 1, by
          have := (Finset.mem_Icc.mp (hsub hx1)).2
          omega⟩
      else if _hx0 : (x : ℕ) ∈ S then
        ⟨(x : ℕ) - 1, by omega⟩
      else x := by
  induction S using Finset.induction_on generalizing x with
  | empty =>
    simp [permOfSubset]
  | @insert a S ha ih =>
    have ha_icc := Finset.mem_Icc.mp (hsub (Finset.mem_insert_self a S))
    have hsub' : S ⊆ Finset.Icc 1 r := (Finset.insert_subset_iff.mp hsub).2
    have hnc' : IsNonconsecutive S := hnc.subset (Finset.subset_insert a S)
    have hr1 : 1 ≤ r := by omega
    have hprod : permOfSubset r (insert a S) =
        Equiv.swap ⟨a - 1, by omega⟩ ⟨a, by omega⟩ * permOfSubset r S := by
      have h := congrArg (typeAWeylPermEquiv r hr1) (weylProdOfSubset_insert r hr1 ha hsub hnc)
      rw [typeAWeylPermEquiv_weylProdOfSubset, map_mul,
        typeAWeylPermEquiv_weylProdOfSubset] at h
      rw [h]
      congr 1
      simp only [typeASimpleRefl_def, typeAWeylPermEquiv_def,
        typeARationalWeylGroupEquiv_ofIdx_typeASimpleIndex]
      congr 1
      ext
      simp
      omega
    have hnc_ne := (isNonconsecutive_iff_forall_ne _).mp hnc
    have ha_prev : a - 1 ∉ S := fun hmem ↦
      hnc_ne (a - 1) (Finset.mem_insert_of_mem hmem) a (Finset.mem_insert_self a S) (by omega)
    have ha_next : a + 1 ∉ S := fun hmem ↦
      hnc_ne a (Finset.mem_insert_self a S) (a + 1) (Finset.mem_insert_of_mem hmem) rfl
    rw [hprod, Equiv.Perm.mul_apply, ih hsub' hnc' x]
    ext
    simp only [Equiv.swap_apply_def, Fin.ext_iff, apply_dite Fin.val, Finset.mem_insert]
    by_cases hxa1 : (x : ℕ) + 1 = a
    · have hx0' : (x : ℕ) = a - 1 := by omega
      have ha1_eq : a - 1 + 1 = a := by omega
      simp only [hx0', ha1_eq, ha, ha_prev, true_or, ↓reduceDIte, ↓reduceIte]
    · by_cases hxa0 : (x : ℕ) = a
      · have hne_prev : a ≠ a - 1 := by omega
        have hne_succ : a + 1 ≠ a := by omega
        simp only [hxa0, hne_prev, hne_succ, ha, ha_next, or_false, ↓reduceDIte, ↓reduceIte]
      · by_cases hx1S : (x : ℕ) + 1 ∈ S
        · have hne_prev : (x : ℕ) + 1 ≠ a - 1 := fun h ↦ ha_prev (h ▸ hx1S)
          simp only [hx1S, hne_prev, hxa1, or_true, ↓reduceDIte, ↓reduceIte]
        · by_cases hx0S : (x : ℕ) ∈ S
          · have hx_pos : 1 ≤ (x : ℕ) := (Finset.mem_Icc.mp (hsub' hx0S)).1
            have hne_prev : (x : ℕ) - 1 ≠ a - 1 := by omega
            have hne_a : (x : ℕ) - 1 ≠ a := fun h ↦
              ha_next (by convert hx0S using 1; omega)
            simp only [hx1S, hx0S, hne_prev, hne_a, hxa1, hxa0, or_true, or_false,
              ↓reduceDIte, ↓reduceIte]
          · have hne_prev : (x : ℕ) ≠ a - 1 := by omega
            simp only [hx1S, hx0S, hne_prev, hxa0, hxa1, or_false, ↓reduceDIte, ↓reduceIte]

/-- Injectivity of `weylProdOfSubset r hr` on nonconsecutive subsets of `[1, r]`. -/
theorem weylProdOfSubset_injOn :
    Set.InjOn (weylProdOfSubset r hr)
      {S : Finset ℕ | S ⊆ Finset.Icc 1 r ∧ IsNonconsecutive S} := by
  rintro S₁ ⟨hsub₁, hnc₁⟩ S₂ ⟨hsub₂, hnc₂⟩ heq
  have hperm := congrArg (typeAWeylPermEquiv r hr) heq
  rw [typeAWeylPermEquiv_weylProdOfSubset, typeAWeylPermEquiv_weylProdOfSubset] at hperm
  ext ℓ
  constructor
  · intro hℓ
    have hℓ_icc := Finset.mem_Icc.mp (hsub₁ hℓ)
    have h1 := congrFun (congrArg DFunLike.coe hperm) ⟨ℓ, by omega⟩
    rw [permOfSubset_apply r hsub₁ hnc₁, permOfSubset_apply r hsub₂ hnc₂] at h1
    have hℓ1 : ℓ + 1 ∉ S₁ :=
      fun h ↦ (isNonconsecutive_iff_forall_ne _).mp hnc₁ ℓ hℓ (ℓ + 1) h rfl
    have hval := congrArg Fin.val h1
    simp only [apply_dite Fin.val] at hval
    split_ifs at hval <;> omega
  · intro hℓ
    have hℓ_icc := Finset.mem_Icc.mp (hsub₂ hℓ)
    have h1 := congrFun (congrArg DFunLike.coe hperm) ⟨ℓ, by omega⟩
    rw [permOfSubset_apply r hsub₁ hnc₁, permOfSubset_apply r hsub₂ hnc₂] at h1
    have hℓ2 : ℓ + 1 ∉ S₂ :=
      fun h ↦ (isNonconsecutive_iff_forall_ne _).mp hnc₂ ℓ hℓ (ℓ + 1) h rfl
    have hval := congrArg Fin.val h1
    simp only [apply_dite Fin.val] at hval
    split_ifs at hval <;> omega

private lemma inversionsFinset_weylProdOfSubset_insert {a : ℕ} {S : Finset ℕ} (ha : a ∉ S)
    (hsub : insert a S ⊆ Finset.Icc 1 r) (hnc : IsNonconsecutive (insert a S)) :
    inversionsFinset (typeARootSystem r hr) (typeABase r hr)
        (weylProdOfSubset r hr (insert a S)) =
      insert ((numRootsEquiv r).symm (typeASimpleIndex r
          ⟨a - 1, by
            have := (Finset.mem_Icc.mp (hsub (Finset.mem_insert_self a S))).2
            omega⟩))
        (inversionsFinset (typeARootSystem r hr) (typeABase r hr)
          (weylProdOfSubset r hr S)) ∧
      (numRootsEquiv r).symm (typeASimpleIndex r
          ⟨a - 1, by
            have := (Finset.mem_Icc.mp (hsub (Finset.mem_insert_self a S))).2
            omega⟩) ∉
        inversionsFinset (typeARootSystem r hr) (typeABase r hr)
          (weylProdOfSubset r hr S) := by
  have ha_icc := Finset.mem_Icc.mp (hsub (Finset.mem_insert_self a S))
  have hsub' : S ⊆ Finset.Icc 1 r := (Finset.insert_subset_iff.mp hsub).2
  have hnc' : IsNonconsecutive S := hnc.subset (Finset.subset_insert a S)
  have hnc_ne := (isNonconsecutive_iff_forall_ne _).mp hnc
  let α : Fin (DynkinType.A r).numRoots := typeASimpleIndex r ⟨a - 1, by omega⟩
  have hα_supp : α ∈ (typeABase r hr).support :=
    ((DynkinType.A r).mem_support_rationalBase (DynkinType.valid_A.mpr hr)).mpr
      (by simp [α, TauCeti.DynkinType.typeASimpleIndex_val]; omega)
  have hfix : (typeARootSystem r hr).weylGroupToPerm (weylProdOfSubset r hr S) α = α := by
    have h1 : (typeAIndexEquiv r).symm α =
        ⟨(⟨a - 1, by omega⟩, ⟨a, by omega⟩), by simp [Fin.ext_iff]; omega⟩ := by
      dsimp only [α]
      rw [typeAIndexEquiv_symm_typeASimpleIndex]
      refine Subtype.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;> simp; omega
    have h2 := typeAIndexEquiv_symm_typeARootPermHom_apply r
      (typeARationalWeylGroupEquiv r hr (weylProdOfSubset r hr S))
      ⟨(⟨a - 1, by omega⟩, ⟨a, by omega⟩), by simp [Fin.ext_iff]; omega⟩
    rw [typeARootPermHom_typeARationalWeylGroupEquiv r hr, ← typeAWeylPermEquiv_def,
      typeAWeylPermEquiv_weylProdOfSubset r hr S, ← h1, Equiv.apply_symm_apply] at h2
    have h2' : ((typeAIndexEquiv r).symm
        ((typeARootSystem r hr).weylGroupToPerm (weylProdOfSubset r hr S) α)).val =
        ((permOfSubset r S) ((typeAIndexEquiv r).symm α).val.1,
         (permOfSubset r S) ((typeAIndexEquiv r).symm α).val.2) := h2
    have h3 : (typeAIndexEquiv r).symm
        ((typeARootSystem r hr).weylGroupToPerm (weylProdOfSubset r hr S) α) =
        (typeAIndexEquiv r).symm α := by
      apply Subtype.ext
      rw [h2', h1]
      refine Prod.ext ?_ ?_
      · change permOfSubset r S ⟨a - 1, by omega⟩ = ⟨a - 1, by omega⟩
        rw [permOfSubset_apply r hsub' hnc']
        have ha1 : a - 1 + 1 ∉ S := by convert ha using 2; omega
        have ha0 : a - 1 ∉ S := fun hmem ↦
          hnc_ne (a - 1) (Finset.mem_insert_of_mem hmem) a (Finset.mem_insert_self a S)
            (by omega)
        simp [ha1, ha0]
      · change permOfSubset r S ⟨a, by omega⟩ = ⟨a, by omega⟩
        rw [permOfSubset_apply r hsub' hnc']
        have ha2 : a + 1 ∉ S := fun hmem ↦
          hnc_ne a (Finset.mem_insert_self a S) (a + 1) (Finset.mem_insert_of_mem hmem) rfl
        simp [ha2, ha]
    exact (typeAIndexEquiv r).symm.injective h3
  have hcomm_w :
      Commute (typeASimpleRefl r hr a ha_icc.1 ha_icc.2) (weylProdOfSubset r hr S) := by
    rw [Commute, SemiconjBy]
    let f : ℕ → (typeARootSystem r hr).weylGroup := fun ℓ ↦
      if h : 1 ≤ ℓ ∧ ℓ ≤ r then typeASimpleRefl r hr ℓ h.1 h.2 else 1
    have hperm_app :
        List.Perm ((insert a S).sort (· ≤ ·)) ((S.sort (· ≤ ·)) ++ [a]) := by
      refine List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _)
        (List.nodup_append.mpr ⟨Finset.sort_nodup _ _, List.nodup_singleton a,
          by simp [ha]⟩) |>.mpr fun x ↦ ?_
      simp [or_comm]
    have hcomm_list : ∀ u ∈ ((insert a S).sort (· ≤ ·)).map f,
        ∀ v ∈ ((insert a S).sort (· ≤ ·)).map f, Commute u v := by
      intro u hu v hv
      rcases List.mem_map.mp hu with ⟨x, hx, rfl⟩
      rcases List.mem_map.mp hv with ⟨y, hy, rfl⟩
      rw [Finset.mem_sort] at hx hy
      by_cases hxy : x = y
      · subst hxy; exact Commute.refl _
      · have hx_icc := Finset.mem_Icc.mp (hsub hx)
        have hy_icc := Finset.mem_Icc.mp (hsub hy)
        simp only [f, hx_icc, hy_icc, and_self, ↓reduceDIte]
        exact simpleRefl_comm_of_nonconsecutive r hr hx_icc.1 hx_icc.2 hy_icc.1 hy_icc.2
          hxy (hnc_ne x hx y hy) (hnc_ne y hy x hx)
    have hprod_app : weylProdOfSubset r hr (insert a S) =
        weylProdOfSubset r hr S * typeASimpleRefl r hr a ha_icc.1 ha_icc.2 := by
      rw [weylProdOfSubset, list_prod_perm_of_pairwise_comm (hperm_app.map f) hcomm_list,
        List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
      simp only [f, ha_icc, and_self, ↓reduceDIte, weylProdOfSubset]
    exact (weylProdOfSubset_insert r hr ha hsub hnc).symm.trans hprod_app
  have hins : inversionsFinset (typeARootSystem r hr) (typeABase r hr)
      (typeASimpleRefl r hr a ha_icc.1 ha_icc.2 * weylProdOfSubset r hr S) =
      insert α (inversionsFinset (typeARootSystem r hr) (typeABase r hr)
        (weylProdOfSubset r hr S)) := by
    have hrefl : typeASimpleRefl r hr a ha_icc.1 ha_icc.2 =
        RootPairing.weylGroup.ofIdx (typeARootSystem r hr) α := rfl
    rw [hrefl]
    ext β
    simp only [mem_inversionsFinset, mem_inversions, Finset.mem_insert,
      map_mul, Equiv.Perm.mul_apply, RootPairing.weylGroupToPerm_ofIdx_apply]
    by_cases hβ : β = α
    · subst hβ
      simp only [true_or, iff_true, hfix, (typeABase r hr).isPos_of_mem_support hα_supp, true_and]
      rw [← mem_negRoots, reflectionPerm_self_mem_negRoots_iff_mem_posRoots, mem_posRoots]
      exact (typeABase r hr).isPos_of_mem_support hα_supp
    · have hne_img : (typeARootSystem r hr).weylGroupToPerm (weylProdOfSubset r hr S) β ≠ α :=
        fun h ↦ hβ ((typeARootSystem r hr).weylGroupToPerm _ |>.injective (h.trans hfix.symm))
      generalize hγ_def : (typeARootSystem r hr).weylGroupToPerm (weylProdOfSubset r hr S) β = γ
        at hne_img ⊢
      simp only [hβ, false_or, and_congr_right_iff]
      intro hβ_pos
      refine not_congr ⟨fun hp ↦ ?_, fun hp ↦ hp.reflectionPerm hα_supp hne_img⟩
      have hp2 := hp.reflectionPerm hα_supp fun h ↦ by
        have hmul : (typeARootSystem r hr).weylGroupToPerm
            (typeASimpleRefl r hr a ha_icc.1 ha_icc.2 * weylProdOfSubset r hr S) β = α := by
          rw [map_mul, Equiv.Perm.mul_apply, hγ_def, hrefl,
            RootPairing.weylGroupToPerm_ofIdx_apply]
          exact h
        rw [hcomm_w.eq, map_mul, Equiv.Perm.mul_apply, hrefl,
          RootPairing.weylGroupToPerm_ofIdx_apply] at hmul
        have hrefl_β : (typeARootSystem r hr).reflectionPerm α β = α :=
          ((typeARootSystem r hr).weylGroupToPerm _).injective (hmul.trans hfix.symm)
        have hβ_neg : β = (typeARootSystem r hr).reflectionPerm α α := by
          have := congrArg ((typeARootSystem r hr).reflectionPerm α) hrefl_β
          rwa [RootPairing.reflectionPerm_involutive _ α β] at this
        have hnot_pos : ¬(typeABase r hr).IsPos ((typeARootSystem r hr).reflectionPerm α α) := by
          rw [← mem_posRoots]
          have hα_pos : α ∈ posRoots (typeARootSystem r hr) (typeABase r hr) := by
            rw [mem_posRoots]
            exact (typeABase r hr).isPos_of_mem_support hα_supp
          exact reflectionPerm_self_notMem_posRoots _ _ hα_pos
        exact hnot_pos (hβ_neg ▸ hβ_pos)
      rwa [RootPairing.reflectionPerm_involutive _ α γ] at hp2
  have hnot : α ∉ inversionsFinset (typeARootSystem r hr) (typeABase r hr)
      (weylProdOfSubset r hr S) := by
    rw [mem_inversionsFinset, mem_inversions, hfix]
    exact fun h ↦ h.2 h.1
  rw [weylProdOfSubset_insert r hr ha hsub hnc]
  exact ⟨hins, hnot⟩

/-- Explicit inversion finset of `weylProdOfSubset r hr S` for a nonconsecutive subset
`S \subseteq [1, r]`. -/
theorem inversionsFinset_weylProdOfSubset {S : Finset ℕ} (hsub : S ⊆ Finset.Icc 1 r)
    (hnc : IsNonconsecutive S) :
    inversionsFinset (typeARootSystem r hr) (typeABase r hr) (weylProdOfSubset r hr S) =
      Finset.univ.filter fun α : Fin (DynkinType.A r).numRoots ↦ (α : ℕ) + 1 ∈ S := by
  induction S using Finset.induction_on with
  | empty =>
    rw [weylProdOfSubset_empty, inversionsFinset_one]
    ext α
    simp
  | @insert a S ha ih =>
    have ha_icc := Finset.mem_Icc.mp (hsub (Finset.mem_insert_self a S))
    have hsub' : S ⊆ Finset.Icc 1 r := (Finset.insert_subset_iff.mp hsub).2
    have hnc' : IsNonconsecutive S := hnc.subset (Finset.subset_insert a S)
    rw [(inversionsFinset_weylProdOfSubset_insert r hr ha hsub hnc).1, ih hsub' hnc']
    ext β
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | hβ)
      · rw [val_numRootsEquiv_symm, TauCeti.DynkinType.typeASimpleIndex_val,
          Nat.sub_add_cancel ha_icc.1]
        exact Or.inl rfl
      · exact Or.inr hβ
    · intro hβ
      rcases hβ with hβ_eq | hβS
      · left
        exact Fin.ext (by
          simp only [val_numRootsEquiv_symm, TauCeti.DynkinType.typeASimpleIndex_val]; omega)
      · exact Or.inr hβS

/-- A simple root index `typeASimpleIndex r ⟨x - 1, _⟩` (`1 ≤ x ≤ r`) is an inversion of
`weylProdOfSubset r hr S` (for nonconsecutive `S \subseteq [1, r]`) if and only if `x ∈ S`. -/
theorem mem_inversionsFinset_weylProdOfSubset_iff {S : Finset ℕ} (hsub : S ⊆ Finset.Icc 1 r)
    (hnc : IsNonconsecutive S) {x : ℕ} (hx1 : 1 ≤ x) (hxr : x ≤ r) :
    typeASimpleIndex r ⟨x - 1, by omega⟩ ∈
        inversionsFinset (typeARootSystem r hr) (typeABase r hr) (weylProdOfSubset r hr S) ↔
      x ∈ S := by
  have hiff : (numRootsEquiv r).symm (typeASimpleIndex r ⟨x - 1, by omega⟩) ∈
      inversionsFinset (typeARootSystem r hr) (typeABase r hr) (weylProdOfSubset r hr S) ↔
      x ∈ S := by
    rw [inversionsFinset_weylProdOfSubset r hr hsub hnc, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, val_numRootsEquiv_symm,
      TauCeti.DynkinType.typeASimpleIndex_val]
    rw [Nat.sub_add_cancel hx1]
  exact hiff

/-- Coxeter length of `weylProdOfSubset r hr S` equals `S.card` for any nonconsecutive
`S \subseteq [1, r]`. -/
theorem weylLengthTypeA_weylProdOfSubset {S : Finset ℕ} (hsub : S ⊆ Finset.Icc 1 r)
    (hnc : IsNonconsecutive S) :
    weylLengthTypeA r hr (weylProdOfSubset r hr S) = S.card := by
  induction S using Finset.induction_on with
  | empty =>
    simp
  | @insert a S ha ih =>
    have hsub' : S ⊆ Finset.Icc 1 r := (Finset.insert_subset_iff.mp hsub).2
    have hnc' : IsNonconsecutive S := hnc.subset (Finset.subset_insert a S)
    obtain ⟨hins, hnot⟩ := inversionsFinset_weylProdOfSubset_insert r hr ha hsub hnc
    rw [weylLengthTypeA, hins, Finset.card_insert_of_notMem hnot, ← weylLengthTypeA,
      ih hsub' hnc', Finset.card_insert_of_notMem ha]

/-- Sign of `weylProdOfSubset r hr S` equals `(-1) ^ S.card`. -/
theorem weylSign_weylProdOfSubset {S : Finset ℕ} (hsub : S ⊆ Finset.Icc 1 r) :
    weylSign (typeARootSystem r hr) (typeABase r hr) (weylProdOfSubset r hr S) =
      (-1 : ℤˣ) ^ S.card := by
  rw [weylProdOfSubset, map_list_prod]
  have hlen : ((S.sort (· ≤ ·)).map fun ℓ ↦
      if h : 1 ≤ ℓ ∧ ℓ ≤ r then typeASimpleRefl r hr ℓ h.1 h.2 else 1).length = S.card := by
    rw [List.length_map, Finset.length_sort]
  rw [← hlen]
  have hmem : ∀ ℓ ∈ S.sort (· ≤ ·), 1 ≤ ℓ ∧ ℓ ≤ r := fun ℓ hℓ ↦
    Finset.mem_Icc.mp (hsub ((Finset.mem_sort (· ≤ ·)).mp hℓ))
  generalize S.sort (· ≤ ·) = l at hmem ⊢
  induction l with
  | nil => simp
  | cons ℓ l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    rw [ih (fun x hx ↦ hmem x (List.mem_cons_of_mem ℓ hx))]
    congr 1
    have hℓ := hmem ℓ List.mem_cons_self
    simp only [hℓ, and_self, ↓reduceDIte]
    rw [typeASimpleRefl_def]
    exact weylSign_ofIdx (typeARootSystem r hr) (typeABase r hr) _

/-- Cut-excess `D_m(\sigma) = \sum_{\sigma(a) < m} a - \sum_{a < m} a` at cut `m`. -/
def cutExcess (σ : Equiv.Perm (Fin (r + 1))) (m : ℕ) : ℤ :=
  ((Finset.univ.filter fun a : Fin (r + 1) ↦ (σ a : ℕ) < m).sum (fun a ↦ (a : ℕ)) : ℤ) -
    ((Finset.univ.filter fun a : Fin (r + 1) ↦ (a : ℕ) < m).sum (fun a ↦ (a : ℕ)) : ℤ)

/-- Definitional unfolding of `cutExcess`. -/
theorem cutExcess_def (σ : Equiv.Perm (Fin (r + 1))) (m : ℕ) :
    cutExcess r σ m =
      ((Finset.univ.filter fun a : Fin (r + 1) ↦ (σ a : ℕ) < m).sum (fun a ↦ (a : ℕ)) : ℤ) -
        ((Finset.univ.filter fun a : Fin (r + 1) ↦ (a : ℕ) < m).sum (fun a ↦ (a : ℕ)) : ℤ) :=
  rfl

private lemma card_filter_perm_lt_eq_card_filter_lt (σ : Equiv.Perm (Fin (r + 1))) (m : ℕ) :
    (Finset.univ.filter fun a : Fin (r + 1) ↦ (σ a : ℕ) < m).card =
      (Finset.univ.filter fun a : Fin (r + 1) ↦ (a : ℕ) < m).card := by
  refine Finset.card_bij (fun a _ ↦ σ a) ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact ha
  · intro a₁ _ a₂ _ h
    exact σ.injective h
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    exact ⟨σ.symm b, by simp [hb], Equiv.apply_symm_apply σ b⟩

private lemma cutExcess_sdiff_eq (σ : Equiv.Perm (Fin (r + 1))) (m : ℕ) :
    let A := Finset.univ.filter fun a : Fin (r + 1) ↦ (σ a : ℕ) < m
    let B := Finset.univ.filter fun a : Fin (r + 1) ↦ (a : ℕ) < m
    (B \ A).card = (A \ B).card ∧
      cutExcess r σ m =
        ((A \ B).sum (fun a ↦ (a : ℕ)) : ℤ) - ((B \ A).sum (fun a ↦ (a : ℕ)) : ℤ) := by
  intro A B
  have hcard : (B \ A).card = (A \ B).card := by
    have h1 := Finset.card_sdiff_add_card_inter B A
    have h2 := Finset.card_sdiff_add_card_inter A B
    have hAB : A.card = B.card := card_filter_perm_lt_eq_card_filter_lt r σ m
    rw [Finset.inter_comm] at h1
    omega
  have hsum_eq : cutExcess r σ m =
      ((A \ B).sum (fun a ↦ (a : ℕ)) : ℤ) - ((B \ A).sum (fun a ↦ (a : ℕ)) : ℤ) := by
    have h1 := Finset.sum_sdiff (f := fun a : Fin (r + 1) ↦ (a : ℕ))
      (Finset.inter_subset_left (s₁ := A) (s₂ := B))
    have h2 := Finset.sum_sdiff (f := fun a : Fin (r + 1) ↦ (a : ℕ))
      (Finset.inter_subset_left (s₁ := B) (s₂ := A))
    rw [Finset.sdiff_inter_self_left] at h1 h2
    rw [Finset.inter_comm] at h2
    zify at h1 h2
    rw [cutExcess_def]
    change (A.sum (fun a ↦ (a : ℕ)) : ℤ) - (B.sum (fun a ↦ (a : ℕ)) : ℤ) = _
    linarith
  exact ⟨hcard, hsum_eq⟩

private lemma cutExcess_sdiff_ge_mul (σ : Equiv.Perm (Fin (r + 1))) (m : ℕ) :
    ((Finset.univ.filter fun a : Fin (r + 1) ↦ (σ a : ℕ) < m) \
        (Finset.univ.filter fun a : Fin (r + 1) ↦ (a : ℕ) < m)).card * m ≤
      ((Finset.univ.filter fun a : Fin (r + 1) ↦ (σ a : ℕ) < m) \
        (Finset.univ.filter fun a : Fin (r + 1) ↦ (a : ℕ) < m)).sum (fun a ↦ (a : ℕ)) := by
  calc _ = ((Finset.univ.filter fun a : Fin (r + 1) ↦ (σ a : ℕ) < m) \
        (Finset.univ.filter fun a : Fin (r + 1) ↦ (a : ℕ) < m)).sum (fun _ ↦ m) := by simp
    _ ≤ _ := Finset.sum_le_sum fun a ha ↦ by
        have hnot := (Finset.mem_sdiff.mp ha).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
        omega

theorem cutExcess_nonneg (σ : Equiv.Perm (Fin (r + 1))) (m : ℕ) :
    0 ≤ cutExcess r σ m := by
  obtain ⟨hcard, hsum_eq⟩ := cutExcess_sdiff_eq r σ m
  set A := Finset.univ.filter fun a : Fin (r + 1) ↦ (σ a : ℕ) < m
  set B := Finset.univ.filter fun a : Fin (r + 1) ↦ (a : ℕ) < m
  have hle_B : (B \ A).sum (fun a ↦ (a : ℕ)) ≤ (B \ A).card * m := by
    calc (B \ A).sum (fun a ↦ (a : ℕ))
        ≤ (B \ A).sum (fun _ ↦ m) := Finset.sum_le_sum fun a ha ↦ by
          have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).2
          omega
      _ = (B \ A).card * m := by simp
  have hge_A : (A \ B).card * m ≤ (A \ B).sum (fun a ↦ (a : ℕ)) := cutExcess_sdiff_ge_mul r σ m
  have hle_B' : ((B \ A).sum (fun a ↦ (a : ℕ)) : ℤ) ≤ (((A \ B).card * m : ℕ) : ℤ) := by
    rw [← hcard]
    exact_mod_cast hle_B
  have hge_A' : (((A \ B).card * m : ℕ) : ℤ) ≤ ((A \ B).sum (fun a ↦ (a : ℕ)) : ℤ) := by
    exact_mod_cast hge_A
  linarith

theorem cutExcess_eq_zero_iff (σ : Equiv.Perm (Fin (r + 1))) (m : ℕ) :
    cutExcess r σ m = 0 ↔ ∀ a : Fin (r + 1), (σ a : ℕ) < m ↔ (a : ℕ) < m := by
  obtain ⟨hcard, hsum_eq⟩ := cutExcess_sdiff_eq r σ m
  set A := Finset.univ.filter fun a : Fin (r + 1) ↦ (σ a : ℕ) < m
  set B := Finset.univ.filter fun a : Fin (r + 1) ↦ (a : ℕ) < m
  constructor
  · intro h0
    have hBA_empty : B \ A = ∅ := by
      by_contra hne
      obtain ⟨x₀, hx₀⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hx₀_lt : (x₀ : ℕ) < m := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx₀).1).2
      have hlt_B : (B \ A).sum (fun a ↦ (a : ℕ)) < (B \ A).card * m := by
        rw [← Finset.add_sum_erase _ _ hx₀]
        have herase : ((B \ A).erase x₀).sum (fun a ↦ (a : ℕ)) ≤ ((B \ A).erase x₀).card * m := by
          calc ((B \ A).erase x₀).sum (fun a ↦ (a : ℕ))
              ≤ ((B \ A).erase x₀).sum (fun _ ↦ m) := Finset.sum_le_sum fun a ha ↦ by
                have := (Finset.mem_filter.mp
                  (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase ha)).1).2
                omega
            _ = ((B \ A).erase x₀).card * m := by simp
        have hc := Finset.card_erase_add_one hx₀
        have hmul : ((B \ A).erase x₀).card * m + m = (B \ A).card * m := by
          rw [← hc]
          ring
        omega
      have hge_A : (A \ B).card * m ≤ (A \ B).sum (fun a ↦ (a : ℕ)) := cutExcess_sdiff_ge_mul r σ m
      have hlt_B' : ((B \ A).sum (fun a ↦ (a : ℕ)) : ℤ) < (((A \ B).card * m : ℕ) : ℤ) := by
        rw [← hcard]
        exact_mod_cast hlt_B
      have hge_A' : (((A \ B).card * m : ℕ) : ℤ) ≤ ((A \ B).sum (fun a ↦ (a : ℕ)) : ℤ) := by
        exact_mod_cast hge_A
      linarith
    have hAB_empty : A \ B = ∅ :=
      Finset.card_eq_zero.mp (by rw [← hcard, Finset.card_eq_zero.mpr hBA_empty])
    intro a
    constructor
    · intro ha
      by_contra hna
      have : a ∈ A \ B := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩,
        by simp [B, hna]⟩
      rw [hAB_empty] at this
      exact Finset.notMem_empty a this
    · intro ha
      by_contra hna
      have : a ∈ B \ A := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩,
        by simp [A, hna]⟩
      rw [hBA_empty] at this
      exact Finset.notMem_empty a this
  · intro hall
    have hAB : A = B := by
      ext a
      simp [A, B, hall a]
    rw [cutExcess_def]
    change (A.sum (fun a ↦ (a : ℕ)) : ℤ) - (B.sum (fun a ↦ (a : ℕ)) : ℤ) = 0
    rw [hAB, sub_self]

theorem cutExcess_eq_one_iff (σ : Equiv.Perm (Fin (r + 1))) {m : ℕ}
    (hm1 : 1 ≤ m) (hmr : m ≤ r) :
    cutExcess r σ m = 1 ↔
      (Finset.univ.filter fun a : Fin (r + 1) ↦ (σ a : ℕ) < m) =
        insert ⟨m, by omega⟩
          ((Finset.univ.filter fun a : Fin (r + 1) ↦ (a : ℕ) < m).erase ⟨m - 1, by omega⟩) := by
  obtain ⟨hcard, hsum_eq⟩ := cutExcess_sdiff_eq r σ m
  set A := Finset.univ.filter fun a : Fin (r + 1) ↦ (σ a : ℕ) < m
  set B := Finset.univ.filter fun a : Fin (r + 1) ↦ (a : ℕ) < m
  have hle_B : (B \ A).sum (fun a ↦ (a : ℕ)) ≤ (B \ A).card * (m - 1) := by
    calc (B \ A).sum (fun a ↦ (a : ℕ))
        ≤ (B \ A).sum (fun _ ↦ m - 1) := Finset.sum_le_sum fun a ha ↦ by
          have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).2
          omega
      _ = (B \ A).card * (m - 1) := by simp
  have hge_A : (A \ B).card * m ≤ (A \ B).sum (fun a ↦ (a : ℕ)) := cutExcess_sdiff_ge_mul r σ m
  constructor
  · intro h1
    rw [hsum_eq] at h1
    have hc1 : (A \ B).card = 1 := by
      have hcard_mul : (A \ B).card * m - (B \ A).card * (m - 1) = (A \ B).card := by
        rw [← hcard]
        cases hc : (B \ A).card with
        | zero => simp
        | succ n =>
          have hm' : m - (m - 1) = 1 := by omega
          calc (n + 1) * m - (n + 1) * (m - 1)
              = (n + 1) * (m - (m - 1)) := (Nat.mul_sub_left_distrib ..).symm
            _ = n + 1 := by rw [hm', mul_one]
      have hsub_le : (B \ A).card * (m - 1) ≤ (A \ B).card * m := by
        rw [← hcard]
        exact Nat.mul_le_mul_left _ (Nat.sub_le m 1)
      have hge_A' : (((A \ B).card * m : ℕ) : ℤ) ≤ ((A \ B).sum (fun a ↦ (a : ℕ)) : ℤ) := by
        exact_mod_cast hge_A
      have hle_B' : ((B \ A).sum (fun a ↦ (a : ℕ)) : ℤ) ≤ (((B \ A).card * (m - 1) : ℕ) : ℤ) := by
        exact_mod_cast hle_B
      have hcast_sub : (((A \ B).card * m - (B \ A).card * (m - 1) : ℕ) : ℤ) =
          (((A \ B).card * m : ℕ) : ℤ) - (((B \ A).card * (m - 1) : ℕ) : ℤ) :=
        Nat.cast_sub hsub_le
      have hc1_int : (((A \ B).card : ℕ) : ℤ) ≤ 1 := by
        rw [← hcard_mul, hcast_sub]
        linarith
      have hpos_int : (0 : ℤ) < (((A \ B).card : ℕ) : ℤ) := by
        by_contra hle0
        have hc0 : (A \ B).card = 0 := by omega
        have hBA0 : (B \ A).card = 0 := hcard.trans hc0
        have hsumA0 : (A \ B).sum (fun a ↦ (a : ℕ)) = 0 := by
          rw [Finset.card_eq_zero.mp hc0, Finset.sum_empty]
        have hsumB0 : (B \ A).sum (fun a ↦ (a : ℕ)) = 0 := by
          rw [Finset.card_eq_zero.mp hBA0, Finset.sum_empty]
        have hsumA0' : ((A \ B).sum (fun a ↦ (a : ℕ)) : ℤ) = 0 := by exact_mod_cast hsumA0
        have hsumB0' : ((B \ A).sum (fun a ↦ (a : ℕ)) : ℤ) = 0 := by exact_mod_cast hsumB0
        rw [hsumA0', hsumB0'] at h1
        norm_num at h1
      omega
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc1
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (hcard.trans hc1)
    have hxy : ((x : ℕ) : ℤ) - ((y : ℕ) : ℤ) = 1 := by
      simpa [hsum_eq, hx, hy] using h1
    have hx_mem : x ∈ A \ B := hx ▸ Finset.mem_singleton_self x
    have hy_mem : y ∈ B \ A := hy ▸ Finset.mem_singleton_self y
    have hxm : m ≤ (x : ℕ) := by
      have hnot := (Finset.mem_sdiff.mp hx_mem).2
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      omega
    have hym : (y : ℕ) < m := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy_mem).1).2
    have hxeq : x = ⟨m, by omega⟩ := Fin.ext (by simp; omega)
    have hyeq : y = ⟨m - 1, by omega⟩ := Fin.ext (by simp; omega)
    rw [hxeq] at hx
    rw [hyeq] at hy
    ext z
    constructor
    · intro hz
      by_cases hzB : z ∈ B
      · have hzne : z ≠ ⟨m - 1, by omega⟩ := by
          intro h; subst h
          have hmem_BA : (⟨m - 1, by omega⟩ : Fin (r + 1)) ∈ B \ A :=
            hy ▸ Finset.mem_singleton_self _
          exact (Finset.mem_sdiff.mp hmem_BA).2 hz
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzne, hzB⟩)
      · have hzAB : z ∈ A \ B := Finset.mem_sdiff.mpr ⟨hz, hzB⟩
        rw [hx, Finset.mem_singleton] at hzAB
        exact Finset.mem_insert.mpr (Or.inl hzAB)
    · intro hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · have hmem_AB : (⟨m, by omega⟩ : Fin (r + 1)) ∈ A \ B :=
          hx ▸ Finset.mem_singleton_self _
        exact (Finset.mem_sdiff.mp hmem_AB).1
      · have hzB := (Finset.mem_erase.mp hz').2
        by_contra hzA
        have hzBA : z ∈ B \ A := Finset.mem_sdiff.mpr ⟨hzB, hzA⟩
        rw [hy, Finset.mem_singleton] at hzBA
        exact (Finset.mem_erase.mp hz').1 hzBA
  · intro hA
    change (A.sum (fun a ↦ (a : ℕ)) : ℤ) - (B.sum (fun a ↦ (a : ℕ)) : ℤ) = 1
    have hm_not_B : (⟨m, by omega⟩ : Fin (r + 1)) ∉ B := by simp [B]
    have hm1_in_B : (⟨m - 1, by omega⟩ : Fin (r + 1)) ∈ B := by simp [B]; omega
    have hm_not_erase : (⟨m, by omega⟩ : Fin (r + 1)) ∉ B.erase ⟨m - 1, by omega⟩ :=
      fun h ↦ hm_not_B (Finset.mem_of_mem_erase h)
    have hsumA : A.sum (fun a ↦ (a : ℕ)) =
        m + (B.erase ⟨m - 1, by omega⟩).sum (fun a ↦ (a : ℕ)) := by
      rw [hA, Finset.sum_insert hm_not_erase]
    have hsumB : B.sum (fun a ↦ (a : ℕ)) =
        (m - 1) + (B.erase ⟨m - 1, by omega⟩).sum (fun a ↦ (a : ℕ)) := by
      rw [← Finset.add_sum_erase B _ hm1_in_B]
    zify [hm1] at hsumA hsumB
    linarith

/-- Characterization of `0 < TauCeti.kostantPartition (typeARootSystem r hr) (typeABase r hr) \xi`
in terms of nonnegative integer simple-root coordinates. -/
theorem kostantPartition_pos_iff_exists_nat_simpleRootSpan (ξ : TypeAWeightSpace r) :
    0 < TauCeti.kostantPartition (typeARootSystem r hr) (typeABase r hr) ξ ↔
      ∃ c : TypeAWeightSpace r, (∀ k, ∃ n : ℕ, c k = (n : ℚ)) ∧ ξ = simpleRootSpan r hr c := by
  constructor
  · intro hpos
    rw [TauCeti.kostantPartition_pos_iff] at hpos
    obtain ⟨d, hd⟩ := hpos
    rw [TauCeti.isKostantPartition_iff] at hd
    have hroot_pos : ∀ α : posRootsFinset (typeARootSystem r hr) (typeABase r hr),
        ∃ i j : ℕ, ∃ (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ r),
          (typeARootSystem r hr).root α.1 =
            simpleRootSpan r hr (fun k ↦
              if i ≤ (k : ℕ) + 1 ∧ (k : ℕ) + 1 ≤ j then (1 : ℚ) else 0) := by
      intro α
      obtain ⟨⟨⟨i, j⟩, hi, hij, hj⟩, heq, _⟩ := existsUnique_posRootIdx r hr α.2
      dsimp only at hi hij hj heq
      refine ⟨i, j, hi, hij, hj, ?_⟩
      have hroot : (typeARootSystem r hr).root α.1 = typeAPosRoot r hr i j hi hij hj :=
        congrArg (typeARootSystem r hr).root heq.symm
      rw [hroot, typeAPosRoot_eq_sub_stdBasis,
        typeAStdBasisWeight_sub_eq_simpleRootSpan r hr (by omega) hj]
      congr 1
      funext k
      set m : ℕ := (k : ℕ) + 1
      by_cases h1 : m ≤ j <;>
        by_cases h2 : m ≤ i - 1 <;>
        by_cases h3 : i ≤ m <;>
        simp only [h1, h2, h3, and_self, and_true, and_false, ↓reduceIte] <;>
        first | (exfalso; omega) | norm_num
    choose i j hi hij hj hroot_eq using hroot_pos
    refine ⟨fun k ↦ ((∑ α : posRootsFinset (typeARootSystem r hr) (typeABase r hr),
      d α.1 * (if i α ≤ (k : ℕ) + 1 ∧ (k : ℕ) + 1 ≤ j α then 1 else 0) : ℕ) : ℚ),
      fun k ↦ ⟨_, rfl⟩, ?_⟩
    rw [← hd.2, ← Finset.sum_coe_sort (posRootsFinset (typeARootSystem r hr) (typeABase r hr))]
    simp_rw [hroot_eq, ← Nat.cast_smul_eq_nsmul ℚ]
    have hspan_sum : ∀ (s : Finset (posRootsFinset (typeARootSystem r hr) (typeABase r hr)))
        (f : posRootsFinset (typeARootSystem r hr) (typeABase r hr) → TypeAWeightSpace r),
        (∑ x ∈ s, simpleRootSpan r hr (f x)) = simpleRootSpan r hr (∑ x ∈ s, f x) := by
      intro s f
      classical
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty, Finset.sum_empty]
        ext k
        rw [simpleRootSpan_def]
        simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, ih]
        funext k
        simp only [simpleRootSpan_def, Finset.sum_insert ha, Finset.sum_apply, Pi.add_apply,
          add_smul, Finset.sum_add_distrib]
    have hsmul_congr :
        (∑ α : posRootsFinset (typeARootSystem r hr) (typeABase r hr),
          (d α.1 : ℚ) • simpleRootSpan r hr
            (fun k : Fin (DynkinType.A r).rank ↦
              if i α ≤ (k : ℕ) + 1 ∧ (k : ℕ) + 1 ≤ j α then (1 : ℚ) else 0)) =
        ∑ α : posRootsFinset (typeARootSystem r hr) (typeABase r hr),
          simpleRootSpan r hr ((d α.1 : ℚ) •
            fun k : Fin (DynkinType.A r).rank ↦
              if i α ≤ (k : ℕ) + 1 ∧ (k : ℕ) + 1 ≤ j α then (1 : ℚ) else 0) :=
      Finset.sum_congr rfl fun α _ ↦ (simpleRootSpan_smul r hr _ _).symm
    rw [hsmul_congr, hspan_sum Finset.univ
      (fun α : posRootsFinset (typeARootSystem r hr) (typeABase r hr) ↦ (d α.1 : ℚ) •
        fun k : Fin (DynkinType.A r).rank ↦
          if i α ≤ (k : ℕ) + 1 ∧ (k : ℕ) + 1 ≤ j α then (1 : ℚ) else 0)]
    congr 1
    funext k
    rw [Finset.sum_apply]
    push_cast
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    change (d α.1 : ℚ) * (if i α ≤ (k : ℕ) + 1 ∧ (k : ℕ) + 1 ≤ j α then (1 : ℚ) else 0) = _
    simp [mul_ite]
  · rintro ⟨c, hc_nat, rfl⟩
    choose n hn using hc_nat
    let d : Fin (DynkinType.A r).numRoots → ℕ :=
      fun α ↦ if h : (α : ℕ) < r then n ((rankEquiv r).symm ⟨(α : ℕ), h⟩) else 0
    rw [TauCeti.kostantPartition_pos_iff]
    refine ⟨d, (TauCeti.isKostantPartition_iff _ _ _ _).mpr ⟨?_, ?_⟩⟩
    · intro α hα
      rw [Function.mem_support] at hα
      have hlt : (α : ℕ) < r := by
        by_contra hge
        exact hα (by simp [d, hge])
      have hsupp : α ∈ (typeABase r hr).support :=
        ((DynkinType.A r).mem_support_rationalBase (DynkinType.valid_A.mpr hr)).mpr hlt
      exact TauCeti.support_subset_posRoots (typeARootSystem r hr) (typeABase r hr) hsupp
    · have hsimple_mem : ∀ k : Fin (DynkinType.A r).rank,
          (numRootsEquiv r).symm (typeASimpleIndex r (rankEquiv r k)) ∈
            posRootsFinset (typeARootSystem r hr) (typeABase r hr) := by
        intro k
        have hsupp : (numRootsEquiv r).symm (typeASimpleIndex r (rankEquiv r k)) ∈
            (typeABase r hr).support :=
          ((DynkinType.A r).mem_support_rationalBase (DynkinType.valid_A.mpr hr)).mpr
            (by
              change _ < r
              rw [val_numRootsEquiv_symm, TauCeti.DynkinType.typeASimpleIndex_val, val_rankEquiv]
              exact k.isLt)
        exact (TauCeti.mem_posRootsFinset _ _ _).mpr
          (TauCeti.support_subset_posRoots (typeARootSystem r hr) (typeABase r hr) hsupp)
      let f_emb : Fin (DynkinType.A r).rank → Fin (DynkinType.A r).numRoots :=
        fun k ↦ (numRootsEquiv r).symm (typeASimpleIndex r (rankEquiv r k))
      have hsub_pos : Finset.univ.image f_emb ⊆
          posRootsFinset (typeARootSystem r hr) (typeABase r hr) := by
        intro α hα
        rcases Finset.mem_image.mp hα with ⟨k, _, rfl⟩
        exact hsimple_mem k
      have hinj : Set.InjOn f_emb ↑(Finset.univ : Finset (Fin (DynkinType.A r).rank)) :=
        fun k₁ _ k₂ _ h ↦ (rankEquiv r).injective
          (TauCeti.DynkinType.typeASimpleIndex_injective ((numRootsEquiv r).symm.injective h))
      rw [← Finset.sum_subset hsub_pos (fun α _ hnot ↦ by
        have hge : ¬((α : ℕ) < r) := by
          intro hlt
          apply hnot
          refine Finset.mem_image.mpr ⟨(rankEquiv r).symm ⟨(α : ℕ), hlt⟩, Finset.mem_univ _, ?_⟩
          exact Fin.ext (by
            dsimp only [f_emb]
            rw [val_numRootsEquiv_symm, TauCeti.DynkinType.typeASimpleIndex_val, val_rankEquiv,
              val_rankEquiv_symm])
        simp only [d, hge, ↓reduceDIte, zero_nsmul]),
        Finset.sum_image hinj, simpleRootSpan_def]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hval : (f_emb k : ℕ) = (k : ℕ) := by
        dsimp only [f_emb]
        rw [val_numRootsEquiv_symm, TauCeti.DynkinType.typeASimpleIndex_val, val_rankEquiv]
      have hlt_k : (f_emb k : ℕ) < r := by rw [hval]; exact k.isLt
      simp only [d, hlt_k, ↓reduceDIte]
      have hfin : (rankEquiv r).symm ⟨(f_emb k : ℕ), hlt_k⟩ = k :=
        Fin.ext (by rw [val_rankEquiv_symm, hval])
      have hroot_eq : (typeARootSystem r hr).root (f_emb k) =
          (typeARootSystem r hr).root (typeASimpleIndex r k) := by
        have hk_val : (typeASimpleIndex r (rankEquiv r k) : ℕ) = (k : ℕ) := by
          rw [TauCeti.DynkinType.typeASimpleIndex_val, val_rankEquiv]
        refine congrArg (typeARootSystem r hr).root (Fin.ext ?_)
        change (f_emb k : ℕ) = (typeASimpleIndex r (rankEquiv r k) : ℕ)
        rw [hval, hk_val]
      rw [hfin, hroot_eq, ← Nat.cast_smul_eq_nsmul ℚ, ← hn k]

theorem permOfSubset_apply_lt_iff {S : Finset ℕ} (hsub : S ⊆ Finset.Icc 1 r)
    (hnc : IsNonconsecutive S) {m : ℕ} (hm1 : 1 ≤ m) (hmr : m ≤ r) (x : Fin (r + 1)) :
    (permOfSubset r S x : ℕ) < m ↔
      if m ∈ S then
        x ∈ insert (⟨m, by omega⟩ : Fin (r + 1))
          ((Finset.univ.filter fun a : Fin (r + 1) ↦ (a : ℕ) < m).erase ⟨m - 1, by omega⟩)
      else
        (x : ℕ) < m := by
  rw [permOfSubset_apply r hsub hnc]
  simp only [apply_dite Fin.val]
  by_cases hmS : m ∈ S
  · have hnc_ne := (isNonconsecutive_iff_forall_ne _).mp hnc
    have hm1_not : m - 1 ∉ S := fun h ↦
      hnc_ne (m - 1) h m hmS (by omega)
    have hm2_not : m + 1 ∉ S := fun h ↦
      hnc_ne m hmS (m + 1) h rfl
    simp only [hmS, ↓reduceIte, Finset.mem_insert, Finset.mem_erase, Finset.mem_filter,
      Finset.mem_univ, true_and, ne_eq, Fin.ext_iff]
    generalize hxv : (x : ℕ) = xv at *
    split_ifs with h1 h2
    · have hne1 : xv + 1 ≠ m - 1 := fun heq ↦ hm1_not (heq ▸ h1)
      constructor
      · intro hlt
        right
        refine ⟨fun heq ↦ ?_, ?_⟩
        · change xv = m - 1 at heq; omega
        · omega
      · rintro (hxm | ⟨hxne, hxlt⟩)
        · exact absurd (hxm ▸ h1) hm2_not
        · omega
    · constructor
      · intro _
        by_cases hxm : xv = m
        · exact Or.inl hxm
        · have hx1 : ¬xv = m - 1 := by
            intro heq
            have hmeq : xv + 1 = m := by omega
            exact h1 (hmeq ▸ hmS)
          right; refine ⟨hx1, by omega⟩
      · rintro (hx | ⟨hxne, hxlt⟩)
        · omega
        · omega
    · constructor
      · intro hlt
        by_cases hxm : xv = m
        · exact Or.inl hxm
        · right
          have hx1 : ¬xv = m - 1 := by
            intro heq
            have hmeq : xv + 1 = m := by omega
            exact h1 (hmeq ▸ hmS)
          exact ⟨hx1, by omega⟩
      · rintro (hx | ⟨hxne, hxlt⟩)
        · exact absurd (hx ▸ hmS) h2
        · omega
  · simp only [hmS, ↓reduceIte]
    generalize hxv : (x : ℕ) = xv at *
    split_ifs with h1 h2
    · constructor
      · intro _; omega
      · intro hlt
        have hxm1 : xv ≠ m - 1 := by
          intro heq
          apply hmS
          convert h1 using 1
          omega
        omega
    · have hxm : xv ≠ m := fun heq ↦ hmS (heq ▸ h2)
      constructor
      · intro _; omega
      · intro _; omega
    · rfl

/-- Simple-root expansion of `weylProdOfSubset r hr S • (\tilde{\alpha} + \rho) - \rho - \mu`
for a nonconsecutive subset `S \subseteq [2, i-1] \cup [j+1, r-1]`. -/
theorem weylDotAction_weylProdOfSubset_sub
    {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ r) {S : Finset ℕ}
    (hsub : S ⊆ Finset.Icc 2 (i - 1) ∪ Finset.Icc (j + 1) (r - 1))
    (hnc : IsNonconsecutive S) :
    weylProdOfSubset r hr S •
        (typeAHighestRoot r hr + weylVector (typeARootSystem r hr) (typeABase r hr)) -
      weylVector (typeARootSystem r hr) (typeABase r hr) -
      typeAPosRoot r hr i j hi hij hj =
    simpleRootSpan r hr fun k ↦
      let m : ℕ := (k : ℕ) + 1
      if m ∈ (Finset.Icc 1 (i - 1) ∪ Finset.Icc (j + 1) r) \ S then (1 : ℚ) else 0 := by
  have hsub_1r : S ⊆ Finset.Icc 1 r := by
    intro x hx
    rcases Finset.mem_union.mp (hsub hx) with hx1 | hx2
    · have := Finset.mem_Icc.mp hx1
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · have := Finset.mem_Icc.mp hx2
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have h1S : 1 ∉ S := by
    intro h1
    rcases Finset.mem_union.mp (hsub h1) with h | h
    · simp at h
    · simp at h; omega
  have hrS : r ∉ S := by
    intro hr'
    rcases Finset.mem_union.mp (hsub hr') with h | h
    · simp at h; omega
    · simp at h; omega
  rw [weylDotAction_highestRoot_sub_eq_simpleRootSpan r hr (weylProdOfSubset r hr S) hi hij hj]
  congr 1
  funext k
  dsimp only
  set m : ℕ := (k : ℕ) + 1
  have hm1 : 1 ≤ m := by omega
  have hmr : m ≤ r := k.isLt
  have hperm_eq : typeAWeylPermEquiv r hr (weylProdOfSubset r hr S) = permOfSubset r S :=
    typeAWeylPermEquiv_weylProdOfSubset r hr S
  rw [hperm_eq]
  have h0 : permOfSubset r S ⟨0, Nat.succ_pos r⟩ = ⟨0, Nat.succ_pos r⟩ := by
    rw [permOfSubset_apply r hsub_1r hnc]
    simp [h1S]
  have hr_fix : permOfSubset r S ⟨r, Nat.lt_succ_self r⟩ = ⟨r, Nat.lt_succ_self r⟩ := by
    rw [permOfSubset_apply r hsub_1r hnc]
    have hr1 : r + 1 ∉ S := fun h ↦ by
      have := (Finset.mem_Icc.mp (hsub_1r h)).2
      omega
    simp [hr1, hrS]
  rw [h0, hr_fix]
  have hdiff1 : (if m ≤ r then (1 : ℚ) else 0) - (if m ≤ 0 then (1 : ℚ) else 0) = 1 := by
    split_ifs <;> first | (exfalso; omega) | norm_num
  rw [hdiff1]
  have hcut : cutExcess r (permOfSubset r S) m = if m ∈ S then 1 else 0 := by
    split_ifs with hmS
    · rw [cutExcess_eq_one_iff r (permOfSubset r S) hm1 hmr]
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hiff := permOfSubset_apply_lt_iff r hsub_1r hnc hm1 hmr x
      simp only [hmS, ↓reduceIte] at hiff
      exact hiff
    · rw [cutExcess_eq_zero_iff]
      intro x
      have hiff := permOfSubset_apply_lt_iff r hsub_1r hnc hm1 hmr x
      simp only [hmS, ↓reduceIte] at hiff
      exact hiff
  have hcut_rat : (((Finset.univ.filter fun a : Fin (r + 1) ↦
        (permOfSubset r S a : ℕ) < m).sum (fun a ↦ (a : ℕ)) : ℤ) -
      ((Finset.univ.filter fun a : Fin (r + 1) ↦ (a : ℕ) < m).sum (fun a ↦ (a : ℕ)) : ℤ) : ℚ) =
      if m ∈ S then 1 else 0 := by
    have hcut' : (cutExcess r (permOfSubset r S) m : ℚ) = if m ∈ S then 1 else 0 := by
      rw [hcut]
      split_ifs <;> simp
    unfold cutExcess at hcut'
    rw [Int.cast_sub] at hcut'
    exact hcut'
  rw [hcut_rat]
  by_cases hmS : m ∈ S
  · have hnot_ij : ¬(i ≤ m ∧ m ≤ j) := by
      rcases Finset.mem_union.mp (hsub hmS) with h | h <;> simp at h <;> omega
    have hnot_diff : m ∉ (Finset.Icc 1 (i - 1) ∪ Finset.Icc (j + 1) r) \ S := by simp [hmS]
    simp [hmS, hnot_ij, hnot_diff]
  · simp only [hmS, ↓reduceIte, Finset.mem_sdiff, Finset.mem_union, Finset.mem_Icc,
      not_false_eq_true, and_true]
    split_ifs <;> first | (exfalso; omega) | norm_num

/-- Predicate asserting that `ω` is a reduced word for `w` in the simple reflections
`s_1, ..., s_r` of `typeARootSystem r hr`. -/
def IsReducedWordTypeA (w : (typeARootSystem r hr).weylGroup)
    (ω : List (typeARootSystem r hr).weylGroup) : Prop :=
  (∀ s ∈ ω, ∃ (m : ℕ) (hm1 : 1 ≤ m) (hmr : m ≤ r), s = typeASimpleRefl r hr m hm1 hmr) ∧
    ω.prod = w ∧ ω.length = weylLengthTypeA r hr w

/-- Definitional unfolding of `IsReducedWordTypeA`. -/
theorem isReducedWordTypeA_def (w : (typeARootSystem r hr).weylGroup)
    (ω : List (typeARootSystem r hr).weylGroup) :
    IsReducedWordTypeA r hr w ω ↔
      (∀ s ∈ ω, ∃ (m : ℕ) (hm1 : 1 ≤ m) (hmr : m ≤ r), s = typeASimpleRefl r hr m hm1 hmr) ∧
        ω.prod = w ∧ ω.length = weylLengthTypeA r hr w :=
  Iff.rfl

/-- Predicate asserting that the simple reflection `s_m` (`1 ≤ m ≤ r`) appears in some reduced
word of `w`. -/
def containsSimpleReflTypeA (w : (typeARootSystem r hr).weylGroup) (m : ℕ)
    (hm1 : 1 ≤ m) (hmr : m ≤ r) : Prop :=
  ∃ ω : List (typeARootSystem r hr).weylGroup,
    IsReducedWordTypeA r hr w ω ∧ typeASimpleRefl r hr m hm1 hmr ∈ ω

/-- Definitional unfolding of `containsSimpleReflTypeA`. -/
theorem containsSimpleReflTypeA_def (w : (typeARootSystem r hr).weylGroup) (m : ℕ)
    (hm1 : 1 ≤ m) (hmr : m ≤ r) :
    containsSimpleReflTypeA r hr w m hm1 hmr ↔
      ∃ ω : List (typeARootSystem r hr).weylGroup,
        IsReducedWordTypeA r hr w ω ∧ typeASimpleRefl r hr m hm1 hmr ∈ ω :=
  Iff.rfl

/-- Distinct indices in `{1, ..., r}` produce distinct simple reflections `s_m`. -/
theorem typeASimpleRefl_eq_iff {m₁ m₂ : ℕ} (hm1₁ : 1 ≤ m₁) (hmr₁ : m₁ ≤ r)
    (hm1₂ : 1 ≤ m₂) (hmr₂ : m₂ ≤ r) :
    typeASimpleRefl r hr m₁ hm1₁ hmr₁ = typeASimpleRefl r hr m₂ hm1₂ hmr₂ ↔ m₁ = m₂ := by
  constructor
  · intro heq
    have hperm := congrArg (typeAWeylPermEquiv r hr) heq
    simp only [typeASimpleRefl_def, typeAWeylPermEquiv_def,
      typeARationalWeylGroupEquiv_ofIdx_typeASimpleIndex] at hperm
    have happ := congrFun (congrArg DFunLike.coe hperm) (⟨m₁ - 1, by omega⟩ : Fin r).castSucc
    rw [Equiv.swap_apply_left] at happ
    have hval := congrArg Fin.val happ
    simp only [Equiv.swap_apply_def, Fin.ext_iff, apply_ite Fin.val, Fin.val_castSucc,
      Fin.val_succ] at hval
    split_ifs at hval <;> omega
  · rintro rfl
    rfl

/-- `weylLengthTypeA r hr w` agrees with the Coxeter length of `w` in
`TauCeti.weylCoxeterSystem (typeARootSystem r hr) (typeABase r hr)`. -/
theorem weylLengthTypeA_eq_coxeterLength (w : (typeARootSystem r hr).weylGroup) :
    weylLengthTypeA r hr w =
      (TauCeti.weylCoxeterSystem (typeARootSystem r hr) (typeABase r hr)).length w := by
  rw [weylLengthTypeA, card_inversionsFinset, length_weylCoxeterSystem_eq]

/-- Comparison between `IsReducedWordTypeA` and reduced words in
`TauCeti.weylCoxeterSystem (typeARootSystem r hr) (typeABase r hr)`. -/
theorem isReducedWordTypeA_iff_weylCoxeterSystem (w : (typeARootSystem r hr).weylGroup)
    (ω : List (typeARootSystem r hr).weylGroup) :
    IsReducedWordTypeA r hr w ω ↔
      ∃ l : List (typeABase r hr).support,
        (TauCeti.weylCoxeterSystem (typeARootSystem r hr) (typeABase r hr)).IsReduced l ∧
        TauCeti.wordProd (typeARootSystem r hr) (typeABase r hr) l = w ∧
        ω = l.map (fun i ↦ RootPairing.weylGroup.ofIdx (typeARootSystem r hr) i.1) := by
  constructor
  · rintro ⟨hsimple, hprod, hlen⟩
    have hex_l : ∃ l : List (typeABase r hr).support,
        ω = l.map (fun i ↦ RootPairing.weylGroup.ofIdx (typeARootSystem r hr) i.1) := by
      clear hprod hlen
      induction ω with
      | nil => exact ⟨[], rfl⟩
      | cons s ω' ih =>
        obtain ⟨m, hm1, hmr, rfl⟩ := hsimple s List.mem_cons_self
        obtain ⟨l', hl'⟩ := ih fun t ht ↦ hsimple t (List.mem_cons_of_mem _ ht)
        have hi : (numRootsEquiv r).symm (typeASimpleIndex r ⟨m - 1, by omega⟩) ∈
            (typeABase r hr).support :=
          ((DynkinType.A r).mem_support_rationalBase (DynkinType.valid_A.mpr hr)).mpr
            (by
              change _ < r
              rw [val_numRootsEquiv_symm, TauCeti.DynkinType.typeASimpleIndex_val]
              omega)
        refine ⟨⟨(numRootsEquiv r).symm (typeASimpleIndex r ⟨m - 1, by omega⟩), hi⟩ :: l', ?_⟩
        rw [List.map_cons, ← hl', typeASimpleRefl_def]
        rfl
    obtain ⟨l, rfl⟩ := hex_l
    have hl_prod : TauCeti.wordProd (typeARootSystem r hr) (typeABase r hr) l = w := by
      rw [RootPairing.Base.wordProd_def]
      exact hprod
    refine ⟨l, ?_, hl_prod, rfl⟩
    rw [isReduced_weylCoxeterSystem_iff, hl_prod]
    rw [List.length_map, weylLengthTypeA, card_inversionsFinset] at hlen
    exact hlen.symm
  · rintro ⟨l, hl_red, hl_prod, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · intro s hs
      rcases List.mem_map.mp hs with ⟨i, _, rfl⟩
      have hi_lt : (i.1 : ℕ) < r := by
        change (i.1 : ℕ) < (DynkinType.A r).rank
        exact ((DynkinType.A r).mem_support_rationalBase (DynkinType.valid_A.mpr hr)).mp i.2
      refine ⟨(i.1 : ℕ) + 1, by omega, by omega, ?_⟩
      have hidx : ((numRootsEquiv r).symm (typeASimpleIndex r ⟨(i.1 : ℕ) + 1 - 1, by omega⟩) :
          Fin (DynkinType.A r).numRoots) = i.1 :=
        Fin.ext (by
          simp only [val_numRootsEquiv_symm, TauCeti.DynkinType.typeASimpleIndex_val]; omega)
      rw [typeASimpleRefl_def]
      exact congrArg (RootPairing.weylGroup.ofIdx (typeARootSystem r hr)) hidx.symm
    · rw [← RootPairing.Base.wordProd_def]
      exact hl_prod
    · rw [List.length_map, weylLengthTypeA, card_inversionsFinset, ← hl_prod]
      exact ((isReduced_weylCoxeterSystem_iff _ _ _).mp hl_red).symm

/-- Every element `w` of `(typeARootSystem r hr).weylGroup` admits a reduced word. -/
theorem exists_isReducedWordTypeA (w : (typeARootSystem r hr).weylGroup) :
    ∃ ω : List (typeARootSystem r hr).weylGroup, IsReducedWordTypeA r hr w ω := by
  obtain ⟨l, hred, hprod⟩ :=
    (TauCeti.weylCoxeterSystem (typeARootSystem r hr) (typeABase r hr)).exists_isReduced w
  rw [weylCoxeterSystem_wordProd] at hprod
  exact ⟨l.map (fun i ↦ RootPairing.weylGroup.ofIdx (typeARootSystem r hr) i.1),
    (isReducedWordTypeA_iff_weylCoxeterSystem r hr w _).mpr ⟨l, hred, hprod.symm, rfl⟩⟩

/-- Membership of a simple reflection `s_m` in some reduced word of `w` is equivalent to
membership in every reduced word of `w`. -/
theorem containsSimpleReflTypeA_iff_forall_reducedWord
    {w : (typeARootSystem r hr).weylGroup} {m : ℕ} (hm1 : 1 ≤ m) (hmr : m ≤ r) :
    containsSimpleReflTypeA r hr w m hm1 hmr ↔
      ∀ ω, IsReducedWordTypeA r hr w ω → typeASimpleRefl r hr m hm1 hmr ∈ ω := by
  constructor
  · rintro ⟨ω₁, hω₁, hmem₁⟩ ω₂ hω₂
    obtain ⟨l₁, hl₁_red, hl₁_prod, rfl⟩ :=
      (isReducedWordTypeA_iff_weylCoxeterSystem r hr w ω₁).mp hω₁
    obtain ⟨l₂, _, hl₂_prod, rfl⟩ :=
      (isReducedWordTypeA_iff_weylCoxeterSystem r hr w ω₂).mp hω₂
    rcases List.mem_map.mp hmem₁ with ⟨i₀, hi₀_mem, hi₀_eq⟩
    let cs := TauCeti.weylCoxeterSystem (typeARootSystem r hr) (typeABase r hr)
    let J : Set (typeABase r hr).support := {i | i ∈ l₂}
    have hwJ : cs.wordProd l₁ ∈ cs.parabolic J := by
      have hprod_eq : cs.wordProd l₁ = cs.wordProd l₂ := by
        simp only [cs, weylCoxeterSystem_wordProd, hl₁_prod, hl₂_prod]
      rw [hprod_eq]
      exact cs.wordProd_mem_parabolic fun _ h ↦ h
    have hsi : cs.simple i₀ ∈ cs.parabolic J :=
      cs.simple_mem_parabolic_of_isReduced l₁ hl₁_red hwJ i₀ hi₀_mem
    have hi₀_l₂ : i₀ ∈ l₂ := cs.simple_mem_parabolic_iff.mp hsi
    exact List.mem_map.mpr ⟨i₀, hi₀_l₂, hi₀_eq⟩
  · intro hall
    obtain ⟨ω, hω⟩ := exists_isReducedWordTypeA r hr w
    exact ⟨ω, hω, hall ω hω⟩

/-- The canonical sorted list of simple reflections `s_\ell` (`\ell ∈ S`) is a reduced word
for `weylProdOfSubset r hr S` whenever `S \subseteq [1, r]` is nonconsecutive. -/
theorem isReducedWordTypeA_weylProdOfSubset {S : Finset ℕ} (hsub : S ⊆ Finset.Icc 1 r)
    (hnc : IsNonconsecutive S) :
    IsReducedWordTypeA r hr (weylProdOfSubset r hr S)
      ((S.sort (· ≤ ·)).map fun ℓ ↦
        if h : 1 ≤ ℓ ∧ ℓ ≤ r then typeASimpleRefl r hr ℓ h.1 h.2 else 1) := by
  refine ⟨?_, rfl, ?_⟩
  · intro s hs
    rcases List.mem_map.mp hs with ⟨ℓ, hℓ, rfl⟩
    have hℓ_icc := Finset.mem_Icc.mp (hsub ((Finset.mem_sort (· ≤ ·)).mp hℓ))
    exact ⟨ℓ, hℓ_icc.1, hℓ_icc.2, dite_eq_left ⟨hℓ_icc.1, hℓ_icc.2⟩⟩
  · rw [List.length_map, Finset.length_sort, weylLengthTypeA_weylProdOfSubset r hr hsub hnc]

/-- If a word `ω` in the simple reflections `s_1, ..., s_r` spells `w` and omits `s_x`, then the
simple root `\alpha_x` is not an inversion of `w`. -/
theorem not_mem_inversionsFinset_of_word_not_mem
    {w : (typeARootSystem r hr).weylGroup} {ω : List (typeARootSystem r hr).weylGroup}
    (hsimple : ∀ s ∈ ω, ∃ (m : ℕ) (hm1 : 1 ≤ m) (hmr : m ≤ r), s = typeASimpleRefl r hr m hm1 hmr)
    (hprod : ω.prod = w) {x : ℕ} (hx1 : 1 ≤ x) (hxr : x ≤ r)
    (hnot : typeASimpleRefl r hr x hx1 hxr ∉ ω) :
    typeASimpleIndex r ⟨x - 1, by omega⟩ ∉
      inversionsFinset (typeARootSystem r hr) (typeABase r hr) w := by
  have hω_lt : ∀ (ω' : List (typeARootSystem r hr).weylGroup),
      (∀ s ∈ ω', ∃ (m : ℕ) (hm1 : 1 ≤ m) (hmr : m ≤ r), s = typeASimpleRefl r hr m hm1 hmr) →
      typeASimpleRefl r hr x hx1 hxr ∉ ω' →
      ∀ a : Fin (r + 1), (typeAWeylPermEquiv r hr ω'.prod a : ℕ) < x ↔ (a : ℕ) < x := by
    intro ω'
    induction ω' with
    | nil =>
      intro _ _ a
      rw [List.prod_nil, map_one, Equiv.Perm.coe_one, id_eq]
    | cons s l ih =>
      intro hs hnot_cons a
      obtain ⟨m, hm1, hmr, rfl⟩ := hs s List.mem_cons_self
      have hne : m ≠ x := by
        rintro rfl
        exact hnot_cons List.mem_cons_self
      have ih_a := ih (fun t ht ↦ hs t (List.mem_cons_of_mem _ ht))
        (fun hmem ↦ hnot_cons (List.mem_cons_of_mem _ hmem)) a
      rw [List.prod_cons, map_mul, Equiv.Perm.mul_apply]
      have hs_perm : typeAWeylPermEquiv r hr (typeASimpleRefl r hr m hm1 hmr) =
          Equiv.swap (⟨m - 1, by omega⟩ : Fin r).castSucc (⟨m - 1, by omega⟩ : Fin r).succ := by
        simp only [typeASimpleRefl_def, typeAWeylPermEquiv_def,
          typeARationalWeylGroupEquiv_ofIdx_typeASimpleIndex]
      rw [hs_perm]
      have hswap : ∀ b : Fin (r + 1),
          (Equiv.swap (⟨m - 1, by omega⟩ : Fin r).castSucc
            (⟨m - 1, by omega⟩ : Fin r).succ b : ℕ) < x ↔ (b : ℕ) < x := by
        intro b
        simp only [Equiv.swap_apply_def, Fin.ext_iff, apply_ite Fin.val, Fin.val_castSucc,
          Fin.val_succ]
        split_ifs <;> omega
      exact (hswap _).trans ih_a
  have hlt_iff := hprod ▸ hω_lt ω hsimple hnot
  let α : Fin (DynkinType.A r).numRoots := typeASimpleIndex r ⟨x - 1, by omega⟩
  let β : Fin (DynkinType.A r).numRoots := (typeARootSystem r hr).weylGroupToPerm w α
  have h1 : (typeAIndexEquiv r).symm α =
      ⟨(⟨x - 1, by omega⟩, ⟨x, by omega⟩), by simp [Fin.ext_iff]; omega⟩ := by
    dsimp only [α]
    rw [typeAIndexEquiv_symm_typeASimpleIndex]
    refine Subtype.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;> simp; omega
  have h2 := typeAIndexEquiv_symm_typeARootPermHom_apply r
    (typeARationalWeylGroupEquiv r hr w)
    ⟨(⟨x - 1, by omega⟩, ⟨x, by omega⟩), by simp [Fin.ext_iff]; omega⟩
  rw [typeARootPermHom_typeARationalWeylGroupEquiv r hr, ← typeAWeylPermEquiv_def,
    ← h1, Equiv.apply_symm_apply] at h2
  have h2' : ((typeAIndexEquiv r).symm β).val =
      ((typeAWeylPermEquiv r hr w) ((typeAIndexEquiv r).symm α).val.1,
       (typeAWeylPermEquiv r hr w) ((typeAIndexEquiv r).symm α).val.2) := h2
  rw [h1] at h2'
  have hlt_lt : (((typeAIndexEquiv r).symm β).val.1 : ℕ) <
      (((typeAIndexEquiv r).symm β).val.2 : ℕ) := by
    have hfst := congrArg (fun p : Fin (r + 1) × Fin (r + 1) ↦ (p.1 : ℕ)) h2'
    have hsnd := congrArg (fun p : Fin (r + 1) × Fin (r + 1) ↦ (p.2 : ℕ)) h2'
    dsimp only at hfst hsnd
    rw [hfst, hsnd]
    have hlt1 := (hlt_iff ⟨x - 1, by omega⟩).mpr (by change x - 1 < x; omega)
    have hlt2 := mt (hlt_iff ⟨x, by omega⟩).mp (by change ¬(x < x); omega)
    omega
  have hβ_eq : β = typeAPosRootIdx r
      ((((typeAIndexEquiv r).symm β).val.1 : ℕ) + 1)
      (((typeAIndexEquiv r).symm β).val.2 : ℕ)
      (by omega) (by omega)
      (Nat.lt_succ_iff.mp ((typeAIndexEquiv r).symm β).val.2.isLt) := by
    apply (typeAIndexEquiv r).symm.injective
    rw [typeAPosRootIdx_def, Equiv.symm_apply_apply]
    refine Subtype.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;> simp
  have hβ_pos : (typeABase r hr).IsPos β := by
    rw [hβ_eq]
    exact (mem_posRoots _ _ _).mp
      ((mem_posRootsFinset _ _ _).mp (typeAPosRootIdx_mem_posRootsFinset r hr _ _ _))
  intro hmem
  have hmem' : (numRootsEquiv r).symm (typeASimpleIndex r ⟨x - 1, by omega⟩) ∈
      inversionsFinset (typeARootSystem r hr) (typeABase r hr) w := hmem
  rw [mem_inversionsFinset, mem_inversions] at hmem'
  exact hmem'.2 hβ_pos

/-- For nonconsecutive `S \subseteq [1, r]` and `1 \le x \le r`, a reduced word `ω` of
`weylProdOfSubset r hr S` contains `s_x` if and only if `x \in S`. -/
theorem mem_reducedWord_weylProdOfSubset_iff {S : Finset ℕ} (hsub : S ⊆ Finset.Icc 1 r)
    (hnc : IsNonconsecutive S) {x : ℕ} (hx1 : 1 ≤ x) (hxr : x ≤ r)
    {ω : List (typeARootSystem r hr).weylGroup}
    (hω : IsReducedWordTypeA r hr (weylProdOfSubset r hr S) ω) :
    typeASimpleRefl r hr x hx1 hxr ∈ ω ↔ x ∈ S := by
  constructor
  · intro hmem
    have hcont : containsSimpleReflTypeA r hr (weylProdOfSubset r hr S) x hx1 hxr :=
      ⟨ω, hω, hmem⟩
    have hcanon := isReducedWordTypeA_weylProdOfSubset r hr hsub hnc
    have hmem_canon :=
      (containsSimpleReflTypeA_iff_forall_reducedWord r hr hx1 hxr).mp hcont _ hcanon
    rcases List.mem_map.mp hmem_canon with ⟨ℓ, hℓ, hℓ_eq⟩
    have hℓ_mem : ℓ ∈ S := (Finset.mem_sort (· ≤ ·)).mp hℓ
    have hℓ_icc := Finset.mem_Icc.mp (hsub hℓ_mem)
    simp only [hℓ_icc, and_self, ↓reduceDIte, typeASimpleRefl_eq_iff] at hℓ_eq
    rwa [← hℓ_eq]
  · intro hx
    have hinv := (mem_inversionsFinset_weylProdOfSubset_iff r hr hsub hnc hx1 hxr).mpr hx
    by_contra hnot
    exact not_mem_inversionsFinset_of_word_not_mem r hr hω.1 hω.2.1 hx1 hxr hnot hinv

/-- For nonconsecutive `S \subseteq [1, r]` and `1 \le x \le r`,
`containsSimpleReflTypeA r hr (weylProdOfSubset r hr S) x hx1 hxr` holds iff `x \in S`. -/
theorem containsSimpleReflTypeA_weylProdOfSubset_iff {S : Finset ℕ}
    (hsub : S ⊆ Finset.Icc 1 r) (hnc : IsNonconsecutive S) {x : ℕ}
    (hx1 : 1 ≤ x) (hxr : x ≤ r) :
    containsSimpleReflTypeA r hr (weylProdOfSubset r hr S) x hx1 hxr ↔ x ∈ S := by
  constructor
  · rintro ⟨ω, hω, hmem⟩
    exact (mem_reducedWord_weylProdOfSubset_iff r hr hsub hnc hx1 hxr hω).mp hmem
  · intro hx
    have hcanon := isReducedWordTypeA_weylProdOfSubset r hr hsub hnc
    exact ⟨_, hcanon,
      (mem_reducedWord_weylProdOfSubset_iff r hr hsub hnc hx1 hxr hcanon).mpr hx⟩

/-- For nonconsecutive `S \subseteq [1, r]` and `1 \le x \le r`, `s_x` belongs to every reduced
word of `weylProdOfSubset r hr S` if and only if `x \in S`. -/
theorem forall_reducedWord_mem_weylProdOfSubset_iff {S : Finset ℕ}
    (hsub : S ⊆ Finset.Icc 1 r) (hnc : IsNonconsecutive S) {x : ℕ}
    (hx1 : 1 ≤ x) (hxr : x ≤ r) :
    (∀ ω, IsReducedWordTypeA r hr (weylProdOfSubset r hr S) ω →
      typeASimpleRefl r hr x hx1 hxr ∈ ω) ↔ x ∈ S := by
  rw [← containsSimpleReflTypeA_iff_forall_reducedWord r hr hx1 hxr]
  exact containsSimpleReflTypeA_weylProdOfSubset_iff r hr hsub hnc hx1 hxr

end TypeASubsetAction

end Papers.arxiv_2312_09986
