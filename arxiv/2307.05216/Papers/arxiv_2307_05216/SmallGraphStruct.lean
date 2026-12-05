module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maximilien Gadouleau, David C. Kutner,
   "Words fixing the kernel network and maximum independent sets in graphs", arXiv:2307.05216
   (v1), https://arxiv.org/abs/2307.05216. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Contraction
public import PaperLib.Combinatorics.SimpleGraph.IntervalGraph.Basic
public import Papers.arxiv_2307_05216.BadCycles
public import Papers.arxiv_2307_05216.PermisBasic

import Mathlib.Data.Fintype.Card


/-!
# Structural Reductions for Graphs on at Most Seven Vertices and Interval-Graph Erratum

This module provides the structural decomposition lemmas needed for Theorem 4(1) of Maximilien
Gadouleau and David C. Kutner, *"Words fixing the kernel network and maximum independent sets in
graphs"* (`arXiv:2307.05216v1`), together with the formal counterexample to the Section 4.1 remark
that all interval graphs are comparability graphs.

## Main declarations

- `Papers.arxiv_2307_05216.hasPermis_of_isEmpty`
- `Papers.arxiv_2307_05216.hasPermis_of_subsingleton`
- `Papers.arxiv_2307_05216.isPermis_of_card_le_two`
- `Papers.arxiv_2307_05216.hasPermis_of_card_le_two`
- `Papers.arxiv_2307_05216.hasPermis_of_exists_disjoint_cut`
- `Papers.arxiv_2307_05216.hasPermis_of_exists_complete_cut`
- `Papers.arxiv_2307_05216.hasPermis_of_forall_card_sub_two_le_degree`
- `Papers.arxiv_2307_05216.hasPermis_of_exists_twin`
- `Papers.arxiv_2307_05216.isPermis_of_degree_one_hereditary`
- `Papers.arxiv_2307_05216.erratumIntervalGraph`
- `Papers.arxiv_2307_05216.erratum_interval_not_comparability`

## Source correspondence

- Section 4.1 (`short_version.tex:448`): `erratumIntervalGraph`,
  `erratum_interval_not_comparability`.
- Section 4.1, Theorem 4(1): structural reductions for small
  graphs (`|V| ≤ 2`, cuts, high-degree, twins, and degree-1 hereditary reduction).

## Formalization Notes

Section 4.1 (`short_version.tex:448`) states that interval graphs are comparability graphs.
`erratum_interval_not_comparability` exhibits a `7`-vertex counterexample (`erratumIntervalGraph`)
satisfying `IsIntervalGraph ∧ ¬ IsComparabilityGraph`.
-/

public section

namespace Papers.arxiv_2307_05216

open SimpleGraph

/-! ### 1. Base Cases (`|V| ≤ 2`), Disjoint/Complete Cuts, and Twin Reduction -/

section StructuralReductions

variable {V : Type*}

/-- Every graph on an empty vertex type has a permis (namely `[]`). -/
theorem hasPermis_of_isEmpty [IsEmpty V] (G : SimpleGraph V) : HasPermis G := by
  refine ⟨[], ⟨List.nodup_nil, fun v ↦ isEmptyElim v⟩, fun x ↦ ?_⟩
  rw [mem_fixedPoints_kernelNet_iff_isIndepDominatingSet]
  exact ⟨fun u _ v _ _ _ ↦ isEmptyElim u, fun v _ ↦ isEmptyElim v⟩

/-- Every graph on a subsingleton vertex type has a permis. -/
theorem hasPermis_of_subsingleton [Subsingleton V] (G : SimpleGraph V) : HasPermis G := by
  have hG : G = ⊥ := Subsingleton.elim _ _
  rw [hG]
  exact hasPermis_bot

/-- Every graph on at most `2` vertices has a permis, and in fact every permutation word of `V`
fixes `kernelNet G`. -/
theorem isPermis_of_card_le_two [Finite V] (hcard : Nat.card V ≤ 2) (G : SimpleGraph V)
    {w : List V} (hw : IsPermutationWord w) : IsPermis G w := by
  classical
  cases nonempty_fintype V
  have hfc : Fintype.card V ≤ 2 := by simpa [Nat.card_eq_fintype_card] using hcard
  refine ⟨hw, fun x ↦ ?_⟩
  rw [mem_fixedPoints_kernelNet_iff_isIndepDominatingSet]
  refine ⟨hw.prefixes x, fun v hv ↦ ?_⟩
  by_contra! hno
  let y := updateWord (kernelNet G) w x
  have hv' : v ∉ ones y := hv
  have hno' : ∀ u ∈ ones y, ¬ G.Adj v u := hno
  obtain ⟨w₁, w₂, hw_split⟩ := List.append_of_mem (hw.mem v)
  have hnodup' : (w₁ ++ v :: w₂).Nodup := hw_split ▸ hw.nodup
  have hdisj := List.nodup_append.mp hnodup'
  have hv_w₂ : v ∉ visited w₂ := (List.nodup_cons.mp hdisj.2.1).1
  have hw_len : w.length = Fintype.card V := by
    have hto : w.toFinset = Finset.univ := by ext u; simp [hw.mem u]
    rw [← Finset.card_univ, ← hto, List.toFinset_card_of_nodup hw.nodup]
  have hw₂_le : w₂.length ≤ 1 := by
    have hlen : w₁.length + (w₂.length + 1) = w.length := by
      rw [hw_split, List.length_append, List.length_cons]
    omega
  have hy_v : y v = kernelNet G (updateWord (kernelNet G) w₁ x) v := by
    dsimp [y]
    rw [hw_split, updateWord_append, updateWord_cons,
      updateWord_apply_of_not_mem_visited hv_w₂, updateVertex_self]
  have hy_v_false : y v = false := Bool.eq_false_iff.mpr hv'
  rw [hy_v_false] at hy_v
  obtain ⟨u, hadj, hu_mid⟩ := kernelNet_eq_false_iff.mp hy_v.symm
  have huv : u ≠ v := (G.ne_of_adj hadj).symm
  have hu_not_y : u ∉ ones y := fun hu ↦ hno' u hu hadj
  have hu_false : y u = false := Bool.eq_false_iff.mpr hu_not_y
  have hu_w₂ : u ∈ w₂ := by
    by_contra hu_not_w₂
    have hu_not_vw₂ : u ∉ visited (v :: w₂) := by
      simp only [visited_cons, Set.mem_insert_iff, mem_visited_iff, not_or]
      exact ⟨huv, hu_not_w₂⟩
    have hyu_eq : y u = updateWord (kernelNet G) w₁ x u := by
      dsimp [y]
      rw [hw_split, updateWord_append, updateWord_apply_of_not_mem_visited hu_not_vw₂]
    rw [hu_false, hu_mid] at hyu_eq
    exact Bool.false_ne_true hyu_eq
  have hw₂_eq : w₂ = [u] := by
    rcases w₂ with _ | ⟨a, (_ | _)⟩
    · simp at hu_w₂
    · simp only [List.mem_singleton] at hu_w₂; subst hu_w₂; rfl
    · simp at hw₂_le
  have hyu_eq : y u = kernelNet G (updateWord (kernelNet G) (w₁ ++ [v]) x) u := by
    dsimp [y]
    rw [hw_split, hw₂_eq, show w₁ ++ v :: [u] = (w₁ ++ [v]) ++ [u] by simp,
      updateWord_append, updateWord_singleton, updateVertex_self]
  rw [hu_false] at hyu_eq
  obtain ⟨z, hadj_uz, hz_eq⟩ := kernelNet_eq_false_iff.mp hyu_eq.symm
  have hzu : z ≠ u := (G.ne_of_adj hadj_uz).symm
  have hzv : z ≠ v := by
    intro hzv'
    have hz_v_eq : updateWord (kernelNet G) (w₁ ++ [v]) x v = kernelNet G
        (updateWord (kernelNet G) w₁ x) v := by
      rw [updateWord_append, updateWord_singleton, updateVertex_self]
    rw [← hy_v] at hz_v_eq
    rw [hzv', hz_v_eq] at hz_eq
    exact Bool.false_ne_true hz_eq
  have : 3 ≤ Fintype.card V := by
    have hcard_fin : ({v, u, z} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hzu.symm]
      · simp [huv.symm, hzv.symm]
    calc
      3 = ({v, u, z} : Finset V).card := hcard_fin.symm
      _ ≤ Finset.univ.card := Finset.card_le_univ _
      _ = Fintype.card V := rfl
  omega

/-- Every finite graph on at most `2` vertices has a permis. -/
theorem hasPermis_of_card_le_two [Finite V] (hcard : Nat.card V ≤ 2) (G : SimpleGraph V) :
    HasPermis G := by
  classical
  cases nonempty_fintype V
  let w : List V := Finset.univ.toList
  have hw : IsPermutationWord w :=
    ⟨Finset.nodup_toList _, fun v ↦ Finset.mem_toList.mpr (Finset.mem_univ v)⟩
  exact ⟨w, isPermis_of_card_le_two hcard G hw⟩

/-- If `S : Set V` separates `G` with no edges between `S` and `Sᶜ`, and both induced subgraphs
`G.induce S` and `G.induce Sᶜ` have a permis, then `G` has a permis. -/
theorem hasPermis_of_exists_disjoint_cut {G : SimpleGraph V} {S : Set V}
    (hcut : ∀ u ∈ S, ∀ v ∉ S, ¬ G.Adj u v)
    (hS : HasPermis (G.induce S)) (hSc : HasPermis (G.induce Sᶜ)) :
    HasPermis G := by
  classical
  let eEquiv : V ≃ S ⊕ (Sᶜ : Set V) :=
    { toFun := fun v ↦ if hv : v ∈ S then Sum.inl ⟨v, hv⟩ else Sum.inr ⟨v, hv⟩
      invFun := Sum.elim Subtype.val Subtype.val
      left_inv := fun v ↦ by by_cases hv : v ∈ S <;> simp [hv]
      right_inv := by
        rintro (⟨u, hu⟩ | ⟨v, hv⟩)
        · simp [hu]
        · have hv' : v ∉ S := hv
          simp [hv'] }
  have heS : ∀ {x : V} (hx : x ∈ S), eEquiv x = Sum.inl ⟨x, hx⟩ := fun hx ↦ by simp [eEquiv, hx]
  have heSc : ∀ {x : V} (hx : x ∉ S), eEquiv x = Sum.inr ⟨x, hx⟩ := fun hx ↦ by simp [eEquiv, hx]
  let e : G ≃g (G.induce S) ⊕g (G.induce Sᶜ) :=
    { toEquiv := eEquiv
      map_rel_iff' := fun {u v} ↦ by
        by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
        · rw [heS hu, heS hv]; simp
        · rw [heS hu, heSc hv]
          exact iff_of_false (by simp) (hcut u hu v hv)
        · rw [heSc hu, heS hv]
          exact iff_of_false (by simp) fun hadj ↦ hcut v hv u hu hadj.symm
        · rw [heSc hu, heSc hv]; simp }
  exact (Iso.hasPermis_iff e).mpr (hasPermis_sum hS hSc)

/-- If `S : Set V` is nonempty and `Sᶜ` is nonempty with every vertex of `S` adjacent to every
vertex of `Sᶜ`, and both `G.induce S` and `G.induce Sᶜ` have a permis, then `G` has a permis. -/
theorem hasPermis_of_exists_complete_cut {G : SimpleGraph V} {S : Set V}
    (hne : S.Nonempty) (hnec : Sᶜ.Nonempty)
    (hcut : ∀ u ∈ S, ∀ v ∉ S, G.Adj u v)
    (hS : HasPermis (G.induce S)) (hSc : HasPermis (G.induce Sᶜ)) :
    HasPermis G := by
  classical
  have : Nonempty S := hne.to_subtype
  have : Nonempty (Sᶜ : Set V) := hnec.to_subtype
  let eEquiv : V ≃ S ⊕ (Sᶜ : Set V) :=
    { toFun := fun v ↦ if hv : v ∈ S then Sum.inl ⟨v, hv⟩ else Sum.inr ⟨v, hv⟩
      invFun := Sum.elim Subtype.val Subtype.val
      left_inv := fun v ↦ by by_cases hv : v ∈ S <;> simp [hv]
      right_inv := by
        rintro (⟨u, hu⟩ | ⟨v, hv⟩)
        · simp [hu]
        · have hv' : v ∉ S := hv
          simp [hv'] }
  have heS : ∀ {x : V} (hx : x ∈ S), eEquiv x = Sum.inl ⟨x, hx⟩ := fun hx ↦ by simp [eEquiv, hx]
  have heSc : ∀ {x : V} (hx : x ∉ S), eEquiv x = Sum.inr ⟨x, hx⟩ := fun hx ↦ by simp [eEquiv, hx]
  let e : G ≃g (G.induce S).join (G.induce Sᶜ) :=
    { toEquiv := eEquiv
      map_rel_iff' := fun {u v} ↦ by
        by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
        · rw [heS hu, heS hv]; simp
        · rw [heS hu, heSc hv]
          simp [hcut u hu v hv]
        · rw [heSc hu, heS hv]
          simp [(hcut v hv u hu).symm]
        · rw [heSc hu, heSc hv]; simp }
  exact (Iso.hasPermis_iff e).mpr (hasPermis_join hS hSc)

private lemma hasPermis_induce_of_fin_lt [Fintype V] {G : SimpleGraph V}
    (ih : ∀ m < Fintype.card V, ∀ H : SimpleGraph (Fin m), HasPermis H)
    (S : Set V) [Fintype S] (hS_lt : Fintype.card S < Fintype.card V) :
    HasPermis (G.induce S) := by
  let m := Fintype.card S
  let e : S ≃ Fin m := Fintype.equivFinOfCardEq rfl
  let H : SimpleGraph (Fin m) := (G.induce S).comap e.symm
  have hiso : G.induce S ≃g H :=
    { toEquiv := e
      map_rel_iff' := fun {a b} ↦ by simp [H] }
  exact (Iso.hasPermis_iff hiso).mpr (ih m hS_lt H)

/-- Transport a `HasPermis` result on a `Fintype` vertex type `V` from smaller `Fin m` graphs
via a disjoint cut. -/
theorem hasPermis_of_exists_disjoint_cut_ind [Fintype V] {G : SimpleGraph V} {S : Set V}
    (hne : S.Nonempty) (hnec : Sᶜ.Nonempty)
    (hcut : ∀ u ∈ S, ∀ v ∉ S, ¬ G.Adj u v)
    (ih : ∀ m < Fintype.card V, ∀ H : SimpleGraph (Fin m), HasPermis H) :
    HasPermis G := by
  classical
  have hS_lt : Fintype.card S < Fintype.card V := by
    obtain ⟨w, hw⟩ := hnec
    exact Fintype.card_lt_of_injective_of_notMem (Subtype.val : S → V) Subtype.val_injective
      (by rintro ⟨⟨x, hx⟩, rfl⟩; exact hw hx)
  have hSc_lt : Fintype.card (Sᶜ : Set V) < Fintype.card V := by
    obtain ⟨w, hw⟩ := hne
    exact Fintype.card_lt_of_injective_of_notMem (Subtype.val : (Sᶜ : Set V) → V)
      Subtype.val_injective (by rintro ⟨⟨x, hx⟩, rfl⟩; exact hx hw)
  exact hasPermis_of_exists_disjoint_cut hcut
    (hasPermis_induce_of_fin_lt ih S hS_lt)
    (hasPermis_induce_of_fin_lt ih Sᶜ hSc_lt)

/-- Transport a `HasPermis` result on a `Fintype` vertex type `V` from smaller `Fin m` graphs
via a complete cut. -/
theorem hasPermis_of_exists_complete_cut_ind [Fintype V] {G : SimpleGraph V} {S : Set V}
    (hne : S.Nonempty) (hnec : Sᶜ.Nonempty)
    (hcut : ∀ u ∈ S, ∀ v ∉ S, G.Adj u v)
    (ih : ∀ m < Fintype.card V, ∀ H : SimpleGraph (Fin m), HasPermis H) :
    HasPermis G := by
  classical
  have hS_lt : Fintype.card S < Fintype.card V := by
    obtain ⟨w, hw⟩ := hnec
    exact Fintype.card_lt_of_injective_of_notMem (Subtype.val : S → V) Subtype.val_injective
      (by rintro ⟨⟨x, hx⟩, rfl⟩; exact hw hx)
  have hSc_lt : Fintype.card (Sᶜ : Set V) < Fintype.card V := by
    obtain ⟨w, hw⟩ := hne
    exact Fintype.card_lt_of_injective_of_notMem (Subtype.val : (Sᶜ : Set V) → V)
      Subtype.val_injective (by rintro ⟨⟨x, hx⟩, rfl⟩; exact hx hw)
  exact hasPermis_of_exists_complete_cut hne hnec hcut
    (hasPermis_induce_of_fin_lt ih S hS_lt)
    (hasPermis_induce_of_fin_lt ih Sᶜ hSc_lt)

/-- If every vertex of `G` has degree at least `Fintype.card V - 2`, then `G` has a permis
provided all graphs on strictly fewer vertices have a permis. -/
theorem hasPermis_of_forall_card_sub_two_le_degree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (hdeg : ∀ v : V, Fintype.card V - 2 ≤ G.degree v)
    (ih : ∀ m < Fintype.card V, ∀ H : SimpleGraph (Fin m), HasPermis H) :
    HasPermis G := by
  classical
  by_cases h2 : Fintype.card V ≤ 2
  · exact hasPermis_of_card_le_two (by simpa [Nat.card_eq_fintype_card] using h2) G
  have h3 : 3 ≤ Fintype.card V := by omega
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
  by_cases huniv : ∀ w : V, w ≠ v₀ → G.Adj v₀ w
  · let S : Set V := {v₀}
    obtain ⟨w, hw⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card V) v₀
    refine hasPermis_of_exists_complete_cut_ind (S := S) ⟨v₀, rfl⟩ ⟨w, hw⟩
      (fun u hu z hz ↦ ?_) ih
    rw [show u = v₀ from hu]
    exact huniv z hz
  · push Not at huniv
    obtain ⟨v₁, hv₁_ne, hnadj⟩ := huniv
    let S : Set V := {v₀, v₁}
    have hne : S.Nonempty := ⟨v₀, Or.inl rfl⟩
    let T : Finset V := (Finset.univ.erase v₀).erase v₁
    have hT_card : T.card = Fintype.card V - 2 := by
      have hv₁_mem : v₁ ∈ Finset.univ.erase v₀ := Finset.mem_erase.mpr ⟨hv₁_ne, Finset.mem_univ _⟩
      rw [Finset.card_erase_of_mem hv₁_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ]
      omega
    have hT_pos : 0 < T.card := by omega
    obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp hT_pos
    have hnec : Sᶜ.Nonempty := ⟨w₀, by
      simp only [T, Finset.mem_erase, Finset.mem_univ, and_true] at hw₀
      simp [S, hw₀.1, hw₀.2]⟩
    have hnb₀ : G.neighborFinset v₀ = T := by
      refine Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) (by rw [hT_card]; exact hdeg v₀)
      rw [mem_neighborFinset] at hz
      have hzv₀ : z ≠ v₀ := (G.ne_of_adj hz).symm
      have hzv₁ : z ≠ v₁ := fun h ↦ hnadj (h ▸ hz)
      exact Finset.mem_erase.mpr ⟨hzv₁, Finset.mem_erase.mpr ⟨hzv₀, Finset.mem_univ _⟩⟩
    have hnb₁ : G.neighborFinset v₁ = T := by
      refine Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) (by rw [hT_card]; exact hdeg v₁)
      rw [mem_neighborFinset] at hz
      have hzv₁ : z ≠ v₁ := (G.ne_of_adj hz).symm
      have hzv₀ : z ≠ v₀ := fun h ↦ hnadj (h ▸ hz.symm)
      exact Finset.mem_erase.mpr ⟨hzv₁, Finset.mem_erase.mpr ⟨hzv₀, Finset.mem_univ _⟩⟩
    refine hasPermis_of_exists_complete_cut_ind hne hnec (fun u hu z hz ↦ ?_) ih
    have hzT : z ∈ T := by
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
      exact Finset.mem_erase.mpr ⟨hz.2, Finset.mem_erase.mpr ⟨hz.1, Finset.mem_univ _⟩⟩
    rcases hu with rfl | rfl
    · exact (mem_neighborFinset G u z).mp (hnb₀ ▸ hzT)
    · exact (mem_neighborFinset G u z).mp (hnb₁ ▸ hzT)

/-- If `G` has a pair of twin vertices `u ≠ v` (`∀ w ≠ u, w ≠ v → (G.Adj u w ↔ G.Adj v w)`),
then `G` has a permis provided all graphs on `Fintype.card V - 1` vertices have a permis. -/
theorem hasPermis_of_exists_twin [Fintype V] {G : SimpleGraph V} {u v : V}
    (huv : u ≠ v) (htwin : ∀ w : V, w ≠ u → w ≠ v → (G.Adj u w ↔ G.Adj v w))
    (ih : ∀ H : SimpleGraph (Fin (Fintype.card V - 1)), HasPermis H) :
    HasPermis G := by
  classical
  let I := {x : V // x ≠ v}
  let u' : I := ⟨u, huv⟩
  let Q : SimpleGraph I := G.deleteVertex v
  let F : I → Type := fun x ↦ {b : Bool // b = false ∨ x = u'}
  let H : ∀ x : I, SimpleGraph (F x) := fun x ↦
    { Adj := fun a b ↦ a ≠ b ∧ G.Adj u v
      symm := ⟨fun _ _ ⟨hne, hadj⟩ ↦ ⟨hne.symm, hadj⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  have : ∀ x : I, Nonempty (F x) := fun x ↦ ⟨⟨false, Or.inl rfl⟩⟩
  have hF_card : ∀ x : I, Nat.card (F x) ≤ 2 := fun x ↦ by
    rw [Nat.card_eq_fintype_card]
    have hinj : Function.Injective (Subtype.val : F x → Bool) := Subtype.val_injective
    calc
      Fintype.card (F x) ≤ Fintype.card Bool := Fintype.card_le_of_injective _ hinj
      _ = 2 := rfl
  have hH_perm : ∀ x : I, HasPermis (H x) := fun x ↦ hasPermis_of_card_le_two (hF_card x) (H x)
  have hQ_perm : HasPermis Q := by
    have hc : Fintype.card I = Fintype.card V - 1 := by
      simp [I]
    let eQ : I ≃ Fin (Fintype.card V - 1) := Fintype.equivFinOfCardEq hc
    let Q' : SimpleGraph (Fin (Fintype.card V - 1)) := Q.comap eQ.symm
    have hiso : Q ≃g Q' := ⟨eQ, fun {a b} ↦ by simp [Q']⟩
    exact (Iso.hasPermis_iff hiso).mpr (ih Q')
  let eEquiv : V ≃ Σ x : I, F x :=
    { toFun := fun x ↦
        if hx : x = v then ⟨u', ⟨true, Or.inr rfl⟩⟩
        else ⟨⟨x, hx⟩, ⟨false, Or.inl rfl⟩⟩
      invFun := fun
        | ⟨x, ⟨false, _⟩⟩ => x.1
        | ⟨_, ⟨true, _⟩⟩ => v
      left_inv := fun x ↦ by by_cases hx : x = v <;> simp [hx]
      right_inv := by
        rintro ⟨x, ⟨b, hb⟩⟩
        cases b
        · simp [x.2]
        · simp only [Bool.true_eq_false, false_or] at hb
          subst hb
          simp [u'] }
  have hev : eEquiv v = ⟨u', ⟨true, Or.inr rfl⟩⟩ := by simp [eEquiv]
  have hene : ∀ {x : V} (hx : x ≠ v), eEquiv x = ⟨⟨x, hx⟩, ⟨false, Or.inl rfl⟩⟩ := fun hx ↦ by
    simp [eEquiv, hx]
  let e : G ≃g Q.subst H :=
    { toEquiv := eEquiv
      map_rel_iff' := fun {a b} ↦ by
        by_cases ha : a = v <;> by_cases hb : b = v
        · subst a b
          simp [hev]
        · subst a
          rw [hev, hene hb]
          by_cases hbu : b = u
          · have hsub : (⟨b, hb⟩ : I) = u' := Subtype.ext hbu
            rw [hsub]
            change (Q.subst H).Adj ⟨u', ⟨true, Or.inr rfl⟩⟩ ⟨u', ⟨false, Or.inl rfl⟩⟩ ↔ G.Adj v b
            rw [subst_adj_mk_same, hbu]
            refine ⟨fun ⟨_, h⟩ ↦ h.symm, fun hadj ↦ ⟨?_, hadj.symm⟩⟩
            intro h
            have : (true : Bool) = false := congrArg Subtype.val h
            cases this
          · have hne : u' ≠ ⟨b, hb⟩ := fun h ↦ hbu (congrArg Subtype.val h).symm
            rw [subst_adj_mk_of_ne hne]
            change G.Adj u b ↔ G.Adj v b
            exact htwin b hbu hb
        · subst b
          rw [hene ha, hev]
          by_cases hau : a = u
          · have hsub : (⟨a, ha⟩ : I) = u' := Subtype.ext hau
            rw [hsub]
            change (Q.subst H).Adj ⟨u', ⟨false, Or.inl rfl⟩⟩ ⟨u', ⟨true, Or.inr rfl⟩⟩ ↔ G.Adj a v
            rw [subst_adj_mk_same, hau]
            refine ⟨fun ⟨_, h⟩ ↦ h, fun hadj ↦ ⟨?_, hadj⟩⟩
            intro h
            have : (false : Bool) = true := congrArg Subtype.val h
            cases this
          · have hne : (⟨a, ha⟩ : I) ≠ u' := fun h ↦ hau (congrArg Subtype.val h)
            rw [subst_adj_mk_of_ne hne]
            change G.Adj a u ↔ G.Adj a v
            rw [adj_comm, G.adj_comm a v]
            exact htwin a hau ha
        · rw [hene ha, hene hb]
          by_cases hab : a = b
          · subst hab
            simp [H]
          · have hne : (⟨a, ha⟩ : I) ≠ ⟨b, hb⟩ := fun h ↦ hab (congrArg Subtype.val h)
            rw [subst_adj_mk_of_ne hne]
            rfl }
  exact (Iso.hasPermis_iff e).mpr (hasPermis_subst hQ_perm hH_perm)

end StructuralReductions

/-! ### 2. Degree-1 Vertex Reduction (`[v₁, v₀] ++ w'`) -/

section DegreeOneReduction

variable {V : Type*}

private lemma updateWord_map_subtype_of_false {G : SimpleGraph V} {v₀ v₁ : V}
    (hnb : ∀ w : V, G.Adj v₀ w ↔ w = v₁) (S : Set V)
    (hS : S = {v : V | v ≠ v₀ ∧ v ≠ v₁}) :
    ∀ (L : List S) {z : V → Bool}, z v₁ = false →
      ∀ s : S, updateWord (kernelNet G) (L.map Subtype.val) z s.1 =
        updateWord (kernelNet (G.induce S)) L (fun t ↦ z t.1) s := by
  intro L
  induction L with
  | nil => intro z _ s; rfl
  | cons a L ih =>
    intro z hzv1 s
    rw [List.map_cons, updateWord_cons, updateWord_cons]
    let z' := updateVertex (kernelNet G) a.1 z
    have ha01 : a.1 ≠ v₀ ∧ a.1 ≠ v₁ := by simpa [hS] using a.2
    have ha0 : a.1 ≠ v₀ := ha01.1
    have ha1 : a.1 ≠ v₁ := ha01.2
    have hzv1' : z' v₁ = false := by
      dsimp only [z']
      rw [updateVertex_of_ne (kernelNet G) z ha1.symm, hzv1]
    have hk : kernelNet G z a.1 = kernelNet (G.induce S) (fun t ↦ z t.1) a := by
      rw [Bool.eq_iff_iff, kernelNet_eq_true_iff, kernelNet_eq_true_iff]
      refine ⟨fun h t hadj ↦ h t.1 hadj, fun h w hadj ↦ ?_⟩
      by_cases hw0 : w = v₀
      · subst hw0
        exact False.elim (ha1 ((hnb a.1).mp hadj.symm))
      · by_cases hw1 : w = v₁
        · subst hw1; exact hzv1
        · exact h ⟨w, by rw [hS]; exact ⟨hw0, hw1⟩⟩ hadj
    have hslice : (fun t : S ↦ z' t.1) =
        updateVertex (kernelNet (G.induce S)) a (fun t ↦ z t.1) := by
      funext t
      dsimp only [z']
      by_cases hta : t = a
      · subst hta
        rw [updateVertex_self, updateVertex_self, hk]
      · have hval : t.1 ≠ a.1 := fun h ↦ hta (Subtype.ext h)
        rw [updateVertex_of_ne (kernelNet G) z hval,
          updateVertex_of_ne (kernelNet (G.induce S)) _ hta]
    rw [ih hzv1' s, hslice]

private lemma updateWord_map_subtype_of_true {G : SimpleGraph V} {v₀ v₁ : V}
    (hnb : ∀ w : V, G.Adj v₀ w ↔ w = v₁) (S : Set V)
    (hS : S = {v : V | v ≠ v₀ ∧ v ≠ v₁}) (B : Set S)
    (hB : B = {s : S | ¬ G.Adj v₁ s.1}) :
    ∀ (L : List S) {z : V → Bool}, z v₁ = true → (∀ u : V, G.Adj v₁ u → z u = false) →
      (∀ u : V, G.Adj v₁ u → updateWord (kernelNet G) (L.map Subtype.val) z u = false) ∧
      (∀ b : B, updateWord (kernelNet G) (L.map Subtype.val) z b.1.1 =
        updateWord (kernelNet ((G.induce S).induce B)) (restrictWord B L)
          (fun t ↦ z t.1.1) b) := by
  intro L
  induction L with
  | nil =>
    intro z _ hzero
    refine ⟨hzero, fun b ↦ rfl⟩
  | cons a L ih =>
    intro z hzv1 hzero
    let z' := updateVertex (kernelNet G) a.1 z
    have ha01 : a.1 ≠ v₀ ∧ a.1 ≠ v₁ := by simpa [hS] using a.2
    have ha0 : a.1 ≠ v₀ := ha01.1
    have ha1 : a.1 ≠ v₁ := ha01.2
    have hzv1' : z' v₁ = true := by
      dsimp only [z']
      rw [updateVertex_of_ne (kernelNet G) z ha1.symm, hzv1]
    have hzero' : ∀ u : V, G.Adj v₁ u → z' u = false := by
      intro u hadj
      by_cases hua : u = a.1
      · subst hua
        dsimp only [z']
        rw [updateVertex_self, kernelNet_eq_false_iff]
        exact ⟨v₁, hadj.symm, hzv1⟩
      · dsimp only [z']
        rw [updateVertex_of_ne (kernelNet G) z hua]
        exact hzero u hadj
    obtain ⟨ih1, ih2⟩ := ih hzv1' hzero'
    refine ⟨by simpa [List.map_cons, updateWord_cons] using ih1, fun b ↦ ?_⟩
    rw [List.map_cons, updateWord_cons]
    by_cases haB : a ∈ B
    · rw [restrictWord_cons_of_mem haB, updateWord_cons]
      have ha_nadj : ¬ G.Adj v₁ a.1 := by simpa [hB] using haB
      have hk : kernelNet G z a.1 =
          kernelNet ((G.induce S).induce B) (fun t : B ↦ z t.1.1) ⟨a, haB⟩ := by
        rw [Bool.eq_iff_iff, kernelNet_eq_true_iff, kernelNet_eq_true_iff]
        refine ⟨fun h t hadj ↦ h t.1.1 hadj, fun h w hadj ↦ ?_⟩
        by_cases hw0 : w = v₀
        · subst hw0
          exact False.elim (ha1 ((hnb a.1).mp hadj.symm))
        · by_cases hw1 : w = v₁
          · subst hw1
            exact False.elim (ha_nadj hadj.symm)
          · let wS : S := ⟨w, by rw [hS]; exact ⟨hw0, hw1⟩⟩
            by_cases hwB : wS ∈ B
            · exact h ⟨wS, hwB⟩ hadj
            · have hw_adj1 : G.Adj v₁ w := by
                have := hwB
                rw [hB] at this
                exact Classical.not_not.mp this
              exact hzero w hw_adj1
      have hslice : (fun t : B ↦ z' t.1.1) =
          updateVertex (kernelNet ((G.induce S).induce B)) ⟨a, haB⟩ (fun t : B ↦ z t.1.1) := by
        funext t
        dsimp only [z']
        by_cases htb : t = ⟨a, haB⟩
        · subst htb
          rw [updateVertex_self, updateVertex_self, hk]
        · have hval : t.1.1 ≠ a.1 := fun h ↦ htb (Subtype.ext (Subtype.ext h))
          rw [updateVertex_of_ne (kernelNet G) z hval,
            updateVertex_of_ne (kernelNet ((G.induce S).induce B)) _ htb]
      rw [ih2 b, hslice]
    · rw [restrictWord_cons_of_not_mem haB]
      have hslice : (fun t : B ↦ z' t.1.1) = (fun t : B ↦ z t.1.1) := by
        funext t
        have hval : t.1.1 ≠ a.1 := fun h ↦ haB (Subtype.ext h ▸ t.2)
        dsimp only [z']
        rw [updateVertex_of_ne (kernelNet G) z hval]
      rw [ih2 b, hslice]

/-- **Degree-1 vertex reduction**: if `v₀` has unique neighbor `v₁` in `G`,
`S := {v | v ≠ v₀ ∧ v ≠ v₁}`, `B := {s : S | ¬ G.Adj v₁ s.1}`, and `w' : List S` is a permis of
`G.induce S` whose restriction `restrictWord B w'` is also a permis of `(G.induce S).induce B`,
then `v₁ :: v₀ :: w'.map Subtype.val` is a permis of `G`. -/
theorem isPermis_of_degree_one_hereditary {G : SimpleGraph V} {v₀ v₁ : V}
    (hv_ne : v₀ ≠ v₁) (hnb : ∀ w : V, G.Adj v₀ w ↔ w = v₁)
    (w' : List ({v : V | v ≠ v₀ ∧ v ≠ v₁} : Set V))
    (hw'_perm : IsPermis (G.induce ({v : V | v ≠ v₀ ∧ v ≠ v₁} : Set V)) w')
    (hw'_sub : IsPermis ((G.induce ({v : V | v ≠ v₀ ∧ v ≠ v₁} : Set V)).induce
      ({s : ({v : V | v ≠ v₀ ∧ v ≠ v₁} : Set V) | ¬ G.Adj v₁ s.1} : Set _))
      (restrictWord ({s : ({v : V | v ≠ v₀ ∧ v ≠ v₁} : Set V) | ¬ G.Adj v₁ s.1} : Set _) w')) :
    IsPermis G (v₁ :: v₀ :: w'.map Subtype.val) := by
  classical
  have hperm_w : IsPermutationWord (v₁ :: v₀ :: w'.map Subtype.val) := by
    refine ⟨?_, fun u ↦ ?_⟩
    · rw [List.nodup_cons, List.nodup_cons]
      refine ⟨?_, fun hu0 ↦ ?_, hw'_perm.isPermutationWord.nodup.map Subtype.val_injective⟩
      · simp only [List.mem_cons, List.mem_map, not_or]
        refine ⟨hv_ne.symm, fun ⟨s, _, hs⟩ ↦ s.2.2 hs⟩
      · obtain ⟨s, _, hs⟩ := List.mem_map.mp hu0
        exact s.2.1 hs
    · by_cases hu1 : u = v₁
      · subst hu1; simp
      · by_cases hu0 : u = v₀
        · subst hu0; simp
        · right; right
          exact List.mem_map.mpr ⟨⟨u, ⟨hu0, hu1⟩⟩, hw'_perm.isPermutationWord.mem _, rfl⟩
  refine ⟨hperm_w, fun x ↦ ?_⟩
  rw [mem_fixedPoints_kernelNet_iff_isIndepDominatingSet]
  let x₁ := updateVertex (kernelNet G) v₁ x
  let x₂ := updateVertex (kernelNet G) v₀ x₁
  let y := updateWord (kernelNet G) (w'.map Subtype.val) x₂
  change G.IsIndepDominatingSet (ones y)
  have hv1_not : v₁ ∉ visited (w'.map Subtype.val) := by
    simp only [mem_visited_iff, List.mem_map, not_exists, not_and]
    intro s _ hs
    exact s.2.2 hs
  have hv0_not : v₀ ∉ visited (w'.map Subtype.val) := by
    simp only [mem_visited_iff, List.mem_map, not_exists, not_and]
    intro s _ hs
    exact s.2.1 hs
  have hx2_v1 : x₂ v₁ = x₁ v₁ := updateVertex_of_ne (kernelNet G) x₁ hv_ne.symm
  have hx2_v0 : x₂ v₀ = !(x₁ v₁) := by
    dsimp only [x₂]
    rw [updateVertex_self]
    cases hx1 : x₁ v₁
    · simp only [Bool.not_false]
      rw [kernelNet_eq_true_iff]
      intro u hadj
      rw [(hnb u).mp hadj]
      exact hx1
    · simp only [Bool.not_true]
      rw [kernelNet_eq_false_iff]
      exact ⟨v₁, (hnb v₁).mpr rfl, hx1⟩
  have hy_v1 : y v₁ = x₁ v₁ := by
    dsimp only [y]
    rw [updateWord_apply_of_not_mem_visited hv1_not, hx2_v1]
  have hy_v0 : y v₀ = !(x₁ v₁) := by
    dsimp only [y]
    rw [updateWord_apply_of_not_mem_visited hv0_not, hx2_v0]
  have hx2_S : ∀ s : ({v : V | v ≠ v₀ ∧ v ≠ v₁} : Set V), x₂ s.1 = x s.1 := fun s ↦ by
    dsimp only [x₂, x₁]
    rw [updateVertex_of_ne (kernelNet G) _ s.2.1, updateVertex_of_ne (kernelNet G) _ s.2.2]
  cases hx1 : x₁ v₁
  · have hsim := updateWord_map_subtype_of_false hnb {v : V | v ≠ v₀ ∧ v ≠ v₁} rfl w'
      (hx2_v1.trans hx1)
    have hfixS : (G.induce ({v : V | v ≠ v₀ ∧ v ≠ v₁} : Set V)).IsIndepDominatingSet
        (ones (updateWord (kernelNet (G.induce ({v : V | v ≠ v₀ ∧ v ≠ v₁} : Set V))) w'
          (fun t ↦ x₂ t.1))) :=
      mem_fixedPoints_kernelNet_iff_isIndepDominatingSet.mp (hw'_perm.fixes _)
    have honesS : ∀ s : ({v : V | v ≠ v₀ ∧ v ≠ v₁} : Set V),
        s ∈ ones (updateWord (kernelNet (G.induce ({v : V | v ≠ v₀ ∧ v ≠ v₁} : Set V))) w'
          (fun t ↦ x₂ t.1)) ↔ s.1 ∈ ones y := fun s ↦ by
      simp only [mem_ones_iff, y, hsim s]
    refine ⟨fun u hu v hv huv hadj ↦ ?_, fun u hu ↦ ?_⟩
    · have hu1 : u ≠ v₁ := fun h ↦ by
        rw [h, mem_ones_iff, hy_v1, hx1] at hu
        cases hu
      have hv1 : v ≠ v₁ := fun h ↦ by
        rw [h, mem_ones_iff, hy_v1, hx1] at hv
        cases hv
      by_cases hu0 : u = v₀
      · subst hu0
        exact hv1 ((hnb v).mp hadj)
      · by_cases hv0 : v = v₀
        · subst hv0
          exact hu1 ((hnb u).mp hadj.symm)
        · exact hfixS.isIndepSet ((honesS ⟨u, hu0, hu1⟩).mpr hu)
            ((honesS ⟨v, hv0, hv1⟩).mpr hv) (fun h ↦ huv (congrArg Subtype.val h)) hadj
    · have hu0 : u ≠ v₀ := fun h ↦ by
        apply hu
        rw [h, mem_ones_iff, hy_v0, hx1]
        rfl
      by_cases hu1 : u = v₁
      · subst u
        refine ⟨v₀, ?_, ((hnb v₁).mpr rfl).symm⟩
        rw [mem_ones_iff, hy_v0, hx1]
        rfl
      · have huS : ⟨u, hu0, hu1⟩ ∉
            ones (updateWord (kernelNet (G.induce ({v : V | v ≠ v₀ ∧ v ≠ v₁} : Set V))) w'
              (fun t ↦ x₂ t.1)) := by
          rwa [honesS]
        obtain ⟨t, ht, hadj⟩ := hfixS.isDominatingSet ⟨u, hu0, hu1⟩ huS
        exact ⟨t.1, (honesS t).mp ht, hadj⟩
  · have hx2_zero : ∀ u : V, G.Adj v₁ u → x₂ u = false := by
      intro u hadj
      by_cases huv0 : u = v₀
      · subst u
        rw [hx2_v0, hx1]
        rfl
      · have huv1 : u ≠ v₁ := (G.ne_of_adj hadj).symm
        rw [hx2_S ⟨u, huv0, huv1⟩]
        have hk1 : kernelNet G x v₁ = true := by
          dsimp only [x₁] at hx1
          rwa [updateVertex_self] at hx1
        exact kernelNet_eq_true_iff.mp hk1 u hadj
    obtain ⟨hy_zero, hy_B⟩ := updateWord_map_subtype_of_true hnb {v : V | v ≠ v₀ ∧ v ≠ v₁} rfl
      {s : ({v : V | v ≠ v₀ ∧ v ≠ v₁} : Set V) | ¬ G.Adj v₁ s.1} rfl w'
      (hx2_v1.trans hx1) hx2_zero
    have hfixB : ((G.induce ({v : V | v ≠ v₀ ∧ v ≠ v₁} : Set V)).induce
        {s : ({v : V | v ≠ v₀ ∧ v ≠ v₁} : Set V) | ¬ G.Adj v₁ s.1}).IsIndepDominatingSet
        (ones (updateWord (kernelNet ((G.induce ({v : V | v ≠ v₀ ∧ v ≠ v₁} : Set V)).induce
          {s : ({v : V | v ≠ v₀ ∧ v ≠ v₁} : Set V) | ¬ G.Adj v₁ s.1}))
          (restrictWord {s : ({v : V | v ≠ v₀ ∧ v ≠ v₁} : Set V) | ¬ G.Adj v₁ s.1} w')
          (fun t ↦ x₂ t.1.1))) :=
      mem_fixedPoints_kernelNet_iff_isIndepDominatingSet.mp (hw'_sub.fixes _)
    have honesB : ∀ b : ({s : ({v : V | v ≠ v₀ ∧ v ≠ v₁} : Set V) | ¬ G.Adj v₁ s.1} : Set _),
        b ∈ ones (updateWord (kernelNet ((G.induce ({v : V | v ≠ v₀ ∧ v ≠ v₁} : Set V)).induce
          {s : ({v : V | v ≠ v₀ ∧ v ≠ v₁} : Set V) | ¬ G.Adj v₁ s.1}))
          (restrictWord {s : ({v : V | v ≠ v₀ ∧ v ≠ v₁} : Set V) | ¬ G.Adj v₁ s.1} w')
          (fun t ↦ x₂ t.1.1)) ↔ b.1.1 ∈ ones y := fun b ↦ by
      simp only [mem_ones_iff, y, hy_B b]
    refine ⟨fun u hu v hv huv hadj ↦ ?_, fun u hu ↦ ?_⟩
    · have hu0 : u ≠ v₀ := fun h ↦ by
        rw [h, mem_ones_iff, hy_v0, hx1] at hu
        cases hu
      have hv0 : v ≠ v₀ := fun h ↦ by
        rw [h, mem_ones_iff, hy_v0, hx1] at hv
        cases hv
      by_cases hu1 : u = v₁
      · subst u
        have hfv := hy_zero v hadj
        rw [mem_ones_iff] at hv
        exact Bool.false_ne_true (hfv.symm.trans hv)
      · by_cases hv1 : v = v₁
        · subst v
          have hfu := hy_zero u hadj.symm
          rw [mem_ones_iff] at hu
          exact Bool.false_ne_true (hfu.symm.trans hu)
        · have huB : ⟨u, hu0, hu1⟩ ∈
              ({s : ({v : V | v ≠ v₀ ∧ v ≠ v₁} : Set V) | ¬ G.Adj v₁ s.1} : Set _) :=
            fun hadj1 ↦ by
              have hfu := hy_zero u hadj1
              rw [mem_ones_iff] at hu
              exact Bool.false_ne_true (hfu.symm.trans hu)
          have hvB : ⟨v, hv0, hv1⟩ ∈
              ({s : ({v : V | v ≠ v₀ ∧ v ≠ v₁} : Set V) | ¬ G.Adj v₁ s.1} : Set _) :=
            fun hadj1 ↦ by
              have hfv := hy_zero v hadj1
              rw [mem_ones_iff] at hv
              exact Bool.false_ne_true (hfv.symm.trans hv)
          exact hfixB.isIndepSet ((honesB ⟨⟨u, hu0, hu1⟩, huB⟩).mpr hu)
            ((honesB ⟨⟨v, hv0, hv1⟩, hvB⟩).mpr hv)
            (fun h ↦ huv (congrArg Subtype.val (congrArg Subtype.val h))) hadj
    · have hu1 : u ≠ v₁ := fun h ↦ by
        apply hu
        rw [h, mem_ones_iff, hy_v1, hx1]
      by_cases hu0 : u = v₀
      · subst u
        refine ⟨v₁, ?_, (hnb v₁).mpr rfl⟩
        rw [mem_ones_iff, hy_v1, hx1]
      · by_cases hadj1 : G.Adj v₁ u
        · refine ⟨v₁, ?_, hadj1.symm⟩
          rw [mem_ones_iff, hy_v1, hx1]
        · have huB : (⟨u, hu0, hu1⟩ : ({v : V | v ≠ v₀ ∧ v ≠ v₁} : Set V)) ∈
              ({s : ({v : V | v ≠ v₀ ∧ v ≠ v₁} : Set V) | ¬ G.Adj v₁ s.1} : Set _) := hadj1
          have hu_not : (⟨⟨u, hu0, hu1⟩, huB⟩ :
              ({s : ({v : V | v ≠ v₀ ∧ v ≠ v₁} : Set V) | ¬ G.Adj v₁ s.1} : Set _)) ∉
              ones (updateWord (kernelNet ((G.induce ({v : V | v ≠ v₀ ∧ v ≠ v₁} : Set V)).induce
                {s : ({v : V | v ≠ v₀ ∧ v ≠ v₁} : Set V) | ¬ G.Adj v₁ s.1}))
                (restrictWord {s : ({v : V | v ≠ v₀ ∧ v ≠ v₁} : Set V) | ¬ G.Adj v₁ s.1} w')
                (fun t ↦ x₂ t.1.1)) := by
            rwa [honesB]
          obtain ⟨t, ht, hadj⟩ := hfixB.isDominatingSet ⟨⟨u, hu0, hu1⟩, huB⟩ hu_not
          exact ⟨t.1.1, (honesB t).mp ht, hadj⟩

end DegreeOneReduction

/-! ### 3. Counterexample to Interval Graphs Being Comparability Graphs (`short_version.tex:448`) -/

section IntervalErratum

open PaperLib.Combinatorics.IntervalGraph

abbrev _root_.SimpleGraph.IsIntervalGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  PaperLib.Combinatorics.IntervalGraph.IsIntervalGraph G

/-- Closed-interval left endpoints `[0, 4, 8, 0, 3, 7, 12]` on `Fin 7` for the interval
non-comparability counterexample. -/
noncomputable def erratumIntervalL : Fin 7 → ℝ := ![0, 4, 8, 0, 3, 7, 12]

/-- Closed-interval right endpoints `[6, 10, 14, 2, 7, 11, 14]` on `Fin 7`. -/
noncomputable def erratumIntervalR : Fin 7 → ℝ := ![6, 10, 14, 2, 7, 11, 14]

/-- The `7`-vertex closed-interval graph associated to `erratumIntervalL` and `erratumIntervalR`. -/
noncomputable def erratumIntervalGraph : SimpleGraph (Fin 7) :=
  closedIntervalGraph erratumIntervalL erratumIntervalR

private lemma erratumIntervalGraph_adj_check :
    erratumIntervalGraph.Adj 3 0 ∧ erratumIntervalGraph.Adj 0 1 ∧ ¬ erratumIntervalGraph.Adj 3 1 ∧
    erratumIntervalGraph.Adj 0 4 ∧ ¬ erratumIntervalGraph.Adj 3 4 ∧
    erratumIntervalGraph.Adj 4 5 ∧ ¬ erratumIntervalGraph.Adj 0 5 ∧
    erratumIntervalGraph.Adj 5 2 ∧ ¬ erratumIntervalGraph.Adj 4 2 ∧
    erratumIntervalGraph.Adj 2 6 ∧ ¬ erratumIntervalGraph.Adj 5 6 ∧
    erratumIntervalGraph.Adj 1 2 ∧ ¬ erratumIntervalGraph.Adj 1 6 ∧
    ¬ erratumIntervalGraph.Adj 0 2 := by
  simp only [erratumIntervalGraph, closedIntervalGraph_adj, ne_eq, Set.Icc_inter_Icc,
    Set.nonempty_Icc, erratumIntervalL, erratumIntervalR, Fin.isValue]
  refine ⟨⟨by decide, by norm_num⟩, ⟨by decide, by norm_num⟩, fun h ↦ by norm_num at h,
    ⟨by decide, by norm_num⟩, fun h ↦ by norm_num at h, ⟨by decide, by norm_num⟩,
    fun h ↦ by norm_num at h, ⟨by decide, by norm_num⟩, fun h ↦ by norm_num at h,
    ⟨by decide, by norm_num⟩, fun h ↦ by norm_num at h, ⟨by decide, by norm_num⟩,
    fun h ↦ by norm_num at h, fun h ↦ by norm_num at h⟩

/-- Counterexample to the remark in Section 4.1 (`short_version.tex:448`) that all interval
graphs are comparability graphs: `erratumIntervalGraph` is a finite interval graph on `Fin 7`
that is not a comparability graph. -/
theorem erratum_interval_not_comparability :
    erratumIntervalGraph.IsIntervalGraph ∧ ¬ erratumIntervalGraph.IsComparabilityGraph := by
  refine ⟨(isClosedIntervalRepr_closedIntervalGraph fun v ↦ by
    fin_cases v <;> norm_num [erratumIntervalL, erratumIntervalR]).isIntervalGraph, ?_⟩
  rintro ⟨ρ⟩
  have hD : ρ.toDigraph.IsTransitiveOrientationOf erratumIntervalGraph :=
    ρ.isTransitiveOrientationOf
  obtain ⟨h30, h01, hn31, h04, hn34, h45, hn05, h52, hn42, h26, hn56, h12, hn16, hn02⟩ :=
    erratumIntervalGraph_adj_check
  have f1 : ρ.toDigraph.Adj 3 0 ↔ ρ.toDigraph.Adj 1 0 :=
    hD.adj_iff_of_p3 h30 h01 hn31
  have f2 : ρ.toDigraph.Adj 3 0 ↔ ρ.toDigraph.Adj 4 0 :=
    hD.adj_iff_of_p3 h30 h04 hn34
  have f3 : ρ.toDigraph.Adj 0 4 ↔ ρ.toDigraph.Adj 5 4 :=
    hD.adj_iff_of_p3 h04 h45 hn05
  have f4 : ρ.toDigraph.Adj 4 5 ↔ ρ.toDigraph.Adj 2 5 :=
    hD.adj_iff_of_p3 h45 h52 hn42
  have f5 : ρ.toDigraph.Adj 5 2 ↔ ρ.toDigraph.Adj 6 2 :=
    hD.adj_iff_of_p3 h52 h26 hn56
  have f6 : ρ.toDigraph.Adj 1 2 ↔ ρ.toDigraph.Adj 6 2 :=
    hD.adj_iff_of_p3 h12 h26 hn16
  have f3' : ρ.toDigraph.Adj 4 0 ↔ ρ.toDigraph.Adj 4 5 := by
    simpa using hD.adj_iff_of_p3_rev h04 h45 hn05
  have f56 : ρ.toDigraph.Adj 2 5 ↔ ρ.toDigraph.Adj 2 1 := by
    have hA : ρ.toDigraph.Adj 2 5 ↔ ¬ ρ.toDigraph.Adj 5 2 :=
      ⟨fun h ↦ hD.isOriented.not_adj_symm h,
        fun hn ↦ (hD.adj_or_adj_of_adj h52).resolve_left hn⟩
    have hB : ρ.toDigraph.Adj 2 1 ↔ ¬ ρ.toDigraph.Adj 1 2 :=
      ⟨fun h ↦ hD.isOriented.not_adj_symm h,
        fun hn ↦ (hD.adj_or_adj_of_adj h12).resolve_left hn⟩
    rw [hA, hB, f5, f6]
  have hchain : ρ.toDigraph.Adj 1 0 ↔ ρ.toDigraph.Adj 2 1 := by
    rw [← f1, f2, f3', f4, f56]
  rcases hD.adj_or_adj_of_adj h01 with h01D | h10D
  · have h12D : ρ.toDigraph.Adj 1 2 := by
      by_contra hn
      have h21D := (hD.adj_or_adj_of_adj h12).resolve_left hn
      exact hD.isOriented.not_adj_symm h01D (hchain.mpr h21D)
    exact hn02 (hD.adj_of_adj (hD.isTransitive.trans h01D h12D))
  · have h21D : ρ.toDigraph.Adj 2 1 := hchain.mp h10D
    exact hn02 (hD.adj_of_adj (hD.isTransitive.trans h21D h10D)).symm

end IntervalErratum

end Papers.arxiv_2307_05216

