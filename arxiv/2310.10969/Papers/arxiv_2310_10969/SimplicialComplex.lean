module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannah Santa Cruz Baur, Vladimir Itskov,
   "On the spectrum of the Hodge Laplacian on sequences", arXiv:2310.10969,
   https://arxiv.org/abs/2310.10969. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Papers.arxiv_2310_10969.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Simplicial Complexes, Independence Models, and the Full-Simplex Laplacian

Formalization of abstract simplicial complexes as abstract cell complexes, simplicial distributions,
the moment map, independent vertices models, the explicit Hodge Laplacian formula on the full
simplex, weight-scaling invariance, and the counterexample to the `(0, 1)^m` restriction in
`obs:norm dist`.

## Main declarations

- `Papers.arxiv_2310_10969.simpKappa`, `Papers.arxiv_2310_10969.augmentedSimplicialCellComplex`,
  `Papers.arxiv_2310_10969.fullSimplexCellComplex`: simplicial incidence and cell complexes.
- `Papers.arxiv_2310_10969.momentMap`, `Papers.arxiv_2310_10969.indSimplicialDist`,
  `Papers.arxiv_2310_10969.normSimplicialDist`, `Papers.arxiv_2310_10969.IsSimplicialIndModel`,
  `Papers.arxiv_2310_10969.IsStrictUnitSimplicialIndModel`: distributions and independence models.
- `Papers.arxiv_2310_10969.hodgeLaplacian_fullSimplex_basisVec`,
  `Papers.arxiv_2310_10969.hodgeLaplacian_fullSimplex_scale`: full-simplex Laplacian and scaling.
- `Papers.arxiv_2310_10969.erratum_obsNormDist_counterexample`: counterexample to the `(0, 1)^m`
  restriction in `obs:norm dist`.

## Source correspondence

- `main.tex` (`arXiv:2310.10969`):
  - Section 2.1: `simpKappa`, `augmentedSimplicialCellComplex`,
    `fullSimplexCellComplex`.
  - Sections 2.2–2.3:
    `momentMap`, `indSimplicialDist`, `momentMap_indSimplicialDist`, `IsSimplicialIndModel`,
    `normSimplicialDist`, `normSimplicialDist_eq_prod`.
  - Section 5.1:
    `hodgeLaplacian_fullSimplex_basisVec`, `hodgeLaplacian_fullSimplex_scale`.

## Formalization Notes

See `README.md#formalization-notes` for details on the `(0, ∞)^m` vertex-weight repair in
`obs:norm dist` and `def:ind model`.
-/

universe u

namespace Papers.arxiv_2310_10969

public section

/-! ### 1. Abstract simplicial complexes as abstract cell complexes (`ex:simplicial`) -/

section SimplicialCellComplex

variable {V : Type u} [LinearOrder V]

/-- Signed simplicial incidence function `κ(ξ, ξ')`: if `ξ' ⊆ ξ` and `|ξ| = |ξ'| + 1`, equals
`(-1)^{|{v ∈ ξ | v < u}|}` for the unique `u ∈ ξ \ ξ'`, and `0` otherwise. -/
def simpKappa (ξ ξ' : Finset V) : ℤ :=
  if ξ' ⊆ ξ ∧ ξ.card = ξ'.card + 1 then
    ∑ u ∈ ξ \ ξ', (-1 : ℤ) ^ (ξ.filter (· < u)).card
  else 0

private lemma card_sdiff_eq_one {ξ ξ' : Finset V}
    (hsub : ξ' ⊆ ξ) (hcard : ξ.card = ξ'.card + 1) : (ξ \ ξ').card = 1 := by
  rw [Finset.card_sdiff_of_subset hsub]; omega

private lemma exists_erase_of_subset_card {ξ ξ' : Finset V}
    (hsub : ξ' ⊆ ξ) (hcard : ξ.card = ξ'.card + 1) : ∃ u ∈ ξ, ξ' = ξ.erase u := by
  rcases Finset.card_eq_one.mp (card_sdiff_eq_one hsub hcard) with ⟨u, hu⟩
  have hu_sd : u ∈ ξ \ ξ' := hu ▸ Finset.mem_singleton_self u
  refine ⟨u, (Finset.mem_sdiff.mp hu_sd).1, ?_⟩
  ext x; simp only [Finset.mem_erase]
  refine ⟨fun hx ↦ ⟨fun h ↦ (Finset.mem_sdiff.mp hu_sd).2 (h ▸ hx), hsub hx⟩, fun ⟨hne, hx⟩ ↦ ?_⟩
  by_contra hx'; exact hne (Finset.mem_singleton.mp (hu ▸ Finset.mem_sdiff.mpr ⟨hx, hx'⟩))

/-- Incidence formula when `ξ' = ξ.erase u` for `u ∈ ξ`. -/
theorem simpKappa_erase {ξ : Finset V} {u : V} (hu : u ∈ ξ) :
    simpKappa ξ (ξ.erase u) = (-1 : ℤ) ^ (ξ.filter (· < u)).card := by
  have hs : ξ \ ξ.erase u = {u} := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
    exact ⟨fun ⟨hx, hn⟩ ↦ by_contra fun h ↦ hn ⟨h, hx⟩,
      fun h ↦ by subst h; exact ⟨hu, fun h' ↦ h'.1 rfl⟩⟩
  simp only [simpKappa, Finset.erase_subset, (Finset.card_erase_add_one hu).symm,
    and_self, ↓reduceIte, hs, Finset.sum_singleton]

/-- Incidence formula when `ξ = insert u ξ'` for `u ∉ ξ'`. -/
theorem simpKappa_insert {ξ' : Finset V} {u : V} (hu : u ∉ ξ') :
    simpKappa (insert u ξ') ξ' = (-1 : ℤ) ^ (ξ'.filter (· < u)).card := by
  have h := simpKappa_erase (ξ := insert u ξ') (u := u) (Finset.mem_insert_self u ξ')
  rw [Finset.erase_insert hu] at h; rw [h]; congr 2; ext x
  simp only [Finset.mem_filter, Finset.mem_insert]
  exact ⟨fun ⟨hx, hlt⟩ ↦ ⟨hx.resolve_left (ne_of_lt hlt), hlt⟩, fun ⟨hx, hlt⟩ ↦ ⟨Or.inr hx, hlt⟩⟩

/-- If `simpKappa ξ ξ' ≠ 0`, then `ξ' ⊆ ξ` and `|ξ| = |ξ'| + 1`. -/
theorem simpKappa_ne_zero {ξ ξ' : Finset V} (h : simpKappa ξ ξ' ≠ 0) :
    ξ' ⊆ ξ ∧ ξ.card = ξ'.card + 1 :=
  by_contra fun hnot ↦ h (by simp [simpKappa, hnot])

/-- Real-cast version of `simpKappa_ne_zero`. -/
theorem simpKappa_ne_zero_of_cast {ξ ξ' : Finset V} (h : (simpKappa ξ ξ' : ℝ) ≠ 0) :
    ξ' ⊆ ξ ∧ ξ.card = ξ'.card + 1 := simpKappa_ne_zero fun h0 ↦ h (by simp [h0])

/-- Square of `simpKappa ξ (ξ.erase u)` in `ℝ` equals `1`. -/
theorem simpKappa_sq_of_erase {ξ : Finset V} {u : V} (hu : u ∈ ξ) :
    (simpKappa ξ (ξ.erase u) : ℝ) * (simpKappa ξ (ξ.erase u) : ℝ) = 1 := by
  rw [simpKappa_erase hu]; push_cast; rw [← pow_add, ← two_mul, pow_mul]; norm_num

private lemma simpKappa_sq_of_insert {ξ : Finset V} {i : V} (hi : i ∉ ξ) :
    (simpKappa (insert i ξ) ξ : ℝ) * (simpKappa (insert i ξ) ξ : ℝ) = 1 := by
  rw [simpKappa_insert hi]; push_cast; rw [← pow_add, ← two_mul, pow_mul]; norm_num

private lemma card_filter_lt_insert {ξ : Finset V} {u v : V} (hv : v ∉ ξ) :
    ((insert v ξ).filter (· < u)).card =
      if v < u then (ξ.filter (· < u)).card + 1 else (ξ.filter (· < u)).card := by
  by_cases hlt : v < u <;> simp only [hlt, ↓reduceIte, Finset.filter_insert]
  rw [Finset.card_insert_of_notMem (by simp [hv])]

private lemma card_filter_lt_erase {ξ : Finset V} {u v : V} (hv : v ∈ ξ) :
    ((ξ.erase v).filter (· < u)).card + (if v < u then 1 else 0) = (ξ.filter (· < u)).card := by
  have h := card_filter_lt_insert (ξ := ξ.erase v) (u := u) (v := v) (Finset.notMem_erase v ξ)
  rw [Finset.insert_erase hv] at h; split_ifs at h ⊢ <;> omega

private lemma simpKappa_up_sign_identity {ξ : Finset V} {i u : V} (hi : i ∉ ξ) (hu : u ∈ ξ) :
    simpKappa (insert i ξ) ξ * simpKappa (insert i ξ) ((insert i ξ).erase u) =
      -((-1 : ℤ) ^ (ξ.filter (· < u)).card *
        simpKappa (insert i (ξ.erase u)) (ξ.erase u)) := by
  have hiu : i ≠ u := fun h ↦ hi (h ▸ hu)
  rw [simpKappa_insert hi, simpKappa_erase (Finset.mem_insert_of_mem hu),
    simpKappa_insert (fun h ↦ hi (Finset.mem_of_mem_erase h))]
  have h1 := card_filter_lt_insert (ξ := ξ) (u := u) (v := i) hi
  have h2 := card_filter_lt_erase (ξ := ξ) (u := i) (v := u) hu
  rcases lt_or_gt_of_ne hiu with hlt | hgt
  · simp only [hlt, not_lt.mpr (le_of_lt hlt), ↓reduceIte, add_zero] at h1 h2
    rw [h1, h2, pow_succ]; ring
  · simp only [hgt, not_lt.mpr (le_of_lt hgt), ↓reduceIte] at h1 h2
    rw [h1, ← h2, pow_succ]; ring

private lemma insert_erase_inj {ξ : Finset V} {i j u v : V}
    (hi : i ∉ ξ) (hu : u ∈ ξ)
    (heq : insert i (ξ.erase u) = insert j (ξ.erase v)) : i = j ∧ u = v := by
  have hij : i = j := (Finset.mem_insert.mp (heq ▸ Finset.mem_insert_self i _)).resolve_right
    fun h ↦ hi (Finset.mem_of_mem_erase h)
  subst hij; refine ⟨rfl, by_contra fun huv ↦ ?_⟩
  rcases Finset.mem_insert.mp (heq ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨huv, hu⟩))
    with hui | hue
  · exact hi (hui ▸ hu)
  · exact Finset.notMem_erase u ξ hue

/-- Boundary-squared-zero identity for `simpKappa` summed over codimension-1 intermediate faces. -/
theorem simpKappa_sq_zero [Fintype V] (ξ ξ'' : Finset V) :
    ∑ ξ' ∈ Finset.univ.filter (fun s : Finset V ↦ s.card = ξ.card - 1),
      simpKappa ξ ξ' * simpKappa ξ' ξ'' = 0 := by
  by_cases hcond : ξ'' ⊆ ξ ∧ ξ.card = ξ''.card + 2
  · rcases Finset.card_eq_two.mp (show (ξ \ ξ'').card = 2 by
      rw [Finset.card_sdiff_of_subset hcond.1]; omega) with ⟨u, v, huv, hpair⟩
    have hu_sd : u ∈ ξ \ ξ'' := hpair ▸ by simp
    have hv_sd : v ∈ ξ \ ξ'' := hpair ▸ by simp
    have hu_ξ : u ∈ ξ := (Finset.mem_sdiff.mp hu_sd).1
    have hv_ξ : v ∈ ξ := (Finset.mem_sdiff.mp hv_sd).1
    have heq_uv : (ξ.erase u).erase v = ξ'' := by
      ext x; simp only [Finset.mem_erase]
      refine ⟨fun ⟨hxv, hxu, hxξ⟩ ↦ by_contra fun hx'' ↦ ?_,
        fun hx'' ↦ ⟨fun h ↦ (Finset.mem_sdiff.mp hv_sd).2 (h ▸ hx''),
          fun h ↦ (Finset.mem_sdiff.mp hu_sd).2 (h ▸ hx''), hcond.1 hx''⟩⟩
      rcases Finset.mem_insert.mp (hpair ▸ Finset.mem_sdiff.mpr ⟨hxξ, hx''⟩) with rfl | h'
      · exact hxu rfl
      · exact hxv (Finset.mem_singleton.mp h')
    have hne_er : ξ.erase u ≠ ξ.erase v := fun heq ↦
      Finset.notMem_erase v ξ (heq ▸ Finset.mem_erase.mpr ⟨huv.symm, hv_ξ⟩)
    rw [← Finset.sum_subset (s₁ := {ξ.erase u, ξ.erase v}) (fun s hs ↦ by
      rcases Finset.mem_insert.mp hs with rfl | hs'
      · simp [Finset.card_erase_of_mem hu_ξ]
      · rw [Finset.mem_singleton.mp hs']; simp [Finset.card_erase_of_mem hv_ξ])
      (fun s _ hnot ↦ by_contra fun hnz ↦ by
        have hs1 := simpKappa_ne_zero (left_ne_zero_of_mul hnz)
        have hs2 := simpKappa_ne_zero (right_ne_zero_of_mul hnz)
        rcases exists_erase_of_subset_card hs1.1 hs1.2 with ⟨w, hwξ, rfl⟩
        have hw := hpair ▸ Finset.mem_sdiff.mpr
          ⟨hwξ, fun hw'' ↦ Finset.notMem_erase w ξ (hs2.1 hw'')⟩
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact hnot (by simp)
        · rw [Finset.mem_singleton.mp hw'] at hnot; exact hnot (by simp)),
      Finset.sum_pair hne_er, ← heq_uv, simpKappa_erase hu_ξ,
      simpKappa_erase (Finset.mem_erase.mpr ⟨huv.symm, hv_ξ⟩), Finset.erase_right_comm,
      simpKappa_erase hv_ξ, simpKappa_erase (Finset.mem_erase.mpr ⟨huv, hu_ξ⟩)]
    have h1 := card_filter_lt_erase (ξ := ξ) (u := v) (v := u) hu_ξ
    have h2 := card_filter_lt_erase (ξ := ξ) (u := u) (v := v) hv_ξ
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · simp only [hlt, not_lt.mpr (le_of_lt hlt), ↓reduceIte, add_zero] at h1 h2
      rw [← pow_add, ← pow_add, h2, ← h1,
        show ((ξ.erase u).filter (· < v)).card + 1 + (ξ.filter (· < u)).card =
          ((ξ.filter (· < u)).card + ((ξ.erase u).filter (· < v)).card) + 1 by omega,
        pow_succ]; ring
    · simp only [hgt, not_lt.mpr (le_of_lt hgt), ↓reduceIte, add_zero] at h1 h2
      rw [← pow_add, ← pow_add, h1, ← h2,
        show ((ξ.erase v).filter (· < u)).card + 1 + (ξ.filter (· < v)).card =
          ((ξ.filter (· < v)).card + ((ξ.erase v).filter (· < u)).card) + 1 by omega,
        pow_succ]; ring
  · refine Finset.sum_eq_zero fun s _ ↦ by_contra fun hnz ↦ ?_
    have h1 := simpKappa_ne_zero (left_ne_zero_of_mul hnz)
    have h2 := simpKappa_ne_zero (right_ne_zero_of_mul hnz)
    exact hcond ⟨h2.1.trans h1.1, by omega⟩

private lemma simpKappa_sq_zero_sub [Finite V] {P : Finset V → Prop}
    (hdown : ∀ ξ s : Finset V, P ξ → s ⊆ ξ → P s) (ξ ξ'' : Subtype P) :
    let _ : Fintype {x : Subtype P // ((x.1.card : ℤ) - 1) = ((ξ.1.card : ℤ) - 1) - 1} :=
      Fintype.ofFinite _
    ∑ ξ' : {x : Subtype P // ((x.1.card : ℤ) - 1) = ((ξ.1.card : ℤ) - 1) - 1},
      simpKappa ξ.1 ξ'.1.1 * simpKappa ξ'.1.1 ξ''.1 = 0 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let _ : Fintype {x : Subtype P // ((x.1.card : ℤ) - 1) = ((ξ.1.card : ℤ) - 1) - 1} :=
    Fintype.ofFinite _
  by_cases hξ0 : ξ.1 = ∅
  · refine Finset.sum_eq_zero fun x _ ↦ ?_
    have h0 : simpKappa ξ.1 x.1.1 = 0 := by_contra fun hnz ↦ by
      have hc := (simpKappa_ne_zero hnz).2
      have hce : ξ.1.card = 0 := by simp [hξ0]
      omega
    simp [h0]
  · rw [← simpKappa_sq_zero ξ.1 ξ''.1]
    refine Finset.sum_bij_ne_zero (fun x _ _ ↦ x.1.1)
      (fun x _ hnz ↦ by
        have h1 := simpKappa_ne_zero (left_ne_zero_of_mul hnz)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
      (fun _ _ _ _ _ _ heq ↦ Subtype.ext (Subtype.ext heq))
      (fun s _ hnz ↦ by
        have h1 := simpKappa_ne_zero (left_ne_zero_of_mul hnz)
        have hdim : ((s.card : ℤ) - 1) = ((ξ.1.card : ℤ) - 1) - 1 := by omega
        exact ⟨⟨⟨s, hdown ξ.1 s ξ.2 h1.1⟩, hdim⟩, Finset.mem_univ _, hnz, rfl⟩)
      (fun _ _ _ ↦ rfl)

/-- The augmented abstract cell complex of a Mathlib `PreAbstractSimplicialComplex V` with cells
`{ξ : Finset V // ξ = ∅ ∨ ξ ∈ K}`, inclusion order, dimension `|ξ| - 1`, and `simpKappa`
(`ex:simplicial`). -/
noncomputable def augmentedSimplicialCellComplex [Fintype V]
    (K : PreAbstractSimplicialComplex V) : AbstractCellComplex.{u} where
  Cell := {ξ : Finset V // ξ = ∅ ∨ ξ ∈ K}
  partialOrder := inferInstance
  dim ξ := (ξ.1.card : ℤ) - 1
  kappa ξ ξ' := simpKappa ξ.1 ξ'.1
  dim_mono := fun a b hab ↦ by
    change (a.1.card : ℤ) - 1 ≤ (b.1.card : ℤ) - 1; have := Finset.card_le_card hab; omega
  kappa_ne_zero := fun _ _ hne ↦ let h := simpKappa_ne_zero hne; ⟨h.1, by omega⟩
  cellsFinite := fun _ ↦ inferInstance
  kappa_sq_zero := simpKappa_sq_zero_sub fun _ s hξ hs ↦ by
    rcases s.eq_empty_or_nonempty with rfl | hne
    · exact Or.inl rfl
    · rcases hξ with rfl | hK
      · exact absurd (Finset.subset_empty.mp hs) hne.ne_empty
      · exact Or.inr ((K.isRelLowerSet_faces hK).2 hs hne)

end SimplicialCellComplex

section SimplicialCellComplexExplicit

/-- The full simplex `2^V` (including `∅` at dimension `-1`) as an `AbstractCellComplex`
(`ex:simplicial`). -/
noncomputable def fullSimplexCellComplex (V : Type u) [Fintype V] [LinearOrder V] :
    AbstractCellComplex.{u} where
  Cell := Finset V
  partialOrder := inferInstance
  dim ξ := (ξ.card : ℤ) - 1
  kappa := simpKappa
  dim_mono := fun a b hab ↦ by
    change (a.card : ℤ) - 1 ≤ (b.card : ℤ) - 1; have := Finset.card_le_card hab; omega
  kappa_ne_zero := fun _ _ hne ↦ let h := simpKappa_ne_zero hne; ⟨h.1, by omega⟩
  cellsFinite := fun _ ↦ inferInstance
  kappa_sq_zero := fun ξ ξ'' ↦ by
    classical
    let _ : Fintype {x : Finset V // ((x.card : ℤ) - 1) = ((ξ.card : ℤ) - 1) - 1} :=
      Fintype.ofFinite _
    let _ : Fintype {x : {s : Finset V // True} // ((x.1.card : ℤ) - 1) = ((ξ.card : ℤ) - 1) - 1} :=
      Fintype.ofFinite _
    let e : {x : Finset V // ((x.card : ℤ) - 1) = ((ξ.card : ℤ) - 1) - 1} ≃
        {x : {s : Finset V // True} // ((x.1.card : ℤ) - 1) = ((ξ.card : ℤ) - 1) - 1} :=
      { toFun := fun x ↦ ⟨⟨x.1, trivial⟩, x.2⟩, invFun := fun x ↦ ⟨x.1.1, x.2⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    have h0 := simpKappa_sq_zero_sub (P := fun _ ↦ True) (fun _ _ _ _ ↦ trivial)
      ⟨ξ, trivial⟩ ⟨ξ'', trivial⟩
    rw [← h0]; exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

/-- Canonical cell-type equivalence between `(fullSimplexCellComplex V).Cell` and `Finset V`. -/
noncomputable def fullSimplexCellEquiv (V : Type u) [Fintype V] [LinearOrder V] :
    (fullSimplexCellComplex V).Cell ≃ Finset V := Equiv.refl _

end SimplicialCellComplexExplicit

section SimplicialCellComplexAPI

variable {V : Type u} [LinearOrder V]

/-- Canonical cell-type equivalence between `(augmentedSimplicialCellComplex K).Cell` and
`{ξ : Finset V // ξ = ∅ ∨ ξ ∈ K}`. -/
noncomputable def augmentedSimplicialCellEquiv [Fintype V] (K : PreAbstractSimplicialComplex V) :
    (augmentedSimplicialCellComplex K).Cell ≃ {ξ : Finset V // ξ = ∅ ∨ ξ ∈ K} := Equiv.refl _

@[simp] theorem fullSimplexCellComplex_dim [Fintype V] (ξ : (fullSimplexCellComplex V).Cell) :
    (fullSimplexCellComplex V).dim ξ = ((fullSimplexCellEquiv V ξ).card : ℤ) - 1 := by rfl

@[simp] theorem fullSimplexCellComplex_kappa [Fintype V]
    (ξ ξ' : (fullSimplexCellComplex V).Cell) :
    (fullSimplexCellComplex V).kappa ξ ξ' =
      simpKappa (fullSimplexCellEquiv V ξ) (fullSimplexCellEquiv V ξ') := by rfl

@[simp] theorem augmentedSimplicialCellComplex_dim [Fintype V]
    (K : PreAbstractSimplicialComplex V) (ξ : (augmentedSimplicialCellComplex K).Cell) :
    (augmentedSimplicialCellComplex K).dim ξ =
      ((augmentedSimplicialCellEquiv K ξ).1.card : ℤ) - 1 := by rfl

@[simp] theorem augmentedSimplicialCellComplex_kappa [Fintype V]
    (K : PreAbstractSimplicialComplex V) (ξ ξ' : (augmentedSimplicialCellComplex K).Cell) :
    (augmentedSimplicialCellComplex K).kappa ξ ξ' =
      simpKappa (augmentedSimplicialCellEquiv K ξ).1 (augmentedSimplicialCellEquiv K ξ').1 := by rfl

/-- Canonical cell-type equivalence between `fullSimplexCellComplex V` and
`augmentedSimplicialCellComplex (⊤ : PreAbstractSimplicialComplex V)`. -/
noncomputable def fullSimplexEquivAugmentedTop [Fintype V] :
    (fullSimplexCellComplex V).Cell ≃
      (augmentedSimplicialCellComplex (⊤ : PreAbstractSimplicialComplex V)).Cell :=
  ((fullSimplexCellEquiv V).trans
    { toFun := fun ξ ↦ ⟨ξ, ξ.eq_empty_or_nonempty⟩, invFun := fun ξ ↦ ξ.1,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }).trans
    (augmentedSimplicialCellEquiv (⊤ : PreAbstractSimplicialComplex V)).symm

@[simp] theorem fullSimplexEquivAugmentedTop_apply [Fintype V]
    (ξ : (fullSimplexCellComplex V).Cell) :
    (augmentedSimplicialCellEquiv (⊤ : PreAbstractSimplicialComplex V)
      (fullSimplexEquivAugmentedTop ξ)).1 = fullSimplexCellEquiv V ξ := by
  simp [fullSimplexEquivAugmentedTop]

@[simp] theorem fullSimplexEquivAugmentedTop_symm_apply [Fintype V]
    (ξ : (augmentedSimplicialCellComplex (⊤ : PreAbstractSimplicialComplex V)).Cell) :
    fullSimplexCellEquiv V (fullSimplexEquivAugmentedTop.symm ξ) =
      (augmentedSimplicialCellEquiv (⊤ : PreAbstractSimplicialComplex V) ξ).1 := by
  simp [fullSimplexEquivAugmentedTop]

/-- `fullSimplexEquivAugmentedTop` preserves dimension and incidence `κ`. -/
theorem fullSimplexEquivAugmentedTop_dim_kappa [Fintype V]
    (ξ ξ' : (fullSimplexCellComplex V).Cell) :
    (augmentedSimplicialCellComplex (⊤ : PreAbstractSimplicialComplex V)).dim
        (fullSimplexEquivAugmentedTop ξ) =
      (fullSimplexCellComplex V).dim ξ ∧
    (augmentedSimplicialCellComplex (⊤ : PreAbstractSimplicialComplex V)).kappa
        (fullSimplexEquivAugmentedTop ξ) (fullSimplexEquivAugmentedTop ξ') =
      (fullSimplexCellComplex V).kappa ξ ξ' := by simp

/-- Construct a `CellAt n` of `fullSimplexCellComplex V` from a `Finset V` of size `n + 1`. -/
noncomputable def mkFullSimplexCell [Fintype V] {n : ℤ} (s : Finset V)
    (hs : (s.card : ℤ) - 1 = n) : (fullSimplexCellComplex V).CellAt n :=
  ⟨(fullSimplexCellEquiv V).symm s, by simpa using hs⟩

/-- Underlying `Finset V` of an `n`-cell in `fullSimplexCellComplex V`. -/
noncomputable def fullCellFinset [Fintype V] {n : ℤ} (ξ : (fullSimplexCellComplex V).CellAt n) :
    Finset V := fullSimplexCellEquiv V ξ.val

theorem fullCellFinset_def [Fintype V] {n : ℤ} (ξ : (fullSimplexCellComplex V).CellAt n) :
    fullCellFinset ξ = fullSimplexCellEquiv V ξ.val := by rfl

@[simp] theorem fullCellFinset_mkFullSimplexCell [Fintype V] {n : ℤ} (s : Finset V)
    (hs : (s.card : ℤ) - 1 = n) : fullCellFinset (mkFullSimplexCell s hs) = s := by rfl

/-- The swapped face `insert i (ξ \ {u})` has the same dimension as `ξ`. -/
theorem dim_insert_erase [Fintype V] {n : ℤ} {ξ : (fullSimplexCellComplex V).CellAt n}
    {i u : V} (hi : i ∉ fullCellFinset ξ) (hu : u ∈ fullCellFinset ξ) :
    ((insert i ((fullCellFinset ξ).erase u)).card : ℤ) - 1 = n := by
  rw [Finset.card_insert_of_notMem fun h ↦ hi (Finset.mem_of_mem_erase h),
    Finset.card_erase_add_one hu]
  have h := ξ.dim_eq; rw [fullSimplexCellComplex_dim] at h; exact h

end SimplicialCellComplexAPI

/-! ### 2. Moment map, simplicial distributions, and independence models (Sections 2.2–2.3) -/

section DistributionsAndModels

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- The moment map `m_p(ξ) = ∑_{ζ ⊇ ξ} p(ζ)` associated to `p : Finset V → ℝ` (Section 2.2). -/
def momentMap (p : Finset V → ℝ) (ξ : Finset V) : ℝ :=
  ∑ ζ ∈ Finset.univ.filter (ξ ⊆ ·), p ζ

theorem momentMap_def (p : Finset V → ℝ) (ξ : Finset V) :
    momentMap p ξ = ∑ ζ ∈ Finset.univ.filter (ξ ⊆ ·), p ζ := by rfl

/-- Equivalence of `momentMap` with the indicator expectation `E_p[∏_{i ∈ ξ} x_i]` (Section 2.2). -/
theorem momentMap_eq_expectation (p : Finset V → ℝ) (ξ : Finset V) :
    momentMap p ξ = ∑ ζ : Finset V, p ζ * ∏ i ∈ ξ, (if i ∈ ζ then (1 : ℝ) else 0) := by
  rw [momentMap_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun ζ _ ↦ ?_
  by_cases hsub : ξ ⊆ ζ
  · have hp : ∏ i ∈ ξ, (if i ∈ ζ then (1 : ℝ) else 0) = 1 :=
      Finset.prod_eq_one fun i hi ↦ by simp [hsub hi]
    simp [hsub, hp]
  · rcases Finset.not_subset.mp hsub with ⟨i, hiξ, hiζ⟩
    have hp : ∏ j ∈ ξ, (if j ∈ ζ then (1 : ℝ) else 0) = 0 :=
      Finset.prod_eq_zero hiξ (by simp [hiζ])
    simp [hsub, hp]

/-- For a probability distribution `∑ ζ, p ζ = 1`, `m_p(∅) = 1`. -/
theorem momentMap_empty {p : Finset V → ℝ} (hp : ∑ ζ : Finset V, p ζ = 1) :
    momentMap p ∅ = 1 := by
  rw [momentMap_def, show Finset.univ.filter (fun ζ : Finset V ↦ ∅ ⊆ ζ) = Finset.univ by
    ext; simp, hp]

/-- For nonnegative `p`, `momentMap p` is antitone (`ζ ⊆ ξ → m_p(ξ) ≤ m_p(ζ)`). -/
theorem momentMap_antitone {p : Finset V → ℝ} (hp : ∀ ζ, 0 ≤ p ζ) {ζ ξ : Finset V}
    (hsub : ζ ⊆ ξ) : momentMap p ξ ≤ momentMap p ζ :=
  Finset.sum_le_sum_of_subset_of_nonneg (fun _ hs ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢; exact hsub.trans hs)
    fun s _ _ ↦ hp s

/-- For strictly positive `p`, `momentMap p` is strictly antitone (`ζ ⊂ ξ → m_p(ξ) < m_p(ζ)`). -/
theorem momentMap_strictAnti {p : Finset V → ℝ} (hp : ∀ ζ, 0 < p ζ) {ζ ξ : Finset V}
    (hssub : ζ ⊂ ξ) : momentMap p ξ < momentMap p ζ :=
  Finset.sum_lt_sum_of_subset (fun _ hs ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      exact hssub.subset.trans hs)
    (by simp) (by simp [hssub.not_subset]) (hp ζ) fun s _ _ ↦ le_of_lt (hp s)

/-- Independent Bernoulli simplicial distribution `p(ξ) = ∏_{i ∈ ξ} p_i ∏_{j ∉ ξ} (1 - p_j)`. -/
def indSimplicialDist (p : V → ℝ) (ξ : Finset V) : ℝ :=
  (∏ i ∈ ξ, p i) * ∏ j ∈ Finset.univ \ ξ, (1 - p j)

theorem indSimplicialDist_def (p : V → ℝ) (ξ : Finset V) :
    indSimplicialDist p ξ = (∏ i ∈ ξ, p i) * ∏ j ∈ Finset.univ \ ξ, (1 - p j) := by rfl

/-- `indSimplicialDist p` sums to `1` over `2^V`. -/
theorem sum_indSimplicialDist_eq_one (p : V → ℝ) :
    ∑ ξ : Finset V, indSimplicialDist p ξ = 1 := by
  have h := Fintype.prod_add p (fun j ↦ 1 - p j)
  rw [Finset.prod_eq_one fun i _ ↦ by ring] at h; rw [h]
  exact Finset.sum_congr rfl fun ξ _ ↦ by rw [indSimplicialDist_def, Finset.compl_eq_univ_sdiff]

/-- Observation `obs:moment`: `momentMap (indSimplicialDist p) ξ = ∏_{i ∈ ξ} p_i`. -/
theorem momentMap_indSimplicialDist (p : V → ℝ) (ξ : Finset V) :
    momentMap (indSimplicialDist p) ξ = ∏ i ∈ ξ, p i := by
  rw [momentMap_def]
  have hprod : ∑ t ∈ (Finset.univ \ ξ).powerset,
      (∏ i ∈ t, p i) * ∏ j ∈ (Finset.univ \ ξ) \ t, (1 - p j) = 1 := by
    rw [← Finset.prod_add]; exact Finset.prod_eq_one fun i _ ↦ by ring
  rw [← mul_one (∏ i ∈ ξ, p i), ← hprod, Finset.mul_sum]
  refine Finset.sum_bij (fun ζ _ ↦ ζ \ ξ)
    (fun ζ _ ↦ Finset.mem_powerset.mpr
      (Finset.sdiff_subset_sdiff (Finset.subset_univ _) (Finset.Subset.refl ξ)))
    (fun ζ₁ hζ₁ ζ₂ hζ₂ heq ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hζ₁ hζ₂
      rw [← Finset.union_sdiff_of_subset hζ₁, ← Finset.union_sdiff_of_subset hζ₂, heq])
    (fun t ht ↦ ⟨ξ ∪ t, by simp, Finset.union_sdiff_cancel_left (Finset.disjoint_left.mpr fun x hx
      hxt ↦ (Finset.mem_sdiff.mp (Finset.mem_powerset.mp ht hxt)).2 hx)⟩)
    (fun ζ hζ ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hζ
      have hs : (Finset.univ \ ξ) \ (ζ \ ξ) = Finset.univ \ ζ := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
      rw [indSimplicialDist_def, hs, ← mul_assoc, ← Finset.prod_union disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset hζ])

/-- Empty-set-normalized independent simplicial distribution `p_∅(ξ) = p(ξ) / p(∅)`
(`obs:norm dist`). -/
noncomputable def normSimplicialDist (p : V → ℝ) (ξ : Finset V) : ℝ :=
  indSimplicialDist p ξ / indSimplicialDist p ∅

theorem normSimplicialDist_def (p : V → ℝ) (ξ : Finset V) :
    normSimplicialDist p ξ = indSimplicialDist p ξ / indSimplicialDist p ∅ := by rfl

/-- Observation `obs:norm dist` (repaired): `p_∅(ξ) = ∏_{i ∈ ξ} p_i / (1 - p_i)`. -/
theorem normSimplicialDist_eq_prod {p : V → ℝ} (hp : ∀ i, 0 < p i ∧ p i < 1) (ξ : Finset V) :
    normSimplicialDist p ξ = ∏ i ∈ ξ, p i / (1 - p i) := by
  rw [normSimplicialDist_def, indSimplicialDist_def, indSimplicialDist_def]
  simp only [Finset.prod_empty, one_mul, Finset.sdiff_empty]
  have hsplit : (∏ j : V, (1 - p j)) =
      (∏ i ∈ ξ, (1 - p i)) * ∏ j ∈ Finset.univ \ ξ, (1 - p j) := by
    rw [← Finset.prod_union disjoint_sdiff_self_right,
      Finset.union_sdiff_of_subset (Finset.subset_univ ξ)]
  rw [hsplit, mul_div_mul_right _ _ (Finset.prod_ne_zero_iff.mpr fun j _ ↦
    sub_ne_zero.mpr (ne_of_gt (hp j).2)), Finset.prod_div_distrib]

end DistributionsAndModels

section IndModelPredicates

variable {V : Type u}

/-- Positive-weight independent vertices model on `2^V`: `w(ξ) = ∏_{i ∈ ξ} v_i` with `v_i > 0`
(repaired `def:ind model`). -/
def IsSimplicialIndModel (w : Finset V → ℝ) : Prop :=
  ∃ v : V → ℝ, (∀ i, 0 < v i) ∧ ∀ ξ : Finset V, w ξ = ∏ i ∈ ξ, v i

theorem isSimplicialIndModel_def (w : Finset V → ℝ) :
    IsSimplicialIndModel w ↔ ∃ v : V → ℝ, (∀ i, 0 < v i) ∧ ∀ ξ : Finset V, w ξ = ∏ i ∈ ξ, v i :=
  Iff.rfl

/-- Strict `(0, 1)^m` independent vertices model on `2^V` (literal `def:ind model` restriction,
used to formulate Erratum #2). -/
def IsStrictUnitSimplicialIndModel (w : Finset V → ℝ) : Prop :=
  ∃ v : V → ℝ, (∀ i, 0 < v i ∧ v i < 1) ∧ ∀ ξ : Finset V, w ξ = ∏ i ∈ ξ, v i

theorem isStrictUnitSimplicialIndModel_def (w : Finset V → ℝ) :
    IsStrictUnitSimplicialIndModel w ↔
      ∃ v : V → ℝ, (∀ i, 0 < v i ∧ v i < 1) ∧ ∀ ξ : Finset V, w ξ = ∏ i ∈ ξ, v i := Iff.rfl

/-- Positive cell weight on `fullSimplexCellComplex V` from `f : Finset V → ℝ_{>0}`. -/
noncomputable def mkFullSimplexWeight [Fintype V] [LinearOrder V] (f : Finset V → ℝ)
    (hf : ∀ ξ, 0 < f ξ) : PositiveCellWeight (fullSimplexCellComplex V) where
  weight ξ := f (fullSimplexCellEquiv V ξ)
  pos ξ := hf (fullSimplexCellEquiv V ξ)

/-- Value of a `PositiveCellWeight (fullSimplexCellComplex V)` on a `Finset V`. -/
noncomputable def fullWeightVal [Fintype V] [LinearOrder V]
    (w : PositiveCellWeight (fullSimplexCellComplex V)) (ξ : Finset V) : ℝ :=
  w.weight ((fullSimplexCellEquiv V).symm ξ)

@[simp] theorem fullWeightVal_mkFullSimplexWeight [Fintype V] [LinearOrder V] (f : Finset V → ℝ)
    (hf : ∀ ξ, 0 < f ξ) (ξ : Finset V) :
    fullWeightVal (mkFullSimplexWeight f hf) ξ = f ξ := by rfl

@[simp] theorem fullWeightVal_scale [Fintype V] [LinearOrder V]
    (w : PositiveCellWeight (fullSimplexCellComplex V)) {α : ℝ} (hα : 0 < α) (ξ : Finset V) :
    fullWeightVal (w.scale α hα) ξ = α * fullWeightVal w ξ := by simp [fullWeightVal]

/-- Product cell weight `w(ξ) = ∏_{i ∈ ξ} v_i` on `fullSimplexCellComplex V`. -/
noncomputable def simplicialProductWeight [Fintype V] [LinearOrder V] (v : V → ℝ)
    (hv : ∀ i, 0 < v i) : PositiveCellWeight (fullSimplexCellComplex V) :=
  mkFullSimplexWeight (fun ξ ↦ ∏ i ∈ ξ, v i) (fun _ ↦ Finset.prod_pos fun i _ ↦ hv i)

@[simp] theorem simplicialProductWeight_val [Fintype V] [LinearOrder V] (v : V → ℝ)
    (hv : ∀ i, 0 < v i) (ξ : Finset V) :
    fullWeightVal (simplicialProductWeight v hv) ξ = ∏ i ∈ ξ, v i := by rfl

/-- Observation `obs:norm dist` (repaired): `normSimplicialDist p` satisfies
`IsSimplicialIndModel`. -/
theorem isSimplicialIndModel_normSimplicialDist [Fintype V] [DecidableEq V] {p : V → ℝ}
    (hp : ∀ i, 0 < p i ∧ p i < 1) : IsSimplicialIndModel (normSimplicialDist p) :=
  ⟨fun i ↦ p i / (1 - p i), fun i ↦ div_pos (hp i).1 (sub_pos.mpr (hp i).2),
    normSimplicialDist_eq_prod hp⟩

/-- Erratum #2a counterexample (`obs:norm dist`): for `V = Fin 2` and `p = ![2/3, 1/3]`,
`normSimplicialDist p` is not a strict `(0, 1)^2` independent vertices model. -/
theorem erratum_obsNormDist_counterexample :
    let p : Fin 2 → ℝ := ![2 / 3, 1 / 3]
    (∀ i, 0 < p i ∧ p i < 1) ∧ ¬ IsStrictUnitSimplicialIndModel (normSimplicialDist p) := by
  dsimp only
  have hp : ∀ i : Fin 2, 0 < (![(2 : ℝ) / 3, 1 / 3]) i ∧ (![(2 : ℝ) / 3, 1 / 3]) i < 1 := by
    intro i; fin_cases i <;> norm_num
  refine ⟨hp, fun ⟨v, hv, hEq⟩ ↦ ?_⟩
  have h0 := hEq {0}
  rw [normSimplicialDist_eq_prod hp {0}, Finset.prod_singleton, Finset.prod_singleton] at h0
  have : (![(2 : ℝ) / 3, 1 / 3]) 0 / (1 - (![(2 : ℝ) / 3, 1 / 3]) 0) = 2 := by norm_num
  linarith [(hv 0).2]

end IndModelPredicates

/-! ### 3. Full-simplex Hodge Laplacian (`prop:simpLapl`) and scaling (`lemma:scaling`) -/

section FullSimplexLaplacian

variable {V : Type u} [Fintype V] [LinearOrder V]

private lemma fullCellFinset_injective {n : ℤ} :
    Function.Injective (fullCellFinset (V := V) (n := n)) := fun _ _ h ↦
  AbstractCellComplex.CellAt.ext ((fullSimplexCellEquiv V).injective h)

private lemma fullWeightVal_eq {n : ℤ} (w : PositiveCellWeight (fullSimplexCellComplex V))
    (ξ : (fullSimplexCellComplex V).CellAt n) :
    w.weight ξ.val = fullWeightVal w (fullCellFinset ξ) := by simp [fullWeightVal, fullCellFinset]

/-- Strict positivity of `fullWeightVal w ξ`. -/
theorem fullWeightVal_pos (w : PositiveCellWeight (fullSimplexCellComplex V))
    (ξ : Finset V) : 0 < fullWeightVal w ξ := w.pos ((fullSimplexCellEquiv V).symm ξ)

/-- Replacing an element `u ∈ ξ` by `i ∉ ξ` produces a distinct cell of
`fullSimplexCellComplex V`. -/
theorem insert_erase_ne_self {n : ℤ} {ξ : (fullSimplexCellComplex V).CellAt n}
    {i u : V} (hi : i ∉ fullCellFinset ξ) (hu : u ∈ fullCellFinset ξ) :
    mkFullSimplexCell (insert i ((fullCellFinset ξ).erase u)) (dim_insert_erase hi hu) ≠ ξ :=
  fun heq ↦ hi ((congrArg fullCellFinset heq) ▸ Finset.mem_insert_self i _)

private lemma dim_insert_of_notMem {n : ℤ} {ξ : (fullSimplexCellComplex V).CellAt n} {i : V}
    (hi : i ∉ fullCellFinset ξ) : ((insert i (fullCellFinset ξ)).card : ℤ) - 1 = n + 1 := by
  rw [Finset.card_insert_of_notMem hi]
  have h := ξ.dim_eq; rw [fullSimplexCellComplex_dim] at h
  change ((fullCellFinset ξ).card : ℤ) - 1 = n at h; omega

private lemma dim_erase_of_mem {n : ℤ} {ξ : (fullSimplexCellComplex V).CellAt n} {u : V}
    (hu : u ∈ fullCellFinset ξ) : (((fullCellFinset ξ).erase u).card : ℤ) - 1 = n - 1 := by
  have hc := Finset.card_erase_add_one hu
  have h := ξ.dim_eq; rw [fullSimplexCellComplex_dim] at h
  change ((fullCellFinset ξ).card : ℤ) - 1 = n at h; omega

private lemma upLaplacian_fullSimplex_apply
    (w : PositiveCellWeight (fullSimplexCellComplex V)) (n : ℤ)
    (ξ τ : (fullSimplexCellComplex V).CellAt n) :
    upLaplacian (fullSimplexCellComplex V) w n (WeightedCochain.basisVec (w := w) ξ) τ =
      ∑ σ : (fullSimplexCellComplex V).CellAt (n + 1),
        (fullWeightVal w (fullCellFinset σ) / fullWeightVal w (fullCellFinset τ)) *
          (simpKappa (fullCellFinset σ) (fullCellFinset τ) : ℝ) *
          (simpKappa (fullCellFinset σ) (fullCellFinset ξ) : ℝ) := by
  rw [upLaplacian_def, ContinuousLinearMap.comp_apply, coboundaryOp_adjoint_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [coboundaryOp_apply, Finset.sum_eq_single ξ (fun _ _ hc ↦ by
      simp [WeightedCochain.basisVec_apply_of_ne hc.symm]) (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp only [WeightedCochain.basisVec_apply_self, mul_one, fullSimplexCellComplex_kappa,
    fullWeightVal_eq]; rfl

private lemma downLaplacian_fullSimplex_apply
    (w : PositiveCellWeight (fullSimplexCellComplex V)) (n : ℤ)
    (ξ τ : (fullSimplexCellComplex V).CellAt n) :
    downLaplacian (fullSimplexCellComplex V) w n (WeightedCochain.basisVec (w := w) ξ) τ =
      ∑ η : (fullSimplexCellComplex V).CellAt (n - 1),
        (fullWeightVal w (fullCellFinset ξ) / fullWeightVal w (fullCellFinset η)) *
          (simpKappa (fullCellFinset τ) (fullCellFinset η) : ℝ) *
          (simpKappa (fullCellFinset ξ) (fullCellFinset η) : ℝ) := by
  rw [downLaplacian_def, ContinuousLinearMap.comp_apply, coboundaryOp_apply]
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  rw [coboundaryOp_adjoint_apply, Finset.sum_eq_single ξ (fun _ _ hc ↦ by
      simp [WeightedCochain.basisVec_apply_of_ne hc.symm]) (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp only [WeightedCochain.basisVec_apply_self, mul_one, fullSimplexCellComplex_kappa,
    fullWeightVal_eq, fullCellFinset]; ring

private lemma upLaplacian_fullSimplex_diag (w : PositiveCellWeight (fullSimplexCellComplex V))
    (n : ℤ) (ξ : (fullSimplexCellComplex V).CellAt n) :
    upLaplacian (fullSimplexCellComplex V) w n (WeightedCochain.basisVec (w := w) ξ) ξ =
      ∑ i ∈ Finset.univ \ fullCellFinset ξ,
        fullWeightVal w (insert i (fullCellFinset ξ)) / fullWeightVal w (fullCellFinset ξ) := by
  rw [upLaplacian_fullSimplex_apply]; symm
  refine Finset.sum_bij_ne_zero
    (fun i hi _ ↦ mkFullSimplexCell (insert i (fullCellFinset ξ))
      (dim_insert_of_notMem (Finset.mem_sdiff.mp hi).2))
    (fun _ _ _ ↦ Finset.mem_univ _)
    (fun i hi _ j _ _ heq ↦ by
      have h1 : insert i (fullCellFinset ξ) = insert j (fullCellFinset ξ) :=
        congrArg fullCellFinset heq
      exact (Finset.mem_insert.mp (h1 ▸ Finset.mem_insert_self i _)).resolve_right
        (Finset.mem_sdiff.mp hi).2)
    (fun σ _ hnz ↦ by
      have h1 := simpKappa_ne_zero_of_cast (right_ne_zero_of_mul hnz)
      rcases Finset.card_eq_one.mp (card_sdiff_eq_one h1.1 h1.2) with ⟨a, ha⟩
      have hna : a ∉ fullCellFinset ξ :=
        (Finset.mem_sdiff.mp (ha.symm ▸ Finset.mem_singleton_self a)).2
      refine ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hna⟩,
        div_ne_zero (ne_of_gt (fullWeightVal_pos w _)) (ne_of_gt (fullWeightVal_pos w _)),
        fullCellFinset_injective (by
          rw [fullCellFinset_mkFullSimplexCell, ← Finset.union_sdiff_of_subset h1.1, ha,
            Finset.union_comm, Finset.singleton_union])⟩)
    (fun i hi _ ↦ by
      simp only [fullCellFinset_mkFullSimplexCell, mul_assoc,
        simpKappa_sq_of_insert (Finset.mem_sdiff.mp hi).2, mul_one])

private lemma downLaplacian_fullSimplex_diag (w : PositiveCellWeight (fullSimplexCellComplex V))
    (n : ℤ) (ξ : (fullSimplexCellComplex V).CellAt n) :
    downLaplacian (fullSimplexCellComplex V) w n (WeightedCochain.basisVec (w := w) ξ) ξ =
      ∑ u ∈ fullCellFinset ξ,
        fullWeightVal w (fullCellFinset ξ) / fullWeightVal w ((fullCellFinset ξ).erase u) := by
  rw [downLaplacian_fullSimplex_apply]; symm
  refine Finset.sum_bij_ne_zero
    (fun u hu _ ↦ mkFullSimplexCell ((fullCellFinset ξ).erase u) (dim_erase_of_mem hu))
    (fun _ _ _ ↦ Finset.mem_univ _)
    (fun u _ _ v hv _ heq ↦ by
      have h1 : (fullCellFinset ξ).erase u = (fullCellFinset ξ).erase v :=
        congrArg fullCellFinset heq
      exact by_contra fun huv ↦ Finset.notMem_erase v _
        (h1 ▸ Finset.mem_erase.mpr ⟨Ne.symm huv, hv⟩))
    (fun η _ hnz ↦ by
      have h1 := simpKappa_ne_zero_of_cast (right_ne_zero_of_mul hnz)
      rcases exists_erase_of_subset_card h1.1 h1.2 with ⟨a, ha, hη⟩
      exact ⟨a, ha, div_ne_zero (ne_of_gt (fullWeightVal_pos w _))
        (ne_of_gt (fullWeightVal_pos w _)), fullCellFinset_injective hη.symm⟩)
    (fun u hu _ ↦ by
      simp only [fullCellFinset_mkFullSimplexCell, mul_assoc, simpKappa_sq_of_erase hu, mul_one])

/-- Evaluation of the off-diagonal swap double sum at a single swapped face. -/
theorem swap_sum_eval (w : PositiveCellWeight (fullSimplexCellComplex V)) (n : ℤ)
    (ξ : (fullSimplexCellComplex V).CellAt n)
    (f : ∀ i ∈ Finset.univ \ fullCellFinset ξ, ∀ u ∈ fullCellFinset ξ, ℝ)
    {i u : V} (hi : i ∈ Finset.univ \ fullCellFinset ξ) (hu : u ∈ fullCellFinset ξ) :
    (∑ j ∈ (Finset.univ \ fullCellFinset ξ).attach, ∑ v ∈ (fullCellFinset ξ).attach,
      (f j.1 j.2 v.1 v.2) • WeightedCochain.basisVec (w := w)
        (mkFullSimplexCell (insert j.1 ((fullCellFinset ξ).erase v.1))
          (dim_insert_erase (Finset.mem_sdiff.mp j.2).2 v.2)))
      (mkFullSimplexCell (insert i ((fullCellFinset ξ).erase u))
        (dim_insert_erase (Finset.mem_sdiff.mp hi).2 hu)) = f i hi u hu := by
  let τ := mkFullSimplexCell (insert i ((fullCellFinset ξ).erase u))
    (dim_insert_erase (Finset.mem_sdiff.mp hi).2 hu)
  rw [WeightedCochain.sum_apply, Finset.sum_eq_single ⟨i, hi⟩]
  · rw [WeightedCochain.sum_apply, Finset.sum_eq_single ⟨u, hu⟩]
    · rw [WeightedCochain.smul_apply, WeightedCochain.basisVec_apply_self, mul_one]
    · intro v _ hvne
      have hne : mkFullSimplexCell (insert i ((fullCellFinset ξ).erase v.1))
          (dim_insert_erase (Finset.mem_sdiff.mp hi).2 v.2) ≠ τ := fun heq ↦
        hvne (Subtype.ext (insert_erase_inj (Finset.mem_sdiff.mp hi).2 v.2
          (congrArg fullCellFinset heq)).2)
      rw [WeightedCochain.smul_apply, WeightedCochain.basisVec_apply_of_ne hne, mul_zero]
    · exact fun h ↦ absurd (Finset.mem_attach _ _) h
  · intro j _ hjne
    rw [WeightedCochain.sum_apply]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    have hnj := (Finset.mem_sdiff.mp j.2).2
    have hne : mkFullSimplexCell (insert j.1 ((fullCellFinset ξ).erase v.1))
        (dim_insert_erase hnj v.2) ≠ τ := fun heq ↦
      hjne (Subtype.ext (insert_erase_inj hnj v.2 (congrArg fullCellFinset heq)).1)
    rw [WeightedCochain.smul_apply, WeightedCochain.basisVec_apply_of_ne hne, mul_zero]
  · exact fun h ↦ absurd (Finset.mem_attach _ _) h

/-- Lemma `prop:simpLapl` (`main.tex:2348-2445`): explicit formula for the Hodge Laplacian `L_n` on
a basis cochain `e_ξ` of the full simplex `(2^V, w)` for any positive cell weight `w`. -/
theorem hodgeLaplacian_fullSimplex_basisVec
    (w : PositiveCellWeight (fullSimplexCellComplex V)) (n : ℤ)
    (ξ : (fullSimplexCellComplex V).CellAt n) :
    hodgeLaplacian (fullSimplexCellComplex V) w n (WeightedCochain.basisVec (w := w) ξ) =
      (∑ i ∈ Finset.univ \ fullCellFinset ξ,
          fullWeightVal w (insert i (fullCellFinset ξ)) / fullWeightVal w (fullCellFinset ξ) +
        ∑ u ∈ fullCellFinset ξ,
          fullWeightVal w (fullCellFinset ξ) / fullWeightVal w ((fullCellFinset ξ).erase u)) •
          WeightedCochain.basisVec (w := w) ξ +
      ∑ i ∈ (Finset.univ \ fullCellFinset ξ).attach, ∑ u ∈ (fullCellFinset ξ).attach,
        (((-1 : ℝ) ^ ((fullCellFinset ξ).filter (· < u.1)).card) *
          (simpKappa (insert i.1 ((fullCellFinset ξ).erase u.1))
            ((fullCellFinset ξ).erase u.1) : ℝ) *
          (fullWeightVal w (fullCellFinset ξ) / fullWeightVal w ((fullCellFinset ξ).erase u.1) -
            fullWeightVal w (insert i.1 (fullCellFinset ξ)) /
              fullWeightVal w ((insert i.1 (fullCellFinset ξ)).erase u.1))) •
          WeightedCochain.basisVec (w := w)
            (mkFullSimplexCell (insert i.1 ((fullCellFinset ξ).erase u.1))
              (dim_insert_erase (Finset.mem_sdiff.mp i.2).2 u.2)) := by
  ext τ
  rw [hodgeLaplacian_apply, WeightedCochain.add_apply, WeightedCochain.add_apply]
  by_cases hτξ : τ = ξ
  · subst hτξ
    rw [upLaplacian_fullSimplex_diag, downLaplacian_fullSimplex_diag, WeightedCochain.smul_apply,
      WeightedCochain.basisVec_apply_self, mul_one]
    have hzero :
        (∑ i ∈ (Finset.univ \ fullCellFinset τ).attach, ∑ u ∈ (fullCellFinset τ).attach,
          (((-1 : ℝ) ^ ((fullCellFinset τ).filter (· < u.1)).card) *
            (simpKappa (insert i.1 ((fullCellFinset τ).erase u.1))
              ((fullCellFinset τ).erase u.1) : ℝ) *
            (fullWeightVal w (fullCellFinset τ) /
                fullWeightVal w ((fullCellFinset τ).erase u.1) -
              fullWeightVal w (insert i.1 (fullCellFinset τ)) /
                fullWeightVal w ((insert i.1 (fullCellFinset τ)).erase u.1))) •
            WeightedCochain.basisVec (w := w)
              (mkFullSimplexCell (insert i.1 ((fullCellFinset τ).erase u.1))
                (dim_insert_erase (Finset.mem_sdiff.mp i.2).2 u.2))) τ = 0 := by
      rw [WeightedCochain.sum_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [WeightedCochain.sum_apply]
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      rw [WeightedCochain.smul_apply, WeightedCochain.basisVec_apply_of_ne
        (insert_erase_ne_self (Finset.mem_sdiff.mp i.2).2 u.2), mul_zero]
    rw [hzero, add_zero]
  · rw [WeightedCochain.smul_apply, WeightedCochain.basisVec_apply_of_ne (Ne.symm hτξ), mul_zero,
      zero_add, upLaplacian_fullSimplex_apply, downLaplacian_fullSimplex_apply]
    by_cases hswap : ∃ i ∈ Finset.univ \ fullCellFinset ξ, ∃ u ∈ fullCellFinset ξ,
        fullCellFinset τ = insert i ((fullCellFinset ξ).erase u)
    · rcases hswap with ⟨i, hi_sd, u, hu_ξ, hτ_eq⟩
      have hi : i ∉ fullCellFinset ξ := (Finset.mem_sdiff.mp hi_sd).2
      have hiu : i ≠ u := fun h ↦ hi (h ▸ hu_ξ)
      have hτ_er : fullCellFinset τ = (insert i (fullCellFinset ξ)).erase u := by
        rw [hτ_eq, Finset.erase_insert_of_ne hiu]
      have hτ_cell : τ = mkFullSimplexCell (insert i ((fullCellFinset ξ).erase u))
          (dim_insert_erase hi hu_ξ) := fullCellFinset_injective hτ_eq
      let coeff : ∀ j ∈ Finset.univ \ fullCellFinset ξ, ∀ v ∈ fullCellFinset ξ, ℝ :=
        fun j _ v _ ↦
          ((-1 : ℝ) ^ ((fullCellFinset ξ).filter (· < v)).card) *
            (simpKappa (insert j ((fullCellFinset ξ).erase v))
              ((fullCellFinset ξ).erase v) : ℝ) *
            (fullWeightVal w (fullCellFinset ξ) / fullWeightVal w ((fullCellFinset ξ).erase v) -
              fullWeightVal w (insert j (fullCellFinset ξ)) /
                fullWeightVal w ((insert j (fullCellFinset ξ)).erase v))
      have heval_rhs := swap_sum_eval w n ξ coeff hi_sd hu_ξ
      rw [← hτ_cell] at heval_rhs
      rw [heval_rhs]
      let σ0 := mkFullSimplexCell (insert i (fullCellFinset ξ)) (dim_insert_of_notMem hi)
      let η0 := mkFullSimplexCell ((fullCellFinset ξ).erase u) (dim_erase_of_mem hu_ξ)
      rw [Finset.sum_eq_single σ0 (fun σ _ hσ ↦ by_contra fun hnz ↦ by
            have h1 := simpKappa_ne_zero_of_cast (right_ne_zero_of_mul (left_ne_zero_of_mul hnz))
            have h2 := simpKappa_ne_zero_of_cast (right_ne_zero_of_mul hnz)
            have hsub : insert i (fullCellFinset ξ) ⊆ fullCellFinset σ :=
              Finset.insert_subset_iff.mpr ⟨h1.1 (hτ_eq ▸ Finset.mem_insert_self i _), h2.1⟩
            exact hσ (fullCellFinset_injective (Finset.eq_of_subset_of_card_le hsub
              (by rw [Finset.card_insert_of_notMem hi, h2.2])).symm))
          (fun h ↦ absurd (Finset.mem_univ _) h),
        Finset.sum_eq_single η0 (fun η _ hη ↦ by_contra fun hnz ↦ by
            have h1 := simpKappa_ne_zero_of_cast (right_ne_zero_of_mul (left_ne_zero_of_mul hnz))
            have h2 := simpKappa_ne_zero_of_cast (right_ne_zero_of_mul hnz)
            have hsub : fullCellFinset η ⊆ (fullCellFinset ξ).erase u := fun x hx ↦
              Finset.mem_erase.mpr
                ⟨fun h ↦ Finset.notMem_erase u _ (hτ_er ▸ h1.1 (h ▸ hx)), h2.1 hx⟩
            have := Finset.card_erase_add_one hu_ξ
            exact hη (fullCellFinset_injective (by
              rw [fullCellFinset_mkFullSimplexCell]
              exact Finset.eq_of_subset_of_card_le hsub (by omega))))
          (fun h ↦ absurd (Finset.mem_univ _) h)]
      have hsignR : (simpKappa (insert i (fullCellFinset ξ)) (fullCellFinset ξ) : ℝ) *
          (simpKappa (insert i (fullCellFinset ξ)) ((insert i (fullCellFinset ξ)).erase u) : ℝ) =
          -((-1 : ℝ) ^ ((fullCellFinset ξ).filter (· < u)).card *
            (simpKappa (insert i ((fullCellFinset ξ).erase u))
              ((fullCellFinset ξ).erase u) : ℝ)) := by
        exact_mod_cast simpKappa_up_sign_identity hi hu_ξ
      change (fullWeightVal w (insert i (fullCellFinset ξ)) / fullWeightVal w (fullCellFinset τ)) *
          (simpKappa (insert i (fullCellFinset ξ)) (fullCellFinset τ) : ℝ) *
          (simpKappa (insert i (fullCellFinset ξ)) (fullCellFinset ξ) : ℝ) +
        (fullWeightVal w (fullCellFinset ξ) / fullWeightVal w ((fullCellFinset ξ).erase u)) *
          (simpKappa (fullCellFinset τ) ((fullCellFinset ξ).erase u) : ℝ) *
          (simpKappa (fullCellFinset ξ) ((fullCellFinset ξ).erase u) : ℝ) = _
      rw [hτ_er, simpKappa_erase hu_ξ]
      have hmul : (fullWeightVal w (insert i (fullCellFinset ξ)) /
            fullWeightVal w ((insert i (fullCellFinset ξ)).erase u)) *
          (simpKappa (insert i (fullCellFinset ξ)) ((insert i (fullCellFinset ξ)).erase u) : ℝ) *
          (simpKappa (insert i (fullCellFinset ξ)) (fullCellFinset ξ) : ℝ) =
          ((simpKappa (insert i (fullCellFinset ξ)) (fullCellFinset ξ) : ℝ) *
            (simpKappa (insert i (fullCellFinset ξ))
              ((insert i (fullCellFinset ξ)).erase u) : ℝ)) *
          (fullWeightVal w (insert i (fullCellFinset ξ)) /
            fullWeightVal w ((insert i (fullCellFinset ξ)).erase u)) := by ring
      dsimp only [coeff]
      rw [hmul, hsignR, Finset.erase_insert_of_ne hiu]; push_cast; ring
    · rw [Finset.sum_eq_zero fun σ _ ↦ by_contra fun hnz ↦ by
            have h1 := simpKappa_ne_zero_of_cast (right_ne_zero_of_mul (left_ne_zero_of_mul hnz))
            have h2 := simpKappa_ne_zero_of_cast (right_ne_zero_of_mul hnz)
            rcases exists_erase_of_subset_card h2.1 h2.2 with ⟨i, hiσ, hξ_eq⟩
            rcases exists_erase_of_subset_card h1.1 h1.2 with ⟨u, huσ, hτ_eq⟩
            have hni : i ∉ fullCellFinset ξ := hξ_eq ▸ Finset.notMem_erase i _
            have hiu : i ≠ u := fun h ↦
              hτξ (fullCellFinset_injective (by rw [hτ_eq, ← h, ← hξ_eq]))
            exact hswap ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hni⟩, u,
              hξ_eq ▸ Finset.mem_erase.mpr ⟨hiu.symm, huσ⟩, by
                rw [hτ_eq, ← Finset.insert_erase hiσ, ← hξ_eq, Finset.erase_insert_of_ne hiu]⟩,
        Finset.sum_eq_zero fun η _ ↦ by_contra fun hnz ↦ by
            have h1 := simpKappa_ne_zero_of_cast (right_ne_zero_of_mul (left_ne_zero_of_mul hnz))
            have h2 := simpKappa_ne_zero_of_cast (right_ne_zero_of_mul hnz)
            rcases exists_erase_of_subset_card h2.1 h2.2 with ⟨u, huξ, hη_eq⟩
            rcases exists_erase_of_subset_card h1.1 h1.2 with ⟨i, hiτ, hη_eq'⟩
            have hiu : i ≠ u := fun h ↦ hτξ (fullCellFinset_injective (by
              rw [← Finset.insert_erase hiτ, ← hη_eq', hη_eq, h, Finset.insert_erase huξ]))
            have hni : i ∉ fullCellFinset ξ := fun hiξ ↦ Finset.notMem_erase i _
              (hη_eq' ▸ hη_eq ▸ Finset.mem_erase.mpr ⟨hiu, hiξ⟩)
            exact hswap ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hni⟩, u, huξ,
              by rw [← Finset.insert_erase hiτ, ← hη_eq', hη_eq]⟩,
        add_zero, WeightedCochain.sum_apply, Finset.sum_eq_zero fun i _ ↦ by
          rw [WeightedCochain.sum_apply]
          exact Finset.sum_eq_zero fun u _ ↦ by
            rw [WeightedCochain.smul_apply, WeightedCochain.basisVec_apply_of_ne fun heq ↦
              hswap ⟨i.1, i.2, u.1, u.2, (congrArg fullCellFinset heq).symm⟩, mul_zero]]

/-- Lemma `lemma:scaling` (`main.tex:2449-2451`): scaling a positive cell weight on the full simplex
by a constant `α > 0` leaves the Hodge Laplacian unchanged across all degrees. -/
theorem hodgeLaplacian_fullSimplex_scale
    (w : PositiveCellWeight (fullSimplexCellComplex V)) {α : ℝ} (hα : 0 < α) (n : ℤ)
    (f : WeightedCochain (fullSimplexCellComplex V) w n) :
    WeightedCochain.changeWeightEquiv (fullSimplexCellComplex V) w (w.scale α hα) n
        (hodgeLaplacian (fullSimplexCellComplex V) w n f) =
      hodgeLaplacian (fullSimplexCellComplex V) (w.scale α hα) n
        (WeightedCochain.changeWeightEquiv (fullSimplexCellComplex V) w (w.scale α hα) n f) := by
  have hne : α ≠ 0 := ne_of_gt hα
  conv_lhs => rw [WeightedCochain.eq_sum_smul_basisVec f]
  conv_rhs => rw [WeightedCochain.eq_sum_smul_basisVec f]
  simp only [map_sum, map_smul, WeightedCochain.changeWeightEquiv_basisVec]
  refine Finset.sum_congr rfl fun ξ _ ↦ congrArg _ ?_
  rw [hodgeLaplacian_fullSimplex_basisVec w n ξ,
    hodgeLaplacian_fullSimplex_basisVec (w.scale α hα) n ξ]
  simp only [map_add, map_smul, map_sum, WeightedCochain.changeWeightEquiv_basisVec,
    fullWeightVal_scale, mul_div_mul_left _ _ hne]

end FullSimplexLaplacian

end

end Papers.arxiv_2310_10969
