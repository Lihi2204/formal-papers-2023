module
/-
Source paper attribution (adapted work):
Authors: Peter J. Cameron, Aparna Lakshmanan S., and Midhuna V. Ajith.
Title: "Hypergraphs defined on algebraic structures", arXiv:2303.00546 (v1),
https://arxiv.org/abs/2303.00546v1
Copyright (c) 2023 Peter J. Cameron, Aparna Lakshmanan S., and Midhuna V. Ajith.
Source paper licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Provided without warranties; see Section 5 (Disclaimer of Warranties and Limitation of Liability)
of CC BY 4.0.
Modifications: This Lean 4 module is an AI-generated formalization adapted from the source
preprint. No endorsement by the original authors or licensors is implied.
-/

public import Papers.arxiv_2303_00546.Basic

/-!
# Maximal and Minimal Identity Hypergraphs of Finite Abelian Groups

This module formalizes the maximal and minimal identity hypergraphs of finite abelian groups
introduced in Section 6 ("Concluding Remarks") of Cameron, Lakshmanan, and Ajith
(`arXiv:2303.00546v1`):

1. **Identity-product sets and identity hypergraphs**:
   `Papers.arxiv_2303_00546.IsIdentityProductSet` (subsets whose element product equals `1`),
   `Papers.arxiv_2303_00546.maximalIdentityHypergraph` (inclusion-maximal identity-product
   subsets), and `Papers.arxiv_2303_00546.minimalIdentityHypergraph` (inclusion-minimal nonempty
   identity-product subsets).
2. **General structure of maximal and minimal identity hyperedges**: every maximal identity
   hyperedge contains `1`; the singleton `{1}` is always a minimal identity hyperedge; for any
   `x : G`, the inverse pair `{x, x⁻¹}` is a minimal identity hyperedge if and only if
   `orderOf x ≠ 2`; and
   `E(Papers.arxiv_2303_00546.maximalIdentityHypergraph G) = {Set.univ}` holds if and only if
   `{x : G | orderOf x = 2}.ncard ≠ 1` (established via the generalized Wilson product criterion
   `Papers.arxiv_2303_00546.finprod_univ_eq_one_iff`).
3. **Explicit classifications on `Multiplicative (ZMod 8)`**: `Multiplicative.ofAdd 4` is the
   unique involution of `Multiplicative (ZMod 8)`,
   `Papers.arxiv_2303_00546.maximalIdentityHypergraph` has exactly `5` hyperedges
   (`{0, 1, 4, 5, 6}`, `{0, 2, 3, 4, 7}`, `{0, 1, 2, 3, 4, 6}`, `{0, 2, 4, 5, 6, 7}`,
   `{0, 1, 2, 3, 5, 6, 7}`), and `Papers.arxiv_2303_00546.minimalIdentityHypergraph` has
   exactly `10` hyperedges (`{0}`, `{1, 7}`, `{2, 6}`, `{3, 5}`, `{1, 2, 5}`, `{3, 6, 7}`,
   `{1, 3, 4}`, `{4, 5, 7}`, `{1, 4, 5, 6}`, `{2, 3, 4, 7}`).
4. **Zero-involution and multiple-involution regime witnesses**: `Multiplicative (ZMod 3)` has `0`
   involutions and `E(maximalIdentityHypergraph (Multiplicative (ZMod 3))) = {Set.univ}`, while
   `Multiplicative (ZMod 2 × ZMod 2)` has `3` involutions and
   `E(maximalIdentityHypergraph (Multiplicative (ZMod 2 × ZMod 2))) = {Set.univ}`.

## Main declarations

- `Papers.arxiv_2303_00546.IsIdentityProductSet`,
  `Papers.arxiv_2303_00546.maximalIdentityHypergraph`,
  `Papers.arxiv_2303_00546.minimalIdentityHypergraph`
- `Papers.arxiv_2303_00546.one_mem_of_mem_maximalIdentityHypergraph`,
  `Papers.arxiv_2303_00546.singleton_one_mem_minimalIdentityHypergraph`,
  `Papers.arxiv_2303_00546.pair_inv_mem_minimalIdentityHypergraph_iff`
- `Papers.arxiv_2303_00546.finprod_univ_eq_one_iff`,
  `Papers.arxiv_2303_00546.prod_univ_eq_one_of_ncard_orderOf_eq_two_ne_one`,
  `Papers.arxiv_2303_00546.maximalIdentityHypergraph_edgeSet_eq_singleton_univ_iff`,
  `Papers.arxiv_2303_00546.maximalIdentityHypergraph_edgeSet_of_ncard_orderOf_eq_two_ne_one`
- `Papers.arxiv_2303_00546.orderOf_eq_two_zmod_eight`,
  `Papers.arxiv_2303_00546.mem_maximalIdentityHypergraph_zmod_eight_iff`,
  `Papers.arxiv_2303_00546.mem_minimalIdentityHypergraph_zmod_eight_three_six_seven`,
  `Papers.arxiv_2303_00546.mem_minimalIdentityHypergraph_zmod_eight_iff`
- `Papers.arxiv_2303_00546.ncard_orderOf_eq_two_zmod_three`,
  `Papers.arxiv_2303_00546.maximalIdentityHypergraph_zmod_three_edgeSet`,
  `Papers.arxiv_2303_00546.ncard_orderOf_eq_two_kleinFour`,
  `Papers.arxiv_2303_00546.maximalIdentityHypergraph_kleinFour_edgeSet`

## Source correspondence

- `Hypergraphs.tex`:
  - Section 6, Concluding Remarks (line 469): `Papers.arxiv_2303_00546.IsIdentityProductSet`,
    `Papers.arxiv_2303_00546.maximalIdentityHypergraph`,
    `Papers.arxiv_2303_00546.minimalIdentityHypergraph`,
    `Papers.arxiv_2303_00546.maximalIdentityHypergraph_edgeSet_eq_singleton_univ_iff`,
    `Papers.arxiv_2303_00546.singleton_one_mem_minimalIdentityHypergraph`,
    `Papers.arxiv_2303_00546.pair_inv_mem_minimalIdentityHypergraph_iff`,
    `Papers.arxiv_2303_00546.mem_maximalIdentityHypergraph_zmod_eight_iff`,
    `Papers.arxiv_2303_00546.mem_minimalIdentityHypergraph_zmod_eight_three_six_seven`,
    `Papers.arxiv_2303_00546.mem_minimalIdentityHypergraph_zmod_eight_iff`,
    `Papers.arxiv_2303_00546.ncard_orderOf_eq_two_zmod_three`,
    `Papers.arxiv_2303_00546.maximalIdentityHypergraph_zmod_three_edgeSet`,
    `Papers.arxiv_2303_00546.ncard_orderOf_eq_two_kleinFour`,
    `Papers.arxiv_2303_00546.maximalIdentityHypergraph_kleinFour_edgeSet`.

## Formalization Notes

- In Section 6 (`Hypergraphs.tex`, line 469, `arXiv:2303.00546v1`),
  the enumeration of hyperedges of the minimal identity hypergraph of `(ℤ₈, +₈)` lists nine subsets
  (`{0}`, `{1, 7}`, `{2, 6}`, `{3, 5}`, `{1, 2, 5}`, `{1, 3, 4}`, `{4, 5, 7}`, `{1, 4, 5, 6}`,
  `{2, 3, 4, 7}`), omitting `{3, 6, 7}` (the additive inverse of `{1, 2, 5}`, satisfying
  `3 + 6 + 7 = 16 ≡ 0 (mod 8)` with no proper nonempty zero-sum subset). Both
  `Papers.arxiv_2303_00546.mem_minimalIdentityHypergraph_zmod_eight_three_six_seven` and the
  complete `10`-hyperedge classification
  `Papers.arxiv_2303_00546.mem_minimalIdentityHypergraph_zmod_eight_iff` are proved below.
-/

@[expose] public section

namespace Papers.arxiv_2303_00546

open scoped Hypergraph

/-! ### 1. Identity-Product Sets and Maximal/Minimal Identity Hypergraphs -/

section IdentityHypergraphs

variable {G : Type*} [CommGroup G] [Finite G]

/-- A subset `E ⊆ G` of a finite abelian group `G` is an *identity-product set* if the product
of its elements equals `1`. -/
def IsIdentityProductSet (E : Set G) : Prop :=
  ∏ x ∈ (Set.toFinite E).toFinset, x = 1

lemma isIdentityProductSet_def (E : Set G) :
    IsIdentityProductSet E ↔ ∏ x ∈ (Set.toFinite E).toFinset, x = 1 := Iff.rfl

@[simp, grind =]
theorem isIdentityProductSet_iff {E : Set G} :
    IsIdentityProductSet E ↔ ∏ᶠ x ∈ E, x = 1 := by
  rw [isIdentityProductSet_def, finprod_mem_eq_finite_toFinset_prod _ (Set.toFinite E)]

/-- Product-equals-one characterization for a `Finset` viewed as a `Set`. -/
theorem isIdentityProductSet_coe_finset {s : Finset G} :
    IsIdentityProductSet (s : Set G) ↔ ∏ x ∈ s, x = 1 := by
  rw [isIdentityProductSet_iff, finprod_mem_coe_finset]

/-- The empty set is an identity-product set (`∏ x ∈ ∅, x = 1`). -/
theorem isIdentityProductSet_empty : IsIdentityProductSet (∅ : Set G) := by
  simp [isIdentityProductSet_iff]

/-- A singleton `{x}` is an identity-product set if and only if `x = 1`. -/
theorem isIdentityProductSet_singleton_iff {x : G} :
    IsIdentityProductSet ({x} : Set G) ↔ x = 1 := by
  rw [isIdentityProductSet_iff, finprod_mem_singleton]

variable (G) in
/-- The *maximal identity hypergraph* of a finite abelian group `G`: vertex set `Set.univ` and
hyperedges given by inclusion-maximal subsets `E ⊆ G` whose product equals `1`. -/
def maximalIdentityHypergraph : Hypergraph G where
  vertexSet := Set.univ
  edgeSet := {E : Set G | Maximal IsIdentityProductSet E}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

variable (G) in
lemma maximalIdentityHypergraph_def :
    maximalIdentityHypergraph G =
      ⟨Set.univ, {E : Set G | Maximal IsIdentityProductSet E},
        fun _ _ ↦ Set.subset_univ _⟩ := rfl

@[simp]
theorem maximalIdentityHypergraph_vertexSet : V(maximalIdentityHypergraph G) = Set.univ := rfl

/-- The hyperedge set of `Papers.arxiv_2303_00546.maximalIdentityHypergraph G` consists of
inclusion-maximal identity-product subsets of `G`. -/
theorem maximalIdentityHypergraph_edgeSet :
    E(maximalIdentityHypergraph G) = {E : Set G | Maximal IsIdentityProductSet E} := rfl

@[simp, grind =]
theorem mem_maximalIdentityHypergraph_edgeSet_iff {E : Set G} :
    E ∈ E(maximalIdentityHypergraph G) ↔ Maximal IsIdentityProductSet E := Iff.rfl

/-- Every hyperedge of `Papers.arxiv_2303_00546.maximalIdentityHypergraph G` contains the
identity `1`. -/
theorem one_mem_of_mem_maximalIdentityHypergraph {E : Set G}
    (hE : E ∈ E(maximalIdentityHypergraph G)) : (1 : G) ∈ E := by
  rw [mem_maximalIdentityHypergraph_edgeSet_iff] at hE
  by_contra h1
  have hins : IsIdentityProductSet (insert (1 : G) E) := by
    rw [isIdentityProductSet_iff, finprod_mem_insert _ h1 (Set.toFinite E), one_mul,
      ← isIdentityProductSet_iff]
    exact hE.prop
  exact h1 (hE.2 hins (Set.subset_insert 1 E) (Set.mem_insert 1 E))

variable (G) in
/-- The *minimal identity hypergraph* of a finite abelian group `G`: vertex set `Set.univ` and
hyperedges given by inclusion-minimal nonempty subsets `E ⊆ G` whose product equals `1`. -/
def minimalIdentityHypergraph : Hypergraph G where
  vertexSet := Set.univ
  edgeSet := {E : Set G | Minimal (fun s : Set G ↦ s.Nonempty ∧ IsIdentityProductSet s) E}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

variable (G) in
lemma minimalIdentityHypergraph_def :
    minimalIdentityHypergraph G =
      ⟨Set.univ,
        {E : Set G | Minimal (fun s : Set G ↦ s.Nonempty ∧ IsIdentityProductSet s) E},
        fun _ _ ↦ Set.subset_univ _⟩ := rfl

@[simp]
theorem minimalIdentityHypergraph_vertexSet : V(minimalIdentityHypergraph G) = Set.univ := rfl

/-- The hyperedge set of `Papers.arxiv_2303_00546.minimalIdentityHypergraph G` consists of
inclusion-minimal nonempty identity-product subsets of `G`. -/
theorem minimalIdentityHypergraph_edgeSet :
    E(minimalIdentityHypergraph G) =
      {E : Set G | Minimal (fun s : Set G ↦ s.Nonempty ∧ IsIdentityProductSet s) E} := rfl

@[simp, grind =]
theorem mem_minimalIdentityHypergraph_edgeSet_iff {E : Set G} :
    E ∈ E(minimalIdentityHypergraph G) ↔
      Minimal (fun s : Set G ↦ s.Nonempty ∧ IsIdentityProductSet s) E := Iff.rfl

variable (G) in
/-- The singleton `{1}` is always a hyperedge of
`Papers.arxiv_2303_00546.minimalIdentityHypergraph G`. -/
theorem singleton_one_mem_minimalIdentityHypergraph :
    ({1} : Set G) ∈ E(minimalIdentityHypergraph G) := by
  rw [mem_minimalIdentityHypergraph_edgeSet_iff]
  refine ⟨⟨Set.singleton_nonempty 1, isIdentityProductSet_singleton_iff.mpr rfl⟩,
    fun s hs hs1 ↦ ?_⟩
  rcases Set.subset_singleton_iff_eq.mp hs1 with rfl | rfl
  · exact (Set.not_nonempty_empty hs.1).elim
  · exact Set.Subset.rfl

/-- For any element `x : G`, the inverse pair `{x, x⁻¹}` is a hyperedge of
`Papers.arxiv_2303_00546.minimalIdentityHypergraph G` if and only if `x` is not an involution
(`orderOf x ≠ 2`). -/
theorem pair_inv_mem_minimalIdentityHypergraph_iff {x : G} :
    ({x, x⁻¹} : Set G) ∈ E(minimalIdentityHypergraph G) ↔ orderOf x ≠ 2 := by
  by_cases hx1 : x = 1
  · subst hx1
    have hord : orderOf (1 : G) ≠ 2 := by simp
    simpa [hord] using singleton_one_mem_minimalIdentityHypergraph G
  · rw [mem_minimalIdentityHypergraph_edgeSet_iff]
    constructor
    · intro hmem hord
      have hsq : x ^ 2 = 1 := by rw [← hord, pow_orderOf_eq_one]
      have hxinv : x⁻¹ = x := inv_eq_of_mul_eq_one_right (by simpa [sq] using hsq)
      rw [hxinv, Set.pair_eq_singleton] at hmem
      exact hx1 (isIdentityProductSet_singleton_iff.mp hmem.prop.2)
    · intro hord
      have hxinv : x ≠ x⁻¹ := by
        intro heq
        have hsq : x ^ 2 = 1 := by rw [sq]; nth_rw 2 [heq]; exact mul_inv_cancel x
        exact hord (orderOf_eq_prime hsq hx1)
      have hprod : IsIdentityProductSet ({x, x⁻¹} : Set G) := by
        rw [isIdentityProductSet_iff, finprod_mem_pair hxinv, mul_inv_cancel]
      refine ⟨⟨⟨x, Set.mem_insert x _⟩, hprod⟩, fun s ⟨hsne, hsid⟩ hs_sub ↦ ?_⟩
      by_contra hsub
      have hlt : s.ncard < ({x, x⁻¹} : Set G).ncard :=
        Set.ncard_lt_ncard ⟨hs_sub, hsub⟩ (Set.toFinite _)
      rw [Set.ncard_pair hxinv] at hlt
      have h1 : s.ncard = 1 := by
        have hpos : 0 < s.ncard := (Set.ncard_pos (Set.toFinite s)).mpr hsne
        omega
      obtain ⟨y, rfl⟩ := Set.ncard_eq_one.mp h1
      have hy1 : y = 1 := isIdentityProductSet_singleton_iff.mp hsid
      subst hy1
      rcases hs_sub (Set.mem_singleton 1) with h1x | h1inv
      · exact hx1 h1x.symm
      · exact hx1 (inv_eq_one.mp (Set.mem_singleton_iff.mp h1inv).symm)

/-! ### 2. Involution Theorem for `maximalIdentityHypergraph` -/

private lemma finprod_univ_eq_finprod_orderOf_eq_two :
    (∏ᶠ x : G, x) = ∏ᶠ x ∈ {x : G | orderOf x = 2}, x := by
  classical
  let _ := Fintype.ofFinite G
  let S2 : Finset G := Finset.univ.filter fun x : G ↦ orderOf x = 2
  let Srest : Finset G := Finset.univ.filter fun x : G ↦ orderOf x ≠ 2
  have hset : {x : G | orderOf x = 2} = (S2 : Set G) := by ext x; simp [S2]
  rw [← finprod_mem_univ, ← Finset.coe_univ, finprod_mem_coe_finset, hset, finprod_mem_coe_finset]
  have hpart : (Finset.univ : Finset G) = S2 ∪ Srest := by
    ext x; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, S2, Srest]
    exact iff_of_true trivial (em (orderOf x = 2))
  have hdisj : Disjoint S2 Srest := by
    rw [Finset.disjoint_filter]; intro x _ h1 h2; exact h2 h1
  rw [hpart, Finset.prod_union hdisj]
  suffices hrest : ∏ x ∈ Srest, x = 1 by rw [hrest, mul_one]
  refine Finset.prod_involution (fun x _ ↦ x⁻¹) (fun x _ ↦ mul_inv_cancel x)
    (fun x hx hx1 heq ↦ ?_) (fun x hx ↦ ?_) (fun x _ ↦ inv_inv x)
  · have hord : orderOf x ≠ 2 := (Finset.mem_filter.mp hx).2
    have hsq : x ^ 2 = 1 := by rw [sq]; nth_rw 2 [← heq]; exact mul_inv_cancel x
    exact hord (orderOf_eq_prime hsq hx1)
  · simp only [Srest, Finset.mem_filter, Finset.mem_univ, true_and, orderOf_inv]
    exact (Finset.mem_filter.mp hx).2

private lemma klein_subgroup_mul_mem {H : Type*} [CommGroup H] {a b x y : H}
    (ha2 : a * a = 1) (hb2 : b * b = 1)
    (hx : x ∈ ({1, a, b, a * b} : Set H)) (hy : y ∈ ({1, a, b, a * b} : Set H)) :
    x * y ∈ ({1, a, b, a * b} : Set H) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy ⊢
  rcases hx with hx | hx | hx | hx <;> rcases hy with hy | hy | hy | hy <;> rw [hx, hy]
  · exact Or.inl (mul_one 1)
  · exact Or.inr (Or.inl (one_mul a))
  · exact Or.inr (Or.inr (Or.inl (one_mul b)))
  · exact Or.inr (Or.inr (Or.inr (one_mul (a * b))))
  · exact Or.inr (Or.inl (mul_one a))
  · exact Or.inl ha2
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exact Or.inr (Or.inr (Or.inl (by rw [← mul_assoc, ha2, one_mul])))
  · exact Or.inr (Or.inr (Or.inl (mul_one b)))
  · exact Or.inr (Or.inr (Or.inr (mul_comm b a)))
  · exact Or.inl hb2
  · exact Or.inr (Or.inl (by rw [mul_left_comm, hb2, mul_one]))
  · exact Or.inr (Or.inr (Or.inr (mul_one (a * b))))
  · exact Or.inr (Or.inr (Or.inl (by rw [mul_right_comm, ha2, one_mul])))
  · exact Or.inr (Or.inl (by rw [mul_assoc, hb2, mul_one]))
  · exact Or.inl (by rw [mul_mul_mul_comm, ha2, hb2, one_mul])

/-- **Generalized Wilson Product Criterion for Finite Abelian Groups**: in any finite abelian group
`G`, the product `∏ᶠ x : G, x` of all elements equals `1` if and only if the number of involutions
`{x : G | orderOf x = 2}.ncard` is different from `1`. -/
theorem finprod_univ_eq_one_iff :
    (∏ᶠ x : G, x) = 1 ↔ {x : G | orderOf x = 2}.ncard ≠ 1 := by
  rw [finprod_univ_eq_finprod_orderOf_eq_two]
  set I : Set G := {x : G | orderOf x = 2}
  rcases eq_or_ne I.ncard 0 with h0 | hne0
  · rw [(Set.ncard_eq_zero (Set.toFinite I)).mp h0]
    simp
  · rcases eq_or_ne I.ncard 1 with h1 | hne1
    · obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp h1
      have hz2 : orderOf z = 2 := by
        have hmem : z ∈ I := hz ▸ Set.mem_singleton z
        exact hmem
      have hz_ne1 : z ≠ 1 := fun h ↦ by simp [h] at hz2
      rw [hz, finprod_mem_singleton, Set.ncard_singleton]
      exact ⟨fun h ↦ (hz_ne1 h).elim, fun h ↦ (h rfl).elim⟩
    · refine iff_of_true ?_ hne1
      have hge2 : 1 < I.ncard := by omega
      obtain ⟨a, b, haI, hbI, hab⟩ := (Set.one_lt_ncard_iff (Set.toFinite I)).mp hge2
      have ha2 : a ^ 2 = 1 := by rw [← (haI : orderOf a = 2), pow_orderOf_eq_one]
      have hb2 : b ^ 2 = 1 := by rw [← (hbI : orderOf b = 2), pow_orderOf_eq_one]
      have ha1 : a ≠ 1 := fun h ↦ by have h' : orderOf a = 2 := haI; simp [h] at h'
      have hb1 : b ≠ 1 := fun h ↦ by have h' : orderOf b = 2 := hbI; simp [h] at h'
      let H₂ : Subgroup G :=
        { carrier := {x : G | x ^ 2 = 1}
          mul_mem' := fun {x y} hx hy ↦ by
            change (x * y) ^ 2 = 1; rw [mul_pow, hx, hy, one_mul]
          one_mem' := one_pow 2
          inv_mem' := fun {x} hx ↦ by change x⁻¹ ^ 2 = 1; rw [inv_pow, hx, inv_one] }
      have hI_eq : insert (1 : G) I = (H₂ : Set G) := by
        ext x
        simp only [Set.mem_insert_iff, I, Set.mem_ofPred_eq, H₂, Subgroup.coe_set_mk]
        refine ⟨?_, fun hx2 ↦ ?_⟩
        · rintro (rfl | hord)
          · exact one_pow 2
          · change x ^ 2 = 1
            rw [← hord, pow_orderOf_eq_one]
        · by_cases hx1 : x = 1
          · exact Or.inl hx1
          · exact Or.inr (orderOf_eq_prime hx2 hx1)
      have h1_not_I : (1 : G) ∉ I := fun h ↦ by simp [I] at h
      have hprod_I : (∏ᶠ x ∈ I, x) = ∏ᶠ x ∈ (H₂ : Set G), x := by
        rw [← hI_eq, finprod_mem_insert _ h1_not_I (Set.toFinite I), one_mul]
      rw [hprod_I]
      classical
      let _ := Fintype.ofFinite H₂
      let _ := Fintype.ofFinite G
      have hsub_prod : (∏ᶠ x ∈ (H₂ : Set G), x) = ∏ u : H₂, (u : G) := by
        have hrange : (H₂ : Set G) = Set.range (Subtype.val : H₂ → G) :=
          Subtype.range_coe_subtype.symm
        rw [hrange, finprod_mem_range Subtype.val_injective, finprod_eq_prod_of_fintype]
      rw [hsub_prod]
      let a' : H₂ := ⟨a, ha2⟩
      let b' : H₂ := ⟨b, hb2⟩
      have hu_mul : ∀ u : H₂, u * u = 1 := fun u ↦ by
        have hu2 : (u : G) ^ 2 = 1 := u.2
        exact Subtype.ext (by simpa [sq] using hu2)
      have hu_inv : ∀ u : H₂, u⁻¹ = u := fun u ↦ inv_eq_of_mul_eq_one_right (hu_mul u)
      let K : Subgroup H₂ :=
        { carrier := {1, a', b', a' * b'}
          mul_mem' := fun hx hy ↦ klein_subgroup_mul_mem (hu_mul a') (hu_mul b') hx hy
          one_mem' := Set.mem_insert 1 _
          inv_mem' := fun {u} hu ↦ by rw [hu_inv u]; exact hu }
      let _ := Fintype.ofFinite (H₂ ⧸ K)
      let πK : H₂ →* H₂ ⧸ K := QuotientGroup.mk' K
      rw [← Finset.prod_fiberwise Finset.univ πK (fun u : H₂ ↦ (u : G))]
      refine Finset.prod_eq_one fun q _ ↦ ?_
      obtain ⟨c, rfl⟩ := QuotientGroup.mk'_surjective K q
      have ha'_ne1 : a' ≠ 1 := fun h ↦ ha1 (congrArg Subtype.val h)
      have hb'_ne1 : b' ≠ 1 := fun h ↦ hb1 (congrArg Subtype.val h)
      have hab' : a' ≠ b' := fun h ↦ hab (congrArg Subtype.val h)
      have hab_ne1 : a' * b' ≠ 1 := fun h ↦
        hab' (by rw [← mul_one a', ← hu_mul b', ← mul_assoc, h, one_mul])
      have hfib : Finset.univ.filter (fun u : H₂ ↦ πK u = πK c) =
          ({c, c * a', c * b', c * (a' * b')} : Finset H₂) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq, hu_inv u,
          mul_comm u c]
        change c * u ∈ ({1, a', b', a' * b'} : Set H₂) ↔ _
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        have hiff : ∀ k : H₂, c * u = k ↔ u = c * k := fun k ↦
          ⟨fun h ↦ by rw [← h, ← mul_assoc, hu_mul c, one_mul],
            fun h ↦ by rw [h, ← mul_assoc, hu_mul c, one_mul]⟩
        rw [hiff, hiff, hiff, hiff, mul_one]
      rw [hfib]
      have h12 : c ≠ c * a' := fun h ↦ ha'_ne1 (mul_left_cancel (h.symm.trans (mul_one c).symm))
      have h13 : c ≠ c * b' := fun h ↦ hb'_ne1 (mul_left_cancel (h.symm.trans (mul_one c).symm))
      have h14 : c ≠ c * (a' * b') := fun h ↦
        hab_ne1 (mul_left_cancel (h.symm.trans (mul_one c).symm))
      have h23 : c * a' ≠ c * b' := fun h ↦ hab' (mul_left_cancel h)
      have h24 : c * a' ≠ c * (a' * b') := fun h ↦ by
        have h' := mul_left_cancel h
        exact hb'_ne1 (mul_left_cancel (h'.symm.trans (mul_one a').symm))
      have h34 : c * b' ≠ c * (a' * b') := fun h ↦ by
        have h' : 1 * b' = a' * b' := (one_mul b').trans (mul_left_cancel h)
        exact ha'_ne1 (mul_right_cancel h').symm
      have hnot1 : c ∉ ({c * a', c * b', c * (a' * b')} : Finset H₂) := by simp [h12, h13, h14]
      have hnot2 : c * a' ∉ ({c * b', c * (a' * b')} : Finset H₂) := by simp [h23, h24]
      have hnot3 : c * b' ∉ ({c * (a' * b')} : Finset H₂) := by simp [h34]
      rw [Finset.prod_insert hnot1, Finset.prod_insert hnot2, Finset.prod_insert hnot3,
        Finset.prod_singleton]
      have hcG : (c : G) * (c : G) = 1 := congrArg Subtype.val (hu_mul c)
      have haG : (a' : G) * (a' : G) = 1 := congrArg Subtype.val (hu_mul a')
      have hbG : (b' : G) * (b' : G) = 1 := congrArg Subtype.val (hu_mul b')
      have hrearr :
          (c : G) * (((c * a' : H₂) : G) * (((c * b' : H₂) : G) * ((c * (a' * b') : H₂) : G))) =
            ((c : G) * (c : G)) * ((c : G) * (c : G)) *
              ((a' : G) * (a' : G)) * ((b' : G) * (b' : G)) := by
        simp only [Subgroup.coe_mul]; ac_rfl
      rw [hrearr, hcG, haG, hbG]
      simp

/-- **Involution Characterization for `maximalIdentityHypergraph`**: in a finite abelian group `G`,
`Set.univ` is the unique hyperedge of `Papers.arxiv_2303_00546.maximalIdentityHypergraph G` if
and only if the number of involutions in `G` is not `1` (i.e., `G` has either zero involutions or
more than one involution). -/
theorem maximalIdentityHypergraph_edgeSet_eq_singleton_univ_iff :
    E(maximalIdentityHypergraph G) = {Set.univ} ↔ {x : G | orderOf x = 2}.ncard ≠ 1 := by
  rw [← finprod_univ_eq_one_iff, ← finprod_mem_univ, ← isIdentityProductSet_iff]
  constructor
  · intro heq
    have hmem : (Set.univ : Set G) ∈ E(maximalIdentityHypergraph G) :=
      heq ▸ Set.mem_singleton Set.univ
    exact hmem.prop
  · intro huniv
    ext E
    rw [mem_maximalIdentityHypergraph_edgeSet_iff, Set.mem_singleton_iff]
    exact ⟨fun hE ↦ Set.eq_univ_of_univ_subset (hE.2 huniv (Set.subset_univ E)),
      fun hE ↦ hE ▸ ⟨huniv, fun _ _ _ ↦ Set.subset_univ _⟩⟩

/-- Direct implication form of the involution theorem: if `{x : G | orderOf x = 2}.ncard ≠ 1`,
then `E(Papers.arxiv_2303_00546.maximalIdentityHypergraph G) = {Set.univ}`. -/
theorem maximalIdentityHypergraph_edgeSet_of_ncard_orderOf_eq_two_ne_one
    (h : {x : G | orderOf x = 2}.ncard ≠ 1) :
    E(maximalIdentityHypergraph G) = {Set.univ} :=
  maximalIdentityHypergraph_edgeSet_eq_singleton_univ_iff.mpr h

end IdentityHypergraphs

/-- When `{x : G | orderOf x = 2}.ncard ≠ 1`, the product `∏ x : G, x` on a `Fintype` finite
abelian group equals `1`. -/
theorem prod_univ_eq_one_of_ncard_orderOf_eq_two_ne_one {G : Type*} [CommGroup G] [Fintype G]
    (h : {x : G | orderOf x = 2}.ncard ≠ 1) : (∏ x : G, x) = 1 := by
  rw [← finprod_eq_prod_of_fintype]
  exact finprod_univ_eq_one_iff.mpr h

/-! ### 3. Explicit Classifications on `Multiplicative (ZMod 8)` -/

section ZModEightIdentityHypergraphs

private lemma maximal_iff_mem_of_antichain {α : Type*} [PartialOrder α] {P : α → Prop}
    {M : Set α} (hM_prop : ∀ m ∈ M, P m) (hM_dom : ∀ x, P x → ∃ m ∈ M, x ≤ m)
    (hM_anti : ∀ m₁ ∈ M, ∀ m₂ ∈ M, m₁ ≤ m₂ → m₁ = m₂) {x : α} :
    Maximal P x ↔ x ∈ M := by
  constructor
  · intro hx
    obtain ⟨m, hmM, hxm⟩ := hM_dom x hx.prop
    exact le_antisymm hxm (hx.2 (hM_prop m hmM) hxm) ▸ hmM
  · intro hxM
    refine ⟨hM_prop x hxM, fun y hy hxy ↦ ?_⟩
    obtain ⟨m, hmM, hym⟩ := hM_dom y hy
    exact (hM_anti x hxM m hmM (hxy.trans hym)) ▸ hym

private lemma minimal_iff_mem_of_antichain {α : Type*} [PartialOrder α] {P : α → Prop}
    {M : Set α} (hM_prop : ∀ m ∈ M, P m) (hM_dom : ∀ x, P x → ∃ m ∈ M, m ≤ x)
    (hM_anti : ∀ m₁ ∈ M, ∀ m₂ ∈ M, m₁ ≤ m₂ → m₁ = m₂) {x : α} :
    Minimal P x ↔ x ∈ M := by
  constructor
  · intro hx
    obtain ⟨m, hmM, hmx⟩ := hM_dom x hx.prop
    exact le_antisymm (hx.2 (hM_prop m hmM) hmx) hmx ▸ hmM
  · intro hxM
    refine ⟨hM_prop x hxM, fun y hy hyx ↦ ?_⟩
    obtain ⟨m, hmM, hmy⟩ := hM_dom y hy
    exact (hM_anti m hmM x hxM (hmy.trans hyx)).symm ▸ hmy

/-- The cyclic group `Multiplicative (ZMod 8)` has `Multiplicative.ofAdd 4` as its unique
involution (`{x | orderOf x = 2}.ncard = 1`). -/
theorem orderOf_eq_two_zmod_eight :
    {x : Multiplicative (ZMod 8) | orderOf x = 2} = {Multiplicative.ofAdd 4} := by
  have hdec : ∀ x : Multiplicative (ZMod 8),
      (x ^ 2 = 1 ∧ x ≠ 1) ↔ x = Multiplicative.ofAdd 4 := by decide
  ext x
  rw [Set.mem_ofPred_eq, Set.mem_singleton_iff, ← hdec x]
  exact ⟨fun h ↦ ⟨by rw [← h, pow_orderOf_eq_one], fun h1 ↦ by simp [h1] at h⟩,
    fun ⟨h2, hne⟩ ↦ orderOf_eq_prime h2 hne⟩

private def zmod8MaskEval (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : ZMod 8 → Bool
  | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | 5 => b5 | 6 => b6 | 7 => b7

private def zmod8MaskSum (b1 b2 b3 b4 b5 b6 b7 : Bool) : ZMod 8 :=
  (if b1 then 1 else 0) + (if b2 then 2 else 0) + (if b3 then 3 else 0) +
    (if b4 then 4 else 0) + (if b5 then 5 else 0) + (if b6 then 6 else 0) +
    (if b7 then 7 else 0)

private def zmod8MaskSet (f : ZMod 8 → Bool) : Set (Multiplicative (ZMod 8)) :=
  {g | f g.toAdd = true}

private lemma zmod8MaskSet_subset_iff {f₁ f₂ : ZMod 8 → Bool} :
    zmod8MaskSet f₁ ⊆ zmod8MaskSet f₂ ↔ ∀ k : ZMod 8, f₁ k = true → f₂ k = true :=
  ⟨fun h k hk ↦ @h (Multiplicative.ofAdd k) hk, fun h g hg ↦ h g.toAdd hg⟩

private lemma isIdentityProductSet_iff_zmod8MaskSum
    (X : Set (Multiplicative (ZMod 8))) :
    IsIdentityProductSet X ↔
      zmod8MaskSum
        (Classical.propDecidable (Multiplicative.ofAdd 1 ∈ X)).decide
        (Classical.propDecidable (Multiplicative.ofAdd 2 ∈ X)).decide
        (Classical.propDecidable (Multiplicative.ofAdd 3 ∈ X)).decide
        (Classical.propDecidable (Multiplicative.ofAdd 4 ∈ X)).decide
        (Classical.propDecidable (Multiplicative.ofAdd 5 ∈ X)).decide
        (Classical.propDecidable (Multiplicative.ofAdd 6 ∈ X)).decide
        (Classical.propDecidable (Multiplicative.ofAdd 7 ∈ X)).decide = 0 := by
  classical
  let f (k : ZMod 8) : Bool := decide (Multiplicative.ofAdd k ∈ X)
  have hfin : (Set.toFinite X).toFinset =
      (Finset.univ.filter fun k : ZMod 8 ↦ f k = true).map Multiplicative.ofAdd.toEmbedding := by
    ext g
    simp [f]
  rw [isIdentityProductSet_def, hfin, Finset.prod_map]
  change (∏ k ∈ Finset.univ.filter (fun k : ZMod 8 ↦ f k = true), Multiplicative.ofAdd k) = 1 ↔ _
  rw [← ofAdd_sum, ← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff, Finset.sum_filter]
  have huniv : (Finset.univ : Finset (ZMod 8)) = {0, 1, 2, 3, 4, 5, 6, 7} := by decide
  rw [huniv]
  simp only [Finset.mem_insert, Finset.mem_singleton, (by decide : (0 : ZMod 8) ≠ 1),
    (by decide : (0 : ZMod 8) ≠ 2), (by decide : (0 : ZMod 8) ≠ 3), (by decide : (0 : ZMod 8) ≠ 4),
    (by decide : (0 : ZMod 8) ≠ 5), (by decide : (0 : ZMod 8) ≠ 6), (by decide : (0 : ZMod 8) ≠ 7),
    (by decide : (1 : ZMod 8) ≠ 2), (by decide : (1 : ZMod 8) ≠ 3), (by decide : (1 : ZMod 8) ≠ 4),
    (by decide : (1 : ZMod 8) ≠ 5), (by decide : (1 : ZMod 8) ≠ 6), (by decide : (1 : ZMod 8) ≠ 7),
    (by decide : (2 : ZMod 8) ≠ 3), (by decide : (2 : ZMod 8) ≠ 4), (by decide : (2 : ZMod 8) ≠ 5),
    (by decide : (2 : ZMod 8) ≠ 6), (by decide : (2 : ZMod 8) ≠ 7), (by decide : (3 : ZMod 8) ≠ 4),
    (by decide : (3 : ZMod 8) ≠ 5), (by decide : (3 : ZMod 8) ≠ 6), (by decide : (3 : ZMod 8) ≠ 7),
    (by decide : (4 : ZMod 8) ≠ 5), (by decide : (4 : ZMod 8) ≠ 6), (by decide : (4 : ZMod 8) ≠ 7),
    (by decide : (5 : ZMod 8) ≠ 6), (by decide : (5 : ZMod 8) ≠ 7), (by decide : (6 : ZMod 8) ≠ 7),
    or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, ite_self, zero_add]
  have h1 : f 1 = (Classical.propDecidable (Multiplicative.ofAdd 1 ∈ X)).decide := by simp [f]
  have h2 : f 2 = (Classical.propDecidable (Multiplicative.ofAdd 2 ∈ X)).decide := by simp [f]
  have h3 : f 3 = (Classical.propDecidable (Multiplicative.ofAdd 3 ∈ X)).decide := by simp [f]
  have h4 : f 4 = (Classical.propDecidable (Multiplicative.ofAdd 4 ∈ X)).decide := by simp [f]
  have h5 : f 5 = (Classical.propDecidable (Multiplicative.ofAdd 5 ∈ X)).decide := by simp [f]
  have h6 : f 6 = (Classical.propDecidable (Multiplicative.ofAdd 6 ∈ X)).decide := by simp [f]
  have h7 : f 7 = (Classical.propDecidable (Multiplicative.ofAdd 7 ∈ X)).decide := by simp [f]
  have hsum_eq :
      (if (Classical.propDecidable (Multiplicative.ofAdd 1 ∈ X)).decide = true then (1 : ZMod 8)
        else 0) +
      ((if (Classical.propDecidable (Multiplicative.ofAdd 2 ∈ X)).decide = true then 2 else 0) +
      ((if (Classical.propDecidable (Multiplicative.ofAdd 3 ∈ X)).decide = true then 3 else 0) +
      ((if (Classical.propDecidable (Multiplicative.ofAdd 4 ∈ X)).decide = true then 4 else 0) +
      ((if (Classical.propDecidable (Multiplicative.ofAdd 5 ∈ X)).decide = true then 5 else 0) +
      ((if (Classical.propDecidable (Multiplicative.ofAdd 6 ∈ X)).decide = true then 6 else 0) +
      (if (Classical.propDecidable (Multiplicative.ofAdd 7 ∈ X)).decide = true then 7 else 0)))))) =
      zmod8MaskSum
        (Classical.propDecidable (Multiplicative.ofAdd 1 ∈ X)).decide
        (Classical.propDecidable (Multiplicative.ofAdd 2 ∈ X)).decide
        (Classical.propDecidable (Multiplicative.ofAdd 3 ∈ X)).decide
        (Classical.propDecidable (Multiplicative.ofAdd 4 ∈ X)).decide
        (Classical.propDecidable (Multiplicative.ofAdd 5 ∈ X)).decide
        (Classical.propDecidable (Multiplicative.ofAdd 6 ∈ X)).decide
        (Classical.propDecidable (Multiplicative.ofAdd 7 ∈ X)).decide := by
    rw [zmod8MaskSum]; ac_rfl
  rw [h1, h2, h3, h4, h5, h6, h7, hsum_eq]

private def zmod8MaxMask : Fin 5 → ZMod 8 → Bool
  | 0 => zmod8MaskEval true true false false true true true false
  | 1 => zmod8MaskEval true false true true true false false true
  | 2 => zmod8MaskEval true true true true true false true false
  | 3 => zmod8MaskEval true false true false true true true true
  | 4 => zmod8MaskEval true true true true false true true true

private def zmod8MinMask : Fin 10 → ZMod 8 → Bool
  | 0 => zmod8MaskEval true false false false false false false false
  | 1 => zmod8MaskEval false true false false false false false true
  | 2 => zmod8MaskEval false false true false false false true false
  | 3 => zmod8MaskEval false false false true false true false false
  | 4 => zmod8MaskEval false true true false false true false false
  | 5 => zmod8MaskEval false false false true false false true true
  | 6 => zmod8MaskEval false true false true true false false false
  | 7 => zmod8MaskEval false false false false true true false true
  | 8 => zmod8MaskEval false true false false true true true false
  | 9 => zmod8MaskEval false false true true true false false true

private lemma zmod8_cases (k : ZMod 8) :
    k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by
  revert k; decide

private lemma classical_decide_eq_true (b : Bool) :
    (Classical.propDecidable (b = true)).decide = b := by
  cases b <;> simp

private lemma zmod8MaskEval_le_of_false {b0 b1 b2 b3 b4 b5 b6 b7 : Bool} {k : ZMod 8}
    (h : zmod8MaskEval false b1 b2 b3 b4 b5 b6 b7 k = true) :
    zmod8MaskEval b0 b1 b2 b3 b4 b5 b6 b7 k = true := by
  rcases zmod8_cases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    dsimp only [zmod8MaskEval] at h ⊢ <;>
    [cases h; exact h; exact h; exact h; exact h; exact h; exact h; exact h]

private lemma zmod8MaskSet_eq_of_decide (X : Set (Multiplicative (ZMod 8))) :
    X = zmod8MaskSet (zmod8MaskEval
      (Classical.propDecidable (Multiplicative.ofAdd 0 ∈ X)).decide
      (Classical.propDecidable (Multiplicative.ofAdd 1 ∈ X)).decide
      (Classical.propDecidable (Multiplicative.ofAdd 2 ∈ X)).decide
      (Classical.propDecidable (Multiplicative.ofAdd 3 ∈ X)).decide
      (Classical.propDecidable (Multiplicative.ofAdd 4 ∈ X)).decide
      (Classical.propDecidable (Multiplicative.ofAdd 5 ∈ X)).decide
      (Classical.propDecidable (Multiplicative.ofAdd 6 ∈ X)).decide
      (Classical.propDecidable (Multiplicative.ofAdd 7 ∈ X)).decide) := by
  ext g
  obtain ⟨k, rfl⟩ := Multiplicative.ofAdd.surjective g
  simp only [zmod8MaskSet, Set.mem_ofPred_eq, toAdd_ofAdd]
  rcases zmod8_cases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [zmod8MaskEval]

/-- **Maximal Identity Hypergraph of `(ℤ₈, +₈)`**: the hyperedges of
`Papers.arxiv_2303_00546.maximalIdentityHypergraph (Multiplicative (ZMod 8))` are precisely the
`5` subsets corresponding to `{0, 1, 4, 5, 6}`, `{0, 2, 3, 4, 7}`, `{0, 1, 2, 3, 4, 6}`,
`{0, 2, 4, 5, 6, 7}`, and `{0, 1, 2, 3, 5, 6, 7}`. -/
theorem mem_maximalIdentityHypergraph_zmod_eight_iff
    {E : Set (Multiplicative (ZMod 8))} :
    E ∈ E(maximalIdentityHypergraph (Multiplicative (ZMod 8))) ↔
      E = {Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, Multiplicative.ofAdd 4,
            Multiplicative.ofAdd 5, Multiplicative.ofAdd 6} ∨
      E = {Multiplicative.ofAdd 0, Multiplicative.ofAdd 2, Multiplicative.ofAdd 3,
            Multiplicative.ofAdd 4, Multiplicative.ofAdd 7} ∨
      E = {Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, Multiplicative.ofAdd 2,
            Multiplicative.ofAdd 3, Multiplicative.ofAdd 4, Multiplicative.ofAdd 6} ∨
      E = {Multiplicative.ofAdd 0, Multiplicative.ofAdd 2, Multiplicative.ofAdd 4,
            Multiplicative.ofAdd 5, Multiplicative.ofAdd 6, Multiplicative.ofAdd 7} ∨
      E = {Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, Multiplicative.ofAdd 2,
            Multiplicative.ofAdd 3, Multiplicative.ofAdd 5, Multiplicative.ofAdd 6,
            Multiplicative.ofAdd 7} := by
  have hdom : ∀ b1 b2 b3 b4 b5 b6 b7 : Bool,
      zmod8MaskSum b1 b2 b3 b4 b5 b6 b7 = 0 →
        ∃ i : Fin 5, ∀ k : ZMod 8,
          zmod8MaskEval true b1 b2 b3 b4 b5 b6 b7 k = true → zmod8MaxMask i k = true := by decide
  have hprop : ∀ i : Fin 5,
      zmod8MaskSum (zmod8MaxMask i 1) (zmod8MaxMask i 2) (zmod8MaxMask i 3) (zmod8MaxMask i 4)
        (zmod8MaxMask i 5) (zmod8MaxMask i 6) (zmod8MaxMask i 7) = 0 := by decide
  have hanti : ∀ i j : Fin 5,
      (∀ k : ZMod 8, zmod8MaxMask i k = true → zmod8MaxMask j k = true) → i = j := by decide
  let M : Set (Set (Multiplicative (ZMod 8))) :=
    Set.range fun i : Fin 5 ↦ zmod8MaskSet (zmod8MaxMask i)
  have hmax : Maximal IsIdentityProductSet E ↔ E ∈ M := by
    refine maximal_iff_mem_of_antichain ?_ ?_ ?_
    · rintro _ ⟨i, rfl⟩
      rw [isIdentityProductSet_iff_zmod8MaskSum]
      have hconv : ∀ k : ZMod 8,
          (Classical.propDecidable
            (Multiplicative.ofAdd k ∈ zmod8MaskSet (zmod8MaxMask i))).decide =
            zmod8MaxMask i k := fun k ↦ by
        simp only [zmod8MaskSet, Set.mem_ofPred_eq, toAdd_ofAdd]
        exact classical_decide_eq_true _
      rw [hconv 1, hconv 2, hconv 3, hconv 4, hconv 5, hconv 6, hconv 7]
      exact hprop i
    · intro X hX
      rw [isIdentityProductSet_iff_zmod8MaskSum] at hX
      obtain ⟨i, hi⟩ := hdom _ _ _ _ _ _ _ hX
      refine ⟨zmod8MaskSet (zmod8MaxMask i), ⟨i, rfl⟩, ?_⟩
      rw [zmod8MaskSet_eq_of_decide X, zmod8MaskSet_subset_iff]
      intro k hk
      refine hi k ?_
      fin_cases k
      · rfl
      · exact hk
      · exact hk
      · exact hk
      · exact hk
      · exact hk
      · exact hk
      · exact hk
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
      rw [zmod8MaskSet_subset_iff] at hij
      rw [hanti i j hij]
  have hsets :
      zmod8MaskSet (zmod8MaxMask 0) =
        {Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, Multiplicative.ofAdd 4,
          Multiplicative.ofAdd 5, Multiplicative.ofAdd 6} ∧
      zmod8MaskSet (zmod8MaxMask 1) =
        {Multiplicative.ofAdd 0, Multiplicative.ofAdd 2, Multiplicative.ofAdd 3,
          Multiplicative.ofAdd 4, Multiplicative.ofAdd 7} ∧
      zmod8MaskSet (zmod8MaxMask 2) =
        {Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, Multiplicative.ofAdd 2,
          Multiplicative.ofAdd 3, Multiplicative.ofAdd 4, Multiplicative.ofAdd 6} ∧
      zmod8MaskSet (zmod8MaxMask 3) =
        {Multiplicative.ofAdd 0, Multiplicative.ofAdd 2, Multiplicative.ofAdd 4,
          Multiplicative.ofAdd 5, Multiplicative.ofAdd 6, Multiplicative.ofAdd 7} ∧
      zmod8MaskSet (zmod8MaxMask 4) =
        {Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, Multiplicative.ofAdd 2,
          Multiplicative.ofAdd 3, Multiplicative.ofAdd 5, Multiplicative.ofAdd 6,
          Multiplicative.ofAdd 7} := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      (ext g; obtain ⟨k, rfl⟩ := Multiplicative.ofAdd.surjective g;
        simp only [zmod8MaskSet, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
          toAdd_ofAdd, Multiplicative.ofAdd.injective.eq_iff];
        revert k; decide)
  rw [mem_maximalIdentityHypergraph_edgeSet_iff, hmax]
  have hM_iff : E ∈ M ↔
      E = zmod8MaskSet (zmod8MaxMask 0) ∨ E = zmod8MaskSet (zmod8MaxMask 1) ∨
      E = zmod8MaskSet (zmod8MaxMask 2) ∨ E = zmod8MaskSet (zmod8MaxMask 3) ∨
      E = zmod8MaskSet (zmod8MaxMask 4) := by
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> dsimp only <;>
        [exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inl rfl));
         exact Or.inr (Or.inr (Or.inr (Or.inl rfl)));
         exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))]
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
  rw [hM_iff, hsets.1, hsets.2.1, hsets.2.2.1, hsets.2.2.2.1, hsets.2.2.2.2]

/-- **Minimal Identity Hypergraph of `(ℤ₈, +₈)`**: the `10` hyperedges of
`Papers.arxiv_2303_00546.minimalIdentityHypergraph (Multiplicative (ZMod 8))` are `{0}`,
`{1, 7}`, `{2, 6}`, `{3, 5}`, `{1, 2, 5}`, `{3, 6, 7}`, `{1, 3, 4}`, `{4, 5, 7}`,
`{1, 4, 5, 6}`, and `{2, 3, 4, 7}`. -/
theorem mem_minimalIdentityHypergraph_zmod_eight_iff
    {E : Set (Multiplicative (ZMod 8))} :
    E ∈ E(minimalIdentityHypergraph (Multiplicative (ZMod 8))) ↔
      E = {Multiplicative.ofAdd 0} ∨
      E = {Multiplicative.ofAdd 1, Multiplicative.ofAdd 7} ∨
      E = {Multiplicative.ofAdd 2, Multiplicative.ofAdd 6} ∨
      E = {Multiplicative.ofAdd 3, Multiplicative.ofAdd 5} ∨
      E = {Multiplicative.ofAdd 1, Multiplicative.ofAdd 2, Multiplicative.ofAdd 5} ∨
      E = {Multiplicative.ofAdd 3, Multiplicative.ofAdd 6, Multiplicative.ofAdd 7} ∨
      E = {Multiplicative.ofAdd 1, Multiplicative.ofAdd 3, Multiplicative.ofAdd 4} ∨
      E = {Multiplicative.ofAdd 4, Multiplicative.ofAdd 5, Multiplicative.ofAdd 7} ∨
      E = {Multiplicative.ofAdd 1, Multiplicative.ofAdd 4, Multiplicative.ofAdd 5,
            Multiplicative.ofAdd 6} ∨
      E = {Multiplicative.ofAdd 2, Multiplicative.ofAdd 3, Multiplicative.ofAdd 4,
            Multiplicative.ofAdd 7} := by
  have hdom_false : ∀ b1 b2 b3 b5 b6 b7 : Bool,
      (b1 || b2 || b3 || b5 || b6 || b7) = true →
      zmod8MaskSum b1 b2 b3 false b5 b6 b7 = 0 →
        ∃ i : Fin 10, ∀ k : ZMod 8,
          zmod8MinMask i k = true →
            zmod8MaskEval false b1 b2 b3 false b5 b6 b7 k = true := by decide
  have hdom_true : ∀ b1 b2 b3 b5 b6 b7 : Bool,
      zmod8MaskSum b1 b2 b3 true b5 b6 b7 = 0 →
        ∃ i : Fin 10, ∀ k : ZMod 8,
          zmod8MinMask i k = true →
            zmod8MaskEval false b1 b2 b3 true b5 b6 b7 k = true := by decide
  have hprop : ∀ i : Fin 10,
      (∃ k : ZMod 8, zmod8MinMask i k = true) ∧
      zmod8MaskSum (zmod8MinMask i 1) (zmod8MinMask i 2) (zmod8MinMask i 3) (zmod8MinMask i 4)
        (zmod8MinMask i 5) (zmod8MinMask i 6) (zmod8MinMask i 7) = 0 := by decide
  have hanti : ∀ i j : Fin 10,
      (∀ k : ZMod 8, zmod8MinMask i k = true → zmod8MinMask j k = true) → i = j := by decide
  let M : Set (Set (Multiplicative (ZMod 8))) :=
    Set.range fun i : Fin 10 ↦ zmod8MaskSet (zmod8MinMask i)
  have hmin : Minimal (fun s : Set (Multiplicative (ZMod 8)) ↦ s.Nonempty ∧ IsIdentityProductSet s)
      E ↔ E ∈ M := by
    refine minimal_iff_mem_of_antichain ?_ ?_ ?_
    · rintro _ ⟨i, rfl⟩
      obtain ⟨⟨k, hk⟩, hsum⟩ := hprop i
      refine ⟨⟨Multiplicative.ofAdd k, hk⟩, ?_⟩
      rw [isIdentityProductSet_iff_zmod8MaskSum]
      have hconv : ∀ r : ZMod 8,
          (Classical.propDecidable
            (Multiplicative.ofAdd r ∈ zmod8MaskSet (zmod8MinMask i))).decide =
            zmod8MinMask i r := fun r ↦ by
        simp only [zmod8MaskSet, Set.mem_ofPred_eq, toAdd_ofAdd]
        exact classical_decide_eq_true _
      rw [hconv 1, hconv 2, hconv 3, hconv 4, hconv 5, hconv 6, hconv 7]
      exact hsum
    · rintro X ⟨hXne, hXid⟩
      by_cases h0X : Multiplicative.ofAdd 0 ∈ X
      · refine ⟨zmod8MaskSet (zmod8MinMask 0), ⟨0, rfl⟩, ?_⟩
        intro g hg
        obtain ⟨k, rfl⟩ := Multiplicative.ofAdd.surjective g
        simp only [zmod8MaskSet, Set.mem_ofPred_eq, toAdd_ofAdd] at hg
        have hk0 : k = 0 := by revert k hg; decide
        exact hk0 ▸ h0X
      · rw [isIdentityProductSet_iff_zmod8MaskSum] at hXid
        cases hb4 : (Classical.propDecidable (Multiplicative.ofAdd 4 ∈ X)).decide
        · rw [hb4] at hXid
          have hor :
              ((Classical.propDecidable (Multiplicative.ofAdd 1 ∈ X)).decide ||
                (Classical.propDecidable (Multiplicative.ofAdd 2 ∈ X)).decide ||
                (Classical.propDecidable (Multiplicative.ofAdd 3 ∈ X)).decide ||
                (Classical.propDecidable (Multiplicative.ofAdd 5 ∈ X)).decide ||
                (Classical.propDecidable (Multiplicative.ofAdd 6 ∈ X)).decide ||
                (Classical.propDecidable (Multiplicative.ofAdd 7 ∈ X)).decide) = true := by
            obtain ⟨g, hg⟩ := hXne
            obtain ⟨k, rfl⟩ := Multiplicative.ofAdd.surjective g
            rcases zmod8_cases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact (h0X hg).elim
            · simp [hg]
            · simp [hg]
            · simp [hg]
            · exfalso
              have h4 : (Classical.propDecidable (Multiplicative.ofAdd 4 ∈ X)).decide = true := by
                simp [hg]
              rw [hb4] at h4; cases h4
            · simp [hg]
            · simp [hg]
            · simp [hg]
          obtain ⟨i, hi⟩ := hdom_false _ _ _ _ _ _ hor hXid
          refine ⟨zmod8MaskSet (zmod8MinMask i), ⟨i, rfl⟩, ?_⟩
          rw [zmod8MaskSet_eq_of_decide X, zmod8MaskSet_subset_iff, hb4]
          exact fun k hk ↦ zmod8MaskEval_le_of_false (hi k hk)
        · rw [hb4] at hXid
          obtain ⟨i, hi⟩ := hdom_true _ _ _ _ _ _ hXid
          refine ⟨zmod8MaskSet (zmod8MinMask i), ⟨i, rfl⟩, ?_⟩
          rw [zmod8MaskSet_eq_of_decide X, zmod8MaskSet_subset_iff, hb4]
          exact fun k hk ↦ zmod8MaskEval_le_of_false (hi k hk)
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
      rw [zmod8MaskSet_subset_iff] at hij
      rw [hanti i j hij]
  have hsets :
      zmod8MaskSet (zmod8MinMask 0) = {Multiplicative.ofAdd 0} ∧
      zmod8MaskSet (zmod8MinMask 1) = {Multiplicative.ofAdd 1, Multiplicative.ofAdd 7} ∧
      zmod8MaskSet (zmod8MinMask 2) = {Multiplicative.ofAdd 2, Multiplicative.ofAdd 6} ∧
      zmod8MaskSet (zmod8MinMask 3) = {Multiplicative.ofAdd 3, Multiplicative.ofAdd 5} ∧
      zmod8MaskSet (zmod8MinMask 4) =
        {Multiplicative.ofAdd 1, Multiplicative.ofAdd 2, Multiplicative.ofAdd 5} ∧
      zmod8MaskSet (zmod8MinMask 5) =
        {Multiplicative.ofAdd 3, Multiplicative.ofAdd 6, Multiplicative.ofAdd 7} ∧
      zmod8MaskSet (zmod8MinMask 6) =
        {Multiplicative.ofAdd 1, Multiplicative.ofAdd 3, Multiplicative.ofAdd 4} ∧
      zmod8MaskSet (zmod8MinMask 7) =
        {Multiplicative.ofAdd 4, Multiplicative.ofAdd 5, Multiplicative.ofAdd 7} ∧
      zmod8MaskSet (zmod8MinMask 8) =
        {Multiplicative.ofAdd 1, Multiplicative.ofAdd 4, Multiplicative.ofAdd 5,
          Multiplicative.ofAdd 6} ∧
      zmod8MaskSet (zmod8MinMask 9) =
        {Multiplicative.ofAdd 2, Multiplicative.ofAdd 3, Multiplicative.ofAdd 4,
          Multiplicative.ofAdd 7} := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (ext g; obtain ⟨k, rfl⟩ := Multiplicative.ofAdd.surjective g;
        simp only [zmod8MaskSet, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
          toAdd_ofAdd, Multiplicative.ofAdd.injective.eq_iff];
        revert k; decide)
  rw [mem_minimalIdentityHypergraph_edgeSet_iff, hmin]
  have hM_iff : E ∈ M ↔
      E = zmod8MaskSet (zmod8MinMask 0) ∨ E = zmod8MaskSet (zmod8MinMask 1) ∨
      E = zmod8MaskSet (zmod8MinMask 2) ∨ E = zmod8MaskSet (zmod8MinMask 3) ∨
      E = zmod8MaskSet (zmod8MinMask 4) ∨ E = zmod8MaskSet (zmod8MinMask 5) ∨
      E = zmod8MaskSet (zmod8MinMask 6) ∨ E = zmod8MaskSet (zmod8MinMask 7) ∨
      E = zmod8MaskSet (zmod8MinMask 8) ∨ E = zmod8MaskSet (zmod8MinMask 9) := by
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> dsimp only <;>
        [exact Or.inl rfl;
         exact Or.inr (Or.inl rfl);
         exact Or.inr (Or.inr (Or.inl rfl));
         exact Or.inr (Or.inr (Or.inr (Or.inl rfl)));
         exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))));
         exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))));
         exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))));
         exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))));
         exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))));
         exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))]
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨5, rfl⟩
      · exact ⟨6, rfl⟩
      · exact ⟨7, rfl⟩
      · exact ⟨8, rfl⟩
      · exact ⟨9, rfl⟩
  rw [hM_iff, hsets.1, hsets.2.1, hsets.2.2.1, hsets.2.2.2.1, hsets.2.2.2.2.1,
    hsets.2.2.2.2.2.1, hsets.2.2.2.2.2.2.1, hsets.2.2.2.2.2.2.2.1, hsets.2.2.2.2.2.2.2.2.1,
    hsets.2.2.2.2.2.2.2.2.2]

/-- Explicit verification of the tenth hyperedge `{3, 6, 7}` of
`Papers.arxiv_2303_00546.minimalIdentityHypergraph (Multiplicative (ZMod 8))` omitted from the
list in Section 6 of `arXiv:2303.00546v1`. -/
theorem mem_minimalIdentityHypergraph_zmod_eight_three_six_seven :
    ({Multiplicative.ofAdd 3, Multiplicative.ofAdd 6, Multiplicative.ofAdd 7} :
      Set (Multiplicative (ZMod 8))) ∈
        E(minimalIdentityHypergraph (Multiplicative (ZMod 8))) := by
  rw [mem_minimalIdentityHypergraph_zmod_eight_iff]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))

end ZModEightIdentityHypergraphs

/-! ### 4. Zero-Involution and Multiple-Involution Regime Witnesses -/

section InvolutionRegimeWitnesses

/-- The cyclic group `Multiplicative (ZMod 3)` has zero involutions. -/
theorem ncard_orderOf_eq_two_zmod_three :
    {x : Multiplicative (ZMod 3) | orderOf x = 2}.ncard = 0 := by
  have hdec : ∀ x : Multiplicative (ZMod 3), ¬(x ^ 2 = 1 ∧ x ≠ 1) := by decide
  have hempty : {x : Multiplicative (ZMod 3) | orderOf x = 2} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    exact hdec x ⟨by rw [← h, pow_orderOf_eq_one], fun h1 ↦ by simp [h1] at h⟩
  rw [hempty, Set.ncard_empty]

/-- Witness for the zero-involution regime: `Set.univ` is the unique hyperedge of
`Papers.arxiv_2303_00546.maximalIdentityHypergraph (Multiplicative (ZMod 3))`. -/
theorem maximalIdentityHypergraph_zmod_three_edgeSet :
    E(maximalIdentityHypergraph (Multiplicative (ZMod 3))) = {Set.univ} :=
  maximalIdentityHypergraph_edgeSet_of_ncard_orderOf_eq_two_ne_one
    (by rw [ncard_orderOf_eq_two_zmod_three]; decide)

/-- The Klein four-group `Multiplicative (ZMod 2 × ZMod 2)` has `3` involutions. -/
theorem ncard_orderOf_eq_two_kleinFour :
    {x : Multiplicative (ZMod 2 × ZMod 2) | orderOf x = 2}.ncard = 3 := by
  have hdec : ∀ x : Multiplicative (ZMod 2 × ZMod 2),
      (x ^ 2 = 1 ∧ x ≠ 1) ↔
        x = Multiplicative.ofAdd (1, 0) ∨ x = Multiplicative.ofAdd (0, 1) ∨
          x = Multiplicative.ofAdd (1, 1) := by decide
  have hset : {x : Multiplicative (ZMod 2 × ZMod 2) | orderOf x = 2} =
      {Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (0, 1),
        Multiplicative.ofAdd (1, 1)} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, ← hdec x]
    exact ⟨fun h ↦ ⟨by have hp := pow_orderOf_eq_one x; rwa [h] at hp,
        fun h1 ↦ by simp [h1] at h⟩,
      fun ⟨h2, hne⟩ ↦ orderOf_eq_prime h2 hne⟩
  rw [hset, Set.ncard_insert_of_notMem (by decide), Set.ncard_pair (by decide)]

/-- Witness for the multiple-involution regime: `Set.univ` is the unique hyperedge of
`Papers.arxiv_2303_00546.maximalIdentityHypergraph (Multiplicative (ZMod 2 × ZMod 2))`. -/
theorem maximalIdentityHypergraph_kleinFour_edgeSet :
    E(maximalIdentityHypergraph (Multiplicative (ZMod 2 × ZMod 2))) = {Set.univ} :=
  maximalIdentityHypergraph_edgeSet_of_ncard_orderOf_eq_two_ne_one
    (by rw [ncard_orderOf_eq_two_kleinFour]; decide)

end InvolutionRegimeWitnesses

end Papers.arxiv_2303_00546
