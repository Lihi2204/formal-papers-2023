module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liao Qianfen, Liu Weijun, Zhang Pengli,
   "Some properties of generalized Cayley graphs", arXiv:2310.19370,
   https://arxiv.org/abs/2310.19370. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Papers.arxiv_2310_19370.Bridges
public import Papers.arxiv_2310_19370.SmallGroupModels
import Papers.arxiv_2310_19370.ConnectedCriteria

/-!
# Non-Abelian Witness Constructions for Orders 10, 12, 20, 24, and 30

This module constructs explicit cubic generalized Cayley graph witnesses showing that none of the
remaining non-abelian candidate groups of orders `10`, `12`, `20`, `24`, and `30` has the property
that all of its cubic generalized Cayley graphs are connected and integral:

1. **`DihedralGroup 5` ($D_{10}$, order `10`)**: admits a connected cubic generalized Cayley graph
   that is not integral (`12 ∤ tr(A^4) - tr(A^2) = 160`).
2. **`alternatingGroup (Fin 4)` ($A_4$) and `alternatingGroup (Fin 4) × Multiplicative (ZMod 2)`
   ($A_4 \times \mathbb{Z}_2$)**: admit disconnected cubic generalized Cayley graphs.
3. **Split metacyclic groups `Frobenius20` ($F_{5,4}$), `MetacyclicU24` ($U_{24}$), and
   `MetacyclicU30` ($U_{30}$)**: admit disconnected cubic generalized Cayley graphs supported on
   proper acting cyclic subgroups.
4. **Remaining groups of orders `24` and `30`**: `QuaternionGroup 2 × Multiplicative (ZMod 3)`
   ($Q_8 \times \mathbb{Z}_3$), `DihedralGroup 12` ($D_{24}$), `Equiv.Perm (Fin 4)`
   ($\mathrm{Sym}(4)$), `DihedralGroup 4 × Multiplicative (ZMod 3)` ($D_8 \times \mathbb{Z}_3$),
   `SemidirectV24` ($V_{24}$), `DihedralGroup 15` ($D_{30}$), and
   `DihedralGroup 5 × Multiplicative (ZMod 3)` ($D_{10} \times \mathbb{Z}_3$) each admit a
   disconnected cubic generalized Cayley graph.

## Main declarations

All declarations below reside in `namespace Papers.«arxiv-2310.19370»`:

* `exists_connected_not_isIntegral_cubic_genCayleyGraph_dihedralGroup_five`.
* `exists_disconnected_cubic_genCayleyGraph_alternatingGroup_fin_four`,
  `exists_disconnected_cubic_genCayleyGraph_frobenius20`.
* `exists_disconnected_cubic_genCayleyGraph_alternatingGroup_fin_four_prod_zmod_two`,
  `exists_disconnected_cubic_genCayleyGraph_quaternionGroup_two_prod_zmod_three`,
  `exists_disconnected_cubic_genCayleyGraph_dihedralGroup_twelve`,
  `exists_disconnected_cubic_genCayleyGraph_perm_fin_four`,
  `exists_disconnected_cubic_genCayleyGraph_dihedralGroup_four_prod_zmod_three`,
  `exists_disconnected_cubic_genCayleyGraph_metacyclicU24`,
  `exists_disconnected_cubic_genCayleyGraph_semidirectV24`.
* `exists_disconnected_cubic_genCayleyGraph_dihedralGroup_fifteen`,
  `exists_disconnected_cubic_genCayleyGraph_metacyclicU30`, `d10ProdZ3Aut`,
  `not_isGenCayleySet_dihedralGroup_five_prod_zmod_three_rotation_set`,
  `exists_disconnected_cubic_genCayleyGraph_dihedralGroup_five_prod_zmod_three`.

## Source correspondence

Corresponds to Q. Liao, W. Liu, and P.-L. Zhang, *Some properties of generalized Cayley graphs*,
`arXiv:2310.19370v1`, Section 4, proof of Theorem 4.10 (`\label{thm4.16}`), Cases 3–7.
-/

public section

namespace Papers.arxiv_2310_19370

open SimpleGraph
open scoped Pointwise

/-! ### 1. Shared Disconnectedness, Dihedral Automorphism, and Product Helpers -/

section SharedHelpers

/-- Scoped decidable membership in `alternatingGroup (Fin n)` via `Equiv.Perm.sign = 1`. -/
scoped instance instDecidableMemAlternatingGroup {n : ℕ} :
    DecidablePred (· ∈ alternatingGroup (Fin n)) :=
  fun σ ↦ decidable_of_iff (Equiv.Perm.sign σ = 1) Equiv.Perm.mem_alternatingGroup.symm

private lemma not_connected_of_subset_proper_subgroup {G : Type*} [Group G] [Finite G]
    {α : MulAut G} {S : Set G} (hS : IsGenCayleySet α S) (H : Subgroup G) (hsub : S ⊆ (H : Set G))
    {g : G} (hg : g ∉ H) : ¬ (genCayleyGraph α S).Connected := fun hConn ↦
  hg (((hS.connected_genCayleyGraph_iff.mp hConn).1 ▸ (Subgroup.closure_le H).mpr hsub)
    (Subgroup.mem_top g))

private def dihedralInvAut (n : ℕ) (k a : ZMod n) (hk : k * k = 1) (ha : a + k * a = 0) :
    MulAut (DihedralGroup n) where
  toFun
    | .r i => .r (k * i)
    | .sr i => .sr (a + k * i)
  invFun
    | .r i => .r (k * i)
    | .sr i => .sr (a + k * i)
  left_inv := by
    rintro (i | i) <;> dsimp only
    · rw [← mul_assoc, hk, one_mul]
    · have h : a + k * (a + k * i) = (a + k * a) + (k * k) * i := by ring
      rw [h, ha, hk, zero_add, one_mul]
  right_inv := by
    rintro (i | i) <;> dsimp only
    · rw [← mul_assoc, hk, one_mul]
    · have h : a + k * (a + k * i) = (a + k * a) + (k * k) * i := by ring
      rw [h, ha, hk, zero_add, one_mul]
  map_mul' := by rintro (i | i) (j | j) <;> simp <;> ring

private lemma isInvolutory_dihedralInvAut {n : ℕ} {k a : ZMod n} (hk : k * k = 1)
    (ha : a + k * a = 0) (hk1 : k ≠ 1) :
    IsInvolutory (dihedralInvAut n k a hk ha) := by
  refine ⟨?_, fun h1 ↦ hk1 ?_⟩
  · ext x
    exact (dihedralInvAut n k a hk ha).left_inv x
  · have h := DFunLike.congr_fun h1 (.r 1)
    change DihedralGroup.r (k * 1) = .r 1 at h
    simpa using DihedralGroup.r.inj h

private lemma exists_disconnected_cubic_prod_zmod_three {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] {β : MulAut G} (hβ : IsInvolutory β) {x y : G}
    (hx : x ∈ genCayleyBigOmega β) (hy : y ∉ Subgroup.zpowers x) :
    ∃ (α : MulAut (G × Multiplicative (ZMod 3)))
      (S : Finset (G × Multiplicative (ZMod 3))),
      IsInvolutory α ∧ IsGenCayleySet α (S : Set (G × Multiplicative (ZMod 3))) ∧
        (genCayleyGraph α (S : Set (G × Multiplicative (ZMod 3)))).IsRegularOfDegree 3 ∧
        ¬ (genCayleyGraph α (S : Set (G × Multiplicative (ZMod 3)))).Connected := by
  let α := prodCongr β (1 : MulAut (Multiplicative (ZMod 3)))
  let S : Finset (G × Multiplicative (ZMod 3)) := ({x} : Finset G) ×ˢ Finset.univ
  have hα : IsInvolutory α := hβ.prodCongr_left (mul_one 1)
  have hβx_inv : β x⁻¹ = x := by rw [map_inv, hx.2, inv_inv]
  have hS_gen : IsGenCayleySet α (S : Set (G × Multiplicative (ZMod 3))) := by
    refine (isGenCayleySet_iff_disjoint_and_image_inv hα.mul_self).mpr ⟨?_, ?_⟩
    · refine Set.disjoint_left.mpr fun ⟨u, z⟩ hu ⟨⟨g, w⟩, hgw⟩ ↦ hx.1 ?_
      have hu_eq : u = x := Finset.mem_singleton.mp (Finset.mem_product.mp hu).1
      exact ⟨g, (congrArg Prod.fst hgw).trans hu_eq⟩
    · ext ⟨u, z⟩
      simp only [S, Finset.coe_product, Finset.coe_singleton, Finset.coe_univ, Set.mem_image,
        Set.mem_inv, Prod.exists, Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true]
      refine ⟨fun ⟨a, b, ha, hab⟩ ↦ ?_, fun hu ↦ ⟨x⁻¹, z, by simp, ?_⟩⟩
      · exact (congrArg Prod.fst hab).symm.trans ((congrArg β (inv_eq_iff_eq_inv.mp ha)).trans
          hβx_inv)
      · exact Prod.ext (hβx_inv.trans hu.symm) rfl
  have hS_card : S.card = 3 := by
    rw [Finset.card_product, Finset.card_singleton, Finset.card_univ]; decide
  refine ⟨α, S, hα, hS_gen, hS_gen.isRegularOfDegree_coe_iff.mpr hS_card, ?_⟩
  refine not_connected_of_subset_proper_subgroup hS_gen ((Subgroup.zpowers x).prod ⊤) ?_
    (g := (y, 1)) (fun hmem ↦ hy hmem.1)
  rintro ⟨u, z⟩ hu
  have hu_eq : u = x := Finset.mem_singleton.mp (Finset.mem_product.mp hu).1
  rw [hu_eq]
  exact ⟨Subgroup.mem_zpowers x, Subgroup.mem_top z⟩

end SharedHelpers

/-! ### 2. Connected Non-Integral Witness on `DihedralGroup 5` ($D_{10}$) -/

section DihedralFive

private def d10Aut : MulAut (DihedralGroup 5) :=
  dihedralInvAut 5 (-1) 0 (by decide) (by decide)

private def d10Set : Finset (DihedralGroup 5) := {.sr 0, .sr 1, .sr 4}

private def d10AdjBool : DihedralGroup 5 → DihedralGroup 5 → Bool
  | .r i, .sr j => decide (j - i = 0 ∨ j - i = 1 ∨ j - i = 4)
  | .sr i, .r j => decide (i - j = 0 ∨ i - j = 1 ∨ i - j = 4)
  | _, _ => false

private def d10ModelGraph : SimpleGraph (DihedralGroup 5) where
  Adj x y := d10AdjBool x y = true
  symm := ⟨fun x y h ↦ by
    have hs : d10AdjBool x y = d10AdjBool y x := by
      rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;> rfl
    exact hs ▸ h⟩
  loopless := ⟨fun x ↦ by rcases x with i | i <;> fin_cases i <;> decide⟩

private instance instDecidableRelD10ModelGraphAdj : DecidableRel d10ModelGraph.Adj :=
  fun x y ↦ inferInstanceAs (Decidable (d10AdjBool x y = true))

/-- The dihedral group `DihedralGroup 5` ($D_{10}$, order `10`) admits a connected cubic
generalized Cayley graph that is not integral. -/
theorem exists_connected_not_isIntegral_cubic_genCayleyGraph_dihedralGroup_five :
    ∃ (α : MulAut (DihedralGroup 5)) (S : Finset (DihedralGroup 5)),
      IsInvolutory α ∧ IsGenCayleySet α (S : Set (DihedralGroup 5)) ∧
        (genCayleyGraph α (S : Set (DihedralGroup 5))).IsRegularOfDegree 3 ∧
        (genCayleyGraph α (S : Set (DihedralGroup 5))).Connected ∧
        ¬ (genCayleyGraph α (S : Set (DihedralGroup 5))).IsIntegral := by
  have hα : IsInvolutory d10Aut :=
    isInvolutory_dihedralInvAut (by decide) (by decide) (by decide)
  have hS : IsGenCayleySet d10Aut (d10Set : Set (DihedralGroup 5)) := by
    refine ⟨hα.mul_self, ?_, ?_⟩
    · rintro (i | i) <;> fin_cases i <;> decide
    · rintro (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> decide
  have hr1_prod : (DihedralGroup.r 1 : DihedralGroup 5) ∈
      (d10Set : Set (DihedralGroup 5)) * (d10Set : Set (DihedralGroup 5))⁻¹ :=
    ⟨.sr 0, by simp [d10Set], .sr 1,
      by change (DihedralGroup.sr 1 : DihedralGroup 5)⁻¹ ∈ (d10Set : Set _); simp [d10Set],
      by decide⟩
  have hrot_eq : Subgroup.closure
      ((d10Set : Set (DihedralGroup 5)) * (d10Set : Set (DihedralGroup 5))⁻¹) =
      TauCeti.dihedralRotations 5 := by
    refine le_antisymm ((Subgroup.closure_le _).mpr ?_) fun x hx ↦ ?_
    · rintro _ ⟨u, hu, v, hv, rfl⟩
      dsimp only
      have hu' : u = .sr 0 ∨ u = .sr 1 ∨ u = .sr 4 := by simpa [d10Set] using hu
      have hv_inv : v⁻¹ = .sr 0 ∨ v⁻¹ = .sr 1 ∨ v⁻¹ = .sr 4 := by
        simpa [d10Set] using Set.mem_inv.mp hv
      have hv' : v = .sr 0 ∨ v = .sr 1 ∨ v = .sr 4 := by
        rcases hv_inv with h | h | h
        · exact Or.inl (inv_inv v ▸ (by rw [h]; rfl))
        · exact Or.inr (Or.inl (inv_inv v ▸ (by rw [h]; rfl)))
        · exact Or.inr (Or.inr (inv_inv v ▸ (by rw [h]; rfl)))
      rcases hu' with rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl <;>
        (rw [DihedralGroup.sr_mul_sr]; exact TauCeti.r_mem_dihedralRotations _)
    · obtain ⟨i, rfl⟩ := TauCeti.mem_dihedralRotations_iff.mp hx
      have hi : (DihedralGroup.r i : DihedralGroup 5) = (.r 1) ^ i.val := by
        fin_cases i <;> decide
      rw [hi]
      exact Subgroup.pow_mem _ (Subgroup.subset_closure hr1_prod) i.val
  have hConn : (genCayleyGraph d10Aut (d10Set : Set (DihedralGroup 5))).Connected := by
    refine hS.connected_genCayleyGraph_iff.mpr ⟨?_, ?_, ?_⟩
    · rw [Subgroup.eq_top_iff']
      have hsr0 : (.sr 0 : DihedralGroup 5) ∈ Subgroup.closure (d10Set : Set _) :=
        Subgroup.subset_closure (by simp [d10Set])
      have hsr1 : (.sr 1 : DihedralGroup 5) ∈ Subgroup.closure (d10Set : Set _) :=
        Subgroup.subset_closure (by simp [d10Set])
      have hr1 : (.r 1 : DihedralGroup 5) ∈ Subgroup.closure (d10Set : Set _) := by
        rw [show (DihedralGroup.r 1 : DihedralGroup 5) = .sr 0 * .sr 1 by decide]
        exact Subgroup.mul_mem _ hsr0 hsr1
      rintro (i | i)
      · rw [show (DihedralGroup.r i : DihedralGroup 5) = (.r 1) ^ i.val by fin_cases i <;> decide]
        exact Subgroup.pow_mem _ hr1 i.val
      · rw [show (DihedralGroup.sr i : DihedralGroup 5) = .sr 0 * (.r 1) ^ i.val by
          fin_cases i <;> decide]
        exact Subgroup.mul_mem _ hsr0 (Subgroup.pow_mem _ hr1 i.val)
    · rw [hrot_eq, TauCeti.index_dihedralRotations]
    · rw [hrot_eq]
      ext x
      simp only [Subgroup.mem_map, TauCeti.mem_dihedralRotations_iff]
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨(-1) * i, rfl⟩
      · rintro ⟨i, rfl⟩; exact ⟨.r (-i), ⟨-i, rfl⟩, by simp [d10Aut, dihedralInvAut]⟩
  have hiso : genCayleyGraph d10Aut (d10Set : Set (DihedralGroup 5)) ≃g d10ModelGraph :=
    { toEquiv := Equiv.refl _
      map_rel_iff' := fun {x y} ↦ by
        change d10ModelGraph.Adj x y ↔ (genCayleyGraph d10Aut (d10Set : Set _)).Adj x y
        rw [hS.genCayleyGraph_adj]
        rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;> decide }
  refine ⟨d10Aut, d10Set, hα, hS, hS.isRegularOfDegree_coe_iff.mpr (by decide), hConn, ?_⟩
  intro hInt
  have hdvd := (hiso.isIntegral_iff.mp hInt).twelve_dvd_trace_adjMatrix_pow_four_sub_sq
  have htr : ((d10ModelGraph.adjMatrix ℤ ^ 4).trace - (d10ModelGraph.adjMatrix ℤ ^ 2).trace) =
      160 := by decide
  exact (by decide : ¬ ((12 : ℤ) ∣ 160)) (htr ▸ hdvd)

end DihedralFive

/-! ### 3. Alternating Group $A_4$ and Direct Product $A_4 \times \mathbb{Z}_2$ -/

section AlternatingFour

private def a4ConjElem : alternatingGroup (Fin 4) := ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by decide⟩
private def a4Aut : MulAut (alternatingGroup (Fin 4)) := MulAut.conj a4ConjElem

private def a4Set : Finset (alternatingGroup (Fin 4)) :=
  {⟨Equiv.swap 0 1 * Equiv.swap 1 2, by decide⟩,
   ⟨Equiv.swap 0 1 * Equiv.swap 1 3, by decide⟩, a4ConjElem}

private def a4CycleThree : alternatingGroup (Fin 4) := ⟨Equiv.swap 0 2 * Equiv.swap 2 3, by decide⟩

/-- The alternating group `alternatingGroup (Fin 4)` ($A_4$, order `12`) admits a cubic generalized
Cayley graph that is not connected. -/
theorem exists_disconnected_cubic_genCayleyGraph_alternatingGroup_fin_four :
    ∃ (α : MulAut (alternatingGroup (Fin 4))) (S : Finset (alternatingGroup (Fin 4))),
      IsInvolutory α ∧ IsGenCayleySet α (S : Set (alternatingGroup (Fin 4))) ∧
        (genCayleyGraph α (S : Set (alternatingGroup (Fin 4)))).IsRegularOfDegree 3 ∧
        ¬ (genCayleyGraph α (S : Set (alternatingGroup (Fin 4)))).Connected := by
  have hS : IsGenCayleySet a4Aut (a4Set : Set (alternatingGroup (Fin 4))) := by
    refine ⟨?_, by decide, by decide⟩
    ext x : 1
    change a4ConjElem * (a4ConjElem * x * a4ConjElem⁻¹) * a4ConjElem⁻¹ = x
    have hsq : a4ConjElem * a4ConjElem = 1 := by decide
    calc a4ConjElem * (a4ConjElem * x * a4ConjElem⁻¹) * a4ConjElem⁻¹
        = (a4ConjElem * a4ConjElem) * x * (a4ConjElem * a4ConjElem)⁻¹ := by group
      _ = x := by rw [hsq]; group
  have hα : IsInvolutory a4Aut := ⟨hS.mul_self, fun h1 ↦
    (by decide : a4Aut ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by decide⟩ ≠
      ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by decide⟩) (DFunLike.congr_fun h1 _)⟩
  refine ⟨a4Aut, a4Set, hα, hS, hS.isRegularOfDegree_coe_iff.mpr (by decide), fun hConn ↦ ?_⟩
  obtain ⟨_, hIdx, _⟩ := hS.connected_genCayleyGraph_iff.mp hConn
  have hle : Subgroup.closure
      ((a4Set : Set (alternatingGroup (Fin 4))) * (a4Set : Set _)⁻¹) ≤
      Subgroup.zpowers a4CycleThree := by
    refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨u, hu, v, hv, rfl⟩
    dsimp only
    have hu' : u ∈ a4Set := hu
    have hv' : v⁻¹ ∈ a4Set := Set.mem_inv.mp hv
    have hprod : u * (v⁻¹)⁻¹ = 1 ∨ u * (v⁻¹)⁻¹ = a4CycleThree ∨
        u * (v⁻¹)⁻¹ = a4CycleThree ^ 2 := by
      revert hv'; generalize v⁻¹ = w; revert u w hu'; decide
    rw [inv_inv] at hprod
    rcases hprod with h | h | h
    · rw [h]; exact one_mem _
    · rw [h]; exact Subgroup.mem_zpowers a4CycleThree
    · rw [h]; exact Subgroup.pow_mem _ (Subgroup.mem_zpowers a4CycleThree) 2
  have hZCard : Nat.card (Subgroup.zpowers a4CycleThree) ≤ 3 := by
    rw [Nat.card_zpowers]
    exact Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one (by decide : a4CycleThree ^ 3 = 1))
  have hKCard : Nat.card (Subgroup.closure
      ((a4Set : Set (alternatingGroup (Fin 4))) * (a4Set : Set _)⁻¹)) ≤ 3 :=
    (Subgroup.card_le_of_le hle).trans hZCard
  have hmul := (Subgroup.closure
    ((a4Set : Set (alternatingGroup (Fin 4))) * (a4Set : Set _)⁻¹)).index_mul_card
  have hA4 : Nat.card (alternatingGroup (Fin 4)) = 12 := by rw [Nat.card_eq_fintype_card]; decide
  rw [hA4] at hmul
  nlinarith

/-- The direct product `alternatingGroup (Fin 4) × Multiplicative (ZMod 2)` ($A_4 \times
\mathbb{Z}_2$, order `24`) admits a cubic generalized Cayley graph that is not connected. -/
theorem exists_disconnected_cubic_genCayleyGraph_alternatingGroup_fin_four_prod_zmod_two :
    ∃ (α : MulAut (alternatingGroup (Fin 4) × Multiplicative (ZMod 2)))
      (S : Finset (alternatingGroup (Fin 4) × Multiplicative (ZMod 2))),
      IsInvolutory α ∧
        IsGenCayleySet α (S : Set (alternatingGroup (Fin 4) × Multiplicative (ZMod 2))) ∧
        (genCayleyGraph α
          (S : Set (alternatingGroup (Fin 4) × Multiplicative (ZMod 2)))).IsRegularOfDegree 3 ∧
        ¬ (genCayleyGraph α
          (S : Set (alternatingGroup (Fin 4) × Multiplicative (ZMod 2)))).Connected := by
  obtain ⟨α₁, S₁, hα₁, hS₁, hReg₁, hNotConn₁⟩ :=
    exists_disconnected_cubic_genCayleyGraph_alternatingGroup_fin_four
  let S₂ : Finset (Multiplicative (ZMod 2)) := {Multiplicative.ofAdd 1}
  have hS₂ : IsGenCayleySet (1 : MulAut (Multiplicative (ZMod 2))) (S₂ : Set _) :=
    ⟨mul_one 1, fun g ↦ by fin_cases g <;> decide,
      fun g h ↦ by fin_cases g <;> fin_cases h <;> decide⟩
  let α := prodCongr α₁ (1 : MulAut (Multiplicative (ZMod 2)))
  let S := S₁ ×ˢ S₂
  have hS_gen : IsGenCayleySet α (S : Set _) := Finset.coe_product S₁ S₂ ▸ hS₁.prod hS₂
  have hS_card : S.card = 3 := by
    rw [Finset.card_product, hS₁.isRegularOfDegree_coe_iff.mp hReg₁]; rfl
  refine ⟨α, S, hα₁.prodCongr_left (mul_one 1), hS_gen,
    hS_gen.isRegularOfDegree_coe_iff.mpr hS_card, fun hConn ↦ ?_⟩
  rw [Finset.coe_product, ← hS₁.tensorProd_genCayleyGraph_eq hS₂] at hConn
  exact hNotConn₁ (connected_of_tensorProd hConn).1

end AlternatingFour

/-! ### 4. Split Metacyclic Witnesses (`Frobenius20`, `MetacyclicU24`, `MetacyclicU30`) -/

section SplitMetacyclicWitnesses

private def splitMetacyclicLeftInvAut (m d : ℕ) (u : (ZMod m)ˣ) (hu : u ^ d = 1) :
    MulAut (SplitMetacyclicGroup m d u hu) where
  toFun g := ⟨g.left⁻¹, g.right⟩
  invFun g := ⟨g.left⁻¹, g.right⟩
  left_inv g := by ext <;> simp
  right_inv g := by ext <;> simp
  map_mul' g₁ g₂ := by
    ext
    · change (g₁.left * SplitMetacyclicGroup.action m d u hu g₁.right g₂.left)⁻¹ =
        g₁.left⁻¹ * SplitMetacyclicGroup.action m d u hu g₁.right g₂.left⁻¹
      rw [mul_inv, map_inv]
    · rfl

private lemma exists_disconnected_cubic_splitMetacyclic {m d : ℕ} {u : (ZMod m)ˣ} {hu : u ^ d = 1}
    [Fintype (SplitMetacyclicGroup m d u hu)] [DecidableEq (SplitMetacyclicGroup m d u hu)]
    (hm_inv : (Multiplicative.ofAdd (1 : ZMod m))⁻¹ ≠ Multiplicative.ofAdd (1 : ZMod m))
    (hm_one : (1 : ZMod m) ≠ 0)
    (T : Finset (Multiplicative (ZMod d))) (hT_card : T.card = 3)
    (hT_one : (1 : Multiplicative (ZMod d)) ∉ T) (hT_inv : ∀ y ∈ T, y⁻¹ ∈ T) :
    ∃ (α : MulAut (SplitMetacyclicGroup m d u hu))
      (S : Finset (SplitMetacyclicGroup m d u hu)),
      IsInvolutory α ∧ IsGenCayleySet α (S : Set (SplitMetacyclicGroup m d u hu)) ∧
        (genCayleyGraph α (S : Set (SplitMetacyclicGroup m d u hu))).IsRegularOfDegree 3 ∧
        ¬ (genCayleyGraph α (S : Set (SplitMetacyclicGroup m d u hu))).Connected := by
  let inrHom : Multiplicative (ZMod d) →* SplitMetacyclicGroup m d u hu := SemidirectProduct.inr
  let α := splitMetacyclicLeftInvAut m d u hu
  let emb : Multiplicative (ZMod d) ↪ SplitMetacyclicGroup m d u hu :=
    ⟨inrHom, SemidirectProduct.inr_injective⟩
  let S : Finset (SplitMetacyclicGroup m d u hu) := T.map emb
  have hα_sq : α * α = 1 := by ext g <;> simp [α, splitMetacyclicLeftInvAut]
  have hα : IsInvolutory α := ⟨hα_sq, fun h1 ↦ hm_inv (congrArg SemidirectProduct.left
    (DFunLike.congr_fun h1 (SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod m)))))⟩
  have hα_inr : ∀ y : Multiplicative (ZMod d), α (inrHom y) = inrHom y := fun y ↦ by
    ext <;> simp [α, inrHom, splitMetacyclicLeftInvAut]
  have hS_gen : IsGenCayleySet α (S : Set (SplitMetacyclicGroup m d u hu)) := by
    refine (isGenCayleySet_iff_disjoint_and_image_inv hα_sq).mpr ⟨?_, ?_⟩
    · refine Set.disjoint_left.mpr fun s hs ⟨g, hg⟩ ↦ ?_
      obtain ⟨y, hyT, rfl⟩ : ∃ y ∈ T, inrHom y = s := by simpa [S, emb] using hs
      have hright1 : (omegaElem α g).right = 1 := by
        change (α g⁻¹).right * g.right = 1
        rw [show (α g⁻¹).right = (g.right)⁻¹ by rw [map_inv]; rfl, inv_mul_cancel]
      exact hT_one (((congrArg SemidirectProduct.right hg).symm.trans hright1) ▸ hyT)
    · ext x
      simp only [S, emb, Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image, Set.mem_inv]
      constructor
      · rintro ⟨z, ⟨y, hyT, hyz⟩, rfl⟩
        have hz : z = inrHom y⁻¹ := (inv_eq_iff_eq_inv.mp hyz.symm).trans (map_inv inrHom y).symm
        rw [hz, hα_inr]
        exact ⟨y⁻¹, hT_inv y hyT, rfl⟩
      · rintro ⟨y, hyT, rfl⟩
        exact ⟨inrHom y, ⟨y⁻¹, hT_inv y hyT, map_inv inrHom y⟩, hα_inr y⟩
  refine ⟨α, S, hα, hS_gen,
    hS_gen.isRegularOfDegree_coe_iff.mpr ((Finset.card_map emb).trans hT_card), ?_⟩
  refine not_connected_of_subset_proper_subgroup hS_gen inrHom.range ?_
    (g := SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod m))) ?_
  · intro s hs
    obtain ⟨y, _, rfl⟩ : ∃ y ∈ T, inrHom y = s := by simpa [S, emb] using hs
    exact ⟨y, rfl⟩
  · rintro ⟨y, hy⟩
    exact hm_one (congrArg (fun g ↦ Multiplicative.toAdd g.left) hy).symm

/-- The Frobenius group `Frobenius20` ($F_{5,4}$, order `20`) admits a cubic generalized Cayley
graph that is not connected. -/
theorem exists_disconnected_cubic_genCayleyGraph_frobenius20 :
    ∃ (α : MulAut Frobenius20) (S : Finset Frobenius20),
      IsInvolutory α ∧ IsGenCayleySet α (S : Set Frobenius20) ∧
        (genCayleyGraph α (S : Set Frobenius20)).IsRegularOfDegree 3 ∧
        ¬ (genCayleyGraph α (S : Set Frobenius20)).Connected :=
  exists_disconnected_cubic_splitMetacyclic (by decide) (by decide)
    {Multiplicative.ofAdd 1, Multiplicative.ofAdd 2, Multiplicative.ofAdd 3}
    (by decide) (by decide) (by decide)

/-- The metacyclic group `MetacyclicU24` ($U_{24}$, order `24`) admits a cubic generalized Cayley
graph that is not connected. -/
theorem exists_disconnected_cubic_genCayleyGraph_metacyclicU24 :
    ∃ (α : MulAut MetacyclicU24) (S : Finset MetacyclicU24),
      IsInvolutory α ∧ IsGenCayleySet α (S : Set MetacyclicU24) ∧
        (genCayleyGraph α (S : Set MetacyclicU24)).IsRegularOfDegree 3 ∧
        ¬ (genCayleyGraph α (S : Set MetacyclicU24)).Connected :=
  exists_disconnected_cubic_splitMetacyclic (by decide) (by decide)
    {Multiplicative.ofAdd 1, Multiplicative.ofAdd 7, Multiplicative.ofAdd 4}
    (by decide) (by decide) (by decide)

/-- The metacyclic group `MetacyclicU30` ($U_{30}$, order `30`) admits a cubic generalized Cayley
graph that is not connected. -/
theorem exists_disconnected_cubic_genCayleyGraph_metacyclicU30 :
    ∃ (α : MulAut MetacyclicU30) (S : Finset MetacyclicU30),
      IsInvolutory α ∧ IsGenCayleySet α (S : Set MetacyclicU30) ∧
        (genCayleyGraph α (S : Set MetacyclicU30)).IsRegularOfDegree 3 ∧
        ¬ (genCayleyGraph α (S : Set MetacyclicU30)).Connected :=
  exists_disconnected_cubic_splitMetacyclic (by decide) (by decide)
    {Multiplicative.ofAdd 1, Multiplicative.ofAdd 9, Multiplicative.ofAdd 5}
    (by decide) (by decide) (by decide)

end SplitMetacyclicWitnesses

/-! ### 5. Remaining Disconnected Witnesses of Orders 24 and 30 -/

section RemainingOrder24And30

private def q8IsRot : QuaternionGroup 2 → Bool
  | .a _ => true
  | .xa _ => false

private def q8RotSubgroup : Subgroup (QuaternionGroup 2) where
  carrier := {g | q8IsRot g = true}
  mul_mem' {a b} ha hb := by
    rcases a with i | i <;> [skip; cases ha]
    rcases b with j | j <;> [rfl; cases hb]
  one_mem' := rfl
  inv_mem' {a} ha := by rcases a with i | i <;> [rfl; cases ha]

/-- The direct product `QuaternionGroup 2 × Multiplicative (ZMod 3)` ($Q_8 \times \mathbb{Z}_3$,
order `24`) admits a cubic generalized Cayley graph that is not connected. -/
theorem exists_disconnected_cubic_genCayleyGraph_quaternionGroup_two_prod_zmod_three :
    ∃ (α : MulAut (QuaternionGroup 2 × Multiplicative (ZMod 3)))
      (S : Finset (QuaternionGroup 2 × Multiplicative (ZMod 3))),
      IsInvolutory α ∧ IsGenCayleySet α (S : Set (QuaternionGroup 2 × Multiplicative (ZMod 3))) ∧
        (genCayleyGraph α
          (S : Set (QuaternionGroup 2 × Multiplicative (ZMod 3)))).IsRegularOfDegree 3 ∧
        ¬ (genCayleyGraph α
          (S : Set (QuaternionGroup 2 × Multiplicative (ZMod 3)))).Connected := by
  let β : MulAut (QuaternionGroup 2) := MulAut.conj (QuaternionGroup.xa 0)
  have hβ : IsInvolutory β := ⟨by ext (i | i) <;> fin_cases i <;> rfl,
    fun h1 ↦ (by decide : β (.a 1) ≠ .a 1) (DFunLike.congr_fun h1 (.a 1))⟩
  have hx : (QuaternionGroup.a 1 : QuaternionGroup 2) ∈ genCayleyBigOmega β :=
    ⟨by rintro ⟨g, hg⟩; revert g hg; rintro (i | i) <;> fin_cases i <;> decide, by decide⟩
  have hy : (QuaternionGroup.xa 0 : QuaternionGroup 2) ∉ Subgroup.zpowers (.a 1) := fun hmem ↦ by
    have hle : Subgroup.zpowers (QuaternionGroup.a 1) ≤ q8RotSubgroup :=
      Subgroup.zpowers_le.mpr rfl
    exact (by decide : q8IsRot (.xa 0) ≠ true) (hle hmem)
  exact exists_disconnected_cubic_prod_zmod_three hβ hx hy

/-- The dihedral group `DihedralGroup 12` ($D_{24}$, order `24`) admits a cubic generalized Cayley
graph that is not connected. -/
theorem exists_disconnected_cubic_genCayleyGraph_dihedralGroup_twelve :
    ∃ (α : MulAut (DihedralGroup 12)) (S : Finset (DihedralGroup 12)),
      IsInvolutory α ∧ IsGenCayleySet α (S : Set (DihedralGroup 12)) ∧
        (genCayleyGraph α (S : Set (DihedralGroup 12))).IsRegularOfDegree 3 ∧
        ¬ (genCayleyGraph α (S : Set (DihedralGroup 12))).Connected := by
  let α := dihedralInvAut 12 5 0 (by decide) (by decide)
  let S : Finset (DihedralGroup 12) := {.r 2, .r 6, .r 10}
  have hα : IsInvolutory α := isInvolutory_dihedralInvAut (by decide) (by decide) (by decide)
  have hS : IsGenCayleySet α (S : Set (DihedralGroup 12)) :=
    ⟨hα.mul_self, by rintro (i | i) <;> fin_cases i <;> decide,
      by rintro (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> decide⟩
  refine ⟨α, S, hα, hS, hS.isRegularOfDegree_coe_iff.mpr (by decide), ?_⟩
  refine not_connected_of_subset_proper_subgroup hS (TauCeti.dihedralRotations 12) ?_
    (g := .sr 0) (TauCeti.sr_notMem_dihedralRotations 0)
  intro s hs
  have hs' : s = .r 2 ∨ s = .r 6 ∨ s = .r 10 := by simpa [S] using hs
  rcases hs' with rfl | rfl | rfl <;> exact TauCeti.r_mem_dihedralRotations _

/-- The symmetric group `Equiv.Perm (Fin 4)` ($\mathrm{Sym}(4)$, order `24`) admits a cubic
generalized Cayley graph that is not connected. -/
theorem exists_disconnected_cubic_genCayleyGraph_perm_fin_four :
    ∃ (α : MulAut (Equiv.Perm (Fin 4))) (S : Finset (Equiv.Perm (Fin 4))),
      IsInvolutory α ∧ IsGenCayleySet α (S : Set (Equiv.Perm (Fin 4))) ∧
        (genCayleyGraph α (S : Set (Equiv.Perm (Fin 4)))).IsRegularOfDegree 3 ∧
        ¬ (genCayleyGraph α (S : Set (Equiv.Perm (Fin 4)))).Connected := by
  let α : MulAut (Equiv.Perm (Fin 4)) := MulAut.conj (Equiv.swap 0 1)
  let S : Finset (Equiv.Perm (Fin 4)) := {Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2}
  have hα_sq : α * α = 1 := by
    ext σ : 1
    change Equiv.swap 0 1 * (Equiv.swap 0 1 * σ * (Equiv.swap 0 1)⁻¹) * (Equiv.swap 0 1)⁻¹ = σ
    have hsw : (Equiv.swap (0 : Fin 4) 1) * (Equiv.swap 0 1) = 1 := by decide
    calc Equiv.swap 0 1 * (Equiv.swap 0 1 * σ * (Equiv.swap 0 1)⁻¹) * (Equiv.swap 0 1)⁻¹
        = (Equiv.swap 0 1 * Equiv.swap 0 1) * σ *
            (Equiv.swap 0 1 * Equiv.swap 0 1)⁻¹ := by group
      _ = σ := by rw [hsw]; group
  have hS : IsGenCayleySet α (S : Set (Equiv.Perm (Fin 4))) := by
    refine (isGenCayleySet_iff_disjoint_and_image_inv hα_sq).mpr ⟨?_, ?_⟩
    · refine Set.disjoint_left.mpr fun s hs ⟨g, hg⟩ ↦ ?_
      have hsign1 : Equiv.Perm.sign s = 1 := by
        rw [← hg, omegaElem_def]
        change Equiv.Perm.sign (Equiv.swap 0 1 * g⁻¹ * (Equiv.swap 0 1)⁻¹ * g) = 1
        simp [map_mul]
      have hs' : s = Equiv.swap 0 1 ∨ s = Equiv.swap 0 2 ∨ s = Equiv.swap 1 2 := by
        simpa [S] using hs
      have hsign_neg : Equiv.Perm.sign s = -1 := by rcases hs' with rfl | rfl | rfl <;> decide
      exact (by decide : (1 : ℤˣ) ≠ -1) (hsign1.symm.trans hsign_neg)
    · ext x
      simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_image, Set.mem_inv,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨y, hy, rfl⟩
        rcases hy with h | h | h <;>
          (have hy_eq := inv_inv y ▸ congrArg Inv.inv h; subst hy_eq; decide)
      · rintro (rfl | rfl | rfl)
        · exact ⟨Equiv.swap 0 1, Or.inl (by decide), by decide⟩
        · exact ⟨Equiv.swap 1 2, Or.inr (Or.inr (by decide)), by decide⟩
        · exact ⟨Equiv.swap 0 2, Or.inr (Or.inl (by decide)), by decide⟩
  have hα : IsInvolutory α := ⟨hα_sq, fun h1 ↦
    (by decide : α (Equiv.swap 0 2) ≠ Equiv.swap 0 2) (DFunLike.congr_fun h1 _)⟩
  refine ⟨α, S, hα, hS, hS.isRegularOfDegree_coe_iff.mpr (by decide), ?_⟩
  refine not_connected_of_subset_proper_subgroup hS
    (MulAction.stabilizer (Equiv.Perm (Fin 4)) (3 : Fin 4)) ?_ (g := Equiv.swap 0 3) ?_
  · intro s hs
    have hs' : s = Equiv.swap 0 1 ∨ s = Equiv.swap 0 2 ∨ s = Equiv.swap 1 2 := by
      simpa [S] using hs
    rcases hs' with rfl | rfl | rfl <;> exact MulAction.mem_stabilizer_iff.mpr (by decide)
  · exact fun hmem ↦ (by decide : (Equiv.swap (0 : Fin 4) 3) 3 ≠ 3)
      (MulAction.mem_stabilizer_iff.mp hmem)

/-- The direct product `DihedralGroup 4 × Multiplicative (ZMod 3)` ($D_8 \times \mathbb{Z}_3$,
order `24`) admits a cubic generalized Cayley graph that is not connected. -/
theorem exists_disconnected_cubic_genCayleyGraph_dihedralGroup_four_prod_zmod_three :
    ∃ (α : MulAut (DihedralGroup 4 × Multiplicative (ZMod 3)))
      (S : Finset (DihedralGroup 4 × Multiplicative (ZMod 3))),
      IsInvolutory α ∧ IsGenCayleySet α (S : Set (DihedralGroup 4 × Multiplicative (ZMod 3))) ∧
        (genCayleyGraph α
          (S : Set (DihedralGroup 4 × Multiplicative (ZMod 3)))).IsRegularOfDegree 3 ∧
        ¬ (genCayleyGraph α
          (S : Set (DihedralGroup 4 × Multiplicative (ZMod 3)))).Connected := by
  let β := dihedralInvAut 4 (-1) 2 (by decide) (by decide)
  have hβ : IsInvolutory β := isInvolutory_dihedralInvAut (by decide) (by decide) (by decide)
  have hx : (DihedralGroup.r 1 : DihedralGroup 4) ∈ genCayleyBigOmega β :=
    ⟨by rintro ⟨g, hg⟩; revert g hg; rintro (i | i) <;> fin_cases i <;> decide, by decide⟩
  have hy : (DihedralGroup.sr 0 : DihedralGroup 4) ∉ Subgroup.zpowers (.r 1) := fun hmem ↦
    TauCeti.sr_notMem_dihedralRotations 0
      ((Subgroup.zpowers_le.mpr (TauCeti.r_mem_dihedralRotations 1)) hmem)
  exact exists_disconnected_cubic_prod_zmod_three hβ hx hy

private def d8NegAut : MulAut (DihedralGroup 4) :=
  dihedralInvAut 4 (-1) 0 (by decide) (by decide)

private lemma v24Action_r_neg (i : ZMod 4) :
    v24Action (.r ((-1) * i)) = v24Action (.r i) := by
  have hr3 : v24Action (.r 3) = v24Action (.r 1) := by
    rw [show (DihedralGroup.r 3 : DihedralGroup 4) = .r 1 * .r 1 * .r 1 by decide,
      map_mul, map_mul, v24Action_r_one, invAut_mul_self, one_mul]
  fin_cases i
  · rfl
  · exact hr3
  · rfl
  · exact hr3.symm

private lemma v24Action_d8NegAut (d : DihedralGroup 4) :
    v24Action (d8NegAut d) = v24Action d := by
  rcases d with i | i
  · exact v24Action_r_neg i
  · have hsr : ∀ j : ZMod 4, (DihedralGroup.sr j : DihedralGroup 4) = .sr 0 * .r j :=
      fun j ↦ by fin_cases j <;> decide
    change v24Action (.sr (0 + (-1) * i)) = v24Action (.sr i)
    rw [zero_add, hsr ((-1) * i), hsr i, map_mul, map_mul, v24Action_r_neg]

private def v24Aut : MulAut SemidirectV24 where
  toFun g := ⟨g.left, d8NegAut g.right⟩
  invFun g := ⟨g.left, d8NegAut g.right⟩
  left_inv g := SemidirectProduct.ext rfl (d8NegAut.left_inv g.right)
  right_inv g := SemidirectProduct.ext rfl (d8NegAut.right_inv g.right)
  map_mul' g₁ g₂ := SemidirectProduct.ext
    (by change g₁.left * v24Action g₁.right g₂.left =
          g₁.left * v24Action (d8NegAut g₁.right) g₂.left
        rw [v24Action_d8NegAut])
    (d8NegAut.map_mul' g₁.right g₂.right)

private def v24RightSubgroup : Subgroup SemidirectV24 where
  carrier := {g | g.right = 1 ∨ g.right = .sr 0}
  mul_mem' {a b} ha hb := by
    change a.right * b.right = 1 ∨ a.right * b.right = .sr 0
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] <;> decide
  one_mem' := Or.inl rfl
  inv_mem' {a} ha := by
    change (a.right)⁻¹ = 1 ∨ (a.right)⁻¹ = .sr 0
    rcases ha with ha | ha <;> rw [ha] <;> decide

/-- The semidirect-product group `SemidirectV24` ($V_{24}$, order `24`) admits a cubic generalized
Cayley graph that is not connected. -/
theorem exists_disconnected_cubic_genCayleyGraph_semidirectV24 :
    ∃ (α : MulAut SemidirectV24) (S : Finset SemidirectV24),
      IsInvolutory α ∧ IsGenCayleySet α (S : Set SemidirectV24) ∧
        (genCayleyGraph α (S : Set SemidirectV24)).IsRegularOfDegree 3 ∧
        ¬ (genCayleyGraph α (S : Set SemidirectV24)).Connected := by
  let emb : Multiplicative (ZMod 3) ↪ SemidirectV24 :=
    ⟨fun x ↦ ⟨x, .sr 0⟩, fun _ _ h ↦ congrArg SemidirectProduct.left h⟩
  let S : Finset SemidirectV24 := Finset.univ.map emb
  have hv_inv : ∀ x : Multiplicative (ZMod 3), (emb x)⁻¹ = emb x⁻¹ := fun x ↦ by
    refine inv_eq_of_mul_eq_one_right (SemidirectProduct.ext ?_
      (by change DihedralGroup.sr (0 : ZMod 4) * .sr 0 = 1; decide))
    change x * v24Action (.sr 0) x⁻¹ = 1
    rw [v24Action_sr_zero, MulAut.one_apply, mul_inv_cancel]
  have hv_aut : ∀ x : Multiplicative (ZMod 3), v24Aut (emb x) = emb x := fun x ↦
    SemidirectProduct.ext rfl (by change d8NegAut (.sr 0) = .sr 0; decide)
  have hα_sq : v24Aut * v24Aut = 1 := by ext g <;> [rfl; exact d8NegAut.left_inv g.right]
  have hα : IsInvolutory v24Aut := ⟨hα_sq, fun h1 ↦
    (by decide : d8NegAut (.r 1) ≠ .r 1)
      (congrArg SemidirectProduct.right (DFunLike.congr_fun h1 (⟨1, .r 1⟩ : SemidirectV24)))⟩
  have hS : IsGenCayleySet v24Aut (S : Set SemidirectV24) := by
    refine (isGenCayleySet_iff_disjoint_and_image_inv hα_sq).mpr ⟨?_, ?_⟩
    · refine Set.disjoint_left.mpr fun s hs ⟨g, hg⟩ ↦ ?_
      obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hs
      have hg_right : (omegaElem v24Aut g).right ≠ .sr 0 := by
        change d8NegAut (g.right)⁻¹ * g.right ≠ .sr 0
        rcases hgr : g.right with i | i <;> fin_cases i <;> decide
      exact hg_right (congrArg SemidirectProduct.right hg)
    · ext z
      simp only [S, Finset.coe_map, Finset.coe_univ, Set.image_univ, Set.mem_image, Set.mem_inv,
        Set.mem_range]
      constructor
      · rintro ⟨y, ⟨x, hx⟩, rfl⟩
        have hy : y = emb x⁻¹ := (inv_eq_iff_eq_inv.mp hx.symm).trans (hv_inv x)
        rw [hy, hv_aut]
        exact ⟨x⁻¹, rfl⟩
      · rintro ⟨x, rfl⟩
        exact ⟨emb x, ⟨x⁻¹, (hv_inv x).symm⟩, hv_aut x⟩
  refine ⟨v24Aut, S, hα, hS,
    hS.isRegularOfDegree_coe_iff.mpr ((Finset.card_map emb).trans (by decide)), ?_⟩
  refine not_connected_of_subset_proper_subgroup hS v24RightSubgroup ?_
    (g := (⟨1, .r 1⟩ : SemidirectV24)) (by rintro (h | h) <;> exact (by decide : _ ≠ _) h)
  intro s hs
  obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hs
  exact Or.inr rfl

private def d30Mod5Hom : DihedralGroup 15 →* DihedralGroup 5 where
  toFun
    | .r i => .r (ZMod.castHom (by decide : 5 ∣ 15) (ZMod 5) i)
    | .sr i => .sr (ZMod.castHom (by decide : 5 ∣ 15) (ZMod 5) i)
  map_one' := rfl
  map_mul' := by rintro (i | i) (j | j) <;> simp [map_add, map_sub]

/-- The dihedral group `DihedralGroup 15` ($D_{30}$, order `30`) admits a cubic generalized Cayley
graph that is not connected. -/
theorem exists_disconnected_cubic_genCayleyGraph_dihedralGroup_fifteen :
    ∃ (α : MulAut (DihedralGroup 15)) (S : Finset (DihedralGroup 15)),
      IsInvolutory α ∧ IsGenCayleySet α (S : Set (DihedralGroup 15)) ∧
        (genCayleyGraph α (S : Set (DihedralGroup 15))).IsRegularOfDegree 3 ∧
        ¬ (genCayleyGraph α (S : Set (DihedralGroup 15))).Connected := by
  let α := dihedralInvAut 15 4 0 (by decide) (by decide)
  let S : Finset (DihedralGroup 15) := {.sr 0, .sr 5, .sr 10}
  have hα : IsInvolutory α := isInvolutory_dihedralInvAut (by decide) (by decide) (by decide)
  have hS : IsGenCayleySet α (S : Set (DihedralGroup 15)) :=
    ⟨hα.mul_self, by rintro (i | i) <;> fin_cases i <;> decide,
      by rintro (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> decide⟩
  let H5 : Subgroup (DihedralGroup 5) :=
    { carrier := {x | x = 1 ∨ x = .sr 0}
      mul_mem' := by rintro a b (rfl | rfl) (rfl | rfl) <;> decide
      one_mem' := Or.inl rfl
      inv_mem' := by rintro a (rfl | rfl) <;> decide }
  refine ⟨α, S, hα, hS, hS.isRegularOfDegree_coe_iff.mpr (by decide), ?_⟩
  refine not_connected_of_subset_proper_subgroup hS (H5.comap d30Mod5Hom) ?_ (g := .r 1)
    (by rintro (h | h) <;> exact (by decide : _ ≠ _) h)
  intro s hs
  have hs' : s = .sr 0 ∨ s = .sr 5 ∨ s = .sr 10 := by simpa [S] using hs
  rcases hs' with rfl | rfl | rfl <;> exact Or.inr (by decide)

private def d10ShiftInvAut : MulAut (DihedralGroup 5) :=
  dihedralInvAut 5 (-1) 3 (by decide) (by decide)

/-- The involutory automorphism of `DihedralGroup 5 × Multiplicative (ZMod 3)`
($D_{10} \times \mathbb{Z}_3$) sending `(1, ofAdd 1) ↦ (1, ofAdd 1)`,
`(.r 1, 1) ↦ ((.r 1)⁻¹, 1)`, and `(.sr 0, 1) ↦ ((.r 1) ^ 2 * .sr 0, 1)`. -/
def d10ProdZ3Aut : MulAut (DihedralGroup 5 × Multiplicative (ZMod 3)) :=
  prodCongr d10ShiftInvAut (1 : MulAut (Multiplicative (ZMod 3)))

/-- Counterexample on `DihedralGroup 5 × Multiplicative (ZMod 3)` ($D_{10} \times \mathbb{Z}_3$):
under `d10ProdZ3Aut`, the rotation element `(.r 1, ofAdd 0)` equals `ω((.r 3, 1))` and therefore
belongs to `genCayleyOmega d10ProdZ3Aut`, so `{(.r 1, ofAdd 0), (.r 1, ofAdd 1), (.r 1, ofAdd 2)}`
is not a generalized Cayley subset. -/
theorem not_isGenCayleySet_dihedralGroup_five_prod_zmod_three_rotation_set :
    IsInvolutory d10ProdZ3Aut ∧
      d10ProdZ3Aut (1, Multiplicative.ofAdd 1) = (1, Multiplicative.ofAdd 1) ∧
      d10ProdZ3Aut (.r 1, 1) = ((.r 1)⁻¹, 1) ∧
      d10ProdZ3Aut (.sr 0, 1) = ((.r 1) ^ 2 * .sr 0, 1) ∧
      (DihedralGroup.r 1, Multiplicative.ofAdd 0) ∈ genCayleyOmega d10ProdZ3Aut ∧
      ¬ IsGenCayleySet d10ProdZ3Aut
        (({(.r 1, Multiplicative.ofAdd 0), (.r 1, Multiplicative.ofAdd 1),
          (.r 1, Multiplicative.ofAdd 2)} :
            Finset (DihedralGroup 5 × Multiplicative (ZMod 3))) :
          Set (DihedralGroup 5 × Multiplicative (ZMod 3))) := by
  have hβ : IsInvolutory d10ShiftInvAut :=
    isInvolutory_dihedralInvAut (by decide) (by decide) (by decide)
  have hom : (DihedralGroup.r 1, Multiplicative.ofAdd 0) ∈ genCayleyOmega d10ProdZ3Aut :=
    ⟨(.r 3, 1), by decide⟩
  refine ⟨hβ.prodCongr_left (mul_one 1), by decide, by decide, by decide, hom, fun hS ↦ ?_⟩
  exact Set.disjoint_left.mp hS.disjoint_genCayleyOmega (by simp) hom

/-- The direct product `DihedralGroup 5 × Multiplicative (ZMod 3)` ($D_{10} \times \mathbb{Z}_3$,
order `30`) admits a cubic generalized Cayley graph that is not connected, realized under
`d10ProdZ3Aut` by the reflection subset `{(.sr 4, ofAdd 0), (.sr 4, ofAdd 1), (.sr 4, ofAdd 2)}`. -/
theorem exists_disconnected_cubic_genCayleyGraph_dihedralGroup_five_prod_zmod_three :
    ∃ (α : MulAut (DihedralGroup 5 × Multiplicative (ZMod 3)))
      (S : Finset (DihedralGroup 5 × Multiplicative (ZMod 3))),
      IsInvolutory α ∧ IsGenCayleySet α (S : Set (DihedralGroup 5 × Multiplicative (ZMod 3))) ∧
        (genCayleyGraph α
          (S : Set (DihedralGroup 5 × Multiplicative (ZMod 3)))).IsRegularOfDegree 3 ∧
        ¬ (genCayleyGraph α
          (S : Set (DihedralGroup 5 × Multiplicative (ZMod 3)))).Connected := by
  have hβ : IsInvolutory d10ShiftInvAut :=
    isInvolutory_dihedralInvAut (by decide) (by decide) (by decide)
  have hx : (DihedralGroup.sr 4 : DihedralGroup 5) ∈ genCayleyBigOmega d10ShiftInvAut :=
    ⟨by rintro ⟨g, hg⟩; revert g hg; rintro (i | i) <;> fin_cases i <;> decide, by decide⟩
  have hy : (DihedralGroup.r 1 : DihedralGroup 5) ∉ Subgroup.zpowers (.sr 4) := fun hmem ↦
    (by decide : (DihedralGroup.r 1 : DihedralGroup 5) ≠ 1)
      (TauCeti.eq_one_of_mem_dihedralRotations_of_mem_zpowers_sr
        (TauCeti.r_mem_dihedralRotations 1) hmem)
  exact exists_disconnected_cubic_prod_zmod_three hβ hx hy

end RemainingOrder24And30

end Papers.arxiv_2310_19370
