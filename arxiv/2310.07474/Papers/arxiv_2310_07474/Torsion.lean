module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Adolfo Ballester-Bolinches, Ramón Esteban-Romero, Maria Ferrara, Vicent Pérez-Calabuig, and
Marco Trombetti, "Central nilpotency of left skew braces and solutions of the Yang–Baxter
equation", arXiv:2310.07474, https://arxiv.org/abs/2310.07474 (Pacific J. Math. 335 (2025), 1,
https://doi.org/10.2140/pjm.2025.335.1). Original paper copyright (c) 2023-2025 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2310_07474.TorsionDefs

import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Torsion Ideal Theorem for Locally Centrally Nilpotent Braces

Finite generation of the additive and multiplicative groups of finitely generated centrally
nilpotent skew left braces (Trombetti 2023, Theorem 3.7) and the five-part torsion ideal theorem
for locally centrally nilpotent braces from Section 4.1 of arXiv:2310.07474.

## Main declarations

- **Finitely generated centrally nilpotent braces**:
  `Papers.arxiv_2310_07474.addGroup_fg_and_group_fg_of_isFG_isCentrallyNilpotent`,
  `Papers.arxiv_2310_07474.finite_of_fg_of_finOrder`.
- **Torsion ideal and five-part theorem**:
  `Papers.arxiv_2310_07474.isPeriodicElem_iff_isOfFinAddOrder`,
  `Papers.arxiv_2310_07474.isPeriodicElem_iff_isOfFinOrder`,
  `Papers.arxiv_2310_07474.addPeriodicSet_eq_mulPeriodicSet`,
  `Papers.arxiv_2310_07474.torsionIdeal`,
  `Papers.arxiv_2310_07474.addPeriodicSet_quotient_torsionIdeal`,
  `Papers.arxiv_2310_07474.isLocallyFinite_of_isPeriodic`,
  `Papers.arxiv_2310_07474.isLocallyFinite_iff_add_locallyFinite`,
  `Papers.arxiv_2310_07474.isLocallyFinite_iff_mul_locallyFinite`,
  `Papers.arxiv_2310_07474.torsion_of_isLocallyCentrallyNilpotent`.

## Source correspondence

- `main.tex` (arXiv:2310.07474):
  - Section 4.1, Theorem (L574–586):
    `torsion_of_isLocallyCentrallyNilpotent` and its component lemmas.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_07474

open PaperLib SkewLeftBrace PaperLib.SkewLeftBrace

/-! ### 1. Finitely Generated Centrally Nilpotent Braces and the Torsion Theorem -/

section TorsionTheorem

variable {A B : Type*} [SkewLeftBrace A] [SkewLeftBrace B]

/-- Every subgroup of a finitely generated commutative group is finitely generated. -/
private lemma subgroup_fg_of_commGroup_fg {G : Type*} [CommGroup G] [hG : Group.FG G]
    (H : Subgroup G) : Group.FG H := by
  classical
  have hadd : AddGroup.FG (Additive G) := by
    rw [AddGroup.fg_iff_mul_fg]
    let e : G ≃* Multiplicative (Additive G) :=
      { toFun := fun g ↦ Multiplicative.ofAdd (Additive.ofMul g)
        invFun := fun g ↦ Additive.toMul (Multiplicative.toAdd g)
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl }
    exact Group.fg_of_surjective (f := e.toMonoidHom) e.surjective
  have : Module.Finite ℤ (Additive G) := Module.Finite.iff_addGroup_fg.mpr hadd
  have : IsNoetherian ℤ (Additive G) := isNoetherian_of_isNoetherianRing_of_finite ℤ (Additive G)
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (AddSubgroup.toIntSubmodule H.toAddSubgroup)
  refine (Group.fg_iff_subgroup_fg H).mpr ?_
  refine (Subgroup.fg_iff H).mpr ⟨Additive.toMul '' (s : Set (Additive G)), le_antisymm ?_ ?_,
    s.finite_toSet.image _⟩
  · rw [Subgroup.closure_le]; rintro _ ⟨y, hy, rfl⟩
    exact (hs ▸ Submodule.subset_span hy : y ∈ AddSubgroup.toIntSubmodule H.toAddSubgroup)
  · intro x hx
    have hx' : Additive.ofMul x ∈ Submodule.span ℤ (s : Set (Additive G)) := hs.symm ▸ hx
    have hmem : ∀ z ∈ Submodule.span ℤ (s : Set (Additive G)),
        Additive.toMul z ∈ Subgroup.closure (Additive.toMul '' (s : Set (Additive G))) := fun z hz ↦
      Submodule.span_induction (p := fun u _ ↦
          Additive.toMul u ∈ Subgroup.closure (Additive.toMul '' (s : Set (Additive G))))
        (fun y hy ↦ Subgroup.subset_closure ⟨y, hy, rfl⟩)
        (one_mem _)
        (fun _ _ _ _ hu hv ↦ mul_mem hu hv)
        (fun r u _ hu ↦ zpow_mem hu r) hz
    exact hmem (Additive.ofMul x) hx'

/-- Extension of a finitely generated normal subgroup by a finitely generated quotient is f.g. -/
private lemma group_fg_of_normal_of_quotient {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    [hN : Group.FG N] [hQ : Group.FG (G ⧸ N)] : Group.FG G := by
  classical
  obtain ⟨sN, hsN, hsNfin⟩ := Group.fg_iff.mp hN
  obtain ⟨sQ, hsQ, hsQfin⟩ := Group.fg_iff.mp hQ
  let tN : Finset G := hsNfin.toFinset.image Subtype.val
  let tQ : Finset G := hsQfin.toFinset.image (Function.surjInv QuotientGroup.mk_surjective)
  refine Group.fg_iff.mpr ⟨((tN ∪ tQ : Finset G) : Set G), eq_top_iff.mpr fun g _ ↦ ?_,
    (tN ∪ tQ).finite_toSet⟩
  have hsub : N ≤ Subgroup.closure ((tN ∪ tQ : Finset G) : Set G) := fun n hn ↦ by
    have hle : Subgroup.closure sN ≤
        (Subgroup.closure ((tN ∪ tQ : Finset G) : Set G)).comap N.subtype := by
      rw [Subgroup.closure_le]; intro x hx; exact Subgroup.subset_closure (by
        simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, tN, Finset.mem_image]
        exact Or.inl ⟨x, hsNfin.mem_toFinset.mpr hx, rfl⟩)
    exact hle (hsN.symm ▸ Subgroup.mem_top (⟨n, hn⟩ : N))
  have hq : (g : G ⧸ N) ∈
      (Subgroup.closure ((tN ∪ tQ : Finset G) : Set G)).map (QuotientGroup.mk' N) := by
    have hle : Subgroup.closure sQ ≤
        (Subgroup.closure ((tN ∪ tQ : Finset G) : Set G)).map (QuotientGroup.mk' N) := by
      rw [Subgroup.closure_le]; intro q hq
      exact ⟨Function.surjInv QuotientGroup.mk_surjective q,
        Subgroup.subset_closure (by
          simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, tQ, Finset.mem_image]
          exact Or.inr ⟨q, hsQfin.mem_toFinset.mpr hq, rfl⟩),
        Function.surjInv_eq QuotientGroup.mk_surjective q⟩
    exact hle (hsQ.symm ▸ Subgroup.mem_top _)
  obtain ⟨x, hx, hEq⟩ := Subgroup.mem_map.mp hq
  have hdiff : x⁻¹ * g ∈ N := QuotientGroup.leftRel_apply.mp (Quotient.exact' hEq)
  rw [show g = x * (x⁻¹ * g) by simp]; exact mul_mem hx (hsub hdiff)

/-- Extension of Noetherian groups (all subgroups f.g.) is Noetherian. -/
private lemma subgroup_fg_of_normal_of_quotient {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (hN : ∀ K : Subgroup N, Group.FG K) (hQ : ∀ K : Subgroup (G ⧸ N), Group.FG K)
    (H : Subgroup G) : Group.FG H := by
  let φ : H →* G ⧸ N := (QuotientGroup.mk' N).comp H.subtype
  have hker_fg : Group.FG φ.ker := by
    let e : φ.ker ≃* H.subgroupOf N :=
      { toFun := fun x ↦ ⟨⟨x.1.1, (QuotientGroup.eq_one_iff _).mp x.2⟩, x.1.2⟩
        invFun := fun y ↦ ⟨⟨y.1.1, y.2⟩, (QuotientGroup.eq_one_iff _).mpr y.1.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl }
    have : Group.FG (H.subgroupOf N) := hN (H.subgroupOf N)
    exact Group.fg_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective
  have hrng_fg : Group.FG (H ⧸ φ.ker) := by
    have : Group.FG φ.range := hQ φ.range
    exact Group.fg_of_surjective
      (f := (QuotientGroup.quotientKerEquivRange φ).symm.toMonoidHom)
      (QuotientGroup.quotientKerEquivRange φ).symm.surjective
  exact group_fg_of_normal_of_quotient φ.ker

/-- Additive-group counterpart of `subgroup_fg_of_normal_of_quotient`. -/
private lemma addSubgroup_fg_of_normal_of_quotient {G : Type*} [AddGroup G] (N : AddSubgroup G)
    [hNnorm : N.Normal] (hN : ∀ K : AddSubgroup N, AddGroup.FG K)
    (hQ : ∀ K : AddSubgroup (G ⧸ N), AddGroup.FG K) (H : AddSubgroup G) : AddGroup.FG H := by
  let N' : Subgroup (Multiplicative G) := N.toSubgroup
  have : N'.Normal := ⟨fun n hn g ↦ hNnorm.conj_mem n hn g⟩
  let qm : Multiplicative G →* Multiplicative (G ⧸ N) :=
    AddMonoidHom.toMultiplicative (QuotientAddGroup.mk' N)
  let e : (Multiplicative G ⧸ N') ≃* Multiplicative (G ⧸ N) :=
    MulEquiv.ofBijective
      (QuotientGroup.lift N' qm fun x hx ↦ by
        change Multiplicative.ofAdd (QuotientAddGroup.mk (s := N) (Multiplicative.toAdd x)) = 1
        exact (QuotientAddGroup.eq_zero_iff (Multiplicative.toAdd x)).mpr hx)
      ⟨fun a b hab ↦ by
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
        obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
        have hrel : -Multiplicative.toAdd x + Multiplicative.toAdd y ∈ N :=
          QuotientAddGroup.leftRel_apply.mp (Quotient.exact' hab)
        exact Quotient.sound' (QuotientGroup.leftRel_apply.mpr hrel),
       fun y ↦ let ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (Multiplicative.toAdd y)
        ⟨QuotientGroup.mk (Multiplicative.ofAdd x), congrArg Multiplicative.ofAdd hx⟩⟩
  have hN' : ∀ K : Subgroup N', Group.FG K := fun K ↦ by
    let eN : N' ≃* Multiplicative N :=
      { toFun := fun x ↦ Multiplicative.ofAdd ⟨Multiplicative.toAdd x.1, x.2⟩
        invFun := fun x ↦
          ⟨Multiplicative.ofAdd (Multiplicative.toAdd x).1, (Multiplicative.toAdd x).2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl }
    let K' : AddSubgroup N := Subgroup.toAddSubgroup' (K.map eN.toMonoidHom)
    have hK' : Group.FG (K.map eN.toMonoidHom) := (AddGroup.fg_iff_mul_fg).mp (hN K')
    exact Group.fg_of_surjective (hG := hK')
      (f := (MulEquiv.subgroupMap eN K).symm.toMonoidHom)
      (MulEquiv.subgroupMap eN K).symm.surjective
  have hQ' : ∀ K : Subgroup (Multiplicative G ⧸ N'), Group.FG K := fun K ↦ by
    let K' : AddSubgroup (G ⧸ N) := Subgroup.toAddSubgroup' (K.map e.toMonoidHom)
    have hK' : Group.FG (K.map e.toMonoidHom) := (AddGroup.fg_iff_mul_fg).mp (hQ K')
    exact Group.fg_of_surjective (hG := hK')
      (f := (MulEquiv.subgroupMap e K).symm.toMonoidHom) (MulEquiv.subgroupMap e K).symm.surjective
  exact (AddGroup.fg_iff_mul_fg).mpr (subgroup_fg_of_normal_of_quotient N' hN' hQ' H.toSubgroup)

/-- A bihomomorphic pairing `G₁ × G₂ → C` vanishing on `K₁` and `K₂` has image inside `H`
whenever `⟨sᵢ⟩ ⊔ Kᵢ = ⊤` and `f (s₁ × s₂) ⊆ H`. -/
private lemma bihom_mem_closure {G₁ G₂ C : Type*} [Group G₁] [Group G₂] [AddGroup C]
    (f : G₁ → G₂ → C)
    (hf1 : ∀ x₁ x₂ y, f (x₁ * x₂) y = f x₁ y + f x₂ y)
    (hf2 : ∀ x y₁ y₂, f x (y₁ * y₂) = f x y₁ + f x y₂)
    {K₁ : Subgroup G₁} {K₂ : Subgroup G₂}
    (hK1 : ∀ x ∈ K₁, ∀ y, f x y = 0) (hK2 : ∀ x, ∀ y ∈ K₂, f x y = 0)
    {s₁ : Finset G₁} {s₂ : Finset G₂}
    (hs1 : Subgroup.closure (s₁ : Set G₁) ⊔ K₁ = ⊤)
    (hs2 : Subgroup.closure (s₂ : Set G₂) ⊔ K₂ = ⊤)
    {H : AddSubgroup C} (hH : ∀ x ∈ s₁, ∀ y ∈ s₂, f x y ∈ H) (x : G₁) (y : G₂) :
    f x y ∈ H := by
  have h1 : ∀ a ∈ s₁, ∀ b : G₂, f a b ∈ H := fun a ha b ↦ by
    have hf2_one : f a 1 = 0 := by
      have h0 : f a 1 + f a 1 = f a 1 := by rw [← hf2, mul_one]
      have h0' : f a 1 + f a 1 = f a 1 + 0 := by rwa [add_zero]
      exact add_left_cancel h0'
    let J : Subgroup G₂ :=
      { carrier := {b : G₂ | f a b ∈ H}
        one_mem' := by change f a 1 ∈ H; rw [hf2_one]; exact H.zero_mem
        mul_mem' := fun {u v} hu hv ↦ by change f a (u * v) ∈ H; rw [hf2]; exact H.add_mem hu hv
        inv_mem' := fun {u} hu ↦ by
          have h0 : f a u + f a u⁻¹ = 0 := by rw [← hf2, mul_inv_cancel, hf2_one]
          change f a u⁻¹ ∈ H; rw [eq_neg_of_add_eq_zero_right h0]; exact H.neg_mem hu }
    have hle : Subgroup.closure (s₂ : Set G₂) ⊔ K₂ ≤ J :=
      sup_le (by rw [Subgroup.closure_le]; intro b hb; exact hH a ha b hb)
        (fun b hb ↦ by change f a b ∈ H; rw [hK2 a b hb]; exact H.zero_mem)
    exact hle (hs2.symm ▸ Subgroup.mem_top b)
  have hf1_one : f 1 y = 0 := by
    have h0 : f 1 y + f 1 y = f 1 y := by rw [← hf1, mul_one]
    have h0' : f 1 y + f 1 y = f 1 y + 0 := by rwa [add_zero]
    exact add_left_cancel h0'
  let J₁ : Subgroup G₁ :=
    { carrier := {a : G₁ | f a y ∈ H}
      one_mem' := by change f 1 y ∈ H; rw [hf1_one]; exact H.zero_mem
      mul_mem' := fun {u v} hu hv ↦ by change f (u * v) y ∈ H; rw [hf1]; exact H.add_mem hu hv
      inv_mem' := fun {u} hu ↦ by
        have h0 : f u y + f u⁻¹ y = 0 := by rw [← hf1, mul_inv_cancel, hf1_one]
        change f u⁻¹ y ∈ H; rw [eq_neg_of_add_eq_zero_right h0]; exact H.neg_mem hu }
  have hle : Subgroup.closure (s₁ : Set G₁) ⊔ K₁ ≤ J₁ :=
    sup_le (by rw [Subgroup.closure_le]; intro a ha; exact h1 a ha y)
      (fun a ha ↦ by change f a y ∈ H; rw [hK1 a ha y]; exact H.zero_mem)
  exact hle (hs1.symm ▸ Subgroup.mem_top x)

/-- When `idealCommutator M ⊤ ≤ center A`, the three commutator pairings on `M × A → center A`
are bihomomorphic. -/
private lemma commutator_bihom_of_le_center {M : SkewLeftBrace.Ideal A}
    (hL : idealCommutator M ⊤ ≤ center A) :
    (∀ x₁ x₂ : A, x₁ ∈ M → x₂ ∈ M → ∀ b : A, star (x₁ * x₂) b = star x₁ b + star x₂ b) ∧
    (∀ x : A, x ∈ M → ∀ b₁ b₂ : A, star x (b₁ + b₂) = star x b₁ + star x b₂) ∧
    (∀ b₁ b₂ : A, ∀ x : A, x ∈ M → star (b₁ * b₂) x = star b₁ x + star b₂ x) ∧
    (∀ b : A, ∀ x₁ x₂ : A, x₁ ∈ M → x₂ ∈ M → star b (x₁ + x₂) = star b x₁ + star b x₂) ∧
    (∀ x₁ x₂ : A, x₁ ∈ M → x₂ ∈ M → ∀ b : A,
      (x₁ + x₂) + b - (x₁ + x₂) - b = (x₁ + b - x₁ - b) + (x₂ + b - x₂ - b)) ∧
    (∀ x : A, x ∈ M → ∀ b₁ b₂ : A,
      x + (b₁ + b₂) - x - (b₁ + b₂) = (x + b₁ - x - b₁) + (x + b₂ - x - b₂)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x₁ x₂ _ hx₂ b
    have hc := hL (star_mem_idealCommutator_left hx₂ (SkewLeftBrace.Ideal.mem_top b))
    rw [mul_star, (mem_center_iff_star_eq_zero.mp hc).2.1 x₁, zero_add,
      (mem_center_iff.mp hc).2.1 (star x₁ b)]
  · intro x hx b₁ b₂
    have hc := hL (star_mem_idealCommutator_left hx (SkewLeftBrace.Ideal.mem_top b₂))
    rw [SkewLeftBrace.star_add, add_assoc, ← (mem_center_iff.mp hc).2.1 b₁, ← add_assoc,
      add_sub_cancel_right]
  · intro b₁ b₂ x hx
    have hc := hL (star_mem_idealCommutator_right hx (SkewLeftBrace.Ideal.mem_top b₂))
    rw [mul_star, (mem_center_iff_star_eq_zero.mp hc).2.1 b₁, zero_add,
      (mem_center_iff.mp hc).2.1 (star b₁ x)]
  · intro b x₁ x₂ _ hx₂
    have hc := hL (star_mem_idealCommutator_right hx₂ (SkewLeftBrace.Ideal.mem_top b))
    rw [SkewLeftBrace.star_add, add_assoc, ← (mem_center_iff.mp hc).2.1 x₁, ← add_assoc,
      add_sub_cancel_right]
  · intro x₁ x₂ hx₁ hx₂ b
    set c₁ := x₁ + b - x₁ - b; set c₂ := x₂ + b - x₂ - b
    have hc₂ : ∀ u, c₂ + u = u + c₂ :=
      (mem_center_iff.mp (hL (addComm_mem_idealCommutator hx₂ (SkewLeftBrace.Ideal.mem_top b)))).2.1
    have h1 : x₁ + b = c₁ + b + x₁ := by simp [c₁]
    have h2 : x₂ + b = c₂ + b + x₂ := by simp [c₂]
    have hsum : (x₁ + x₂) + b = (c₁ + c₂) + b + (x₁ + x₂) := by
      calc (x₁ + x₂) + b = x₁ + (c₂ + b + x₂) := by rw [add_assoc, h2]
        _ = (x₁ + c₂) + b + x₂ := by simp only [add_assoc]
        _ = (c₂ + x₁) + b + x₂ := by rw [← hc₂ x₁]
        _ = c₂ + (x₁ + b) + x₂ := by simp only [add_assoc]
        _ = c₂ + (c₁ + b + x₁) + x₂ := by rw [h1]
        _ = (c₂ + c₁) + b + (x₁ + x₂) := by simp only [add_assoc]
        _ = (c₁ + c₂) + b + (x₁ + x₂) := by rw [hc₂ c₁]
    rw [hsum]; simp only [add_sub_cancel_right]
  · intro x hx b₁ b₂
    set d₁ := x + b₁ - x - b₁; set d₂ := x + b₂ - x - b₂
    have hd₂ : ∀ u, d₂ + u = u + d₂ :=
      (mem_center_iff.mp (hL (addComm_mem_idealCommutator hx (SkewLeftBrace.Ideal.mem_top b₂)))).2.1
    have h1 : x + b₁ = d₁ + b₁ + x := by simp [d₁]
    have h2 : x + b₂ = d₂ + b₂ + x := by simp [d₂]
    have hsum : x + (b₁ + b₂) = (d₁ + d₂) + (b₁ + b₂) + x := by
      calc x + (b₁ + b₂) = d₁ + b₁ + (x + b₂) := by rw [← add_assoc, h1, add_assoc]
        _ = d₁ + b₁ + (d₂ + b₂ + x) := by rw [h2]
        _ = d₁ + (b₁ + d₂) + b₂ + x := by simp only [add_assoc]
        _ = d₁ + (d₂ + b₁) + b₂ + x := by rw [← hd₂ b₁]
        _ = (d₁ + d₂) + (b₁ + b₂) + x := by simp only [add_assoc]
    rw [hsum]; simp only [add_sub_cancel_right]

/-- Lift a finite generating set of `Q` through a surjection `G →* Q`. -/
private lemma exists_finset_sup_ker_eq_top {G Q : Type*} [Group G] [Group Q] (f : G →* Q)
    (hf : Function.Surjective f) [hQ : Group.FG Q] :
    ∃ s : Finset G, Subgroup.closure (s : Set G) ⊔ f.ker = ⊤ := by
  classical
  obtain ⟨sQ, hsQ, hsQfin⟩ := Group.fg_iff.mp hQ
  refine ⟨hsQfin.toFinset.image (Function.surjInv hf), eq_top_iff.mpr fun g _ ↦ ?_⟩
  have hle : Subgroup.closure sQ ≤ (Subgroup.closure
      ((hsQfin.toFinset.image (Function.surjInv hf) : Finset G) : Set G)).map f := by
    rw [Subgroup.closure_le]; intro y hy
    exact ⟨Function.surjInv hf y, Subgroup.subset_closure
      (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨y, hsQfin.mem_toFinset.mpr hy, rfl⟩)),
      Function.surjInv_eq hf y⟩
  obtain ⟨x, hx, hEq⟩ := Subgroup.mem_map.mp (hle (hsQ.symm ▸ Subgroup.mem_top (f g)))
  have hd : x⁻¹ * g ∈ f.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, hEq, inv_mul_cancel]
  rw [show g = x * (x⁻¹ * g) by simp]
  exact mul_mem (Subgroup.mem_sup_left hx) (Subgroup.mem_sup_right hd)

/-- If `L = idealCommutator M ⊤ ≤ center A` and both `A ⧸ L` and `M ⧸ L` are f.g. additively and
multiplicatively, then `L` is f.g. both additively and multiplicatively. -/
private lemma idealCommutator_fg_of_le_center {M : SkewLeftBrace.Ideal A}
    (hL : idealCommutator M ⊤ ≤ center A)
    (hQadd : AddGroup.FG (A ⧸ (idealCommutator M ⊤).toAddSubgroup))
    (hQmul : Group.FG (A ⧸ (idealCommutator M ⊤).toAddSubgroup))
    (hMadd : AddGroup.FG (M.map (SkewLeftBrace.Ideal.Quotient.mk_surjective (idealCommutator M ⊤))))
    (hMmul : Group.FG (M.map (SkewLeftBrace.Ideal.Quotient.mk_surjective (idealCommutator M ⊤)))) :
    AddGroup.FG (idealCommutator M ⊤) ∧ Group.FG (idealCommutator M ⊤) := by
  classical
  set L := idealCommutator M ⊤
  set q := SkewLeftBrace.Ideal.Quotient.mk L
  have hbi := commutator_bihom_of_le_center hL
  have hL_eq : L.toAddSubgroup =
      starSubgroup (M : Set A) Set.univ ⊔ starSubgroup Set.univ (M : Set A) ⊔
        addCommSubgroup (M : Set A) Set.univ := by
    set S : AddSubgroup A := starSubgroup (M : Set A) Set.univ ⊔
      starSubgroup Set.univ (M : Set A) ⊔ addCommSubgroup (M : Set A) Set.univ
    have hSL : S ≤ L.toAddSubgroup := sup_le (sup_le
      (starSubgroup_le_iff.mpr fun x hx y _ ↦
        star_mem_idealCommutator_left hx (SkewLeftBrace.Ideal.mem_top y))
      (starSubgroup_le_iff.mpr fun y _ x hx ↦
        star_mem_idealCommutator_right hx (SkewLeftBrace.Ideal.mem_top y)))
      (addCommSubgroup_le_iff.mpr fun x hx y _ ↦
        addComm_mem_idealCommutator hx (SkewLeftBrace.Ideal.mem_top y))
    have hLS : idealCommutator M ⊤ ≤ idealOfLeCenter (hSL.trans hL) := by
      rw [idealCommutator_def, SkewLeftBrace.Ideal.closure_le]
      exact fun _ h ↦ (mem_idealOfLeCenter_iff _).mpr h
    exact le_antisymm (fun _ hz ↦ (mem_idealOfLeCenter_iff _).mp (hLS hz)) hSL
  let qM : SkewLeftBraceHom M (M.map (SkewLeftBrace.Ideal.Quotient.mk_surjective L)) :=
    { toFun := fun x ↦ ⟨q x.1, ⟨x.1, x.2, rfl⟩⟩
      map_zero' := Subtype.ext q.map_zero, map_add' := fun _ _ ↦ Subtype.ext (q.map_add _ _)
      map_one' := Subtype.ext q.map_one, map_mul' := fun _ _ ↦ Subtype.ext (q.map_mul _ _) }
  have hqM_surj : Function.Surjective qM := fun ⟨_, a, ha, hEq⟩ ↦ ⟨⟨a, ha⟩, Subtype.ext hEq⟩
  have : Group.FG (Multiplicative (A ⧸ L.toAddSubgroup)) := (AddGroup.fg_iff_mul_fg).mp hQadd
  have : Group.FG (Multiplicative (M.map (SkewLeftBrace.Ideal.Quotient.mk_surjective L))) :=
    (AddGroup.fg_iff_mul_fg).mp hMadd
  obtain ⟨sQa, hsQa⟩ := exists_finset_sup_ker_eq_top
    (AddMonoidHom.toMultiplicative q.toAddMonoidHom)
    (SkewLeftBrace.Ideal.Quotient.mk_surjective L)
  obtain ⟨sQm, hsQm⟩ := exists_finset_sup_ker_eq_top q.toMonoidHom
    (SkewLeftBrace.Ideal.Quotient.mk_surjective L)
  obtain ⟨sMa, hsMa⟩ := exists_finset_sup_ker_eq_top
    (AddMonoidHom.toMultiplicative qM.toAddMonoidHom) hqM_surj
  obtain ⟨sMm, hsMm⟩ := exists_finset_sup_ker_eq_top qM.toMonoidHom hqM_surj
  let G₁ : Finset A := (sMm ×ˢ sQa).image fun p ↦ star p.1.1 (Multiplicative.toAdd p.2)
  let G₂ : Finset A := (sQm ×ˢ sMa).image fun p ↦ star p.1 (Multiplicative.toAdd p.2).1
  let G₃ : Finset A := (sMa ×ˢ sQa).image fun p ↦
    (Multiplicative.toAdd p.1).1 + Multiplicative.toAdd p.2 - (Multiplicative.toAdd p.1).1 -
      Multiplicative.toAdd p.2
  let H : AddSubgroup A := AddSubgroup.closure ((G₁ ∪ G₂ ∪ G₃ : Finset A) : Set A)
  have hHL : H ≤ L.toAddSubgroup := by
    rw [AddSubgroup.closure_le]
    intro z hz
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, G₁, G₂, G₃, Finset.mem_image,
      Finset.mem_product] at hz
    rcases hz with (⟨⟨x, b⟩, _, rfl⟩ | ⟨⟨b, x⟩, _, rfl⟩) | ⟨⟨x, b⟩, _, rfl⟩
    · exact star_mem_idealCommutator_left x.2 (SkewLeftBrace.Ideal.mem_top _)
    · exact star_mem_idealCommutator_right (Multiplicative.toAdd x).2
        (SkewLeftBrace.Ideal.mem_top _)
    · exact addComm_mem_idealCommutator (Multiplicative.toAdd x).2 (SkewLeftBrace.Ideal.mem_top _)
  have hker_qM_mul : ∀ u : M, u ∈ qM.toMonoidHom.ker → u.1 ∈ L := fun u hu ↦ by
    have h1 : q u.1 = 1 := congrArg Subtype.val hu
    exact (SkewLeftBrace.Ideal.Quotient.mk_eq_one_iff L).mp h1
  have hker_qM_add : ∀ u : Multiplicative M,
      u ∈ (AddMonoidHom.toMultiplicative qM.toAddMonoidHom).ker → (Multiplicative.toAdd u).1 ∈ L :=
    fun u hu ↦ by
      have h0 : q (Multiplicative.toAdd u).1 = 0 := congrArg Subtype.val hu
      exact (SkewLeftBrace.Ideal.Quotient.mk_eq_zero_iff L).mp h0
  have hker_q_mul : ∀ u : A, u ∈ q.toMonoidHom.ker → u ∈ L := fun u hu ↦
    (SkewLeftBrace.Ideal.Quotient.mk_eq_one_iff L).mp hu
  have hker_q_add : ∀ u : Multiplicative A,
      u ∈ (AddMonoidHom.toMultiplicative q.toAddMonoidHom).ker → Multiplicative.toAdd u ∈ L :=
    fun u hu ↦ (SkewLeftBrace.Ideal.Quotient.mk_eq_zero_iff L).mp hu
  have h1 : starSubgroup (M : Set A) Set.univ ≤ H := starSubgroup_le_iff.mpr fun x hx b _ ↦
    bihom_mem_closure (fun u : M ↦ fun v : Multiplicative A ↦ star u.1 (Multiplicative.toAdd v))
      (fun u₁ u₂ v ↦ hbi.1 u₁.1 u₂.1 u₁.2 u₂.2 _) (fun u v₁ v₂ ↦ hbi.2.1 u.1 u.2 _ _)
      (fun u hu v ↦ (mem_center_iff_star_eq_zero.mp (hL (hker_qM_mul u hu))).1 _)
      (fun u v hv ↦ (mem_center_iff_star_eq_zero.mp (hL (hker_q_add v hv))).2.1 u.1)
      hsMm hsQa (fun u hu v hv ↦ AddSubgroup.subset_closure (by
        simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, G₁, Finset.mem_image,
          Finset.mem_product]
        exact Or.inl (Or.inl ⟨(u, v), ⟨hu, hv⟩, rfl⟩))) ⟨x, hx⟩ (Multiplicative.ofAdd b)
  have h2 : starSubgroup Set.univ (M : Set A) ≤ H := starSubgroup_le_iff.mpr fun b _ x hx ↦
    bihom_mem_closure (fun u : A ↦ fun v : Multiplicative M ↦ star u (Multiplicative.toAdd v).1)
      (fun u₁ u₂ v ↦ hbi.2.2.1 u₁ u₂ _ (Multiplicative.toAdd v).2)
      (fun u v₁ v₂ ↦ hbi.2.2.2.1 u _ _ (Multiplicative.toAdd v₁).2 (Multiplicative.toAdd v₂).2)
      (fun u hu v ↦ (mem_center_iff_star_eq_zero.mp (hL (hker_q_mul u hu))).1 _)
      (fun u v hv ↦ (mem_center_iff_star_eq_zero.mp (hL (hker_qM_add v hv))).2.1 u)
      hsQm hsMa (fun u hu v hv ↦ AddSubgroup.subset_closure (by
        simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, G₂, Finset.mem_image,
          Finset.mem_product]
        exact Or.inl (Or.inr ⟨(u, v), ⟨hu, hv⟩, rfl⟩))) b (Multiplicative.ofAdd ⟨x, hx⟩)
  have hH_norm : H.Normal := ⟨fun n hn g ↦ by
    rw [← (mem_center_iff.mp (hL (hHL hn))).2.1 g, add_assoc, add_neg_cancel, add_zero]; exact hn⟩
  have h3 : addCommSubgroup (M : Set A) Set.univ ≤ H :=
    addCommSubgroup_le_iff.mpr fun x hx b _ ↦
      bihom_mem_closure (fun u : Multiplicative M ↦ fun v : Multiplicative A ↦
          (Multiplicative.toAdd u).1 + Multiplicative.toAdd v - (Multiplicative.toAdd u).1 -
            Multiplicative.toAdd v)
        (fun u₁ u₂ v ↦ hbi.2.2.2.2.1 _ _ (Multiplicative.toAdd u₁).2 (Multiplicative.toAdd u₂).2 _)
        (fun u v₁ v₂ ↦ hbi.2.2.2.2.2 _ (Multiplicative.toAdd u).2 _ _)
        (fun u hu v ↦ (mem_center_iff_star_eq_zero.mp (hL (hker_qM_add u hu))).2.2 _)
        (fun u v hv ↦ by
          have hc := hL (hker_q_add v hv)
          rw [← (mem_center_iff.mp hc).2.1]; simp)
        hsMa hsQa (fun u hu v hv ↦ AddSubgroup.subset_closure (by
          simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, G₃, Finset.mem_image,
            Finset.mem_product]
          exact Or.inr ⟨(u, v), ⟨hu, hv⟩, rfl⟩))
        (Multiplicative.ofAdd ⟨x, hx⟩) (Multiplicative.ofAdd b)
  have hLH : L.toAddSubgroup = H := le_antisymm (hL_eq ▸ sup_le (sup_le h1 h2) h3) hHL
  have hLadd : AddGroup.FG L := (AddGroup.fg_iff_addSubgroup_fg L.toAddSubgroup).mpr
    ((AddSubgroup.fg_iff L.toAddSubgroup).mpr ⟨_, hLH.symm, (G₁ ∪ G₂ ∪ G₃).finite_toSet⟩)
  have hLmul : Group.FG L := by
    let e : L ≃* Multiplicative L :=
      { toFun := Multiplicative.ofAdd, invFun := Multiplicative.toAdd
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_mul' := fun x y ↦ Subtype.ext (mem_center_iff_eq.mp (hL x.2) y.1).1 }
    have : Group.FG (Multiplicative L) := (AddGroup.fg_iff_mul_fg).mp hLadd
    exact Group.fg_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective
  exact ⟨hLadd, hLmul⟩

/-- **Trombetti (2023), Theorem 3.7**: If $A$ is a finitely generated centrally nilpotent skew left
brace, then both $(A, +)$ and $(A, \cdot)$ are finitely generated groups. -/
theorem addGroup_fg_and_group_fg_of_isFG_isCentrallyNilpotent [hA : IsCentrallyNilpotent A]
    (hfg : IsFG A) : AddGroup.FG A ∧ Group.FG A := by
  have hind : ∀ c : ℕ, ∀ (B : Type _) [SkewLeftBrace B],
      lowerCentralSeries B c = ⊥ → IsFG B →
        (∀ H : AddSubgroup B, AddGroup.FG H) ∧ (∀ H : Subgroup B, Group.FG H) := by
    intro c
    induction c with
    | zero =>
      intro B _ hc _
      have : Subsingleton B := ⟨fun x y ↦ by
        have hx : x ∈ (⊥ : SkewLeftBrace.Ideal B) :=
          hc ▸ (lowerCentralSeries_zero (A := B) ▸ SkewLeftBrace.Ideal.mem_top x)
        have hy : y ∈ (⊥ : SkewLeftBrace.Ideal B) :=
          hc ▸ (lowerCentralSeries_zero (A := B) ▸ SkewLeftBrace.Ideal.mem_top y)
        exact (SkewLeftBrace.Ideal.mem_bot.mp hx).trans (SkewLeftBrace.Ideal.mem_bot.mp hy).symm⟩
      exact ⟨fun _ ↦ inferInstance, fun _ ↦ inferInstance⟩
    | succ c ih =>
      intro B _ hc hBfg
      cases c with
      | zero =>
        have hab : IsAbelian B := isAbelian_iff_derivedIdeal_eq_bot.mpr (by
          rw [derivedIdeal_def]
          have h1 : idealCommutator (⊤ : SkewLeftBrace.Ideal B) ⊤ = lowerCentralSeries B 1 := by
            rw [lowerCentralSeries_succ, lowerCentralSeries_zero]
          rw [h1]; exact hc)
        obtain ⟨s, hs⟩ := (isFGSubbrace_iff).mp ((isFG_iff B).mp hBfg)
        let _ : CommGroup B :=
          { (inferInstance : Group B) with
            mul_comm := fun a b ↦ (mem_center_iff.mp (hab ▸ SkewLeftBrace.Ideal.mem_top a)).2.2 b }
        have hmul_fg : Group.FG B := Group.fg_iff.mpr ⟨(s : Set B), eq_top_iff.mpr fun x _ ↦ by
          let S : Subbrace B :=
            { carrier := Subgroup.closure (s : Set B)
              zero_mem' := by rw [← one_eq_zero]; exact one_mem _
              add_mem' := fun {a b} ha hb ↦ by
                rw [← (mem_center_iff_eq.mp (hab ▸ SkewLeftBrace.Ideal.mem_top a) b).1]
                exact mul_mem ha hb
              neg_mem' := fun {a} ha ↦ by
                have h0 := (mem_center_iff_eq.mp (hab ▸ SkewLeftBrace.Ideal.mem_top a) a⁻¹).1
                rw [mul_inv_cancel, one_eq_zero] at h0
                rw [← eq_neg_of_add_eq_zero_right h0.symm]; exact inv_mem ha
              mul_mem' := mul_mem, inv_mem' := inv_mem }
          exact (Subbrace.closure_le (S := S).mpr fun y hy ↦ Subgroup.subset_closure hy)
            (hs.symm ▸ Subbrace.mem_top x), s.finite_toSet⟩
        have hsub_mul : ∀ H : Subgroup B, Group.FG H := subgroup_fg_of_commGroup_fg
        let e : B ≃* Multiplicative B :=
          { toFun := Multiplicative.ofAdd, invFun := Multiplicative.toAdd
            left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
            map_mul' := fun a b ↦ (mem_center_iff_eq.mp (hab ▸ SkewLeftBrace.Ideal.mem_top a) b).1 }
        refine ⟨fun H ↦ ?_, hsub_mul⟩
        have : Group.FG (H.toSubgroup.comap e.toMonoidHom) := hsub_mul _
        let φ := (MulEquiv.subgroupMap e (H.toSubgroup.comap e.toMonoidHom)).trans
          (MulEquiv.subgroupCongr (show (H.toSubgroup.comap e.toMonoidHom).map e.toMonoidHom =
            H.toSubgroup by
              ext x; simp only [Subgroup.mem_map, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom]
              exact ⟨fun ⟨_, hy, hEq⟩ ↦ hEq ▸ hy, fun hx ↦ ⟨e.symm x, by simpa using hx, by simp⟩⟩))
        exact (AddGroup.fg_iff_mul_fg).mpr
          (Group.fg_of_surjective (f := φ.toMonoidHom) φ.surjective)
      | succ c =>
        set L := lowerCentralSeries B (c + 1)
        set Q := B ⧸ L.toAddSubgroup
        have hL_le : L ≤ center B := fun x hx ↦ (mem_center_iff_star_eq_zero).mpr
          ⟨fun b ↦ SkewLeftBrace.Ideal.mem_bot.mp
            (hc ▸ star_mem_idealCommutator_left hx (SkewLeftBrace.Ideal.mem_top b)),
           fun b ↦ SkewLeftBrace.Ideal.mem_bot.mp
            (hc ▸ star_mem_idealCommutator_right hx (SkewLeftBrace.Ideal.mem_top b)),
           fun b ↦ SkewLeftBrace.Ideal.mem_bot.mp
            (hc ▸ addComm_mem_idealCommutator hx (SkewLeftBrace.Ideal.mem_top b))⟩
        have hQfg : IsFG Q := by
          have htop : (⊤ : Subbrace B).map (SkewLeftBrace.Ideal.Quotient.mk L) = ⊤ :=
            eq_top_iff.mpr fun y _ ↦
              let ⟨b, hb⟩ := SkewLeftBrace.Ideal.Quotient.mk_surjective L y
              ⟨b, Subbrace.mem_top b, hb⟩
          rw [isFG_iff, ← htop]
          exact ((isFG_iff B).mp hBfg).map (SkewLeftBrace.Ideal.Quotient.mk L)
        have hQlc : lowerCentralSeries Q (c + 1) = ⊥ := by
          rw [← map_lowerCentralSeries (SkewLeftBrace.Ideal.Quotient.mk_surjective L) (c + 1)]
          ext y; simp only [SkewLeftBrace.Ideal.mem_map, SkewLeftBrace.Ideal.mem_bot]
          exact ⟨fun ⟨a, ha, hEq⟩ ↦ hEq ▸ (SkewLeftBrace.Ideal.Quotient.mk_eq_zero_iff L).mpr ha,
            fun hy ↦ ⟨0, zero_mem _, hy ▸ (SkewLeftBrace.Ideal.Quotient.mk L).map_zero⟩⟩
        obtain ⟨hQadd_sub, hQmul_sub⟩ := ih Q hQlc hQfg
        have hQadd : AddGroup.FG Q := by
          have : Group.FG (⊤ : Subgroup (Multiplicative Q)) :=
            (AddGroup.fg_iff_mul_fg).mp (hQadd_sub ⊤)
          exact (AddGroup.fg_iff_mul_fg).mpr
            (Group.fg_of_surjective (f := (Subgroup.topEquiv (G := Multiplicative Q)).toMonoidHom)
              (Subgroup.topEquiv (G := Multiplicative Q)).surjective)
        have hQmul : Group.FG Q :=
          have : Group.FG (⊤ : Subgroup Q) := hQmul_sub ⊤
          Group.fg_of_surjective (f := (Subgroup.topEquiv (G := Q)).toMonoidHom)
            (Subgroup.topEquiv (G := Q)).surjective
        let Mbar : SkewLeftBrace.Ideal Q :=
          (lowerCentralSeries B c).map (SkewLeftBrace.Ideal.Quotient.mk_surjective L)
        obtain ⟨_, hLmul⟩ := idealCommutator_fg_of_le_center (M := lowerCentralSeries B c)
          hL_le hQadd hQmul (hQadd_sub Mbar.toAddSubgroup) (hQmul_sub Mbar.toSubgroup)
        let _ : CommGroup L :=
          { (inferInstance : Group L) with
            mul_comm := fun u v ↦ Subtype.ext ((mem_center_iff.mp (hL_le u.2)).2.2 v.1) }
        have hLmul' : Group.FG L := hLmul
        have hLmul_sub : ∀ K : Subgroup L, Group.FG K := subgroup_fg_of_commGroup_fg (hG := hLmul')
        let eL : L ≃* Multiplicative L :=
          { toFun := Multiplicative.ofAdd, invFun := Multiplicative.toAdd
            left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
            map_mul' := fun u v ↦ Subtype.ext (mem_center_iff_eq.mp (hL_le u.2) v.1).1 }
        have hLadd_sub : ∀ K : AddSubgroup L, AddGroup.FG K := fun K ↦ by
          have : Group.FG (K.toSubgroup.comap eL.toMonoidHom) := hLmul_sub _
          let φ := (MulEquiv.subgroupMap eL (K.toSubgroup.comap eL.toMonoidHom)).trans
            (MulEquiv.subgroupCongr (show (K.toSubgroup.comap eL.toMonoidHom).map eL.toMonoidHom =
              K.toSubgroup by
                ext x; simp only [Subgroup.mem_map, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom]
                exact ⟨fun ⟨_, hy, hEq⟩ ↦ hEq ▸ hy,
                  fun hx ↦ ⟨eL.symm x, by simpa using hx, by simp⟩⟩))
          exact (AddGroup.fg_iff_mul_fg).mpr
            (Group.fg_of_surjective (f := φ.toMonoidHom) φ.surjective)
        have hQmul'_sub : ∀ K : Subgroup (B ⧸ L.toSubgroup), Group.FG K := fun K ↦ by
          let e := SkewLeftBrace.Ideal.quotientMulEquiv L
          have : Group.FG (K.comap e.toMonoidHom) := hQmul_sub _
          let φ := (MulEquiv.subgroupMap e (K.comap e.toMonoidHom)).trans
            (MulEquiv.subgroupCongr (show (K.comap e.toMonoidHom).map e.toMonoidHom = K by
              ext x; simp only [Subgroup.mem_map, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom]
              exact ⟨fun ⟨_, hy, hEq⟩ ↦ hEq ▸ hy, fun hx ↦ ⟨e.symm x, by simpa using hx, by simp⟩⟩))
          exact Group.fg_of_surjective (f := φ.toMonoidHom) φ.surjective
        exact ⟨addSubgroup_fg_of_normal_of_quotient L.toAddSubgroup hLadd_sub hQadd_sub,
          subgroup_fg_of_normal_of_quotient L.toSubgroup hLmul_sub hQmul'_sub⟩
  obtain ⟨c, hc⟩ := isCentrallyNilpotent_iff_lowerCentralSeries.mp hA
  obtain ⟨hadd, hmul⟩ := hind c A hc hfg
  have : Group.FG (⊤ : Subgroup (Multiplicative A)) := (AddGroup.fg_iff_mul_fg).mp (hadd ⊤)
  have : Group.FG (⊤ : Subgroup A) := hmul ⊤
  exact ⟨(AddGroup.fg_iff_mul_fg).mpr
      (Group.fg_of_surjective (f := (Subgroup.topEquiv (G := Multiplicative A)).toMonoidHom)
        (Subgroup.topEquiv (G := Multiplicative A)).surjective),
    Group.fg_of_surjective (f := (Subgroup.topEquiv (G := A)).toMonoidHom)
      (Subgroup.topEquiv (G := A)).surjective⟩

/-- A centrally nilpotent skew left brace generated by finitely many elements, each of finite
additive or multiplicative order, is finite. -/
theorem finite_of_fg_of_finOrder [hA : IsCentrallyNilpotent A] (s : Finset A)
    (hs : Subbrace.closure (s : Set A) = ⊤)
    (hord : ∀ a ∈ s, IsOfFinAddOrder a ∨ IsOfFinOrder a) : Finite A := by
  classical
  have hind : ∀ c : ℕ, ∀ (B : Type _) [SkewLeftBrace B],
      lowerCentralSeries B c = ⊥ → ∀ t : Finset B, Subbrace.closure (t : Set B) = ⊤ →
        (∀ a ∈ t, IsOfFinAddOrder a ∨ IsOfFinOrder a) → Finite B := by
    intro c
    induction c with
    | zero =>
      intro B _ hc _ _ _
      have : Subsingleton B := ⟨fun x y ↦ by
        have hx : x ∈ (⊥ : SkewLeftBrace.Ideal B) :=
          hc ▸ (lowerCentralSeries_zero (A := B) ▸ SkewLeftBrace.Ideal.mem_top x)
        have hy : y ∈ (⊥ : SkewLeftBrace.Ideal B) :=
          hc ▸ (lowerCentralSeries_zero (A := B) ▸ SkewLeftBrace.Ideal.mem_top y)
        exact (SkewLeftBrace.Ideal.mem_bot.mp hx).trans (SkewLeftBrace.Ideal.mem_bot.mp hy).symm⟩
      exact inferInstance
    | succ c ih =>
      intro B _ hc t ht hto
      cases c with
      | zero =>
        have hab : IsAbelian B := isAbelian_iff_derivedIdeal_eq_bot.mpr (by
          rw [derivedIdeal_def]
          have h1 : idealCommutator (⊤ : SkewLeftBrace.Ideal B) ⊤ = lowerCentralSeries B 1 := by
            rw [lowerCentralSeries_succ, lowerCentralSeries_zero]
          rw [h1]; exact hc)
        let _ : AddCommGroup B :=
          { (inferInstance : AddGroup B) with
            add_comm := fun a b ↦ (mem_center_iff.mp (hab ▸ SkewLeftBrace.Ideal.mem_top a)).2.1 b }
        have hpow : ∀ (a : B) (k : ℕ), a ^ k = k • a := fun a k ↦ by
          induction k with
          | zero => simp [one_eq_zero]
          | succ k ihk =>
            rw [pow_succ', ihk,
              (mem_center_iff_eq.mp (hab ▸ SkewLeftBrace.Ideal.mem_top a) (k • a)).1, succ_nsmul']
        have ht_add : ∀ a ∈ t, IsOfFinAddOrder a := fun a ha ↦ (hto a ha).elim id fun hm ↦ by
          obtain ⟨k, hk, hka⟩ := isOfFinOrder_iff_pow_eq_one.mp hm
          rw [hpow, one_eq_zero] at hka
          exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨k, hk, hka⟩
        have : AddGroup.FG B := (addGroup_fg_and_group_fg_of_isFG_isCentrallyNilpotent
          (hA := isCentrallyNilpotent_iff_lowerCentralSeries.mpr ⟨1, hc⟩)
          ((isFG_iff B).mpr (isFGSubbrace_iff.mpr ⟨t, ht⟩))).1
        have htor : IsAddTorsion B := fun x ↦ by
          let T : Subbrace B :=
            { carrier := {y : B | IsOfFinAddOrder y}
              zero_mem' := IsOfFinAddOrder.zero
              add_mem' := fun {u v} hu hv ↦ by
                obtain ⟨m, hm, hmu⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hu
                obtain ⟨n, hn, hnv⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hv
                refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m * n, mul_pos hm hn, ?_⟩
                rw [nsmul_add, mul_comm m n, mul_nsmul', hmu, nsmul_zero, zero_add,
                  mul_comm n m, mul_nsmul', hnv, nsmul_zero]
              neg_mem' := fun {u} hu ↦ hu.neg
              mul_mem' := fun {u v} hu hv ↦ by
                rw [(mem_center_iff_eq.mp (hab ▸ SkewLeftBrace.Ideal.mem_top u) v).1]
                obtain ⟨m, hm, hmu⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hu
                obtain ⟨n, hn, hnv⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hv
                refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m * n, mul_pos hm hn, ?_⟩
                rw [nsmul_add, mul_comm m n, mul_nsmul', hmu, nsmul_zero, zero_add,
                  mul_comm n m, mul_nsmul', hnv, nsmul_zero]
              inv_mem' := fun {u} hu ↦ by
                have h0 := (mem_center_iff_eq.mp (hab ▸ SkewLeftBrace.Ideal.mem_top u) u⁻¹).1
                rw [mul_inv_cancel, one_eq_zero] at h0
                rw [eq_neg_of_add_eq_zero_right h0.symm]; exact hu.neg }
          exact (Subbrace.closure_le (S := T).mpr fun a ha ↦ ht_add a ha)
            (ht.symm ▸ Subbrace.mem_top x)
        exact AddCommGroup.finite_of_fg_isAddTorsion (G := B) htor
      | succ c =>
        set L := lowerCentralSeries B (c + 1)
        set Q := B ⧸ L.toAddSubgroup
        set q := SkewLeftBrace.Ideal.Quotient.mk L
        have hL_le : L ≤ center B := fun x hx ↦ (mem_center_iff_star_eq_zero).mpr
          ⟨fun b ↦ SkewLeftBrace.Ideal.mem_bot.mp
            (hc ▸ star_mem_idealCommutator_left hx (SkewLeftBrace.Ideal.mem_top b)),
           fun b ↦ SkewLeftBrace.Ideal.mem_bot.mp
            (hc ▸ star_mem_idealCommutator_right hx (SkewLeftBrace.Ideal.mem_top b)),
           fun b ↦ SkewLeftBrace.Ideal.mem_bot.mp
            (hc ▸ addComm_mem_idealCommutator hx (SkewLeftBrace.Ideal.mem_top b))⟩
        have hQlc : lowerCentralSeries Q (c + 1) = ⊥ := by
          rw [← map_lowerCentralSeries (SkewLeftBrace.Ideal.Quotient.mk_surjective L) (c + 1)]
          ext y; simp only [SkewLeftBrace.Ideal.mem_map, SkewLeftBrace.Ideal.mem_bot]
          exact ⟨fun ⟨a, ha, hEq⟩ ↦ hEq ▸ (SkewLeftBrace.Ideal.Quotient.mk_eq_zero_iff L).mpr ha,
            fun hy ↦ ⟨0, zero_mem _, hy ▸ q.map_zero⟩⟩
        have hQgen : Subbrace.closure ((t.image q : Finset Q) : Set Q) = ⊤ := by
          rw [Finset.coe_image, ← map_subbrace_closure, ht]
          exact eq_top_iff.mpr fun y _ ↦
            let ⟨b, hb⟩ := SkewLeftBrace.Ideal.Quotient.mk_surjective L y
            ⟨b, Subbrace.mem_top b, hb⟩
        have hQord : ∀ y ∈ t.image q, IsOfFinAddOrder y ∨ IsOfFinOrder y := by
          intro y hy; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
          exact (hto a ha).imp (fun h ↦ by
            obtain ⟨k, hk, hka⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp h
            exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr
              ⟨k, hk, by rw [← map_nsmul, hka, map_zero]⟩)
            (fun h ↦ by
              obtain ⟨k, hk, hka⟩ := isOfFinOrder_iff_pow_eq_one.mp h
              exact isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk, by rw [← map_pow, hka, map_one]⟩)
        have hQfin : Finite Q := ih Q hQlc (t.image q) hQgen hQord
        have hQadd_fg : AddGroup.FG Q := inferInstance
        have hQmul_fg : Group.FG Q := inferInstance
        let Mbar : SkewLeftBrace.Ideal Q :=
          (lowerCentralSeries B c).map (SkewLeftBrace.Ideal.Quotient.mk_surjective L)
        have hMadd_fg : AddGroup.FG Mbar := inferInstance
        have hMmul_fg : Group.FG Mbar := inferInstance
        have : AddGroup.FG L := (idealCommutator_fg_of_le_center
          (M := lowerCentralSeries B c) hL_le hQadd_fg hQmul_fg hMadd_fg hMmul_fg).1
        set N := Nat.card Q
        have hNadd : ∀ b : B, N • b ∈ L := fun b ↦
          (SkewLeftBrace.Ideal.Quotient.mk_eq_zero_iff L).mp (by
            rw [map_nsmul]; exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard _))
        have hNmul : ∀ b : B, b ^ N ∈ L := fun b ↦
          (SkewLeftBrace.Ideal.Quotient.mk_eq_one_iff L).mp (by
            rw [map_pow]; exact orderOf_dvd_iff_pow_eq_one.mp (orderOf_dvd_natCard _))
        have hbi := commutator_bihom_of_le_center (M := lowerCentralSeries B c) hL_le
        let _ : AddCommGroup L :=
          { (inferInstance : AddGroup L) with
            add_comm := fun u v ↦ Subtype.ext ((mem_center_iff.mp (hL_le u.2)).2.1 v.1) }
        have hNkill : ∀ z ∈ L, N • z = 0 := by
          let K : AddSubgroup B :=
            { carrier := {z : B | z ∈ L ∧ N • z = 0}
              zero_mem' := ⟨zero_mem _, nsmul_zero N⟩
              add_mem' := fun {u v} hu hv ↦ ⟨add_mem hu.1 hv.1, by
                have hns : ∀ k : ℕ, k • (u + v) = k • u + k • v := fun k ↦ by
                  induction k with
                  | zero => simp
                  | succ k ihk =>
                    have huc : ∀ w : B, u + w = w + u := (mem_center_iff.mp (hL_le hu.1)).2.1
                    calc (k + 1) • (u + v) = k • u + k • v + (u + v) := by
                          rw [succ_nsmul, ihk]
                      _ = k • u + (k • v + u) + v := by simp only [add_assoc]
                      _ = k • u + (u + k • v) + v := by rw [← huc (k • v)]
                      _ = (k + 1) • u + (k + 1) • v := by simp only [succ_nsmul, add_assoc]
                rw [hns N, hu.2, hv.2, add_zero]⟩
              neg_mem' := fun {u} hu ↦ ⟨neg_mem hu.1, by
                have h0 : N • u + N • (-u) = 0 := by
                  have hns : ∀ k : ℕ, k • (u + -u) = k • u + k • (-u) := fun k ↦ by
                    induction k with
                    | zero => simp
                    | succ k ihk =>
                      have huc : ∀ w : B, u + w = w + u := (mem_center_iff.mp (hL_le hu.1)).2.1
                      calc (k + 1) • (u + -u) = k • u + k • (-u) + (u + -u) := by
                            rw [succ_nsmul, ihk]
                        _ = k • u + (k • (-u) + u) + -u := by simp only [add_assoc]
                        _ = k • u + (u + k • (-u)) + -u := by rw [← huc (k • (-u))]
                        _ = (k + 1) • u + (k + 1) • (-u) := by simp only [succ_nsmul, add_assoc]
                  rw [← hns N, add_neg_cancel, nsmul_zero]
                rw [hu.2, zero_add] at h0; exact h0⟩ }
          have hK_le : K ≤ (center B).toAddSubgroup := fun _ hz ↦ hL_le hz.1
          let KI : SkewLeftBrace.Ideal B := idealOfLeCenter hK_le
          have hL_le_KI : L ≤ KI := by
            change idealCommutator (lowerCentralSeries B c) ⊤ ≤ KI
            rw [idealCommutator_le_iff, starSubgroup_le_iff, starSubgroup_le_iff,
              addCommSubgroup_le_iff, toAddSubgroup_idealOfLeCenter]
            refine ⟨fun x hx b _ ↦ ⟨star_mem_idealCommutator_left hx
                (SkewLeftBrace.Ideal.mem_top b), by
                  have hns : ∀ k : ℕ, k • star x b = star x (k • b) := fun k ↦ by
                    induction k with
                    | zero => simp
                    | succ k ihk => rw [succ_nsmul, ihk, succ_nsmul, hbi.2.1 x hx (k • b) b]
                  rw [hns N, (mem_center_iff_star_eq_zero.mp (hL_le (hNadd b))).2.1 x]⟩,
              fun b _ x hx ↦ ⟨star_mem_idealCommutator_right hx
                (SkewLeftBrace.Ideal.mem_top b), by
                  have hns : ∀ k : ℕ, k • star b x = star (b ^ k) x := fun k ↦ by
                    induction k with
                    | zero => simp
                    | succ k ihk => rw [succ_nsmul, ihk, pow_succ, hbi.2.2.1 (b ^ k) b x hx]
                  rw [hns N, (mem_center_iff_star_eq_zero.mp (hL_le (hNmul b))).1 x]⟩,
              fun x hx b _ ↦ ⟨addComm_mem_idealCommutator hx (SkewLeftBrace.Ideal.mem_top b), by
                have hns : ∀ k : ℕ, k • (x + b - x - b) = x + (k • b) - x - (k • b) := fun k ↦ by
                  induction k with
                  | zero => simp
                  | succ k ihk => rw [succ_nsmul, ihk, succ_nsmul, hbi.2.2.2.2.2 x hx (k • b) b]
                rw [hns N, ← (mem_center_iff.mp (hL_le (hNadd b))).2.1 x]; simp⟩⟩
          exact fun z hz ↦ ((mem_idealOfLeCenter_iff hK_le).mp (hL_le_KI hz)).2
        have hLfin : Finite L := AddCommGroup.finite_of_fg_isAddTorsion (G := L) fun u ↦
          isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨N, Nat.card_pos, Subtype.ext (hNkill u.1 u.2)⟩
        exact Finite.of_equiv (Q × L)
          (AddSubgroup.addGroupEquivQuotientProdAddSubgroup (s := L.toAddSubgroup)).symm
  obtain ⟨c, hc⟩ := isCentrallyNilpotent_iff_lowerCentralSeries.mp hA
  exact hind c A hc s hs hord

/-- Helper: in a locally centrally nilpotent brace, `Subbrace.closure s` is finite whenever every
element of `s : Finset A` has finite additive or multiplicative order. -/
private lemma finite_closure_finset_of_finOrder (hA : IsLocallyCentrallyNilpotent A)
    (s : Finset A) (hord : ∀ a ∈ s, IsOfFinAddOrder a ∨ IsOfFinOrder a) :
    Finite (Subbrace.closure (s : Set A)) := by
  classical
  have : IsCentrallyNilpotent (Subbrace.closure (s : Set A)) :=
    (isLocallyCentrallyNilpotent_iff A).mp hA _ (isFGSubbrace_iff.mpr ⟨s, rfl⟩)
  let t : Finset (Subbrace.closure (s : Set A)) :=
    s.attach.image fun x ↦ ⟨x.1, Subbrace.subset_closure x.2⟩
  have hcl : Subbrace.closure (t : Set (Subbrace.closure (s : Set A))) = ⊤ :=
    eq_top_iff.mpr fun x _ ↦ by
      have hST : Subbrace.closure (s : Set A) ≤
          (Subbrace.closure (t : Set (Subbrace.closure (s : Set A)))).map
            (Subbrace.closure (s : Set A)).subtype := Subbrace.closure_le.mpr fun y hy ↦
        ⟨⟨y, Subbrace.subset_closure hy⟩, Subbrace.subset_closure (by
          simp only [Finset.mem_coe, t, Finset.mem_image, Finset.mem_attach, true_and,
            Subtype.exists]; exact ⟨y, hy, rfl⟩), rfl⟩
      obtain ⟨y, hy, hEq⟩ := hST x.2; exact Subtype.ext hEq ▸ hy
  exact finite_of_fg_of_finOrder t hcl fun y hy ↦ by
    have hys : y.1 ∈ s := by
      simp only [t, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hy
      obtain ⟨z, hz, hEq⟩ := hy; exact (congrArg Subtype.val hEq) ▸ hz
    exact (hord y.1 hys).imp
      (fun h ↦ let ⟨k, hk, hky⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp h
        isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨k, hk, Subtype.ext hky⟩)
      (fun h ↦ let ⟨k, hk, hky⟩ := isOfFinOrder_iff_pow_eq_one.mp h
        isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk, Subtype.ext hky⟩)

/-- In a locally centrally nilpotent skew left brace, an element is periodic iff it has finite
additive order. -/
theorem isPeriodicElem_iff_isOfFinAddOrder (hA : IsLocallyCentrallyNilpotent A) {a : A} :
    IsPeriodicElem a ↔ IsOfFinAddOrder a :=
  ⟨IsPeriodicElem.isOfFinAddOrder, fun ha ↦ by
    have h := finite_closure_finset_of_finOrder hA {a} (by simp [ha])
    simpa [isPeriodicElem_iff] using h⟩

/-- In a locally centrally nilpotent skew left brace, an element is periodic iff it has finite
multiplicative order. -/
theorem isPeriodicElem_iff_isOfFinOrder (hA : IsLocallyCentrallyNilpotent A) {a : A} :
    IsPeriodicElem a ↔ IsOfFinOrder a :=
  ⟨IsPeriodicElem.isOfFinOrder, fun ha ↦ by
    have h := finite_closure_finset_of_finOrder hA {a} (by simp [ha])
    simpa [isPeriodicElem_iff] using h⟩

/-- Theorem (Section 4.1, part (1)): For a locally centrally nilpotent skew left brace $A$,
$T_+(A) = T_\cdot(A)$. -/
theorem addPeriodicSet_eq_mulPeriodicSet (hA : IsLocallyCentrallyNilpotent A) :
    addPeriodicSet A = mulPeriodicSet A := by
  ext a; rw [mem_addPeriodicSet_iff, mem_mulPeriodicSet_iff,
    ← isPeriodicElem_iff_isOfFinAddOrder hA, isPeriodicElem_iff_isOfFinOrder hA]

/-- Helper: additive closure of two finite-additive-order elements in a locally centrally nilpotent
brace. -/
private lemma add_isOfFinAddOrder_of_lcn (hA : IsLocallyCentrallyNilpotent A) {a b : A}
    (ha : IsOfFinAddOrder a) (hb : IsOfFinAddOrder b) : IsOfFinAddOrder (a + b) := by
  classical
  have hfin : Finite (Subbrace.closure (({a, b} : Finset A) : Set A)) :=
    finite_closure_finset_of_finOrder hA {a, b} fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Or.inl ha
      · rw [Finset.mem_singleton.mp hx]; exact Or.inl hb
  have hmem : a + b ∈ Subbrace.closure (({a, b} : Finset A) : Set A) :=
    add_mem (Subbrace.subset_closure (by simp)) (Subbrace.subset_closure (by simp))
  obtain ⟨k, hk, hEq⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp
    (isOfFinAddOrder_of_finite (⟨a + b, hmem⟩ : Subbrace.closure (({a, b} : Finset A) : Set A)))
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨k, hk, congrArg Subtype.val hEq⟩

/-- Theorem (Section 4.1, part (2)): The **torsion ideal** $T_+(A) = T_\cdot(A)$ of a locally
centrally nilpotent skew left brace $A$. -/
def torsionIdeal (hA : IsLocallyCentrallyNilpotent A) : SkewLeftBrace.Ideal A where
  carrier := addPeriodicSet A
  zero_mem' := mem_addPeriodicSet_iff.mpr IsOfFinAddOrder.zero
  add_mem' ha hb :=
    mem_addPeriodicSet_iff.mpr (add_isOfFinAddOrder_of_lcn hA
      (mem_addPeriodicSet_iff.mp ha) (mem_addPeriodicSet_iff.mp hb))
  neg_mem' ha := mem_addPeriodicSet_iff.mpr (mem_addPeriodicSet_iff.mp ha).neg
  mul_mem' {a b} ha hb := by
    classical
    rw [mem_addPeriodicSet_iff] at ha hb ⊢
    have hfin : Finite (Subbrace.closure (({a, b} : Finset A) : Set A)) :=
      finite_closure_finset_of_finOrder hA {a, b} fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact Or.inl ha
        · rw [Finset.mem_singleton.mp hx]; exact Or.inl hb
    have hmem : a * b ∈ Subbrace.closure (({a, b} : Finset A) : Set A) :=
      mul_mem (Subbrace.subset_closure (by simp)) (Subbrace.subset_closure (by simp))
    obtain ⟨k, hk, hEq⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp
      (isOfFinAddOrder_of_finite (⟨a * b, hmem⟩ : Subbrace.closure (({a, b} : Finset A) : Set A)))
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨k, hk, congrArg Subtype.val hEq⟩
  inv_mem' {a} ha := mem_addPeriodicSet_iff.mpr ((isPeriodicElem_iff_isOfFinAddOrder hA).mp
    ((isPeriodicElem_iff_isOfFinOrder hA).mpr
      (((isPeriodicElem_iff_isOfFinOrder hA).mp
        ((isPeriodicElem_iff_isOfFinAddOrder hA).mpr (mem_addPeriodicSet_iff.mp ha))).inv)))
  add_normal' n hn g := by
    rw [mem_addPeriodicSet_iff] at hn ⊢
    let φ : A ≃+ A := AddEquiv.mk ⟨fun x ↦ g + x + -g, fun x ↦ -g + x + g,
      fun x ↦ by simp [add_assoc], fun x ↦ by simp [add_assoc]⟩ (fun x y ↦ by simp [add_assoc])
    obtain ⟨k, hk, hkn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hn
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨k, hk, by
      change k • φ n = 0; rw [← map_nsmul, hkn, map_zero]⟩
  lambda_mem' g x hx := by
    rw [mem_addPeriodicSet_iff] at hx ⊢
    obtain ⟨k, hk, hkx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hx
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨k, hk, by change k • lambdaAddAut g x = 0; rw [← map_nsmul, hkx, map_zero]⟩
  star_right_mem' u hu g := by
    rw [mem_addPeriodicSet_iff] at hu ⊢
    have hstar : star u g = -u + lambdaFun g (-g⁻¹ + g⁻¹ * u * g + g⁻¹) := by
      simpa using star_inv_eq_neg_add_lambdaFun_inv_conj g⁻¹ u
    rw [hstar]
    have hum : IsOfFinOrder u := (isPeriodicElem_iff_isOfFinOrder hA).mp
      ((isPeriodicElem_iff_isOfFinAddOrder hA).mpr hu)
    have hconj_m : IsOfFinOrder (g⁻¹ * u * g) := by
      obtain ⟨k, hk, hku⟩ := isOfFinOrder_iff_pow_eq_one.mp hum
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk, by
        have hEq : MulAut.conj g⁻¹ u = g⁻¹ * u * g := by simp
        rw [← hEq, ← map_pow, hku, map_one]⟩
    have hconj_a : IsOfFinAddOrder (g⁻¹ * u * g) := (isPeriodicElem_iff_isOfFinAddOrder hA).mp
      ((isPeriodicElem_iff_isOfFinOrder hA).mpr hconj_m)
    let φ : A ≃+ A := AddEquiv.mk ⟨fun x ↦ -g⁻¹ + x + g⁻¹, fun x ↦ g⁻¹ + x + -g⁻¹,
      fun x ↦ by simp [add_assoc], fun x ↦ by simp [add_assoc]⟩ (fun x y ↦ by simp [add_assoc])
    have hlam : IsOfFinAddOrder (lambdaFun g (-g⁻¹ + g⁻¹ * u * g + g⁻¹)) := by
      obtain ⟨k, hk, hk'⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hconj_a
      exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨k, hk, by
        change k • (lambdaAddAut g (φ (g⁻¹ * u * g))) = 0
        rw [← map_nsmul, ← map_nsmul, hk', map_zero, map_zero]⟩
    exact add_isOfFinAddOrder_of_lcn hA hu.neg hlam

theorem torsionIdeal_def (hA : IsLocallyCentrallyNilpotent A) :
    (torsionIdeal hA : Set A) = addPeriodicSet A := by rfl

@[simp, grind =]
theorem mem_torsionIdeal_iff (hA : IsLocallyCentrallyNilpotent A) {a : A} :
    a ∈ torsionIdeal hA ↔ IsOfFinAddOrder a := mem_addPeriodicSet_iff

/-- Theorem (Section 4.1, part (3)): $T_+(A / T_+(A)) = \{0\}$. -/
theorem addPeriodicSet_quotient_torsionIdeal (hA : IsLocallyCentrallyNilpotent A) :
    addPeriodicSet (A ⧸ (torsionIdeal hA).toAddSubgroup) = {0} := by
  ext y; refine ⟨fun hy ↦ ?_, fun hy ↦ hy ▸ mem_addPeriodicSet_iff.mpr IsOfFinAddOrder.zero⟩
  obtain ⟨a, rfl⟩ := SkewLeftBrace.Ideal.Quotient.mk_surjective (torsionIdeal hA) y
  obtain ⟨m, hm, hma⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (mem_addPeriodicSet_iff.mp hy)
  have hmem : m • a ∈ torsionIdeal hA :=
    (SkewLeftBrace.Ideal.Quotient.mk_eq_zero_iff (torsionIdeal hA)).mp (by
      rw [map_nsmul]; exact hma)
  obtain ⟨k, hk, hka⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp ((mem_torsionIdeal_iff hA).mp hmem)
  exact Set.mem_singleton_iff.mpr
    ((SkewLeftBrace.Ideal.Quotient.mk_eq_zero_iff (torsionIdeal hA)).mpr
      ((mem_torsionIdeal_iff hA).mpr
        (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨k * m, mul_pos hk hm, by rwa [mul_nsmul']⟩)))

/-- Theorem (Section 4.1, part (4)): Every periodic locally centrally nilpotent skew left brace
is locally finite. -/
theorem isLocallyFinite_of_isPeriodic (hA : IsLocallyCentrallyNilpotent A)
    (hper : IsPeriodic A) : IsLocallyFinite A := (isLocallyFinite_iff A).mpr fun _ hS ↦ by
  obtain ⟨s, rfl⟩ := isFGSubbrace_iff.mp hS
  exact finite_closure_finset_of_finOrder hA s fun a _ ↦
    Or.inl ((isPeriodic_iff A).mp hper a).isOfFinAddOrder

/-- Theorem (Section 4.1, part (5a)): For a locally centrally nilpotent skew left brace $A$, $A$ is
locally finite iff $(A, +)$ is locally finite. -/
theorem isLocallyFinite_iff_add_locallyFinite (hA : IsLocallyCentrallyNilpotent A) :
    IsLocallyFinite A ↔ TauCeti.Group.IsLocallyFinite (Multiplicative A) := by
  refine ⟨fun hlf ↦ ⟨fun s hs ↦ ?_⟩, fun hlf ↦ ?_⟩
  · let S : Subbrace A := Subbrace.closure (Multiplicative.toAdd '' s : Set A)
    have : Finite S := (isLocallyFinite_iff A).mp hlf S
      (isFGSubbrace_iff_exists_finite_closure.mpr ⟨_, hs.image _, rfl⟩)
    have hle : Subgroup.closure s ≤ S.toAddSubgroup.toSubgroup := by
      rw [Subgroup.closure_le]
      intro y hy
      exact show Multiplicative.toAdd y ∈ S from
        Subbrace.subset_closure ⟨y, hy, rfl⟩
    let ι : Subgroup.closure s → S := fun x ↦ ⟨Multiplicative.toAdd x.1, hle x.2⟩
    exact Finite.of_injective ι fun x y hxy ↦
      Subtype.ext (Multiplicative.toAdd.injective (congrArg Subtype.val hxy : (ι x).1 = (ι y).1))
  · exact isLocallyFinite_of_isPeriodic hA ((isPeriodic_iff A).mpr fun a ↦
      (isPeriodicElem_iff_isOfFinAddOrder hA).mpr (by
        obtain ⟨k, hk, hka⟩ := isOfFinOrder_iff_pow_eq_one.mp
          (TauCeti.Group.IsLocallyFinite.isMulTorsion (G := Multiplicative A)
            (Multiplicative.ofAdd a))
        exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨k, hk, hka⟩))

/-- Theorem (Section 4.1, part (5b)): For a locally centrally nilpotent skew left brace $A$, $A$ is
locally finite iff $(A, \cdot)$ is locally finite. -/
theorem isLocallyFinite_iff_mul_locallyFinite (hA : IsLocallyCentrallyNilpotent A) :
    IsLocallyFinite A ↔ TauCeti.Group.IsLocallyFinite A := by
  refine ⟨fun hlf ↦ ⟨fun s hs ↦ ?_⟩, fun hlf ↦ ?_⟩
  · let S : Subbrace A := Subbrace.closure s
    have : Finite S := (isLocallyFinite_iff A).mp hlf S
      (isFGSubbrace_iff_exists_finite_closure.mpr ⟨s, hs, rfl⟩)
    let ι : Subgroup.closure s → S := fun x ↦ ⟨x.1,
      (Subgroup.closure_le (K := S.toSubgroup)).mpr (fun y hy ↦ Subbrace.subset_closure hy) x.2⟩
    exact Finite.of_injective ι fun x y hxy ↦
      Subtype.ext (congrArg Subtype.val hxy : (ι x).1 = (ι y).1)
  · exact isLocallyFinite_of_isPeriodic hA ((isPeriodic_iff A).mpr fun a ↦
      (isPeriodicElem_iff_isOfFinOrder hA).mpr (TauCeti.Group.IsLocallyFinite.isMulTorsion a))

/-- **Theorem (Section 4.1, L574–586)**: Bundled five-part torsion theorem for locally centrally
nilpotent skew left braces. -/
theorem torsion_of_isLocallyCentrallyNilpotent (hA : IsLocallyCentrallyNilpotent A) :
    addPeriodicSet A = mulPeriodicSet A ∧
    (torsionIdeal hA : Set A) = addPeriodicSet A ∧
    addPeriodicSet (A ⧸ (torsionIdeal hA).toAddSubgroup) = {0} ∧
    (IsPeriodic A → IsLocallyFinite A) ∧
    (IsLocallyFinite A ↔ TauCeti.Group.IsLocallyFinite (Multiplicative A)) ∧
    (IsLocallyFinite A ↔ TauCeti.Group.IsLocallyFinite A) :=
  ⟨addPeriodicSet_eq_mulPeriodicSet hA, torsionIdeal_def hA,
    addPeriodicSet_quotient_torsionIdeal hA, isLocallyFinite_of_isPeriodic hA,
    isLocallyFinite_iff_add_locallyFinite hA, isLocallyFinite_iff_mul_locallyFinite hA⟩

end TorsionTheorem

end Papers.arxiv_2310_07474
