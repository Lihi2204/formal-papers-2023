module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salma Kuhlmann, Michele Serra,
   "Automorphisms of valued Hahn groups", arXiv:2302.06290 (v4),
   https://arxiv.org/abs/2302.06290v4. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.SemidirectProduct
public import Papers.arxiv_2302_06290.Skeleton

/-!
# Admissible Rank Automorphisms and Balanced Skeleton Decomposition

Formalizes the v4 Section 2 additions of Kuhlmann and Serra,
*Automorphisms of valued Hahn groups* (`arXiv:2302.06290`, `paper_grp_2026-02-26.tex:441-464`):
`IsAdmissibleRankAut`, `admissibleRankAutSubgroup` (`Aut^S(Γ, <)`), ordered analogues
(`IsAdmissibleOrderRankAut`, `admissibleOrderRankAutSubgroup`), the alternating `ℚ`/`ℝ`
non-admissibility example, full admissibility for balanced (`IsBalancedHahnGroup`) and
order-balanced (`IsBalancedOrderedHahnGroup`) Hahn groups, `skeletonAutRankId`, and the exact
semidirect product decompositions `Aut S(G) ≃ (∏_γ Aut A_γ) ⋊ Aut Γ` repairing Remark (ii) L461.
-/

public section

namespace Papers.arxiv_2302_06290

open PaperLib HahnProduct
open scoped PaperLib.OrderAddMonoidIso

section AdmissibleRankAutomorphisms

/-- A rank order automorphism `ξ : Γ ≃o Γ` is *admissible* for `[Γ; {A γ}]` if each fiber
`A γ` is additively isomorphic to `A (ξ γ)`. -/
def IsAdmissibleRankAut {Γ : Type*} (A : Γ → Type*) [LinearOrder Γ]
    [∀ γ, AddCommGroup (A γ)] (ξ : Γ ≃o Γ) : Prop :=
  ∀ γ : Γ, Nonempty (A γ ≃+ A (ξ γ))

/-- Unfolding characterization of `IsAdmissibleRankAut`. -/
theorem isAdmissibleRankAut_iff {Γ : Type*} (A : Γ → Type*) [LinearOrder Γ]
    [∀ γ, AddCommGroup (A γ)] (ξ : Γ ≃o Γ) :
    IsAdmissibleRankAut A ξ ↔ ∀ γ : Γ, Nonempty (A γ ≃+ A (ξ γ)) :=
  Iff.rfl

/-- `ξ` is admissible iff it occurs as the rank component of some `τ : SkeletonAut Γ A`. -/
theorem isAdmissibleRankAut_iff_exists_skeletonAut {Γ : Type*} (A : Γ → Type*) [LinearOrder Γ]
    [∀ γ, AddCommGroup (A γ)] (ξ : Γ ≃o Γ) :
    IsAdmissibleRankAut A ξ ↔ ∃ τ : SkeletonAut Γ A, τ.rank = ξ :=
  ⟨fun hξ ↦ ⟨{ rank := ξ, comp := fun γ ↦ Classical.choice (hξ γ) }, rfl⟩,
    fun ⟨τ, hτ⟩ γ ↦ hτ ▸ ⟨τ.comp γ⟩⟩

/-- Subgroup `Aut^S(Γ, <)` of admissible rank automorphisms of `Γ` for `[Γ; {A γ}]`. -/
def admissibleRankAutSubgroup (Γ : Type*) (A : Γ → Type*) [LinearOrder Γ]
    [∀ γ, AddCommGroup (A γ)] : Subgroup (Γ ≃o Γ) where
  carrier := { ξ : Γ ≃o Γ | IsAdmissibleRankAut A ξ }
  one_mem' γ := ⟨AddEquiv.refl (A γ)⟩
  mul_mem' {_ β} hα hβ γ :=
    let ⟨eβ⟩ := hβ γ
    let ⟨eα⟩ := hα (β γ)
    ⟨eβ.trans eα⟩
  inv_mem' {α} hα γ :=
    let ⟨e⟩ := hα (α.symm γ)
    ⟨(fiberCast A (α.apply_symm_apply γ).symm).trans e.symm⟩

/-- Membership characterization for `admissibleRankAutSubgroup`. -/
@[simp, grind =]
theorem mem_admissibleRankAutSubgroup_iff {Γ : Type*} {A : Γ → Type*} [LinearOrder Γ]
    [∀ γ, AddCommGroup (A γ)] {ξ : Γ ≃o Γ} :
    ξ ∈ admissibleRankAutSubgroup Γ A ↔ IsAdmissibleRankAut A ξ :=
  Iff.rfl

/-- `admissibleRankAutSubgroup Γ A` equals the range of `SkeletonAut.rankHom`. -/
theorem admissibleRankAutSubgroup_eq_range_rankHom (Γ : Type*) (A : Γ → Type*) [LinearOrder Γ]
    [∀ γ, AddCommGroup (A γ)] :
    admissibleRankAutSubgroup Γ A = (SkeletonAut.rankHom (Γ := Γ) (A := A)).range := by
  ext ξ; rw [mem_admissibleRankAutSubgroup_iff, isAdmissibleRankAut_iff_exists_skeletonAut]; rfl

/-- A rank automorphism `ξ : Γ ≃o Γ` is *order-admissible* for the ordered skeleton
`[Γ; {A γ}]` if each fiber `A γ` is order-isomorphic to `A (ξ γ)`. -/
def IsAdmissibleOrderRankAut {Γ : Type*} (A : Γ → Type*) [LinearOrder Γ]
    [∀ γ, AddCommGroup (A γ)] [∀ γ, PartialOrder (A γ)] (ξ : Γ ≃o Γ) : Prop :=
  ∀ γ : Γ, Nonempty (A γ ≃+o A (ξ γ))

/-- Unfolding characterization of `IsAdmissibleOrderRankAut`. -/
theorem isAdmissibleOrderRankAut_iff {Γ : Type*} (A : Γ → Type*) [LinearOrder Γ]
    [∀ γ, AddCommGroup (A γ)] [∀ γ, PartialOrder (A γ)] (ξ : Γ ≃o Γ) :
    IsAdmissibleOrderRankAut A ξ ↔ ∀ γ : Γ, Nonempty (A γ ≃+o A (ξ γ)) :=
  Iff.rfl

/-- `ξ` is order-admissible iff it occurs as the rank of some `τ : OrderSkeletonAut Γ A`. -/
theorem isAdmissibleOrderRankAut_iff_exists_orderSkeletonAut {Γ : Type*} (A : Γ → Type*)
    [LinearOrder Γ] [∀ γ, AddCommGroup (A γ)] [∀ γ, PartialOrder (A γ)] (ξ : Γ ≃o Γ) :
    IsAdmissibleOrderRankAut A ξ ↔ ∃ τ : OrderSkeletonAut Γ A, τ.rank = ξ :=
  ⟨fun hξ ↦ ⟨{ rank := ξ, comp := fun γ ↦ Classical.choice (hξ γ) }, rfl⟩,
    fun ⟨τ, hτ⟩ γ ↦ hτ ▸ ⟨τ.comp γ⟩⟩

/-- Subgroup of order-admissible rank automorphisms of `Γ` for `[Γ; {A γ}]`. -/
def admissibleOrderRankAutSubgroup (Γ : Type*) (A : Γ → Type*) [LinearOrder Γ]
    [∀ γ, AddCommGroup (A γ)] [∀ γ, PartialOrder (A γ)] : Subgroup (Γ ≃o Γ) where
  carrier := { ξ : Γ ≃o Γ | IsAdmissibleOrderRankAut A ξ }
  one_mem' γ := ⟨OrderAddMonoidIso.refl (A γ)⟩
  mul_mem' {_ β} hα hβ γ :=
    let ⟨eβ⟩ := hβ γ
    let ⟨eα⟩ := hα (β γ)
    ⟨eβ.trans eα⟩
  inv_mem' {α} hα γ :=
    let ⟨e⟩ := hα (α.symm γ)
    ⟨(orderFiberCast A (α.apply_symm_apply γ).symm).trans e.symm⟩

/-- Membership characterization for `admissibleOrderRankAutSubgroup`. -/
@[simp, grind =]
theorem mem_admissibleOrderRankAutSubgroup_iff {Γ : Type*} {A : Γ → Type*} [LinearOrder Γ]
    [∀ γ, AddCommGroup (A γ)] [∀ γ, PartialOrder (A γ)] {ξ : Γ ≃o Γ} :
    ξ ∈ admissibleOrderRankAutSubgroup Γ A ↔ IsAdmissibleOrderRankAut A ξ :=
  Iff.rfl

/-- `admissibleOrderRankAutSubgroup Γ A` equals the range of `OrderSkeletonAut.rankHom`. -/
theorem admissibleOrderRankAutSubgroup_eq_range_rankHom (Γ : Type*) (A : Γ → Type*)
    [LinearOrder Γ] [∀ γ, AddCommGroup (A γ)] [∀ γ, PartialOrder (A γ)] :
    admissibleOrderRankAutSubgroup Γ A = (OrderSkeletonAut.rankHom (Γ := Γ) (A := A)).range := by
  ext ξ
  rw [mem_admissibleOrderRankAutSubgroup_iff, isAdmissibleOrderRankAut_iff_exists_orderSkeletonAut]
  rfl

/-- The `+1` shift `shiftOneOrderIso` on `ℤ` is not admissible for `altRatRealFiber`. -/
theorem not_isAdmissibleRankAut_altRatRealFiber_shiftOneOrderIso :
    ¬ IsAdmissibleRankAut altRatRealFiber shiftOneOrderIso := by
  rw [isAdmissibleRankAut_iff_exists_skeletonAut]; exact not_exists_skeletonAut_rank_eq_shiftOne

/-- The `+1` shift `shiftOneOrderIso` on `ℤ` is not order-admissible for `altRatRealFiber`. -/
theorem not_isAdmissibleOrderRankAut_altRatRealFiber_shiftOneOrderIso :
    ¬ IsAdmissibleOrderRankAut altRatRealFiber shiftOneOrderIso := by
  rw [isAdmissibleOrderRankAut_iff_exists_orderSkeletonAut]
  exact not_exists_orderSkeletonAut_rank_eq_shiftOne

end AdmissibleRankAutomorphisms

section BalancedAdmissibleAndSemidirect

universe u v

/-- For any balanced Hahn group `G`, `admissibleRankAutSubgroup Γ A = ⊤`. -/
theorem admissibleRankAutSubgroup_eq_top_of_isBalanced {Γ : Type v} {A : Γ → Type u}
    [LinearOrder Γ] [∀ γ, AddCommGroup (A γ)] {G : AddSubgroup (HahnProduct Γ A)}
    (hG : IsBalancedHahnGroup G) : admissibleRankAutSubgroup Γ A = ⊤ := by
  rw [isBalancedHahnGroup_iff] at hG; obtain ⟨_, B, _, hB⟩ := hG
  ext ξ; refine ⟨fun _ ↦ Subgroup.mem_top _, fun _ γ ↦ ?_⟩
  obtain ⟨e₁⟩ := hB γ; obtain ⟨e₂⟩ := hB (ξ γ); exact ⟨e₁.trans e₂.symm⟩

/-- Every rank automorphism is admissible for a constant component family `fun _ ↦ B`. -/
theorem admissibleRankAutSubgroup_const_eq_top (Γ : Type v) (B : Type u) [LinearOrder Γ]
    [AddCommGroup B] : admissibleRankAutSubgroup Γ (fun _ ↦ B) = ⊤ :=
  admissibleRankAutSubgroup_eq_top_of_isBalanced
    (isBalancedHahnGroup_const (isHahnGroup_hahnSumSubgroup (Γ := Γ) (A := fun _ ↦ B)))

/-- A Hahn group `G ≤ HahnProduct Γ A` is *order-balanced* if all components `A γ` are
order-isomorphic to a single ordered abelian group `B`. -/
def IsBalancedOrderedHahnGroup {Γ : Type v} {A : Γ → Type u} [PartialOrder Γ]
    [∀ γ, AddCommGroup (A γ)] [∀ γ, PartialOrder (A γ)]
    (G : AddSubgroup (HahnProduct Γ A)) : Prop :=
  IsHahnGroup G ∧
    ∃ B : Type u, ∃ (_ : AddCommGroup B) (_ : PartialOrder B), ∀ γ : Γ, Nonempty (A γ ≃+o B)

/-- Unfolding characterization of `IsBalancedOrderedHahnGroup`. -/
theorem isBalancedOrderedHahnGroup_iff {Γ : Type v} {A : Γ → Type u} [PartialOrder Γ]
    [∀ γ, AddCommGroup (A γ)] [∀ γ, PartialOrder (A γ)] (G : AddSubgroup (HahnProduct Γ A)) :
    IsBalancedOrderedHahnGroup G ↔ IsHahnGroup G ∧
      ∃ B : Type u, ∃ (_ : AddCommGroup B) (_ : PartialOrder B), ∀ γ : Γ, Nonempty (A γ ≃+o B) :=
  Iff.rfl

/-- Any Hahn group with constant partially ordered component family is order-balanced. -/
theorem isBalancedOrderedHahnGroup_const {Γ : Type v} {B : Type u} [PartialOrder Γ]
    [AddCommGroup B] [PartialOrder B] {G : AddSubgroup (HahnProduct Γ (fun _ ↦ B))}
    (hG : IsHahnGroup G) : IsBalancedOrderedHahnGroup G :=
  ⟨hG, B, inferInstance, inferInstance, fun _ ↦ ⟨OrderAddMonoidIso.refl B⟩⟩

/-- If all fibers `A γ` are order-isomorphic to `B`, every rank automorphism is
order-admissible. -/
theorem admissibleOrderRankAutSubgroup_eq_top_of_balanced {Γ : Type v} {A : Γ → Type u}
    [LinearOrder Γ] [∀ γ, AddCommGroup (A γ)] [∀ γ, PartialOrder (A γ)]
    (B : Type u) [AddCommGroup B] [PartialOrder B] (hB : ∀ γ : Γ, Nonempty (A γ ≃+o B)) :
    admissibleOrderRankAutSubgroup Γ A = ⊤ := by
  ext ξ; refine ⟨fun _ ↦ Subgroup.mem_top _, fun _ γ ↦ ?_⟩
  obtain ⟨e₁⟩ := hB γ; obtain ⟨e₂⟩ := hB (ξ γ); exact ⟨e₁.trans e₂.symm⟩

/-- For any order-balanced Hahn group `G`, `admissibleOrderRankAutSubgroup Γ A = ⊤`. -/
theorem admissibleOrderRankAutSubgroup_eq_top_of_isBalancedOrdered {Γ : Type v} {A : Γ → Type u}
    [LinearOrder Γ] [∀ γ, AddCommGroup (A γ)] [∀ γ, PartialOrder (A γ)]
    {G : AddSubgroup (HahnProduct Γ A)} (hG : IsBalancedOrderedHahnGroup G) :
    admissibleOrderRankAutSubgroup Γ A = ⊤ := by
  obtain ⟨_, B, _, _, hB⟩ := hG; exact admissibleOrderRankAutSubgroup_eq_top_of_balanced B hB

/-- Every rank automorphism is order-admissible for a constant ordered component family. -/
theorem admissibleOrderRankAutSubgroup_const_eq_top (Γ : Type v) (B : Type u) [LinearOrder Γ]
    [AddCommGroup B] [PartialOrder B] : admissibleOrderRankAutSubgroup Γ (fun _ ↦ B) = ⊤ :=
  admissibleOrderRankAutSubgroup_eq_top_of_balanced B fun _ ↦ ⟨OrderAddMonoidIso.refl B⟩

/-- Normal subgroup of skeleton automorphisms acting trivially on the rank `Γ`. -/
def skeletonAutRankId (Γ : Type*) (A : Γ → Type*) [LinearOrder Γ] [∀ γ, AddCommGroup (A γ)] :
    Subgroup (SkeletonAut Γ A) :=
  SkeletonAut.rankHom.ker

/-- Definitional characterization of `skeletonAutRankId`. -/
theorem skeletonAutRankId_def (Γ : Type*) (A : Γ → Type*) [LinearOrder Γ]
    [∀ γ, AddCommGroup (A γ)] : skeletonAutRankId Γ A = SkeletonAut.rankHom.ker := by rfl

/-- Membership characterization for `skeletonAutRankId`. -/
@[simp, grind =]
theorem mem_skeletonAutRankId_iff {Γ : Type*} {A : Γ → Type*} [LinearOrder Γ]
    [∀ γ, AddCommGroup (A γ)] {τ : SkeletonAut Γ A} :
    τ ∈ skeletonAutRankId Γ A ↔ τ.rank = OrderIso.refl Γ := by rfl

/-- `skeletonAutRankId Γ A` is a normal subgroup of `SkeletonAut Γ A`. -/
instance skeletonAutRankId_normal (Γ : Type*) (A : Γ → Type*) [LinearOrder Γ]
    [∀ γ, AddCommGroup (A γ)] : (skeletonAutRankId Γ A).Normal :=
  SkeletonAut.rankHom.normal_ker

/-- Isomorphism `skeletonAutRankId Γ A ≃* ∀ γ : Γ, Multiplicative (AddAut (A γ))`. -/
def skeletonAutRankIdMulEquivPi (Γ : Type*) (A : Γ → Type*) [LinearOrder Γ]
    [∀ γ, AddCommGroup (A γ)] :
    skeletonAutRankId Γ A ≃* (∀ γ : Γ, Multiplicative (AddAut (A γ))) :=
  MulEquiv.symm
    { toFun := fun f ↦ ⟨{ rank := OrderIso.refl Γ, comp := fun γ ↦ (f γ).toAdd }, rfl⟩
      invFun := fun τ γ ↦ Multiplicative.ofAdd
        ((τ.1.comp γ).trans (fiberCast A (DFunLike.congr_fun (mem_skeletonAutRankId_iff.mp τ.2) γ)))
      left_inv := fun _ ↦ funext fun _ ↦ Multiplicative.toAdd.injective (AddEquiv.ext fun _ ↦ rfl)
      right_inv := fun τ ↦ Subtype.ext <| SkeletonIso.ext
        (mem_skeletonAutRankId_iff.mp τ.2).symm fun _ _ ↦ rfl
      map_mul' := fun _ _ ↦ Subtype.ext <| SkeletonIso.ext rfl fun _ _ ↦ rfl }

/-- Evaluation of `skeletonAutRankIdMulEquivPi`. -/
@[simp]
theorem skeletonAutRankIdMulEquivPi_apply {Γ : Type*} {A : Γ → Type*} [LinearOrder Γ]
    [∀ γ, AddCommGroup (A γ)] (τ : skeletonAutRankId Γ A) (γ : Γ) (a : A γ) :
    (skeletonAutRankIdMulEquivPi Γ A τ γ).toAdd a =
      fiberCast A (DFunLike.congr_fun (mem_skeletonAutRankId_iff.mp τ.2) γ) (τ.1.comp γ a) := by
  rfl

/-- Inverse of `skeletonAutRankIdMulEquivPi` has rank `OrderIso.refl Γ`. -/
@[simp]
theorem skeletonAutRankIdMulEquivPi_symm_rank {Γ : Type*} {A : Γ → Type*} [LinearOrder Γ]
    [∀ γ, AddCommGroup (A γ)] (f : ∀ γ : Γ, Multiplicative (AddAut (A γ))) :
    ((skeletonAutRankIdMulEquivPi Γ A).symm f).1.rank = OrderIso.refl Γ := by rfl

/-- Inverse of `skeletonAutRankIdMulEquivPi` acts on component `γ` as `(f γ).toAdd` up to rank
identity cast. -/
theorem skeletonAutRankIdMulEquivPi_symm_comp {Γ : Type*} {A : Γ → Type*} [LinearOrder Γ]
    [∀ γ, AddCommGroup (A γ)] (f : ∀ γ : Γ, Multiplicative (AddAut (A γ))) (γ : Γ) (a : A γ) :
    fiberCast A (DFunLike.congr_fun (skeletonAutRankIdMulEquivPi_symm_rank f) γ)
      (((skeletonAutRankIdMulEquivPi Γ A).symm f).1.comp γ a) = (f γ).toAdd a := by rfl

/-- Canonical splitting homomorphism `(Γ ≃o Γ) →* SkeletonAut Γ (fun _ ↦ B)`. -/
def balancedConstSkeletonSection (Γ B : Type*) [LinearOrder Γ] [AddCommGroup B] :
    (Γ ≃o Γ) →* SkeletonAut Γ (fun _ ↦ B) where
  toFun ξ := { rank := ξ, comp := fun _ ↦ AddEquiv.refl B }
  map_one' := rfl
  map_mul' _ _ := SkeletonIso.ext rfl fun _ _ ↦ rfl

@[simp]
theorem balancedConstSkeletonSection_rank {Γ B : Type*} [LinearOrder Γ] [AddCommGroup B]
    (ξ : Γ ≃o Γ) : (balancedConstSkeletonSection Γ B ξ).rank = ξ := by rfl

@[simp]
theorem balancedConstSkeletonSection_comp {Γ B : Type*} [LinearOrder Γ] [AddCommGroup B]
    (ξ : Γ ≃o Γ) (γ : Γ) (b : B) : (balancedConstSkeletonSection Γ B ξ).comp γ b = b := by rfl

/-- Left conjugation action of `Γ ≃o Γ` on `∀ _ : Γ, Multiplicative (AddAut B)` via
`(ξ • f) γ = f (ξ⁻¹ γ)`. -/
def balancedConstSkeletonConjAction (Γ B : Type*) [LinearOrder Γ] [AddCommGroup B] :
    (Γ ≃o Γ) →* MulAut (∀ _ : Γ, Multiplicative (AddAut B)) where
  toFun ξ :=
    { toFun := fun f γ ↦ f (ξ.symm γ)
      invFun := fun f γ ↦ f (ξ γ)
      left_inv := fun _ ↦ funext fun _ ↦ by simp
      right_inv := fun _ ↦ funext fun _ ↦ by simp
      map_mul' := fun _ _ ↦ rfl }
  map_one' := MulEquiv.ext fun _ ↦ rfl
  map_mul' _ _ := MulEquiv.ext fun _ ↦ rfl

@[simp]
theorem balancedConstSkeletonConjAction_apply {Γ B : Type*} [LinearOrder Γ] [AddCommGroup B]
    (ξ : Γ ≃o Γ) (f : ∀ _ : Γ, Multiplicative (AddAut B)) (γ : Γ) :
    balancedConstSkeletonConjAction Γ B ξ f γ = f (ξ.symm γ) := by rfl

/-- Exact semidirect product decomposition
`SkeletonAut Γ (fun _ ↦ B) ≃* (∀ _ : Γ, Multiplicative (AddAut B)) ⋊ (Γ ≃o Γ)`. -/
def skeletonAutMulEquivBalancedSemidirect (Γ B : Type*) [LinearOrder Γ] [AddCommGroup B] :
    SkeletonAut Γ (fun _ ↦ B) ≃*
      ((∀ _ : Γ, Multiplicative (AddAut B)) ⋊[balancedConstSkeletonConjAction Γ B] (Γ ≃o Γ)) where
  toFun τ := ⟨fun γ ↦ Multiplicative.ofAdd (τ.comp (τ.rank.symm γ)), τ.rank⟩
  invFun p := { rank := p.right, comp := fun γ ↦ (p.left (p.right γ)).toAdd }
  left_inv _ := SkeletonIso.ext rfl fun _ _ ↦ by simp
  right_inv _ := SemidirectProduct.ext (funext fun _ ↦ by simp) rfl
  map_mul' τ₁ τ₂ := by
    refine SemidirectProduct.ext (funext fun γ ↦ ?_) rfl
    apply Multiplicative.toAdd.injective; ext a
    change (τ₁ * τ₂).comp ((τ₁ * τ₂).rank.symm γ) a =
      (τ₁.comp (τ₁.rank.symm γ)) (τ₂.comp (τ₂.rank.symm (τ₁.rank.symm γ)) a)
    simp only [SkeletonAut.mul_comp, SkeletonAut.mul_rank, OrderIso.symm_trans_apply,
      OrderIso.apply_symm_apply]

@[simp]
theorem skeletonAutMulEquivBalancedSemidirect_apply_left {Γ B : Type*} [LinearOrder Γ]
    [AddCommGroup B] (τ : SkeletonAut Γ (fun _ ↦ B)) (γ : Γ) :
    (skeletonAutMulEquivBalancedSemidirect Γ B τ).left γ =
      Multiplicative.ofAdd (τ.comp (τ.rank.symm γ)) := by rfl

@[simp]
theorem skeletonAutMulEquivBalancedSemidirect_apply_right {Γ B : Type*} [LinearOrder Γ]
    [AddCommGroup B] (τ : SkeletonAut Γ (fun _ ↦ B)) :
    (skeletonAutMulEquivBalancedSemidirect Γ B τ).right = τ.rank := by rfl

@[simp]
theorem skeletonAutMulEquivBalancedSemidirect_symm_rank {Γ B : Type*} [LinearOrder Γ]
    [AddCommGroup B]
    (p : (∀ _ : Γ, Multiplicative (AddAut B)) ⋊[balancedConstSkeletonConjAction Γ B] (Γ ≃o Γ)) :
    ((skeletonAutMulEquivBalancedSemidirect Γ B).symm p).rank = p.right := by rfl

@[simp]
theorem skeletonAutMulEquivBalancedSemidirect_symm_comp {Γ B : Type*} [LinearOrder Γ]
    [AddCommGroup B]
    (p : (∀ _ : Γ, Multiplicative (AddAut B)) ⋊[balancedConstSkeletonConjAction Γ B] (Γ ≃o Γ))
    (γ : Γ) (b : B) :
    ((skeletonAutMulEquivBalancedSemidirect Γ B).symm p).comp γ b =
      (p.left (p.right γ)).toAdd b := by rfl

@[simp]
theorem skeletonAutMulEquivBalancedSemidirect_symm_inr {Γ B : Type*} [LinearOrder Γ]
    [AddCommGroup B] (ξ : Γ ≃o Γ) :
    (skeletonAutMulEquivBalancedSemidirect Γ B).symm (SemidirectProduct.inr ξ) =
      balancedConstSkeletonSection Γ B ξ := by
  exact SkeletonIso.ext rfl fun _ _ ↦ rfl

@[simp]
theorem skeletonAutMulEquivBalancedSemidirect_symm_inl {Γ B : Type*} [LinearOrder Γ]
    [AddCommGroup B] (f : ∀ _ : Γ, Multiplicative (AddAut B)) :
    (skeletonAutMulEquivBalancedSemidirect Γ B).symm (SemidirectProduct.inl f) =
      ((skeletonAutRankIdMulEquivPi Γ (fun _ ↦ B)).symm f).1 := by
  exact SkeletonIso.ext rfl fun _ _ ↦ rfl

private lemma fiberCast_const {Γ B : Type*} [AddCommGroup B] {γ₁ γ₂ : Γ} (h : γ₁ = γ₂) (b : B) :
    fiberCast (fun _ : Γ ↦ B) h b = b := by cases h; rfl

private def skeletonAutMulEquivConst {Γ B : Type*} {A : Γ → Type*} [LinearOrder Γ]
    [∀ γ, AddCommGroup (A γ)] [AddCommGroup B] (e : ∀ γ : Γ, A γ ≃+ B) :
    SkeletonAut Γ A ≃* SkeletonAut Γ (fun _ ↦ B) where
  toFun τ :=
    { rank := τ.rank, comp := fun γ ↦ (e γ).symm.trans ((τ.comp γ).trans (e (τ.rank γ))) }
  invFun σ :=
    { rank := σ.rank, comp := fun γ ↦ (e γ).trans ((σ.comp γ).trans (e (σ.rank γ)).symm) }
  left_inv _ := SkeletonIso.ext rfl fun _ _ ↦ by simp
  right_inv _ := SkeletonIso.ext rfl fun _ _ ↦ by simp
  map_mul' τ₁ τ₂ := SkeletonIso.ext rfl fun γ b ↦ by
    change (e ((τ₁ * τ₂).rank γ)) (((τ₁ * τ₂).comp γ) ((e γ).symm b)) =
      fiberCast (fun _ ↦ B) _ _
    rw [fiberCast_const]; simp; rfl

/-- Exact semidirect product decomposition of `SkeletonAut Γ A` given fiber isomorphisms
`e : ∀ γ : Γ, A γ ≃+ B`. -/
def skeletonAutMulEquivBalancedSemidirectOfEquiv {Γ B : Type*} {A : Γ → Type*}
    [LinearOrder Γ] [∀ γ, AddCommGroup (A γ)] [AddCommGroup B] (e : ∀ γ : Γ, A γ ≃+ B) :
    SkeletonAut Γ A ≃*
      ((∀ _ : Γ, Multiplicative (AddAut B)) ⋊[balancedConstSkeletonConjAction Γ B] (Γ ≃o Γ)) :=
  (skeletonAutMulEquivConst e).trans (skeletonAutMulEquivBalancedSemidirect Γ B)

@[simp]
theorem skeletonAutMulEquivBalancedSemidirectOfEquiv_apply_right {Γ B : Type*} {A : Γ → Type*}
    [LinearOrder Γ] [∀ γ, AddCommGroup (A γ)] [AddCommGroup B] (e : ∀ γ : Γ, A γ ≃+ B)
    (τ : SkeletonAut Γ A) :
    (skeletonAutMulEquivBalancedSemidirectOfEquiv e τ).right = τ.rank := by rfl

/-- For any balanced Hahn group `G`, `SkeletonAut Γ A` decomposes as a semidirect product
`(∀ _ : Γ, Multiplicative (AddAut B)) ⋊ (Γ ≃o Γ)`. -/
theorem exists_skeletonAutMulEquivBalancedSemidirect_of_isBalanced {Γ : Type v} {A : Γ → Type u}
    [LinearOrder Γ] [∀ γ, AddCommGroup (A γ)] {G : AddSubgroup (HahnProduct Γ A)}
    (hG : IsBalancedHahnGroup G) :
    ∃ B : Type u, ∃ _ : AddCommGroup B,
      Nonempty (SkeletonAut Γ A ≃*
        ((∀ _ : Γ, Multiplicative (AddAut B)) ⋊[balancedConstSkeletonConjAction Γ B]
          (Γ ≃o Γ))) := by
  rw [isBalancedHahnGroup_iff] at hG; obtain ⟨_, B, hB_inst, hB⟩ := hG
  exact ⟨B, hB_inst, ⟨skeletonAutMulEquivBalancedSemidirectOfEquiv fun γ ↦ Classical.choice (hB γ)⟩⟩

/-- Canonical splitting homomorphism `(Γ ≃o Γ) →* OrderSkeletonAut Γ (fun _ ↦ B)`. -/
def balancedConstOrderSkeletonSection (Γ B : Type*) [LinearOrder Γ] [AddCommGroup B]
    [PartialOrder B] : (Γ ≃o Γ) →* OrderSkeletonAut Γ (fun _ ↦ B) where
  toFun ξ := { rank := ξ, comp := fun _ ↦ OrderAddMonoidIso.refl B }
  map_one' := rfl
  map_mul' _ _ := OrderSkeletonIso.ext rfl fun _ _ ↦ rfl

@[simp]
theorem balancedConstOrderSkeletonSection_rank {Γ B : Type*} [LinearOrder Γ] [AddCommGroup B]
    [PartialOrder B] (ξ : Γ ≃o Γ) : (balancedConstOrderSkeletonSection Γ B ξ).rank = ξ := by rfl

@[simp]
theorem balancedConstOrderSkeletonSection_comp {Γ B : Type*} [LinearOrder Γ] [AddCommGroup B]
    [PartialOrder B] (ξ : Γ ≃o Γ) (γ : Γ) (b : B) :
    (balancedConstOrderSkeletonSection Γ B ξ).comp γ b = b := by rfl

/-- Left conjugation action of `Γ ≃o Γ` on `∀ _ : Γ, (B ≃+o B)` via
`(ξ • f) γ = f (ξ⁻¹ γ)`. -/
def balancedConstOrderSkeletonConjAction (Γ B : Type*) [LinearOrder Γ] [AddCommGroup B]
    [PartialOrder B] : (Γ ≃o Γ) →* MulAut (∀ _ : Γ, (B ≃+o B)) where
  toFun ξ :=
    { toFun := fun f γ ↦ f (ξ.symm γ)
      invFun := fun f γ ↦ f (ξ γ)
      left_inv := fun _ ↦ funext fun _ ↦ by simp
      right_inv := fun _ ↦ funext fun _ ↦ by simp
      map_mul' := fun _ _ ↦ rfl }
  map_one' := MulEquiv.ext fun _ ↦ rfl
  map_mul' _ _ := MulEquiv.ext fun _ ↦ rfl

@[simp]
theorem balancedConstOrderSkeletonConjAction_apply {Γ B : Type*} [LinearOrder Γ] [AddCommGroup B]
    [PartialOrder B] (ξ : Γ ≃o Γ) (f : ∀ _ : Γ, (B ≃+o B)) (γ : Γ) :
    balancedConstOrderSkeletonConjAction Γ B ξ f γ = f (ξ.symm γ) := by rfl

/-- Exact ordered semidirect product decomposition
`OrderSkeletonAut Γ (fun _ ↦ B) ≃* (∀ _ : Γ, (B ≃+o B)) ⋊ (Γ ≃o Γ)`. -/
def orderSkeletonAutMulEquivBalancedSemidirect (Γ B : Type*) [LinearOrder Γ] [AddCommGroup B]
    [PartialOrder B] : OrderSkeletonAut Γ (fun _ ↦ B) ≃*
      ((∀ _ : Γ, (B ≃+o B)) ⋊[balancedConstOrderSkeletonConjAction Γ B] (Γ ≃o Γ)) where
  toFun τ := ⟨fun γ ↦ τ.comp (τ.rank.symm γ), τ.rank⟩
  invFun p := { rank := p.right, comp := fun γ ↦ p.left (p.right γ) }
  left_inv _ := OrderSkeletonIso.ext rfl fun _ _ ↦ by simp
  right_inv _ := SemidirectProduct.ext (funext fun _ ↦ by simp) rfl
  map_mul' τ₁ τ₂ := by
    refine SemidirectProduct.ext (funext fun γ ↦ ?_) rfl; ext b
    change (τ₁ * τ₂).comp ((τ₁ * τ₂).rank.symm γ) b =
      (τ₁.comp (τ₁.rank.symm γ)) (τ₂.comp (τ₂.rank.symm (τ₁.rank.symm γ)) b)
    simp only [OrderSkeletonAut.mul_comp, OrderSkeletonAut.mul_rank, OrderIso.symm_trans_apply,
      OrderIso.apply_symm_apply]

@[simp]
theorem orderSkeletonAutMulEquivBalancedSemidirect_apply_left {Γ B : Type*} [LinearOrder Γ]
    [AddCommGroup B] [PartialOrder B] (τ : OrderSkeletonAut Γ (fun _ ↦ B)) (γ : Γ) :
    (orderSkeletonAutMulEquivBalancedSemidirect Γ B τ).left γ = τ.comp (τ.rank.symm γ) := by rfl

@[simp]
theorem orderSkeletonAutMulEquivBalancedSemidirect_apply_right {Γ B : Type*} [LinearOrder Γ]
    [AddCommGroup B] [PartialOrder B] (τ : OrderSkeletonAut Γ (fun _ ↦ B)) :
    (orderSkeletonAutMulEquivBalancedSemidirect Γ B τ).right = τ.rank := by rfl

@[simp]
theorem orderSkeletonAutMulEquivBalancedSemidirect_symm_rank {Γ B : Type*} [LinearOrder Γ]
    [AddCommGroup B] [PartialOrder B]
    (p : (∀ _ : Γ, (B ≃+o B)) ⋊[balancedConstOrderSkeletonConjAction Γ B] (Γ ≃o Γ)) :
    ((orderSkeletonAutMulEquivBalancedSemidirect Γ B).symm p).rank = p.right := by rfl

@[simp]
theorem orderSkeletonAutMulEquivBalancedSemidirect_symm_comp {Γ B : Type*} [LinearOrder Γ]
    [AddCommGroup B] [PartialOrder B]
    (p : (∀ _ : Γ, (B ≃+o B)) ⋊[balancedConstOrderSkeletonConjAction Γ B] (Γ ≃o Γ))
    (γ : Γ) (b : B) :
    ((orderSkeletonAutMulEquivBalancedSemidirect Γ B).symm p).comp γ b =
      p.left (p.right γ) b := by rfl

@[simp]
theorem orderSkeletonAutMulEquivBalancedSemidirect_symm_inr {Γ B : Type*} [LinearOrder Γ]
    [AddCommGroup B] [PartialOrder B] (ξ : Γ ≃o Γ) :
    (orderSkeletonAutMulEquivBalancedSemidirect Γ B).symm (SemidirectProduct.inr ξ) =
      balancedConstOrderSkeletonSection Γ B ξ := by
  exact OrderSkeletonIso.ext rfl fun _ _ ↦ rfl

private lemma orderFiberCast_const {Γ B : Type*} [AddCommGroup B] [PartialOrder B]
    {γ₁ γ₂ : Γ} (h : γ₁ = γ₂) (b : B) : orderFiberCast (fun _ : Γ ↦ B) h b = b := by
  cases h; rfl

private def orderSkeletonAutMulEquivConst {Γ B : Type*} {A : Γ → Type*} [LinearOrder Γ]
    [∀ γ, AddCommGroup (A γ)] [∀ γ, PartialOrder (A γ)] [AddCommGroup B] [PartialOrder B]
    (e : ∀ γ : Γ, A γ ≃+o B) :
    OrderSkeletonAut Γ A ≃* OrderSkeletonAut Γ (fun _ ↦ B) where
  toFun τ :=
    { rank := τ.rank, comp := fun γ ↦ (e γ).symm.trans ((τ.comp γ).trans (e (τ.rank γ))) }
  invFun σ :=
    { rank := σ.rank, comp := fun γ ↦ (e γ).trans ((σ.comp γ).trans (e (σ.rank γ)).symm) }
  left_inv _ := OrderSkeletonIso.ext rfl fun _ _ ↦ by simp
  right_inv _ := OrderSkeletonIso.ext rfl fun _ _ ↦ by simp
  map_mul' τ₁ τ₂ := OrderSkeletonIso.ext rfl fun γ b ↦ by
    change (e ((τ₁ * τ₂).rank γ)) (((τ₁ * τ₂).comp γ) ((e γ).symm b)) =
      orderFiberCast (fun _ ↦ B) _ _
    rw [orderFiberCast_const]; simp; rfl

/-- Exact ordered semidirect product decomposition of `OrderSkeletonAut Γ A` given ordered
fiber isomorphisms `e : ∀ γ : Γ, A γ ≃+o B`. -/
def orderSkeletonAutMulEquivBalancedSemidirectOfEquiv {Γ B : Type*} {A : Γ → Type*}
    [LinearOrder Γ] [∀ γ, AddCommGroup (A γ)] [∀ γ, PartialOrder (A γ)]
    [AddCommGroup B] [PartialOrder B] (e : ∀ γ : Γ, A γ ≃+o B) :
    OrderSkeletonAut Γ A ≃*
      ((∀ _ : Γ, (B ≃+o B)) ⋊[balancedConstOrderSkeletonConjAction Γ B] (Γ ≃o Γ)) :=
  (orderSkeletonAutMulEquivConst e).trans (orderSkeletonAutMulEquivBalancedSemidirect Γ B)

@[simp]
theorem orderSkeletonAutMulEquivBalancedSemidirectOfEquiv_apply_right {Γ B : Type*}
    {A : Γ → Type*} [LinearOrder Γ] [∀ γ, AddCommGroup (A γ)] [∀ γ, PartialOrder (A γ)]
    [AddCommGroup B] [PartialOrder B] (e : ∀ γ : Γ, A γ ≃+o B)
    (τ : OrderSkeletonAut Γ A) :
    (orderSkeletonAutMulEquivBalancedSemidirectOfEquiv e τ).right = τ.rank := by rfl

/-- For any order-balanced Hahn group `G`, `OrderSkeletonAut Γ A` decomposes as a semidirect
product `(∀ _ : Γ, (B ≃+o B)) ⋊ (Γ ≃o Γ)`. -/
theorem exists_orderSkeletonAutMulEquivBalancedSemidirect_of_isBalancedOrdered
    {Γ : Type v} {A : Γ → Type u} [LinearOrder Γ] [∀ γ, AddCommGroup (A γ)]
    [∀ γ, PartialOrder (A γ)] {G : AddSubgroup (HahnProduct Γ A)}
    (hG : IsBalancedOrderedHahnGroup G) :
    ∃ B : Type u, ∃ (_ : AddCommGroup B) (_ : PartialOrder B),
      Nonempty (OrderSkeletonAut Γ A ≃*
        ((∀ _ : Γ, (B ≃+o B)) ⋊[balancedConstOrderSkeletonConjAction Γ B] (Γ ≃o Γ))) := by
  obtain ⟨_, B, hB_add, hB_ord, hB⟩ := hG
  exact ⟨B, hB_add, hB_ord,
    ⟨orderSkeletonAutMulEquivBalancedSemidirectOfEquiv fun γ ↦ Classical.choice (hB γ)⟩⟩

private def ratDoubleOrderIso : ℚ ≃+o ℚ where
  toFun x := (2 : ℚ) * x
  invFun x := (2 : ℚ)⁻¹ * x
  left_inv x := by ring
  right_inv x := by ring
  map_add' x y := mul_add 2 x y
  map_le_map_iff' {x y} := mul_le_mul_iff_right₀ (by norm_num)

/-- Intended-domain non-vacuity witness on `∐ ℤ, ℚ`: `hahnSumSubgroup ℤ (fun _ ↦ ℚ)` is
balanced and order-balanced, all rank automorphisms are admissible and order-admissible, all
three factors are nontrivial, and both semidirect product decompositions hold. -/
theorem intended_domain_admissible_balanced_skeleton_witness :
    let G := hahnSumSubgroup ℤ (fun _ : ℤ ↦ ℚ)
    IsBalancedHahnGroup G ∧ IsBalancedOrderedHahnGroup G ∧
      admissibleRankAutSubgroup ℤ (fun _ : ℤ ↦ ℚ) = ⊤ ∧
      admissibleOrderRankAutSubgroup ℤ (fun _ : ℤ ↦ ℚ) = ⊤ ∧
      Nontrivial (∀ _ : ℤ, AddAut ℚ) ∧ Nontrivial (∀ _ : ℤ, (ℚ ≃+o ℚ)) ∧
      Nontrivial (ℤ ≃o ℤ) ∧
      Nonempty (SkeletonAut ℤ (fun _ : ℤ ↦ ℚ) ≃*
        ((∀ _ : ℤ, Multiplicative (AddAut ℚ)) ⋊[balancedConstSkeletonConjAction ℤ ℚ]
          (ℤ ≃o ℤ))) ∧
      Nonempty (OrderSkeletonAut ℤ (fun _ : ℤ ↦ ℚ) ≃*
        ((∀ _ : ℤ, (ℚ ≃+o ℚ)) ⋊[balancedConstOrderSkeletonConjAction ℤ ℚ] (ℤ ≃o ℤ))) := by
  refine ⟨isBalancedHahnGroup_const isHahnGroup_hahnSumSubgroup,
    isBalancedOrderedHahnGroup_const isHahnGroup_hahnSumSubgroup,
    admissibleRankAutSubgroup_const_eq_top ℤ ℚ, admissibleOrderRankAutSubgroup_const_eq_top ℤ ℚ,
    ?_, ?_, ?_, ⟨skeletonAutMulEquivBalancedSemidirect ℤ ℚ⟩,
    ⟨orderSkeletonAutMulEquivBalancedSemidirect ℤ ℚ⟩⟩
  · refine ⟨⟨fun _ ↦ ratDoubleOrderIso.toAddEquiv, 0, fun h ↦ ?_⟩⟩
    have h1 : (ratDoubleOrderIso.toAddEquiv : ℚ → ℚ) 1 = 1 :=
      congrArg (fun f : ∀ _ : ℤ, AddAut ℚ ↦ (f 0 : ℚ → ℚ) 1) h
    change (2 : ℚ) * 1 = 1 at h1; norm_num at h1
  · refine ⟨⟨fun _ ↦ ratDoubleOrderIso, 1, fun h ↦ ?_⟩⟩
    have h1 : (ratDoubleOrderIso : ℚ → ℚ) 1 = 1 :=
      congrArg (fun f : ∀ _ : ℤ, (ℚ ≃+o ℚ) ↦ (f 0 : ℚ → ℚ) 1) h
    change (2 : ℚ) * 1 = 1 at h1; norm_num at h1
  · refine ⟨⟨shiftOneOrderIso, 1, fun h ↦ ?_⟩⟩
    have h0 : shiftOneOrderIso 0 = 0 := congrArg (fun ξ : ℤ ≃o ℤ ↦ ξ 0) h
    norm_num [shiftOneOrderIso_apply] at h0

end BalancedAdmissibleAndSemidirect

end Papers.arxiv_2302_06290
