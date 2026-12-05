module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thang Pham, Boqing Xue, "New-type
   Quasirandom Groups and Applications", arXiv:2308.01504, https://arxiv.org/abs/2308.01504,
   DOI: https://doi.org/10.1007/s00041-024-10118-7. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.RepresentationTheory.Irreducible

/-!
# Semidirect Product Structure and Type I / Type II Representations

This module develops the semidirect product and representation dichotomy foundations for
`arXiv:2308.01504`:

1. **Semidirect product finiteness, quotient, and trivial-complement structure**:
   scoped `Finite` and `Fintype` instances on $N \rtimes_\varphi H$, the cardinality identity
   $\lvert N \rtimes_\varphi H \rvert = \lvert N \rvert \cdot \lvert H \rvert$, normality of
   $\widetilde{N} = \mathrm{im}(\mathrm{inl})$ and the quotient isomorphism
   $(N \rtimes_\varphi H) / \widetilde{N} \simeq H$, and the canonical isomorphism
   $G \rtimes_1 \{1\} \simeq G$.
2. **Type I / Type II representation dichotomy**:
   `IsTypeI` (representations lifted from $H$ along `SemidirectProduct.rightHom`), `IsTypeII`
   (representations nontrivial on $N$ along `SemidirectProduct.inl`), their partition and
   equivalence invariance, and lifting of irreducibility and intertwining equivalences from $H$ to
   $N \rtimes_\varphi H$.

## Main declarations

* `Papers.arxiv_2308_01504.instFiniteSemidirectProduct`,
  `Papers.arxiv_2308_01504.instFintypeSemidirectProduct`,
  `Papers.arxiv_2308_01504.fintype_card_semidirectProduct`:
  scoped finiteness and cardinality of `N ⋊[φ] H`.
* `Papers.arxiv_2308_01504.instNormalRangeInl`,
  `Papers.arxiv_2308_01504.quotientRangeInlMulEquiv`:
  normality of `(SemidirectProduct.inl : N →* N ⋊[φ] H).range` and canonical isomorphism
  `(N ⋊[φ] H) ⧸ inl.range ≃* H`.
* `Papers.arxiv_2308_01504.mulEquivPUnit`: canonical isomorphism `G ⋊[1] PUnit ≃* G`.
* `Papers.arxiv_2308_01504.IsTypeI`, `Papers.arxiv_2308_01504.IsTypeII`,
  `Papers.arxiv_2308_01504.descendRep`, `Papers.arxiv_2308_01504.isTypeI_iff_inl_eq_one`,
  `Papers.arxiv_2308_01504.isTypeII_iff_not_isTypeI`,
  `Papers.arxiv_2308_01504.isTypeI_or_isTypeII`,
  `Papers.arxiv_2308_01504.isIrreducible_comp_rightHom_iff`,
  `Papers.arxiv_2308_01504.equivCompRightHomEquiv`:
  the Type I / Type II representation dichotomy on `N ⋊[φ] H`.

## Source correspondence

* Section 1.1 (`main.tex`, lines 225–263, Eq. (244)) and Section 2 (`main.tex`, lines 499–524):
  `fintype_card_semidirectProduct`, `quotientRangeInlMulEquiv`, `IsTypeI`, `IsTypeII`,
  `descendRep`, `isTypeI_iff_inl_eq_one`, `isIrreducible_comp_rightHom_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_01504

/-! ### 1. Semidirect product finiteness, cardinality, and quotient -/

section SemidirectBasics

/-- A semidirect product of finite groups is finite. -/
scoped instance instFiniteSemidirectProduct {N H : Type*} [Group N] [Group H] [Finite N]
    [Finite H] (φ : H →* MulAut N) : Finite (N ⋊[φ] H) :=
  Finite.of_equiv (N × H) SemidirectProduct.equivProd.symm

/-- A semidirect product of `Fintype` groups carries a canonical `Fintype` structure via the
Cartesian product equivalence. -/
scoped instance instFintypeSemidirectProduct {N H : Type*} [Group N] [Group H] [Fintype N]
    [Fintype H] (φ : H →* MulAut N) : Fintype (N ⋊[φ] H) :=
  Fintype.ofEquiv (N × H) SemidirectProduct.equivProd.symm

/-- The cardinality of `N ⋊[φ] H` is the product of the cardinalities of `N` and `H`. -/
theorem fintype_card_semidirectProduct {N H : Type*} [Group N] [Group H] [Fintype N] [Fintype H]
    (φ : H →* MulAut N) :
    Fintype.card (N ⋊[φ] H) = Fintype.card N * Fintype.card H := by
  rw [← Fintype.card_prod]
  exact Fintype.card_congr SemidirectProduct.equivProd

/-- The image of the left factor `N` under `SemidirectProduct.inl` is a normal subgroup of
`N ⋊[φ] H`. -/
scoped instance instNormalRangeInl {N H : Type*} [Group N] [Group H] (φ : H →* MulAut N) :
    (SemidirectProduct.inl : N →* N ⋊[φ] H).range.Normal := by
  rw [SemidirectProduct.range_inl_eq_ker_rightHom]
  infer_instance

/-- The quotient of `N ⋊[φ] H` by the normal subgroup `SemidirectProduct.inl.range` is canonically
isomorphic to `H`. -/
noncomputable def quotientRangeInlMulEquiv {N H : Type*} [Group N] [Group H]
    (φ : H →* MulAut N) :
    (N ⋊[φ] H) ⧸ (SemidirectProduct.inl : N →* N ⋊[φ] H).range ≃* H where
  toFun := QuotientGroup.lift (SemidirectProduct.inl : N →* N ⋊[φ] H).range
    SemidirectProduct.rightHom fun x hx ↦ by
      rwa [SemidirectProduct.range_inl_eq_ker_rightHom] at hx
  invFun h := QuotientGroup.mk (SemidirectProduct.inr h)
  left_inv q := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    change QuotientGroup.mk (SemidirectProduct.inr g.right) = QuotientGroup.mk g
    rw [QuotientGroup.eq, SemidirectProduct.range_inl_eq_ker_rightHom, MonoidHom.mem_ker]
    simp
  right_inv _ := rfl
  map_mul' := map_mul _

@[simp, grind =]
theorem quotientRangeInlMulEquiv_mk {N H : Type*} [Group N] [Group H]
    (φ : H →* MulAut N) (g : N ⋊[φ] H) :
    quotientRangeInlMulEquiv φ (QuotientGroup.mk g) = g.right := by
  rfl

@[simp, grind =]
theorem quotientRangeInlMulEquiv_symm {N H : Type*} [Group N] [Group H]
    (φ : H →* MulAut N) (h : H) :
    (quotientRangeInlMulEquiv φ).symm h = QuotientGroup.mk (SemidirectProduct.inr h) := by
  rfl

/-- Canonical multiplicative isomorphism between `G ⋊[1] PUnit` and `G`. -/
def mulEquivPUnit (G : Type*) [Group G] :
    G ⋊[(1 : PUnit →* MulAut G)] PUnit ≃* G where
  toFun g := g.left
  invFun x := ⟨x, PUnit.unit⟩
  left_inv g := by ext; rfl
  right_inv _ := rfl
  map_mul' _ _ := by simp

@[simp, grind =]
theorem mulEquivPUnit_apply {G : Type*} [Group G]
    (g : G ⋊[(1 : PUnit →* MulAut G)] PUnit) :
    mulEquivPUnit G g = g.left := by
  rfl

@[simp, grind =]
theorem mulEquivPUnit_symm_apply {G : Type*} [Group G] (x : G) :
    (mulEquivPUnit G).symm x = ⟨x, PUnit.unit⟩ := by
  rfl

end SemidirectBasics

/-! ### 2. Type I / Type II representation dichotomy -/

section TypeDichotomy

variable {k N H V V₁ V₂ : Type*} [Semiring k] [Group N] [Group H] {φ : H →* MulAut N}
  [AddCommMonoid V] [Module k V] [AddCommMonoid V₁] [Module k V₁]
  [AddCommMonoid V₂] [Module k V₂]

/-- Equivalence of representations preserves triviality of the action of a fixed group element. -/
theorem map_eq_one_iff_of_equiv {k' G' W₁ W₂ : Type*} [Semiring k'] [Monoid G']
    [AddCommMonoid W₁] [Module k' W₁] [AddCommMonoid W₂] [Module k' W₂]
    {ρ₁ : Representation k' G' W₁} {ρ₂ : Representation k' G' W₂}
    (e : ρ₁.Equiv ρ₂) (g : G') :
    ρ₁ g = 1 ↔ ρ₂ g = 1 := by
  constructor
  · intro h1
    ext w
    have hw := LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' g) (e.symm w)
    simp only [LinearMap.comp_apply, Representation.IntertwiningMap.coe_toLinearMap,
      Representation.Equiv.coe_toIntertwiningMap, e.apply_symm_apply] at hw
    have h1w : ρ₁ g (e.symm w) = e.symm w := by rw [h1]; rfl
    rw [h1w, e.apply_symm_apply] at hw
    exact hw.symm
  · intro h2
    ext v
    have hv := LinearMap.congr_fun (e.symm.toIntertwiningMap.isIntertwining' g) (e v)
    simp only [LinearMap.comp_apply, Representation.IntertwiningMap.coe_toLinearMap,
      Representation.Equiv.coe_toIntertwiningMap, e.symm_apply_apply] at hv
    have h2v : ρ₂ g (e v) = e v := by rw [h2]; rfl
    rw [h2v, e.symm_apply_apply] at hv
    exact hv.symm

/-- A representation `ρ` of `N ⋊[φ] H` is of **Type I** if it is lifted from a representation of
`H` along `SemidirectProduct.rightHom`. -/
def IsTypeI (ρ : Representation k (N ⋊[φ] H) V) : Prop :=
  ∃ ρH : Representation k H V, ρ = ρH.comp SemidirectProduct.rightHom

/-- A representation `ρ` of `N ⋊[φ] H` is of **Type II** if its restriction to `N` along
`SemidirectProduct.inl` is nontrivial. -/
def IsTypeII (ρ : Representation k (N ⋊[φ] H) V) : Prop :=
  ∃ z : N, ρ (SemidirectProduct.inl z) ≠ 1

/-- Restriction of a representation of `N ⋊[φ] H` to `H` along the canonical section
`SemidirectProduct.inr`. -/
def descendRep (ρ : Representation k (N ⋊[φ] H) V) : Representation k H V :=
  ρ.comp SemidirectProduct.inr

theorem isTypeI_def (ρ : Representation k (N ⋊[φ] H) V) :
    IsTypeI ρ ↔ ∃ ρH : Representation k H V, ρ = ρH.comp SemidirectProduct.rightHom :=
  Iff.rfl

theorem isTypeII_def (ρ : Representation k (N ⋊[φ] H) V) :
    IsTypeII ρ ↔ ∃ z : N, ρ (SemidirectProduct.inl z) ≠ 1 :=
  Iff.rfl

theorem descendRep_def (ρ : Representation k (N ⋊[φ] H) V) :
    descendRep ρ = ρ.comp SemidirectProduct.inr := by
  rfl

@[simp, grind =]
theorem descendRep_apply (ρ : Representation k (N ⋊[φ] H) V) (h : H) :
    descendRep ρ h = ρ (SemidirectProduct.inr h) := by
  rfl

@[simp, grind .]
theorem isTypeI_comp_rightHom (ρH : Representation k H V) :
    IsTypeI (ρH.comp (SemidirectProduct.rightHom : N ⋊[φ] H →* H)) :=
  ⟨ρH, rfl⟩

/-- A representation of `N ⋊[φ] H` is of Type I if and only if it acts trivially on every element
of `N` embedded via `SemidirectProduct.inl`. -/
theorem isTypeI_iff_inl_eq_one {ρ : Representation k (N ⋊[φ] H) V} :
    IsTypeI ρ ↔ ∀ z : N, ρ (SemidirectProduct.inl z) = 1 := by
  constructor
  · rintro ⟨ρH, rfl⟩ z
    simp
  · intro hN
    refine ⟨descendRep ρ, ?_⟩
    ext g v
    conv_lhs => rw [← SemidirectProduct.inl_left_mul_inr_right g]
    rw [map_mul, mul_apply_eq_comp, hN g.left]
    rfl

/-- Every Type I representation `ρ` of `N ⋊[φ] H` is recovered by lifting `descendRep ρ` along
`SemidirectProduct.rightHom`. -/
theorem comp_rightHom_descendRep_of_isTypeI {ρ : Representation k (N ⋊[φ] H) V} (h : IsTypeI ρ) :
    (descendRep ρ).comp SemidirectProduct.rightHom = ρ := by
  have hN := isTypeI_iff_inl_eq_one.mp h
  ext g v
  conv_rhs => rw [← SemidirectProduct.inl_left_mul_inr_right g]
  rw [map_mul, mul_apply_eq_comp, hN g.left]
  rfl

/-- Every Type I representation `ρ` of `N ⋊[φ] H` factors through a unique representation of `H`
along `SemidirectProduct.rightHom`. -/
theorem existsUnique_comp_rightHom_of_isTypeI {ρ : Representation k (N ⋊[φ] H) V}
    (h : IsTypeI ρ) :
    ∃! ρH : Representation k H V, ρ = ρH.comp SemidirectProduct.rightHom := by
  refine ⟨descendRep ρ, (comp_rightHom_descendRep_of_isTypeI h).symm, fun ρH hEq ↦ ?_⟩
  ext x v
  have hx := congrArg (fun f : Representation k (N ⋊[φ] H) V ↦ f (SemidirectProduct.inr x) v)
    hEq
  exact hx.symm

@[simp, grind =]
theorem isTypeII_iff_not_isTypeI {ρ : Representation k (N ⋊[φ] H) V} :
    IsTypeII ρ ↔ ¬ IsTypeI ρ := by
  rw [isTypeI_iff_inl_eq_one, isTypeII_def]
  push Not
  rfl

/-- Every representation of `N ⋊[φ] H` is either of Type I or of Type II. -/
theorem isTypeI_or_isTypeII (ρ : Representation k (N ⋊[φ] H) V) :
    IsTypeI ρ ∨ IsTypeII ρ := by
  rw [isTypeII_iff_not_isTypeI]
  exact Classical.em _

/-- Being of Type I is invariant under equivalence of representations. -/
theorem isTypeI_iff_of_equiv {ρ₁ : Representation k (N ⋊[φ] H) V₁}
    {ρ₂ : Representation k (N ⋊[φ] H) V₂} (e : ρ₁.Equiv ρ₂) :
    IsTypeI ρ₁ ↔ IsTypeI ρ₂ := by
  simp only [isTypeI_iff_inl_eq_one]
  exact forall_congr' fun z ↦ map_eq_one_iff_of_equiv e (SemidirectProduct.inl z)

/-- Being of Type II is invariant under equivalence of representations. -/
theorem isTypeII_iff_of_equiv {ρ₁ : Representation k (N ⋊[φ] H) V₁}
    {ρ₂ : Representation k (N ⋊[φ] H) V₂} (e : ρ₁.Equiv ρ₂) :
    IsTypeII ρ₁ ↔ IsTypeII ρ₂ := by
  simp [isTypeI_iff_of_equiv e]

/-- Equivalence between intertwining equivalences of lifted Type I representations on `N ⋊[φ] H`
and intertwining equivalences of the underlying representations of `H`. -/
def equivCompRightHomEquiv (ρ₁ : Representation k H V₁) (ρ₂ : Representation k H V₂) :
    Representation.Equiv (ρ₁.comp (SemidirectProduct.rightHom : N ⋊[φ] H →* H))
      (ρ₂.comp SemidirectProduct.rightHom) ≃ ρ₁.Equiv ρ₂ where
  toFun e := Representation.Equiv.mk e.toLinearEquiv fun h ↦
    e.toIntertwiningMap.isIntertwining' (SemidirectProduct.inr h)
  invFun e := Representation.Equiv.mk e.toLinearEquiv fun g ↦ by
    simpa using e.toIntertwiningMap.isIntertwining' (SemidirectProduct.rightHom g)
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

@[simp, grind =]
theorem equivCompRightHomEquiv_apply (ρ₁ : Representation k H V₁) (ρ₂ : Representation k H V₂)
    (e : Representation.Equiv (ρ₁.comp (SemidirectProduct.rightHom : N ⋊[φ] H →* H))
      (ρ₂.comp SemidirectProduct.rightHom))
    (v : V₁) :
    equivCompRightHomEquiv ρ₁ ρ₂ e v = e v := by
  rfl

@[simp, grind =]
theorem equivCompRightHomEquiv_symm_apply (ρ₁ : Representation k H V₁)
    (ρ₂ : Representation k H V₂) (e : ρ₁.Equiv ρ₂) (v : V₁) :
    ((equivCompRightHomEquiv (φ := φ) ρ₁ ρ₂).symm e) v = e v := by
  rfl

@[scoped simp, scoped grind =]
theorem nonempty_equiv_comp_rightHom_iff (ρ₁ : Representation k H V₁)
    (ρ₂ : Representation k H V₂) :
    Nonempty (Representation.Equiv (ρ₁.comp (SemidirectProduct.rightHom : N ⋊[φ] H →* H))
      (ρ₂.comp SemidirectProduct.rightHom)) ↔ Nonempty (ρ₁.Equiv ρ₂) :=
  (equivCompRightHomEquiv ρ₁ ρ₂).nonempty_congr

@[scoped simp, scoped grind =]
theorem isEmpty_equiv_comp_rightHom_iff (ρ₁ : Representation k H V₁)
    (ρ₂ : Representation k H V₂) :
    IsEmpty (Representation.Equiv (ρ₁.comp (SemidirectProduct.rightHom : N ⋊[φ] H →* H))
      (ρ₂.comp SemidirectProduct.rightHom)) ↔ IsEmpty (ρ₁.Equiv ρ₂) :=
  (equivCompRightHomEquiv ρ₁ ρ₂).isEmpty_congr

end TypeDichotomy

section TypeDichotomyField

/-- A representation of `H` lifted to `N ⋊[φ] H` along `SemidirectProduct.rightHom` is irreducible
if and only if the original representation of `H` is irreducible. -/
theorem isIrreducible_comp_rightHom_iff {K' N H V : Type*} [Field K'] [Group N] [Group H]
    {φ : H →* MulAut N} [AddCommGroup V] [Module K' V]
    (ρH : Representation K' H V) :
    Representation.IsIrreducible
      (ρH.comp (SemidirectProduct.rightHom : N ⋊[φ] H →* H)) ↔ ρH.IsIrreducible := by
  let iso : Subrepresentation (ρH.comp (SemidirectProduct.rightHom : N ⋊[φ] H →* H)) ≃o
      Subrepresentation ρH :=
    { toFun := fun U ↦
        { toSubmodule := U.toSubmodule
          apply_mem_toSubmodule := fun h _ hv ↦
            U.apply_mem_toSubmodule (SemidirectProduct.inr h) hv }
      invFun := fun W ↦
        { toSubmodule := W.toSubmodule
          apply_mem_toSubmodule := fun g _ hv ↦ by
            simpa using W.apply_mem_toSubmodule g.right hv }
      left_inv := fun _ ↦ Subrepresentation.ext rfl
      right_inv := fun _ ↦ Subrepresentation.ext rfl
      map_rel_iff' := Iff.rfl }
  exact OrderIso.isSimpleOrder_iff iso

end TypeDichotomyField

end Papers.arxiv_2308_01504
