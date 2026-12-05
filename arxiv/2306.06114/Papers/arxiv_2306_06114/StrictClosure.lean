module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anatolij Dvurečenskij, Omid Zahiri,
   "Representation and Embedding of Pseudo MV-algebras with Square Roots II. Closures",
   arXiv:2306.06114, https://arxiv.org/abs/2306.06114. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.MVAlgebra.Completeness
public import PaperLib.Algebra.MVAlgebra.Hom
public import PaperLib.Algebra.Order.ArchimedeanLatticeGroup
public import PaperLib.Algebra.Order.LatticeGroup.Basic
public import PaperLib.Algebra.Order.LatticeGroup.Product
public import PaperLib.Algebra.Order.RepresentableLatticeGroup
public import PaperLib.Algebra.PseudoMVAlgebra.Basic
public import PaperLib.Algebra.PseudoMVAlgebra.Hom
public import PaperLib.Algebra.PseudoMVAlgebra.Representation.Equivalence
public import PaperLib.Algebra.PseudoMVAlgebra.Representation.UniversalGroup
public import PaperLib.Algebra.PseudoMVAlgebra.SquareRoot.Basic
public import PaperLib.Algebra.PseudoMVAlgebra.SquareRoot.Decomposition
public import PaperLib.Algebra.PseudoMVAlgebra.SquareRoot.Defs
public import PaperLib.Algebra.PseudoMVAlgebra.SquareRoot.UnitInterval
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2306_06114.RDGEmbedding

import Mathlib.Data.Finset.Lattice.Fold

/-!
# Strict Square Root Closures of Pseudo MV-Algebras and MV-Algebras

This module formalizes strict square root closures (`IsStrictSquareRootClosure`) for pseudo
MV-algebras, automatic preservation of strict square roots under homomorphisms, uniqueness up to
isomorphism, symmetry of algebras admitting a closure, idempotence and functorial embedding,
existence for every MV-algebra via the dyadic hull inside `LatticeDivisibleHull`, dyadic
Riesz-decomposition representations, the repaired unit-interval closure criterion, and
preservation under finite direct products.

## Main declarations

- `strictHalf`, `PseudoMVHom.map_strictSquareRoot`, `IsStrictSquareRootClosure`,
  `IsStrictSquareRootClosure.equiv`, `IsStrictSquareRootClosure.isSymmetricPseudoMV`: definition,
  automatic root preservation, uniqueness up to isomorphism, and symmetry.
- `strictSquareRootClosure_idempotent_equiv`, `strictSquareRootClosure_idempotent`,
  `strictSquareRootClosure_embed_of_injective`: idempotence and embedding preservation.
- `dyadicHullSubgroup`, `isTwoDivisible_dyadicHullSubgroup`, `dyadicClosureRoot`,
  `unitInterval_dyadicClosure_universal`, `isStrictSquareRootClosure_unitInterval_dyadicClosure`:
  dyadic hull construction and universe-polymorphic universal property on unit intervals.
- `mvStrictSquareRootClosure`, `mvStrictSquareRootClosureHom`, `mvStrictSquareRootClosureMVHom`,
  `mvStrictSquareRootClosureRoot`, `mvStrictSquareRootClosure_universal`,
  `isStrictSquareRootClosure_mvStrictSquareRootClosure`,
  `exists_strictSquareRootClosure_of_mvAlgebra`: closures of arbitrary MV-algebras.
- `strictSquareRootClosure_criterion_tfae`, `strictSquareRootClosure_pi_of_finite`,
  `strictSquareRootClosure_prod`: repaired criterion and finite-product closure.
- `exists_fin_sum_val_eq_of_le_nsmul`, `exists_dyadic_sum_of_mem_strictSquareRootClosure`,
  `exists_dyadic_sum_of_strictSquareRootClosure`,
  `univ_eq_iUnion_dyadic_sum_of_strictSquareRootClosure`: dyadic Riesz-decomposition representation.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2306.06114`):
- Definition `\label{div6}` (`main.tex:319-330`), Lemma `\label{div07}` (`main.tex:331-337`),
  Theorem `\label{div7}` (`main.tex:377-429`), Corollary `\label{co:RDP}` (`main.tex:433-436`), and
  Theorem `\label{th:crit}` (`main.tex:604-633`, repaired).

## Formalization Notes

Theorem `\label{th:crit}` (`main.tex:604-612`) states condition (i) as bare isomorphism
$N \cong \mathbf C(M)$; this is formalized in its repaired form requiring $(N, s, j_N)$ to be a
strict square root closure of $M$ via the inclusion embedding $j_N : M \hookrightarrow N$. See
`README.md#formalization-notes`.
-/

@[expose] public section

open PseudoMVAlgebra UnitIntervalPseudoMV

universe u v w

namespace Papers.arxiv_2306_06114

section StrictSquareRootClosureDefs

/-- Halving operation `x ↦ (r (x⁻))⁻` associated to a map `r : M → M` on a pseudo MV-algebra. -/
def strictHalf {M : Type*} [PseudoMVAlgebra M] (r : M → M) (x : M) : M :=
  pNegL (r (pNegL x))

/-- Unapplied definitional unfolding of `strictHalf`. -/
lemma strictHalf_def {M : Type*} [PseudoMVAlgebra M] (r : M → M) :
    strictHalf r = fun x : M ↦ pNegL (r (pNegL x)) := rfl

/-- Applied definitional unfolding of `strictHalf`. -/
@[simp, grind =]
lemma strictHalf_apply {M : Type*} [PseudoMVAlgebra M] (r : M → M) (x : M) :
    strictHalf r x = pNegL (r (pNegL x)) := rfl

/-- Any pseudo MV-algebra homomorphism between pseudo MV-algebras equipped with strict square roots
automatically preserves the strict square root. -/
theorem PseudoMVHom.map_strictSquareRoot {M N : Type*} [PseudoMVAlgebra M] [PseudoMVAlgebra N]
    {r : M → M} {s : N → N} (hr : IsStrictSquareRoot r) (hs : IsStrictSquareRoot s)
    (f : PseudoMVHom M N) (x : M) : f (r x) = s (f x) := by
  have h0 : f (r 0) = s 0 := by
    have hle1 : f (r 0) ≤ s 0 :=
      (hs.isWeakSquareRoot.le_apply_zero_iff (f (r 0))).mpr
        (by rw [← map_pMul f, hr.isWeakSquareRoot.pMul_apply_zero_self, map_zero])
    have hle2 : s 0 ≤ f (r 0) := by
      have hneg := (PseudoMVAlgebra.pNegL_le_pNegL_iff (f (r 0)) (s 0)).mpr hle1
      rwa [← hs.apply_zero_eq_pNegL, ← map_pNegL f, ← hr.apply_zero_eq_pNegL] at hneg
    exact le_antisymm hle1 hle2
  exact (hr.isSquareRoot.map_apply_eq_iff hs.isSquareRoot f).mpr h0 x

/-- Any pseudo MV-algebra homomorphism between algebras with strict square roots commutes with
`strictHalf`. -/
theorem PseudoMVHom.map_strictHalf {M N : Type*} [PseudoMVAlgebra M] [PseudoMVAlgebra N]
    {r : M → M} {s : N → N} (hr : IsStrictSquareRoot r) (hs : IsStrictSquareRoot s)
    (f : PseudoMVHom M N) (x : M) : f (strictHalf r x) = strictHalf s (f x) := by
  rw [strictHalf_apply, strictHalf_apply, map_pNegL, PseudoMVHom.map_strictSquareRoot hr hs f,
    map_pNegL]

/-- Any pseudo MV-algebra homomorphism between algebras with strict square roots commutes with
iterates of `strictHalf`. -/
theorem PseudoMVHom.map_strictHalf_iterate {M N : Type*} [PseudoMVAlgebra M] [PseudoMVAlgebra N]
    {r : M → M} {s : N → N} (hr : IsStrictSquareRoot r) (hs : IsStrictSquareRoot s)
    (f : PseudoMVHom M N) (n : ℕ) (x : M) :
    f ((strictHalf r)^[n] x) = (strictHalf s)^[n] (f x) := by
  induction n generalizing x with
  | zero => rfl
  | succ _ ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih,
      PseudoMVHom.map_strictHalf hr hs f]

/-- A triple `(C, r, i)` is a *strict square root closure* of a pseudo MV-algebra `M` if `r` is a
strict square root on `C`, `i : PseudoMVHom M C` is injective, and every injective homomorphism
`j : PseudoMVHom M N` into a pseudo MV-algebra `N` with strict square root `s` extends uniquely to
an injective homomorphism `α : PseudoMVHom C N` with `α.comp i = j` and `∀ x, α (r x) = s (α x)`. -/
def IsStrictSquareRootClosure {M C : Type u} [PseudoMVAlgebra M] [PseudoMVAlgebra C]
    (r : C → C) (i : PseudoMVHom M C) : Prop :=
  IsStrictSquareRoot r ∧ Function.Injective i ∧
    ∀ (N : Type u) [PseudoMVAlgebra N] (s : N → N), IsStrictSquareRoot s →
      ∀ (j : PseudoMVHom M N), Function.Injective j →
        ∃! α : PseudoMVHom C N, Function.Injective α ∧ α.comp i = j ∧
          ∀ x : C, α (r x) = s (α x)

/-- Definitional `@[simp, grind =]` characterization of `IsStrictSquareRootClosure`. -/
@[simp, grind =]
theorem isStrictSquareRootClosure_iff {M C : Type u} [PseudoMVAlgebra M] [PseudoMVAlgebra C]
    (r : C → C) (i : PseudoMVHom M C) :
    IsStrictSquareRootClosure r i ↔
      IsStrictSquareRoot r ∧ Function.Injective i ∧
        ∀ (N : Type u) [PseudoMVAlgebra N] (s : N → N), IsStrictSquareRoot s →
          ∀ (j : PseudoMVHom M N), Function.Injective j →
            ∃! α : PseudoMVHom C N, Function.Injective α ∧ α.comp i = j ∧
              ∀ x : C, α (r x) = s (α x) := Iff.rfl

section BasicProps

variable {M M₁ M₂ C C₁ C₂ : Type u} [PseudoMVAlgebra M] [PseudoMVAlgebra M₁] [PseudoMVAlgebra M₂]
  [PseudoMVAlgebra C] [PseudoMVAlgebra C₁] [PseudoMVAlgebra C₂]
  {r : C → C} {i : PseudoMVHom M C} {r₁ : C₁ → C₁} {i₁ : PseudoMVHom M C₁}
  {r₂ : C₂ → C₂} {i₂ : PseudoMVHom M C₂}

/-- Projection to the strict square root witness of a strict square root closure. -/
theorem IsStrictSquareRootClosure.isStrictSquareRoot (h : IsStrictSquareRootClosure r i) :
    IsStrictSquareRoot r := h.1

/-- Projection to injectivity of the embedding of a strict square root closure. -/
theorem IsStrictSquareRootClosure.injective (h : IsStrictSquareRootClosure r i) :
    Function.Injective i := h.2.1

/-- Universal extension property of a strict square root closure. -/
theorem IsStrictSquareRootClosure.existsUnique (h : IsStrictSquareRootClosure r i)
    {N : Type u} [PseudoMVAlgebra N] {s : N → N} (hs : IsStrictSquareRoot s)
    (j : PseudoMVHom M N) (hj : Function.Injective j) :
    ∃! α : PseudoMVHom C N, Function.Injective α ∧ α.comp i = j ∧
      ∀ x : C, α (r x) = s (α x) := h.2.2 N s hs j hj

/-- Any injective endomorphism of a strict square root closure commuting with the structural
embedding equals the identity. -/
theorem IsStrictSquareRootClosure.eq_id_of_comp_eq (h : IsStrictSquareRootClosure r i)
    {f : PseudoMVHom C C} (hf_inj : Function.Injective f) (hf_comp : f.comp i = i) :
    f = PseudoMVHom.id C := by
  have h1 := h.existsUnique h.isStrictSquareRoot i h.injective
  have hl := h1.choose_spec.2 f
    ⟨hf_inj, hf_comp, PseudoMVHom.map_strictSquareRoot h.isStrictSquareRoot h.isStrictSquareRoot f⟩
  have hr := h1.choose_spec.2 (PseudoMVHom.id C)
    ⟨Function.injective_id, PseudoMVHom.id_comp i, fun _ ↦ rfl⟩
  exact hl.trans hr.symm

/-- Transport of `IsStrictSquareRootClosure` along a codomain isomorphism `C₁ ≃ C₂`. -/
theorem IsStrictSquareRootClosure.of_equiv_right (h : IsStrictSquareRootClosure r₁ i₁)
    (e : PseudoMVEquiv C₁ C₂) (hr₂ : IsStrictSquareRoot r₂) :
    IsStrictSquareRootClosure r₂ (e.toPseudoMVHom.comp i₁) := by
  refine ⟨hr₂, e.injective.comp h.injective, fun N _ s hs j hj ↦ ?_⟩
  obtain ⟨α, ⟨hα_inj, hα_comp, _⟩, hα_uniq⟩ := h.existsUnique hs j hj
  refine ⟨α.comp e.symm.toPseudoMVHom, ⟨hα_inj.comp e.symm.injective,
    PseudoMVHom.ext fun x ↦ by simp [PseudoMVHom.comp_apply, ← hα_comp],
    PseudoMVHom.map_strictSquareRoot hr₂ hs (α.comp e.symm.toPseudoMVHom)⟩,
    fun β ⟨hβ_inj, hβ_comp, _⟩ ↦ ?_⟩
  have hcomp : β.comp e.toPseudoMVHom = α :=
    hα_uniq (β.comp e.toPseudoMVHom) ⟨hβ_inj.comp e.injective,
      by rw [PseudoMVHom.comp_assoc, hβ_comp],
      PseudoMVHom.map_strictSquareRoot h.isStrictSquareRoot hs (β.comp e.toPseudoMVHom)⟩
  exact PseudoMVHom.ext fun y ↦ by
    simpa [PseudoMVHom.comp_apply] using DFunLike.congr_fun hcomp (e.symm y)

/-- Transport of `IsStrictSquareRootClosure` along a domain isomorphism `M₁ ≃ M₂`. -/
theorem IsStrictSquareRootClosure.of_equiv_left (e : PseudoMVEquiv M₁ M₂)
    {j₂ : PseudoMVHom M₂ C} (h : IsStrictSquareRootClosure r j₂) :
    IsStrictSquareRootClosure r (j₂.comp e.toPseudoMVHom) := by
  refine ⟨h.isStrictSquareRoot, h.injective.comp e.injective, fun N _ s hs j hj ↦ ?_⟩
  obtain ⟨α, ⟨hα_inj, hα_comp, hα_r⟩, hα_uniq⟩ :=
    h.existsUnique hs (j.comp e.symm.toPseudoMVHom) (hj.comp e.symm.injective)
  refine ⟨α, ⟨hα_inj, PseudoMVHom.ext fun x ↦ by
    simpa [PseudoMVHom.comp_apply] using DFunLike.congr_fun hα_comp (e x), hα_r⟩,
    fun β ⟨hβ_inj, hβ_comp, hβ_r⟩ ↦ hα_uniq β ⟨hβ_inj, PseudoMVHom.ext fun y ↦ by
      simpa [PseudoMVHom.comp_apply] using DFunLike.congr_fun hβ_comp (e.symm y), hβ_r⟩⟩

/-- Canonical isomorphism between any two strict square root closures of the same pseudo
MV-algebra `M`. -/
noncomputable def IsStrictSquareRootClosure.equiv
    (h₁ : IsStrictSquareRootClosure r₁ i₁) (h₂ : IsStrictSquareRootClosure r₂ i₂) :
    PseudoMVEquiv C₁ C₂ := by
  have hα := h₁.existsUnique h₂.isStrictSquareRoot i₂ h₂.injective
  have hβ := h₂.existsUnique h₁.isStrictSquareRoot i₁ h₁.injective
  have hβα : hβ.choose.comp hα.choose = PseudoMVHom.id C₁ :=
    IsStrictSquareRootClosure.eq_id_of_comp_eq h₁ (hβ.choose_spec.1.1.comp hα.choose_spec.1.1)
      (by rw [PseudoMVHom.comp_assoc, hα.choose_spec.1.2.1, hβ.choose_spec.1.2.1])
  have hαβ : hα.choose.comp hβ.choose = PseudoMVHom.id C₂ :=
    IsStrictSquareRootClosure.eq_id_of_comp_eq h₂ (hα.choose_spec.1.1.comp hβ.choose_spec.1.1)
      (by rw [PseudoMVHom.comp_assoc, hβ.choose_spec.1.2.1, hα.choose_spec.1.2.1])
  exact
    { toFun := hα.choose
      invFun := hβ.choose
      left_inv := fun x ↦ DFunLike.congr_fun hβα x
      right_inv := fun y ↦ DFunLike.congr_fun hαβ y
      map_add' := map_add hα.choose
      map_pNegL' := map_pNegL hα.choose
      map_pNegR' := map_pNegR hα.choose }

/-- The canonical isomorphism between two strict square root closures commutes with the structural
embeddings. -/
theorem IsStrictSquareRootClosure.equiv_comp
    (h₁ : IsStrictSquareRootClosure r₁ i₁) (h₂ : IsStrictSquareRootClosure r₂ i₂) :
    (h₁.equiv h₂).toPseudoMVHom.comp i₁ = i₂ :=
  (h₁.existsUnique h₂.isStrictSquareRoot i₂ h₂.injective).choose_spec.1.2.1

/-- Pointwise commuting triangle for `IsStrictSquareRootClosure.equiv`. -/
@[simp, grind =]
theorem IsStrictSquareRootClosure.equiv_apply_comp
    (h₁ : IsStrictSquareRootClosure r₁ i₁) (h₂ : IsStrictSquareRootClosure r₂ i₂) (x : M) :
    h₁.equiv h₂ (i₁ x) = i₂ x :=
  DFunLike.congr_fun (h₁.equiv_comp h₂) x

/-- The canonical isomorphism between two strict square root closures intertwines their strict
square roots. -/
theorem IsStrictSquareRootClosure.equiv_map_root
    (h₁ : IsStrictSquareRootClosure r₁ i₁) (h₂ : IsStrictSquareRootClosure r₂ i₂) (x : C₁) :
    h₁.equiv h₂ (r₁ x) = r₂ (h₁.equiv h₂ x) :=
  PseudoMVHom.map_strictSquareRoot h₁.isStrictSquareRoot h₂.isStrictSquareRoot
    (h₁.equiv h₂).toPseudoMVHom x

/-- Existence of a pseudo MV-algebra isomorphism between any two strict square root closures. -/
theorem IsStrictSquareRootClosure.nonempty_equiv
    (h₁ : IsStrictSquareRootClosure r₁ i₁) (h₂ : IsStrictSquareRootClosure r₂ i₂) :
    Nonempty (PseudoMVEquiv C₁ C₂) := ⟨h₁.equiv h₂⟩

/-- If a pseudo MV-algebra `M` admits a strict square root closure, then `M` is symmetric. -/
theorem IsStrictSquareRootClosure.isSymmetricPseudoMV (h : IsStrictSquareRootClosure r i) :
    IsSymmetricPseudoMV M := by
  rw [PseudoMVAlgebra.isSymmetricPseudoMV_iff]
  have hsymC := PseudoMVAlgebra.isSymmetricPseudoMV_iff.mp h.isStrictSquareRoot.isSymmetricPseudoMV
  exact fun x ↦ h.injective (by rw [map_pNegL, map_pNegR, hsymC])

/-- Specialization of the universal property of a strict square root closure to an MV-algebra
codomain `N` (equipped with `MVAlgebra.toPseudoMVAlgebra N`). -/
theorem IsStrictSquareRootClosure.mvAlgebra_universal (h : IsStrictSquareRootClosure r i)
    {N : Type u} [MVAlgebra N] {s : N → N}
    (hs : @IsStrictSquareRoot N (MVAlgebra.toPseudoMVAlgebra N) s)
    (j : @PseudoMVHom M N _ (MVAlgebra.toPseudoMVAlgebra N)) (hj : Function.Injective j) :
    let _ : PseudoMVAlgebra N := MVAlgebra.toPseudoMVAlgebra N
    ∃! α : PseudoMVHom C N, Function.Injective α ∧ α.comp i = j ∧
      ∀ x : C, α (r x) = s (α x) :=
  let _ : PseudoMVAlgebra N := MVAlgebra.toPseudoMVAlgebra N
  h.existsUnique hs j hj

end BasicProps

end StrictSquareRootClosureDefs

section LemmaIdempotentAndEmbed

variable {M₁ M₂ C₁ C₂ : Type u} [PseudoMVAlgebra M₁] [PseudoMVAlgebra M₂]
  [PseudoMVAlgebra C₁] [PseudoMVAlgebra C₂]

/-- Canonical isomorphism `C₂ ≃ C₁` witnessing idempotence of the strict square root closure
operator when `(C₁, r₁, i₁)` is a strict square root closure of `M₁` and `(C₂, r₂, i₂)` is a
strict square root closure of `C₁`. -/
noncomputable def strictSquareRootClosure_idempotent_equiv
    {r₁ : C₁ → C₁} {i₁ : PseudoMVHom M₁ C₁} {r₂ : C₂ → C₂} {i₂ : PseudoMVHom C₁ C₂}
    (h₁ : IsStrictSquareRootClosure r₁ i₁) (h₂ : IsStrictSquareRootClosure r₂ i₂) :
    PseudoMVEquiv C₂ C₁ := by
  have hα := h₂.existsUnique h₁.isStrictSquareRoot (PseudoMVHom.id C₁) Function.injective_id
  have hβ := h₁.existsUnique h₂.isStrictSquareRoot (i₂.comp i₁) (h₂.injective.comp h₁.injective)
  have hαβ : hα.choose.comp hβ.choose = PseudoMVHom.id C₁ :=
    IsStrictSquareRootClosure.eq_id_of_comp_eq h₁ (hα.choose_spec.1.1.comp hβ.choose_spec.1.1)
      (by rw [PseudoMVHom.comp_assoc, hβ.choose_spec.1.2.1, ← PseudoMVHom.comp_assoc,
        hα.choose_spec.1.2.1, PseudoMVHom.id_comp])
  exact PseudoMVEquiv.ofBijective hα.choose
    ⟨hα.choose_spec.1.1, fun y ↦ ⟨hβ.choose y, DFunLike.congr_fun hαβ y⟩⟩

/-- The idempotence isomorphism `C₂ ≃ C₁` is a left inverse to `i₂ : C₁ → C₂`. -/
theorem strictSquareRootClosure_idempotent_equiv_comp
    {r₁ : C₁ → C₁} {i₁ : PseudoMVHom M₁ C₁} {r₂ : C₂ → C₂} {i₂ : PseudoMVHom C₁ C₂}
    (h₁ : IsStrictSquareRootClosure r₁ i₁) (h₂ : IsStrictSquareRootClosure r₂ i₂) :
    (strictSquareRootClosure_idempotent_equiv h₁ h₂).toPseudoMVHom.comp i₂ =
      PseudoMVHom.id C₁ :=
  PseudoMVHom.ext fun x ↦ DFunLike.congr_fun
    (h₂.existsUnique h₁.isStrictSquareRoot (PseudoMVHom.id C₁)
      Function.injective_id).choose_spec.1.2.1 x

/-- Idempotence of strict square root closures: `C₂ ≅ C₁` whenever `C₁` is a strict square root
closure of `M₁` and `C₂` is a strict square root closure of `C₁`. -/
theorem strictSquareRootClosure_idempotent
    {r₁ : C₁ → C₁} {i₁ : PseudoMVHom M₁ C₁} {r₂ : C₂ → C₂} {i₂ : PseudoMVHom C₁ C₂}
    (h₁ : IsStrictSquareRootClosure r₁ i₁) (h₂ : IsStrictSquareRootClosure r₂ i₂) :
    Nonempty (PseudoMVEquiv C₂ C₁) := ⟨strictSquareRootClosure_idempotent_equiv h₁ h₂⟩

/-- Every injective pseudo MV-algebra homomorphism `f : M₁ → M₂` induces an injective homomorphism
between their strict square root closures commuting with the embeddings and strict square roots. -/
theorem strictSquareRootClosure_embed_of_injective
    {r₁ : C₁ → C₁} {i₁ : PseudoMVHom M₁ C₁} {r₂ : C₂ → C₂} {i₂ : PseudoMVHom M₂ C₂}
    (h₁ : IsStrictSquareRootClosure r₁ i₁) (h₂ : IsStrictSquareRootClosure r₂ i₂)
    (f : PseudoMVHom M₁ M₂) (hf : Function.Injective f) :
    ∃ α : PseudoMVHom C₁ C₂, Function.Injective α ∧ α.comp i₁ = i₂.comp f ∧
      ∀ x : C₁, α (r₁ x) = r₂ (α x) :=
  let ⟨α, hα, _⟩ := h₁.existsUnique h₂.isStrictSquareRoot (i₂.comp f) (h₂.injective.comp hf)
  ⟨α, hα⟩

end LemmaIdempotentAndEmbed

section DyadicHullAndRiesz

private lemma pow_add_nsmul_left {G : Type*} [AddMonoid G] (m n : ℕ) (x : G) :
    (2 ^ (m + n)) • x = (2 ^ n) • ((2 ^ m) • x) := by rw [pow_add, mul_nsmul]

private lemma pow_add_nsmul_right {G : Type*} [AddMonoid G] (m n : ℕ) (x : G) :
    (2 ^ (m + n)) • x = (2 ^ m) • ((2 ^ n) • x) := by rw [pow_add, mul_comm, mul_nsmul]

/-- Riesz decomposition in any $\ell$-group `(G, u)` with `0 ≤ u`: if `0 ≤ g ≤ k • u`, then `g`
is the sum of `k` elements of `UnitIntervalPseudoMV G u`. -/
theorem exists_fin_sum_val_eq_of_le_nsmul {G : Type*} [AddGroup G] [Lattice G] [AddLeftMono G]
    [AddRightMono G] {u g : G} (hu : 0 ≤ u) (hg : 0 ≤ g) {k : ℕ} (hle : g ≤ k • u) :
    ∃ xs : Fin k → UnitIntervalPseudoMV G u,
      ((List.ofFn xs).map UnitIntervalPseudoMV.val).sum = g := by
  let l := rieszDecompList u k g
  have hlen : l.length = k := rieszDecompList_length u k g
  let xs : Fin k → UnitIntervalPseudoMV G u := fun i ↦
    ⟨l[i.val]'(hlen.symm ▸ i.isLt), mem_rieszDecompList_nonneg hu k hg _ (List.getElem_mem _),
      mem_rieszDecompList_le u k g _ (List.getElem_mem _)⟩
  refine ⟨xs, ?_⟩
  have hmap : (List.ofFn xs).map UnitIntervalPseudoMV.val = l :=
    List.ext_getElem (by simp [hlen]) (fun _ _ _ ↦ by simp [xs])
  rw [hmap, rieszDecompList_sum hu k hg hle]

/-- Abelian Riesz decomposition in `UnitIntervalPseudoMV G u`: if `0 ≤ g ≤ k • u`, then `g` is a
`Fin k`-indexed sum of elements in `UnitIntervalPseudoMV G u`. -/
theorem exists_fin_sum_val_eq_of_le_nsmul_comm {G : Type*} [AddCommGroup G] [Lattice G]
    [IsOrderedAddMonoid G] {u g : G} (hu : 0 ≤ u) (hg : 0 ≤ g) {k : ℕ} (hle : g ≤ k • u) :
    ∃ xs : Fin k → UnitIntervalPseudoMV G u, ∑ i : Fin k, (xs i).val = g :=
  let ⟨xs, hxs⟩ := exists_fin_sum_val_eq_of_le_nsmul hu hg hle
  ⟨xs, by rw [← hxs, List.map_ofFn, List.sum_ofFn]; rfl⟩

section DyadicHull

variable (G : Type u) [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G]

/-- The dyadic hull subgroup of an abelian $\ell$-group `G` inside its lattice divisible hull
`LatticeDivisibleHull G`, consisting of elements `h` with `2 ^ n • h ∈ G` for some `n : ℕ`. -/
def dyadicHullSubgroup : AddSubgroup (LatticeDivisibleHull G) where
  carrier := {h | ∃ n : ℕ, (2 ^ n) • h ∈ Set.range (LatticeDivisibleHull.coeLatticeAddMonoidHom G)}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro a b ⟨m, ga, hga⟩ ⟨n, gb, hgb⟩
    refine ⟨m + n, (2 ^ n) • ga + (2 ^ m) • gb, ?_⟩
    rw [map_add, map_nsmul, map_nsmul, hga, hgb, smul_add,
      pow_add_nsmul_left m n a, pow_add_nsmul_right m n b]
  neg_mem' := by rintro a ⟨n, g, hg⟩; exact ⟨n, -g, by rw [map_neg, hg, smul_neg]⟩

variable {G}

/-- Membership characterization for `dyadicHullSubgroup G`. -/
@[simp, grind =]
theorem mem_dyadicHullSubgroup_iff {h : LatticeDivisibleHull G} :
    h ∈ dyadicHullSubgroup G ↔
      ∃ (n : ℕ) (g : G), (2 ^ n) • h = LatticeDivisibleHull.coeLatticeAddMonoidHom G g :=
  ⟨fun ⟨n, g, hg⟩ ↦ ⟨n, g, hg.symm⟩, fun ⟨n, g, hg⟩ ↦ ⟨n, g, hg.symm⟩⟩

private lemma exists_common_pow_two_dyadic {a b : LatticeDivisibleHull G}
    (ha : a ∈ dyadicHullSubgroup G) (hb : b ∈ dyadicHullSubgroup G) :
    ∃ (k : ℕ) (ga gb : G),
      (2 ^ k) • a = LatticeDivisibleHull.coeLatticeAddMonoidHom G ga ∧
      (2 ^ k) • b = LatticeDivisibleHull.coeLatticeAddMonoidHom G gb := by
  obtain ⟨m, ga, hga⟩ := mem_dyadicHullSubgroup_iff.mp ha
  obtain ⟨n, gb, hgb⟩ := mem_dyadicHullSubgroup_iff.mp hb
  exact ⟨m + n, (2 ^ n) • ga, (2 ^ m) • gb,
    by rw [pow_add_nsmul_left, hga, map_nsmul], by rw [pow_add_nsmul_right, hgb, map_nsmul]⟩

/-- `dyadicHullSubgroup G` is closed under binary suprema `⊔`. -/
theorem dyadicHullSubgroup_sup_mem {a b : LatticeDivisibleHull G}
    (ha : a ∈ dyadicHullSubgroup G) (hb : b ∈ dyadicHullSubgroup G) :
    a ⊔ b ∈ dyadicHullSubgroup G := by
  obtain ⟨k, ga, gb, hga, hgb⟩ := exists_common_pow_two_dyadic ha hb
  exact mem_dyadicHullSubgroup_iff.mpr
    ⟨k, ga ⊔ gb, by rw [(AddCommute.all a b).nsmul_sup, map_sup, hga, hgb]⟩

/-- `dyadicHullSubgroup G` is closed under binary infima `⊓`. -/
theorem dyadicHullSubgroup_inf_mem {a b : LatticeDivisibleHull G}
    (ha : a ∈ dyadicHullSubgroup G) (hb : b ∈ dyadicHullSubgroup G) :
    a ⊓ b ∈ dyadicHullSubgroup G := by
  obtain ⟨k, ga, gb, hga, hgb⟩ := exists_common_pow_two_dyadic ha hb
  exact mem_dyadicHullSubgroup_iff.mpr
    ⟨k, ga ⊓ gb, by rw [(AddCommute.all a b).nsmul_inf, map_inf, hga, hgb]⟩

variable (G)

/-- Lattice structure on `dyadicHullSubgroup G` inherited from `LatticeDivisibleHull G`. -/
instance instLatticeDyadicHullSubgroup : Lattice (dyadicHullSubgroup G) :=
  { (inferInstance : PartialOrder (dyadicHullSubgroup G)) with
    sup := fun a b ↦ ⟨a.1 ⊔ b.1, dyadicHullSubgroup_sup_mem a.2 b.2⟩
    le_sup_left := fun a b ↦ le_sup_left (a := a.1) (b := b.1)
    le_sup_right := fun a b ↦ le_sup_right (a := a.1) (b := b.1)
    sup_le := fun _ _ _ hac hbc ↦ Subtype.coe_le_coe.mp (sup_le hac hbc)
    inf := fun a b ↦ ⟨a.1 ⊓ b.1, dyadicHullSubgroup_inf_mem a.2 b.2⟩
    inf_le_left := fun a b ↦ inf_le_left (a := a.1) (b := b.1)
    inf_le_right := fun a b ↦ inf_le_right (a := a.1) (b := b.1)
    le_inf := fun _ _ _ hab hac ↦ Subtype.coe_le_coe.mp (le_inf hab hac) }

variable {G}

/-- Coercion of binary suprema in `dyadicHullSubgroup G`. -/
@[simp, grind =] lemma coe_sup_dyadicHullSubgroup (a b : dyadicHullSubgroup G) :
    ((a ⊔ b : dyadicHullSubgroup G) : LatticeDivisibleHull G) = a.1 ⊔ b.1 := rfl

/-- Coercion of binary infima in `dyadicHullSubgroup G`. -/
@[simp, grind =] lemma coe_inf_dyadicHullSubgroup (a b : dyadicHullSubgroup G) :
    ((a ⊓ b : dyadicHullSubgroup G) : LatticeDivisibleHull G) = a.1 ⊓ b.1 := rfl

/-- Order characterization in `dyadicHullSubgroup G`. -/
@[grind =] lemma le_dyadicHullSubgroup_iff {a b : dyadicHullSubgroup G} :
    a ≤ b ↔ a.1 ≤ b.1 := Iff.rfl

variable (G)

/-- Ordered additive monoid structure on `dyadicHullSubgroup G`. -/
instance instIsOrderedAddMonoidDyadicHullSubgroup : IsOrderedAddMonoid (dyadicHullSubgroup G) where
  add_le_add_left a b h c := add_le_add_left (show a.1 ≤ b.1 from h) c.1

/-- The dyadic hull subgroup `dyadicHullSubgroup G` is $2$-divisible. -/
theorem isTwoDivisible_dyadicHullSubgroup : IsTwoDivisible (dyadicHullSubgroup G) := fun x ↦ by
  let y : LatticeDivisibleHull G := DivisibleBy.div x.1 2
  have hy2 : 2 • y = x.1 := DivisibleBy.div_cancel x.1 (by decide)
  obtain ⟨n, g, hg⟩ := mem_dyadicHullSubgroup_iff.mp x.2
  exact ⟨⟨y, mem_dyadicHullSubgroup_iff.mpr ⟨n + 1, g, by rw [pow_succ', mul_nsmul, hy2, hg]⟩⟩,
    Subtype.ext hy2⟩

/-- Canonical injective $\ell$-group inclusion `G → dyadicHullSubgroup G`. -/
def dyadicHullIncl : LatticeAddMonoidHom G (dyadicHullSubgroup G) :=
  ⟨⟨⟨fun g ↦ ⟨LatticeDivisibleHull.coeLatticeAddMonoidHom G g,
      mem_dyadicHullSubgroup_iff.mpr ⟨0, g, by simp⟩⟩, Subtype.ext (map_zero _)⟩,
    fun a b ↦ Subtype.ext (map_add _ a b)⟩,
   fun a b ↦ Subtype.ext (map_sup _ a b), fun a b ↦ Subtype.ext (map_inf _ a b)⟩

/-- Coercion of `dyadicHullIncl G g` to `LatticeDivisibleHull G`. -/
@[simp, grind =] lemma coe_dyadicHullIncl (g : G) :
    (dyadicHullIncl G g : LatticeDivisibleHull G) =
      LatticeDivisibleHull.coeLatticeAddMonoidHom G g := rfl

/-- `dyadicHullIncl G` is injective. -/
theorem dyadicHullIncl_injective : Function.Injective (dyadicHullIncl G) := fun _ _ h ↦
  LatticeDivisibleHull.coeLatticeAddMonoidHom_injective (congrArg Subtype.val h)

variable {G}

/-- Image of a unit `u : G` in `dyadicHullSubgroup G`. -/
def dyadicHullUnit (u : G) : dyadicHullSubgroup G := dyadicHullIncl G u

/-- Coercion of `dyadicHullUnit u` to `LatticeDivisibleHull G`. -/
@[simp, grind =] lemma coe_dyadicHullUnit (u : G) :
    (dyadicHullUnit u : LatticeDivisibleHull G) =
      LatticeDivisibleHull.coeLatticeAddMonoidHom G u := rfl

/-- Nonnegativity fact for `dyadicHullUnit u` inherited from `Fact (0 ≤ u)`. -/
instance instFactZeroLeDyadicHullUnit {u : G} [Fact (0 ≤ u)] : Fact (0 ≤ dyadicHullUnit u) :=
  ⟨Subtype.coe_le_coe.mp <| by
    rw [ZeroMemClass.coe_zero, coe_dyadicHullUnit,
      ← map_zero (LatticeDivisibleHull.coeLatticeAddMonoidHom G)]
    exact (LatticeDivisibleHull.coeLatticeAddMonoidHom_le_iff (a := 0) (b := u)).mpr Fact.out⟩

/-- If `u` is a strong order unit of `G`, then `dyadicHullUnit u` is a strong order unit of
`dyadicHullSubgroup G`. -/
theorem isStrongOrderUnit_dyadicHullUnit {u : G} (hu : Order.IsStrongOrderUnit u) :
    Order.IsStrongOrderUnit (dyadicHullUnit u) :=
  let huD := (LatticeDivisibleHull.isStrongOrderUnit_coe_iff (A := G) (u := u)).mpr hu
  ⟨Subtype.coe_le_coe.mp huD.nonneg, fun x ↦ huD.2 x.1⟩

variable (G)

/-- Canonical unital $\ell$-group inclusion `(G, u) → (dyadicHullSubgroup G, dyadicHullUnit u)`. -/
def dyadicHullUnitalIncl (u : G) :
    UnitalLatticeAddMonoidHom G (dyadicHullSubgroup G) u (dyadicHullUnit u) :=
  ⟨dyadicHullIncl G, rfl⟩

/-- Evaluation of `dyadicHullUnitalIncl G u`. -/
@[simp, grind =] lemma dyadicHullUnitalIncl_apply (u g : G) :
    dyadicHullUnitalIncl G u g = dyadicHullIncl G g := rfl

/-- `dyadicHullUnitalIncl G u` is injective. -/
theorem dyadicHullUnitalIncl_injective (u : G) : Function.Injective (dyadicHullUnitalIncl G u) :=
  dyadicHullIncl_injective G

/-- Canonical strict square root on `UnitIntervalPseudoMV (dyadicHullSubgroup G)
(dyadicHullUnit u)`. -/
noncomputable def dyadicClosureRoot (u : G) [Fact (0 ≤ u)] :
    UnitIntervalPseudoMV (dyadicHullSubgroup G) (dyadicHullUnit u) →
      UnitIntervalPseudoMV (dyadicHullSubgroup G) (dyadicHullUnit u) :=
  divSquareRoot (isTwoDivisible_dyadicHullSubgroup G)
    (AddSubgroup.mem_center_iff.mpr fun _ ↦ add_comm _ _)

/-- Underlying value of `dyadicClosureRoot G u x`. -/
@[simp, grind =] lemma val_dyadicClosureRoot (u : G) [Fact (0 ≤ u)]
    (x : UnitIntervalPseudoMV (dyadicHullSubgroup G) (dyadicHullUnit u)) :
    (dyadicClosureRoot G u x).val =
      (isTwoDivisible_dyadicHullSubgroup G).half (x.val - dyadicHullUnit u) +
        dyadicHullUnit u := rfl

/-- `dyadicClosureRoot G u` is a strict square root on the dyadic hull unit interval. -/
theorem isStrictSquareRoot_dyadicClosureRoot (u : G) [Fact (0 ≤ u)] :
    IsStrictSquareRoot (dyadicClosureRoot G u) :=
  isStrictSquareRoot_divSquareRoot (isTwoDivisible_dyadicHullSubgroup G)
    (AddSubgroup.mem_center_iff.mpr fun _ ↦ add_comm _ _)

end DyadicHull

end DyadicHullAndRiesz

section NoncommutativeUniversalProperty

section StrictHalfHelpers

variable {K : Type*} [AddGroup K] [Lattice K] [AddLeftMono K] [AddRightMono K]
  {w : K} [Fact (0 ≤ w)] {s : UnitIntervalPseudoMV K w → UnitIntervalPseudoMV K w}

private lemma two_nsmul_val_strictHalf (hs : IsStrictSquareRoot s)
    (y : UnitIntervalPseudoMV K w) : 2 • (strictHalf s y).val = y.val := by
  rw [strictHalf_apply, UnitIntervalPseudoMV.val_pNegL]
  exact UnitIntervalPseudoMV.two_nsmul_sub_val_apply_pNegL_of_isStrictSquareRoot hs y

private lemma pow_two_nsmul_val_strictHalf_iterate (hs : IsStrictSquareRoot s) (n : ℕ)
    (y : UnitIntervalPseudoMV K w) : (2 ^ n) • ((strictHalf s)^[n] y).val = y.val := by
  induction n generalizing y with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, pow_succ, mul_nsmul, ih, two_nsmul_val_strictHalf hs]

private lemma eq_strictHalf_of_two_nsmul (hw_cent : w ∈ AddSubgroup.center K)
    (hs : IsStrictSquareRoot s) {y z : UnitIntervalPseudoMV K w} (hz : 2 • z.val = y.val) :
    z = strictHalf s y := by
  have hcomm_w : ∀ a : K, a + w = w + a := fun a ↦ AddSubgroup.mem_center_iff.mp hw_cent a
  have hmul : pMul (pNegL z) (pNegL z) = pNegL y := by
    apply UnitIntervalPseudoMV.ext
    rw [UnitIntervalPseudoMV.val_pMul, UnitIntervalPseudoMV.val_pNegL,
      UnitIntervalPseudoMV.val_pNegL]
    have hcalc : w - z.val - w + (w - z.val) = w - y.val := by
      have hw1 : w - z.val = -z.val + w := by rw [sub_eq_add_neg, (hcomm_w (-z.val)).symm]
      rw [hw1, add_sub_cancel_right, ← add_assoc, ← neg_add_rev, ← two_nsmul, hz,
        hcomm_w (-y.val), ← sub_eq_add_neg]
    rw [hcalc]
    exact sup_eq_left.mpr (sub_nonneg.mpr y.val_le_unit)
  have hle_neg : pNegL z ≤ s (pNegL y) := hs.isWeakSquareRoot.le_of_pMul_self_le hmul.le
  have hle_val : (strictHalf s y).val ≤ z.val := by
    have h1 := (PseudoMVAlgebra.pNegL_le_pNegL_iff (pNegL z) (s (pNegL y))).mpr hle_neg
    rw [PseudoMVAlgebra.isSymmetricPseudoMV_iff.mp hs.isSymmetricPseudoMV (pNegL z),
      PseudoMVAlgebra.pNegR_pNegL_eq] at h1
    exact h1
  have h2 : (strictHalf s y).val + (strictHalf s y).val = z.val + z.val := by
    rw [← two_nsmul, ← two_nsmul, two_nsmul_val_strictHalf hs, hz]
  exact UnitIntervalPseudoMV.ext (add_right_cancel (le_antisymm
    ((add_le_add_right hle_val z.val).trans_eq h2.symm)
    (add_le_add_left hle_val (strictHalf s y).val)))

private lemma addCommute_val_strictHalf (hw_cent : w ∈ AddSubgroup.center K)
    (hs : IsStrictSquareRoot s) {g : K} {y : UnitIntervalPseudoMV K w}
    (hg : AddCommute g y.val) : AddCommute g (strictHalf s y).val := by
  have hz0 : 0 ≤ g + (strictHalf s y).val - g := sub_nonneg.mpr <| by
    simp
  have hzw : g + (strictHalf s y).val - g ≤ w := sub_le_iff_le_add.mpr <| by
    have h1 := add_le_add_right (strictHalf s y).val_le_unit g
    rwa [AddSubgroup.mem_center_iff.mp hw_cent g] at h1
  let z : UnitIntervalPseudoMV K w := ⟨g + (strictHalf s y).val - g, hz0, hzw⟩
  have hz2 : 2 • z.val = y.val := by
    rw [two_nsmul]
    have hcalc : (g + (strictHalf s y).val - g) + (g + (strictHalf s y).val - g) =
        g + ((strictHalf s y).val + (strictHalf s y).val) - g := by
      simp [sub_eq_add_neg, add_assoc]
    change (g + (strictHalf s y).val - g) + (g + (strictHalf s y).val - g) = y.val
    rw [hcalc, ← two_nsmul, two_nsmul_val_strictHalf hs, hg.eq, add_sub_cancel_right]
  exact eq_add_of_sub_eq (congrArg val (eq_strictHalf_of_two_nsmul hw_cent hs hz2))

private lemma addCommute_val_strictHalf_iterate (hw_cent : w ∈ AddSubgroup.center K)
    (hs : IsStrictSquareRoot s) {g : K} {y : UnitIntervalPseudoMV K w}
    (hg : AddCommute g y.val) (m : ℕ) : AddCommute g ((strictHalf s)^[m] y).val := by
  induction m generalizing y with
  | zero => exact hg
  | succ _ ih =>
    rw [Function.iterate_succ_apply]
    exact ih (addCommute_val_strictHalf hw_cent hs hg)

end StrictHalfHelpers

private lemma isStrictSquareRoot_conj_equiv {M N : Type*} [PseudoMVAlgebra M] [PseudoMVAlgebra N]
    (e : PseudoMVEquiv M N) {r : M → M} (hr : IsStrictSquareRoot r) :
    IsStrictSquareRoot (fun y : N ↦ e (r (e.symm y))) := by
  refine ⟨by simpa [PseudoMVEquiv.conjSquareRoot_def] using
    (e.conjSquareRoot hr.isSquareRoot.toSquareRoot).isSquareRoot, ?_⟩
  change e (r (e.symm 0)) = pNegL (e (r (e.symm 0)))
  rw [map_zero, ← map_pNegL, ← hr.apply_zero_eq_pNegL]

private lemma nsmul_list_sum_of_mem_comm {K : Type*} [AddGroup K] (A : AddSubgroup K)
    (hA : ∀ x ∈ A, ∀ y ∈ A, AddCommute x y) (n : ℕ) :
    ∀ l : List K, (∀ x ∈ l, x ∈ A) → l.sum ∈ A ∧ n • l.sum = (l.map (n • ·)).sum
  | [], _ => ⟨A.zero_mem, by simp⟩
  | a :: t, hmem => by
    have ha : a ∈ A := hmem a List.mem_cons_self
    have ht := nsmul_list_sum_of_mem_comm A hA n t (fun x hx ↦ hmem x (List.mem_cons_of_mem a hx))
    exact ⟨A.add_mem ha ht.1,
      by rw [List.sum_cons, List.map_cons, List.sum_cons, (hA a ha t.sum ht.1).add_nsmul, ht.2]⟩

private lemma addCommute_sub_nsmul {K : Type*} [AddGroup K] {x y : K} (h : AddCommute x y)
    (n : ℕ) : n • (x - y) = n • x - n • y := by
  have hneg : ∀ k : ℕ, k • (-y) = -(k • y) := fun k ↦ by
    induction k with
    | zero => simp
    | succ m ih => rw [succ_nsmul, ih, ← neg_add_rev, succ_nsmul']
  rw [sub_eq_add_neg, h.neg_right.add_nsmul, hneg, ← sub_eq_add_neg]

private lemma list_sum_map_hom {F G K : Type*} [AddMonoid G] [AddMonoid K] [FunLike F G K]
    [AddMonoidHomClass F G K] (f : F) : ∀ l : List G, f l.sum = (l.map f).sum
  | [] => map_zero f
  | a :: t => by rw [List.sum_cons, map_add, List.map_cons, List.sum_cons, list_sum_map_hom f t]

/-- Universe-polymorphic universal property of the dyadic hull unit interval: for any abelian
unital $\ell$-group `(G, u)` (`Order.IsStrongOrderUnit u`), any pseudo MV-algebra `N : Type v`
(in any universe `v`) with strict square root `s`, and any injective homomorphism
`j : PseudoMVHom (UnitIntervalPseudoMV G u) N`, there exists a unique injective homomorphism
`α : PseudoMVHom (UnitIntervalPseudoMV (dyadicHullSubgroup G) (dyadicHullUnit u)) N` extending
`j` and preserving the strict square root. -/
theorem unitInterval_dyadicClosure_universal
    {G : Type u} [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G]
    {u : G} [Fact (0 ≤ u)] (hu : Order.IsStrongOrderUnit u)
    {N : Type v} [PseudoMVAlgebra N] {s : N → N} (hs : IsStrictSquareRoot s)
    (j : PseudoMVHom (UnitIntervalPseudoMV G u) N) (hj : Function.Injective j) :
    ∃! α : PseudoMVHom (UnitIntervalPseudoMV (dyadicHullSubgroup G) (dyadicHullUnit u)) N,
      Function.Injective α ∧
        α.comp (UnitIntervalPseudoMV.mapHom (dyadicHullUnitalIncl G u)) = j ∧
        ∀ x, α (dyadicClosureRoot G u x) = s (α x) := by
  let H := dyadicHullSubgroup G; let uH : H := dyadicHullUnit u
  have huH : Order.IsStrongOrderUnit uH := isStrongOrderUnit_dyadicHullUnit hu
  let ι : UnitalLatticeAddMonoidHom G H u uH := dyadicHullUnitalIncl G u
  let i := UnitIntervalPseudoMV.mapHom ι
  let r := dyadicClosureRoot G u; have hr := isStrictSquareRoot_dyadicClosureRoot G u
  let K := UniversalGroup N; let w : K := universalUnit N; let N' := UnitIntervalPseudoMV K w
  have hw := isStrongOrderUnit_universalUnit N; let ηN := universalUnitIntervalEquiv N
  let s' : N' → N' := fun y ↦ ηN (s (ηN.symm y))
  have hs' : IsStrictSquareRoot s' := isStrictSquareRoot_conj_equiv ηN hs
  have hw_cent : w ∈ AddSubgroup.center K :=
    UnitIntervalPseudoMV.unit_mem_center_of_isStrongOrderUnit_of_isStrictSquareRoot hw hs'
  let j' : PseudoMVHom (UnitIntervalPseudoMV G u) N' := ηN.toPseudoMVHom.comp j
  let F : UnitalLatticeAddMonoidHom G K u w := UnitIntervalPseudoMV.liftUnitalHom hu j'
  have hF_inj : Function.Injective F :=
    (UnitIntervalPseudoMV.liftUnitalHom_injective_iff hu j').mpr (ηN.injective.comp hj)
  have hF_val : ∀ a : UnitIntervalPseudoMV G u, F a.val = (j' a).val :=
    UnitIntervalPseudoMV.liftUnitalHom_val hu j'
  let Z : Set K :=
    {k : K | ∃ (n : ℕ) (a : UnitIntervalPseudoMV G u), k = ((strictHalf s')^[n] (j' a)).val}
  let A : AddSubgroup K := AddSubgroup.closure Z
  have hZ_comm : ∀ x ∈ Z, ∀ y ∈ Z, AddCommute x y := by
    rintro _ ⟨n, a, rfl⟩ _ ⟨m, b, rfl⟩
    have h0 : AddCommute (j' a).val (j' b).val := by
      change (j' a).val + (j' b).val = (j' b).val + (j' a).val
      rw [← hF_val a, ← hF_val b, ← map_add F, ← map_add F, add_comm]
    exact (addCommute_val_strictHalf_iterate hw_cent hs'
      (addCommute_val_strictHalf_iterate hw_cent hs' h0 m).symm n).symm
  have hA_comm : ∀ x ∈ A, ∀ y ∈ A, AddCommute x y := by
    have hZA : ∀ x ∈ Z, ∀ y ∈ A, AddCommute x y := fun x hx y hy ↦
      AddSubgroup.closure_induction (p := fun y _ ↦ AddCommute x y) (fun z hz ↦ hZ_comm x hx z hz)
        (AddCommute.zero_right x) (fun _ _ _ _ h1 h2 ↦ h1.add_right h2)
        (fun _ _ h1 ↦ h1.neg_right) hy
    exact fun x hx y hy ↦ AddSubgroup.closure_induction (p := fun x _ ↦ AddCommute x y)
      (fun z hz ↦ hZA z hz y hy) (AddCommute.zero_left y)
      (fun _ _ _ _ h1 h2 ↦ h1.add_left h2) (fun _ _ h1 ↦ h1.neg_left) hx
  have hroot_nonneg : ∀ (n : ℕ) {g : G}, 0 ≤ g → ∃ k ∈ A, (2 ^ n) • k = F g := fun n g hg ↦ by
    obtain ⟨l, hl⟩ := UnitIntervalPseudoMV.exists_list_map_val_sum_eq hu hg
    let ks : List K := l.map fun a ↦ ((strictHalf s')^[n] (j' a)).val
    have hks := nsmul_list_sum_of_mem_comm A hA_comm (2 ^ n) ks fun x hx ↦ by
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx; exact AddSubgroup.subset_closure ⟨n, a, rfl⟩
    refine ⟨ks.sum, hks.1, ?_⟩
    rw [hks.2]
    have hmap : ks.map ((2 ^ n) • ·) = (l.map UnitIntervalPseudoMV.val).map F := by
      simp only [ks, List.map_map]
      refine List.map_congr_left fun a _ ↦ ?_
      change (2 ^ n) • ((strictHalf s')^[n] (j' a)).val = F a.val
      rw [pow_two_nsmul_val_strictHalf_iterate hs', hF_val]
    rw [hmap, ← list_sum_map_hom F, hl]
  have hroot : ∀ (n : ℕ) (g : G), ∃ k ∈ A, (2 ^ n) • k = F g := fun n g ↦ by
    obtain ⟨k₁, hk₁A, hk₁⟩ := hroot_nonneg n (posPart_nonneg g)
    obtain ⟨k₂, hk₂A, hk₂⟩ := hroot_nonneg n (negPart_nonneg g)
    refine ⟨k₁ - k₂, A.sub_mem hk₁A hk₂A, ?_⟩
    rw [addCommute_sub_nsmul (hA_comm k₁ hk₁A k₂ hk₂A), hk₁, hk₂, ← map_sub F,
      show g⁺ - g⁻ = g by rw [sub_eq_add_neg, add_comm, neg_negPart_add_posPart]]
  have hFg_mem_A : ∀ g : G, F g ∈ A := fun g ↦ by
    obtain ⟨k, hkA, hk⟩ := hroot 0 g; rw [pow_zero, one_nsmul] at hk; exact hk ▸ hkA
  have hΦ_ex : ∀ x : H, ∃ k ∈ A, ∀ (n : ℕ) (g : G),
      (2 ^ n) • x.1 = LatticeDivisibleHull.coeLatticeAddMonoidHom G g → (2 ^ n) • k = F g := by
    intro x
    obtain ⟨n₀, g₀, hg₀⟩ := mem_dyadicHullSubgroup_iff.mp x.2
    obtain ⟨k, hkA, hk⟩ := hroot n₀ g₀
    refine ⟨k, hkA, fun n g hg ↦ ?_⟩
    have hgeq : (2 ^ n₀) • g = (2 ^ n) • g₀ :=
      LatticeDivisibleHull.coeLatticeAddMonoidHom_injective (by
        rw [map_nsmul, map_nsmul, ← hg, ← hg₀, ← pow_add_nsmul_left n n₀,
          ← pow_add_nsmul_right n n₀])
    refine ((hA_comm _ (A.nsmul_mem hkA (2 ^ n)) _ (hFg_mem_A g)).nsmul_eq_nsmul_iff
      (pow_pos (by decide : 0 < 2) n₀)).mp ?_
    rw [← pow_add_nsmul_left n n₀, pow_add_nsmul_right n n₀, hk, ← map_nsmul F, ← hgeq,
      map_nsmul F]
  let Φfun : H → K := fun x ↦ (hΦ_ex x).choose
  have hΦ_mem : ∀ x : H, Φfun x ∈ A := fun x ↦ (hΦ_ex x).choose_spec.1
  have hΦ_spec : ∀ (x : H) (n : ℕ) (g : G),
      (2 ^ n) • x.1 = LatticeDivisibleHull.coeLatticeAddMonoidHom G g →
      (2 ^ n) • Φfun x = F g := fun x ↦ (hΦ_ex x).choose_spec.2
  have hΦ_incl : ∀ g : G, Φfun (ι g) = F g := fun g ↦ by
    simpa using hΦ_spec (ι g) 0 g (by rw [pow_zero, one_nsmul]; rfl)
  let Φ : UnitalLatticeAddMonoidHom H K uH w :=
    { toFun := Φfun
      map_zero' := by simpa [map_zero] using hΦ_incl 0
      map_add' := fun x y ↦ by
        obtain ⟨k, gx, gy, hgx, hgy⟩ := exists_common_pow_two_dyadic x.2 y.2
        refine ((hA_comm _ (hΦ_mem (x + y)) _ (A.add_mem (hΦ_mem x) (hΦ_mem y))).nsmul_eq_nsmul_iff
          (pow_pos (by decide : 0 < 2) k)).mp ?_
        have hsum_eq : (2 ^ k) • (x + y).1 =
            LatticeDivisibleHull.coeLatticeAddMonoidHom G (gx + gy) := by
          change (2 ^ k) • (x.1 + y.1) = _
          rw [smul_add, map_add, hgx, hgy]
        rw [hΦ_spec (x + y) k (gx + gy) hsum_eq,
          (hA_comm _ (hΦ_mem x) _ (hΦ_mem y)).add_nsmul,
          hΦ_spec x k _ hgx, hΦ_spec y k _ hgy, map_add F]
      map_sup' := fun x y ↦ by
        obtain ⟨k, gx, gy, hgx, hgy⟩ := exists_common_pow_two_dyadic x.2 y.2
        have hcomm := (hA_comm _ (hΦ_mem (x ⊔ y)) _ (hΦ_mem x)).sup_right
          (hA_comm _ (hΦ_mem (x ⊔ y)) _ (hΦ_mem y))
        refine (hcomm.nsmul_eq_nsmul_iff (pow_pos (by decide : 0 < 2) k)).mp ?_
        rw [hΦ_spec (x ⊔ y) k (gx ⊔ gy) (by rw [coe_sup_dyadicHullSubgroup,
            (AddCommute.all x.1 y.1).nsmul_sup, map_sup, hgx, hgy]),
          (hA_comm _ (hΦ_mem x) _ (hΦ_mem y)).nsmul_sup, hΦ_spec x k _ hgx, hΦ_spec y k _ hgy,
          map_sup F]
      map_inf' := fun x y ↦ by
        obtain ⟨k, gx, gy, hgx, hgy⟩ := exists_common_pow_two_dyadic x.2 y.2
        have hcomm := (hA_comm _ (hΦ_mem (x ⊓ y)) _ (hΦ_mem x)).inf_right
          (hA_comm _ (hΦ_mem (x ⊓ y)) _ (hΦ_mem y))
        refine (hcomm.nsmul_eq_nsmul_iff (pow_pos (by decide : 0 < 2) k)).mp ?_
        rw [hΦ_spec (x ⊓ y) k (gx ⊓ gy) (by rw [coe_inf_dyadicHullSubgroup,
            (AddCommute.all x.1 y.1).nsmul_inf, map_inf, hgx, hgy]),
          (hA_comm _ (hΦ_mem x) _ (hΦ_mem y)).nsmul_inf, hΦ_spec x k _ hgx, hΦ_spec y k _ hgy,
          map_inf F]
      map_unit' := (hΦ_incl u).trans F.map_unit }
  have hΦ_inj : Function.Injective Φ := fun x y hxy ↦ by
    obtain ⟨k, gx, gy, hgx, hgy⟩ := exists_common_pow_two_dyadic x.2 y.2
    have hgeq : gx = gy := hF_inj (by
      rw [← hΦ_spec x k _ hgx, ← hΦ_spec y k _ hgy]; exact congrArg ((2 ^ k) • ·) hxy)
    exact Subtype.ext ((IsRepresentableLatticeGroup.nsmul_eq_nsmul_iff
      (pow_pos (by decide : 0 < 2) k)).mp (by rw [hgx, hgy, hgeq]))
  let α' : PseudoMVHom (UnitIntervalPseudoMV H uH) N' := UnitIntervalPseudoMV.mapHom Φ
  have hα'_comp : α'.comp i = j' := by
    rw [← UnitIntervalPseudoMV.mapHom_comp,
      show Φ.comp ι = F from UnitalLatticeAddMonoidHom.ext hΦ_incl,
      UnitIntervalPseudoMV.mapHom_liftUnitalHom]
  let α : PseudoMVHom (UnitIntervalPseudoMV H uH) N := ηN.symm.toPseudoMVHom.comp α'
  have hα_comp : α.comp i = j := PseudoMVHom.ext fun x ↦ by
    change ηN.symm (α' (i x)) = j x
    rw [show α' (i x) = j' x from DFunLike.congr_fun hα'_comp x]; exact ηN.symm_apply_apply (j x)
  refine ⟨α, ⟨ηN.symm.injective.comp ((UnitIntervalPseudoMV.mapHom_injective_iff huH Φ).mpr hΦ_inj),
    hα_comp, PseudoMVHom.map_strictSquareRoot hr hs α⟩, fun β ⟨_, hβ_comp, _⟩ ↦ ?_⟩
  let β' : PseudoMVHom (UnitIntervalPseudoMV H uH) N' := ηN.toPseudoMVHom.comp β
  have hβ'_comp : β'.comp i = j' := by rw [PseudoMVHom.comp_assoc, hβ_comp]
  let Ψ : UnitalLatticeAddMonoidHom H K uH w := UnitIntervalPseudoMV.liftUnitalHom huH β'
  have hβ'_eq_α' : β' = α' := PseudoMVHom.ext fun x ↦ UnitIntervalPseudoMV.ext <| by
    obtain ⟨n, g, hg⟩ := mem_dyadicHullSubgroup_iff.mp x.val.2
    have h0le : (0 : G) ≤ g :=
      (LatticeDivisibleHull.coeLatticeAddMonoidHom_le_iff (a := 0) (b := g)).mp
        (by rw [map_zero, ← hg]; exact nsmul_nonneg x.val_nonneg (2 ^ n))
    have hle_u : g ≤ (2 ^ n) • u :=
      (LatticeDivisibleHull.coeLatticeAddMonoidHom_le_iff (a := g) (b := (2 ^ n) • u)).mp
        (by rw [← hg, map_nsmul]; exact nsmul_le_nsmul_right x.val_le_unit (2 ^ n))
    obtain ⟨xs, hxs⟩ := exists_fin_sum_val_eq_of_le_nsmul hu.nonneg h0le hle_u
    let ys : List (UnitIntervalPseudoMV H uH) := (List.ofFn xs).map fun a ↦ (strictHalf r)^[n] (i a)
    have hx_eq : x.val = (ys.map UnitIntervalPseudoMV.val).sum := by
      refine (IsRepresentableLatticeGroup.nsmul_eq_nsmul_iff
        (pow_pos (by decide : 0 < 2) n)).mp ?_
      rw [show (2 ^ n) • x.val = ι g from Subtype.ext hg,
        (nsmul_list_sum_of_mem_comm (⊤ : AddSubgroup H) (fun a _ b _ ↦ AddCommute.all a b)
          (2 ^ n) (ys.map UnitIntervalPseudoMV.val) (fun _ _ ↦ trivial)).2]
      have hmap : (ys.map UnitIntervalPseudoMV.val).map ((2 ^ n) • ·) =
          ((List.ofFn xs).map UnitIntervalPseudoMV.val).map ι := by
        simp only [ys, List.map_map]
        exact List.map_congr_left fun a _ ↦ by
          change (2 ^ n) • (((strictHalf r)^[n] (i a)).val) = ι a.val
          rw [pow_two_nsmul_val_strictHalf_iterate hr, UnitIntervalPseudoMV.val_mapHom_apply]
      rw [hmap, ← list_sum_map_hom ι, hxs]
    have hΨ_val : (β' x).val = (ys.map fun y ↦ (β' y).val).sum := by
      rw [← UnitIntervalPseudoMV.liftUnitalHom_val huH β' x, hx_eq,
        list_sum_map_hom Ψ, List.map_map]
      exact congrArg List.sum (List.map_congr_left fun y _ ↦
        UnitIntervalPseudoMV.liftUnitalHom_val huH β' y)
    have hΦ_val : (α' x).val = (ys.map fun y ↦ (α' y).val).sum := by
      rw [UnitIntervalPseudoMV.val_mapHom_apply, hx_eq, list_sum_map_hom Φ, List.map_map]; rfl
    rw [hΨ_val, hΦ_val]
    refine congrArg List.sum (List.map_congr_left fun y hy ↦ ?_)
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hy
    rw [PseudoMVHom.map_strictHalf_iterate hr hs' β' n (i a),
      PseudoMVHom.map_strictHalf_iterate hr hs' α' n (i a),
      show β' (i a) = j' a from DFunLike.congr_fun hβ'_comp a,
      show α' (i a) = j' a from DFunLike.congr_fun hα'_comp a]
  exact PseudoMVHom.ext fun x ↦ ηN.injective
    ((DFunLike.congr_fun hβ'_eq_α' x).trans (ηN.apply_symm_apply (α' x)).symm)

/-- The dyadic hull unit interval `UnitIntervalPseudoMV (dyadicHullSubgroup G) (dyadicHullUnit u)`
is a strict square root closure of `UnitIntervalPseudoMV G u`. -/
theorem isStrictSquareRootClosure_unitInterval_dyadicClosure
    {G : Type u} [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G]
    {u : G} [Fact (0 ≤ u)] (hu : Order.IsStrongOrderUnit u) :
    IsStrictSquareRootClosure (dyadicClosureRoot G u)
      (UnitIntervalPseudoMV.mapHom (dyadicHullUnitalIncl G u)) :=
  ⟨isStrictSquareRoot_dyadicClosureRoot G u,
   (UnitIntervalPseudoMV.mapHom_injective_iff hu (dyadicHullUnitalIncl G u)).mpr
     (dyadicHullUnitalIncl_injective G u),
   fun _ _ _ hs j hj ↦ unitInterval_dyadicClosure_universal hu hs j hj⟩

end NoncommutativeUniversalProperty

section TheoremDiv7MVAlgebra

/-- Helper `AddCommGroup` structure on `UniversalGroup M` for an MV-algebra `M`. -/
@[instance_reducible]
noncomputable def mvUniversalAddCommGroup (M : Type u) [MVAlgebra M] :
    AddCommGroup (@UniversalGroup M (MVAlgebra.toPseudoMVAlgebra M)) :=
  @UniversalGroup.toAddCommGroup M (MVAlgebra.toPseudoMVAlgebra M) MVAlgebra.mvAdd_comm

/-- Helper `IsOrderedAddMonoid` structure on `UniversalGroup M` for an MV-algebra `M`. -/
theorem mvUniversalIsOrderedAddMonoid (M : Type u) [MVAlgebra M] :
    @IsOrderedAddMonoid (@UniversalGroup M (MVAlgebra.toPseudoMVAlgebra M))
      (mvUniversalAddCommGroup M).toAddCommMonoid
      (@UniversalGroup.instLattice M (MVAlgebra.toPseudoMVAlgebra M)).toPartialOrder.toPreorder :=
  let _ : PseudoMVAlgebra M := MVAlgebra.toPseudoMVAlgebra M
  @IsOrderedAddMonoid.mk (UniversalGroup M) (mvUniversalAddCommGroup M).toAddCommMonoid
    (inferInstance : Lattice (UniversalGroup M)).toPartialOrder.toPreorder
    (fun _ _ h c ↦ (inferInstance : AddRightMono (UniversalGroup M)).elim c h)
    (fun _ _ h c ↦ (inferInstance : AddLeftMono (UniversalGroup M)).elim c h)

/-- Concrete strict square root closure of an MV-algebra `M`, constructed as the unit interval
of the dyadic hull of its universal $\ell$-group. -/
def mvStrictSquareRootClosure (M : Type u) [MVAlgebra M] : Type u :=
  let _ := MVAlgebra.toPseudoMVAlgebra M; let _ := mvUniversalAddCommGroup M
  let _ := mvUniversalIsOrderedAddMonoid M
  UnitIntervalPseudoMV (dyadicHullSubgroup (UniversalGroup M)) (dyadicHullUnit (universalUnit M))

/-- Canonical `PseudoMVAlgebra` structure on `mvStrictSquareRootClosure M`. -/
noncomputable instance instPseudoMVAlgebraMVStrictSquareRootClosure (M : Type u) [MVAlgebra M] :
    PseudoMVAlgebra (mvStrictSquareRootClosure M) :=
  let _ := MVAlgebra.toPseudoMVAlgebra M; let _ := mvUniversalAddCommGroup M
  let _ := mvUniversalIsOrderedAddMonoid M
  inferInstanceAs (PseudoMVAlgebra (UnitIntervalPseudoMV
    (dyadicHullSubgroup (UniversalGroup M)) (dyadicHullUnit (universalUnit M))))

/-- Canonical `MVAlgebra` structure on `mvStrictSquareRootClosure M`. -/
noncomputable instance instMVAlgebraMVStrictSquareRootClosure (M : Type u) [MVAlgebra M] :
    MVAlgebra (mvStrictSquareRootClosure M) :=
  let _ := MVAlgebra.toPseudoMVAlgebra M; let _ := mvUniversalAddCommGroup M
  let _ := mvUniversalIsOrderedAddMonoid M
  inferInstanceAs (MVAlgebra (UnitIntervalPseudoMV
    (dyadicHullSubgroup (UniversalGroup M)) (dyadicHullUnit (universalUnit M))))

/-- Canonical embedding of `M` into `mvStrictSquareRootClosure M` as a `PseudoMVHom`. -/
noncomputable def mvStrictSquareRootClosureHom (M : Type u) [MVAlgebra M] :
    @PseudoMVHom M (mvStrictSquareRootClosure M) (MVAlgebra.toPseudoMVAlgebra M) inferInstance :=
  let _ := MVAlgebra.toPseudoMVAlgebra M; let _ := mvUniversalAddCommGroup M
  let _ := mvUniversalIsOrderedAddMonoid M
  (UnitIntervalPseudoMV.mapHom
    (dyadicHullUnitalIncl (UniversalGroup M) (universalUnit M))).comp
      (universalUnitIntervalEquiv M).toPseudoMVHom

/-- Canonical embedding of `M` into `mvStrictSquareRootClosure M` as an `MVHom`. -/
noncomputable def mvStrictSquareRootClosureMVHom (M : Type u) [MVAlgebra M] :
    MVHom M (mvStrictSquareRootClosure M) :=
  let _ := MVAlgebra.toPseudoMVAlgebra M; let _ := mvUniversalAddCommGroup M
  let _ := mvUniversalIsOrderedAddMonoid M
  let g : PseudoMVHom M (UnitIntervalPseudoMV (dyadicHullSubgroup (UniversalGroup M))
      (dyadicHullUnit (universalUnit M))) :=
    (UnitIntervalPseudoMV.mapHom
      (dyadicHullUnitalIncl (UniversalGroup M) (universalUnit M))).comp
        (universalUnitIntervalEquiv M).toPseudoMVHom
  { toFun := g
    map_mvZero' := UnitIntervalPseudoMV.ext (by
      change (g (0 : M)).val =
        (MVAlgebra.mvZero : UnitIntervalPseudoMV
          (dyadicHullSubgroup (UniversalGroup M)) (dyadicHullUnit (universalUnit M))).val
      rw [UnitIntervalPseudoMV.val_mvZero]
      exact congrArg UnitIntervalPseudoMV.val (map_zero g))
    map_mvNeg' := fun x ↦ UnitIntervalPseudoMV.ext (by
      change (g (pNegL x)).val =
        (MVAlgebra.mvNeg (g x) : UnitIntervalPseudoMV
          (dyadicHullSubgroup (UniversalGroup M)) (dyadicHullUnit (universalUnit M))).val
      rw [UnitIntervalPseudoMV.val_mvNeg]
      exact congrArg UnitIntervalPseudoMV.val (g.map_pNegL' x))
    map_mvAdd' := fun x y ↦ UnitIntervalPseudoMV.ext (by
      change (g (x + y)).val =
        (MVAlgebra.mvAdd (g x) (g y) : UnitIntervalPseudoMV
          (dyadicHullSubgroup (UniversalGroup M)) (dyadicHullUnit (universalUnit M))).val
      rw [UnitIntervalPseudoMV.val_mvAdd]
      exact congrArg UnitIntervalPseudoMV.val (map_add g x y)) }

/-- Evaluation of `mvStrictSquareRootClosureMVHom M`. -/
@[simp, grind =]
lemma mvStrictSquareRootClosureMVHom_apply {M : Type u} [MVAlgebra M] (x : M) :
    mvStrictSquareRootClosureMVHom M x = mvStrictSquareRootClosureHom M x := rfl

/-- Canonical strict square root on `mvStrictSquareRootClosure M`. -/
noncomputable def mvStrictSquareRootClosureRoot (M : Type u) [MVAlgebra M] :
    mvStrictSquareRootClosure M → mvStrictSquareRootClosure M :=
  let _ := MVAlgebra.toPseudoMVAlgebra M; let _ := mvUniversalAddCommGroup M
  let _ := mvUniversalIsOrderedAddMonoid M
  dyadicClosureRoot (UniversalGroup M) (universalUnit M)

/-- Universe-polymorphic universal property of `mvStrictSquareRootClosure M` for any pseudo
MV-algebra codomain `N : Type v` with strict square root `s`. -/
theorem mvStrictSquareRootClosure_universal (M : Type u) [MVAlgebra M]
    {N : Type v} [PseudoMVAlgebra N] {s : N → N} (hs : IsStrictSquareRoot s)
    (j : @PseudoMVHom M N (MVAlgebra.toPseudoMVAlgebra M) _) (hj : Function.Injective j) :
    let _ : PseudoMVAlgebra M := MVAlgebra.toPseudoMVAlgebra M
    ∃! α : PseudoMVHom (mvStrictSquareRootClosure M) N,
      Function.Injective α ∧ α.comp (mvStrictSquareRootClosureHom M) = j ∧
        ∀ x : mvStrictSquareRootClosure M, α (mvStrictSquareRootClosureRoot M x) = s (α x) := by
  let _ := MVAlgebra.toPseudoMVAlgebra M; let _ := mvUniversalAddCommGroup M
  let _ := mvUniversalIsOrderedAddMonoid M; let η := universalUnitIntervalEquiv M
  obtain ⟨α, ⟨hα_inj, hα_comp, hα_r⟩, hα_uniq⟩ :=
    unitInterval_dyadicClosure_universal (isStrongOrderUnit_universalUnit M) hs
      (j.comp η.symm.toPseudoMVHom) (hj.comp η.symm.injective)
  refine ⟨α, ⟨hα_inj, ?_, hα_r⟩, fun β ⟨hβ_inj, hβ_comp, hβ_r⟩ ↦ hα_uniq β ⟨hβ_inj, ?_, hβ_r⟩⟩
  · change α.comp ((UnitIntervalPseudoMV.mapHom
      (dyadicHullUnitalIncl (UniversalGroup M) (universalUnit M))).comp η.toPseudoMVHom) = j
    rw [← PseudoMVHom.comp_assoc, hα_comp]
    exact PseudoMVHom.ext fun x ↦ by
      rw [PseudoMVHom.comp_apply, PseudoMVHom.comp_apply, PseudoMVEquiv.toPseudoMVHom_apply,
        PseudoMVEquiv.toPseudoMVHom_apply, η.symm_apply_apply]
  · change β.comp ((UnitIntervalPseudoMV.mapHom
      (dyadicHullUnitalIncl (UniversalGroup M) (universalUnit M))).comp η.toPseudoMVHom) = j
      at hβ_comp
    exact PseudoMVHom.ext fun y ↦ by
      change β (UnitIntervalPseudoMV.mapHom
        (dyadicHullUnitalIncl (UniversalGroup M) (universalUnit M)) y) = j (η.symm y)
      conv_lhs => rw [← η.apply_symm_apply y]
      exact DFunLike.congr_fun hβ_comp (η.symm y)

/-- `mvStrictSquareRootClosure M` is a strict square root closure of the MV-algebra `M`. -/
theorem isStrictSquareRootClosure_mvStrictSquareRootClosure (M : Type u) [MVAlgebra M] :
    @IsStrictSquareRootClosure M (mvStrictSquareRootClosure M) (MVAlgebra.toPseudoMVAlgebra M) _
      (mvStrictSquareRootClosureRoot M) (mvStrictSquareRootClosureHom M) :=
  let _ := MVAlgebra.toPseudoMVAlgebra M; let _ := mvUniversalAddCommGroup M
  let _ := mvUniversalIsOrderedAddMonoid M
  (isStrictSquareRootClosure_unitInterval_dyadicClosure
    (isStrongOrderUnit_universalUnit M)).of_equiv_left (universalUnitIntervalEquiv M)

/-- Every MV-algebra has a strict square root closure. -/
theorem exists_strictSquareRootClosure_of_mvAlgebra (M : Type u) [MVAlgebra M] :
    let _ : PseudoMVAlgebra M := MVAlgebra.toPseudoMVAlgebra M
    ∃ (C : Type u) (_ : PseudoMVAlgebra C) (r : C → C) (i : PseudoMVHom M C),
      IsStrictSquareRootClosure r i :=
  ⟨mvStrictSquareRootClosure M, inferInstance, mvStrictSquareRootClosureRoot M,
    mvStrictSquareRootClosureHom M, isStrictSquareRootClosure_mvStrictSquareRootClosure M⟩

/-- Every commutative pseudo MV-algebra has a strict square root closure. -/
theorem exists_strictSquareRootClosure_of_add_comm {M : Type u} [PseudoMVAlgebra M]
    (hcomm : ∀ x y : M, x + y = y + x) :
    ∃ (C : Type u) (_ : PseudoMVAlgebra C) (r : C → C) (i : PseudoMVHom M C),
      IsStrictSquareRootClosure r i := by
  let _ : AddCommGroup (UniversalGroup M) := UniversalGroup.toAddCommGroup hcomm
  let _ : IsOrderedAddMonoid (UniversalGroup M) :=
    { add_le_add_left := fun _ _ h c ↦ add_le_add_left h c }
  exact ⟨UnitIntervalPseudoMV (dyadicHullSubgroup (UniversalGroup M))
      (dyadicHullUnit (universalUnit M)), inferInstance,
    dyadicClosureRoot (UniversalGroup M) (universalUnit M),
    (UnitIntervalPseudoMV.mapHom
      (dyadicHullUnitalIncl (UniversalGroup M) (universalUnit M))).comp
      (universalUnitIntervalEquiv M).toPseudoMVHom,
    (isStrictSquareRootClosure_unitInterval_dyadicClosure
      (isStrongOrderUnit_universalUnit M)).of_equiv_left (universalUnitIntervalEquiv M)⟩

end TheoremDiv7MVAlgebra

section TheoremCriterion

variable {G H : Type u} [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G]
  [AddCommGroup H] [Lattice H] [IsOrderedAddMonoid H]
  {u : G} [Fact (0 ≤ u)] {v : H} [Fact (0 ≤ v)]

/-- Repaired criterion characterizing when `(UnitIntervalPseudoMV H v, s, mapHom ι)` is a strict
square root closure of `UnitIntervalPseudoMV G u` for an injective unital $\ell$-group homomorphism
`ι : UnitalLatticeAddMonoidHom G H u v` between abelian unital $\ell$-groups. -/
theorem strictSquareRootClosure_criterion_tfae
    (hu : Order.IsStrongOrderUnit u) (hv : Order.IsStrongOrderUnit v)
    (ι : UnitalLatticeAddMonoidHom G H u v) (hι : Function.Injective ι)
    {s : UnitIntervalPseudoMV H v → UnitIntervalPseudoMV H v} (hs : IsStrictSquareRoot s) :
    List.TFAE
      [ IsStrictSquareRootClosure s (UnitIntervalPseudoMV.mapHom ι),
        ∀ h : H, ∃ (n : ℕ) (g : G), (2 ^ n) • h = ι g,
        ∀ x : UnitIntervalPseudoMV H v,
          ∃ (n : ℕ) (xs : Fin (2 ^ n) → UnitIntervalPseudoMV G u),
            (2 ^ n) • x.val = ∑ k : Fin (2 ^ n), ι (xs k).val ] := by
  have h12 : IsStrictSquareRootClosure s (UnitIntervalPseudoMV.mapHom ι) →
      ∀ h : H, ∃ (n : ℕ) (g : G), (2 ^ n) • h = ι g := fun hcl h ↦ by
    have hclD := isStrictSquareRootClosure_unitInterval_dyadicClosure hu
    let E := UnitIntervalPseudoMV.liftUnitalEquiv (isStrongOrderUnit_dyadicHullUnit hu) hv
      (hclD.equiv hcl)
    have hE_comp : E.toUnitalLatticeAddMonoidHom.comp (dyadicHullUnitalIncl G u) = ι := by
      apply UnitIntervalPseudoMV.unitalLatticeAddMonoidHom_ext_of_mapHom hu
      rw [UnitIntervalPseudoMV.mapHom_comp, ← UnitIntervalPseudoMV.toPseudoMVHom_mapEquiv,
        UnitIntervalPseudoMV.mapEquiv_liftUnitalEquiv]
      exact hclD.equiv_comp hcl
    let d : dyadicHullSubgroup G := E.symm h
    obtain ⟨n, g, hg⟩ := mem_dyadicHullSubgroup_iff.mp d.2
    have h1 := congrArg E (Subtype.ext hg : (2 ^ n) • d = dyadicHullUnitalIncl G u g)
    rw [map_nsmul, UnitalOrderAddMonoidIso.apply_symm_apply] at h1
    exact ⟨n, g, h1.trans (DFunLike.congr_fun hE_comp g)⟩
  have h23 : (∀ h : H, ∃ (n : ℕ) (g : G), (2 ^ n) • h = ι g) →
      ∀ x : UnitIntervalPseudoMV H v,
        ∃ (n : ℕ) (xs : Fin (2 ^ n) → UnitIntervalPseudoMV G u),
          (2 ^ n) • x.val = ∑ k : Fin (2 ^ n), ι (xs k).val := fun hdiv x ↦ by
    obtain ⟨n, g, hg⟩ := hdiv x.val
    have hι_le : ∀ {a b : G}, ι a ≤ ι b ↔ a ≤ b := fun {a b} ↦
      ⟨fun hab ↦ by rw [← sup_eq_right]; exact hι (by rw [map_sup, sup_eq_right.mpr hab]),
       fun hab ↦ OrderHomClass.mono ι hab⟩
    have hg0 : 0 ≤ g := hι_le.mp (by rw [map_zero, ← hg]; exact nsmul_nonneg x.val_nonneg _)
    have hgu : g ≤ (2 ^ n) • u :=
      hι_le.mp (by rw [map_nsmul, ι.map_unit, ← hg]; exact nsmul_le_nsmul_right x.val_le_unit _)
    obtain ⟨xs, hxs⟩ := exists_fin_sum_val_eq_of_le_nsmul_comm hu.nonneg hg0 hgu
    exact ⟨n, xs, by rw [hg, ← hxs, map_sum]⟩
  have h32 : (∀ x : UnitIntervalPseudoMV H v,
        ∃ (n : ℕ) (xs : Fin (2 ^ n) → UnitIntervalPseudoMV G u),
          (2 ^ n) • x.val = ∑ k : Fin (2 ^ n), ι (xs k).val) →
      ∀ h : H, ∃ (n : ℕ) (g : G), (2 ^ n) • h = ι g := fun hxs h ↦ by
    have hlist : ∀ l : List (UnitIntervalPseudoMV H v),
        ∃ (n : ℕ) (g : G), (2 ^ n) • (l.map UnitIntervalPseudoMV.val).sum = ι g := fun l ↦ by
      induction l with
      | nil => exact ⟨0, 0, by simp⟩
      | cons a t ih =>
        obtain ⟨m, xs, hxs_a⟩ := hxs a; obtain ⟨n, gt, hgt⟩ := ih
        refine ⟨m + n, (2 ^ n) • (∑ k : Fin (2 ^ m), (xs k).val) + (2 ^ m) • gt, ?_⟩
        rw [List.map_cons, List.sum_cons, smul_add, map_add, map_nsmul, map_nsmul, map_sum,
          pow_add_nsmul_left m n, pow_add_nsmul_right m n, hxs_a, hgt]
    have hnonneg : ∀ y : H, 0 ≤ y → ∃ (n : ℕ) (g : G), (2 ^ n) • y = ι g := fun y hy ↦
      let ⟨l, hl⟩ := UnitIntervalPseudoMV.exists_list_map_val_sum_eq hv hy; hl ▸ hlist l
    obtain ⟨m, g₁, hg₁⟩ := hnonneg h⁺ (posPart_nonneg h)
    obtain ⟨n, g₂, hg₂⟩ := hnonneg h⁻ (negPart_nonneg h)
    refine ⟨m + n, (2 ^ n) • g₁ - (2 ^ m) • g₂, ?_⟩
    rw [show h = h⁺ - h⁻ by rw [sub_eq_add_neg, add_comm, neg_negPart_add_posPart],
      smul_sub, map_sub, map_nsmul, map_nsmul, pow_add_nsmul_left m n, pow_add_nsmul_right m n,
      hg₁, hg₂]
  have h21 : (∀ h : H, ∃ (n : ℕ) (g : G), (2 ^ n) • h = ι g) →
      IsStrictSquareRootClosure s (UnitIntervalPseudoMV.mapHom ι) := fun hdiv ↦ by
    have hclD := isStrictSquareRootClosure_unitInterval_dyadicClosure hu
    obtain ⟨α, ⟨hα_inj, hα_comp, _⟩, _⟩ := hclD.existsUnique hs (UnitIntervalPseudoMV.mapHom ι)
      ((UnitIntervalPseudoMV.mapHom_injective_iff hu ι).mpr hι)
    have huH : Order.IsStrongOrderUnit (dyadicHullUnit u) := isStrongOrderUnit_dyadicHullUnit hu
    let F := UnitIntervalPseudoMV.liftUnitalHom huH α
    have hF_comp : F.comp (dyadicHullUnitalIncl G u) = ι := by
      apply UnitIntervalPseudoMV.unitalLatticeAddMonoidHom_ext_of_mapHom hu
      rw [UnitIntervalPseudoMV.mapHom_comp, UnitIntervalPseudoMV.mapHom_liftUnitalHom, hα_comp]
    have hF_surj : Function.Surjective F := fun h ↦ by
      obtain ⟨n, g, hg⟩ := hdiv h
      have hpow : ∀ (k : ℕ) (z : dyadicHullSubgroup G), ∃ d, (2 ^ k) • d = z := fun k ↦ by
        induction k with
        | zero => exact fun z ↦ ⟨z, by simp⟩
        | succ _ ih =>
          intro z
          obtain ⟨d₁, hd₁⟩ := isTwoDivisible_dyadicHullSubgroup G z
          obtain ⟨d₂, hd₂⟩ := ih d₁
          exact ⟨d₂, by rw [pow_succ, mul_nsmul, hd₂, hd₁]⟩
      obtain ⟨d, hd⟩ := hpow n (dyadicHullUnitalIncl G u g)
      refine ⟨d, (IsRepresentableLatticeGroup.nsmul_eq_nsmul_iff
        (pow_pos (by decide : 0 < 2) n)).mp ?_⟩
      rw [← map_nsmul F, hd, ← UnitalLatticeAddMonoidHom.comp_apply, hF_comp, hg]
    let e := PseudoMVEquiv.ofBijective α ⟨hα_inj, by
      rw [← UnitIntervalPseudoMV.mapHom_liftUnitalHom huH α]
      exact UnitIntervalPseudoMV.mapHom_surjective_of_surjective hF_surj⟩
    have hcomp_e : e.toPseudoMVHom.comp (UnitIntervalPseudoMV.mapHom (dyadicHullUnitalIncl G u)) =
        UnitIntervalPseudoMV.mapHom ι := PseudoMVHom.ext fun x ↦ DFunLike.congr_fun hα_comp x
    exact hcomp_e ▸ hclD.of_equiv_right e hs
  tfae_have 1 → 2 := h12; tfae_have 2 → 3 := h23; tfae_have 3 → 2 := h32; tfae_have 2 → 1 := h21
  tfae_finish

/-- Equivalence of conditions (1) and (2) in the repaired strict square root closure criterion. -/
theorem isStrictSquareRootClosure_iff_forall_exists_pow_two_nsmul
    (hu : Order.IsStrongOrderUnit u) (hv : Order.IsStrongOrderUnit v)
    (ι : UnitalLatticeAddMonoidHom G H u v) (hι : Function.Injective ι)
    {s : UnitIntervalPseudoMV H v → UnitIntervalPseudoMV H v} (hs : IsStrictSquareRoot s) :
    IsStrictSquareRootClosure s (UnitIntervalPseudoMV.mapHom ι) ↔
      ∀ h : H, ∃ (n : ℕ) (g : G), (2 ^ n) • h = ι g :=
  (strictSquareRootClosure_criterion_tfae hu hv ι hι hs).out 1 2

/-- Equivalence of conditions (1) and (3) in the repaired strict square root closure criterion. -/
theorem isStrictSquareRootClosure_iff_forall_exists_dyadic_sum
    (hu : Order.IsStrongOrderUnit u) (hv : Order.IsStrongOrderUnit v)
    (ι : UnitalLatticeAddMonoidHom G H u v) (hι : Function.Injective ι)
    {s : UnitIntervalPseudoMV H v → UnitIntervalPseudoMV H v} (hs : IsStrictSquareRoot s) :
    IsStrictSquareRootClosure s (UnitIntervalPseudoMV.mapHom ι) ↔
      ∀ x : UnitIntervalPseudoMV H v,
        ∃ (n : ℕ) (xs : Fin (2 ^ n) → UnitIntervalPseudoMV G u),
          (2 ^ n) • x.val = ∑ k : Fin (2 ^ n), ι (xs k).val :=
  (strictSquareRootClosure_criterion_tfae hu hv ι hι hs).out 1 3

/-- Equivalence of conditions (2) and (3) in the repaired strict square root closure criterion. -/
theorem forall_exists_pow_two_nsmul_iff_forall_exists_dyadic_sum
    (hu : Order.IsStrongOrderUnit u) (hv : Order.IsStrongOrderUnit v)
    (ι : UnitalLatticeAddMonoidHom G H u v) (hι : Function.Injective ι)
    {s : UnitIntervalPseudoMV H v → UnitIntervalPseudoMV H v} (hs : IsStrictSquareRoot s) :
    (∀ h : H, ∃ (n : ℕ) (g : G), (2 ^ n) • h = ι g) ↔
      ∀ x : UnitIntervalPseudoMV H v,
        ∃ (n : ℕ) (xs : Fin (2 ^ n) → UnitIntervalPseudoMV G u),
          (2 ^ n) • x.val = ∑ k : Fin (2 ^ n), ι (xs k).val :=
  (strictSquareRootClosure_criterion_tfae hu hv ι hι hs).out 2 3

end TheoremCriterion

section CorollaryRDP

/-- In `UnitIntervalPseudoMV G u`, if the group sum of a list of elements lies below `u`, then
their pseudo MV-algebra sum has the same underlying group element. -/
theorem val_list_sum_of_sum_le_unit {G : Type*} [AddGroup G] [Lattice G] [AddLeftMono G]
    [AddRightMono G] {u : G} [Fact (0 ≤ u)] :
    ∀ l : List (UnitIntervalPseudoMV G u),
      (l.map UnitIntervalPseudoMV.val).sum ≤ u →
      (l.sum).val = (l.map UnitIntervalPseudoMV.val).sum
  | [], _ => UnitIntervalPseudoMV.val_zero
  | a :: t, hle => by
    have ht_le : (t.map UnitIntervalPseudoMV.val).sum ≤ u := by
      rw [List.map_cons, List.sum_cons] at hle
      exact (le_add_of_nonneg_left a.val_nonneg).trans hle
    rw [List.sum_cons, List.map_cons, List.sum_cons, UnitIntervalPseudoMV.val_add,
      val_list_sum_of_sum_le_unit t ht_le]
    exact inf_eq_left.mpr (by simpa [List.map_cons, List.sum_cons] using hle)

variable {G H : Type u} [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G]
  [AddCommGroup H] [Lattice H] [IsOrderedAddMonoid H]
  {u : G} [Fact (0 ≤ u)] {w : H} [Fact (0 ≤ w)]

/-- Dyadic Riesz-decomposition representation of elements in a strict square root closure given
by a unital embedding `ι : UnitalLatticeAddMonoidHom G H u w` of abelian unital $\ell$-groups:
every `x : UnitIntervalPseudoMV H w` satisfies `2 ^ n • x.val = ∑ k, ι (xs k).val` and
`x = (List.ofFn fun k ↦ (strictHalf r)^[n] (mapHom ι (xs k))).sum`. -/
theorem exists_dyadic_sum_of_mem_strictSquareRootClosure
    (hu : Order.IsStrongOrderUnit u) (hw : Order.IsStrongOrderUnit w)
    (ι : UnitalLatticeAddMonoidHom G H u w)
    {r : UnitIntervalPseudoMV H w → UnitIntervalPseudoMV H w}
    (hcl : IsStrictSquareRootClosure r (UnitIntervalPseudoMV.mapHom ι))
    (x : UnitIntervalPseudoMV H w) :
    ∃ (n : ℕ) (xs : Fin (2 ^ n) → UnitIntervalPseudoMV G u),
      (2 ^ n) • x.val = ∑ k : Fin (2 ^ n), ι (xs k).val ∧
        x = (List.ofFn fun k : Fin (2 ^ n) ↦
          (strictHalf r)^[n] (UnitIntervalPseudoMV.mapHom ι (xs k))).sum := by
  have hι := (UnitIntervalPseudoMV.mapHom_injective_iff hu ι).mp hcl.injective
  obtain ⟨n, xs, hsum⟩ :=
    (isStrictSquareRootClosure_iff_forall_exists_dyadic_sum hu hw ι hι
      hcl.isStrictSquareRoot).mp hcl x
  refine ⟨n, xs, hsum, ?_⟩
  let f : Fin (2 ^ n) → UnitIntervalPseudoMV H w :=
    fun k ↦ (strictHalf r)^[n] (UnitIntervalPseudoMV.mapHom ι (xs k))
  have hsum_val : ((List.ofFn f).map UnitIntervalPseudoMV.val).sum = x.val := by
    rw [List.map_ofFn, List.sum_ofFn]
    refine (IsRepresentableLatticeGroup.nsmul_eq_nsmul_iff
      (pow_pos (by decide : 0 < 2) n)).mp ?_
    rw [Finset.smul_sum, hsum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change (2 ^ n) • (((strictHalf r)^[n] (UnitIntervalPseudoMV.mapHom ι (xs k))).val) =
      ι (xs k).val
    rw [pow_two_nsmul_val_strictHalf_iterate hcl.isStrictSquareRoot,
      UnitIntervalPseudoMV.val_mapHom_apply]
  exact UnitIntervalPseudoMV.ext
    (hsum_val.symm.trans (val_list_sum_of_sum_le_unit _ (hsum_val.symm ▸ x.val_le_unit)).symm)

/-- Dyadic Riesz-decomposition representation for any strict square root closure `(C, r, i)` of
`UnitIntervalPseudoMV G u`: every `x : C` is a finite MV-sum of `2 ^ n`-th dyadic halves of
elements from `UnitIntervalPseudoMV G u`, with matching dyadic sum in `UniversalGroup C`. -/
theorem exists_dyadic_sum_of_strictSquareRootClosure {C : Type u}
    (hu : Order.IsStrongOrderUnit u) [PseudoMVAlgebra C] {r : C → C}
    {i : PseudoMVHom (UnitIntervalPseudoMV G u) C} (hcl : IsStrictSquareRootClosure r i) (x : C) :
    ∃ (n : ℕ) (xs : Fin (2 ^ n) → UnitIntervalPseudoMV G u),
      x = (List.ofFn fun k : Fin (2 ^ n) ↦ (strictHalf r)^[n] (i (xs k))).sum ∧
        (2 ^ n) • (universalUnitIntervalEquiv C x).val =
          ((List.ofFn fun k : Fin (2 ^ n) ↦
            UnitIntervalPseudoMV.liftUnitalHom hu
              ((universalUnitIntervalEquiv C).toPseudoMVHom.comp i) (xs k).val)).sum := by
  have hclD := isStrictSquareRootClosure_unitInterval_dyadicClosure hu
  let e := hclD.equiv hcl
  obtain ⟨n, xs, hsum_g, hsum_mv⟩ := exists_dyadic_sum_of_mem_strictSquareRootClosure hu
    (isStrongOrderUnit_dyadicHullUnit hu) (dyadicHullUnitalIncl G u) hclD (e.symm x)
  refine ⟨n, xs, ?_, ?_⟩
  · have h1 := congrArg e hsum_mv
    rw [e.apply_symm_apply, list_sum_map_hom e, List.map_ofFn] at h1
    refine h1.trans (congrArg List.sum (congrArg List.ofFn (funext fun k ↦ ?_)))
    change e ((strictHalf (dyadicClosureRoot G u))^[n]
      (UnitIntervalPseudoMV.mapHom (dyadicHullUnitalIncl G u) (xs k))) = _
    rw [← PseudoMVEquiv.toPseudoMVHom_apply e, PseudoMVHom.map_strictHalf_iterate
      hclD.isStrictSquareRoot hcl.isStrictSquareRoot e.toPseudoMVHom]
    exact congrArg ((strictHalf r)^[n]) (hclD.equiv_apply_comp hcl (xs k))
  · let η := universalUnitIntervalEquiv C
    let Φ := UnitIntervalPseudoMV.liftUnitalHom (isStrongOrderUnit_dyadicHullUnit hu)
      (η.toPseudoMVHom.comp e.toPseudoMVHom)
    have hΦ_comp : Φ.comp (dyadicHullUnitalIncl G u) =
        UnitIntervalPseudoMV.liftUnitalHom hu (η.toPseudoMVHom.comp i) := by
      apply UnitIntervalPseudoMV.unitalLatticeAddMonoidHom_ext_of_mapHom hu
      rw [UnitIntervalPseudoMV.mapHom_comp, UnitIntervalPseudoMV.mapHom_liftUnitalHom,
        UnitIntervalPseudoMV.mapHom_liftUnitalHom, PseudoMVHom.comp_assoc, hclD.equiv_comp hcl]
    have hval : (η x).val = Φ (e.symm x).val := by
      have h1 := UnitIntervalPseudoMV.liftUnitalHom_val (isStrongOrderUnit_dyadicHullUnit hu)
        (η.toPseudoMVHom.comp e.toPseudoMVHom) (e.symm x)
      rw [PseudoMVHom.comp_apply, PseudoMVEquiv.toPseudoMVHom_apply,
        PseudoMVEquiv.toPseudoMVHom_apply, e.apply_symm_apply] at h1
      exact h1.symm
    rw [hval, ← map_nsmul Φ, hsum_g, ← List.sum_ofFn, list_sum_map_hom Φ, List.map_ofFn]
    exact congrArg List.sum (congrArg List.ofFn (funext fun k ↦
      DFunLike.congr_fun hΦ_comp (xs k).val))

/-- Exact set-equality formulation of the dyadic Riesz-decomposition theorem: the unit interval
`UnitIntervalPseudoMV H w` equals the union over `n : ℕ` of all `x` whose `2 ^ n`-multiple is a
sum of `2 ^ n` elements from `UnitIntervalPseudoMV G u`. -/
theorem univ_eq_iUnion_dyadic_sum_of_strictSquareRootClosure
    (hu : Order.IsStrongOrderUnit u) (hw : Order.IsStrongOrderUnit w)
    (ι : UnitalLatticeAddMonoidHom G H u w)
    {r : UnitIntervalPseudoMV H w → UnitIntervalPseudoMV H w}
    (hcl : IsStrictSquareRootClosure r (UnitIntervalPseudoMV.mapHom ι)) :
    (Set.univ : Set (UnitIntervalPseudoMV H w)) =
      ⋃ n : ℕ, {x : UnitIntervalPseudoMV H w |
        ∃ xs : Fin (2 ^ n) → UnitIntervalPseudoMV G u,
          (2 ^ n) • x.val = ∑ k : Fin (2 ^ n), ι (xs k).val} := by
  ext x
  simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
  obtain ⟨n, xs, hsum, _⟩ := exists_dyadic_sum_of_mem_strictSquareRootClosure hu hw ι hcl x
  exact ⟨n, xs, hsum⟩

end CorollaryRDP

section FiniteProducts

/-- Canonical isomorphism `UnitIntervalPseudoMV (∀ k, G k) u ≃ ∀ k, Γ(G k, u k)`. -/
def unitIntervalPiEquiv {κ : Type*} {G : κ → Type*} [∀ k, AddGroup (G k)] [∀ k, Lattice (G k)]
    [∀ k, AddLeftMono (G k)] [∀ k, AddRightMono (G k)]
    (u : ∀ k, G k) [∀ k, Fact (0 ≤ u k)] [Fact (0 ≤ u)] :
    PseudoMVEquiv (UnitIntervalPseudoMV (∀ k, G k) u) (∀ k, UnitIntervalPseudoMV (G k) (u k)) :=
  { toFun := fun x k ↦ ⟨x.val k, x.val_nonneg k, x.val_le_unit k⟩
    invFun := fun f ↦ ⟨fun k ↦ (f k).val, fun k ↦ (f k).val_nonneg, fun k ↦ (f k).val_le_unit⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_add' := fun _ _ ↦ funext fun _ ↦ UnitIntervalPseudoMV.ext rfl
    map_pNegL' := fun _ ↦ funext fun _ ↦ UnitIntervalPseudoMV.ext rfl
    map_pNegR' := fun _ ↦ funext fun _ ↦ UnitIntervalPseudoMV.ext rfl }

private def piPseudoMVEquiv {κ : Type*} {A B : κ → Type*} [∀ k, PseudoMVAlgebra (A k)]
    [∀ k, PseudoMVAlgebra (B k)] (e : ∀ k, PseudoMVEquiv (A k) (B k)) :
    PseudoMVEquiv (∀ k, A k) (∀ k, B k) :=
  { toFun := fun f k ↦ e k (f k)
    invFun := fun f k ↦ (e k).symm (f k)
    left_inv := fun f ↦ funext fun k ↦ (e k).symm_apply_apply (f k)
    right_inv := fun f ↦ funext fun k ↦ (e k).apply_symm_apply (f k)
    map_add' := fun a b ↦ funext fun k ↦ map_add (e k) (a k) (b k)
    map_pNegL' := fun a ↦ funext fun k ↦ map_pNegL (e k) (a k)
    map_pNegR' := fun a ↦ funext fun k ↦ map_pNegR (e k) (a k) }

private def prodBoolEquiv {A B : Type u} [instA : PseudoMVAlgebra A] [instB : PseudoMVAlgebra B]
    [inst : ∀ b : Bool, PseudoMVAlgebra (cond b A B)]
    (hT : inst true = instA) (hF : inst false = instB) :
    PseudoMVEquiv (A × B) (∀ b : Bool, cond b A B) :=
  { toFun := fun p b ↦ match b with | true => p.1 | false => p.2
    invFun := fun f ↦ (f true, f false)
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ funext fun b ↦ by cases b <;> rfl
    map_add' := fun x y ↦ funext fun b ↦ by
      cases b
      · change (x + y).2 = @HAdd.hAdd B B B (@instHAdd B (inst false).toAdd) x.2 y.2
        rw [hF]; rfl
      · change (x + y).1 = @HAdd.hAdd A A A (@instHAdd A (inst true).toAdd) x.1 y.1
        rw [hT]; rfl
    map_pNegL' := fun x ↦ funext fun b ↦ by
      cases b
      · change pNegL x.2 = @pNegL B (inst false) x.2; rw [hF]
      · change pNegL x.1 = @pNegL A (inst true) x.1; rw [hT]
    map_pNegR' := fun x ↦ funext fun b ↦ by
      cases b
      · change pNegR x.2 = @pNegR B (inst false) x.2; rw [hF]
      · change pNegR x.1 = @pNegR A (inst true) x.1; rw [hT] }

/-- Finite indexed direct products of commutative pseudo MV-algebras preserve strict square root
closures. -/
theorem strictSquareRootClosure_pi_of_finite {κ : Type v} [Finite κ]
    {M C : κ → Type u} [∀ k, PseudoMVAlgebra (M k)] [∀ k, PseudoMVAlgebra (C k)]
    (hcomm : ∀ k (x y : M k), x + y = y + x)
    {r : ∀ k, C k → C k} {i : ∀ k, PseudoMVHom (M k) (C k)}
    (hcl : ∀ k, IsStrictSquareRootClosure (r k) (i k)) :
    IsStrictSquareRootClosure (fun (f : ∀ k, C k) k ↦ r k (f k))
      (PseudoMVHom.pi fun k ↦ (i k).comp (PseudoMVHom.proj M k)) := by
  let _ : ∀ k, AddCommGroup (UniversalGroup (M k)) :=
    fun k ↦ UniversalGroup.toAddCommGroup (hcomm k)
  let _ : ∀ k, IsOrderedAddMonoid (UniversalGroup (M k)) :=
    fun _ ↦ { add_le_add_left := fun _ _ h c ↦ add_le_add_left h c }
  let G := fun k ↦ UniversalGroup (M k); let u := fun k ↦ universalUnit (M k)
  have hu : ∀ k, Order.IsStrongOrderUnit (u k) := fun k ↦ isStrongOrderUnit_universalUnit (M k)
  let H := fun k ↦ dyadicHullSubgroup (G k); let v := fun k ↦ dyadicHullUnit (u k)
  have hv : ∀ k, Order.IsStrongOrderUnit (v k) := fun k ↦ isStrongOrderUnit_dyadicHullUnit (hu k)
  have _ : Fact (0 ≤ u) := ⟨fun k ↦ (hu k).nonneg⟩
  have _ : Fact (0 ≤ v) := ⟨fun k ↦ Subtype.coe_le_coe.mp (hv k).nonneg⟩
  let ι : UnitalLatticeAddMonoidHom (∀ k, G k) (∀ k, H k) u v :=
    ⟨⟨⟨⟨fun g k ↦ dyadicHullUnitalIncl (G k) (u k) (g k), funext fun _ ↦ map_zero _⟩,
       fun _ _ ↦ funext fun _ ↦ map_add _ _ _⟩,
      fun _ _ ↦ funext fun _ ↦ map_sup _ _ _, fun _ _ ↦ funext fun _ ↦ map_inf _ _ _⟩,
     funext fun k ↦ (dyadicHullUnitalIncl (G k) (u k)).map_unit⟩
  have hι_inj : Function.Injective ι := fun _ _ hab ↦
    funext fun k ↦ dyadicHullUnitalIncl_injective (G k) (u k) (congrFun hab k)
  have hdiv_pi : IsTwoDivisible (∀ k, H k) := fun h ↦ by
    choose d hd using fun k ↦ isTwoDivisible_dyadicHullSubgroup (G k) (h k); exact ⟨d, funext hd⟩
  let sPi := divSquareRoot hdiv_pi (AddSubgroup.mem_center_iff.mpr fun _ ↦ add_comm _ _) (u := v)
  have hsPi : IsStrictSquareRoot sPi :=
    isStrictSquareRoot_divSquareRoot hdiv_pi (AddSubgroup.mem_center_iff.mpr fun _ ↦ add_comm _ _)
  have hcl_pi : IsStrictSquareRootClosure sPi (UnitIntervalPseudoMV.mapHom ι) := by
    rw [isStrictSquareRootClosure_iff_forall_exists_pow_two_nsmul
      (Order.IsStrongOrderUnit.pi_of_finite hu) (Order.IsStrongOrderUnit.pi_of_finite hv)
      ι hι_inj hsPi]
    intro h
    have _ : Fintype κ := Fintype.ofFinite κ
    choose n g hg using fun k ↦ mem_dyadicHullSubgroup_iff.mp (h k).2
    let N : ℕ := Finset.univ.sup n
    refine ⟨N, fun k ↦ (2 ^ (N - n k)) • g k, funext fun k ↦ Subtype.ext ?_⟩
    change (2 ^ N) • (h k).1 = LatticeDivisibleHull.coeLatticeAddMonoidHom (G k)
      ((2 ^ (N - n k)) • g k)
    rw [map_nsmul, ← hg k, ← mul_nsmul, ← pow_add,
      Nat.add_sub_of_le (Finset.le_sup (Finset.mem_univ k))]
  let eM := (piPseudoMVEquiv fun k ↦ universalUnitIntervalEquiv (M k)).trans
    (unitIntervalPiEquiv u).symm
  let eC := (unitIntervalPiEquiv v).trans (piPseudoMVEquiv fun k ↦
    ((isStrictSquareRootClosure_unitInterval_dyadicClosure (hu k)).of_equiv_left
      (universalUnitIntervalEquiv (M k))).equiv (hcl k))
  have hcl_tr := (hcl_pi.of_equiv_left eM).of_equiv_right eC
    (Pi.isStrictSquareRoot_pi_iff.mpr fun k ↦ (hcl k).isStrictSquareRoot)
  have hhom_eq : eC.toPseudoMVHom.comp ((UnitIntervalPseudoMV.mapHom ι).comp eM.toPseudoMVHom) =
      PseudoMVHom.pi fun k ↦ (i k).comp (PseudoMVHom.proj M k) :=
    PseudoMVHom.ext fun f ↦ funext fun k ↦
      ((isStrictSquareRootClosure_unitInterval_dyadicClosure (hu k)).of_equiv_left
        (universalUnitIntervalEquiv (M k))).equiv_apply_comp (hcl k) (f k)
  exact hhom_eq ▸ hcl_tr

/-- Binary direct products of commutative pseudo MV-algebras preserve strict square root
closures. -/
theorem strictSquareRootClosure_prod {M₁ M₂ C₁ C₂ : Type u}
    [PseudoMVAlgebra M₁] [PseudoMVAlgebra M₂] [PseudoMVAlgebra C₁] [PseudoMVAlgebra C₂]
    (hcomm₁ : ∀ x y : M₁, x + y = y + x) (hcomm₂ : ∀ x y : M₂, x + y = y + x)
    {r₁ : C₁ → C₁} {i₁ : PseudoMVHom M₁ C₁} {r₂ : C₂ → C₂} {i₂ : PseudoMVHom M₂ C₂}
    (hcl₁ : IsStrictSquareRootClosure r₁ i₁) (hcl₂ : IsStrictSquareRootClosure r₂ i₂) :
    IsStrictSquareRootClosure (Prod.map r₁ r₂)
      (PseudoMVHom.prod (i₁.comp (PseudoMVHom.fst M₁ M₂)) (i₂.comp (PseudoMVHom.snd M₁ M₂))) := by
  let _ : ∀ b : Bool, PseudoMVAlgebra (cond b M₁ M₂) := fun | true => ‹_› | false => ‹_›
  let _ : ∀ b : Bool, PseudoMVAlgebra (cond b C₁ C₂) := fun | true => ‹_› | false => ‹_›
  let rB : ∀ b : Bool, cond b C₁ C₂ → cond b C₁ C₂ := fun | true => r₁ | false => r₂
  let iB : ∀ b : Bool, PseudoMVHom (cond b M₁ M₂) (cond b C₁ C₂) := fun | true => i₁ | false => i₂
  have hpi := strictSquareRootClosure_pi_of_finite (fun | true => hcomm₁ | false => hcomm₂)
    (r := rB) (i := iB) (fun | true => hcl₁ | false => hcl₂)
  let eM := prodBoolEquiv (A := M₁) (B := M₂) rfl rfl
  let eC := (prodBoolEquiv (A := C₁) (B := C₂) rfl rfl).symm
  have htr := (hpi.of_equiv_left eM).of_equiv_right eC
    (Prod.isStrictSquareRoot_prod_iff.mpr ⟨hcl₁.isStrictSquareRoot, hcl₂.isStrictSquareRoot⟩)
  have hhom : eC.toPseudoMVHom.comp
      ((PseudoMVHom.pi fun b ↦ (iB b).comp (PseudoMVHom.proj (fun b : Bool ↦ cond b M₁ M₂) b)).comp
        eM.toPseudoMVHom) =
      PseudoMVHom.prod (i₁.comp (PseudoMVHom.fst M₁ M₂)) (i₂.comp (PseudoMVHom.snd M₁ M₂)) :=
    PseudoMVHom.ext fun _ ↦ rfl
  exact hhom ▸ htr

end FiniteProducts

end Papers.arxiv_2306_06114
