module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Henning Krause, "An analogue of Stone duality via support", arXiv:2307.12391 (July 23, 2023;
J. Pure Appl. Algebra, 2024, https://doi.org/10.1016/j.jpaa.2024.107621),
https://arxiv.org/abs/2307.12391v1. Original paper copyright (c) 2023 Henning Krause, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.AlgebraicTopology.ChromaticHomotopy.BalmerSupport
public import PaperLib.AlgebraicTopology.ChromaticHomotopy.ThickIdeal
public import Papers.arxiv_2307_12391.BoundedLatticesAndHochster

/-!
# Posets of Principal Thick Subcategories and Radical Thick Tensor Ideals

This module formalizes the lattice-theoretic classification of thick subcategories and radical
thick tensor ideals of pretriangulated and (not necessarily symmetric) tensor-pretriangulated
categories via order ideals of principal-object quotients.

1. **Join-semilattice of thick equivalence classes (`ThickClassPoset T`)**: for a pretriangulated
   category `T`, identifying objects `X, Y : T` with the same principal thick subcategory
   `ObjectProperty.principalThick X = ObjectProperty.principalThick Y` yields a join-semilattice
   `ThickClassPoset T` with bottom `thickClass 0` and join `thickClass X ⊔ thickClass Y =
   thickClass (X ⊞ Y)`, order-isomorphic to `PrincipalThickSubcategory T`, whose ideal lattice
   `Order.Ideal (ThickClassPoset T)` is order-isomorphic to `ThickSubcategory T`
   (`thickSubcategoryOrderIsoIdeal`).
2. **Non-symmetric radical thick tensor ideals and `TensorTriangulatedLattice T`**: for a monoidal
   pretriangulated category `(T, ⊗)` whose left and right tensor functors preserve distinguished
   triangles (`IsTensorPretriangulated T`, with **no** braiding or symmetry assumption), every
   radical thick tensor ideal `P` satisfies `P (X ⊗ Y) ↔ P (Y ⊗ X)`, and preimages along
   `tensorLeft Z` and `tensorRight Y` remain radical thick tensor ideals. Consequently,
   `principalRadicalThick X ⊓ principalRadicalThick Y = principalRadicalThick (X ⊗ Y)`, the
   quotient `TensorTriangulatedLattice T` of objects modulo `principalRadicalThick` equality is a
   bounded distributive lattice, and `RadicalThickTensorIdeal T ≃o Order.Ideal
   (TensorTriangulatedLattice T)` (`radicalThickTensorIdealOrderIsoIdeal`).
3. **Coherent-frame and spectral consequences**: transporting along
   `radicalThickTensorIdealOrderIsoIdeal` equips `RadicalThickTensorIdeal T` with `Order.Frame`
   and `Order.IsCoherentFrame` structures, identifies compact elements with principal radical thick
   tensor ideals, establishes the homeomorphism
   `PrimeIdealSpectrum (TensorTriangulatedLattice T) ≃ₜ BalmerSpectrum T` (making
   `BalmerSpectrum T` a `SpectralSpace` without symmetry of `⊗`), and yields the open-set order
   isomorphism `RadicalThickTensorIdeal T ≃o Opens (HochsterDual (TensorTriangulatedLattice T))`.
4. **Intended-domain non-vacuity witnesses**: on `PeriodicVectorCat ℚ × PeriodicVectorCat ℚ`,
   `TensorTriangulatedLattice` is nontrivial and non-linear, exhibiting the strict chain
   `⊥ < radicalClass (𝟙_ _, 0) < ⊤` and incomparable idempotents `(𝟙_ _, 0)` and `(0, 𝟙_ _)`.

## Main declarations

- `Papers.arxiv_2307_12391.thickEquivSetoid`,
  `Papers.arxiv_2307_12391.ThickClassPoset`,
  `Papers.arxiv_2307_12391.thickClass`,
  `Papers.arxiv_2307_12391.thickClassOrderIsoPrincipal`,
  `Papers.arxiv_2307_12391.thickSubcategoryOrderIsoIdeal`: join-semilattice
  $L(\mathcal{T})$ of thick equivalence classes and lattice isomorphism
  $\mathrm{Thick}(\mathcal{T}) \simeq \mathrm{Id}(L(\mathcal{T}))$.
- `Papers.arxiv_2307_12391.radicalThickClosure`,
  `Papers.arxiv_2307_12391.principalRadicalThick`,
  `Papers.arxiv_2307_12391.RadicalThickTensorIdeal`,
  `Papers.arxiv_2307_12391.prop_tensor_comm_of_isRadicalTensorIdeal`,
  `Papers.arxiv_2307_12391.instIsRadicalTensorIdealInverseImageTensorLeft`,
  `Papers.arxiv_2307_12391.instIsRadicalTensorIdealInverseImageTensorRight`,
  `Papers.arxiv_2307_12391.principalRadicalThick_inf`,
  `Papers.arxiv_2307_12391.principalRadicalThick_biprod`: radical thick tensor
  closure, bundled radical thick tensor ideals, symmetry-free tensor commutativity in radical
  ideals, and intersection identity $\langle X \rangle \cap \langle Y \rangle =
  \langle X \otimes Y \rangle$.
- `Papers.arxiv_2307_12391.radicalTensorSetoid`,
  `Papers.arxiv_2307_12391.TensorTriangulatedLattice`,
  `Papers.arxiv_2307_12391.radicalClass`,
  `Papers.arxiv_2307_12391.instDistribLatticeTensorTriangulatedLattice`,
  `Papers.arxiv_2307_12391.instBoundedOrderTensorTriangulatedLattice`,
  `Papers.arxiv_2307_12391.radicalThickTensorIdealOrderIsoIdeal`: bounded
  distributive lattice $L(\mathcal{T}, \otimes)$ and ideal-lattice identification.
- `Papers.arxiv_2307_12391.instFrameRadicalThickTensorIdeal`,
  `Papers.arxiv_2307_12391.instIsCoherentFrameRadicalThickTensorIdeal`,
  `RadicalThickTensorIdeal.isCompactElement_iff_exists_ofObj`,
  `Papers.arxiv_2307_12391.primeIdealSpectrumHomeomorphBalmerSpectrum`,
  `Papers.arxiv_2307_12391.instSpectralSpaceBalmerSpectrum`,
  `Papers.arxiv_2307_12391.radicalThickTensorIdealOrderIsoOpensHochsterDual`:
  coherent frame structure on radical thick tensor ideals and spectral/open-set identifications.
- `Papers.arxiv_2307_12391.bot_lt_radicalClass_unit_zero_ratProd`,
  `Papers.arxiv_2307_12391.radicalClass_unit_zero_lt_top_ratProd`,
  `Papers.arxiv_2307_12391.instNontrivialTensorTriangulatedLatticeRatProd`:
  concrete non-vacuity witnesses on `PeriodicVectorCat ℚ × PeriodicVectorCat ℚ`.

## Source correspondence

From Henning Krause, "An analogue of Stone duality via support" (`arXiv:2307.12391v1`,
`main.tex`, Section 6, lines 647–735):
- Opening construction (lines 649–658): `thickEquivSetoid`, `ThickClassPoset`, `thickClass`,
  `ThickClassPoset.instSemilatticeSup`, `ThickClassPoset.instOrderBot`,
  `thickClassOrderIsoPrincipal`.
- Lemma (`\label{le:thick}`, lines 659–669): `thickSubcategoryOrderIsoIdeal`,
  `mem_thickSubcategoryOrderIsoIdeal_iff`, `mem_thickSubcategoryOrderIsoIdeal_symm_iff`.
- Radical thick tensor ideals and $L(\mathcal{T}, \otimes)$ (lines 671–685): `radicalThickClosure`,
  `principalRadicalThick`, `RadicalThickTensorIdeal`, `radicalTensorSetoid`,
  `TensorTriangulatedLattice`, `radicalClass`.
- Lemma (`\label{le:tensor}`, lines 687–697): `prop_tensor_comm_of_isRadicalTensorIdeal`,
  `instIsRadicalTensorIdealInverseImageTensorLeft`,
  `instIsRadicalTensorIdealInverseImageTensorRight`, `principalRadicalThick_inf`.
- Proposition (`\label{pr:L(T)}`, lines 701–716): `principalRadicalThick_biprod`,
  `instDistribLatticeTensorTriangulatedLattice`, `instBoundedOrderTensorTriangulatedLattice`,
  `radicalThickTensorIdealOrderIsoIdeal`.
- Consequences (lines 718–723): `instFrameRadicalThickTensorIdeal`,
  `instIsCoherentFrameRadicalThickTensorIdeal`, `primeIdealSpectrumHomeomorphBalmerSpectrum`,
  `instSpectralSpaceBalmerSpectrum`, `radicalThickTensorIdealOrderIsoOpensHochsterDual`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_12391

open CategoryTheory CategoryTheory.Triangulated Limits MonoidalCategory
open Pretriangulated ZeroObject
open scoped Papers.arxiv_2307_12391

universe v u

/-! ### 1. Poset of thick equivalence classes and `ThickSubcategory T ≃o Order.Ideal` -/

section ThickSubcategories

variable (T : Type u) [Category.{v} T] [HasZeroObject T] [HasShift T ℤ] [Preadditive T]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]

/-- Setoid on objects of a pretriangulated category `T` identifying `X` and `Y` when they generate
the same principal thick subcategory (`ObjectProperty.principalThick X =
ObjectProperty.principalThick Y`). -/
def thickEquivSetoid : Setoid T where
  r X Y := ObjectProperty.principalThick X = ObjectProperty.principalThick Y
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

variable {T}

/-- Unfolding characterization of `thickEquivSetoid T`. -/
theorem thickEquivSetoid_rel_iff (X Y : T) :
    (thickEquivSetoid T).r X Y ↔
      ObjectProperty.principalThick X = ObjectProperty.principalThick Y := Iff.rfl

variable (T) in
/-- The quotient poset $L(\mathcal{T}) = \mathrm{Ob}\,\mathcal{T}/{\sim}$ of objects of `T` modulo
equality of principal thick subcategories. -/
def ThickClassPoset : Type u := _root_.Quotient (thickEquivSetoid T)

/-- Equivalence class $[X] \in L(\mathcal{T})$ of an object `X : T` in `ThickClassPoset T`. -/
def thickClass (X : T) : ThickClassPoset T := _root_.Quotient.mk (thickEquivSetoid T) X

/-- Definitional unfolding of `thickClass`. -/
theorem thickClass_def (X : T) : thickClass X = _root_.Quotient.mk (thickEquivSetoid T) X := rfl

@[simp, grind =] theorem thickClass_eq_thickClass_iff {X Y : T} :
    thickClass X = thickClass Y ↔
      ObjectProperty.principalThick X = ObjectProperty.principalThick Y := _root_.Quotient.eq

/-- Every element of `ThickClassPoset T` is of the form `thickClass X` for some `X : T`. -/
theorem thickClass_surjective : Function.Surjective (thickClass (T := T)) :=
  _root_.Quotient.mk_surjective

/-- Isomorphic objects define the same class in `ThickClassPoset T`. -/
theorem thickClass_iso {X Y : T} (e : X ≅ Y) : thickClass X = thickClass Y :=
  thickClass_eq_thickClass_iff.mpr (ObjectProperty.principalThick_iso e)

@[simp, grind =] theorem thickClass_shift (X : T) (n : ℤ) : thickClass (X⟦n⟧) = thickClass X :=
  thickClass_eq_thickClass_iff.mpr (ObjectProperty.principalThick_shift X n)

namespace ThickClassPoset

/-- Underlying bundled `PrincipalThickSubcategory T` attached to a class in `ThickClassPoset T`. -/
def toPrincipal (c : ThickClassPoset T) : PrincipalThickSubcategory T :=
  _root_.Quotient.lift PrincipalThickSubcategory.ofObj
    (fun X Y h ↦ PrincipalThickSubcategory.ext fun W ↦ by
      rw [PrincipalThickSubcategory.carrier_ofObj, PrincipalThickSubcategory.carrier_ofObj,
        (thickEquivSetoid_rel_iff X Y).mp h]) c

@[simp, grind =] theorem toPrincipal_thickClass (X : T) :
    toPrincipal (thickClass X) = PrincipalThickSubcategory.ofObj X := rfl

/-- `ThickClassPoset.toPrincipal` is injective. -/
theorem toPrincipal_injective : Function.Injective (toPrincipal (T := T)) := by
  intro c₁ c₂ h
  induction c₁ using _root_.Quotient.ind with | _ X =>
  induction c₂ using _root_.Quotient.ind with | _ Y =>
  exact thickClass_eq_thickClass_iff.mpr (congrArg PrincipalThickSubcategory.carrier h)

/-- Join-semilattice (and inclusion partial order) structure on `ThickClassPoset T`, with binary
join given on representatives by binary biproducts `[X] ⊔ [Y] = [X ⊞ Y]`. -/
noncomputable instance instSemilatticeSup : SemilatticeSup (ThickClassPoset T) :=
  let po : PartialOrder (ThickClassPoset T) := PartialOrder.lift toPrincipal toPrincipal_injective
  { po with
    sup := _root_.Quotient.lift₂ (fun X Y : T ↦ thickClass (X ⊞ Y)) fun X₁ Y₁ X₂ Y₂ hX hY ↦
      thickClass_eq_thickClass_iff.mpr <| by
        rw [ObjectProperty.principalThick_biprod, ObjectProperty.principalThick_biprod,
          (thickEquivSetoid_rel_iff X₁ X₂).mp hX, (thickEquivSetoid_rel_iff Y₁ Y₂).mp hY]
    le_sup_left := fun c₁ c₂ ↦ by
      refine _root_.Quotient.inductionOn₂ c₁ c₂ fun X Y ↦ ?_
      change PrincipalThickSubcategory.ofObj X ≤ PrincipalThickSubcategory.ofObj (X ⊞ Y)
      rw [PrincipalThickSubcategory.ofObj_biprod]; exact le_sup_left
    le_sup_right := fun c₁ c₂ ↦ by
      refine _root_.Quotient.inductionOn₂ c₁ c₂ fun X Y ↦ ?_
      change PrincipalThickSubcategory.ofObj Y ≤ PrincipalThickSubcategory.ofObj (X ⊞ Y)
      rw [PrincipalThickSubcategory.ofObj_biprod]; exact le_sup_right
    sup_le := fun c₁ c₂ c₃ h₁ h₂ ↦ by
      induction c₁ using _root_.Quotient.ind with | _ X =>
      induction c₂ using _root_.Quotient.ind with | _ Y =>
      induction c₃ using _root_.Quotient.ind with | _ Z =>
      change PrincipalThickSubcategory.ofObj (X ⊞ Y) ≤ PrincipalThickSubcategory.ofObj Z
      rw [PrincipalThickSubcategory.ofObj_biprod]; exact sup_le h₁ h₂ }

/-- Bottom element `⊥ = thickClass 0` on `ThickClassPoset T`. -/
noncomputable instance instOrderBot : OrderBot (ThickClassPoset T) where
  bot := thickClass (0 : T)
  bot_le c := by
    refine _root_.Quotient.inductionOn c fun X ↦ ?_
    change PrincipalThickSubcategory.ofObj (0 : T) ≤ PrincipalThickSubcategory.ofObj X
    rw [PrincipalThickSubcategory.ofObj_zero]; exact bot_le

end ThickClassPoset

@[simp, grind =] theorem thickClass_le_thickClass_iff {X Y : T} :
    thickClass X ≤ thickClass Y ↔
      ObjectProperty.principalThick X ≤ ObjectProperty.principalThick Y :=
  PrincipalThickSubcategory.carrier_le_carrier_iff.symm

@[simp, grind =] theorem thickClass_zero : thickClass (0 : T) = ⊥ := rfl

@[simp, grind =] theorem thickClass_eq_bot_iff {X : T} : thickClass X = ⊥ ↔ IsZero X := by
  rw [← thickClass_zero, thickClass_eq_thickClass_iff, ObjectProperty.principalThick_zero_eq_isZero]
  exact ⟨fun h ↦ h ▸ ObjectProperty.prop_principalThick_self X,
    ObjectProperty.principalThick_of_isZero⟩

@[simp, grind =] theorem thickClass_biprod (X Y : T) :
    thickClass (X ⊞ Y) = thickClass X ⊔ thickClass Y := rfl

variable (T) in
/-- Order isomorphism identifying `ThickClassPoset T` with `PrincipalThickSubcategory T`. -/
noncomputable def thickClassOrderIsoPrincipal :
    ThickClassPoset T ≃o PrincipalThickSubcategory T where
  toFun := ThickClassPoset.toPrincipal
  invFun A := thickClass A.exists_gen.choose
  left_inv c := by
    induction c using _root_.Quotient.ind with | _ X =>
    exact (thickClass_eq_thickClass_iff.mpr
      (PrincipalThickSubcategory.ofObj X).exists_gen.choose_spec).symm
  right_inv A := PrincipalThickSubcategory.ext fun W ↦ by
    change ObjectProperty.principalThick A.exists_gen.choose W ↔ A.carrier W
    rw [← A.exists_gen.choose_spec]
  map_rel_iff' := Iff.rfl

/-- Definitional unfolding of `thickClassOrderIsoPrincipal` on `thickClass X`. -/
theorem thickClassOrderIsoPrincipal_def (X : T) :
    thickClassOrderIsoPrincipal T (thickClass X) = PrincipalThickSubcategory.ofObj X := rfl

@[simp, grind =] theorem thickClassOrderIsoPrincipal_apply_thickClass (X : T) :
    thickClassOrderIsoPrincipal T (thickClass X) = PrincipalThickSubcategory.ofObj X := rfl

@[simp, grind =] theorem thickClassOrderIsoPrincipal_symm_ofObj (X : T) :
    (thickClassOrderIsoPrincipal T).symm (PrincipalThickSubcategory.ofObj X) = thickClass X :=
  (thickClassOrderIsoPrincipal T).symm_apply_eq.mpr rfl

variable (T) in
/-- Lattice isomorphism $\mathrm{Thick}(\mathcal{T}) \simeq \mathrm{Id}(L(\mathcal{T}))$ sending a
thick subcategory `S` of `T` to the order ideal `{[X] | X ∈ S}` of `ThickClassPoset T`, with inverse
sending an ideal `I` to `{X : T | [X] ∈ I}`. -/
def thickSubcategoryOrderIsoIdeal :
    ThickSubcategory T ≃o Order.Ideal (ThickClassPoset T) where
  toEquiv :=
    { toFun := fun S ↦
        { carrier := {c : ThickClassPoset T | ∃ X ∈ S, c = thickClass X}
          lower' := by
            intro c₁ c₂ hle ⟨Y, hYS, hEq⟩
            subst hEq
            revert hle
            refine _root_.Quotient.inductionOn c₂ fun X hle ↦ ?_
            have hXY : ObjectProperty.principalThick X ≤ S.carrier :=
              (thickClass_le_thickClass_iff.mp hle).trans
                (ObjectProperty.principalThick_le_iff.mpr (hYS : S.carrier Y))
            exact ⟨X, hXY X (ObjectProperty.prop_principalThick_self X), rfl⟩
          nonempty' := ⟨⊥, 0, S.zero_mem, thickClass_zero.symm⟩
          directed' := by
            rintro _ ⟨X, hXS, rfl⟩ _ ⟨Y, hYS, rfl⟩
            refine ⟨thickClass (X ⊞ Y), ⟨X ⊞ Y, (S.biprod_mem_iff X Y).mpr ⟨hXS, hYS⟩, rfl⟩,
              ?_, ?_⟩
            · rw [thickClass_biprod]; exact le_sup_left
            · rw [thickClass_biprod]; exact le_sup_right }
      invFun := fun I ↦
        { val := fun X : T ↦ thickClass X ∈ I
          property :=
            { exists_zero := ⟨0, isZero_zero T, by rw [thickClass_zero]; exact I.bot_mem⟩
              isStableUnderShiftBy := fun n ↦
                { le_shift := fun X hX ↦ by
                    rw [ObjectProperty.prop_shift_iff]
                    rwa [thickClass_shift] }
              of_retract := fun {X Y} r hY ↦ I.lower (thickClass_le_thickClass_iff.mpr <|
                ObjectProperty.principalThick_le_iff.mpr <|
                  (ObjectProperty.principalThick Y).prop_of_retract r
                    (ObjectProperty.prop_principalThick_self Y)) hY
              toIsTriangulatedClosed₂ := by
                have : ObjectProperty.IsClosedUnderIsomorphisms (fun X : T ↦ thickClass X ∈ I) :=
                  { of_iso := fun e hX ↦ by rwa [← thickClass_iso e] }
                refine ObjectProperty.IsTriangulatedClosed₂.mk' fun Δ hΔ h₁ h₃ ↦ ?_
                have hsup : thickClass (Δ.obj₁ ⊞ Δ.obj₃) ∈ I := by
                  rw [thickClass_biprod]; exact I.sup_mem h₁ h₃
                refine I.lower (thickClass_le_thickClass_iff.mpr ?_) hsup
                have hbip := (ObjectProperty.prop_biprod_iff_of_isThick
                  (ObjectProperty.principalThick (Δ.obj₁ ⊞ Δ.obj₃)) Δ.obj₁ Δ.obj₃).mp
                  (ObjectProperty.prop_principalThick_self (Δ.obj₁ ⊞ Δ.obj₃))
                exact ObjectProperty.principalThick_le_iff.mpr
                  ((ObjectProperty.principalThick (Δ.obj₁ ⊞ Δ.obj₃)).ext_of_isTriangulatedClosed₂
                    Δ hΔ hbip.1 hbip.2) } }
      left_inv := fun S ↦ ThickSubcategory.ext fun X ↦ by
        change (∃ W ∈ S, thickClass X = thickClass W) ↔ X ∈ S
        refine ⟨fun ⟨W, hWS, heq⟩ ↦ ?_, fun hXS ↦ ⟨X, hXS, rfl⟩⟩
        have : S.carrier.IsThick := S.property
        exact ((thickClass_eq_thickClass_iff.mp heq).le.trans
          (ObjectProperty.principalThick_le_iff.mpr (hWS : S.carrier W))) X
          (ObjectProperty.prop_principalThick_self X)
      right_inv := fun I ↦ by
        ext c
        induction c using _root_.Quotient.ind with | _ X =>
        change (∃ W, thickClass W ∈ I ∧ thickClass X = thickClass W) ↔ thickClass X ∈ I
        exact ⟨fun ⟨_, hWI, heq⟩ ↦ heq ▸ hWI, fun hXI ↦ ⟨X, hXI, rfl⟩⟩ }
  map_rel_iff' {S₁ S₂} := by
    refine ⟨fun h X hX₁ ↦ ?_, fun h {c} ⟨X, hX₁, hEq⟩ ↦ ⟨X, h hX₁, hEq⟩⟩
    obtain ⟨W, hW₂, heq⟩ := h ⟨X, hX₁, rfl⟩
    have : S₂.carrier.IsThick := S₂.property
    exact ((thickClass_eq_thickClass_iff.mp heq).le.trans
      (ObjectProperty.principalThick_le_iff.mpr (hW₂ : S₂.carrier W))) X
      (ObjectProperty.prop_principalThick_self X)

@[simp, grind =]
theorem mem_thickSubcategoryOrderIsoIdeal_iff (S : ThickSubcategory T) (c : ThickClassPoset T) :
    c ∈ thickSubcategoryOrderIsoIdeal T S ↔ ∃ X ∈ S, c = thickClass X := Iff.rfl

@[simp, grind =]
theorem mem_thickSubcategoryOrderIsoIdeal_symm_iff
    (I : Order.Ideal (ThickClassPoset T)) (X : T) :
    X ∈ (thickSubcategoryOrderIsoIdeal T).symm I ↔ thickClass X ∈ I := Iff.rfl

end ThickSubcategories

/-! ### 2. Radical thick tensor closure, `RadicalThickTensorIdeal`, and non-symmetric tensor
commutativity -/

section RadicalClosureAndIdeals

variable {T : Type u} [Category.{v} T] [HasZeroObject T] [Preadditive T] [HasShift T ℤ]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T] [MonoidalCategory T]

/-- Arbitrary set infima of radical thick tensor ideals are radical thick tensor ideals. -/
theorem isRadicalTensorIdeal_sInf {𝒮 : Set (ObjectProperty T)}
    (h𝒮 : ∀ P ∈ 𝒮, P.IsRadicalTensorIdeal) : (sInf 𝒮).IsRadicalTensorIdeal := by
  rw [sInf_eq_iInf]
  have (P : 𝒮) : P.1.IsRadicalTensorIdeal := h𝒮 P.1 P.2
  simpa [iInf_subtype] using (inferInstance : (⨅ P : 𝒮, P.1).IsRadicalTensorIdeal)

/-- The **radical thick tensor closure** of an object property `S` on `T`: the intersection of all
radical thick tensor ideals of `T` containing `S`. -/
def radicalThickClosure (S : ObjectProperty T) : ObjectProperty T :=
  sInf {P : ObjectProperty T | S ≤ P ∧ P.IsRadicalTensorIdeal}

/-- Definitional unfolding of `radicalThickClosure`. -/
theorem radicalThickClosure_def (S : ObjectProperty T) :
    radicalThickClosure S = sInf {P : ObjectProperty T | S ≤ P ∧ P.IsRadicalTensorIdeal} := rfl

/-- Pointwise characterization of membership in `radicalThickClosure S`. -/
theorem prop_radicalThickClosure_iff (S : ObjectProperty T) (X : T) :
    radicalThickClosure S X ↔ ∀ P : ObjectProperty T, S ≤ P → P.IsRadicalTensorIdeal → P X := by
  simp [radicalThickClosure]

/-- `radicalThickClosure S` is a radical thick tensor ideal for every `S : ObjectProperty T`. -/
instance instIsRadicalTensorIdealRadicalThickClosure (S : ObjectProperty T) :
    (radicalThickClosure S).IsRadicalTensorIdeal :=
  isRadicalTensorIdeal_sInf fun _ hP ↦ hP.2

/-- Every object property is contained in its `radicalThickClosure`. -/
theorem le_radicalThickClosure (S : ObjectProperty T) : S ≤ radicalThickClosure S :=
  fun X hX ↦ (prop_radicalThickClosure_iff S X).mpr fun _ hSP _ ↦ hSP X hX

@[simp, grind =] theorem radicalThickClosure_le_iff {S P : ObjectProperty T}
    [P.IsRadicalTensorIdeal] : radicalThickClosure S ≤ P ↔ S ≤ P :=
  ⟨(le_radicalThickClosure S).trans,
    fun hSP X hX ↦ (prop_radicalThickClosure_iff S X).mp hX P hSP inferInstance⟩

/-- Monotonicity of `radicalThickClosure`. -/
theorem radicalThickClosure_mono {S₁ S₂ : ObjectProperty T} (h : S₁ ≤ S₂) :
    radicalThickClosure S₁ ≤ radicalThickClosure S₂ :=
  radicalThickClosure_le_iff.mpr (h.trans (le_radicalThickClosure S₂))

@[simp, grind =] theorem radicalThickClosure_eq_self (P : ObjectProperty T)
    [P.IsRadicalTensorIdeal] : radicalThickClosure P = P :=
  le_antisymm (radicalThickClosure_le_iff.mpr le_rfl) (le_radicalThickClosure P)

@[grind =] theorem radicalThickClosure_idem (S : ObjectProperty T) :
    radicalThickClosure (radicalThickClosure S) = radicalThickClosure S :=
  radicalThickClosure_eq_self (radicalThickClosure S)

@[simp, grind =] theorem radicalThickClosure_bot :
    radicalThickClosure (⊥ : ObjectProperty T) = radicalThickClosure (IsZero (C := T)) :=
  le_antisymm (radicalThickClosure_le_iff.mpr bot_le)
    (radicalThickClosure_le_iff.mpr fun _ hZ ↦ ObjectProperty.prop_of_isZero _ hZ)

/-- The **principal radical thick tensor ideal** $\langle X \rangle$ generated by `X : T`. -/
def principalRadicalThick (X : T) : ObjectProperty T := radicalThickClosure (fun W ↦ W = X)

/-- Definitional unfolding of `principalRadicalThick`. -/
theorem principalRadicalThick_def (X : T) :
    principalRadicalThick X = radicalThickClosure (fun W ↦ W = X) := rfl

/-- `principalRadicalThick X` is a radical thick tensor ideal. -/
instance instIsRadicalTensorIdealPrincipalRadicalThick (X : T) :
    (principalRadicalThick X).IsRadicalTensorIdeal :=
  inferInstanceAs (radicalThickClosure (fun W ↦ W = X)).IsRadicalTensorIdeal

@[simp] theorem prop_principalRadicalThick_self (X : T) : principalRadicalThick X X :=
  le_radicalThickClosure (fun W ↦ W = X) X rfl

/-- Universal property of `principalRadicalThick X`: it is contained in a radical thick tensor
ideal `P` if and only if `P X` holds. -/
@[simp, grind =] theorem principalRadicalThick_le_iff {X : T} {P : ObjectProperty T}
    [P.IsRadicalTensorIdeal] : principalRadicalThick X ≤ P ↔ P X := by
  rw [principalRadicalThick_def, radicalThickClosure_le_iff]
  exact ⟨fun h ↦ h X rfl, fun h _ hW ↦ hW ▸ h⟩

/-- Any zero object generates `radicalThickClosure (IsZero (C := T))`. -/
theorem principalRadicalThick_of_isZero {Z : T} (hZ : IsZero Z) :
    principalRadicalThick Z = radicalThickClosure (IsZero (C := T)) :=
  le_antisymm (principalRadicalThick_le_iff.mpr (le_radicalThickClosure _ Z hZ))
    (radicalThickClosure_le_iff.mpr fun _ hW ↦ ObjectProperty.prop_of_isZero _ hW)

@[simp, grind =] theorem principalRadicalThick_zero :
    principalRadicalThick (0 : T) = radicalThickClosure (IsZero (C := T)) :=
  principalRadicalThick_of_isZero (isZero_zero T)

@[simp, grind =] theorem principalRadicalThick_unit : principalRadicalThick (𝟙_ T) = ⊤ :=
  (ObjectProperty.eq_top_iff_mem_unit (principalRadicalThick (𝟙_ T))).mpr
    (prop_principalRadicalThick_self (𝟙_ T))

/-- Isomorphic objects generate the same principal radical thick tensor ideal. -/
theorem principalRadicalThick_iso {X Y : T} (e : X ≅ Y) :
    principalRadicalThick X = principalRadicalThick Y :=
  le_antisymm
    (principalRadicalThick_le_iff.mpr
      ((principalRadicalThick Y).prop_of_iso e.symm (prop_principalRadicalThick_self Y)))
    (principalRadicalThick_le_iff.mpr
      ((principalRadicalThick X).prop_of_iso e (prop_principalRadicalThick_self X)))

@[simp, grind =] theorem principalRadicalThick_shift (X : T) (n : ℤ) :
    principalRadicalThick (X⟦n⟧) = principalRadicalThick X :=
  le_antisymm
    (principalRadicalThick_le_iff.mpr
      ((principalRadicalThick X).le_shift n X (prop_principalRadicalThick_self X)))
    (principalRadicalThick_le_iff.mpr
      (((principalRadicalThick (X⟦n⟧)).prop_shift_iff_of_isStableUnderShift X n).mp
        (prop_principalRadicalThick_self (X⟦n⟧))))

/-- The radical thick tensor join of `principalRadicalThick X` and `principalRadicalThick Y` is
`principalRadicalThick (X ⊞ Y)`. -/
theorem principalRadicalThick_biprod (X Y : T) :
    radicalThickClosure (principalRadicalThick X ⊔ principalRadicalThick Y) =
      principalRadicalThick (X ⊞ Y) := by
  refine le_antisymm ?_ ?_
  · rw [radicalThickClosure_le_iff]
    have hbip := (ObjectProperty.prop_biprod_iff (principalRadicalThick (X ⊞ Y))).mp
      (prop_principalRadicalThick_self (X ⊞ Y))
    exact sup_le (principalRadicalThick_le_iff.mpr hbip.1)
      (principalRadicalThick_le_iff.mpr hbip.2)
  · exact principalRadicalThick_le_iff.mpr ((ObjectProperty.prop_biprod_iff _).mpr
      ⟨le_radicalThickClosure _ X (Or.inl (prop_principalRadicalThick_self X)),
        le_radicalThickClosure _ Y (Or.inr (prop_principalRadicalThick_self Y))⟩)

/-- **Symmetry of tensor membership in radical thick tensor ideals (without braiding)**: in any
monoidal pretriangulated category, if `P` is a radical thick tensor ideal then `P (X ⊗ Y) ↔
P (Y ⊗ X)` because `(Y ⊗ X) ⊗ (Y ⊗ X) ≅ Y ⊗ ((X ⊗ Y) ⊗ X)`. -/
theorem prop_tensor_comm_of_isRadicalTensorIdeal (P : ObjectProperty T) [P.IsRadicalTensorIdeal]
    (X Y : T) : P (X ⊗ Y) ↔ P (Y ⊗ X) := by
  suffices h : ∀ A B : T, P (A ⊗ B) → P (B ⊗ A) from ⟨h X Y, h Y X⟩
  intro A B hAB
  have hmid : P (B ⊗ ((A ⊗ B) ⊗ A)) := P.prop_tensor_left B (P.prop_tensor_right hAB A)
  have e : (B ⊗ A) ⊗ (B ⊗ A) ≅ B ⊗ ((A ⊗ B) ⊗ A) :=
    (α_ B A (B ⊗ A)).trans (whiskerLeftIso B (α_ A B A).symm)
  exact (ObjectProperty.isRadicalTensorIdeal_iff_tensor_self P).mp inferInstance (B ⊗ A)
    (P.prop_of_iso e.symm hmid)

variable (T) in
/-- Bundled **radical thick tensor ideal** `{P : ObjectProperty T // P.IsRadicalTensorIdeal}` of a
monoidal pretriangulated category `T`. -/
def RadicalThickTensorIdeal : Type u := {P : ObjectProperty T // P.IsRadicalTensorIdeal}

namespace RadicalThickTensorIdeal

/-- Underlying `ObjectProperty T` of a bundled `RadicalThickTensorIdeal T`. -/
def carrier (P : RadicalThickTensorIdeal T) : ObjectProperty T := P.1

/-- The carrier of any `RadicalThickTensorIdeal T` is a radical thick tensor ideal. -/
instance instIsRadicalTensorIdealCarrier (P : RadicalThickTensorIdeal T) :
    P.carrier.IsRadicalTensorIdeal := P.2

/-- The carrier of any `RadicalThickTensorIdeal T` is a thick subcategory. -/
instance instIsThickCarrier (P : RadicalThickTensorIdeal T) : P.carrier.IsThick where

@[simp, grind =] theorem carrier_mk (P : ObjectProperty T) (hP : P.IsRadicalTensorIdeal) :
    carrier ⟨P, hP⟩ = P := rfl

/-- Constructor for `RadicalThickTensorIdeal T` from `[P.IsRadicalTensorIdeal]`. -/
def ofObjectProperty (P : ObjectProperty T) [hP : P.IsRadicalTensorIdeal] :
    RadicalThickTensorIdeal T := ⟨P, hP⟩

@[simp, grind =] theorem carrier_ofObjectProperty (P : ObjectProperty T) [P.IsRadicalTensorIdeal] :
    (ofObjectProperty P).carrier = P := rfl

@[ext] theorem ext {P Q : RadicalThickTensorIdeal T} (h : ∀ X : T, P.carrier X ↔ Q.carrier X) :
    P = Q := Subtype.ext (funext fun X ↦ propext (h X))

/-- `SetLike` membership on `RadicalThickTensorIdeal T`. -/
instance instSetLike : SetLike (RadicalThickTensorIdeal T) T where
  coe P := {X : T | P.carrier X}
  coe_injective _ _ h := ext fun X ↦ Set.ext_iff.mp h X

/-- Inclusion partial order on `RadicalThickTensorIdeal T`. -/
instance instPartialOrder : PartialOrder (RadicalThickTensorIdeal T) :=
  PartialOrder.ofSetLike (RadicalThickTensorIdeal T)

@[simp, grind =] theorem mem_carrier_iff (P : RadicalThickTensorIdeal T) (X : T) :
    P.carrier X ↔ X ∈ P := Iff.rfl

@[simp, grind =] theorem carrier_le_carrier_iff {P Q : RadicalThickTensorIdeal T} :
    P.carrier ≤ Q.carrier ↔ P ≤ Q := ⟨fun h _ hX ↦ h _ hX, fun h _ hX ↦ h hX⟩

@[simp] theorem zero_mem (P : RadicalThickTensorIdeal T) : (0 : T) ∈ P := P.carrier.prop_zero

/-- Every zero object belongs to any `RadicalThickTensorIdeal T`. -/
theorem mem_of_isZero (P : RadicalThickTensorIdeal T) {Z : T} (hZ : IsZero Z) : Z ∈ P :=
  P.carrier.prop_of_isZero hZ

@[simp, grind =] theorem biprod_mem_iff (P : RadicalThickTensorIdeal T) (X Y : T) :
    (X ⊞ Y : T) ∈ P ↔ X ∈ P ∧ Y ∈ P := ObjectProperty.prop_biprod_iff P.carrier

/-- Bundled radical thick tensor closure of `S : ObjectProperty T`. -/
def closure (S : ObjectProperty T) : RadicalThickTensorIdeal T :=
  ⟨radicalThickClosure S, inferInstance⟩

@[simp, grind =] theorem carrier_closure (S : ObjectProperty T) :
    (closure S).carrier = radicalThickClosure S := rfl

@[simp, grind =] theorem closure_le_iff {S : ObjectProperty T} {P : RadicalThickTensorIdeal T} :
    closure S ≤ P ↔ S ≤ P.carrier := by
  rw [← carrier_le_carrier_iff, carrier_closure, radicalThickClosure_le_iff]

/-- Bundled principal radical thick tensor ideal $\langle X \rangle$ generated by `X : T`. -/
def ofObj (X : T) : RadicalThickTensorIdeal T := ⟨principalRadicalThick X, inferInstance⟩

@[simp, grind =] theorem carrier_ofObj (X : T) : (ofObj X).carrier = principalRadicalThick X := rfl
@[simp, grind =] theorem mem_ofObj_iff (X W : T) : W ∈ ofObj X ↔ principalRadicalThick X W :=
  Iff.rfl

@[simp, grind =] theorem ofObj_le_iff {X : T} {P : RadicalThickTensorIdeal T} :
    ofObj X ≤ P ↔ X ∈ P := by
  rw [← carrier_le_carrier_iff, carrier_ofObj, principalRadicalThick_le_iff, mem_carrier_iff]

/-- Complete-lattice structure on `RadicalThickTensorIdeal T`, with `⊥` equal to the radical thick
tensor closure of `IsZero`, `⊤ = ⊤`, pointwise meets, and radical-closure joins. -/
instance instCompleteLattice : CompleteLattice (RadicalThickTensorIdeal T) where
  sup P Q := closure (P.carrier ⊔ Q.carrier)
  le_sup_left P Q := carrier_le_carrier_iff.mp (le_sup_left.trans (le_radicalThickClosure _))
  le_sup_right P Q := carrier_le_carrier_iff.mp (le_sup_right.trans (le_radicalThickClosure _))
  sup_le _ _ _ h₁ h₂ :=
    closure_le_iff.mpr (sup_le (carrier_le_carrier_iff.mpr h₁) (carrier_le_carrier_iff.mpr h₂))
  inf P Q := ⟨P.carrier ⊓ Q.carrier, inferInstance⟩
  inf_le_left _ _ _ h := h.1
  inf_le_right _ _ _ h := h.2
  le_inf _ _ _ h₁ h₂ _ hX := ⟨h₁ hX, h₂ hX⟩
  sSup 𝒮 := closure (⨆ P ∈ 𝒮, P.carrier)
  isLUB_sSup 𝒮 :=
    { left := fun P hP ↦ carrier_le_carrier_iff.mp <|
        (le_iSup₂ (f := fun (Q : RadicalThickTensorIdeal T) (_ : Q ∈ 𝒮) ↦ Q.carrier)
          P hP).trans (le_radicalThickClosure _)
      right := fun _ hR ↦
        closure_le_iff.mpr (iSup₂_le fun _ hQ ↦ carrier_le_carrier_iff.mpr (hR hQ)) }
  sInf 𝒮 := ⟨⨅ P ∈ 𝒮, P.carrier, by
    have (P : RadicalThickTensorIdeal T) :
        (⨅ (_ : P ∈ 𝒮), P.carrier).IsRadicalTensorIdeal := inferInstance
    infer_instance⟩
  isGLB_sInf 𝒮 :=
    { left := fun P hP X hX ↦ by
        change (⨅ Q ∈ 𝒮, Q.carrier) X at hX; simp only [iInf_apply, iInf_Prop_eq] at hX
        exact hX P hP
      right := fun _ hR X hX ↦ by
        change (⨅ Q ∈ 𝒮, Q.carrier) X; simp only [iInf_apply, iInf_Prop_eq]
        exact fun Q hQ ↦ hR hQ hX }
  top := ⟨⊤, inferInstance⟩
  le_top _ _ _ := trivial
  bot := closure (IsZero (C := T))
  bot_le P := closure_le_iff.mpr fun _ hZ ↦ P.mem_of_isZero hZ

@[simp, grind =] theorem carrier_bot :
    (⊥ : RadicalThickTensorIdeal T).carrier = radicalThickClosure (IsZero (C := T)) := rfl

@[simp, grind =] theorem carrier_top : (⊤ : RadicalThickTensorIdeal T).carrier = ⊤ := rfl
@[simp] theorem mem_top (X : T) : X ∈ (⊤ : RadicalThickTensorIdeal T) := trivial

@[simp, grind =] theorem carrier_inf (P Q : RadicalThickTensorIdeal T) :
    (P ⊓ Q).carrier = P.carrier ⊓ Q.carrier := rfl

@[simp, grind =] theorem mem_inf_iff (P Q : RadicalThickTensorIdeal T) (X : T) :
    X ∈ P ⊓ Q ↔ X ∈ P ∧ X ∈ Q := Iff.rfl

@[simp, grind =] theorem carrier_sup (P Q : RadicalThickTensorIdeal T) :
    (P ⊔ Q).carrier = radicalThickClosure (P.carrier ⊔ Q.carrier) := rfl

@[simp, grind =] theorem ofObj_zero : ofObj (0 : T) = ⊥ := by
  ext X; rw [carrier_ofObj, carrier_bot, principalRadicalThick_zero]

@[simp, grind =] theorem ofObj_unit : ofObj (𝟙_ T) = ⊤ := by
  ext X; rw [carrier_ofObj, carrier_top, principalRadicalThick_unit]

@[simp, grind =] theorem ofObj_biprod (X Y : T) : ofObj (X ⊞ Y) = ofObj X ⊔ ofObj Y := by
  ext W; rw [carrier_ofObj, carrier_sup, carrier_ofObj, carrier_ofObj, principalRadicalThick_biprod]

end RadicalThickTensorIdeal

variable (T) in
/-- Setoid on objects of `T` identifying `X` and `Y` when they generate the same radical thick
tensor ideal (`principalRadicalThick X = principalRadicalThick Y`). -/
def radicalTensorSetoid : Setoid T where
  r X Y := principalRadicalThick X = principalRadicalThick Y
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Unfolding characterization of `radicalTensorSetoid T`. -/
theorem radicalTensorSetoid_rel_iff (X Y : T) :
    (radicalTensorSetoid T).r X Y ↔ principalRadicalThick X = principalRadicalThick Y := Iff.rfl

variable (T) in
/-- The quotient $L(\mathcal{T}, \otimes) = \mathrm{Ob}\,\mathcal{T}/{\approx}$ of objects of `T`
modulo equality of principal radical thick tensor ideals. -/
def TensorTriangulatedLattice : Type u := _root_.Quotient (radicalTensorSetoid T)

/-- Equivalence class $\langle X \rangle \in L(\mathcal{T}, \otimes)$ of `X : T` in
`TensorTriangulatedLattice T`. -/
def radicalClass (X : T) : TensorTriangulatedLattice T :=
  _root_.Quotient.mk (radicalTensorSetoid T) X

/-- Definitional unfolding of `radicalClass`. -/
theorem radicalClass_def (X : T) : radicalClass X = _root_.Quotient.mk (radicalTensorSetoid T) X :=
  rfl

@[simp, grind =] theorem radicalClass_eq_radicalClass_iff {X Y : T} :
    radicalClass X = radicalClass Y ↔ principalRadicalThick X = principalRadicalThick Y :=
  _root_.Quotient.eq

/-- Every element of `TensorTriangulatedLattice T` is `radicalClass X` for some `X : T`. -/
theorem radicalClass_surjective : Function.Surjective (radicalClass (T := T)) :=
  _root_.Quotient.mk_surjective

/-- Isomorphic objects define the same class in `TensorTriangulatedLattice T`. -/
theorem radicalClass_iso {X Y : T} (e : X ≅ Y) : radicalClass X = radicalClass Y :=
  radicalClass_eq_radicalClass_iff.mpr (principalRadicalThick_iso e)

@[simp, grind =] theorem radicalClass_shift (X : T) (n : ℤ) :
    radicalClass (X⟦n⟧) = radicalClass X :=
  radicalClass_eq_radicalClass_iff.mpr (principalRadicalThick_shift X n)

namespace TensorTriangulatedLattice

/-- Underlying bundled `RadicalThickTensorIdeal T` attached to a class in
`TensorTriangulatedLattice T`. -/
def toRadicalIdeal (a : TensorTriangulatedLattice T) : RadicalThickTensorIdeal T :=
  _root_.Quotient.lift RadicalThickTensorIdeal.ofObj
    (fun X Y h ↦ RadicalThickTensorIdeal.ext fun W ↦ by
      rw [RadicalThickTensorIdeal.carrier_ofObj, RadicalThickTensorIdeal.carrier_ofObj,
        (radicalTensorSetoid_rel_iff X Y).mp h]) a

@[simp, grind =] theorem toRadicalIdeal_radicalClass (X : T) :
    toRadicalIdeal (radicalClass X) = RadicalThickTensorIdeal.ofObj X := rfl

/-- `TensorTriangulatedLattice.toRadicalIdeal` is injective. -/
theorem toRadicalIdeal_injective : Function.Injective (toRadicalIdeal (T := T)) := by
  intro a b h
  induction a using _root_.Quotient.ind with | _ X =>
  induction b using _root_.Quotient.ind with | _ Y =>
  exact radicalClass_eq_radicalClass_iff.mpr (congrArg RadicalThickTensorIdeal.carrier h)

end TensorTriangulatedLattice

end RadicalClosureAndIdeals

/-! ### 3. Tensor-pretriangulated categories (without symmetry), distributive lattice structure,
and coherent frame consequences -/

private lemma isCompactElement_orderIso_fwd {C : Type _} {D : Type _} [Preorder C] [Preorder D]
    (f : C ≃o D) {c : C} (hc : IsCompactElement c) : IsCompactElement (f c) := by
  intro s u hne hdir hlub hle
  let s' : Set C := f.symm '' s
  have hdir' : DirectedOn (· ≤ ·) s' := by
    rintro _ ⟨d₁, hd₁, rfl⟩ _ ⟨d₂, hd₂, rfl⟩
    obtain ⟨d, hd, h₁, h₂⟩ := hdir d₁ hd₁ d₂ hd₂
    exact ⟨f.symm d, ⟨d, hd, rfl⟩, f.symm.monotone h₁, f.symm.monotone h₂⟩
  have hlub' : IsLUB s' (f.symm u) :=
    ⟨by rintro _ ⟨d, hd, rfl⟩; exact f.symm.monotone (hlub.1 hd),
      fun c' hc' ↦ f.symm_apply_le.mpr <|
        hlub.2 fun d hd ↦ f.symm_apply_le.mp (hc' ⟨d, hd, rfl⟩)⟩
  obtain ⟨_, ⟨d, hd, rfl⟩, hcd⟩ :=
    hc s' (f.symm u) (hne.image _) hdir' hlub' (f.le_symm_apply.mpr hle)
  exact ⟨d, hd, f.le_symm_apply.mp hcd⟩

private lemma isCompactElement_orderIso_iff {A : Type _} {B : Type _} [Preorder A] [Preorder B]
    (e : A ≃o B) (a : A) : IsCompactElement (e a) ↔ IsCompactElement a :=
  ⟨fun h ↦ e.symm_apply_apply a ▸ isCompactElement_orderIso_fwd e.symm h,
    isCompactElement_orderIso_fwd e⟩

section TensorPretriangulatedDuality

variable {T : Type u} [Category.{v} T] [HasZeroObject T] [Preadditive T] [HasShift T ℤ]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T] [MonoidalCategory T]
  [∀ X : T, (tensorLeft X).CommShift ℤ] [∀ X : T, (tensorRight X).CommShift ℤ]
  [IsTensorPretriangulated T]

/-- In a (not necessarily symmetric) tensor-pretriangulated category `T`, the preimage
`P.inverseImage (tensorLeft Z)` (`fun W ↦ P (Z ⊗ W)`) of any radical thick tensor ideal `P` is
again a radical thick tensor ideal. -/
scoped instance instIsRadicalTensorIdealInverseImageTensorLeft
    (P : ObjectProperty T) [P.IsRadicalTensorIdeal] (Z : T) :
    (P.inverseImage (tensorLeft Z)).IsRadicalTensorIdeal := by
  have : P.IsThick := {}
  let Q : ObjectProperty T := P.inverseImage (tensorLeft Z)
  have hThick : Q.IsThick := inferInstanceAs (P.inverseImage (tensorLeft Z)).IsThick
  have hRight : Q.IsRightTensorIdeal :=
    { prop_tensor := fun W U hW _ ↦ P.prop_of_iso (α_ Z W U) (P.prop_tensor_right hW U) }
  have hLeft : Q.IsLeftTensorIdeal :=
    { prop_tensor := fun U W _ hW ↦ by
        have h₁ : P (W ⊗ Z) := (prop_tensor_comm_of_isRadicalTensorIdeal P Z W).mp hW
        have h₂ : P ((U ⊗ W) ⊗ Z) := P.prop_of_iso (α_ U W Z).symm (P.prop_tensor_left U h₁)
        exact (prop_tensor_comm_of_isRadicalTensorIdeal P (U ⊗ W) Z).mp h₂ }
  have : Q.IsThickTensorIdeal :=
    { toIsTriangulated := hThick.toIsTriangulated
      toIsStableUnderRetracts := hThick.toIsStableUnderRetracts
      toIsLeftTensorIdeal := hLeft
      toIsRightTensorIdeal := hRight }
  refine (ObjectProperty.isRadicalTensorIdeal_iff_tensor_self Q).mpr fun W hWW ↦ ?_
  have h₁ : P ((Z ⊗ W) ⊗ W) := P.prop_of_iso (α_ Z W W).symm hWW
  have h₂ : P (W ⊗ (Z ⊗ W)) := (prop_tensor_comm_of_isRadicalTensorIdeal P (Z ⊗ W) W).mp h₁
  have h₃ : P ((Z ⊗ W) ⊗ (Z ⊗ W)) :=
    P.prop_of_iso (α_ Z W (Z ⊗ W)).symm (P.prop_tensor_left Z h₂)
  exact (ObjectProperty.isRadicalTensorIdeal_iff_tensor_self P).mp inferInstance (Z ⊗ W) h₃

/-- In a (not necessarily symmetric) tensor-pretriangulated category `T`, the preimage
`P.inverseImage (tensorRight Y)` (`fun W ↦ P (W ⊗ Y)`) of any radical thick tensor ideal `P` is
again a radical thick tensor ideal. -/
scoped instance instIsRadicalTensorIdealInverseImageTensorRight
    (P : ObjectProperty T) [P.IsRadicalTensorIdeal] (Y : T) :
    (P.inverseImage (tensorRight Y)).IsRadicalTensorIdeal := by
  have heq : P.inverseImage (tensorRight Y) = P.inverseImage (tensorLeft Y) := by
    ext W; exact prop_tensor_comm_of_isRadicalTensorIdeal P W Y
  rw [heq]; infer_instance

/-- For any objects `X, Y` in a (not necessarily symmetric) tensor-pretriangulated category `T`,
$\langle X \rangle \cap \langle Y \rangle = \langle X \otimes Y \rangle$. -/
theorem principalRadicalThick_inf (X Y : T) :
    principalRadicalThick X ⊓ principalRadicalThick Y = principalRadicalThick (X ⊗ Y) := by
  refine le_antisymm ?_ (le_inf ?_ ?_)
  · rintro Z ⟨hZX, hZY⟩
    have h₁ : principalRadicalThick (Z ⊗ Z) ≤ principalRadicalThick (Z ⊗ Y) := by
      have hY_le : principalRadicalThick Y ≤
          (principalRadicalThick (Z ⊗ Y)).inverseImage (tensorLeft Z) :=
        principalRadicalThick_le_iff.mpr (prop_principalRadicalThick_self (Z ⊗ Y))
      exact principalRadicalThick_le_iff.mpr (hY_le Z hZY)
    have h₂ : principalRadicalThick (Z ⊗ Y) ≤ principalRadicalThick (X ⊗ Y) := by
      have hX_le : principalRadicalThick X ≤
          (principalRadicalThick (X ⊗ Y)).inverseImage (tensorRight Y) :=
        principalRadicalThick_le_iff.mpr (prop_principalRadicalThick_self (X ⊗ Y))
      exact principalRadicalThick_le_iff.mpr (hX_le Z hZX)
    have hZ_mem : principalRadicalThick (Z ⊗ Z) Z :=
      (ObjectProperty.isRadicalTensorIdeal_iff_tensor_self
        (principalRadicalThick (Z ⊗ Z))).mp inferInstance Z
        (prop_principalRadicalThick_self (Z ⊗ Z))
    exact (h₁.trans h₂) Z hZ_mem
  · exact principalRadicalThick_le_iff.mpr
      ((principalRadicalThick X).prop_tensor_right (prop_principalRadicalThick_self X) Y)
  · exact principalRadicalThick_le_iff.mpr
      ((principalRadicalThick Y).prop_tensor_left X (prop_principalRadicalThick_self Y))

@[simp, grind =] theorem RadicalThickTensorIdeal.ofObj_tensor (X Y : T) :
    RadicalThickTensorIdeal.ofObj (X ⊗ Y) =
      RadicalThickTensorIdeal.ofObj X ⊓ RadicalThickTensorIdeal.ofObj Y := by
  ext W
  rw [RadicalThickTensorIdeal.carrier_ofObj, RadicalThickTensorIdeal.carrier_inf,
    RadicalThickTensorIdeal.carrier_ofObj, RadicalThickTensorIdeal.carrier_ofObj,
    principalRadicalThick_inf]

/-- Distributive-lattice structure on `TensorTriangulatedLattice T` ($L(\mathcal{T}, \otimes)$),
with $\langle X \rangle \vee \langle Y \rangle = \langle X \oplus Y \rangle$ and
$\langle X \rangle \wedge \langle Y \rangle = \langle X \otimes Y \rangle$. -/
noncomputable instance instDistribLatticeTensorTriangulatedLattice :
    DistribLattice (TensorTriangulatedLattice T) :=
  let po : PartialOrder (TensorTriangulatedLattice T) :=
    PartialOrder.lift TensorTriangulatedLattice.toRadicalIdeal
      TensorTriangulatedLattice.toRadicalIdeal_injective
  let lat : Lattice (TensorTriangulatedLattice T) :=
    { po with
      sup := _root_.Quotient.lift₂ (fun X Y : T ↦ radicalClass (X ⊞ Y)) fun X₁ Y₁ X₂ Y₂ hX hY ↦
        radicalClass_eq_radicalClass_iff.mpr <| by
          rw [← principalRadicalThick_biprod, ← principalRadicalThick_biprod,
            (radicalTensorSetoid_rel_iff X₁ X₂).mp hX, (radicalTensorSetoid_rel_iff Y₁ Y₂).mp hY]
      le_sup_left := fun a b ↦ by
        refine _root_.Quotient.inductionOn₂ a b fun X Y ↦ ?_
        change RadicalThickTensorIdeal.ofObj X ≤ RadicalThickTensorIdeal.ofObj (X ⊞ Y)
        rw [RadicalThickTensorIdeal.ofObj_biprod]; exact le_sup_left
      le_sup_right := fun a b ↦ by
        refine _root_.Quotient.inductionOn₂ a b fun X Y ↦ ?_
        change RadicalThickTensorIdeal.ofObj Y ≤ RadicalThickTensorIdeal.ofObj (X ⊞ Y)
        rw [RadicalThickTensorIdeal.ofObj_biprod]; exact le_sup_right
      sup_le := fun a b c h₁ h₂ ↦ by
        induction a using _root_.Quotient.ind with | _ X =>
        induction b using _root_.Quotient.ind with | _ Y =>
        induction c using _root_.Quotient.ind with | _ Z =>
        change RadicalThickTensorIdeal.ofObj (X ⊞ Y) ≤ RadicalThickTensorIdeal.ofObj Z
        rw [RadicalThickTensorIdeal.ofObj_biprod]; exact sup_le h₁ h₂
      inf := _root_.Quotient.lift₂ (fun X Y : T ↦ radicalClass (X ⊗ Y)) fun X₁ Y₁ X₂ Y₂ hX hY ↦
        radicalClass_eq_radicalClass_iff.mpr <| by
          rw [← principalRadicalThick_inf, ← principalRadicalThick_inf,
            (radicalTensorSetoid_rel_iff X₁ X₂).mp hX, (radicalTensorSetoid_rel_iff Y₁ Y₂).mp hY]
      inf_le_left := fun a b ↦ by
        refine _root_.Quotient.inductionOn₂ a b fun X Y ↦ ?_
        change RadicalThickTensorIdeal.ofObj (X ⊗ Y) ≤ RadicalThickTensorIdeal.ofObj X
        rw [RadicalThickTensorIdeal.ofObj_tensor]; exact inf_le_left
      inf_le_right := fun a b ↦ by
        refine _root_.Quotient.inductionOn₂ a b fun X Y ↦ ?_
        change RadicalThickTensorIdeal.ofObj (X ⊗ Y) ≤ RadicalThickTensorIdeal.ofObj Y
        rw [RadicalThickTensorIdeal.ofObj_tensor]; exact inf_le_right
      le_inf := fun a b c h₁ h₂ ↦ by
        induction a using _root_.Quotient.ind with | _ X =>
        induction b using _root_.Quotient.ind with | _ Y =>
        induction c using _root_.Quotient.ind with | _ Z =>
        change RadicalThickTensorIdeal.ofObj X ≤ RadicalThickTensorIdeal.ofObj (Y ⊗ Z)
        rw [RadicalThickTensorIdeal.ofObj_tensor]; exact le_inf h₁ h₂ }
  @DistribLattice.ofInfSupLe _ lat fun a b c ↦ by
    induction a using _root_.Quotient.ind with | _ X =>
    induction b using _root_.Quotient.ind with | _ Y =>
    induction c using _root_.Quotient.ind with | _ Z =>
    have : PreservesBinaryBiproduct Y Z (tensorLeft X) :=
      preservesBinaryBiproduct_of_preservesBiproduct (tensorLeft X) Y Z
    exact (radicalClass_iso ((tensorLeft X).mapBiprod Y Z)).le

/-- Bounded-order structure on `TensorTriangulatedLattice T`, with `⊥ = radicalClass 0` and
`⊤ = radicalClass (𝟙_ T)`. -/
noncomputable instance instBoundedOrderTensorTriangulatedLattice :
    BoundedOrder (TensorTriangulatedLattice T) where
  bot := radicalClass (0 : T)
  bot_le a := by
    refine _root_.Quotient.inductionOn a fun X ↦ ?_
    change RadicalThickTensorIdeal.ofObj (0 : T) ≤ RadicalThickTensorIdeal.ofObj X
    rw [RadicalThickTensorIdeal.ofObj_zero]; exact bot_le
  top := radicalClass (𝟙_ T)
  le_top a := by
    refine _root_.Quotient.inductionOn a fun X ↦ ?_
    change RadicalThickTensorIdeal.ofObj X ≤ RadicalThickTensorIdeal.ofObj (𝟙_ T)
    rw [RadicalThickTensorIdeal.ofObj_unit]; exact le_top

@[simp, grind =] theorem radicalClass_le_radicalClass_iff {X Y : T} :
    radicalClass X ≤ radicalClass Y ↔ principalRadicalThick X ≤ principalRadicalThick Y :=
  RadicalThickTensorIdeal.carrier_le_carrier_iff.symm

@[simp, grind =] theorem radicalClass_biprod (X Y : T) :
    radicalClass (X ⊞ Y) = radicalClass X ⊔ radicalClass Y := rfl

@[simp, grind =] theorem radicalClass_tensor (X Y : T) :
    radicalClass (X ⊗ Y) = radicalClass X ⊓ radicalClass Y := rfl

@[simp, grind =] theorem radicalClass_zero : radicalClass (0 : T) = ⊥ := rfl
@[simp, grind =] theorem radicalClass_unit : radicalClass (𝟙_ T) = ⊤ := rfl

variable (T) in
/-- Lattice isomorphism identifying `RadicalThickTensorIdeal T` with the ideal lattice
`Order.Ideal (TensorTriangulatedLattice T)` via `S ↦ {⟨X⟩ | X ∈ S}` and inverse
`I ↦ {X : T | ⟨X⟩ ∈ I}`. -/
def radicalThickTensorIdealOrderIsoIdeal :
    RadicalThickTensorIdeal T ≃o Order.Ideal (TensorTriangulatedLattice T) where
  toEquiv :=
    { toFun := fun S ↦
        { carrier := {a : TensorTriangulatedLattice T | ∃ X ∈ S, a = radicalClass X}
          lower' := by
            intro a b hle ⟨Y, hYS, hEq⟩
            subst hEq
            revert hle
            refine _root_.Quotient.inductionOn b fun X hle ↦ ?_
            have : S.carrier.IsRadicalTensorIdeal := S.property
            have hXY : principalRadicalThick X ≤ S.carrier :=
              (radicalClass_le_radicalClass_iff.mp hle).trans
                (principalRadicalThick_le_iff.mpr (hYS : S.carrier Y))
            exact ⟨X, hXY X (prop_principalRadicalThick_self X), rfl⟩
          nonempty' := ⟨⊥, 0, S.zero_mem, radicalClass_zero.symm⟩
          directed' := by
            rintro _ ⟨X, hXS, rfl⟩ _ ⟨Y, hYS, rfl⟩
            refine ⟨radicalClass (X ⊞ Y), ⟨X ⊞ Y, (S.biprod_mem_iff X Y).mpr ⟨hXS, hYS⟩, rfl⟩,
              ?_, ?_⟩
            · rw [radicalClass_biprod]; exact le_sup_left
            · rw [radicalClass_biprod]; exact le_sup_right }
      invFun := fun I ↦
        let P : ObjectProperty T := fun X : T ↦ radicalClass X ∈ I
        have hZero : P.ContainsZero :=
          ⟨0, isZero_zero T, by
            change radicalClass (0 : T) ∈ I; rw [radicalClass_zero]; exact I.bot_mem⟩
        have hShift : ∀ n : ℤ, P.IsStableUnderShiftBy n := fun n ↦
          { le_shift := fun X hX ↦ by
              rw [ObjectProperty.prop_shift_iff]; change radicalClass (X⟦n⟧) ∈ I
              rwa [radicalClass_shift] }
        have hRetract : P.IsStableUnderRetracts :=
          { of_retract := fun {X Y} r hY ↦ I.lower (radicalClass_le_radicalClass_iff.mpr <|
              principalRadicalThick_le_iff.mpr <|
                (principalRadicalThick Y).prop_of_retract r (prop_principalRadicalThick_self Y))
              hY }
        have : P.IsClosedUnderIsomorphisms :=
          { of_iso := fun e hX ↦ by change radicalClass _ ∈ I; rwa [← radicalClass_iso e] }
        have hTriang₂ : P.IsTriangulatedClosed₂ :=
          ObjectProperty.IsTriangulatedClosed₂.mk' fun Δ hΔ h₁ h₃ ↦ by
            have hsup : radicalClass (Δ.obj₁ ⊞ Δ.obj₃) ∈ I := by
              rw [radicalClass_biprod]; exact I.sup_mem h₁ h₃
            refine I.lower (radicalClass_le_radicalClass_iff.mpr ?_) hsup
            have hbip := (ObjectProperty.prop_biprod_iff
              (principalRadicalThick (Δ.obj₁ ⊞ Δ.obj₃))).mp
              (prop_principalRadicalThick_self (Δ.obj₁ ⊞ Δ.obj₃))
            exact principalRadicalThick_le_iff.mpr
              ((principalRadicalThick (Δ.obj₁ ⊞ Δ.obj₃)).ext_of_isTriangulatedClosed₂
                Δ hΔ hbip.1 hbip.2)
        have : P.IsThickTensorIdeal :=
          { toIsTriangulated :=
              { toContainsZero := hZero, isStableUnderShiftBy := hShift,
                toIsTriangulatedClosed₂ := hTriang₂ }
            toIsStableUnderRetracts := hRetract
            toIsLeftTensorIdeal :=
              { prop_tensor := fun X Y _ hY ↦ by
                  change radicalClass (X ⊗ Y) ∈ I; rw [radicalClass_tensor]
                  exact I.lower inf_le_right hY }
            toIsRightTensorIdeal :=
              { prop_tensor := fun X Y hX _ ↦ by
                  change radicalClass (X ⊗ Y) ∈ I; rw [radicalClass_tensor]
                  exact I.lower inf_le_left hX } }
        ⟨P, (ObjectProperty.isRadicalTensorIdeal_iff_tensor_self P).mpr fun X hXX ↦ by
          change radicalClass (X ⊗ X) ∈ I at hXX
          rwa [radicalClass_tensor, inf_idem] at hXX⟩
      left_inv := fun S ↦ RadicalThickTensorIdeal.ext fun X ↦ by
        change (∃ W ∈ S, radicalClass X = radicalClass W) ↔ X ∈ S
        refine ⟨fun ⟨W, hWS, heq⟩ ↦ ?_, fun hXS ↦ ⟨X, hXS, rfl⟩⟩
        have : S.carrier.IsRadicalTensorIdeal := S.property
        exact ((radicalClass_eq_radicalClass_iff.mp heq).le.trans
          (principalRadicalThick_le_iff.mpr (hWS : S.carrier W))) X
          (prop_principalRadicalThick_self X)
      right_inv := fun I ↦ by
        ext a
        induction a using _root_.Quotient.ind with | _ X =>
        change (∃ W, radicalClass W ∈ I ∧ radicalClass X = radicalClass W) ↔ radicalClass X ∈ I
        exact ⟨fun ⟨_, hWI, heq⟩ ↦ heq ▸ hWI, fun hXI ↦ ⟨X, hXI, rfl⟩⟩ }
  map_rel_iff' {S₁ S₂} := by
    refine ⟨fun h X hX₁ ↦ ?_, fun h {c} ⟨X, hX₁, hEq⟩ ↦ ⟨X, h hX₁, hEq⟩⟩
    obtain ⟨W, hW₂, heq⟩ := h ⟨X, hX₁, rfl⟩
    have : S₂.carrier.IsRadicalTensorIdeal := S₂.property
    exact ((radicalClass_eq_radicalClass_iff.mp heq).le.trans
      (principalRadicalThick_le_iff.mpr (hW₂ : S₂.carrier W))) X
      (prop_principalRadicalThick_self X)

@[simp, grind =]
theorem mem_radicalThickTensorIdealOrderIsoIdeal_iff (S : RadicalThickTensorIdeal T)
    (a : TensorTriangulatedLattice T) :
    a ∈ radicalThickTensorIdealOrderIsoIdeal T S ↔ ∃ X ∈ S, a = radicalClass X := Iff.rfl

@[simp, grind =]
theorem mem_radicalThickTensorIdealOrderIsoIdeal_symm_iff
    (I : Order.Ideal (TensorTriangulatedLattice T)) (X : T) :
    X ∈ (radicalThickTensorIdealOrderIsoIdeal T).symm I ↔ radicalClass X ∈ I := Iff.rfl

/-- `radicalThickTensorIdealOrderIsoIdeal T` maps `RadicalThickTensorIdeal.ofObj X` to the
principal ideal `Order.Ideal.principal (radicalClass X)`. -/
@[simp, grind =]
theorem radicalThickTensorIdealOrderIsoIdeal_ofObj (X : T) :
    radicalThickTensorIdealOrderIsoIdeal T (RadicalThickTensorIdeal.ofObj X) =
      Order.Ideal.principal (radicalClass X) := by
  ext a
  induction a using _root_.Quotient.ind with | _ W =>
  change radicalClass W ∈ radicalThickTensorIdealOrderIsoIdeal T
      (RadicalThickTensorIdeal.ofObj X) ↔
    radicalClass W ∈ Order.Ideal.principal (radicalClass X)
  rw [mem_radicalThickTensorIdealOrderIsoIdeal_iff, Order.Ideal.mem_principal,
    radicalClass_le_radicalClass_iff]
  refine ⟨fun ⟨U, hUX, heq⟩ ↦ ?_, fun hWX ↦ ⟨W, hWX W (prop_principalRadicalThick_self W), rfl⟩⟩
  exact (radicalClass_eq_radicalClass_iff.mp heq).le.trans (principalRadicalThick_le_iff.mpr hUX)

/-- Frame structure on `RadicalThickTensorIdeal T`, transported from
`Order.Ideal (TensorTriangulatedLattice T)` along `radicalThickTensorIdealOrderIsoIdeal T` while
retaining the canonical `CompleteLattice (RadicalThickTensorIdeal T)`. -/
instance instFrameRadicalThickTensorIdeal : Order.Frame (RadicalThickTensorIdeal T) :=
  Order.Frame.ofMinimalAxioms
    { inf_sSup_le_iSup_inf := fun J 𝒮 ↦ by
        let e := radicalThickTensorIdealOrderIsoIdeal T
        rw [← e.map_rel_iff, e.map_inf, e.map_sSup, ← sSup_image, inf_sSup_eq]
        refine iSup₂_le ?_
        rintro _ ⟨S, hS, rfl⟩
        rw [← e.map_inf]
        exact e.monotone (le_biSup (fun K ↦ J ⊓ K) hS) }

/-- An element of `RadicalThickTensorIdeal T` is compact if and only if it is a principal radical
thick tensor ideal `RadicalThickTensorIdeal.ofObj X`. -/
theorem RadicalThickTensorIdeal.isCompactElement_iff_exists_ofObj
    {S : RadicalThickTensorIdeal T} :
    IsCompactElement S ↔ ∃ X : T, S = RadicalThickTensorIdeal.ofObj X := by
  let e := radicalThickTensorIdealOrderIsoIdeal T
  rw [← isCompactElement_orderIso_iff e S, Order.Ideal.isCompactElement_iff_exists_principal]
  refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun ⟨X, hX⟩ ↦
    ⟨radicalClass X, hX ▸ radicalThickTensorIdealOrderIsoIdeal_ofObj X⟩⟩
  obtain ⟨X, rfl⟩ := radicalClass_surjective a
  exact ⟨X, e.injective (ha.trans (radicalThickTensorIdealOrderIsoIdeal_ofObj X).symm)⟩

/-- Coherent-frame structure on `RadicalThickTensorIdeal T`, transported along
`radicalThickTensorIdealOrderIsoIdeal T` from `Order.Ideal (TensorTriangulatedLattice T)`. -/
instance instIsCoherentFrameRadicalThickTensorIdeal :
    Order.IsCoherentFrame (RadicalThickTensorIdeal T) where
  exists_isLUB S := by
    let e := radicalThickTensorIdealOrderIsoIdeal T
    obtain ⟨𝒦, h𝒦comp, hlub⟩ := IsCompactlyGenerated.exists_isLUB (e S)
    refine ⟨e.symm '' 𝒦, fun _ ⟨I, hI, hEq⟩ ↦ hEq ▸
      (isCompactElement_orderIso_iff e.symm I).mpr (h𝒦comp I hI),
      ⟨fun _ ⟨I, hI, hEq⟩ ↦ hEq ▸ e.symm_apply_le.mpr (hlub.1 hI), fun R hR ↦ ?_⟩⟩
    rw [← e.map_rel_iff]
    exact hlub.2 fun I hI ↦ e.symm_apply_le.mp (hR ⟨I, hI, rfl⟩)
  isCompactElement_top := by
    let e := radicalThickTensorIdealOrderIsoIdeal T
    rw [← isCompactElement_orderIso_iff e ⊤, e.map_top]
    exact Order.IsCoherentFrame.isCompactElement_top
  isCompactElement_inf S₁ S₂ h₁ h₂ := by
    let e := radicalThickTensorIdealOrderIsoIdeal T
    rw [← isCompactElement_orderIso_iff e (S₁ ⊓ S₂), e.map_inf]
    exact Order.IsCoherentFrame.isCompactElement_inf
      ((isCompactElement_orderIso_iff e S₁).mpr h₁)
      ((isCompactElement_orderIso_iff e S₂).mpr h₂)

variable (T) in
/-- Homeomorphism identifying the lattice-theoretic prime ideal spectrum
`PrimeIdealSpectrum (TensorTriangulatedLattice T)` ($\mathrm{Spc}(L(\mathcal{T}, \otimes))$) with
the categorical Balmer spectrum `BalmerSpectrum T`, without assuming symmetry of `⊗`. -/
def primeIdealSpectrumHomeomorphBalmerSpectrum :
    PrimeIdealSpectrum (TensorTriangulatedLattice T) ≃ₜ BalmerSpectrum T where
  toFun I :=
    { carrier := ((radicalThickTensorIdealOrderIsoIdeal T).symm I.toIdeal).carrier
      isPrimeThickIdeal :=
        { exists_not_mem := ⟨𝟙_ T, fun h1 ↦ by
            have hmem : radicalClass (𝟙_ T) ∈ I.toIdeal :=
              (mem_radicalThickTensorIdealOrderIsoIdeal_symm_iff I.toIdeal (𝟙_ T)).mp h1
            rw [radicalClass_unit] at hmem; exact I.top_notMem hmem⟩
          mem_or_mem_of_tensor := fun {X Y} hXY ↦ by
            have hmem : radicalClass (X ⊗ Y) ∈ I.toIdeal :=
              (mem_radicalThickTensorIdealOrderIsoIdeal_symm_iff I.toIdeal (X ⊗ Y)).mp hXY
            rw [radicalClass_tensor, I.inf_mem_iff] at hmem
            exact hmem.imp
              (mem_radicalThickTensorIdealOrderIsoIdeal_symm_iff I.toIdeal X).mpr
              (mem_radicalThickTensorIdealOrderIsoIdeal_symm_iff I.toIdeal Y).mpr } }
  invFun P :=
    let S : RadicalThickTensorIdeal T := ⟨P.carrier, inferInstance⟩
    let I := radicalThickTensorIdealOrderIsoIdeal T S
    have hmem : ∀ X : T, radicalClass X ∈ I ↔ P.carrier X := fun X ↦
      (mem_radicalThickTensorIdealOrderIsoIdeal_symm_iff I X).symm.trans <| by
        change X ∈ (radicalThickTensorIdealOrderIsoIdeal T).symm
          (radicalThickTensorIdealOrderIsoIdeal T S) ↔ P.carrier X
        rw [OrderIso.symm_apply_apply]; rfl
    have : I.IsProper := Order.Ideal.isProper_of_notMem (p := ⊤) fun htop ↦ by
      rw [← radicalClass_unit, hmem] at htop
      exact ObjectProperty.IsPrimeThickIdeal.not_mem_unit P.carrier htop
    { toIdeal := I
      isPrime := Order.Ideal.IsPrime.of_mem_or_mem fun {a b} hab ↦ by
        induction a using _root_.Quotient.ind with | _ X =>
        induction b using _root_.Quotient.ind with | _ Y =>
        change radicalClass X ⊓ radicalClass Y ∈ I at hab
        change radicalClass X ∈ I ∨ radicalClass Y ∈ I
        rw [← radicalClass_tensor, hmem,
          ObjectProperty.prop_tensor_iff_of_isPrimeThickIdeal P.carrier] at hab
        exact hab.imp (hmem X).mpr (hmem Y).mpr }
  left_inv I := PrimeIdealSpectrum.ext <|
    (radicalThickTensorIdealOrderIsoIdeal T).apply_symm_apply I.toIdeal
  right_inv P := BalmerSpectrum.ext <| congrArg RadicalThickTensorIdeal.carrier <|
    (radicalThickTensorIdealOrderIsoIdeal T).symm_apply_apply
      (⟨P.carrier, inferInstance⟩ : RadicalThickTensorIdeal T)
  continuous_toFun := continuous_generateFrom_iff.mpr fun _ ⟨X, ha⟩ ↦ by
    subst ha
    convert PrimeIdealSpectrum.isOpen_basicOpen (radicalClass X) using 2
    ext I
    exact mem_radicalThickTensorIdealOrderIsoIdeal_symm_iff I.toIdeal X
  continuous_invFun := continuous_generateFrom_iff.mpr <| by
    rintro _ ⟨a, rfl⟩
    obtain ⟨X, rfl⟩ := radicalClass_surjective a
    have hpre : (fun P : BalmerSpectrum T ↦
        radicalThickTensorIdealOrderIsoIdeal T
          (⟨P.carrier, inferInstance⟩ : RadicalThickTensorIdeal T)) ⁻¹'
        {I | radicalClass X ∈ I} = balmerOpen X := by
      ext P
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, mem_balmerOpen_iff]
      have hsymm := (radicalThickTensorIdealOrderIsoIdeal T).symm_apply_apply
        (⟨P.carrier, inferInstance⟩ : RadicalThickTensorIdeal T)
      rw [← mem_radicalThickTensorIdealOrderIsoIdeal_symm_iff, hsymm]; rfl
    rw [PrimeIdealSpectrum.basicOpen_def]
    exact hpre ▸ isOpen_balmerOpen X

@[simp, grind =]
theorem primeIdealSpectrumHomeomorphBalmerSpectrum_carrier
    (I : PrimeIdealSpectrum (TensorTriangulatedLattice T)) (X : T) :
    (primeIdealSpectrumHomeomorphBalmerSpectrum T I).carrier X ↔ radicalClass X ∈ I.toIdeal :=
  Iff.rfl

@[simp, grind =]
theorem primeIdealSpectrumHomeomorphBalmerSpectrum_preimage_balmerSupport (X : T) :
    primeIdealSpectrumHomeomorphBalmerSpectrum T ⁻¹' balmerSupport X =
      PrimeIdealSpectrum.supp (radicalClass X) := rfl

/-- In any (not necessarily symmetric) tensor-pretriangulated category `T`, `BalmerSpectrum T` is a
spectral space. -/
scoped instance instSpectralSpaceBalmerSpectrum :
    SpectralSpace (BalmerSpectrum T) := by
  let e := (primeIdealSpectrumHomeomorphBalmerSpectrum T).symm
  have : CompactSpace (BalmerSpectrum T) := e.symm.compactSpace
  exact e.isOpenEmbedding.spectralSpace

variable (T) in
/-- Lattice isomorphism identifying `RadicalThickTensorIdeal T` with the open-set frame
`Opens (HochsterDual (TensorTriangulatedLattice T))` ($\Omega(\mathrm{Spc}(L(\mathcal{T},
\otimes))^\vee)$), sending `S` to $\bigcup_{X \in S} \mathrm{supp}(\langle X \rangle)$. -/
noncomputable def radicalThickTensorIdealOrderIsoOpensHochsterDual :
    RadicalThickTensorIdeal T ≃o
      TopologicalSpace.Opens (HochsterDual (TensorTriangulatedLattice T)) :=
  let L := TensorTriangulatedLattice T
  let hHomeo := hochsterDualHomeomorphJPrimeFilter L
  let eOpens : TopologicalSpace.Opens (Order.JPrimeFilter (Order.finiteSupTopology L)) ≃o
      TopologicalSpace.Opens (HochsterDual L) :=
    { toFun := fun U ↦ ⟨hHomeo ⁻¹' (U : Set _), U.isOpen.preimage hHomeo.continuous⟩
      invFun := fun V ↦ ⟨hHomeo.symm ⁻¹' (V : Set _), V.isOpen.preimage hHomeo.continuous_symm⟩
      left_inv := fun U ↦ by ext P; simp
      right_inv := fun V ↦ by ext I; simp
      map_rel_iff' := fun {U₁ U₂} ↦
        ⟨fun h P hP ↦ by simpa using @h (hHomeo.symm P) (by simpa using hP),
          fun h _ hI ↦ h hI⟩ }
  (radicalThickTensorIdealOrderIsoIdeal T).trans <|
    (Order.JIdeal.orderIsoIdealFiniteSup L).symm.trans <|
      (Order.JIdeal.orderIsoOpens Order.isFiniteCover_finiteSupTopology).trans eOpens

@[simp] theorem coe_radicalThickTensorIdealOrderIsoOpensHochsterDual_apply
    (S : RadicalThickTensorIdeal T) :
    ((radicalThickTensorIdealOrderIsoOpensHochsterDual T S :
        TopologicalSpace.Opens (HochsterDual (TensorTriangulatedLattice T))) :
      Set (HochsterDual (TensorTriangulatedLattice T))) =
      ⋃ X ∈ S, HochsterDual.supp (radicalClass X) := by
  ext I
  change hochsterDualHomeomorphJPrimeFilter (TensorTriangulatedLattice T) I ∈
    ((Order.JIdeal.orderIsoOpens Order.isFiniteCover_finiteSupTopology
      ((Order.JIdeal.orderIsoIdealFiniteSup (TensorTriangulatedLattice T)).symm
        (radicalThickTensorIdealOrderIsoIdeal T S)) : TopologicalSpace.Opens _) : Set _) ↔ _
  rw [Order.JIdeal.coe_orderIsoOpens_apply, Order.JPrimeFilter.mem_openOfJIdeal]
  simp only [Order.JIdeal.mem_orderIsoIdealFiniteSup_symm_iff,
    mem_radicalThickTensorIdealOrderIsoIdeal_iff,
    mem_hochsterDualHomeomorphJPrimeFilter_iff,
    Set.mem_iUnion, exists_prop, HochsterDual.mem_supp]
  exact ⟨fun ⟨_, ⟨X, hXS, rfl⟩, hnot⟩ ↦ ⟨X, hXS, hnot⟩,
    fun ⟨X, hXS, hnot⟩ ↦ ⟨radicalClass X, ⟨X, hXS, rfl⟩, hnot⟩⟩

end TensorPretriangulatedDuality

/-! ### 4. Concrete intended-domain non-vacuity witnesses on
`PeriodicVectorCat ℚ × PeriodicVectorCat ℚ` -/

section RatProdWitnesses

/-- Strict lower bound `⊥ < radicalClass (𝟙_ _, 0)` in
`TensorTriangulatedLattice (PeriodicVectorCat ℚ × PeriodicVectorCat ℚ)`. -/
theorem bot_lt_radicalClass_unit_zero_ratProd :
    (⊥ : TensorTriangulatedLattice (PeriodicVectorCat ℚ × PeriodicVectorCat ℚ)) <
      radicalClass (𝟙_ (PeriodicVectorCat ℚ), (0 : PeriodicVectorCat ℚ)) := by
  refine lt_of_le_of_ne bot_le fun h ↦ ?_
  rw [← radicalClass_zero] at h
  have heq := radicalClass_eq_radicalClass_iff.mp h
  have hle : principalRadicalThick (𝟙_ (PeriodicVectorCat ℚ), (0 : PeriodicVectorCat ℚ)) ≤
      (PeriodicVectorCat.fstZeroPrime ℚ).carrier :=
    heq ▸ principalRadicalThick_le_iff.mpr
      ((PeriodicVectorCat.fstZeroPrime ℚ).carrier.prop_zero)
  exact PeriodicVectorCat.not_isZero_unit ℚ (hle _ (prop_principalRadicalThick_self _))

/-- Strict upper bound `radicalClass (𝟙_ _, 0) < ⊤` in
`TensorTriangulatedLattice (PeriodicVectorCat ℚ × PeriodicVectorCat ℚ)`. -/
theorem radicalClass_unit_zero_lt_top_ratProd :
    radicalClass (𝟙_ (PeriodicVectorCat ℚ), (0 : PeriodicVectorCat ℚ)) <
      (⊤ : TensorTriangulatedLattice (PeriodicVectorCat ℚ × PeriodicVectorCat ℚ)) := by
  refine lt_of_le_of_ne le_top fun h ↦ ?_
  change radicalClass (𝟙_ (PeriodicVectorCat ℚ), (0 : PeriodicVectorCat ℚ)) =
      radicalClass (𝟙_ (PeriodicVectorCat ℚ × PeriodicVectorCat ℚ)) at h
  have heq : principalRadicalThick (𝟙_ (PeriodicVectorCat ℚ), (0 : PeriodicVectorCat ℚ)) = ⊤ :=
    (radicalClass_eq_radicalClass_iff.mp h).trans principalRadicalThick_unit
  have hmem : (PeriodicVectorCat.sndZeroPrime ℚ).carrier
      (𝟙_ (PeriodicVectorCat ℚ), (0 : PeriodicVectorCat ℚ)) :=
    isZero_zero (PeriodicVectorCat ℚ)
  have htop : (⊤ : ObjectProperty (PeriodicVectorCat ℚ × PeriodicVectorCat ℚ)) ≤
      (PeriodicVectorCat.sndZeroPrime ℚ).carrier :=
    heq ▸ principalRadicalThick_le_iff.mpr hmem
  exact ObjectProperty.IsPrimeThickIdeal.not_mem_unit
    (PeriodicVectorCat.sndZeroPrime ℚ).carrier (htop _ trivial)

/-- Non-linearity witness: `radicalClass (𝟙_ _, 0)` and `radicalClass (0, 𝟙_ _)` are incomparable
in `TensorTriangulatedLattice (PeriodicVectorCat ℚ × PeriodicVectorCat ℚ)`. -/
theorem not_radicalClass_unit_zero_le_zero_unit_ratProd :
    ¬ radicalClass (𝟙_ (PeriodicVectorCat ℚ), (0 : PeriodicVectorCat ℚ)) ≤
      radicalClass ((0 : PeriodicVectorCat ℚ), 𝟙_ (PeriodicVectorCat ℚ)) := by
  intro hle
  have hmem : (PeriodicVectorCat.fstZeroPrime ℚ).carrier
      ((0 : PeriodicVectorCat ℚ), 𝟙_ (PeriodicVectorCat ℚ)) :=
    isZero_zero (PeriodicVectorCat ℚ)
  have hsub : principalRadicalThick (𝟙_ (PeriodicVectorCat ℚ), (0 : PeriodicVectorCat ℚ)) ≤
      (PeriodicVectorCat.fstZeroPrime ℚ).carrier :=
    (radicalClass_le_radicalClass_iff.mp hle).trans (principalRadicalThick_le_iff.mpr hmem)
  exact PeriodicVectorCat.not_isZero_unit ℚ (hsub _ (prop_principalRadicalThick_self _))

/-- `TensorTriangulatedLattice (PeriodicVectorCat ℚ × PeriodicVectorCat ℚ)` is nontrivial. -/
instance instNontrivialTensorTriangulatedLatticeRatProd :
    Nontrivial (TensorTriangulatedLattice (PeriodicVectorCat ℚ × PeriodicVectorCat ℚ)) :=
  ⟨⊥, ⊤, (bot_lt_radicalClass_unit_zero_ratProd.trans radicalClass_unit_zero_lt_top_ratProd).ne⟩

/-- `ThickClassPoset (PeriodicVectorCat ℚ × PeriodicVectorCat ℚ)` is nontrivial. -/
instance instNontrivialThickClassPosetRatProd :
    Nontrivial (ThickClassPoset (PeriodicVectorCat ℚ × PeriodicVectorCat ℚ)) :=
  ⟨⊥, thickClass (𝟙_ (PeriodicVectorCat ℚ), (0 : PeriodicVectorCat ℚ)), fun h ↦ by
    have hz : IsZero (𝟙_ (PeriodicVectorCat ℚ), (0 : PeriodicVectorCat ℚ)) :=
      thickClass_eq_bot_iff.mp h.symm
    exact PeriodicVectorCat.not_isZero_unit ℚ ((CategoryTheory.Prod.fst _ _).map_isZero hz)⟩

/-- `RadicalThickTensorIdeal (PeriodicVectorCat ℚ × PeriodicVectorCat ℚ)` is nontrivial. -/
instance instNontrivialRadicalThickTensorIdealRatProd :
    Nontrivial (RadicalThickTensorIdeal (PeriodicVectorCat ℚ × PeriodicVectorCat ℚ)) :=
  ⟨⊥, ⊤, fun h ↦ by
    have hbot : (⊥ : RadicalThickTensorIdeal
        (PeriodicVectorCat ℚ × PeriodicVectorCat ℚ)).carrier ≤
        (PeriodicVectorCat.fstZeroPrime ℚ).carrier :=
      radicalThickClosure_le_iff.mpr fun _ hZ ↦ ObjectProperty.prop_of_isZero _ hZ
    have htop : (⊤ : ObjectProperty (PeriodicVectorCat ℚ × PeriodicVectorCat ℚ)) ≤
        (PeriodicVectorCat.fstZeroPrime ℚ).carrier :=
      (congrArg RadicalThickTensorIdeal.carrier h).symm.le.trans hbot
    exact ObjectProperty.IsPrimeThickIdeal.not_mem_unit
      (PeriodicVectorCat.fstZeroPrime ℚ).carrier (htop _ trivial)⟩

end RatProdWitnesses

end Papers.arxiv_2307_12391

end
