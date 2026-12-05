module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hang Cai, Houshan Fu, Suijie Wang,
   "One-element Extensions of Hyperplane Arrangements", arXiv:2308.09885,
   https://arxiv.org/abs/2308.09885. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.HyperplaneArrangement.CharacteristicPolynomial
public import PaperLib.Geometry.HyperplaneArrangement.Face
public import Mathlib.Algebra.MvPolynomial.Basic

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Foundations for One-Element Extensions of Hyperplane Arrangements

Core definitions and basic structural API for one-element extensions of affine and linear
hyperplane arrangements over an arbitrary field `F`, built directly on the canonical
`HyperplaneArrangement.AffineFlat`, `HyperplaneArrangement.charPolyAffine`, and
`HyperplaneArrangement.FaceOfDim` carriers.

## Main declarations

- **Linear forms & one-element extensions**: `dotForm`, `hypPair`, `normalVec`, `extendArr`,
  `linearizeArr`, `IsEssentialArr`.
- **Localization, restriction & complement partition**: `arrLocalize`, `dirSubspace`, `basePoint`,
  `arrRestrict`, `affineFlatRestrictOrderIso`, `arrComplement`, `arrStratum`, `stratumFlat`,
  `mem_arrStratum_self`, `le_stratumFlat_iff`, `biUnion_arrStratum_eq_univ`,
  `pairwiseDisjoint_arrStratum`.
- **Combinatorial invariants**: `hasAmbientHyperplane`, `charPolyExt`, `whitneyFirstUnsigned`,
  `whitneySecond`, `whitneyDoublyIndexed`, `whitneyCoeff`, `whitneyPoly`, `faceCount`,
  `regionCount`.
- **Adjoint & induced adjoint arrangements**: `zeroFlats`, `oneFlats`, `oneFlatGen`, `adjointArr`,
  `inducedAdjointZero`, `inducedAdjointOne`, `inducedAdjointArr`.

## Source correspondence

`Extension-Affine.tex` (`arXiv:2308.09885`, `\eqref{complement-partition}`,
`\eqref{Whitney-Polynomial}`,
`\eqref{Whitney-Polynomial-I}`, `\eqref{adjoint-arrangement}`,
`\eqref{extension-adjoint-arrangement}`, `\eqref{A_01}`).

## Formalization Notes

None in this module (see `README.md#formalization-notes` for `\label{contraction}`).
-/

public section

namespace Papers.arxiv_2308_09885

open scoped Finset
open HyperplaneArrangement Module

/-! ### 1. Linear forms, hyperplanes, and one-element extensions -/

section Forms

variable {F : Type*} [Field F] {d : ℕ}

/-- The linear functional `x ↦ ∑ i, α i * x i` on `Fin d → F`. -/
def dotForm (α : Fin d → F) : (Fin d → F) →ₗ[F] F :=
  ∑ i : Fin d, α i • LinearMap.proj (R := F) (φ := fun _ : Fin d ↦ F) i

lemma dotForm_def (α : Fin d → F) :
    dotForm α = ∑ i : Fin d, α i • LinearMap.proj (R := F) (φ := fun _ : Fin d ↦ F) i := by
  dsimp only [dotForm]

@[simp, grind =]
theorem dotForm_apply (α x : Fin d → F) : dotForm α x = ∑ i : Fin d, α i * x i := by
  simp [dotForm_def]

@[simp]
theorem dotForm_zero : dotForm (0 : Fin d → F) = 0 := by
  ext x; simp

@[simp]
theorem dotForm_eq_zero_iff {α : Fin d → F} : dotForm α = 0 ↔ α = 0 := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by simp [h]⟩
  have hv := LinearMap.congr_fun h (Pi.single i 1)
  simpa [dotForm_apply, Pi.single_apply] using hv

/-- The affine hyperplane data `(dotForm α, a)` representing `H_{α, a} : α · x = a`. -/
def hypPair (α : Fin d → F) (a : F) : ((Fin d → F) →ₗ[F] F) × F := (dotForm α, a)

lemma hypPair_def (α : Fin d → F) (a : F) : hypPair α a = (dotForm α, a) := by
  dsimp only [hypPair]

@[grind =]
theorem mem_affineHyperplaneSet_hypPair {α x : Fin d → F} {a : F} :
    x ∈ affineHyperplaneSet (hypPair α a) ↔ ∑ i : Fin d, α i * x i = a := by
  simp [hypPair_def, affineHyperplaneSet_def]

/-- Extract the coordinate normal vector `α` of a linear functional `f : (Fin d → F) →ₗ[F] F`. -/
def normalOfLin (f : (Fin d → F) →ₗ[F] F) : Fin d → F := fun i ↦ f (Pi.single i 1)

@[simp, grind =]
theorem normalOfLin_apply (f : (Fin d → F) →ₗ[F] F) (i : Fin d) :
    normalOfLin f i = f (Pi.single i 1) := by
  dsimp only [normalOfLin]

@[simp]
theorem dotForm_normalOfLin (f : (Fin d → F) →ₗ[F] F) : dotForm (normalOfLin f) = f := by
  refine LinearMap.ext fun x ↦ ?_
  have hx : x = ∑ i : Fin d, x i • Pi.single i (1 : F) := by
    ext j; simp [Pi.single_apply]
  rw [dotForm_apply]
  conv_rhs => rw [hx, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm]; rfl

@[simp]
theorem normalOfLin_dotForm (α : Fin d → F) : normalOfLin (dotForm α) = α := by
  ext i; simp [normalOfLin, Pi.single_apply]

/-- Normal vector `α_i` of the `i`-th hyperplane in an indexed coordinate arrangement `A`. -/
def normalVec {ι : Type*} (A : ι → ((Fin d → F) →ₗ[F] F) × F) (i : ι) : Fin d → F :=
  normalOfLin (A i).1

@[simp]
theorem dotForm_normalVec {ι : Type*} (A : ι → ((Fin d → F) →ₗ[F] F) × F) (i : ι) :
    dotForm (normalVec A i) = (A i).1 :=
  dotForm_normalOfLin (A i).1

/-- One-element extension `A + H_{α, a}` obtained by appending `H_{α, a}` at index `m`. -/
def extendArr {m : ℕ} (A : Fin m → ((Fin d → F) →ₗ[F] F) × F) (α : Fin d → F) (a : F) :
    Fin (m + 1) → ((Fin d → F) →ₗ[F] F) × F :=
  Fin.snoc A (hypPair α a)

lemma extendArr_def {m : ℕ} (A : Fin m → ((Fin d → F) →ₗ[F] F) × F) (α : Fin d → F) (a : F) :
    extendArr A α a = Fin.snoc A (hypPair α a) := by
  dsimp only [extendArr]

@[simp, grind =]
theorem extendArr_castSucc {m : ℕ} (A : Fin m → ((Fin d → F) →ₗ[F] F) × F) (α : Fin d → F) (a : F)
    (i : Fin m) : extendArr A α a i.castSucc = A i := by
  simp [extendArr_def]

@[simp, grind =]
theorem extendArr_last {m : ℕ} (A : Fin m → ((Fin d → F) →ₗ[F] F) × F) (α : Fin d → F) (a : F) :
    extendArr A α a (Fin.last m) = hypPair α a := by
  simp [extendArr_def]

/-- Linearization `A^o = {H_{α_i} | i}` replacing each constant term with `0`. -/
def linearizeArr {ι : Type*} (A : ι → ((Fin d → F) →ₗ[F] F) × F) :
    ι → ((Fin d → F) →ₗ[F] F) × F :=
  fun i ↦ ((A i).1, 0)

@[simp, grind =]
theorem linearizeArr_apply {ι : Type*} (A : ι → ((Fin d → F) →ₗ[F] F) × F) (i : ι) :
    linearizeArr A i = ((A i).1, 0) := by
  dsimp only [linearizeArr]

/-- An arrangement `A` in `Fin d → F` is essential if its normal vectors span `Fin d → F`. -/
def IsEssentialArr {ι : Type*} (A : ι → ((Fin d → F) →ₗ[F] F) × F) : Prop :=
  Submodule.span F (Set.range (normalVec A)) = ⊤

lemma isEssentialArr_def {ι : Type*} (A : ι → ((Fin d → F) →ₗ[F] F) × F) :
    IsEssentialArr A ↔ Submodule.span F (Set.range (normalVec A)) = ⊤ := Iff.rfl

end Forms

/-! ### 2. Localization, restriction, and complement stratum partition -/

section Complement

variable {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- The arrangement complement `M(A) = V \ ⋃ i, H_i`. -/
def arrComplement (A : ι → (V →ₗ[F] F) × F) : Set V :=
  Set.univ \ ⋃ i : ι, affineHyperplaneSet (A i)

@[simp, grind =]
theorem mem_arrComplement_iff {A : ι → (V →ₗ[F] F) × F} {x : V} :
    x ∈ arrComplement A ↔ ∀ i : ι, x ∉ affineHyperplaneSet (A i) := by
  simp [arrComplement]

end Complement

section RestrictAndStrata

variable {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V] [Fintype ι]

/-- Localization `A_X = {i | X ⊆ H_i}` of an affine arrangement `A` at an affine flat `X`. -/
noncomputable def arrLocalize (A : ι → (V →ₗ[F] F) × F) (X : AffineFlat A) : Finset ι := by
  classical exact Finset.univ.filter fun i ↦ X.set ⊆ affineHyperplaneSet (A i)

@[simp, grind =]
theorem mem_arrLocalize_iff {A : ι → (V →ₗ[F] F) × F} {X : AffineFlat A} {i : ι} :
    i ∈ arrLocalize A X ↔ X.set ⊆ affineHyperplaneSet (A i) := by
  classical simp [arrLocalize]

/-- Direction subspace `vectorSpan F X.set ≤ V` of an affine flat `X`. -/
def dirSubspace {A : ι → (V →ₗ[F] F) × F} (X : AffineFlat A) : Submodule F V :=
  vectorSpan F X.set

lemma dirSubspace_def {A : ι → (V →ₗ[F] F) × F} (X : AffineFlat A) :
    dirSubspace X = vectorSpan F X.set := by
  dsimp only [dirSubspace]

/-- Chosen basepoint in `X.set` used to parameterize `X.set` by `dirSubspace X`. -/
noncomputable def basePoint {A : ι → (V →ₗ[F] F) × F} (X : AffineFlat A) : V :=
  X.set_nonempty.choose

theorem basePoint_mem {A : ι → (V →ₗ[F] F) × F} (X : AffineFlat A) : basePoint X ∈ X.set :=
  X.set_nonempty.choose_spec

/-- Every point of `X.set` equals `basePoint X + v` for a unique `v ∈ dirSubspace X`. -/
theorem mem_affineFlat_set_iff_add_dirSubspace {A : ι → (V →ₗ[F] F) × F} (X : AffineFlat A)
    {x : V} : x ∈ X.set ↔ ∃ v : ↥(dirSubspace X), basePoint X + v.1 = x := by
  obtain ⟨hne, S, _, hSX⟩ := mem_affineFlatFinset_iff.mp X.2
  have hdir : dirSubspace X = ⨅ i ∈ S, LinearMap.ker (A i).1 :=
    vectorSpan_affineFlat_eq_iInf_ker hne hSX
  have hb : ∀ i ∈ S, (A i).1 (basePoint X) = (A i).2 := fun i hi ↦ by
    have hb0 : basePoint X ∈ X.set := basePoint_mem X
    rw [AffineFlat.set_def, ← hSX] at hb0
    exact mem_affineHyperplaneSet_iff.mp (Set.mem_iInter₂.mp hb0 i hi)
  refine ⟨fun hx ↦ ?_, ?_⟩
  · refine ⟨⟨x - basePoint X, ?_⟩, add_sub_cancel _ _⟩
    rw [hdir, Submodule.mem_iInf]; intro i; rw [Submodule.mem_iInf]; intro hi
    have hx0 : x ∈ X.set := hx
    rw [AffineFlat.set_def, ← hSX] at hx0
    rw [LinearMap.mem_ker, map_sub, hb i hi,
      mem_affineHyperplaneSet_iff.mp (Set.mem_iInter₂.mp hx0 i hi), sub_self]
  · rintro ⟨v, rfl⟩
    rw [AffineFlat.set_def, ← hSX]
    refine Set.mem_iInter₂.mpr fun i hi ↦ ?_
    have hv0 : v.1 ∈ ⨅ i ∈ S, LinearMap.ker (A i).1 := by rw [← hdir]; exact v.2
    have hv := LinearMap.mem_ker.mp
      ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hv0 i) hi)
    rw [mem_affineHyperplaneSet_iff, map_add, hb i hi, hv, add_zero]

/-- Restriction `A / X` of `A` to an affine flat `X : AffineFlat A`, modeled on `dirSubspace X`
via `v ↦ basePoint X + v`. -/
noncomputable def arrRestrict (A : ι → (V →ₗ[F] F) × F) (X : AffineFlat A) :
    {i : ι // ¬ X.set ⊆ affineHyperplaneSet (A i)} → (↥(dirSubspace X) →ₗ[F] F) × F :=
  fun i ↦ ((A i.1).1.comp (dirSubspace X).subtype, (A i.1).2 - (A i.1).1 (basePoint X))

@[simp, grind =]
theorem arrRestrict_apply (A : ι → (V →ₗ[F] F) × F) (X : AffineFlat A)
    (i : {i : ι // ¬ X.set ⊆ affineHyperplaneSet (A i)}) :
    arrRestrict A X i =
      ((A i.1).1.comp (dirSubspace X).subtype, (A i.1).2 - (A i.1).1 (basePoint X)) := by
  dsimp only [arrRestrict]

@[grind =]
theorem mem_affineHyperplaneSet_arrRestrict {A : ι → (V →ₗ[F] F) × F} {X : AffineFlat A}
    {i : {i : ι // ¬ X.set ⊆ affineHyperplaneSet (A i)}} {v : ↥(dirSubspace X)} :
    v ∈ affineHyperplaneSet (arrRestrict A X i) ↔
      basePoint X + v.1 ∈ affineHyperplaneSet (A i.1) := by
  simp only [arrRestrict, mem_affineHyperplaneSet_iff, LinearMap.comp_apply,
    Submodule.coe_subtype, map_add]
  exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

private lemma arrRestrict_lin_ne_zero_of_inter_nonempty {A : ι → (V →ₗ[F] F) × F}
    {X : AffineFlat A} {i : {i : ι // ¬ X.set ⊆ affineHyperplaneSet (A i)}}
    (hne : (X.set ∩ affineHyperplaneSet (A i.1)).Nonempty) :
    (arrRestrict A X i).1 ≠ 0 := by
  intro h0
  obtain ⟨y, hyX, hyi⟩ := hne
  obtain ⟨v₀, rfl⟩ := (mem_affineFlat_set_iff_add_dirSubspace X).mp hyX
  have hyi' : v₀ ∈ affineHyperplaneSet (arrRestrict A X i) :=
    mem_affineHyperplaneSet_arrRestrict.mpr hyi
  rw [mem_affineHyperplaneSet_iff, h0, LinearMap.zero_apply] at hyi'
  apply i.2; intro x hxX
  obtain ⟨v, rfl⟩ := (mem_affineFlat_set_iff_add_dirSubspace X).mp hxX
  rw [← mem_affineHyperplaneSet_arrRestrict, mem_affineHyperplaneSet_iff, h0,
    LinearMap.zero_apply, hyi']

theorem image_restrict_mem_affineFlatFinset {A : ι → (V →ₗ[F] F) × F} (X : AffineFlat A)
    [Fintype {i : ι // ¬ X.set ⊆ affineHyperplaneSet (A i)}]
    (Y : AffineFlat (arrRestrict A X)) :
    ((fun v : ↥(dirSubspace X) ↦ basePoint X + v.1) '' Y.set) ∈ affineFlatFinset A := by
  classical
  obtain ⟨⟨v₀, hv₀⟩, S, hS, hSY⟩ := mem_affineFlatFinset_iff.mp Y.2
  obtain ⟨_, SX, hSX_ne, hSX_eq⟩ := mem_affineFlatFinset_iff.mp X.2
  let T : Finset ι := SX ∪ S.image Subtype.val
  have hT_ne : ∀ j ∈ T, (A j).1 ≠ 0 := fun j hj ↦ by
    rcases Finset.mem_union.mp hj with hjX | hjS
    · exact hSX_ne j hjX
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hjS
      intro h0; exact hS k hk (by simp [arrRestrict, h0])
  have hT_eq : (⋂ j ∈ T, affineHyperplaneSet (A j)) =
      (fun v : ↥(dirSubspace X) ↦ basePoint X + v.1) '' Y.set := by
    ext x; constructor
    · intro hx
      have hxX : x ∈ X.set := by
        rw [AffineFlat.set_def, ← hSX_eq]
        exact Set.mem_iInter₂.mpr fun j hj ↦
          Set.mem_iInter₂.mp hx j (Finset.mem_union_left _ hj)
      obtain ⟨v, rfl⟩ := (mem_affineFlat_set_iff_add_dirSubspace X).mp hxX
      refine ⟨v, ?_, rfl⟩
      rw [AffineFlat.set_def, ← hSY]; refine Set.mem_iInter₂.mpr fun k hk ↦ ?_
      rw [mem_affineHyperplaneSet_arrRestrict]
      exact Set.mem_iInter₂.mp hx k.1
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hk))
    · rintro ⟨v, hvY, rfl⟩
      have hvX : basePoint X + v.1 ∈ X.set :=
        (mem_affineFlat_set_iff_add_dirSubspace X).mpr ⟨v, rfl⟩
      rw [AffineFlat.set_def, ← hSX_eq] at hvX
      refine Set.mem_iInter₂.mpr fun j hj ↦ ?_
      rcases Finset.mem_union.mp hj with hjX | hjS
      · exact Set.mem_iInter₂.mp hvX j hjX
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hjS
        rw [← mem_affineHyperplaneSet_arrRestrict]
        rw [AffineFlat.set_def, ← hSY] at hvY
        exact Set.mem_iInter₂.mp hvY k hk
  exact mem_affineFlatFinset_iff.mpr
    ⟨⟨basePoint X + v₀.1, ⟨v₀, hv₀, rfl⟩⟩, T, hT_ne, hT_eq⟩

theorem preimage_restrict_mem_affineFlatFinset {A : ι → (V →ₗ[F] F) × F} (X : AffineFlat A)
    [Fintype {i : ι // ¬ X.set ⊆ affineHyperplaneSet (A i)}]
    (Z : Set.Ici X) :
    ({v : ↥(dirSubspace X) | basePoint X + v.1 ∈ Z.1.set}) ∈
      affineFlatFinset (arrRestrict A X) := by
  classical
  obtain ⟨⟨z₀, hz₀⟩, SZ, hSZ_ne, hSZ_eq⟩ := mem_affineFlatFinset_iff.mp Z.1.2
  have hZX : Z.1.set ⊆ X.set := Z.2
  obtain ⟨v₀, hv₀⟩ := (mem_affineFlat_set_iff_add_dirSubspace X).mp (hZX hz₀)
  let S : Finset {i : ι // ¬ X.set ⊆ affineHyperplaneSet (A i)} :=
    Finset.univ.filter fun k ↦ k.1 ∈ SZ
  have hS_ne : ∀ k ∈ S, (arrRestrict A X k).1 ≠ 0 := fun k hk ↦ by
    have hz₀' : z₀ ∈ Z.1.set := hz₀
    rw [AffineFlat.set_def, ← hSZ_eq] at hz₀'
    exact arrRestrict_lin_ne_zero_of_inter_nonempty ⟨z₀, hZX hz₀,
      Set.mem_iInter₂.mp hz₀' k.1 (Finset.mem_filter.mp hk).2⟩
  have hS_eq : (⋂ k ∈ S, affineHyperplaneSet (arrRestrict A X k)) =
      {v : ↥(dirSubspace X) | basePoint X + v.1 ∈ Z.1.set} := by
    ext v; simp only [Set.mem_iInter, mem_affineHyperplaneSet_arrRestrict, S, Finset.mem_filter,
      Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    refine ⟨fun h ↦ ?_, fun hv i hi ↦ ?_⟩
    · rw [AffineFlat.set_def, ← hSZ_eq]; refine Set.mem_iInter₂.mpr fun i hi ↦ ?_
      by_cases hiX : X.set ⊆ affineHyperplaneSet (A i)
      · exact hiX ((mem_affineFlat_set_iff_add_dirSubspace X).mpr ⟨v, rfl⟩)
      · exact h ⟨i, hiX⟩ hi
    · rw [AffineFlat.set_def, ← hSZ_eq] at hv
      exact Set.mem_iInter₂.mp hv i hi
  exact mem_affineFlatFinset_iff.mpr
    ⟨⟨v₀, by rw [Set.mem_ofPred_eq, hv₀]; exact hz₀⟩, S, hS_ne, hS_eq⟩

/-- Canonical order isomorphism `AffineFlat (arrRestrict A X) ≃o Set.Ici X`. -/
@[expose] noncomputable def affineFlatRestrictOrderIso (A : ι → (V →ₗ[F] F) × F) (X : AffineFlat A)
    [Fintype {i : ι // ¬ X.set ⊆ affineHyperplaneSet (A i)}] :
    AffineFlat (arrRestrict A X) ≃o Set.Ici X where
  toFun Y :=
    ⟨⟨OrderDual.toDual ((fun v : ↥(dirSubspace X) ↦ basePoint X + v.1) '' Y.set),
      image_restrict_mem_affineFlatFinset X Y⟩, by
      change ((fun v : ↥(dirSubspace X) ↦ basePoint X + v.1) '' Y.set) ⊆ X.set
      rintro _ ⟨v, _, rfl⟩
      exact (mem_affineFlat_set_iff_add_dirSubspace X).mpr ⟨v, rfl⟩⟩
  invFun Z :=
    ⟨OrderDual.toDual {v : ↥(dirSubspace X) | basePoint X + v.1 ∈ Z.1.set},
      preimage_restrict_mem_affineFlatFinset X Z⟩
  left_inv Y := AffineFlat.ext (by
    ext v
    change (∃ u ∈ Y.set, basePoint X + u.1 = basePoint X + v.1) ↔ v ∈ Y.set
    exact ⟨fun ⟨u, hu, heq⟩ ↦ by
      have : u = v := Subtype.ext (add_left_cancel heq); exact this ▸ hu, fun hv ↦ ⟨v, hv, rfl⟩⟩)
  right_inv Z := Subtype.ext (AffineFlat.ext (by
    ext x
    change (∃ v : ↥(dirSubspace X), basePoint X + v.1 ∈ Z.1.set ∧ basePoint X + v.1 = x) ↔
      x ∈ Z.1.set
    refine ⟨fun ⟨v, hv, heq⟩ ↦ heq ▸ hv, fun hx ↦ ?_⟩
    obtain ⟨v, rfl⟩ := (mem_affineFlat_set_iff_add_dirSubspace X).mp (Z.2 hx)
    exact ⟨v, hx, rfl⟩))
  map_rel_iff' := fun {Y₁ Y₂} ↦ by
    change ((fun v : ↥(dirSubspace X) ↦ basePoint X + v.1) '' Y₂.set) ⊆
      ((fun v : ↥(dirSubspace X) ↦ basePoint X + v.1) '' Y₁.set) ↔ Y₂.set ⊆ Y₁.set
    refine ⟨fun h v hv ↦ ?_, fun h ↦ Set.image_mono h⟩
    obtain ⟨u, hu, heq⟩ := h ⟨v, hv, rfl⟩
    have : u = v := Subtype.ext (add_left_cancel heq); exact this ▸ hu

@[simp, grind =]
theorem set_affineFlatRestrictOrderIso (A : ι → (V →ₗ[F] F) × F) (X : AffineFlat A)
    [Fintype {i : ι // ¬ X.set ⊆ affineHyperplaneSet (A i)}]
    (Y : AffineFlat (arrRestrict A X)) :
    (affineFlatRestrictOrderIso A X Y).1.set =
      (fun v : ↥(dirSubspace X) ↦ basePoint X + v.1) '' Y.set := rfl

@[simp, grind =]
theorem set_affineFlatRestrictOrderIso_symm (A : ι → (V →ₗ[F] F) × F) (X : AffineFlat A)
    [Fintype {i : ι // ¬ X.set ⊆ affineHyperplaneSet (A i)}]
    (Z : Set.Ici X) :
    ((affineFlatRestrictOrderIso A X).symm Z).set =
      {v : ↥(dirSubspace X) | basePoint X + v.1 ∈ Z.1.set} := rfl

/-- `affineFlatRestrictOrderIso` preserves affine dimension. -/
theorem affineFlatDim_affineFlatRestrictOrderIso (A : ι → (V →ₗ[F] F) × F) (X : AffineFlat A)
    [Fintype {i : ι // ¬ X.set ⊆ affineHyperplaneSet (A i)}]
    (Y : AffineFlat (arrRestrict A X)) :
    affineFlatDim (affineFlatRestrictOrderIso A X Y).1 = affineFlatDim Y := by
  rw [affineFlatDim_def, affineFlatDim_def, set_affineFlatRestrictOrderIso]
  have hmap : (vectorSpan F Y.set).map (dirSubspace X).subtype =
      vectorSpan F ((fun v : ↥(dirSubspace X) ↦ basePoint X + v.1) '' Y.set) := by
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap, vectorSpan_def, Submodule.span_le]
      rintro _ ⟨u, hu, v, hv, rfl⟩
      change u.1 - v.1 ∈ vectorSpan F ((fun w : ↥(dirSubspace X) ↦ basePoint X + w.1) '' Y.set)
      rw [show u.1 - v.1 = (basePoint X + u.1) - (basePoint X + v.1) by abel]
      exact vsub_mem_vectorSpan F (s := (fun w : ↥(dirSubspace X) ↦ basePoint X + w.1) '' Y.set)
        (Set.mem_image_of_mem _ hu) (Set.mem_image_of_mem _ hv)
    · rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
      change (basePoint X + u.1) - (basePoint X + v.1) ∈
        (vectorSpan F Y.set).map (dirSubspace X).subtype
      rw [show (basePoint X + u.1) - (basePoint X + v.1) = u.1 - v.1 by abel]
      refine ⟨u - v, ?_, rfl⟩
      exact vsub_mem_vectorSpan F (s := Y.set) hu hv
  have hfin := LinearEquiv.finrank_eq
    (Submodule.equivMapOfInjective (dirSubspace X).subtype
      (Submodule.injective_subtype _) (vectorSpan F Y.set))
  rw [hmap] at hfin; exact hfin.symm

/-- The stratum `M(A / X) ⊆ X.set` of points whose minimal containing flat in `L(A)` is `X`. -/
def arrStratum (A : ι → (V →ₗ[F] F) × F) (X : AffineFlat A) : Set V :=
  {x ∈ X.set | ∀ i : ι, ¬ X.set ⊆ affineHyperplaneSet (A i) → x ∉ affineHyperplaneSet (A i)}

@[simp, grind =]
theorem mem_arrStratum_iff {A : ι → (V →ₗ[F] F) × F} {X : AffineFlat A} {x : V} :
    x ∈ arrStratum A X ↔
      x ∈ X.set ∧ ∀ i : ι, ¬ X.set ⊆ affineHyperplaneSet (A i) → x ∉ affineHyperplaneSet (A i) :=
  Iff.rfl

/-- Inclusion-minimal flat `X_x ∈ L(A)` containing `x : V` (maximal in reverse inclusion). -/
noncomputable def stratumFlat (A : ι → (V →ₗ[F] F) × F) (x : V) : AffineFlat A := by
  classical
  let S : Finset ι := Finset.univ.filter fun i ↦ (A i).1 ≠ 0 ∧ x ∈ affineHyperplaneSet (A i)
  refine ⟨OrderDual.toDual (⋂ i ∈ S, affineHyperplaneSet (A i)), ?_⟩
  refine mem_affineFlatFinset_iff.mpr ⟨⟨x, Set.mem_iInter₂.mpr fun i hi ↦
    (Finset.mem_filter.mp hi).2.2⟩, S, fun i hi ↦ (Finset.mem_filter.mp hi).2.1, rfl⟩

theorem mem_stratumFlat_set (A : ι → (V →ₗ[F] F) × F) (x : V) : x ∈ (stratumFlat A x).set := by
  classical
  change x ∈ ⋂ i ∈ Finset.univ.filter _, affineHyperplaneSet (A i)
  exact Set.mem_iInter₂.mpr fun i hi ↦ (Finset.mem_filter.mp hi).2.2

theorem le_stratumFlat_iff (A : ι → (V →ₗ[F] F) × F) (x : V) (X : AffineFlat A) :
    X ≤ stratumFlat A x ↔ x ∈ X.set := by
  classical
  refine ⟨fun hle ↦ (AffineFlat.le_iff.mp hle) (mem_stratumFlat_set A x), fun hxX ↦ ?_⟩
  obtain ⟨_, S, hS, hSX⟩ := mem_affineFlatFinset_iff.mp X.2
  rw [AffineFlat.le_iff, AffineFlat.set_def, AffineFlat.set_def, ← hSX]
  have hxS : x ∈ ⋂ i ∈ S, affineHyperplaneSet (A i) := by
    rw [hSX]; exact hxX
  exact Set.iInter₂_mono' fun i hi ↦
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hS i hi,
      Set.mem_iInter₂.mp hxS i hi⟩, subset_rfl⟩

theorem mem_arrStratum_self (A : ι → (V →ₗ[F] F) × F) (x : V) :
    x ∈ arrStratum A (stratumFlat A x) := by
  refine ⟨mem_stratumFlat_set A x, fun i hnot hxi ↦ hnot ?_⟩
  by_cases hi0 : (A i).1 = 0
  · intro y _
    have hx0 := mem_affineHyperplaneSet_iff.mp hxi
    rw [hi0, LinearMap.zero_apply] at hx0
    rw [mem_affineHyperplaneSet_iff, hi0, LinearMap.zero_apply, hx0]
  · intro y hy
    classical
    change y ∈ ⋂ j ∈ Finset.univ.filter _, affineHyperplaneSet (A j) at hy
    exact Set.mem_iInter₂.mp hy i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi0, hxi⟩)

theorem mem_arrStratum_iff_stratumFlat_eq (A : ι → (V →ₗ[F] F) × F) (x : V) (X : AffineFlat A) :
    x ∈ arrStratum A X ↔ stratumFlat A x = X := by
  refine ⟨fun hx ↦ le_antisymm ?_ ((le_stratumFlat_iff A x X).mpr hx.1),
    fun h ↦ h ▸ mem_arrStratum_self A x⟩
  obtain ⟨_, S, _, hSX⟩ := mem_affineFlatFinset_iff.mp (stratumFlat A x).2
  rw [AffineFlat.le_iff]
  intro y hy
  have hsub : ∀ i ∈ S, X.set ⊆ affineHyperplaneSet (A i) := fun i hi ↦ by
    by_contra hnot
    have hxi : x ∈ affineHyperplaneSet (A i) := by
      have hx0 : x ∈ (stratumFlat A x).set := mem_stratumFlat_set A x
      rw [AffineFlat.set_def, ← hSX] at hx0
      exact Set.mem_iInter₂.mp hx0 i hi
    exact hx.2 i hnot hxi
  rw [AffineFlat.set_def, ← hSX]
  exact Set.mem_iInter₂.mpr fun i hi ↦ hsub i hi hy

theorem pairwiseDisjoint_arrStratum (A : ι → (V →ₗ[F] F) × F) :
    (Set.univ : Set (AffineFlat A)).PairwiseDisjoint (arrStratum A) := by
  intro X _ Y _ hne
  refine Set.disjoint_left.mpr fun x hxX hxY ↦ hne ?_
  rw [← (mem_arrStratum_iff_stratumFlat_eq A x X).mp hxX,
    ← (mem_arrStratum_iff_stratumFlat_eq A x Y).mp hxY]

theorem biUnion_arrStratum_eq_univ (A : ι → (V →ₗ[F] F) × F) :
    (⋃ X : AffineFlat A, arrStratum A X) = Set.univ := by
  ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact ⟨stratumFlat A x, mem_arrStratum_self A x⟩

/-- Bijection between the stratum `arrStratum A X` and `arrComplement (arrRestrict A X)`. -/
noncomputable def arrStratumEquivComplementRestrict (A : ι → (V →ₗ[F] F) × F) (X : AffineFlat A) :
    arrStratum A X ≃ arrComplement (arrRestrict A X) where
  toFun x := ⟨⟨x.1 - basePoint X, by
      obtain ⟨v, hv⟩ := (mem_affineFlat_set_iff_add_dirSubspace X).mp x.2.1
      have hsub : x.1 - basePoint X = v.1 := sub_eq_of_eq_add' hv.symm
      rw [hsub]; exact v.2⟩,
    by
      rw [mem_arrComplement_iff]; intro k hk
      rw [mem_affineHyperplaneSet_arrRestrict, add_sub_cancel] at hk
      exact x.2.2 k.1 k.2 hk⟩
  invFun v := ⟨basePoint X + v.1.1, by
    refine ⟨(mem_affineFlat_set_iff_add_dirSubspace X).mpr ⟨v.1, rfl⟩, fun i hi hmem ↦ ?_⟩
    exact mem_arrComplement_iff.mp v.2 ⟨i, hi⟩ (mem_affineHyperplaneSet_arrRestrict.mpr hmem)⟩
  left_inv x := Subtype.ext (add_sub_cancel _ _)
  right_inv v := Subtype.ext (Subtype.ext (add_sub_cancel_left _ _))

end RestrictAndStrata

/-! ### 3. Combinatorial invariants: characteristic & Whitney polynomials, faces -/

section Invariants

variable {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V] [Fintype ι]

/-- Predicate that the ambient space `V` is itself a degenerate hyperplane `(0, 0)` of `A`. -/
def hasAmbientHyperplane (A : ι → (V →ₗ[F] F) × F) : Prop :=
  ∃ i : ι, A i = 0

omit [Fintype ι] in
lemma hasAmbientHyperplane_def (A : ι → (V →ₗ[F] F) × F) :
    hasAmbientHyperplane A ↔ ∃ i : ι, A i = 0 := Iff.rfl

/-- Characteristic polynomial `χ(A, t)`, equal to `0` when `V ∈ A` and `charPolyAffine A`
otherwise. -/
noncomputable def charPolyExt (A : ι → (V →ₗ[F] F) × F) : Polynomial ℤ := by
  classical exact if hasAmbientHyperplane A then 0 else charPolyAffine A

lemma charPolyExt_of_hasAmbientHyperplane {A : ι → (V →ₗ[F] F) × F}
    (h : hasAmbientHyperplane A) : charPolyExt A = 0 := by
  classical simp [charPolyExt, h]

lemma charPolyExt_of_not_hasAmbientHyperplane {A : ι → (V →ₗ[F] F) × F}
    (h : ¬ hasAmbientHyperplane A) : charPolyExt A = charPolyAffine A := by
  classical simp [charPolyExt, h]

/-- Unsigned Whitney number of the first kind `w_k^+(A)`. -/
noncomputable def whitneyFirstUnsigned (A : ι → (V →ₗ[F] F) × F) (k : ℕ) : ℕ :=
  ((charPolyExt A).coeff (finrank F V - k)).natAbs

lemma whitneyFirstUnsigned_def (A : ι → (V →ₗ[F] F) × F) (k : ℕ) :
    whitneyFirstUnsigned A k = ((charPolyExt A).coeff (finrank F V - k)).natAbs := by
  dsimp only [whitneyFirstUnsigned]

/-- Whitney number of the second kind `W_k(A)`, counting flats of codimension `k`. -/
noncomputable def whitneySecond (A : ι → (V →ₗ[F] F) × F) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun X : AffineFlat A ↦ finrank F V - affineFlatDim X = k).card

lemma whitneySecond_def (A : ι → (V →ₗ[F] F) × F) (k : ℕ) :
    whitneySecond A k =
      (Finset.univ.filter fun X : AffineFlat A ↦ finrank F V - affineFlatDim X = k).card := by
  dsimp only [whitneySecond]

/-- Doubly indexed Whitney number of the first kind `w_{ij}(A)`. -/
@[expose] noncomputable def whitneyDoublyIndexed (A : ι → (V →ₗ[F] F) × F) (i j : ℕ) : ℤ := by
  classical
  exact ∑ X : AffineFlat A, ∑ Y ∈ Finset.univ.filter (fun Y : AffineFlat A ↦ X ≤ Y),
    if finrank F V - affineFlatDim X = i ∧ finrank F V - affineFlatDim Y = j then
      affineMobius A X Y
    else 0

lemma whitneyDoublyIndexed_def (A : ι → (V →ₗ[F] F) × F) (i j : ℕ) :
    whitneyDoublyIndexed A i j = by
      classical
      exact ∑ X : AffineFlat A, ∑ Y ∈ Finset.univ.filter (fun Y : AffineFlat A ↦ X ≤ Y),
        if finrank F V - affineFlatDim X = i ∧ finrank F V - affineFlatDim Y = j then
          affineMobius A X Y
        else 0 := by
  dsimp only [whitneyDoublyIndexed]

/-- Unsigned coefficient `c_{ij}(A)` of the Whitney polynomial `w(A; s, t)`. -/
@[expose] noncomputable def whitneyCoeff (A : ι → (V →ₗ[F] F) × F) (i j : ℕ) : ℕ := by
  classical
  exact if hasAmbientHyperplane A then 0 else
    (Finset.univ.filter fun X : AffineFlat A ↦ affineFlatDim X = i).sum fun X ↦
      whitneyFirstUnsigned (arrRestrict A X) j

lemma whitneyCoeff_def (A : ι → (V →ₗ[F] F) × F) (i j : ℕ) :
    whitneyCoeff A i j = by
      classical
      exact if hasAmbientHyperplane A then 0 else
        (Finset.univ.filter fun X : AffineFlat A ↦ affineFlatDim X = i).sum fun X ↦
          whitneyFirstUnsigned (arrRestrict A X) j := by
  dsimp only [whitneyCoeff]

/-- Bivariate Whitney polynomial `w(A; s, t)` in `ℤ[X₀, X₁]` (`X₀ = s`, `X₁ = t`). -/
@[expose] noncomputable def whitneyPoly (A : ι → (V →ₗ[F] F) × F) : MvPolynomial (Fin 2) ℤ := by
  classical
  exact if hasAmbientHyperplane A then 0 else
    ∑ X : AffineFlat A, ∑ Y ∈ Finset.univ.filter (fun Y : AffineFlat A ↦ X ≤ Y),
      MvPolynomial.C (affineMobius A X Y) *
        MvPolynomial.X 0 ^ (finrank F V - affineFlatDim X) *
        MvPolynomial.X 1 ^ affineFlatDim Y

lemma whitneyPoly_def (A : ι → (V →ₗ[F] F) × F) :
    whitneyPoly A = by
      classical
      exact if hasAmbientHyperplane A then 0 else
        ∑ X : AffineFlat A, ∑ Y ∈ Finset.univ.filter (fun Y : AffineFlat A ↦ X ≤ Y),
          MvPolynomial.C (affineMobius A X Y) *
            MvPolynomial.X 0 ^ (finrank F V - affineFlatDim X) *
            MvPolynomial.X 1 ^ affineFlatDim Y := by
  dsimp only [whitneyPoly]

end Invariants

section AmbientHyperplaneExtensions

variable {F : Type*} [Field F] {d m : ℕ}

/-- Extending any arrangement `A` by `H_{0, 0}` introduces the ambient hyperplane `(0, 0)`. -/
theorem hasAmbientHyperplane_extendArr_zero
    (A : Fin m → ((Fin d → F) →ₗ[F] F) × F) :
    hasAmbientHyperplane (extendArr A 0 0) :=
  ⟨Fin.last m, by rw [extendArr_last, hypPair_def, dotForm_zero]; rfl⟩

/-- Any one-element extension of an arrangement containing `(0, 0)` still contains `(0, 0)`. -/
theorem hasAmbientHyperplane_extendArr_of_left
    {A : Fin m → ((Fin d → F) →ₗ[F] F) × F} (hA : hasAmbientHyperplane A)
    (α : Fin d → F) (a : F) :
    hasAmbientHyperplane (extendArr A α a) := by
  obtain ⟨i, hi⟩ := hA
  exact ⟨i.castSucc, by rw [extendArr_castSucc]; exact hi⟩

end AmbientHyperplaneExtensions

section RealFaces

variable {V ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι]

/-- Number `f_k(A)` of `k`-dimensional faces of a real affine hyperplane arrangement (`0` if
`V ∈ A`). -/
@[expose] noncomputable def faceCount (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (k : ℕ) : ℕ := by
  classical exact if hasAmbientHyperplane A then 0 else Fintype.card (FaceOfDim A k)

lemma faceCount_def (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (k : ℕ) :
    faceCount A k = by
      classical exact if hasAmbientHyperplane A then 0 else Fintype.card (FaceOfDim A k) := by
  dsimp only [faceCount]

/-- Number `r(A) = f_d(A)` of full-dimensional regions of a real affine arrangement. -/
@[expose] noncomputable def regionCount (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) : ℕ :=
  faceCount A (finrank ℝ V)

lemma regionCount_def (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) :
    regionCount A = faceCount A (finrank ℝ V) := by
  dsimp only [regionCount]

end RealFaces

/-! ### 4. Adjoint and induced adjoint arrangements -/

section AdjointArrangements

variable {F : Type*} [Field F] {d m : ℕ}

/-- The finite set `L_0(A)` of `0`-dimensional points in `L(A)`. -/
noncomputable def zeroFlats (A : Fin m → ((Fin d → F) →ₗ[F] F) × F) : Finset (Fin d → F) := by
  classical
  exact Finset.univ.biUnion fun X : AffineFlat A ↦
    if h : ∃ v : Fin d → F, X.set = {v} then {h.choose} else ∅

@[simp, grind =]
theorem mem_zeroFlats_iff {A : Fin m → ((Fin d → F) →ₗ[F] F) × F} {v : Fin d → F} :
    v ∈ zeroFlats A ↔ ({v} : Set (Fin d → F)) ∈ affineFlatFinset A := by
  classical
  simp only [zeroFlats, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨X, hX⟩
    split_ifs at hX with h
    · rw [Finset.mem_singleton] at hX
      subst hX; rw [← h.choose_spec]; exact X.2
    · simp at hX
  · intro hv
    let X0 : AffineFlat A := ⟨OrderDual.toDual {v}, hv⟩
    refine ⟨X0, ?_⟩
    have hex : ∃ u : Fin d → F, X0.set = {u} := ⟨v, rfl⟩
    simp only [hex, ↓reduceDIte, Finset.mem_singleton]
    exact Set.singleton_eq_singleton_iff.mp hex.choose_spec

/-- The finite set `L_1(A^o)` of `1`-dimensional linear subspaces in `L(A^o)`. -/
noncomputable def oneFlats (A : Fin m → ((Fin d → F) →ₗ[F] F) × F) :
    Finset (Submodule F (Fin d → F)) := by
  classical
  exact (Finset.univ.image fun X : AffineFlat (linearizeArr A) ↦ vectorSpan F X.set).filter
    fun L ↦ finrank F L = 1

@[simp, grind =]
theorem mem_oneFlats_iff {A : Fin m → ((Fin d → F) →ₗ[F] F) × F}
    {L : Submodule F (Fin d → F)} :
    L ∈ oneFlats A ↔
      finrank F L = 1 ∧ ∃ X : AffineFlat (linearizeArr A), vectorSpan F X.set = L := by
  classical
  simp only [oneFlats, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩

theorem exists_mem_ne_zero_of_mem_oneFlats {A : Fin m → ((Fin d → F) →ₗ[F] F) × F}
    {L : Submodule F (Fin d → F)} (hL : L ∈ oneFlats A) : ∃ u ∈ L, u ≠ 0 := by
  have h1 : finrank F L = 1 := (mem_oneFlats_iff.mp hL).1
  have hnt : Nontrivial L := Module.nontrivial_of_finrank_eq_succ h1
  obtain ⟨⟨u, hu⟩, hne⟩ := exists_ne (0 : L)
  exact ⟨u, hu, fun h0 ↦ hne (Subtype.ext h0)⟩

/-- Chosen nonzero spanning vector `u_L` of a `1`-dimensional flat `L ∈ L_1(A^o)`. -/
noncomputable def oneFlatGen (A : Fin m → ((Fin d → F) →ₗ[F] F) × F) (L : oneFlats A) :
    Fin d → F :=
  (exists_mem_ne_zero_of_mem_oneFlats L.2).choose

theorem oneFlatGen_mem (A : Fin m → ((Fin d → F) →ₗ[F] F) × F) (L : oneFlats A) :
    oneFlatGen A L ∈ L.1 :=
  (exists_mem_ne_zero_of_mem_oneFlats L.2).choose_spec.1

theorem oneFlatGen_ne_zero (A : Fin m → ((Fin d → F) →ₗ[F] F) × F) (L : oneFlats A) :
    oneFlatGen A L ≠ 0 :=
  (exists_mem_ne_zero_of_mem_oneFlats L.2).choose_spec.2

/-- The spanning vector `oneFlatGen A L` generates `L.1` as a `1`-dimensional submodule. -/
theorem span_oneFlatGen_eq (A : Fin m → ((Fin d → F) →ₗ[F] F) × F) (L : oneFlats A) :
    Submodule.span F ({oneFlatGen A L} : Set (Fin d → F)) = L.1 := by
  have hle : Submodule.span F ({oneFlatGen A L} : Set (Fin d → F)) ≤ L.1 :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr (oneFlatGen_mem A L)
  have hfr1 : finrank F (Submodule.span F ({oneFlatGen A L} : Set (Fin d → F))) = 1 :=
    finrank_span_singleton (oneFlatGen_ne_zero A L)
  have hfr2 : finrank F L.1 = 1 := (mem_oneFlats_iff.mp L.2).1
  exact Submodule.eq_of_le_of_finrank_eq hle (hfr1.trans hfr2.symm)

/-- The adjoint arrangement `σA^o` in `Fin d → F` cut out by `u_L · x = 0` for `L ∈ L_1(A^o)`. -/
noncomputable def adjointArr (A : Fin m → ((Fin d → F) →ₗ[F] F) × F) :
    oneFlats A → ((Fin d → F) →ₗ[F] F) × F :=
  fun L ↦ hypPair (oneFlatGen A L) 0

@[simp, grind =]
theorem adjointArr_apply (A : Fin m → ((Fin d → F) →ₗ[F] F) × F) (L : oneFlats A) :
    adjointArr A L = hypPair (oneFlatGen A L) 0 := by
  dsimp only [adjointArr]

/-- First part `Ã_0 = {H_{(v, -1)} : v ∈ L_0(A)}` of the induced adjoint arrangement in
`Fin (d + 1) → F`. -/
noncomputable def inducedAdjointZero (A : Fin m → ((Fin d → F) →ₗ[F] F) × F) :
    zeroFlats A → ((Fin (d + 1) → F) →ₗ[F] F) × F :=
  fun v ↦ hypPair (Fin.snoc v.1 (-1)) 0

@[simp, grind =]
theorem inducedAdjointZero_apply (A : Fin m → ((Fin d → F) →ₗ[F] F) × F) (v : zeroFlats A) :
    inducedAdjointZero A v = hypPair (Fin.snoc v.1 (-1)) 0 := by
  dsimp only [inducedAdjointZero]

/-- Second part `Ã_1 = {H_{(u_L, 0)} : L ∈ L_1(A^o)}` of the induced adjoint arrangement in
`Fin (d + 1) → F`. -/
noncomputable def inducedAdjointOne (A : Fin m → ((Fin d → F) →ₗ[F] F) × F) :
    oneFlats A → ((Fin (d + 1) → F) →ₗ[F] F) × F :=
  fun L ↦ hypPair (Fin.snoc (oneFlatGen A L) 0) 0

@[simp, grind =]
theorem inducedAdjointOne_apply (A : Fin m → ((Fin d → F) →ₗ[F] F) × F) (L : oneFlats A) :
    inducedAdjointOne A L = hypPair (Fin.snoc (oneFlatGen A L) 0) 0 := by
  dsimp only [inducedAdjointOne]

/-- The induced adjoint arrangement `Ã = Ã_0 ∪ Ã_1` in `Fin (d + 1) → F`. -/
noncomputable def inducedAdjointArr (A : Fin m → ((Fin d → F) →ₗ[F] F) × F) :
    (zeroFlats A ⊕ oneFlats A) → ((Fin (d + 1) → F) →ₗ[F] F) × F :=
  Sum.elim (inducedAdjointZero A) (inducedAdjointOne A)

@[simp, grind =]
theorem inducedAdjointArr_inl (A : Fin m → ((Fin d → F) →ₗ[F] F) × F) (v : zeroFlats A) :
    inducedAdjointArr A (Sum.inl v) = inducedAdjointZero A v := by
  dsimp only [inducedAdjointArr]; rfl

@[simp, grind =]
theorem inducedAdjointArr_inr (A : Fin m → ((Fin d → F) →ₗ[F] F) × F) (L : oneFlats A) :
    inducedAdjointArr A (Sum.inr L) = inducedAdjointOne A L := by
  dsimp only [inducedAdjointArr]; rfl

@[grind =]
theorem mem_affineHyperplaneSet_inducedAdjointZero {A : Fin m → ((Fin d → F) →ₗ[F] F) × F}
    {v : zeroFlats A} {α : Fin d → F} {a : F} :
    Fin.snoc α a ∈ affineHyperplaneSet (inducedAdjointZero A v) ↔
      ∑ i : Fin d, v.1 i * α i = a := by
  dsimp only [inducedAdjointZero]
  rw [mem_affineHyperplaneSet_hypPair, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, neg_mul, one_mul]
  exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

@[grind =]
theorem mem_affineHyperplaneSet_inducedAdjointOne {A : Fin m → ((Fin d → F) →ₗ[F] F) × F}
    {L : oneFlats A} {α : Fin d → F} {a : F} :
    Fin.snoc α a ∈ affineHyperplaneSet (inducedAdjointOne A L) ↔
      ∑ i : Fin d, oneFlatGen A L i * α i = 0 := by
  dsimp only [inducedAdjointOne]
  rw [mem_affineHyperplaneSet_hypPair, Fin.sum_univ_castSucc]
  simp

end AdjointArrangements

end Papers.arxiv_2308_09885
