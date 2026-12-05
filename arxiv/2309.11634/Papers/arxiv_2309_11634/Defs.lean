module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Lutz, "Conway and Doyle Can Divide
   by Three, But I Can't", arXiv:2309.11634, https://arxiv.org/abs/2309.11634, DOI:
   https://doi.org/10.1007/s00283-023-10296-0. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Logic.Function.Defs

/-!
# Definitions for Shoe Division, Sock Division, Sock Bundles, and Divisibility

Type-level mathematical definitions from Patrick Lutz, *"Conway and Doyle Can Divide by Three,
But I Can't"* (`arXiv:2309.11634`, DOI `10.1007/s00283-023-10296-0`):

- Shoe division (`ShoeDivision`) and sock division (`SockDivision`) by `n`.
- Multiplication by `n` equals repeated addition of `n` (`MulEqRepeatedAdd`).
- Countable choice for disjoint families of sets of size `n` (`CountableChoiceForSize`).
- Sock geometry (`SockBundle`, `SockBundle.TotalSpace`, `SockBundle.proj`, `SockBundle.trivial`,
  `IsSockBundleIso`, `SockBundle.Trivializable`, `AllSockBundlesTrivializable`).
- Strong vs. weak divisibility by `n` (`IsStronglyDivisible`, `IsWeaklyDivisible`,
  `StrongIffWeakDivisible`).
- Open questions (`SockGeometryQuestion`, `DivisibilityQuestion`).

## Source correspondence

- `conway_dividing.tex`:
  - Introduction & §2 Definitions (lines 95–101): `ShoeDivision`, `SockDivision`.
  - §3 Definition (lines 190–192): `MulEqRepeatedAdd`.
  - §3 Sock Geometry (lines 224–255): `SockBundle`, `SockBundle.TotalSpace`, `SockBundle.proj`,
    `IsSockBundleIso`, `SockBundle.trivial`, `SockBundle.Trivializable`,
    `SockGeometryQuestion`.
  - §3 Sock Division and Divisibility (lines 262–273): `IsStronglyDivisible`,
    `IsWeaklyDivisible`, `DivisibilityQuestion`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_11634

open Function

universe u

/-- **Shoe division by `n`**: for any sets `A` and `B`, a bijection `A × Fin n ≃ B × Fin n`
implies a bijection `A ≃ B`. -/
@[expose] def ShoeDivision (n : ℕ) : Prop :=
  ∀ A B : Type u, Nonempty (A × Fin n ≃ B × Fin n) → Nonempty (A ≃ B)

/-- Definitional unfolding of `ShoeDivision`. -/
theorem shoeDivision_def (n : ℕ) :
    ShoeDivision.{u} n =
      ∀ A B : Type u, Nonempty (A × Fin n ≃ B × Fin n) → Nonempty (A ≃ B) := rfl

@[simp, grind =]
theorem shoeDivision_iff {n : ℕ} :
    ShoeDivision.{u} n ↔
      ∀ A B : Type u, Nonempty (A × Fin n ≃ B × Fin n) → Nonempty (A ≃ B) := Iff.rfl

/-- An **`n`-sock bundle** over a base space `A` is a collection `{X_a}_{a ∈ A}` of pairwise
disjoint subsets of an ambient type `Ambient`, each of cardinality `n`. -/
@[ext]
structure SockBundle (n : ℕ) (A : Type u) : Type (u + 1) where
  /-- Ambient set containing the union of the fibers. -/
  Ambient : Type u
  /-- The fiber `X_a` over each base element `a : A`. -/
  fiber : A → Set Ambient
  /-- Distinct fibers are disjoint. -/
  disjoint : Pairwise (Disjoint on fiber)
  /-- Each fiber has cardinality `n`. -/
  fiber_card : ∀ a : A, Nonempty (fiber a ≃ Fin n)

namespace SockBundle

/-- The total space `⋃ a, B.fiber a` of an `n`-sock bundle `B`. -/
abbrev TotalSpace {n : ℕ} {A : Type u} (B : SockBundle.{u} n A) : Type u :=
  ↥(⋃ a : A, B.fiber a)

/-- The canonical projection `π : TotalSpace B → A` sending `x ∈ X_a` to its unique base `a`. -/
noncomputable def proj {n : ℕ} {A : Type u} (B : SockBundle.{u} n A) (x : B.TotalSpace) : A := by
  classical
  exact Classical.choose (Set.mem_iUnion.mp x.2)

/-- Characterization of `B.proj x = a` in terms of fiber membership `x.1 ∈ B.fiber a`. -/
@[simp]
theorem proj_eq_iff {n : ℕ} {A : Type u} (B : SockBundle.{u} n A) {x : B.TotalSpace} {a : A} :
    B.proj x = a ↔ x.1 ∈ B.fiber a := by
  classical
  have hspec : x.1 ∈ B.fiber (B.proj x) := Classical.choose_spec (Set.mem_iUnion.mp x.2)
  refine ⟨fun h ↦ h ▸ hspec, fun hx ↦ ?_⟩
  by_contra hne
  exact (B.disjoint hne).notMem_of_mem_left hspec hx

theorem mem_fiber_proj {n : ℕ} {A : Type u} (B : SockBundle.{u} n A) (x : B.TotalSpace) :
    x.1 ∈ B.fiber (B.proj x) :=
  B.proj_eq_iff.mp rfl

/-- The fiber of `B.proj` above `a : A` is canonically equivalent to `B.fiber a`. -/
def projPreimageEquiv {n : ℕ} {A : Type u} (B : SockBundle.{u} n A) (a : A) :
    ↥(B.proj ⁻¹' {a}) ≃ B.fiber a where
  toFun x := ⟨x.1.1, B.proj_eq_iff.mp x.2⟩
  invFun y := ⟨⟨y.1, Set.mem_iUnion.mpr ⟨a, y.2⟩⟩, B.proj_eq_iff.mpr y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem projPreimageEquiv_apply {n : ℕ} {A : Type u} (B : SockBundle.{u} n A) (a : A)
    (x : ↥(B.proj ⁻¹' {a})) : (B.projPreimageEquiv a x).1 = x.1.1 := by
  rfl

@[simp]
theorem projPreimageEquiv_symm_apply {n : ℕ} {A : Type u} (B : SockBundle.{u} n A) (a : A)
    (y : B.fiber a) : ((B.projPreimageEquiv a).symm y).1.1 = y.1 := by
  rfl

/-- The **trivial `n`-sock bundle** `A × Fin n` over `A`, with fiber `{a} × Fin n` above `a`. -/
@[expose] def trivial (n : ℕ) (A : Type u) : SockBundle.{u} n A where
  Ambient := A × Fin n
  fiber a := {p : A × Fin n | p.1 = a}
  disjoint _ _ hne := Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)
  fiber_card a :=
    ⟨{ toFun := fun ⟨p, _⟩ ↦ p.2
       invFun := fun i ↦ ⟨(a, i), rfl⟩
       left_inv := fun ⟨(_, _), hp⟩ ↦ Subtype.ext (Prod.ext hp.symm rfl)
       right_inv := fun _ ↦ rfl }⟩

@[simp]
theorem mem_trivial_fiber_iff {n : ℕ} {A : Type u} {a : A} {p : A × Fin n} :
    p ∈ (trivial n A).fiber a ↔ p.1 = a := by
  rfl

/-- Canonical equivalence between the total space of `SockBundle.trivial n A` and `A × Fin n`. -/
def trivialTotalEquiv (n : ℕ) (A : Type u) : (trivial n A).TotalSpace ≃ A × Fin n where
  toFun x := x.1
  invFun p := ⟨p, Set.mem_iUnion.mpr ⟨p.1, rfl⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem trivialTotalEquiv_apply {n : ℕ} {A : Type u} (x : (trivial n A).TotalSpace) :
    trivialTotalEquiv n A x = x.1 := by
  rfl

@[simp]
theorem trivialTotalEquiv_symm_apply {n : ℕ} {A : Type u} (p : A × Fin n) :
    ((trivialTotalEquiv n A).symm p).1 = p := by
  rfl

@[simp]
theorem proj_trivial {n : ℕ} {A : Type u} (x : (trivial n A).TotalSpace) :
    (trivial n A).proj x = x.1.1 :=
  (trivial n A).proj_eq_iff.mpr (show (x.1 : A × Fin n) ∈ (trivial n A).fiber x.1.1 from rfl)

end SockBundle

/-- A **sock bundle isomorphism** between two `n`-sock bundles `B₁` and `B₂` over the same base `A`
is a bijection `f : B₁.TotalSpace ≃ B₂.TotalSpace` making `B₂.proj ∘ f = B₁.proj` commute. -/
@[expose] def IsSockBundleIso {n : ℕ} {A : Type u} (B₁ B₂ : SockBundle.{u} n A)
    (f : B₁.TotalSpace ≃ B₂.TotalSpace) : Prop :=
  B₂.proj ∘ f = B₁.proj

theorem isSockBundleIso_def {n : ℕ} {A : Type u} (B₁ B₂ : SockBundle.{u} n A)
    (f : B₁.TotalSpace ≃ B₂.TotalSpace) :
    IsSockBundleIso B₁ B₂ f = (B₂.proj ∘ f = B₁.proj) := rfl

@[simp, grind =]
theorem isSockBundleIso_iff {n : ℕ} {A : Type u} {B₁ B₂ : SockBundle.{u} n A}
    {f : B₁.TotalSpace ≃ B₂.TotalSpace} :
    IsSockBundleIso B₁ B₂ f ↔ ∀ x : B₁.TotalSpace, B₂.proj (f x) = B₁.proj x :=
  funext_iff

/-- Fiberwise characterization of a sock bundle isomorphism: `f` maps `B₁.fiber a` onto
`B₂.fiber a` for every `a : A`. -/
theorem isSockBundleIso_iff_fiber {n : ℕ} {A : Type u} {B₁ B₂ : SockBundle.{u} n A}
    {f : B₁.TotalSpace ≃ B₂.TotalSpace} :
    IsSockBundleIso B₁ B₂ f ↔
      ∀ (a : A) (x : B₁.TotalSpace), x.1 ∈ B₁.fiber a → (f x).1 ∈ B₂.fiber a :=
  ⟨fun h _ x hx ↦
      (B₂.proj_eq_iff.mp ((isSockBundleIso_iff.mp h x).trans (B₁.proj_eq_iff.mpr hx))),
   fun h ↦ isSockBundleIso_iff.mpr fun x ↦
      B₂.proj_eq_iff.mpr (h (B₁.proj x) x (B₁.mem_fiber_proj x))⟩

/-- An `n`-sock bundle `B` over `A` is **trivializable** if it is isomorphic to the trivial
`n`-sock bundle `SockBundle.trivial n A`. -/
@[expose] def SockBundle.Trivializable {n : ℕ} {A : Type u} (B : SockBundle.{u} n A) : Prop :=
  ∃ f : B.TotalSpace ≃ (SockBundle.trivial n A).TotalSpace,
    IsSockBundleIso B (SockBundle.trivial n A) f

theorem SockBundle.trivializable_def {n : ℕ} {A : Type u} (B : SockBundle.{u} n A) :
    B.Trivializable =
      ∃ f : B.TotalSpace ≃ (SockBundle.trivial n A).TotalSpace,
        IsSockBundleIso B (SockBundle.trivial n A) f := rfl

@[simp, grind =]
theorem SockBundle.trivializable_iff {n : ℕ} {A : Type u} {B : SockBundle.{u} n A} :
    B.Trivializable ↔ ∃ g : B.TotalSpace ≃ A × Fin n, ∀ x, (g x).1 = B.proj x := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f.trans (SockBundle.trivialTotalEquiv n A), fun x ↦ ?_⟩
    simpa [SockBundle.proj_trivial] using (isSockBundleIso_iff.mp hf x)
  · rintro ⟨g, hg⟩
    refine ⟨g.trans (SockBundle.trivialTotalEquiv n A).symm, isSockBundleIso_iff.mpr fun x ↦ ?_⟩
    simpa [SockBundle.proj_trivial] using hg x

/-- **Sock division by `n`**: for any two `n`-sock bundles `X` over `A` and `Y` over `B`, a
bijection between their total spaces implies a bijection `A ≃ B` between their base spaces. -/
@[expose] def SockDivision (n : ℕ) : Prop :=
  ∀ {A B : Type u} (X : SockBundle.{u} n A) (Y : SockBundle.{u} n B),
    Nonempty (X.TotalSpace ≃ Y.TotalSpace) → Nonempty (A ≃ B)

theorem sockDivision_def (n : ℕ) :
    SockDivision.{u} n =
      ∀ {A B : Type u} (X : SockBundle.{u} n A) (Y : SockBundle.{u} n B),
        Nonempty (X.TotalSpace ≃ Y.TotalSpace) → Nonempty (A ≃ B) := rfl

@[simp, grind =]
theorem sockDivision_iff {n : ℕ} :
    SockDivision.{u} n ↔
      ∀ {A B : Type u} (X : SockBundle.{u} n A) (Y : SockBundle.{u} n B),
        Nonempty (X.TotalSpace ≃ Y.TotalSpace) → Nonempty (A ≃ B) := Iff.rfl

/-- **Multiplication by `n` equals repeated addition of `n`**: for every `n`-sock bundle `X` over
`A`, its total space is in bijection with `A × Fin n`. -/
@[expose] def MulEqRepeatedAdd (n : ℕ) : Prop :=
  ∀ {A : Type u} (X : SockBundle.{u} n A), Nonempty (X.TotalSpace ≃ A × Fin n)

theorem mulEqRepeatedAdd_def (n : ℕ) :
    MulEqRepeatedAdd.{u} n =
      ∀ {A : Type u} (X : SockBundle.{u} n A), Nonempty (X.TotalSpace ≃ A × Fin n) := rfl

@[simp, grind =]
theorem mulEqRepeatedAdd_iff {n : ℕ} :
    MulEqRepeatedAdd.{u} n ↔
      ∀ {A : Type u} (X : SockBundle.{u} n A), Nonempty (X.TotalSpace ≃ A × Fin n) := Iff.rfl

/-- **Countable choice for disjoint families of size `n`**: every countable sequence of pairwise
disjoint sets of cardinality `n` admits a choice function. -/
@[expose] def CountableChoiceForSize (n : ℕ) : Prop :=
  ∀ {U : Type u} (A : ℕ → Set U),
    Pairwise (Disjoint on A) → (∀ i : ℕ, Nonempty (A i ≃ Fin n)) → Nonempty (∀ i : ℕ, A i)

theorem countableChoiceForSize_def (n : ℕ) :
    CountableChoiceForSize.{u} n =
      ∀ {U : Type u} (A : ℕ → Set U),
        Pairwise (Disjoint on A) → (∀ i : ℕ, Nonempty (A i ≃ Fin n)) → Nonempty (∀ i : ℕ, A i) :=
  rfl

@[simp, grind =]
theorem countableChoiceForSize_iff {n : ℕ} :
    CountableChoiceForSize.{u} n ↔
      ∀ {U : Type u} (A : ℕ → Set U),
        Pairwise (Disjoint on A) → (∀ i : ℕ, Nonempty (A i ≃ Fin n)) → Nonempty (∀ i : ℕ, A i) :=
  Iff.rfl

/-- All `n`-sock bundles are trivializable. -/
@[expose] def AllSockBundlesTrivializable (n : ℕ) : Prop :=
  ∀ (A : Type u) (B : SockBundle.{u} n A), B.Trivializable

theorem allSockBundlesTrivializable_def (n : ℕ) :
    AllSockBundlesTrivializable.{u} n =
      ∀ (A : Type u) (B : SockBundle.{u} n A), B.Trivializable := rfl

@[simp, grind =]
theorem allSockBundlesTrivializable_iff {n : ℕ} :
    AllSockBundlesTrivializable.{u} n ↔
      ∀ (A : Type u) (B : SockBundle.{u} n A), B.Trivializable := Iff.rfl

/-- A set `A` is **strongly divisible by `n`** if there exists `B` with `|A| = |B × n|`. -/
@[expose] def IsStronglyDivisible (n : ℕ) (A : Type u) : Prop :=
  ∃ B : Type u, Nonempty (A ≃ B × Fin n)

theorem isStronglyDivisible_def (n : ℕ) (A : Type u) :
    IsStronglyDivisible n A = ∃ B : Type u, Nonempty (A ≃ B × Fin n) := rfl

@[simp, grind =]
theorem isStronglyDivisible_iff {n : ℕ} {A : Type u} :
    IsStronglyDivisible n A ↔ ∃ B : Type u, Nonempty (A ≃ B × Fin n) := Iff.rfl

/-- A set `A` is **weakly divisible by `n`** if `A` is in bijection with the total space of some
`n`-sock bundle. -/
@[expose] def IsWeaklyDivisible (n : ℕ) (A : Type u) : Prop :=
  ∃ (B : Type u) (X : SockBundle.{u} n B), Nonempty (A ≃ X.TotalSpace)

theorem isWeaklyDivisible_def (n : ℕ) (A : Type u) :
    IsWeaklyDivisible n A =
      ∃ (B : Type u) (X : SockBundle.{u} n B), Nonempty (A ≃ X.TotalSpace) := rfl

@[simp, grind =]
theorem isWeaklyDivisible_iff {n : ℕ} {A : Type u} :
    IsWeaklyDivisible n A ↔
      ∃ (B : Type u) (X : SockBundle.{u} n B), Nonempty (A ≃ X.TotalSpace) := Iff.rfl

/-- Equivalence of strong and weak divisibility by `n` across all sets. -/
@[expose] def StrongIffWeakDivisible (n : ℕ) : Prop :=
  ∀ A : Type u, IsStronglyDivisible n A ↔ IsWeaklyDivisible n A

theorem strongIffWeakDivisible_def (n : ℕ) :
    StrongIffWeakDivisible.{u} n =
      ∀ A : Type u, IsStronglyDivisible n A ↔ IsWeaklyDivisible n A := rfl

@[simp, grind =]
theorem strongIffWeakDivisible_iff {n : ℕ} :
    StrongIffWeakDivisible.{u} n ↔
      ∀ A : Type u, IsStronglyDivisible n A ↔ IsWeaklyDivisible n A := Iff.rfl

/-- Type-level form of Question `q:sock_geometry` (Lutz 2023): whether `SockDivision n` implies
that every `n`-sock bundle is trivializable. -/
@[expose] def SockGeometryQuestion (n : ℕ) : Prop :=
  SockDivision.{u} n → AllSockBundlesTrivializable.{u} n

theorem sockGeometryQuestion_def (n : ℕ) :
    SockGeometryQuestion.{u} n = (SockDivision.{u} n → AllSockBundlesTrivializable.{u} n) := rfl

/-- Type-level form of Question `q:divisibility` (Lutz 2023): whether the equivalence of strong
and weak divisibility by `n` implies `SockDivision n`. -/
@[expose] def DivisibilityQuestion (n : ℕ) : Prop :=
  StrongIffWeakDivisible.{u} n → SockDivision.{u} n

theorem divisibilityQuestion_def (n : ℕ) :
    DivisibilityQuestion.{u} n = (StrongIffWeakDivisible.{u} n → SockDivision.{u} n) := rfl

/-- Positive benchmark: every trivial `n`-sock bundle is trivializable. -/
theorem SockBundle.trivializable_trivial (n : ℕ) (A : Type u) :
    (SockBundle.trivial n A).Trivializable :=
  ⟨Equiv.refl _, funext fun _ ↦ rfl⟩

/-- Negative sharpness benchmark: shoe division fails at `n = 0`. -/
theorem not_shoeDivision_zero : ¬ ShoeDivision.{u} 0 := by
  intro h
  have e : (PUnit.{u + 1} × Fin 0) ≃ (PEmpty.{u + 1} × Fin 0) :=
    ⟨fun x ↦ Fin.elim0 x.2, fun y ↦ Fin.elim0 y.2, fun x ↦ Fin.elim0 x.2, fun y ↦ Fin.elim0 y.2⟩
  obtain ⟨e'⟩ := h PUnit.{u + 1} PEmpty.{u + 1} ⟨e⟩
  exact PEmpty.elim (e' PUnit.unit)

end Papers.arxiv_2309_11634

end
