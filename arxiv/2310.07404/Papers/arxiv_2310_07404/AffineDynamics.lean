module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minchan Kang, "Integral periodic orbits on
   affine spaces", arXiv:2310.07404 (v1), https://arxiv.org/abs/2310.07404v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.AffineSpace.Relative.Straightening

import Mathlib.Data.Set.Card
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Dynamical Periodicity and Coordinate Equivalences on Affine Spaces

General dynamical definitions for periodic points, orbits, and primitive periods together with
scheme-theoretic over-instances, endomorphism iteration, and coordinate equivalences for
$\mathbb{A}^N_R$ and $\mathbb{A}^N_{\mathbb{Z}}$ (`arXiv:2310.07404v1`, Section 1).

## Main declarations

* `Papers.arxiv_2310_07404.IsPeriodicPoint`, `Papers.arxiv_2310_07404.orbit`,
  `Papers.arxiv_2310_07404.primitivePeriod`, `Papers.arxiv_2310_07404.finite_orbit`,
  `Papers.arxiv_2310_07404.ncard_orbit_eq_primitivePeriod`,
  `Papers.arxiv_2310_07404.primitivePeriod_iterate_of_dvd`,
  `Papers.arxiv_2310_07404.primitivePeriod_iterate_eq_div`,
  `Papers.arxiv_2310_07404.primitivePeriod_conj`: general periodicity and orbit cardinality
  API.
* `Papers.arxiv_2310_07404.iterateEndo`,
  `Papers.arxiv_2310_07404.endoPointStep`,
  `Papers.arxiv_2310_07404.endoPointOverStep`: categorical endomorphism iteration and point
  action.
* `Papers.arxiv_2310_07404.affPointEquiv`, `Papers.arxiv_2310_07404.affGlobalSectionsEquiv`,
  `Papers.arxiv_2310_07404.affEndoEquiv`, `Papers.arxiv_2310_07404.intPointEquiv`,
  `Papers.arxiv_2310_07404.intEndoEquiv`: coordinate identifications for $\mathbb{A}^N_R$ and
  $\mathbb{A}^N_{\mathbb{Z}}$.

## Source correspondence

`main.tex` (`arXiv:2310.07404v1`):
* Section 1 (`Introduction`, lines 176–179): `IsPeriodicPoint`, `orbit`, `primitivePeriod`,
  `finite_orbit`, `ncard_orbit_eq_primitivePeriod`, `affPointEquiv`, `affEndoEquiv`,
  `intPointEquiv`, `intEndoEquiv`, `iterateEndo`, `endoPointStep`.

## Formalization Notes

None.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.AffineSpace
open PaperLib.AlgebraicGeometry.AffineSpace

namespace Papers.arxiv_2310_07404

/-! ### 1. Dynamical Periodicity, Orbits, and Primitive Periods -/

section Dynamics
variable {X Y : Type*}

/-- A point `P : X` is `f`-periodic if `f^[n] P = P` for some `n > 0`. -/
def IsPeriodicPoint (f : X → X) (P : X) : Prop := ∃ n : ℕ, 0 < n ∧ f^[n] P = P

/-- Definitional characterization of `IsPeriodicPoint`. -/
lemma isPeriodicPoint_def (f : X → X) (P : X) :
    IsPeriodicPoint f P = (∃ n : ℕ, 0 < n ∧ f^[n] P = P) := by rfl

/-- Unfolding equivalence for `IsPeriodicPoint`. -/
@[simp, grind =] lemma isPeriodicPoint_iff (f : X → X) (P : X) :
    IsPeriodicPoint f P ↔ ∃ n : ℕ, 0 < n ∧ f^[n] P = P := Iff.rfl

/-- `IsPeriodicPoint f P` agrees with `P ∈ Function.periodicPts f`. -/
lemma isPeriodicPoint_iff_mem_periodicPts (f : X → X) (P : X) :
    IsPeriodicPoint f P ↔ P ∈ Function.periodicPts f := by rfl

/-- The forward `f`-orbit `{f^[k] P | k ≥ 0}` of `P : X`. -/
def orbit (f : X → X) (P : X) : Set X := Set.range (fun k : ℕ ↦ f^[k] P)

/-- Definitional characterization of `orbit`. -/
lemma orbit_def (f : X → X) (P : X) : orbit f P = Set.range (fun k : ℕ ↦ f^[k] P) := by rfl

/-- Membership characterization for `orbit`. -/
@[simp, grind =] lemma mem_orbit_iff (f : X → X) (P Q : X) :
    Q ∈ orbit f P ↔ ∃ k : ℕ, f^[k] P = Q := by rfl

/-- `P` belongs to `orbit f P`. -/
lemma self_mem_orbit (f : X → X) (P : X) : P ∈ orbit f P := ⟨0, rfl⟩

/-- Every forward iterate `f^[k] P` belongs to `orbit f P`. -/
lemma iterate_mem_orbit (f : X → X) (P : X) (k : ℕ) : f^[k] P ∈ orbit f P := ⟨k, rfl⟩

/-- The primitive period of `P` under `f` (guarded by `IsPeriodicPoint` with `0` outside). -/
noncomputable def primitivePeriod (f : X → X) (P : X) : ℕ := Function.minimalPeriod f P

/-- Definitional characterization of `primitivePeriod`. -/
lemma primitivePeriod_def (f : X → X) (P : X) :
    primitivePeriod f P = Function.minimalPeriod f P := by rfl

/-- `primitivePeriod` agrees with the guarded `Nat.find` over `IsPeriodicPoint`. -/
lemma primitivePeriod_eq_find (f : X → X) (P : X) :
    primitivePeriod f P =
      by classical exact if h : IsPeriodicPoint f P then Nat.find h else 0 := by
  classical
  rw [primitivePeriod_def, Function.minimalPeriod]
  by_cases h : IsPeriodicPoint f P
  · have h' : P ∈ Function.periodicPts f := h
    rw [dite_eq_left h, dite_eq_left h']
    exact le_antisymm (Nat.find_le (Nat.find_spec h')) (Nat.find_le (Nat.find_spec h))
  · have h' : P ∉ Function.periodicPts f := h
    rw [dite_eq_right h, dite_eq_right h']

/-- `primitivePeriod f P` is positive iff `P` is `f`-periodic. -/
@[simp] lemma primitivePeriod_pos_iff (f : X → X) (P : X) :
    0 < primitivePeriod f P ↔ IsPeriodicPoint f P :=
  (primitivePeriod_def f P) ▸ Function.minimalPeriod_pos_iff_mem_periodicPts

/-- `primitivePeriod f P = 0` iff `P` is not `f`-periodic. -/
@[simp] lemma primitivePeriod_eq_zero_iff (f : X → X) (P : X) :
    primitivePeriod f P = 0 ↔ ¬ IsPeriodicPoint f P :=
  (primitivePeriod_def f P) ▸ Function.minimalPeriod_eq_zero_iff_notMem_periodicPts

/-- A periodic point has strictly positive primitive period. -/
lemma primitivePeriod_pos {f : X → X} {P : X} (hP : IsPeriodicPoint f P) :
    0 < primitivePeriod f P := (primitivePeriod_pos_iff f P).mpr hP

/-- Iterating `f` by `primitivePeriod f P` fixes `P`. -/
@[simp] lemma iterate_primitivePeriod (f : X → X) (P : X) : f^[primitivePeriod f P] P = P :=
  (primitivePeriod_def f P) ▸ Function.iterate_minimalPeriod

/-- If `f^[n] P = P`, then `primitivePeriod f P ∣ n`. -/
lemma primitivePeriod_dvd_of_iterate_eq {f : X → X} {P : X} {n : ℕ}
    (h : f^[n] P = P) : primitivePeriod f P ∣ n :=
  (primitivePeriod_def f P) ▸ Function.IsPeriodicPt.minimalPeriod_dvd h

/-- `f^[n] P = P` iff `primitivePeriod f P ∣ n`. -/
lemma iterate_eq_self_iff_primitivePeriod_dvd (f : X → X) (P : X) (n : ℕ) :
    f^[n] P = P ↔ primitivePeriod f P ∣ n :=
  (primitivePeriod_def f P) ▸ Function.isPeriodicPt_iff_minimalPeriod_dvd

/-- If `P` is `f`-periodic, then `P` is periodic under every iterate `f^[k]`. -/
lemma isPeriodicPoint_iterate {f : X → X} {P : X} (hP : IsPeriodicPoint f P) (k : ℕ) :
    IsPeriodicPoint (f^[k]) P := by
  rcases hP with ⟨n, hn, hfn⟩
  exact ⟨n, hn, by
    rw [← Function.iterate_mul, mul_comm, Function.iterate_mul]
    exact Function.IsFixedPt.iterate hfn k⟩

private lemma orbit_eq_image_Iio {f : X → X} {P : X} (hP : IsPeriodicPoint f P) :
    orbit f P = (fun k ↦ f^[k] P) '' Set.Iio (primitivePeriod f P) := by
  ext Q; simp only [mem_orbit_iff, Set.mem_image, Set.mem_Iio]
  refine ⟨?_, fun ⟨k, _, hk⟩ ↦ ⟨k, hk⟩⟩; rintro ⟨k, rfl⟩
  exact ⟨k % primitivePeriod f P, Nat.mod_lt k (primitivePeriod_pos hP),
    by rw [primitivePeriod_def, Function.iterate_mod_minimalPeriod_eq]⟩

/-- The orbit of a periodic point is finite. -/
lemma finite_orbit {f : X → X} {P : X} (hP : IsPeriodicPoint f P) : (orbit f P).Finite :=
  (orbit_eq_image_Iio hP) ▸ (Set.finite_Iio _).image _

/-- The cardinality of the orbit of a periodic point equals its primitive period. -/
lemma ncard_orbit_eq_primitivePeriod {f : X → X} {P : X} (hP : IsPeriodicPoint f P) :
    (orbit f P).ncard = primitivePeriod f P := by
  have hinj : Set.InjOn (fun k ↦ f^[k] P) (Set.Iio (primitivePeriod f P)) := by
    rw [primitivePeriod_def]; exact Function.iterate_injOn_Iio_minimalPeriod
  rw [orbit_eq_image_Iio hP, hinj.ncard_image]
  change (Set.Iio (primitivePeriod f P)).ncard = primitivePeriod f P
  rw [← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]

/-- The primitive period of `P` under `f^[k]` is
`primitivePeriod f P / Nat.gcd (primitivePeriod f P) k`. -/
lemma primitivePeriod_iterate_eq_div {f : X → X} {P : X} (hP : IsPeriodicPoint f P) (k : ℕ) :
    primitivePeriod (f^[k]) P = primitivePeriod f P / Nat.gcd (primitivePeriod f P) k := by
  simp only [primitivePeriod_def]
  exact Function.minimalPeriod_iterate_eq_div_gcd' ((isPeriodicPoint_iff_mem_periodicPts f P).mp hP)

/-- When `k ∣ primitivePeriod f P`, `primitivePeriod (f^[k]) P = primitivePeriod f P / k`. -/
lemma primitivePeriod_iterate_of_dvd {f : X → X} {P : X} (hP : IsPeriodicPoint f P) {k : ℕ}
    (hk : k ∣ primitivePeriod f P) : primitivePeriod (f^[k]) P = primitivePeriod f P / k := by
  rw [primitivePeriod_iterate_eq_div hP k, Nat.gcd_eq_right hk]

/-- Any iterate `f^[k] P` of a periodic point has the same primitive period as `P`. -/
lemma primitivePeriod_apply_iterate {f : X → X} {P : X} (hP : IsPeriodicPoint f P) (k : ℕ) :
    primitivePeriod f (f^[k] P) = primitivePeriod f P := by
  simp only [primitivePeriod_def]
  exact Function.minimalPeriod_apply_iterate ((isPeriodicPoint_iff_mem_periodicPts f P).mp hP) k

/-- A semiconjugacy `φ ∘ f = g ∘ φ` maps `f`-periodic points to `g`-periodic points. -/
lemma isPeriodicPoint_map {φ : X → Y} {f : X → X} {g : Y → Y} (hsem : Function.Semiconj φ f g)
    {P : X} (hP : IsPeriodicPoint f P) : IsPeriodicPoint g (φ P) := by
  rcases hP with ⟨n, hn, hfn⟩; exact ⟨n, hn, by rw [← hsem.iterate_right n P, hfn]⟩

/-- Under a semiconjugacy `φ ∘ f = g ∘ φ`, `primitivePeriod g (φ P) ∣ primitivePeriod f P`. -/
lemma primitivePeriod_map_dvd {φ : X → Y} {f : X → X} {g : Y → Y}
    (hsem : Function.Semiconj φ f g) {P : X} (_ : IsPeriodicPoint f P) :
    primitivePeriod g (φ P) ∣ primitivePeriod f P := by
  apply primitivePeriod_dvd_of_iterate_eq; rw [← hsem.iterate_right _ P, iterate_primitivePeriod]

/-- Under an injective semiconjugacy `φ`, `φ P` is `g`-periodic iff `P` is `f`-periodic. -/
lemma isPeriodicPoint_map_iff_of_injective {φ : X → Y} (hφ : Function.Injective φ)
    {f : X → X} {g : Y → Y} (hsem : Function.Semiconj φ f g) (P : X) :
    IsPeriodicPoint g (φ P) ↔ IsPeriodicPoint f P :=
  ⟨fun ⟨n, hn, hgn⟩ ↦ ⟨n, hn, hφ (by rw [hsem.iterate_right n P, hgn])⟩,
   isPeriodicPoint_map hsem⟩

/-- An injective semiconjugacy preserves `primitivePeriod`. -/
lemma primitivePeriod_map_of_injective {φ : X → Y} (hφ : Function.Injective φ)
    {f : X → X} {g : Y → Y} (hsem : Function.Semiconj φ f g) (P : X) :
    primitivePeriod g (φ P) = primitivePeriod f P := by
  by_cases hP : IsPeriodicPoint f P
  · exact Nat.dvd_antisymm (primitivePeriod_map_dvd hsem hP)
      (primitivePeriod_dvd_of_iterate_eq
        (hφ (by rw [hsem.iterate_right _ P, iterate_primitivePeriod])))
  · have hφP : ¬ IsPeriodicPoint g (φ P) := by rwa [isPeriodicPoint_map_iff_of_injective hφ hsem P]
    rw [(primitivePeriod_eq_zero_iff g (φ P)).mpr hφP, (primitivePeriod_eq_zero_iff f P).mpr hP]

/-- Conjugating `f : X → X` by an equivalence `e : X ≃ Y` preserves `primitivePeriod`. -/
lemma primitivePeriod_conj (e : X ≃ Y) (f : X → X) (P : X) :
    primitivePeriod (fun y ↦ e (f (e.symm y))) (e P) = primitivePeriod f P :=
  primitivePeriod_map_of_injective e.injective (fun x ↦ by simp) P

end Dynamics

/-! ### 2. Scheme Over-Instances, Iteration, and Coordinate Equivalences -/

section OverInstances
universe u

/-- Every morphism between schemes over `Spec (.of ℤ)` is over `Spec (.of ℤ)`. -/
scoped instance instIsOverSpecZ {X Y : Scheme.{0}} [Scheme.Over X (Spec (.of ℤ))]
    [Scheme.Over Y (Spec (.of ℤ))] (f : X ⟶ Y) : f.IsOver (Spec (.of ℤ)) :=
  ⟨AlgebraicGeometry.specZIsTerminal.hom_ext _ _⟩

/-- Fiberwise translation `AffineSpace.translate v` is an `S`-morphism over `S`. -/
scoped instance instIsOverTranslate {n : Type u} {S : Scheme.{u}} (v : n → Γ(S, ⊤)) :
    (translate v).IsOver S := ⟨translate_over v⟩

/-- Every coordinate section `coordSection v` is a morphism over `Spec (.of R)`. -/
scoped instance instIsOverCoordSection {n : Type u} {R : Type u} [CommRing R]
    (v : n → Γ(Spec (.of R), ⊤)) : (coordSection v).IsOver (Spec (.of R)) :=
  ⟨coordSection_over v⟩

/-- `zeroSection n (Spec (.of R))` is a morphism over `Spec (.of R)`. -/
scoped instance instIsOverZeroSection (n : Type u) (R : Type u) [CommRing R] :
    (zeroSection n (Spec (.of R))).IsOver (Spec (.of R)) := ⟨zeroSection_over n (Spec (.of R))⟩

end OverInstances

section Iteration
universe u

/-- The `k`-fold categorical iterate `f ≫ ... ≫ f` of `f : X ⟶ X`. -/
def iterateEndo {X : Scheme.{u}} (f : X ⟶ X) : ℕ → (X ⟶ X)
  | 0 => 𝟙 X | k + 1 => iterateEndo f k ≫ f

/-- `iterateEndo f 0 = 𝟙 X`. -/
@[simp] lemma iterateEndo_zero {X : Scheme.{u}} (f : X ⟶ X) : iterateEndo f 0 = 𝟙 X := by rfl

/-- `iterateEndo f (k + 1) = iterateEndo f k ≫ f`. -/
@[simp] lemma iterateEndo_succ {X : Scheme.{u}} (f : X ⟶ X) (k : ℕ) :
    iterateEndo f (k + 1) = iterateEndo f k ≫ f := by rfl

/-- `iterateEndo f 1 = f`. -/
lemma iterateEndo_one {X : Scheme.{u}} (f : X ⟶ X) : iterateEndo f 1 = f := by
  rw [iterateEndo_succ, iterateEndo_zero, Category.id_comp]

/-- Left-associative recurrence for `iterateEndo`. -/
lemma iterateEndo_succ_left {X : Scheme.{u}} (f : X ⟶ X) (k : ℕ) :
    iterateEndo f (k + 1) = f ≫ iterateEndo f k := by
  induction k with
  | zero => simp
  | succ k ih => conv_lhs => rw [iterateEndo_succ, ih, Category.assoc, ← iterateEndo_succ]

/-- Additive law for `iterateEndo`. -/
lemma iterateEndo_add {X : Scheme.{u}} (f : X ⟶ X) (m n : ℕ) :
    iterateEndo f (m + n) = iterateEndo f m ≫ iterateEndo f n := by
  induction n with
  | zero => simp
  | succ n ih => rw [← add_assoc, iterateEndo_succ, ih, Category.assoc, iterateEndo_succ]

/-- Iterating an `S`-endomorphism preserves `Scheme.Hom.IsOver S`. -/
lemma isOver_iterateEndo {X S : Scheme.{u}} [Scheme.Over X S] {f : X ⟶ X} (hf : f.IsOver S)
    (k : ℕ) : (iterateEndo f k).IsOver S := by
  induction k with
  | zero => rw [iterateEndo_zero]; infer_instance
  | succ k ih => rw [iterateEndo_succ]; exact ⟨by rw [Category.assoc, hf.1, ih.1]⟩

/-- Typeclass instance for `(iterateEndo f k).IsOver S`. -/
instance instIsOverIterateEndo {X S : Scheme.{u}} [Scheme.Over X S] (f : X ⟶ X) [f.IsOver S]
    (k : ℕ) : (iterateEndo f k).IsOver S := isOver_iterateEndo inferInstance k

/-- One-step action of `f : X ⟶ X` on `S`-points `P : S ⟶ X` by `P ≫ f`. -/
def endoPointStep {S X : Scheme.{u}} (f : X ⟶ X) (P : S ⟶ X) : S ⟶ X := P ≫ f

/-- Definitional characterization of `endoPointStep`. -/
lemma endoPointStep_def {S X : Scheme.{u}} (f : X ⟶ X) (P : S ⟶ X) :
    endoPointStep f P = P ≫ f := by rfl

/-- Iterating `endoPointStep f` `k` times postcomposes with `iterateEndo f k`. -/
lemma iterate_endoPointStep {S X : Scheme.{u}} (f : X ⟶ X) (P : S ⟶ X) (k : ℕ) :
    (endoPointStep f)^[k] P = P ≫ iterateEndo f k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, endoPointStep_def, Category.assoc, iterateEndo_succ]

/-- One-step action of a `B`-endomorphism `f` on `B`-points `P`. -/
def endoPointOverStep {S B X : Scheme.{u}} [Scheme.Over S B] [Scheme.Over X B]
    (f : { f : X ⟶ X // f.IsOver B }) (P : { P : S ⟶ X // P.IsOver B }) :
    { P : S ⟶ X // P.IsOver B } :=
  ⟨endoPointStep f.1 P.1, ⟨by rw [endoPointStep_def, Category.assoc, f.2.1, P.2.1]⟩⟩

/-- Underlying morphism of `endoPointOverStep`. -/
@[simp] lemma endoPointOverStep_coe {S B X : Scheme.{u}} [Scheme.Over S B] [Scheme.Over X B]
    (f : { f : X ⟶ X // f.IsOver B }) (P : { P : S ⟶ X // P.IsOver B }) :
    (endoPointOverStep f P).1 = P.1 ≫ f.1 := by rfl

/-- Iterating `endoPointOverStep f` `k` times postcomposes with `iterateEndo f.1 k`. -/
lemma iterate_endoPointOverStep_coe {S B X : Scheme.{u}} [Scheme.Over S B] [Scheme.Over X B]
    (f : { f : X ⟶ X // f.IsOver B }) (P : { P : S ⟶ X // P.IsOver B }) (k : ℕ) :
    ((endoPointOverStep f)^[k] P).1 = P.1 ≫ iterateEndo f.1 k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', endoPointOverStep_coe, ih, Category.assoc, iterateEndo_succ]

end Iteration

section CoordinateEquivalences

private lemma spec_map_appTop_ΓSpecIso_inv {R S : CommRingCat.{0}} (φ : R ⟶ S) (r : R) :
    (Spec.map φ).appTop ((Scheme.ΓSpecIso R).inv r) = (Scheme.ΓSpecIso S).inv (φ r) :=
  (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality φ) r).symm

/-- Equivalence between `Spec (.of R)`-points of `𝔸(Fin N; Spec (.of R))` over `Spec (.of R)`
and tuples `Fin N → R`, via `AffineSpace.homOverEquiv` and `Scheme.ΓSpecIso`. -/
noncomputable def affPointEquiv (N : ℕ) (R : Type) [CommRing R] :
    { P : Spec (.of R) ⟶ 𝔸(Fin N; Spec (.of R)) // P.IsOver (Spec (.of R)) } ≃ (Fin N → R) :=
  (homOverEquiv (Spec (.of R))).trans
    (Equiv.piCongrRight fun _ ↦ (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.toEquiv)

/-- Canonical ring isomorphism identifying `Γ(𝔸(Fin N; Spec (.of R)), ⊤)` with
`MvPolynomial (Fin N) R` via `AffineSpace.SpecIso` and `Scheme.ΓSpecIso`. -/
noncomputable def affGlobalSectionsEquiv (N : ℕ) (R : Type) [CommRing R] :
    Γ(𝔸(Fin N; Spec (.of R)), ⊤) ≃+* MvPolynomial (Fin N) R :=
  { toFun := ((SpecIso (Fin N) (.of R)).inv.appTop ≫
      (Scheme.ΓSpecIso (.of (MvPolynomial (Fin N) R))).hom).hom
    invFun := ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin N) R))).inv ≫
      (SpecIso (Fin N) (.of R)).hom.appTop).hom
    left_inv := fun x ↦ by
      change ((Scheme.ΓSpecIso _).inv ≫ (SpecIso (Fin N) (.of R)).hom.appTop)
        (((SpecIso (Fin N) (.of R)).inv.appTop ≫ (Scheme.ΓSpecIso _).hom) x) = x
      rw [← CommRingCat.comp_apply, Category.assoc, Iso.hom_inv_id_assoc,
        ← Scheme.Hom.comp_appTop, Iso.hom_inv_id, Scheme.Hom.id_appTop, CommRingCat.id_apply]
    right_inv := fun p ↦ by
      change ((SpecIso (Fin N) (.of R)).inv.appTop ≫ (Scheme.ΓSpecIso _).hom)
        (((Scheme.ΓSpecIso _).inv ≫ (SpecIso (Fin N) (.of R)).hom.appTop) p) = p
      rw [← CommRingCat.comp_apply, Category.assoc, ← Category.assoc
        ((SpecIso (Fin N) (.of R)).hom.appTop), ← Scheme.Hom.comp_appTop, Iso.inv_hom_id,
        Scheme.Hom.id_appTop, Category.id_comp, Iso.inv_hom_id, CommRingCat.id_apply]
    map_mul' := map_mul _, map_add' := map_add _ }

/-- Equivalence between `Spec (.of R)`-endomorphisms of `𝔸(Fin N; Spec (.of R))` and `N`-tuples of
polynomials `Fin N → MvPolynomial (Fin N) R`, via `homOverEquiv` and `SpecIso`. -/
noncomputable def affEndoEquiv (N : ℕ) (R : Type) [CommRing R] :
    { f : 𝔸(Fin N; Spec (.of R)) ⟶ 𝔸(Fin N; Spec (.of R)) // f.IsOver (Spec (.of R)) } ≃
      (Fin N → MvPolynomial (Fin N) R) :=
  (homOverEquiv (Spec (.of R))).trans
    (Equiv.piCongrRight fun _ ↦ (affGlobalSectionsEquiv N R).toEquiv)

section AffR
variable {N : ℕ} {R : Type} [CommRing R]

/-- Forward evaluation formula for `affPointEquiv`. -/
lemma affPointEquiv_apply
    (P : { P : Spec (.of R) ⟶ 𝔸(Fin N; Spec (.of R)) // P.IsOver (Spec (.of R)) }) (i : Fin N) :
    affPointEquiv N R P i =
      (Scheme.ΓSpecIso (.of R)).hom (P.1.appTop (coord (Spec (.of R)) i)) := by rfl

/-- Underlying morphism of `(affPointEquiv N R).symm x` as a coordinate section. -/
lemma affPointEquiv_symm_coe (x : Fin N → R) :
    ((affPointEquiv N R).symm x).1 =
      coordSection (fun i ↦ (Scheme.ΓSpecIso (.of R)).inv (x i)) := by
  apply hom_ext; · rw [((affPointEquiv N R).symm x).2.1, coordSection_over]; rfl
  · intro i; rw [coordSection_appTop_coord]
    have h := congrFun ((affPointEquiv N R).apply_symm_apply x) i; rw [affPointEquiv_apply] at h
    simpa [← CommRingCat.comp_apply] using congrArg (Scheme.ΓSpecIso (.of R)).inv h

/-- Evaluating `affPointEquiv` at `coordSection v`. -/
@[simp] lemma affPointEquiv_coordSection (v : Fin N → Γ(Spec (.of R), ⊤)) :
    affPointEquiv N R ⟨coordSection v, inferInstance⟩ =
      fun i ↦ (Scheme.ΓSpecIso (.of R)).hom (v i) := by
  funext i; rw [affPointEquiv_apply, coordSection_appTop_coord]

/-- `zeroSection (Fin N) (Spec (.of R))` corresponds to `0 : Fin N → R`. -/
@[simp] lemma affPointEquiv_zeroSection :
    affPointEquiv N R ⟨zeroSection (Fin N) (Spec (.of R)), inferInstance⟩ = 0 := by
  funext i; rw [affPointEquiv_apply, zeroSection_appTop_coord, map_zero, Pi.zero_apply]

/-- Translating an `R`-point by `translate v` shifts its coordinates. -/
@[simp] lemma affPointEquiv_comp_translate
    (P : { P : Spec (.of R) ⟶ 𝔸(Fin N; Spec (.of R)) // P.IsOver (Spec (.of R)) })
    (v : Fin N → Γ(Spec (.of R), ⊤))
    (hPt : (P.1 ≫ translate v).IsOver (Spec (.of R)) :=
      ⟨by rw [Category.assoc, translate_over, P.2.1]⟩) :
    affPointEquiv N R ⟨P.1 ≫ translate v, hPt⟩ =
      affPointEquiv N R P + fun i ↦ (Scheme.ΓSpecIso (.of R)).hom (v i) := by
  funext i; rw [Pi.add_apply, affPointEquiv_apply, affPointEquiv_apply, Scheme.Hom.comp_appTop,
    CommRingCat.comp_apply, translate_appTop_coord, map_add, map_add]
  have hc : P.1.appTop ((𝔸(Fin N; Spec (.of R)) ↘ Spec (.of R)).appTop (v i)) =
      (P.1 ≫ 𝔸(Fin N; Spec (.of R)) ↘ Spec (.of R)).appTop (v i) := rfl
  rw [hc, P.2.1]; rfl

/-- `affGlobalSectionsEquiv` maps `coord (Spec (.of R)) i` to `MvPolynomial.X i`. -/
@[simp] lemma affGlobalSectionsEquiv_coord (i : Fin N) :
    affGlobalSectionsEquiv N R (coord (Spec (.of R)) i) = MvPolynomial.X i := by
  change (Scheme.ΓSpecIso (.of (MvPolynomial (Fin N) R))).hom
    ((SpecIso (Fin N) (.of R)).inv.appTop (coord (Spec (.of R)) i)) = MvPolynomial.X i
  rw [SpecIso_inv_appTop_coord]
  exact ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso (.of (MvPolynomial (Fin N) R))).inv_hom_id (MvPolynomial.X i)

/-- `affGlobalSectionsEquiv` maps pulled-back base scalars `r : R` to `MvPolynomial.C r`. -/
@[simp] lemma affGlobalSectionsEquiv_over_appTop_ΓSpecIso_inv (r : R) :
    affGlobalSectionsEquiv N R
        ((𝔸(Fin N; Spec (.of R)) ↘ Spec (.of R)).appTop ((Scheme.ΓSpecIso (.of R)).inv r)) =
      MvPolynomial.C r := by
  change (Scheme.ΓSpecIso (.of (MvPolynomial (Fin N) R))).hom
    (((SpecIso (Fin N) (.of R)).inv ≫ 𝔸(Fin N; Spec (.of R)) ↘ Spec (.of R)).appTop
      ((Scheme.ΓSpecIso (.of R)).inv r)) = MvPolynomial.C r
  rw [SpecIso_inv_over, spec_map_appTop_ΓSpecIso_inv]
  exact ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso (.of (MvPolynomial (Fin N) R))).inv_hom_id (MvPolynomial.C r)

/-- Explicit formula for `(affGlobalSectionsEquiv N R).symm`. -/
lemma affGlobalSectionsEquiv_symm_apply (p : MvPolynomial (Fin N) R) :
    (affGlobalSectionsEquiv N R).symm p =
      (SpecIso (Fin N) (.of R)).hom.appTop
        ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin N) R))).inv p) := by rfl

private lemma eval_affPointEquiv_eq_appTop_symm
    (P : { P : Spec (.of R) ⟶ 𝔸(Fin N; Spec (.of R)) // P.IsOver (Spec (.of R)) })
    (p : MvPolynomial (Fin N) R) :
    (Scheme.ΓSpecIso (.of R)).hom (P.1.appTop ((affGlobalSectionsEquiv N R).symm p)) =
      MvPolynomial.eval (affPointEquiv N R P) p := by
  let ψ : MvPolynomial (Fin N) R →+* R :=
    ((Scheme.ΓSpecIso (.of R)).hom.hom.comp P.1.appTop.hom).comp
      (affGlobalSectionsEquiv N R).symm.toRingHom
  have hψ : ψ = MvPolynomial.eval (affPointEquiv N R P) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp only [ψ, RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply,
        RingEquiv.toRingHom_eq_coe, MvPolynomial.eval_C]
      rw [← affGlobalSectionsEquiv_over_appTop_ΓSpecIso_inv (N := N) (R := R) r,
        RingEquiv.symm_apply_apply]
      have hc : P.1.appTop ((𝔸(Fin N; Spec (.of R)) ↘ Spec (.of R)).appTop
          ((Scheme.ΓSpecIso (.of R)).inv r)) =
          (P.1 ≫ 𝔸(Fin N; Spec (.of R)) ↘ Spec (.of R)).appTop
            ((Scheme.ΓSpecIso (.of R)).inv r) := rfl
      rw [hc, P.2.1]; exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of R)).inv_hom_id r
    · intro i; simp only [ψ, RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply,
        RingEquiv.toRingHom_eq_coe, MvPolynomial.eval_X]
      rw [← affGlobalSectionsEquiv_coord (N := N) (R := R) i, RingEquiv.symm_apply_apply,
        affPointEquiv_apply]
  exact congrArg (· p) hψ

/-- Forward evaluation formula for `affEndoEquiv`. -/
lemma affEndoEquiv_apply
    (f : { f : 𝔸(Fin N; Spec (.of R)) ⟶ 𝔸(Fin N; Spec (.of R)) // f.IsOver (Spec (.of R)) })
    (i : Fin N) :
    affEndoEquiv N R f i =
      affGlobalSectionsEquiv N R (f.1.appTop (coord (Spec (.of R)) i)) := by rfl

/-- Underlying morphism of `(affEndoEquiv N R).symm F`. -/
lemma affEndoEquiv_symm_coe (F : Fin N → MvPolynomial (Fin N) R) :
    ((affEndoEquiv N R).symm F).1 = (SpecIso (Fin N) (.of R)).hom ≫
      Spec.map (CommRingCat.ofHom (MvPolynomial.bind₁ F).toRingHom) ≫
        (SpecIso (Fin N) (.of R)).inv := by
  apply hom_ext
  · rw [((affEndoEquiv N R).symm F).2.1, Category.assoc, Category.assoc, SpecIso_inv_over,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have hc : (MvPolynomial.bind₁ F).toRingHom.comp MvPolynomial.C = MvPolynomial.C := by
      ext r; simp
    rw [hc, ← SpecIso_inv_over, Iso.hom_inv_id_assoc]
  · intro i; rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, Scheme.Hom.comp_appTop,
      CommRingCat.comp_apply, SpecIso_inv_appTop_coord, spec_map_appTop_ΓSpecIso_inv]
    apply (affGlobalSectionsEquiv N R).injective
    rw [← affEndoEquiv_apply, (affEndoEquiv N R).apply_symm_apply F]
    change F i = affGlobalSectionsEquiv N R ((affGlobalSectionsEquiv N R).symm
      ((CommRingCat.ofHom (MvPolynomial.bind₁ F).toRingHom) (MvPolynomial.X i)))
    rw [(affGlobalSectionsEquiv N R).apply_symm_apply]; simp

private lemma affGlobalSectionsEquiv_comp_symm
    (f : { f : 𝔸(Fin N; Spec (.of R)) ⟶ 𝔸(Fin N; Spec (.of R)) // f.IsOver (Spec (.of R)) })
    (p : MvPolynomial (Fin N) R) :
    affGlobalSectionsEquiv N R (f.1.appTop ((affGlobalSectionsEquiv N R).symm p)) =
      MvPolynomial.bind₁ (affEndoEquiv N R f) p := by
  let ψ : MvPolynomial (Fin N) R →+* MvPolynomial (Fin N) R :=
    (affGlobalSectionsEquiv N R).toRingHom.comp
      (f.1.appTop.hom.comp (affGlobalSectionsEquiv N R).symm.toRingHom)
  have hψ : ψ = (MvPolynomial.bind₁ (affEndoEquiv N R f)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp only [ψ, RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply,
        RingEquiv.toRingHom_eq_coe, AlgHom.toRingHom_eq_coe, MvPolynomial.bind₁_C_right]
      rw [← affGlobalSectionsEquiv_over_appTop_ΓSpecIso_inv (N := N) (R := R) r,
        RingEquiv.symm_apply_apply]
      have hc : f.1.appTop ((𝔸(Fin N; Spec (.of R)) ↘ Spec (.of R)).appTop
          ((Scheme.ΓSpecIso (.of R)).inv r)) =
          (f.1 ≫ 𝔸(Fin N; Spec (.of R)) ↘ Spec (.of R)).appTop
            ((Scheme.ΓSpecIso (.of R)).inv r) := rfl
      rw [hc, f.2.1, affGlobalSectionsEquiv_over_appTop_ΓSpecIso_inv]
    · intro i; simp only [ψ, RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply,
        RingEquiv.toRingHom_eq_coe, AlgHom.toRingHom_eq_coe, MvPolynomial.bind₁_X_right]
      rw [← affGlobalSectionsEquiv_coord (N := N) (R := R) i, RingEquiv.symm_apply_apply,
        affEndoEquiv_apply]
  exact congrArg (· p) hψ

/-- The identity endomorphism corresponds to `MvPolynomial.X`. -/
@[simp] lemma affEndoEquiv_id :
    affEndoEquiv N R ⟨𝟙 𝔸(Fin N; Spec (.of R)), inferInstance⟩ = MvPolynomial.X := by
  funext i; rw [affEndoEquiv_apply, Scheme.Hom.id_appTop, CommRingCat.id_apply,
    affGlobalSectionsEquiv_coord]

/-- Composition of `Spec (.of R)`-endomorphisms corresponds to `MvPolynomial.bind₁`. -/
@[simp] lemma affEndoEquiv_comp
    (f g : { h : 𝔸(Fin N; Spec (.of R)) ⟶ 𝔸(Fin N; Spec (.of R)) // h.IsOver (Spec (.of R)) })
    (hfg : (f.1 ≫ g.1).IsOver (Spec (.of R)) := ⟨by rw [Category.assoc, g.2.1, f.2.1]⟩) :
    affEndoEquiv N R ⟨f.1 ≫ g.1, hfg⟩ =
      fun i ↦ MvPolynomial.bind₁ (affEndoEquiv N R f) (affEndoEquiv N R g i) := by
  funext i; rw [affEndoEquiv_apply, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  have hg : g.1.appTop (coord (Spec (.of R)) i) =
      (affGlobalSectionsEquiv N R).symm (affEndoEquiv N R g i) :=
    ((affGlobalSectionsEquiv N R).symm_apply_apply _).symm
  rw [hg, affGlobalSectionsEquiv_comp_symm]

/-- Iterating an `R`-endomorphism `k` times corresponds to `k`-fold `MvPolynomial.bind₁`. -/
@[simp] lemma affEndoEquiv_iterateEndo
    (f : { h : 𝔸(Fin N; Spec (.of R)) ⟶ 𝔸(Fin N; Spec (.of R)) // h.IsOver (Spec (.of R)) })
    (k : ℕ) (hfk : (iterateEndo f.1 k).IsOver (Spec (.of R)) := isOver_iterateEndo f.2 k) :
    affEndoEquiv N R ⟨iterateEndo f.1 k, hfk⟩ =
      fun i ↦ (MvPolynomial.bind₁ (affEndoEquiv N R f))^[k] (MvPolynomial.X i) := by
  induction k with
  | zero =>
    funext i; change affEndoEquiv N R ⟨𝟙 𝔸(Fin N; Spec (.of R)), inferInstance⟩ i = MvPolynomial.X i
    rw [affEndoEquiv_id]
  | succ k ih =>
    funext i; have hfk' := isOver_iterateEndo f.2 k
    have hstep : (⟨iterateEndo f.1 (k + 1), hfk⟩ :
        { h : 𝔸(Fin N; Spec (.of R)) ⟶ 𝔸(Fin N; Spec (.of R)) // h.IsOver (Spec (.of R)) }) =
        ⟨f.1 ≫ iterateEndo f.1 k, ⟨by rw [Category.assoc, hfk'.1, f.2.1]⟩⟩ :=
      Subtype.ext (iterateEndo_succ_left f.1 k)
    rw [hstep, affEndoEquiv_comp f ⟨iterateEndo f.1 k, hfk'⟩, ih hfk',
      Function.iterate_succ_apply']

/-- Postcomposing an `R`-point `P` with `f` evaluates `affEndoEquiv N R f` at
`affPointEquiv N R P`. -/
@[simp] lemma affPointEquiv_comp
    (P : { P : Spec (.of R) ⟶ 𝔸(Fin N; Spec (.of R)) // P.IsOver (Spec (.of R)) })
    (f : { f : 𝔸(Fin N; Spec (.of R)) ⟶ 𝔸(Fin N; Spec (.of R)) // f.IsOver (Spec (.of R)) })
    (hPf : (P.1 ≫ f.1).IsOver (Spec (.of R)) := ⟨by rw [Category.assoc, f.2.1, P.2.1]⟩) :
    affPointEquiv N R ⟨P.1 ≫ f.1, hPf⟩ =
      fun i ↦ MvPolynomial.eval (affPointEquiv N R P) (affEndoEquiv N R f i) := by
  funext i; rw [affPointEquiv_apply, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  have hf : f.1.appTop (coord (Spec (.of R)) i) =
      (affGlobalSectionsEquiv N R).symm (affEndoEquiv N R f i) :=
    ((affGlobalSectionsEquiv N R).symm_apply_apply _).symm
  rw [hf]; exact eval_affPointEquiv_eq_appTop_symm P _

/-- Coordinate formula for `endoPointOverStep`. -/
@[simp] lemma affPointEquiv_endoPointOverStep
    (f : { f : 𝔸(Fin N; Spec (.of R)) ⟶ 𝔸(Fin N; Spec (.of R)) // f.IsOver (Spec (.of R)) })
    (P : { P : Spec (.of R) ⟶ 𝔸(Fin N; Spec (.of R)) // P.IsOver (Spec (.of R)) }) :
    affPointEquiv N R (endoPointOverStep f P) =
      fun i ↦ MvPolynomial.eval (affPointEquiv N R P) (affEndoEquiv N R f i) :=
  affPointEquiv_comp P f _

/-- Iterating `endoPointOverStep f` corresponds to iterating polynomial evaluation. -/
@[simp] lemma affPointEquiv_iterate_endoPointOverStep
    (f : { f : 𝔸(Fin N; Spec (.of R)) ⟶ 𝔸(Fin N; Spec (.of R)) // f.IsOver (Spec (.of R)) })
    (P : { P : Spec (.of R) ⟶ 𝔸(Fin N; Spec (.of R)) // P.IsOver (Spec (.of R)) }) (k : ℕ) :
    affPointEquiv N R ((endoPointOverStep f)^[k] P) =
      (fun x i ↦ MvPolynomial.eval x (affEndoEquiv N R f i))^[k] (affPointEquiv N R P) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      affPointEquiv_endoPointOverStep, ih]

/-- Iterating `f` on `P` (`P ≫ iterateEndo f k`) corresponds to `k`-fold polynomial iteration. -/
lemma affPointEquiv_iterate_comp
    (P : { P : Spec (.of R) ⟶ 𝔸(Fin N; Spec (.of R)) // P.IsOver (Spec (.of R)) })
    (f : { f : 𝔸(Fin N; Spec (.of R)) ⟶ 𝔸(Fin N; Spec (.of R)) // f.IsOver (Spec (.of R)) })
    (k : ℕ) (hPfk : (P.1 ≫ iterateEndo f.1 k).IsOver (Spec (.of R)) :=
      ⟨by rw [Category.assoc, (isOver_iterateEndo f.2 k).1, P.2.1]⟩) :
    affPointEquiv N R ⟨P.1 ≫ iterateEndo f.1 k, hPfk⟩ =
      (fun x i ↦ MvPolynomial.eval x (affEndoEquiv N R f i))^[k] (affPointEquiv N R P) := by
  have h : (⟨P.1 ≫ iterateEndo f.1 k, hPfk⟩ :
      { P : Spec (.of R) ⟶ 𝔸(Fin N; Spec (.of R)) // P.IsOver (Spec (.of R)) }) =
      (endoPointOverStep f)^[k] P := Subtype.ext (iterate_endoPointOverStep_coe f P k).symm
  rw [h, affPointEquiv_iterate_endoPointOverStep]

/-- Translating by `v` corresponds to `X i + C ((ΓSpecIso (.of R)).hom (v i))`. -/
@[simp] lemma affEndoEquiv_translate (v : Fin N → Γ(Spec (.of R), ⊤)) :
    affEndoEquiv N R ⟨translate v, inferInstance⟩ =
      fun i ↦ MvPolynomial.X i + MvPolynomial.C ((Scheme.ΓSpecIso (.of R)).hom (v i)) := by
  funext i; rw [affEndoEquiv_apply, translate_appTop_coord, map_add, affGlobalSectionsEquiv_coord]
  have hv : v i = (Scheme.ΓSpecIso (.of R)).inv ((Scheme.ΓSpecIso (.of R)).hom (v i)) :=
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of R)).hom_inv_id (v i)).symm
  conv_lhs => rhs; rw [hv]
  rw [affGlobalSectionsEquiv_over_appTop_ΓSpecIso_inv]

end AffR

/-- Equivalence between `Spec (.of ℤ)`-points of `𝔸(Fin N; Spec (.of ℤ))` and `Fin N → ℤ`. -/
noncomputable def intPointEquiv (N : ℕ) :
    (Spec (.of ℤ) ⟶ 𝔸(Fin N; Spec (.of ℤ))) ≃ (Fin N → ℤ) :=
  (Equiv.subtypeUnivEquiv (fun P ↦ instIsOverSpecZ P)).symm.trans (affPointEquiv N ℤ)

/-- Equivalence between endomorphisms of `𝔸(Fin N; Spec (.of ℤ))` and tuples
`Fin N → MvPolynomial (Fin N) ℤ`. -/
noncomputable def intEndoEquiv (N : ℕ) :
    (𝔸(Fin N; Spec (.of ℤ)) ⟶ 𝔸(Fin N; Spec (.of ℤ))) ≃ (Fin N → MvPolynomial (Fin N) ℤ) :=
  (Equiv.subtypeUnivEquiv (fun f ↦ instIsOverSpecZ f)).symm.trans (affEndoEquiv N ℤ)

section IntEquivs
variable {N : ℕ}

/-- Forward evaluation formula for `intPointEquiv`. -/
lemma intPointEquiv_apply (P : Spec (.of ℤ) ⟶ 𝔸(Fin N; Spec (.of ℤ))) (i : Fin N) :
    intPointEquiv N P i =
      (Scheme.ΓSpecIso (.of ℤ)).hom (P.appTop (coord (Spec (.of ℤ)) i)) := by rfl

/-- Underlying morphism of `(intPointEquiv N).symm x`. -/
lemma intPointEquiv_symm_apply (x : Fin N → ℤ) :
    (intPointEquiv N).symm x = coordSection (fun i ↦ (Scheme.ΓSpecIso (.of ℤ)).inv (x i)) :=
  affPointEquiv_symm_coe x

/-- `intPointEquiv` maps `zeroSection (Fin N) (Spec (.of ℤ))` to `0`. -/
@[simp] lemma intPointEquiv_zeroSection :
    intPointEquiv N (zeroSection (Fin N) (Spec (.of ℤ))) = 0 := affPointEquiv_zeroSection

/-- `intPointEquiv` maps `coordSection v` to `fun i ↦ (ΓSpecIso (.of ℤ)).hom (v i)`. -/
@[simp] lemma intPointEquiv_coordSection (v : Fin N → Γ(Spec (.of ℤ), ⊤)) :
    intPointEquiv N (coordSection v) = fun i ↦ (Scheme.ΓSpecIso (.of ℤ)).hom (v i) :=
  affPointEquiv_coordSection v

/-- Translating an integral point by `v` shifts its coordinates. -/
lemma intPointEquiv_comp_translate (P : Spec (.of ℤ) ⟶ 𝔸(Fin N; Spec (.of ℤ)))
    (v : Fin N → Γ(Spec (.of ℤ), ⊤)) :
    intPointEquiv N (P ≫ translate v) =
      intPointEquiv N P + fun i ↦ (Scheme.ΓSpecIso (.of ℤ)).hom (v i) :=
  affPointEquiv_comp_translate ⟨P, inferInstance⟩ v _

/-- Forward evaluation formula for `intEndoEquiv`. -/
lemma intEndoEquiv_apply (f : 𝔸(Fin N; Spec (.of ℤ)) ⟶ 𝔸(Fin N; Spec (.of ℤ))) (i : Fin N) :
    intEndoEquiv N f i = affGlobalSectionsEquiv N ℤ (f.appTop (coord (Spec (.of ℤ)) i)) := by rfl

/-- Underlying morphism of `(intEndoEquiv N).symm F`. -/
lemma intEndoEquiv_symm_apply (F : Fin N → MvPolynomial (Fin N) ℤ) :
    (intEndoEquiv N).symm F = (SpecIso (Fin N) (.of ℤ)).hom ≫
      Spec.map (CommRingCat.ofHom (MvPolynomial.bind₁ F).toRingHom) ≫
        (SpecIso (Fin N) (.of ℤ)).inv := affEndoEquiv_symm_coe F

/-- The identity endomorphism on `𝔸(Fin N; Spec (.of ℤ))` corresponds to `MvPolynomial.X`. -/
@[simp] lemma intEndoEquiv_id :
    intEndoEquiv N (𝟙 𝔸(Fin N; Spec (.of ℤ))) = MvPolynomial.X := affEndoEquiv_id

/-- Composition of endomorphisms on `𝔸(Fin N; Spec (.of ℤ))` corresponds to `MvPolynomial.bind₁`. -/
@[simp] lemma intEndoEquiv_comp (f g : 𝔸(Fin N; Spec (.of ℤ)) ⟶ 𝔸(Fin N; Spec (.of ℤ))) :
    intEndoEquiv N (f ≫ g) = fun i ↦ MvPolynomial.bind₁ (intEndoEquiv N f) (intEndoEquiv N g i) :=
  affEndoEquiv_comp ⟨f, inferInstance⟩ ⟨g, inferInstance⟩ _

/-- Iterating an integral endomorphism `k` times corresponds to `k`-fold `MvPolynomial.bind₁`. -/
@[simp] lemma intEndoEquiv_iterateEndo (f : 𝔸(Fin N; Spec (.of ℤ)) ⟶ 𝔸(Fin N; Spec (.of ℤ)))
    (k : ℕ) :
    intEndoEquiv N (iterateEndo f k) =
      fun i ↦ (MvPolynomial.bind₁ (intEndoEquiv N f))^[k] (MvPolynomial.X i) :=
  affEndoEquiv_iterateEndo ⟨f, inferInstance⟩ k _

/-- Postcomposing `P` with `f` evaluates the integer polynomials of `f` at `intPointEquiv N P`. -/
@[simp] lemma intPointEquiv_comp (P : Spec (.of ℤ) ⟶ 𝔸(Fin N; Spec (.of ℤ)))
    (f : 𝔸(Fin N; Spec (.of ℤ)) ⟶ 𝔸(Fin N; Spec (.of ℤ))) :
    intPointEquiv N (P ≫ f) = fun i ↦ MvPolynomial.eval (intPointEquiv N P) (intEndoEquiv N f i) :=
  affPointEquiv_comp ⟨P, inferInstance⟩ ⟨f, inferInstance⟩ _

/-- Iterating `endoPointStep f` corresponds to iterating the polynomial evaluation map. -/
@[simp] lemma intPointEquiv_iterate_endoPointStep
    (f : 𝔸(Fin N; Spec (.of ℤ)) ⟶ 𝔸(Fin N; Spec (.of ℤ)))
    (P : Spec (.of ℤ) ⟶ 𝔸(Fin N; Spec (.of ℤ))) (k : ℕ) :
    intPointEquiv N ((endoPointStep f)^[k] P) =
      (fun x i ↦ MvPolynomial.eval x (intEndoEquiv N f i))^[k] (intPointEquiv N P) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', endoPointStep_def,
      intPointEquiv_comp, ih]

/-- Iterating `f` on `P` (`P ≫ iterateEndo f k`) corresponds to `k`-fold polynomial iteration. -/
lemma intPointEquiv_iterate_comp (P : Spec (.of ℤ) ⟶ 𝔸(Fin N; Spec (.of ℤ)))
    (f : 𝔸(Fin N; Spec (.of ℤ)) ⟶ 𝔸(Fin N; Spec (.of ℤ))) (k : ℕ) :
    intPointEquiv N (P ≫ iterateEndo f k) =
      (fun x i ↦ MvPolynomial.eval x (intEndoEquiv N f i))^[k] (intPointEquiv N P) := by
  rw [← iterate_endoPointStep, intPointEquiv_iterate_endoPointStep]

end IntEquivs

end CoordinateEquivalences

end Papers.arxiv_2310_07404
