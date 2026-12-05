module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M Krithika, P Vanchinathan, "An Elementary
   Problem in Galois Theory about the Roots of Irreducible Polynomials", arXiv:2310.13880v2,
   https://arxiv.org/abs/2310.13880v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.LinearDisjoint
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import TauCeti.NumberTheory.NumberField.RamifiedPrimes

import PaperLib.FieldTheory.Galois.Compositum
import PaperLib.FieldTheory.IntermediateField.LinearDisjointTower
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.RingTheory.ZMod.UnitsCyclic
import TauCeti.FieldTheory.IntermediateField.LinearDisjoint
import TauCeti.NumberTheory.Chebotarev.AuxiliaryPrime
import TauCeti.NumberTheory.NumberField.Cyclotomic.IrreducibleOfUnramified
import TauCeti.NumberTheory.NumberField.Cyclotomic.RamifiedPrimes
import TauCeti.NumberTheory.NumberField.Inertia

/-!
# Infinitely Many Linearly Disjoint Cyclotomic Subextensions over Number Fields

This module formalizes Lemma 2 (`\label{cyclotomic}`, lines 269–304) from M. Krithika and
P. Vanchinathan, *An Elementary Problem in Galois Theory about the Roots of Irreducible
Polynomials* (`arXiv:2310.13880`): given a finite extension of number fields `K / F` and an
integer `d ≥ 2`, there exist infinitely many Galois extensions of `F` of degree `d` linearly
disjoint with `K` over `F`.

## Main declarations

- `Papers.«arxiv-2310.13880».ratCyclotomicField`,
  `Papers.«arxiv-2310.13880».ratCyclotomicField_def`,
  `Papers.«arxiv-2310.13880».isCyclotomicExtension_ratCyclotomicField`:
  the `q`-th cyclotomic intermediate field of an algebraically closed extension of `ℚ`.
- `Papers.«arxiv-2310.13880».inf_eq_bot_of_isCyclotomicExtension_of_isUnramified`,
  `Papers.«arxiv-2310.13880».linearDisjoint_of_isCyclotomicExtension_of_isUnramified`,
  `Papers.«arxiv-2310.13880».linearDisjoint_of_isCyclotomicExtension_of_not_dvd_discr`,
  `Papers.«arxiv-2310.13880».exists_le_isGalois_isCyclic_finrank_eq_of_isCyclotomicExtension`,
  `Papers.«arxiv-2310.13880».ramifiedPrimes_eq_singleton_of_le_isCyclotomicExtension`:
  Case (i) (`F = ℚ`): unramifiedness at `q` forces trivial intersection and linear disjointness
  with the `q`-th cyclotomic field, extraction of degree-`d` cyclic Galois subfields for
  `q ≡ 1 [MOD d]`, and exact determination of their ramified primes `{q}` when `d ≥ 2`.
- `Papers.«arxiv-2310.13880».infinite_isGalois_linearDisjoint_rat`,
  `Papers.«arxiv-2310.13880».infinite_isGalois_linearDisjoint_fieldRange_rat`,
  `Papers.«arxiv-2310.13880».exists_seq_isGalois_linearDisjoint_rat`:
  existence of infinitely many degree-`d` Galois extensions of `ℚ` linearly disjoint from a
  number field `K`.
- `Papers.«arxiv-2310.13880».adjoin_rat_restrictScalars_eq_sup`,
  `Papers.«arxiv-2310.13880».infinite_isGalois_linearDisjoint`,
  `Papers.«arxiv-2310.13880».infinite_isGalois_linearDisjoint_fieldRange`,
  `Papers.«arxiv-2310.13880».infinite_isGalois_linearDisjoint_algHom`,
  `Papers.«arxiv-2310.13880».exists_isGalois_linearDisjoint`,
  `Papers.«arxiv-2310.13880».exists_isGalois_linearDisjoint_fieldRange`,
  `Papers.«arxiv-2310.13880».exists_isGalois_linearDisjoint_of_one_le`:
  Case (ii) (general number field `F`) via Jacobson's tower lemma
  (`IntermediateField.LinearDisjoint.extendScalars_sup_left_of_le`).

## Source correspondence

- `main.tex`:
  - Lemma 2 (`\label{cyclotomic}`, lines 269–304):
    - Case (i) (`F = ℚ`, lines 275–292): `inf_eq_bot_of_isCyclotomicExtension_of_isUnramified`,
      `linearDisjoint_of_isCyclotomicExtension_of_isUnramified`,
      `linearDisjoint_of_isCyclotomicExtension_of_not_dvd_discr`,
      `exists_le_isGalois_isCyclic_finrank_eq_of_isCyclotomicExtension`,
      `ramifiedPrimes_eq_singleton_of_le_isCyclotomicExtension`,
      `infinite_isGalois_linearDisjoint_rat`.
    - Case (ii) (arbitrary number field `F`, lines 293–304):
      `infinite_isGalois_linearDisjoint`, `infinite_isGalois_linearDisjoint_fieldRange`,
      `infinite_isGalois_linearDisjoint_algHom`, `exists_isGalois_linearDisjoint`,
      `exists_isGalois_linearDisjoint_fieldRange`.
-/

public section

open Module Polynomial IntermediateField

open scoped NumberField

namespace Papers.arxiv_2310_13880

noncomputable section

section CyclotomicSubfields

/-- The `q`-th cyclotomic intermediate field of an extension `Ω / ℚ`, generated by all `q`-th
roots of unity in `Ω`. -/
def ratCyclotomicField (q : ℕ) (Ω : Type*) [Field Ω] [CharZero Ω] : IntermediateField ℚ Ω :=
  IntermediateField.adjoin ℚ {b : Ω | b ^ q = 1}

/-- Definitional characterization of `ratCyclotomicField`. -/
theorem ratCyclotomicField_def (q : ℕ) (Ω : Type*) [Field Ω] [CharZero Ω] :
    ratCyclotomicField q Ω = IntermediateField.adjoin ℚ {b : Ω | b ^ q = 1} := by
  rw [ratCyclotomicField]

/-- In an algebraically closed extension `Ω` of `ℚ`, `ratCyclotomicField q Ω` is a `q`-th
cyclotomic extension of `ℚ` for every prime `q`. -/
theorem isCyclotomicExtension_ratCyclotomicField (q : ℕ) (hq : q.Prime) (Ω : Type*)
    [Field Ω] [IsAlgClosed Ω] [CharZero Ω] :
    IsCyclotomicExtension {q} ℚ (ratCyclotomicField q Ω) := by
  have hset : {b : Ω | b ^ q = 1} = {b : Ω | ∃ n ∈ ({q} : Set ℕ), n ≠ 0 ∧ b ^ n = 1} := by
    ext b
    simp [hq.ne_zero]
  rw [ratCyclotomicField_def, hset]
  refine IntermediateField.isCyclotomicExtension_adjoin_of_exists_isPrimitiveRoot (S := {q})
    (K := ℚ) (L := Ω) ?_
  intro n hn hn0
  rw [Set.mem_singleton_iff] at hn
  subst hn
  exact IsCyclotomicExtension.exists_isPrimitiveRoot (S := {n}) Ω Ω (Set.mem_singleton n) hn0

end CyclotomicSubfields

section CaseOneRat

private lemma numberField_of_finiteDimensional {Ω : Type*} [Field Ω] [CharZero Ω]
    (M : IntermediateField ℚ Ω) [FiniteDimensional ℚ M] : NumberField M :=
  NumberField.of_module_finite ℚ M

private lemma ramifiedPrimes_eq_of_ringEquiv {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] (e : K ≃+* L) :
    NumberField.ramifiedPrimes K = NumberField.ramifiedPrimes L :=
  ({ e with commutes' := fun q ↦ by simp } : K ≃ₐ[ℚ] L).ramifiedPrimes_eq

private lemma ramifiedPrimes_subset_of_le {Ω : Type*} [Field Ω] [CharZero Ω]
    {A B : IntermediateField ℚ Ω} [FiniteDimensional ℚ B] (hAB : A ≤ B) :
    NumberField.ramifiedPrimes A ⊆ NumberField.ramifiedPrimes B := by
  have hB : NumberField B := numberField_of_finiteDimensional B
  let A'_sub : Subfield B :=
    { carrier := {x : B | (x : Ω) ∈ A}
      mul_mem' := fun hx hy ↦ A.mul_mem hx hy
      one_mem' := A.one_mem
      add_mem' := fun hx hy ↦ A.add_mem hx hy
      zero_mem' := A.zero_mem
      neg_mem' := fun hx ↦ A.neg_mem hx
      inv_mem' := fun _ hx ↦ A.inv_mem hx }
  let A' : IntermediateField ℚ B :=
    Subfield.toIntermediateField A'_sub fun r ↦ by
      change (algebraMap ℚ B r : Ω) ∈ A
      simp
  let eA : A' ≃+* A :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      invFun := fun x ↦ ⟨⟨x.1, hAB x.2⟩, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  have hfinA : FiniteDimensional ℚ A :=
    Module.Finite.of_injective (IntermediateField.inclusion hAB).toLinearMap
      (IntermediateField.inclusion hAB).injective
  have hA : NumberField A := numberField_of_finiteDimensional A
  have hA' : NumberField A' := NumberField.of_intermediateField A'
  have hramA : NumberField.ramifiedPrimes A' = NumberField.ramifiedPrimes A :=
    ramifiedPrimes_eq_of_ringEquiv eA
  have hramTop : NumberField.ramifiedPrimes (⊤ : IntermediateField ℚ B) =
      NumberField.ramifiedPrimes B :=
    (IntermediateField.topEquiv (F := ℚ) (E := B)).ramifiedPrimes_eq
  have hsup : (⨆ b : Bool, if b then A' else (⊤ : IntermediateField ℚ B)) = ⊤ :=
    le_antisymm le_top (le_iSup_of_le false (by simp))
  have hiSup := NumberField.ramifiedPrimes_iSup
    (K := B) (fun b : Bool ↦ if b then A' else (⊤ : IntermediateField ℚ B))
  rw [hsup, hramTop] at hiSup
  intro p hp
  have hp' : p ∈ NumberField.ramifiedPrimes A' := hramA ▸ hp
  rw [hiSup]
  exact Set.mem_iUnion.mpr ⟨true, hp'⟩

private lemma ramifiedPrimes_sup_eq {Ω : Type*} [Field Ω] [CharZero Ω]
    (A B : IntermediateField ℚ Ω) [FiniteDimensional ℚ A] [FiniteDimensional ℚ B] :
    NumberField.ramifiedPrimes ↥(A ⊔ B) =
      NumberField.ramifiedPrimes A ∪ NumberField.ramifiedPrimes B := by
  have hAB : FiniteDimensional ℚ ↥(A ⊔ B) := inferInstance
  have hA : NumberField A := numberField_of_finiteDimensional A
  have hB : NumberField B := numberField_of_finiteDimensional B
  have hC : NumberField ↥(A ⊔ B) := numberField_of_finiteDimensional (A ⊔ B)
  let A'_sub : Subfield ↥(A ⊔ B) :=
    { carrier := {x : ↥(A ⊔ B) | (x : Ω) ∈ A}
      mul_mem' := fun hx hy ↦ A.mul_mem hx hy
      one_mem' := A.one_mem
      add_mem' := fun hx hy ↦ A.add_mem hx hy
      zero_mem' := A.zero_mem
      neg_mem' := fun hx ↦ A.neg_mem hx
      inv_mem' := fun _ hx ↦ A.inv_mem hx }
  let B'_sub : Subfield ↥(A ⊔ B) :=
    { carrier := {x : ↥(A ⊔ B) | (x : Ω) ∈ B}
      mul_mem' := fun hx hy ↦ B.mul_mem hx hy
      one_mem' := B.one_mem
      add_mem' := fun hx hy ↦ B.add_mem hx hy
      zero_mem' := B.zero_mem
      neg_mem' := fun hx ↦ B.neg_mem hx
      inv_mem' := fun _ hx ↦ B.inv_mem hx }
  let A' : IntermediateField ℚ ↥(A ⊔ B) :=
    Subfield.toIntermediateField A'_sub fun r ↦ by
      change (algebraMap ℚ ↥(A ⊔ B) r : Ω) ∈ A
      simp
  let B' : IntermediateField ℚ ↥(A ⊔ B) :=
    Subfield.toIntermediateField B'_sub fun r ↦ by
      change (algebraMap ℚ ↥(A ⊔ B) r : Ω) ∈ B
      simp
  let eA : A' ≃+* A :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      invFun := fun x ↦ ⟨⟨x.1, (le_sup_left (a := A) (b := B)) x.2⟩, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  let eB : B' ≃+* B :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      invFun := fun x ↦ ⟨⟨x.1, (le_sup_right (a := A) (b := B)) x.2⟩, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  let E_bool : Bool → IntermediateField ℚ ↥(A ⊔ B) := fun b ↦ Bool.rec B' A' b
  have hsup : (⨆ b : Bool, E_bool b) = ⊤ := by
    apply le_antisymm le_top
    intro x _
    let C_top : Subfield Ω :=
      { carrier := {z : Ω | ∃ hz : z ∈ A ⊔ B, (⟨z, hz⟩ : ↥(A ⊔ B)) ∈ ⨆ b : Bool, E_bool b}
        mul_mem' := by
          rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
          exact ⟨(A ⊔ B).mul_mem hx1 hy1, (⨆ b : Bool, E_bool b).mul_mem hx2 hy2⟩
        one_mem' := ⟨(A ⊔ B).one_mem, (⨆ b : Bool, E_bool b).one_mem⟩
        add_mem' := by
          rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
          exact ⟨(A ⊔ B).add_mem hx1 hy1, (⨆ b : Bool, E_bool b).add_mem hx2 hy2⟩
        zero_mem' := ⟨(A ⊔ B).zero_mem, (⨆ b : Bool, E_bool b).zero_mem⟩
        neg_mem' := by
          rintro x ⟨hx1, hx2⟩
          exact ⟨(A ⊔ B).neg_mem hx1, (⨆ b : Bool, E_bool b).neg_mem hx2⟩
        inv_mem' := by
          rintro x ⟨hx1, hx2⟩
          exact ⟨(A ⊔ B).inv_mem hx1, (⨆ b : Bool, E_bool b).inv_mem hx2⟩ }
    let M : IntermediateField ℚ Ω :=
      Subfield.toIntermediateField C_top fun r ↦
        ⟨(A ⊔ B).algebraMap_mem r, by
          have hr : (⟨algebraMap ℚ Ω r, (A ⊔ B).algebraMap_mem r⟩ : ↥(A ⊔ B)) =
              algebraMap ℚ ↥(A ⊔ B) r := by
            apply Subtype.ext
            simp
          rw [hr]
          exact (⨆ b : Bool, E_bool b).algebraMap_mem r⟩
    have hA_le : A ≤ M := fun a ha ↦ ⟨(le_sup_left (a := A) (b := B)) ha,
      (le_iSup E_bool true) ha⟩
    have hB_le : B ≤ M := fun b hb ↦ ⟨(le_sup_right (a := A) (b := B)) hb,
      (le_iSup E_bool false) hb⟩
    exact (sup_le hA_le hB_le x.2).2
  have hiSup := NumberField.ramifiedPrimes_iSup (K := ↥(A ⊔ B)) E_bool
  rw [hsup, (IntermediateField.topEquiv (F := ℚ) (E := ↥(A ⊔ B))).ramifiedPrimes_eq] at hiSup
  have hA_ram : NumberField.ramifiedPrimes (E_bool true) = NumberField.ramifiedPrimes A :=
    ramifiedPrimes_eq_of_ringEquiv eA
  have hB_ram : NumberField.ramifiedPrimes (E_bool false) = NumberField.ramifiedPrimes B :=
    ramifiedPrimes_eq_of_ringEquiv eB
  rw [hiSup]
  ext p
  simp only [Set.mem_iUnion, Bool.exists_bool, Set.mem_union, hA_ram, hB_ram]
  exact or_comm

/-- If a rational prime `q` is unramified in a finite-dimensional intermediate extension `M / ℚ`
inside `Ω`, then `M` meets any `q`-th cyclotomic intermediate field `C` of `Ω / ℚ` trivially:
`C ⊓ M = ⊥`. -/
theorem inf_eq_bot_of_isCyclotomicExtension_of_isUnramified_intermediateField
    {Ω : Type*} [Field Ω] [CharZero Ω] {q : ℕ} (hq : q.Prime)
    (M C : IntermediateField ℚ Ω) [FiniteDimensional ℚ M] [IsCyclotomicExtension {q} ℚ C]
    (hur : ∀ (P : Ideal (𝓞 M)) [P.IsPrime] [P.LiesOver (Ideal.span {(q : ℤ)})],
      Algebra.IsUnramifiedAt ℤ P) :
    C ⊓ M = ⊥ := by
  have : NumberField M := numberField_of_finiteDimensional M
  rw [inf_comm]
  exact IsCyclotomicExtension.inf_eq_bot_of_unramified q hq M C hur

/-- If a prime `q` is unramified in a number field `K`, then any `q`-th cyclotomic intermediate
field `C` of `Ω / ℚ` meets the image of `K` in `Ω` trivially. -/
theorem inf_eq_bot_of_isCyclotomicExtension_of_isUnramified
    {K Ω : Type*} [Field K] [NumberField K] [Field Ω] [CharZero Ω] [Algebra K Ω]
    {q : ℕ} (hq : q.Prime) (C : IntermediateField ℚ Ω) [IsCyclotomicExtension {q} ℚ C]
    (hur : Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span {(q : ℤ)})) :
    C ⊓ (IsScalarTower.toAlgHom ℚ K Ω).fieldRange = ⊥ := by
  let K_range := (IsScalarTower.toAlgHom ℚ K Ω).fieldRange
  let e : K ≃ₐ[ℚ] K_range := AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom ℚ K Ω)
  have hfd : FiniteDimensional ℚ K_range := e.toLinearEquiv.finiteDimensional
  have hnf : NumberField K_range := numberField_of_finiteDimensional K_range
  have hnot : q ∉ NumberField.ramifiedPrimes K := fun h ↦
    (NumberField.mem_ramifiedPrimes_iff.mp h).2 hur
  have hnot' : q ∉ NumberField.ramifiedPrimes K_range := by
    rwa [← ramifiedPrimes_eq_of_ringEquiv e.toRingEquiv]
  have hur' : Algebra.IsUnramifiedIn (𝓞 K_range) (Ideal.span {(q : ℤ)}) := by
    by_contra h
    exact hnot' (NumberField.mem_ramifiedPrimes_iff.mpr ⟨hq, h⟩)
  exact inf_eq_bot_of_isCyclotomicExtension_of_isUnramified_intermediateField hq K_range C hur'

/-- If a prime `q` is unramified in a number field `K`, then any `q`-th cyclotomic intermediate
field `C` of `Ω / ℚ` is linearly disjoint from `K` over `ℚ`. -/
theorem linearDisjoint_of_isCyclotomicExtension_of_isUnramified
    {K Ω : Type*} [Field K] [NumberField K] [Field Ω] [CharZero Ω] [Algebra K Ω]
    {q : ℕ} (hq : q.Prime) (C : IntermediateField ℚ Ω) [IsCyclotomicExtension {q} ℚ C]
    (hur : Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span {(q : ℤ)})) :
    C.LinearDisjoint (IsScalarTower.toAlgHom ℚ K Ω).fieldRange := by
  have : IsGalois ℚ C := IsCyclotomicExtension.isGalois {q} ℚ C
  have : FiniteDimensional ℚ C := IsCyclotomicExtension.finiteDimensional {q} ℚ C
  have : FiniteDimensional ℚ (IsScalarTower.toAlgHom ℚ K Ω).fieldRange :=
    (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom ℚ K Ω)).toLinearEquiv.finiteDimensional
  exact IntermediateField.LinearDisjoint.of_inf_eq_bot
    (inf_eq_bot_of_isCyclotomicExtension_of_isUnramified hq C hur)

/-- If a prime `q` does not divide the discriminant `NumberField.discr K`, then any `q`-th
cyclotomic intermediate field `C` of `Ω / ℚ` is linearly disjoint from `K` over `ℚ`. -/
theorem linearDisjoint_of_isCyclotomicExtension_of_not_dvd_discr
    {K Ω : Type*} [Field K] [NumberField K] [Field Ω] [CharZero Ω] [Algebra K Ω]
    {q : ℕ} (hq : q.Prime) (C : IntermediateField ℚ Ω) [IsCyclotomicExtension {q} ℚ C]
    (hdvd : ¬ (q : ℤ) ∣ NumberField.discr K) :
    C.LinearDisjoint (IsScalarTower.toAlgHom ℚ K Ω).fieldRange := by
  have hur : Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span {(q : ℤ)}) :=
    (NumberField.not_dvd_discr_iff_isUnramifiedIn K (𝓞 K)
      (Nat.prime_iff_prime_int.mp hq)).mp hdvd
  exact linearDisjoint_of_isCyclotomicExtension_of_isUnramified hq C hur

/-- Given a prime `q` and `d ∣ q - 1`, any `q`-th cyclotomic intermediate field `C` of `Ω / ℚ`
contains a cyclic Galois intermediate field `L ≤ C` of degree `d` over `ℚ`. -/
theorem exists_le_isGalois_isCyclic_finrank_eq_of_isCyclotomicExtension
    {Ω : Type*} [Field Ω] [CharZero Ω] {q d : ℕ} (hq : q.Prime) (hdq : d ∣ q - 1)
    (C : IntermediateField ℚ Ω) [IsCyclotomicExtension {q} ℚ C] :
    ∃ L : IntermediateField ℚ Ω, L ≤ C ∧ FiniteDimensional ℚ L ∧ Module.finrank ℚ L = d ∧
      IsGalois ℚ L ∧ IsCyclic (L ≃ₐ[ℚ] L) := by
  have : Fact q.Prime := ⟨hq⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have : NeZero (q : ℚ) := ⟨Nat.cast_ne_zero.mpr hq.ne_zero⟩
  let F_cyc := CyclotomicField q ℚ
  have : IsCyclotomicExtension {q} ℚ F_cyc := CyclotomicField.isCyclotomicExtension q ℚ
  have : NumberField F_cyc := inferInstance
  have : IsGalois ℚ F_cyc := IsCyclotomicExtension.isGalois {q} ℚ F_cyc
  have : IsAbelianGalois ℚ F_cyc := IsCyclotomicExtension.isAbelianGalois {q} ℚ F_cyc
  have hirr : Irreducible (cyclotomic q ℚ) := Polynomial.cyclotomic.irreducible_rat hq.pos
  let e : (F_cyc ≃ₐ[ℚ] F_cyc) ≃* (ZMod q)ˣ := IsCyclotomicExtension.autEquivPow F_cyc hirr
  have : IsCyclic (ZMod q)ˣ := ZMod.isCyclic_units_prime hq
  have : IsCyclic (F_cyc ≃ₐ[ℚ] F_cyc) := e.symm.isCyclic.mp inferInstance
  have hcard : Nat.card (F_cyc ≃ₐ[ℚ] F_cyc) = q - 1 := by
    rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime hq]
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := F_cyc ≃ₐ[ℚ] F_cyc)
  have hgz : Subgroup.zpowers g = ⊤ :=
    Subgroup.eq_top_of_card_eq _ ((Nat.card_zpowers g).trans hg)
  let N : Subgroup (F_cyc ≃ₐ[ℚ] F_cyc) := Subgroup.zpowers (g ^ (d : ℤ))
  have : N.Normal := Subgroup.normal_of_isMulCommutative N
  let E₀ : IntermediateField ℚ F_cyc := IntermediateField.fixedField N
  have : IsGalois ℚ E₀ := inferInstance
  have : FiniteDimensional ℚ E₀ := inferInstance
  let eQ : ((F_cyc ≃ₐ[ℚ] F_cyc) ⧸ N) ≃* (E₀ ≃ₐ[ℚ] E₀) := IsGalois.normalAutEquivQuotient N
  have : IsCyclic ((F_cyc ≃ₐ[ℚ] F_cyc) ⧸ N) :=
    isCyclic_of_surjective (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)
  have hcycE₀ : IsCyclic (E₀ ≃ₐ[ℚ] E₀) := isCyclic_of_surjective eQ eQ.surjective
  have hfinE₀ : Module.finrank ℚ E₀ = d := by
    rw [← IsGalois.card_aut_eq_finrank, ← Nat.card_congr eQ.toEquiv, ← Subgroup.index_eq_card,
      Subgroup.index_zpowers_zpow hgz (d : ℤ), hg, hcard, Int.gcd_natCast_natCast,
      Nat.gcd_eq_left hdq]
  let φ_iso : F_cyc ≃ₐ[ℚ] C := IsCyclotomicExtension.algEquiv {q} ℚ F_cyc C
  let φ : F_cyc →ₐ[ℚ] Ω := C.val.comp φ_iso.toAlgHom
  let L : IntermediateField ℚ Ω := E₀.map φ
  let eL : E₀ ≃ₐ[ℚ] L := IntermediateField.equivMap E₀ φ
  have hLC : L ≤ C := by
    rintro x ⟨y, -, rfl⟩
    exact (φ_iso y).2
  have hfinL_fd : FiniteDimensional ℚ L := eL.toLinearEquiv.finiteDimensional
  have hfinL : Module.finrank ℚ L = d := eL.toLinearEquiv.finrank_eq.symm.trans hfinE₀
  have hgalL : IsGalois ℚ L := IsGalois.of_algEquiv eL
  have hcycL : IsCyclic (L ≃ₐ[ℚ] L) := isCyclic_of_surjective eL.autCongr eL.autCongr.surjective
  exact ⟨L, hLC, hfinL_fd, hfinL, hgalL, hcycL⟩

/-- **Ramified primes of nontrivial cyclotomic subfields**: if `L ≤ C` is a subfield of degree
`d ≥ 2` inside a `q`-th cyclotomic extension `C / ℚ` (`q` prime), then `q` is the unique prime
ramified in `L`. -/
theorem ramifiedPrimes_eq_singleton_of_le_isCyclotomicExtension
    {Ω : Type*} [Field Ω] [CharZero Ω] {q d : ℕ} (hq : q.Prime) (hd : 2 ≤ d)
    {C L : IntermediateField ℚ Ω} [IsCyclotomicExtension {q} ℚ C] (hLC : L ≤ C)
    [FiniteDimensional ℚ L] (hfin : Module.finrank ℚ L = d) :
    NumberField.ramifiedPrimes L = {q} := by
  have : NeZero q := ⟨hq.ne_zero⟩
  have hC_fd : FiniteDimensional ℚ C := IsCyclotomicExtension.finiteDimensional {q} ℚ C
  have hle_fin : Module.finrank ℚ L ≤ Module.finrank ℚ C :=
    LinearMap.finrank_le_finrank_of_injective
      (f := (IntermediateField.inclusion hLC).toLinearMap)
      (IntermediateField.inclusion hLC).injective
  have hC_le_tot : Module.finrank ℚ C ≤ q.totient :=
    IsCyclotomicExtension.finrank_le_totient (n := q) ℚ C
  have hq_ge : 3 ≤ q := by
    have h1 : d ≤ q - 1 := by
      calc d = Module.finrank ℚ L := hfin.symm
        _ ≤ Module.finrank ℚ C := hle_fin
        _ ≤ q.totient := hC_le_tot
        _ = q - 1 := Nat.totient_prime hq
    omega
  have hmod4 : q % 4 ≠ 2 := by
    intro h2
    have h2dvd : 2 ∣ q := by omega
    rcases hq.eq_one_or_self_of_dvd 2 h2dvd with h | h <;> omega
  have hC_nf : NumberField C := numberField_of_finiteDimensional C
  have hL_nf : NumberField L := numberField_of_finiteDimensional L
  have hramC : NumberField.ramifiedPrimes C = {q} := by
    rw [IsCyclotomicExtension.Rat.ramifiedPrimes_eq_primeFactors hmod4, hq.primeFactors,
      Finset.coe_singleton]
  have hsub : NumberField.ramifiedPrimes L ⊆ {q} :=
    (ramifiedPrimes_subset_of_le hLC).trans hramC.le
  have hne : (NumberField.ramifiedPrimes L).Nonempty :=
    NumberField.ramifiedPrimes_nonempty_iff.mpr (by rw [hfin]; omega)
  exact Set.eq_singleton_iff_unique_mem.mpr
    ⟨by obtain ⟨p, hp⟩ := hne; rwa [← Set.mem_singleton_iff.mp (hsub hp)],
     fun p hp ↦ Set.mem_singleton_iff.mp (hsub hp)⟩

/-- Given a number field `K` inside `Ω` and a prime `q` unramified in `K` with `q ≡ 1 [MOD d]`
(`d ≥ 2`), there exists a cyclic Galois subfield `L : IntermediateField ℚ Ω` of degree `d` linearly
disjoint from `K` over `ℚ` whose unique ramified prime is `q`. -/
theorem exists_isGalois_isCyclic_finrank_eq_linearDisjoint_of_isUnramified
    {K Ω : Type*} [Field K] [NumberField K] [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
    [Algebra K Ω] {q d : ℕ} (hq : q.Prime) (hd : 2 ≤ d)
    (hqd : q ≡ 1 [MOD d]) (hur : Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span {(q : ℤ)})) :
    ∃ L : IntermediateField ℚ Ω, FiniteDimensional ℚ L ∧ Module.finrank ℚ L = d ∧
      IsGalois ℚ L ∧ IsCyclic (L ≃ₐ[ℚ] L) ∧
      L.LinearDisjoint (IsScalarTower.toAlgHom ℚ K Ω).fieldRange ∧
      NumberField.ramifiedPrimes L = {q} := by
  let C := ratCyclotomicField q Ω
  have : IsCyclotomicExtension {q} ℚ C := isCyclotomicExtension_ratCyclotomicField q hq Ω
  have hdvd : d ∣ q - 1 := (Nat.modEq_iff_dvd' hq.one_lt.le).mp hqd.symm
  obtain ⟨L, hLC, hfd, hfin, hgal, hcyc⟩ :=
    exists_le_isGalois_isCyclic_finrank_eq_of_isCyclotomicExtension hq hdvd C
  have hdisjC := linearDisjoint_of_isCyclotomicExtension_of_isUnramified hq C hur
  have hdisjL : L.LinearDisjoint (IsScalarTower.toAlgHom ℚ K Ω).fieldRange :=
    (hdisjC.symm.of_le_right hLC).symm
  have hramL : NumberField.ramifiedPrimes L = {q} :=
    ramifiedPrimes_eq_singleton_of_le_isCyclotomicExtension hq hd hLC hfin
  exact ⟨L, hfd, hfin, hgal, hcyc, hdisjL, hramL⟩

/-- For any finite-dimensional intermediate field `M : IntermediateField ℚ Ω` and `d ≥ 2`, there
exists an injective sequence of cyclic Galois intermediate fields `L : ℕ → IntermediateField ℚ Ω`
of degree `d` over `ℚ`, all linearly disjoint from `M` and with pairwise distinct ramified primes.
-/
theorem exists_seq_isGalois_linearDisjoint_rat
    (Ω : Type*) [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
    (M : IntermediateField ℚ Ω) [FiniteDimensional ℚ M] {d : ℕ} (hd : 2 ≤ d) :
    ∃ L : ℕ → IntermediateField ℚ Ω, Function.Injective L ∧
      ∀ n, FiniteDimensional ℚ (L n) ∧ Module.finrank ℚ (L n) = d ∧ IsGalois ℚ (L n) ∧
        IsCyclic (L n ≃ₐ[ℚ] L n) ∧ (L n).LinearDisjoint M := by
  have : NumberField M := numberField_of_finiteDimensional M
  have hex : ∀ N : ℕ, ∃ q : ℕ, ∃ L : IntermediateField ℚ Ω,
      q.Prime ∧ N < q ∧ FiniteDimensional ℚ L ∧ Module.finrank ℚ L = d ∧ IsGalois ℚ L ∧
        IsCyclic (L ≃ₐ[ℚ] L) ∧ L.LinearDisjoint M ∧ NumberField.ramifiedPrimes L = {q} := by
    intro N
    obtain ⟨q, hq, hqN, hqmod, -, hurM, -, -⟩ :=
      NumberField.exists_auxiliaryPrime M M d N (by omega)
    let C := ratCyclotomicField q Ω
    have : IsCyclotomicExtension {q} ℚ C := isCyclotomicExtension_ratCyclotomicField q hq Ω
    have hdvd : d ∣ q - 1 := (Nat.modEq_iff_dvd' hq.one_lt.le).mp hqmod.symm
    obtain ⟨L, hLC, hfd, hfin, hgal, hcyc⟩ :=
      exists_le_isGalois_isCyclic_finrank_eq_of_isCyclotomicExtension hq hdvd C
    have hinf :=
      inf_eq_bot_of_isCyclotomicExtension_of_isUnramified_intermediateField hq M C
        (fun P _ _ ↦ hurM P ‹_› ‹_›)
    have : IsGalois ℚ C := IsCyclotomicExtension.isGalois {q} ℚ C
    have : FiniteDimensional ℚ C := IsCyclotomicExtension.finiteDimensional {q} ℚ C
    have hdisjC : C.LinearDisjoint M := IntermediateField.LinearDisjoint.of_inf_eq_bot hinf
    have hdisjL : L.LinearDisjoint M := (hdisjC.symm.of_le_right hLC).symm
    have hramL : NumberField.ramifiedPrimes L = {q} :=
      ramifiedPrimes_eq_singleton_of_le_isCyclotomicExtension hq hd hLC hfin
    exact ⟨q, L, hq, hqN, hfd, hfin, hgal, hcyc, hdisjL, hramL⟩
  choose q L hq hqN hfd hfin hgal hcyc hdisj hram using hex
  let b : ℕ → ℕ := Nat.rec 0 fun _ prev ↦ q prev
  have hb_mono : StrictMono b := strictMono_nat_of_lt_succ fun n ↦ hqN (b n)
  let Lseq : ℕ → IntermediateField ℚ Ω := fun n ↦ L (b n)
  refine ⟨Lseq, ?_, fun n ↦ ⟨hfd _, hfin _, hgal _, hcyc _, hdisj _⟩⟩
  intro m n hmn
  have hram_eq : NumberField.ramifiedPrimes (Lseq m) = NumberField.ramifiedPrimes (Lseq n) :=
    congrArg (fun E : IntermediateField ℚ Ω ↦ NumberField.ramifiedPrimes E) hmn
  dsimp only [Lseq] at hram_eq
  rw [hram (b m), hram (b n)] at hram_eq
  have hq_eq : q (b m) = q (b n) := Set.singleton_eq_singleton_iff.mp hram_eq
  have hsucc : b (m + 1) = b (n + 1) := hq_eq
  exact Nat.succ.inj (hb_mono.injective hsucc)

/-- For a finite-dimensional intermediate field `M / ℚ` inside an algebraically closed field `Ω`
and `d ≥ 2`, there exist infinitely many degree-`d` Galois intermediate fields of `Ω / ℚ` linearly
disjoint from `M`. -/
theorem infinite_isGalois_linearDisjoint_rat
    (Ω : Type*) [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
    (M : IntermediateField ℚ Ω) [FiniteDimensional ℚ M] {d : ℕ} (hd : 2 ≤ d) :
    {L : IntermediateField ℚ Ω | FiniteDimensional ℚ L ∧ Module.finrank ℚ L = d ∧
      IsGalois ℚ L ∧ L.LinearDisjoint M}.Infinite := by
  obtain ⟨L, hL_inj, hL_prop⟩ := exists_seq_isGalois_linearDisjoint_rat Ω M hd
  exact Set.infinite_of_injective_forall_mem hL_inj fun n ↦
    let ⟨h1, h2, h3, _, h5⟩ := hL_prop n
    ⟨h1, h2, h3, h5⟩

/-- For a number field `K` inside an algebraically closed field `Ω` and `d ≥ 2`, there exist
infinitely many degree-`d` Galois intermediate fields of `Ω / ℚ` linearly disjoint from
`(IsScalarTower.toAlgHom ℚ K Ω).fieldRange`. -/
theorem infinite_isGalois_linearDisjoint_fieldRange_rat
    (K Ω : Type*) [Field K] [NumberField K] [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
    [Algebra K Ω] {d : ℕ} (hd : 2 ≤ d) :
    {L : IntermediateField ℚ Ω | FiniteDimensional ℚ L ∧ Module.finrank ℚ L = d ∧
      IsGalois ℚ L ∧ L.LinearDisjoint (IsScalarTower.toAlgHom ℚ K Ω).fieldRange}.Infinite := by
  let M := (IsScalarTower.toAlgHom ℚ K Ω).fieldRange
  have : FiniteDimensional ℚ M :=
    (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom ℚ K Ω)).toLinearEquiv.finiteDimensional
  exact infinite_isGalois_linearDisjoint_rat Ω M hd

end CaseOneRat

section CaseTwoGeneral

/-- Over a number field `F` in `Ω`, restricting scalars to `ℚ` identifies `IntermediateField.adjoin
F (L : Set Ω)` with the compositum of the image of `F` and `L`. -/
theorem adjoin_rat_restrictScalars_eq_sup {F Ω : Type*} [Field F] [NumberField F]
    [Field Ω] [CharZero Ω] [Algebra F Ω] (L : IntermediateField ℚ Ω) :
    (IntermediateField.adjoin F (L : Set Ω)).restrictScalars ℚ =
      (IsScalarTower.toAlgHom ℚ F Ω).fieldRange ⊔ L := by
  let F_range : IntermediateField ℚ Ω := (IsScalarTower.toAlgHom ℚ F Ω).fieldRange
  let E : IntermediateField F Ω := IntermediateField.adjoin F (L : Set Ω)
  apply le_antisymm
  · let M : IntermediateField F Ω :=
      Subfield.toIntermediateField (F_range ⊔ L).toSubfield fun a ↦
        le_sup_left (a := F_range) (b := L) ⟨a, rfl⟩
    have hEM : E ≤ M := IntermediateField.adjoin_le_iff.mpr fun x hx ↦
      le_sup_right (a := F_range) (b := L) hx
    exact fun x hx ↦ hEM hx
  · refine sup_le ?_ ?_
    · rintro x ⟨a, rfl⟩
      exact E.algebraMap_mem a
    · exact fun x hx ↦ IntermediateField.subset_adjoin F (L : Set Ω) hx

private lemma finiteDimensional_adjoin_of_finiteDimensional_rat
    {F Ω : Type*} [Field F] [NumberField F] [Field Ω] [CharZero Ω] [Algebra F Ω]
    (L : IntermediateField ℚ Ω) [FiniteDimensional ℚ L] :
    FiniteDimensional F ↥(IntermediateField.adjoin F (L : Set Ω)) := by
  let F_range : IntermediateField ℚ Ω := (IsScalarTower.toAlgHom ℚ F Ω).fieldRange
  let E : IntermediateField F Ω := IntermediateField.adjoin F (L : Set Ω)
  have hFr : FiniteDimensional ℚ F_range :=
    (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom ℚ F Ω)).toLinearEquiv.finiteDimensional
  have hsup_fd : FiniteDimensional ℚ ↥(F_range ⊔ L) := inferInstance
  have hres : E.restrictScalars ℚ = F_range ⊔ L := adjoin_rat_restrictScalars_eq_sup L
  have hE_rat : FiniteDimensional ℚ ↥(E.restrictScalars ℚ) :=
    (IntermediateField.equivOfEq hres).symm.toLinearEquiv.finiteDimensional
  have : CharZero ↥E := charZero_of_injective_algebraMap (algebraMap F ↥E).injective
  have : IsScalarTower ℚ F ↥E := IsScalarTower.of_algebraMap_eq fun q ↦ by simp [map_ratCast]
  have : Module.Finite ℚ ↥E := hE_rat
  exact Module.Finite.of_restrictScalars_finite ℚ F ↥E

private lemma isGalois_adjoin_of_isGalois_rat
    {F Ω : Type*} [Field F] [NumberField F] [Field Ω] [CharZero Ω] [Algebra F Ω]
    (L : IntermediateField ℚ Ω) [FiniteDimensional ℚ L] [IsGalois ℚ L] :
    IsGalois F ↥(IntermediateField.adjoin F (L : Set Ω)) := by
  let E : IntermediateField F Ω := IntermediateField.adjoin F (L : Set Ω)
  have hfdE : FiniteDimensional F E := finiteDimensional_adjoin_of_finiteDimensional_rat L
  have halgE : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.of_finite F E
  have hsep : Algebra.IsSeparable F E := inferInstance
  have hres : (IsScalarTower.toAlgHom ℚ F Ω).fieldRange ⊔ L = E.restrictScalars ℚ :=
    (adjoin_rat_restrictScalars_eq_sup L).symm
  have hLE : L ≤ E.restrictScalars ℚ := le_sup_right.trans hres.le
  let ι : L →ₐ[ℚ] E :=
    { toFun := fun x ↦ ⟨x.1, hLE x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun r ↦ by
        apply Subtype.ext
        change (L.val (algebraMap ℚ L r)) = (E.val (algebraMap ℚ E r))
        simp [map_ratCast] }
  have : CharZero ↥E := charZero_of_injective_algebraMap (algebraMap F ↥E).injective
  have : IsScalarTower ℚ F ↥E := IsScalarTower.of_algebraMap_eq fun q ↦ by simp [map_ratCast]
  have hS : ∀ z ∈ (L : Set Ω),
      IsIntegral F z ∧ ((minpoly F z).map (algebraMap F E)).Splits := by
    intro z hz
    let y : L := ⟨z, hz⟩
    have hint_rat : IsIntegral ℚ z :=
      IsIntegral.map L.val (Algebra.IsIntegral.isIntegral y)
    refine ⟨hint_rat.tower_top, ?_⟩
    have hsp_L : ((minpoly ℚ z).map (algebraMap ℚ L)).Splits := by
      rw [← minpoly_eq y]
      exact IsGalois.splits ℚ y
    have hsp_E : ((minpoly ℚ z).map (algebraMap ℚ E)).Splits := by
      have hcomp : algebraMap ℚ E = ι.toRingHom.comp (algebraMap ℚ L) := rfl
      rw [hcomp, ← Polynomial.map_map]
      exact hsp_L.map ι.toRingHom
    have hsp_FE : (((minpoly ℚ z).map (algebraMap ℚ F)).map (algebraMap F E)).Splits := by
      rwa [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
    exact Splits.of_dvd hsp_FE (by
      rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
      exact Polynomial.map_monic_ne_zero (minpoly.monic hint_rat))
      (Polynomial.map_dvd (algebraMap F E) (minpoly.dvd_map_of_isScalarTower ℚ F z))
  have hnorm : Normal F E := ⟨fun x ↦ by
    rw [minpoly_eq x]
    exact IntermediateField.splits_of_mem_adjoin F Ω hS x.2⟩
  exact ⟨⟩

private lemma finrank_adjoin_of_linearDisjoint_rat
    {F Ω : Type*} [Field F] [NumberField F] [Field Ω] [CharZero Ω] [Algebra F Ω]
    (L : IntermediateField ℚ Ω) [FiniteDimensional ℚ L]
    (hdisj : L.LinearDisjoint (IsScalarTower.toAlgHom ℚ F Ω).fieldRange) :
    Module.finrank F ↥(IntermediateField.adjoin F (L : Set Ω)) = Module.finrank ℚ L := by
  let F_range : IntermediateField ℚ Ω := (IsScalarTower.toAlgHom ℚ F Ω).fieldRange
  let E : IntermediateField F Ω := IntermediateField.adjoin F (L : Set Ω)
  have : Algebra.IsAlgebraic ℚ L := Algebra.IsAlgebraic.of_finite ℚ L
  have hrel1 : IntermediateField.relfinrank F_range (L ⊔ F_range) = Module.finrank ℚ L :=
    IntermediateField.relfinrank_sup_right_eq_finrank_of_linearDisjoint L F_range hdisj
  have hA : F_range.toSubfield = (⊥ : IntermediateField F Ω).toSubfield := by
    ext x
    change x ∈ F_range ↔ x ∈ (⊥ : IntermediateField F Ω)
    simp [F_range, IntermediateField.mem_bot]
  have hB : (L ⊔ F_range).toSubfield = E.toSubfield := by
    have h1 : (L ⊔ F_range : IntermediateField ℚ Ω) = E.restrictScalars ℚ := by
      rw [sup_comm, adjoin_rat_restrictScalars_eq_sup]
    rw [h1, IntermediateField.restrictScalars_toSubfield]
  have hrel2 : IntermediateField.relfinrank F_range (L ⊔ F_range) =
      IntermediateField.relfinrank (⊥ : IntermediateField F Ω) E :=
    IntermediateField.relfinrank_eq_relfinrank_of_toSubfield_eq hA hB
  rw [← hrel1, hrel2, IntermediateField.relfinrank_bot_left]

private lemma linearDisjoint_adjoin_of_linearDisjoint_rat
    {F Ω : Type*} [Field F] [NumberField F] [Field Ω] [CharZero Ω] [Algebra F Ω]
    (M : IntermediateField F Ω) (L : IntermediateField ℚ Ω)
    (hdisj : (M.restrictScalars ℚ).LinearDisjoint L) :
    (IntermediateField.adjoin F (L : Set Ω)).LinearDisjoint M := by
  let F_range : IntermediateField ℚ Ω := (IsScalarTower.toAlgHom ℚ F Ω).fieldRange
  let E : IntermediateField F Ω := IntermediateField.adjoin F (L : Set Ω)
  have hFM : F_range ≤ M.restrictScalars ℚ := by
    rintro x ⟨a, rfl⟩
    exact M.algebraMap_mem a
  let M' : IntermediateField F_range Ω := IntermediateField.extendScalars hFM
  let E' : IntermediateField F_range Ω :=
    IntermediateField.extendScalars (le_sup_left : F_range ≤ F_range ⊔ L)
  have hdisj' : E'.LinearDisjoint M' :=
    (hdisj.extendScalars_sup_left_of_le hFM).symm
  have hE_eq : E.restrictScalars ℚ = F_range ⊔ L := adjoin_rat_restrictScalars_eq_sup L
  have hM_mem : ∀ x : Ω, x ∈ M ↔ x ∈ M' := fun _ ↦ Iff.rfl
  have hE_mem : ∀ x : Ω, x ∈ E ↔ x ∈ E' := fun x ↦ by
    change x ∈ E.restrictScalars ℚ ↔ x ∈ E'.restrictScalars ℚ
    rw [hE_eq, IntermediateField.extendScalars_restrictScalars]
  let φ : F ≃+* F_range :=
    (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom ℚ F Ω)).toRingEquiv
  let b := Basis.ofVectorSpace F M
  refine IntermediateField.LinearDisjoint.of_basis_right b ?_
  rw [linearIndependent_iff']
  intro s c hc j hj
  let eM : M ≃+* M' :=
    { toFun := fun x ↦ ⟨x.1, (hM_mem x.1).mp x.2⟩
      invFun := fun x ↦ ⟨x.1, (hM_mem x.1).mpr x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  have h_li_M' : LinearIndependent F_range (eM ∘ b) := by
    rw [linearIndependent_iff']
    intro t a ha k hk
    have ha' : ∑ i ∈ t, φ.symm (a i) • b i = 0 := by
      apply eM.injective
      rw [map_sum, map_zero]
      have hterm : ∀ i ∈ t, eM (φ.symm (a i) • b i) = a i • eM (b i) := by
        intro i _
        apply Subtype.ext
        change (φ.symm (a i) • b i : Ω) = (a i • eM (b i) : Ω)
        rw [Algebra.smul_def, Algebra.smul_def]
        have hφ : algebraMap F Ω (φ.symm (a i)) = (a i : Ω) := by
          change (IsScalarTower.toAlgHom ℚ F Ω (φ.symm (a i)) : Ω) = (a i : Ω)
          exact congrArg Subtype.val (φ.apply_symm_apply (a i))
        change algebraMap F Ω (φ.symm (a i)) * (b i : Ω) = (a i : Ω) * (b i : Ω)
        rw [hφ]
      rw [Finset.sum_congr rfl hterm]
      exact ha
    have hzero : φ.symm (a k) = 0 := (linearIndependent_iff'.mp b.linearIndependent) t _ ha' k hk
    exact φ.symm.injective (hzero.trans (map_zero φ.symm).symm)
  have h_li_E' := hdisj'.linearIndependent_right h_li_M'
  rw [linearIndependent_iff'] at h_li_E'
  let c' : _ → E' := fun i ↦ ⟨(c i : Ω), (hE_mem (c i : Ω)).mp (c i).2⟩
  have hc' : ∑ i ∈ s, c' i • ((M'.val ∘ (eM ∘ b)) i) = 0 := by
    simpa [c', eM, Algebra.smul_def] using hc
  have hcj' : c' j = 0 := h_li_E' s c' hc' j hj
  exact Subtype.ext (congrArg (fun x : E' ↦ (x : Ω)) hcj')

/-- Given a number field `F`, an algebraically closed extension `Ω`, a finite-dimensional
intermediate field `M : IntermediateField F Ω`, and an integer `d ≥ 2`, there exist infinitely
many degree-`d` Galois intermediate fields of `Ω / F` linearly disjoint from `M` over `F`. -/
theorem infinite_isGalois_linearDisjoint
    (F Ω : Type*) [Field F] [NumberField F] [Field Ω] [IsAlgClosed Ω] [Algebra F Ω]
    (M : IntermediateField F Ω) [FiniteDimensional F M] {d : ℕ} (hd : 2 ≤ d) :
    {E : IntermediateField F Ω | FiniteDimensional F E ∧ Module.finrank F E = d ∧
      IsGalois F E ∧ E.LinearDisjoint M}.Infinite := by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap F Ω).injective
  let M_rat : IntermediateField ℚ Ω := M.restrictScalars ℚ
  have hM_rat_fd : FiniteDimensional ℚ M_rat := by
    have hM_nf : NumberField ↥M := NumberField.of_module_finite F ↥M
    have h_eq : M_rat.algebra' = DivisionRing.toRatAlgebra :=
      Algebra.algebra_ext _ _ fun q ↦ by simp
    change @Module.Finite ℚ ↥M _ _ M_rat.algebra'.toModule
    rw [h_eq]
    exact hM_nf.to_finiteDimensional
  let F_range : IntermediateField ℚ Ω := (IsScalarTower.toAlgHom ℚ F Ω).fieldRange
  have hFM : F_range ≤ M_rat := fun _ ⟨a, ha⟩ ↦ ha ▸ M.algebraMap_mem a
  have hMr_nf : NumberField M_rat := numberField_of_finiteDimensional M_rat
  have hFr_fd : FiniteDimensional ℚ F_range :=
    (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom ℚ F Ω)).toLinearEquiv.finiteDimensional
  have hex : ∀ N : ℕ, ∃ q : ℕ, ∃ L : IntermediateField ℚ Ω,
      q.Prime ∧ N < q ∧ FiniteDimensional ℚ L ∧ Module.finrank ℚ L = d ∧ IsGalois ℚ L ∧
        M_rat.LinearDisjoint L ∧ NumberField.ramifiedPrimes L = {q} ∧
        q ∉ NumberField.ramifiedPrimes M_rat := by
    intro N
    obtain ⟨q, hq, hqN, hqmod, -, hurM, -, -⟩ :=
      NumberField.exists_auxiliaryPrime M_rat M_rat d N (by omega)
    let C := ratCyclotomicField q Ω
    have : IsCyclotomicExtension {q} ℚ C := isCyclotomicExtension_ratCyclotomicField q hq Ω
    have hdvd : d ∣ q - 1 := (Nat.modEq_iff_dvd' hq.one_lt.le).mp hqmod.symm
    obtain ⟨L, hLC, hfd, hfin, hgal, _⟩ :=
      exists_le_isGalois_isCyclic_finrank_eq_of_isCyclotomicExtension hq hdvd C
    have hinf :=
      inf_eq_bot_of_isCyclotomicExtension_of_isUnramified_intermediateField hq M_rat C
        (fun P _ _ ↦ hurM P ‹_› ‹_›)
    have : IsGalois ℚ C := IsCyclotomicExtension.isGalois {q} ℚ C
    have : FiniteDimensional ℚ C := IsCyclotomicExtension.finiteDimensional {q} ℚ C
    have hdisjC : C.LinearDisjoint M_rat := IntermediateField.LinearDisjoint.of_inf_eq_bot hinf
    have hdisjML : M_rat.LinearDisjoint L := hdisjC.symm.of_le_right hLC
    have hramL : NumberField.ramifiedPrimes L = {q} :=
      ramifiedPrimes_eq_singleton_of_le_isCyclotomicExtension hq hd hLC hfin
    have hnot_ram : q ∉ NumberField.ramifiedPrimes M_rat := fun h ↦
      (NumberField.mem_ramifiedPrimes_iff.mp h).2 hurM
    exact ⟨q, L, hq, hqN, hfd, hfin, hgal, hdisjML, hramL, hnot_ram⟩
  choose q L hq hqN hfd hfin hgal hdisjML hram hnot_ram using hex
  let b : ℕ → ℕ := Nat.rec 0 fun _ prev ↦ q prev
  have hb_mono : StrictMono b := strictMono_nat_of_lt_succ fun n ↦ hqN (b n)
  let Eseq : ℕ → IntermediateField F Ω := fun n ↦ IntermediateField.adjoin F (L (b n) : Set Ω)
  have hE_inj : Function.Injective Eseq := by
    intro m n hmn
    have hres_eq : (Eseq m).restrictScalars ℚ = (Eseq n).restrictScalars ℚ :=
      congrArg (IntermediateField.restrictScalars ℚ) hmn
    dsimp only [Eseq] at hres_eq
    rw [adjoin_rat_restrictScalars_eq_sup, adjoin_rat_restrictScalars_eq_sup] at hres_eq
    have hram_eq :=
      congrArg (fun X : IntermediateField ℚ Ω ↦ NumberField.ramifiedPrimes X) hres_eq
    have : FiniteDimensional ℚ (L (b m)) := hfd (b m)
    have : FiniteDimensional ℚ (L (b n)) := hfd (b n)
    rw [ramifiedPrimes_sup_eq, ramifiedPrimes_sup_eq, hram (b m), hram (b n)] at hram_eq
    have hq_mem : q (b m) ∈ NumberField.ramifiedPrimes F_range ∪ {q (b n)} := by
      rw [← hram_eq]
      exact Or.inr rfl
    rcases hq_mem with hF | hqn
    · exact absurd ((ramifiedPrimes_subset_of_le hFM) hF) (hnot_ram (b m))
    · have hq_eq : q (b m) = q (b n) := Set.mem_singleton_iff.mp hqn
      exact Nat.succ.inj (hb_mono.injective hq_eq)
  refine Set.infinite_of_injective_forall_mem hE_inj fun n ↦ ?_
  have : FiniteDimensional ℚ (L (b n)) := hfd (b n)
  have : IsGalois ℚ (L (b n)) := hgal (b n)
  have hdisj_LF : (L (b n)).LinearDisjoint F_range :=
    ((hdisjML (b n)).of_le_left hFM).symm
  refine ⟨finiteDimensional_adjoin_of_finiteDimensional_rat (L (b n)), ?_,
    isGalois_adjoin_of_isGalois_rat (L (b n)),
    linearDisjoint_adjoin_of_linearDisjoint_rat M (L (b n)) (hdisjML (b n))⟩
  rw [finrank_adjoin_of_linearDisjoint_rat (L (b n)) hdisj_LF, hfin (b n)]

/-- Given a finite extension of number fields `K / F` inside an algebraically closed field `Ω`
and an integer `d ≥ 2`, there exist infinitely many degree-`d` Galois intermediate fields of `Ω / F`
linearly disjoint with `(IsScalarTower.toAlgHom F K Ω).fieldRange` over `F`. -/
theorem infinite_isGalois_linearDisjoint_fieldRange
    (F K Ω : Type*) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra K Ω] [IsScalarTower F K Ω]
    {d : ℕ} (hd : 2 ≤ d) :
    {E : IntermediateField F Ω | FiniteDimensional F E ∧ Module.finrank F E = d ∧
      IsGalois F E ∧ E.LinearDisjoint (IsScalarTower.toAlgHom F K Ω).fieldRange}.Infinite := by
  let M := (IsScalarTower.toAlgHom F K Ω).fieldRange
  have : FiniteDimensional F K := FiniteDimensional.right ℚ F K
  have : FiniteDimensional F M :=
    (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom F K Ω)).toLinearEquiv.finiteDimensional
  exact infinite_isGalois_linearDisjoint F Ω M hd

/-- For any `F`-algebra embedding `φ : K →ₐ[F] Ω` of a number field `K / F` into an algebraically
closed field `Ω` and `d ≥ 2`, there exist infinitely many degree-`d` Galois intermediate fields of
`Ω / F` linearly disjoint with `φ.fieldRange`. -/
theorem infinite_isGalois_linearDisjoint_algHom
    (F K Ω : Type*) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] (φ : K →ₐ[F] Ω) {d : ℕ} (hd : 2 ≤ d) :
    {E : IntermediateField F Ω | FiniteDimensional F E ∧ Module.finrank F E = d ∧
      IsGalois F E ∧ E.LinearDisjoint φ.fieldRange}.Infinite := by
  have : FiniteDimensional F K := FiniteDimensional.right ℚ F K
  have : FiniteDimensional F φ.fieldRange :=
    (AlgEquiv.ofInjectiveField φ).toLinearEquiv.finiteDimensional
  exact infinite_isGalois_linearDisjoint F Ω φ.fieldRange hd

/-- Given a number field `F`, an algebraically closed extension `Ω`, a finite-dimensional
intermediate field `M : IntermediateField F Ω`, and `d ≥ 2`, there exists a degree-`d` Galois
intermediate field `E / F` linearly disjoint from `M`. -/
theorem exists_isGalois_linearDisjoint
    (F Ω : Type*) [Field F] [NumberField F] [Field Ω] [IsAlgClosed Ω] [Algebra F Ω]
    (M : IntermediateField F Ω) [FiniteDimensional F M] {d : ℕ} (hd : 2 ≤ d) :
    ∃ E : IntermediateField F Ω, FiniteDimensional F E ∧ Module.finrank F E = d ∧
      IsGalois F E ∧ E.LinearDisjoint M :=
  (infinite_isGalois_linearDisjoint F Ω M hd).nonempty

/-- Given a finite extension of number fields `K / F` inside an algebraically closed field `Ω`
and `d ≥ 2`, there exists a degree-`d` Galois intermediate field `E / F` linearly disjoint with
`(IsScalarTower.toAlgHom F K Ω).fieldRange`. -/
theorem exists_isGalois_linearDisjoint_fieldRange
    (F K Ω : Type*) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra K Ω] [IsScalarTower F K Ω]
    {d : ℕ} (hd : 2 ≤ d) :
    ∃ E : IntermediateField F Ω, FiniteDimensional F E ∧ Module.finrank F E = d ∧
      IsGalois F E ∧ E.LinearDisjoint (IsScalarTower.toAlgHom F K Ω).fieldRange :=
  (infinite_isGalois_linearDisjoint_fieldRange F K Ω hd).nonempty

/-- Given a number field `F`, an algebraically closed extension `Ω`, a finite-dimensional
intermediate field `M : IntermediateField F Ω`, and `d ≥ 1`, there exists a degree-`d` Galois
intermediate field `E / F` linearly disjoint from `M` (taking `⊥` when `d = 1`). -/
theorem exists_isGalois_linearDisjoint_of_one_le
    (F Ω : Type*) [Field F] [NumberField F] [Field Ω] [IsAlgClosed Ω] [Algebra F Ω]
    (M : IntermediateField F Ω) [FiniteDimensional F M] {d : ℕ} (hd : 1 ≤ d) :
    ∃ E : IntermediateField F Ω, FiniteDimensional F E ∧ Module.finrank F E = d ∧
      IsGalois F E ∧ E.LinearDisjoint M := by
  rcases eq_or_lt_of_le hd with rfl | hd2
  · exact ⟨⊥, inferInstance, IntermediateField.finrank_bot, inferInstance,
      IntermediateField.LinearDisjoint.bot_left F Ω M⟩
  · exact exists_isGalois_linearDisjoint F Ω M hd2

end CaseTwoGeneral

end

end Papers.arxiv_2310_13880
