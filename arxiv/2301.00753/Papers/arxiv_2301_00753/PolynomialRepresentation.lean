module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Dastbasteh, Khalil Shivji, "Polynomial
   representation of additive cyclic codes and new quantum codes", arXiv:2301.00753 (v1),
   https://arxiv.org/abs/2301.00753. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CyclicIdempotent
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Papers.arxiv_2301_00753.SymplecticCodes

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Polynomial Representation and Canonical Generator Decomposition of Additive Cyclic Codes

Formalization of Section 3 (Definition 3.1, Theorem 3.2, Notation 3.3, and Eq. (3.2)) of
Dastbasteh and Shivji (`arXiv:2301.00753v1`):

1. **Polynomial representation of additive cyclic codes**:
   Isomorphism `additiveCyclicOrderIsoSubmodule` identifying `TauCeti.cyclicShift`-invariant
   `ZMod p`-submodules of `Fin n → F` with `(ZMod p)[X]`-submodules of
   `PolyQuot F n := F[X] ⧸ Ideal.span {X ^ n - 1}`.
2. **Primary decomposition over a PID (`primaryDecomposition_of_annihilator`)**:
   Internal direct sum decomposition `M = ⨁ i, {m : M | q i • m = 0}` for a module `M` over a
   principal ideal domain `R` annihilated by `∏ i, q i ≠ 0` with pairwise coprime factors `q i`.
3. **Component decomposition of `F[X] / ⟨X^n - 1⟩`**:
   For `Nat.Coprime n p`, squarefree factorization of `X ^ n - 1` into monic irreducible factors
   `f_i` over `ZMod p` and internal direct sum `⊤ = ⨁ f_i, componentSubmodule p F n f_i` where
   `componentSubmodule p F n f_i = ⟨(X ^ n - 1) / f_i⟩_{F[X]}`.

## Main declarations

* `PolyQuot`, `IsAdditiveCyclicCode`, `fpSpan`, `fpSpan₂`, `fp2Ideal`,
  `additiveCyclicOrderIsoSubmodule`.
* `primaryDecomposition_of_annihilator`.
* `cofactor`, `irredFactors`, `prod_irredFactors`, `pairwise_isCoprime_irredFactors`,
  `componentSubmodule`, `mem_componentSubmodule_iff_dvd`,
  `mem_componentSubmodule_iff_smul_eq_zero`, `isInternal_componentSubmodule`.

## Source correspondence

* `AdditiveCyclicCodes_Dastbasteh-Shivji.tex` (`arXiv:2301.00753v1`):
  Section 3, Definition 3.1, Theorem 3.2,
  Notation 3.3, Eq. (3.2).
-/

public section

open Finset Polynomial Submodule

namespace Papers.arxiv_2301_00753

/-! ### Quotient ring `R[X] / ⟨X^n - 1⟩` and additive cyclic codes -/

section PolyQuotSetup

/-- The cyclic polynomial quotient ring `R[X] ⧸ Ideal.span {X ^ n - 1}`. -/
abbrev PolyQuot (R : Type*) [CommRing R] (n : ℕ) : Type _ :=
  R[X] ⧸ Ideal.span ({X ^ n - 1} : Set R[X])

/-- Canonical quotient projection `R[X] →+* PolyQuot R n`. -/
@[expose] noncomputable def mkPolyQuot {R : Type*} [CommRing R] (n : ℕ) : R[X] →+* PolyQuot R n :=
  Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set R[X]))

@[simp]
theorem mkPolyQuot_apply {R : Type*} [CommRing R] (n : ℕ) (f : R[X]) :
    mkPolyQuot n f = Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set R[X])) f := by rfl

theorem mkPolyQuot_eq_zero_iff {R : Type*} [CommRing R] (n : ℕ) (f : R[X]) :
    mkPolyQuot n f = 0 ↔ (X ^ n - 1 : R[X]) ∣ f := by
  rw [mkPolyQuot_apply, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

theorem mkPolyQuot_eq_iff {R : Type*} [CommRing R] (n : ℕ) (f g : R[X]) :
    mkPolyQuot n f = mkPolyQuot n g ↔ (X ^ n - 1 : R[X]) ∣ (f - g) := by
  rw [← sub_eq_zero, ← map_sub, mkPolyQuot_eq_zero_iff]

/-- Definition 3.1: An additive code `C : Submodule (ZMod p) (Fin n → F)` is an **additive cyclic
code** if it is closed under the right cyclic shift `TauCeti.cyclicShift F n`. -/
def IsAdditiveCyclicCode (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [Algebra (ZMod p) F]
    {n : ℕ} (C : Submodule (ZMod p) (Fin n → F)) : Prop :=
  ∀ v ∈ C, TauCeti.cyclicShift F n v ∈ C

/-- Scalar action of `(ZMod p)[X]` on `PolyQuot F n` via `Polynomial.mapRingHom`. -/
@[expose, instance_reducible]
noncomputable def zmodPolyModulePolyQuot (p : ℕ) [Fact p.Prime] (F : Type*) [Field F]
    [Algebra (ZMod p) F] (n : ℕ) : Module (ZMod p)[X] (PolyQuot F n) :=
  Module.compHom (PolyQuot F n)
    ((mkPolyQuot (R := F) n).comp (Polynomial.mapRingHom (algebraMap (ZMod p) F)))

end PolyQuotSetup

attribute [local instance] zmodPolyModulePolyQuot

section PolyQuotSubmodules

theorem zmodPoly_smul_def {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Algebra (ZMod p) F]
    {n : ℕ} (a : (ZMod p)[X]) (q : PolyQuot F n) :
    a • q = mkPolyQuot n (a.map (algebraMap (ZMod p) F)) * q := by rfl

/-- Notation 3.3(1): `F[X]`-ideal `⟨f⟩_{F[x]}` in `PolyQuot F n` as a `(ZMod p)[X]`-submodule. -/
@[expose] noncomputable def fp2Ideal (p : ℕ) [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] {n : ℕ} (f : PolyQuot F n) :
    Submodule (ZMod p)[X] (PolyQuot F n) where
  carrier := (Ideal.span ({f} : Set (PolyQuot F n)) : Set (PolyQuot F n))
  zero_mem' := (Ideal.span ({f} : Set (PolyQuot F n))).zero_mem
  add_mem' ha hb := (Ideal.span ({f} : Set (PolyQuot F n))).add_mem ha hb
  smul_mem' a {x} hx := by
    rw [Set.mem_ofPred_eq, zmodPoly_smul_def (p := p)]
    exact (Ideal.span ({f} : Set (PolyQuot F n))).mul_mem_left _ hx

/-- Notation 3.3(2): The `(ZMod p)[X]`-submodule `⟨g⟩_{𝔽_p[x]}` generated by `g : PolyQuot F n`. -/
@[expose] noncomputable def fpSpan {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] {n : ℕ} (g : PolyQuot F n) : Submodule (ZMod p)[X] (PolyQuot F n) :=
  Submodule.span (ZMod p)[X] {g}

theorem fpSpan_def {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Algebra (ZMod p) F] {n : ℕ}
    (g : PolyQuot F n) :
    fpSpan (p := p) g = Submodule.span (ZMod p)[X] {g} := by rfl

/-- Two-generator `(ZMod p)[X]`-submodule `⟨g₁, g₂⟩_{𝔽_p[x]}` in `PolyQuot F n`. -/
noncomputable def fpSpan₂ {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Algebra (ZMod p) F] {n : ℕ}
    (g₁ g₂ : PolyQuot F n) : Submodule (ZMod p)[X] (PolyQuot F n) :=
  Submodule.span (ZMod p)[X] {g₁, g₂}

theorem fpSpan₂_eq_sup {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Algebra (ZMod p) F] {n : ℕ}
    (g₁ g₂ : PolyQuot F n) :
    fpSpan₂ (p := p) g₁ g₂ = fpSpan (p := p) g₁ ⊔ fpSpan (p := p) g₂ := by
  rw [fpSpan₂, fpSpan, fpSpan, ← Submodule.span_union, Set.singleton_union]

/-- Under `TauCeti.cyclicQuotLinearEquiv F n`, an additive code `C ≤ (Fin n → F)` is cyclic if
and only if its image in `PolyQuot F n` is closed under multiplication by `mkPolyQuot n X`. -/
theorem isAdditiveCyclicCode_iff_mul_X {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] {n : ℕ} [NeZero n] (C : Submodule (ZMod p) (Fin n → F)) :
    IsAdditiveCyclicCode p C ↔
      ∀ q ∈ C.map ((TauCeti.cyclicQuotLinearEquiv F n).restrictScalars (ZMod p)).toLinearMap,
        mkPolyQuot n (X : F[X]) * q ∈
          C.map ((TauCeti.cyclicQuotLinearEquiv F n).restrictScalars (ZMod p)).toLinearMap := by
  simp only [IsAdditiveCyclicCode, Submodule.mem_map, LinearEquiv.coe_coe,
    LinearEquiv.restrictScalars_apply, TauCeti.cyclicQuotLinearEquiv_apply, mkPolyQuot_apply]
  constructor
  · rintro hC _ ⟨v, hv, rfl⟩
    refine ⟨TauCeti.cyclicShift F n v, hC v hv, ?_⟩
    simpa [TauCeti.cyclicQuotLinearEquiv_apply] using TauCeti.cyclicQuotLinearEquiv_cyclicShift v
  · intro hmul v hv
    obtain ⟨w, hw, hw_eq⟩ := hmul _ ⟨v, hv, rfl⟩
    have hshift := TauCeti.cyclicQuotLinearEquiv_cyclicShift (R := F) (n := n) v
    simp only [TauCeti.cyclicQuotLinearEquiv_apply] at hshift
    have hinj := (TauCeti.cyclicQuotLinearEquiv F n).injective (hw_eq.trans hshift.symm)
    rwa [← hinj]

/-- Every `(ZMod p)[X]`-submodule of `PolyQuot F n` restricts to a `ZMod p`-submodule via
`Polynomial.C : ZMod p →+* (ZMod p)[X]`. -/
@[expose] noncomputable def submoduleToZModSubmodule {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] {n : ℕ} (M : Submodule (ZMod p)[X] (PolyQuot F n)) :
    Submodule (ZMod p) (PolyQuot F n) where
  carrier := (M : Set (PolyQuot F n))
  zero_mem' := M.zero_mem
  add_mem' ha hb := M.add_mem ha hb
  smul_mem' c {x} hx := by
    have hsmul : c • x = (Polynomial.C c : (ZMod p)[X]) • x := by
      rw [zmodPoly_smul_def, Polynomial.map_C, Algebra.smul_def]
      rfl
    rw [hsmul]
    exact M.smul_mem (Polynomial.C c) hx

@[simp]
theorem mem_submoduleToZModSubmodule {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] {n : ℕ} {M : Submodule (ZMod p)[X] (PolyQuot F n)} {x : PolyQuot F n} :
    x ∈ submoduleToZModSubmodule M ↔ x ∈ M :=
  Iff.rfl

/-- Order isomorphism between additive cyclic codes in `Fin n → F` and `(ZMod p)[X]`-submodules
of `PolyQuot F n`. -/
noncomputable def additiveCyclicOrderIsoSubmodule (p : ℕ) [Fact p.Prime] (F : Type*) [Field F]
    [Algebra (ZMod p) F] (n : ℕ) [NeZero n] :
    {C : Submodule (ZMod p) (Fin n → F) // IsAdditiveCyclicCode p C} ≃o
      Submodule (ZMod p)[X] (PolyQuot F n) where
  toFun C :=
    { carrier := (C.1.map
        ((TauCeti.cyclicQuotLinearEquiv F n).restrictScalars (ZMod p)).toLinearMap :
          Set (PolyQuot F n))
      zero_mem' := Submodule.zero_mem _
      add_mem' := fun ha hb ↦ Submodule.add_mem _ ha hb
      smul_mem' := fun a {q} hq ↦ by
        rw [Set.mem_ofPred_eq, zmodPoly_smul_def]
        induction a using Polynomial.induction_on' with
        | add f g ihf ihg =>
          rw [Polynomial.map_add, map_add, add_mul]
          exact Submodule.add_mem _ ihf ihg
        | monomial k c =>
          rw [Polynomial.map_monomial, ← C_mul_X_pow_eq_monomial, map_mul, map_pow,
            mul_assoc]
          have hpow : ∀ m : ℕ, mkPolyQuot n (X : F[X]) ^ m * q ∈
              C.1.map
                ((TauCeti.cyclicQuotLinearEquiv F n).restrictScalars (ZMod p)).toLinearMap := by
            intro m
            induction m with
            | zero => simpa using hq
            | succ m ihm =>
              rw [pow_succ', mul_assoc]
              exact (isAdditiveCyclicCode_iff_mul_X C.1).mp C.2 _ ihm
          have hc : mkPolyQuot n (Polynomial.C (algebraMap (ZMod p) F c)) *
              (mkPolyQuot n (X : F[X]) ^ k * q) =
              c • (mkPolyQuot n (X : F[X]) ^ k * q) := by
            rw [Algebra.smul_def]
            rfl
          rw [hc]
          exact Submodule.smul_mem _ c (hpow k) }
  invFun M :=
    ⟨(submoduleToZModSubmodule M).comap
      ((TauCeti.cyclicQuotLinearEquiv F n).restrictScalars (ZMod p)).toLinearMap, by
      intro v hv
      change TauCeti.cyclicQuotLinearEquiv F n (TauCeti.cyclicShift F n v) ∈ M
      rw [TauCeti.cyclicQuotLinearEquiv_cyclicShift]
      have hX : Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set F[X])) (X : F[X]) *
          TauCeti.cyclicQuotLinearEquiv F n v =
          (Polynomial.X : (ZMod p)[X]) • TauCeti.cyclicQuotLinearEquiv F n v := by
        rw [zmodPoly_smul_def, Polynomial.map_X, mkPolyQuot_apply]
      rw [hX]
      exact M.smul_mem Polynomial.X hv⟩
  left_inv C := by
    ext v
    simp only [Submodule.mem_comap, LinearEquiv.coe_coe, LinearEquiv.restrictScalars_apply,
      submoduleToZModSubmodule, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk]
    exact ⟨fun ⟨w, hw, hvw⟩ ↦ (TauCeti.cyclicQuotLinearEquiv F n).injective hvw ▸ hw,
      fun hv ↦ ⟨v, hv, rfl⟩⟩
  right_inv M := by
    ext q
    obtain ⟨v, rfl⟩ := (TauCeti.cyclicQuotLinearEquiv F n).surjective q
    simp only [submoduleToZModSubmodule, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk]
    exact ⟨fun ⟨w, hw, hvw⟩ ↦ (TauCeti.cyclicQuotLinearEquiv F n).injective hvw ▸ hw,
      fun hq ↦ ⟨v, hq, rfl⟩⟩
  map_rel_iff' {C D} := by
    constructor
    · intro h v hv
      have hmem : ((TauCeti.cyclicQuotLinearEquiv F n).restrictScalars (ZMod p)).toLinearMap v ∈
          C.1.map ((TauCeti.cyclicQuotLinearEquiv F n).restrictScalars (ZMod p)).toLinearMap :=
        Submodule.mem_map_of_mem hv
      obtain ⟨w, hw, hvw⟩ := h hmem
      rwa [← (TauCeti.cyclicQuotLinearEquiv F n).injective hvw]
    · rintro h _ ⟨v, hv, rfl⟩
      exact ⟨v, h hv, rfl⟩

end PolyQuotSubmodules

/-! ### Theorem 3.2: Primary decomposition of torsion modules over a PID -/

section PrimaryDecomposition

/-- **Theorem 3.2 (Dummit & Foote, Ch. 12, Theorem 7)**:
Let `R` be a principal ideal domain and `M` an `R`-module annihilated by `a = ∏ i ∈ s, q i ≠ 0`,
where the factors `q i` are pairwise coprime (`s.Pairwise (Function.onFun IsCoprime q)`).
Then `M` decomposes as the internal direct sum `⨁ i ∈ s, {m : M | q i • m = 0}`. -/
theorem primaryDecomposition_of_annihilator {R M ι : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [DecidableEq ι]
    (s : Finset ι) (q : ι → R) (hcop : (s : Set ι).Pairwise (Function.onFun IsCoprime q))
    (hann : ∀ m : M, (∏ i ∈ s, q i) • m = 0) :
    DirectSum.IsInternal (fun i : s ↦
      ({ carrier := {m : M | q i • m = 0}
         zero_mem' := smul_zero (q i)
         add_mem' := fun ha hb ↦ by rw [Set.mem_ofPred_eq, smul_add, ha, hb, add_zero]
         smul_mem' := fun r {m} hm ↦ by
           rw [Set.mem_ofPred_eq, smul_comm, hm, smul_zero] } : Submodule R M)) := by
  let N : s → Submodule R M := fun i ↦
    { carrier := {m : M | q i • m = 0}
      zero_mem' := smul_zero (q i)
      add_mem' := fun ha hb ↦ by rw [Set.mem_ofPred_eq, smul_add, ha, hb, add_zero]
      smul_mem' := fun r {m} hm ↦ by
        rw [Set.mem_ofPred_eq, smul_comm, hm, smul_zero] }
  change DirectSum.IsInternal N
  -- For each `i ∈ s`, `q i` is coprime to `∏ j ∈ s.erase i, q j`
  have hex_bezout : ∀ i ∈ s, ∃ u v : R, u * q i + v * (∏ j ∈ s.erase i, q j) = 1 := by
    intro i hi
    have hcop_i : IsCoprime (q i) (∏ j ∈ s.erase i, q j) :=
      IsCoprime.prod_right fun j hj ↦
        hcop hi (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm
    exact hcop_i
  choose u v huv using hex_bezout
  let e : ∀ i ∈ s, R := fun i hi ↦ v i hi * ∏ j ∈ s.erase i, q j
  have hdvd_sum : (∏ k ∈ s, q k) ∣ (1 - ∑ i ∈ s.attach, e i.1 i.2) := by
    have hpairwise_dvd : ∀ k ∈ s, q k ∣ (1 - ∑ i ∈ s.attach, e i.1 i.2) := by
      intro k hk
      have hsplit : ∑ i ∈ s.attach, e i.1 i.2 =
          e k hk + ∑ i ∈ s.attach.erase ⟨k, hk⟩, e i.1 i.2 :=
        (Finset.add_sum_erase s.attach (fun i ↦ e i.1 i.2) (Finset.mem_attach s ⟨k, hk⟩)).symm
      rw [hsplit, ← sub_sub]
      refine dvd_sub ?_ (Finset.dvd_sum fun i hi ↦ ?_)
      · have h1ek : 1 - e k hk = u k hk * q k := by
          dsimp only [e]
          exact sub_eq_of_eq_add (huv k hk).symm
        rw [h1ek]
        exact dvd_mul_left (q k) (u k hk)
      · have hne : i.1 ≠ k := fun h ↦ Finset.ne_of_mem_erase hi (Subtype.ext h)
        dsimp only [e]
        exact dvd_mul_of_dvd_right
          (Finset.dvd_prod_of_mem q (Finset.mem_erase.mpr ⟨hne.symm, hk⟩)) _
    exact Finset.prod_dvd_of_coprime hcop hpairwise_dvd
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨?_, ?_⟩
  · rw [iSupIndep_def]
    intro i
    rw [disjoint_iff]
    ext m
    simp only [Submodule.mem_inf, Submodule.mem_bot]
    refine ⟨fun ⟨hmN, hmSup⟩ ↦ ?_, fun hm ↦ by subst hm; exact ⟨zero_mem _, zero_mem _⟩⟩
    have hqi : q i.1 • m = 0 := hmN
    have hprod_erase : (∏ j ∈ s.erase i.1, q j) • m = 0 := by
      have hsub : (⨆ (j : s) (_ : j ≠ i), N j) ≤
          { carrier := {x : M | (∏ j ∈ s.erase i.1, q j) • x = 0}
            zero_mem' := smul_zero _
            add_mem' := fun ha hb ↦ by rw [Set.mem_ofPred_eq, smul_add, ha, hb, add_zero]
            smul_mem' := fun r {x} hx ↦ by
              rw [Set.mem_ofPred_eq, smul_comm, hx, smul_zero] } := by
        refine iSup₂_le fun j hji x hx ↦ ?_
        have hjne : j.1 ≠ i.1 := fun h ↦ hji (Subtype.ext h)
        have hdvd : q j.1 ∣ ∏ k ∈ s.erase i.1, q k :=
          Finset.dvd_prod_of_mem q (Finset.mem_erase.mpr ⟨hjne, j.2⟩)
        rcases hdvd with ⟨c, hc⟩
        change (∏ k ∈ s.erase i.1, q k) • x = 0
        rw [hc, mul_comm, mul_smul, (hx : q j.1 • x = 0), smul_zero]
      exact hsub hmSup
    have h1 := huv i.1 i.2
    calc
      m = (1 : R) • m := (one_smul R m).symm
      _ = (u i.1 i.2 * q i.1 + v i.1 i.2 * ∏ j ∈ s.erase i.1, q j) • m := by rw [h1]
      _ = u i.1 i.2 • (q i.1 • m) + v i.1 i.2 • ((∏ j ∈ s.erase i.1, q j) • m) := by
          rw [add_smul, mul_smul, mul_smul]
      _ = 0 := by rw [hqi, hprod_erase, smul_zero, smul_zero, add_zero]
  · rw [eq_top_iff]
    intro m _
    rcases hdvd_sum with ⟨c, hc⟩
    have hm_eq : m = ∑ i ∈ s.attach, e i.1 i.2 • m := by
      have hzero : (1 - ∑ i ∈ s.attach, e i.1 i.2) • m = 0 := by
        rw [hc, mul_comm, mul_smul, hann m, smul_zero]
      rw [sub_smul, one_smul, sub_eq_zero, Finset.sum_smul] at hzero
      exact hzero
    rw [hm_eq]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.mem_iSup_of_mem i ?_
    change q i.1 • (e i.1 i.2 • m) = 0
    rw [← mul_smul]
    have hdvd_i : (∏ k ∈ s, q k) ∣ (q i.1 * e i.1 i.2) := by
      dsimp only [e]
      rw [← mul_assoc, mul_comm (q i.1) (v i.1 i.2), mul_assoc,
        Finset.mul_prod_erase s q i.2]
      exact dvd_mul_left _ _
    rcases hdvd_i with ⟨d, hd⟩
    rw [hd, mul_comm, mul_smul, hann m, smul_zero]

end PrimaryDecomposition

/-! ### Component decomposition `F[X] / ⟨X^n - 1⟩ = ⨁ N_i` -/

section ComponentDecomposition

/-- Cofactor `(X ^ n - 1) / f` in `(ZMod p)[X]`. -/
@[expose] noncomputable def cofactor {p : ℕ} [Fact p.Prime] (n : ℕ) (f : (ZMod p)[X]) :
    (ZMod p)[X] :=
  (X ^ n - 1) / f

/-- The finite set of monic irreducible factors of `X ^ n - 1` over `ZMod p`. -/
@[expose] noncomputable def irredFactors (p n : ℕ) [Fact p.Prime] : Finset (ZMod p)[X] :=
  (UniqueFactorizationMonoid.normalizedFactors (X ^ n - 1 : (ZMod p)[X])).toFinset

theorem irredFactors_def (p n : ℕ) [Fact p.Prime] :
    irredFactors p n =
      (UniqueFactorizationMonoid.normalizedFactors (X ^ n - 1 : (ZMod p)[X])).toFinset := by rfl

theorem irreducible_of_mem_irredFactors {p n : ℕ} [Fact p.Prime] {f : (ZMod p)[X]}
    (hf : f ∈ irredFactors p n) : Irreducible f :=
  UniqueFactorizationMonoid.irreducible_of_normalized_factor f (Multiset.mem_toFinset.mp hf)

theorem monic_of_mem_irredFactors {p n : ℕ} [Fact p.Prime] {f : (ZMod p)[X]}
    (hf : f ∈ irredFactors p n) : f.Monic := by
  have hnorm : normalize f = f :=
    UniqueFactorizationMonoid.normalize_normalized_factor f (Multiset.mem_toFinset.mp hf)
  rw [← hnorm]
  exact Polynomial.monic_normalize (irreducible_of_mem_irredFactors hf).ne_zero

theorem natDegree_pos_of_mem_irredFactors {p n : ℕ} [Fact p.Prime] {f : (ZMod p)[X]}
    (hf : f ∈ irredFactors p n) : 0 < f.natDegree :=
  (irreducible_of_mem_irredFactors hf).natDegree_pos

theorem separable_X_pow_sub_one_zmod {p n : ℕ} [Fact p.Prime] (hcop : Nat.Coprime n p) :
    Separable (X ^ n - 1 : (ZMod p)[X]) := by
  have hn_ne : (n : ZMod p) ≠ 0 := by
    intro h
    rw [ZMod.natCast_eq_zero_iff] at h
    have hdvd : p ∣ Nat.gcd n p := Nat.dvd_gcd h (dvd_refl p)
    rw [hcop.gcd_eq_one] at hdvd
    exact Nat.Prime.not_dvd_one Fact.out hdvd
  simpa using Polynomial.separable_X_pow_sub_C (1 : ZMod p) hn_ne one_ne_zero

theorem prod_irredFactors {p n : ℕ} [Fact p.Prime] (hcop : Nat.Coprime n p) :
    ∏ f ∈ irredFactors p n, f = X ^ n - 1 := by
  have hsep := separable_X_pow_sub_one_zmod hcop
  have hsq : Squarefree (X ^ n - 1 : (ZMod p)[X]) := hsep.squarefree
  have hn0 : n ≠ 0 := fun h ↦ by
    subst h
    rw [Nat.coprime_zero_left] at hcop
    exact Nat.Prime.ne_one Fact.out hcop
  have hmonic : (X ^ n - 1 : (ZMod p)[X]).Monic := Polynomial.monic_X_pow_sub_C 1 hn0
  let m := UniqueFactorizationMonoid.normalizedFactors (X ^ n - 1 : (ZMod p)[X])
  have hm_prod : m.prod = X ^ n - 1 := by
    have hassoc : Associated m.prod (X ^ n - 1) :=
      UniqueFactorizationMonoid.prod_normalizedFactors hmonic.ne_zero
    have hm_monic : m.prod.Monic := by
      simpa using Polynomial.monic_multiset_prod_of_monic m id fun f hf ↦ by
        have hnorm : normalize f = f :=
          UniqueFactorizationMonoid.normalize_normalized_factor f hf
        rw [← hnorm]
        exact Polynomial.monic_normalize
          (UniqueFactorizationMonoid.irreducible_of_normalized_factor f hf).ne_zero
    exact Polynomial.eq_of_monic_of_associated hm_monic hmonic hassoc
  have hm_nodup : m.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro f
    by_contra hgt
    have h2 : 2 ≤ m.count f := by omega
    have hle : Multiset.replicate 2 f ≤ m := Multiset.le_count_iff_replicate_le.mp h2
    have hdvd : f * f ∣ X ^ n - 1 := by
      rw [← hm_prod]
      simpa using Multiset.prod_dvd_prod_of_le hle
    have hcnt_pos : 0 < m.count f := by omega
    exact (UniqueFactorizationMonoid.irreducible_of_normalized_factor f
      (Multiset.count_pos.mp hcnt_pos)).not_isUnit (hsq f hdvd)
  have hfin : irredFactors p n = ⟨m, hm_nodup⟩ := by
    apply Finset.ext
    intro f
    rw [irredFactors, Multiset.mem_toFinset]
    rfl
  rw [hfin, Finset.prod_mk, Multiset.map_id']
  exact hm_prod

theorem dvd_X_pow_sub_one_of_mem_irredFactors {p n : ℕ} [Fact p.Prime]
    (hcop : Nat.Coprime n p) {f : (ZMod p)[X]} (hf : f ∈ irredFactors p n) :
    f ∣ (X ^ n - 1 : (ZMod p)[X]) := by
  rw [← prod_irredFactors hcop]
  exact Finset.dvd_prod_of_mem _ hf

theorem mul_cofactor_eq {p n : ℕ} [Fact p.Prime] (hcop : Nat.Coprime n p)
    {f : (ZMod p)[X]} (hf : f ∈ irredFactors p n) :
    f * cofactor n f = X ^ n - 1 :=
  EuclideanDomain.mul_div_cancel' (monic_of_mem_irredFactors hf).ne_zero
    (dvd_X_pow_sub_one_of_mem_irredFactors hcop hf)

theorem pairwise_isCoprime_irredFactors {p n : ℕ} [Fact p.Prime] :
    (irredFactors p n : Set (ZMod p)[X]).Pairwise IsCoprime := by
  intro f₁ hf₁ f₂ hf₂ hne
  have hirr₁ := irreducible_of_mem_irredFactors hf₁
  have hirr₂ := irreducible_of_mem_irredFactors hf₂
  have hm₁ := monic_of_mem_irredFactors hf₁
  have hm₂ := monic_of_mem_irredFactors hf₂
  rw [hirr₁.coprime_iff_not_dvd]
  intro hdvd
  have hassoc : Associated f₁ f₂ := hirr₁.associated_of_dvd hirr₂ hdvd
  exact hne (Polynomial.eq_of_monic_of_associated hm₁ hm₂ hassoc)

/-- The `i`-th component submodule `N_i = ⟨(X^n - 1) / f_i(X)⟩_{𝔽_{p^2}[X]}` inside `PolyQuot F n`
viewed as a `(ZMod p)[X]`-submodule. -/
@[expose] noncomputable def componentSubmodule (p : ℕ) [Fact p.Prime] (F : Type*) [Field F]
    [Algebra (ZMod p) F] (n : ℕ) (f : (ZMod p)[X]) : Submodule (ZMod p)[X] (PolyQuot F n) :=
  fp2Ideal p (mkPolyQuot n ((cofactor n f).map (algebraMap (ZMod p) F)))

theorem mem_componentSubmodule_iff_dvd {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] {n : ℕ} {f : (ZMod p)[X]}
    (hf : f ∣ (X ^ n - 1 : (ZMod p)[X])) (Q : F[X]) :
    mkPolyQuot n Q ∈ componentSubmodule p F n f ↔
      (cofactor n f).map (algebraMap (ZMod p) F) ∣ Q := by
  change mkPolyQuot n Q ∈ Ideal.span {mkPolyQuot n ((cofactor n f).map (algebraMap (ZMod p) F))} ↔ _
  rw [Ideal.mem_span_singleton, mkPolyQuot_apply]
  constructor
  · rintro ⟨R, hR⟩
    obtain ⟨U, hU⟩ := Ideal.Quotient.mk_surjective R
    subst hU
    rw [mkPolyQuot_apply, ← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton] at hR
    rcases hR with ⟨V, hV⟩
    have hV' : Q = (cofactor n f).map (algebraMap (ZMod p) F) * U + (X ^ n - 1) * V := by
      linear_combination hV
    rw [hV']
    refine dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left ?_ V)
    have hdvd_base : cofactor n f ∣ (X ^ n - 1 : (ZMod p)[X]) :=
      EuclideanDomain.div_dvd_of_dvd hf
    simpa using Polynomial.map_dvd (algebraMap (ZMod p) F) hdvd_base
  · rintro ⟨U, rfl⟩
    exact ⟨mkPolyQuot n U, rfl⟩

theorem mem_componentSubmodule_iff_smul_eq_zero {p n : ℕ} [Fact p.Prime]
    (hcop : Nat.Coprime n p) {F : Type*} [Field F] [Algebra (ZMod p) F]
    {f : (ZMod p)[X]} (hf : f ∈ irredFactors p n) (x : PolyQuot F n) :
    x ∈ componentSubmodule p F n f ↔ f • x = 0 := by
  obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hdvd_xn : f ∣ (X ^ n - 1 : (ZMod p)[X]) := dvd_X_pow_sub_one_of_mem_irredFactors hcop hf
  have hmul : f * cofactor n f = X ^ n - 1 := mul_cofactor_eq hcop hf
  change mkPolyQuot n Q ∈ componentSubmodule p F n f ↔ f • mkPolyQuot n Q = 0
  rw [mem_componentSubmodule_iff_dvd hdvd_xn, zmodPoly_smul_def, mkPolyQuot_apply,
    mkPolyQuot_apply, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  have hmap_mul : (f * cofactor n f).map (algebraMap (ZMod p) F) = (X ^ n - 1 : F[X]) := by
    rw [hmul]; simp
  rw [← hmap_mul, Polynomial.map_mul]
  have hf_ne : f.map (algebraMap (ZMod p) F) ≠ 0 :=
    (Polynomial.Monic.map (algebraMap (ZMod p) F) (monic_of_mem_irredFactors hf)).ne_zero
  exact (mul_dvd_mul_iff_left hf_ne).symm

/-- **Eq. (3.2)**: For `gcd(n, p) = 1`, the ambient polynomial quotient
ring `𝔽_{p^2}[X] / ⟨X^n - 1⟩` decomposes as the internal direct sum of the component
submodules `N_i = ⟨(X^n - 1) / f_i(X)⟩` over all monic irreducible factors `f_i` of `X^n - 1`. -/
theorem isInternal_componentSubmodule {p n : ℕ} [Fact p.Prime] (hcop : Nat.Coprime n p)
    (F : Type*) [Field F] [Algebra (ZMod p) F] :
    DirectSum.IsInternal (fun f : irredFactors p n ↦ componentSubmodule p F n f.1) := by
  have heq : (fun f : irredFactors p n ↦ componentSubmodule p F n f.1) =
      (fun f : irredFactors p n ↦
        ({ carrier := {x : PolyQuot F n | f.1 • x = 0}
           zero_mem' := smul_zero f.1
           add_mem' := fun ha hb ↦ by rw [Set.mem_ofPred_eq, smul_add, ha, hb, add_zero]
           smul_mem' := fun r {x} hx ↦ by
             rw [Set.mem_ofPred_eq, smul_comm, hx, smul_zero] } :
          Submodule (ZMod p)[X] (PolyQuot F n))) := by
    ext f x
    exact mem_componentSubmodule_iff_smul_eq_zero hcop f.2 x
  rw [heq]
  refine primaryDecomposition_of_annihilator (irredFactors p n) id
    pairwise_isCoprime_irredFactors fun x ↦ ?_
  have hprod : (∏ f ∈ irredFactors p n, id f) = X ^ n - 1 := by
    simpa using prod_irredFactors hcop
  rw [hprod]
  obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective x
  change Ideal.Quotient.mk _ (((X ^ n - 1 : (ZMod p)[X]).map (algebraMap (ZMod p) F)) * Q) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  have hmap : (X ^ n - 1 : (ZMod p)[X]).map (algebraMap (ZMod p) F) = X ^ n - 1 := by simp
  rw [hmap]
  exact dvd_mul_right _ Q

end ComponentDecomposition

end Papers.arxiv_2301_00753

