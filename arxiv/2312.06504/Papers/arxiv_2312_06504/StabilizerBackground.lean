module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Dastbasteh, Josu Etxezarreta Martinez,
   Andrew Nemec, Antonio deMarti iOlius, Pedro Crespo Bofill, "An infinite class of quantum
   codes derived from duadic constacyclic codes", arXiv:2312.06504 (v1),
   https://arxiv.org/abs/2312.06504. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_06504.ConstacyclicDuality
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

import Mathlib.Tactic.Ring

/-!
# Binary Quantum Stabilizer Codes from Hermitian Dual-Containing Quaternary Codes

This module formalizes the trace-symplectic correspondence and the CRSS stabilizer construction
from Section 2.3 of `arXiv:2312.06504v1`:

* The `𝔽₂`-linear isomorphism `gf4ToSymplectic` identifying `𝔽₄ⁿ` with the binary symplectic
  phase space `(Fin n → ZMod 2) × (Fin n → ZMod 2)`, matching `hermitianDual` with
  `TauCeti.symplecticDual` and Hamming weight with `TauCeti.symplecticWeight`.
* **Theorem `\ref{linear quantum definition}`** (`crssStabilizerCode`): any `𝔽₄`-linear
  Hermitian dual-containing `[n, k, d]₄` code `C` yields an `[[n, 2k - n, d']]₂` binary quantum
  stabilizer code with `d' = d(C \ C^{⊥_h})` when `C^{⊥_h} < C` and `d' = d(C)` when
  `C^{⊥_h} = C`.

## Main declarations

* `Papers.arxiv_2312_06504.traceGF4`, `gf4ToSymplectic`, `symplecticForm_gf4ToSymplectic`,
  `symplecticWeight_gf4ToSymplectic`, `finrank_zmodTwo_of_gf4`,
  `symplecticDual_map_gf4ToSymplectic`.
* `Papers.arxiv_2312_06504.crssStabilizerCode`, `logicalDim_crssStabilizerCode`,
  `minDist_crssStabilizerCode_of_ne`, `minDist_crssStabilizerCode_of_eq`,
  `isDegenerate_crssStabilizerCode_iff`.

## Source correspondence

* Section 2.3: CRSS construction from quaternary linear
  codes with `C^{⊥_h} ⊆ C`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2312_06504

open Polynomial TauCeti

/-! ### Trace-symplectic identification `𝔽₄ⁿ ≃ₗ[𝔽₂] 𝔽₂ⁿ × 𝔽₂ⁿ` -/

/-- Absolute trace `Tr_{𝔽₄/𝔽₂}(x) = x + x²` evaluated in `ZMod 2`. -/
noncomputable def traceGF4 (x : GF4) : ZMod 2 :=
  let hcard : Nat.card GF4 = 4 := GaloisField.card 2 2 (by decide)
  let p := (TauCeti.zmodTwoProdAddEquiv hcard omega_sq_add_omega_add_one).symm x
  p.2

/-- Coordinatewise `𝔽₂`-linear isomorphism identifying `Fin n → GF4` with the binary symplectic
phase space `(Fin n → ZMod 2) × (Fin n → ZMod 2)` via `x = a + b ω ↦ (a, b)`. -/
noncomputable def gf4ToSymplectic (n : ℕ) :
    (Fin n → GF4) ≃ₗ[ZMod 2] ((Fin n → ZMod 2) × (Fin n → ZMod 2)) :=
  let hcard : Nat.card GF4 = 4 := GaloisField.card 2 2 (by decide)
  let e := (TauCeti.zmodTwoProdAddEquiv hcard omega_sq_add_omega_add_one).symm
  { toFun := fun x ↦ (fun i ↦ (e (x i)).1, fun i ↦ (e (x i)).2)
    invFun := fun u i ↦ e.symm (u.1 i, u.2 i)
    left_inv := fun x ↦ by ext i; exact e.symm_apply_apply (x i)
    right_inv := fun u ↦ by
      ext i
      · exact congrArg Prod.fst (e.apply_symm_apply (u.1 i, u.2 i))
      · exact congrArg Prod.snd (e.apply_symm_apply (u.1 i, u.2 i))
    map_add' := fun x y ↦ by
      ext i
      · exact congrArg Prod.fst (e.map_add (x i) (y i))
      · exact congrArg Prod.snd (e.map_add (x i) (y i))
    map_smul' := fun r x ↦ by
      have hr : ∀ r : ZMod 2, r = 0 ∨ r = 1 := by decide
      rcases hr r with rfl | rfl
      · ext i <;> simp [e.map_zero]
      · simp }

private lemma scalar_symplectic_eq_traceGF4 (x y : GF4) :
    let hcard : Nat.card GF4 = 4 := GaloisField.card 2 2 (by decide)
    let e := (TauCeti.zmodTwoProdAddEquiv hcard omega_sq_add_omega_add_one).symm
    (e x).1 * (e y).2 - (e x).2 * (e y).1 = traceGF4 (x * y ^ 2) := by
  dsimp only [traceGF4]
  have hcard : Nat.card GF4 = 4 := GaloisField.card 2 2 (by decide)
  set e := (TauCeti.zmodTwoProdAddEquiv hcard omega_sq_add_omega_add_one).symm
  have he0 : e 0 = (0, 0) := e.map_zero
  have he1 : e 1 = (1, 0) := TauCeti.zmodTwoProdAddEquiv_symm_one hcard omega_sq_add_omega_add_one
  have hew : e omega = (0, 1) :=
    TauCeti.zmodTwoProdAddEquiv_symm_root hcard omega_sq_add_omega_add_one
  have hew2 : e (omega ^ 2) = (1, 1) :=
    (AddEquiv.symm_apply_eq _).mpr
      (TauCeti.zmodTwoProdAddEquiv_apply_one_one hcard omega_sq_add_omega_add_one).symm
  have hw_ww2 : omega * omega ^ 2 = 1 := by
    calc omega * omega ^ 2 = omega ^ 3 := by ring
      _ = 1 := omega_pow_three
  have hw2_w : omega ^ 2 * omega = 1 := by
    calc omega ^ 2 * omega = omega ^ 3 := by ring
      _ = 1 := omega_pow_three
  have hw_w : omega * omega = omega ^ 2 := (sq omega).symm
  have hw4 : omega ^ 2 * omega ^ 2 = omega := by
    calc omega ^ 2 * omega ^ 2 = omega ^ 3 * omega := by ring
      _ = 1 * omega := by rw [omega_pow_three]
      _ = omega := one_mul omega
  have hw2_sq : (omega ^ 2) ^ 2 = omega := by rw [sq, hw4]
  rcases gf4_eq_cases x with rfl | rfl | rfl | rfl <;>
    rcases gf4_eq_cases y with rfl | rfl | rfl | rfl <;>
    simp only [zero_mul, mul_zero, one_mul, mul_one, zero_pow (by decide : 2 ≠ 0), one_pow,
      hw2_sq, hw_ww2, hw2_w, hw_w, hw4, he0, he1, hew, hew2] <;>
    decide

private lemma traceGF4_add (x y : GF4) : traceGF4 (x + y) = traceGF4 x + traceGF4 y := by
  dsimp only [traceGF4]
  have hcard : Nat.card GF4 = 4 := GaloisField.card 2 2 (by decide)
  exact congrArg Prod.snd
    ((TauCeti.zmodTwoProdAddEquiv hcard omega_sq_add_omega_add_one).symm.map_add x y)

private lemma traceGF4_sum {ι : Type*} (S : Finset ι) (f : ι → GF4) :
    traceGF4 (∑ i ∈ S, f i) = ∑ i ∈ S, traceGF4 (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    dsimp only [traceGF4]
    have hcard : Nat.card GF4 = 4 := GaloisField.card 2 2 (by decide)
    simp [(TauCeti.zmodTwoProdAddEquiv hcard omega_sq_add_omega_add_one).symm.map_zero]
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, traceGF4_add, ih]

/-- The binary symplectic form on `gf4ToSymplectic n x` and `gf4ToSymplectic n y` equals the
`𝔽₄/𝔽₂` trace of the Hermitian inner product `hermitianInner x y`. -/
theorem symplecticForm_gf4ToSymplectic {n : ℕ} (x y : Fin n → GF4) :
    TauCeti.symplecticForm (gf4ToSymplectic n x) (gf4ToSymplectic n y) =
      traceGF4 (hermitianInner x y) := by
  rw [TauCeti.symplecticForm_apply, dotProduct, dotProduct, hermitianInner_def, traceGF4_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact scalar_symplectic_eq_traceGF4 (x i) (y i)

/-- The symplectic weight of `gf4ToSymplectic n x` equals the Hamming weight of `x`. -/
@[simp]
theorem symplecticWeight_gf4ToSymplectic {n : ℕ} (x : Fin n → GF4) :
    TauCeti.symplecticWeight (gf4ToSymplectic n x) =
      (let _ := Classical.decEq GF4; hammingNorm x) := by
  classical
  dsimp only
  rw [TauCeti.symplecticWeight_def, hammingNorm, hammingNorm]
  congr 1
  ext i
  dsimp only [gf4ToSymplectic, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Prod.mk_eq_zero, not_and_or]
  have hcard : Nat.card GF4 = 4 := GaloisField.card 2 2 (by decide)
  set e := (TauCeti.zmodTwoProdAddEquiv hcard omega_sq_add_omega_add_one).symm
  constructor
  · intro h hx
    rw [hx, e.map_zero] at h
    rcases h with h1 | h2
    · exact h1 rfl
    · exact h2 rfl
  · intro hx
    by_contra h
    push Not at h
    have he0 : e (x i) = 0 := Prod.ext h.1 h.2
    exact hx (e.injective (he0.trans e.map_zero.symm))

/-- The `𝔽₂`-dimension of a quaternary linear code `C` equals `2 * Module.finrank GF4 C`. -/
theorem finrank_zmodTwo_of_gf4 {n : ℕ} (C : LinearCode GF4 (Fin n)) :
    Module.finrank (ZMod 2) (C.restrictScalars (ZMod 2)) = 2 * Module.finrank GF4 C := by
  have hcard : Nat.card GF4 = 4 := GaloisField.card 2 2 (by decide)
  let e := (TauCeti.zmodTwoProdAddEquiv hcard omega_sq_add_omega_add_one).symm
  let eLin : GF4 ≃ₗ[ZMod 2] (ZMod 2 × ZMod 2) :=
    { toAddEquiv := e
      map_smul' := fun r x ↦ by
        have hr : ∀ r : ZMod 2, r = 0 ∨ r = 1 := by decide
        rcases hr r with rfl | rfl <;> simp }
  have hgf4 : Module.finrank (ZMod 2) GF4 = 2 := by
    rw [eLin.finrank_eq, Module.finrank_prod, Module.finrank_self]
  have hmul := Module.finrank_mul_finrank (ZMod 2) GF4 C
  rw [hgf4] at hmul
  exact hmul.symm

/-- Under `gf4ToSymplectic n`, the symplectic dual of `C` coincides with `hermitianDual C`. -/
theorem symplecticDual_map_gf4ToSymplectic {n : ℕ} (C : LinearCode GF4 (Fin n)) :
    TauCeti.symplecticDual ((C.restrictScalars (ZMod 2)).map (gf4ToSymplectic n).toLinearMap) =
      ((hermitianDual C).restrictScalars (ZMod 2)).map (gf4ToSymplectic n).toLinearMap := by
  apply le_antisymm
  · intro u hu
    let y : Fin n → GF4 := (gf4ToSymplectic n).symm u
    have hu_eq : gf4ToSymplectic n y = u := (gf4ToSymplectic n).apply_symm_apply u
    refine ⟨y, ?_, hu_eq⟩
    change y ∈ hermitianDual C
    rw [mem_hermitianDual_iff]
    intro x hx
    have htr1 : traceGF4 (hermitianInner x y) = 0 := by
      rw [← symplecticForm_gf4ToSymplectic, hu_eq]
      exact TauCeti.mem_symplecticDual.mp hu (gf4ToSymplectic n x) ⟨x, hx, rfl⟩
    have htrw : traceGF4 (omega * hermitianInner x y) = 0 := by
      have hmul : omega * hermitianInner x y = hermitianInner (omega • x) y := by
        simp only [hermitianInner_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hmul, ← symplecticForm_gf4ToSymplectic, hu_eq]
      exact TauCeti.mem_symplecticDual.mp hu (gf4ToSymplectic n (omega • x))
        ⟨omega • x, C.smul_mem omega hx, rfl⟩
    dsimp only [traceGF4] at htr1 htrw
    have hcard : Nat.card GF4 = 4 := GaloisField.card 2 2 (by decide)
    set e := (TauCeti.zmodTwoProdAddEquiv hcard omega_sq_add_omega_add_one).symm
    have he1 : e 1 = (1, 0) :=
      TauCeti.zmodTwoProdAddEquiv_symm_one hcard omega_sq_add_omega_add_one
    have hew : e omega = (0, 1) :=
      TauCeti.zmodTwoProdAddEquiv_symm_root hcard omega_sq_add_omega_add_one
    have hew2 : e (omega ^ 2) = (1, 1) :=
      (AddEquiv.symm_apply_eq _).mpr
        (TauCeti.zmodTwoProdAddEquiv_apply_one_one hcard omega_sq_add_omega_add_one).symm
    rcases gf4_eq_cases (hermitianInner x y) with h | h | h | h
    · exact h
    · rw [h, mul_one, hew] at htrw; exact False.elim (one_ne_zero htrw)
    · rw [h, hew] at htr1; exact False.elim (one_ne_zero htr1)
    · rw [h, hew2] at htr1; exact False.elim (one_ne_zero htr1)
  · rintro _ ⟨y, hy, rfl⟩
    rw [TauCeti.mem_symplecticDual]
    rintro _ ⟨x, hx, rfl⟩
    simp only [LinearEquiv.coe_coe]
    rw [symplecticForm_gf4ToSymplectic, mem_hermitianDual_iff.mp hy x hx]
    dsimp only [traceGF4]
    have hcard : Nat.card GF4 = 4 := GaloisField.card 2 2 (by decide)
    simp [(TauCeti.zmodTwoProdAddEquiv hcard omega_sq_add_omega_add_one).symm.map_zero]

/-! ### Theorem `\ref{linear quantum definition}`: CRSS construction from dual-containing codes -/

/-- **Theorem `\ref{linear quantum definition}` (CRSS construction)**: Given an `𝔽₄`-linear code
`C ≤ (Fin n → GF4)` with `C^{⊥_h} ≤ C`, construct the binary quantum stabilizer code with
stabilizer `gf4ToSymplectic n (C^{⊥_h})`. -/
noncomputable def crssStabilizerCode {n : ℕ} {C : LinearCode GF4 (Fin n)}
    (hC : IsHermitianDualContaining C) : BinaryStabilizerCode n :=
  { stabilizer := ((hermitianDual C).restrictScalars (ZMod 2)).map (gf4ToSymplectic n).toLinearMap
    isotropic := by
      rintro _ ⟨y, hy, rfl⟩
      rw [TauCeti.mem_symplecticDual]
      rintro _ ⟨x, hx, rfl⟩
      simp only [LinearEquiv.coe_coe]
      rw [symplecticForm_gf4ToSymplectic, mem_hermitianDual_iff.mp hy x (hC hx)]
      dsimp only [traceGF4]
      have hcard : Nat.card GF4 = 4 := GaloisField.card 2 2 (by decide)
      simp [(TauCeti.zmodTwoProdAddEquiv hcard omega_sq_add_omega_add_one).symm.map_zero] }

/-- Explicit formula for the stabilizer submodule of `crssStabilizerCode hC`. -/
theorem stabilizer_crssStabilizerCode {n : ℕ} {C : LinearCode GF4 (Fin n)}
    (hC : IsHermitianDualContaining C) :
    (crssStabilizerCode hC).stabilizer =
      ((hermitianDual C).restrictScalars (ZMod 2)).map (gf4ToSymplectic n).toLinearMap := rfl

/-- **Theorem `\ref{linear quantum definition}` (Logical dimension)**: If `C` is a quaternary
linear `[n, k]₄` code with `C^{⊥_h} ≤ C`, then `crssStabilizerCode hC` encodes `2k - n` logical
qubits. -/
theorem logicalDim_crssStabilizerCode {n : ℕ} {C : LinearCode GF4 (Fin n)}
    (hC : IsHermitianDualContaining C) :
    (crssStabilizerCode hC).logicalDim = 2 * Module.finrank GF4 C - n := by
  have hdual := RingEquiv.finrank_add_finrank_galoisDual (frobeniusEquiv GF4 2) C
  rw [Fintype.card_fin, ← hermitianDual_def] at hdual
  rw [BinaryStabilizerCode.logicalDim_def, stabilizer_crssStabilizerCode,
    LinearEquiv.finrank_map_eq, finrank_zmodTwo_of_gf4]
  omega

/-- **Theorem `\ref{linear quantum definition}` (Minimum distance, proper containment)**: When
`C^{⊥_h} < C`, the minimum distance of `crssStabilizerCode hC` equals the minimum Hamming weight
in `C \ C^{⊥_h}`. -/
theorem minDist_crssStabilizerCode_of_ne {n : ℕ} {C : LinearCode GF4 (Fin n)}
    (hC : IsHermitianDualContaining C) (hne : hermitianDual C ≠ C) :
    (crssStabilizerCode hC).minDist =
      let _ := Classical.decEq GF4
      sInf {d : ℕ | ∃ c ∈ C, c ∉ hermitianDual C ∧ hammingNorm c = d} := by
  classical
  dsimp only
  have hdual_eq : TauCeti.symplecticDual (crssStabilizerCode hC).stabilizer =
      ((C.restrictScalars (ZMod 2)).map (gf4ToSymplectic n).toLinearMap) := by
    rw [stabilizer_crssStabilizerCode, ← symplecticDual_map_gf4ToSymplectic,
      TauCeti.symplecticDual_symplecticDual]
  have hstab_ne : (crssStabilizerCode hC).stabilizer ≠
      TauCeti.symplecticDual (crssStabilizerCode hC).stabilizer := by
    rw [hdual_eq, stabilizer_crssStabilizerCode]
    intro heq
    apply hne
    ext x
    have hmem : gf4ToSymplectic n x ∈
        ((hermitianDual C).restrictScalars (ZMod 2)).map (gf4ToSymplectic n).toLinearMap ↔
        gf4ToSymplectic n x ∈
        ((C.restrictScalars (ZMod 2)).map (gf4ToSymplectic n).toLinearMap) := by
      rw [heq]
    simp only [Submodule.mem_map, LinearEquiv.coe_coe, EmbeddingLike.apply_eq_iff_eq,
      exists_eq_right] at hmem
    exact hmem
  rw [BinaryStabilizerCode.minDist_def, ite_eq_right_iff.mpr fun h ↦ False.elim (hstab_ne h),
    hdual_eq, stabilizer_crssStabilizerCode]
  apply congrArg sInf
  ext d
  constructor
  · rintro ⟨u, ⟨c, hc, rfl⟩, hu_not, rfl⟩
    refine ⟨c, hc, fun hcd ↦ hu_not ⟨c, hcd, rfl⟩, ?_⟩
    simp only [LinearEquiv.coe_coe]
    exact (symplecticWeight_gf4ToSymplectic c).symm
  · rintro ⟨c, hc, hcd, rfl⟩
    refine ⟨gf4ToSymplectic n c, ⟨c, hc, rfl⟩, ?_, symplecticWeight_gf4ToSymplectic c⟩
    rintro ⟨c', hc', heq⟩
    simp only [LinearEquiv.coe_coe] at heq
    exact hcd (((gf4ToSymplectic n).injective heq) ▸ hc')

/-- **Theorem `\ref{linear quantum definition}` (Minimum distance, self-dual case)**: When
`C^{⊥_h} = C`, the minimum distance of `crssStabilizerCode hC` equals `d(C)`. -/
theorem minDist_crssStabilizerCode_of_eq {n : ℕ} {C : LinearCode GF4 (Fin n)}
    (hC : IsHermitianDualContaining C) (heq : hermitianDual C = C) :
    (crssStabilizerCode hC).minDist =
      let _ := Classical.decEq GF4
      (C : Set (Fin n → GF4)).hammingMinDist := by
  classical
  dsimp only
  have hdual_eq : TauCeti.symplecticDual (crssStabilizerCode hC).stabilizer =
      ((C.restrictScalars (ZMod 2)).map (gf4ToSymplectic n).toLinearMap) := by
    rw [stabilizer_crssStabilizerCode, ← symplecticDual_map_gf4ToSymplectic,
      TauCeti.symplecticDual_symplecticDual]
  have hstab_eq : (crssStabilizerCode hC).stabilizer =
      TauCeti.symplecticDual (crssStabilizerCode hC).stabilizer := by
    rw [hdual_eq, stabilizer_crssStabilizerCode, heq]
  rw [BinaryStabilizerCode.minDist_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h hstab_eq),
    hdual_eq]
  have hset_eq : {d : ℕ | ∃ u ∈ ((C.restrictScalars (ZMod 2)).map (gf4ToSymplectic n).toLinearMap),
      u ≠ 0 ∧ TauCeti.symplecticWeight u = d} =
      {d : ℕ | ∃ x ∈ C, x ≠ 0 ∧ hammingNorm x = d} := by
    ext d
    constructor
    · rintro ⟨u, ⟨c, hc, rfl⟩, hu0, rfl⟩
      refine ⟨c, hc, fun hc0 ↦ hu0 (by rw [hc0, map_zero]), ?_⟩
      simp only [LinearEquiv.coe_coe]
      exact (symplecticWeight_gf4ToSymplectic c).symm
    · rintro ⟨c, hc, hc0, rfl⟩
      refine ⟨gf4ToSymplectic n c, ⟨c, hc, rfl⟩, ?_, symplecticWeight_gf4ToSymplectic c⟩
      intro h0
      exact hc0 ((gf4ToSymplectic n).injective (h0.trans (gf4ToSymplectic n).map_zero.symm))
  rw [hset_eq]
  by_cases hCbot : C = ⊥
  · subst hCbot
    have hemp : {d : ℕ | ∃ x ∈ (⊥ : LinearCode GF4 (Fin n)), x ≠ 0 ∧ hammingNorm x = d} = ∅ := by
      ext d
      simp
    rw [hemp, Nat.sInf_empty]
    have hsub : ((⊥ : LinearCode GF4 (Fin n)) : Set (Fin n → GF4)).Subsingleton := by
      intro x hx y hy
      rw [SetLike.mem_coe, Submodule.mem_bot] at hx hy
      rw [hx, hy]
    exact (Set.hammingMinDist_eq_zero_of_subsingleton hsub).symm
  · obtain ⟨x0, hx0C, hx0_ne⟩ : ∃ x0 ∈ C, x0 ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hCbot
      rw [eq_bot_iff]
      intro x hx
      exact hall x hx
    have hnonempty : {d : ℕ | ∃ x ∈ C, x ≠ 0 ∧ hammingNorm x = d}.Nonempty :=
      ⟨hammingNorm x0, x0, hx0C, hx0_ne, rfl⟩
    have hC_add : C.toAddSubgroup ≠ ⊥ := fun h ↦ hCbot (Submodule.toAddSubgroup_injective h)
    apply le_antisymm
    · obtain ⟨x, hxC, hx0, hxd⟩ := Set.exists_hammingNorm_eq_hammingMinDist hC_add
      exact Nat.sInf_le ⟨x, hxC, hx0, hxd⟩
    · refine le_csInf hnonempty ?_
      rintro d ⟨x, hxC, hx0, rfl⟩
      exact Set.hammingMinDist_le_hammingNorm C.zero_mem hxC hx0

/-- A CRSS stabilizer code `crssStabilizerCode hC` is degenerate if and only if `C^{⊥_h}` contains
a nonzero codeword of Hamming weight strictly less than `(crssStabilizerCode hC).minDist`. -/
theorem isDegenerate_crssStabilizerCode_iff {n : ℕ} {C : LinearCode GF4 (Fin n)}
    (hC : IsHermitianDualContaining C) :
    (crssStabilizerCode hC).IsDegenerate ↔
      let _ := Classical.decEq GF4
      ∃ x ∈ hermitianDual C, x ≠ 0 ∧ hammingNorm x < (crssStabilizerCode hC).minDist := by
  classical
  dsimp only
  rw [BinaryStabilizerCode.isDegenerate_def, stabilizer_crssStabilizerCode]
  constructor
  · rintro ⟨u, ⟨x, hx, rfl⟩, hu0, hwt⟩
    refine ⟨x, hx, fun hx0 ↦ hu0 (by rw [hx0, map_zero]), ?_⟩
    simp only [LinearEquiv.coe_coe] at hwt
    rwa [symplecticWeight_gf4ToSymplectic] at hwt
  · rintro ⟨x, hx, hx0, hwt⟩
    refine ⟨gf4ToSymplectic n x, ⟨x, hx, rfl⟩, ?_, ?_⟩
    · intro h0
      exact hx0 ((gf4ToSymplectic n).injective (h0.trans (gf4ToSymplectic n).map_zero.symm))
    · rwa [symplecticWeight_gf4ToSymplectic]

end Papers.arxiv_2312_06504
