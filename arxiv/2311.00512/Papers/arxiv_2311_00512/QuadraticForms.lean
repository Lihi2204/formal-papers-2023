module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James A. Davis, Sophie Huczynska, Laura
   Johnson, John Polhill, "Denniston partial difference sets exist in the odd prime case",
   arXiv:2311.00512, https://arxiv.org/abs/2311.00512. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.DifferenceSet.QuadricPDS
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Norm.Defs

import PaperLib.Combinatorics.DifferenceSet.DennistonOddFibers
import PaperLib.FieldTheory.Finite.SubfieldLattice
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import TauCeti.FieldTheory.Finite.FrobeniusFixed
import TauCeti.LinearAlgebra.QuadraticForm.Radical

/-!
# Quadratic Forms, Brouwer's Lemma, and Quadric Partial Difference Sets

This module formalizes Section 2 (and the Negative Latin Square parameter definition from
Section 1) of Davis, Huczynska, Johnson, and Polhill, *"Denniston partial difference sets exist
in the odd prime case"* (`arXiv:2311.00512v3`), proved entirely under standard Lean axioms.

## Main declarations

- `IsPaperQuadraticForm`, `isPaperQuadraticForm_iff_exists_quadraticForm`,
  `IsPaperNondegenerate`, `isPaperNondegenerate_iff`: equivalence between the paper's quadratic
  form and nondegeneracy definitions and Mathlib's `QuadraticForm` / `polarBilin.Nondegenerate`.
- `IsNegativeLatinSquareParams`: Negative Latin Square type parameter predicate.
- `quadFormNorm`, `algebraMap_quadFormNorm_eq_pow`, `algebraMap_polar_quadFormNorm_eq`,
  `nondegenerate_polarBilin_quadFormNorm_of_two_ne_zero`, `nondegenerate_polarBilin_quadFormNorm`,
  `nondegenerate_quadFormNorm`: the norm quadratic form `Q(x) = x ^ (p ^ m + 1)` on `E / F`.
- `brouwerTraceTransfer`, `brouwerLemma_nondegenerate`: Brouwer's trace-transfer criterion.
- `quadFormTraceNorm`, `quadFormTraceNorm_explicit`, `nondegenerate_quadFormTraceNorm`,
  `quadFormTraceNorm_finiteQuadricSign`: the trace-norm quadratic form `Q₀(x) = Tr(x ^ (p^m + 1))`
  and its finite quadric sign `ε(Q₀) = -1`.
- `maTheorem_pos`, `maTheorem_neg`, `maTheorem_finrank_two_neg_one`, `maTheorem`:
  Ma's Theorem 2.6.
- `xSet`, `card_xSet`, `xSet_isTypeIIPDS`, `xSet_eq_empty_of_finrank_one`,
  `xSet_isNegativeLatinSquare`: the quadric PDS `X = {x ∈ E \ {0} | Tr(x ^ (p^m + 1)) = 0}`
  and its Negative Latin Square parameters.
-/

public section

namespace Papers.arxiv_2311_00512

open Finset

/-! ### 1. Quadratic Forms, Nondegeneracy, and Negative Latin Square Parameters -/

section PaperDefinitions

/-- The paper's definition of a quadratic form `Q : V → F` (`main.tex:90-95`):
(i) `Q (a • x) = a ^ 2 * Q x` and (ii) `u, v ↦ Q (u + v) - Q u - Q v` is bilinear. -/
def IsPaperQuadraticForm {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (Q : V → F) : Prop :=
  (∀ (a : F) (x : V), Q (a • x) = a ^ 2 * Q x) ∧
    ∃ R : V →ₗ[F] V →ₗ[F] F, ∀ u v : V, R u v = Q (u + v) - Q u - Q v

lemma isPaperQuadraticForm_def {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (Q : V → F) :
    IsPaperQuadraticForm Q =
      ((∀ (a : F) (x : V), Q (a • x) = a ^ 2 * Q x) ∧
        ∃ R : V →ₗ[F] V →ₗ[F] F, ∀ u v : V, R u v = Q (u + v) - Q u - Q v) := by rfl

@[simp]
lemma isPaperQuadraticForm_iff {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (Q : V → F) :
    IsPaperQuadraticForm Q ↔
      (∀ (a : F) (x : V), Q (a • x) = a ^ 2 * Q x) ∧
        ∃ R : V →ₗ[F] V →ₗ[F] F, ∀ u v : V, R u v = Q (u + v) - Q u - Q v := by
  rw [isPaperQuadraticForm_def]

/-- Equivalence between `IsPaperQuadraticForm Q` and representation by a Mathlib
`QuadraticForm F V`. -/
theorem isPaperQuadraticForm_iff_exists_quadraticForm {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] (Q : V → F) :
    IsPaperQuadraticForm Q ↔ ∃ Q' : QuadraticForm F V, ∀ x : V, Q' x = Q x := by
  constructor
  · rintro ⟨hsmul, R, hR⟩
    refine ⟨{ toFun := Q
              toFun_smul := fun a x ↦ by rw [hsmul a x, smul_eq_mul, ← sq]
              exists_companion' := ⟨R, fun x y ↦ by rw [hR x y]; ring⟩ }, fun _ ↦ rfl⟩
  · rintro ⟨Q', hQ'⟩
    refine ⟨fun a x ↦ ?_, Q'.polarBilin, fun u v ↦ ?_⟩
    · rw [← hQ' (a • x), ← hQ' x, Q'.map_smul, smul_eq_mul, sq]
    · simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, hQ']

/-- Every Mathlib `QuadraticForm F V` satisfies `IsPaperQuadraticForm`. -/
theorem QuadraticForm.isPaperQuadraticForm {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] (Q : QuadraticForm F V) : IsPaperQuadraticForm Q :=
  (isPaperQuadraticForm_iff_exists_quadraticForm Q).mpr ⟨Q, fun _ ↦ rfl⟩

/-- The paper's definition of nondegeneracy (`main.tex:96-97`): nondegeneracy of the polar
bilinear form `Q.polarBilin`. -/
def IsPaperNondegenerate {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (Q : QuadraticForm F V) : Prop :=
  Q.polarBilin.Nondegenerate

lemma isPaperNondegenerate_def {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (Q : QuadraticForm F V) :
    IsPaperNondegenerate Q = Q.polarBilin.Nondegenerate := by rfl

@[simp]
lemma isPaperNondegenerate_iff {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (Q : QuadraticForm F V) :
    IsPaperNondegenerate Q ↔ ∀ u : V, (∀ v : V, QuadraticMap.polar Q u v = 0) → u = 0 := by
  rw [isPaperNondegenerate_def,
    LinearMap.IsRefl.nondegenerate_iff_separatingLeft (QuadraticMap.isSymm_polarBilin Q).isRefl,
    LinearMap.separatingLeft_iff_ker_eq_bot, LinearMap.ker_eq_bot']
  simp [LinearMap.ext_iff, QuadraticMap.polarBilin_apply_apply]

/-- When `(2 : F) ≠ 0`, `IsPaperNondegenerate Q` coincides with Mathlib's `Q.Nondegenerate`. -/
theorem isPaperNondegenerate_iff_nondegenerate_of_two_ne_zero {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] (Q : QuadraticForm F V) (h2 : (2 : F) ≠ 0) :
    IsPaperNondegenerate Q ↔ Q.Nondegenerate := by
  let : Invertible (2 : F) := invertibleOfNonzero h2
  exact QuadraticMap.nondegenerate_polar_iff

/-- On an even-dimensional space over any field `F`, `IsPaperNondegenerate Q` coincides with
Mathlib's `Q.Nondegenerate`. -/
theorem isPaperNondegenerate_iff_nondegenerate_of_even_finrank {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (Q : QuadraticForm F V)
    (hV : Even (Module.finrank F V)) :
    IsPaperNondegenerate Q ↔ Q.Nondegenerate :=
  QuadraticMap.nondegenerate_polarBilin_iff_of_even_finrank Q hV

/-- Negative Latin Square type parameter relation `(n^2, r(n+1), r^2 + 3r - n, r^2 + r)`
(`main.tex:70`, `main.tex:178`; note `main.tex:70` has `-n + r + 3r^2` as a typographical
transposition of `r^2 + 3r - n`). -/
def IsNegativeLatinSquareParams (n r v k l μ : ℕ) : Prop :=
  v = n ^ 2 ∧ k = r * (n + 1) ∧ (l : ℤ) = (r : ℤ) ^ 2 + 3 * r - n ∧ μ = r ^ 2 + r

lemma isNegativeLatinSquareParams_def (n r v k l μ : ℕ) :
    IsNegativeLatinSquareParams n r v k l μ =
      (v = n ^ 2 ∧ k = r * (n + 1) ∧ (l : ℤ) = (r : ℤ) ^ 2 + 3 * r - n ∧ μ = r ^ 2 + r) := by rfl

@[simp]
lemma isNegativeLatinSquareParams_iff (n r v k l μ : ℕ) :
    IsNegativeLatinSquareParams n r v k l μ ↔
      v = n ^ 2 ∧ k = r * (n + 1) ∧ (l : ℤ) = (r : ℤ) ^ 2 + 3 * r - n ∧ μ = r ^ 2 + r := by
  rw [isNegativeLatinSquareParams_def]

end PaperDefinitions

/-! ### 2. The Norm Quadratic Form `Q(x) = x ^ (q + 1)` -/

section QuadFormNorm

/-- The norm quadratic form `Q : E → F` on a degree-`2` extension `E / F` of finite fields
(`Fintype.card E = Fintype.card F ^ 2`), defined by `Q(x) = Algebra.norm F x`, matching
`x ↦ x ^ (|F| + 1)` inside `E` (`main.tex:102-139`). -/
noncomputable def quadFormNorm (F E : Type*) [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] (hE : Fintype.card E = Fintype.card F ^ 2) : QuadraticForm F E where
  toFun := Algebra.norm F
  toFun_smul a x := by
    apply (algebraMap F E).injective
    simp only [Algebra.smul_def, Algebra.algebraMap_self, RingHom.id_apply, map_mul,
      algebraMap_norm_eq_pow_succ hE]
    have ha : algebraMap F E a ^ Fintype.card F = algebraMap F E a := by
      rw [← map_pow, FiniteField.pow_card]
    rw [pow_succ, ha]
  exists_companion' := by
    let φ : E →ₐ[F] E := FiniteField.frobeniusAlgHom F E
    let R : E →ₗ[F] E →ₗ[F] F :=
      LinearMap.mk₂ F (fun u v : E ↦ Algebra.trace F E (φ u * v))
        (fun u₁ u₂ v ↦ by rw [map_add, add_mul, map_add])
        (fun a u v ↦ by rw [map_smul, smul_mul_assoc, map_smul])
        (fun u v₁ v₂ ↦ by rw [mul_add, map_add])
        (fun a u v ↦ by rw [Algebra.mul_smul_comm, map_smul])
    refine ⟨R, fun u v ↦ ?_⟩
    apply (algebraMap F E).injective
    simp only [R, LinearMap.mk₂_apply, map_add, algebraMap_norm_eq_pow_succ hE,
      algebraMap_trace_eq_add_pow hE]
    have hφ : ∀ z : E, φ z = z ^ Fintype.card F := fun z ↦
      congrFun (FiniteField.coe_frobeniusAlgHom F E) z
    have hadd : (u + v) ^ Fintype.card F = u ^ Fintype.card F + v ^ Fintype.card F := by
      rw [← hφ, map_add, hφ, hφ]
    have hpow2 : (u ^ Fintype.card F) ^ Fintype.card F = u := by
      rw [← pow_mul, ← sq, ← hE, FiniteField.pow_card]
    rw [hφ u, pow_succ', hadd, mul_pow, hpow2]
    ring

lemma quadFormNorm_def (F E : Type*) [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] (hE : Fintype.card E = Fintype.card F ^ 2) :
    ⇑(quadFormNorm F E hE) = Algebra.norm F := by
  rfl

@[simp]
theorem quadFormNorm_apply {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] (hE : Fintype.card E = Fintype.card F ^ 2) (x : E) :
    quadFormNorm F E hE x = Algebra.norm F x := by
  rfl

/-- Inside `E`, `quadFormNorm F E hE x` is `x ^ (Fintype.card F + 1)`. -/
theorem algebraMap_quadFormNorm_eq_pow {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] (hE : Fintype.card E = Fintype.card F ^ 2) (x : E) :
    algebraMap F E (quadFormNorm F E hE x) = x ^ (Fintype.card F + 1) := by
  rw [quadFormNorm_apply]
  exact algebraMap_norm_eq_pow_succ hE x

/-- When `Fintype.card F = p ^ m`, `quadFormNorm F E hE x` embeds into `E` as
`x ^ (p ^ m + 1)`. -/
theorem algebraMap_quadFormNorm_eq_prime_pow {p m : ℕ} {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] (hF : Fintype.card F = p ^ m)
    (hE : Fintype.card E = Fintype.card F ^ 2) (x : E) :
    algebraMap F E (quadFormNorm F E hE x) = x ^ (p ^ m + 1) := by
  rw [algebraMap_quadFormNorm_eq_pow, hF]

/-- Explicit polar bilinear form formula `R(u, v) = u ^ |F| * v + u * v ^ |F|` inside `E`
(`main.tex:115`). -/
theorem algebraMap_polar_quadFormNorm_eq {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] (hE : Fintype.card E = Fintype.card F ^ 2) (u v : E) :
    algebraMap F E (QuadraticMap.polar (quadFormNorm F E hE) u v) =
      u ^ Fintype.card F * v + u * v ^ Fintype.card F := by
  rw [QuadraticMap.polar, map_sub, map_sub, algebraMap_quadFormNorm_eq_pow,
    algebraMap_quadFormNorm_eq_pow, algebraMap_quadFormNorm_eq_pow]
  have hφ : ∀ z : E, FiniteField.frobeniusAlgHom F E z = z ^ Fintype.card F := fun z ↦
    congrFun (FiniteField.coe_frobeniusAlgHom F E) z
  have hadd : (u + v) ^ Fintype.card F = u ^ Fintype.card F + v ^ Fintype.card F := by
    rw [← hφ, map_add, hφ, hφ]
  rw [pow_succ', hadd]
  ring

/-- Paper proof (`main.tex:137-138`): when `(2 : F) ≠ 0`, setting `v = u` shows `2 * u^(q+1) = 0`,
hence `u = 0`, so `(quadFormNorm F E hE).polarBilin` is nondegenerate. -/
theorem nondegenerate_polarBilin_quadFormNorm_of_two_ne_zero {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] (hE : Fintype.card E = Fintype.card F ^ 2)
    (h2 : (2 : F) ≠ 0) :
    (quadFormNorm F E hE).polarBilin.Nondegenerate := by
  rw [← isPaperNondegenerate_def, isPaperNondegenerate_iff]
  intro u hu
  have huu : (2 : E) * u ^ (Fintype.card F + 1) = 0 := by
    have h0 := congrArg (algebraMap F E) (hu u)
    rw [map_zero, algebraMap_polar_quadFormNorm_eq hE] at h0
    have hmul : u ^ Fintype.card F * u + u * u ^ Fintype.card F =
        (2 : E) * u ^ (Fintype.card F + 1) := by
      rw [pow_succ']
      ring
    rwa [hmul] at h0
  have h2E : (2 : E) ≠ 0 := by
    intro h
    apply h2
    apply (algebraMap F E).injective
    simpa [map_ofNat] using h
  have hpow : u ^ (Fintype.card F + 1) = 0 := (mul_eq_zero.mp huu).resolve_left h2E
  exact (pow_eq_zero_iff (Nat.succ_ne_zero _)).mp hpow

/-- In arbitrary characteristic, `(quadFormNorm F E hE).polarBilin` is nondegenerate. -/
theorem nondegenerate_polarBilin_quadFormNorm {F E : Type*} [Field F] [Fintype F] [Field E]
    [Fintype E] [Algebra F E] (hE : Fintype.card E = Fintype.card F ^ 2) :
    (quadFormNorm F E hE).polarBilin.Nondegenerate := by
  by_cases h2 : (2 : F) = 0
  · rw [← isPaperNondegenerate_def, isPaperNondegenerate_iff]
    intro u hu
    have h1 : u ^ Fintype.card F + u = 0 := by
      have h0 := congrArg (algebraMap F E) (hu 1)
      rw [map_zero, algebraMap_polar_quadFormNorm_eq hE, one_pow, mul_one, mul_one] at h0
      exact h0
    have hu_pow : u ^ Fintype.card F = -u := eq_neg_of_add_eq_zero_left h1
    have hw_exists : ∃ w : E, w ^ Fintype.card F ≠ w := by
      by_contra! hw
      have hbij := TauCeti.algebraMap_bijective_of_pow_card_eq_self (K := F) (L := E) hw
      have hcard := Fintype.card_of_bijective hbij
      nlinarith [Fintype.one_lt_card (α := F)]
    obtain ⟨w, hw⟩ := hw_exists
    have huw : u * (w ^ Fintype.card F - w) = 0 := by
      have h0 := congrArg (algebraMap F E) (hu w)
      rw [map_zero, algebraMap_polar_quadFormNorm_eq hE, hu_pow] at h0
      linear_combination h0
    exact (mul_eq_zero.mp huw).resolve_right (sub_ne_zero.mpr hw)
  · exact nondegenerate_polarBilin_quadFormNorm_of_two_ne_zero hE h2

/-- `quadFormNorm F E hE` is a nondegenerate quadratic form over `F` in all characteristics. -/
theorem nondegenerate_quadFormNorm {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] (hE : Fintype.card E = Fintype.card F ^ 2) :
    (quadFormNorm F E hE).Nondegenerate := by
  have : FiniteDimensional F E := Module.Finite.of_finite
  have hfin : Even (Module.finrank F E) := ⟨1, by
    rw [finrank_eq_two_of_card_sq hE]⟩
  exact (isPaperNondegenerate_iff_nondegenerate_of_even_finrank _ hfin).mp
    (nondegenerate_polarBilin_quadFormNorm hE)

end QuadFormNorm

/-! ### 3. Brouwer's Lemma -/

section BrouwerLemma

/-- Brouwer's trace-transferred quadratic form `Q₀ = Tr_{F/F₀} ∘ Q` on `V` viewed as an
`F₀`-vector space (`main.tex:143-151`). -/
noncomputable def brouwerTraceTransfer (F₀ F V : Type*) [Field F₀] [Field F] [Algebra F₀ F]
    [AddCommGroup V] [Module F V] [Module F₀ V] [IsScalarTower F₀ F V]
    (Q : QuadraticForm F V) : QuadraticForm F₀ V :=
  Q.traceTransfer F₀

lemma brouwerTraceTransfer_def (F₀ F V : Type*) [Field F₀] [Field F] [Algebra F₀ F]
    [AddCommGroup V] [Module F V] [Module F₀ V] [IsScalarTower F₀ F V]
    (Q : QuadraticForm F V) :
    brouwerTraceTransfer F₀ F V Q = Q.traceTransfer F₀ := by
  rfl

@[simp]
theorem brouwerTraceTransfer_apply {F₀ F V : Type*} [Field F₀] [Field F] [Algebra F₀ F]
    [AddCommGroup V] [Module F V] [Module F₀ V] [IsScalarTower F₀ F V]
    (Q : QuadraticForm F V) (x : V) :
    brouwerTraceTransfer F₀ F V Q x = Algebra.trace F₀ F (Q x) :=
  QuadraticMap.traceTransfer_apply Q x

/-- **Brouwer's Lemma** (`\label{BrouwerLemma}`, `main.tex:143-151`): for a proper extension
`F / F₀` of finite fields (`1 < Module.finrank F₀ F`), `Tr_{F/F₀} ∘ Q` is nondegenerate iff
`Q` is nondegenerate and either `|F₀|` is odd or `Module.finrank F V` is even. -/
theorem brouwerLemma_nondegenerate {F₀ F V : Type*} [Field F₀] [Fintype F₀] [Field F]
    [Finite F] [Algebra F₀ F] (hF : 1 < Module.finrank F₀ F) [AddCommGroup V] [Module F V]
    [Module F₀ V] [IsScalarTower F₀ F V] [Module.Finite F V] (Q : QuadraticForm F V) :
    (brouwerTraceTransfer F₀ F V Q).Nondegenerate ↔
      Q.Nondegenerate ∧ (Odd (Fintype.card F₀) ∨ Even (Module.finrank F V)) :=
  QuadraticMap.nondegenerate_traceTransfer_iff_fintype hF Q

end BrouwerLemma

/-! ### 4. Trace-Norm Quadratic Form, Ma's Theorem 2.6, and Theorem `X_PDS` -/

section TraceNormAndMa

private lemma finrank_zmod_eq_of_card_eq_pow {p m : ℕ} [hp : Fact p.Prime] (F : Type*)
    [Field F] [Fintype F] [Algebra (ZMod p) F] (hF : Fintype.card F = p ^ m) :
    Module.finrank (ZMod p) F = m := by
  have hcard := Module.natCard_eq_pow_finrank (K := ZMod p) (V := F)
  rw [Nat.card_eq_fintype_card, hF, Nat.card_zmod] at hcard
  exact (Nat.pow_right_injective hp.out.one_lt hcard).symm

/-- The trace-norm quadratic form `Q₀(x) = Tr_{F / 𝔽_p}(Algebra.norm F x)` on `E` over `ZMod p`,
matching `Tr_{m/1}(x ^ (p ^ m + 1))` (`main.tex:154-156`). -/
noncomputable def quadFormTraceNorm (p : ℕ) [Fact p.Prime] (F E : Type*) [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra (ZMod p) F] [Algebra F E] [Algebra (ZMod p) E]
    [IsScalarTower (ZMod p) F E] (hE : Fintype.card E = Fintype.card F ^ 2) :
    QuadraticForm (ZMod p) E :=
  (quadFormNorm F E hE).traceTransfer (ZMod p)

lemma quadFormTraceNorm_def (p : ℕ) [Fact p.Prime] (F E : Type*) [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra (ZMod p) F] [Algebra F E] [Algebra (ZMod p) E]
    [IsScalarTower (ZMod p) F E] (hE : Fintype.card E = Fintype.card F ^ 2) :
    quadFormTraceNorm p F E hE = (quadFormNorm F E hE).traceTransfer (ZMod p) := by
  rfl

@[simp]
theorem quadFormTraceNorm_apply {p : ℕ} [Fact p.Prime] {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra (ZMod p) F] [Algebra F E] [Algebra (ZMod p) E]
    [IsScalarTower (ZMod p) F E] (hE : Fintype.card E = Fintype.card F ^ 2) (x : E) :
    quadFormTraceNorm p F E hE x = Algebra.trace (ZMod p) F (Algebra.norm F x) := by
  rw [quadFormTraceNorm_def, QuadraticMap.traceTransfer_apply, quadFormNorm_apply]

/-- Explicit power-sum expansion `Q₀(x) = ∑ k < m, x ^ (p ^ (m + k) + p ^ k)` inside `E`
(`main.tex:155`). -/
theorem quadFormTraceNorm_explicit {p m : ℕ} [Fact p.Prime] {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra (ZMod p) F] [Algebra F E] [Algebra (ZMod p) E]
    [IsScalarTower (ZMod p) F E] (hF : Fintype.card F = p ^ m)
    (hE : Fintype.card E = Fintype.card F ^ 2) (x : E) :
    algebraMap (ZMod p) E (quadFormTraceNorm p F E hE x) =
      ∑ k ∈ Finset.range m, x ^ (p ^ (m + k) + p ^ k) := by
  have hfin : Module.finrank (ZMod p) F = m := finrank_zmod_eq_of_card_eq_pow F hF
  rw [quadFormTraceNorm_apply, IsScalarTower.algebraMap_apply (ZMod p) F E,
    FiniteField.algebraMap_trace_eq_sum_pow (K := ZMod p) (L := F), hfin, Nat.card_zmod,
    map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_pow, algebraMap_norm_eq_pow_succ hE x, hF, ← pow_mul, add_mul, one_mul, ← pow_add]

/-- `quadFormTraceNorm p F E hE` is nondegenerate over `ZMod p` for every prime `p` (via Brouwer's
lemma since `Module.finrank F E = 2` is even when `1 < [F : 𝔽_p]`, and via polar kernel transfer
in general). -/
theorem nondegenerate_quadFormTraceNorm {p : ℕ} [Fact p.Prime] {F E : Type*} [Field F]
    [Fintype F] [Field E] [Fintype E] [Algebra (ZMod p) F] [Algebra F E]
    [Algebra (ZMod p) E] [IsScalarTower (ZMod p) F E]
    (hE : Fintype.card E = Fintype.card F ^ 2) :
    (quadFormTraceNorm p F E hE).Nondegenerate := by
  by_cases hm : 1 < Module.finrank (ZMod p) F
  · have : FiniteDimensional F E := Module.Finite.of_finite
    have hB := (brouwerLemma_nondegenerate hm (quadFormNorm F E hE)).mpr
      ⟨nondegenerate_quadFormNorm hE, Or.inr ⟨1, by rw [finrank_eq_two_of_card_sq hE]⟩⟩
    simpa [quadFormTraceNorm_def, brouwerTraceTransfer_def] using hB
  · have htr_nz : Algebra.trace (ZMod p) F ≠ 0 := by
      intro h0
      obtain ⟨y, hy⟩ := FiniteField.trace_surjective (K := ZMod p) (L := F) 1
      rw [h0, LinearMap.zero_apply] at hy
      exact one_ne_zero hy.symm
    have hker_norm : (quadFormNorm F E hE).polarBilin.ker = ⊥ :=
      LinearMap.BilinForm.Nondegenerate.ker_eq_bot (nondegenerate_polarBilin_quadFormNorm hE)
    apply QuadraticMap.nondegenerate_of_ker_polarBilin_eq_bot
    rw [quadFormTraceNorm_def, QuadraticMap.traceTransfer_eq_scharlauTransfer,
      QuadraticMap.ker_polarBilin_scharlauTransfer_of_ne_zero _ _ htr_nz, hker_norm,
      Submodule.restrictScalars_bot]

/-- Paper deduction (`main.tex:156`) for `Odd p`: using
`nondegenerate_polarBilin_quadFormNorm_of_two_ne_zero` and `brouwerLemma_nondegenerate` when
`2 ≤ m`. -/
theorem nondegenerate_quadFormTraceNorm_of_odd {p m : ℕ} [Fact p.Prime] {F E : Type*} [Field F]
    [Fintype F] [Field E] [Fintype E] [Algebra (ZMod p) F] [Algebra F E]
    [Algebra (ZMod p) E] [IsScalarTower (ZMod p) F E] (hp : Odd p) (hm : 2 ≤ m)
    (hF : Fintype.card F = p ^ m) (hE : Fintype.card E = Fintype.card F ^ 2) :
    (quadFormTraceNorm p F E hE).Nondegenerate := by
  have : FiniteDimensional F E := Module.Finite.of_finite
  have h2 : (2 : F) ≠ 0 := by
    intro h
    have hchar : CharP F p := charP_of_injective_algebraMap (algebraMap (ZMod p) F).injective p
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff F p 2).mp (by simpa using h)
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with rfl | rfl
    · exact (Fact.out (p := Nat.Prime 1)).ne_one rfl
    · exact (by decide : ¬ Odd 2) hp
  have hnorm : (quadFormNorm F E hE).Nondegenerate :=
    (isPaperNondegenerate_iff_nondegenerate_of_even_finrank _
      ⟨1, by rw [finrank_eq_two_of_card_sq hE]⟩).mp
      (nondegenerate_polarBilin_quadFormNorm_of_two_ne_zero hE h2)
  have hfin : 1 < Module.finrank (ZMod p) F := by
    rw [finrank_zmod_eq_of_card_eq_pow F hF]
    exact hm
  have hodd : Odd (Fintype.card (ZMod p)) := by rwa [ZMod.card p]
  exact (brouwerLemma_nondegenerate hfin (quadFormNorm F E hE)).mpr ⟨hnorm, Or.inl hodd⟩

/-- **Ma's Theorem 2.6** (`\label{MaTheorem}`, `main.tex:160-164`), positive-sign case
(`ε = 1`). -/
theorem maTheorem_pos {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    [Fintype V] [DecidableEq V] [DecidableEq K] (Q₀ : QuadraticForm K V)
    (hQ₀ : Q₀.Nondegenerate) {m : ℕ} (hm : 1 ≤ m) (hV : Module.finrank K V = 2 * m)
    (hε : Q₀.finiteQuadricSign = 1) :
    (quadricZeroFinset Q₀).IsTypeIIPDS
      (Fintype.card K ^ (2 * m))
      (Fintype.card K ^ (2 * m - 1) + Fintype.card K ^ (m - 1) * (Fintype.card K - 1) - 1)
      (Fintype.card K ^ (2 * m - 2) + Fintype.card K ^ (m - 1) * (Fintype.card K - 1) - 2)
      (Fintype.card K ^ (2 * m - 2) + Fintype.card K ^ (m - 1)) :=
  isTypeIIPDS_quadricZeroFinset_of_finiteQuadricSign_eq_one Q₀ hQ₀ hm hV hε

/-- **Ma's Theorem 2.6** (`\label{MaTheorem}`, `main.tex:160-164`), negative-sign case (`ε = -1`,
`2 ≤ m`). -/
theorem maTheorem_neg {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    [Fintype V] [DecidableEq V] [DecidableEq K] (Q₀ : QuadraticForm K V)
    (hQ₀ : Q₀.Nondegenerate) {m : ℕ} (hm : 2 ≤ m) (hV : Module.finrank K V = 2 * m)
    (hε : Q₀.finiteQuadricSign = -1) :
    (quadricZeroFinset Q₀).IsTypeIIPDS
      (Fintype.card K ^ (2 * m))
      (Fintype.card K ^ (2 * m - 1) - Fintype.card K ^ (m - 1) * (Fintype.card K - 1) - 1)
      (Fintype.card K ^ (2 * m - 2) - Fintype.card K ^ (m - 1) * (Fintype.card K - 1) - 2)
      (Fintype.card K ^ (2 * m - 2) - Fintype.card K ^ (m - 1)) :=
  isTypeIIPDS_quadricZeroFinset_of_finiteQuadricSign_eq_neg_one Q₀ hQ₀ hm hV hε

/-- **Ma's Theorem 2.6** degenerate `m = 1, ε = -1` case (`finrank K V = 2`): `Q₀` is anisotropic,
so `quadricZeroFinset Q₀ = ∅`. -/
theorem maTheorem_finrank_two_neg_one {K V : Type*} [Field K] [Fintype K] [AddCommGroup V]
    [Module K V] [Fintype V] [DecidableEq V] [DecidableEq K] (Q₀ : QuadraticForm K V)
    (hQ₀ : Q₀.Nondegenerate) (hV : Module.finrank K V = 2) (hε : Q₀.finiteQuadricSign = -1) :
    quadricZeroFinset Q₀ = ∅ ∧
      (quadricZeroFinset Q₀).IsTypeIIPDS (Fintype.card K ^ 2) 0 0 0 :=
  isTypeIIPDS_quadricZeroFinset_of_finrank_two_neg_one Q₀ hQ₀ hV hε

/-- Unified form of **Ma's Theorem 2.6** (`\label{MaTheorem}`, `main.tex:160-164`). -/
theorem maTheorem {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    [Fintype V] [DecidableEq V] [DecidableEq K] (Q₀ : QuadraticForm K V)
    (hQ₀ : Q₀.Nondegenerate) {m : ℕ} (hm : 1 ≤ m) (hV : Module.finrank K V = 2 * m)
    (hcase : 2 ≤ m ∨ Q₀.finiteQuadricSign = 1) :
    (quadricZeroFinset Q₀).IsTypeIIPDS
      (Fintype.card K ^ (2 * m))
      ((Fintype.card K : ℤ) ^ (2 * m - 1) +
        Q₀.finiteQuadricSign * (Fintype.card K : ℤ) ^ (m - 1) *
          ((Fintype.card K : ℤ) - 1) - 1).toNat
      ((Fintype.card K : ℤ) ^ (2 * m - 2) +
        Q₀.finiteQuadricSign * (Fintype.card K : ℤ) ^ (m - 1) *
          ((Fintype.card K : ℤ) - 1) - 2).toNat
      ((Fintype.card K : ℤ) ^ (2 * m - 2) +
        Q₀.finiteQuadricSign * (Fintype.card K : ℤ) ^ (m - 1)).toNat :=
  isTypeIIPDS_quadricZeroFinset Q₀ hQ₀ hm hV hcase

/-- The quadric subset `X = {x ∈ E \ {0} | Tr_{F / 𝔽_p}(Algebra.norm F x) = 0}`
(`main.tex:169`). -/
noncomputable def xSet (p : ℕ) [Fact p.Prime] (F E : Type*) [Field F] [Fintype F]
    [Field E] [Fintype E] [DecidableEq E] [Algebra (ZMod p) F] [Algebra F E]
    [Algebra (ZMod p) E] [IsScalarTower (ZMod p) F E]
    (hE : Fintype.card E = Fintype.card F ^ 2) : Finset E :=
  quadricZeroFinset (quadFormTraceNorm p F E hE)

lemma xSet_def (p : ℕ) [Fact p.Prime] (F E : Type*) [Field F] [Fintype F] [Field E] [Fintype E]
    [DecidableEq E] [Algebra (ZMod p) F] [Algebra F E] [Algebra (ZMod p) E]
    [IsScalarTower (ZMod p) F E] (hE : Fintype.card E = Fintype.card F ^ 2) :
    xSet p F E hE = quadricZeroFinset (quadFormTraceNorm p F E hE) := by rfl

@[simp]
lemma mem_xSet_iff {p : ℕ} [Fact p.Prime] {F E : Type*} [Field F] [Fintype F] [Field E]
    [Fintype E] [DecidableEq E] [Algebra (ZMod p) F] [Algebra F E] [Algebra (ZMod p) E]
    [IsScalarTower (ZMod p) F E] {hE : Fintype.card E = Fintype.card F ^ 2} {x : E} :
    x ∈ xSet p F E hE ↔ x ≠ 0 ∧ Algebra.trace (ZMod p) F (Algebra.norm F x) = 0 := by
  rw [xSet_def, mem_quadricZeroFinset_iff, quadFormTraceNorm_apply]

lemma zero_notMem_xSet {p : ℕ} [Fact p.Prime] (F E : Type*) [Field F] [Fintype F] [Field E]
    [Fintype E] [DecidableEq E] [Algebra (ZMod p) F] [Algebra F E] [Algebra (ZMod p) E]
    [IsScalarTower (ZMod p) F E] (hE : Fintype.card E = Fintype.card F ^ 2) :
    (0 : E) ∉ xSet p F E hE :=
  zero_notMem_quadricZeroFinset (quadFormTraceNorm p F E hE)

lemma isNegClosed_xSet {p : ℕ} [Fact p.Prime] (F E : Type*) [Field F] [Fintype F] [Field E]
    [Fintype E] [DecidableEq E] [Algebra (ZMod p) F] [Algebra F E] [Algebra (ZMod p) E]
    [IsScalarTower (ZMod p) F E] (hE : Fintype.card E = Fintype.card F ^ 2) :
    (xSet p F E hE).IsNegClosed :=
  isNegClosed_quadricZeroFinset (quadFormTraceNorm p F E hE)

/-- Exact cardinality `#(xSet p F E hE) = (p ^ (m - 1) - 1) * (p ^ m + 1)`, proved via
`FiniteField.natCard_ker_trace` and `Finset.card_norm_fiber_of_ne_zero`. -/
theorem card_xSet {p m : ℕ} [Fact p.Prime] {F E : Type*} [Field F] [Fintype F] [Field E]
    [Fintype E] [DecidableEq E] [Algebra (ZMod p) F] [Algebra F E] [Algebra (ZMod p) E]
    [IsScalarTower (ZMod p) F E] (hF : Fintype.card F = p ^ m)
    (hE : Fintype.card E = Fintype.card F ^ 2) :
    #(xSet p F E hE) = (p ^ (m - 1) - 1) * (p ^ m + 1) := by
  classical
  let K : Finset F := (Finset.univ : Finset F).filter fun c ↦
    c ≠ 0 ∧ Algebra.trace (ZMod p) F c = 0
  have hpart : #(xSet p F E hE) =
      ∑ c ∈ K, #((Finset.univ : Finset E).filter fun x ↦ Algebra.norm F x = c) := by
    rw [← card_biUnion]
    · congr 1; ext x
      simp only [mem_xSet_iff, mem_biUnion, mem_filter, mem_univ, true_and, K]
      refine ⟨fun ⟨hx0, htr⟩ ↦ ⟨Algebra.norm F x,
        ⟨(norm_eq_zero_iff hE x).not.mpr hx0, htr⟩, rfl⟩,
        fun ⟨c, ⟨hc0, htr⟩, hn⟩ ↦ ⟨fun hx0 ↦ hc0 (by rw [← hn, hx0, Algebra.norm_zero]),
          hn ▸ htr⟩⟩
    · intro c₁ _ c₂ _ hne; change Disjoint _ _; rw [disjoint_left]
      intro x hx₁ hx₂; exact hne ((mem_filter.mp hx₁).2.symm.trans (mem_filter.mp hx₂).2)
  have hfib : ∑ c ∈ K, #((Finset.univ : Finset E).filter fun x ↦ Algebra.norm F x = c) =
      #K * (Fintype.card F + 1) := by
    rw [sum_congr rfl fun c hc ↦ card_norm_fiber_of_ne_zero hE (mem_filter.mp hc).2.1,
      sum_const, smul_eq_mul]
  have hKcard : #K = p ^ (m - 1) - 1 := by
    let kerFin : Finset F := (Finset.univ : Finset F).filter fun c ↦
      Algebra.trace (ZMod p) F c = 0
    have h0 : (0 : F) ∈ kerFin := mem_filter.mpr ⟨mem_univ 0, map_zero _⟩
    have herase : kerFin.erase 0 = K := by ext c; simp [K, kerFin]
    have hker : #kerFin = p ^ (m - 1) := by
      have hnat := FiniteField.natCard_ker_trace (K := ZMod p) (L := F)
      rw [finrank_zmod_eq_of_card_eq_pow F hF, Nat.card_zmod, Nat.card_eq_fintype_card,
        Fintype.card_subtype] at hnat
      convert hnat using 2; ext c; simp [kerFin]
    rw [← herase, card_erase_of_mem h0, hker]
  rw [hpart, hfib, hKcard, hF]

/-- Unconditionally, `quadFormTraceNorm p F E hE` has finite quadric sign `ε = -1`
(`main.tex:175`). -/
theorem quadFormTraceNorm_finiteQuadricSign {p : ℕ} [Fact p.Prime] {F E : Type*} [Field F]
    [Fintype F] [Field E] [Fintype E] [Algebra (ZMod p) F] [Algebra F E]
    [Algebra (ZMod p) E] [IsScalarTower (ZMod p) F E]
    (hE : Fintype.card E = Fintype.card F ^ 2) :
    (quadFormTraceNorm p F E hE).finiteQuadricSign = -1 := by
  classical
  let m : ℕ := Module.finrank (ZMod p) F
  have hm : 1 ≤ m := Module.finrank_pos
  have hF : Fintype.card F = p ^ m := by
    have h := Module.natCard_eq_pow_finrank (K := ZMod p) (V := F)
    rwa [Nat.card_eq_fintype_card, Nat.card_zmod] at h
  have hV : Module.finrank (ZMod p) E = 2 * m := by
    rw [← Module.finrank_mul_finrank (ZMod p) F E, finrank_eq_two_of_card_sq hE, mul_comm]
  apply QuadraticMap.finiteQuadricSign_eq_of_card_filter_eq_zero _
    (nondegenerate_quadFormTraceNorm hE) hm hV
  let Z : Finset E := (Finset.univ : Finset E).filter fun v ↦
    quadFormTraceNorm p F E hE v = 0
  have h0Z : (0 : E) ∈ Z := mem_filter.mpr ⟨mem_univ 0, map_zero _⟩
  have herase : Z.erase 0 = xSet p F E hE := by
    ext v; simp only [Z, mem_erase, mem_filter, mem_univ, true_and, xSet_def,
      mem_quadricZeroFinset_iff]
  have hZcard : #Z = (p ^ (m - 1) - 1) * (p ^ m + 1) + 1 := by
    have hpos : 1 ≤ #Z := card_pos.mpr ⟨0, h0Z⟩
    rw [← card_xSet hF hE, ← herase, card_erase_of_mem h0Z]; omega
  have hpm1 : 1 ≤ p ^ (m - 1) := Nat.one_le_pow _ _ (Fact.out (p := p.Prime)).pos
  have hpow : (p : ℤ) ^ (2 * m - 1) = (p : ℤ) ^ (m - 1) * (p : ℤ) ^ m := by
    rw [← pow_add]; congr 1; omega
  have hpm : (p : ℤ) ^ m = (p : ℤ) * (p : ℤ) ^ (m - 1) := by
    rw [← pow_succ']; congr 1; omega
  change (#Z : ℤ) = _
  rw [hZcard, ZMod.card p]
  zify [hpm1]
  rw [hpow, hpm]
  ring

/-- **Theorem `X_PDS`** (`\label{X_PDS}`, `main.tex:167-176`): for `2 ≤ m` and `Odd p`,
`xSet p F E hE` is a Type II regular PDS in `(E, +)` with parameters
`(p^(2m), p^(2m-1) - p^(m-1)(p-1) - 1, p^(2m-2) - p^(m-1)(p-1) - 2, p^(2m-2) - p^(m-1))`. -/
theorem xSet_isTypeIIPDS {p m : ℕ} [Fact p.Prime] {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [DecidableEq E] [Algebra (ZMod p) F] [Algebra F E]
    [Algebra (ZMod p) E] [IsScalarTower (ZMod p) F E] (hp : Odd p) (hm : 2 ≤ m)
    (hF : Fintype.card F = p ^ m) (hE : Fintype.card E = Fintype.card F ^ 2) :
    (xSet p F E hE).IsTypeIIPDS
      (p ^ (2 * m))
      (p ^ (2 * m - 1) - p ^ (m - 1) * (p - 1) - 1)
      (p ^ (2 * m - 2) - p ^ (m - 1) * (p - 1) - 2)
      (p ^ (2 * m - 2) - p ^ (m - 1)) := by
  have hV : Module.finrank (ZMod p) E = 2 * m := by
    rw [← Module.finrank_mul_finrank (ZMod p) F E, finrank_zmod_eq_of_card_eq_pow F hF,
      finrank_eq_two_of_card_sq hE, mul_comm]
  have hres := maTheorem_neg (quadFormTraceNorm p F E hE)
    (nondegenerate_quadFormTraceNorm_of_odd hp hm hF hE) hm hV
    (quadFormTraceNorm_finiteQuadricSign hE)
  simpa only [ZMod.card p, xSet_def] using hres

/-- When `m = 1` (`Fintype.card F = p`), `quadFormTraceNorm p F E hE` is anisotropic in
dimension `2` with sign `-1`, so `xSet p F E hE = ∅` is a degenerate Type II
`(p ^ 2, 0, 0, 0)`-PDS. -/
theorem xSet_eq_empty_of_finrank_one {p : ℕ} [Fact p.Prime] {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [DecidableEq E] [Algebra (ZMod p) F] [Algebra F E]
    [Algebra (ZMod p) E] [IsScalarTower (ZMod p) F E] (hF : Fintype.card F = p)
    (hE : Fintype.card E = Fintype.card F ^ 2) :
    xSet p F E hE = ∅ ∧ (xSet p F E hE).IsTypeIIPDS (p ^ 2) 0 0 0 := by
  have hF1 : Fintype.card F = p ^ 1 := by rw [hF, pow_one]
  have hV : Module.finrank (ZMod p) E = 2 := by
    rw [← Module.finrank_mul_finrank (ZMod p) F E, finrank_zmod_eq_of_card_eq_pow F hF1,
      finrank_eq_two_of_card_sq hE, one_mul]
  have hres := maTheorem_finrank_two_neg_one (quadFormTraceNorm p F E hE)
    (nondegenerate_quadFormTraceNorm hE) hV (quadFormTraceNorm_finiteQuadricSign hE)
  simpa only [ZMod.card p, xSet_def] using hres

/-- Negative Latin Square parameter verification for `xSet p F E hE` (`main.tex:178`):
for `2 ≤ m` and `Odd p`, `xSet` is a Type II PDS of Negative Latin Square type with
`n = p ^ m` and `r = p ^ (m - 1) - 1`. -/
theorem xSet_isNegativeLatinSquare {p m : ℕ} [Fact p.Prime] {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [DecidableEq E] [Algebra (ZMod p) F] [Algebra F E]
    [Algebra (ZMod p) E] [IsScalarTower (ZMod p) F E] (hp : Odd p) (hm : 2 ≤ m)
    (hF : Fintype.card F = p ^ m) (hE : Fintype.card E = Fintype.card F ^ 2) :
    (xSet p F E hE).IsTypeIIPDS
        (p ^ (2 * m))
        (p ^ (2 * m - 1) - p ^ (m - 1) * (p - 1) - 1)
        (p ^ (2 * m - 2) - p ^ (m - 1) * (p - 1) - 2)
        (p ^ (2 * m - 2) - p ^ (m - 1)) ∧
      IsNegativeLatinSquareParams (p ^ m) (p ^ (m - 1) - 1)
        (p ^ (2 * m))
        (p ^ (2 * m - 1) - p ^ (m - 1) * (p - 1) - 1)
        (p ^ (2 * m - 2) - p ^ (m - 1) * (p - 1) - 2)
        (p ^ (2 * m - 2) - p ^ (m - 1)) := by
  refine ⟨xSet_isTypeIIPDS hp hm hF hE, ?_⟩
  have hp2 : 2 ≤ p := (Fact.out (p := p.Prime)).two_le
  have hp1 : 1 ≤ p := by omega
  have hpm1 : 1 ≤ p ^ (m - 1) := Nat.one_le_pow _ _ hp1
  have hqm1 : p ≤ p ^ (m - 1) := (pow_one p).symm.trans_le (Nat.pow_le_pow_right hp1 (by omega))
  have hqm : p ≤ p ^ m := (pow_one p).symm.trans_le (Nat.pow_le_pow_right hp1 (by omega))
  have hmul1 : p ^ (2 * m - 1) = p ^ (m - 1) * p ^ m := by rw [← pow_add]; congr 1; omega
  have hmul2 : p ^ (2 * m - 2) = p ^ (m - 1) * p ^ (m - 1) := by rw [← pow_add]; congr 1; omega
  have hk1 : p ^ (m - 1) * (p - 1) ≤ p ^ (2 * m - 1) := hmul1 ▸ Nat.mul_le_mul_left _ (by omega)
  have hl1 : p ^ (m - 1) * (p - 1) ≤ p ^ (2 * m - 2) := hmul2 ▸ Nat.mul_le_mul_left _ (by omega)
  have hmu1 : p ^ (m - 1) ≤ p ^ (2 * m - 2) := hmul2 ▸ Nat.le_mul_of_pos_right _ (by omega)
  have hk2 : 1 ≤ p ^ (2 * m - 1) - p ^ (m - 1) * (p - 1) := by
    rw [hmul1, ← Nat.mul_sub_left_distrib]; exact Nat.mul_pos hpm1 (by omega)
  have hl2 : 2 ≤ p ^ (2 * m - 2) - p ^ (m - 1) * (p - 1) := by
    rw [hmul2, ← Nat.mul_sub_left_distrib]
    exact (mul_one 2).symm.trans_le (Nat.mul_le_mul (by omega) (by omega))
  have hpmZ : (p : ℤ) ^ m = (p : ℤ) * (p : ℤ) ^ (m - 1) := by rw [← pow_succ']; congr 1; omega
  have hmul1Z : (p : ℤ) ^ (2 * m - 1) = (p : ℤ) ^ (m - 1) * (p : ℤ) ^ m := by
    rw [← pow_add]; congr 1; omega
  have hmul2Z : (p : ℤ) ^ (2 * m - 2) = (p : ℤ) ^ (m - 1) * (p : ℤ) ^ (m - 1) := by
    rw [← pow_add]; congr 1; omega
  refine ⟨by rw [← pow_mul, mul_comm m 2], Int.natCast_inj.mp ?_, ?_, Int.natCast_inj.mp ?_⟩
  · zify [hk1, hk2, hp1, hpm1]; rw [hmul1Z, hpmZ]; ring
  · zify [hl1, hl2, hp1, hpm1]; rw [hmul2Z, hpmZ]; ring
  · zify [hmu1, hpm1]; rw [hmul2Z]; ring

end TraceNormAndMa

end Papers.arxiv_2311_00512

end
