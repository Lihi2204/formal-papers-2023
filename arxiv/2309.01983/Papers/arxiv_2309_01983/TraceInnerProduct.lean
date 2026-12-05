module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Md Ajaharul Hossain and Ramakrishna Bandi, "Quaternary Conjucyclic Codes with an Application to
EAQEC Codes", arXiv:2309.01983 (v1, 2023-09-05), https://arxiv.org/abs/2309.01983. Original paper
copyright (c) 2023 Md Ajaharul Hossain and Ramakrishna Bandi, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.Finite.Trace
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.FieldTheory.Finite.Four
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.Hexacode.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Quaternary Field Conjugation, Trace Inner Product, and Additive Codes

This module formalizes Section 2 (`\label{Sec.2}`) of Md Ajaharul Hossain and Ramakrishna Bandi,
*"Quaternary Conjucyclic Codes with an Application to EAQEC Codes"* (`arXiv:2309.01983v1`),
developing conjugation, absolute trace, trace inner product, trace duality, and matrix trace
multiplication for additive codes over a finite field of order four.

## Main declarations

* `Papers.«arxiv-2309.01983».conj`: the Frobenius conjugation automorphism `x ↦ x ^ 2` on a field
  `F` of order four.
* `Papers.«arxiv-2309.01983».traceInner`, `Papers.«arxiv-2309.01983».traceInnerBilin`,
  `Papers.«arxiv-2309.01983».traceDual`: the binary-valued trace inner product
  `⟨a, b⟩ = Tr(a ⬝ᵥ b)` on `Fin n → F` and the trace dual `C.traceDual` of an additive code
  `C : Submodule (ZMod 2) (Fin n → F)`.
* `Papers.«arxiv-2309.01983».IsTraceSelfOrthogonal`, `Papers.«arxiv-2309.01983».IsTraceSelfDual`,
  `Papers.«arxiv-2309.01983».IsACP`, `Papers.«arxiv-2309.01983».IsACD`: self-orthogonality,
  self-duality, additive complementary pairs (ACP), and additive complementary trace dual (ACD)
  codes.
* `Papers.«arxiv-2309.01983».conjMatrix`, `Papers.«arxiv-2309.01983».traceMatrix`,
  `Papers.«arxiv-2309.01983».traceMul`: entrywise conjugation, entrywise trace, and trace matrix
  multiplication `A ⊙_Tr B = Tr(A * B)`.
* `Papers.«arxiv-2309.01983».traceInner_map_zmodTwo` (`\label{tvproduct}`),
  `Papers.«arxiv-2309.01983».traceMul_map_zmodTwo_right` and
  `Papers.«arxiv-2309.01983».traceMul_mul_map_zmodTwo_right` (`\label{tmproduct}`): mixed
  quaternary-binary trace product identities.
* `Papers.«arxiv-2309.01983».isACD_iff_det_traceMul_ne_zero` (`\label{actdc}`) and
  `Papers.«arxiv-2309.01983».IsAdditiveGeneratorMatrix.isACD_iff_det_traceMul_ne_zero`: determinant
  characterization of ACD codes.
* `Papers.«arxiv-2309.01983».traceDual_le_iff_traceMul_eq_zero`,
  `Papers.«arxiv-2309.01983».le_traceDual_iff_traceMul_eq_zero`,
  `Papers.«arxiv-2309.01983».eq_traceDual_iff_traceMul_eq_zero` (`\label{dualc}`): generator and
  parity-check criteria for dual containment, self-orthogonality, and self-duality.
* `Papers.«arxiv-2309.01983».example1Code`: concrete `(3, 2^4)` dual-containing additive code
  witness over `GaloisField 2 2`.

## Source correspondence

* `acc_code.tex` (`arXiv:2309.01983v1`), Section 2
  (`\label{Sec.2}`, lines 148–235).
-/

@[expose] public section

namespace Papers.arxiv_2309_01983

open Matrix Finset

/-! ### Conjugation and trace on a field of order four -/

section FieldOfOrderFour

variable {F : Type*} [Field F]

private lemma pow_four_eq_self_of_natCard_eq_four (hF : Nat.card F = 4) (x : F) :
    x ^ 4 = x := by
  have hfin : Finite F := Nat.finite_of_card_ne_zero (by omega)
  let _ := @Fintype.ofFinite F hfin
  have hcard : @Fintype.card F (@Fintype.ofFinite F hfin) = 4 :=
    (@Nat.card_eq_fintype_card F (@Fintype.ofFinite F hfin)).symm.trans hF
  calc
    x ^ 4 = x ^ (@Fintype.card F (@Fintype.ofFinite F hfin)) := by rw [hcard]
    _ = x := @FiniteField.pow_card F _ (@Fintype.ofFinite F hfin) x

/-- Frobenius conjugation `x ↦ x ^ 2` on a field `F` of order four. -/
def conj (hF : Nat.card F = 4) : F ≃+* F where
  toFun x := x ^ 2
  invFun x := x ^ 2
  left_inv x := by
    calc
      (x ^ 2) ^ 2 = x ^ 4 := by ring
      _ = x := pow_four_eq_self_of_natCard_eq_four hF x
  right_inv x := by
    calc
      (x ^ 2) ^ 2 = x ^ 4 := by ring
      _ = x := pow_four_eq_self_of_natCard_eq_four hF x
  map_mul' x y := mul_pow x y 2
  map_add' x y := by
    have : Finite F := Nat.finite_of_card_ne_zero (by omega)
    have h2 : (2 : F) = 0 := TauCeti.two_eq_zero_of_natCard_eq_four hF
    calc
      (x + y) ^ 2 = x ^ 2 + 2 * x * y + y ^ 2 := by ring
      _ = x ^ 2 + y ^ 2 := by rw [h2, zero_mul, zero_mul, add_zero]

/-- Defining equation for `conj`. -/
theorem conj_def (hF : Nat.card F = 4) :
    (conj hF : F → F) = fun x ↦ x ^ 2 := rfl

/-- Evaluation of Frobenius conjugation `conj`. -/
@[simp, grind =]
theorem conj_apply (hF : Nat.card F = 4) (x : F) : conj hF x = x ^ 2 := rfl

/-- Conjugation on a field of order four is an involution. -/
theorem conj_involutive (hF : Nat.card F = 4) : Function.Involutive (conj hF) :=
  (conj hF).left_inv

/-- Double conjugation returns the original element. -/
theorem conj_conj (hF : Nat.card F = 4) (x : F) : conj hF (conj hF x) = x :=
  conj_involutive hF x

/-- Conjugation sends a root `ω` of `X ^ 2 + X + 1` to `ω ^ 2`. -/
theorem conj_root (hF : Nat.card F = 4) {ω : F} : conj hF ω = ω ^ 2 := rfl

/-- Conjugation sends `ω ^ 2` back to `ω` when `ω ^ 2 + ω + 1 = 0`. -/
theorem conj_root_sq (hF : Nat.card F = 4) {ω : F} (hω : ω ^ 2 + ω + 1 = 0) :
    conj hF (ω ^ 2) = ω := by
  have h3 : ω ^ 3 = 1 := TauCeti.pow_three_eq_one_of_sq_add_self_add_one_eq_zero hω
  calc
    conj hF (ω ^ 2) = ω ^ 4 := by rw [conj_apply]; ring
    _ = ω ^ 3 * ω := by ring
    _ = ω := by rw [h3, one_mul]

/-- If `ω ^ 2 + ω + 1 = 0` in a field of order four, then `ω + 1 = ω ^ 2`. -/
theorem root_add_one_eq_sq (hF : Nat.card F = 4) {ω : F} (hω : ω ^ 2 + ω + 1 = 0) :
    ω + 1 = ω ^ 2 := by
  have : Finite F := Nat.finite_of_card_ne_zero (by omega)
  have h2 : (2 : F) = 0 := TauCeti.two_eq_zero_of_natCard_eq_four hF
  linear_combination hω - ω ^ 2 * h2

section AlgebraZModTwo

variable [Algebra (ZMod 2) F]

/-- In a field of order four, `x + conj hF x` equals the embedded binary trace of `x`. -/
theorem add_conj_eq_algebraMap_trace (hF : Nat.card F = 4) (x : F) :
    x + conj hF x = algebraMap (ZMod 2) F (Algebra.trace (ZMod 2) F x) := by
  rw [conj_apply, TauCeti.algebraMap_trace_eq_add_sq_of_natCard_eq_four hF x]

/-- The trace of `1` in a field of order four is `0`. -/
@[simp]
theorem trace_one_eq_zero (hF : Nat.card F = 4) :
    Algebra.trace (ZMod 2) F 1 = 0 := by
  have : Finite F := Nat.finite_of_card_ne_zero (by omega)
  apply RingHom.injective (algebraMap (ZMod 2) F)
  rw [TauCeti.algebraMap_trace_eq_add_sq_of_natCard_eq_four hF 1, map_zero, one_pow]
  simpa only [one_add_one_eq_two] using TauCeti.two_eq_zero_of_natCard_eq_four hF

/-- The trace of any element from the prime subfield `ZMod 2` vanishes. -/
theorem trace_algebraMap_eq_zero (hF : Nat.card F = 4) (a : ZMod 2) :
    Algebra.trace (ZMod 2) F (algebraMap (ZMod 2) F a) = 0 := by
  have hcases : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  rcases hcases a with rfl | rfl
  · simp
  · simp [trace_one_eq_zero hF]

/-- The trace of a primitive root `ω` of `X ^ 2 + X + 1` in a field of order four is `1`. -/
theorem trace_root_eq_one (hF : Nat.card F = 4) {ω : F} (hω : ω ^ 2 + ω + 1 = 0) :
    Algebra.trace (ZMod 2) F ω = 1 := by
  have : Finite F := Nat.finite_of_card_ne_zero (by omega)
  apply RingHom.injective (algebraMap (ZMod 2) F)
  rw [TauCeti.algebraMap_trace_eq_add_sq_of_natCard_eq_four hF ω, map_one]
  have h2 : (2 : F) = 0 := TauCeti.two_eq_zero_of_natCard_eq_four hF
  linear_combination hω - 1 * h2

/-- Conjugation preserves the binary trace on a field of order four. -/
theorem trace_conj (hF : Nat.card F = 4) (x : F) :
    Algebra.trace (ZMod 2) F (conj hF x) = Algebra.trace (ZMod 2) F x := by
  apply RingHom.injective (algebraMap (ZMod 2) F)
  rw [← add_conj_eq_algebraMap_trace hF, ← add_conj_eq_algebraMap_trace hF, conj_conj, add_comm]

/-- The trace pairing `(x, y) ↦ Tr(x * y)` on a field of order four is nondegenerate. -/
theorem exists_trace_mul_ne_zero (hF : Nat.card F = 4) {x : F} (hx : x ≠ 0) :
    ∃ y : F, Algebra.trace (ZMod 2) F (x * y) ≠ 0 := by
  obtain ⟨ω, hω⟩ := TauCeti.exists_sq_add_self_add_one_eq_zero_of_natCard_eq_four hF
  refine ⟨x⁻¹ * ω, ?_⟩
  rw [← mul_assoc, mul_inv_cancel₀ hx, one_mul, trace_root_eq_one hF hω]
  exact one_ne_zero

/-- The `ZMod 2`-dimension of a field of order four is `2`. -/
theorem finrank_eq_two (hF : Nat.card F = 4) :
    Module.finrank (ZMod 2) F = 2 := by
  have hfin : Finite F := Nat.finite_of_card_ne_zero (by omega)
  let _ := @Fintype.ofFinite F hfin
  have hcard := Module.card_eq_pow_finrank (K := ZMod 2) (V := F)
  rw [ZMod.card, ← Nat.card_eq_fintype_card, hF] at hcard
  exact Nat.pow_right_injective le_rfl (hcard.symm.trans (by norm_num))

private lemma moduleFinite_of_natCard_eq_four (hF : Nat.card F = 4) :
    Module.Finite (ZMod 2) F := by
  have : Finite F := Nat.finite_of_card_ne_zero (by omega)
  exact Module.Finite.of_finite

end AlgebraZModTwo

end FieldOfOrderFour

/-! ### Additive codes, trace inner product, and trace duality -/

noncomputable section TraceDuality

variable {F : Type*} [Field F] [Algebra (ZMod 2) F]

/-- Order isomorphism between `ZMod 2`-subspaces of `Fin n → F` and additive subgroups
(`TauCeti.AdditiveCode F (Fin n)`). -/
def additiveCodeOrderIso (n : ℕ) :
    Submodule (ZMod 2) (Fin n → F) ≃o TauCeti.AdditiveCode F (Fin n) where
  toFun C := C.toAddSubgroup
  invFun C := C.toZModSubmodule 2
  left_inv C := by ext x; rfl
  right_inv C := by ext x; rfl
  map_rel_iff' := Iff.rfl

/-- An additive code of `ZMod 2`-dimension `k` over a finite field of characteristic `2` has
cardinality `2 ^ k`. -/
theorem natCard_additiveCode_eq_two_pow_finrank (hF : Nat.card F = 4) {n : ℕ}
    (C : Submodule (ZMod 2) (Fin n → F)) :
    Nat.card C = 2 ^ Module.finrank (ZMod 2) C := by
  have := moduleFinite_of_natCard_eq_four hF
  have hcard := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := C)
  rwa [Nat.card_zmod] at hcard

/-- The trace inner product `⟨a, b⟩ = Tr(a ⬝ᵥ b)` of two vectors in `Fin n → F`. -/
def traceInner {n : ℕ} (a b : Fin n → F) : ZMod 2 :=
  Algebra.trace (ZMod 2) F (a ⬝ᵥ b)

/-- Defining equation for `traceInner`. -/
theorem traceInner_def {n : ℕ} (a b : Fin n → F) :
    traceInner a b = Algebra.trace (ZMod 2) F (a ⬝ᵥ b) := rfl

/-- The trace inner product is symmetric. -/
theorem traceInner_comm {n : ℕ} (a b : Fin n → F) :
    traceInner a b = traceInner b a := by
  rw [traceInner_def, traceInner_def, dotProduct_comm]

/-- The trace inner product is zero when the first argument is zero. -/
@[simp]
theorem traceInner_zero_left {n : ℕ} (b : Fin n → F) :
    traceInner (0 : Fin n → F) b = 0 := by
  rw [traceInner_def, zero_dotProduct, map_zero]

/-- The trace inner product is zero when the second argument is zero. -/
@[simp]
theorem traceInner_zero_right {n : ℕ} (a : Fin n → F) :
    traceInner a (0 : Fin n → F) = 0 := by
  rw [traceInner_def, dotProduct_zero, map_zero]

/-- The trace inner product is additive in its first argument. -/
@[simp]
theorem traceInner_add_left {n : ℕ} (a₁ a₂ b : Fin n → F) :
    traceInner (a₁ + a₂) b = traceInner a₁ b + traceInner a₂ b := by
  rw [traceInner_def, add_dotProduct, map_add]
  rfl

/-- The trace inner product is additive in its second argument. -/
@[simp]
theorem traceInner_add_right {n : ℕ} (a b₁ b₂ : Fin n → F) :
    traceInner a (b₁ + b₂) = traceInner a b₁ + traceInner a b₂ := by
  rw [traceInner_def, dotProduct_add, map_add]
  rfl

/-- The trace inner product is `ZMod 2`-homogeneous in its first argument. -/
@[simp]
theorem traceInner_smul_left {n : ℕ} (c : ZMod 2) (a b : Fin n → F) :
    traceInner (c • a) b = c * traceInner a b := by
  rw [traceInner_def, smul_dotProduct, map_smul, smul_eq_mul]
  rfl

/-- The trace inner product is `ZMod 2`-homogeneous in its second argument. -/
@[simp]
theorem traceInner_smul_right {n : ℕ} (c : ZMod 2) (a b : Fin n → F) :
    traceInner a (c • b) = c * traceInner a b := by
  rw [traceInner_def, dotProduct_smul, map_smul, smul_eq_mul]
  rfl

/-- The trace inner product as a `ZMod 2`-bilinear form on `Fin n → F`. -/
def traceInnerBilin (n : ℕ) : LinearMap.BilinForm (ZMod 2) (Fin n → F) :=
  LinearMap.mk₂ (ZMod 2) traceInner
    traceInner_add_left traceInner_smul_left traceInner_add_right traceInner_smul_right

/-- Evaluation of `traceInnerBilin`. -/
@[simp, grind =]
theorem traceInnerBilin_apply {n : ℕ} (a b : Fin n → F) :
    traceInnerBilin (F := F) n a b = traceInner a b := rfl

/-- `traceInnerBilin` is symmetric. -/
theorem isSymm_traceInnerBilin (n : ℕ) : (traceInnerBilin (F := F) n).IsSymm :=
  ⟨fun x y ↦ traceInner_comm x y⟩

/-- `traceInnerBilin` is nondegenerate when `F` has order four. -/
theorem nondegenerate_traceInnerBilin (hF : Nat.card F = 4) (n : ℕ) :
    (traceInnerBilin (F := F) n).Nondegenerate := by
  have := moduleFinite_of_natCard_eq_four hF
  rw [LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  rw [LinearMap.mem_ker] at hx
  ext i
  by_contra hxi
  obtain ⟨y, hy⟩ := exists_trace_mul_ne_zero hF hxi
  have hdot : x ⬝ᵥ Pi.single i y = x i * y := by
    rw [dotProduct, Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have h0 := DFunLike.congr_fun hx (Pi.single i y)
  rw [LinearMap.zero_apply, traceInnerBilin_apply, traceInner_def, hdot] at h0
  exact hy h0

/-- The trace dual `C^{\perp_{Tr}}` of an additive code `C : Submodule (ZMod 2) (Fin n → F)`. -/
def traceDual {n : ℕ} (C : Submodule (ZMod 2) (Fin n → F)) :
    Submodule (ZMod 2) (Fin n → F) :=
  (traceInnerBilin (F := F) n).orthogonal C

/-- Defining equation for `traceDual`. -/
theorem traceDual_def {n : ℕ} (C : Submodule (ZMod 2) (Fin n → F)) :
    traceDual C = (traceInnerBilin (F := F) n).orthogonal C := rfl

/-- Membership in `traceDual C` means vanishing of `traceInner` against every codeword of `C`. -/
@[simp, grind =]
theorem mem_traceDual {n : ℕ} {C : Submodule (ZMod 2) (Fin n → F)} {x : Fin n → F} :
    x ∈ traceDual C ↔ ∀ c ∈ C, traceInner x c = 0 := by
  simp only [traceDual_def, LinearMap.BilinForm.mem_orthogonal_iff, traceInnerBilin_apply]
  constructor <;> intro h c hc
  · rw [traceInner_comm]
    exact h c hc
  · rw [traceInner_comm]
    exact h c hc

/-- A word lies in `traceDual (Submodule.span (ZMod 2) s)` iff it is trace-orthogonal to `s`. -/
@[simp high]
theorem mem_traceDual_span {n : ℕ} {s : Set (Fin n → F)} {x : Fin n → F} :
    x ∈ traceDual (Submodule.span (ZMod 2) s) ↔ ∀ ⦃c⦄, c ∈ s → traceInner x c = 0 := by
  simp only [traceDual_def, LinearMap.BilinForm.orthogonal, Submodule.mem_orthogonalBilin_span,
    traceInnerBilin_apply]
  constructor <;> intro h c hc
  · rw [traceInner_comm]
    exact h hc
  · rw [traceInner_comm]
    exact h hc

/-- Trace duality reverses inclusions. -/
theorem traceDual_antitone (n : ℕ) : Antitone (traceDual (F := F) (n := n)) :=
  fun _ _ h ↦ LinearMap.BilinForm.orthogonal_le h

/-- The trace dual of `⊥` is `⊤`. -/
@[simp]
theorem traceDual_bot (n : ℕ) : traceDual (⊥ : Submodule (ZMod 2) (Fin n → F)) = ⊤ := by
  ext x
  simp

/-- The trace dual of `⊤` is `⊥` when `F` has order four. -/
@[simp]
theorem traceDual_top (hF : Nat.card F = 4) (n : ℕ) :
    traceDual (⊤ : Submodule (ZMod 2) (Fin n → F)) = ⊥ :=
  LinearMap.BilinForm.orthogonal_top_eq_bot (nondegenerate_traceInnerBilin hF n)

/-- Taking the trace dual twice recovers the original additive code:
`(C^{\perp_{Tr}})^{\perp_{Tr}} = C`. -/
@[simp]
theorem traceDual_traceDual (hF : Nat.card F = 4) {n : ℕ} (C : Submodule (ZMod 2) (Fin n → F)) :
    traceDual (traceDual C) = C := by
  have := moduleFinite_of_natCard_eq_four hF
  exact LinearMap.BilinForm.orthogonal_orthogonal (nondegenerate_traceInnerBilin hF n)
    (isSymm_traceInnerBilin n).isRefl C

/-- Trace duality is injective when `F` has order four. -/
theorem traceDual_injective (hF : Nat.card F = 4) (n : ℕ) :
    Function.Injective (traceDual (F := F) (n := n)) := by
  intro C D h
  simpa only [traceDual_traceDual hF] using congrArg traceDual h

/-- Trace dual of a supremum is the infimum of the trace duals. -/
@[simp]
theorem traceDual_sup {n : ℕ} (C D : Submodule (ZMod 2) (Fin n → F)) :
    traceDual (C ⊔ D) = traceDual C ⊓ traceDual D :=
  Submodule.orthogonalBilin_sup C D

/-- Trace dual of an infimum is the supremum of the trace duals when `F` has order four. -/
@[simp]
theorem traceDual_inf (hF : Nat.card F = 4) {n : ℕ} (C D : Submodule (ZMod 2) (Fin n → F)) :
    traceDual (C ⊓ D) = traceDual C ⊔ traceDual D := by
  apply traceDual_injective hF
  simp only [traceDual_traceDual hF, traceDual_sup]

/-- The `ZMod 2`-dimensions of an additive code `C` and its trace dual `C^{\perp_{Tr}}` sum to
`2 * n`. -/
theorem finrank_add_finrank_traceDual (hF : Nat.card F = 4) {n : ℕ}
    (C : Submodule (ZMod 2) (Fin n → F)) :
    Module.finrank (ZMod 2) C + Module.finrank (ZMod 2) (traceDual C) = 2 * n := by
  have := moduleFinite_of_natCard_eq_four hF
  have hdual := LinearMap.BilinForm.finrank_add_finrank_orthogonal'
    (B := traceInnerBilin (F := F) n) C
  rw [(nondegenerate_traceInnerBilin hF n).ker_eq_bot, inf_bot_eq, finrank_bot, add_zero,
    Module.finrank_pi_fintype, Finset.sum_const, Finset.card_fin, smul_eq_mul,
    finrank_eq_two hF, mul_comm] at hdual
  exact hdual

/-- The cardinalities of an additive code `C` and its trace dual `C^{\perp_{Tr}}` multiply to
`4 ^ n`. -/
theorem natCard_mul_natCard_traceDual (hF : Nat.card F = 4) {n : ℕ}
    (C : Submodule (ZMod 2) (Fin n → F)) :
    Nat.card C * Nat.card (traceDual C) = 4 ^ n := by
  rw [natCard_additiveCode_eq_two_pow_finrank hF, natCard_additiveCode_eq_two_pow_finrank hF,
    ← pow_add, finrank_add_finrank_traceDual hF, pow_mul]
  norm_num

/-- An additive code `C` is trace self-orthogonal if `C ⊆ C^{\perp_{Tr}}`. -/
def IsTraceSelfOrthogonal {n : ℕ} (C : Submodule (ZMod 2) (Fin n → F)) : Prop :=
  C ≤ traceDual C

/-- Definitional unfolding for `IsTraceSelfOrthogonal`. -/
theorem isTraceSelfOrthogonal_def {n : ℕ} {C : Submodule (ZMod 2) (Fin n → F)} :
    IsTraceSelfOrthogonal C ↔ C ≤ traceDual C := Iff.rfl

/-- Pointwise characterization of trace self-orthogonality. -/
@[simp, grind =]
theorem isTraceSelfOrthogonal_iff {n : ℕ} {C : Submodule (ZMod 2) (Fin n → F)} :
    IsTraceSelfOrthogonal C ↔ ∀ x ∈ C, ∀ y ∈ C, traceInner x y = 0 := by
  rw [isTraceSelfOrthogonal_def]
  constructor
  · intro h x hx y hy
    exact (mem_traceDual.mp (h hx)) y hy
  · intro h x hx
    exact mem_traceDual.mpr (fun y hy ↦ h x hx y hy)

/-- An additive code `C` is trace self-dual if `C = C^{\perp_{Tr}}`. -/
def IsTraceSelfDual {n : ℕ} (C : Submodule (ZMod 2) (Fin n → F)) : Prop :=
  C = traceDual C

/-- Definitional unfolding for `IsTraceSelfDual`. -/
theorem isTraceSelfDual_def {n : ℕ} {C : Submodule (ZMod 2) (Fin n → F)} :
    IsTraceSelfDual C ↔ C = traceDual C := Iff.rfl

/-- Two additive codes `C₁` and `C₂` form an additive complementary pair (ACP) if `C₁ ⊓ C₂ = ⊥`
and `C₁ ⊔ C₂ = ⊤` (equivalently `IsCompl C₁ C₂`). -/
def IsACP {n : ℕ} (C₁ C₂ : Submodule (ZMod 2) (Fin n → F)) : Prop :=
  C₁ ⊓ C₂ = ⊥ ∧ C₁ ⊔ C₂ = ⊤

/-- Definitional unfolding for `IsACP`. -/
theorem isACP_def {n : ℕ} {C₁ C₂ : Submodule (ZMod 2) (Fin n → F)} :
    IsACP C₁ C₂ ↔ C₁ ⊓ C₂ = ⊥ ∧ C₁ ⊔ C₂ = ⊤ := Iff.rfl

/-- An additive complementary pair is equivalent to lattice complementarity `IsCompl C₁ C₂`. -/
theorem isACP_iff_isCompl {n : ℕ} {C₁ C₂ : Submodule (ZMod 2) (Fin n → F)} :
    IsACP C₁ C₂ ↔ IsCompl C₁ C₂ := by
  rw [isACP_def, isCompl_iff, disjoint_iff, codisjoint_iff]

/-- An additive code `C` is an additive complementary dual (ACD) code with respect to the trace
dual if `C ⊓ C^{\perp_{Tr}} = ⊥`. -/
def IsACD {n : ℕ} (C : Submodule (ZMod 2) (Fin n → F)) : Prop :=
  C ⊓ traceDual C = ⊥

/-- Definitional unfolding for `IsACD`. -/
theorem isACD_def {n : ℕ} {C : Submodule (ZMod 2) (Fin n → F)} :
    IsACD C ↔ C ⊓ traceDual C = ⊥ := Iff.rfl

/-- Over a field of order four, `C` is ACD if and only if `(C, C^{\perp_{Tr}})` is an ACP. -/
theorem isACD_iff_isACP (hF : Nat.card F = 4) {n : ℕ} (C : Submodule (ZMod 2) (Fin n → F)) :
    IsACD C ↔ IsACP C (traceDual C) := by
  have := moduleFinite_of_natCard_eq_four hF
  rw [isACD_def, isACP_def]
  refine ⟨fun hinf ↦ ⟨hinf, ?_⟩, And.left⟩
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq C (traceDual C)
  rw [finrank_add_finrank_traceDual hF C, hinf, finrank_bot, add_zero] at hsum
  apply Submodule.eq_top_of_finrank_eq
  rw [hsum, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_fin, smul_eq_mul,
    finrank_eq_two hF, mul_comm]

end TraceDuality

/-! ### Vector/matrix trace operations and trace multiplication -/

noncomputable section TraceOperations

variable {F : Type*} [Field F]

/-- Coordinatewise conjugation of a vector in `Fin n → F`. -/
def conjVec (hF : Nat.card F = 4) {n : ℕ} (a : Fin n → F) : Fin n → F :=
  fun i ↦ conj hF (a i)

/-- Coordinate evaluation of `conjVec`. -/
@[simp, grind =]
theorem conjVec_apply (hF : Nat.card F = 4) {n : ℕ} (a : Fin n → F) (i : Fin n) :
    conjVec hF a i = conj hF (a i) := rfl

/-- Entrywise conjugation of a matrix over `F`. -/
def conjMatrix {m n : Type*} (hF : Nat.card F = 4) (A : Matrix m n F) : Matrix m n F :=
  A.map (conj hF)

/-- Entry evaluation of `conjMatrix`. -/
@[simp, grind =]
theorem conjMatrix_apply {m n : Type*} (hF : Nat.card F = 4) (A : Matrix m n F) (i : m) (j : n) :
    conjMatrix hF A i j = conj hF (A i j) := rfl

variable [Algebra (ZMod 2) F]

/-- Coordinatewise trace of a vector in `Fin n → F`. -/
def traceVec {n : ℕ} (a : Fin n → F) : Fin n → ZMod 2 :=
  fun i ↦ Algebra.trace (ZMod 2) F (a i)

/-- Coordinate evaluation of `traceVec`. -/
@[simp, grind =]
theorem traceVec_apply {n : ℕ} (a : Fin n → F) (i : Fin n) :
    traceVec a i = Algebra.trace (ZMod 2) F (a i) := rfl

/-- `traceVec` is `ZMod 2`-linear. -/
def traceVecLinearMap (n : ℕ) : (Fin n → F) →ₗ[ZMod 2] (Fin n → ZMod 2) where
  toFun := traceVec
  map_add' a b := funext fun i ↦ map_add (Algebra.trace (ZMod 2) F) (a i) (b i)
  map_smul' c a := funext fun i ↦ map_smul (Algebra.trace (ZMod 2) F) c (a i)

/-- Evaluation of `traceVecLinearMap`. -/
@[simp, grind =]
theorem traceVecLinearMap_apply {n : ℕ} (a : Fin n → F) :
    traceVecLinearMap (F := F) n a = traceVec a := rfl

/-- Entrywise trace of a matrix over `F`. -/
def traceMatrix {m n : Type*} (A : Matrix m n F) : Matrix m n (ZMod 2) :=
  A.map (Algebra.trace (ZMod 2) F)

/-- Entry evaluation of `traceMatrix`. -/
@[simp, grind =]
theorem traceMatrix_apply {m n : Type*} (A : Matrix m n F) (i : m) (j : n) :
    traceMatrix A i j = Algebra.trace (ZMod 2) F (A i j) := rfl

/-- Trace multiplication `A ⊙_Tr B = Tr(A * B)` of two matrices over `F`. -/
def traceMul {m l n : Type*} [Fintype l] (A : Matrix m l F) (B : Matrix l n F) :
    Matrix m n (ZMod 2) :=
  traceMatrix (A * B)

/-- Defining equation for `traceMul`. -/
theorem traceMul_def {m l n : Type*} [Fintype l] (A : Matrix m l F) (B : Matrix l n F) :
    traceMul A B = traceMatrix (A * B) := rfl

/-- Entrywise evaluation of `traceMul`. -/
@[simp, grind =]
theorem traceMul_apply {m l n : Type*} [Fintype l] (A : Matrix m l F) (B : Matrix l n F)
    (i : m) (j : n) :
    traceMul A B i j = Algebra.trace (ZMod 2) F ((A * B) i j) := rfl

/-- In terms of `traceInner`, `(traceMul A B) i j = traceInner (A.row i) (B.col j)`. -/
theorem traceMul_apply_eq_traceInner {m l n : ℕ} (A : Matrix (Fin m) (Fin l) F)
    (B : Matrix (Fin l) (Fin n) F) (i : Fin m) (j : Fin n) :
    traceMul A B i j = traceInner (A.row i) (B.col j) := by
  rw [traceMul_apply, Matrix.mul_apply, traceInner_def, dotProduct]
  rfl

/-- **Proposition 1 (`\label{tvproduct}`)**: For `a ∈ F^n` and `b ∈ (ZMod 2)^n` embedded into
`F^n`, `a ⊙_Tr b = Tr(a) ⬝ᵥ b`. -/
theorem traceInner_map_zmodTwo {n : ℕ} (a : Fin n → F) (b : Fin n → ZMod 2) :
    traceInner a (fun i ↦ algebraMap (ZMod 2) F (b i)) = traceVec a ⬝ᵥ b := by
  rw [traceInner_def, dotProduct, dotProduct, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm, traceVec_apply]

/-- **Proposition 2(i) (`\label{tmproduct}`)**: For `A` over `F` and `E` over `ZMod 2` embedded into
`F`, `A ⊙_Tr E = Tr(A) * E`. -/
theorem traceMul_map_zmodTwo_right {m l n : Type*} [Fintype l]
    (A : Matrix m l F) (E : Matrix l n (ZMod 2)) :
    traceMul A (E.map (algebraMap (ZMod 2) F)) = traceMatrix A * E := by
  ext i j
  rw [traceMul_apply, Matrix.mul_apply, Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.map_apply, mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm,
    traceMatrix_apply]

/-- **Proposition 2(ii) (`\label{tmproduct}`)**: For matrices `B, A` over `F` and `E` over
`ZMod 2`, `B ⊙_Tr (A * E) = (B ⊙_Tr A) * E`. -/
theorem traceMul_mul_map_zmodTwo_right {r m l n : Type*} [Fintype m] [Fintype l]
    (B : Matrix r m F) (A : Matrix m l F) (E : Matrix l n (ZMod 2)) :
    traceMul B (A * E.map (algebraMap (ZMod 2) F)) = traceMul B A * E := by
  rw [traceMul_def, ← Matrix.mul_assoc, ← traceMul_def, traceMul_map_zmodTwo_right, traceMul_def]

end TraceOperations

/-! ### Additive generator and parity-check matrices -/

noncomputable section GeneratorParityCheck

variable {F : Type*} [Field F] [Algebra (ZMod 2) F]

/-- `G : Matrix (Fin k) (Fin n) F` is an additive generator matrix of
`C : Submodule (ZMod 2) (Fin n → F)` when its rows form a `ZMod 2`-basis of `C`. -/
def IsAdditiveGeneratorMatrix {k n : ℕ} (C : Submodule (ZMod 2) (Fin n → F))
    (G : Matrix (Fin k) (Fin n) F) : Prop :=
  Submodule.span (ZMod 2) (Set.range G.row) = C ∧ LinearIndependent (ZMod 2) G.row

/-- Definitional unfolding for `IsAdditiveGeneratorMatrix`. -/
theorem isAdditiveGeneratorMatrix_def {k n : ℕ} (C : Submodule (ZMod 2) (Fin n → F))
    (G : Matrix (Fin k) (Fin n) F) :
    IsAdditiveGeneratorMatrix C G ↔
      Submodule.span (ZMod 2) (Set.range G.row) = C ∧ LinearIndependent (ZMod 2) G.row :=
  Iff.rfl

/-- `H : Matrix (Fin m) (Fin n) F` is an additive parity-check matrix of `C` when it is an
additive generator matrix of `C.traceDual`. -/
def IsAdditiveParityCheckMatrix {m n : ℕ} (C : Submodule (ZMod 2) (Fin n → F))
    (H : Matrix (Fin m) (Fin n) F) : Prop :=
  IsAdditiveGeneratorMatrix (traceDual C) H

/-- Definitional unfolding for `IsAdditiveParityCheckMatrix`. -/
theorem isAdditiveParityCheckMatrix_def {m n : ℕ} (C : Submodule (ZMod 2) (Fin n → F))
    (H : Matrix (Fin m) (Fin n) F) :
    IsAdditiveParityCheckMatrix C H ↔ IsAdditiveGeneratorMatrix (traceDual C) H :=
  Iff.rfl

/-- Every additive code `C` over a field of order four admits an additive generator matrix with
`finrank (ZMod 2) C` rows. -/
theorem exists_isAdditiveGeneratorMatrix (hF : Nat.card F = 4) {n : ℕ}
    (C : Submodule (ZMod 2) (Fin n → F)) :
    ∃ G : Matrix (Fin (Module.finrank (ZMod 2) C)) (Fin n) F, IsAdditiveGeneratorMatrix C G := by
  have := moduleFinite_of_natCard_eq_four hF
  let b := Module.finBasis (ZMod 2) C
  refine ⟨Matrix.of fun r ↦ (b r : Fin n → F), ?_, ?_⟩
  · rw [Matrix.row_of]
    exact (Submodule.span_range_subtype_eq_top_iff C fun r ↦ (b r).2).1 b.span_eq
  · rw [Matrix.row_of]
    exact b.linearIndependent.map' (Submodule.subtype C) (Submodule.ker_subtype C)

/-- Every additive code `C` over a field of order four admits an additive parity-check matrix with
`2 * n - finrank (ZMod 2) C` rows. -/
theorem exists_isAdditiveParityCheckMatrix (hF : Nat.card F = 4) {n : ℕ}
    (C : Submodule (ZMod 2) (Fin n → F)) :
    ∃ H : Matrix (Fin (2 * n - Module.finrank (ZMod 2) C)) (Fin n) F,
      IsAdditiveParityCheckMatrix C H := by
  have := moduleFinite_of_natCard_eq_four hF
  have hdim : Module.finrank (ZMod 2) (traceDual C) = 2 * n - Module.finrank (ZMod 2) C := by
    have hsum := finrank_add_finrank_traceDual hF C
    omega
  let b := Module.finBasisOfFinrankEq (ZMod 2) (traceDual C) hdim
  refine ⟨Matrix.of fun r ↦ (b r : Fin n → F), ?_, ?_⟩
  · rw [Matrix.row_of]
    exact (Submodule.span_range_subtype_eq_top_iff (traceDual C) fun r ↦ (b r).2).1 b.span_eq
  · rw [Matrix.row_of]
    exact b.linearIndependent.map' (Submodule.subtype (traceDual C))
      (Submodule.ker_subtype (traceDual C))

private lemma zmod_vecMul_eq_sum {k n : ℕ} (α : Fin k → ZMod 2) (G : Matrix (Fin k) (Fin n) F) :
    (fun i ↦ algebraMap (ZMod 2) F (α i)) ᵥ* G = ∑ i : Fin k, α i • G.row i := by
  ext j
  simp only [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, Matrix.row_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Algebra.smul_def]

/-- If `G` is an additive generator matrix of `C`, then `C` has `ZMod 2`-dimension `k`. -/
theorem IsAdditiveGeneratorMatrix.finrank_eq {k n : ℕ} {C : Submodule (ZMod 2) (Fin n → F)}
    {G : Matrix (Fin k) (Fin n) F} (hG : IsAdditiveGeneratorMatrix C G) :
    Module.finrank (ZMod 2) C = k := by
  rw [← hG.1, finrank_span_eq_card hG.2, Fintype.card_fin]

/-- Membership in `C` via an additive generator matrix `G`. -/
theorem IsAdditiveGeneratorMatrix.mem_iff {k n : ℕ} {C : Submodule (ZMod 2) (Fin n → F)}
    {G : Matrix (Fin k) (Fin n) F} (hG : IsAdditiveGeneratorMatrix C G) (x : Fin n → F) :
    x ∈ C ↔ ∃ α : Fin k → ZMod 2, (fun i ↦ algebraMap (ZMod 2) F (α i)) ᵥ* G = x := by
  rw [← hG.1, Submodule.mem_span_range_iff_exists_fun]
  refine exists_congr fun α ↦ ?_
  rw [zmod_vecMul_eq_sum]

/-- Every row of an additive generator matrix of `C` belongs to `C`. -/
theorem IsAdditiveGeneratorMatrix.row_mem {k n : ℕ} {C : Submodule (ZMod 2) (Fin n → F)}
    {G : Matrix (Fin k) (Fin n) F} (hG : IsAdditiveGeneratorMatrix C G) (i : Fin k) :
    G.row i ∈ C := by
  rw [← hG.1]
  exact Submodule.subset_span (Set.mem_range_self i)

private lemma traceInner_zmod_vecMul {k l n : ℕ} (α : Fin k → ZMod 2) (β : Fin l → ZMod 2)
    (G : Matrix (Fin k) (Fin n) F) (H : Matrix (Fin l) (Fin n) F) :
    traceInner ((fun i ↦ algebraMap (ZMod 2) F (α i)) ᵥ* G)
      ((fun j ↦ algebraMap (ZMod 2) F (β j)) ᵥ* H) =
      (α ᵥ* traceMul G Hᵀ) ⬝ᵥ β := by
  simp only [traceInner_def, dotProduct, Matrix.vecMul, Finset.sum_mul, Finset.mul_sum, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [traceMul_apply, Matrix.mul_apply]
  simp only [Matrix.transpose_apply, map_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hterm : algebraMap (ZMod 2) F (α i) * G i r * (algebraMap (ZMod 2) F (β j) * H j r) =
      (α i * β j) • (G i r * H j r) := by
    rw [Algebra.smul_def, map_mul]
    ring
  rw [hterm, map_smul, smul_eq_mul]
  ring

/-- **Line 161 identity**: If `G` and `H` are generator and parity-check matrices of `C`, then
`G ⊙_Tr Hᵀ = 0`. -/
theorem traceMul_transpose_eq_zero {k m n : ℕ} {C : Submodule (ZMod 2) (Fin n → F)}
    {G : Matrix (Fin k) (Fin n) F} {H : Matrix (Fin m) (Fin n) F}
    (hG : IsAdditiveGeneratorMatrix C G) (hH : IsAdditiveParityCheckMatrix C H) :
    traceMul G Hᵀ = 0 := by
  ext i j
  rw [traceMul_apply_eq_traceInner, Matrix.col_transpose, Matrix.zero_apply, traceInner_comm]
  exact mem_traceDual.mp (hH.row_mem j) (G.row i) (hG.row_mem i)

/-- **Corollary 1 (`\label{actdc}`)**: Let `C` be an additive code with generator matrix `G` and
parity-check matrix `H`. Then `C` is an ACD code if and only if `det (G ⊙_Tr Gᵀ) ≠ 0`. -/
theorem isACD_iff_det_traceMul_ne_zero {k m n : ℕ} {C : Submodule (ZMod 2) (Fin n → F)}
    {G : Matrix (Fin k) (Fin n) F} {H : Matrix (Fin m) (Fin n) F}
    (hG : IsAdditiveGeneratorMatrix C G) (hH : IsAdditiveParityCheckMatrix C H) :
    IsACD C ↔ (traceMul G Gᵀ).det ≠ 0 := by
  have hGH : traceMul G Hᵀ = 0 := traceMul_transpose_eq_zero hG hH
  constructor
  · intro hACD hdet
    obtain ⟨α, hα0, hαmul⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
    have hxC : (fun i ↦ algebraMap (ZMod 2) F (α i)) ᵥ* G ∈ C :=
      (hG.mem_iff _).mpr ⟨α, rfl⟩
    have hxDual : (fun i ↦ algebraMap (ZMod 2) F (α i)) ᵥ* G ∈ traceDual C := by
      rw [mem_traceDual]
      intro y hy
      obtain ⟨v, rfl⟩ := (hG.mem_iff y).mp hy
      rw [traceInner_zmod_vecMul, hαmul, zero_dotProduct]
    have hbot : (fun i ↦ algebraMap (ZMod 2) F (α i)) ᵥ* G = 0 :=
      (Submodule.mem_bot (ZMod 2)).mp ((isACD_def.mp hACD) ▸ ⟨hxC, hxDual⟩)
    rw [zmod_vecMul_eq_sum] at hbot
    exact hα0 (funext fun i ↦ Fintype.linearIndependent_iff.mp hG.2 α hbot i)
  · intro hdet
    rw [isACD_def, eq_bot_iff]
    rintro x ⟨hxC, hxDual⟩
    obtain ⟨α, rfl⟩ := (hG.mem_iff x).mp hxC
    obtain ⟨β, hβ⟩ := (hH.mem_iff _).mp hxDual
    have hvec : α ᵥ* traceMul G Gᵀ = 0 := by
      ext j
      let e : Fin k → ZMod 2 := Pi.single j 1
      have hGG : (α ᵥ* traceMul G Gᵀ) ⬝ᵥ e =
          traceInner ((fun i ↦ algebraMap (ZMod 2) F (α i)) ᵥ* G)
            ((fun r ↦ algebraMap (ZMod 2) F (e r)) ᵥ* G) :=
        (traceInner_zmod_vecMul α e G G).symm
      have hGH0 : (α ᵥ* traceMul G Gᵀ) ⬝ᵥ e = (e ᵥ* traceMul G Hᵀ) ⬝ᵥ β := by
        rw [hGG, ← hβ, traceInner_comm, traceInner_zmod_vecMul]
      rw [hGH, Matrix.vecMul_zero, zero_dotProduct] at hGH0
      simpa [e, dotProduct_single] using hGH0
    have hα : α = 0 := by
      by_contra hα0
      exact hdet (Matrix.exists_vecMul_eq_zero_iff.mp ⟨α, hα0, hvec⟩)
    subst hα
    rw [Submodule.mem_bot]
    ext j
    simp [Matrix.vecMul, dotProduct]

/-- **Corollary 1 (`\label{actdc}`, intrinsic form)**: Over a field of order four, if `G` is an
additive generator matrix of `C`, then `C` is an ACD code iff `det (G ⊙_Tr Gᵀ) ≠ 0`. -/
theorem IsAdditiveGeneratorMatrix.isACD_iff_det_traceMul_ne_zero (hF : Nat.card F = 4) {k n : ℕ}
    {C : Submodule (ZMod 2) (Fin n → F)} {G : Matrix (Fin k) (Fin n) F}
    (hG : IsAdditiveGeneratorMatrix C G) :
    IsACD C ↔ (traceMul G Gᵀ).det ≠ 0 := by
  obtain ⟨H, hH⟩ := exists_isAdditiveParityCheckMatrix hF C
  exact Papers.arxiv_2309_01983.isACD_iff_det_traceMul_ne_zero hG hH

/-- **Proposition 3(2) (`\label{dualc}`)**: `C ≤ C^{\perp_{Tr}}` if and only if `G ⊙_Tr Gᵀ = 0`,
where `G` is a generator matrix of `C`. -/
theorem le_traceDual_iff_traceMul_eq_zero {k n : ℕ} {C : Submodule (ZMod 2) (Fin n → F)}
    {G : Matrix (Fin k) (Fin n) F} (hG : IsAdditiveGeneratorMatrix C G) :
    C ≤ traceDual C ↔ traceMul G Gᵀ = 0 := by
  constructor
  · intro hle
    ext i j
    rw [traceMul_apply_eq_traceInner, Matrix.col_transpose, Matrix.zero_apply]
    exact mem_traceDual.mp (hle (hG.row_mem i)) (G.row j) (hG.row_mem j)
  · intro hzero x hx
    rw [mem_traceDual]
    intro y hy
    obtain ⟨α, rfl⟩ := (hG.mem_iff x).mp hx
    obtain ⟨β, rfl⟩ := (hG.mem_iff y).mp hy
    rw [traceInner_zmod_vecMul, hzero, Matrix.vecMul_zero, zero_dotProduct]

/-- **Proposition 3(1) (`\label{dualc}`)**: Over a field of order four, `C^{\perp_{Tr}} ≤ C` if
and only if `H ⊙_Tr Hᵀ = 0`, where `H` is a parity-check matrix of `C`. -/
theorem traceDual_le_iff_traceMul_eq_zero (hF : Nat.card F = 4) {m n : ℕ}
    {C : Submodule (ZMod 2) (Fin n → F)} {H : Matrix (Fin m) (Fin n) F}
    (hH : IsAdditiveParityCheckMatrix C H) :
    traceDual C ≤ C ↔ traceMul H Hᵀ = 0 := by
  have hle : traceDual C ≤ C ↔ traceDual C ≤ traceDual (traceDual C) := by
    rw [traceDual_traceDual hF]
  rw [hle]
  exact le_traceDual_iff_traceMul_eq_zero hH

/-- **Proposition 3(3) (`\label{dualc}`)**: Over a field of order four, `C = C^{\perp_{Tr}}` if
and only if `G ⊙_Tr Gᵀ = 0` and `H ⊙_Tr Hᵀ = 0`. -/
theorem eq_traceDual_iff_traceMul_eq_zero (hF : Nat.card F = 4) {k m n : ℕ}
    {C : Submodule (ZMod 2) (Fin n → F)} {G : Matrix (Fin k) (Fin n) F}
    {H : Matrix (Fin m) (Fin n) F} (hG : IsAdditiveGeneratorMatrix C G)
    (hH : IsAdditiveParityCheckMatrix C H) :
    C = traceDual C ↔ traceMul G Gᵀ = 0 ∧ traceMul H Hᵀ = 0 := by
  rw [le_antisymm_iff, le_traceDual_iff_traceMul_eq_zero hG,
    traceDual_le_iff_traceMul_eq_zero hF hH]

end GeneratorParityCheck

/-! ### Example 1: A `(3, 2^4)` dual-containing additive code over `GF(4)` -/

noncomputable section ExampleOne

private lemma hF4 : Nat.card (GaloisField 2 2) = 4 := GaloisField.card 2 2 (by decide)

private lemma hω4 :
    TauCeti.Hexacode.omega ^ 2 + TauCeti.Hexacode.omega + 1 = 0 :=
  TauCeti.Hexacode.omega_sq_add_omega_add_one

private lemma linearIndependent_one_root {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {ω : F} (hω : ω ^ 2 + ω + 1 = 0) (a b : ZMod 2)
    (hab : a • (1 : F) + b • ω = 0) : a = 0 ∧ b = 0 := by
  have hcases : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  have hω0 : ω ≠ 0 := by rintro rfl; simp at hω
  have hω1 : ω + 1 ≠ 0 := by
    intro h
    have hsq : ω ^ 2 = 0 := by linear_combination hω - h
    exact hω0 (sq_eq_zero_iff.mp hsq)
  rcases hcases a with rfl | rfl <;> rcases hcases b with rfl | rfl
  · exact ⟨rfl, rfl⟩
  · simp only [zero_smul, zero_add, one_smul] at hab
    exact absurd hab hω0
  · simp only [one_smul, zero_smul, add_zero] at hab
    exact absurd hab one_ne_zero
  · simp only [one_smul] at hab
    rw [add_comm] at hab
    exact absurd hab hω1

/-- Generator matrix `G` (transposed from display) of the `(3, 2^4)` additive code in Example 1.
-/
def example1GenMatrix : Matrix (Fin 4) (Fin 3) (GaloisField 2 2) :=
  Matrix.of fun i j ↦
    let ω := TauCeti.Hexacode.omega
    match i, j with
    | 0, 0 => ω ^ 2 | 0, 1 => ω ^ 2 | 0, 2 => ω ^ 2
    | 1, 0 => ω     | 1, 1 => ω ^ 2 | 1, 2 => ω ^ 2
    | 2, 0 => ω     | 2, 1 => ω     | 2, 2 => ω ^ 2
    | 3, 0 => ω     | 3, 1 => ω     | 3, 2 => ω

/-- Parity-check matrix `H` of the `(3, 2^4)` additive code in Example 1. -/
def example1ParityMatrix : Matrix (Fin 2) (Fin 3) (GaloisField 2 2) :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => 0
    | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 1

/-- The `(3, 2^4)` additive code `C` of Example 1 (`\label{Sec.2}`). -/
def example1Code : Submodule (ZMod 2) (Fin 3 → GaloisField 2 2) :=
  Submodule.span (ZMod 2) (Set.range example1GenMatrix.row)

/-- `example1GenMatrix` is an additive generator matrix of `example1Code`. -/
theorem isAdditiveGeneratorMatrix_example1 :
    IsAdditiveGeneratorMatrix example1Code example1GenMatrix := by
  refine ⟨rfl, Fintype.linearIndependent_iff.mpr fun α hα ↦ ?_⟩
  set ω := TauCeti.Hexacode.omega
  have hsq : ω ^ 2 = (1 : GaloisField 2 2) + ω := by
    rw [add_comm]
    exact (root_add_one_eq_sq hF4 hω4).symm
  have h0 : (α 0) • (1 : GaloisField 2 2) + (α 0 + α 1 + α 2 + α 3) • ω = 0 := by
    have c0 := congrFun hα 0
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, Pi.zero_apply,
      Fin.sum_univ_four, example1GenMatrix, Matrix.of_apply] at c0
    simp only [Algebra.smul_def, map_add, mul_one] at c0 ⊢
    rw [hsq] at c0
    linear_combination c0
  obtain ⟨ha0, hsum123⟩ := linearIndependent_one_root hω4 _ _ h0
  have h1 : (α 0 + α 1) • (1 : GaloisField 2 2) + (α 0 + α 1 + α 2 + α 3) • ω = 0 := by
    have c1 := congrFun hα 1
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, Pi.zero_apply,
      Fin.sum_univ_four, example1GenMatrix, Matrix.of_apply] at c1
    simp only [Algebra.smul_def, map_add, mul_one] at c1 ⊢
    rw [hsq] at c1
    linear_combination c1
  obtain ⟨ha01, _⟩ := linearIndependent_one_root hω4 _ _ h1
  have h2 : (α 0 + α 1 + α 2) • (1 : GaloisField 2 2) + (α 0 + α 1 + α 2 + α 3) • ω = 0 := by
    have c2 := congrFun hα 2
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, Pi.zero_apply,
      Fin.sum_univ_four, example1GenMatrix, Matrix.of_apply] at c2
    simp only [Algebra.smul_def, map_add, mul_one] at c2 ⊢
    rw [hsq] at c2
    linear_combination c2
  obtain ⟨ha012, _⟩ := linearIndependent_one_root hω4 _ _ h2
  have ha1 : α 1 = 0 := by rw [ha0, zero_add] at ha01; exact ha01
  have ha2 : α 2 = 0 := by rw [ha0, ha1, zero_add, zero_add] at ha012; exact ha012
  have ha3 : α 3 = 0 := by
    rw [ha0, ha1, ha2, zero_add, zero_add, zero_add] at hsum123
    exact hsum123
  intro i
  fin_cases i <;> assumption

/-- `example1Code` has `ZMod 2`-dimension `4` and cardinality `16 = 2^4`. -/
theorem finrank_and_natCard_example1Code :
    Module.finrank (ZMod 2) example1Code = 4 ∧ Nat.card example1Code = 2 ^ 4 := by
  have hdim := isAdditiveGeneratorMatrix_example1.finrank_eq
  refine ⟨hdim, ?_⟩
  rw [natCard_additiveCode_eq_two_pow_finrank hF4, hdim]

/-- `example1ParityMatrix` is an additive parity-check matrix of `example1Code`. -/
theorem isAdditiveParityCheckMatrix_example1 :
    IsAdditiveParityCheckMatrix example1Code example1ParityMatrix := by
  have hli : LinearIndependent (ZMod 2) example1ParityMatrix.row := by
    rw [Fintype.linearIndependent_iff]
    intro α hα
    have c0 := congrFun hα 0
    have c1 := congrFun hα 2
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, Pi.zero_apply,
      Fin.sum_univ_two, example1ParityMatrix, Matrix.of_apply] at c0 c1
    intro i
    fin_cases i
    · simpa using c0
    · simpa using c1
  have hle : Submodule.span (ZMod 2) (Set.range example1ParityMatrix.row) ≤
      traceDual example1Code := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    simp only [example1Code, SetLike.mem_coe, mem_traceDual_span]
    rintro _ ⟨j, rfl⟩
    rw [traceInner_def, dotProduct, Fin.sum_univ_three]
    have hω_sq : TauCeti.Hexacode.omega ^ 2 = TauCeti.Hexacode.omega + 1 :=
      (root_add_one_eq_sq hF4 hω4).symm
    have htr1 : Algebra.trace (ZMod 2) (GaloisField 2 2) 1 = 0 := trace_one_eq_zero hF4
    have htrω : Algebra.trace (ZMod 2) (GaloisField 2 2) TauCeti.Hexacode.omega = 1 :=
      trace_root_eq_one hF4 hω4
    fin_cases i <;> fin_cases j <;>
      simp only [example1ParityMatrix, example1GenMatrix, Matrix.of_apply, Matrix.row_apply,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, zero_mul, one_mul, zero_add,
        add_zero, hω_sq, map_add, htr1, htrω] <;>
      decide
  refine ⟨Submodule.eq_of_le_of_finrank_eq hle ?_, hli⟩
  have hsum := finrank_add_finrank_traceDual hF4 example1Code
  rw [isAdditiveGeneratorMatrix_example1.finrank_eq] at hsum
  rw [finrank_span_eq_card hli, Fintype.card_fin]
  omega

/-- **Example 1**: `example1ParityMatrix ⊙_Tr example1ParityMatrixᵀ = 0`, so `example1Code` is
dual-containing (`example1Code.traceDual ≤ example1Code`). -/
theorem traceMul_example1ParityMatrix_eq_zero_and_traceDual_le :
    traceMul example1ParityMatrix example1ParityMatrixᵀ = 0 ∧
      traceDual example1Code ≤ example1Code := by
  have hmul : traceMul example1ParityMatrix example1ParityMatrixᵀ = 0 := by
    ext i j
    rw [traceMul_apply, Matrix.mul_apply, Matrix.zero_apply, Fin.sum_univ_three]
    have htr1 : Algebra.trace (ZMod 2) (GaloisField 2 2) 1 = 0 := trace_one_eq_zero hF4
    fin_cases i <;> fin_cases j <;>
      simp [example1ParityMatrix, Matrix.of_apply, htr1]
  have hdual : traceDual example1Code ≤ example1Code :=
    (traceDual_le_iff_traceMul_eq_zero hF4 isAdditiveParityCheckMatrix_example1).mpr hmul
  exact ⟨hmul, hdual⟩

end ExampleOne

end Papers.arxiv_2309_01983
