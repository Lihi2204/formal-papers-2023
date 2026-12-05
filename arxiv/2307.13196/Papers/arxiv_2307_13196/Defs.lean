module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barbara Maenhaut, Jeremy Mitchell, Anna
   Puskás, "An Infinite Family of Connected 1-Factorisations of Complete 3-Uniform Hypergraphs",
   arXiv:2307.13196, https://arxiv.org/abs/2307.13196, DOI: https://doi.org/10.37236/12283.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Factorization
public import PaperLib.GroupTheory.SpecialLinearTwo.Automorphisms
public import Mathlib.GroupTheory.OrderOfElement
public import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine

import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Topology.Compactification.OnePoint.Stabilizer

/-!
# Chen–Lu 1-Factorisations of Complete 3-Uniform Hypergraphs: Construction and Lemma 3.1

This module formalizes Sections 2 and 3 (through Lemma 3.1) of Barbara Maenhaut, Jeremy Mitchell,
and Anna Puskás, *An Infinite Family of Connected 1-Factorisations of Complete 3-Uniform
Hypergraphs* (`arXiv:2307.13196`), under standard Lean axioms.

## Main declarations

- **Field arithmetic & Remark 2.1**: `sq_sub_add_one_ne_zero_of_card_mod_three_eq_two`,
  `not_exists_sq_sub_add_one_eq_zero_of_no_fixed_point`.
- **Projective-line action & Chen–Lu transformations (§2.1–2.2)**:
  `chenLuF`, `affineGL`, `affinePGL`, `mem_stabilizer_infty_iff_exists_affinePGL`,
  `chenLuM`, `chenLuM_eq_conjGL`, `toPGL_chenLuM`, `chenLuM_neg_add`, `chenLuM_eq_iff`,
  `chenLuM_eq_inv_iff`, `orderOf_chenLuM`, `chenLuM_smul_ne_self`.
- **Chen–Lu 1-factors, `ℱ_q`, Chen–Lu Lemma 5.2, and Remark 2.2**:
  `chenLuOrbit`, `chenLuFactor`, `isOneFactor_chenLuFactor`, `chenLuFactor_eq_iff`,
  `chenLuFactor_mapEquiv_affinePGL`, `disjoint_edges_chenLuFactor_of_ne`,
  `chenLuFactorization`, `card_chenLuFactorization`, `isOneFactorization_chenLuFactorization`,
  `relabeling_iso_union`.
- **Section 3 subgroup `H_{α,β}` and Lemma 3.1**:
  `chenLuSubgroup`, `isConnected_union_iff_isPretransitive`,
  `isConnectedOneFactorization_iff_forall_isPretransitive`,
  `exists_finset_card_four_orderOf_eq_three_chenLuSubgroup`,
  `four_le_card_orderOf_eq_three_chenLuSubgroup`, `lemma3_1_counterexample_zmod5`.
-/

public section

namespace Papers.arxiv_2307_13196

open Finset Function Matrix OnePoint TauCeti.UniformHypergraph
open scoped MatrixGroups TauCeti.UniformHypergraph

/-- Decidable equality on `OnePoint X` induced by decidable equality on `X`. -/
scoped instance instDecidableEqOnePoint {X : Type*} [DecidableEq X] : DecidableEq (OnePoint X) :=
  inferInstanceAs (DecidableEq (Option X))

private lemma card_onePoint (X : Type*) [Fintype X] :
    Fintype.card (OnePoint X) = Fintype.card X + 1 :=
  Fintype.card_option

/-! ### 1. Standing field arithmetic -/

/-- Over a finite field `F` of cardinality `q ≡ 2 (mod 3)`, the polynomial `x ^ 2 - x + 1` has no
roots in `F`. -/
theorem sq_sub_add_one_ne_zero_of_card_mod_three_eq_two {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 3 = 2) (x : F) : x ^ 2 - x + 1 ≠ 0 := by
  classical
  intro hx
  have hneg_ne : -x ≠ 0 := fun h0 ↦ by
    have hx0 : x = 0 := neg_eq_zero.mp h0; rw [hx0] at hx; norm_num at hx
  let u : Fˣ := Units.mk0 (-x) hneg_ne
  have hu3 : u ^ 3 = 1 := Units.ext (by change (-x) ^ 3 = 1; linear_combination -(x + 1) * hx)
  have hu1 : u ≠ 1 := fun h1 ↦ by
    have hnx : -x = 1 := congrArg Units.val h1
    have h3 : (3 : F) = 0 := by
      have hx1 : x = -1 := by linear_combination -hnx
      rw [hx1] at hx; linear_combination hx
    have hdvd : addOrderOf (1 : F) ∣ 3 := addOrderOf_dvd_of_nsmul_eq_zero (by simpa using h3)
    have hne1 : addOrderOf (1 : F) ≠ 1 := fun h ↦ by
      have h0 := addOrderOf_nsmul_eq_zero (1 : F)
      rw [h, one_nsmul] at h0
      exact one_ne_zero h0
    have hord : addOrderOf (1 : F) = 3 :=
      ((Nat.dvd_prime Nat.prime_three).mp hdvd).resolve_left hne1
    have h3card : 3 ∣ Fintype.card F := hord ▸ addOrderOf_dvd_card
    omega
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h3units : 3 ∣ Fintype.card Fˣ := orderOf_eq_prime hu3 hu1 ▸ orderOf_dvd_card
  rw [Fintype.card_units] at h3units
  have : 2 ≤ Fintype.card F := Fintype.one_lt_card
  omega

/-! ### 2. Projective-line action, affine stabilizer, and Chen–Lu transformations (§2.1–2.2) -/

section Transformations

private def mat2 {R : Type*} (a b c d : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j : Fin 2 ↦ match i, j with
    | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d

private lemma det_mat2 {R : Type*} [CommRing R] (a b c d : R) :
    (mat2 a b c d).det = a * d - b * c := by rw [Matrix.det_fin_two]; rfl

private lemma mat2_mul {R : Type*} [CommRing R] (a b c d a' b' c' d' : R) :
    mat2 a b c d * mat2 a' b' c' d' =
      mat2 (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d') := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat2, Matrix.mul_apply, Fin.sum_univ_two]

private def chenLuFSL (F : Type*) [Field F] : SL(2, F) :=
  ⟨mat2 0 1 (-1) 1, by rw [det_mat2]; ring⟩

private lemma coe_chenLuFSL (F : Type*) [Field F] :
    (chenLuFSL F : Matrix (Fin 2) (Fin 2) F) = mat2 0 1 (-1) 1 := rfl

/-- The base order-`3` element `f ∈ PSL(2, F)` of the Chen–Lu construction, represented by
`[[0, 1], [-1, 1]] ∈ SL(2, F)` and acting on `OnePoint F` by `x ↦ (1 - x)⁻¹`. -/
def chenLuF (F : Type*) [Field F] : PSL(2, F) := (chenLuFSL F : PSL(2, F))

variable {F : Type*} [Field F]

/-- `f(∞) = 0`. -/
@[simp] theorem chenLuF_smul_infty [DecidableEq F] :
    chenLuF F • (∞ : OnePoint F) = ((0 : F) : OnePoint F) := by
  rw [chenLuF, OnePoint.pslMk_smul, OnePoint.smul_infty_eq_ite,
    Matrix.SpecialLinearGroup.coe_GL_coe_matrix, coe_chenLuFSL]
  simp [mat2]

/-- `f(1) = ∞`. -/
@[simp] theorem chenLuF_smul_one [DecidableEq F] :
    chenLuF F • ((1 : F) : OnePoint F) = ∞ := by
  rw [chenLuF, OnePoint.pslMk_smul, OnePoint.smul_some_eq_infty_iff,
    Matrix.SpecialLinearGroup.coe_GL_coe_matrix, coe_chenLuFSL]
  simp [mat2]

/-- For `x ≠ 1`, `f(x) = (1 - x)⁻¹`. -/
theorem chenLuF_smul_coe [DecidableEq F] {x : F} (hx : x ≠ 1) :
    chenLuF F • (x : OnePoint F) = (((1 - x)⁻¹ : F) : OnePoint F) := by
  rw [chenLuF, OnePoint.pslMk_smul, OnePoint.smul_some_eq_ite,
    Matrix.SpecialLinearGroup.coe_GL_coe_matrix, coe_chenLuFSL]
  have hsub : (-1 : F) * x + 1 = 1 - x := by ring
  have hden : (-1 : F) * x + 1 ≠ 0 := hsub ▸ sub_ne_zero.mpr hx.symm
  simp only [mat2, Matrix.of_apply, zero_mul, zero_add, hden, ↓reduceIte, OnePoint.coe_eq_coe]
  rw [hsub, one_div]

/-- `f⁻¹(∞) = 1`. -/
@[simp] theorem chenLuF_inv_smul_infty [DecidableEq F] :
    (chenLuF F)⁻¹ • (∞ : OnePoint F) = ((1 : F) : OnePoint F) := by
  rw [inv_smul_eq_iff, chenLuF_smul_one]

/-- `f⁻¹(0) = ∞`. -/
@[simp] theorem chenLuF_inv_smul_zero [DecidableEq F] :
    (chenLuF F)⁻¹ • ((0 : F) : OnePoint F) = ∞ := by
  rw [inv_smul_eq_iff, chenLuF_smul_infty]

/-- For `x ≠ 0`, `f⁻¹(x) = 1 - x⁻¹`. -/
theorem chenLuF_inv_smul_coe [DecidableEq F] {x : F} (hx : x ≠ 0) :
    (chenLuF F)⁻¹ • (x : OnePoint F) = ((1 - x⁻¹ : F) : OnePoint F) := by
  rw [inv_smul_eq_iff]
  have hne : (1 : F) - x⁻¹ ≠ 1 := fun h ↦ inv_ne_zero hx (sub_eq_self.mp h)
  rw [chenLuF_smul_coe hne, OnePoint.coe_eq_coe]; simp [sub_sub_cancel, inv_inv]

/-- `f ^ 3 = 1` in `PSL(2, F)`. -/
@[simp] theorem chenLuF_cube : (chenLuF F) ^ 3 = 1 := by
  rw [chenLuF, ← QuotientGroup.mk_pow, ← QuotientGroup.mk_one,
    Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff]
  right; apply Subtype.ext
  change (1 : Matrix (Fin 2) (Fin 2) F) = -(mat2 (0 : F) 1 (-1) 1 ^ 3)
  rw [pow_succ, pow_two, mat2_mul, mat2_mul]
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat2]

/-- `f ^ 2 = f⁻¹` in `PSL(2, F)`. -/
@[simp] theorem chenLuF_sq : (chenLuF F) ^ 2 = (chenLuF F)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by simpa [pow_succ] using chenLuF_cube (F := F))

/-- `f ≠ 1` in `PSL(2, F)`. -/
theorem chenLuF_ne_one : chenLuF F ≠ 1 := by
  classical
  intro h
  have hinf := congrArg (· • (∞ : OnePoint F)) h
  rw [chenLuF_smul_infty, one_smul] at hinf
  exact OnePoint.coe_ne_infty (0 : F) hinf

/-- `f` has order `3` in `PSL(2, F)`. -/
@[simp] theorem orderOf_chenLuF : orderOf (chenLuF F) = 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact orderOf_eq_prime chenLuF_cube chenLuF_ne_one

/-- Fixed points of `f` on `OnePoint F` are precisely affine roots of `x ^ 2 - x + 1 = 0`. -/
theorem chenLuF_smul_eq_self_iff [DecidableEq F] (x : OnePoint F) :
    chenLuF F • x = x ↔ ∃ c : F, x = (c : OnePoint F) ∧ c ^ 2 - c + 1 = 0 := by
  induction x using OnePoint.rec with
  | infty => simp
  | coe c =>
    by_cases hc : c = 1
    · subst hc
      simp only [chenLuF_smul_one, OnePoint.infty_ne_coe, false_iff, not_exists, not_and]
      intro d hd hEq; cases OnePoint.coe_injective hd.symm; norm_num at hEq
    · rw [chenLuF_smul_coe hc, OnePoint.coe_eq_coe]
      refine ⟨fun h ↦ ⟨c, rfl, ?_⟩, fun ⟨d, hd, hquad⟩ ↦ ?_⟩
      · have hmul : (1 - c) * c = 1 :=
          (congrArg ((1 - c) * ·) h.symm).trans (mul_inv_cancel₀ (sub_ne_zero.mpr (Ne.symm hc)))
        linear_combination -hmul
      · cases OnePoint.coe_injective hd
        exact inv_eq_of_mul_eq_one_right (by linear_combination -hquad)

/-- **Remark 2.1 (`rmk:quadwithnosol`)**: If `f = m_{1,0}` has no fixed points on `OnePoint F`,
then no `c : F` satisfies `c ^ 2 - c + 1 = 0`. -/
theorem not_exists_sq_sub_add_one_eq_zero_of_no_fixed_point [DecidableEq F]
    (h : ∀ x : OnePoint F, chenLuF F • x ≠ x) (c : F) : c ^ 2 - c + 1 ≠ 0 :=
  fun hc ↦ h (c : OnePoint F) ((chenLuF_smul_eq_self_iff (c : OnePoint F)).mpr ⟨c, rfl, hc⟩)

/-- Whenever `x ^ 2 - x + 1` has no roots in `F`, `f` has no fixed points on `OnePoint F`. -/
theorem chenLuF_smul_ne_self [DecidableEq F]
    (hquad : ∀ c : F, c ^ 2 - c + 1 ≠ 0) (x : OnePoint F) : chenLuF F • x ≠ x := fun hx ↦ by
  rcases (chenLuF_smul_eq_self_iff x).mp hx with ⟨c, _, hc⟩; exact hquad c hc

/-- The upper-triangular affine matrix `[[α, β], [0, 1]] ∈ GL(2, F)` for `α ∈ Fˣ`, `β ∈ F`. -/
def affineGL (α : Fˣ) (β : F) : GL (Fin 2) F where
  val := mat2 (α : F) β 0 1
  inv := mat2 ((α : F)⁻¹) (-((α : F)⁻¹) * β) 0 1
  val_inv := by rw [mat2_mul]; ext i j; fin_cases i <;> fin_cases j <;> simp [mat2]
  inv_val := by rw [mat2_mul]; ext i j; fin_cases i <;> fin_cases j <;> simp [mat2]

/-- `affineGL 1 0 = 1`. -/
@[simp] theorem affineGL_one_zero : affineGL (1 : Fˣ) (0 : F) = 1 :=
  Units.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [affineGL, mat2])

/-- Multiplication law for `affineGL`. -/
@[simp] theorem affineGL_mul (α₁ α₂ : Fˣ) (β₁ β₂ : F) :
    affineGL α₁ β₁ * affineGL α₂ β₂ = affineGL (α₁ * α₂) ((α₁ : F) * β₂ + β₁) := by
  apply Units.ext
  change mat2 (α₁ : F) β₁ 0 1 * mat2 (α₂ : F) β₂ 0 1 = mat2 ((α₁ * α₂ : Fˣ) : F) _ 0 1
  rw [mat2_mul]; ext i j; fin_cases i <;> fin_cases j <;> simp [mat2]

/-- Inversion law for `affineGL`. -/
@[simp] theorem affineGL_inv (α : Fˣ) (β : F) :
    (affineGL α β)⁻¹ = affineGL α⁻¹ (-((α : F)⁻¹) * β) := by
  apply inv_eq_of_mul_eq_one_right
  rw [affineGL_mul, mul_inv_cancel]
  have hβ : (α : F) * (-((α : F)⁻¹) * β) + β = 0 := by
    rw [neg_mul, mul_neg, ← mul_assoc, mul_inv_cancel₀ α.ne_zero, one_mul, neg_add_cancel]
  rw [hβ, affineGL_one_zero]

/-- The affine Möbius transformation `g_{α,β} ∈ PGL(2, F)` acting by `x ↦ α * x + β`, `∞ ↦ ∞`. -/
def affinePGL (α : Fˣ) (β : F) : PGL(2, F) := Matrix.ProjGenLinGroup.mk (affineGL α β)

/-- Definitional unfolding of `affinePGL`. -/
lemma affinePGL_def (α : Fˣ) (β : F) :
    affinePGL α β = Matrix.ProjGenLinGroup.mk (affineGL α β) := by rfl

/-- `affinePGL 1 0 = 1`. -/
@[simp] theorem affinePGL_one_zero : affinePGL (1 : Fˣ) (0 : F) = 1 := by
  rw [affinePGL_def, affineGL_one_zero, map_one]

/-- Multiplication law for `affinePGL`. -/
@[simp] theorem affinePGL_mul (α₁ α₂ : Fˣ) (β₁ β₂ : F) :
    affinePGL α₁ β₁ * affinePGL α₂ β₂ = affinePGL (α₁ * α₂) ((α₁ : F) * β₂ + β₁) := by
  rw [affinePGL_def, affinePGL_def, affinePGL_def, ← map_mul, affineGL_mul]

/-- Inversion law for `affinePGL`. -/
@[simp] theorem affinePGL_inv (α : Fˣ) (β : F) :
    (affinePGL α β)⁻¹ = affinePGL α⁻¹ (-((α : F)⁻¹) * β) := by
  rw [affinePGL_def, affinePGL_def, ← map_inv, affineGL_inv]

/-- `g_{α,β}` fixes `∞`. -/
@[simp] theorem affinePGL_smul_infty [DecidableEq F] (α : Fˣ) (β : F) :
    affinePGL α β • (∞ : OnePoint F) = ∞ := by
  rw [affinePGL_def, OnePoint.pglMk_smul, OnePoint.smul_infty_eq_self_iff]; rfl

/-- `g_{α,β}(x) = α * x + β` on affine points `x : F`. -/
@[simp] theorem affinePGL_smul_coe [DecidableEq F] (α : Fˣ) (β x : F) :
    affinePGL α β • (x : OnePoint F) = (((α : F) * x + β : F) : OnePoint F) := by
  rw [affinePGL_def, OnePoint.pglMk_smul, OnePoint.smul_some_eq_ite]; simp [affineGL, mat2]

/-- Parameter injectivity for `affinePGL`. -/
theorem affinePGL_eq_iff {α₁ α₂ : Fˣ} {β₁ β₂ : F} :
    affinePGL α₁ β₁ = affinePGL α₂ β₂ ↔ α₁ = α₂ ∧ β₁ = β₂ := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨hα, hβ⟩ ↦ by rw [hα, hβ]⟩
  have h0 : β₁ = β₂ := by
    simpa [affinePGL_smul_coe] using congrArg (· • ((0 : F) : OnePoint F)) h
  have h1 : (α₁ : F) + β₂ = (α₂ : F) + β₂ := by
    have := congrArg (· • ((1 : F) : OnePoint F)) h
    simpa [affinePGL_smul_coe, h0] using this
  exact ⟨Units.ext (add_right_cancel h1), h0⟩

/-- The stabilizer of `∞` in `PGL(2, F)` consists precisely of the affine transformations
`affinePGL α β`. -/
theorem mem_stabilizer_infty_iff_exists_affinePGL [DecidableEq F] {g : PGL(2, F)} :
    g ∈ MulAction.stabilizer PGL(2, F) (∞ : OnePoint F) ↔
      ∃ (α : Fˣ) (β : F), g = affinePGL α β := by
  refine ⟨fun hg ↦ ?_, fun ⟨α, β, hg⟩ ↦ hg ▸ affinePGL_smul_infty α β⟩
  induction g using Matrix.ProjGenLinGroup.induction_on with
  | mk A =>
    rw [MulAction.mem_stabilizer_iff, OnePoint.pglMk_smul, OnePoint.smul_infty_eq_self_iff] at hg
    have hdet : A 0 0 * A 1 1 ≠ 0 := by simpa [Matrix.det_fin_two, hg] using A.det_ne_zero
    have h11 : A 1 1 ≠ 0 := right_ne_zero_of_mul hdet
    refine ⟨Units.mk0 (A 0 0 / A 1 1) (div_ne_zero (left_ne_zero_of_mul hdet) h11),
      A 0 1 / A 1 1, eq_of_smul_eq_smul (α := OnePoint F) fun x ↦ ?_⟩
    induction x using OnePoint.rec with
    | infty =>
      rw [OnePoint.pglMk_smul, OnePoint.smul_infty_eq_self_iff.mpr hg, affinePGL_smul_infty]
    | coe c =>
      rw [OnePoint.pglMk_smul, OnePoint.smul_some_eq_ite, hg, zero_mul, zero_add,
        affinePGL_smul_coe]
      simp only [h11, ↓reduceIte, Units.val_mk0, OnePoint.coe_eq_coe]; field_simp

/-- Range characterization of the stabilizer `PGL(2, F)_∞`. -/
theorem range_affinePGL_eq_stabilizer_infty [DecidableEq F] :
    Set.range (fun p : Fˣ × F ↦ affinePGL p.1 p.2) =
      (MulAction.stabilizer PGL(2, F) (∞ : OnePoint F) : Set PGL(2, F)) := by
  ext g
  simp only [Set.mem_range, Prod.exists, SetLike.mem_coe,
    mem_stabilizer_infty_iff_exists_affinePGL, eq_comm]

private def chenLuMSL (α : Fˣ) (β : F) : SL(2, F) :=
  ⟨mat2 (-((α : F)⁻¹) * β) ((α : F)⁻¹ * ((α : F) ^ 2 + (α : F) * β + β ^ 2))
    (-((α : F)⁻¹)) ((α : F)⁻¹ * ((α : F) + β)), by
    rw [det_mat2]
    calc
      -((α : F)⁻¹) * β * ((α : F)⁻¹ * ((α : F) + β)) -
          (α : F)⁻¹ * ((α : F) ^ 2 + (α : F) * β + β ^ 2) * -((α : F)⁻¹)
          = ((α : F)⁻¹ * (α : F)) ^ 2 := by ring
      _ = 1 := by rw [inv_mul_cancel₀ α.ne_zero, one_pow]⟩

private lemma chenLuMSL_eq_conjGL (α : Fˣ) (β : F) :
    chenLuMSL α β = Matrix.SpecialLinearGroup.conjGL (affineGL α β) (chenLuFSL F) := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_conjGL]
  change mat2 _ _ _ _ =
    mat2 (α : F) β 0 1 * mat2 0 1 (-1) 1 * mat2 ((α : F)⁻¹) (-((α : F)⁻¹) * β) 0 1
  rw [mat2_mul, mat2_mul]
  have hinv : (α : F) * (α : F)⁻¹ = 1 := mul_inv_cancel₀ α.ne_zero
  ext i j; fin_cases i <;> fin_cases j <;> simp only [mat2, Matrix.of_apply]
  · ring
  · linear_combination ((α : F) + β) * hinv
  · ring
  · linear_combination hinv

/-- The Chen–Lu transformation `m_{α,β} ∈ PSL(2, F)`, represented by
`α⁻¹ • [[-β, α² + α*β + β²], [-1, α + β]] ∈ SL(2, F)`. -/
def chenLuM (α : Fˣ) (β : F) : PSL(2, F) := (chenLuMSL α β : PSL(2, F))

/-- `m_{α,β}` is the `GL(2, F)`-conjugate of `f` by `affineGL α β`. -/
theorem chenLuM_eq_conjGL (α : Fˣ) (β : F) :
    chenLuM α β = Matrix.ProjectiveSpecialLinearGroup.conjGL (affineGL α β) (chenLuF F) := by
  rw [chenLuM, chenLuMSL_eq_conjGL, chenLuF, Matrix.ProjectiveSpecialLinearGroup.conjGL_mk]

/-- Conjugation by `affineGL γ δ` sends `m_{α,β}` to `m_{γ*α, γ*β + δ}`. -/
theorem conjGL_affineGL_chenLuM (γ α : Fˣ) (δ β : F) :
    Matrix.ProjectiveSpecialLinearGroup.conjGL (affineGL γ δ) (chenLuM α β) =
      chenLuM (γ * α) ((γ : F) * β + δ) := by
  rw [chenLuM_eq_conjGL, ← Matrix.ProjectiveSpecialLinearGroup.conjGL_mul, affineGL_mul,
    ← chenLuM_eq_conjGL]

/-- In `PGL(2, F)`, `m_{α,β} = g_{α,β} * f * g_{α,β}⁻¹`. -/
theorem toPGL_chenLuM (α : Fˣ) (β : F) :
    Matrix.ProjectiveSpecialLinearGroup.toPGL (chenLuM α β) =
      affinePGL α β * Matrix.ProjectiveSpecialLinearGroup.toPGL (chenLuF F) *
        (affinePGL α β)⁻¹ := by
  rw [chenLuM_eq_conjGL, chenLuF, Matrix.ProjectiveSpecialLinearGroup.conjGL_mk,
    Matrix.ProjectiveSpecialLinearGroup.toPGL_mk, Matrix.ProjectiveSpecialLinearGroup.toPGL_mk,
    affinePGL_def, ← map_inv, ← map_mul, ← map_mul]
  congr 1; apply Units.ext
  rw [Matrix.SpecialLinearGroup.coe_GL_coe_matrix, Matrix.SpecialLinearGroup.coe_conjGL]
  simp [Units.val_mul]

/-- Conjugation formula in `PGL(2, F)` for `m_{α,β}` by `g_{γ,δ}`. -/
theorem toPGL_chenLuM_conj (γ α : Fˣ) (δ β : F) :
    Matrix.ProjectiveSpecialLinearGroup.toPGL (chenLuM (γ * α) ((γ : F) * β + δ)) =
      affinePGL γ δ * Matrix.ProjectiveSpecialLinearGroup.toPGL (chenLuM α β) *
        (affinePGL γ δ)⁻¹ := by
  rw [toPGL_chenLuM, toPGL_chenLuM, ← affinePGL_mul, _root_.mul_inv_rev]
  simp only [mul_assoc]

/-- Equivariance of `m_{α,β}` with respect to `g_{α,β}`: `m_{α,β}(g_{α,β}(x)) = g_{α,β}(f(x))`. -/
theorem chenLuM_smul_affinePGL_smul [DecidableEq F] (α : Fˣ) (β : F) (x : OnePoint F) :
    chenLuM α β • (affinePGL α β • x) = affinePGL α β • (chenLuF F • x) := by
  rw [← Matrix.ProjectiveSpecialLinearGroup.toPGL_smul, toPGL_chenLuM, mul_smul, mul_smul,
    inv_smul_smul, Matrix.ProjectiveSpecialLinearGroup.toPGL_smul]

/-- General affine equivariance: `m_{γ*α, γ*β + δ}(g_{γ,δ}(x)) = g_{γ,δ}(m_{α,β}(x))`. -/
theorem chenLuM_affine_conj_smul [DecidableEq F] (γ α : Fˣ) (δ β : F) (x : OnePoint F) :
    chenLuM (γ * α) ((γ : F) * β + δ) • (affinePGL γ δ • x) =
      affinePGL γ δ • (chenLuM α β • x) := by
  rw [← Matrix.ProjectiveSpecialLinearGroup.toPGL_smul, toPGL_chenLuM_conj, mul_smul, mul_smul,
    inv_smul_smul, Matrix.ProjectiveSpecialLinearGroup.toPGL_smul]

/-- `m_{1,0} = f`. -/
@[simp] theorem chenLuM_one_zero : chenLuM (1 : Fˣ) (0 : F) = chenLuF F := by
  rw [chenLuM_eq_conjGL, affineGL_one_zero, chenLuF, Matrix.ProjectiveSpecialLinearGroup.conjGL_mk]
  congr 1; apply Subtype.ext; simp

/-- `m_{α,β}(∞) = β`. -/
@[simp] theorem chenLuM_smul_infty [DecidableEq F] (α : Fˣ) (β : F) :
    chenLuM α β • (∞ : OnePoint F) = (β : OnePoint F) := by
  have h := chenLuM_smul_affinePGL_smul α β ∞
  rwa [affinePGL_smul_infty, chenLuF_smul_infty, affinePGL_smul_coe, mul_zero, zero_add] at h

/-- `m_{α,β}(α + β) = ∞`. -/
@[simp] theorem chenLuM_smul_add [DecidableEq F] (α : Fˣ) (β : F) :
    chenLuM α β • (((α : F) + β : F) : OnePoint F) = ∞ := by
  have h := chenLuM_smul_affinePGL_smul α β ((1 : F) : OnePoint F)
  rwa [affinePGL_smul_coe, mul_one, chenLuF_smul_one, affinePGL_smul_infty] at h

/-- `m_{α,β}⁻¹(∞) = α + β`. -/
@[simp] theorem chenLuM_inv_smul_infty [DecidableEq F] (α : Fˣ) (β : F) :
    (chenLuM α β)⁻¹ • (∞ : OnePoint F) = (((α : F) + β : F) : OnePoint F) := by
  rw [inv_smul_eq_iff, chenLuM_smul_add]

/-- `m_{α,β}⁻¹(β) = ∞`. -/
@[simp] theorem chenLuM_inv_smul_self [DecidableEq F] (α : Fˣ) (β : F) :
    (chenLuM α β)⁻¹ • (β : OnePoint F) = ∞ := by
  rw [inv_smul_eq_iff, chenLuM_smul_infty]

/-- For `x ≠ α + β`, `m_{α,β}(x) = β + α ^ 2 / (α + β - x)`. -/
theorem chenLuM_smul_coe [DecidableEq F] (α : Fˣ) (β : F) {x : F} (hx : x ≠ (α : F) + β) :
    chenLuM α β • (x : OnePoint F) =
      ((β + (α : F) ^ 2 / ((α : F) + β - x) : F) : OnePoint F) := by
  let t : F := (α : F)⁻¹ * (x - β)
  have hgx : affinePGL α β • (t : OnePoint F) = (x : OnePoint F) := by
    rw [affinePGL_smul_coe, OnePoint.coe_eq_coe]; simp [t]
  have ht1 : t ≠ 1 := fun h ↦
    hx (OnePoint.coe_injective (by rw [← hgx, h, affinePGL_smul_coe, mul_one]))
  rw [← hgx, chenLuM_smul_affinePGL_smul, chenLuF_smul_coe ht1, affinePGL_smul_coe,
    OnePoint.coe_eq_coe]
  have hden : (α : F) + β - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  have h1t_eq : (1 : F) - t = (α : F)⁻¹ * ((α : F) + β - x) := by
    simp only [t]; linear_combination -(inv_mul_cancel₀ α.ne_zero)
  rw [h1t_eq, mul_inv, inv_inv]
  field_simp [α.ne_zero, hden]; ring

/-- `m_{α,β} ^ 3 = 1`. -/
@[simp] theorem chenLuM_cube (α : Fˣ) (β : F) : (chenLuM α β) ^ 3 = 1 := by
  rw [chenLuM_eq_conjGL, ← map_pow, chenLuF_cube, map_one]

/-- `m_{α,β} ^ 2 = m_{α,β}⁻¹`. -/
@[simp] theorem chenLuM_sq (α : Fˣ) (β : F) : (chenLuM α β) ^ 2 = (chenLuM α β)⁻¹ := by
  rw [chenLuM_eq_conjGL, ← map_pow, chenLuF_sq, map_inv]

/-- `m_{α,β} ≠ 1`. -/
theorem chenLuM_ne_one (α : Fˣ) (β : F) : chenLuM α β ≠ 1 := fun h ↦ by
  rw [chenLuM_eq_conjGL] at h
  exact chenLuF_ne_one ((Matrix.ProjectiveSpecialLinearGroup.conjGL (affineGL α β)).injective
    (h.trans (map_one _).symm))

/-- Every `m_{α,β}` has order `3` in `PSL(2, F)`. -/
@[simp] theorem orderOf_chenLuM (α : Fˣ) (β : F) : orderOf (chenLuM α β) = 3 := by
  rw [chenLuM_eq_conjGL, MulEquiv.orderOf_eq, orderOf_chenLuF]

/-- Whenever `x ^ 2 - x + 1` has no roots in `F`, `m_{α,β}` has no fixed points on `OnePoint F`. -/
theorem chenLuM_smul_ne_self [DecidableEq F] (hquad : ∀ c : F, c ^ 2 - c + 1 ≠ 0)
    (α : Fˣ) (β : F) (x : OnePoint F) : chenLuM α β • x ≠ x := fun hx ↦ by
  let y : OnePoint F := (affinePGL α β)⁻¹ • x
  have hxy : affinePGL α β • y = x := smul_inv_smul _ x
  rw [← hxy, chenLuM_smul_affinePGL_smul] at hx
  exact chenLuF_smul_ne_self hquad y (MulAction.injective (affinePGL α β) hx)

/-- Inversion symmetry: `m_{-α, α + β} = m_{α,β}⁻¹`. -/
@[simp] theorem chenLuM_neg_add (α : Fˣ) (β : F) :
    chenLuM (-α) ((α : F) + β) = (chenLuM α β)⁻¹ := by
  rw [chenLuM, chenLuM, ← QuotientGroup.mk_inv]
  congr 1; apply Subtype.ext; rw [Matrix.SpecialLinearGroup.coe_inv]
  change mat2 _ _ _ _ = (mat2 _ _ _ _).adjugate
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat2, Matrix.adjugate_fin_two]; ring

/-- Distinct pairs `(α, β)` yield distinct transformations `m_{α,β} ∈ PSL(2, F)`. -/
theorem chenLuM_eq_iff {α₁ α₂ : Fˣ} {β₁ β₂ : F} :
    chenLuM α₁ β₁ = chenLuM α₂ β₂ ↔ α₁ = α₂ ∧ β₁ = β₂ := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨hα, hβ⟩ ↦ by rw [hα, hβ]⟩
  have hβ : β₁ = β₂ := by
    simpa [chenLuM_smul_infty] using congrArg (· • (∞ : OnePoint F)) h
  have hα : (α₁ : F) + β₂ = (α₂ : F) + β₂ := by
    have := congrArg (fun g : PSL(2, F) ↦ g⁻¹ • (∞ : OnePoint F)) h
    simpa [chenLuM_inv_smul_infty, hβ] using this
  exact ⟨Units.ext (add_right_cancel hα), hβ⟩

/-- Characterization of `m_{α₁,β₁} = m_{α₂,β₂}⁻¹`. -/
theorem chenLuM_eq_inv_iff {α₁ α₂ : Fˣ} {β₁ β₂ : F} :
    chenLuM α₁ β₁ = (chenLuM α₂ β₂)⁻¹ ↔ α₁ = -α₂ ∧ β₁ = (α₂ : F) + β₂ := by
  rw [← chenLuM_neg_add, chenLuM_eq_iff]

end Transformations

/-! ### 3. Chen–Lu 1-factors, 1-factorisation `ℱ_q`, Lemma 5.2, and Remark 2.2 -/

section Factors

variable {F : Type*} [Field F] [DecidableEq F]

/-- The `3`-element orbit `{x, m_{α,β}(x), m_{α,β}⁻¹(x)}` of `x : OnePoint F` under `⟨m_{α,β}⟩`. -/
noncomputable def chenLuOrbit (α : Fˣ) (β : F) (x : OnePoint F) : Finset (OnePoint F) :=
  {x, chenLuM α β • x, (chenLuM α β)⁻¹ • x}

/-- Definitional unfolding of `chenLuOrbit`. -/
lemma chenLuOrbit_def (α : Fˣ) (β : F) (x : OnePoint F) :
    chenLuOrbit α β x = {x, chenLuM α β • x, (chenLuM α β)⁻¹ • x} := by rfl

/-- Membership characterization for `chenLuOrbit`. -/
@[simp] theorem mem_chenLuOrbit_iff {α : Fˣ} {β : F} {x y : OnePoint F} :
    y ∈ chenLuOrbit α β x ↔ y = x ∨ y = chenLuM α β • x ∨ y = (chenLuM α β)⁻¹ • x := by
  simp [chenLuOrbit_def]

/-- Every vertex belongs to its own `chenLuOrbit`. -/
theorem mem_chenLuOrbit_self (α : Fˣ) (β : F) (x : OnePoint F) :
    x ∈ chenLuOrbit α β x := mem_chenLuOrbit_iff.mpr (Or.inl rfl)

/-- `chenLuOrbit` is invariant under `m_{α,β}`. -/
@[simp] theorem chenLuOrbit_smul (α : Fˣ) (β : F) (x : OnePoint F) :
    chenLuOrbit α β (chenLuM α β • x) = chenLuOrbit α β x := by
  ext y
  have h2 : chenLuM α β • (chenLuM α β • x) = (chenLuM α β)⁻¹ • x := by
    rw [← mul_smul, ← sq, chenLuM_sq]
  simp only [mem_chenLuOrbit_iff, h2, inv_smul_smul]; tauto

/-- `chenLuOrbit` is invariant under `m_{α,β}⁻¹`. -/
@[simp] theorem chenLuOrbit_inv_smul (α : Fˣ) (β : F) (x : OnePoint F) :
    chenLuOrbit α β ((chenLuM α β)⁻¹ • x) = chenLuOrbit α β x := by
  have h := chenLuOrbit_smul α β ((chenLuM α β)⁻¹ • x)
  rw [smul_inv_smul] at h; exact h.symm

/-- Any point in `chenLuOrbit α β x` generates the same orbit. -/
theorem chenLuOrbit_eq_of_mem {α : Fˣ} {β : F} {x y : OnePoint F} (hy : y ∈ chenLuOrbit α β x) :
    chenLuOrbit α β y = chenLuOrbit α β x := by
  rcases mem_chenLuOrbit_iff.mp hy with rfl | rfl | rfl
  · rfl
  · exact chenLuOrbit_smul α β x
  · exact chenLuOrbit_inv_smul α β x

/-- `chenLuOrbit` is invariant under `(α, β) ↦ (-α, α + β)`. -/
@[simp] theorem chenLuOrbit_neg_add (α : Fˣ) (β : F) (x : OnePoint F) :
    chenLuOrbit (-α) ((α : F) + β) x = chenLuOrbit α β x := by
  ext y; simp only [mem_chenLuOrbit_iff, chenLuM_neg_add, inv_inv]; tauto

/-- Membership in `chenLuOrbit α β x` coincides with being in the `⟨m_{α,β}⟩`-orbit of `x`. -/
theorem mem_chenLuOrbit_iff_exists_zpow {α : Fˣ} {β : F} {x y : OnePoint F} :
    y ∈ chenLuOrbit α β x ↔ ∃ k : ℤ, (chenLuM α β) ^ k • x = y := by
  rw [mem_chenLuOrbit_iff]
  refine ⟨?_, ?_⟩
  · rintro (rfl | rfl | rfl)
    exacts [⟨0, by simp⟩, ⟨1, by simp⟩, ⟨-1, by simp⟩]
  · rintro ⟨k, rfl⟩
    have hpow : (chenLuM α β) ^ k = (chenLuM α β) ^ (k % 3) := by
      have hdiv : k = 3 * (k / 3) + k % 3 := by omega
      conv_lhs => rw [hdiv, _root_.zpow_add, _root_.zpow_mul,
        show (chenLuM α β) ^ (3 : ℤ) = 1 by simp, _root_.one_zpow, one_mul]
    rw [hpow]
    rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with h0 | h1 | h2
    · left; rw [h0]; simp
    · right; left; rw [h1]; simp
    · right; right; rw [h2]; simp

/-- Whenever `x ^ 2 - x + 1` has no roots in `F`, every orbit `chenLuOrbit α β x` has size `3`. -/
theorem card_chenLuOrbit (hquad : ∀ c : F, c ^ 2 - c + 1 ≠ 0) (α : Fˣ) (β : F) (x : OnePoint F) :
    #(chenLuOrbit α β x) = 3 := by
  have h1 : x ≠ chenLuM α β • x := (chenLuM_smul_ne_self hquad α β x).symm
  have h2 : x ≠ (chenLuM α β)⁻¹ • x := fun h ↦
    chenLuM_smul_ne_self hquad α β ((chenLuM α β)⁻¹ • x) (by simpa [smul_inv_smul] using h)
  have h3 : chenLuM α β • x ≠ (chenLuM α β)⁻¹ • x := fun h ↦ by
    have h' := congrArg (chenLuM α β • ·) h
    rw [← mul_smul, ← sq, chenLuM_sq, smul_inv_smul] at h'; exact h2 h'.symm
  rw [chenLuOrbit_def, Finset.card_insert_of_notMem (by simp [h1, h2]), Finset.card_pair h3]

/-- Pushing `chenLuOrbit α β x` forward by `g_{γ,δ}` produces the conjugated orbit. -/
theorem chenLuOrbit_map_affinePGL (γ α : Fˣ) (δ β : F) (x : OnePoint F) :
    (chenLuOrbit α β x).map (MulAction.toPerm (affinePGL γ δ)).toEmbedding =
      chenLuOrbit (γ * α) ((γ : F) * β + δ) (affinePGL γ δ • x) := by
  have hinv : (chenLuM (γ * α) ((γ : F) * β + δ))⁻¹ • (affinePGL γ δ • x) =
      affinePGL γ δ • ((chenLuM α β)⁻¹ • x) := by
    rw [inv_smul_eq_iff, chenLuM_affine_conj_smul, smul_inv_smul]
  ext y
  simp only [Finset.mem_map, mem_chenLuOrbit_iff, Equiv.coe_toEmbedding, MulAction.toPerm_apply]
  refine ⟨?_, ?_⟩
  · rintro ⟨z, rfl | rfl | rfl, rfl⟩
    exacts [Or.inl rfl, Or.inr (Or.inl (chenLuM_affine_conj_smul γ α δ β x).symm),
      Or.inr (Or.inr hinv.symm)]
  · rintro (rfl | rfl | rfl)
    exacts [⟨x, Or.inl rfl, rfl⟩,
      ⟨chenLuM α β • x, Or.inr (Or.inl rfl), (chenLuM_affine_conj_smul γ α δ β x).symm⟩,
      ⟨(chenLuM α β)⁻¹ • x, Or.inr (Or.inr rfl), hinv.symm⟩]

variable [Fintype F]

/-- The Chen–Lu `1`-factor `F_{α,β}` of `K_{q+1}^3` on `OnePoint F`, whose hyperedges are the
`3`-element orbits of `⟨m_{α,β}⟩`. -/
noncomputable def chenLuFactor (hq : Fintype.card F % 3 = 2) (α : Fˣ) (β : F) :
    TauCeti.UniformHypergraph 3 (OnePoint F) where
  edges := Finset.univ.image (chenLuOrbit α β)
  edge_card e he := by
    rcases Finset.mem_image.mp he with ⟨x, _, rfl⟩
    exact card_chenLuOrbit (sq_sub_add_one_ne_zero_of_card_mod_three_eq_two hq) α β x

/-- Definitional unfolding of `chenLuFactor`. -/
lemma chenLuFactor_def (hq : Fintype.card F % 3 = 2) (α : Fˣ) (β : F) :
    (chenLuFactor hq α β).edges = Finset.univ.image (chenLuOrbit α β) := by rfl

/-- Membership characterization for `(chenLuFactor hq α β).edges`. -/
@[simp] theorem mem_edges_chenLuFactor_iff {hq : Fintype.card F % 3 = 2} {α : Fˣ} {β : F}
    {e : Finset (OnePoint F)} :
    e ∈ (chenLuFactor hq α β).edges ↔ ∃ x : OnePoint F, chenLuOrbit α β x = e := by
  simp [chenLuFactor_def]

/-- Every orbit `chenLuOrbit α β x` is an edge of `F_{α,β}`. -/
theorem chenLuOrbit_mem_edges_chenLuFactor (hq : Fintype.card F % 3 = 2)
    (α : Fˣ) (β : F) (x : OnePoint F) :
    chenLuOrbit α β x ∈ (chenLuFactor hq α β).edges := mem_edges_chenLuFactor_iff.mpr ⟨x, rfl⟩

/-- Every `F_{α,β}` is a `1`-factor of the complete `3`-uniform hypergraph `K_{q+1}^3`. -/
theorem isOneFactor_chenLuFactor (hq : Fintype.card F % 3 = 2) (α : Fˣ) (β : F) :
    (TauCeti.UniformHypergraph.complete 3 (OnePoint F)).IsOneFactor (chenLuFactor hq α β) := by
  refine isOneFactor_iff.mpr
    ⟨fun e he ↦ mem_edges_complete.mpr ((chenLuFactor hq α β).edge_card e he),
      fun v ↦ ⟨chenLuOrbit α β v, ⟨chenLuOrbit_mem_edges_chenLuFactor hq α β v,
        mem_chenLuOrbit_self α β v⟩, fun e ⟨he, hve⟩ ↦ ?_⟩⟩
  rcases mem_edges_chenLuFactor_iff.mp he with ⟨x, rfl⟩
  exact (chenLuOrbit_eq_of_mem hve).symm

/-- Inversion symmetry for `1`-factors: `F_{-α, α + β} = F_{α,β}`. -/
@[simp] theorem chenLuFactor_neg_add (hq : Fintype.card F % 3 = 2) (α : Fˣ) (β : F) :
    chenLuFactor hq (-α) ((α : F) + β) = chenLuFactor hq α β := by
  ext e; simp [chenLuOrbit_neg_add]

/-- Pushing `F_{α,β}` forward along the affine permutation `g_{γ,δ}` yields `F_{γ*α, γ*β + δ}`. -/
theorem chenLuFactor_mapEquiv_affinePGL (hq : Fintype.card F % 3 = 2)
    (γ α : Fˣ) (δ β : F) :
    (chenLuFactor hq α β).mapEquiv (MulAction.toPerm (affinePGL γ δ)) =
      chenLuFactor hq (γ * α) ((γ : F) * β + δ) := by
  let σ : Equiv.Perm (OnePoint F) := MulAction.toPerm (affinePGL γ δ)
  have hsymm_map : ∀ s : Finset (OnePoint F),
      (s.map σ.symm.toEmbedding).map σ.toEmbedding = s := fun s ↦ by
    ext z; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨_, ⟨w, hw, rfl⟩, h⟩ ↦ by simpa [← h] using hw,
      fun hz ↦ ⟨σ.symm z, ⟨z, hz, rfl⟩, σ.apply_symm_apply z⟩⟩
  have hmap_symm : ∀ s : Finset (OnePoint F),
      (s.map σ.toEmbedding).map σ.symm.toEmbedding = s := fun s ↦ by
    ext z; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨_, ⟨w, hw, rfl⟩, h⟩ ↦ by simpa [← h] using hw,
      fun hz ↦ ⟨σ z, ⟨z, hz, rfl⟩, σ.symm_apply_apply z⟩⟩
  ext e
  change e ∈ ((chenLuFactor hq α β).mapEquiv σ).edges ↔ _
  rw [mem_mapEquiv_edges_iff, mem_edges_chenLuFactor_iff, mem_edges_chenLuFactor_iff]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨affinePGL γ δ • x, ?_⟩, fun ⟨y, hy⟩ ↦ ⟨(affinePGL γ δ)⁻¹ • y, ?_⟩⟩
  · rw [← chenLuOrbit_map_affinePGL, hx]; exact hsymm_map e
  · have hmap := chenLuOrbit_map_affinePGL γ α δ β ((affinePGL γ δ)⁻¹ • y)
    rw [smul_inv_smul] at hmap
    rw [← hy, ← hmap]; exact (hmap_symm _).symm

private lemma chenLuM_eq_or_eq_inv_of_orbit_eq (hq : Fintype.card F % 3 = 2)
    {α₁ α₂ : Fˣ} {β₁ β₂ : F} {x : OnePoint F}
    (horb : chenLuOrbit α₁ β₁ x = chenLuOrbit α₂ β₂ x) :
    chenLuM α₂ β₂ = chenLuM α₁ β₁ ∨ chenLuM α₂ β₂ = (chenLuM α₁ β₁)⁻¹ := by
  have hquad := sq_sub_add_one_ne_zero_of_card_mod_three_eq_two hq
  have hx1 : x ≠ chenLuM α₁ β₁ • x := (chenLuM_smul_ne_self hquad α₁ β₁ x).symm
  have hx2 : x ≠ (chenLuM α₁ β₁)⁻¹ • x := fun h ↦
    chenLuM_smul_ne_self hquad α₁ β₁ ((chenLuM α₁ β₁)⁻¹ • x) (by simpa [smul_inv_smul] using h)
  have h12 : chenLuM α₁ β₁ • x ≠ (chenLuM α₁ β₁)⁻¹ • x := fun h ↦ by
    have h' := congrArg (chenLuM α₁ β₁ • ·) h
    rw [← mul_smul, ← sq, chenLuM_sq, smul_inv_smul] at h'; exact hx2 h'.symm
  have hm2x_ne : chenLuM α₂ β₂ • x ≠ x := chenLuM_smul_ne_self hquad α₂ β₂ x
  have hm2invx_ne : (chenLuM α₂ β₂)⁻¹ • x ≠ x := fun h ↦
    chenLuM_smul_ne_self hquad α₂ β₂ ((chenLuM α₂ β₂)⁻¹ • x) (by simpa [smul_inv_smul] using h.symm)
  have hm2_ne_inv : chenLuM α₂ β₂ • x ≠ (chenLuM α₂ β₂)⁻¹ • x := fun h ↦ by
    have h' := congrArg (chenLuM α₂ β₂ • ·) h
    rw [← mul_smul, ← sq, chenLuM_sq, smul_inv_smul] at h'; exact hm2invx_ne h'
  have hm2_mem : chenLuM α₂ β₂ • x ∈ chenLuOrbit α₁ β₁ x :=
    horb ▸ mem_chenLuOrbit_iff.mpr (Or.inr (Or.inl rfl))
  have hm2inv_mem : (chenLuM α₂ β₂)⁻¹ • x ∈ chenLuOrbit α₁ β₁ x :=
    horb ▸ mem_chenLuOrbit_iff.mpr (Or.inr (Or.inr rfl))
  have hbot := OnePoint.fixingSubgroup_psl_eq_bot hx1 hx2 h12
  have hsq : ∀ (α : Fˣ) (β : F) (z : OnePoint F),
      chenLuM α β • (chenLuM α β • z) = (chenLuM α β)⁻¹ • z := fun α β z ↦ by
    rw [← mul_smul, ← sq, chenLuM_sq]
  have hsq_inv : ∀ (α : Fˣ) (β : F) (z : OnePoint F),
      (chenLuM α β)⁻¹ • ((chenLuM α β)⁻¹ • z) = chenLuM α β • z := fun α β z ↦ by
    rw [← mul_smul, ← _root_.mul_inv_rev, ← sq, chenLuM_sq, inv_inv]
  rcases mem_chenLuOrbit_iff.mp hm2_mem with h | hcase | hcase
  · exact absurd h hm2x_ne
  · left
    have hinv_eq : (chenLuM α₂ β₂)⁻¹ • x = (chenLuM α₁ β₁)⁻¹ • x := by
      rcases mem_chenLuOrbit_iff.mp hm2inv_mem with h | h | h
      · exact absurd h hm2invx_ne
      · exact absurd (hcase.trans h.symm) hm2_ne_inv
      · exact h
    have hfix : (chenLuM α₁ β₁)⁻¹ * chenLuM α₂ β₂ ∈
        fixingSubgroup PSL(2, F) {x, chenLuM α₁ β₁ • x, (chenLuM α₁ β₁)⁻¹ • x} := by
      simp only [mem_fixingSubgroup_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
        forall_eq_or_imp, forall_eq, mul_smul]
      refine ⟨by rw [hcase, inv_smul_smul], ?_, ?_⟩
      · calc (chenLuM α₁ β₁)⁻¹ • chenLuM α₂ β₂ • chenLuM α₁ β₁ • x
              = (chenLuM α₁ β₁)⁻¹ • chenLuM α₂ β₂ • chenLuM α₂ β₂ • x := by rw [← hcase]
          _ = (chenLuM α₁ β₁)⁻¹ • (chenLuM α₂ β₂)⁻¹ • x := by rw [hsq]
          _ = (chenLuM α₁ β₁)⁻¹ • (chenLuM α₁ β₁)⁻¹ • x := by rw [hinv_eq]
          _ = chenLuM α₁ β₁ • x := hsq_inv α₁ β₁ x
      · calc (chenLuM α₁ β₁)⁻¹ • chenLuM α₂ β₂ • (chenLuM α₁ β₁)⁻¹ • x
              = (chenLuM α₁ β₁)⁻¹ • chenLuM α₂ β₂ • (chenLuM α₂ β₂)⁻¹ • x := by rw [← hinv_eq]
          _ = (chenLuM α₁ β₁)⁻¹ • x := by rw [smul_inv_smul]
    rw [hbot, Subgroup.mem_bot] at hfix
    exact (inv_mul_eq_one.mp hfix).symm
  · right
    have hinv_eq : (chenLuM α₂ β₂)⁻¹ • x = chenLuM α₁ β₁ • x := by
      rcases mem_chenLuOrbit_iff.mp hm2inv_mem with h | h | h
      · exact absurd h hm2invx_ne
      · exact h
      · exact absurd (hcase.trans h.symm) hm2_ne_inv
    have hfix : chenLuM α₁ β₁ * chenLuM α₂ β₂ ∈
        fixingSubgroup PSL(2, F) {x, chenLuM α₁ β₁ • x, (chenLuM α₁ β₁)⁻¹ • x} := by
      simp only [mem_fixingSubgroup_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
        forall_eq_or_imp, forall_eq, mul_smul]
      refine ⟨by rw [hcase, smul_inv_smul], ?_, ?_⟩
      · calc chenLuM α₁ β₁ • chenLuM α₂ β₂ • chenLuM α₁ β₁ • x
              = chenLuM α₁ β₁ • chenLuM α₂ β₂ • (chenLuM α₂ β₂)⁻¹ • x := by rw [← hinv_eq]
          _ = chenLuM α₁ β₁ • x := by rw [smul_inv_smul]
      · calc chenLuM α₁ β₁ • chenLuM α₂ β₂ • (chenLuM α₁ β₁)⁻¹ • x
              = chenLuM α₁ β₁ • chenLuM α₂ β₂ • chenLuM α₂ β₂ • x := by rw [← hcase]
          _ = chenLuM α₁ β₁ • (chenLuM α₂ β₂)⁻¹ • x := by rw [hsq]
          _ = chenLuM α₁ β₁ • chenLuM α₁ β₁ • x := by rw [hinv_eq]
          _ = (chenLuM α₁ β₁)⁻¹ • x := hsq α₁ β₁ x
    rw [hbot, Subgroup.mem_bot] at hfix
    exact eq_inv_of_mul_eq_one_right hfix

/-- Two Chen–Lu `1`-factors sharing any hyperedge must coincide. -/
theorem disjoint_edges_chenLuFactor_of_ne {hq : Fintype.card F % 3 = 2}
    {α₁ α₂ : Fˣ} {β₁ β₂ : F} (hne : chenLuFactor hq α₁ β₁ ≠ chenLuFactor hq α₂ β₂) :
    Disjoint (chenLuFactor hq α₁ β₁).edges (chenLuFactor hq α₂ β₂).edges := by
  refine Finset.disjoint_left.mpr fun e he₁ he₂ ↦ hne ?_
  rcases mem_edges_chenLuFactor_iff.mp he₁ with ⟨x, rfl⟩
  rcases mem_edges_chenLuFactor_iff.mp he₂ with ⟨y, hy⟩
  have horb : chenLuOrbit α₁ β₁ x = chenLuOrbit α₂ β₂ x :=
    hy.symm.trans (chenLuOrbit_eq_of_mem (hy.symm ▸ mem_chenLuOrbit_self α₁ β₁ x)).symm
  rcases chenLuM_eq_or_eq_inv_of_orbit_eq hq horb with h | h
  · rcases chenLuM_eq_iff.mp h with ⟨rfl, rfl⟩; rfl
  · rcases chenLuM_eq_inv_iff.mp h with ⟨rfl, rfl⟩; exact (chenLuFactor_neg_add hq α₁ β₁).symm

/-- Exact equality criterion for Chen–Lu `1`-factors: `F_{α₁,β₁} = F_{α₂,β₂}` iff
`(α₂, β₂) = (α₁, β₁)` or `(α₂, β₂) = (-α₁, α₁ + β₁)`. -/
theorem chenLuFactor_eq_iff {hq : Fintype.card F % 3 = 2} {α₁ α₂ : Fˣ} {β₁ β₂ : F} :
    chenLuFactor hq α₁ β₁ = chenLuFactor hq α₂ β₂ ↔
      (α₂ = α₁ ∧ β₂ = β₁) ∨ (α₂ = -α₁ ∧ β₂ = (α₁ : F) + β₁) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmem : chenLuOrbit α₁ β₁ ∞ ∈ (chenLuFactor hq α₂ β₂).edges :=
      h ▸ chenLuOrbit_mem_edges_chenLuFactor hq α₁ β₁ ∞
    rcases mem_edges_chenLuFactor_iff.mp hmem with ⟨y, hy⟩
    have horb : chenLuOrbit α₁ β₁ ∞ = chenLuOrbit α₂ β₂ ∞ :=
      hy.symm.trans (chenLuOrbit_eq_of_mem (hy.symm ▸ mem_chenLuOrbit_self α₁ β₁ ∞)).symm
    rcases chenLuM_eq_or_eq_inv_of_orbit_eq hq horb with hm | hm
    · exact Or.inl (chenLuM_eq_iff.mp hm)
    · exact Or.inr (chenLuM_eq_inv_iff.mp hm)
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact (chenLuFactor_neg_add hq α₁ β₁).symm

/-- `F_{α,β} = F_{1,0}` iff `(α, β) = (1, 0)` or `(α, β) = (-1, 1)`. -/
theorem chenLuFactor_eq_one_zero_iff (hq : Fintype.card F % 3 = 2) (α : Fˣ) (β : F) :
    chenLuFactor hq α β = chenLuFactor hq 1 0 ↔ (α = 1 ∧ β = 0) ∨ (α = -1 ∧ β = 1) := by
  rw [eq_comm, chenLuFactor_eq_iff]; simp

/-- The Chen–Lu family `ℱ_q = {F_{α,β} | α ∈ Fˣ, β ∈ F}` of `1`-factors of `K_{q+1}^3`. -/
noncomputable def chenLuFactorization (hq : Fintype.card F % 3 = 2) :
    Finset (TauCeti.UniformHypergraph 3 (OnePoint F)) :=
  Finset.univ.image (fun p : Fˣ × F ↦ chenLuFactor hq p.1 p.2)

/-- Definitional unfolding of `chenLuFactorization`. -/
lemma chenLuFactorization_def (hq : Fintype.card F % 3 = 2) :
    chenLuFactorization hq = Finset.univ.image (fun p : Fˣ × F ↦ chenLuFactor hq p.1 p.2) := by rfl

/-- Membership characterization for `chenLuFactorization hq`. -/
@[simp] theorem mem_chenLuFactorization_iff {hq : Fintype.card F % 3 = 2}
    {G : TauCeti.UniformHypergraph 3 (OnePoint F)} :
    G ∈ chenLuFactorization hq ↔ ∃ (α : Fˣ) (β : F), chenLuFactor hq α β = G := by
  simp [chenLuFactorization_def]

/-- Every `F_{α,β}` belongs to `ℱ_q`. -/
theorem chenLuFactor_mem_chenLuFactorization (hq : Fintype.card F % 3 = 2)
    (α : Fˣ) (β : F) : chenLuFactor hq α β ∈ chenLuFactorization hq :=
  mem_chenLuFactorization_iff.mpr ⟨α, β, rfl⟩

private lemma two_mul_card_chenLuFactorization (hq : Fintype.card F % 3 = 2) :
    2 * #(chenLuFactorization hq) = Fintype.card F * (Fintype.card F - 1) := by
  let φ : Fˣ × F → TauCeti.UniformHypergraph 3 (OnePoint F) := fun p ↦ chenLuFactor hq p.1 p.2
  have hfib : ∀ G ∈ chenLuFactorization hq, #(Finset.univ.filter (fun p ↦ φ p = G)) = 2 := by
    intro G hG
    rcases mem_chenLuFactorization_iff.mp hG with ⟨α₀, β₀, rfl⟩
    have hset : Finset.univ.filter (fun p : Fˣ × F ↦ φ p = chenLuFactor hq α₀ β₀) =
        {(α₀, β₀), (-α₀, (α₀ : F) + β₀)} := by
      ext ⟨α, β⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq, φ]
      rw [eq_comm, chenLuFactor_eq_iff]
    have hne : (α₀, β₀) ≠ (-α₀, (α₀ : F) + β₀) := fun h ↦
      α₀.ne_zero (by linear_combination -(congrArg Prod.snd h))
    rw [hset, Finset.card_pair hne]
  have hsum : ∑ G ∈ chenLuFactorization hq, #(Finset.univ.filter (fun p ↦ φ p = G)) =
      Fintype.card (Fˣ × F) := by
    rw [← Finset.card_univ]
    exact (Finset.card_eq_sum_card_fiberwise (f := φ) (s := Finset.univ)
      (t := chenLuFactorization hq) fun p _ ↦
        mem_chenLuFactorization_iff.mpr ⟨p.1, p.2, rfl⟩).symm
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, Fintype.card_prod,
    Fintype.card_units] at hsum
  rw [mul_comm 2, mul_comm (Fintype.card F), hsum]

/-- The Chen–Lu `1`-factorisation `ℱ_q` consists of `q * (q - 1) / 2` distinct `1`-factors. -/
theorem card_chenLuFactorization (hq : Fintype.card F % 3 = 2) :
    #(chenLuFactorization hq) = Fintype.card F * (Fintype.card F - 1) / 2 := by
  rw [← two_mul_card_chenLuFactorization hq, Nat.mul_div_right _ (by omega : 0 < 2)]

private lemma six_mul_choose_three (n : ℕ) : 6 * n.choose 3 = n * (n - 1) * (n - 2) := by
  have h2 : ∀ m : ℕ, 2 * m.choose 2 = m * (m - 1) := fun m ↦ by
    induction m with
    | zero => rfl
    | succ k ih =>
      rcases k with _ | d; · rfl
      rw [Nat.choose_succ_succ, Nat.mul_add, ih, Nat.choose_one_right]; simp; ring
  induction n with
  | zero => rfl
  | succ m ih =>
    rcases m with _ | _ | d; · rfl
    · rfl
    · rw [Nat.choose_succ_succ, Nat.mul_add, ih,
        show 6 * (d + 2).choose 2 = 3 * (2 * (d + 2).choose 2) by ring, h2 (d + 2)]
      simp only [Nat.add_sub_cancel, show d + 1 + 1 + 1 - 2 = d + 1 by omega,
        show d + 1 + 1 - 1 = d + 1 by omega, show d + 1 + 1 - 2 = d by omega]; ring

/-- **Chen–Lu Lemma 5.2**: For every finite field `F` with `Fintype.card F % 3 = 2`, the family
`ℱ_q = chenLuFactorization hq` is a `1`-factorisation of the complete `3`-uniform hypergraph
`K_{q+1}^3` on `OnePoint F`. -/
theorem isOneFactorization_chenLuFactorization (hq : Fintype.card F % 3 = 2) :
    (TauCeti.UniformHypergraph.complete 3 (OnePoint F)).IsOneFactorization
      (chenLuFactorization hq) := by
  have h1f : ∀ G ∈ chenLuFactorization hq,
      (TauCeti.UniformHypergraph.complete 3 (OnePoint F)).IsOneFactor G := fun G hG ↦ by
    rcases mem_chenLuFactorization_iff.mp hG with ⟨α, β, rfl⟩; exact isOneFactor_chenLuFactor hq α β
  have hpair : (chenLuFactorization hq : Set (TauCeti.UniformHypergraph 3 (OnePoint F))).Pairwise
      (Disjoint on TauCeti.UniformHypergraph.edges) := fun G₁ hG₁ G₂ hG₂ hne ↦ by
    rcases mem_chenLuFactorization_iff.mp hG₁ with ⟨α₁, β₁, rfl⟩
    rcases mem_chenLuFactorization_iff.mp hG₂ with ⟨α₂, β₂, rfl⟩
    exact disjoint_edges_chenLuFactor_of_ne hne
  refine isOneFactorization_iff.mpr ⟨h1f, hpair, fun e ↦ ?_⟩
  let U : Finset (Finset (OnePoint F)) :=
    (chenLuFactorization hq).biUnion TauCeti.UniformHypergraph.edges
  have hsub : U ⊆ (TauCeti.UniformHypergraph.complete 3 (OnePoint F)).edges := fun f hf ↦ by
    rcases Finset.mem_biUnion.mp hf with ⟨G, hG, hfG⟩; exact (h1f G hG).edges_subset hfG
  have hcardU : #U = #(TauCeti.UniformHypergraph.complete 3 (OnePoint F)).edges := by
    have h6U : 6 * #U = (Fintype.card F + 1) * Fintype.card F * (Fintype.card F - 1) := by
      rw [Finset.card_biUnion hpair]
      have h3sum : ∑ G ∈ chenLuFactorization hq, 3 * #G.edges =
          #(chenLuFactorization hq) * (Fintype.card F + 1) := by
        rw [Finset.sum_congr rfl fun G hG ↦ by
          simpa [card_onePoint] using (h1f G hG).mul_card_edges, Finset.sum_const, smul_eq_mul]
      calc 6 * ∑ G ∈ chenLuFactorization hq, #G.edges
            = 2 * ∑ G ∈ chenLuFactorization hq, 3 * #G.edges := by
              rw [← Finset.mul_sum]; ring
        _ = (2 * #(chenLuFactorization hq)) * (Fintype.card F + 1) := by rw [h3sum]; ring
        _ = (Fintype.card F * (Fintype.card F - 1)) * (Fintype.card F + 1) := by
              rw [two_mul_card_chenLuFactorization hq]
        _ = (Fintype.card F + 1) * Fintype.card F * (Fintype.card F - 1) := by ring
    have h6K : 6 * #(TauCeti.UniformHypergraph.complete 3 (OnePoint F)).edges =
        (Fintype.card F + 1) * Fintype.card F * (Fintype.card F - 1) := by
      rw [card_edges_complete, card_onePoint, six_mul_choose_three]
      simp [show Fintype.card F + 1 - 2 = Fintype.card F - 1 by omega]
    omega
  rw [← Finset.eq_of_subset_of_card_le hsub hcardU.ge, Finset.mem_biUnion]

/-- **Remark 2.2 (`rmk:relabeling`)**: Relabelling vertices by `g_{α₁⁻¹, -α₁⁻¹ * β₁}` gives an
explicit hypergraph isomorphism from `F_{α₁,β₁} ∪ F_{α₂,β₂}` to
`F_{1,0} ∪ F_{α₁⁻¹ * α₂, α₁⁻¹ * (β₂ - β₁)}`. -/
noncomputable def relabeling_iso_union (hq : Fintype.card F % 3 = 2)
    (α₁ α₂ : Fˣ) (β₁ β₂ : F) :
    ((chenLuFactor hq α₁ β₁).union (chenLuFactor hq α₂ β₂)).Iso
      ((chenLuFactor hq 1 0).union
        (chenLuFactor hq (α₁⁻¹ * α₂) ((α₁ : F)⁻¹ * (β₂ - β₁)))) where
  toEquiv := MulAction.toPerm (affinePGL α₁⁻¹ (-((α₁ : F)⁻¹) * β₁))
  mem_edges_iff e _ := by
    have h1 : (chenLuFactor hq α₁ β₁).mapEquiv
        (MulAction.toPerm (affinePGL α₁⁻¹ (-((α₁ : F)⁻¹) * β₁))) = chenLuFactor hq 1 0 := by
      rw [chenLuFactor_mapEquiv_affinePGL, inv_mul_cancel]
      simp only [Units.val_inv_eq_inv_val]
      rw [show (α₁ : F)⁻¹ * β₁ + -((α₁ : F)⁻¹) * β₁ = 0 by ring]
    have h2 : (chenLuFactor hq α₂ β₂).mapEquiv
        (MulAction.toPerm (affinePGL α₁⁻¹ (-((α₁ : F)⁻¹) * β₁))) =
        chenLuFactor hq (α₁⁻¹ * α₂) ((α₁ : F)⁻¹ * (β₂ - β₁)) := by
      rw [chenLuFactor_mapEquiv_affinePGL]
      simp only [Units.val_inv_eq_inv_val]
      rw [show (α₁ : F)⁻¹ * β₂ + -((α₁ : F)⁻¹) * β₁ = (α₁ : F)⁻¹ * (β₂ - β₁) by ring]
    rw [← h1, ← h2, ← mapEquiv_union, map_mem_mapEquiv_edges_iff]

/-- The underlying permutation of `relabeling_iso_union` is `g_{α₁⁻¹, -α₁⁻¹ * β₁}`. -/
@[simp] theorem relabeling_iso_union_toEquiv (hq : Fintype.card F % 3 = 2)
    (α₁ α₂ : Fˣ) (β₁ β₂ : F) :
    (relabeling_iso_union hq α₁ α₂ β₁ β₂).toEquiv =
      MulAction.toPerm (affinePGL α₁⁻¹ (-((α₁ : F)⁻¹) * β₁)) := by rfl

end Factors

/-! ### 4. Section 3: Subgroup `H_{α,β}`, Lemma 3.1, and `ZMod 5` counterexample -/

section ConnectednessAndLemma31

variable {F : Type*} [Field F]

/-- The subgroup `H_{α,β} = ⟨f, m_{α,β}⟩ ≤ PSL(2, F)` attached to the pair `(F_{1,0}, F_{α,β})`. -/
def chenLuSubgroup (α : Fˣ) (β : F) : Subgroup PSL(2, F) :=
  Subgroup.closure {chenLuF F, chenLuM α β}

/-- Definitional unfolding of `chenLuSubgroup`. -/
lemma chenLuSubgroup_def (α : Fˣ) (β : F) :
    chenLuSubgroup α β = Subgroup.closure {chenLuF F, chenLuM α β} := by rfl

/-- `f ∈ H_{α,β}`. -/
@[simp] theorem chenLuF_mem_chenLuSubgroup (α : Fˣ) (β : F) :
    chenLuF F ∈ chenLuSubgroup α β := Subgroup.subset_closure (by simp)

/-- `m_{α,β} ∈ H_{α,β}`. -/
@[simp] theorem chenLuM_mem_chenLuSubgroup (α : Fˣ) (β : F) :
    chenLuM α β ∈ chenLuSubgroup α β := Subgroup.subset_closure (by simp)

/-- `H_{-α, α + β} = H_{α,β}`. -/
@[simp] theorem chenLuSubgroup_neg_add (α : Fˣ) (β : F) :
    chenLuSubgroup (-α) ((α : F) + β) = chenLuSubgroup α β := by
  refine le_antisymm ?_ ?_
  · rw [chenLuSubgroup_def, Subgroup.closure_le]
    rintro g (rfl | rfl)
    · exact chenLuF_mem_chenLuSubgroup α β
    · rw [chenLuM_neg_add]; exact Subgroup.inv_mem _ (chenLuM_mem_chenLuSubgroup α β)
  · rw [chenLuSubgroup_def, Subgroup.closure_le]
    rintro g (rfl | rfl)
    · exact chenLuF_mem_chenLuSubgroup (-α) ((α : F) + β)
    · rw [show chenLuM α β = (chenLuM (-α) ((α : F) + β))⁻¹ by simp]
      exact Subgroup.inv_mem _ (chenLuM_mem_chenLuSubgroup (-α) ((α : F) + β))

variable [Fintype F] [DecidableEq F]

/-- The union `F_{1,0} ∪ F_{α,β}` is connected if and only if `H_{α,β} = ⟨f, m_{α,β}⟩` acts
transitively on `OnePoint F`. -/
theorem isConnected_union_iff_isPretransitive (hq : Fintype.card F % 3 = 2) (α : Fˣ) (β : F) :
    ((chenLuFactor hq 1 0).union (chenLuFactor hq α β)).IsConnected ↔
      MulAction.IsPretransitive (chenLuSubgroup α β) (OnePoint F) := by
  set U := (chenLuFactor hq 1 0).union (chenLuFactor hq α β)
  have hstep : ∀ x y : OnePoint F, U.toHypergraph.Adj x y ↔
      y ∈ chenLuOrbit (1 : Fˣ) (0 : F) x ∨ y ∈ chenLuOrbit α β x := fun x y ↦ by
    refine ⟨?_, ?_⟩
    · rintro ⟨s, hs, hx, hy⟩
      rw [toHypergraph_edgeSet] at hs
      rcases hs with ⟨e, he, rfl⟩
      rw [Finset.mem_coe] at hx hy
      rcases mem_union_edges_iff.mp he with he1 | he2
      · rcases mem_edges_chenLuFactor_iff.mp he1 with ⟨z, rfl⟩
        exact Or.inl (chenLuOrbit_eq_of_mem hx ▸ hy)
      · rcases mem_edges_chenLuFactor_iff.mp he2 with ⟨z, rfl⟩
        exact Or.inr (chenLuOrbit_eq_of_mem hx ▸ hy)
    · rintro (hy | hy)
      · exact ⟨(chenLuOrbit (1 : Fˣ) (0 : F) x : Set (OnePoint F)),
          coe_mem_toHypergraph_edgeSet.mpr (mem_union_edges_iff.mpr
            (Or.inl (chenLuOrbit_mem_edges_chenLuFactor hq 1 0 x))),
          Finset.mem_coe.mpr (mem_chenLuOrbit_self 1 0 x), Finset.mem_coe.mpr hy⟩
      · exact ⟨(chenLuOrbit α β x : Set (OnePoint F)),
          coe_mem_toHypergraph_edgeSet.mpr (mem_union_edges_iff.mpr
            (Or.inr (chenLuOrbit_mem_edges_chenLuFactor hq α β x))),
          Finset.mem_coe.mpr (mem_chenLuOrbit_self α β x), Finset.mem_coe.mpr hy⟩
  have hreach : ∀ x y : OnePoint F,
      Relation.ReflTransGen U.toHypergraph.Adj x y ↔ ∃ g : chenLuSubgroup α β, g • x = y := by
    intro x y; refine ⟨fun hr ↦ ?_, fun ⟨⟨g, hg⟩, hgx⟩ ↦ ?_⟩
    · induction hr with
      | refl => exact ⟨1, one_smul _ _⟩
      | @tail z w _ hadj ih =>
        rcases ih with ⟨g, hg⟩
        rcases (hstep z w).mp hadj with hw | hw
        · rcases mem_chenLuOrbit_iff.mp hw with rfl | rfl | rfl
          · exact ⟨g, hg⟩
          · exact ⟨⟨chenLuF F, chenLuF_mem_chenLuSubgroup α β⟩ * g, by
              simp [mul_smul, chenLuM_one_zero, hg]⟩
          · exact ⟨⟨(chenLuF F)⁻¹, Subgroup.inv_mem _ (chenLuF_mem_chenLuSubgroup α β)⟩ * g, by
              simp [mul_smul, chenLuM_one_zero, hg]⟩
        · rcases mem_chenLuOrbit_iff.mp hw with rfl | rfl | rfl
          · exact ⟨g, hg⟩
          · exact ⟨⟨chenLuM α β, chenLuM_mem_chenLuSubgroup α β⟩ * g, by simp [mul_smul, hg]⟩
          · exact ⟨⟨(chenLuM α β)⁻¹, Subgroup.inv_mem _ (chenLuM_mem_chenLuSubgroup α β)⟩ * g, by
              simp [mul_smul, hg]⟩
    · subst hgx
      have hcl : ∀ (h : PSL(2, F)), h ∈ chenLuSubgroup α β →
          ∀ z : OnePoint F, Relation.ReflTransGen U.toHypergraph.Adj z (h • z) := fun h hh ↦
        Subgroup.closure_induction
          (p := fun h _ ↦ ∀ z : OnePoint F, Relation.ReflTransGen U.toHypergraph.Adj z (h • z))
          (fun s hs z ↦ by
            rcases hs with rfl | rfl
            · exact Relation.ReflTransGen.single ((hstep z _).mpr
                (Or.inl (mem_chenLuOrbit_iff.mpr (Or.inr (Or.inl (by simp))))))
            · exact Relation.ReflTransGen.single ((hstep z _).mpr
                (Or.inr (mem_chenLuOrbit_iff.mpr (Or.inr (Or.inl rfl))))))
          (fun z ↦ by simpa using Relation.ReflTransGen.refl)
          (fun a b _ _ iha ihb z ↦ by rw [mul_smul]; exact (ihb z).trans (iha (b • z)))
          (fun a _ iha z ↦ by
            have hsymm : ∀ {u v : OnePoint F}, Relation.ReflTransGen U.toHypergraph.Adj u v →
                Relation.ReflTransGen U.toHypergraph.Adj v u := fun hrel ↦ by
              induction hrel with
              | refl => exact .refl
              | tail _ hadj ih => exact (Relation.ReflTransGen.single hadj.symm).trans ih
            have hback := iha (a⁻¹ • z); rw [smul_inv_smul] at hback; exact hsymm hback)
          hh
      exact hcl g hg x
  rw [isConnected_iff, Hypergraph.isConnected_def]
  refine ⟨fun ⟨_, hconn⟩ ↦ ⟨fun x y ↦ (hreach x y).mp (hconn (by simp) (by simp)).2.2⟩,
    fun htrans ↦ ⟨⟨∞, by simp⟩, fun x hx y hy ↦
      ⟨hx, hy, (hreach x y).mpr (MulAction.exists_smul_eq (chenLuSubgroup α β) x y)⟩⟩⟩

/-- **Lemma 3.1 (repaired, part 1)**: `ℱ_q` is a connected `1`-factorisation of `K_{q+1}^3` if and
only if `H_{α,β} = ⟨f, m_{α,β}⟩` acts transitively on `OnePoint F` for every `(α, β)` with
`F_{α,β} ≠ F_{1,0}`. -/
theorem isConnectedOneFactorization_iff_forall_isPretransitive (hq : Fintype.card F % 3 = 2) :
    (TauCeti.UniformHypergraph.complete 3 (OnePoint F)).IsConnectedOneFactorization
        (chenLuFactorization hq) ↔
      ∀ (α : Fˣ) (β : F), chenLuFactor hq α β ≠ chenLuFactor hq 1 0 →
        MulAction.IsPretransitive (chenLuSubgroup α β) (OnePoint F) := by
  rw [isConnectedOneFactorization_iff]
  refine ⟨fun ⟨_, hconn⟩ α β hne ↦ (isConnected_union_iff_isPretransitive hq α β).mp
      (hconn (chenLuFactor hq 1 0) (chenLuFactor_mem_chenLuFactorization hq 1 0)
        (chenLuFactor hq α β) (chenLuFactor_mem_chenLuFactorization hq α β) hne.symm),
    fun htrans ↦ ⟨isOneFactorization_chenLuFactorization hq, fun F₁ hF₁ F₂ hF₂ hne ↦ ?_⟩⟩
  rcases mem_chenLuFactorization_iff.mp hF₁ with ⟨α₁, β₁, rfl⟩
  rcases mem_chenLuFactorization_iff.mp hF₂ with ⟨α₂, β₂, rfl⟩
  let α₀ : Fˣ := α₁⁻¹ * α₂
  let β₀ : F := (α₁ : F)⁻¹ * (β₂ - β₁)
  have hne0 : chenLuFactor hq α₀ β₀ ≠ chenLuFactor hq 1 0 := fun heq ↦ hne <| by
    let σ : Equiv.Perm (OnePoint F) := MulAction.toPerm (affinePGL α₁⁻¹ (-((α₁ : F)⁻¹) * β₁))
    have h1 : (chenLuFactor hq α₁ β₁).mapEquiv σ = chenLuFactor hq 1 0 := by
      rw [chenLuFactor_mapEquiv_affinePGL, inv_mul_cancel]
      simp only [Units.val_inv_eq_inv_val]
      rw [show (α₁ : F)⁻¹ * β₁ + -((α₁ : F)⁻¹) * β₁ = 0 by ring]
    have h2 : (chenLuFactor hq α₂ β₂).mapEquiv σ = chenLuFactor hq α₀ β₀ := by
      rw [chenLuFactor_mapEquiv_affinePGL]
      simp only [Units.val_inv_eq_inv_val]
      rw [show (α₁ : F)⁻¹ * β₂ + -((α₁ : F)⁻¹) * β₁ = β₀ by simp [β₀]; ring]
    exact mapEquiv_injective σ (h1.trans (heq.symm.trans h2.symm))
  exact (relabeling_iso_union hq α₁ α₂ β₁ β₂).isConnected_iff.mpr
    ((isConnected_union_iff_isPretransitive hq α₀ β₀).mpr (htrans α₀ β₀ hne0))

/-- **Lemma 3.1 (repaired, part 2, explicit `Finset`)**: Whenever `F_{α,β} ≠ F_{1,0}`, the four
elements `f, f⁻¹, m_{α,β}, m_{α,β}⁻¹ ∈ H_{α,β}` form a `4`-element `Finset` of order-`3`
elements. -/
theorem exists_finset_card_four_orderOf_eq_three_chenLuSubgroup {hq : Fintype.card F % 3 = 2}
    {α : Fˣ} {β : F} (hne : chenLuFactor hq α β ≠ chenLuFactor hq 1 0) :
    ∃ S : Finset (chenLuSubgroup α β), #S = 4 ∧ ∀ g ∈ S, orderOf g = 3 := by
  classical
  let g0 : chenLuSubgroup α β := ⟨chenLuF F, chenLuF_mem_chenLuSubgroup α β⟩
  let g1 : chenLuSubgroup α β :=
    ⟨(chenLuF F)⁻¹, Subgroup.inv_mem _ (chenLuF_mem_chenLuSubgroup α β)⟩
  let g2 : chenLuSubgroup α β := ⟨chenLuM α β, chenLuM_mem_chenLuSubgroup α β⟩
  let g3 : chenLuSubgroup α β :=
    ⟨(chenLuM α β)⁻¹, Subgroup.inv_mem _ (chenLuM_mem_chenLuSubgroup α β)⟩
  have hf_ne_finv : chenLuF F ≠ (chenLuF F)⁻¹ := fun h ↦ by
    have hinf := congrArg (· • (∞ : OnePoint F)) h
    rw [chenLuF_smul_infty, chenLuF_inv_smul_infty, OnePoint.coe_eq_coe] at hinf
    exact zero_ne_one hinf
  have hm_ne_minv : chenLuM α β ≠ (chenLuM α β)⁻¹ := fun h ↦
    α.ne_zero (by linear_combination -(chenLuM_eq_inv_iff.mp h).2)
  have hm_ne_f : chenLuM α β ≠ chenLuF F := fun h ↦ by
    rw [← chenLuM_one_zero] at h
    rcases chenLuM_eq_iff.mp h with ⟨rfl, rfl⟩; exact hne rfl
  have hm_ne_finv : chenLuM α β ≠ (chenLuF F)⁻¹ := fun h ↦ by
    rw [← chenLuM_one_zero] at h
    rcases chenLuM_eq_inv_iff.mp h with ⟨rfl, rfl⟩
    exact hne (by simpa using chenLuFactor_neg_add hq (1 : Fˣ) (0 : F))
  have hne_val : ∀ {a b : chenLuSubgroup α β}, (a : PSL(2, F)) ≠ (b : PSL(2, F)) → a ≠ b :=
    fun h hab ↦ h (congrArg Subtype.val hab)
  refine ⟨{g0, g1, g2, g3}, ?_, fun g hg ↦ ?_⟩
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
    · exact hne_val hm_ne_minv
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne_val hm_ne_finv.symm, hne_val fun h ↦ hm_ne_f (inv_injective h).symm⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne_val hf_ne_finv, hne_val hm_ne_f.symm,
        hne_val fun h ↦ hm_ne_finv (by simpa [g0, g3] using congrArg Inv.inv h.symm)⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · rw [← Subgroup.orderOf_coe]; exact orderOf_chenLuF
    · rw [← Subgroup.orderOf_coe]; simp [g1, orderOf_inv]
    · rw [← Subgroup.orderOf_coe]; exact orderOf_chenLuM α β
    · rw [← Subgroup.orderOf_coe]; simp [g3, orderOf_inv]

/-- **Lemma 3.1 (repaired, part 2, `Nat.card`)**: Whenever `F_{α,β} ≠ F_{1,0}`, `H_{α,β}` has at
least `4` elements of order `3`. -/
theorem four_le_card_orderOf_eq_three_chenLuSubgroup {hq : Fintype.card F % 3 = 2}
    {α : Fˣ} {β : F} (hne : chenLuFactor hq α β ≠ chenLuFactor hq 1 0) :
    4 ≤ Nat.card {g : chenLuSubgroup α β | orderOf g = 3} := by
  rcases exists_finset_card_four_orderOf_eq_three_chenLuSubgroup hne with ⟨S, hcard, hord⟩
  rw [Nat.card_coe_set_eq, ← hcard, ← Set.ncard_coe_finset S]
  exact Set.ncard_le_ncard (fun g hg ↦ hord g hg) (Set.toFinite _)

end ConnectednessAndLemma31

/-- **Counterexample to the unguarded statement of Lemma 3.1 (`ZMod 5`)**: `ℱ_5` is a connected
`1`-factorisation of `K_6^3`, yet for `(α, β) = (1, 0)` (where `F_{1,0} = F_{1,0}`), the subgroup
`H_{1,0} = ⟨f⟩` does not act transitively on `OnePoint (ZMod 5)` and has only `2` elements of
order `3`. -/
theorem lemma3_1_counterexample_zmod5 :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    let hq : Fintype.card (ZMod 5) % 3 = 2 := by rw [ZMod.card]
    (TauCeti.UniformHypergraph.complete 3 (OnePoint (ZMod 5))).IsConnectedOneFactorization
        (chenLuFactorization hq) ∧
      ¬ MulAction.IsPretransitive (chenLuSubgroup (1 : (ZMod 5)ˣ) (0 : ZMod 5))
          (OnePoint (ZMod 5)) ∧
      Nat.card {g : chenLuSubgroup (1 : (ZMod 5)ˣ) (0 : ZMod 5) | orderOf g = 3} = 2 := by
  intro h5 hq
  refine ⟨?_, ?_, ?_⟩
  · have h1f := isOneFactorization_chenLuFactorization hq
    refine isConnectedOneFactorization_iff.mpr ⟨h1f, fun F₁ hF₁ F₂ hF₂ hne ↦ ?_⟩
    have hF1 := (isOneFactorization_iff.mp h1f).1 F₁ hF₁
    have hF2 := (isOneFactorization_iff.mp h1f).1 F₂ hF₂
    have hdisj := h1f.disjoint_edges hF₁ hF₂ hne
    rw [isConnected_iff, Hypergraph.isConnected_def]
    refine ⟨⟨∞, by simp⟩, fun u _ v _ ↦ ?_⟩
    obtain ⟨e₁, ⟨he₁, hu₁⟩, _⟩ := (isOneFactor_iff.mp hF1).2 u
    obtain ⟨e₁', ⟨he₁', hv₁'⟩, _⟩ := (isOneFactor_iff.mp hF1).2 v
    by_cases heq : e₁ = e₁'
    · subst heq
      exact Hypergraph.VertReachable.of_mem_edgeSet
        (coe_mem_toHypergraph_edgeSet.mpr (mem_union_edges_iff.mpr (Or.inl he₁)))
        (Finset.mem_coe.mpr hu₁) (Finset.mem_coe.mpr hv₁')
    · have huniv : e₁ ∪ e₁' = Finset.univ := Finset.eq_univ_of_card _ <| by
        rw [Finset.card_union_of_disjoint (hF1.disjoint_of_ne he₁ he₁' heq),
          F₁.edge_card e₁ he₁, F₁.edge_card e₁' he₁', card_onePoint, ZMod.card]
      obtain ⟨e₂, ⟨he₂, hu₂⟩, _⟩ := (isOneFactor_iff.mp hF2).2 u
      have he2_ne : e₂ ≠ e₁ := fun h ↦ Finset.disjoint_left.mp hdisj (h.symm ▸ he₁) he₂
      have hnot_sub : ¬ e₂ ⊆ e₁ := fun hsub ↦ he2_ne (Finset.eq_of_subset_of_card_le hsub
        (by rw [F₁.edge_card e₁ he₁, F₂.edge_card e₂ he₂]))
      rcases Finset.not_subset.mp hnot_sub with ⟨w, hw₂, hw₁⟩
      have hw₁' : w ∈ e₁' :=
        (Finset.mem_union.mp (huniv.symm ▸ Finset.mem_univ w)).resolve_left hw₁
      exact (Hypergraph.VertReachable.of_mem_edgeSet
          (coe_mem_toHypergraph_edgeSet.mpr (mem_union_edges_iff.mpr (Or.inr he₂)))
          (Finset.mem_coe.mpr hu₂) (Finset.mem_coe.mpr hw₂)).trans
        (Hypergraph.VertReachable.of_mem_edgeSet
          (coe_mem_toHypergraph_edgeSet.mpr (mem_union_edges_iff.mpr (Or.inl he₁')))
          (Finset.mem_coe.mpr hw₁') (Finset.mem_coe.mpr hv₁'))
  · intro htrans
    obtain ⟨⟨g, hg⟩, hg2⟩ := MulAction.exists_smul_eq
      (chenLuSubgroup (1 : (ZMod 5)ˣ) (0 : ZMod 5))
      (∞ : OnePoint (ZMod 5)) ((2 : ZMod 5) : OnePoint (ZMod 5))
    have hsub : chenLuSubgroup (1 : (ZMod 5)ˣ) (0 : ZMod 5) =
        Subgroup.zpowers (chenLuF (ZMod 5)) := by
      rw [chenLuSubgroup_def, chenLuM_one_zero, Set.pair_eq_singleton, Subgroup.zpowers_eq_closure]
    have hgz : g ∈ Subgroup.zpowers (chenLuF (ZMod 5)) := by rw [← hsub]; exact hg
    rcases Subgroup.mem_zpowers_iff.mp hgz with ⟨k, rfl⟩
    have hmem : ((2 : ZMod 5) : OnePoint (ZMod 5)) ∈
        chenLuOrbit (1 : (ZMod 5)ˣ) (0 : ZMod 5) ∞ :=
      mem_chenLuOrbit_iff_exists_zpow.mpr ⟨k, by simpa [chenLuM_one_zero] using hg2⟩
    rcases mem_chenLuOrbit_iff.mp hmem with h | h | h
    · exact OnePoint.coe_ne_infty (2 : ZMod 5) h
    · rw [chenLuM_one_zero, chenLuF_smul_infty, OnePoint.coe_eq_coe] at h
      exact absurd h (by decide)
    · rw [chenLuM_one_zero, chenLuF_inv_smul_infty, OnePoint.coe_eq_coe] at h
      exact absurd h (by decide)
  · set H := chenLuSubgroup (1 : (ZMod 5)ˣ) (0 : ZMod 5)
    let a : H := ⟨chenLuF (ZMod 5), chenLuF_mem_chenLuSubgroup 1 0⟩
    let b : H := ⟨(chenLuF (ZMod 5))⁻¹, Subgroup.inv_mem _ (chenLuF_mem_chenLuSubgroup 1 0)⟩
    have hab : a ≠ b := fun h ↦ by
      have hinf := congrArg (· • (∞ : OnePoint (ZMod 5))) (congrArg Subtype.val h)
      rw [chenLuF_smul_infty, chenLuF_inv_smul_infty, OnePoint.coe_eq_coe] at hinf
      exact zero_ne_one hinf
    have hset : {g : H | orderOf g = 3} = ({a, b} : Set H) := by
      ext g; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun hord ↦ ?_, fun h ↦ ?_⟩
      · have hsub : H = Subgroup.zpowers (chenLuF (ZMod 5)) := by
          rw [show H = chenLuSubgroup 1 0 from rfl, chenLuSubgroup_def, chenLuM_one_zero,
            Set.pair_eq_singleton, Subgroup.zpowers_eq_closure]
        have hg : g.1 ∈ Subgroup.zpowers (chenLuF (ZMod 5)) := by rw [← hsub]; exact g.2
        rcases Subgroup.mem_zpowers_iff.mp hg with ⟨k, hk⟩
        have hpow : (chenLuF (ZMod 5)) ^ k = (chenLuF (ZMod 5)) ^ (k % 3) := by
          have hdiv : k = 3 * (k / 3) + k % 3 := by omega
          conv_lhs => rw [hdiv, _root_.zpow_add, _root_.zpow_mul,
            show (chenLuF (ZMod 5)) ^ (3 : ℤ) = 1 by simp, _root_.one_zpow, one_mul]
        rw [hpow] at hk
        rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with h0 | h1 | h2
        · have hg1 : g = 1 := Subtype.ext (by simpa [h0] using hk.symm)
          rw [hg1, orderOf_one] at hord; exact absurd hord (by decide)
        · exact Or.inl (Subtype.ext (by simpa [h1, a] using hk.symm))
        · exact Or.inr (Subtype.ext (by rw [← hk, h2]; simp [b]))
      · rcases h with rfl | rfl
        · rw [← Subgroup.orderOf_coe]; exact orderOf_chenLuF
        · rw [← Subgroup.orderOf_coe]; simp [b, orderOf_inv]
    rw [hset, Nat.card_coe_set_eq, Set.ncard_pair hab]

end Papers.arxiv_2307_13196
