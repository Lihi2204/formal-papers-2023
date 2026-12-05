module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfonso Di Bartolo, Gianmarco La Rosa,
   "Biderivations of complete Lie algebras", arXiv:2307.15750, https://arxiv.org/abs/2307.15750,
   DOI: https://doi.org/10.1142/s0219498825500161. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_15750.CompleteSemisimple
public import Papers.arxiv_2307_15750.Matricial
public import Mathlib.Data.ZMod.Basic

import Mathlib.FieldTheory.Finite.Basic

/-!
# Symmetric and Skew-Symmetric Biderivations of Complete Lie Algebras

This module formalizes Section 4 of *Biderivations of complete Lie algebras* (`arXiv:2307.15750`):

* characterization of symmetric and skew-symmetric biderivations via symmetry and skew-symmetry of
  their basis coordinate matrices, and the decomposition `B = 2⁻¹ • B⁺ + 2⁻¹ • B⁻` when `2 ≠ 0`;
* Proposition 4.1: for a biderivation `B(x, y) = ⁅φ x, y⁆ = ⁅x, ψ y⁆` of a complete Lie algebra,
  `φ = -ψ` when `B` is symmetric and `φ = ψ` when `B` is skew-symmetric;
* Corollary 4.2: symmetric biderivations of a complete Lie algebra correspond uniquely to
  skew-commuting endomorphisms `φ` via `B(x, y) = ⁅φ x, y⁆`;
* Corollary 4.3: skew-symmetric biderivations of a complete Lie algebra over a field of
  characteristic different from `2` (and alternating biderivations in any characteristic)
  correspond uniquely to commuting endomorphisms `φ` via `B(x, y) = ⁅φ x, y⁆`;
* completeness of the two-dimensional non-abelian Lie algebra `L22 F` over any field `F`, together
  with a characteristic-`2` counterexample on `L22 (ZMod 2)` showing the necessity of `char(F) ≠ 2`
  in Corollary 4.3.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2307_15750

open scoped Matrix

/-! ### Matricial Symmetry and Decomposition -/

section MatricialSymmetry

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] {n : ℕ}

/-- A Lie biderivation `B` is symmetric if and only if every associated basis matrix `B_k` is
symmetric. -/
theorem isSymmetricBiderivation_iff_matrices_symm (b : Module.Basis (Fin n) R L)
    {B : L →ₗ[R] L →ₗ[R] L} :
    IsSymmetricBiderivation B ↔
      LieAlgebra.IsBiderivation B ∧ ∀ k : Fin n, (bilinMatrix b B k)ᵀ = bilinMatrix b B k := by
  rw [isSymmetricBiderivation_iff]
  refine and_congr Iff.rfl ⟨fun hsym k ↦ ?_, fun hmat x y ↦ ?_⟩
  · ext i j
    simp only [Matrix.transpose_apply, bilinMatrix_apply, hsym (b j) (b i)]
  · apply b.repr.injective
    ext k
    rw [bilin_repr_eq_dotProduct_mulVec, bilin_repr_eq_dotProduct_mulVec]
    have hT : (bilinMatrix b B k)ᵀ = bilinMatrix b B k := hmat k
    calc
      dotProduct (b.repr x) ((bilinMatrix b B k).mulVec (b.repr y))
          = dotProduct ((bilinMatrix b B k)ᵀ.mulVec (b.repr x)) (b.repr y) := by
        rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
      _ = dotProduct ((bilinMatrix b B k).mulVec (b.repr x)) (b.repr y) := by rw [hT]
      _ = dotProduct (b.repr y) ((bilinMatrix b B k).mulVec (b.repr x)) := dotProduct_comm _ _

/-- A Lie biderivation `B` is skew-symmetric if and only if every associated basis matrix `B_k` is
skew-symmetric. -/
theorem isSkewSymmetricBiderivation_iff_matrices_skew (b : Module.Basis (Fin n) R L)
    {B : L →ₗ[R] L →ₗ[R] L} :
    LieAlgebra.IsSkewSymmetricBiderivation B ↔
      LieAlgebra.IsBiderivation B ∧ ∀ k : Fin n, (bilinMatrix b B k)ᵀ = -bilinMatrix b B k := by
  rw [LieAlgebra.isSkewSymmetricBiderivation_iff]
  refine and_congr Iff.rfl ⟨fun hskew k ↦ ?_, fun hmat x y ↦ ?_⟩
  · ext i j
    simp only [Matrix.transpose_apply, Matrix.neg_apply, bilinMatrix_apply, hskew (b j) (b i),
      map_neg, Finsupp.coe_neg, Pi.neg_apply]
  · apply b.repr.injective
    ext k
    rw [map_neg, Finsupp.coe_neg, Pi.neg_apply, bilin_repr_eq_dotProduct_mulVec,
      bilin_repr_eq_dotProduct_mulVec]
    have hT : (bilinMatrix b B k)ᵀ = -bilinMatrix b B k := hmat k
    calc
      dotProduct (b.repr x) ((bilinMatrix b B k).mulVec (b.repr y))
          = dotProduct ((bilinMatrix b B k)ᵀ.mulVec (b.repr x)) (b.repr y) := by
        rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
      _ = dotProduct ((-bilinMatrix b B k).mulVec (b.repr x)) (b.repr y) := by rw [hT]
      _ = -dotProduct ((bilinMatrix b B k).mulVec (b.repr x)) (b.repr y) := by
        rw [Matrix.neg_mulVec, neg_dotProduct]
      _ = -dotProduct (b.repr y) ((bilinMatrix b B k).mulVec (b.repr x)) := by
        rw [dotProduct_comm]

/-- Over a field of characteristic different from `2`, every bilinear map `B` decomposes as
`B = 2⁻¹ • symmPart B + 2⁻¹ • skewPart B`. -/
theorem biderivation_eq_half_symmPart_add_half_skewPart {F M : Type*} [Field F] [LieRing M]
    [LieAlgebra F M] (h2 : (2 : F) ≠ 0) (B : M →ₗ[F] M →ₗ[F] M) :
    B = (2 : F)⁻¹ • symmPart B + (2 : F)⁻¹ • skewPart B := by
  rw [← smul_add, symmPart_add_skewPart, smul_smul, inv_mul_cancel₀ h2, one_smul]

end MatricialSymmetry

/-! ### Proposition 4.1 and Corollaries 4.2–4.3 -/

section CompleteSymmetry

/-- Proposition 4.1 (symmetric case): if `B(x, y) = ⁅φ x, y⁆ = ⁅x, ψ y⁆` is a symmetric
biderivation of a complete Lie algebra `L`, then `φ = -ψ`. -/
theorem prop_4_1_symmetric_end_eq_neg {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (hcomp : LieAlgebra.IsComplete R L) {B : L →ₗ[R] L →ₗ[R] L} {φ ψ : L →ₗ[R] L}
    (hpair : ∀ x y : L, B x y = ⁅φ x, y⁆ ∧ B x y = ⁅x, ψ y⁆)
    (hB : IsSymmetricBiderivation B) :
    φ = -ψ := by
  refine complete_end_unique_left hcomp fun y x ↦ ?_
  calc
    ⁅φ y, x⁆ = B y x := (hpair y x).1.symm
    _ = B x y := (isSymmetricBiderivation_iff.mp hB).2 y x
    _ = ⁅x, ψ y⁆ := (hpair x y).2
    _ = -⁅ψ y, x⁆ := by rw [← lie_skew]
    _ = ⁅(-ψ) y, x⁆ := by rw [LinearMap.neg_apply, neg_lie]

/-- Proposition 4.1 (skew-symmetric case): if `B(x, y) = ⁅φ x, y⁆ = ⁅x, ψ y⁆` is a
skew-symmetric biderivation of a complete Lie algebra `L`, then `φ = ψ`. -/
theorem prop_4_1_skewSymmetric_end_eq {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (hcomp : LieAlgebra.IsComplete R L) {B : L →ₗ[R] L →ₗ[R] L} {φ ψ : L →ₗ[R] L}
    (hpair : ∀ x y : L, B x y = ⁅φ x, y⁆ ∧ B x y = ⁅x, ψ y⁆)
    (hB : LieAlgebra.IsSkewSymmetricBiderivation B) :
    φ = ψ := by
  refine complete_end_unique_left hcomp fun y x ↦ ?_
  calc
    ⁅φ y, x⁆ = B y x := (hpair y x).1.symm
    _ = -B x y := (LieAlgebra.isSkewSymmetricBiderivation_iff.mp hB).2 y x
    _ = -⁅x, ψ y⁆ := by rw [(hpair x y).2]
    _ = ⁅ψ y, x⁆ := by rw [← lie_skew, neg_neg]

/-- Corollary 4.2: a bilinear map `B` on a complete Lie algebra `L` over a field is a symmetric
biderivation if and only if there exists a unique skew-commuting linear map `φ : L →ₗ[F] L`
such that `B x y = ⁅φ x, y⁆` for all `x, y : L`. -/
theorem cor_4_2_symmetric_biderivation_iff {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    (hcomp : LieAlgebra.IsComplete F L) (B : L →ₗ[F] L →ₗ[F] L) :
    IsSymmetricBiderivation B ↔
      ∃! φ : L →ₗ[F] L, LieAlgebra.IsSkewCommuting φ ∧ ∀ x y : L, B x y = ⁅φ x, y⁆ := by
  constructor
  · intro hB
    obtain ⟨φ, ψ, hpair⟩ :=
      (prop_3_1_complete_biderivation_iff hcomp B).mp (isSymmetricBiderivation_iff.mp hB).1
    have hφψ : φ = -ψ := prop_4_1_symmetric_end_eq_neg hcomp hpair hB
    have hψ : ψ = -φ := by rw [hφψ, neg_neg]
    refine ⟨φ, ⟨LieAlgebra.isSkewCommuting_iff.mpr fun x y ↦ ?_, fun x y ↦ (hpair x y).1⟩,
      fun φ' ⟨_, hφ'⟩ ↦ ?_⟩
    · calc
        ⁅φ x, y⁆ = B x y := (hpair x y).1.symm
        _ = ⁅x, ψ y⁆ := (hpair x y).2
        _ = -⁅x, φ y⁆ := by rw [hψ, LinearMap.neg_apply, lie_neg]
    · exact complete_end_unique_left hcomp fun x y ↦ (hφ' x y).symm.trans (hpair x y).1
  · rintro ⟨φ, ⟨hskew, hB⟩, _⟩
    have hskew' := LieAlgebra.isSkewCommuting_iff.mp hskew
    rw [isSymmetricBiderivation_iff]
    refine ⟨isBiderivation_of_end_pair (φ := φ) (ψ := -φ) fun x y ↦ ⟨hB x y, ?_⟩, fun x y ↦ ?_⟩
    · rw [hB x y, hskew' x y, LinearMap.neg_apply, lie_neg]
    · rw [hB x y, hB y x, hskew' x y, ← lie_skew, neg_neg]

/-- Characteristic-free alternating form of Corollary 4.3: a bilinear map `B` on a complete Lie
algebra `L` over any field is an alternating biderivation (`B x x = 0`) if and only if there
exists a unique commuting linear map `φ : L →ₗ[F] L` such that `B x y = ⁅φ x, y⁆` for all
`x, y : L`. -/
theorem cor_4_3_alternating_biderivation_iff {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    (hcomp : LieAlgebra.IsComplete F L) (B : L →ₗ[F] L →ₗ[F] L) :
    (LieAlgebra.IsBiderivation B ∧ ∀ x : L, B x x = 0) ↔
      ∃! φ : L →ₗ[F] L, LieAlgebra.IsCommuting φ ∧ ∀ x y : L, B x y = ⁅φ x, y⁆ := by
  constructor
  · rintro ⟨hB, halt⟩
    obtain ⟨φ, _, hpair⟩ := (prop_3_1_complete_biderivation_iff hcomp B).mp hB
    refine ⟨φ, ⟨LieAlgebra.isCommuting_iff.mpr fun x ↦ ?_, fun x y ↦ (hpair x y).1⟩,
      fun φ' ⟨_, hφ'⟩ ↦ ?_⟩
    · calc
        ⁅x, φ x⁆ = -⁅φ x, x⁆ := (lie_skew x (φ x)).symm
        _ = -B x x := by rw [(hpair x x).1]
        _ = 0 := by rw [halt x, neg_zero]
    · exact complete_end_unique_left hcomp fun x y ↦ (hφ' x y).symm.trans (hpair x y).1
  · rintro ⟨φ, ⟨hcomm, hB⟩, _⟩
    refine ⟨isBiderivation_of_end_pair (φ := φ) (ψ := φ) fun x y ↦
      ⟨hB x y, (hB x y).trans (hcomm.lie_apply_eq x y)⟩, fun x ↦ ?_⟩
    rw [hB x x, ← lie_skew, LieAlgebra.isCommuting_iff.mp hcomm x, neg_zero]

/-- Corollary 4.3: over a field of characteristic different from `2`, a bilinear map `B` on a
complete Lie algebra `L` is a skew-symmetric biderivation if and only if there exists a unique
commuting linear map `φ : L →ₗ[F] L` such that `B x y = ⁅φ x, y⁆` for all `x, y : L`. -/
theorem cor_4_3_skewSymmetric_biderivation_iff {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    (h2 : (2 : F) ≠ 0) (hcomp : LieAlgebra.IsComplete F L) (B : L →ₗ[F] L →ₗ[F] L) :
    LieAlgebra.IsSkewSymmetricBiderivation B ↔
      ∃! φ : L →ₗ[F] L, LieAlgebra.IsCommuting φ ∧ ∀ x y : L, B x y = ⁅φ x, y⁆ := by
  rw [← cor_4_3_alternating_biderivation_iff hcomp B, LieAlgebra.isSkewSymmetricBiderivation_iff]
  refine and_congr Iff.rfl ⟨fun hskew x ↦ ?_, fun halt x y ↦ ?_⟩
  · have h2x : (2 : F) • B x x = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr (hskew x x)
    calc
      B x x = (2 : F)⁻¹ • ((2 : F) • B x x) := by rw [smul_smul, inv_mul_cancel₀ h2, one_smul]
      _ = 0 := by rw [h2x, smul_zero]
  · have hxy : B (x + y) (x + y) = 0 := halt (x + y)
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, halt x, halt y, zero_add,
      add_zero] at hxy
    exact eq_neg_of_add_eq_zero_right hxy

end CompleteSymmetry

/-! ### Completeness of `L22` and Characteristic-2 Counterexample for Corollary 4.3 -/

section L22CompleteAndCharTwo

/-- The two-dimensional non-abelian Lie algebra `L22 F` is complete over every field `F`. -/
theorem isComplete_l22 (F : Type*) [Field F] : LieAlgebra.IsComplete F (L22 F) := by
  rw [LieAlgebra.isComplete_iff]
  refine ⟨?_, ?_⟩
  · rw [eq_bot_iff]
    intro z hz
    rw [LieSubmodule.mem_bot]
    have h1 : ⁅(⟨1, 0⟩ : L22 F), z⁆ = 0 :=
      (LieModule.mem_maxTrivSubmodule F (L22 F) (L22 F) z).mp hz ⟨1, 0⟩
    have h2 : ⁅(⟨0, 1⟩ : L22 F), z⁆ = 0 :=
      (LieModule.mem_maxTrivSubmodule F (L22 F) (L22 F) z).mp hz ⟨0, 1⟩
    have hz₂ : z.x₂ = 0 := by simpa using congrArg L22.x₁ h1
    have hz₁ : z.x₁ = 0 := by simpa using congrArg L22.x₁ h2
    ext <;> assumption
  · intro D
    let e₁ : L22 F := ⟨1, 0⟩
    let e₂ : L22 F := ⟨0, 1⟩
    have hbr : ⁅e₁, e₂⁆ = e₁ := by ext <;> simp [e₁, e₂]
    have hleib := D.leibniz' e₁ e₂
    change D ⁅e₁, e₂⁆ = ⁅e₁, D e₂⁆ - ⁅e₂, D e₁⁆ at hleib
    rw [hbr] at hleib
    have h1x₂ : (D e₁).x₂ = 0 := by
      have h := congrArg L22.x₂ hleib
      simpa using h
    have h2x₂ : (D e₂).x₂ = 0 := by
      have h := congrArg L22.x₁ hleib
      simp only [e₁, e₂, L22.sub_x₁, L22.bracket_x₁, one_mul, zero_mul, sub_zero, zero_sub,
        sub_neg_eq_add] at h
      exact add_eq_right.mp h.symm
    refine ⟨⟨(D e₂).x₁, -(D e₁).x₁⟩, ?_⟩
    refine LieDerivation.ext fun a ↦ ?_
    change ((LieDerivation.ad F (L22 F) ⟨(D e₂).x₁, -(D e₁).x₁⟩ : L22 F →ₗ[F] L22 F)) a = D a
    rw [LieDerivation.coe_ad_apply_eq_ad_apply, LieAlgebra.ad_apply]
    have ha : a = a.x₁ • e₁ + a.x₂ • e₂ := by ext <;> simp [e₁, e₂]
    rw [ha, lie_add, lie_smul, lie_smul, map_add, map_smul, map_smul]
    ext
    · simp only [e₁, e₂, L22.add_x₁, L22.smul_x₁, L22.bracket_x₁, smul_eq_mul, mul_zero, mul_one,
        sub_zero, sub_neg_eq_add]
      ring
    · simp [e₁, e₂, h1x₂, h2x₂]

/-- Counterexample in characteristic `2` showing that Corollary 4.3 fails without `char(F) ≠ 2`:
on the complete Lie algebra `L22 (ZMod 2)`, the map `B(x, y) = ⁅φ x, y⁆` with `φ(x₁, x₂) = (0, x₁)`
is a skew-symmetric biderivation, yet no commuting linear map `φ'` represents `B`. -/
theorem cor_4_3_char_two_counterexample :
    ∃ B : L22 (ZMod 2) →ₗ[ZMod 2] L22 (ZMod 2) →ₗ[ZMod 2] L22 (ZMod 2),
      LieAlgebra.IsComplete (ZMod 2) (L22 (ZMod 2)) ∧
        LieAlgebra.IsSkewSymmetricBiderivation B ∧
        ¬ ∃ φ : L22 (ZMod 2) →ₗ[ZMod 2] L22 (ZMod 2),
            LieAlgebra.IsCommuting φ ∧ ∀ x y : L22 (ZMod 2), B x y = ⁅φ x, y⁆ := by
  let φ₀ : L22 (ZMod 2) →ₗ[ZMod 2] L22 (ZMod 2) :=
    { toFun := fun a ↦ ⟨0, a.x₁⟩
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun _ _ ↦ by ext <;> simp }
  let B : L22 (ZMod 2) →ₗ[ZMod 2] L22 (ZMod 2) →ₗ[ZMod 2] L22 (ZMod 2) :=
    LinearMap.mk₂ (ZMod 2) (fun x y ↦ ⁅φ₀ x, y⁆)
      (fun _ _ _ ↦ by simp [add_lie]) (fun _ _ _ ↦ by simp [smul_lie])
      (fun _ _ _ ↦ by simp [lie_add]) (fun _ _ _ ↦ by simp [lie_smul])
  have hpair : ∀ x y : L22 (ZMod 2), B x y = ⁅φ₀ x, y⁆ ∧ B x y = ⁅x, φ₀ y⁆ := by
    intro x y
    refine ⟨rfl, ?_⟩
    change ⁅φ₀ x, y⁆ = ⁅x, φ₀ y⁆
    ext
    · simp only [φ₀, LinearMap.coe_mk, AddHom.coe_mk, L22.bracket_x₁, zero_mul, mul_zero,
        zero_sub, sub_zero]
      have hneg : ∀ a : ZMod 2, -a = a := by decide
      rw [hneg]
    · simp
  have hB : LieAlgebra.IsBiderivation B := isBiderivation_of_end_pair hpair
  have hSkew : LieAlgebra.IsSkewSymmetricBiderivation B := by
    rw [LieAlgebra.isSkewSymmetricBiderivation_iff]
    refine ⟨hB, fun x y ↦ ?_⟩
    change ⁅φ₀ x, y⁆ = -⁅φ₀ y, x⁆
    ext
    · simp only [φ₀, LinearMap.coe_mk, AddHom.coe_mk, L22.bracket_x₁, L22.neg_x₁, zero_mul,
        zero_sub, neg_neg]
      have hneg : ∀ a : ZMod 2, -a = a := by decide
      rw [hneg, mul_comm]
    · simp
  have hcomp : LieAlgebra.IsComplete (ZMod 2) (L22 (ZMod 2)) := isComplete_l22 (ZMod 2)
  refine ⟨B, hcomp, hSkew, ?_⟩
  rintro ⟨φ, hcomm, hφ⟩
  have hEq : φ = φ₀ := complete_end_unique_left hcomp fun x y ↦ (hφ x y).symm
  have h0 : ⁅(⟨1, 0⟩ : L22 (ZMod 2)), φ ⟨1, 0⟩⁆ = 0 := LieAlgebra.isCommuting_iff.mp hcomm ⟨1, 0⟩
  rw [hEq] at h0
  have hx₁ := congrArg L22.x₁ h0
  simp [φ₀] at hx₁

end L22CompleteAndCharTwo

end Papers.arxiv_2307_15750
