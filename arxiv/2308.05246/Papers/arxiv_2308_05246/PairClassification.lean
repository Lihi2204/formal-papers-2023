module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Asrorov, U. Bekbaev, I. Rakhimov,
   "Classification of Frobenius algebra structures on two-dimensional vector space over any base
   field", arXiv:2308.05246 (v1), https://arxiv.org/abs/2308.05246. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.TwoDimAlgebra.Basic
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Papers.arxiv_2308_05246.CanonicalModels
public import Papers.arxiv_2308_05246.Defs
public import Papers.arxiv_2308_05246.UnitalFrobenius

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2308_05246.AssocClassification
import Papers.arxiv_2308_05246.AssocProperties
import Papers.arxiv_2308_05246.FrobeniusSolve
import Papers.arxiv_2308_05246.MatrixForms
import Papers.arxiv_2308_05246.PairOrbits

/-! # Pair Classification for Two-Dimensional Associative Algebras
Nondegeneracy invariance under `≃ₚ[F]`, arbitrary-algebra pair classifications across all
characteristics, general cross-parameter `FrobeniusPairEquiv` criteria with `ℚ` and `GF(4)`
witnesses, zero-multiplication boundary, and 2D unital Frobenius existence. -/

public section
namespace Papers.arxiv_2308_05246
open TwoDimAlgebra TwoDimAlgebra.StructMatrix

/-- Transport nondegeneracy of a bilinear form along a Frobenius pair isomorphism. -/
theorem nondegenerate_of_pairEquiv {F A B : Type*} [CommRing F]
    [NonUnitalNonAssocRing A] [NonUnitalNonAssocRing B] [Module F A] [Module F B]
    {σ : LinearMap.BilinForm F A} {τ : LinearMap.BilinForm F B}
    (e : σ ≃ₚ[F] τ) (h : σ.Nondegenerate) : τ.Nondegenerate :=
  ⟨fun x hx ↦ by rw [← e.apply_symm_apply x, h.1 (e.symm x) fun a ↦ by
      rw [e.map_form, e.apply_symm_apply]; exact hx (e a), e.map_zero],
   fun y hy ↦ by rw [← e.apply_symm_apply y, h.2 (e.symm y) fun a ↦ by
      rw [e.map_form, e.apply_symm_apply]; exact hy (e a), e.map_zero]⟩

/-- Nondegeneracy is preserved in both directions by any Frobenius pair isomorphism. -/
theorem pairEquiv_nondegenerate_iff {F A B : Type*} [CommRing F]
    [NonUnitalNonAssocRing A] [NonUnitalNonAssocRing B] [Module F A] [Module F B]
    {σ : LinearMap.BilinForm F A} {τ : LinearMap.BilinForm F B}
    (e : σ ≃ₚ[F] τ) : σ.Nondegenerate ↔ τ.Nondegenerate :=
  ⟨nondegenerate_of_pairEquiv e, nondegenerate_of_pairEquiv e.symm⟩
private theorem isAssocStruct_of_pairEquiv {F A : Type*} [CommRing F] [NonUnitalRing A]
    [Module F A] {σ : LinearMap.BilinForm F A} {M : StructMatrix F}
    {S : Matrix (Fin 2) (Fin 2) F} (e : σ ≃ₚ[F] bilinOfMatrix M S) : IsAssocStruct M := by
  rw [isAssocStruct_iff]; intro x y z
  rw [← e.apply_symm_apply x, ← e.apply_symm_apply y, ← e.apply_symm_apply z,
    ← e.map_mul, ← e.map_mul, mul_assoc, e.map_mul, e.map_mul]
private theorem pairEquiv_of_changeBasis {F A : Type*} [Field F] [NonUnitalNonAssocRing A]
    [Module F A] {σ : LinearMap.BilinForm F A} (hnd : σ.Nondegenerate)
    {M N : StructMatrix F} {S : Matrix (Fin 2) (Fin 2) F} {g : GL (Fin 2) F}
    (e₀ : σ ≃ₚ[F] bilinOfMatrix M S) (hcb : M.changeBasis g = N) :
    ∃ T : Matrix (Fin 2) (Fin 2) F, T.det ≠ 0 ∧ Nonempty (σ ≃ₚ[F] bilinOfMatrix N T) :=
  let e : σ ≃ₚ[F] bilinOfMatrix N (congMat g.1 S) := hcb ▸ e₀.trans (changeBasisPairEquiv M S g)
  ⟨congMat g.1 S, (bilinOfMatrix_nondegenerate_iff N _).mp (nondegenerate_of_pairEquiv e hnd), ⟨e⟩⟩
private theorem pairEquiv_of_cb_orbit {F A : Type*} [Field F] [NonUnitalNonAssocRing A]
    [Module F A] {σ : LinearMap.BilinForm F A} (hnd : σ.Nondegenerate) {M N : StructMatrix F}
    {S : Matrix (Fin 2) (Fin 2) F} {g : GL (Fin 2) F} (e₀ : σ ≃ₚ[F] bilinOfMatrix M S)
    (hcb : M.changeBasis g = N) {α : Type*} {mat : α → Matrix (Fin 2) (Fin 2) F}
    (horb : ∀ {T : Matrix (Fin 2) (Fin 2) F}, T.det ≠ 0 → ∃ r : α, AlgPairOrbit N T (mat r)) :
    ∃ r : α, Nonempty (σ ≃ₚ[F] bilinOfMatrix N (mat r)) := by
  obtain ⟨T, hT, ⟨e₁⟩⟩ := pairEquiv_of_changeBasis hnd e₀ hcb; obtain ⟨r, hr⟩ := horb hT
  obtain ⟨e₂⟩ := (algPairOrbit_iff_nonempty_pairEquiv N T (mat r)).mp hr; exact ⟨r, ⟨e₁.trans e₂⟩⟩
private theorem nondegenerate_of_bilinOfMatrix {F A : Type*} [Field F] [NonUnitalNonAssocRing A]
    [Module F A] {σ : LinearMap.BilinForm F A} {M : StructMatrix F}
    {S : Matrix (Fin 2) (Fin 2) F} (h : Nonempty (σ ≃ₚ[F] bilinOfMatrix M S))
    (hdet : S.det ≠ 0) : σ.Nondegenerate :=
  let ⟨e⟩ := h; (pairEquiv_nondegenerate_iff e).mpr ((bilinOfMatrix_nondegenerate_iff M S).mpr hdet)

/-- Full pair classification for nontrivial 2D associative algebras over `F` (`Char ≠ 2`). -/
theorem pair_classification_charNe2 {F A : Type*} [Field F] [NonUnitalRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] (h2 : (2 : F) ≠ 0)
    (hdim : Module.finrank F A = 2) (hnz : NonAssocAlgebra.IsNonZeroMul A)
    {σ : LinearMap.BilinForm F A} (hnd : σ.Nondegenerate) :
    (∃ r : G1Form F, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_100 F) r.toMatrix)) ∨
    (∃ r : G2Form F, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_101 F) r.toMatrix)) ∨
    (∃ r : G2Form F, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_half00 F) r.toMatrix)) ∨
    (∃ r : G1Form F, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_half_a4_half (0 : F)) r.toMatrix)) ∨
    (∃ α₄ : F, α₄ ≠ 0 ∧ ∃ r : G8Form F,
      Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_half_a4_half α₄) r.toMatrix)) ∨
    (∃ r : G4Form F, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA13 F) r.toMatrix)) := by
  obtain ⟨M, S, ⟨e₀⟩⟩ := exists_pairEquiv_structMatrix hdim σ
  rcases structMatrix_charNe2 M (isAssocStruct_of_pairEquiv e₀)
      ((NonAssocAlgebra.isNonZeroMul_congr e₀.toNonUnitalAlgEquiv).mp hnz) h2 with
    ⟨g, hcb⟩ | ⟨g, hcb⟩ | ⟨g, hcb⟩ | ⟨α₄, g, hcb⟩ | ⟨g, hcb⟩
  · exact Or.inl (pairEquiv_of_cb_orbit hnd e₀ hcb exists_algPairOrbit_algA3_100)
  · exact Or.inr (Or.inl (pairEquiv_of_cb_orbit hnd e₀ hcb exists_algPairOrbit_algA3_101))
  · exact Or.inr (Or.inr (Or.inl
      (pairEquiv_of_cb_orbit hnd e₀ hcb (exists_algPairOrbit_algA3_half00 h2))))
  · by_cases hα : α₄ = 0
    · subst hα; exact Or.inr (Or.inr (Or.inr (Or.inl
        (pairEquiv_of_cb_orbit hnd e₀ hcb (exists_algPairOrbit_algA3_half_0_half h2)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨α₄, hα,
        pairEquiv_of_cb_orbit hnd e₀ hcb (exists_algPairOrbit_algA3_half_a4_half_ne_zero h2 hα)⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (pairEquiv_of_cb_orbit hnd e₀ hcb exists_algPairOrbit_algA13)))))

/-- Bidirectional pair classification for nontrivial 2D associative algebras (`Char ≠ 2`). -/
theorem pair_classification_charNe2_iff {F A : Type*} [Field F] [NonUnitalRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] (h2 : (2 : F) ≠ 0)
    (hdim : Module.finrank F A = 2) (hnz : NonAssocAlgebra.IsNonZeroMul A)
    (σ : LinearMap.BilinForm F A) :
    σ.Nondegenerate ↔
      (∃ r : G1Form F, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_100 F) r.toMatrix)) ∨
      (∃ r : G2Form F, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_101 F) r.toMatrix)) ∨
      (∃ r : G2Form F, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_half00 F) r.toMatrix)) ∨
      (∃ r : G1Form F,
        Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_half_a4_half (0 : F)) r.toMatrix)) ∨
      (∃ α₄ : F, α₄ ≠ 0 ∧ ∃ r : G8Form F,
        Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_half_a4_half α₄) r.toMatrix)) ∨
      (∃ r : G4Form F, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA13 F) r.toMatrix)) := by
  refine ⟨pair_classification_charNe2 h2 hdim hnz, ?_⟩
  rintro (⟨r, h⟩ | ⟨r, h⟩ | ⟨r, h⟩ | ⟨r, h⟩ | ⟨_, _, r, h⟩ | ⟨r, h⟩) <;>
    exact nondegenerate_of_bilinOfMatrix h r.toMatrix_det_ne_zero

/-- Full pair classification for nontrivial 2D associative algebras over `F` (`Char = 2`). -/
theorem pair_classification_char2 {F A : Type*} [Field F] [NonUnitalRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] (h2 : (2 : F) = 0)
    (hdim : Module.finrank F A = 2) (hnz : NonAssocAlgebra.IsNonZeroMul A)
    {σ : LinearMap.BilinForm F A} (hnd : σ.Nondegenerate) :
    (∃ r : G1Form F, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_2_100 F) r.toMatrix)) ∨
    (∃ r : G2Form F, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_2_101 F) r.toMatrix)) ∨
    (∃ β₁ : F, ∃ r : A42Form F, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA4_2 β₁) r.toMatrix)) ∨
    (∃ r : G2Form F, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA6_2 F) r.toMatrix)) ∨
    (∃ r : G6ZeroForm F, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA11_2 (0 : F)) r.toMatrix)) ∨
    (∃ β₁ γ : F, γ ≠ 0 ∧ γ ^ 2 = β₁ ∧
      ∃ r : G6Form γ, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA11_2 β₁) r.toMatrix)) ∨
    (∃ β₁ : F, (¬ ∃ γ : F, γ ^ 2 = β₁) ∧ ∃ S : Matrix (Fin 2) (Fin 2) F,
      S.det ≠ 0 ∧ Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA11_2 β₁) S)) ∨
    (∃ r : G4Form F, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA12_2 F) r.toMatrix)) := by
  obtain ⟨M, S, ⟨e₀⟩⟩ := exists_pairEquiv_structMatrix hdim σ
  rcases structMatrix_char2 M (isAssocStruct_of_pairEquiv e₀)
      ((NonAssocAlgebra.isNonZeroMul_congr e₀.toNonUnitalAlgEquiv).mp hnz) with
    ⟨g, hcb⟩ | ⟨g, hcb⟩ | ⟨β₁, g, hcb⟩ | ⟨g, hcb⟩ | ⟨β₁, g, hcb⟩ | ⟨g, hcb⟩
  · exact Or.inl (pairEquiv_of_cb_orbit hnd e₀ hcb exists_algPairOrbit_algA3_100)
  · exact Or.inr (Or.inl (pairEquiv_of_cb_orbit hnd e₀ hcb exists_algPairOrbit_algA3_101))
  · exact Or.inr (Or.inr (Or.inl ⟨β₁,
      pairEquiv_of_cb_orbit hnd e₀ hcb (exists_algPairOrbit_algA4_2 h2 β₁)⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      (pairEquiv_of_cb_orbit hnd e₀ hcb exists_algPairOrbit_algA6_2))))
  · by_cases hβ0 : β₁ = 0
    · subst hβ0; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (pairEquiv_of_cb_orbit hnd e₀ hcb (exists_algPairOrbit_algA11_2_zero h2))))))
    · by_cases hsq : ∃ γ : F, γ ^ 2 = β₁
      · obtain ⟨γ, hγ⟩ := hsq
        have hγ0 : γ ≠ 0 := fun h0 ↦ hβ0 (by simpa [h0] using hγ.symm)
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨β₁, γ, hγ0, hγ,
          pairEquiv_of_cb_orbit hnd e₀ hcb (exists_algPairOrbit_algA11_2_sq h2 hγ0 hγ)⟩)))))
      · obtain ⟨T, hT, hσ⟩ := pairEquiv_of_changeBasis hnd e₀ hcb
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨β₁, hsq, T, hT, hσ⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (pairEquiv_of_cb_orbit hnd e₀ hcb exists_algPairOrbit_algA13)))))))

/-- Bidirectional pair classification for nontrivial 2D associative algebras (`Char = 2`). -/
theorem pair_classification_char2_iff {F A : Type*} [Field F] [NonUnitalRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] (h2 : (2 : F) = 0)
    (hdim : Module.finrank F A = 2) (hnz : NonAssocAlgebra.IsNonZeroMul A)
    (σ : LinearMap.BilinForm F A) :
    σ.Nondegenerate ↔
      (∃ r : G1Form F, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_2_100 F) r.toMatrix)) ∨
      (∃ r : G2Form F, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_2_101 F) r.toMatrix)) ∨
      (∃ β₁ : F, ∃ r : A42Form F, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA4_2 β₁) r.toMatrix)) ∨
      (∃ r : G2Form F, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA6_2 F) r.toMatrix)) ∨
      (∃ r : G6ZeroForm F, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA11_2 (0 : F)) r.toMatrix)) ∨
      (∃ β₁ γ : F, γ ≠ 0 ∧ γ ^ 2 = β₁ ∧
        ∃ r : G6Form γ, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA11_2 β₁) r.toMatrix)) ∨
      (∃ β₁ : F, (¬ ∃ γ : F, γ ^ 2 = β₁) ∧ ∃ S : Matrix (Fin 2) (Fin 2) F,
        S.det ≠ 0 ∧ Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA11_2 β₁) S)) ∨
      (∃ r : G4Form F, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA12_2 F) r.toMatrix)) := by
  refine ⟨pair_classification_char2 h2 hdim hnz, ?_⟩
  rintro (⟨r, h⟩ | ⟨r, h⟩ | ⟨_, r, h⟩ | ⟨r, h⟩ | ⟨r, h⟩ |
    ⟨_, _, _, _, r, h⟩ | ⟨_, _, _, hS, h⟩ | ⟨r, h⟩) <;>
    first | exact nondegenerate_of_bilinOfMatrix h r.toMatrix_det_ne_zero
          | exact nondegenerate_of_bilinOfMatrix h hS

/-- Full pair classification for nontrivial 2D associative algebras over `F` (`Char = 3`). -/
theorem pair_classification_char3 {F A : Type*} [Field F] [NonUnitalRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] (h3 : (3 : F) = 0)
    (hdim : Module.finrank F A = 2) (hnz : NonAssocAlgebra.IsNonZeroMul A)
    {σ : LinearMap.BilinForm F A} (hnd : σ.Nondegenerate) :
    (∃ r : G1Form F, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_3_100 F) r.toMatrix)) ∨
    (∃ r : G2Form F, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_3_101 F) r.toMatrix)) ∨
    (∃ r : G2Form F, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_3_200 F) r.toMatrix)) ∨
    (∃ r : G1Form F, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_3_2a42 (0 : F)) r.toMatrix)) ∨
    (∃ α₄ : F, α₄ ≠ 0 ∧ ∃ r : G8Form F,
      Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_3_2a42 α₄) r.toMatrix)) ∨
    (∃ r : G4Form F, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA13_3 F) r.toMatrix)) := by
  rw [algA3_3_200_eq_algA3_half00 h3, funext (algA3_3_2a42_eq_algA3_half_a4_half h3)]
  exact pair_classification_charNe2 (two_ne_zero_of_three_eq_zero h3) hdim hnz hnd

/-- Bidirectional pair classification for nontrivial 2D associative algebras (`Char = 3`). -/
theorem pair_classification_char3_iff {F A : Type*} [Field F] [NonUnitalRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] (h3 : (3 : F) = 0)
    (hdim : Module.finrank F A = 2) (hnz : NonAssocAlgebra.IsNonZeroMul A)
    (σ : LinearMap.BilinForm F A) :
    σ.Nondegenerate ↔
      (∃ r : G1Form F, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_3_100 F) r.toMatrix)) ∨
      (∃ r : G2Form F, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_3_101 F) r.toMatrix)) ∨
      (∃ r : G2Form F, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_3_200 F) r.toMatrix)) ∨
      (∃ r : G1Form F, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_3_2a42 (0 : F)) r.toMatrix)) ∨
      (∃ α₄ : F, α₄ ≠ 0 ∧ ∃ r : G8Form F,
        Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_3_2a42 α₄) r.toMatrix)) ∨
      (∃ r : G4Form F, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA13_3 F) r.toMatrix)) := by
  rw [algA3_3_200_eq_algA3_half00 h3, funext (algA3_3_2a42_eq_algA3_half_a4_half h3)]
  exact pair_classification_charNe2_iff (two_ne_zero_of_three_eq_zero h3) hdim hnz σ

/-- Full pair classification for nontrivial 2D associative algebras over an arbitrary field `F`. -/
theorem pair_classification_any_field {F A : Type*} [Field F] [NonUnitalRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] (hdim : Module.finrank F A = 2)
    (hnz : NonAssocAlgebra.IsNonZeroMul A) {σ : LinearMap.BilinForm F A}
    (hnd : σ.Nondegenerate) :
    ((2 : F) = 0 ∧
      ((∃ r : G1Form F, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_2_100 F) r.toMatrix)) ∨
       (∃ r : G2Form F, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_2_101 F) r.toMatrix)) ∨
       (∃ β₁ : F, ∃ r : A42Form F, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA4_2 β₁) r.toMatrix)) ∨
       (∃ r : G2Form F, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA6_2 F) r.toMatrix)) ∨
       (∃ r : G6ZeroForm F, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA11_2 (0 : F)) r.toMatrix)) ∨
       (∃ β₁ γ : F, γ ≠ 0 ∧ γ ^ 2 = β₁ ∧
         ∃ r : G6Form γ, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA11_2 β₁) r.toMatrix)) ∨
       (∃ β₁ : F, (¬ ∃ γ : F, γ ^ 2 = β₁) ∧ ∃ S : Matrix (Fin 2) (Fin 2) F,
         S.det ≠ 0 ∧ Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA11_2 β₁) S)) ∨
       (∃ r : G4Form F, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA12_2 F) r.toMatrix)))) ∨
    ((3 : F) = 0 ∧
      ((∃ r : G1Form F, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_3_100 F) r.toMatrix)) ∨
       (∃ r : G2Form F, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_3_101 F) r.toMatrix)) ∨
       (∃ r : G2Form F, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_3_200 F) r.toMatrix)) ∨
       (∃ r : G1Form F, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_3_2a42 (0 : F)) r.toMatrix)) ∨
       (∃ α₄ : F, α₄ ≠ 0 ∧ ∃ r : G8Form F,
         Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_3_2a42 α₄) r.toMatrix)) ∨
       (∃ r : G4Form F, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA13_3 F) r.toMatrix)))) ∨
    (((2 : F) ≠ 0 ∧ (3 : F) ≠ 0) ∧
      ((∃ r : G1Form F, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_100 F) r.toMatrix)) ∨
       (∃ r : G2Form F, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_101 F) r.toMatrix)) ∨
       (∃ r : G2Form F, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_half00 F) r.toMatrix)) ∨
       (∃ r : G1Form F,
         Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_half_a4_half (0 : F)) r.toMatrix)) ∨
       (∃ α₄ : F, α₄ ≠ 0 ∧ ∃ r : G8Form F,
         Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_half_a4_half α₄) r.toMatrix)) ∨
       (∃ r : G4Form F, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA13 F) r.toMatrix)))) := by
  by_cases h2 : (2 : F) = 0
  · exact Or.inl ⟨h2, pair_classification_char2 h2 hdim hnz hnd⟩
  · by_cases h3 : (3 : F) = 0
    · exact Or.inr (Or.inl ⟨h3, pair_classification_char3 h3 hdim hnz hnd⟩)
    · exact Or.inr (Or.inr ⟨⟨h2, h3⟩, pair_classification_charNe2 h2 hdim hnz hnd⟩)

/-- Bidirectional pair classification for nontrivial 2D associative algebras over any field. -/
theorem pair_classification_any_field_iff {F A : Type*} [Field F] [NonUnitalRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] (hdim : Module.finrank F A = 2)
    (hnz : NonAssocAlgebra.IsNonZeroMul A) (σ : LinearMap.BilinForm F A) :
    σ.Nondegenerate ↔
      ((2 : F) = 0 ∧
        ((∃ r : G1Form F, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_2_100 F) r.toMatrix)) ∨
         (∃ r : G2Form F, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_2_101 F) r.toMatrix)) ∨
         (∃ β₁ : F, ∃ r : A42Form F, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA4_2 β₁) r.toMatrix)) ∨
         (∃ r : G2Form F, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA6_2 F) r.toMatrix)) ∨
         (∃ r : G6ZeroForm F, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA11_2 (0 : F)) r.toMatrix)) ∨
         (∃ β₁ γ : F, γ ≠ 0 ∧ γ ^ 2 = β₁ ∧
           ∃ r : G6Form γ, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA11_2 β₁) r.toMatrix)) ∨
         (∃ β₁ : F, (¬ ∃ γ : F, γ ^ 2 = β₁) ∧ ∃ S : Matrix (Fin 2) (Fin 2) F,
           S.det ≠ 0 ∧ Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA11_2 β₁) S)) ∨
         (∃ r : G4Form F, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA12_2 F) r.toMatrix)))) ∨
      ((3 : F) = 0 ∧
        ((∃ r : G1Form F, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_3_100 F) r.toMatrix)) ∨
         (∃ r : G2Form F, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_3_101 F) r.toMatrix)) ∨
         (∃ r : G2Form F, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_3_200 F) r.toMatrix)) ∨
         (∃ r : G1Form F, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_3_2a42 (0 : F)) r.toMatrix)) ∨
         (∃ α₄ : F, α₄ ≠ 0 ∧ ∃ r : G8Form F,
           Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_3_2a42 α₄) r.toMatrix)) ∨
         (∃ r : G4Form F, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA13_3 F) r.toMatrix)))) ∨
      (((2 : F) ≠ 0 ∧ (3 : F) ≠ 0) ∧
        ((∃ r : G1Form F, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_100 F) r.toMatrix)) ∨
         (∃ r : G2Form F, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_101 F) r.toMatrix)) ∨
         (∃ r : G2Form F, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_half00 F) r.toMatrix)) ∨
         (∃ r : G1Form F,
           Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_half_a4_half (0 : F)) r.toMatrix)) ∨
         (∃ α₄ : F, α₄ ≠ 0 ∧ ∃ r : G8Form F,
           Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_half_a4_half α₄) r.toMatrix)) ∨
         (∃ r : G4Form F, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA13 F) r.toMatrix)))) := by
  refine ⟨pair_classification_any_field hdim hnz, ?_⟩
  rintro (⟨h2, h⟩ | ⟨h3, h⟩ | ⟨⟨h2, _⟩, h⟩)
  · exact (pair_classification_char2_iff h2 hdim hnz σ).mpr h
  · exact (pair_classification_char3_iff h3 hdim hnz σ).mpr h
  · exact (pair_classification_charNe2_iff h2 hdim hnz σ).mpr h

/-- General cross-parameter `FrobeniusPairEquiv` criterion on `algA3_half_a4_half` (`Char ≠ 2`). -/
theorem pairEquiv_algA3_half_a4_half_general_iff {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (α₄ α'₄ : F) (S T : Matrix (Fin 2) (Fin 2) F) :
    Nonempty (bilinOfMatrix (algA3_half_a4_half α₄) S ≃ₚ[F]
      bilinOfMatrix (algA3_half_a4_half α'₄) T) ↔
      ∃ r : F, ∃ hr : r ≠ 0,
        α'₄ = r ^ 2 * α₄ ∧ T = congMat (gl2Mk 1 0 0 r (by simp [hr])).1 S := by
  rw [← algPairCong_iff_nonempty_pairEquiv, algPairCong_iff]; constructor
  · rintro ⟨g, hcb, hT⟩
    obtain ⟨ha, hb, hc, hα'⟩ := (changeBasis_algA3_half_a4_half_eq_iff h2 α₄ α'₄ g).mp hcb
    exact ⟨g 1 1, (gl2_lower_entries_ne_zero hb).2, hα', by rwa [← gl2_eq_mk_entries ha hb hc rfl]⟩
  · rintro ⟨r, hr, hα', hT⟩; let g := gl2Mk 1 0 0 r (by simp [hr])
    exact ⟨g, (changeBasis_algA3_half_a4_half_eq_iff h2 α₄ α'₄ g).mpr ⟨rfl, rfl, rfl, hα'⟩, hT⟩

/-- General cross-parameter `FrobeniusPairEquiv` criterion on `algA3_3_2a42` (`Char = 3`). -/
theorem pairEquiv_algA3_3_2a42_general_iff {F : Type*} [Field F] (h3 : (3 : F) = 0)
    (α₄ α'₄ : F) (S T : Matrix (Fin 2) (Fin 2) F) :
    Nonempty (bilinOfMatrix (algA3_3_2a42 α₄) S ≃ₚ[F]
      bilinOfMatrix (algA3_3_2a42 α'₄) T) ↔
      ∃ r : F, ∃ hr : r ≠ 0,
        α'₄ = r ^ 2 * α₄ ∧ T = congMat (gl2Mk 1 0 0 r (by simp [hr])).1 S := by
  rw [algA3_3_2a42_eq_algA3_half_a4_half h3, algA3_3_2a42_eq_algA3_half_a4_half h3]
  exact pairEquiv_algA3_half_a4_half_general_iff (two_ne_zero_of_three_eq_zero h3) α₄ α'₄ S T

/-- General cross-parameter `FrobeniusPairEquiv` criterion on `algA4_2` (`Char = 2`). -/
theorem pairEquiv_algA4_2_general_iff {F : Type*} [Field F] (h2 : (2 : F) = 0)
    (β₁ β'₁ : F) (S T : Matrix (Fin 2) (Fin 2) F) :
    Nonempty (bilinOfMatrix (algA4_2 β₁) S ≃ₚ[F] bilinOfMatrix (algA4_2 β'₁) T) ↔
      ∃ c : F, β'₁ = β₁ + c + c ^ 2 ∧ T = congMat (gl2Mk 1 0 c 1 (by simp)).1 S := by
  rw [← algPairCong_iff_nonempty_pairEquiv, algPairCong_iff]; constructor
  · rintro ⟨g, hcb, hT⟩
    obtain ⟨ha, hb, hd, hβ'⟩ := (changeBasis_algA4_2_eq_iff h2 β₁ β'₁ g).mp hcb
    exact ⟨g 1 0, hβ', by rwa [← gl2_eq_mk_entries ha hb rfl hd]⟩
  · rintro ⟨c, hβ', hT⟩; let g := gl2Mk 1 0 c 1 (by simp)
    exact ⟨g, (changeBasis_algA4_2_eq_iff h2 β₁ β'₁ g).mpr ⟨rfl, rfl, rfl, hβ'⟩, hT⟩

/-- General cross-parameter `FrobeniusPairEquiv` criterion on `algA11_2` (`Char = 2`). -/
theorem pairEquiv_algA11_2_general_iff {F : Type*} [Field F] (h2 : (2 : F) = 0)
    (β₁ β'₁ : F) (S T : Matrix (Fin 2) (Fin 2) F) :
    Nonempty (bilinOfMatrix (algA11_2 β₁) S ≃ₚ[F] bilinOfMatrix (algA11_2 β'₁) T) ↔
      ∃ q r : F, ∃ hq : q ≠ 0,
        β'₁ = q ^ 2 * β₁ + r ^ 2 ∧ T = congMat (gl2Mk q 0 r 1 (by simp [hq])).1 S := by
  rw [← algPairCong_iff_nonempty_pairEquiv, algPairCong_iff]; constructor
  · rintro ⟨g, hcb, hT⟩
    obtain ⟨hb, hd, hβ'⟩ := (changeBasis_algA11_2_eq_iff h2 β₁ β'₁ g).mp hcb
    exact ⟨g 0 0, g 1 0, (gl2_lower_entries_ne_zero hb).1, hβ',
      by rwa [← gl2_eq_mk_entries rfl hb rfl hd]⟩
  · rintro ⟨q, r, hq, hβ', hT⟩; let g := gl2Mk q 0 r 1 (by simp [hq])
    exact ⟨g, (changeBasis_algA11_2_eq_iff h2 β₁ β'₁ g).mpr ⟨rfl, rfl, hβ'⟩, hT⟩

/-- Over `ℚ`, `(algA3_half_a4_half 1, mat2 1 1 1 0)` and `(algA3_half_a4_half 4, mat2 1 2 2 0)`
are nondegenerate, fail `IsFrobeniusPair`, have `1 ≠
  4`, and are pair-isomorphic via `diag(1, 2)`. -/
theorem l1_item15_cross_param_rat :
    (bilinOfMatrix (algA3_half_a4_half (1 : ℚ)) (mat2 1 1 1 0)).Nondegenerate ∧
    (bilinOfMatrix (algA3_half_a4_half (4 : ℚ)) (mat2 1 2 2 0)).Nondegenerate ∧
    ¬ IsFrobeniusPair (bilinOfMatrix (algA3_half_a4_half (1 : ℚ)) (mat2 1 1 1 0)) ∧
    ¬ IsFrobeniusPair (bilinOfMatrix (algA3_half_a4_half (4 : ℚ)) (mat2 1 2 2 0)) ∧
    (1 : ℚ) ≠ 4 ∧
    Nonempty (bilinOfMatrix (algA3_half_a4_half (1 : ℚ)) (mat2 1 1 1 0) ≃ₚ[ℚ]
      bilinOfMatrix (algA3_half_a4_half (4 : ℚ)) (mat2 1 2 2 0)) := by
  refine ⟨by rw [bilinOfMatrix_nondegenerate_iff, mat2_det]; norm_num,
    by rw [bilinOfMatrix_nondegenerate_iff, mat2_det]; norm_num, ?_, ?_, by norm_num, ?_⟩
  · intro h; rw [isFrobeniusPair_structMatrix_iff,
      form2Cond_algA3_half_a4_half_iff (by norm_num)] at h; norm_num at h
  · intro h; rw [isFrobeniusPair_structMatrix_iff,
      form2Cond_algA3_half_a4_half_iff (by norm_num)] at h; norm_num at h
  · rw [pairEquiv_algA3_half_a4_half_general_iff (by norm_num)]
    refine ⟨2, by norm_num, by norm_num, ?_⟩; rw [congMat_gl_lower_iff (by simp)]; simp

/-- Over `GF4` (`t = gf4Root`), `(algA4_2 0, mat2 1 0 1 1)` and `(algA4_2 1, mat2 0 t (t + 1) 1)`
are nondegenerate, fail `IsFrobeniusPair`, have `0 ≠ 1`, and are pair-isomorphic via `c = t`. -/
theorem l2_cross_param_gf4 :
    let t := gf4Root
    (bilinOfMatrix (algA4_2 (0 : GF4)) (mat2 1 0 1 1)).Nondegenerate ∧
    (bilinOfMatrix (algA4_2 (1 : GF4)) (mat2 0 t (t + 1) 1)).Nondegenerate ∧
    ¬ IsFrobeniusPair (bilinOfMatrix (algA4_2 (0 : GF4)) (mat2 1 0 1 1)) ∧
    ¬ IsFrobeniusPair (bilinOfMatrix (algA4_2 (1 : GF4)) (mat2 0 t (t + 1) 1)) ∧
    (0 : GF4) ≠ 1 ∧
    Nonempty (bilinOfMatrix (algA4_2 (0 : GF4)) (mat2 1 0 1 1) ≃ₚ[GF4]
      bilinOfMatrix (algA4_2 (1 : GF4)) (mat2 0 t (t + 1) 1)) := by
  refine ⟨by rw [bilinOfMatrix_nondegenerate_iff, mat2_det]; simp, ?_, ?_, ?_, zero_ne_one, ?_⟩
  · rw [bilinOfMatrix_nondegenerate_iff, mat2_det]; intro hz
    exact one_ne_zero (show (1 : GF4) = 0 by linear_combination hz + gf4Root_sq)
  · intro h; rw [isFrobeniusPair_structMatrix_iff, form2Cond_algA4_2_iff] at h
    have h10 := h.2.2.1; simp only [mat2_1_0, mat2_0_1] at h10; exact one_ne_zero h10
  · intro h; rw [isFrobeniusPair_structMatrix_iff, form2Cond_algA4_2_iff] at h
    have h10 := h.2.2.1; simp only [mat2_1_0, mat2_0_1] at h10
    exact one_ne_zero (show (1 : GF4) = 0 by linear_combination h10)
  · rw [pairEquiv_algA4_2_general_iff gf4_two_eq_zero]
    refine ⟨gf4Root, by linear_combination -gf4Root_sq + gf4_two_eq_zero, ?_⟩
    rw [congMat_gl_lower_iff (by simp)]
    simp only [gl2Mk_0_0, gl2Mk_1_0, gl2Mk_1_1, mat2_0_0, mat2_0_1, mat2_1_0, mat2_1_1]
    exact ⟨by linear_combination -gf4Root_sq, by ring, by ring, by ring⟩

/-- Over a zero-multiplication algebra, `IsFrobeniusPair σ` is equivalent to nondegeneracy. -/
theorem isFrobeniusPair_iff_nondegenerate_of_not_isNonZeroMul {F A : Type*} [CommRing F]
    [NonUnitalNonAssocRing A] [Module F A] (h0 : ¬ NonAssocAlgebra.IsNonZeroMul A)
    (σ : LinearMap.BilinForm F A) : IsFrobeniusPair σ ↔ σ.Nondegenerate := by
  have hmul : ∀ x y : A, x * y = 0 := fun x y ↦ by
    by_contra hxy; exact h0 ((NonAssocAlgebra.isNonZeroMul_iff A).mpr ⟨x, y, hxy⟩)
  rw [isFrobeniusPair_iff]
  exact ⟨fun ⟨_, hnd, _⟩ ↦ hnd, fun hnd ↦ ⟨fun x y z ↦ by simp [hmul], hnd,
    fun x y z ↦ by simp [hmul]⟩⟩
private theorem not_isUnital_of_algEquiv {F A : Type*} [Field F] [Ring A] [Algebra F A]
    {M : StructMatrix F} (hu : IsUnitalAlg A) (h : Nonempty (A ≃ₙₐ[F] M.Alg))
    (hnu : ¬ IsUnitalAlg M.Alg) : False := let ⟨e⟩ := h; hnu ((isUnitalAlg_congr e).mp hu)
private theorem exists_isFrobeniusPair_of_algEquiv {F A B : Type*} [CommRing F]
    [Ring A] [Algebra F A] [NonUnitalNonAssocRing B] [Module F B]
    (e : A ≃ₙₐ[F] B) {τ : LinearMap.BilinForm F B} (hτ : IsFrobeniusPair τ) :
    ∃ σ : LinearMap.BilinForm F A, IsFrobeniusPair σ := by
  let f : A →ₗ[F] B := { toFun := e, map_add' := map_add e, map_smul' := map_smul e }
  let σ : LinearMap.BilinForm F A := τ.compl₁₂ f f; let ep : σ ≃ₚ[F] τ := ⟨e, fun _ _ ↦ rfl⟩
  refine ⟨σ, ⟨mul_assoc, nondegenerate_of_pairEquiv ep.symm hτ.nondegenerate, fun x y z ↦ ?_⟩⟩
  simp only [σ, LinearMap.compl₁₂_apply, f, LinearMap.coe_mk, AddHom.coe_mk, map_mul]
  exact hτ.frobenius_mul (e x) (e y) (e z)

/-- Every 2D unital associative algebra over an arbitrary field admits a Frobenius bilinear form. -/
theorem exists_isFrobeniusPair_of_finrank_eq_two {F A : Type*} [Field F] [Ring A] [Algebra F A]
    (hdim : Module.finrank F A = 2) : ∃ σ : LinearMap.BilinForm F A, IsFrobeniusPair σ := by
  have hnz : NonAssocAlgebra.IsNonZeroMul A := ⟨1, 1, fun h1 ↦ by
    rw [one_mul] at h1
    have : Subsingleton A := ⟨fun x y ↦ by rw [← one_mul x, ← one_mul y, h1, zero_mul, zero_mul]⟩
    have : Module.finrank F A = 0 := Module.finrank_zero_of_subsingleton; omega⟩
  have hu : IsUnitalAlg A := (isUnitalAlg_iff A).mpr
    ⟨1, (isTwoSidedUnit_iff 1).mpr fun x ↦ ⟨one_mul x, mul_one x⟩⟩
  by_cases h2 : (2 : F) = 0
  · rcases exists_algEquiv_char2 hdim hnz with h | h | ⟨β₁, ⟨e⟩⟩ | h | ⟨β₁, ⟨e⟩⟩ | h
    · exact (not_isUnital_of_algEquiv hu h not_isUnitalAlg_algA3_100).elim
    · exact (not_isUnital_of_algEquiv hu h not_isUnitalAlg_algA3_101).elim
    · exact exists_isFrobeniusPair_of_algEquiv e (isFrobeniusPair_algA4_2_antidiag β₁ one_ne_zero)
    · exact (not_isUnital_of_algEquiv hu h not_isUnitalAlg_algA6_2).elim
    · exact exists_isFrobeniusPair_of_algEquiv e (isFrobeniusPair_algA11_2_antidiag β₁)
    · exact (not_isUnital_of_algEquiv hu h not_isUnitalAlg_algA13).elim
  · rcases exists_algEquiv_charNe2 h2 hdim hnz with h | h | h | ⟨α₄, ⟨e⟩⟩ | h
    · exact (not_isUnital_of_algEquiv hu h not_isUnitalAlg_algA3_100).elim
    · exact (not_isUnital_of_algEquiv hu h not_isUnitalAlg_algA3_101).elim
    · exact (not_isUnital_of_algEquiv hu h not_isUnitalAlg_algA3_half00).elim
    · exact exists_isFrobeniusPair_of_algEquiv e
        (isFrobeniusPair_algA3_half_a4_half h2 (α₄ := α₄) (a := 0) (b := 1) (by norm_num))
    · exact (not_isUnital_of_algEquiv hu h not_isUnitalAlg_algA13).elim

/-- Every 2D unital associative algebra over an arbitrary field admits a Frobenius functional. -/
theorem exists_isFrobeniusFunctional_of_finrank_eq_two {F A : Type*} [Field F] [Ring A]
    [Algebra F A] (hdim : Module.finrank F A = 2) :
    ∃ φ : A →ₗ[F] F, φ.IsFrobeniusFunctional :=
  (exists_isFrobeniusPair_iff_exists_isFrobeniusFunctional).mp
    (exists_isFrobeniusPair_of_finrank_eq_two hdim)

end Papers.arxiv_2308_05246
