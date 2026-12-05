module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kentaro Mikami, Tadayoshi Mizutani, Hajime
   Sato, "Poisson-like cohomologies associated with some Lie superalgebras",
   arXiv:2306.17409 (v1), https://arxiv.org/abs/2306.17409v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_17409.PolynomialVolumeDuality

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction

/-!
# Coboundary Ranks of the Four-Dimensional Target Polynomial Poisson Complex at `C₇ = 0`

This module formalizes the exact coboundary ranks `(3, 15, 10, 0)` on the slice
`C^1_0 → C^2_1 → C^3_2 → C^4_3` for the specialization `C₇ = 0` of equation `(4.5)` in
Section 4.1 (`lines 2387–2413`) of Kentaro Mikami, Tadayoshi Mizutani, and Hajime Sato,
*Poisson-like cohomologies associated with some Lie superalgebras* (`arXiv:2306.17409v1`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2306_17409.targetPolyPoisson_isCoboundaryOp`,
  `Papers.arxiv_2306_17409.targetPolyPoisson_dual_isCoboundaryOp`.
- `Papers.arxiv_2306_17409.finrank_range_targetPolyPoisson_zero_pieces`.

## Source correspondence & errata

* `Poisson-like-va.tex` (`arXiv:2306.17409v1`):
  Section 4.1 (`lines 2387–2413`). Source discrepancies: None.
-/

public section

open scoped DirectSum TensorProduct ExteriorAlgebra

namespace Papers.arxiv_2306_17409

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### 2. Exact coboundary ranks `(3, 15, 10, 0)` at `C₇ = 0` -/

/-- `Module.Finite ℝ` instance on `polyMultivectorPiece ℝ 4 k m`. -/
noncomputable instance instFinitePolyMultivectorPiece (k m : ℕ) :
    Module.Finite ℝ (polyMultivectorPiece ℝ 4 k m) :=
  Module.Finite.of_basis (polyMultivectorPieceBasis ℝ 4 k m)

/-- `Module.Finite ℝ` instance on `polyMultivectorPieceInt ℝ 4 k m`. -/
noncomputable instance instFinitePolyMultivectorPieceInt (k m : ℤ) :
    Module.Finite ℝ (polyMultivectorPieceInt ℝ 4 k m) := by
  rcases lt_or_ge k 0 with hk | hk
  · rw [polyMultivectorPieceInt_eq_bot_of_neg_left ℝ 4 m hk]; infer_instance
  rcases lt_or_ge m 0 with hm | hm
  · rw [polyMultivectorPieceInt_eq_bot_of_neg_right ℝ 4 k hm]; infer_instance
  lift k to ℕ using hk; lift m to ℕ using hm; rw [polyMultivectorPieceInt_natCast]; infer_instance

/-- `Module.Finite ℝ` instance on `polyDiffFormPiece ℝ 4 q k`. -/
noncomputable instance instFinitePolyDiffFormPiece (q k : ℕ) :
    Module.Finite ℝ (polyDiffFormPiece ℝ 4 q k) :=
  Module.Finite.of_basis (polyDiffFormPieceBasis ℝ 4 q k)

/-- `Module.Finite ℝ` instance on `polyDiffFormPieceInt ℝ 4 q k`. -/
noncomputable instance instFinitePolyDiffFormPieceInt (q k : ℤ) :
    Module.Finite ℝ (polyDiffFormPieceInt ℝ 4 q k) := by
  rcases lt_or_ge q 0 with hq | hq
  · rw [polyDiffFormPieceInt_eq_bot_of_neg_left ℝ 4 k hq]; infer_instance
  rcases lt_or_ge k 0 with hk | hk
  · rw [polyDiffFormPieceInt_eq_bot_of_neg_right ℝ 4 q hk]; infer_instance
  lift q to ℕ using hq; lift k to ℕ using hk; rw [polyDiffFormPieceInt_natCast]; infer_instance

/-- `Module.Finite ℝ` instance on `polyMultivectorDiffComplex ℝ 4 D m`. -/
noncomputable instance instFinitePolyMultivectorDiffComplex (D m : ℤ) :
    Module.Finite ℝ (polyMultivectorDiffComplex ℝ 4 D m) :=
  Module.Finite.equiv (LinearEquiv.ofEq _ _ (polyMultivectorDiffComplex_apply ℝ 4 D m)).symm

/-- `Module.Finite ℝ` instance on `polyDiffFormTotalComplex ℝ 4 N q`. -/
noncomputable instance instFinitePolyDiffFormTotalComplex (N q : ℤ) :
    Module.Finite ℝ (polyDiffFormTotalComplex ℝ 4 N q) :=
  Module.Finite.equiv (LinearEquiv.ofEq _ _ (polyDiffFormTotalComplex_apply ℝ 4 N q)).symm

private instance instIsAddTorsionFreePolyMultivectorReal :
    IsAddTorsionFree (PolyMultivector ℝ 4) where
  eq_of_nsmul_eq_nsmul_of_addCommute {n} hn {x y} _ hxy :=
    sub_eq_zero.mp (by
      have hsub : (n : ℝ) • (x - y) = 0 := by rw [Nat.cast_smul_eq_nsmul, smul_sub, hxy, sub_self]
      have hinv := congrArg ((n : ℝ)⁻¹ • ·) hsub
      rw [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn), one_smul, smul_zero] at hinv
      exact hinv)

/-- Coboundary operator `IsCoboundaryOp` for `d_{targetPolyPoisson C₇}` on
`polyMultivectorDiffComplex ℝ 4 D`. -/
theorem targetPolyPoisson_isCoboundaryOp (D : ℤ) (C₇ : ℝ) :
    IsCoboundaryOp (polyMultivectorDiffComplex ℝ 4 D) 1
      (coboundaryOp (polySchoutenBracket ℝ 4) (targetPolyPoisson C₇)) :=
  polyCoboundary_isCoboundaryOp_diffComplex ℝ 4 D (targetPolyPoisson_mem C₇)
    (targetPolyPoisson_schouten_self C₇)

/-- Dual coboundary operator `IsCoboundaryOp` for `δ_{targetPolyPoisson C₇}` on
`polyDiffFormTotalComplex ℝ 4 N`. -/
theorem targetPolyPoisson_dual_isCoboundaryOp (N : ℤ) (C₇ : ℝ) :
    IsCoboundaryOp (polyDiffFormTotalComplex ℝ 4 N) (-1)
      (polyDualOp ℝ 4 (targetPolyPoisson C₇)) :=
  polyDualOp_isCoboundaryOp_totalComplex ℝ 4 N (targetPolyPoisson_mem C₇)
    (targetPolyPoisson_schouten_self C₇)

private noncomputable def polyCoeffExt (d : Fin 4 →₀ ℕ) (s : Finset (Fin 4)) :
    PolyMultivector ℝ 4 →ₗ[ℝ] ℝ :=
  TensorProduct.AlgebraTensorModule.lift
    (LinearMap.mk₂ ℝ (fun f U ↦ f.coeff d * (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra.repr U s)
      (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp [mul_assoc])
      (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp [mul_left_comm]))

@[simp]
private lemma polyCoeffExt_tmul (d : Fin 4 →₀ ℕ) (s : Finset (Fin 4))
    (f : MvPolynomial (Fin 4) ℝ) (U : ExteriorAlgebra ℝ (Fin 4 → ℝ)) :
    polyCoeffExt d s (f ⊗ₜ[ℝ] U) =
      f.coeff d * (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra.repr U s := rfl

private lemma polyCoeffExt_tmul_basis (d : Fin 4 →₀ ℕ) (s t : Finset (Fin 4))
    (f : MvPolynomial (Fin 4) ℝ) :
    polyCoeffExt d s (f ⊗ₜ[ℝ] (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra t) =
      if t = s then f.coeff d else 0 := by
  rw [polyCoeffExt_tmul, Module.Basis.repr_self]; split_ifs with h <;> simp [h, Ne.symm]

private lemma linearIndependent_upper_of_coeffExt {m : ℕ} (v : Fin m → PolyMultivector ℝ 4)
    (d : Fin m → Fin 4 →₀ ℕ) (s : Fin m → Finset (Fin 4))
    (hdiag : ∀ i : Fin m, polyCoeffExt (d i) (s i) (v i) ≠ 0)
    (hupper : ∀ i j : Fin m, i < j → polyCoeffExt (d i) (s i) (v j) = 0) :
    LinearIndependent ℝ v := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  suffices ∀ k : ℕ, ∀ hk : k < m, c ⟨k, hk⟩ = 0 from this i.1 i.2
  intro k; induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk; let i₀ : Fin m := ⟨k, hk⟩
    have h := congrArg (polyCoeffExt (d i₀) (s i₀)) hc
    simp only [map_sum, map_smul, map_zero, smul_eq_mul] at h
    rw [Finset.sum_eq_single i₀] at h
    · exact (mul_eq_zero.mp h).resolve_right (hdiag i₀)
    · intro j _ hji; rcases lt_or_gt_of_ne hji with hlt | hgt
      · rw [ih j.1 (Fin.lt_def.mp hlt) j.2, zero_mul]
      · rw [hupper i₀ j hgt, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i₀) hi

private lemma finrank_range_le_of_pivots {m r : ℕ}
    (v : Fin r → polyMultivectorDiffComplex ℝ 4 1 m)
    (d : Fin r → Fin 4 →₀ ℕ) (s : Fin r → Finset (Fin 4))
    (hdiag : ∀ i : Fin r, polyCoeffExt (d i) (s i)
      (coboundaryOp (polySchoutenBracket ℝ 4) (targetPolyPoisson 0) (v i).1) ≠ 0)
    (hupper : ∀ i j : Fin r, i < j → polyCoeffExt (d i) (s i)
      (coboundaryOp (polySchoutenBracket ℝ 4) (targetPolyPoisson 0) (v j).1) = 0) :
    r ≤ Module.finrank ℝ (LinearMap.range (gradedPieceHom (polyMultivectorDiffComplex ℝ 4 1) 1
      (coboundaryOp (polySchoutenBracket ℝ 4) (targetPolyPoisson 0))
      (targetPolyPoisson_isCoboundaryOp 1 0).map_mem m)) := by
  let f := gradedPieceHom (polyMultivectorDiffComplex ℝ 4 1) 1
    (coboundaryOp (polySchoutenBracket ℝ 4) (targetPolyPoisson 0))
    (targetPolyPoisson_isCoboundaryOp 1 0).map_mem m
  let incl := (polyMultivectorDiffComplex ℝ 4 1 (m + 1)).subtype.comp (LinearMap.range f).subtype
  have hlin_f : LinearIndependent ℝ (fun j : Fin r ↦
      incl ⟨f (v j), LinearMap.mem_range_self _ (v j)⟩) := by
    have heq : (fun j : Fin r ↦ incl ⟨f (v j), LinearMap.mem_range_self _ (v j)⟩) =
        fun j : Fin r ↦ coboundaryOp (polySchoutenBracket ℝ 4) (targetPolyPoisson 0) (v j).1 :=
      funext fun j ↦ coe_gradedPieceHom_apply _ 1 _ _ m (v j)
    rw [heq]; exact linearIndependent_upper_of_coeffExt _ d s hdiag hupper
  simpa using (LinearIndependent.of_comp incl hlin_f).fintype_card_le_finrank

private lemma dPi0_apply (U : PolyMultivector ℝ 4) :
    coboundaryOp (polySchoutenBracket ℝ 4) (targetPolyPoisson 0) U =
      polySchoutenBracket ℝ 4 ((MvPolynomial.X 0 * MvPolynomial.X 3) ⊗ₜ[ℝ]
          (ExteriorAlgebra.ι ℝ (Pi.basisFun ℝ (Fin 4) 0) *
            ExteriorAlgebra.ι ℝ (Pi.basisFun ℝ (Fin 4) 1))) U +
        polySchoutenBracket ℝ 4 ((MvPolynomial.X 1 * MvPolynomial.X 3) ⊗ₜ[ℝ]
          (ExteriorAlgebra.ι ℝ (Pi.basisFun ℝ (Fin 4) 1) *
            ExteriorAlgebra.ι ℝ (Pi.basisFun ℝ (Fin 4) 2))) U -
        polySchoutenBracket ℝ 4 ((MvPolynomial.X 3 ^ 2) ⊗ₜ[ℝ]
          (ExteriorAlgebra.ι ℝ (Pi.basisFun ℝ (Fin 4) 2) *
            ExteriorAlgebra.ι ℝ (Pi.basisFun ℝ (Fin 4) 3))) U := by
  rw [coboundaryOp_apply, targetPolyPoisson_def]
  simp only [zero_smul, add_zero, TensorProduct.zero_tmul, sub_zero,
    TauCeti.ExteriorAlgebra.basis_pair _ (by decide : (0 : Fin 4) < 1),
    TauCeti.ExteriorAlgebra.basis_pair _ (by decide : (1 : Fin 4) < 2),
    TauCeti.ExteriorAlgebra.basis_pair _ (by decide : (2 : Fin 4) < 3),
    map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply]

private lemma pderiv_X03 (j : Fin 4) :
    MvPolynomial.pderiv j (MvPolynomial.X 0 * MvPolynomial.X 3 : MvPolynomial (Fin 4) ℝ) =
      match j with | 0 => MvPolynomial.X 3 | 1 => 0 | 2 => 0 | 3 => MvPolynomial.X 0 := by
  fin_cases j <;> simp [Derivation.leibniz]

private lemma pderiv_X13 (j : Fin 4) :
    MvPolynomial.pderiv j (MvPolynomial.X 1 * MvPolynomial.X 3 : MvPolynomial (Fin 4) ℝ) =
      match j with | 0 => 0 | 1 => MvPolynomial.X 3 | 2 => 0 | 3 => MvPolynomial.X 1 := by
  fin_cases j <;> simp [Derivation.leibniz]

private lemma pderiv_X3sq (j : Fin 4) :
    MvPolynomial.pderiv j (MvPolynomial.X 3 ^ 2 : MvPolynomial (Fin 4) ℝ) =
      match j with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => (2 : ℝ) • MvPolynomial.X 3 := by
  fin_cases j <;> simp [sq, Derivation.leibniz, two_smul]

private lemma pderiv_X (i j : Fin 4) :
    MvPolynomial.pderiv i (MvPolynomial.X j : MvPolynomial (Fin 4) ℝ) =
      if i = j then 1 else 0 := by
  rw [MvPolynomial.pderiv_X, Pi.single_apply]; simp [eq_comm]

private lemma four_ι_mul_basis {a : Fin 4} {s t : Finset (Fin 4)} {u : ℤˣ}
    (ha : a ∉ s) (ht : insert a s = t)
    (hu : (-1 : ℤˣ) ^ (t.filter (fun x ↦ x < a)).card = u) :
    ExteriorAlgebra.ι ℝ (Pi.basisFun ℝ (Fin 4) a) *
      (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra s =
      u • (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra t := by
  rw [TauCeti.ExteriorAlgebra.ι_mul_basis, ite_eq_right_iff.mpr (fun h ↦ absurd h ha), ht,
    TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt, hu]

private lemma four_basis_mul_pair {s : Finset (Fin 4)} {a c : Fin 4} (hac : a < c) :
    (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra s *
      (ExteriorAlgebra.ι ℝ (Pi.basisFun ℝ (Fin 4) a) *
        ExteriorAlgebra.ι ℝ (Pi.basisFun ℝ (Fin 4) c)) =
      if Disjoint s {a, c} then
        ExteriorAlgebra.ι ℝ (Pi.basisFun ℝ (Fin 4) a) *
          (ExteriorAlgebra.ι ℝ (Pi.basisFun ℝ (Fin 4) c) *
            (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra s)
      else 0 := by
  split_ifs with hdisj
  · have hmem : (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra s ∈ ⋀[ℝ]^s.card (Fin 4 → ℝ) := by
      rw [ExteriorAlgebra.basis_eq_coe_basis (Pi.basisFun ℝ (Fin 4)) ⟨s, rfl⟩]
      exact Subtype.prop _
    have hinv : (-1 : ℝ) ^ s.card * (-1 : ℝ) ^ s.card = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have hcomm (x : Fin 4 → ℝ) :
        (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra s * ExteriorAlgebra.ι ℝ x =
          (-1 : ℝ) ^ s.card •
            (ExteriorAlgebra.ι ℝ x * (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra s) := by
      have hx := congrArg (((-1 : ℝ) ^ s.card) • ·)
        (ExteriorAlgebra.ι_mul_eq_neg_one_pow_smul_mul hmem x)
      rwa [smul_smul, hinv, one_smul, eq_comm] at hx
    rw [← mul_assoc, hcomm, smul_mul_assoc, mul_assoc, hcomm, mul_smul_comm, smul_smul, hinv,
      one_smul]
  · rw [← TauCeti.ExteriorAlgebra.basis_pair (Pi.basisFun ℝ (Fin 4)) hac]
    exact _root_.ExteriorAlgebra.basis_mul_of_not_disjoint (Pi.basisFun ℝ (Fin 4))
      (⟨s, rfl⟩ : Set.powersetCard (Fin 4) s.card)
      (⟨{a, c}, rfl⟩ : Set.powersetCard (Fin 4) ({a, c} : Finset (Fin 4)).card) hdisj

private lemma dPi0_one_y (i : Fin 4) :
    coboundaryOp (polySchoutenBracket ℝ 4) (targetPolyPoisson 0)
        ((1 : MvPolynomial (Fin 4) ℝ) ⊗ₜ[ℝ] (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra {i}) =
      match i with
      | 0 => (-MvPolynomial.X 3) ⊗ₜ[ℝ] (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra {0, 1}
      | 1 => (-MvPolynomial.X 3) ⊗ₜ[ℝ] (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra {1, 2}
      | 2 => 0
      | 3 =>
        (-MvPolynomial.X 0) ⊗ₜ[ℝ] (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra {0, 1} -
          MvPolynomial.X 1 ⊗ₜ[ℝ] (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra {1, 2} +
          ((2 : ℝ) • MvPolynomial.X 3) ⊗ₜ[ℝ] (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra {2, 3} := by
  have h1 : (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra (({i} : Finset (Fin 4)).erase i) = 1 := by
    rw [Finset.erase_singleton, (Pi.basisFun ℝ (Fin 4)).exteriorAlgebra_eq_prod_map_sort]; simp
  have hsign : TauCeti.ExteriorAlgebra.basisEraseSign i {i} = 1 := by
    rw [TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt]
    simp [Finset.filter_singleton]
  rw [dPi0_apply]; simp_rw [polySchoutenBracket_tmul_bivector_tmul_basis]
  simp only [Finset.sum_singleton, h1, one_mul, hsign, one_smul,
    ← TauCeti.ExteriorAlgebra.basis_pair (Pi.basisFun ℝ (Fin 4)) (by decide : (0 : Fin 4) < 1),
    ← TauCeti.ExteriorAlgebra.basis_pair (Pi.basisFun ℝ (Fin 4)) (by decide : (1 : Fin 4) < 2),
    ← TauCeti.ExteriorAlgebra.basis_pair (Pi.basisFun ℝ (Fin 4)) (by decide : (2 : Fin 4) < 3)]
  have hp1 (k : Fin 4) : MvPolynomial.pderiv k (1 : MvPolynomial (Fin 4) ℝ) = 0 := by simp
  fin_cases i <;> [simp [hp1, TensorProduct.neg_tmul]; simp [hp1, TensorProduct.neg_tmul];
    simp [hp1]; (simp only [hp1, mul_zero, TensorProduct.zero_tmul, zero_add, pderiv_X03,
      pderiv_X13, pderiv_X3sq, TensorProduct.neg_tmul, sub_eq_add_neg]; abel)]

private lemma dPi0_piece_zero_rank :
    Module.finrank ℝ (LinearMap.range (gradedPieceHom (polyMultivectorDiffComplex ℝ 4 1) 1
      (coboundaryOp (polySchoutenBracket ℝ 4) (targetPolyPoisson 0))
      (targetPolyPoisson_isCoboundaryOp 1 0).map_mem 1)) = 3 := by
  let f := gradedPieceHom (polyMultivectorDiffComplex ℝ 4 1) 1
    (coboundaryOp (polySchoutenBracket ℝ 4) (targetPolyPoisson 0))
    (targetPolyPoisson_isCoboundaryOp 1 0).map_mem 1
  have hm (i : Fin 4) :
      ((1 : MvPolynomial (Fin 4) ℝ) ⊗ₜ[ℝ] (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra {i}) ∈
        polyMultivectorDiffComplex ℝ 4 1 1 := by
    rw [polyMultivectorDiffComplex_apply, show (1 : ℤ) - 1 = ((0 : ℕ) : ℤ) by rfl,
      show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl, polyMultivectorPieceInt_natCast]
    refine tmul_mem_polyMultivectorPiece ((MvPolynomial.mem_homogeneousSubmodule 0 _).mpr
      (MvPolynomial.isHomogeneous_one _ _)) ?_
    rw [ExteriorAlgebra.basis_eq_coe_basis (Pi.basisFun ℝ (Fin 4)) ⟨{i}, Finset.card_singleton i⟩]
    exact Subtype.prop _
  let idx : Fin 3 → Fin 4 := ![0, 1, 3]
  have h3_le : 3 ≤ Module.finrank ℝ (LinearMap.range f) :=
    finrank_range_le_of_pivots (fun j ↦ ⟨_, hm (idx j)⟩) (fun _ ↦ Finsupp.single 3 1)
      ![{0, 1}, {1, 2}, {2, 3}]
      (fun j ↦ by
        fin_cases j <;>
        · dsimp only [idx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          rw [dPi0_one_y]; simp [MvPolynomial.X, smul_eq_mul,
            (by decide : ({0, 1} : Finset (Fin 4)) ≠ {2, 3}),
            (by decide : ({1, 2} : Finset (Fin 4)) ≠ {2, 3})])
      (fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp at hij <;>
        · dsimp only [idx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          rw [dPi0_one_y]; simp [MvPolynomial.X, Finsupp.single_eq_same,
            (by decide : ({0, 1} : Finset (Fin 4)) ≠ {1, 2}),
            (by decide : ({0, 1} : Finset (Fin 4)) ≠ {2, 3}),
            (by decide : ({1, 2} : Finset (Fin 4)) ≠ {0, 1}),
            (by decide : ({1, 2} : Finset (Fin 4)) ≠ {2, 3}),
            Finsupp.single_left_inj (by decide : (1 : ℕ) ≠ 0)])
  have hker_ne : (⟨_, hm 2⟩ : polyMultivectorDiffComplex ℝ 4 1 1) ∈ LinearMap.ker f := by
    rw [mem_ker_gradedPieceHom_iff]; exact dPi0_one_y 2
  have hne0 : (⟨⟨_, hm 2⟩, hker_ne⟩ : LinearMap.ker f) ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun x : LinearMap.ker f ↦ polyCoeffExt 0 {2} x.1.1) h0
    simp only [ZeroMemClass.coe_zero, map_zero] at h1
    change polyCoeffExt 0 {2} ((1 : MvPolynomial (Fin 4) ℝ) ⊗ₜ[ℝ]
      (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra {2}) = 0 at h1
    rw [polyCoeffExt_tmul_basis, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      MvPolynomial.coeff_one, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at h1
    exact one_ne_zero h1
  have h1_le_ker : 1 ≤ Module.finrank ℝ (LinearMap.ker f) :=
    Nat.succ_le_of_lt (Module.finrank_pos_iff_exists_ne_zero (R := ℝ).mpr ⟨_, hne0⟩)
  have hdim_dom : Module.finrank ℝ (polyMultivectorDiffComplex ℝ 4 1 1) = 4 := by
    rw [polyMultivectorDiffComplex_apply, show (1 : ℤ) - 1 = ((0 : ℕ) : ℤ) by rfl,
      show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl, polyMultivectorPieceInt_natCast,
      finrank_polyMultivectorPiece ℝ 4 0 1 (by decide)]; decide
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hdim_dom] at hrn; change Module.finrank ℝ (LinearMap.range f) = 3; omega

private lemma four_ι_mul_pair_eval (k a b : Fin 4) (hab : a < b) :
    ExteriorAlgebra.ι ℝ (Pi.basisFun ℝ (Fin 4) k) *
        (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra {a, b} =
      match k, a, b with
      | 0, 1, 2 => (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra {0, 1, 2}
      | 0, 1, 3 => (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra {0, 1, 3}
      | 0, 2, 3 => (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra {0, 2, 3}
      | 1, 0, 2 => -(Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra {0, 1, 2}
      | 1, 0, 3 => -(Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra {0, 1, 3}
      | 1, 2, 3 => (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra {1, 2, 3}
      | 2, 0, 1 => (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra {0, 1, 2}
      | 2, 0, 3 => -(Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra {0, 2, 3}
      | 2, 1, 3 => -(Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra {1, 2, 3}
      | 3, 0, 1 => (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra {0, 1, 3}
      | 3, 0, 2 => (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra {0, 2, 3}
      | 3, 1, 2 => (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra {1, 2, 3}
      | _, _, _ => 0 := by
  have hz (x : Fin 4) (s : Finset (Fin 4)) (hx : x ∈ s) :
      ExteriorAlgebra.ι ℝ (Pi.basisFun ℝ (Fin 4) x) *
        (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra s = 0 :=
    (TauCeti.ExteriorAlgebra.ι_mul_basis _ x s).trans (ite_eq_left_iff.mpr fun h ↦ absurd hx h)
  have hp (x : Fin 4) (s t : Finset (Fin 4)) (hx : x ∉ s) (ht : insert x s = t)
      (hu : (-1 : ℤˣ) ^ (t.filter (· < x)).card = 1) :
      ExteriorAlgebra.ι ℝ (Pi.basisFun ℝ (Fin 4) x) *
          (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra s =
        (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra t := by
    rw [four_ι_mul_basis hx ht hu, one_smul]
  have hn (x : Fin 4) (s t : Finset (Fin 4)) (hx : x ∉ s) (ht : insert x s = t)
      (hu : (-1 : ℤˣ) ^ (t.filter (· < x)).card = -1) :
      ExteriorAlgebra.ι ℝ (Pi.basisFun ℝ (Fin 4) x) *
          (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra s =
        -(Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra t := by
    rw [four_ι_mul_basis hx ht hu, Units.neg_smul, one_smul]
  fin_cases k <;> fin_cases a <;> fin_cases b <;>
    first | exact absurd hab (by decide) | exact hz _ _ (by decide) |
      exact hp _ _ _ (by decide) (by decide) (by decide) |
      exact hn _ _ _ (by decide) (by decide) (by decide)

private lemma biv_pair_cases (a b : Fin 4) (hab : a < b) :
    (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 0 ∧ b = 3) ∨
      (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 3) ∨ (a = 2 ∧ b = 3) := by
  fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | simp

private noncomputable def fourExtProj (s : Finset (Fin 4)) :
    PolyMultivector ℝ 4 →ₗ[ℝ] MvPolynomial (Fin 4) ℝ :=
  TensorProduct.AlgebraTensorModule.lift
    (LinearMap.mk₂ ℝ (fun f U ↦ ((Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra.repr U s) • f)
      (fun _ _ _ ↦ smul_add _ _ _) (fun _ _ _ ↦ smul_comm _ _ _)
      (fun _ _ _ ↦ by simp [add_smul]) (fun _ _ _ ↦ by simp [mul_smul]))

@[simp]
private lemma fourExtProj_tmul (s : Finset (Fin 4)) (f : MvPolynomial (Fin 4) ℝ)
    (U : ExteriorAlgebra ℝ (Fin 4 → ℝ)) :
    fourExtProj s (f ⊗ₜ[ℝ] U) = ((Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra.repr U s) • f := rfl

private lemma fourExtProj_tmul_basis (s t : Finset (Fin 4)) (f : MvPolynomial (Fin 4) ℝ) :
    fourExtProj s (f ⊗ₜ[ℝ] (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra t) =
      if t = s then f else 0 := by
  rw [fourExtProj_tmul, Module.Basis.repr_self]; split_ifs with h <;> simp [h, Ne.symm]

private lemma eq_of_fourExtProj {U V : PolyMultivector ℝ 4}
    (h : ∀ s : Finset (Fin 4), fourExtProj s U = fourExtProj s V) : U = V := by
  have hrep (W : PolyMultivector ℝ 4) :
      W = ∑ s : Finset (Fin 4),
        (fourExtProj s W) ⊗ₜ[ℝ] (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra s := by
    induction W using TensorProduct.inductionOn with
    | add x y hx hy =>
      simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib, ← hx, ← hy]
    | tmul f P =>
      have hP : P = ∑ s : Finset (Fin 4),
          ((Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra.repr P s) •
            (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra s := by simp
      conv_lhs => rw [hP]
      simp only [TensorProduct.tmul_sum, TensorProduct.tmul_smul, fourExtProj_tmul,
        TensorProduct.smul_tmul']
  rw [hrep U, hrep V]; exact Finset.sum_congr rfl fun s _ ↦ congrArg (· ⊗ₜ[ℝ] _) (h s)

private lemma triv_cases {s : Finset (Fin 4)} (hs : s.card = 3) :
    s = {1, 2, 3} ∨ s = {0, 2, 3} ∨ s = {0, 1, 3} ∨ s = {0, 1, 2} := by
  have hk : ∃ k ∈ (Finset.univ : Finset (Fin 4)), k ∉ s := by
    by_contra h; push Not at h
    have hle := Finset.card_le_card h; rw [Finset.card_univ, Fintype.card_fin, hs] at hle
    exact absurd hle (by decide)
  obtain ⟨k, _, hks⟩ := hk
  have heq : s = Finset.univ.erase k := Finset.eq_of_subset_of_card_le
    (fun x hx ↦ Finset.mem_erase.mpr ⟨fun hxk ↦ hks (hxk ▸ hx), Finset.mem_univ x⟩)
    (by rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin, hs])
  rw [heq]; fin_cases k
  · exact Or.inl (by decide)
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inr (Or.inr (Or.inl (by decide)))
  · exact Or.inr (Or.inr (Or.inr (by decide)))

private lemma four_basis_biv_of_card2 {t : Finset (Fin 4)} (ht : t.card = 2) :
    (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra t *
        (ExteriorAlgebra.ι ℝ (Pi.basisFun ℝ (Fin 4) 0) *
          ExteriorAlgebra.ι ℝ (Pi.basisFun ℝ (Fin 4) 1)) =
      (if t = {2, 3} then (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra Finset.univ else 0) ∧
    (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra t *
        (ExteriorAlgebra.ι ℝ (Pi.basisFun ℝ (Fin 4) 1) *
          ExteriorAlgebra.ι ℝ (Pi.basisFun ℝ (Fin 4) 2)) =
      (if t = {0, 3} then (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra Finset.univ else 0) ∧
    (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra t *
        (ExteriorAlgebra.ι ℝ (Pi.basisFun ℝ (Fin 4) 2) *
          ExteriorAlgebra.ι ℝ (Pi.basisFun ℝ (Fin 4) 3)) =
      (if t = {0, 1} then (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra Finset.univ else 0) := by
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp ht
  have huv_cases (u v : Fin 4) (huv : u < v) :
      (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra {u, v} *
          (ExteriorAlgebra.ι ℝ (Pi.basisFun ℝ (Fin 4) 0) *
            ExteriorAlgebra.ι ℝ (Pi.basisFun ℝ (Fin 4) 1)) =
        (if ({u, v} : Finset (Fin 4)) = {2, 3} then
          (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra Finset.univ else 0) ∧
      (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra {u, v} *
          (ExteriorAlgebra.ι ℝ (Pi.basisFun ℝ (Fin 4) 1) *
            ExteriorAlgebra.ι ℝ (Pi.basisFun ℝ (Fin 4) 2)) =
        (if ({u, v} : Finset (Fin 4)) = {0, 3} then
          (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra Finset.univ else 0) ∧
      (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra {u, v} *
          (ExteriorAlgebra.ι ℝ (Pi.basisFun ℝ (Fin 4) 2) *
            ExteriorAlgebra.ι ℝ (Pi.basisFun ℝ (Fin 4) 3)) =
        (if ({u, v} : Finset (Fin 4)) = {0, 1} then
          (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra Finset.univ else 0) := by
    have hdisj (a c : Fin 4) (hac : a < c) (hd : ¬Disjoint ({u, v} : Finset (Fin 4)) {a, c}) :
        (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra {u, v} *
          (ExteriorAlgebra.ι ℝ (Pi.basisFun ℝ (Fin 4) a) *
            ExteriorAlgebra.ι ℝ (Pi.basisFun ℝ (Fin 4) c)) = 0 := by
      rw [four_basis_mul_pair hac, ite_eq_right_iff.mpr (fun h ↦ absurd h hd)]
    have hstep (s₁ s₂ s₃ : Finset (Fin 4)) (a c : Fin 4) (hac : a < c)
        (hd : Disjoint s₁ {a, c}) (hc1 : c ∉ s₁) (hs2 : insert c s₁ = s₂)
        (uc : ℤˣ) (huc : (-1 : ℤˣ) ^ (s₂.filter (· < c)).card = uc)
        (ha1 : a ∉ s₂) (hs3 : insert a s₂ = s₃)
        (ua : ℤˣ) (hua : (-1 : ℤˣ) ^ (s₃.filter (· < a)).card = ua) (huac : uc * ua = 1) :
        (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra s₁ *
          (ExteriorAlgebra.ι ℝ (Pi.basisFun ℝ (Fin 4) a) *
            ExteriorAlgebra.ι ℝ (Pi.basisFun ℝ (Fin 4) c)) =
          (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra s₃ := by
      rw [four_basis_mul_pair hac, ite_eq_left_iff.mpr (fun h ↦ absurd hd h),
        four_ι_mul_basis hc1 hs2 huc, mul_smul_comm, four_ι_mul_basis ha1 hs3 hua,
        smul_smul, huac, one_smul]
    rcases biv_pair_cases u v huv with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    refine ⟨?_, ?_, ?_⟩ <;>
    first
    | (rw [hstep _ {1, 2, 3} Finset.univ 0 1 (by decide) (by decide) (by decide) (by decide) 1
        (by decide) (by decide) (by decide) 1 (by decide) (by decide)]; simp)
    | (rw [hstep _ {0, 2, 3} Finset.univ 1 2 (by decide) (by decide) (by decide) (by decide) (-1)
        (by decide) (by decide) (by decide) (-1) (by decide) (by decide)]; simp)
    | (rw [hstep _ {0, 1, 3} Finset.univ 2 3 (by decide) (by decide) (by decide) (by decide) 1
        (by decide) (by decide) (by decide) 1 (by decide) (by decide)]; simp)
    | (rw [hdisj _ _ (by decide) (by decide), ite_eq_right_iff.mpr]
       intro h; exact absurd h (by decide))
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · exact huv_cases x y hlt
  · rw [Finset.pair_comm x y]; exact huv_cases y x hgt

private lemma four_ι_mul_triv (k : Fin 4) {s : Finset (Fin 4)} (hk : k ∉ s)
    (hs : insert k s = Finset.univ) (u : ℤˣ)
    (hu : (-1 : ℤˣ) ^ ((Finset.univ : Finset (Fin 4)).filter (· < k)).card = u) :
    ExteriorAlgebra.ι ℝ (Pi.basisFun ℝ (Fin 4) k) * (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra s =
      u • (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra Finset.univ :=
  four_ι_mul_basis hk hs (hs ▸ hu)

private lemma dPi0_monom_trivector_eq (g : MvPolynomial (Fin 4) ℝ) (s : Finset (Fin 4))
    (hs : s.card = 3) :
    coboundaryOp (polySchoutenBracket ℝ 4) (targetPolyPoisson 0)
        (g ⊗ₜ[ℝ] (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra s) =
      (if s = {1, 2, 3} then MvPolynomial.X 0 * MvPolynomial.X 3 * MvPolynomial.pderiv 1 g
       else if s = {0, 2, 3} then
         MvPolynomial.X 0 * MvPolynomial.X 3 * MvPolynomial.pderiv 0 g -
           MvPolynomial.X 1 * MvPolynomial.X 3 * MvPolynomial.pderiv 2 g - MvPolynomial.X 3 * g
       else if s = {0, 1, 3} then
         (-MvPolynomial.X 1 * MvPolynomial.X 3 * MvPolynomial.pderiv 1 g) -
           MvPolynomial.X 3 ^ 2 * MvPolynomial.pderiv 3 g + (3 : ℝ) • (MvPolynomial.X 3 * g)
       else -(MvPolynomial.X 3 ^ 2 * MvPolynomial.pderiv 2 g)) ⊗ₜ[ℝ]
        (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra Finset.univ := by
  have hsum (S : Finset (Fin 4)) (f : Fin 4 → PolyMultivector ℝ 4) : ∑ x ∈ S, f x =
      (if (0 : Fin 4) ∈ S then f 0 else 0) + (if (1 : Fin 4) ∈ S then f 1 else 0) +
        (if (2 : Fin 4) ∈ S then f 2 else 0) + (if (3 : Fin 4) ∈ S then f 3 else 0) := by
    have hf : S = Finset.univ.filter (· ∈ S) := by ext x; simp
    conv_lhs => rw [hf]; rw [Finset.sum_filter, Fin.sum_univ_four]
  have hi (j : Fin 4) {s' : Finset (Fin 4)} (hj : j ∈ s') :
      ExteriorAlgebra.ι ℝ (Pi.basisFun ℝ (Fin 4) j) *
        (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra s' = 0 :=
    (TauCeti.ExteriorAlgebra.ι_mul_basis _ j s').trans (ite_eq_left_iff.mpr fun h ↦ absurd hj h)
  have hb (s' : Finset (Fin 4)) (hs' : s'.card = 2) := four_basis_biv_of_card2 hs'
  have hb_simp (s' : Finset (Fin 4)) (hs' : s'.card = 2)
      (a b c : ExteriorAlgebra ℝ (Fin 4 → ℝ))
      (ha : (if s' = {2, 3} then (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra Finset.univ else 0) = a)
      (hb' : (if s' = {0, 3} then (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra Finset.univ else 0) = b)
      (hc : (if s' = {0, 1} then (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra Finset.univ else 0) = c) :
      ((Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra s' *
          (ExteriorAlgebra.ι ℝ (Pi.basisFun ℝ (Fin 4) 0) *
            ExteriorAlgebra.ι ℝ (Pi.basisFun ℝ (Fin 4) 1)) = a) ∧
      ((Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra s' *
          (ExteriorAlgebra.ι ℝ (Pi.basisFun ℝ (Fin 4) 1) *
            ExteriorAlgebra.ι ℝ (Pi.basisFun ℝ (Fin 4) 2)) = b) ∧
      ((Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra s' *
          (ExteriorAlgebra.ι ℝ (Pi.basisFun ℝ (Fin 4) 2) *
            ExteriorAlgebra.ι ℝ (Pi.basisFun ℝ (Fin 4) 3)) = c) := by
    obtain ⟨h1, h2, h3⟩ := hb s' hs'; exact ⟨h1.trans ha, h2.trans hb', h3.trans hc⟩
  have hb23 := hb_simp {2, 3} (by decide) _ 0 0
    (ite_eq_left rfl) (ite_eq_right (by decide)) (ite_eq_right (by decide))
  have hb13 := hb_simp {1, 3} (by decide) 0 0 0
    (ite_eq_right (by decide)) (ite_eq_right (by decide)) (ite_eq_right (by decide))
  have hb12 := hb_simp {1, 2} (by decide) 0 0 0
    (ite_eq_right (by decide)) (ite_eq_right (by decide)) (ite_eq_right (by decide))
  have hb03 := hb_simp {0, 3} (by decide) 0 _ 0
    (ite_eq_right (by decide)) (ite_eq_left rfl) (ite_eq_right (by decide))
  have hb02 := hb_simp {0, 2} (by decide) 0 0 0
    (ite_eq_right (by decide)) (ite_eq_right (by decide)) (ite_eq_right (by decide))
  have hb01 := hb_simp {0, 1} (by decide) 0 0 _
    (ite_eq_right (by decide)) (ite_eq_right (by decide)) (ite_eq_left rfl)
  have hsgn (j : Fin 4) (s' : Finset (Fin 4)) (u : ℤˣ)
      (hu : (-1 : ℤˣ) ^ (s'.filter (· < j)).card = u) :
      TauCeti.ExteriorAlgebra.basisEraseSign j s' = u := by
    rw [TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt, hu]
  rw [dPi0_apply]; simp_rw [polySchoutenBracket_tmul_bivector_tmul_basis]
  rcases triv_cases hs with rfl | rfl | rfl | rfl
  · rw [hi 1 (by decide), hi 2 (by decide), hi 3 (by decide),
      four_ι_mul_triv 0 (by decide) (by decide) 1 (by decide), one_smul]
    simp_rw [hsum]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.isValue, Fin.reduceEq, or_self,
      false_or, true_or, ↓reduceIte, pderiv_X03, pderiv_X13, pderiv_X3sq,
      show ({1, 2, 3} : Finset (Fin 4)).erase 1 = {2, 3} by decide,
      show ({1, 2, 3} : Finset (Fin 4)).erase 2 = {1, 3} by decide,
      show ({1, 2, 3} : Finset (Fin 4)).erase 3 = {1, 2} by decide,
      hsgn 1 {1, 2, 3} 1 (by decide), hsgn 2 {1, 2, 3} (-1) (by decide),
      hsgn 3 {1, 2, 3} 1 (by decide), hb23, hb13, hb12]
    apply eq_of_fourExtProj; intro u
    simp only [map_add, map_sub, map_neg, map_zero, mul_zero, TensorProduct.tmul_zero,
      TensorProduct.zero_tmul, fourExtProj_tmul_basis, one_smul, Units.neg_smul]
    split_ifs <;> ring
  · rw [hi 0 (by decide), hi 2 (by decide), hi 3 (by decide),
      four_ι_mul_triv 1 (by decide) (by decide) (-1) (by decide), Units.neg_smul, one_smul]
    simp_rw [hsum]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.isValue, Fin.reduceEq, or_self,
      false_or, true_or, ↓reduceIte, pderiv_X03, pderiv_X13, pderiv_X3sq,
      show ({0, 2, 3} : Finset (Fin 4)).erase 0 = {2, 3} by decide,
      show ({0, 2, 3} : Finset (Fin 4)).erase 2 = {0, 3} by decide,
      show ({0, 2, 3} : Finset (Fin 4)).erase 3 = {0, 2} by decide,
      (by decide : ({0, 2, 3} : Finset (Fin 4)) ≠ {1, 2, 3}),
      hsgn 0 {0, 2, 3} 1 (by decide), hsgn 2 {0, 2, 3} (-1) (by decide),
      hsgn 3 {0, 2, 3} 1 (by decide), hb23, hb03, hb02]
    apply eq_of_fourExtProj; intro u
    simp only [map_add, map_sub, map_neg, map_zero, mul_zero, TensorProduct.tmul_zero,
      TensorProduct.zero_tmul, TensorProduct.tmul_neg, fourExtProj_tmul_basis,
      one_smul, Units.neg_smul]
    split_ifs <;> ring
  · rw [hi 0 (by decide), hi 1 (by decide), hi 3 (by decide),
      four_ι_mul_triv 2 (by decide) (by decide) 1 (by decide), one_smul]
    simp_rw [hsum]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.isValue, Fin.reduceEq, or_self,
      false_or, true_or, ↓reduceIte, pderiv_X03, pderiv_X13, pderiv_X3sq,
      show ({0, 1, 3} : Finset (Fin 4)).erase 0 = {1, 3} by decide,
      show ({0, 1, 3} : Finset (Fin 4)).erase 1 = {0, 3} by decide,
      show ({0, 1, 3} : Finset (Fin 4)).erase 3 = {0, 1} by decide,
      (by decide : ({0, 1, 3} : Finset (Fin 4)) ≠ {1, 2, 3}),
      (by decide : ({0, 1, 3} : Finset (Fin 4)) ≠ {0, 2, 3}),
      hsgn 0 {0, 1, 3} 1 (by decide), hsgn 1 {0, 1, 3} (-1) (by decide),
      hsgn 3 {0, 1, 3} 1 (by decide), hb13, hb03, hb01]
    apply eq_of_fourExtProj; intro u
    simp only [map_add, map_sub, map_neg, map_zero, mul_zero, TensorProduct.tmul_zero,
      fourExtProj_tmul_basis, one_smul, Units.neg_smul, Algebra.smul_def,
      MvPolynomial.algebraMap_eq, map_ofNat]
    split_ifs <;> ring
  · rw [hi 0 (by decide), hi 1 (by decide), hi 2 (by decide),
      four_ι_mul_triv 3 (by decide) (by decide) (-1) (by decide), Units.neg_smul, one_smul]
    simp_rw [hsum]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.isValue, Fin.reduceEq, or_self,
      false_or, true_or, ↓reduceIte, pderiv_X03, pderiv_X13, pderiv_X3sq,
      show ({0, 1, 2} : Finset (Fin 4)).erase 0 = {1, 2} by decide,
      show ({0, 1, 2} : Finset (Fin 4)).erase 1 = {0, 2} by decide,
      show ({0, 1, 2} : Finset (Fin 4)).erase 2 = {0, 1} by decide,
      (by decide : ({0, 1, 2} : Finset (Fin 4)) ≠ {1, 2, 3}),
      (by decide : ({0, 1, 2} : Finset (Fin 4)) ≠ {0, 2, 3}),
      (by decide : ({0, 1, 2} : Finset (Fin 4)) ≠ {0, 1, 3}),
      hsgn 0 {0, 1, 2} 1 (by decide), hsgn 1 {0, 1, 2} (-1) (by decide),
      hsgn 2 {0, 1, 2} 1 (by decide), hb12, hb02, hb01]
    apply eq_of_fourExtProj; intro u
    simp only [map_add, map_sub, map_neg, map_zero, mul_zero, TensorProduct.tmul_zero,
      TensorProduct.zero_tmul, TensorProduct.tmul_neg, fourExtProj_tmul_basis,
      one_smul, Units.neg_smul]
    split_ifs <;> ring

private lemma dPi0_monom_trivector_div_X3 (d : Fin 4 →₀ ℕ) (s : Finset (Fin 4))
    (hs : s.card = 3) :
    ∃ g : MvPolynomial (Fin 4) ℝ, g.IsHomogeneous d.degree ∧
      coboundaryOp (polySchoutenBracket ℝ 4) (targetPolyPoisson 0)
        (MvPolynomial.monomial d 1 ⊗ₜ[ℝ] (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra s) =
        (MvPolynomial.X 3 * g) ⊗ₜ[ℝ] (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra Finset.univ := by
  let m : MvPolynomial (Fin 4) ℝ := MvPolynomial.monomial d 1
  have hm_hom : m.IsHomogeneous d.degree := MvPolynomial.isHomogeneous_monomial 1 rfl
  have hp_hom (i j : Fin 4) :
      (MvPolynomial.X i * MvPolynomial.pderiv j m).IsHomogeneous d.degree := by
    by_cases h0 : d.degree = 0
    · rw [pderiv_isHomogeneous_zero j (h0 ▸ hm_hom), mul_zero]
      exact MvPolynomial.isHomogeneous_zero _ _ _
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
    have hpd := (MvPolynomial.isHomogeneous_X ℝ i).mul (pderiv_isHomogeneous j (hk ▸ hm_hom))
    rw [hk]; rwa [add_comm 1 k] at hpd
  rw [dPi0_monom_trivector_eq m s hs]; split_ifs
  · exact ⟨MvPolynomial.X 0 * MvPolynomial.pderiv 1 m, hp_hom 0 1, by congr 1; ring⟩
  · exact ⟨MvPolynomial.X 0 * MvPolynomial.pderiv 0 m -
        MvPolynomial.X 1 * MvPolynomial.pderiv 2 m - m,
      ((hp_hom 0 0).sub (hp_hom 1 2)).sub hm_hom, by congr 1; ring⟩
  · have h3m : ((3 : ℝ) • m).IsHomogeneous d.degree := by
      simpa [Algebra.smul_def, MvPolynomial.algebraMap_eq] using
        MvPolynomial.IsHomogeneous.C_mul hm_hom (3 : ℝ)
    refine ⟨-(MvPolynomial.X 1 * MvPolynomial.pderiv 1 m) -
        MvPolynomial.X 3 * MvPolynomial.pderiv 3 m + (3 : ℝ) • m,
      (((hp_hom 1 1).neg.sub (hp_hom 3 3))).add h3m, ?_⟩
    congr 1; simp [Algebra.smul_def, map_ofNat]; ring
  · exact ⟨-(MvPolynomial.X 3 * MvPolynomial.pderiv 2 m), (hp_hom 3 2).neg, by congr 1; ring⟩

private lemma pderiv_monomial_one_mul_X_self (d : Fin 4 →₀ ℕ) (i : Fin 4) :
    MvPolynomial.X i * MvPolynomial.pderiv i (MvPolynomial.monomial d (1 : ℝ)) =
      (d i : ℝ) • MvPolynomial.monomial d (1 : ℝ) := by
  rw [MvPolynomial.pderiv_monomial, MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
  by_cases hi : d i = 0
  · simp [hi]
  rw [add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hi)),
    one_mul, MvPolynomial.smul_monomial, smul_eq_mul, mul_comm]

private lemma dPi0_monom_deg2_target (d : Fin 4 →₀ ℕ) (hd : d.degree = 2) :
    ∃ U ∈ polyMultivectorPiece ℝ 4 2 3,
      coboundaryOp (polySchoutenBracket ℝ 4) (targetPolyPoisson 0) U =
        (MvPolynomial.X 3 * MvPolynomial.monomial d 1) ⊗ₜ[ℝ]
          (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra Finset.univ := by
  have hdeg : d 0 + d 1 + d 2 + d 3 = 2 := by
    simpa [Finsupp.degree_eq_sum, Fin.sum_univ_four, add_assoc] using hd
  let m : MvPolynomial (Fin 4) ℝ := MvPolynomial.monomial d 1
  have hm_hom : m ∈ MvPolynomial.homogeneousSubmodule (Fin 4) ℝ 2 := by
    rw [MvPolynomial.mem_homogeneousSubmodule, ← hd]
    exact MvPolynomial.isHomogeneous_monomial 1 rfl
  have hpos : (d 0 + d 2 + 1 : ℝ) ≠ 0 := by positivity
  refine ⟨(d 0 + d 2 + 1 : ℝ)⁻¹ •
      (m ⊗ₜ[ℝ] (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra {0, 1, 3}),
    Submodule.smul_mem _ _ (tmul_mem_polyMultivectorPiece hm_hom (by
      have hcard : ({0, 1, 3} : Finset (Fin 4)).card = 3 := by decide
      rw [ExteriorAlgebra.basis_eq_coe_basis (Pi.basisFun ℝ (Fin 4)) ⟨{0, 1, 3}, hcard⟩]
      exact Subtype.prop _)), ?_⟩
  rw [map_smul, dPi0_monom_trivector_eq m {0, 1, 3} (by decide)]
  simp only [(by decide : ({0, 1, 3} : Finset (Fin 4)) ≠ {1, 2, 3}),
    (by decide : ({0, 1, 3} : Finset (Fin 4)) ≠ {0, 2, 3}), ↓reduceIte,
    TensorProduct.smul_tmul']
  congr 1
  rw [show -MvPolynomial.X 1 * MvPolynomial.X 3 * MvPolynomial.pderiv 1 m =
      -(MvPolynomial.X 3 * (MvPolynomial.X 1 * MvPolynomial.pderiv 1 m)) by ring,
    show MvPolynomial.X 3 ^ 2 * MvPolynomial.pderiv 3 m =
      MvPolynomial.X 3 * (MvPolynomial.X 3 * MvPolynomial.pderiv 3 m) by ring,
    pderiv_monomial_one_mul_X_self d 1, pderiv_monomial_one_mul_X_self d 3]
  have h3sub : (3 : ℝ) - (d 1 : ℝ) - (d 3 : ℝ) = (d 0 : ℝ) + (d 2 : ℝ) + 1 := by
    have : (d 0 : ℝ) + (d 1 : ℝ) + (d 2 : ℝ) + (d 3 : ℝ) = 2 := by exact_mod_cast hdeg
    linarith
  simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq]
  calc
    MvPolynomial.C (d 0 + d 2 + 1 : ℝ)⁻¹ *
        (-(MvPolynomial.X 3 * (MvPolynomial.C (d 1 : ℝ) * m)) -
          MvPolynomial.X 3 * (MvPolynomial.C (d 3 : ℝ) * m) +
          MvPolynomial.C (3 : ℝ) * (MvPolynomial.X 3 * m))
      = MvPolynomial.C ((d 0 + d 2 + 1 : ℝ)⁻¹ * ((3 : ℝ) - (d 1 : ℝ) - (d 3 : ℝ))) *
          (MvPolynomial.X 3 * m) := by simp only [map_mul, map_sub, map_ofNat]; ring
    _ = MvPolynomial.X 3 * m := by rw [h3sub, inv_mul_cancel₀ hpos, map_one, one_mul]

private lemma dPi0_piece_two_rank :
    Module.finrank ℝ (LinearMap.range (gradedPieceHom (polyMultivectorDiffComplex ℝ 4 1) 1
      (coboundaryOp (polySchoutenBracket ℝ 4) (targetPolyPoisson 0))
      (targetPolyPoisson_isCoboundaryOp 1 0).map_mem 3)) = 10 := by
  let hOp := targetPolyPoisson_isCoboundaryOp 1 0
  let f := gradedPieceHom (polyMultivectorDiffComplex ℝ 4 1) 1
    (coboundaryOp (polySchoutenBracket ℝ 4) (targetPolyPoisson 0)) hOp.map_mem 3
  have hpiece3 : polyMultivectorDiffComplex ℝ 4 1 3 = polyMultivectorPiece ℝ 4 2 3 := by
    rw [polyMultivectorDiffComplex_apply, show (3 : ℤ) - 1 = ((2 : ℕ) : ℤ) by rfl,
      show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, polyMultivectorPieceInt_natCast]
  have hpiece4 : polyMultivectorDiffComplex ℝ 4 1 (3 + 1) = polyMultivectorPiece ℝ 4 3 4 := by
    rw [polyMultivectorDiffComplex_apply, show (3 : ℤ) + 1 - 1 = ((3 : ℕ) : ℤ) by decide,
      show (3 : ℤ) + 1 = ((4 : ℕ) : ℤ) by decide, polyMultivectorPieceInt_natCast]
  let mulX3 : PolyMultivector ℝ 4 →ₗ[ℝ] PolyMultivector ℝ 4 :=
    LinearMap.mulLeft ℝ (MvPolynomial.X 3 ⊗ₜ[ℝ] (1 : ExteriorAlgebra ℝ (Fin 4 → ℝ)))
  have hmul_mem {W : PolyMultivector ℝ 4} (hW : W ∈ polyMultivectorPiece ℝ 4 2 4) :
      mulX3 W ∈ polyMultivectorDiffComplex ℝ 4 1 (3 + 1) := by
    rw [polyMultivectorPiece_def] at hW; rw [hpiece4]; rcases hW with ⟨t, rfl⟩
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add]; exact Submodule.add_mem _ hx hy
    | tmul g P =>
      simp only [TensorProduct.map_tmul, Submodule.coe_subtype, mulX3, LinearMap.mulLeft_apply,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      exact tmul_mem_polyMultivectorPiece
        (by simpa [add_comm 1 2] using (MvPolynomial.isHomogeneous_X ℝ 3).mul g.2) P.2
  let mulX3Piece : polyMultivectorPiece ℝ 4 2 4 →ₗ[ℝ] polyMultivectorDiffComplex ℝ 4 1 (3 + 1) :=
    (mulX3.comp (polyMultivectorPiece ℝ 4 2 4).subtype).codRestrict _ fun W ↦ hmul_mem W.2
  have hmul_inj : Function.Injective mulX3Piece := fun W₁ W₂ hW ↦ by
    have hdiff : mulX3 (W₁.1 - W₂.1) = 0 := by
      rw [map_sub, show mulX3 W₁.1 = mulX3 W₂.1 from congrArg Subtype.val hW, sub_self]
    refine Subtype.ext (sub_eq_zero.mp (eq_of_fourExtProj fun s ↦ ?_))
    have hmulX (W : PolyMultivector ℝ 4) :
        fourExtProj s (mulX3 W) = MvPolynomial.X 3 * fourExtProj s W := by
      induction W using TensorProduct.inductionOn with
      | add x y hx hy => simp [mul_add, map_add, hx, hy]
      | tmul g P =>
        simp only [mulX3, LinearMap.mulLeft_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
          fourExtProj_tmul, Algebra.smul_def]; ring
    have h0 : MvPolynomial.X 3 * fourExtProj s (W₁.1 - W₂.1) = 0 := by
      rw [← hmulX]; exact (congrArg (fourExtProj s) hdiff).trans (map_zero _)
    exact ((mul_eq_zero.mp h0).resolve_left (MvPolynomial.X_ne_zero 3)).trans (map_zero _).symm
  have hrange_eq : LinearMap.range f = LinearMap.range mulX3Piece := by
    apply le_antisymm
    · rintro _ ⟨U, rfl⟩
      have hU3 : U.1 ∈ polyMultivectorPiece ℝ 4 2 3 := hpiece3 ▸ U.2
      have hcoe : f U = ∑ p : Sym (Fin 4) 2 × Set.powersetCard (Fin 4) 3,
          (polyMultivectorPieceBasis ℝ 4 2 3).repr ⟨U.1, hU3⟩ p •
            (⟨coboundaryOp (polySchoutenBracket ℝ 4) (targetPolyPoisson 0)
                ((polyMultivectorPieceBasis ℝ 4 2 3 p : polyMultivectorPiece ℝ 4 2 3) :
                  PolyMultivector ℝ 4),
              hOp.map_mem (by rw [hpiece3]; exact (polyMultivectorPieceBasis ℝ 4 2 3 p).2)⟩ :
              polyMultivectorDiffComplex ℝ 4 1 (3 + 1)) := by
        apply Subtype.ext; rw [coe_gradedPieceHom_apply]
        have hx := congrArg Subtype.val ((polyMultivectorPieceBasis ℝ 4 2 3).sum_repr ⟨U.1, hU3⟩)
        conv_lhs => rw [← hx]
        simp only [Submodule.coe_sum, SetLike.val_smul, map_sum, map_smul]
      rw [hcoe]; refine Submodule.sum_mem _ fun ⟨s, I⟩ _ ↦ Submodule.smul_mem _ _ ?_
      obtain ⟨g, hg_hom, hg_eq⟩ :=
        dPi0_monom_trivector_div_X3 (Sym.equivNatSum (Fin 4) 2 s).1 I.1 I.2
      have hg_mem : g ⊗ₜ[ℝ] (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra Finset.univ ∈
          polyMultivectorPiece ℝ 4 2 4 := by
        refine tmul_mem_polyMultivectorPiece ((MvPolynomial.mem_homogeneousSubmodule 2 g).mpr (by
          simpa [Finsupp.degree_eq_sum] using hg_hom)) ?_
        have hcu : (Finset.univ : Finset (Fin 4)).card = 4 := by decide
        rw [ExteriorAlgebra.basis_eq_coe_basis (Pi.basisFun ℝ (Fin 4)) ⟨Finset.univ, hcu⟩]
        exact Subtype.prop _
      refine ⟨⟨_, hg_mem⟩, Subtype.ext ?_⟩
      change mulX3 (g ⊗ₜ[ℝ] _) = coboundaryOp _ _ ((polyMultivectorPieceBasis ℝ 4 2 3 (s, I) :
        polyMultivectorPiece ℝ 4 2 3) : PolyMultivector ℝ 4)
      rw [coe_polyMultivectorPieceBasis_apply, hg_eq]
      simp [mulX3, LinearMap.mulLeft_apply, Algebra.TensorProduct.tmul_mul_tmul]
    · rintro _ ⟨W, rfl⟩
      rw [← (polyMultivectorPieceBasis ℝ 4 2 4).sum_repr W, map_sum]
      refine Submodule.sum_mem _ fun ⟨s, I⟩ _ ↦ ?_
      rw [map_smul]; refine Submodule.smul_mem _ _ ?_
      obtain ⟨U, hU3, hUeq⟩ := dPi0_monom_deg2_target (Sym.equivNatSum (Fin 4) 2 s).1
        (by simp [Finsupp.degree_eq_sum])
      refine ⟨⟨U, hpiece3 ▸ hU3⟩, Subtype.ext ?_⟩
      rw [coe_gradedPieceHom_apply, hUeq]
      simp [mulX3Piece, mulX3, coe_polyMultivectorPieceBasis_apply,
        Algebra.TensorProduct.tmul_mul_tmul, Finset.eq_univ_of_card _ I.2]
  calc
    Module.finrank ℝ (LinearMap.range f) =
        Module.finrank ℝ (LinearMap.range mulX3Piece) := by rw [hrange_eq]
    _ = Module.finrank ℝ (polyMultivectorPiece ℝ 4 2 4) := LinearMap.finrank_range_of_inj hmul_inj
    _ = 10 := by rw [finrank_polyMultivectorPiece ℝ 4 2 4 (by decide)]; decide

private noncomputable def dPi0BivImage (a b : Fin 4) (g : MvPolynomial (Fin 4) ℝ) :
    PolyMultivector ℝ 4 :=
  match a, b with
  | 0, 1 => (MvPolynomial.X 3 * g - MvPolynomial.X 1 * MvPolynomial.X 3 * MvPolynomial.pderiv 1 g
      - MvPolynomial.X 3 ^ 2 * MvPolynomial.pderiv 3 g) ⊗ₜ[ℝ]
        (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra {0, 1, 2} +
      (MvPolynomial.X 3 ^ 2 * MvPolynomial.pderiv 2 g) ⊗ₜ[ℝ]
        (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra {0, 1, 3}
  | 0, 2 => (-MvPolynomial.X 3 * g + MvPolynomial.X 0 * MvPolynomial.X 3 * MvPolynomial.pderiv 0 g
      - MvPolynomial.X 1 * MvPolynomial.X 3 * MvPolynomial.pderiv 2 g) ⊗ₜ[ℝ]
        (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra {0, 1, 2} +
      (MvPolynomial.X 3 ^ 2 * MvPolynomial.pderiv 2 g) ⊗ₜ[ℝ]
        (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra {0, 2, 3}
  | 0, 3 => (MvPolynomial.X 1 * g) ⊗ₜ[ℝ] (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra {0, 1, 2} +
      (-MvPolynomial.X 3 * g + MvPolynomial.X 0 * MvPolynomial.X 3 * MvPolynomial.pderiv 0 g -
        MvPolynomial.X 1 * MvPolynomial.X 3 * MvPolynomial.pderiv 2 g) ⊗ₜ[ℝ]
          (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra {0, 1, 3} +
      (-(2 • (MvPolynomial.X 3 * g)) + MvPolynomial.X 1 * MvPolynomial.X 3 * MvPolynomial.pderiv 1 g
        + MvPolynomial.X 3 ^ 2 * MvPolynomial.pderiv 3 g) ⊗ₜ[ℝ]
          (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra {0, 2, 3}
  | 1, 2 => (MvPolynomial.X 0 * MvPolynomial.X 3 * MvPolynomial.pderiv 1 g) ⊗ₜ[ℝ]
        (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra {0, 1, 2} +
      (MvPolynomial.X 3 ^ 2 * MvPolynomial.pderiv 2 g) ⊗ₜ[ℝ]
        (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra {1, 2, 3}
  | 1, 3 => (MvPolynomial.X 0 * MvPolynomial.X 3 * MvPolynomial.pderiv 1 g) ⊗ₜ[ℝ]
        (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra {0, 1, 3} +
      (-(3 • (MvPolynomial.X 3 * g)) + MvPolynomial.X 1 * MvPolynomial.X 3 * MvPolynomial.pderiv 1 g
        + MvPolynomial.X 3 ^ 2 * MvPolynomial.pderiv 3 g) ⊗ₜ[ℝ]
          (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra {1, 2, 3}
  | 2, 3 => (MvPolynomial.X 0 * g) ⊗ₜ[ℝ] (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra {0, 1, 2} +
      (MvPolynomial.X 0 * MvPolynomial.X 3 * MvPolynomial.pderiv 1 g) ⊗ₜ[ℝ]
        (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra {0, 2, 3} +
      (-MvPolynomial.X 0 * MvPolynomial.X 3 * MvPolynomial.pderiv 0 g +
        MvPolynomial.X 1 * MvPolynomial.X 3 * MvPolynomial.pderiv 2 g) ⊗ₜ[ℝ]
          (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra {1, 2, 3}
  | _, _ => 0

private lemma dPi0_biv_pair (a b : Fin 4) (hab : a < b) (g : MvPolynomial (Fin 4) ℝ) :
    coboundaryOp (polySchoutenBracket ℝ 4) (targetPolyPoisson 0)
        (g ⊗ₜ[ℝ] (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra {a, b}) =
      dPi0BivImage a b g := by
  have he01 := fun k ↦ four_ι_mul_pair_eval k 0 1 (by decide : (0 : Fin 4) < 1)
  have he12 := fun k ↦ four_ι_mul_pair_eval k 1 2 (by decide : (1 : Fin 4) < 2)
  have he23 := fun k ↦ four_ι_mul_pair_eval k 2 3 (by decide : (2 : Fin 4) < 3)
  have heab := fun k ↦ four_ι_mul_pair_eval k a b hab
  have hsing_a :
      ((Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra (({a, b} : Finset (Fin 4)).erase a) :
        ExteriorAlgebra ℝ (Fin 4 → ℝ)) = ExteriorAlgebra.ι ℝ (Pi.basisFun ℝ (Fin 4) b) := by
    rw [Finset.erase_insert (Finset.notMem_singleton.mpr hab.ne),
      TauCeti.ExteriorAlgebra.basis_singleton]
  have hsing_b :
      ((Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra (({a, b} : Finset (Fin 4)).erase b) :
        ExteriorAlgebra ℝ (Fin 4 → ℝ)) = ExteriorAlgebra.ι ℝ (Pi.basisFun ℝ (Fin 4) a) := by
    rw [Finset.pair_comm, Finset.erase_insert (Finset.notMem_singleton.mpr hab.ne'),
      TauCeti.ExteriorAlgebra.basis_singleton]
  have hsgn_a : TauCeti.ExteriorAlgebra.basisEraseSign a ({a, b} : Finset (Fin 4)) = 1 := by
    rw [TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt]
    have hf : (({a, b} : Finset (Fin 4)).filter (· < a)) = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, iff_false, not_and, not_lt]
      rintro (rfl | rfl)
      · exact le_rfl
      · exact hab.le
    rw [hf, Finset.card_empty, pow_zero]
  have hsgn_b : TauCeti.ExteriorAlgebra.basisEraseSign b ({a, b} : Finset (Fin 4)) = -1 := by
    rw [TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt]
    have hf : (({a, b} : Finset (Fin 4)).filter (· < b)) = {a} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hx⟩
        · rfl
        · exact (lt_irrefl x hx).elim
      · rintro rfl; exact ⟨Or.inl rfl, hab⟩
    rw [hf, Finset.card_singleton, pow_one]
  rw [dPi0_apply]
  simp_rw [polySchoutenBracket_tmul_bivector_tmul_basis, Finset.sum_pair hab.ne,
    ← TauCeti.ExteriorAlgebra.basis_pair (Pi.basisFun ℝ (Fin 4)) (by decide : (0 : Fin 4) < 1),
    ← TauCeti.ExteriorAlgebra.basis_pair (Pi.basisFun ℝ (Fin 4)) (by decide : (1 : Fin 4) < 2),
    ← TauCeti.ExteriorAlgebra.basis_pair (Pi.basisFun ℝ (Fin 4)) (by decide : (2 : Fin 4) < 3),
    hsing_a, hsing_b, hsgn_a, hsgn_b, one_smul, Units.neg_smul, he01, he12, he23, heab]
  apply eq_of_fourExtProj; intro s
  rcases biv_pair_cases a b hab with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · simp only [dPi0BivImage, Fin.isValue, pderiv_X03, pderiv_X13, pderiv_X3sq,
      one_smul, mul_zero, TensorProduct.zero_tmul,
      TensorProduct.tmul_zero, TensorProduct.tmul_neg, map_add, map_sub, map_neg, map_zero,
      fourExtProj_tmul_basis, Algebra.smul_def, MvPolynomial.algebraMap_eq, map_ofNat]
    split_ifs <;> ring

private def triv4Key (s : Finset (Fin 4)) : ℕ :=
  if s = {0, 1, 2} then 0 else if s = {0, 1, 3} then 1
  else if s = {0, 2, 3} then 2 else if s = {1, 2, 3} then 3 else 4

private def deg2Tuple (a b : Fin 4) : ℕ × ℕ × ℕ × ℕ :=
  ((if a = 0 then 1 else 0) + (if b = 0 then 1 else 0),
   (if a = 1 then 1 else 0) + (if b = 1 then 1 else 0),
   (if a = 2 then 1 else 0) + (if b = 2 then 1 else 0),
   (if a = 3 then 1 else 0) + (if b = 3 then 1 else 0))

private noncomputable def deg2Finsupp (a b : Fin 4) : Fin 4 →₀ ℕ :=
  Finsupp.single a 1 + Finsupp.single b 1

private def dPi0TmulXCoeff (v a b : Fin 4) (e : ℕ × ℕ × ℕ × ℕ) (tk : ℕ) : ℤ :=
  let dv : Fin 4 → ℤ := fun j ↦ if v = j then 1 else 0
  let c (t : ℕ × ℕ × ℕ × ℕ) : ℤ := if e = t then 1 else 0
  let p3v := c (deg2Tuple 3 v); let p03 := c (deg2Tuple 0 3)
  let p13 := c (deg2Tuple 1 3); let p33 := c (deg2Tuple 3 3)
  match a, b, tk with
  | 0, 1, 0 => p3v - dv 1 * p13 - dv 3 * p33 | 0, 1, 1 => dv 2 * p33
  | 0, 2, 0 => -p3v + dv 0 * p03 - dv 2 * p13 | 0, 2, 2 => dv 2 * p33
  | 0, 3, 0 => c (deg2Tuple 1 v) | 0, 3, 1 => -p3v + dv 0 * p03 - dv 2 * p13
  | 0, 3, 2 => -2 * p3v + dv 1 * p13 + dv 3 * p33
  | 1, 2, 0 => dv 1 * p03 | 1, 2, 3 => dv 2 * p33
  | 1, 3, 1 => dv 1 * p03 | 1, 3, 3 => -3 * p3v + dv 1 * p13 + dv 3 * p33
  | 2, 3, 0 => c (deg2Tuple 0 v) | 2, 3, 2 => dv 1 * p03
  | 2, 3, 3 => -dv 0 * p03 + dv 2 * p13 | _, _, _ => 0

private lemma coeff_XX_int (a b c d : Fin 4) :
    (MvPolynomial.X a * MvPolynomial.X b : MvPolynomial (Fin 4) ℝ).coeff (deg2Finsupp c d) =
      ((if deg2Tuple c d = deg2Tuple a b then (1 : ℤ) else 0 : ℤ) : ℝ) := by
  have heq : (MvPolynomial.X a * MvPolynomial.X b : MvPolynomial (Fin 4) ℝ) =
      MvPolynomial.monomial (deg2Finsupp a b) 1 := by
    simp [MvPolynomial.X, deg2Finsupp, MvPolynomial.monomial_mul_monomial]
  rw [heq, MvPolynomial.coeff_monomial]
  have hcomp (u w k : Fin 4) : (deg2Finsupp u w k : ℕ) = match k with
      | 0 => (deg2Tuple u w).1 | 1 => (deg2Tuple u w).2.1
      | 2 => (deg2Tuple u w).2.2.1 | 3 => (deg2Tuple u w).2.2.2 := by
    fin_cases u <;> fin_cases w <;> fin_cases k <;> simp [deg2Finsupp, deg2Tuple]
  have hiff : deg2Finsupp a b = deg2Finsupp c d ↔ deg2Tuple c d = deg2Tuple a b := by
    refine ⟨fun h ↦ ?_, fun h ↦ by ext k; rw [hcomp a b k, hcomp c d k, h]⟩
    have hk := fun k ↦ (hcomp a b k).symm.trans ((DFunLike.congr_fun h k) ▸ hcomp c d k)
    ext <;> [exact (hk 0).symm; exact (hk 1).symm; exact (hk 2).symm; exact (hk 3).symm]
  by_cases h : deg2Finsupp a b = deg2Finsupp c d <;> simp [h, hiff.mp, mt hiff.mpr]

private lemma polyCoeffExt_dPi0_tmulX (v a b c d : Fin 4) (hab : a < b) (s : Finset (Fin 4))
    (hs : s.card = 3) :
    polyCoeffExt (deg2Finsupp c d) s
        (coboundaryOp (polySchoutenBracket ℝ 4) (targetPolyPoisson 0)
          (MvPolynomial.X v ⊗ₜ[ℝ] (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra {a, b})) =
      (dPi0TmulXCoeff v a b (deg2Tuple c d) (triv4Key s) : ℝ) := by
  let L : MvPolynomial (Fin 4) ℝ →ₗ[ℝ] ℝ := MvPolynomial.lcoeff ℝ (deg2Finsupp c d)
  have hL (f : MvPolynomial (Fin 4) ℝ) : f.coeff (deg2Finsupp c d) = L f := rfl
  have hL1 (x y : Fin 4) : L (MvPolynomial.X x * MvPolynomial.X y) =
      ((if deg2Tuple c d = deg2Tuple x y then (1 : ℤ) else 0 : ℤ) : ℝ) := coeff_XX_int x y c d
  have hLpd (x y z : Fin 4) :
      L (MvPolynomial.X x * MvPolynomial.X y * MvPolynomial.pderiv z (MvPolynomial.X v)) =
        (((if v = z then (1 : ℤ) else 0) *
          (if deg2Tuple c d = deg2Tuple x y then 1 else 0) : ℤ) : ℝ) := by
    rw [pderiv_X]; by_cases h : z = v
    · subst h; simp [hL1]
    · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h),
        ite_eq_right_iff.mpr (fun hp ↦ absurd hp (Ne.symm h))]; simp
  have hns (n : ℕ) (f : MvPolynomial (Fin 4) ℝ) : L (n • f) = (n : ℝ) * L f := by
    rw [map_nsmul, nsmul_eq_mul]
  rw [dPi0_biv_pair a b hab]
  rcases biv_pair_cases a b hab with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases triv_cases hs with rfl | rfl | rfl | rfl <;>
  · dsimp only [dPi0BivImage, dPi0TmulXCoeff]
    simp only [map_add, polyCoeffExt_tmul_basis, ↓reduceIte, add_zero, zero_add, triv4Key,
      (by decide : ({0, 1, 2} : Finset (Fin 4)) ≠ {0, 1, 3}),
      (by decide : ({0, 1, 2} : Finset (Fin 4)) ≠ {0, 2, 3}),
      (by decide : ({0, 1, 2} : Finset (Fin 4)) ≠ {1, 2, 3}),
      (by decide : ({0, 1, 3} : Finset (Fin 4)) ≠ {0, 1, 2}),
      (by decide : ({0, 1, 3} : Finset (Fin 4)) ≠ {0, 2, 3}),
      (by decide : ({0, 1, 3} : Finset (Fin 4)) ≠ {1, 2, 3}),
      (by decide : ({0, 2, 3} : Finset (Fin 4)) ≠ {0, 1, 2}),
      (by decide : ({0, 2, 3} : Finset (Fin 4)) ≠ {0, 1, 3}),
      (by decide : ({0, 2, 3} : Finset (Fin 4)) ≠ {1, 2, 3}),
      (by decide : ({1, 2, 3} : Finset (Fin 4)) ≠ {0, 1, 2}),
      (by decide : ({1, 2, 3} : Finset (Fin 4)) ≠ {0, 1, 3}),
      (by decide : ({1, 2, 3} : Finset (Fin 4)) ≠ {0, 2, 3})]
    first | exact Int.cast_zero.symm |
      (rw [hL]; simp only [map_add, map_sub, map_neg, neg_mul, hns, Nat.cast_ofNat, sq,
        hL1, hLpd]; first | done | (push_cast; ring))

private lemma coeff_X_tmul_pair (v a b c : Fin 4) (s : Finset (Fin 4)) :
    polyCoeffExt (Finsupp.single c 1) s
        (MvPolynomial.X v ⊗ₜ[ℝ] (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra {a, b}) =
      if ({a, b} : Finset (Fin 4)) = s ∧ v = c then 1 else 0 := by
  have hvc : (MvPolynomial.X v : MvPolynomial (Fin 4) ℝ).coeff (Finsupp.single c 1) =
      if v = c then 1 else 0 := by
    rw [MvPolynomial.X, MvPolynomial.coeff_monomial]
    have hiff : Finsupp.single v 1 = Finsupp.single c 1 ↔ v = c :=
      ⟨fun h ↦ by by_contra hne; have h0 := DFunLike.congr_fun h v; simp [hne] at h0,
        fun h ↦ h ▸ rfl⟩
    by_cases h1 : v = c <;> simp [h1, mt hiff.mp]
  rw [polyCoeffExt_tmul_basis, hvc]
  by_cases hs : ({a, b} : Finset (Fin 4)) = s <;> by_cases hv : v = c <;> simp [hs, hv]

private lemma dPi0_piece_one_rank :
    Module.finrank ℝ (LinearMap.range (gradedPieceHom (polyMultivectorDiffComplex ℝ 4 1) 1
      (coboundaryOp (polySchoutenBracket ℝ 4) (targetPolyPoisson 0))
      (targetPolyPoisson_isCoboundaryOp 1 0).map_mem 2)) = 15 := by
  let hOp := targetPolyPoisson_isCoboundaryOp 1 0
  let f := gradedPieceHom (polyMultivectorDiffComplex ℝ 4 1) 1
    (coboundaryOp (polySchoutenBracket ℝ 4) (targetPolyPoisson 0)) hOp.map_mem 2
  let tmulX : Fin 4 → Fin 4 → Fin 4 → PolyMultivector ℝ 4 := fun v a b ↦
    MvPolynomial.X v ⊗ₜ[ℝ] (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra {a, b}
  have hmX (v a b : Fin 4) (hab : a < b) : tmulX v a b ∈ polyMultivectorDiffComplex ℝ 4 1 2 := by
    rw [polyMultivectorDiffComplex_apply, show (2 : ℤ) - 1 = ((1 : ℕ) : ℤ) by rfl,
      show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, polyMultivectorPieceInt_natCast]
    refine tmul_mem_polyMultivectorPiece
      ((MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (MvPolynomial.isHomogeneous_X ℝ v)) ?_
    rw [ExteriorAlgebra.basis_eq_coe_basis (Pi.basisFun ℝ (Fin 4))
      ⟨{a, b}, Finset.card_pair hab.ne⟩]
    exact Subtype.prop _
  let kerU : Fin 9 → PolyMultivector ℝ 4 := fun i ↦ match i.1 with
    | 0 => tmulX 3 0 1 | 1 => tmulX 3 1 2 | 2 => tmulX 1 0 1 | 3 => tmulX 0 0 2
    | 4 => tmulX 0 1 2 | 5 => tmulX 3 1 3 + tmulX 2 1 2 + tmulX 2 1 2
    | 6 => tmulX 3 2 3 - tmulX 1 1 2 | 7 => tmulX 0 0 1 - tmulX 1 1 2
    | _ => tmulX 3 0 3 + tmulX 2 0 1 + tmulX 2 0 2
  have hker_mem (i : Fin 9) : kerU i ∈ polyMultivectorDiffComplex ℝ 4 1 2 := by
    fin_cases i
    · exact hmX 3 0 1 (by decide)
    · exact hmX 3 1 2 (by decide)
    · exact hmX 1 0 1 (by decide)
    · exact hmX 0 0 2 (by decide)
    · exact hmX 0 1 2 (by decide)
    · exact Submodule.add_mem _ (Submodule.add_mem _ (hmX 3 1 3 (by decide))
        (hmX 2 1 2 (by decide))) (hmX 2 1 2 (by decide))
    · exact Submodule.sub_mem _ (hmX 3 2 3 (by decide)) (hmX 1 1 2 (by decide))
    · exact Submodule.sub_mem _ (hmX 0 0 1 (by decide)) (hmX 1 1 2 (by decide))
    · exact Submodule.add_mem _ (Submodule.add_mem _ (hmX 3 0 3 (by decide))
        (hmX 2 0 1 (by decide))) (hmX 2 0 2 (by decide))
  have hker_zero (i : Fin 9) :
      coboundaryOp (polySchoutenBracket ℝ 4) (targetPolyPoisson 0) (kerU i) = 0 := by
    have h2 (p : MvPolynomial (Fin 4) ℝ) : (2 : ℕ) • p = (2 : MvPolynomial (Fin 4) ℝ) * p := by
      rw [nsmul_eq_mul, Nat.cast_ofNat]
    have h3 (p : MvPolynomial (Fin 4) ℝ) : (3 : ℕ) • p = (3 : MvPolynomial (Fin 4) ℝ) * p := by
      rw [nsmul_eq_mul, Nat.cast_ofNat]
    fin_cases i <;>
    · dsimp only [kerU, tmulX]
      simp only [map_add, map_sub, dPi0_biv_pair 0 1 (by decide), dPi0_biv_pair 0 2 (by decide),
        dPi0_biv_pair 0 3 (by decide), dPi0_biv_pair 1 2 (by decide),
        dPi0_biv_pair 1 3 (by decide), dPi0_biv_pair 2 3 (by decide)]
      apply eq_of_fourExtProj; intro s
      simp only [map_add, map_sub, map_zero, dPi0BivImage, pderiv_X, Fin.isValue, Fin.reduceEq,
        ↓reduceIte, fourExtProj_tmul_basis, h2, h3]
      split_ifs <;> ring
  let dK0 : Fin 9 → Fin 4 := ![3, 3, 1, 0, 0, 3, 3, 0, 3]
  let dK : Fin 9 → Fin 4 →₀ ℕ := fun i ↦ Finsupp.single (dK0 i) 1
  let sK : Fin 9 → Finset (Fin 4) :=
    ![{0, 1}, {1, 2}, {0, 1}, {0, 2}, {1, 2}, {1, 3}, {2, 3}, {0, 1}, {0, 3}]
  let kerC : Fin 9 → Fin 9 → ℤ := fun i j ↦
    let e (v a b : Fin 4) : ℤ := if ({a, b} : Finset (Fin 4)) = sK i ∧ v = dK0 i then 1 else 0
    match j.1 with
    | 0 => e 3 0 1 | 1 => e 3 1 2 | 2 => e 1 0 1 | 3 => e 0 0 2 | 4 => e 0 1 2
    | 5 => e 3 1 3 + e 2 1 2 + e 2 1 2 | 6 => e 3 2 3 - e 1 1 2
    | 7 => e 0 0 1 - e 1 1 2 | _ => e 3 0 3 + e 2 0 1 + e 2 0 2
  have hker_eval (i j : Fin 9) : polyCoeffExt (dK i) (sK i) (kerU j) = (kerC i j : ℝ) := by
    fin_cases j <;>
    · dsimp only [kerU, kerC, dK, tmulX]
      simp only [map_add, map_sub, coeff_X_tmul_pair, Fin.isValue]; push_cast; rfl
  let inclK := (polyMultivectorDiffComplex ℝ 4 1 2).subtype.comp (LinearMap.ker f).subtype
  have hlinK : LinearIndependent ℝ (fun i : Fin 9 ↦
      (⟨⟨kerU i, hker_mem i⟩, (mem_ker_gradedPieceHom_iff (polyMultivectorDiffComplex ℝ 4 1) 1 _
        hOp.map_mem 2 _).mpr (hker_zero i)⟩ : LinearMap.ker f)) :=
    LinearIndependent.of_comp inclK (linearIndependent_upper_of_coeffExt kerU dK sK
      (fun i ↦ by
        have hdiag : ∀ k : Fin 9, kerC k k ≠ 0 := by decide
        rw [hker_eval i i]; exact Int.cast_ne_zero.mpr (hdiag i))
      (fun i j hij ↦ by
        have hup : ∀ k l : Fin 9, k < l → kerC k l = 0 := by decide
        rw [hker_eval i j, hup i j hij, Int.cast_zero]))
  have h9_le_ker : 9 ≤ Module.finrank ℝ (LinearMap.ker f) := by
    simpa using hlinK.fintype_card_le_finrank
  let pivTriple : Fin 14 → Fin 4 × Fin 4 × Fin 4 :=
    ![(0, 2, 3), (0, 1, 3), (1, 0, 3), (1, 1, 2), (1, 1, 3), (2, 0, 1), (2, 0, 2),
      (1, 0, 2), (2, 0, 3), (2, 1, 2), (2, 1, 3), (2, 2, 3), (3, 0, 2), (1, 2, 3)]
  have hpt : ∀ k : Fin 14, (pivTriple k).2.1 < (pivTriple k).2.2 := by decide
  let pivU : Fin 15 → PolyMultivector ℝ 4 := fun j ↦
    if h : j.1 < 14 then let t := pivTriple ⟨j.1, h⟩; tmulX t.1 t.2.1 t.2.2
    else tmulX 0 0 3 + (2 : ℝ) • tmulX 1 2 3
  have hpiv_mem (j : Fin 15) : pivU j ∈ polyMultivectorDiffComplex ℝ 4 1 2 := by
    dsimp only [pivU]; split_ifs with h
    · exact hmX _ _ _ (hpt ⟨j.1, h⟩)
    · exact Submodule.add_mem _ (hmX 0 0 3 (by decide))
        (Submodule.smul_mem _ _ (hmX 1 2 3 (by decide)))
  let dp0 : Fin 15 → Fin 4 := ![0, 0, 1, 0, 0, 3, 2, 1, 1, 3, 2, 0, 3, 0, 0]
  let dp1 : Fin 15 → Fin 4 := ![0, 3, 1, 3, 3, 3, 3, 3, 2, 3, 3, 2, 3, 3, 1]
  let dp : Fin 15 → Fin 4 →₀ ℕ := fun i ↦ deg2Finsupp (dp0 i) (dp1 i)
  let sp : Fin 15 → Finset (Fin 4) :=
    ![{0, 1, 2}, {1, 2, 3}, {0, 1, 2}, {0, 1, 2}, {0, 1, 3}, {0, 1, 3}, {0, 1, 2}, {0, 1, 2},
      {0, 1, 2}, {1, 2, 3}, {1, 2, 3}, {0, 1, 2}, {0, 1, 2}, {0, 2, 3}, {0, 1, 2}]
  let stk : Fin 15 → ℕ := ![0, 3, 0, 0, 1, 1, 0, 0, 0, 3, 3, 0, 0, 2, 0]
  let pivCoeff : Fin 15 → ℕ × ℕ × ℕ × ℕ → ℕ → ℤ := fun j e tk ↦
    if h : j.1 < 14 then let t := pivTriple ⟨j.1, h⟩; dPi0TmulXCoeff t.1 t.2.1 t.2.2 e tk
    else dPi0TmulXCoeff 0 0 3 e tk + 2 * dPi0TmulXCoeff 1 2 3 e tk
  have hsp_card (i : Fin 15) : (sp i).card = 3 ∧ triv4Key (sp i) = stk i := by
    fin_cases i <;> exact ⟨by decide, by decide⟩
  have hcoeff_eq (i j : Fin 15) :
      polyCoeffExt (dp i) (sp i)
          (coboundaryOp (polySchoutenBracket ℝ 4) (targetPolyPoisson 0) (pivU j)) =
        (pivCoeff j (deg2Tuple (dp0 i) (dp1 i)) (stk i) : ℝ) := by
    have hs3 := (hsp_card i).1; have hstk := (hsp_card i).2
    dsimp only [pivU, pivCoeff, dp]; split_ifs with h
    · rw [polyCoeffExt_dPi0_tmulX _ _ _ (dp0 i) (dp1 i) (hpt ⟨j.1, h⟩) (sp i) hs3, hstk]
    · simp only [map_add, map_smul, tmulX]
      rw [polyCoeffExt_dPi0_tmulX 0 0 3 (dp0 i) (dp1 i) (by decide) (sp i) hs3,
        polyCoeffExt_dPi0_tmulX 1 2 3 (dp0 i) (dp1 i) (by decide) (sp i) hs3, hstk]
      push_cast; ring
  have h15_le : 15 ≤ Module.finrank ℝ (LinearMap.range f) :=
    finrank_range_le_of_pivots (fun j ↦ ⟨pivU j, hpiv_mem j⟩) dp sp
      (fun i ↦ by
        have hpd : ∀ k : Fin 15, pivCoeff k (deg2Tuple (dp0 k) (dp1 k)) (stk k) ≠ 0 := by decide
        rw [hcoeff_eq i i]; exact Int.cast_ne_zero.mpr (hpd i))
      (fun i j hij ↦ by
        have hpz : ∀ k l : Fin 15, k < l →
            pivCoeff l (deg2Tuple (dp0 k) (dp1 k)) (stk k) = 0 := by decide
        rw [hcoeff_eq i j, hpz i j hij, Int.cast_zero])
  have hdim_dom : Module.finrank ℝ (polyMultivectorDiffComplex ℝ 4 1 2) = 24 := by
    rw [polyMultivectorDiffComplex_apply, show (2 : ℤ) - 1 = ((1 : ℕ) : ℤ) by rfl,
      show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, polyMultivectorPieceInt_natCast,
      finrank_polyMultivectorPiece ℝ 4 1 2 (by decide)]; decide
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hdim_dom] at hrn; change Module.finrank ℝ (LinearMap.range f) = 15; omega

private lemma finrank_range_bot_codomain {R V W : Type*} [DivisionRing R] [AddCommGroup V]
    [Module R V] [AddCommGroup W] [Module R W] {q : Submodule R W} (hq : q = ⊥)
    (f : V →ₗ[R] q) : Module.finrank R (LinearMap.range f) = 0 := by
  have : Subsingleton q := by rw [hq]; infer_instance
  exact Module.finrank_zero_of_subsingleton

private lemma finrank_range_bot_domain {R V W : Type*} [DivisionRing R] [AddCommGroup V]
    [Module R V] [AddCommGroup W] [Module R W] {p : Submodule R V} (hp : p = ⊥)
    (f : p →ₗ[R] W) : Module.finrank R (LinearMap.range f) = 0 := by
  have : Subsingleton p := by rw [hp]; infer_instance
  have hf0 : f = 0 := LinearMap.ext fun x ↦ by
    rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]
  rw [hf0, LinearMap.range_zero, finrank_bot]

/-- Exact coboundary ranks `(3, 15, 10, 0)` of `d_{targetPolyPoisson 0}` on the four-dimensional
differential-difference `D = 1` slice `C^1_0 → C^2_1 → C^3_2 → C^4_3`. -/
theorem finrank_range_targetPolyPoisson_zero_pieces :
    Module.finrank ℝ (LinearMap.range (gradedPieceHom (polyMultivectorDiffComplex ℝ 4 1) 1
        (coboundaryOp (polySchoutenBracket ℝ 4) (targetPolyPoisson 0))
        (targetPolyPoisson_isCoboundaryOp 1 0).map_mem 1)) = 3 ∧
      Module.finrank ℝ (LinearMap.range (gradedPieceHom (polyMultivectorDiffComplex ℝ 4 1) 1
        (coboundaryOp (polySchoutenBracket ℝ 4) (targetPolyPoisson 0))
        (targetPolyPoisson_isCoboundaryOp 1 0).map_mem 2)) = 15 ∧
      Module.finrank ℝ (LinearMap.range (gradedPieceHom (polyMultivectorDiffComplex ℝ 4 1) 1
        (coboundaryOp (polySchoutenBracket ℝ 4) (targetPolyPoisson 0))
        (targetPolyPoisson_isCoboundaryOp 1 0).map_mem 3)) = 10 ∧
      Module.finrank ℝ (LinearMap.range (gradedPieceHom (polyMultivectorDiffComplex ℝ 4 1) 1
        (coboundaryOp (polySchoutenBracket ℝ 4) (targetPolyPoisson 0))
        (targetPolyPoisson_isCoboundaryOp 1 0).map_mem 4)) = 0 :=
  ⟨dPi0_piece_zero_rank, dPi0_piece_one_rank, dPi0_piece_two_rank, finrank_range_bot_codomain
    (q := polyMultivectorDiffComplex ℝ 4 1 (4 + 1))
    (by rw [polyMultivectorDiffComplex_apply]
        exact polyMultivectorPieceInt_eq_bot_of_gt ℝ 4 _ (by omega)) _⟩


end Papers.arxiv_2306_17409
