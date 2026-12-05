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

public import Papers.arxiv_2306_17409.PolynomialFourDimRanks

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Cohomology of the Four-Dimensional Target Polynomial Poisson Complex and de Rham Acyclicity

This module formalizes Section 4.1 (`lines 2387–2437`) of Kentaro Mikami, Tadayoshi Mizutani,
and Hajime Sato, *Poisson-like cohomologies associated with some Lie superalgebras*
(`arXiv:2306.17409v1`), under standard Lean axioms:

1. **Contragredient `GL_4(ℝ)` shear equivalence** (`targetShearEquiv C₇`): maps
   `targetPolyPoisson 0` to `targetPolyPoisson C₇` while preserving `C^m_k(ℝ⁴)` and
   `polySchoutenBracket`.
2. **Full left (`d_π`) and right (`δ_π`) tables for all `C₇ : ℝ`** (dimensions `(4, 24, 40, 20)`,
   ranks `(3, 15, 10, 0)`, Betti `(1, 6, 15, 10)`) and **polynomial de Rham acyclicity** on
   `0 → ℭ^0_3 → ℭ^1_2 → ℭ^2_1 → ℭ^3_0 → 0` (Betti `0`, ranks `(20, 20, 4, 0)`).

## Main declarations

- `Papers.arxiv_2306_17409.targetShearEquiv`, `targetShearEquiv_mapsTo`,
  `targetShearEquiv_schouten`, `targetShearEquiv_targetPolyPoisson_zero`.
- `Papers.arxiv_2306_17409.finrank_range_targetPolyPoisson_pieces`,
  `Papers.arxiv_2306_17409.targetPolyPoisson_left_table`,
  `Papers.arxiv_2306_17409.targetPolyPoisson_right_table`,
  `Papers.arxiv_2306_17409.polyDeRham_acyclic_totalSlice_three`.

## Source correspondence & errata

* `Poisson-like-va.tex` (`arXiv:2306.17409v1`):
  Section 4.1 (`lines 2387–2437`). Source discrepancies: None.
-/

public section

open scoped DirectSum TensorProduct ExteriorAlgebra

namespace Papers.arxiv_2306_17409

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### 1. Contragredient `GL_4(ℝ)` shear equivalence eliminating `C₇` -/

private noncomputable def shearPolyMap (c : ℝ) :
    MvPolynomial (Fin 4) ℝ →ₐ[ℝ] MvPolynomial (Fin 4) ℝ :=
  MvPolynomial.aeval fun i : Fin 4 ↦ match i with
    | 0 => MvPolynomial.X 0 + c • MvPolynomial.X 1 | _ => MvPolynomial.X i

@[simp]
private lemma shearPolyMap_X (c : ℝ) (i : Fin 4) :
    shearPolyMap c (MvPolynomial.X i) =
      match i with | 0 => MvPolynomial.X 0 + c • MvPolynomial.X 1 | _ => MvPolynomial.X i := by
  fin_cases i <;> simp [shearPolyMap]

private noncomputable def shearPolyEquiv (c : ℝ) :
    MvPolynomial (Fin 4) ℝ ≃ₐ[ℝ] MvPolynomial (Fin 4) ℝ :=
  have hcomp (t : ℝ) : (shearPolyMap t).comp (shearPolyMap (-t)) = AlgHom.id ℝ _ := by
    apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [add_assoc]
  AlgEquiv.ofAlgHom (shearPolyMap c) (shearPolyMap (-c)) (hcomp c)
    (by simpa [neg_neg] using hcomp (-c))

private lemma shearPolyMap_isHomogeneous (c : ℝ) {k : ℕ} {f : MvPolynomial (Fin 4) ℝ}
    (hf : f.IsHomogeneous k) : (shearPolyMap c f).IsHomogeneous k := by
  have h : (shearPolyMap c f).IsHomogeneous (1 * k) := by
    refine MvPolynomial.IsHomogeneous.aeval hf _ fun i ↦ ?_; fin_cases i
    · exact (MvPolynomial.isHomogeneous_X ℝ 0).add
        (by simpa [Algebra.smul_def] using (MvPolynomial.isHomogeneous_X ℝ 1).C_mul c)
    all_goals exact MvPolynomial.isHomogeneous_X ℝ _
  simpa [one_mul] using h

private lemma shearPolyMap_pderiv (c : ℝ) (f : MvPolynomial (Fin 4) ℝ) :
    (MvPolynomial.pderiv 0 (shearPolyMap c f) = shearPolyMap c (MvPolynomial.pderiv 0 f)) ∧
    (MvPolynomial.pderiv 1 (shearPolyMap c f) =
      shearPolyMap c (c • MvPolynomial.pderiv 0 f + MvPolynomial.pderiv 1 f)) ∧
    (MvPolynomial.pderiv 2 (shearPolyMap c f) = shearPolyMap c (MvPolynomial.pderiv 2 f)) ∧
    (MvPolynomial.pderiv 3 (shearPolyMap c f) = shearPolyMap c (MvPolynomial.pderiv 3 f)) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    refine ⟨by simp [hp.1, hq.1], ?_, by simp [hp.2.2.1, hq.2.2.1], by simp [hp.2.2.2, hq.2.2.2]⟩
    simp only [map_add, hp.2.1, hq.2.1, smul_add]; abel
  | mul_X p i hp =>
    have hC : shearPolyMap c (MvPolynomial.C c) = MvPolynomial.C c := by simp [shearPolyMap]
    rcases hp with ⟨hp0, hp1, hp2, hp3⟩
    fin_cases i <;> refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [shearPolyMap_X, Derivation.leibniz, hp0, hp1, hp2, hp3, MvPolynomial.pderiv_X,
        Algebra.smul_def, MvPolynomial.algebraMap_eq, hC] <;> ring

private def shearVectMap (c : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun v j := match j with | 0 => v 0 - c * v 1 | _ => v j
  map_add' _ _ := by ext j; fin_cases j <;> simp [mul_add]; ring
  map_smul' _ _ := by ext j; fin_cases j <;> simp [mul_sub, mul_left_comm]

private lemma shearVectMap_basis (c : ℝ) (i : Fin 4) :
    shearVectMap c (Pi.basisFun ℝ (Fin 4) i) = match i with
      | 1 => Pi.basisFun ℝ (Fin 4) 1 - c • Pi.basisFun ℝ (Fin 4) 0
      | _ => Pi.basisFun ℝ (Fin 4) i := by
  ext j; fin_cases i <;> fin_cases j <;> simp [shearVectMap, Pi.basisFun_apply]

private def shearExtEquiv (c : ℝ) :
    ExteriorAlgebra ℝ (Fin 4 → ℝ) ≃ₐ[ℝ] ExteriorAlgebra ℝ (Fin 4 → ℝ) :=
  let hcomp (t : ℝ) : (shearVectMap t).comp (shearVectMap (-t)) = LinearMap.id := by
    ext v j; fin_cases j <;> simp [shearVectMap]
  AlgEquiv.ofAlgHom (ExteriorAlgebra.map (shearVectMap c))
    (ExteriorAlgebra.map (shearVectMap (-c)))
    (ExteriorAlgebra.hom_ext <| LinearMap.ext fun v ↦ by
      simpa using congrArg (ExteriorAlgebra.ι ℝ) (LinearMap.congr_fun (hcomp c) v))
    (ExteriorAlgebra.hom_ext <| LinearMap.ext fun v ↦ by
      simpa [neg_neg] using congrArg (ExteriorAlgebra.ι ℝ) (LinearMap.congr_fun (hcomp (-c)) v))

private lemma ι_mem_extPow_one (v : Fin 4 → ℝ) : ExteriorAlgebra.ι ℝ v ∈ ⋀[ℝ]^1 (Fin 4 → ℝ) := by
  rw [_root_.ExteriorAlgebra.exteriorPower, pow_one]; exact LinearMap.mem_range_self _ v

private lemma shearExtEquiv_mem_exteriorPower (c : ℝ) {m : ℕ}
    {U : ExteriorAlgebra ℝ (Fin 4 → ℝ)} (hU : U ∈ ⋀[ℝ]^m (Fin 4 → ℝ)) :
    shearExtEquiv c U ∈ ⋀[ℝ]^m (Fin 4 → ℝ) := by
  rw [← _root_.exteriorPower.ιMulti_span_fixedDegree] at hU
  induction hU using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul _ _ _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
  | mem _ hx =>
    obtain ⟨v, rfl⟩ := hx; induction m with
    | zero => simp
    | succ m ih =>
      rw [ExteriorAlgebra.ιMulti_succ_apply, map_mul]
      simpa [shearExtEquiv, add_comm 1 m] using
        SetLike.mul_mem_graded (ι_mem_extPow_one (shearVectMap c (v 0))) (ih (Matrix.vecTail v))

/-- Contragredient `GL_4(ℝ)` shear algebra automorphism on `PolyMultivector ℝ 4`, acting by
`X₀ ↦ X₀ + c • X₁` on polynomials and `y₁ ↦ y₁ - c • y₀` on multivectors. -/
noncomputable def targetShearEquiv (c : ℝ) : PolyMultivector ℝ 4 ≃ₐ[ℝ] PolyMultivector ℝ 4 :=
  Algebra.TensorProduct.congr (shearPolyEquiv c) (shearExtEquiv c)

/-- Evaluation of `targetShearEquiv c` on a pure tensor `f ⊗ₜ U`. -/
@[simp, grind =]
theorem targetShearEquiv_tmul (c : ℝ) (f : MvPolynomial (Fin 4) ℝ)
    (U : ExteriorAlgebra ℝ (Fin 4 → ℝ)) :
    targetShearEquiv c (f ⊗ₜ[ℝ] U) =
      MvPolynomial.aeval (fun i : Fin 4 ↦
        match i with
        | 0 => MvPolynomial.X 0 + c • MvPolynomial.X 1
        | 1 => MvPolynomial.X 1 | 2 => MvPolynomial.X 2 | 3 => MvPolynomial.X 3) f ⊗ₜ[ℝ]
        ExteriorAlgebra.map
          { toFun := fun v j ↦ match j with
              | 0 => v 0 - c * v 1 | 1 => v 1 | 2 => v 2 | 3 => v 3
            map_add' := fun _ _ ↦ by ext j; fin_cases j <;> simp [mul_add]; ring
            map_smul' := fun _ _ ↦ by
              ext j; fin_cases j <;> simp [mul_sub, mul_left_comm] } U := by
  change shearPolyMap c f ⊗ₜ[ℝ] shearExtEquiv c U = _
  have h1 : (fun i : Fin 4 ↦ match i with
      | 0 => MvPolynomial.X (R := ℝ) 0 + c • MvPolynomial.X 1 | _ => MvPolynomial.X i) =
      fun i : Fin 4 ↦ match i with
        | 0 => MvPolynomial.X 0 + c • MvPolynomial.X 1
        | 1 => MvPolynomial.X 1 | 2 => MvPolynomial.X 2 | 3 => MvPolynomial.X 3 := by
    ext i; fin_cases i <;> rfl
  have h2 : shearVectMap c =
      { toFun := fun v j ↦ match j with
          | 0 => v 0 - c * v 1 | 1 => v 1 | 2 => v 2 | 3 => v 3
        map_add' := fun _ _ ↦ by ext j; fin_cases j <;> simp [mul_add]; ring
        map_smul' := fun _ _ ↦ by ext j; fin_cases j <;> simp [mul_sub, mul_left_comm] } := by
    ext v j; fin_cases j <;> rfl
  change shearPolyMap c f ⊗ₜ[ℝ] ExteriorAlgebra.map (shearVectMap c) U = _
  rw [shearPolyMap, h1, h2]

/-- `targetShearEquiv (-c)` is the inverse of `targetShearEquiv c`. -/
@[simp, grind =]
theorem targetShearEquiv_symm (c : ℝ) : (targetShearEquiv c).symm = targetShearEquiv (-c) := by
  ext x; induction x using TensorProduct.inductionOn with
  | add _ _ ha hb => simp [ha, hb]
  | tmul _ _ => rfl

/-- `targetShearEquiv c` maps every bi-graded piece `C^m_k(ℝ⁴)` into itself. -/
theorem targetShearEquiv_mapsTo (c : ℝ) (k m : ℕ) {U : PolyMultivector ℝ 4}
    (hU : U ∈ polyMultivectorPiece ℝ 4 k m) :
    targetShearEquiv c U ∈ polyMultivectorPiece ℝ 4 k m := by
  rw [polyMultivectorPiece_def] at hU; rcases hU with ⟨t, rfl⟩
  induction t using TensorProduct.inductionOn with
  | add _ _ hx hy => rw [map_add, map_add]; exact Submodule.add_mem _ hx hy
  | tmul f P =>
    change shearPolyMap c f.1 ⊗ₜ[ℝ] shearExtEquiv c P.1 ∈ polyMultivectorPiece ℝ 4 k m
    exact tmul_mem_polyMultivectorPiece (shearPolyMap_isHomogeneous c f.2)
      (shearExtEquiv_mem_exteriorPower c P.2)

/-- Integer-indexed invariance of `polyMultivectorPieceInt ℝ 4 k m` under `targetShearEquiv c`. -/
theorem targetShearEquiv_mem_pieceInt_iff (c : ℝ) (k m : ℤ) (U : PolyMultivector ℝ 4) :
    targetShearEquiv c U ∈ polyMultivectorPieceInt ℝ 4 k m ↔
      U ∈ polyMultivectorPieceInt ℝ 4 k m := by
  rcases lt_or_ge k 0 with hk | hk; · simp [hk]
  rcases lt_or_ge m 0 with hm | hm; · simp [hm]
  lift k to ℕ using hk; lift m to ℕ using hm; simp only [polyMultivectorPieceInt_natCast]
  refine ⟨fun h ↦ ?_, targetShearEquiv_mapsTo c k m⟩
  have h' := targetShearEquiv_mapsTo (-c) k m h
  rwa [← targetShearEquiv_symm, AlgEquiv.symm_apply_apply] at h'

/-- `targetShearEquiv c` preserves `polyMultivectorGrading ℝ 4 p`. -/
theorem targetShearEquiv_mem_grading (c : ℝ) {p : ℤ} {U : PolyMultivector ℝ 4}
    (hU : U ∈ polyMultivectorGrading ℝ 4 p) :
    targetShearEquiv c U ∈ polyMultivectorGrading ℝ 4 p := by
  rcases lt_or_ge p 0 with hp | hp
  · rw [polyMultivectorGrading_of_neg ℝ 4 hp, Submodule.mem_bot] at hU; simp [hU]
  lift p to ℕ using hp; rw [polyMultivectorGrading_def] at hU; rcases hU with ⟨t, rfl⟩
  induction t using TensorProduct.inductionOn with
  | add _ _ hx hy => rw [map_add, map_add]; exact Submodule.add_mem _ hx hy
  | tmul f P =>
    have hp : (P.1 : ExteriorAlgebra ℝ (Fin 4 → ℝ)) ∈ ⋀[ℝ]^p (Fin 4 → ℝ) := by
      rw [← TauCeti.ExteriorAlgebra.integerGrading_natCast]; exact P.2
    exact tmul_mem_polyMultivectorGrading (shearPolyMap c f)
      (shearExtEquiv_mem_exteriorPower c hp)

private lemma targetShearEquiv_schouten_one_ι (c : ℝ) (v : Fin 4 → ℝ) (W : PolyMultivector ℝ 4) :
    targetShearEquiv c (polySchoutenBracket ℝ 4 (1 ⊗ₜ[ℝ] ExteriorAlgebra.ι ℝ v) W) =
      polySchoutenBracket ℝ 4 (targetShearEquiv c (1 ⊗ₜ[ℝ] ExteriorAlgebra.ι ℝ v))
        (targetShearEquiv c W) := by
  have hG := polySchoutenBracket_isGerstenhaberAlgebra ℝ 4
  have h1v : targetShearEquiv c ((1 : MvPolynomial (Fin 4) ℝ) ⊗ₜ[ℝ] ExteriorAlgebra.ι ℝ v) =
      1 ⊗ₜ[ℝ] ExteriorAlgebra.ι ℝ (shearVectMap c v) := by
    change shearPolyMap c 1 ⊗ₜ[ℝ] shearExtEquiv c (ExteriorAlgebra.ι ℝ v) = _; simp [shearExtEquiv]
  have h_one (g : MvPolynomial (Fin 4) ℝ) :
      targetShearEquiv c (polySchoutenBracket ℝ 4 (1 ⊗ₜ[ℝ] ExteriorAlgebra.ι ℝ v) (g ⊗ₜ[ℝ] 1)) =
        polySchoutenBracket ℝ 4 (targetShearEquiv c (1 ⊗ₜ[ℝ] ExteriorAlgebra.ι ℝ v))
          (targetShearEquiv c (g ⊗ₜ[ℝ] 1)) := by
    have hg1 : targetShearEquiv c (g ⊗ₜ[ℝ] (1 : ExteriorAlgebra ℝ (Fin 4 → ℝ))) =
        shearPolyMap c g ⊗ₜ[ℝ] 1 := by change shearPolyMap c g ⊗ₜ[ℝ] shearExtEquiv c 1 = _; simp
    rw [polySchoutenBracket_one_tmul_ι_tmul_one, h1v, hg1, polySchoutenBracket_one_tmul_ι_tmul_one]
    change shearPolyMap c _ ⊗ₜ[ℝ] shearExtEquiv c 1 = _
    rw [map_one]; congr 1; have hd := shearPolyMap_pderiv c g
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    simp only [map_add, map_smul, Fin.isValue, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2, shearVectMap,
      LinearMap.coe_mk, AddHom.coe_mk, sub_smul, smul_add, smul_smul, mul_comm (v 1) c]; abel
  have hι : (1 : MvPolynomial (Fin 4) ℝ) ⊗ₜ[ℝ] ExteriorAlgebra.ι ℝ v ∈
      polyMultivectorGrading ℝ 4 1 := tmul_mem_polyMultivectorGrading 1 (ι_mem_extPow_one v)
  induction W using TensorProduct.inductionOn with
  | add _ _ hx hy => simp [hx, hy]
  | tmul g U =>
    have hsplit : g ⊗ₜ[ℝ] U = (g ⊗ₜ[ℝ] (1 : ExteriorAlgebra ℝ (Fin 4 → ℝ))) * (1 ⊗ₜ[ℝ] U) := by
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    have hg0 : g ⊗ₜ[ℝ] (1 : ExteriorAlgebra ℝ (Fin 4 → ℝ)) ∈ polyMultivectorGrading ℝ 4 0 :=
      tmul_mem_polyMultivectorGrading g (SetLike.one_mem_graded (fun i : ℕ ↦ ⋀[ℝ]^i (Fin 4 → ℝ)))
    have h1U : targetShearEquiv c ((1 : MvPolynomial (Fin 4) ℝ) ⊗ₜ[ℝ] U) =
        1 ⊗ₜ[ℝ] shearExtEquiv c U := by change shearPolyMap c 1 ⊗ₜ[ℝ] _ = _; simp
    rw [hsplit, map_mul (targetShearEquiv c) (g ⊗ₜ[ℝ] 1) (1 ⊗ₜ[ℝ] U), hG.leibniz_right _ hι hg0,
      hG.leibniz_right _ (targetShearEquiv_mem_grading c hι) (targetShearEquiv_mem_grading c hg0),
      polySchoutenBracket_one_tmul_one_tmul, h1v, h1U, polySchoutenBracket_one_tmul_one_tmul]
    simp only [mul_zero, smul_zero, add_zero, map_mul (targetShearEquiv c), h1U, ← h1v, h_one]

private lemma targetShearEquiv_schouten_one_tmul_left (c : ℝ)
    (P : ExteriorAlgebra ℝ (Fin 4 → ℝ)) (W : PolyMultivector ℝ 4) :
    targetShearEquiv c (polySchoutenBracket ℝ 4 (1 ⊗ₜ[ℝ] P) W) =
      polySchoutenBracket ℝ 4 (targetShearEquiv c (1 ⊗ₜ[ℝ] P)) (targetShearEquiv c W) := by
  have hG := polySchoutenBracket_isGerstenhaberAlgebra ℝ 4
  let b := (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra
  have hbasis (s : Finset (Fin 4)) :
      targetShearEquiv c (polySchoutenBracket ℝ 4 (1 ⊗ₜ[ℝ] b s) W) =
        polySchoutenBracket ℝ 4 (targetShearEquiv c (1 ⊗ₜ[ℝ] b s)) (targetShearEquiv c W) := by
    induction W using DirectSum.Decomposition.inductionOn (polyMultivectorGrading ℝ 4) with
    | zero => simp
    | add _ _ hx hy => simp [hx, hy]
    | @homogeneous q Z =>
      induction s using Finset.induction with
      | empty =>
        have h1 : (1 : MvPolynomial (Fin 4) ℝ) ⊗ₜ[ℝ] b ∅ = 1 := by
          simp [b, (Pi.basisFun ℝ (Fin 4)).exteriorAlgebra_eq_prod_map_sort,
            Algebra.TensorProduct.one_def]
        rw [h1, hG.bracket_one_left, map_zero, map_one, hG.bracket_one_left]
      | @insert a s has ihs =>
        have hmul := TauCeti.ExteriorAlgebra.ι_mul_basis (Pi.basisFun ℝ (Fin 4)) a s
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h has)] at hmul
        have hins : b (insert a s) = TauCeti.ExteriorAlgebra.basisEraseSign a (insert a s) •
            (ExteriorAlgebra.ι ℝ (Pi.basisFun ℝ (Fin 4) a) * b s) := by
          change (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra (insert a s) = _
          rw [hmul, smul_smul, Int.units_mul_self, one_smul]
        have hma : (1 : MvPolynomial (Fin 4) ℝ) ⊗ₜ[ℝ]
            ExteriorAlgebra.ι ℝ (Pi.basisFun ℝ (Fin 4) a) ∈ polyMultivectorGrading ℝ 4 1 :=
          tmul_mem_polyMultivectorGrading 1 (ι_mem_extPow_one _)
        have hms : (1 : MvPolynomial (Fin 4) ℝ) ⊗ₜ[ℝ] b s ∈ polyMultivectorGrading ℝ 4 s.card := by
          refine tmul_mem_polyMultivectorGrading 1 ?_
          rw [ExteriorAlgebra.basis_eq_coe_basis (Pi.basisFun ℝ (Fin 4)) ⟨s, rfl⟩]
          exact Subtype.prop _
        have hsp : (1 : MvPolynomial (Fin 4) ℝ) ⊗ₜ[ℝ]
            (ExteriorAlgebra.ι ℝ (Pi.basisFun ℝ (Fin 4) a) * b s) =
            (1 ⊗ₜ[ℝ] ExteriorAlgebra.ι ℝ (Pi.basisFun ℝ (Fin 4) a)) * (1 ⊗ₜ[ℝ] b s) := by
          simp [Algebra.TensorProduct.tmul_mul_tmul]
        have hprod : targetShearEquiv c (polySchoutenBracket ℝ 4 ((1 : MvPolynomial (Fin 4) ℝ) ⊗ₜ[ℝ]
              (ExteriorAlgebra.ι ℝ (Pi.basisFun ℝ (Fin 4) a) * b s)) Z.1) =
            polySchoutenBracket ℝ 4 (targetShearEquiv c ((1 : MvPolynomial (Fin 4) ℝ) ⊗ₜ[ℝ]
              (ExteriorAlgebra.ι ℝ (Pi.basisFun ℝ (Fin 4) a) * b s)))
              (targetShearEquiv c Z.1) := by
          rw [hsp, hG.leibniz_left Z.2 hma hms, map_mul,
            hG.leibniz_left (targetShearEquiv_mem_grading c Z.2)
              (targetShearEquiv_mem_grading c hma) (targetShearEquiv_mem_grading c hms)]
          simp only [map_add, map_mul, map_zsmul_unit, targetShearEquiv_schouten_one_ι, ihs]
        rcases Int.units_eq_one_or (TauCeti.ExteriorAlgebra.basisEraseSign a (insert a s)) with
          hsign | hsign
        · rw [hins, hsign, one_smul, hprod]
        · rw [hins, hsign, Units.neg_smul, one_smul, TensorProduct.tmul_neg, map_neg,
            LinearMap.neg_apply, map_neg, map_neg, hprod, map_neg, LinearMap.neg_apply]
  rw [show P = ∑ s : Finset (Fin 4), b.repr P s • b s by simp]
  simp only [TensorProduct.tmul_sum, TensorProduct.tmul_smul, map_sum, map_smul,
    LinearMap.sum_apply, LinearMap.smul_apply]
  exact Finset.sum_congr rfl fun s _ ↦ congrArg (_ • ·) (hbasis s)

/-- `targetShearEquiv c` is a Gerstenhaber / Schouten bracket automorphism of
`PolyMultivector ℝ 4`: `Φ_c [U, V]_S = [Φ_c U, Φ_c V]_S`. -/
theorem targetShearEquiv_schouten (c : ℝ) (U V : PolyMultivector ℝ 4) :
    targetShearEquiv c (polySchoutenBracket ℝ 4 U V) =
      polySchoutenBracket ℝ 4 (targetShearEquiv c U) (targetShearEquiv c V) := by
  have hG := polySchoutenBracket_isGerstenhaberAlgebra ℝ 4
  have h1 := SetLike.one_mem_graded (fun i : ℕ ↦ ⋀[ℝ]^i (Fin 4 → ℝ))
  have htmul1 (f : MvPolynomial (Fin 4) ℝ) (W : PolyMultivector ℝ 4) :
      targetShearEquiv c (polySchoutenBracket ℝ 4 (f ⊗ₜ[ℝ] 1) W) =
        polySchoutenBracket ℝ 4 (targetShearEquiv c (f ⊗ₜ[ℝ] 1)) (targetShearEquiv c W) := by
    have hf0 := tmul_mem_polyMultivectorGrading f h1
    induction W using TensorProduct.inductionOn with
    | add _ _ ha hb => simp [ha, hb]
    | tmul g u =>
      have hsplit : g ⊗ₜ[ℝ] u = (g ⊗ₜ[ℝ] (1 : ExteriorAlgebra ℝ (Fin 4 → ℝ))) * (1 ⊗ₜ[ℝ] u) := by
        simp [Algebra.TensorProduct.tmul_mul_tmul]
      have hg0 := tmul_mem_polyMultivectorGrading g h1
      rw [hsplit, map_mul (targetShearEquiv c) (g ⊗ₜ[ℝ] 1) (1 ⊗ₜ[ℝ] u), hG.leibniz_right _ hf0 hg0,
        hG.leibniz_right _ (targetShearEquiv_mem_grading c hf0)
          (targetShearEquiv_mem_grading c hg0), polySchoutenBracket_tmul_one_tmul_one]
      have hfg : polySchoutenBracket ℝ 4
          (targetShearEquiv c (f ⊗ₜ[ℝ] (1 : ExteriorAlgebra ℝ (Fin 4 → ℝ))))
          (targetShearEquiv c (g ⊗ₜ[ℝ] (1 : ExteriorAlgebra ℝ (Fin 4 → ℝ)))) = 0 := by
        change polySchoutenBracket ℝ 4 (shearPolyMap c f ⊗ₜ[ℝ] shearExtEquiv c 1)
          (shearPolyMap c g ⊗ₜ[ℝ] shearExtEquiv c 1) = 0
        simp [polySchoutenBracket_tmul_one_tmul_one]
      have hcomm : targetShearEquiv c (polySchoutenBracket ℝ 4 (f ⊗ₜ[ℝ] 1) (1 ⊗ₜ[ℝ] u)) =
          polySchoutenBracket ℝ 4 (targetShearEquiv c (f ⊗ₜ[ℝ] 1))
            (targetShearEquiv c (1 ⊗ₜ[ℝ] u)) := by
        induction u using DirectSum.Decomposition.inductionOn
            (fun i : ℕ ↦ ⋀[ℝ]^i (Fin 4 → ℝ)) with
        | zero => simp
        | add _ _ hx hy => simp [TensorProduct.tmul_add, hx, hy]
        | @homogeneous q u =>
          have hu' := tmul_mem_polyMultivectorGrading (1 : MvPolynomial (Fin 4) ℝ) u.2
          rw [hG.skew hu' hf0, hG.skew (targetShearEquiv_mem_grading c hu')
            (targetShearEquiv_mem_grading c hf0), map_neg, map_zsmul_unit,
            targetShearEquiv_schouten_one_tmul_left]
      simp only [hfg, zero_mul, zero_add, hcomm, map_zsmul_unit, map_mul]
  induction V using DirectSum.Decomposition.inductionOn (polyMultivectorGrading ℝ 4) with
  | zero => simp
  | add _ _ hx hy => simp [hx, hy]
  | @homogeneous q V =>
    induction U using TensorProduct.inductionOn with
    | add _ _ hx hy => simp [hx, hy]
    | tmul f u =>
      induction u using DirectSum.Decomposition.inductionOn
          (fun i : ℕ ↦ ⋀[ℝ]^i (Fin 4 → ℝ)) with
      | zero => simp
      | add _ _ ha hb => simp [TensorProduct.tmul_add, ha, hb]
      | @homogeneous p u =>
        have hsplit : f ⊗ₜ[ℝ] u.1 =
            (f ⊗ₜ[ℝ] (1 : ExteriorAlgebra ℝ (Fin 4 → ℝ))) * (1 ⊗ₜ[ℝ] u.1) := by
          simp [Algebra.TensorProduct.tmul_mul_tmul]
        have hf0 := tmul_mem_polyMultivectorGrading f h1
        have hu' := tmul_mem_polyMultivectorGrading (1 : MvPolynomial (Fin 4) ℝ) u.2
        rw [hsplit, map_mul (targetShearEquiv c) (f ⊗ₜ[ℝ] 1) (1 ⊗ₜ[ℝ] u.1),
          hG.leibniz_left V.2 hf0 hu',
          hG.leibniz_left (targetShearEquiv_mem_grading c V.2)
            (targetShearEquiv_mem_grading c hf0) (targetShearEquiv_mem_grading c hu')]
        simp only [map_add, map_mul, map_zsmul_unit, htmul1,
          targetShearEquiv_schouten_one_tmul_left]

/-- `targetShearEquiv c` maps `targetPolyPoisson 0` to `targetPolyPoisson c`. -/
theorem targetShearEquiv_targetPolyPoisson_zero (c : ℝ) :
    targetShearEquiv c (targetPolyPoisson 0) = targetPolyPoisson c := by
  rw [targetPolyPoisson_def, targetPolyPoisson_def]
  simp only [zero_smul, add_zero, TensorProduct.zero_tmul, sub_zero]
  have he (i : Fin 4) : shearExtEquiv c (ExteriorAlgebra.ι ℝ (Pi.basisFun ℝ (Fin 4) i)) =
      ExteriorAlgebra.ι ℝ (shearVectMap c (Pi.basisFun ℝ (Fin 4) i)) := by simp [shearExtEquiv]
  have hp01 : shearExtEquiv c ((Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra {0, 1}) =
      (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra {0, 1} := by
    rw [TauCeti.ExteriorAlgebra.basis_pair _ (by decide : (0 : Fin 4) < 1), map_mul, he 0, he 1,
      shearVectMap_basis, shearVectMap_basis]
    change ExteriorAlgebra.ι ℝ (Pi.basisFun ℝ (Fin 4) 0) * ExteriorAlgebra.ι ℝ
      (Pi.basisFun ℝ (Fin 4) 1 - c • Pi.basisFun ℝ (Fin 4) 0) = _
    rw [map_sub, map_smul, mul_sub, mul_smul_comm, ExteriorAlgebra.ι_sq_zero, smul_zero, sub_zero]
  have hp12 : shearExtEquiv c ((Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra {1, 2}) =
      (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra {1, 2} -
        c • (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra {0, 2} := by
    rw [TauCeti.ExteriorAlgebra.basis_pair _ (by decide : (1 : Fin 4) < 2), map_mul, he 1, he 2,
      shearVectMap_basis, shearVectMap_basis]
    change ExteriorAlgebra.ι ℝ (Pi.basisFun ℝ (Fin 4) 1 - c • Pi.basisFun ℝ (Fin 4) 0) *
      ExteriorAlgebra.ι ℝ (Pi.basisFun ℝ (Fin 4) 2) = _
    rw [map_sub, map_smul, sub_mul, smul_mul_assoc,
      ← TauCeti.ExteriorAlgebra.basis_pair _ (by decide : (1 : Fin 4) < 2),
      ← TauCeti.ExteriorAlgebra.basis_pair _ (by decide : (0 : Fin 4) < 2)]
  have hp23 : shearExtEquiv c ((Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra {2, 3}) =
      (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra {2, 3} := by
    rw [TauCeti.ExteriorAlgebra.basis_pair _ (by decide : (2 : Fin 4) < 3), map_mul, he 2, he 3,
      shearVectMap_basis, shearVectMap_basis]; rfl
  have htmul (f : MvPolynomial (Fin 4) ℝ) (U : ExteriorAlgebra ℝ (Fin 4 → ℝ)) :
      targetShearEquiv c (f ⊗ₜ[ℝ] U) = shearPolyMap c f ⊗ₜ[ℝ] shearExtEquiv c U := rfl
  simp only [map_sub, map_add, htmul, map_mul, map_pow, shearPolyMap_X, hp01, hp12, hp23,
    TensorProduct.tmul_sub, TensorProduct.tmul_smul, TensorProduct.smul_tmul']; abel

/-- Intertwining identity `Φ_c (d_{π₀} U) = d_{π_c} (Φ_c U)` for all `c : ℝ` and
`U : PolyMultivector ℝ 4`. -/
theorem targetShearEquiv_coboundary_targetPolyPoisson_zero (c : ℝ) (U : PolyMultivector ℝ 4) :
    targetShearEquiv c (coboundaryOp (polySchoutenBracket ℝ 4) (targetPolyPoisson 0) U) =
      coboundaryOp (polySchoutenBracket ℝ 4) (targetPolyPoisson c) (targetShearEquiv c U) := by
  rw [coboundaryOp_apply, coboundaryOp_apply, targetShearEquiv_schouten,
    targetShearEquiv_targetPolyPoisson_zero]

/-! ### 2. Full `d_π` & `δ_π` tables for all `C₇ : ℝ` and polynomial de Rham acyclicity -/

private instance instIsAddTorsionFreePolyMultivectorReal :
    IsAddTorsionFree (PolyMultivector ℝ 4) where
  eq_of_nsmul_eq_nsmul_of_addCommute {n} hn {x y} _ hxy :=
    sub_eq_zero.mp (by
      have hsub : (n : ℝ) • (x - y) = 0 := by rw [Nat.cast_smul_eq_nsmul, smul_sub, hxy, sub_self]
      have hinv := congrArg ((n : ℝ)⁻¹ • ·) hsub
      rw [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn), one_smul, smul_zero] at hinv
      exact hinv)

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

private lemma finrank_range_equiv_eq {R V W V' W' : Type*} [DivisionRing R] [AddCommGroup V]
    [Module R V] [AddCommGroup W] [Module R W] [AddCommGroup V'] [Module R V']
    [AddCommGroup W'] [Module R W'] (e₁ : V ≃ₗ[R] V') (e₂ : W ≃ₗ[R] W')
    (f : V →ₗ[R] W) (g : V' →ₗ[R] W') (hcomm : e₂.toLinearMap ∘ₗ f = g ∘ₗ e₁.toLinearMap) :
    Module.finrank R (LinearMap.range g) = Module.finrank R (LinearMap.range f) := by
  have hrg : LinearMap.range g = (LinearMap.range f).map e₂.toLinearMap := by
    have h1 : LinearMap.range (g ∘ₗ e₁.toLinearMap) = LinearMap.range g :=
      LinearMap.range_comp_of_range_eq_top g (LinearEquiv.range e₁)
    rw [← h1, ← hcomm, LinearMap.range_comp]
  rw [hrg]; exact (Submodule.equivMapOfInjective
    e₂.toLinearMap e₂.injective (LinearMap.range f)).symm.finrank_eq

private lemma finrank_range_gradedPiece_eq {R V : Type*} [Field R] [AddCommGroup V]
    [Module R V] (ℒ : ℤ → Submodule R V) (p : ℤ) (Φ : V →ₗ[R] V)
    (hmem : ∀ ⦃i : ℤ⦄ ⦃x : V⦄, x ∈ ℒ i → Φ x ∈ ℒ (i + p)) (i : ℤ)
    {A B : Submodule R V} (hA : ℒ i = A) (hB : ℒ (i + p) = B) (g : A →ₗ[R] B)
    (hg : ∀ x : A, (g x : V) = Φ x.1) :
    Module.finrank R (LinearMap.range g) =
      Module.finrank R (LinearMap.range (gradedPieceHom ℒ p Φ hmem i)) :=
  (finrank_range_equiv_eq (LinearEquiv.ofEq A (ℒ i) hA.symm)
    (LinearEquiv.ofEq B (ℒ (i + p)) hB.symm) g (gradedPieceHom ℒ p Φ hmem i)
    (LinearMap.ext fun x ↦ Subtype.ext (by
      change (g x : V) = ((gradedPieceHom ℒ p Φ hmem i) (LinearEquiv.ofEq A (ℒ i) hA.symm x)).1
      rw [coe_gradedPieceHom_apply]; exact hg x))).symm

private lemma targetPolyPoisson_range_rank_eq (C₇ : ℝ) (m : ℤ) :
    Module.finrank ℝ (LinearMap.range (gradedPieceHom (polyMultivectorDiffComplex ℝ 4 1) 1
        (coboundaryOp (polySchoutenBracket ℝ 4) (targetPolyPoisson C₇))
        (targetPolyPoisson_isCoboundaryOp 1 C₇).map_mem m)) =
      Module.finrank ℝ (LinearMap.range (gradedPieceHom (polyMultivectorDiffComplex ℝ 4 1) 1
        (coboundaryOp (polySchoutenBracket ℝ 4) (targetPolyPoisson 0))
        (targetPolyPoisson_isCoboundaryOp 1 0).map_mem m)) := by
  let e := targetShearEquiv C₇
  let mkEq (j : ℤ) :
      polyMultivectorDiffComplex ℝ 4 1 j ≃ₗ[ℝ] polyMultivectorDiffComplex ℝ 4 1 j :=
    { toFun := fun x ↦ ⟨e x.1, by
        have hx : x.1 ∈ polyMultivectorPieceInt ℝ 4 (j - 1) j :=
          (LinearEquiv.ofEq _ _ (polyMultivectorDiffComplex_apply ℝ 4 1 j) x).2
        exact (LinearEquiv.ofEq _ _ (polyMultivectorDiffComplex_apply ℝ 4 1 j).symm
          ⟨_, (targetShearEquiv_mem_pieceInt_iff C₇ (j - 1) j x.1).mpr hx⟩).2⟩
      invFun := fun y ↦ ⟨e.symm y.1, by
        have hy : y.1 ∈ polyMultivectorPieceInt ℝ 4 (j - 1) j :=
          (LinearEquiv.ofEq _ _ (polyMultivectorDiffComplex_apply ℝ 4 1 j) y).2
        have hy' : e.symm y.1 ∈ polyMultivectorPieceInt ℝ 4 (j - 1) j := by
          rw [show e.symm y.1 = targetShearEquiv (-C₇) y.1 by rw [targetShearEquiv_symm]]
          exact (targetShearEquiv_mem_pieceInt_iff (-C₇) (j - 1) j y.1).mpr hy
        exact (LinearEquiv.ofEq _ _ (polyMultivectorDiffComplex_apply ℝ 4 1 j).symm ⟨_, hy'⟩).2⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      map_add' := fun x y ↦ Subtype.ext (e.map_add x.1 y.1)
      map_smul' := fun r x ↦ Subtype.ext (e.toLinearEquiv.map_smul r x.1) }
  exact finrank_range_equiv_eq (mkEq m) (mkEq (m + 1)) _ _ (LinearMap.ext fun x ↦ Subtype.ext (by
    change e ((gradedPieceHom _ 1 _ _ m) x).1 = ((gradedPieceHom _ 1 _ _ m) (mkEq m x)).1
    rw [coe_gradedPieceHom_apply, coe_gradedPieceHom_apply]
    exact targetShearEquiv_coboundary_targetPolyPoisson_zero C₇ x.1))

/-- Exact coboundary ranks `(3, 15, 10, 0)` of `d_{targetPolyPoisson C₇}` across all `C₇ : ℝ`. -/
theorem finrank_range_targetPolyPoisson_pieces (C₇ : ℝ) :
    Module.finrank ℝ (LinearMap.range (gradedPieceHom (polyMultivectorDiffComplex ℝ 4 1) 1
        (coboundaryOp (polySchoutenBracket ℝ 4) (targetPolyPoisson C₇))
        (targetPolyPoisson_isCoboundaryOp 1 C₇).map_mem 1)) = 3 ∧
      Module.finrank ℝ (LinearMap.range (gradedPieceHom (polyMultivectorDiffComplex ℝ 4 1) 1
        (coboundaryOp (polySchoutenBracket ℝ 4) (targetPolyPoisson C₇))
        (targetPolyPoisson_isCoboundaryOp 1 C₇).map_mem 2)) = 15 ∧
      Module.finrank ℝ (LinearMap.range (gradedPieceHom (polyMultivectorDiffComplex ℝ 4 1) 1
        (coboundaryOp (polySchoutenBracket ℝ 4) (targetPolyPoisson C₇))
        (targetPolyPoisson_isCoboundaryOp 1 C₇).map_mem 3)) = 10 ∧
      Module.finrank ℝ (LinearMap.range (gradedPieceHom (polyMultivectorDiffComplex ℝ 4 1) 1
        (coboundaryOp (polySchoutenBracket ℝ 4) (targetPolyPoisson C₇))
        (targetPolyPoisson_isCoboundaryOp 1 C₇).map_mem 4)) = 0 := by
  have hz := finrank_range_targetPolyPoisson_zero_pieces
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [targetPolyPoisson_range_rank_eq C₇]
  exacts [hz.1, hz.2.1, hz.2.2.1, hz.2.2.2]

private lemma finrank_diffComplex4 (k m : ℕ) (i : ℤ) (hi : i = m) (hkm : i - 1 = k) :
    polyMultivectorDiffComplex ℝ 4 1 i = polyMultivectorPiece ℝ 4 k m := by
  subst hi; rw [polyMultivectorDiffComplex_apply, hkm, polyMultivectorPieceInt_natCast]

private lemma finrank_polyPiece4 (k m : ℕ) :
    Module.finrank ℝ (polyMultivectorPiece ℝ 4 k m) = Nat.choose 4 m * Nat.choose (k + 3) 3 := by
  simpa [add_comm 3 k] using finrank_polyMultivectorPiece ℝ 4 k m (by decide)

private lemma finrank_diffForm4 (q k : ℕ) :
    Module.finrank ℝ (polyDiffFormPiece ℝ 4 q k) = Nat.choose 4 q * Nat.choose (k + 3) 3 := by
  simpa [add_comm 3 k] using finrank_polyDiffFormPiece ℝ 4 q k (by decide)

/-- Complete left Poisson-like cohomology table on `C^1_0 → C^2_1 → C^3_2 → C^4_3` for
`targetPolyPoisson C₇` across all `C₇ : ℝ`: dimensions `(4, 24, 40, 20)`, coboundary ranks
`(3, 15, 10, 0)`, and `GeneralizedPoissonCohomology` Betti numbers `(1, 6, 15, 10)`. -/
theorem targetPolyPoisson_left_table (C₇ : ℝ) :
    (Module.finrank ℝ (polyMultivectorPiece ℝ 4 0 1) = 4 ∧
        Module.finrank ℝ (polyMultivectorPiece ℝ 4 1 2) = 24 ∧
        Module.finrank ℝ (polyMultivectorPiece ℝ 4 2 3) = 40 ∧
        Module.finrank ℝ (polyMultivectorPiece ℝ 4 3 4) = 20) ∧
      (Module.finrank ℝ (LinearMap.range (polyPoissonPieceMap ℝ 4 0 1
          (targetPolyPoisson_mem C₇))) = 3 ∧
        Module.finrank ℝ (LinearMap.range (polyPoissonPieceMap ℝ 4 1 2
          (targetPolyPoisson_mem C₇))) = 15 ∧
        Module.finrank ℝ (LinearMap.range (polyPoissonPieceMap ℝ 4 2 3
          (targetPolyPoisson_mem C₇))) = 10 ∧
        Module.finrank ℝ (LinearMap.range (polyPoissonPieceMap ℝ 4 3 4
          (targetPolyPoisson_mem C₇))) = 0) ∧
      (Module.finrank ℝ (GeneralizedPoissonCohomology (polyMultivectorDiffComplex ℝ 4 1) 1
          (coboundaryOp (polySchoutenBracket ℝ 4) (targetPolyPoisson C₇))
          (targetPolyPoisson_isCoboundaryOp 1 C₇) 1) = 1 ∧
        Module.finrank ℝ (GeneralizedPoissonCohomology (polyMultivectorDiffComplex ℝ 4 1) 1
          (coboundaryOp (polySchoutenBracket ℝ 4) (targetPolyPoisson C₇))
          (targetPolyPoisson_isCoboundaryOp 1 C₇) 2) = 6 ∧
        Module.finrank ℝ (GeneralizedPoissonCohomology (polyMultivectorDiffComplex ℝ 4 1) 1
          (coboundaryOp (polySchoutenBracket ℝ 4) (targetPolyPoisson C₇))
          (targetPolyPoisson_isCoboundaryOp 1 C₇) 3) = 15 ∧
        Module.finrank ℝ (GeneralizedPoissonCohomology (polyMultivectorDiffComplex ℝ 4 1) 1
          (coboundaryOp (polySchoutenBracket ℝ 4) (targetPolyPoisson C₇))
          (targetPolyPoisson_isCoboundaryOp 1 C₇) 4) = 10) := by
  have hr := finrank_range_targetPolyPoisson_pieces C₇
  have hOp := targetPolyPoisson_isCoboundaryOp 1 C₇
  have hdim_eq (k m : ℕ) (i : ℤ) (hi : i = m) (hkm : i - 1 = k) :
      Module.finrank ℝ (polyMultivectorDiffComplex ℝ 4 1 i) =
        Module.finrank ℝ (polyMultivectorPiece ℝ 4 k m) :=
    (LinearEquiv.ofEq _ _ (finrank_diffComplex4 k m i hi hkm)).finrank_eq
  have hd0 : Module.finrank ℝ (polyMultivectorPiece ℝ 4 0 1) = 4 := by
    rw [finrank_polyPiece4 0 1]; decide
  have hd1 : Module.finrank ℝ (polyMultivectorPiece ℝ 4 1 2) = 24 := by
    rw [finrank_polyPiece4 1 2]; decide
  have hd2 : Module.finrank ℝ (polyMultivectorPiece ℝ 4 2 3) = 40 := by
    rw [finrank_polyPiece4 2 3]; decide
  have hd3 : Module.finrank ℝ (polyMultivectorPiece ℝ 4 3 4) = 20 := by
    rw [finrank_polyPiece4 3 4]; decide
  have hpiece_rk (k m : ℕ) (hkm : (m : ℤ) - (k : ℤ) = 1) :
      Module.finrank ℝ (LinearMap.range
        (polyPoissonPieceMap ℝ 4 k m (targetPolyPoisson_mem C₇))) =
      Module.finrank ℝ (LinearMap.range (gradedPieceHom (polyMultivectorDiffComplex ℝ 4 1) 1
        (coboundaryOp (polySchoutenBracket ℝ 4) (targetPolyPoisson C₇)) hOp.map_mem m)) :=
    finrank_range_gradedPiece_eq (polyMultivectorDiffComplex ℝ 4 1) 1 _
      hOp.map_mem m (finrank_diffComplex4 k m m rfl (by omega))
      (finrank_diffComplex4 (k + 1) (m + 1) ((m : ℤ) + 1) (by omega) (by omega))
      (polyPoissonPieceMap ℝ 4 k m (targetPolyPoisson_mem C₇))
      (fun x ↦ coe_polyPoissonPieceMap_apply ℝ 4 k m _ x)
  have hrk0 : Module.finrank ℝ (LinearMap.range (gradedPieceHom (polyMultivectorDiffComplex ℝ 4 1)
      1 (coboundaryOp (polySchoutenBracket ℝ 4) (targetPolyPoisson C₇))
      hOp.map_mem (1 - 1))) = 0 :=
    finrank_range_bot_domain (p := polyMultivectorDiffComplex ℝ 4 1 (1 - 1))
      (by rw [polyMultivectorDiffComplex_apply]
          exact polyMultivectorPieceInt_eq_bot_of_neg_left ℝ 4 0 (by omega)) _
  have hb1 := finrank_generalizedPoissonCohomology_add_ranges hOp 1
  have hb2 := finrank_generalizedPoissonCohomology_add_ranges hOp 2
  have hb3 := finrank_generalizedPoissonCohomology_add_ranges hOp 3
  have hb4 := finrank_generalizedPoissonCohomology_add_ranges hOp 4
  refine ⟨⟨hd0, hd1, hd2, hd3⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · simpa using (hpiece_rk 0 1 (by omega)).trans hr.1
  · simpa using (hpiece_rk 1 2 (by omega)).trans hr.2.1
  · simpa using (hpiece_rk 2 3 (by omega)).trans hr.2.2.1
  · exact finrank_range_bot_codomain (polyMultivectorPiece_eq_bot_of_gt ℝ 4 4 (by decide)) _
  · rw [hdim_eq 0 1 1 rfl rfl, hd0] at hb1; change _ + _ + _ = _ at hb1
    rw [hr.1, hrk0] at hb1; omega
  · rw [hdim_eq 1 2 2 rfl rfl, hd1] at hb2; change _ + _ + _ = _ at hb2
    rw [hr.2.1, show (2 : ℤ) - 1 = 1 by rfl, hr.1] at hb2; omega
  · rw [hdim_eq 2 3 3 rfl rfl, hd2] at hb3; change _ + _ + _ = _ at hb3
    rw [hr.2.2.1, show (3 : ℤ) - 1 = 2 by rfl, hr.2.1] at hb3; omega
  · rw [hdim_eq 3 4 4 rfl rfl, hd3] at hb4; change _ + _ + _ = _ at hb4
    rw [hr.2.2.2, show (4 : ℤ) - 1 = 3 by rfl, hr.2.2.1] at hb4; omega

/-- Complete dual volume-form table on `ℭ^3_0 → ℭ^2_1 → ℭ^1_2 → ℭ^0_3` for
`δ_{targetPolyPoisson C₇}` across all `C₇ : ℝ`: dimensions `(4, 24, 40, 20)`, dual ranks
`(3, 15, 10, 0)`, and `GeneralizedPoissonCohomology` Betti numbers `(1, 6, 15, 10)`. -/
theorem targetPolyPoisson_right_table (C₇ : ℝ) :
    (Module.finrank ℝ (polyDiffFormPiece ℝ 4 3 0) = 4 ∧
        Module.finrank ℝ (polyDiffFormPiece ℝ 4 2 1) = 24 ∧
        Module.finrank ℝ (polyDiffFormPiece ℝ 4 1 2) = 40 ∧
        Module.finrank ℝ (polyDiffFormPiece ℝ 4 0 3) = 20) ∧
      (Module.finrank ℝ (LinearMap.range (polyDualChainPieceMap ℝ 4 0 1 (by decide)
          (targetPolyPoisson_mem C₇))) = 3 ∧
        Module.finrank ℝ (LinearMap.range (polyDualChainPieceMap ℝ 4 1 2 (by decide)
          (targetPolyPoisson_mem C₇))) = 15 ∧
        Module.finrank ℝ (LinearMap.range (polyDualChainPieceMap ℝ 4 2 3 (by decide)
          (targetPolyPoisson_mem C₇))) = 10 ∧
        Module.finrank ℝ (LinearMap.range ((polyDualOp ℝ 4 (targetPolyPoisson C₇)).comp
          (polyDiffFormPiece ℝ 4 0 3).subtype)) = 0) ∧
      (Module.finrank ℝ (GeneralizedPoissonCohomology (polyDiffFormTotalComplex ℝ 4 3) (-1)
          (polyDualOp ℝ 4 (targetPolyPoisson C₇))
          (targetPolyPoisson_dual_isCoboundaryOp 3 C₇) 3) = 1 ∧
        Module.finrank ℝ (GeneralizedPoissonCohomology (polyDiffFormTotalComplex ℝ 4 3) (-1)
          (polyDualOp ℝ 4 (targetPolyPoisson C₇))
          (targetPolyPoisson_dual_isCoboundaryOp 3 C₇) 2) = 6 ∧
        Module.finrank ℝ (GeneralizedPoissonCohomology (polyDiffFormTotalComplex ℝ 4 3) (-1)
          (polyDualOp ℝ 4 (targetPolyPoisson C₇))
          (targetPolyPoisson_dual_isCoboundaryOp 3 C₇) 1) = 15 ∧
        Module.finrank ℝ (GeneralizedPoissonCohomology (polyDiffFormTotalComplex ℝ 4 3) (-1)
          (polyDualOp ℝ 4 (targetPolyPoisson C₇))
          (targetPolyPoisson_dual_isCoboundaryOp 3 C₇) 0) = 10) := by
  have hl := targetPolyPoisson_left_table C₇
  have hdual_rk (k m : ℕ) (hm : m + 1 ≤ 4) :
      Module.finrank ℝ (LinearMap.range
        (polyDualChainPieceMap ℝ 4 k m hm (targetPolyPoisson_mem C₇))) =
      Module.finrank ℝ (LinearMap.range
        (polyPoissonPieceMap ℝ 4 k m (targetPolyPoisson_mem C₇))) :=
    finrank_range_equiv_eq (polyVolPieceEquiv ℝ 4 k m (by omega))
      (polyVolPieceEquiv ℝ 4 (k + 1) (m + 1) hm)
      (polyPoissonPieceMap ℝ 4 k m (targetPolyPoisson_mem C₇))
      (polyDualChainPieceMap ℝ 4 k m hm (targetPolyPoisson_mem C₇))
      (polyVolPieceEquiv_comp_polyPoissonPieceMap ℝ 4 k m hm (targetPolyPoisson_mem C₇))
  have hbetti (m : ℤ) :
      Module.finrank ℝ (GeneralizedPoissonCohomology (polyDiffFormTotalComplex ℝ 4 3) (-1)
          (polyDualOp ℝ 4 (targetPolyPoisson C₇))
          (targetPolyPoisson_dual_isCoboundaryOp 3 C₇) (4 - m)) =
      Module.finrank ℝ (GeneralizedPoissonCohomology (polyMultivectorDiffComplex ℝ 4 1) 1
          (coboundaryOp (polySchoutenBracket ℝ 4) (targetPolyPoisson C₇))
          (targetPolyPoisson_isCoboundaryOp 1 C₇) m) :=
    (polyVolCohomologyEquiv ℝ 4 1 (targetPolyPoisson_mem C₇)
      (targetPolyPoisson_schouten_self C₇) m).symm.finrank_eq
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [finrank_diffForm4 3 0]; decide
  · rw [finrank_diffForm4 2 1]; decide
  · rw [finrank_diffForm4 1 2]; decide
  · rw [finrank_diffForm4 0 3]; decide
  · exact (hdual_rk 0 1 (by decide)).trans hl.2.1.1
  · exact (hdual_rk 1 2 (by decide)).trans hl.2.1.2.1
  · exact (hdual_rk 2 3 (by decide)).trans hl.2.1.2.2.1
  · have hzero : (polyDualOp ℝ 4 (targetPolyPoisson C₇)).comp
        (polyDiffFormPiece ℝ 4 0 3).subtype = 0 := by
      ext η; exact polyDualOp_zero_form ℝ 4 2 3 (targetPolyPoisson_mem C₇) η.2
    rw [hzero, LinearMap.range_zero, finrank_bot]
  · exact (hbetti 1).trans hl.2.2.1
  · exact (hbetti 2).trans hl.2.2.2.1
  · exact (hbetti 3).trans hl.2.2.2.2.1
  · exact (hbetti 4).trans hl.2.2.2.2.2

private lemma polyDeRham_betti_zero_three (q : ℤ) :
    Module.finrank ℝ (GeneralizedPoissonCohomology (polyDiffFormTotalComplex ℝ 4 3) 1
      (polyExtDeriv ℝ 4) (polyExtDeriv_isCoboundaryOp_totalComplex ℝ 4 3) q) = 0 := by
  have hsub : Subsingleton (GeneralizedPoissonCohomology (polyDiffFormTotalComplex ℝ 4 3) 1
      (polyExtDeriv ℝ 4) (polyExtDeriv_isCoboundaryOp_totalComplex ℝ 4 3) q) := by
    have hOp := polyExtDeriv_isCoboundaryOp_totalComplex ℝ 4 3
    rcases lt_or_ge q 0 with hq | hq
    · have : Subsingleton (polyDiffFormTotalComplex ℝ 4 3 q) := by
        rw [polyDiffFormTotalComplex_apply, polyDiffFormPieceInt_eq_bot_of_neg_left ℝ 4 _ hq]
        infer_instance
      exact GeneralizedPoissonCohomology.subsingleton_of_subsingleton
    rcases lt_or_ge 3 q with hq3 | hq3
    · have : Subsingleton (polyDiffFormTotalComplex ℝ 4 3 q) := by
        rw [polyDiffFormTotalComplex_apply,
          polyDiffFormPieceInt_eq_bot_of_neg_right ℝ 4 _ (by omega)]
        infer_instance
      exact GeneralizedPoissonCohomology.subsingleton_of_subsingleton
    lift q to ℕ using hq; let m : ℕ := q; let k : ℕ := 3 - q
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨za, rfl⟩ := GeneralizedPoissonCohomology.mk_surjective a
    obtain ⟨zb, rfl⟩ := GeneralizedPoissonCohomology.mk_surjective b
    rw [← sub_eq_zero, ← map_sub]; let z := za - zb
    have hpiece : polyDiffFormTotalComplex ℝ 4 3 m = polyDiffFormPiece ℝ 4 m k := by
      rw [polyDiffFormTotalComplex_apply, show (3 : ℤ) - (m : ℤ) = (k : ℤ) by omega,
        polyDiffFormPieceInt_natCast]
    obtain ⟨hmem_exact, heq⟩ := eq_polyExtDeriv_of_polyExtDeriv_eq_zero ℝ 4 m k (by omega)
      ((LinearEquiv.ofEq _ _ hpiece z.1).2)
      ((mem_ker_gradedPieceHom_iff _ 1 _ hOp.map_mem m z.1).mp z.2)
    rw [GeneralizedPoissonCohomology.mk_eq_zero_iff]
    refine ⟨((m + k : ℕ) : ℝ)⁻¹ • polyEulerHomotopy ℝ 4 z.1, ?_, heq⟩
    have hpiece' : polyDiffFormPieceInt ℝ 4 ((m : ℤ) - 1) ((k : ℕ) + 1) =
        polyDiffFormTotalComplex ℝ 4 3 ((m : ℤ) - 1) := by
      rw [polyDiffFormTotalComplex_apply]; congr 1; omega
    exact (LinearEquiv.ofEq _ _ hpiece' ⟨_, hmem_exact⟩).2
  exact Module.finrank_zero_of_subsingleton

private lemma polyDeRham_range_three (q : ℕ) (hq : q ≤ 2) :
    Module.finrank ℝ (LinearMap.range (polyExtDerivPieceMap ℝ 4 q (2 - q))) =
      Module.finrank ℝ (LinearMap.range (gradedPieceHom (polyDiffFormTotalComplex ℝ 4 3) 1
        (polyExtDeriv ℝ 4) (polyExtDeriv_isCoboundaryOp_totalComplex ℝ 4 3).map_mem q)) :=
  finrank_range_gradedPiece_eq (polyDiffFormTotalComplex ℝ 4 3) 1 _
    (polyExtDeriv_isCoboundaryOp_totalComplex ℝ 4 3).map_mem q
    (by rw [polyDiffFormTotalComplex_apply,
      show (3 : ℤ) - (q : ℤ) = ((2 - q + 1 : ℕ) : ℤ) by omega, polyDiffFormPieceInt_natCast])
    (by rw [polyDiffFormTotalComplex_apply, show (q : ℤ) + 1 = ((q + 1 : ℕ) : ℤ) by omega,
      show (3 : ℤ) - ((q + 1 : ℕ) : ℤ) = ((2 - q : ℕ) : ℤ) by omega,
      polyDiffFormPieceInt_natCast])
    (polyExtDerivPieceMap ℝ 4 q (2 - q)) (fun x ↦ coe_polyExtDerivPieceMap_apply ℝ 4 q (2 - q) x)

private lemma polyDeRham_step_three (q prev rk : ℕ) (hq : q ≤ 2)
    (hdim : Module.finrank ℝ (polyDiffFormPiece ℝ 4 q (3 - q)) = rk + prev)
    (hprev : Module.finrank ℝ (LinearMap.range (gradedPieceHom (polyDiffFormTotalComplex ℝ 4 3) 1
      (polyExtDeriv ℝ 4) (polyExtDeriv_isCoboundaryOp_totalComplex ℝ 4 3).map_mem
      ((q : ℤ) - 1))) = prev) :
    Module.finrank ℝ (LinearMap.range (gradedPieceHom (polyDiffFormTotalComplex ℝ 4 3) 1
      (polyExtDeriv ℝ 4) (polyExtDeriv_isCoboundaryOp_totalComplex ℝ 4 3).map_mem q)) = rk := by
  have hOp := polyExtDeriv_isCoboundaryOp_totalComplex ℝ 4 3
  have heq : polyDiffFormTotalComplex ℝ 4 3 q = polyDiffFormPiece ℝ 4 q (3 - q) := by
    rw [polyDiffFormTotalComplex_apply, show (3 : ℤ) - (q : ℤ) = ((3 - q : ℕ) : ℤ) by omega,
      polyDiffFormPieceInt_natCast]
  have he := finrank_generalizedPoissonCohomology_add_ranges hOp q
  rw [(LinearEquiv.ofEq _ _ heq).finrank_eq, hdim, polyDeRham_betti_zero_three q, hprev] at he
  omega

/-- Polynomial de Rham acyclicity on the degree-`3` total slice
`0 → ℭ^0_3 → ℭ^1_2 → ℭ^2_1 → ℭ^3_0 → 0`: every `GeneralizedPoissonCohomology` group of
`polyExtDeriv ℝ 4` on `polyDiffFormTotalComplex ℝ 4 3` has dimension `0`, and the exterior
derivative piece maps have ranks `(20, 20, 4, 0)`. -/
theorem polyDeRham_acyclic_totalSlice_three :
    (∀ q : ℤ, Module.finrank ℝ (GeneralizedPoissonCohomology (polyDiffFormTotalComplex ℝ 4 3) 1
        (polyExtDeriv ℝ 4) (polyExtDeriv_isCoboundaryOp_totalComplex ℝ 4 3) q) = 0) ∧
      (Module.finrank ℝ (LinearMap.range (polyExtDerivPieceMap ℝ 4 0 2)) = 20 ∧
        Module.finrank ℝ (LinearMap.range (polyExtDerivPieceMap ℝ 4 1 1)) = 20 ∧
        Module.finrank ℝ (LinearMap.range (polyExtDerivPieceMap ℝ 4 2 0)) = 4 ∧
        Module.finrank ℝ (LinearMap.range (gradedPieceHom (polyDiffFormTotalComplex ℝ 4 3) 1
          (polyExtDeriv ℝ 4)
          (polyExtDeriv_isCoboundaryOp_totalComplex ℝ 4 3).map_mem 3)) = 0) := by
  have hr0 : Module.finrank ℝ (LinearMap.range (gradedPieceHom (polyDiffFormTotalComplex ℝ 4 3) 1
      (polyExtDeriv ℝ 4) (polyExtDeriv_isCoboundaryOp_totalComplex ℝ 4 3).map_mem 0)) = 20 :=
    polyDeRham_step_three 0 0 20 (by decide) (by rw [finrank_diffForm4 0 3]; decide)
      (finrank_range_bot_domain (p := polyDiffFormTotalComplex ℝ 4 3 ((0 : ℕ) - 1))
        (by rw [polyDiffFormTotalComplex_apply]
            exact polyDiffFormPieceInt_eq_bot_of_neg_left ℝ 4 _ (by omega)) _)
  have hr1 : Module.finrank ℝ (LinearMap.range (gradedPieceHom (polyDiffFormTotalComplex ℝ 4 3) 1
      (polyExtDeriv ℝ 4) (polyExtDeriv_isCoboundaryOp_totalComplex ℝ 4 3).map_mem 1)) = 20 :=
    polyDeRham_step_three 1 20 20 (by decide) (by rw [finrank_diffForm4 1 2]; decide) hr0
  have hr2 : Module.finrank ℝ (LinearMap.range (gradedPieceHom (polyDiffFormTotalComplex ℝ 4 3) 1
      (polyExtDeriv ℝ 4) (polyExtDeriv_isCoboundaryOp_totalComplex ℝ 4 3).map_mem 2)) = 4 :=
    polyDeRham_step_three 2 20 4 (by decide) (by rw [finrank_diffForm4 2 1]; decide) hr1
  exact ⟨polyDeRham_betti_zero_three, ⟨(polyDeRham_range_three 0 (by decide)).trans hr0,
    (polyDeRham_range_three 1 (by decide)).trans hr1,
    (polyDeRham_range_three 2 (by decide)).trans hr2,
    finrank_range_bot_codomain (q := polyDiffFormTotalComplex ℝ 4 3 ((3 : ℤ) + 1))
      (by rw [polyDiffFormTotalComplex_apply]
          exact polyDiffFormPieceInt_eq_bot_of_neg_right ℝ 4 _ (by omega)) _⟩⟩

end Papers.arxiv_2306_17409
